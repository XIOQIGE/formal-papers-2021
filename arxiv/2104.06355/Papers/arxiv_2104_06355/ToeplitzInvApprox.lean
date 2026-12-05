module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Burnashev, "On Minimax Detection of
   Gaussian Stochastic Sequences and Gaussian Stationary Signals", arXiv:2104.06355 (v1),
   https://arxiv.org/abs/2104.06355. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ToeplitzSymbol
public import PaperLib.Analysis.Toeplitz.Distribution
public import PaperLib.Analysis.Toeplitz.TorusFourier
public import Papers.arxiv_2104_06355.ToeplitzCirculantHelpers
public import Papers.arxiv_2104_06355.ToeplitzSzegoBridge

import PaperLib.Analysis.Matrix.SchattenNorm
import PaperLib.Analysis.Toeplitz.Circulant
import PaperLib.Analysis.Toeplitz.Matrix
import PaperLib.Analysis.Toeplitz.Szego
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Circulant A.C.S. Spectral Approximation for `(T_n(f_S))⁻¹ + 2 I_n + T_n(f_K)`

This module establishes the spectral enclosure and `Matrix.HasSymbolEigenvalueDist` theorem for
`B_n = (T_n(f_S))⁻¹ + 2 I_n + T_n(f_K)` without assuming Toeplitz commutativity, via clamped
circulant approximations, singular-value low-rank truncation, and
`Matrix.hasSymbolEigenvalueDist_of_isApproxClassOfSeq_hermitian`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2104_06355

/-- Hermitian symmetry of `(T_n(f_S))⁻¹ + 2 I_n + T_n(f_K)` when `f_S ∈ [m_S, M_S]` (`m_S > 0`). -/
theorem isHermitian_inv_add_two_add_realToeplitzSymbol (n : ℕ) {fS : ℝ → ℝ} (fK : ℝ → ℝ)
    {mS MS : ℝ} (hmS : 0 < mS) (hfS : IntegrableOn fS (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndS : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS ω ∈ Set.Icc mS MS) :
    ((Matrix.realToeplitzSymbol n fS)⁻¹ + (2 : ℝ) • 1 +
      Matrix.realToeplitzSymbol n fK).IsHermitian :=
  ((posDef_realToeplitzSymbol_of_bounds hmS hfS hbndS).inv.1.add
    (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 2)).1).add
    (Matrix.isHermitian_realToeplitzSymbol n fK)

/-- Eigenvalues of `(T_n(f_S))⁻¹ + 2 I_n + T_n(f_K)` lie in `[2, m_S⁻¹ + 2 + M_K]` when
`0 < m_S ≤ f_S ≤ M_S` and `0 ≤ m_K ≤ f_K ≤ M_K` on `[-π, π]`. -/
theorem eigenvalues_inv_add_two_add_realToeplitzSymbol_mem_Icc {n : ℕ} {fS fK : ℝ → ℝ}
    {mS MS mK MK : ℝ} (hmS : 0 < mS) (hmSK : mS ≤ MS) (hmK : 0 ≤ mK)
    (hfS : IntegrableOn fS (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndS : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS ω ∈ Set.Icc mS MS)
    (hfK : IntegrableOn fK (Set.Icc (-Real.pi) Real.pi) volume)
    (hbndK : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK ω ∈ Set.Icc mK MK) (i : Fin n) :
    (isHermitian_inv_add_two_add_realToeplitzSymbol n fK hmS hfS hbndS).eigenvalues i ∈
      Set.Icc (2 : ℝ) (mS⁻¹ + 2 + MK) := by
  let S := Matrix.realToeplitzSymbol n fS
  let K := Matrix.realToeplitzSymbol n fK
  let B := S⁻¹ + (2 : ℝ) • 1 + K
  let hS_pd := posDef_realToeplitzSymbol_of_bounds hmS hfS hbndS (n := n)
  let hB_herm := isHermitian_inv_add_two_add_realToeplitzSymbol n fK hmS hfS hbndS
  let v := hB_herm.eigenvectorBasis i
  have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    have hv : ⟪v, v⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hB_herm.eigenvectorBasis.orthonormal.1 i, one_pow]
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using hv
  have heig : v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) = hB_herm.eigenvalues i := by
    simpa only [v, star_trivial, RCLike.re_to_real] using (hB_herm.eigenvalues_eq i).symm
  have hsplit : v.ofLp ⬝ᵥ (B *ᵥ v.ofLp) =
      v.ofLp ⬝ᵥ (S⁻¹ *ᵥ v.ofLp) + 2 * (v.ofLp ⬝ᵥ v.ofLp) + v.ofLp ⬝ᵥ (K *ᵥ v.ofLp) := by
    simp only [B, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  have hSinv := rayleigh_inv_bounds_of_eigenvalues hS_pd hmS
    (fun j ↦ eigenvalues_realToeplitzSymbol_mem_Icc hfS hbndS j) v.ofLp
  have hKray := rayleigh_realToeplitzSymbol_bounds (intervalIntegrable_of_integrableOn_Icc hfK)
    hbndK v.ofLp
  rw [hv_dot, mul_one, mul_one] at hSinv hKray
  rw [hv_dot, mul_one] at hsplit
  have hMS_pos : 0 < MS := hmS.trans_le hmSK
  exact ⟨by linarith [(inv_pos.mpr hMS_pos).le, hmK, hSinv.1, hKray.1, heig, hsplit],
    by linarith [hSinv.2, hKray.2, heig, hsplit]⟩

private def e1Equiv (n : ℕ) : Fin (∏ _ : Fin 1, n) ≃ Fin n :=
  finCongr (Fin.prod_univ_one (fun _ : Fin 1 ↦ n))

private def unitaryDFT1 (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.kronUnitaryDFT (fun _ : Fin 1 ↦ n)).reindex (e1Equiv n) (e1Equiv n)

private def gridPt1 (n : ℕ) (j : Fin n) : ℝ :=
  2 * Real.pi * (j : ℝ) / (n : ℝ)

private lemma reindex_sub_self {ι κ : Type*} {R : Type*} [Sub R] (e : ι ≃ κ) (M N : Matrix ι ι R) :
    (M - N).reindex e e = M.reindex e e - N.reindex e e := by
  ext i j; rfl

private lemma unitaryDFT1_mem_unitaryGroup {n : ℕ} (hn : 1 ≤ n) :
    unitaryDFT1 n ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, unitaryDFT1,
    reindex_conjTranspose_self, ← reindex_mul_self]
  have hmem := Matrix.kronUnitaryDFT_mem_unitaryGroup (n := fun _ : Fin 1 ↦ n) fun _ ↦ hn
  have hmul : (Matrix.kronUnitaryDFT (fun _ : Fin 1 ↦ n))ᴴ *
      Matrix.kronUnitaryDFT (fun _ : Fin 1 ↦ n) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem hmem
  rw [hmul, reindex_one_self]

private lemma unitaryDFT1_mul_conjTranspose {n : ℕ} (hn : 1 ≤ n) :
    unitaryDFT1 n * (unitaryDFT1 n)ᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    Unitary.mul_star_self_of_mem (unitaryDFT1_mem_unitaryGroup hn)

private lemma unitaryDFT1_conjTranspose_mul {n : ℕ} (hn : 1 ≤ n) :
    (unitaryDFT1 n)ᴴ * unitaryDFT1 n = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using
    Unitary.star_mul_self_of_mem (unitaryDFT1_mem_unitaryGroup hn)

private lemma circulant_reindex_eq_conj_diagonal {r : Fin 1 → ℕ} {q : (Fin 1 → ℝ) → ℂ}
    {q1 : ℝ → ℝ} (hq_deg : MeasureTheory.IsTrigPolyDeg r q)
    (hq_eq : ∀ θ, q θ = (q1 (θ 0) : ℂ)) {n : ℕ} (hn : 1 ≤ n) :
    (Matrix.multilevelCirculant (fun _ : Fin 1 ↦ n) r q).reindex (e1Equiv n) (e1Equiv n) =
      unitaryDFT1 n * Matrix.diagonal (fun j : Fin n ↦ (q1 (gridPt1 n j) : ℂ)) *
        (unitaryDFT1 n)ᴴ := by
  have hconj := Matrix.conjTranspose_kronUnitaryDFT_mul_multilevelCirculant_mul_kronUnitaryDFT
    (n := fun _ : Fin 1 ↦ n) (fun _ ↦ hn) hq_deg
  have hconj_r :
      (unitaryDFT1 n)ᴴ *
          (Matrix.multilevelCirculant (fun _ : Fin 1 ↦ n) r q).reindex (e1Equiv n) (e1Equiv n) *
          unitaryDFT1 n = Matrix.diagonal (fun j : Fin n ↦ (q1 (gridPt1 n j) : ℂ)) := by
    rw [unitaryDFT1, reindex_conjTranspose_self, ← reindex_mul_self, ← reindex_mul_self, hconj]
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.diagonal_apply,
      (e1Equiv n).symm.injective.eq_iff]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, hq_eq]
      congr 2
      have hidx : ((Matrix.multiIdxEquivFin (fun _ : Fin 1 ↦ n)).symm ((e1Equiv n).symm i)) 0 =
          i := by
        let a : ∀ _ : Fin 1, Fin n := fun _ ↦ i
        have hm_eq : e1Equiv n (Matrix.multiIdxEquivFin (fun _ : Fin 1 ↦ n) a) = i := by
          let E : Matrix (Fin n) (Fin n) ℝ :=
            Matrix.of fun x y ↦ if x = i ∧ y = i then 1 else 0
          have hk1 : Matrix.kronProd (fun _ : Fin 1 ↦ E)
              (Matrix.multiIdxEquivFin (fun _ : Fin 1 ↦ n) a)
              (Matrix.multiIdxEquivFin (fun _ : Fin 1 ↦ n) a) = 1 := by
            rw [Matrix.kronProd_apply_multiIdxEquivFin (fun _ : Fin 1 ↦ E) a a, Fin.prod_univ_one]
            simp [E, a]
          have hk2 := Matrix.kronProd_fin_one (fun _ : Fin 1 ↦ E)
          change (Matrix.kronProd (fun _ : Fin 1 ↦ E)).reindex (e1Equiv n) (e1Equiv n) = E at hk2
          let k := e1Equiv n (Matrix.multiIdxEquivFin (fun _ : Fin 1 ↦ n) a)
          have hk3 := congrFun (congrFun hk2 k) k
          rw [Matrix.reindex_apply, Matrix.submatrix_apply] at hk3
          have hsymm_k : (e1Equiv n).symm k = Matrix.multiIdxEquivFin (fun _ : Fin 1 ↦ n) a :=
            Equiv.symm_apply_apply (e1Equiv n) _
          rw [hsymm_k, hk1] at hk3
          by_contra hne
          change k ≠ i at hne
          have hE0 : E k k = 0 := by simp [E, hne]
          rw [hE0] at hk3
          norm_num at hk3
        have hsymm : (e1Equiv n).symm i = Matrix.multiIdxEquivFin (fun _ : Fin 1 ↦ n) a :=
          (Equiv.symm_apply_eq _).mpr hm_eq.symm
        rw [hsymm, Equiv.symm_apply_apply]
      rw [MeasureTheory.torusGridPt_apply, hidx]
      rfl
    · simp [hij]
  have hU_mul := unitaryDFT1_mul_conjTranspose hn
  calc (Matrix.multilevelCirculant (fun _ : Fin 1 ↦ n) r q).reindex (e1Equiv n) (e1Equiv n)
      = (unitaryDFT1 n * (unitaryDFT1 n)ᴴ) *
          ((Matrix.multilevelCirculant (fun _ : Fin 1 ↦ n) r q).reindex
            (e1Equiv n) (e1Equiv n)) *
          (unitaryDFT1 n * (unitaryDFT1 n)ᴴ) := by
          rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
    _ = unitaryDFT1 n * ((unitaryDFT1 n)ᴴ *
          ((Matrix.multilevelCirculant (fun _ : Fin 1 ↦ n) r q).reindex
            (e1Equiv n) (e1Equiv n)) *
          unitaryDFT1 n) * (unitaryDFT1 n)ᴴ := by simp only [Matrix.mul_assoc]
    _ = unitaryDFT1 n * Matrix.diagonal (fun j : Fin n ↦ (q1 (gridPt1 n j) : ℂ)) *
          (unitaryDFT1 n)ᴴ := by rw [hconj_r]

private def approxB (d : ℝ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  if 1 ≤ n then
    unitaryDFT1 n * Matrix.diagonal (fun j : Fin n ↦ (d (gridPt1 n j) : ℂ)) * (unitaryDFT1 n)ᴴ
  else 0

private lemma approxB_isHermitian (d : ℝ → ℝ) (n : ℕ) : (approxB d n).IsHermitian := by
  dsimp only [approxB]; split_ifs with hn
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    have hD : (Matrix.diagonal (fun k : Fin n ↦ (d (gridPt1 n k) : ℂ)))ᴴ =
        Matrix.diagonal (fun k : Fin n ↦ (d (gridPt1 n k) : ℂ)) := by
      ext a b
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, Ne.symm hab]
    rw [hD, Matrix.mul_assoc]
  · exact Matrix.isHermitian_zero

private lemma approxB_hasSymbolEigenvalueDist {d : ℝ → ℝ} (hd_cont : Continuous d)
    (hd_per : ∀ x (k : ℤ), d (x + 2 * Real.pi * (k : ℝ)) = d x) :
    Matrix.HasSymbolEigenvalueDist atTop id (approxB d) (MeasureTheory.symmPiBox 1)
      (fun θ ↦ (d (θ 0) : ℂ)) := by
  intro F hFc hFs
  let f : (Fin 1 → ℝ) → ℂ := fun θ ↦ (d (θ 0) : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp (hd_cont.comp (continuous_apply 0))
  have hper : MeasureTheory.IsPeriodPi2 (fun θ : Fin 1 → ℝ ↦ F (f θ)) := by
    intro θ k
    simp only [f, hd_per (θ 0) (k 0)]
  have havg := (MeasureTheory.tendsto_avg_torusGridPt_posPiBox
    (k := 1) (G := fun θ ↦ F (f θ)) (hFc.comp hf_cont)).comp
    tendsto_fun_const_multiIndexAtTop_one
  have hsym_eq : ((2 * (Real.pi : ℂ)) ^ 1)⁻¹ *
      ∫ θ in MeasureTheory.posPiBox 1, F (f θ) =
      MeasureTheory.symbolIntegralFunctional (MeasureTheory.symmPiBox 1) f F := by
    rw [MeasureTheory.integral_posPiBox_eq_symmPiBox hper,
      MeasureTheory.symbolIntegralFunctional_apply, MeasureTheory.volume_real_symmPiBox]
    push_cast; rfl
  rw [hsym_eq] at havg
  refine havg.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Function.comp_apply, id_eq, Fin.prod_univ_one]
  let u : Matrix.unitaryGroup (Fin n) ℂ := ⟨unitaryDFT1 n, unitaryDFT1_mem_unitaryGroup hn⟩
  have hroots := sum_roots_charpoly_unitary_diagonal_real u (fun j ↦ d (gridPt1 n j)) F
  have hB_ap_n : approxB d n =
      unitaryDFT1 n * Matrix.diagonal (fun j : Fin n ↦ (d (gridPt1 n j) : ℂ)) *
        (unitaryDFT1 n)ᴴ := by
    dsimp only [approxB]; split_ifs with h
    · rfl
    · exact absurd hn h
  change _ = (n : ℂ)⁻¹ * ((approxB d n).charpoly.roots.map F).sum
  rw [hB_ap_n, hroots]
  congr 1
  let e_a : (∀ _ : Fin 1, Fin n) ≃ Fin n := Equiv.funUnique (Fin 1) (Fin n)
  refine Eq.trans ?_ (e_a.sum_comp fun j ↦ F (f (fun _ ↦ gridPt1 n j)))
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hpt : MeasureTheory.torusGridPt (fun _ : Fin 1 ↦ n) a = fun _ ↦ gridPt1 n (a 0) := by
    ext i; rw [Fin.eq_zero i, MeasureTheory.torusGridPt_apply]; rfl
  rw [hpt]; rfl

private lemma clamp_grid_avg_eventually {mS MS : ℝ}
    {fS : ℝ → ℝ} (hbndS : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS ω ∈ Set.Icc mS MS)
    {fS_ext : ℝ → ℝ} (heqS : Set.EqOn fS fS_ext (Set.Icc (-Real.pi) Real.pi))
    {gS : (Fin 1 → ℝ) → ℂ} (hgS_eq : ∀ θ, gS θ = (fS_ext (θ 0) : ℂ))
    (hgS_int : IntegrableOn gS (MeasureTheory.symmPiBox 1) volume)
    {r : Fin 1 → ℕ} {p : (Fin 1 → ℝ) → ℂ} (hp_trig : MeasureTheory.IsTrigPolyDeg r p)
    (hp_real : ∀ θ, (p θ).im = 0) (m : ℕ) :
    ∀ᶠ (n : ℕ) in atTop,
      (n : ℝ)⁻¹ * ∑ j : Fin n, |max mS (min MS (p (fun _ ↦ gridPt1 n j)).re) -
          (p (fun _ ↦ gridPt1 n j)).re| ≤
        (2 * Real.pi)⁻¹ * (∫ θ in MeasureTheory.symmPiBox 1, ‖gS θ - p θ‖) + (m + 1 : ℝ)⁻¹ := by
  let p1 : ℝ → ℝ := fun ω ↦ (p (fun _ ↦ ω)).re
  let pc : ℝ → ℝ := fun ω ↦ max mS (min MS (p1 ω))
  have hp_eq (θ : Fin 1 → ℝ) : p θ = (p1 (θ 0) : ℂ) := by
    have hθ : (fun _ : Fin 1 ↦ θ 0) = θ := funext fun i ↦ by rw [Fin.eq_zero i]
    dsimp only [p1]; rw [hθ]; exact Complex.ext rfl (by simp [hp_real θ])
  have hp1_cont : Continuous p1 :=
    Complex.continuous_re.comp (hp_trig.continuous.comp (continuous_pi fun _ ↦ continuous_id))
  have hpc_cont : Continuous pc := continuous_const.max (continuous_const.min hp1_cont)
  have hp1_per (θ : Fin 1 → ℝ) (k : Fin 1 → ℤ) : p1 (θ 0 + 2 * Real.pi * k 0) = p1 (θ 0) := by
    have h := hp_trig.isPeriodPi2 (fun _ ↦ θ 0) k
    have hfun : (fun i : Fin 1 ↦ θ 0 + 2 * Real.pi * (k i : ℝ)) =
        fun _ : Fin 1 ↦ θ 0 + 2 * Real.pi * (k 0 : ℝ) := by
      ext i; rw [Fin.eq_zero i]
    rw [hfun] at h
    exact congrArg Complex.re h
  have hclamp_cont_per : MeasureTheory.IsPeriodPi2
      (fun θ : Fin 1 → ℝ ↦ ((|pc (θ 0) - p1 (θ 0)| : ℝ) : ℂ)) := by
    intro θ k
    have h1 : pc (θ 0 + 2 * Real.pi * k 0) = pc (θ 0) := by simp [pc, hp1_per θ k]
    simp only [h1, hp1_per θ k]
  have hclamp_avg := (MeasureTheory.tendsto_avg_torusGridPt_posPiBox
    (k := 1) (G := fun θ ↦ ((|pc (θ 0) - p1 (θ 0)| : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (continuous_abs.comp
      ((hpc_cont.comp (continuous_apply 0)).sub (hp1_cont.comp (continuous_apply 0)))))).comp
    tendsto_fun_const_multiIndexAtTop_one
  have hclamp_avg_re := (Complex.continuous_re.continuousAt.tendsto).comp hclamp_avg
  have hclamp_lim :
      ((2 * Real.pi : ℝ)⁻¹ * ∫ θ in MeasureTheory.symmPiBox 1, |pc (θ 0) - p1 (θ 0)|) ≤
        (2 * Real.pi)⁻¹ * ∫ θ in MeasureTheory.symmPiBox 1, ‖gS θ - p θ‖ := by
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr Real.two_pi_pos.le)
    refine setIntegral_mono_on
      ((continuous_abs.comp ((hpc_cont.comp (continuous_apply 0)).sub
        (hp1_cont.comp (continuous_apply 0)))).continuousOn.integrableOn_compact
        (MeasureTheory.isCompact_symmPiBox 1))
      (hgS_int.sub hp_trig.integrableOn_symmPiBox).norm
      (MeasureTheory.measurableSet_symmPiBox 1) fun θ hθ ↦ ?_
    have hθ0 : θ 0 ∈ Set.Icc (-Real.pi) Real.pi := by
      simpa [MeasureTheory.mem_symmPiBox_iff] using hθ 0
    have hgS_val : gS θ = (fS (θ 0) : ℂ) := by rw [hgS_eq, heqS hθ0]
    rw [hgS_val, hp_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_clamp_sub_le (hbndS (θ 0) hθ0)
  have hclamp_int_C : IntegrableOn
      (fun θ : Fin 1 → ℝ ↦ ((|pc (θ 0) - p1 (θ 0)| : ℝ) : ℂ))
      (MeasureTheory.symmPiBox 1) volume :=
    (Complex.continuous_ofReal.comp (continuous_abs.comp
      ((hpc_cont.comp (continuous_apply 0)).sub (hp1_cont.comp (continuous_apply 0)))))
      |>.continuousOn.integrableOn_compact (MeasureTheory.isCompact_symmPiBox 1)
  have hclamp_lim_eq :
      (((2 * (Real.pi : ℂ)) ^ 1)⁻¹ * ∫ θ in MeasureTheory.posPiBox 1,
        ((|pc (θ 0) - p1 (θ 0)| : ℝ) : ℂ)).re =
        (2 * Real.pi)⁻¹ * ∫ θ in MeasureTheory.symmPiBox 1, |pc (θ 0) - p1 (θ 0)| := by
    have hre_int : (∫ θ in MeasureTheory.symmPiBox 1,
        ((|pc (θ 0) - p1 (θ 0)| : ℝ) : ℂ)).re =
        ∫ θ in MeasureTheory.symmPiBox 1, |pc (θ 0) - p1 (θ 0)| := by
      simpa using (Complex.reCLM.integral_comp_comm hclamp_int_C).symm
    rw [MeasureTheory.integral_posPiBox_eq_symmPiBox hclamp_cont_per, pow_one,
      show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, hre_int]
  rw [hclamp_lim_eq] at hclamp_avg_re
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  filter_upwards [eventually_ge_atTop 1,
    eventually_atTop.mpr (Metric.tendsto_atTop.mp hclamp_avg_re ((m + 1 : ℝ)⁻¹) hm_pos)] with
    n hn hdist
  have hsum_eq :
      (n : ℝ)⁻¹ * ∑ j : Fin n, |pc (gridPt1 n j) - p1 (gridPt1 n j)| =
        ((∏ _i : Fin 1, (n : ℂ))⁻¹ * ∑ a : ∀ _ : Fin 1, Fin n,
          ((|pc (MeasureTheory.torusGridPt (fun _ : Fin 1 ↦ n) a 0) -
            p1 (MeasureTheory.torusGridPt (fun _ : Fin 1 ↦ n) a 0)| : ℝ) : ℂ)).re := by
    have hlhs :
        (n : ℝ)⁻¹ * ∑ j : Fin n, |pc (gridPt1 n j) - p1 (gridPt1 n j)| =
          ((((n : ℝ)⁻¹ : ℝ) : ℂ) *
            ((∑ a : ∀ _ : Fin 1, Fin n,
              |pc (MeasureTheory.torusGridPt (fun _ : Fin 1 ↦ n) a 0) -
                p1 (MeasureTheory.torusGridPt (fun _ : Fin 1 ↦ n) a 0)| : ℝ) : ℂ)).re := by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
      congr 1
      let e_a : (∀ _ : Fin 1, Fin n) ≃ Fin n := Equiv.funUnique (Fin 1) (Fin n)
      refine (e_a.sum_comp fun j ↦ |pc (gridPt1 n j) - p1 (gridPt1 n j)|).symm.trans ?_
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hpt : MeasureTheory.torusGridPt (fun _ : Fin 1 ↦ n) a 0 = gridPt1 n (a 0) := by
        rw [MeasureTheory.torusGridPt_apply]; rfl
      rw [hpt]; rfl
    have hinv_eq : (((n : ℝ)⁻¹ : ℝ) : ℂ) = (∏ _i : Fin 1, (n : ℂ))⁻¹ := by simp
    rw [hlhs, hinv_eq, Complex.ofReal_sum]
  have hlt :
      ((∏ _i : Fin 1, (n : ℂ))⁻¹ * ∑ a : ∀ _ : Fin 1, Fin n,
        ((|pc (MeasureTheory.torusGridPt (fun _ : Fin 1 ↦ n) a 0) -
          p1 (MeasureTheory.torusGridPt (fun _ : Fin 1 ↦ n) a 0)| : ℝ) : ℂ)).re -
        (2 * Real.pi)⁻¹ * ∫ θ in MeasureTheory.symmPiBox 1, |pc (θ 0) - p1 (θ 0)| <
        (m + 1 : ℝ)⁻¹ :=
    (abs_lt.mp (Real.dist_eq _ _ ▸ hdist)).2
  rw [hsum_eq]
  linarith [hlt, hclamp_lim]

private lemma inv_approx_one_step {mS MS : ℝ} (hmS : 0 < mS) (hmSK : mS ≤ MS)
    {fS fK : ℝ → ℝ} (hfS : IntegrableOn fS (Set.Icc (-Real.pi) Real.pi) volume)
    (hevenS : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS (-ω) = fS ω)
    (hbndS : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS ω ∈ Set.Icc mS MS)
    (hfK : IntegrableOn fK (Set.Icc (-Real.pi) Real.pi) volume)
    (hevenK : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK (-ω) = fK ω)
    {rS rK : Fin 1 → ℕ} {pS pK : (Fin 1 → ℝ) → ℂ}
    (hpS : MeasureTheory.IsTrigPolyDeg rS pS) (hpS_real : ∀ θ, (pS θ).im = 0)
    (hpK : MeasureTheory.IsTrigPolyDeg rK pK) (hpK_real : ∀ θ, (pK θ).im = 0)
    (m : ℕ) :
    let fS_ext := fun ω ↦ if ω ∈ Set.Icc (-Real.pi) Real.pi then fS ω else 0
    let fK_ext := fun ω ↦ if ω ∈ Set.Icc (-Real.pi) Real.pi then fK ω else 0
    let gS : (Fin 1 → ℝ) → ℂ := fun θ ↦ (fS_ext (θ 0) : ℂ)
    let gK : (Fin 1 → ℝ) → ℂ := fun θ ↦ (fK_ext (θ 0) : ℂ)
    let errS : ℝ := ∫ θ in MeasureTheory.symmPiBox 1, ‖gS θ - pS θ‖
    let errK : ℝ := ∫ θ in MeasureTheory.symmPiBox 1, ‖gK θ - pK θ‖
    let ε : ℝ := mS⁻¹ ^ 2 * ((2 * Real.pi)⁻¹ * errS + (m + 1 : ℝ)⁻¹ + (2 * Real.pi)⁻¹ * errS) +
      (2 * Real.pi)⁻¹ * errK
    let d : ℝ → ℝ := fun ω ↦ (max mS (min MS (pS (fun _ ↦ ω)).re))⁻¹ + 2 + (pK (fun _ ↦ ω)).re
    let B (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
      (Matrix.realToeplitzSymbol n fS)⁻¹ + (2 : ℝ) • 1 + Matrix.realToeplitzSymbol n fK
    ∃ N : ℕ, ∀ n ≥ N, ∃ R_mat N_mat : Matrix (Fin n) (Fin n) ℂ,
      (B n).map Complex.ofReal = approxB d n + R_mat + N_mat ∧
        (R_mat.rank : ℝ) ≤ (((m : ℝ) + 1)⁻¹ + √ε) * (n : ℝ) ∧
        ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) N_mat‖ ≤ √ε := by
  intro fS_ext fK_ext gS gK errS errK ε d B
  obtain ⟨heqS, hevenS_ext, hfS_ext_int⟩ := integrableOn_Icc_even_extend hfS hevenS
  obtain ⟨heqK, hevenK_ext, hfK_ext_int⟩ := integrableOn_Icc_even_extend hfK hevenK
  have hgS_int : IntegrableOn gS (MeasureTheory.symmPiBox 1) volume :=
    (integrableOn_symmPiBox_one_iff (fun ω ↦ (fS_ext ω : ℂ))).mpr hfS_ext_int.ofReal
  have hgK_int : IntegrableOn gK (MeasureTheory.symmPiBox 1) volume :=
    (integrableOn_symmPiBox_one_iff (fun ω ↦ (fK_ext ω : ℂ))).mpr hfK_ext_int.ofReal
  have hε_nn : 0 ≤ ε := by
    have h1 : 0 ≤ errS := integral_nonneg fun _ ↦ norm_nonneg _
    have h2 : 0 ≤ errK := integral_nonneg fun _ ↦ norm_nonneg _
    positivity
  let pS1 : ℝ → ℝ := fun ω ↦ (pS (fun _ ↦ ω)).re
  let pK1 : ℝ → ℝ := fun ω ↦ (pK (fun _ ↦ ω)).re
  let pClamp : ℝ → ℝ := fun ω ↦ max mS (min MS (pS1 ω))
  have hpS_eq (θ : Fin 1 → ℝ) : pS θ = (pS1 (θ 0) : ℂ) := by
    have hθ : (fun _ : Fin 1 ↦ θ 0) = θ := funext fun i ↦ by rw [Fin.eq_zero i]
    dsimp only [pS1]; rw [hθ]; exact Complex.ext rfl (by simp [hpS_real θ])
  have hpK_eq (θ : Fin 1 → ℝ) : pK θ = (pK1 (θ 0) : ℂ) := by
    have hθ : (fun _ : Fin 1 ↦ θ 0) = θ := funext fun i ↦ by rw [Fin.eq_zero i]
    dsimp only [pK1]; rw [hθ]; exact Complex.ext rfl (by simp [hpK_real θ])
  have hpClamp_mem (ω : ℝ) : pClamp ω ∈ Set.Icc mS MS :=
    ⟨le_max_left _ _, max_le hmSK (min_le_left _ _)⟩
  have hev_clamp := clamp_grid_avg_eventually hbndS heqS (fun _ ↦ rfl) hgS_int
    hpS hpS_real m
  obtain ⟨N_rank, hN_rank⟩ := exists_nat_gt ((2 * ((rK 0 + rS 0 : ℕ) : ℝ)) * ((m : ℝ) + 1))
  have hev_all : ∀ᶠ n in atTop,
      (max N_rank 1 ≤ n) ∧
        (n : ℝ)⁻¹ * ∑ j : Fin n, |pClamp (gridPt1 n j) - pS1 (gridPt1 n j)| ≤
          (2 * Real.pi)⁻¹ * errS + (m + 1 : ℝ)⁻¹ :=
    (eventually_ge_atTop (max N_rank 1)).and hev_clamp
  rw [eventually_atTop] at hev_all
  obtain ⟨N, hN⟩ := hev_all
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn_max, hclamp_n⟩ := hN n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N_rank 1) hn_max
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hrank_n : (2 * ((rK 0 + rS 0 : ℕ) : ℝ)) ≤ ((m : ℝ) + 1)⁻¹ * (n : ℝ) := by
    have hN_lt : (2 * ((rK 0 + rS 0 : ℕ) : ℝ)) * ((m : ℝ) + 1) < (n : ℝ) :=
      lt_of_lt_of_le hN_rank (Nat.cast_le.mpr (le_trans (le_max_left N_rank 1) hn_max))
    rw [mul_comm, ← div_eq_inv_mul, le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    linarith
  let S := Matrix.realToeplitzSymbol n fS
  let K := Matrix.realToeplitzSymbol n fK
  have hS_pd : S.PosDef := posDef_realToeplitzSymbol_of_bounds hmS hfS hbndS
  let u : Matrix.unitaryGroup (Fin n) ℂ := ⟨unitaryDFT1 n, unitaryDFT1_mem_unitaryGroup hn1⟩
  have hu_coe : (u : Matrix (Fin n) (Fin n) ℂ) = unitaryDFT1 n := rfl
  have hu_star : (unitaryDFT1 n)ᴴ = ↑(star u) := by simp [u, Matrix.star_eq_conjTranspose]
  have hU_mul := unitaryDFT1_mul_conjTranspose hn1
  have hU_mul' := unitaryDFT1_conjTranspose_mul hn1
  let C_S : Matrix (Fin n) (Fin n) ℂ :=
    unitaryDFT1 n * Matrix.diagonal (fun j : Fin n ↦ (pClamp (gridPt1 n j) : ℂ)) *
      (unitaryDFT1 n)ᴴ
  let C_S_inv : Matrix (Fin n) (Fin n) ℂ :=
    unitaryDFT1 n * Matrix.diagonal (fun j : Fin n ↦ (((pClamp (gridPt1 n j))⁻¹ : ℝ) : ℂ)) *
      (unitaryDFT1 n)ᴴ
  let C_circS : Matrix (Fin n) (Fin n) ℂ :=
    (Matrix.multilevelCirculant (fun _ : Fin 1 ↦ n) rS pS).reindex (e1Equiv n) (e1Equiv n)
  let C_circK : Matrix (Fin n) (Fin n) ℂ :=
    (Matrix.multilevelCirculant (fun _ : Fin 1 ↦ n) rK pK).reindex (e1Equiv n) (e1Equiv n)
  let T_pS : Matrix (Fin n) (Fin n) ℂ :=
    (Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) pS).reindex (e1Equiv n) (e1Equiv n)
  let T_pK : Matrix (Fin n) (Fin n) ℂ :=
    (Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) pK).reindex (e1Equiv n) (e1Equiv n)
  have hCS_mul : C_S * C_S_inv = 1 := by
    dsimp only [C_S, C_S_inv]
    let D₁ := Matrix.diagonal (fun j : Fin n ↦ (pClamp (gridPt1 n j) : ℂ))
    let D₂ := Matrix.diagonal (fun j : Fin n ↦ (((pClamp (gridPt1 n j))⁻¹ : ℝ) : ℂ))
    calc (unitaryDFT1 n * D₁ * (unitaryDFT1 n)ᴴ) * (unitaryDFT1 n * D₂ * (unitaryDFT1 n)ᴴ)
        = unitaryDFT1 n * (D₁ * ((unitaryDFT1 n)ᴴ * unitaryDFT1 n) * D₂) * (unitaryDFT1 n)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = unitaryDFT1 n * (D₁ * D₂) * (unitaryDFT1 n)ᴴ := by rw [hU_mul', Matrix.mul_one]
      _ = unitaryDFT1 n * 1 * (unitaryDFT1 n)ᴴ := by
          congr 2; dsimp only [D₁, D₂]; rw [Matrix.diagonal_mul_diagonal]; ext i j
          by_cases hij : i = j
          · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
            rw [← Complex.ofReal_mul,
              mul_inv_cancel₀ (hmS.trans_le (hpClamp_mem (gridPt1 n i)).1).ne',
              Complex.ofReal_one]
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  have hSℂ_mul : (S⁻¹.map Complex.ofReal) * (S.map Complex.ofReal) = 1 := by
    have h1 : (S⁻¹ * S).map Complex.ofRealHom =
        (1 : Matrix (Fin n) (Fin n) ℝ).map Complex.ofRealHom :=
      congrArg (Matrix.map · Complex.ofRealHom)
        (Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS_pd.det_pos.ne'))
    rw [Matrix.map_mul, Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)] at h1
    exact h1
  have hB_ap_eq : approxB d n = C_S_inv + (2 : ℂ) • 1 + C_circK := by
    have h2_eq : (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
        unitaryDFT1 n * Matrix.diagonal (fun _ : Fin n ↦ (2 : ℂ)) * (unitaryDFT1 n)ᴴ := by
      have hd2 : Matrix.diagonal (fun _ : Fin n ↦ (2 : ℂ)) =
          (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hd2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
    have hCK := circulant_reindex_eq_conj_diagonal hpK hpK_eq hn1
    have hB_ap_n : approxB d n = unitaryDFT1 n * Matrix.diagonal
        (fun j : Fin n ↦ (d (gridPt1 n j) : ℂ)) * (unitaryDFT1 n)ᴴ := by
      dsimp only [approxB]; split_ifs; rfl
    dsimp only [C_S_inv, C_circK]
    rw [hB_ap_n, h2_eq, hCK]
    rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.add_mul, ← Matrix.mul_add]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp [d, pClamp, pS1, pK1]
    · simp [hij]
  have hS_toe_eq : S.map Complex.ofReal =
      (Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) gS).reindex (e1Equiv n) (e1Equiv n) := by
    let fs : ∀ _ : Fin 1, ℝ → ℂ := fun _ ω ↦ (fS_ext ω : ℂ)
    have hten : gS = MeasureTheory.tensorProdFun fs := by ext θ; simp [gS, fs]
    dsimp only [S]
    rw [hten, Matrix.multilevelToeplitz_kronProd, e1Equiv, Matrix.kronProd_fin_one,
      toeplitz1D_eq_toeplitzSymbol,
      Matrix.toeplitzSymbol_ofReal_eq_map_realToeplitzSymbol hevenS_ext
        (intervalIntegrable_of_integrableOn_Icc hfS_ext_int),
      Matrix.realToeplitzSymbol_congr_eqOn heqS]
  have hK_toe_eq : K.map Complex.ofReal =
      (Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) gK).reindex (e1Equiv n) (e1Equiv n) := by
    let fs : ∀ _ : Fin 1, ℝ → ℂ := fun _ ω ↦ (fK_ext ω : ℂ)
    have hten : gK = MeasureTheory.tensorProdFun fs := by ext θ; simp [gK, fs]
    dsimp only [K]
    rw [hten, Matrix.multilevelToeplitz_kronProd, e1Equiv, Matrix.kronProd_fin_one,
      toeplitz1D_eq_toeplitzSymbol,
      Matrix.toeplitzSymbol_ofReal_eq_map_realToeplitzSymbol hevenK_ext
        (intervalIntegrable_of_integrableOn_Icc hfK_ext_int),
      Matrix.realToeplitzSymbol_congr_eqOn heqK]
  have hinv_diff : S⁻¹.map Complex.ofReal - C_S_inv =
      S⁻¹.map Complex.ofReal * (C_S - S.map Complex.ofReal) * C_S_inv := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hCS_mul, Matrix.mul_one,
      hSℂ_mul, Matrix.one_mul]
  have hS_decomp : C_S - S.map Complex.ofReal =
      (C_circS - T_pS) + ((C_S - C_circS) + (T_pS - S.map Complex.ofReal)) := by abel
  have hB_map : (B n).map Complex.ofReal =
      S⁻¹.map Complex.ofReal + (2 : ℂ) • 1 + K.map Complex.ofReal := by
    ext i j; by_cases hij : i = j <;> simp [B, S, K, hij]
  let R_S := S⁻¹.map Complex.ofReal * (C_circS - T_pS) * C_S_inv
  let N_S := S⁻¹.map Complex.ofReal * ((C_S - C_circS) + (T_pS - S.map Complex.ofReal)) * C_S_inv
  let R_K := T_pK - C_circK
  let N_K := K.map Complex.ofReal - T_pK
  have hN_tot_bound : Matrix.schattenNorm 1 (N_S + N_K) ≤ ε * (n : ℝ) := by
    have hCS_circ : Matrix.schattenNorm 1 (C_S - C_circS) ≤
        ((2 * Real.pi)⁻¹ * errS + (m + 1 : ℝ)⁻¹) * (n : ℝ) := by
      dsimp only [C_circS]
      rw [circulant_reindex_eq_conj_diagonal hpS hpS_eq hn1]
      have hdiff_mat :
          C_S - unitaryDFT1 n * Matrix.diagonal (fun j ↦ (pS1 (gridPt1 n j) : ℂ)) *
              (unitaryDFT1 n)ᴴ =
            unitaryDFT1 n * Matrix.diagonal
              (fun j ↦ ((pClamp (gridPt1 n j) - pS1 (gridPt1 n j) : ℝ) : ℂ)) *
              (unitaryDFT1 n)ᴴ := by
        dsimp only [C_S]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiff_mat, Matrix.mul_assoc, ← hu_coe, hu_star,
        Matrix.schattenNorm_unitary_mul 1 u,
        Matrix.schattenNorm_mul_unitary 1 _ (star u),
        schattenNorm_one_diagonal_eq_sum]
      have hsum_eq :
          ∑ j : Fin n, ‖((pClamp (gridPt1 n j) - pS1 (gridPt1 n j) : ℝ) : ℂ)‖ =
            ∑ j : Fin n, |pClamp (gridPt1 n j) - pS1 (gridPt1 n j)| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hsum_eq]
      exact (div_le_iff₀ hn_pos).mp (by rwa [div_eq_inv_mul])
    have hTpS : Matrix.schattenNorm 1 (T_pS - S.map Complex.ofReal) ≤
        ((2 * Real.pi)⁻¹ * errS) * (n : ℝ) := by
      rw [hS_toe_eq]
      have hsub : T_pS - (Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) gS).reindex
          (e1Equiv n) (e1Equiv n) =
          (Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) (pS - gS)).reindex
            (e1Equiv n) (e1Equiv n) := by
        dsimp only [T_pS]
        rw [← reindex_sub_self, Matrix.multilevelToeplitz_sub _ hpS.integrableOn_symmPiBox hgS_int]
      rw [hsub]
      refine (schattenNorm_one_reindex_le (e1Equiv n) _).trans ?_
      refine (Matrix.schattenNorm_one_multilevelToeplitz_le (fun _ : Fin 1 ↦ n)
        (hpS.integrableOn_symmPiBox.sub hgS_int)).trans_eq ?_
      simp only [Fin.prod_univ_one, pow_one]
      have hnorm_sym : ∫ θ in MeasureTheory.symmPiBox 1, ‖(pS - gS) θ‖ = errS := by
        refine setIntegral_congr_fun (MeasureTheory.measurableSet_symmPiBox 1) fun θ _ ↦ ?_
        exact norm_sub_rev (pS θ) (gS θ)
      rw [hnorm_sym]; ring
    have hNK : Matrix.schattenNorm 1 N_K ≤ ((2 * Real.pi)⁻¹ * errK) * (n : ℝ) := by
      dsimp only [N_K]; rw [hK_toe_eq]
      have hsub :
          (Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) gK).reindex (e1Equiv n) (e1Equiv n) -
            T_pK =
          (Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) (gK - pK)).reindex
            (e1Equiv n) (e1Equiv n) := by
        dsimp only [T_pK]
        rw [← reindex_sub_self, Matrix.multilevelToeplitz_sub _ hgK_int hpK.integrableOn_symmPiBox]
      rw [hsub]
      refine (schattenNorm_one_reindex_le (e1Equiv n) _).trans ?_
      refine (Matrix.schattenNorm_one_multilevelToeplitz_le (fun _ : Fin 1 ↦ n)
        (hgK_int.sub hpK.integrableOn_symmPiBox)).trans_eq ?_
      simp only [Fin.prod_univ_one, pow_one]
      have hnorm_sym : ∫ θ in MeasureTheory.symmPiBox 1, ‖(gK - pK) θ‖ = errK := rfl
      rw [hnorm_sym]; ring
    have hNS : Matrix.schattenNorm 1 N_S ≤
        mS⁻¹ * mS⁻¹ * (((2 * Real.pi)⁻¹ * errS + (m + 1 : ℝ)⁻¹) * (n : ℝ) +
          ((2 * Real.pi)⁻¹ * errS) * (n : ℝ)) := by
      have hSinv_op : ∀ y : EuclideanSpace ℂ (Fin n),
          ‖(S⁻¹.map Complex.ofReal).toEuclideanLin y‖ ≤ mS⁻¹ * ‖y‖ :=
        op_bound_real_inv_map hS_pd hmS fun i ↦
          (eigenvalues_realToeplitzSymbol_mem_Icc hfS hbndS i).1
      have hCSinv_op : ∀ x : EuclideanSpace ℂ (Fin n),
          ‖C_S_inv.toEuclideanLin x‖ ≤ mS⁻¹ * ‖x‖ :=
        op_bound_unitary_conj_diagonal u (fun j ↦ (pClamp (gridPt1 n j))⁻¹)
          (inv_nonneg.mpr hmS.le) fun j ↦ by
          rw [abs_of_pos (inv_pos.mpr (hmS.trans_le (hpClamp_mem (gridPt1 n j)).1))]
          exact inv_anti₀ hmS (hpClamp_mem (gridPt1 n j)).1
      refine (schattenNorm_one_mul_mul_le (S⁻¹.map Complex.ofReal)
        ((C_S - C_circS) + (T_pS - S.map Complex.ofReal)) C_S_inv
        (inv_nonneg.mpr hmS.le) hSinv_op hCSinv_op).trans ?_
      refine mul_le_mul_of_nonneg_left
        ((Matrix.schattenNorm_add_le le_rfl (C_S - C_circS)
          (T_pS - S.map Complex.ofReal)).trans (add_le_add hCS_circ hTpS))
        (mul_nonneg (inv_nonneg.mpr hmS.le) (inv_nonneg.mpr hmS.le))
    refine (Matrix.schattenNorm_add_le le_rfl N_S N_K).trans ?_
    refine (add_le_add hNS hNK).trans_eq ?_
    dsimp only [ε]; ring
  obtain ⟨R_cut, N_cut, hcut_eq, hR_cut, hN_cut⟩ :=
    exists_rank_opNorm_split_of_schattenNorm_one_le (N_S + N_K) hε_nn hN_tot_bound
  refine ⟨R_S + R_K + R_cut, N_cut, ?_, ?_, hN_cut⟩
  · rw [hB_map, hB_ap_eq]
    have hRS_sum : R_S + N_S = S⁻¹.map Complex.ofReal - C_S_inv := by
      dsimp only [R_S, N_S]
      rw [← Matrix.add_mul, ← Matrix.mul_add, ← hS_decomp, hinv_diff]
    have hRK_sum : R_K + N_K = K.map Complex.ofReal - C_circK := by
      dsimp only [R_K, N_K]; abel
    calc S⁻¹.map Complex.ofReal + (2 : ℂ) • 1 + K.map Complex.ofReal
        = (C_S_inv + (2 : ℂ) • 1 + C_circK) +
            ((S⁻¹.map Complex.ofReal - C_S_inv) + (K.map Complex.ofReal - C_circK)) := by abel
      _ = (C_S_inv + (2 : ℂ) • 1 + C_circK) + ((R_S + N_S) + (R_K + N_K)) := by
          rw [hRS_sum, hRK_sum]
      _ = (C_S_inv + (2 : ℂ) • 1 + C_circK) + (R_S + R_K + (N_S + N_K)) := by abel
      _ = (C_S_inv + (2 : ℂ) • 1 + C_circK) + (R_S + R_K + R_cut) + N_cut := by
          rw [hcut_eq]; abel
  · have hrS_le : (R_S.rank : ℝ) ≤ 2 * (rS 0 : ℝ) := by
      refine (Nat.cast_le.mpr (rank_mul_mul_le _ _ _)).trans ?_
      have hperm_rank : (C_circS - T_pS).rank ≤
          (Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) pS -
            Matrix.multilevelCirculant (fun _ : Fin 1 ↦ n) rS pS).rank := by
        rw [← Matrix.rank_neg (C_circS - T_pS), neg_sub]
        have hre : T_pS - C_circS =
            (Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) pS -
              Matrix.multilevelCirculant (fun _ : Fin 1 ↦ n) rS pS).reindex
              (e1Equiv n) (e1Equiv n) := by
          dsimp only [T_pS, C_circS]; rw [← reindex_sub_self]
        rw [hre, Matrix.reindex_apply, Matrix.rank_submatrix]
      have htoe_rank := Matrix.rank_multilevelToeplitz_sub_multilevelCirculant_le
        (n := fun _ : Fin 1 ↦ n) (fun _ ↦ hn1) hpS
      simp only [Fin.sum_univ_one, Fin.prod_univ_one] at htoe_rank
      have hr_simp : (2 * (rS 0 : ℝ) / (n : ℝ)) * (n : ℝ) = 2 * (rS 0 : ℝ) := by
        field_simp [hn_pos.ne']
      rw [hr_simp] at htoe_rank
      exact (Nat.cast_le.mpr hperm_rank).trans htoe_rank
    have hrK_le : (R_K.rank : ℝ) ≤ 2 * (rK 0 : ℝ) := by
      have hre : R_K =
          (Matrix.multilevelToeplitz (fun _ : Fin 1 ↦ n) pK -
            Matrix.multilevelCirculant (fun _ : Fin 1 ↦ n) rK pK).reindex
            (e1Equiv n) (e1Equiv n) := by
        dsimp only [R_K, T_pK, C_circK]; rw [← reindex_sub_self]
      rw [hre, Matrix.reindex_apply, Matrix.rank_submatrix]
      have htoe_rank := Matrix.rank_multilevelToeplitz_sub_multilevelCirculant_le
        (n := fun _ : Fin 1 ↦ n) (fun _ ↦ hn1) hpK
      simp only [Fin.sum_univ_one, Fin.prod_univ_one] at htoe_rank
      have hr_simp : (2 * (rK 0 : ℝ) / (n : ℝ)) * (n : ℝ) = 2 * (rK 0 : ℝ) := by
        field_simp [hn_pos.ne']
      rwa [hr_simp] at htoe_rank
    have hadd1 : ((R_S + R_K + R_cut).rank : ℝ) ≤
        (R_S.rank : ℝ) + (R_K.rank : ℝ) + (R_cut.rank : ℝ) := by
      exact_mod_cast (Matrix.rank_add_le _ _).trans
        (Nat.add_le_add_right (Matrix.rank_add_le R_S R_K) R_cut.rank)
    calc ((R_S + R_K + R_cut).rank : ℝ)
        ≤ (R_S.rank : ℝ) + (R_K.rank : ℝ) + (R_cut.rank : ℝ) := hadd1
      _ ≤ 2 * (rS 0 : ℝ) + 2 * (rK 0 : ℝ) + √ε * (n : ℝ) :=
          add_le_add (add_le_add hrS_le hrK_le) hR_cut
      _ = 2 * ((rK 0 + rS 0 : ℕ) : ℝ) + √ε * (n : ℝ) := by push_cast; ring
      _ ≤ ((m : ℝ) + 1)⁻¹ * (n : ℝ) + √ε * (n : ℝ) := add_le_add hrank_n le_rfl
      _ = (((m : ℝ) + 1)⁻¹ + √ε) * (n : ℝ) := by ring

/-- Asymptotic eigenvalue distribution of `(T_n(f_S))⁻¹ + 2 I_n + T_n(f_K)` on `symmPiBox 1` with
symbol `ω ↦ (f_S ω)⁻¹ + 2 + f_K ω`, without assuming Toeplitz commutativity. -/
theorem hasSymbolEigenvalueDist_inv_add_two_add_realToeplitzSymbol {fS fK : ℝ → ℝ}
    {mS MS : ℝ} (hmS : 0 < mS) (hmSK : mS ≤ MS)
    (hfS : IntegrableOn fS (Set.Icc (-Real.pi) Real.pi) volume)
    (hevenS : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS (-ω) = fS ω)
    (hbndS : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fS ω ∈ Set.Icc mS MS)
    (hfK : IntegrableOn fK (Set.Icc (-Real.pi) Real.pi) volume)
    (hevenK : ∀ ω ∈ Set.Icc (-Real.pi) Real.pi, fK (-ω) = fK ω) :
    Matrix.HasSymbolEigenvalueDist atTop id
      (fun n ↦ (((Matrix.realToeplitzSymbol n fS)⁻¹ + (2 : ℝ) • 1 +
          Matrix.realToeplitzSymbol n fK).map Complex.ofReal))
      (MeasureTheory.symmPiBox 1) (fun θ ↦ ((fS (θ 0))⁻¹ + 2 + fK (θ 0) : ℂ)) := by
  let B : ∀ n, Matrix (Fin n) (Fin n) ℝ := fun n ↦
    (Matrix.realToeplitzSymbol n fS)⁻¹ + (2 : ℝ) • 1 + Matrix.realToeplitzSymbol n fK
  have hB_herm (n : ℕ) : (B n).IsHermitian :=
    isHermitian_inv_add_two_add_realToeplitzSymbol n fK hmS hfS hbndS
  let fS_ext : ℝ → ℝ := fun ω ↦ if ω ∈ Set.Icc (-Real.pi) Real.pi then fS ω else 0
  let fK_ext : ℝ → ℝ := fun ω ↦ if ω ∈ Set.Icc (-Real.pi) Real.pi then fK ω else 0
  obtain ⟨_, hevenS_ext, hfS_ext_int⟩ := integrableOn_Icc_even_extend hfS hevenS
  obtain ⟨_, hevenK_ext, hfK_ext_int⟩ := integrableOn_Icc_even_extend hfK hevenK
  let gS : (Fin 1 → ℝ) → ℂ := fun θ ↦ (fS_ext (θ 0) : ℂ)
  let gK : (Fin 1 → ℝ) → ℂ := fun θ ↦ (fK_ext (θ 0) : ℂ)
  have hgS_int : IntegrableOn gS (MeasureTheory.symmPiBox 1) volume :=
    (integrableOn_symmPiBox_one_iff (fun ω ↦ (fS_ext ω : ℂ))).mpr hfS_ext_int.ofReal
  have hgK_int : IntegrableOn gK (MeasureTheory.symmPiBox 1) volume :=
    (integrableOn_symmPiBox_one_iff (fun ω ↦ (fK_ext ω : ℂ))).mpr hfK_ext_int.ofReal
  have hgS_real : ∀ θ ∈ MeasureTheory.symmPiBox 1, (gS θ).im = 0 := fun _ _ ↦ Complex.ofReal_im _
  have hgK_real : ∀ θ ∈ MeasureTheory.symmPiBox 1, (gK θ).im = 0 := fun _ _ ↦ Complex.ofReal_im _
  obtain ⟨rS, pS, hpS, hpS_tendsto⟩ :=
    MeasureTheory.exists_trigPoly_realValued_tendsto_L1 hgS_int hgS_real
  obtain ⟨rK, pK, hpK, hpK_tendsto⟩ :=
    MeasureTheory.exists_trigPoly_realValued_tendsto_L1 hgK_int hgK_real
  let pS1 : ℕ → ℝ → ℝ := fun m ω ↦ (pS m (fun _ ↦ ω)).re
  let pK1 : ℕ → ℝ → ℝ := fun m ω ↦ (pK m (fun _ ↦ ω)).re
  let pClamp : ℕ → ℝ → ℝ := fun m ω ↦ max mS (min MS (pS1 m ω))
  have hpS_eq (m : ℕ) (θ : Fin 1 → ℝ) : pS m θ = (pS1 m (θ 0) : ℂ) := by
    have hθ : (fun _ : Fin 1 ↦ θ 0) = θ := funext fun i ↦ by rw [Fin.eq_zero i]
    dsimp only [pS1]; rw [hθ]; exact Complex.ext rfl (by simp [(hpS m).2 θ])
  have hpK_eq (m : ℕ) (θ : Fin 1 → ℝ) : pK m θ = (pK1 m (θ 0) : ℂ) := by
    have hθ : (fun _ : Fin 1 ↦ θ 0) = θ := funext fun i ↦ by rw [Fin.eq_zero i]
    dsimp only [pK1]; rw [hθ]; exact Complex.ext rfl (by simp [(hpK m).2 θ])
  have hpClamp_mem (m : ℕ) (ω : ℝ) : pClamp m ω ∈ Set.Icc mS MS :=
    ⟨le_max_left _ _, max_le hmSK (min_le_left _ _)⟩
  have hpS1_cont (m : ℕ) : Continuous (pS1 m) :=
    Complex.continuous_re.comp ((hpS m).1.continuous.comp (continuous_pi fun _ ↦ continuous_id))
  have hpK1_cont (m : ℕ) : Continuous (pK1 m) :=
    Complex.continuous_re.comp ((hpK m).1.continuous.comp (continuous_pi fun _ ↦ continuous_id))
  have hpClamp_cont (m : ℕ) : Continuous (pClamp m) :=
    continuous_const.max (continuous_const.min (hpS1_cont m))
  have hpS_per (m : ℕ) (ω : ℝ) (k : ℤ) : pS1 m (ω + 2 * Real.pi * (k : ℝ)) = pS1 m ω := by
    dsimp only [pS1]
    have h := (hpS m).1.isPeriodPi2 (fun _ ↦ ω) (fun _ ↦ k)
    exact congrArg Complex.re h
  have hpK_per (m : ℕ) (ω : ℝ) (k : ℤ) : pK1 m (ω + 2 * Real.pi * (k : ℝ)) = pK1 m ω := by
    dsimp only [pK1]
    have h := (hpK m).1.isPeriodPi2 (fun _ ↦ ω) (fun _ ↦ k)
    exact congrArg Complex.re h
  let dm : ℕ → ℝ → ℝ := fun m ω ↦ (pClamp m ω)⁻¹ + 2 + pK1 m ω
  have hdm_cont (m : ℕ) : Continuous (dm m) :=
    (((hpClamp_cont m).inv₀ fun ω ↦ (hmS.trans_le (hpClamp_mem m ω).1).ne').add
      continuous_const).add (hpK1_cont m)
  have hdm_per (m : ℕ) (ω : ℝ) (k : ℤ) : dm m (ω + 2 * Real.pi * (k : ℝ)) = dm m ω := by
    have h1 : pClamp m (ω + 2 * Real.pi * (k : ℝ)) = pClamp m ω := by simp [pClamp, hpS_per m ω k]
    simp only [dm, h1, hpK_per m ω k]
  let B_ap : ℕ → ∀ n, Matrix (Fin n) (Fin n) ℂ := fun m ↦ approxB (dm m)
  let fm : ℕ → (Fin 1 → ℝ) → ℂ := fun m θ ↦ (dm m (θ 0) : ℂ)
  let f_sym : (Fin 1 → ℝ) → ℂ := fun θ ↦ ((fS (θ 0))⁻¹ + 2 + fK (θ 0) : ℂ)
  have hfm_cont (m : ℕ) : Continuous (fm m) :=
    Complex.continuous_ofReal.comp ((hdm_cont m).comp (continuous_apply 0))
  have hB_ap_herm (m n : ℕ) : (B_ap m n).IsHermitian := approxB_isHermitian (dm m) n
  have hB_ap_dist (m : ℕ) :
      Matrix.HasSymbolEigenvalueDist atTop id (B_ap m) (MeasureTheory.symmPiBox 1) (fm m) :=
    approxB_hasSymbolEigenvalueDist (hdm_cont m) (hdm_per m)
  have hf_sym_int : IntegrableOn f_sym (MeasureTheory.symmPiBox 1) volume := by
    have : IsFiniteMeasure (volume.restrict (Set.Icc (-Real.pi) Real.pi)) := ⟨by simp⟩
    have hSinv_int : IntegrableOn (fun ω ↦ (fS ω)⁻¹) (Set.Icc (-Real.pi) Real.pi) volume := by
      refine Integrable.of_bound
        hfS.aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable mS⁻¹ ?_
      refine ae_restrict_of_forall_mem measurableSet_Icc fun ω hω ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hmS.trans_le (hbndS ω hω).1))]
      exact inv_anti₀ hmS (hbndS ω hω).1
    have hsum_int : IntegrableOn (fun ω ↦ (fS ω)⁻¹ + 2 + fK ω)
        (Set.Icc (-Real.pi) Real.pi) volume :=
      (hSinv_int.add (integrableOn_const (C := (2 : ℝ)) (hs := measure_Icc_lt_top.ne))).add hfK
    refine (integrableOn_symmPiBox_one_iff (fun ω ↦ ((fS ω)⁻¹ + 2 + fK ω : ℂ))).mpr ?_
    exact hsum_int.ofReal.congr_fun (fun ω _ ↦ by push_cast; rfl) measurableSet_Icc
  have hfm_int (m : ℕ) : IntegrableOn (fm m) (MeasureTheory.symmPiBox 1) volume :=
    (hfm_cont m).continuousOn.integrableOn_compact (MeasureTheory.isCompact_symmPiBox 1)
  have hfm_L1_tend :
      Tendsto (fun m ↦ ∫ θ in MeasureTheory.symmPiBox 1, ‖fm m θ - f_sym θ‖) atTop (𝓝 0) := by
    have hzero : Tendsto (fun m ↦ mS⁻¹ ^ 2 *
        (∫ θ in MeasureTheory.symmPiBox 1, ‖gS θ - pS m θ‖) +
        ∫ θ in MeasureTheory.symmPiBox 1, ‖gK θ - pK m θ‖) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using (hpS_tendsto.const_mul (mS⁻¹ ^ 2)).add hpK_tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hpt : ∀ θ ∈ MeasureTheory.symmPiBox 1,
        ‖fm m θ - f_sym θ‖ ≤ mS⁻¹ ^ 2 * ‖gS θ - pS m θ‖ + ‖gK θ - pK m θ‖ := by
      intro θ hθ
      have hθ0 : θ 0 ∈ Set.Icc (-Real.pi) Real.pi := by
        simpa [MeasureTheory.mem_symmPiBox_iff] using hθ 0
      have hS_pos : 0 < fS (θ 0) := hmS.trans_le (hbndS (θ 0) hθ0).1
      have hc_pos : 0 < pClamp m (θ 0) := hmS.trans_le (hpClamp_mem m (θ 0)).1
      have hgS_val : gS θ = (fS (θ 0) : ℂ) := by dsimp only [gS, fS_ext]; split_ifs; rfl
      have hgK_val : gK θ = (fK (θ 0) : ℂ) := by dsimp only [gK, fK_ext]; split_ifs; rfl
      have hinv_diff : |(pClamp m (θ 0))⁻¹ - (fS (θ 0))⁻¹| ≤
          mS⁻¹ ^ 2 * |fS (θ 0) - pS1 m (θ 0)| := by
        rw [inv_sub_inv hc_pos.ne' hS_pos.ne', abs_div, abs_of_pos (mul_pos hc_pos hS_pos)]
        have hden : mS * mS ≤ pClamp m (θ 0) * fS (θ 0) :=
          mul_le_mul (hpClamp_mem m (θ 0)).1 (hbndS (θ 0) hθ0).1 hmS.le hc_pos.le
        have hdiv : |fS (θ 0) - pClamp m (θ 0)| / (pClamp m (θ 0) * fS (θ 0)) ≤
            |fS (θ 0) - pClamp m (θ 0)| / (mS * mS) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hmS hmS) hden
        refine hdiv.trans ?_
        rw [div_eq_inv_mul, ← sq, inv_pow]
        exact mul_le_mul_of_nonneg_left (abs_clamp_mem_sub_le (hbndS (θ 0) hθ0)) (by positivity)
      have hdiff_eq : fm m θ - f_sym θ =
          (((pClamp m (θ 0))⁻¹ - (fS (θ 0))⁻¹) + (pK1 m (θ 0) - fK (θ 0)) : ℝ) := by
        simp only [fm, dm, f_sym]; push_cast; ring
      rw [hdiff_eq, Complex.norm_real, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_
      have hnS : ‖gS θ - pS m θ‖ = |fS (θ 0) - pS1 m (θ 0)| := by
        rw [hgS_val, hpS_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hnK : ‖gK θ - pK m θ‖ = |pK1 m (θ 0) - fK (θ 0)| := by
        rw [hgK_val, hpK_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_sub_comm]
      rw [hnS, hnK]
      exact add_le_add hinv_diff le_rfl
    have h1_int : IntegrableOn (fun θ ↦ mS⁻¹ ^ 2 * ‖gS θ - pS m θ‖)
        (MeasureTheory.symmPiBox 1) volume :=
      (hgS_int.sub (hpS m).1.integrableOn_symmPiBox).norm.const_mul (mS⁻¹ ^ 2)
    have h2_int : IntegrableOn (fun θ ↦ ‖gK θ - pK m θ‖)
        (MeasureTheory.symmPiBox 1) volume :=
      (hgK_int.sub (hpK m).1.integrableOn_symmPiBox).norm
    have hmono := setIntegral_mono_on ((hfm_int m).sub hf_sym_int).norm (h1_int.add h2_int)
      (MeasureTheory.measurableSet_symmPiBox 1) hpt
    have hrhs_eq :
        ∫ θ in MeasureTheory.symmPiBox 1, (mS⁻¹ ^ 2 * ‖gS θ - pS m θ‖ + ‖gK θ - pK m θ‖) =
          mS⁻¹ ^ 2 * (∫ θ in MeasureTheory.symmPiBox 1, ‖gS θ - pS m θ‖) +
            ∫ θ in MeasureTheory.symmPiBox 1, ‖gK θ - pK m θ‖ := by
      rw [integral_add h1_int h2_int, integral_const_mul]
    exact hmono.trans_eq hrhs_eq
  have h_in_meas : TendstoInMeasure (volume.restrict (MeasureTheory.symmPiBox 1)) fm atTop f_sym :=
    tendstoInMeasure_of_L1_symmPiBox hf_sym_int hfm_int hfm_L1_tend
  have h_acs : Matrix.IsApproxClassOfSeq atTop id B_ap (fun n ↦ (B n).map Complex.ofReal) := by
    let errS (m : ℕ) : ℝ := ∫ θ in MeasureTheory.symmPiBox 1, ‖gS θ - pS m θ‖
    let errK (m : ℕ) : ℝ := ∫ θ in MeasureTheory.symmPiBox 1, ‖gK θ - pK m θ‖
    let ε : ℕ → ℝ := fun m ↦
      mS⁻¹ ^ 2 * ((2 * Real.pi)⁻¹ * errS m + (m + 1 : ℝ)⁻¹ + (2 * Real.pi)⁻¹ * errS m) +
        (2 * Real.pi)⁻¹ * errK m
    have hε_tend : Tendsto ε atTop (𝓝 0) := by
      have ht3 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0))
      simpa [ε] using
        (((((hpS_tendsto.const_mul _).add ht3).add (hpS_tendsto.const_mul _)).const_mul _).add
          (hpK_tendsto.const_mul _))
    let c (m : ℕ) : ℝ := ((m : ℝ) + 1)⁻¹ + √(ε m)
    let ω (m : ℕ) : ℝ := √(ε m)
    have hsqrt_tend : Tendsto ω atTop (𝓝 0) := by
      simpa only [ω, Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.continuousAt.tendsto.comp hε_tend)
    have hc_tend : Tendsto c atTop (𝓝 0) := by
      have ht3 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0))
      simpa [c] using ht3.add hsqrt_tend
    refine ⟨c, ω, hc_tend, hsqrt_tend, fun m ↦ ?_⟩
    rw [eventually_atTop]
    exact inv_approx_one_step hmS hmSK hfS hevenS hbndS hfK hevenK
      (hpS m).1 (hpS m).2 (hpK m).1 (hpK m).2 m
  have hB_map_herm (n : ℕ) : ((B n).map Complex.ofReal).IsHermitian := by
    ext i j
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) (hB_herm n).eq
    simpa [Matrix.conjTranspose_apply] using congrArg Complex.ofReal hij
  exact Matrix.hasSymbolEigenvalueDist_of_isApproxClassOfSeq_hermitian
    (eventually_ge_atTop 1) (MeasureTheory.symmPiBox_pos_ne_top 1).1
    (MeasureTheory.symmPiBox_pos_ne_top 1).2 hf_sym_int.aestronglyMeasurable
    (fun m ↦ (hfm_int m).aestronglyMeasurable) h_in_meas h_acs hB_map_herm hB_ap_herm hB_ap_dist

end Papers.arxiv_2104_06355

end
