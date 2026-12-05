module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongfang Xu, Vahid Jamali, Xianghao Yu,
   Derrick Wing Kwan Ng, Robert Schober, "Optimal Resource Allocation Design for Large
   IRS-Assisted SWIPT Systems: A Scalable Optimization Framework", arXiv:2104.03346 (v1),
   https://arxiv.org/abs/2104.03346. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03346.MatrixBounds

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Problem Transformation and Big-M Equivalence (`(prob1) ↔ (prob2)`)

Formalization of Section IV-A (`Large_IRS_SWIPT.tex:356-417`, Eqs. (19)–(27)) of
*Optimal Resource Allocation Design for Large IRS-Assisted SWIPT Systems: A Scalable Optimization
Framework* (`arXiv:2104.03346v1`):

- **Big-M bilinear product equivalence (`C6a`–`C6d`)**: `c6_mem_Icc`, `c6_iff_eq_mul_of_isBinary`,
  `c6_isBinary_of_isBinary`.
- **Big-M PSD matrix-scalar bounds and equivalence (`C7a`–`C7d`, `C8a`–`C8d`)**:
  `psd_bigM_iff_smul_of_isBinary`, `c7_iff_smul_of_isBinary`, `c8_iff_smul_of_isBinary`,
  `c7_implies_bounds`, `c8_implies_bounds`, and `prob3RelaxedFeasible_bounds`.
- **Rank-one PSD factorization**: `rank_outerProd_le_one`, `rank_outerProd_eq_one_iff`,
  `exists_outerProd_eq_of_posSemidef_rank_le_one`.
- **Constraint and objective equivalences (`C1 ↔ Ĉ1`, `C2 ↔ Ĉ2`, `(T+1)^2` scaling)**:
  `quadForm_effectiveChannel_eq_sum`, `liftPolicy`, `prob2Obj_liftPolicy`, `prob1_to_prob2`,
  `prob2_to_prob1`, `Prob1BoxFeasible`, `prob1BoxFeasible_of_prob1Obj_le`, `IsProb1BoxOptimal`,
  `IsProb1Optimal`, `IsProb2Optimal`, `prob1Box_optimal_iff_prob2_optimal`,
  `prob1_optimal_iff_prob2_optimal`, and `prob2_optimal_iff_exists_prob1_optimal`.
-/

public section

namespace Papers.arxiv_2104_03346

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

/-! ## Big-M Binary Product Constraints `C6` (Eqs. (19)–(20)) -/

/-- Every feasible `C6` tuple satisfies `0 ≤ β_{s,t,p,q} ≤ 1`, even without binary `b`. -/
theorem c6_mem_Icc {ιS ιT : Type*} {b : ιS → Option ιT → ℝ}
    {beta : ιS → Option ιT → ιS → Option ιT → ℝ} (hC6 : C6 b beta)
    (s : ιS) (t : Option ιT) (p : ιS) (q : Option ιT) :
    0 ≤ beta s t p q ∧ beta s t p q ≤ 1 := by
  rw [c6_iff] at hC6
  have h := hC6 s t p q
  rw [Optimization.isMcCormickBound_iff] at h
  exact ⟨h.1.2.2.2, h.2⟩

/-- Exact big-M equivalence `C6 b beta ↔ ∀ s t p q, beta s t p q = b s t * b p q` when `b` is
binary (`C4`, Eqs. (19)–(20)). -/
theorem c6_iff_eq_mul_of_isBinary {ιS ιT : Type*}
    {b : ιS → Option ιT → ℝ} (hb : ∀ s t, Optimization.IsBinary (b s t))
    (beta : ιS → Option ιT → ιS → Option ιT → ℝ) :
    C6 b beta ↔ ∀ s t p q, beta s t p q = b s t * b p q := by
  rw [c6_iff]
  refine ⟨fun h s t p q ↦ (Optimization.isMcCormickBound_iff_eq_mul_of_isBinary
      (hb p q).nonneg (hb p q).le_one (hb s t)).mp (h s t p q).1,
    fun h s t p q ↦ ⟨(Optimization.isMcCormickBound_iff_eq_mul_of_isBinary
      (hb p q).nonneg (hb p q).le_one (hb s t)).mpr (h s t p q),
      by rw [h s t p q]; exact ((hb s t).mul (hb p q)).le_one⟩⟩

/-- When `b` is binary and `C6 b beta` holds, every `beta s t p q` is binary. -/
theorem c6_isBinary_of_isBinary {ιS ιT : Type*}
    {b : ιS → Option ιT → ℝ} {beta : ιS → Option ιT → ιS → Option ιT → ℝ}
    (hb : ∀ s t, Optimization.IsBinary (b s t)) (hC6 : C6 b beta) :
    ∀ s t p q, Optimization.IsBinary (beta s t p q) := by
  have heq := (c6_iff_eq_mul_of_isBinary hb beta).mp hC6
  intro s t p q; rw [heq s t p q]; exact (hb s t).mul (hb p q)

/-! ## Big-M PSD Matrix-Scalar Constraints `C7` and `C8` (Eqs. (21)–(24)) -/

/-- Exact big-M matrix-scalar equivalence: when `β ∈ {0, 1}` and `0 ⪯ M ⪯ P^{max} I`, the four
big-M PSD inequalities hold if and only if `M̂ = β M`. -/
theorem psd_bigM_iff_smul_of_isBinary {ιA : Type*} [Finite ιA] [DecidableEq ιA]
    {pMax β : ℝ} {M M_hat : Matrix ιA ιA ℂ}
    (hβ : Optimization.IsBinary β)
    (hM0 : M.PosSemidef)
    (hMpMax : (((pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - M).PosSemidef) :
    ((((β * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - M_hat).PosSemidef ∧
     (M_hat - (M - (((1 - β) * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ))).PosSemidef ∧
     (M - M_hat).PosSemidef ∧
     M_hat.PosSemidef) ↔
      M_hat = (β : ℂ) • M := by
  rcases hβ with rfl | rfl
  · constructor
    · rintro ⟨h1, _, _, h4⟩
      have hneg : (-M_hat).PosSemidef := by
        simpa only [zero_mul, Complex.ofReal_zero, zero_smul, zero_sub] using h1
      rw [Complex.ofReal_zero, zero_smul]
      exact eq_zero_of_posSemidef_of_neg_posSemidef h4 hneg
    · rintro rfl
      simp only [zero_mul, Complex.ofReal_zero, zero_smul, sub_zero, sub_self, one_mul, zero_sub]
      exact ⟨Matrix.PosSemidef.zero, by simpa only [neg_sub] using hMpMax,
        hM0, Matrix.PosSemidef.zero⟩
  · constructor
    · rintro ⟨_, h2, h3, _⟩
      have hneg : (-(M - M_hat)).PosSemidef := by
        have heq : M_hat - (M - (((1 - 1) * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ)) =
            -(M - M_hat) := by simp [neg_sub]
        simpa only [heq] using h2
      rw [Complex.ofReal_one, one_smul]
      exact (sub_eq_zero.mp (eq_zero_of_posSemidef_of_neg_posSemidef h3 hneg)).symm
    · rintro rfl
      simp only [one_mul, sub_self, zero_mul, Complex.ofReal_zero, zero_smul, sub_zero,
        Complex.ofReal_one, one_smul]
      exact ⟨hMpMax, Matrix.PosSemidef.zero, Matrix.PosSemidef.zero, hM0⟩

/-- Exact equivalence for big-M constraints `C7a`–`C7d` (Eqs. (21)–(22)) when `β` is binary and
`0 ⪯ W_k ⪯ P^{max} I`. -/
theorem c7_iff_smul_of_isBinary {ιA ιI ιS ιT : Type*} [Finite ιA] [DecidableEq ιA]
    {pMax : ℝ} {W : ιI → Matrix ιA ιA ℂ}
    {W_hat : ιI → ιS → Option ιT → ιS → Option ιT → Matrix ιA ιA ℂ}
    {beta : ιS → Option ιT → ιS → Option ιT → ℝ}
    (hbeta : ∀ s t p q, Optimization.IsBinary (beta s t p q))
    (hW0 : ∀ k, (W k).PosSemidef)
    (hWpMax : ∀ k, (((pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - W k).PosSemidef) :
    C7 pMax W W_hat beta ↔ ∀ k s t p q, W_hat k s t p q = (beta s t p q : ℂ) • W k := by
  rw [c7_iff]
  exact forall₅_congr fun k s t p q ↦
    psd_bigM_iff_smul_of_isBinary (hbeta s t p q) (hW0 k) (hWpMax k)

/-- Exact equivalence for big-M constraints `C8a`–`C8d` (Eqs. (23)–(24)) when `β` is binary and
`0 ⪯ V ⪯ P^{max} I`. -/
theorem c8_iff_smul_of_isBinary {ιA ιS ιT : Type*} [Finite ιA] [DecidableEq ιA]
    {pMax : ℝ} {V : Matrix ιA ιA ℂ}
    {V_hat : ιS → Option ιT → ιS → Option ιT → Matrix ιA ιA ℂ}
    {beta : ιS → Option ιT → ιS → Option ιT → ℝ}
    (hbeta : ∀ s t p q, Optimization.IsBinary (beta s t p q))
    (hV0 : V.PosSemidef)
    (hVpMax : (((pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - V).PosSemidef) :
    C8 pMax V V_hat beta ↔ ∀ s t p q, V_hat s t p q = (beta s t p q : ℂ) • V := by
  rw [c8_iff]
  exact forall₄_congr fun s t p q ↦
    psd_bigM_iff_smul_of_isBinary (hbeta s t p q) hV0 hVpMax

/-- Under `Nonempty ιS`, `C7` implies `0 ⪯ W_k ⪯ P^{max} I` and `0 ⪯ Ŵ_{k,s,t,p,q} ⪯ P^{max} I`.
-/
theorem c7_implies_bounds {ιA ιI ιS ιT : Type*} [DecidableEq ιA] [Nonempty ιS]
    {pMax : ℝ} {W : ιI → Matrix ιA ιA ℂ}
    {W_hat : ιI → ιS → Option ιT → ιS → Option ιT → Matrix ιA ιA ℂ}
    {beta : ιS → Option ιT → ιS → Option ιT → ℝ}
    (hC7 : C7 pMax W W_hat beta) :
    (∀ k, (W k).PosSemidef ∧ (((pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - W k).PosSemidef) ∧
    (∀ k s t p q, (W_hat k s t p q).PosSemidef ∧
      (((pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - W_hat k s t p q).PosSemidef) := by
  rw [c7_iff] at hC7
  let s₀ : ιS := Classical.arbitrary ιS
  refine ⟨fun k ↦ ?_, fun k s t p q ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hC7 k s₀ none s₀ none
    obtain ⟨hW0, hWp, _⟩ := psd_bigM_bounds h1 h2 h3 h4
    exact ⟨hW0, hWp⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hC7 k s t p q
    obtain ⟨_, _, hWhatp⟩ := psd_bigM_bounds h1 h2 h3 h4
    exact ⟨h4, hWhatp⟩

/-- Under `Nonempty ιS`, `C8` implies `0 ⪯ V ⪯ P^{max} I` and `0 ⪯ V̂_{s,t,p,q} ⪯ P^{max} I`. -/
theorem c8_implies_bounds {ιA ιS ιT : Type*} [DecidableEq ιA] [Nonempty ιS]
    {pMax : ℝ} {V : Matrix ιA ιA ℂ}
    {V_hat : ιS → Option ιT → ιS → Option ιT → Matrix ιA ιA ℂ}
    {beta : ιS → Option ιT → ιS → Option ιT → ℝ}
    (hC8 : C8 pMax V V_hat beta) :
    V.PosSemidef ∧ (((pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - V).PosSemidef ∧
    (∀ s t p q, (V_hat s t p q).PosSemidef ∧
      (((pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - V_hat s t p q).PosSemidef) := by
  rw [c8_iff] at hC8
  let s₀ : ιS := Classical.arbitrary ιS
  obtain ⟨h1, h2, h3, h4⟩ := hC8 s₀ none s₀ none
  obtain ⟨hV0, hVp, _⟩ := psd_bigM_bounds h1 h2 h3 h4
  refine ⟨hV0, hVp, fun s t p q ↦ ?_⟩
  obtain ⟨h1', h2', h3', h4'⟩ := hC8 s t p q
  obtain ⟨_, _, hVhatp⟩ := psd_bigM_bounds h1' h2' h3' h4'
  exact ⟨h4', hVhatp⟩

private theorem nonempty_of_sum_option_eq_one {ιS ιT : Type*} [Fintype ιS]
    {b : ιS → Option ιT → ℝ} (hb : ∀ t : Option ιT, ∑ s : ιS, b s t = 1) : Nonempty ιS := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 := hb none
  simp at h0

/-- Any `Prob3RelaxedFeasible` allocation automatically satisfies `0 ⪯ W_k, Ŵ, V, V̂ ⪯ P^{max} I`.
-/
theorem prob3RelaxedFeasible_bounds {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {x : LiftedAllocation ιA ιI ιS ιT}
    (hx : Prob3RelaxedFeasible P x) :
    (∀ k, (x.W k).PosSemidef ∧
      (((P.pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - x.W k).PosSemidef) ∧
    (∀ k s t p q, (x.W_hat k s t p q).PosSemidef ∧
      (((P.pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - x.W_hat k s t p q).PosSemidef) ∧
    (x.V.PosSemidef ∧ (((P.pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - x.V).PosSemidef) ∧
    (∀ s t p q, (x.V_hat s t p q).PosSemidef ∧
      (((P.pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - x.V_hat s t p q).PosSemidef) := by
  rw [prob3RelaxedFeasible_iff] at hx
  have : Nonempty ιS := nonempty_of_sum_option_eq_one hx.2.2.2.2.2.1
  obtain ⟨hW, hWhat⟩ := c7_implies_bounds hx.2.2.2.2.2.2.2.1
  obtain ⟨hV0, hVp, hVhat⟩ := c8_implies_bounds hx.2.2.2.2.2.2.2.2
  exact ⟨hW, hWhat, ⟨hV0, hVp⟩, hVhat⟩

/-! ## Rank-One PSD Factorization -/

/-- Every outer product `w w^H` has rank at most `1`. -/
theorem rank_outerProd_le_one {ιA : Type*} [Fintype ιA] (w : EuclideanSpace ℂ ιA) :
    (outerProd w).rank ≤ 1 := by
  rw [outerProd_def]
  exact Matrix.rank_vecMulVec_le w.ofLp (star w.ofLp)

/-- `outerProd w` has rank `1` if and only if `w ≠ 0`. -/
theorem rank_outerProd_eq_one_iff {ιA : Type*} [Fintype ιA] (w : EuclideanSpace ℂ ιA) :
    (outerProd w).rank = 1 ↔ w ≠ 0 := by
  classical
  constructor
  · intro hrank hw
    have hzero : outerProd w = 0 := by
      rw [hw]
      ext i j
      simp [outerProd_apply]
    rw [hzero, Matrix.rank_zero] at hrank
    omega
  · intro hw
    have hle : (outerProd w).rank ≤ 1 := rank_outerProd_le_one w
    have hne0 : (outerProd w).rank ≠ 0 := by
      intro hr0
      have hH : (outerProd w).IsHermitian := isHermitian_outerProd w
      rw [hH.rank_eq_card_non_zero_eigs, Fintype.card_eq_zero_iff] at hr0
      have heig0 : hH.eigenvalues = 0 := by
        ext i
        by_contra hi
        exact IsEmpty.false (⟨i, hi⟩ : {j // hH.eigenvalues j ≠ 0})
      have hmat0 : outerProd w = 0 := hH.eigenvalues_eq_zero_iff.mp heig0
      have htr := trace_outerProd_re w
      rw [hmat0, Matrix.trace_zero, Complex.zero_re] at htr
      exact hw (norm_eq_zero.mp (sq_eq_zero_iff.mp htr.symm))
    omega

/-- Any positive semidefinite matrix `W` of rank at most `1` factors as `W = w w^H` for some
`w : EuclideanSpace ℂ ιA`. -/
theorem exists_outerProd_eq_of_posSemidef_rank_le_one {ιA : Type*} [Fintype ιA]
    {W : Matrix ιA ιA ℂ} (hW : W.PosSemidef) (hrank : W.rank ≤ 1) :
    ∃ w : EuclideanSpace ℂ ιA, W = outerProd w := by
  classical
  let hH : W.IsHermitian := hW.isHermitian
  by_cases hex : ∃ i₀ : ιA, hH.eigenvalues i₀ ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hex
    have hcard : Fintype.card {i : ιA // hH.eigenvalues i ≠ 0} ≤ 1 := by
      simpa only [← hH.rank_eq_card_non_zero_eigs] using hrank
    have : Subsingleton {i : ιA // hH.eigenvalues i ≠ 0} :=
      Fintype.card_le_one_iff_subsingleton.mp hcard
    have heig_zero : ∀ a : ιA, a ≠ i₀ → hH.eigenvalues a = 0 := by
      intro a ha
      by_contra hne
      have hsub := Subsingleton.elim (⟨a, hne⟩ : {i : ιA // hH.eigenvalues i ≠ 0}) ⟨i₀, hi₀⟩
      exact ha (Subtype.mk.inj hsub)
    let lam : ℝ := hH.eigenvalues i₀
    have hlam : 0 ≤ lam := hW.eigenvalues_nonneg i₀
    let v : EuclideanSpace ℂ ιA := hH.eigenvectorBasis i₀
    let w : EuclideanSpace ℂ ιA := (Real.sqrt lam : ℂ) • v
    refine ⟨w, ?_⟩
    ext i j
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hWij : W i j =
        ∑ a : ιA, (hH.eigenvectorUnitary : Matrix ιA ιA ℂ) i a *
          (hH.eigenvalues a : ℂ) * conj ((hH.eigenvectorUnitary : Matrix ιA ιA ℂ) j a) := by
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Matrix.star_apply, Complex.star_def, Function.comp_apply]
      rfl
    rw [hWij, Finset.sum_eq_single i₀]
    · simp only [outerProd_apply, w, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, map_mul,
        Complex.conj_ofReal, hH.eigenvectorUnitary_apply]
      have hsq : (Real.sqrt lam : ℂ) * (Real.sqrt lam : ℂ) = (lam : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hlam]
      calc (v.ofLp i) * (lam : ℂ) * conj (v.ofLp j)
          = (v.ofLp i) * ((Real.sqrt lam : ℂ) * (Real.sqrt lam : ℂ)) * conj (v.ofLp j) := by
            rw [hsq]
        _ = ((Real.sqrt lam : ℂ) * v.ofLp i) * ((Real.sqrt lam : ℂ) * conj (v.ofLp j)) := by
            ring
    · intro a _ ha; simp [heig_zero a ha]
    · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
  · push Not at hex
    have hW0 : W = 0 := hH.eigenvalues_eq_zero_iff.mp (funext hex)
    refine ⟨0, ?_⟩
    rw [hW0]; ext i j; simp [outerProd_apply]

/-! ## Channel Expansion and Equivalence of `C1 ↔ Ĉ1`, `C2 ↔ Ĉ2` -/

private lemma quadForm_sum_left {ιA ιK : Type*} [Fintype ιA]
    (s : Finset ιK) (f : ιK → EuclideanSpace ℂ ιA)
    (h₂ : EuclideanSpace ℂ ιA) (M : Matrix ιA ιA ℂ) :
    quadForm (∑ k ∈ s, f k) h₂ M = ∑ k ∈ s, quadForm (f k) h₂ M := by
  simp only [quadForm_def, WithLp.ofLp_sum, star_sum, sum_dotProduct]

private lemma quadForm_sum_right {ιA ιK : Type*} [Fintype ιA]
    (h₁ : EuclideanSpace ℂ ιA) (s : Finset ιK) (f : ιK → EuclideanSpace ℂ ιA)
    (M : Matrix ιA ιA ℂ) :
    quadForm h₁ (∑ k ∈ s, f k) M = ∑ k ∈ s, quadForm h₁ (f k) M := by
  simp only [quadForm_def, WithLp.ofLp_sum, Matrix.mulVec_sum, dotProduct_sum]

private lemma quadForm_smul_left {ιA : Type*} [Fintype ιA]
    (c : ℂ) (h₁ h₂ : EuclideanSpace ℂ ιA) (M : Matrix ιA ιA ℂ) :
    quadForm (c • h₁) h₂ M = conj c * quadForm h₁ h₂ M := by
  simp only [quadForm_def, WithLp.ofLp_smul, star_smul, smul_dotProduct, smul_eq_mul,
    Complex.star_def]

private lemma quadForm_smul_right {ιA : Type*} [Fintype ιA]
    (c : ℂ) (h₁ h₂ : EuclideanSpace ℂ ιA) (M : Matrix ιA ιA ℂ) :
    quadForm h₁ (c • h₂) M = c * quadForm h₁ h₂ M := by
  simp only [quadForm_def, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Expanding the effective channel `effectiveChannel h b` in `quadForm`. -/
theorem quadForm_effectiveChannel_eq_sum {ιA ιS ιT : Type*}
    [Fintype ιA] [Fintype ιS] [Fintype ιT]
    (h : ιS → Option ιT → EuclideanSpace ℂ ιA) (b : ιS → Option ιT → ℝ)
    (M : Matrix ιA ιA ℂ) :
    quadForm (effectiveChannel h b) (effectiveChannel h b) M =
      ∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
        ((b s t * b p q : ℝ) : ℂ) * quadForm (h s t) (h p q) M := by
  rw [effectiveChannel_def, quadForm_sum_left]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [quadForm_sum_left]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [quadForm_sum_right]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [quadForm_sum_right]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [quadForm_smul_left, quadForm_smul_right, Complex.conj_ofReal]; push_cast; ring

private lemma sum_channelTraceTerm_smul_eq {ιA ιS ιT : Type*}
    [Fintype ιA] [Fintype ιS] [Fintype ιT]
    (h : ιS → Option ιT → EuclideanSpace ℂ ιA) (b : ιS → Option ιT → ℝ)
    (M : Matrix ιA ιA ℂ) :
    (∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
      channelTraceTerm (h s t) (h p q) (((b s t * b p q : ℝ) : ℂ) • M)) =
      (quadForm (effectiveChannel h b) (effectiveChannel h b) M).re := by
  simp only [channelTraceTerm_eq_quadForm_re, quadForm_ofReal_smul]
  simp_rw [← Complex.re_sum]
  rw [quadForm_effectiveChannel_eq_sum]

private lemma c1Hat_iff_sinr_of_eq {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {x : LiftedAllocation ιA ιI ιS ιT}
    {w : ιI → EuclideanSpace ℂ ιA}
    (hsinr : ∀ k, 0 < P.sinrReq k) (hnoise : ∀ k, 0 < P.noiseVar k)
    (hV : x.V.PosSemidef)
    (hWhat : ∀ k s t p q, x.W_hat k s t p q = ((x.b s t * x.b p q : ℝ) : ℂ) • outerProd (w k))
    (hVhat : ∀ s t p q, x.V_hat s t p q = ((x.b s t * x.b p q : ℝ) : ℂ) • x.V) :
    C1Hat P x ↔ ∀ k, P.sinrReq k ≤ irSinr P w x.V x.b k := by
  rw [c1Hat_iff]
  refine forall_congr' fun k ↦ ?_
  have h1 :
      (∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
        channelTraceTerm (P.hI k s t) (P.hI k p q) (x.W_hat k s t p q)) =
        ‖inner ℂ (effectiveChannel (P.hI k) x.b) (w k)‖ ^ 2 := by
    simp_rw [hWhat]
    rw [sum_channelTraceTerm_smul_eq, quadForm_outerProd_re]
  have h2 :
      (∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
        channelTraceTerm (P.hI k s t) (P.hI k p q)
          ((∑ r ∈ Finset.univ.erase k, x.W_hat r s t p q) + x.V_hat s t p q)) =
        (∑ r ∈ Finset.univ.erase k, ‖inner ℂ (effectiveChannel (P.hI k) x.b) (w r)‖ ^ 2) +
          (quadForm (effectiveChannel (P.hI k) x.b)
            (effectiveChannel (P.hI k) x.b) x.V).re := by
    have hmat : ∀ s t p q,
        (∑ r ∈ Finset.univ.erase k, x.W_hat r s t p q) + x.V_hat s t p q =
          ((x.b s t * x.b p q : ℝ) : ℂ) •
            ((∑ r ∈ Finset.univ.erase k, outerProd (w r)) + x.V) := by
      intro s t p q; simp_rw [hWhat, hVhat, ← Finset.smul_sum, ← smul_add]
    simp_rw [hmat]
    rw [sum_channelTraceTerm_smul_eq, quadForm_add, quadForm_sum_right_matrix, Complex.add_re,
      Complex.re_sum]
    simp_rw [quadForm_outerProd_re]
  rw [h1, h2, irSinr_def]
  set A : ℝ := ‖inner ℂ (effectiveChannel (P.hI k) x.b) (w k)‖ ^ 2
  set B : ℝ :=
    (∑ r ∈ Finset.univ.erase k, ‖inner ℂ (effectiveChannel (P.hI k) x.b) (w r)‖ ^ 2) +
      (quadForm (effectiveChannel (P.hI k) x.b) (effectiveChannel (P.hI k) x.b) x.V).re
  have hB0 : 0 ≤ B :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (quadForm_self_re_nonneg _ hV)
  have hden : 0 < B + P.noiseVar k := add_pos_of_nonneg_of_pos hB0 (hnoise k)
  have hk : 0 < P.sinrReq k := hsinr k
  rw [le_div_iff₀ hden]
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h hk.le
    have heq : P.sinrReq k * ((1 / P.sinrReq k) * A - B) = A - P.sinrReq k * B := by
      field_simp [hk.ne']
    linarith
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h (one_div_nonneg.mpr hk.le)
    have heq : (1 / P.sinrReq k) * (P.sinrReq k * (B + P.noiseVar k)) = B + P.noiseVar k := by
      field_simp [hk.ne']
    linarith

private lemma liftedErPower_eq_erReceivedPower_of_eq {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {x : LiftedAllocation ιA ιI ιS ιT}
    {w : ιI → EuclideanSpace ℂ ιA}
    (hWhat : ∀ k s t p q, x.W_hat k s t p q = ((x.b s t * x.b p q : ℝ) : ℂ) • outerProd (w k))
    (hVhat : ∀ s t p q, x.V_hat s t p q = ((x.b s t * x.b p q : ℝ) : ℂ) • x.V)
    (j : ιE) :
    liftedErPower P x j = erReceivedPower P w x.V x.b j := by
  rw [liftedErPower_def, erReceivedPower_def]
  have hmat : ∀ s t p q,
      (∑ k : ιI, x.W_hat k s t p q) + x.V_hat s t p q =
        ((x.b s t * x.b p q : ℝ) : ℂ) • ((∑ k : ιI, outerProd (w k)) + x.V) := by
    intro s t p q; simp_rw [hWhat, hVhat, ← Finset.smul_sum, ← smul_add]
  simp_rw [hmat]
  rw [sum_channelTraceTerm_smul_eq, quadForm_add, quadForm_sum_right_matrix, Complex.add_re,
    Complex.re_sum]
  simp_rw [quadForm_outerProd_re]

private lemma c2Hat_iff_eh_of_eq {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {x : LiftedAllocation ιA ιI ιS ιT}
    {w : ιI → EuclideanSpace ℂ ιA}
    (hmax : ∀ j, 0 < (P.ehCircuit j).maxPower)
    (heh : ∀ j, 0 ≤ P.ehReq j ∧ P.ehReq j < (P.ehCircuit j).maxPower)
    (hWhat : ∀ k s t p q, x.W_hat k s t p q = ((x.b s t * x.b p q : ℝ) : ℂ) • outerProd (w k))
    (hVhat : ∀ s t p q, x.V_hat s t p q = ((x.b s t * x.b p q : ℝ) : ℂ) • x.V) :
    C2Hat P x ↔
      ∀ j, P.ehReq j ≤ (P.ehCircuit j).harvestedPower (erReceivedPower P w x.V x.b j) := by
  rw [c2Hat_iff]
  refine forall_congr' fun j ↦ ?_
  rw [liftedErPower_eq_erReceivedPower_of_eq hWhat hVhat j]
  exact ((P.ehCircuit j).harvestedPower_ge_iff_exp_le (hmax j) (heh j).1 (heh j).2 _).symm

/-! ## Canonical Lifting, Objective Scaling, and `(prob1) ↔ (prob2)` Equivalence -/

/-- Canonical lift of a `(prob1)` policy `(w, V, b)` into a `LiftedAllocation` for `(prob2)`. -/
noncomputable def liftPolicy {ιA ιI ιS ιT : Type*}
    (w : ιI → EuclideanSpace ℂ ιA) (V : Matrix ιA ιA ℂ) (b : ιS → Option ιT → ℝ) :
    LiftedAllocation ιA ιI ιS ιT where
  W k := outerProd (w k)
  W_hat k s t p q := ((b s t * b p q : ℝ) : ℂ) • outerProd (w k)
  V := V
  V_hat s t p q := ((b s t * b p q : ℝ) : ℂ) • V
  b := b
  beta s t p q := b s t * b p q

@[simp] lemma liftPolicy_W {ιA ιI ιS ιT : Type*}
    (w : ιI → EuclideanSpace ℂ ιA) (V : Matrix ιA ιA ℂ) (b : ιS → Option ιT → ℝ) (k : ιI) :
    (liftPolicy w V b).W k = outerProd (w k) := by rfl

@[simp] lemma liftPolicy_W_hat {ιA ιI ιS ιT : Type*}
    (w : ιI → EuclideanSpace ℂ ιA) (V : Matrix ιA ιA ℂ) (b : ιS → Option ιT → ℝ)
    (k : ιI) (s : ιS) (t : Option ιT) (p : ιS) (q : Option ιT) :
    (liftPolicy w V b).W_hat k s t p q = ((b s t * b p q : ℝ) : ℂ) • outerProd (w k) := by rfl

@[simp] lemma liftPolicy_V {ιA ιI ιS ιT : Type*}
    (w : ιI → EuclideanSpace ℂ ιA) (V : Matrix ιA ιA ℂ) (b : ιS → Option ιT → ℝ) :
    (liftPolicy w V b).V = V := by rfl

@[simp] lemma liftPolicy_V_hat {ιA ιI ιS ιT : Type*}
    (w : ιI → EuclideanSpace ℂ ιA) (V : Matrix ιA ιA ℂ) (b : ιS → Option ιT → ℝ)
    (s : ιS) (t : Option ιT) (p : ιS) (q : Option ιT) :
    (liftPolicy w V b).V_hat s t p q = ((b s t * b p q : ℝ) : ℂ) • V := by rfl

@[simp] lemma liftPolicy_b {ιA ιI ιS ιT : Type*}
    (w : ιI → EuclideanSpace ℂ ιA) (V : Matrix ιA ιA ℂ) (b : ιS → Option ιT → ℝ)
    (s : ιS) (t : Option ιT) :
    (liftPolicy w V b).b s t = b s t := by rfl

@[simp] lemma liftPolicy_beta {ιA ιI ιS ιT : Type*}
    (w : ιI → EuclideanSpace ℂ ιA) (V : Matrix ιA ιA ℂ) (b : ιS → Option ιT → ℝ)
    (s : ιS) (t : Option ιT) (p : ιS) (q : Option ιT) :
    (liftPolicy w V b).beta s t p q = b s t * b p q := by rfl

private lemma sum_sum_b_eq_card {ιS ιT : Type*} [Fintype ιS] [Fintype ιT]
    {b : ιS → Option ιT → ℝ} (hb : ∀ t : Option ιT, ∑ s : ιS, b s t = 1) :
    ∑ s : ιS, ∑ t : Option ιT, b s t = (Fintype.card ιT + 1 : ℝ) := by
  rw [Finset.sum_comm]; simp_rw [hb]; simp [Fintype.card_option]

/-- Objective scaling `(T + 1)^2` under `liftPolicy` whenever `∑_s b_{s,t} = 1` for all
`t ∈ T̂`. -/
theorem prob2Obj_liftPolicy {ιA ιI ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT]
    (w : ιI → EuclideanSpace ℂ ιA) (V : Matrix ιA ιA ℂ) {b : ιS → Option ιT → ℝ}
    (hb : ∀ t : Option ιT, ∑ s : ιS, b s t = 1) :
    prob2Obj (liftPolicy w V b) = ((Fintype.card ιT + 1 : ℝ) ^ 2) * prob1Obj w V := by
  rw [prob2Obj_def, prob1Obj_def]
  have htr : (((∑ k : ιI, outerProd (w k)) + V).trace).re =
      (∑ k : ιI, ‖w k‖ ^ 2) + (V.trace).re := by
    rw [Matrix.trace_add, Matrix.trace_sum, Complex.add_re, Complex.re_sum]
    simp_rw [trace_outerProd_re]
  have hterm : ∀ s t p q,
      (((∑ k : ιI, (liftPolicy w V b).W_hat k s t p q) +
        (liftPolicy w V b).V_hat s t p q).trace).re =
        (b s t * b p q) * (((∑ k : ιI, outerProd (w k)) + V).trace).re := by
    intro s t p q
    simp only [liftPolicy_W_hat, liftPolicy_V_hat, ← Finset.smul_sum, ← smul_add,
      Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  simp_rw [hterm, htr]
  set P0 : ℝ := (∑ k : ιI, ‖w k‖ ^ 2) + (V.trace).re
  have hs1 : ∀ s t,
      (∑ p : ιS, ∑ q : Option ιT, (b s t * b p q) * P0) =
        b s t * ((Fintype.card ιT + 1 : ℝ) * P0) := fun s t ↦ by
    have hfactor : ∀ p q, (b s t * b p q) * P0 = b s t * (b p q * P0) := fun p q ↦ by ring
    simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul]; rw [sum_sum_b_eq_card hb]
  simp_rw [hs1, ← Finset.sum_mul]; rw [sum_sum_b_eq_card hb]; ring

/-- Forward direction `(prob1) → (prob2)` (Section IV-A): any feasible `(prob1)` policy `(w, V, b)`
satisfying the big-M box bounds `w_k w_k^H ⪯ P^{max} I` and `V ⪯ P^{max} I` lifts to a feasible
`(prob2)` allocation with objective scaled by `(T + 1)^2`. -/
theorem prob1_to_prob2 {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} (hP : P.WellPosed)
    {w : ιI → EuclideanSpace ℂ ιA} {V : Matrix ιA ιA ℂ} {b : ιS → Option ιT → ℝ}
    (h1 : Prob1Feasible P w V b)
    (hWpMax : ∀ k, (((P.pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - outerProd (w k)).PosSemidef)
    (hVpMax : (((P.pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - V).PosSemidef) :
    Prob2Feasible P (liftPolicy w V b) ∧
    prob2Obj (liftPolicy w V b) = ((Fintype.card ιT + 1 : ℝ) ^ 2) * prob1Obj w V := by
  rw [SwiptProblem.wellPosed_iff] at hP
  rcases hP with ⟨hsinr, hnoise, hmax, _, heh, _⟩
  rw [prob1Feasible_iff] at h1
  rcases h1 with ⟨hc1, hc2, hV, hSos⟩
  have hb : ∀ s t, Optimization.IsBinary (b s t) := fun s t ↦ (hSos t).1 s
  have hbSum : ∀ t : Option ιT, ∑ s : ιS, b s t = 1 := fun t ↦ (hSos t).2
  have hbeta : ∀ s t p q, Optimization.IsBinary ((liftPolicy w V b).beta s t p q) :=
    fun s t p q ↦ (hb s t).mul (hb p q)
  refine ⟨?_, prob2Obj_liftPolicy w V hbSum⟩
  rw [prob2Feasible_iff, prob3Feasible_iff]
  refine ⟨⟨?_, ?_⟩, fun s t ↦ hb s t⟩
  · rw [prob3RelaxedFeasible_iff]
    refine ⟨?_, ?_, hV, fun k ↦ isHermitian_outerProd (w k),
      fun s t ↦ ⟨(hb s t).nonneg, (hb s t).le_one⟩, hbSum, ?_, ?_, ?_⟩
    · exact (c1Hat_iff_sinr_of_eq hsinr hnoise hV (fun _ _ _ _ _ ↦ rfl)
        (fun _ _ _ _ ↦ rfl)).mpr hc1
    · exact (c2Hat_iff_eh_of_eq hmax heh (fun _ _ _ _ _ ↦ rfl)
        (fun _ _ _ _ ↦ rfl)).mpr hc2
    · exact (c6_iff_eq_mul_of_isBinary hb _).mpr (fun _ _ _ _ ↦ rfl)
    · exact (c7_iff_smul_of_isBinary hbeta (fun k ↦ posSemidef_outerProd (w k)) hWpMax).mpr
        (fun _ _ _ _ _ ↦ rfl)
    · exact (c8_iff_smul_of_isBinary hbeta hV hVpMax).mpr (fun _ _ _ _ ↦ rfl)
  · rw [c9_iff]; exact fun k ↦ rank_outerProd_le_one (w k)

private lemma prob2Feasible_exists_eq_liftPolicy {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {x : LiftedAllocation ιA ιI ιS ιT}
    (h2 : Prob2Feasible P x) :
    ∃ w : ιI → EuclideanSpace ℂ ιA, x = liftPolicy w x.V x.b := by
  rw [prob2Feasible_iff, prob3Feasible_iff] at h2
  rcases h2 with ⟨⟨hrel, hc9⟩, hb⟩
  obtain ⟨hWbounds, _, ⟨hV0, hVp⟩, _⟩ := prob3RelaxedFeasible_bounds hrel
  rw [prob3RelaxedFeasible_iff] at hrel
  rcases hrel with ⟨_, _, _, _, _, _, hc6, hc7, hc8⟩
  rw [c9_iff] at hc9
  have hw_ex : ∀ k : ιI, ∃ wk : EuclideanSpace ℂ ιA, x.W k = outerProd wk :=
    fun k ↦ exists_outerProd_eq_of_posSemidef_rank_le_one (hWbounds k).1 (hc9 k)
  let w : ιI → EuclideanSpace ℂ ιA := fun k ↦ Classical.choose (hw_ex k)
  have hw : ∀ k, x.W k = outerProd (w k) := fun k ↦ Classical.choose_spec (hw_ex k)
  have hbeta_eq := (c6_iff_eq_mul_of_isBinary hb x.beta).mp hc6
  have hbeta_bin := c6_isBinary_of_isBinary hb hc6
  have hWhat_smul :=
    (c7_iff_smul_of_isBinary hbeta_bin (fun k ↦ (hWbounds k).1) (fun k ↦ (hWbounds k).2)).mp hc7
  have hVhat_smul := (c8_iff_smul_of_isBinary hbeta_bin hV0 hVp).mp hc8
  refine ⟨w, LiftedAllocation.ext (funext hw) ?_ rfl ?_ rfl ?_⟩
  · funext k s t p q; rw [hWhat_smul, hbeta_eq, hw k]; rfl
  · funext s t p q; rw [hVhat_smul, hbeta_eq]; rfl
  · funext s t p q; exact hbeta_eq s t p q

/-- Backward direction `(prob2) → (prob1)` (Section IV-A): every feasible `(prob2)` allocation
factors as `x.W k = w_k w_k^H` with `(w, x.V, x.b)` feasible for `(prob1)` and objective scaled
by `(T + 1)^2`. -/
theorem prob2_to_prob1 {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} (hP : P.WellPosed)
    {x : LiftedAllocation ιA ιI ιS ιT} (h2 : Prob2Feasible P x) :
    ∃ w : ιI → EuclideanSpace ℂ ιA,
      (∀ k, x.W k = outerProd (w k)) ∧
      Prob1Feasible P w x.V x.b ∧
      prob2Obj x = ((Fintype.card ιT + 1 : ℝ) ^ 2) * prob1Obj w x.V := by
  rw [SwiptProblem.wellPosed_iff] at hP
  rcases hP with ⟨hsinr, hnoise, hmax, _, heh, _⟩
  obtain ⟨w, hx_eq⟩ := prob2Feasible_exists_eq_liftPolicy h2
  have hw : ∀ k, x.W k = outerProd (w k) := fun k ↦ by rw [hx_eq, liftPolicy_W]
  rw [prob2Feasible_iff, prob3Feasible_iff] at h2
  rcases h2 with ⟨⟨hrel, _⟩, hb⟩
  rw [prob3RelaxedFeasible_iff] at hrel
  rcases hrel with ⟨hc1hat, hc2hat, hV0, _, _, hbSum, _, _, _⟩
  have hWhat : ∀ k s t p q,
      x.W_hat k s t p q = ((x.b s t * x.b p q : ℝ) : ℂ) • outerProd (w k) :=
    fun k s t p q ↦ by conv_lhs => rw [hx_eq, liftPolicy_W_hat]
  have hVhat : ∀ s t p q, x.V_hat s t p q = ((x.b s t * x.b p q : ℝ) : ℂ) • x.V :=
    fun s t p q ↦ by conv_lhs => rw [hx_eq, liftPolicy_V_hat]
  refine ⟨w, hw, ?_, ?_⟩
  · rw [prob1Feasible_iff]
    refine ⟨(c1Hat_iff_sinr_of_eq hsinr hnoise hV0 hWhat hVhat).mp hc1hat,
      (c2Hat_iff_eh_of_eq hmax heh hWhat hVhat).mp hc2hat, hV0, fun t ↦ ?_⟩
    rw [Optimization.isSos1_iff]; exact ⟨fun s ↦ hb s t, hbSum t⟩
  · conv_lhs => rw [hx_eq]; exact prob2Obj_liftPolicy w x.V hbSum

/-- `(prob1)` feasibility augmented with the big-M transmit-power box bounds `w_k w_k^H ⪯ P^{max} I`
and `V ⪯ P^{max} I`. -/
def Prob1BoxFeasible {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT)
    (w : ιI → EuclideanSpace ℂ ιA) (V : Matrix ιA ιA ℂ) (b : ιS → Option ιT → ℝ) : Prop :=
  Prob1Feasible P w V b ∧
  (∀ k, (((P.pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - outerProd (w k)).PosSemidef) ∧
  (((P.pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - V).PosSemidef

lemma prob1BoxFeasible_iff {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT)
    (w : ιI → EuclideanSpace ℂ ιA) (V : Matrix ιA ιA ℂ) (b : ιS → Option ιT → ℝ) :
    Prob1BoxFeasible P w V b ↔
      Prob1Feasible P w V b ∧
      (∀ k, (((P.pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - outerProd (w k)).PosSemidef) ∧
      (((P.pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - V).PosSemidef := by rfl

/-- Any `(prob1)`-feasible policy respecting the BS power budget `∑ ‖w_k‖² + Tr(V) ≤ P^{max}`
automatically satisfies the big-M PSD box bounds `Prob1BoxFeasible`. -/
theorem prob1BoxFeasible_of_prob1Obj_le {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} {w : ιI → EuclideanSpace ℂ ιA}
    {V : Matrix ιA ιA ℂ} {b : ιS → Option ιT → ℝ}
    (h1 : Prob1Feasible P w V b) (hpMax : prob1Obj w V ≤ P.pMax) :
    Prob1BoxFeasible P w V b := by
  rw [prob1BoxFeasible_iff]
  have h1' := (prob1Feasible_iff P w V b).mp h1
  refine ⟨h1, fun k ↦ ?_, ?_⟩
  · rw [prob1Obj_def] at hpMax
    have hVtr : 0 ≤ (V.trace).re := trace_re_nonneg_of_posSemidef h1'.2.2.1
    have hWk : (outerProd (w k)).trace.re ≤ P.pMax := by
      rw [trace_outerProd_re]
      have hk := Finset.single_le_sum (f := fun r : ιI ↦ ‖w r‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
      linarith
    exact posSemidef_smul_one_sub_of_trace_le (posSemidef_outerProd (w k)) hWk
  · rw [prob1Obj_def] at hpMax
    have hWtr : 0 ≤ ∑ r : ιI, ‖w r‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact posSemidef_smul_one_sub_of_trace_le h1'.2.2.1 (by linarith)

/-- Global optimality predicate for `(prob1)` with the big-M box bounds `w_k w_k^H, V ⪯ P^{max} I`.
-/
def IsProb1BoxOptimal {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT)
    (wStar : ιI → EuclideanSpace ℂ ιA) (VStar : Matrix ιA ιA ℂ)
    (bStar : ιS → Option ιT → ℝ) : Prop :=
  Prob1BoxFeasible P wStar VStar bStar ∧
  ∀ w V b, Prob1BoxFeasible P w V b → prob1Obj wStar VStar ≤ prob1Obj w V

lemma isProb1BoxOptimal_iff {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT)
    (wStar : ιI → EuclideanSpace ℂ ιA) (VStar : Matrix ιA ιA ℂ)
    (bStar : ιS → Option ιT → ℝ) :
    IsProb1BoxOptimal P wStar VStar bStar ↔
      Prob1BoxFeasible P wStar VStar bStar ∧
      ∀ w V b, Prob1BoxFeasible P w V b → prob1Obj wStar VStar ≤ prob1Obj w V := by rfl

/-- Global optimality predicate for original `(prob1)` (`C1`–`C5`, without `P^{max}` box bounds).
-/
def IsProb1Optimal {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT)
    (wStar : ιI → EuclideanSpace ℂ ιA) (VStar : Matrix ιA ιA ℂ)
    (bStar : ιS → Option ιT → ℝ) : Prop :=
  Prob1Feasible P wStar VStar bStar ∧
  ∀ w V b, Prob1Feasible P w V b → prob1Obj wStar VStar ≤ prob1Obj w V

lemma isProb1Optimal_iff {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT)
    (wStar : ιI → EuclideanSpace ℂ ιA) (VStar : Matrix ιA ιA ℂ)
    (bStar : ιS → Option ιT → ℝ) :
    IsProb1Optimal P wStar VStar bStar ↔
      Prob1Feasible P wStar VStar bStar ∧
      ∀ w V b, Prob1Feasible P w V b → prob1Obj wStar VStar ≤ prob1Obj w V := by rfl

/-- Global optimality predicate for `(prob2)`. -/
def IsProb2Optimal {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (xStar : LiftedAllocation ιA ιI ιS ιT) : Prop :=
  Prob2Feasible P xStar ∧
  ∀ x, Prob2Feasible P x → prob2Obj xStar ≤ prob2Obj x

lemma isProb2Optimal_iff {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    (P : SwiptProblem ιA ιI ιE ιS ιT) (xStar : LiftedAllocation ιA ιI ιS ιT) :
    IsProb2Optimal P xStar ↔
      Prob2Feasible P xStar ∧ ∀ x, Prob2Feasible P x → prob2Obj xStar ≤ prob2Obj x := by rfl

/-- Unconditional optimality equivalence between boxed `(prob1)` (`Prob1BoxFeasible`) and
`(prob2)` on lifted policies. -/
theorem prob1Box_optimal_iff_prob2_optimal {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} (hP : P.WellPosed)
    (wStar : ιI → EuclideanSpace ℂ ιA) (VStar : Matrix ιA ιA ℂ)
    (bStar : ιS → Option ιT → ℝ) :
    IsProb1BoxOptimal P wStar VStar bStar ↔
      IsProb2Optimal P (liftPolicy wStar VStar bStar) := by
  have hP' := (SwiptProblem.wellPosed_iff P).mp hP
  rcases hP' with ⟨hsinr, hnoise, hmax, _, heh, _⟩
  have hscale_pos : (0 : ℝ) < (Fintype.card ιT + 1 : ℝ) ^ 2 := by positivity
  rw [isProb1BoxOptimal_iff, isProb2Optimal_iff]
  constructor
  · rintro ⟨hfeas, hopt⟩
    rw [prob1BoxFeasible_iff] at hfeas
    obtain ⟨hxStar, hobjStar⟩ := prob1_to_prob2 hP hfeas.1 hfeas.2.1 hfeas.2.2
    refine ⟨hxStar, fun x hx ↦ ?_⟩
    obtain ⟨w, hw, h1x, hobjx⟩ := prob2_to_prob1 hP hx
    have hx_bounds := prob3RelaxedFeasible_bounds
      ((prob3Feasible_iff P x).mp ((prob2Feasible_iff P x).mp hx).1).1
    have hbox : Prob1BoxFeasible P w x.V x.b := (prob1BoxFeasible_iff P w x.V x.b).mpr
      ⟨h1x, fun k ↦ by rw [← hw k]; exact (hx_bounds.1 k).2, hx_bounds.2.2.1.2⟩
    rw [hobjStar, hobjx]
    exact mul_le_mul_of_nonneg_left (hopt w x.V x.b hbox) hscale_pos.le
  · rintro ⟨hxStar, hopt⟩
    have hrel := ((prob3Feasible_iff P _).mp ((prob2Feasible_iff P _).mp hxStar).1).1
    have hbStar := ((prob2Feasible_iff P _).mp hxStar).2
    have hbounds := prob3RelaxedFeasible_bounds hrel
    rcases (prob3RelaxedFeasible_iff P _).mp hrel with ⟨hc1hat, hc2hat, hV0, _, _, hbSum, _, _, _⟩
    have h1Star : Prob1Feasible P wStar VStar bStar := (prob1Feasible_iff P wStar VStar bStar).mpr
      ⟨(c1Hat_iff_sinr_of_eq hsinr hnoise hV0 (fun _ _ _ _ _ ↦ rfl)
          (fun _ _ _ _ ↦ rfl)).mp hc1hat,
       (c2Hat_iff_eh_of_eq hmax heh (fun _ _ _ _ _ ↦ rfl)
          (fun _ _ _ _ ↦ rfl)).mp hc2hat, hV0,
       fun t ↦ (Optimization.isSos1_iff _).mpr ⟨fun s ↦ hbStar s t, hbSum t⟩⟩
    have hboxStar : Prob1BoxFeasible P wStar VStar bStar :=
      (prob1BoxFeasible_iff P wStar VStar bStar).mpr
        ⟨h1Star, fun k ↦ by simpa only [liftPolicy_W] using (hbounds.1 k).2, hbounds.2.2.1.2⟩
    refine ⟨hboxStar, fun w V b hfeas ↦ ?_⟩
    rw [prob1BoxFeasible_iff] at hfeas
    obtain ⟨hx, hobj⟩ := prob1_to_prob2 hP hfeas.1 hfeas.2.1 hfeas.2.2
    have hle := hopt (liftPolicy w V b) hx
    simp only [liftPolicy_b] at hbSum
    rw [prob2Obj_liftPolicy wStar VStar hbSum, hobj] at hle
    exact le_of_mul_le_mul_left hle hscale_pos

/-- Exact optimality equivalence between unboxed `(prob1)` and `(prob2)` on lifted policies
(Section IV-A) under the valid big-M budget condition that some `(prob1)`-feasible policy has total
transmit power at most `P.pMax`. -/
theorem prob1_optimal_iff_prob2_optimal {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} (hP : P.WellPosed)
    (hBudget : ∃ w₀ V₀ b₀, Prob1Feasible P w₀ V₀ b₀ ∧ prob1Obj w₀ V₀ ≤ P.pMax)
    (wStar : ιI → EuclideanSpace ℂ ιA) (VStar : Matrix ιA ιA ℂ)
    (bStar : ιS → Option ιT → ℝ) :
    IsProb1Optimal P wStar VStar bStar ↔
      IsProb2Optimal P (liftPolicy wStar VStar bStar) := by
  rw [← prob1Box_optimal_iff_prob2_optimal hP wStar VStar bStar,
    isProb1Optimal_iff, isProb1BoxOptimal_iff]
  obtain ⟨w₀, V₀, b₀, h0feas, h0le⟩ := hBudget
  have h0box : Prob1BoxFeasible P w₀ V₀ b₀ := prob1BoxFeasible_of_prob1Obj_le h0feas h0le
  constructor
  · rintro ⟨hfeas, hopt⟩
    have hle : prob1Obj wStar VStar ≤ P.pMax := (hopt w₀ V₀ b₀ h0feas).trans h0le
    exact ⟨prob1BoxFeasible_of_prob1Obj_le hfeas hle,
      fun w V b hbox ↦ hopt w V b ((prob1BoxFeasible_iff P w V b).mp hbox).1⟩
  · rintro ⟨hbox, hopt⟩
    have hfeas : Prob1Feasible P wStar VStar bStar :=
      ((prob1BoxFeasible_iff P wStar VStar bStar).mp hbox).1
    have hle : prob1Obj wStar VStar ≤ P.pMax := (hopt w₀ V₀ b₀ h0box).trans h0le
    refine ⟨hfeas, fun w V b h1 ↦ ?_⟩
    by_cases hw : prob1Obj w V ≤ P.pMax
    · exact hopt w V b (prob1BoxFeasible_of_prob1Obj_le h1 hw)
    · linarith

/-- Arbitrary `(prob2)` optimal solution characterization under valid big-M budget `hBudget`: `x*`
solves `(prob2)` if and only if it lifts an unboxed optimal `(prob1)` policy `(w*, x*.V, x*.b)`. -/
theorem prob2_optimal_iff_exists_prob1_optimal {ιA ιI ιE ιS ιT : Type*}
    [Fintype ιA] [Fintype ιI] [Fintype ιS] [Fintype ιT] [DecidableEq ιA] [DecidableEq ιI]
    {P : SwiptProblem ιA ιI ιE ιS ιT} (hP : P.WellPosed)
    (hBudget : ∃ w₀ V₀ b₀, Prob1Feasible P w₀ V₀ b₀ ∧ prob1Obj w₀ V₀ ≤ P.pMax)
    (xStar : LiftedAllocation ιA ιI ιS ιT) :
    IsProb2Optimal P xStar ↔
      ∃ wStar : ιI → EuclideanSpace ℂ ιA,
        xStar = liftPolicy wStar xStar.V xStar.b ∧
        IsProb1Optimal P wStar xStar.V xStar.b := by
  constructor
  · intro hopt
    have hxFeas : Prob2Feasible P xStar := (isProb2Optimal_iff P xStar).mp hopt |>.1
    obtain ⟨wStar, hx_eq⟩ := prob2Feasible_exists_eq_liftPolicy hxFeas
    refine ⟨wStar, hx_eq, ?_⟩
    rw [hx_eq] at hopt
    exact (prob1_optimal_iff_prob2_optimal hP hBudget wStar xStar.V xStar.b).mpr hopt
  · rintro ⟨wStar, hx_eq, h1opt⟩
    rw [hx_eq]
    exact (prob1_optimal_iff_prob2_optimal hP hBudget wStar xStar.V xStar.b).mp h1opt

end Papers.arxiv_2104_03346
