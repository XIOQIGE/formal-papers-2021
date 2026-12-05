module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Ma, Yunqi Zhang, Hang Li, Junchang
   Sun, Jia Shi, Han Zhang, Chao Shen, Shiyin Li, "Covert Beamforming Design for Intelligent
   Reflecting Surface Assisted IoT Networks", arXiv:2109.00324 (v1),
   https://arxiv.org/abs/2109.00324. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00324.SystemModel
public import PaperLib.Analysis.Matrix.RankOneProjection
public import PaperLib.Optimization.Conic.ComplexSLemma

import Mathlib.Analysis.Matrix.Spectrum

/-!
# IRS-Assisted Covert IoT Networks: Continuous Phase-Shift Beamforming

Formalization of Section III-A and Appendix A of Shuai Ma et al., *Covert Beamforming Design for
Intelligent Reflecting Surface Assisted IoT Networks* (`arXiv:2109.00324v1`) under standard Lean
axioms: `\eqref{C_13}` ↔ `\eqref{C_14}`, Sub-Problem 1 (`\eqref{C_20}` ↔ `\eqref{problem1B}`),
Proposition 1 / Algorithm 1 erratum disproof and sharp rank-1 repair, Sub-Problem 2
(`\eqref{C_15}`–`\eqref{problem1A}`) errata and repaired Hermitian SDR, and Algorithm 2.
-/

public section

open InformationTheory
open scoped ComplexOrder Matrix MatrixOrder

namespace Papers.arxiv_2109_00324

/-! ### 1. Section III-A Equivalence (`\eqref{C_13}` <-> `\eqref{C_14}`) -/

/-- Feasibility predicate for `\eqref{C_13}`: zero KL divergence, power bound, unit phases. -/
def PerfectWCSIPrimalFeasible {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) : Prop :=
  klDiv (willieLawNull net) (willieLawAlt net q w_b) = 0 ∧
    PowerConstraint net.P_total w_b ∧ UnitModulusPhase q
theorem perfectWCSIPrimalFeasible_def {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) : PerfectWCSIPrimalFeasible net q w_b =
      (klDiv (willieLawNull net) (willieLawAlt net q w_b) = 0 ∧
        PowerConstraint net.P_total w_b ∧ UnitModulusPhase q) := by rfl
@[simp, grind =] theorem perfectWCSIPrimalFeasible_iff {N M : ℕ} {net : IRSNetwork N M}
    {q : Fin M → ℂ} {w_b : EuclideanSpace ℂ (Fin N)} : PerfectWCSIPrimalFeasible net q w_b ↔
      klDiv (willieLawNull net) (willieLawAlt net q w_b) = 0 ∧
        PowerConstraint net.P_total w_b ∧ UnitModulusPhase q := by rfl

/-- Feasibility predicate for `\eqref{C_14}`: zero Willie gain squared, power bound, unit phases. -/
def PerfectWCSIReformFeasible {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) : Prop :=
  ‖effectiveWillieGain net q w_b‖ ^ 2 = 0 ∧ PowerConstraint net.P_total w_b ∧ UnitModulusPhase q
theorem perfectWCSIReformFeasible_def {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) : PerfectWCSIReformFeasible net q w_b =
      (‖effectiveWillieGain net q w_b‖ ^ 2 = 0 ∧
        PowerConstraint net.P_total w_b ∧ UnitModulusPhase q) := by rfl
@[simp, grind =] theorem perfectWCSIReformFeasible_iff {N M : ℕ} {net : IRSNetwork N M}
    {q : Fin M → ℂ} {w_b : EuclideanSpace ℂ (Fin N)} : PerfectWCSIReformFeasible net q w_b ↔
      ‖effectiveWillieGain net q w_b‖ ^ 2 = 0 ∧
        PowerConstraint net.P_total w_b ∧ UnitModulusPhase q := by rfl

private lemma klDiv_ratio_eq_zero_iff {μ ν : MeasureTheory.Measure ℂ} (hne : klDiv μ ν ≠ ⊤)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hval : (klDiv μ ν).toReal = Real.log (b / a) + a / b - 1) : klDiv μ ν = 0 ↔ a = b := by
  have hlog : ∀ {r : ℝ}, 0 < r → (Real.log r + r⁻¹ - 1 = 0 ↔ r = 1) := fun hr ↦
    ⟨fun h ↦ by_contra fun hne' ↦ by
      have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr hr) fun h1 ↦ hne' (inv_eq_one.mp h1)
      rw [Real.log_inv] at hlt; linarith, fun h ↦ by simp [h]⟩
  have h0 : klDiv μ ν = 0 ↔ (klDiv μ ν).toReal = 0 := by
    rw [ENNReal.toReal_eq_zero_iff, or_iff_left hne]
  rw [h0, hval, show a / b = (b / a)⁻¹ from (inv_div b a).symm,
    hlog (div_pos hb ha), div_eq_one_iff_eq ha.ne', eq_comm]

/-- Forward KL covertness $D(p_0 \| p_1) = 0$ holds iff Willie's effective gain vanishes. -/
theorem klDiv_willieLawNull_willieLawAlt_eq_zero_iff {N M : ℕ} (net : IRSNetwork N M)
    (hσ : 0 < net.σW_sq) (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) :
    klDiv (willieLawNull net) (willieLawAlt net q w_b) = 0 ↔
      ‖effectiveWillieGain net q w_b‖ ^ 2 = 0 := by
  rw [klDiv_ratio_eq_zero_iff (klDiv_willieLawNull_willieLawAlt_ne_top net hσ q w_b)
    (willieVarNull_pos net hσ) (willieVarAlt_pos net hσ q w_b)
    (toReal_klDiv_willieLawNull_willieLawAlt net hσ q w_b),
    willieVarNull_def, willieVarAlt_def, eq_comm]
  exact add_eq_right

/-- Reverse KL covertness $D(p_1 \| p_0) = 0$ holds iff Willie's effective gain vanishes. -/
theorem klDiv_willieLawAlt_willieLawNull_eq_zero_iff {N M : ℕ} (net : IRSNetwork N M)
    (hσ : 0 < net.σW_sq) (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) :
    klDiv (willieLawAlt net q w_b) (willieLawNull net) = 0 ↔
      ‖effectiveWillieGain net q w_b‖ ^ 2 = 0 := by
  rw [klDiv_ratio_eq_zero_iff (klDiv_willieLawAlt_willieLawNull_ne_top net hσ q w_b)
    (willieVarAlt_pos net hσ q w_b) (willieVarNull_pos net hσ)
    (toReal_klDiv_willieLawAlt_willieLawNull net hσ q w_b), willieVarAlt_def, willieVarNull_def]
  exact add_eq_right

/-- Equivalence of `\eqref{C_13}` and `\eqref{C_14}` feasibility sets when `0 < net.σW_sq`. -/
theorem perfectWCSIPrimalFeasible_iff_reform {N M : ℕ} (net : IRSNetwork N M)
    (hσ : 0 < net.σW_sq) (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) :
    PerfectWCSIPrimalFeasible net q w_b ↔ PerfectWCSIReformFeasible net q w_b := by
  rw [perfectWCSIPrimalFeasible_iff, perfectWCSIReformFeasible_iff,
    klDiv_willieLawNull_willieLawAlt_eq_zero_iff net hσ q w_b]

/-! ### 2. Sub-Problem 1 (`\eqref{C_20}` <-> `\eqref{problem1B}`) -/

/-- Effective outer-product channel matrix for Bob: `t_B^H t_B`. -/
def effectiveBobOuter {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.vecMulVec (star (effectiveBobRow net q)) (effectiveBobRow net q)
theorem effectiveBobOuter_def {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ) :
    effectiveBobOuter net q =
      Matrix.vecMulVec (star (effectiveBobRow net q)) (effectiveBobRow net q) := by rfl

/-- Effective outer-product channel matrix for Willie: `t_W^H t_W`. -/
def effectiveWillieOuter {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.vecMulVec (star (effectiveWillieRow net q)) (effectiveWillieRow net q)
theorem effectiveWillieOuter_def {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ) :
    effectiveWillieOuter net q =
      Matrix.vecMulVec (star (effectiveWillieRow net q)) (effectiveWillieRow net q) := by rfl

theorem posSemidef_effectiveBobOuter {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ) :
    (effectiveBobOuter net q).PosSemidef := by
  rw [effectiveBobOuter_def]
  simpa only [star_star] using Matrix.posSemidef_vecMulVec_self_star (star (effectiveBobRow net q))

theorem posSemidef_effectiveWillieOuter {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ) :
    (effectiveWillieOuter net q).PosSemidef := by
  rw [effectiveWillieOuter_def]
  simpa only [star_star] using
    Matrix.posSemidef_vecMulVec_self_star (star (effectiveWillieRow net q))

private lemma hermTraceInner_vecMulVec_right {n : Type*} [Fintype n] (A : Matrix n n ℂ)
    (v : n → ℂ) :
    Matrix.hermTraceInner A (Matrix.vecMulVec v (star v)) = (star v ⬝ᵥ A *ᵥ v).re := by
  rw [Matrix.hermTraceInner_def]; congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hermTraceInner_vecMulVec_outer {n : Type*} [Fintype n] (u w : n → ℂ) :
    Matrix.hermTraceInner (Matrix.vecMulVec (star u) u) (Matrix.vecMulVec w (star w)) =
      ‖u ⬝ᵥ w‖ ^ 2 := by
  rw [hermTraceInner_vecMulVec_right, Matrix.vecMulVec_mulVec, dotProduct_smul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  have hst : star w ⬝ᵥ star u = star (u ⬝ᵥ w) := by
    simp only [dotProduct, star_sum, star_mul, Pi.star_apply]
  rw [hst, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- Trace pairing of `effectiveBobOuter net q` with `w_b w_b^H` equals `‖effectiveBobGain‖ ^ 2`. -/
theorem hermTraceInner_effectiveBobOuter_vecMulVec {N M : ℕ} (net : IRSNetwork N M)
    (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) :
    Matrix.hermTraceInner (effectiveBobOuter net q)
        (Matrix.vecMulVec w_b.ofLp (star w_b.ofLp)) = ‖effectiveBobGain net q w_b‖ ^ 2 := by
  rw [effectiveBobOuter_def, effectiveBobGain_def, hermTraceInner_vecMulVec_outer]

/-- Trace pairing of `effectiveWillieOuter net q` with `w_b w_b^H` equals
`‖effectiveWillieGain‖ ^ 2`. -/
theorem hermTraceInner_effectiveWillieOuter_vecMulVec {N M : ℕ} (net : IRSNetwork N M)
    (q : Fin M → ℂ) (w_b : EuclideanSpace ℂ (Fin N)) :
    Matrix.hermTraceInner (effectiveWillieOuter net q)
        (Matrix.vecMulVec w_b.ofLp (star w_b.ofLp)) = ‖effectiveWillieGain net q w_b‖ ^ 2 := by
  rw [effectiveWillieOuter_def, effectiveWillieGain_def, hermTraceInner_vecMulVec_outer]

private lemma trace_re_vecMulVec_self_star {n : Type*} [Fintype n] (w : EuclideanSpace ℂ n) :
    (Matrix.vecMulVec w.ofLp (star w.ofLp)).trace.re = ‖w‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    RCLike.star_def, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Feasibility predicate for Sub-Problem 1 (`\eqref{C_20}`). -/
def SubProblem1Feasible {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) : Prop :=
  ‖effectiveWillieGain net q w_b‖ ^ 2 = 0 ∧ PowerConstraint net.P_total w_b
theorem subProblem1Feasible_def {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) : SubProblem1Feasible net q w_b =
      (‖effectiveWillieGain net q w_b‖ ^ 2 = 0 ∧ PowerConstraint net.P_total w_b) := by rfl
@[simp, grind =] theorem subProblem1Feasible_iff {N M : ℕ} {net : IRSNetwork N M}
    {q : Fin M → ℂ} {w_b : EuclideanSpace ℂ (Fin N)} : SubProblem1Feasible net q w_b ↔
      ‖effectiveWillieGain net q w_b‖ ^ 2 = 0 ∧ PowerConstraint net.P_total w_b := by rfl

/-- Feasibility predicate for the SDR `\eqref{problem1B}` of Sub-Problem 1. -/
def SubProblem1SDPFeasible {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (W_b : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  W_b.PosSemidef ∧ Matrix.hermTraceInner (effectiveWillieOuter net q) W_b = 0 ∧
    W_b.trace.re ≤ net.P_total
theorem subProblem1SDPFeasible_def {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (W_b : Matrix (Fin N) (Fin N) ℂ) : SubProblem1SDPFeasible net q W_b =
      (W_b.PosSemidef ∧ Matrix.hermTraceInner (effectiveWillieOuter net q) W_b = 0 ∧
        W_b.trace.re ≤ net.P_total) := by rfl
@[simp, grind =] theorem subProblem1SDPFeasible_iff {N M : ℕ} {net : IRSNetwork N M}
    {q : Fin M → ℂ} {W_b : Matrix (Fin N) (Fin N) ℂ} : SubProblem1SDPFeasible net q W_b ↔
      W_b.PosSemidef ∧ Matrix.hermTraceInner (effectiveWillieOuter net q) W_b = 0 ∧
        W_b.trace.re ≤ net.P_total := by rfl

/-- Rank-one lifting from Sub-Problem 1 (`\eqref{C_20}`) to `\eqref{problem1B}`. -/
theorem subProblem1SDPFeasible_rankOneLift {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    {w_b : EuclideanSpace ℂ (Fin N)} (hFeas : SubProblem1Feasible net q w_b) :
    SubProblem1SDPFeasible net q (Matrix.vecMulVec w_b.ofLp (star w_b.ofLp)) := by
  rw [subProblem1Feasible_iff, powerConstraint_iff] at hFeas
  rw [subProblem1SDPFeasible_iff, hermTraceInner_effectiveWillieOuter_vecMulVec,
    trace_re_vecMulVec_self_star]
  exact ⟨Matrix.posSemidef_vecMulVec_self_star w_b.ofLp, hFeas.1, hFeas.2⟩

/-- Any complex PSD matrix of rank at most `1` factors as `vecMulVec w (star w)`. -/
theorem exists_vecMulVec_of_posSemidef_of_rank_le_one {n : Type*} [Fintype n]
    {W : Matrix n n ℂ} (hW : W.PosSemidef) (hrank : W.rank ≤ 1) :
    ∃ w : EuclideanSpace ℂ n, W = Matrix.vecMulVec w.ofLp (star w.ofLp) := by
  classical
  by_cases h0 : W = 0
  · exact ⟨0, by simp [h0]⟩
  obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀ : n, W i₀ j₀ ≠ 0 := by by_contra! h; exact h0 (Matrix.ext h)
  let c : n → ℂ := W *ᵥ Pi.single j₀ 1
  have hc_at (i : n) : c i = W i j₀ := by simp [c]
  have hrange : Submodule.span ℂ {c} = LinearMap.range W.mulVecLin :=
    Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨Pi.single j₀ 1, rfl⟩))
      (by rw [finrank_span_singleton fun hc0 ↦ hij (by rw [← hc_at i₀, hc0]; rfl)]; exact hrank)
  have hcol (j : n) : ∃ a : ℂ, ∀ k : n, W k j = a * c k := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
      (hrange ▸ ⟨Pi.single j 1, rfl⟩ : W *ᵥ Pi.single j 1 ∈ Submodule.span ℂ {c})
    exact ⟨a, fun k ↦ by simpa [smul_eq_mul] using (congrFun ha k).symm⟩
  have hherm (i j : n) : star (W j i) = W i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hW.isHermitian.eq i) j
  have hdiag_eq : W j₀ j₀ = ((W j₀ j₀).re : ℂ) :=
    (Complex.conj_eq_iff_re.mp (by simpa [RCLike.star_def] using hherm j₀ j₀)).symm
  have hr_pos : 0 < (W j₀ j₀).re := by
    have hq := hW.dotProduct_mulVec_nonneg (Pi.single j₀ (1 : ℂ))
    have hd : star (Pi.single j₀ (1 : ℂ)) ⬝ᵥ W *ᵥ Pi.single j₀ (1 : ℂ) = W j₀ j₀ := by
      rw [dotProduct, Finset.sum_eq_single j₀ (fun _ _ hk ↦ by simp [Pi.single_eq_of_ne hk])
        (fun hm ↦ (hm (Finset.mem_univ j₀)).elim)]; simp [← hc_at j₀]
    rw [hd, hdiag_eq, Complex.zero_le_real] at hq
    exact hq.lt_of_ne' fun hre ↦ hij <| by
      obtain ⟨_, ha₀⟩ := hcol i₀
      have hjj : W j₀ j₀ = 0 := by rw [hdiag_eq, hre, Complex.ofReal_zero]
      rw [← hherm i₀ j₀, ha₀ j₀, hc_at j₀, hjj, mul_zero, star_zero]
  let r : ℝ := (W j₀ j₀).re
  refine ⟨WithLp.toLp 2 (fun i ↦ (Real.sqrt r⁻¹ : ℂ) * c i), Matrix.ext fun i j ↦ ?_⟩
  obtain ⟨a, ha⟩ := hcol j
  have ha_eq : a = ((r⁻¹ : ℝ) : ℂ) * star (c j) := by
    have hv : a * (r : ℂ) = star (c j) := by
      rw [← hdiag_eq, ← hc_at j₀, ← ha j₀, ← hherm j₀ j, hc_at j]
    rw [← mul_one a, ← mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne'), ← mul_assoc,
      hv, Complex.ofReal_inv, mul_comm]
  have hss : (Real.sqrt r⁻¹ : ℂ) * (Real.sqrt r⁻¹ : ℂ) = ((r⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr hr_pos.le)]
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, map_mul, Complex.conj_ofReal]
  rw [ha i, ha_eq, ← hss, RCLike.star_def]; ring

/-- Rank-one recovery from `\eqref{problem1B}` to Sub-Problem 1 (`\eqref{C_20}`). -/
theorem subProblem1Feasible_of_rank_le_one {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    {W_b : Matrix (Fin N) (Fin N) ℂ} (hFeas : SubProblem1SDPFeasible net q W_b)
    (hrank : W_b.rank ≤ 1) : ∃ w_b : EuclideanSpace ℂ (Fin N),
      W_b = Matrix.vecMulVec w_b.ofLp (star w_b.ofLp) ∧ SubProblem1Feasible net q w_b ∧
      ‖effectiveBobGain net q w_b‖ ^ 2 = Matrix.hermTraceInner (effectiveBobOuter net q) W_b := by
  rw [subProblem1SDPFeasible_iff] at hFeas
  obtain ⟨w_b, hw⟩ := exists_vecMulVec_of_posSemidef_of_rank_le_one hFeas.1 hrank
  refine ⟨w_b, hw, ?_, by rw [← hermTraceInner_effectiveBobOuter_vecMulVec net q w_b, ← hw]⟩
  rw [subProblem1Feasible_iff, powerConstraint_iff,
    ← hermTraceInner_effectiveWillieOuter_vecMulVec net q w_b,
    ← trace_re_vecMulVec_self_star w_b, ← hw]
  exact ⟨hFeas.2.1, hFeas.2.2⟩

/-! ### 3. Proposition 1 & Algorithm 1 (Case-1 Erratum + Sharp Repair) -/

/-- Algorithm 1 rank-one projection approximation for `\eqref{problem1B}`. -/
noncomputable def alg1Projection {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (W_b : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.rankOneCompress W_b (effectiveBobOuter net q)
theorem alg1Projection_def {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (W_b : Matrix (Fin N) (Fin N) ℂ) :
    alg1Projection net q W_b = Matrix.rankOneCompress W_b (effectiveBobOuter net q) := by rfl

/-- **Erratum disproof for literal Proposition 1**: when `h_AB = h_AW = ![1, 0, 0]` and
`H_AI = 0`, `W_b = diag(0, 1, 1)` is feasible and optimal for `\eqref{problem1B}` with rank `2`,
yet `alg1Projection net q W_b = 0` has rank `0 ≠ 1`. -/
theorem prop1_literal_counterexample :
    ∃ (net : IRSNetwork 3 1) (q : Fin 1 → ℂ) (W_b : Matrix (Fin 3) (Fin 3) ℂ),
      0 < net.σB_sq ∧ 0 < net.σW_sq ∧ 0 < net.P_total ∧ UnitModulusPhase q ∧
        SubProblem1SDPFeasible net q W_b ∧
        (∀ W : Matrix (Fin 3) (Fin 3) ℂ, SubProblem1SDPFeasible net q W →
          Matrix.hermTraceInner (effectiveBobOuter net q) W ≤
            Matrix.hermTraceInner (effectiveBobOuter net q) W_b) ∧
        1 < W_b.rank ∧ alg1Projection net q W_b = 0 ∧
        (alg1Projection net q W_b).rank = 0 ∧ (alg1Projection net q W_b).rank ≠ 1 := by
  classical
  let e0 : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let net : IRSNetwork 3 1 :=
    { h_AB := e0, h_AW := e0, h_IB := 0, h_IW := 0, H_AI := 0, σB_sq := 1, σW_sq := 1,
      P_total := 2 }
  let q : Fin 1 → ℂ := fun _ ↦ 1
  let W_b : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![0, 1, 1]
  have houter : effectiveBobOuter net q = effectiveWillieOuter net q := by
    rw [effectiveBobOuter_def, effectiveWillieOuter_def,
      show effectiveBobRow net q = effectiveWillieRow net q from by ext j; simp [net]]
  have hW_w : Matrix.hermTraceInner (effectiveWillieOuter net q) W_b = 0 := by
    rw [Matrix.hermTraceInner_def, effectiveWillieOuter_def]
    simp [W_b, net, Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec_apply, e0, Fin.sum_univ_three]
  have hproj0 : alg1Projection net q W_b = 0 := by
    rw [alg1Projection_def, Matrix.rankOneCompress_def, houter, hW_w, inv_zero,
      Complex.ofReal_zero, zero_smul]
  refine ⟨net, q, W_b, zero_lt_one, zero_lt_one, by norm_num,
    unitModulusPhase_iff.mpr fun _ ↦ by simp [q],
    subProblem1SDPFeasible_iff.mpr
      ⟨Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num, hW_w,
        by simp [W_b, net, Matrix.trace, Fin.sum_univ_three]; norm_num⟩,
    fun W hW ↦ by rw [subProblem1SDPFeasible_iff] at hW; rw [houter, hW.2.1, hW_w], ?_, hproj0,
    by rw [hproj0, Matrix.rank_zero], by rw [hproj0, Matrix.rank_zero]; omega⟩
  rw [show W_b = Matrix.diagonal (![0, 1, 1] : Fin 3 → ℂ) from rfl, Matrix.rank_diagonal]
  exact Fintype.one_lt_card_iff.mpr ⟨⟨1, by norm_num⟩, ⟨2, by norm_num⟩,
    fun h ↦ by have := congrArg (fun p ↦ p.1.1) h; norm_num at this⟩

/-- **Repaired Proposition 1**: when `SubProblem1SDPFeasible net q W_b` holds and
`Matrix.hermTraceInner (effectiveBobOuter net q) W_b ≠ 0`, `alg1Projection net q W_b` is feasible,
rank `1`, Loewner-dominated by `W_b`, preserves Bob's objective, and extracts a rank-1 `w_b`. -/
theorem prop1_projection_repair {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    {W_b : Matrix (Fin N) (Fin N) ℂ} (hFeas : SubProblem1SDPFeasible net q W_b)
    (hObj : Matrix.hermTraceInner (effectiveBobOuter net q) W_b ≠ 0) :
    let W_bar := alg1Projection net q W_b
    SubProblem1SDPFeasible net q W_bar ∧ W_bar.rank = 1 ∧ W_bar ≤ W_b ∧
      Matrix.hermTraceInner (effectiveBobOuter net q) W_bar =
        Matrix.hermTraceInner (effectiveBobOuter net q) W_b ∧
      ∃ w_b : EuclideanSpace ℂ (Fin N),
        W_bar = Matrix.vecMulVec w_b.ofLp (star w_b.ofLp) ∧ SubProblem1Feasible net q w_b ∧
        ‖effectiveBobGain net q w_b‖ ^ 2 = Matrix.hermTraceInner (effectiveBobOuter net q) W_b := by
  intro W_bar; rw [subProblem1SDPFeasible_iff] at hFeas
  have hG : effectiveBobOuter net q = ((1 : ℝ) : ℂ) •
      Matrix.vecMulVec (star (effectiveBobRow net q)) (star (star (effectiveBobRow net q))) := by
    rw [effectiveBobOuter_def, Complex.ofReal_one, one_smul, star_star]
  have hpsd := Matrix.posSemidef_rankOneCompress hFeas.1 zero_lt_one hG
  have hrk := Matrix.rank_rankOneCompress_eq_one hFeas.1 zero_lt_one hG hObj
  have hle := Matrix.rankOneCompress_le hFeas.1 zero_lt_one hG hObj
  have hobj := Matrix.hermTraceInner_rankOneCompress_eq hFeas.1 zero_lt_one hG hObj
  have hfeas : SubProblem1SDPFeasible net q W_bar := subProblem1SDPFeasible_iff.mpr ⟨hpsd,
    le_antisymm (((posSemidef_effectiveWillieOuter net q).hermTraceInner_mono_right hle).trans
      hFeas.2.1.le) ((posSemidef_effectiveWillieOuter net q).hermTraceInner_nonneg hpsd), by
    have hm := (Matrix.PosSemidef.one (n := Fin N) (R := ℂ)).hermTraceInner_mono_right hle
    rw [Matrix.hermTraceInner_def, Matrix.hermTraceInner_def, Matrix.one_mul, Matrix.one_mul] at hm
    exact hm.trans hFeas.2.2⟩
  obtain ⟨w_b, hw_eq, hw_feas, hw_obj⟩ := subProblem1Feasible_of_rank_le_one net q hfeas hrk.le
  exact ⟨hfeas, hrk, hle, hobj, w_b, hw_eq, hw_feas, hw_obj.trans hobj⟩

/-! ### 4. Sub-Problem 2 (`\eqref{C_15}`–`\eqref{problem1A}`), Errata, SDR, and Algorithm 2 -/

private lemma rank_vecMulVec_self_star_eq_one {n : Type*} [Fintype n]
    {v : n → ℂ} {i₀ : n} (hi : v i₀ ≠ 0) : (Matrix.vecMulVec v (star v)).rank = 1 := by
  classical
  refine le_antisymm (Matrix.rank_vecMulVec_le _ _) ?_
  by_contra hlt
  have hr0 : (Matrix.vecMulVec v (star v)).rank = 0 := by omega
  have hmem : Matrix.vecMulVec v (star v) *ᵥ Pi.single i₀ (1 : ℂ) ∈
      LinearMap.range (Matrix.vecMulVec v (star v)).mulVecLin := ⟨Pi.single i₀ 1, rfl⟩
  rw [Submodule.finrank_eq_zero.mp hr0, Submodule.mem_bot] at hmem
  have h1 := congrFun hmem i₀
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
    at h1
  exact mul_ne_zero hi (star_ne_zero.mpr hi) h1

/-- Homogenized IRS phase-shift vector `[q*; 1]` in `Fin M ⊕ Unit → ℂ`. -/
def qLift {M : ℕ} (q : Fin M → ℂ) : Fin M ⊕ Unit → ℂ := Sum.elim (star q) (fun _ ↦ 1)
theorem qLift_def {M : ℕ} (q : Fin M → ℂ) : qLift q = Sum.elim (star q) (fun _ ↦ 1) := by rfl
@[simp, grind =] theorem qLift_inl {M : ℕ} (q : Fin M → ℂ) (m : Fin M) :
    qLift q (Sum.inl m) = star (q m) := by rfl
@[simp, grind =] theorem qLift_inr {M : ℕ} (q : Fin M → ℂ) (u : Unit) :
    qLift q (Sum.inr u) = 1 := by rfl

/-- Bob cascade vector `diag(h_IB^H) H_AI w_b`. -/
def bobCascadePhi {N M : ℕ} (net : IRSNetwork N M) (w_b : EuclideanSpace ℂ (Fin N)) : Fin M → ℂ :=
  fun m ↦ star (net.h_IB m) * (net.H_AI *ᵥ w_b.ofLp) m
theorem bobCascadePhi_def {N M : ℕ} (net : IRSNetwork N M) (w_b : EuclideanSpace ℂ (Fin N)) :
    bobCascadePhi net w_b = fun m ↦ star (net.h_IB m) * (net.H_AI *ᵥ w_b.ofLp) m := by rfl
@[simp, grind =] theorem bobCascadePhi_apply {N M : ℕ} (net : IRSNetwork N M)
    (w_b : EuclideanSpace ℂ (Fin N)) (m : Fin M) :
    bobCascadePhi net w_b m = star (net.h_IB m) * (net.H_AI *ᵥ w_b.ofLp) m := by rfl

/-- Willie cascade vector `diag(h_IW^H) H_AI w_b`. -/
def willieCascadePhi {N M : ℕ} (net : IRSNetwork N M) (w_b : EuclideanSpace ℂ (Fin N)) :
    Fin M → ℂ :=
  fun m ↦ star (net.h_IW m) * (net.H_AI *ᵥ w_b.ofLp) m
theorem willieCascadePhi_def {N M : ℕ} (net : IRSNetwork N M) (w_b : EuclideanSpace ℂ (Fin N)) :
    willieCascadePhi net w_b = fun m ↦ star (net.h_IW m) * (net.H_AI *ᵥ w_b.ofLp) m := by rfl
@[simp, grind =] theorem willieCascadePhi_apply {N M : ℕ} (net : IRSNetwork N M)
    (w_b : EuclideanSpace ℂ (Fin N)) (m : Fin M) :
    willieCascadePhi net w_b m = star (net.h_IW m) * (net.H_AI *ᵥ w_b.ofLp) m := by rfl

/-- Direct Alice-to-Bob gain `h_AB^H w_b`. -/
def bobDirectGain {N M : ℕ} (net : IRSNetwork N M) (w_b : EuclideanSpace ℂ (Fin N)) : ℂ :=
  star net.h_AB.ofLp ⬝ᵥ w_b.ofLp
theorem bobDirectGain_def {N M : ℕ} (net : IRSNetwork N M) (w_b : EuclideanSpace ℂ (Fin N)) :
    bobDirectGain net w_b = star net.h_AB.ofLp ⬝ᵥ w_b.ofLp := by rfl

/-- Direct Alice-to-Willie gain `h_AW^H w_b`. -/
def willieDirectGain {N M : ℕ} (net : IRSNetwork N M) (w_b : EuclideanSpace ℂ (Fin N)) : ℂ :=
  star net.h_AW.ofLp ⬝ᵥ w_b.ofLp
theorem willieDirectGain_def {N M : ℕ} (net : IRSNetwork N M) (w_b : EuclideanSpace ℂ (Fin N)) :
    willieDirectGain net w_b = star net.h_AW.ofLp ⬝ᵥ w_b.ofLp := by rfl

/-- Repaired Hermitian block matrix `G_B` for `\eqref{C_17}`. -/
def bobPhaseQuadMatrix {N M : ℕ} (net : IRSNetwork N M) (w_b : EuclideanSpace ℂ (Fin N)) :
    Matrix (Fin M ⊕ Unit) (Fin M ⊕ Unit) ℂ :=
  Matrix.complexHomogQuadMatrix
    (Matrix.vecMulVec (bobCascadePhi net w_b) (star (bobCascadePhi net w_b)))
    (star (bobDirectGain net w_b) • bobCascadePhi net w_b) 0
theorem bobPhaseQuadMatrix_def {N M : ℕ} (net : IRSNetwork N M) (w_b : EuclideanSpace ℂ (Fin N)) :
    bobPhaseQuadMatrix net w_b = Matrix.complexHomogQuadMatrix
      (Matrix.vecMulVec (bobCascadePhi net w_b) (star (bobCascadePhi net w_b)))
      (star (bobDirectGain net w_b) • bobCascadePhi net w_b) 0 := by rfl

/-- Repaired Hermitian block matrix `G_W` for `\eqref{C_18}`. -/
def williePhaseQuadMatrix {N M : ℕ} (net : IRSNetwork N M) (w_b : EuclideanSpace ℂ (Fin N)) :
    Matrix (Fin M ⊕ Unit) (Fin M ⊕ Unit) ℂ :=
  Matrix.complexHomogQuadMatrix
    (Matrix.vecMulVec (willieCascadePhi net w_b) (star (willieCascadePhi net w_b)))
    (star (willieDirectGain net w_b) • willieCascadePhi net w_b) 0
theorem williePhaseQuadMatrix_def {N M : ℕ} (net : IRSNetwork N M)
    (w_b : EuclideanSpace ℂ (Fin N)) : williePhaseQuadMatrix net w_b =
      Matrix.complexHomogQuadMatrix
        (Matrix.vecMulVec (willieCascadePhi net w_b) (star (willieCascadePhi net w_b)))
        (star (willieDirectGain net w_b) • willieCascadePhi net w_b) 0 := by rfl

theorem isHermitian_bobPhaseQuadMatrix {N M : ℕ} (net : IRSNetwork N M)
    (w_b : EuclideanSpace ℂ (Fin N)) : (bobPhaseQuadMatrix net w_b).IsHermitian := by
  rw [bobPhaseQuadMatrix_def]
  exact (Matrix.posSemidef_vecMulVec_self_star _).isHermitian.complexHomogQuadMatrix _ 0

theorem isHermitian_williePhaseQuadMatrix {N M : ℕ} (net : IRSNetwork N M)
    (w_b : EuclideanSpace ℂ (Fin N)) : (williePhaseQuadMatrix net w_b).IsHermitian := by
  rw [williePhaseQuadMatrix_def]
  exact (Matrix.posSemidef_vecMulVec_self_star _).isHermitian.complexHomogQuadMatrix _ 0

private lemma re_qLift_complexHomogQuadMatrix_add {M : ℕ} (q φ : Fin M → ℂ) (d : ℂ) :
    (star (qLift q) ⬝ᵥ
        Matrix.complexHomogQuadMatrix (Matrix.vecMulVec φ (star φ)) (star d • φ) 0 *ᵥ
          qLift q).re + ‖d‖ ^ 2 = ‖q ⬝ᵥ φ + d‖ ^ 2 := by
  rw [qLift_def, Matrix.sumElim_one_complexHomogQuadMatrix_mulVec, Matrix.complexInhomogQuad_apply,
    add_zero]
  have hst : star φ ⬝ᵥ star q = star (q ⬝ᵥ φ) := by
    simp only [dotProduct, star_sum, star_mul, Pi.star_apply]
  have h1 : (star (star q) ⬝ᵥ Matrix.vecMulVec φ (star φ) *ᵥ star q).re = ‖q ⬝ᵥ φ‖ ^ 2 := by
    rw [star_star, Matrix.vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, hst, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have h2 : (star (star d • φ) ⬝ᵥ star q).re = (q ⬝ᵥ φ * star d).re := by
    rw [star_smul, star_star, smul_dotProduct, smul_eq_mul, hst,
      ← Complex.conj_re (d * star (q ⬝ᵥ φ)), map_mul]
    simp only [← Complex.star_def, star_star, mul_comm]
  rw [h1, h2]; simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, RCLike.star_def, Complex.conj_re, Complex.conj_im]; ring

private lemma dotProduct_irsDiag_mulVec {N M : ℕ} (hI : Fin M → ℂ) (H : Matrix (Fin M) (Fin N) ℂ)
    (w : EuclideanSpace ℂ (Fin N)) (q : Fin M → ℂ) :
    star hI ⬝ᵥ (irsDiag q *ᵥ (H *ᵥ w.ofLp)) = q ⬝ᵥ (fun m ↦ star (hI m) * (H *ᵥ w.ofLp) m) := by
  simp only [dotProduct, Matrix.mulVec, irsDiag_def, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Repaired `\eqref{C_17}` identity for Bob's effective channel gain squared. -/
theorem re_qLift_bobPhaseQuadMatrix_add {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) :
    (star (qLift q) ⬝ᵥ bobPhaseQuadMatrix net w_b *ᵥ qLift q).re + ‖bobDirectGain net w_b‖ ^ 2 =
      ‖effectiveBobGain net q w_b‖ ^ 2 := by
  rw [bobPhaseQuadMatrix_def, re_qLift_complexHomogQuadMatrix_add, effectiveBobGain_eq_cascade,
    bobDirectGain_def, dotProduct_irsDiag_mulVec]; rfl

/-- Repaired `\eqref{C_18}` identity for Willie's effective channel gain squared. -/
theorem re_qLift_williePhaseQuadMatrix_add {N M : ℕ} (net : IRSNetwork N M) (q : Fin M → ℂ)
    (w_b : EuclideanSpace ℂ (Fin N)) :
    (star (qLift q) ⬝ᵥ williePhaseQuadMatrix net w_b *ᵥ qLift q).re +
        ‖willieDirectGain net w_b‖ ^ 2 = ‖effectiveWillieGain net q w_b‖ ^ 2 := by
  rw [williePhaseQuadMatrix_def, re_qLift_complexHomogQuadMatrix_add,
    effectiveWillieGain_eq_cascade, willieDirectGain_def, dotProduct_irsDiag_mulVec]; rfl

/-- Unit-modulus constraint matrix `E_m` over all `M + 1` coordinates `Fin M ⊕ Unit`. -/
def basisDiag {M : ℕ} (m : Fin M ⊕ Unit) : Matrix (Fin M ⊕ Unit) (Fin M ⊕ Unit) ℂ :=
  Matrix.single m m 1
theorem basisDiag_def {M : ℕ} (m : Fin M ⊕ Unit) : basisDiag m = Matrix.single m m 1 := by rfl

private lemma hermTraceInner_basisDiag {M : ℕ} (m : Fin M ⊕ Unit)
    (Q_bar : Matrix (Fin M ⊕ Unit) (Fin M ⊕ Unit) ℂ) :
    Matrix.hermTraceInner (basisDiag m) Q_bar = (Q_bar m m).re := by
  rw [basisDiag_def, Matrix.hermTraceInner_def]; congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single m (fun i _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hi])
    (fun hm ↦ (hm (Finset.mem_univ m)).elim),
    Finset.sum_eq_single m (fun _ _ hj ↦ by simp [hj.symm])
      (fun hm ↦ (hm (Finset.mem_univ m)).elim)]
  simp

/-- **Erratum disproof for literal `\eqref{C_16}`**: writes `star q` instead of `q`. -/
theorem subProblem2_c16_literal_counterexample :
    ∃ (net : IRSNetwork 1 1) (q : Fin 1 → ℂ), UnitModulusPhase q ∧
      Matrix.vecMul (star net.h_IB.ofLp) (irsDiag q * net.H_AI) ≠
        Matrix.vecMul (star q) (Matrix.diagonal (star net.h_IB.ofLp) * net.H_AI) := by
  let net : IRSNetwork 1 1 :=
    { h_AB := 0, h_AW := 0, h_IB := WithLp.toLp 2 ![1], h_IW := 0, H_AI := !![1],
      σB_sq := 1, σW_sq := 1, P_total := 1 }
  let q : Fin 1 → ℂ := fun _ ↦ Complex.I
  refine ⟨net, q, unitModulusPhase_iff.mpr fun _ ↦ by simp [q], fun heq ↦ ?_⟩
  have hl : Matrix.vecMul (star net.h_IB.ofLp) (irsDiag q * net.H_AI) 0 = Complex.I := by
    simp [net, q, irsDiag_def, Matrix.vecMul, dotProduct, Matrix.mul_apply]
  have hr : Matrix.vecMul (star q) (Matrix.diagonal (star net.h_IB.ofLp) * net.H_AI) 0 =
      -Complex.I := by simp [net, q, Matrix.vecMul, dotProduct, Matrix.mul_apply]
  have h0 := congrFun heq 0; rw [hl, hr] at h0
  have him := congrArg Complex.im h0; norm_num at him

/-- Literal matrix `G_B` from `\eqref{GB}` with `diag(h_IB^H)` on both left and right factors. -/
def literalBobQuadMatrix {N M : ℕ} (net : IRSNetwork N M) (w_b : EuclideanSpace ℂ (Fin N)) :
    Matrix (Fin M ⊕ Unit) (Fin M ⊕ Unit) ℂ :=
  let D := Matrix.diagonal (star net.h_IB.ofLp)
  Matrix.fromBlocks (D * net.H_AI * Matrix.vecMulVec w_b.ofLp (star w_b.ofLp) * net.H_AIᴴ * D)
    (Matrix.of fun m _ ↦ (D *ᵥ (net.H_AI *ᵥ w_b.ofLp)) m * (star w_b.ofLp ⬝ᵥ net.h_AB.ofLp))
    (Matrix.of fun _ m ↦ (star net.h_AB.ofLp ⬝ᵥ w_b.ofLp) *
      (star (net.H_AI *ᵥ w_b.ofLp) ᵥ* D) m) 0
theorem literalBobQuadMatrix_def {N M : ℕ} (net : IRSNetwork N M) (w_b : EuclideanSpace ℂ (Fin N)) :
    literalBobQuadMatrix net w_b = let D := Matrix.diagonal (star net.h_IB.ofLp)
      Matrix.fromBlocks (D * net.H_AI * Matrix.vecMulVec w_b.ofLp (star w_b.ofLp) * net.H_AIᴴ * D)
        (Matrix.of fun m _ ↦ (D *ᵥ (net.H_AI *ᵥ w_b.ofLp)) m * (star w_b.ofLp ⬝ᵥ net.h_AB.ofLp))
        (Matrix.of fun _ m ↦ (star net.h_AB.ofLp ⬝ᵥ w_b.ofLp) *
          (star (net.H_AI *ᵥ w_b.ofLp) ᵥ* D) m) 0 := by rfl

/-- **Erratum disproof for literal `\eqref{GB}` and `\eqref{C_17}`**: literal `literalBobQuadMatrix`
can be non-Hermitian and evaluating with `[q; 1]` instead of `[star q; 1]` disagrees with
`‖effectiveBobGain net q w_b‖ ^ 2`. -/
theorem subProblem2_c17_literal_gb_counterexample :
    (∃ (net : IRSNetwork 1 1) (w_b : EuclideanSpace ℂ (Fin 1)) (q : Fin 1 → ℂ),
      UnitModulusPhase q ∧ ¬ (literalBobQuadMatrix net w_b).IsHermitian ∧
      (star (Sum.elim q (fun _ ↦ 1)) ⬝ᵥ literalBobQuadMatrix net w_b *ᵥ
          Sum.elim q (fun _ ↦ 1)).re + ‖bobDirectGain net w_b‖ ^ 2 ≠
        ‖effectiveBobGain net q w_b‖ ^ 2) ∧
    (∃ (net : IRSNetwork 1 1) (w_b : EuclideanSpace ℂ (Fin 1)) (q : Fin 1 → ℂ),
      UnitModulusPhase q ∧
      (star (Sum.elim q (fun _ ↦ 1)) ⬝ᵥ bobPhaseQuadMatrix net w_b *ᵥ
          Sum.elim q (fun _ ↦ 1)).re + ‖bobDirectGain net w_b‖ ^ 2 ≠
        ‖effectiveBobGain net q w_b‖ ^ 2) := by
  refine ⟨?_, ?_⟩
  · let net₁ : IRSNetwork 1 1 :=
      { h_AB := WithLp.toLp 2 ![1], h_AW := 0, h_IB := WithLp.toLp 2 ![Complex.I], h_IW := 0,
        H_AI := !![1], σB_sq := 1, σW_sq := 1, P_total := 1 }
    let w₁ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
    let q₁ : Fin 1 → ℂ := ![1]
    refine ⟨net₁, w₁, q₁, unitModulusPhase_iff.mpr fun m ↦ by fin_cases m; simp [q₁], fun hh ↦ ?_,
      ?_⟩
    · have h12' : Complex.I = -Complex.I := by
        simpa [literalBobQuadMatrix_def, net₁, w₁, Matrix.conjTranspose_apply, Matrix.mulVec,
          Matrix.vecMul, dotProduct] using congrFun (congrFun hh.eq (Sum.inl 0)) (Sum.inr ())
      have him := congrArg Complex.im h12'; norm_num at him
    · have hq : star (Sum.elim q₁ (fun _ ↦ 1)) ⬝ᵥ literalBobQuadMatrix net₁ w₁ *ᵥ
          Sum.elim q₁ (fun _ ↦ 1) = -1 - 2 * Complex.I := by
        simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, Matrix.mulVec,
          Sum.elim_inl, Sum.elim_inr, Pi.star_apply, Fin.default_eq_zero, star_one,
          literalBobQuadMatrix_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply,
          Matrix.conjTranspose_apply]
        simp [net₁, w₁, q₁, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct]; ring
      have hg : effectiveBobGain net₁ q₁ w₁ = 1 - Complex.I := by
        simp [effectiveBobGain_def, net₁, w₁, q₁, dotProduct]; ring
      have hr : ‖effectiveBobGain net₁ q₁ w₁‖ ^ 2 = 2 := by
        rw [← Complex.normSq_eq_norm_sq, hg, Complex.normSq_apply]; norm_num
      have hd : ‖bobDirectGain net₁ w₁‖ ^ 2 = 1 := by simp [bobDirectGain_def, net₁, w₁, dotProduct]
      rw [hq, hd, hr]; norm_num
  · let net₂ : IRSNetwork 1 1 :=
      { h_AB := WithLp.toLp 2 ![Complex.I], h_AW := 0, h_IB := WithLp.toLp 2 ![1], h_IW := 0,
        H_AI := !![1], σB_sq := 1, σW_sq := 1, P_total := 1 }
    let w₂ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
    let q₂ : Fin 1 → ℂ := ![Complex.I]
    refine ⟨net₂, w₂, q₂, unitModulusPhase_iff.mpr fun m ↦ by fin_cases m; simp [q₂], ?_⟩
    have hq2 : Sum.elim q₂ (fun _ : Unit ↦ (1 : ℂ)) = qLift (fun _ : Fin 1 ↦ (-Complex.I)) := by
      ext (i | u); · fin_cases i; simp [q₂]
      · rfl
    have hlhs : (star (Sum.elim q₂ (fun _ ↦ 1)) ⬝ᵥ bobPhaseQuadMatrix net₂ w₂ *ᵥ
        Sum.elim q₂ (fun _ ↦ 1)).re + ‖bobDirectGain net₂ w₂‖ ^ 2 = 4 := by
      rw [hq2, re_qLift_bobPhaseQuadMatrix_add, ← Complex.normSq_eq_norm_sq,
        show effectiveBobGain net₂ (fun _ ↦ -Complex.I) w₂ = -2 * Complex.I by
          simp [effectiveBobGain_def, net₂, w₂, dotProduct]; ring, Complex.normSq_apply]
      norm_num
    have hg : effectiveBobGain net₂ q₂ w₂ = 0 := by
      simp [effectiveBobGain_def, net₂, w₂, q₂, dotProduct]
    rw [hlhs, hg, norm_zero, zero_pow (by norm_num)]; norm_num

/-- **Erratum disproof for L617 and `\eqref{problem1}`/`\eqref{problem1A}`**:
`williePhaseQuadMatrix net w_b` can be indefinite and dropping `+ h_W` admits a rank-1 unit-modulus
feasible `Q_bar` with zero trace pairing while `‖effectiveWillieGain‖ ^ 2 ≠ 0`. -/
theorem subProblem2_gw_indefinite_and_drop_hw_counterexample :
    ∃ (net : IRSNetwork 1 1) (w_b : EuclideanSpace ℂ (Fin 1)) (q : Fin 1 → ℂ),
      0 < net.σB_sq ∧ 0 < net.σW_sq ∧ 0 < net.P_total ∧ UnitModulusPhase q ∧
      ¬ (williePhaseQuadMatrix net w_b).PosSemidef ∧
      let Q_bar := Matrix.vecMulVec (qLift q) (star (qLift q))
      Q_bar.PosSemidef ∧ Q_bar.rank = 1 ∧
        (∀ m : Fin 1 ⊕ Unit, Matrix.hermTraceInner (basisDiag m) Q_bar = 1) ∧
        Matrix.hermTraceInner (williePhaseQuadMatrix net w_b) Q_bar = 0 ∧
        ‖effectiveWillieGain net q w_b‖ ^ 2 ≠ 0 := by
  let net : IRSNetwork 1 1 :=
    { h_AB := 0, h_AW := WithLp.toLp 2 ![1], h_IB := 0, h_IW := WithLp.toLp 2 ![2],
      H_AI := !![1], σB_sq := 1, σW_sq := 1, P_total := 1 }
  let w_b : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
  let q : Fin 1 → ℂ := ![-1]
  let Q_bar := Matrix.vecMulVec (qLift q) (star (qLift q))
  have hgain : effectiveWillieGain net q w_b = -1 := by
    simp [effectiveWillieGain_def, net, w_b, q, dotProduct]; norm_num
  refine ⟨net, w_b, q, zero_lt_one, zero_lt_one, zero_lt_one,
    unitModulusPhase_iff.mpr fun m ↦ by fin_cases m; simp [q], fun hpsd ↦ ?_,
    Matrix.posSemidef_vecMulVec_self_star _,
    rank_vecMulVec_self_star_eq_one (i₀ := Sum.inr ()) (by simp), fun m ↦ ?_, ?_,
    by rw [hgain, norm_neg, norm_one, one_pow]; norm_num⟩
  · have hnn := hpsd.dotProduct_mulVec_nonneg ((![-1] : Fin 1 → ℂ) ⊕ᵥ fun _ ↦ 3)
    have hval : star ((![-1] : Fin 1 → ℂ) ⊕ᵥ fun _ ↦ 3) ⬝ᵥ
        williePhaseQuadMatrix net w_b *ᵥ ((![-1] : Fin 1 → ℂ) ⊕ᵥ fun _ ↦ 3) = ((-8 : ℝ) : ℂ) := by
      rw [williePhaseQuadMatrix_def]
      simp [willieCascadePhi_def, willieDirectGain_def, Matrix.complexHomogQuadMatrix_def,
        net, w_b, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, map_ofNat]; norm_num
    rw [hval, Complex.zero_le_real] at hnn; norm_num at hnn
  · rw [hermTraceInner_basisDiag]
    rcases m with i | u
    · fin_cases i; simp [Matrix.vecMulVec_apply, q]
    · simp [Matrix.vecMulVec_apply]
  · rw [hermTraceInner_vecMulVec_right]
    have hre := re_qLift_williePhaseQuadMatrix_add net q w_b
    have hd : ‖willieDirectGain net w_b‖ ^ 2 = 1 := by
      simp [willieDirectGain_def, net, w_b, dotProduct]
    rw [hgain, norm_neg, norm_one, one_pow, hd] at hre; linarith

/-- Feasibility predicate for Sub-Problem 2 (`\eqref{C_15}`). -/
def SubProblem2Feasible {N M : ℕ} (net : IRSNetwork N M) (w_b : EuclideanSpace ℂ (Fin N))
    (q : Fin M → ℂ) : Prop :=
  ‖effectiveWillieGain net q w_b‖ ^ 2 = 0 ∧ UnitModulusPhase q
theorem subProblem2Feasible_def {N M : ℕ} (net : IRSNetwork N M)
    (w_b : EuclideanSpace ℂ (Fin N)) (q : Fin M → ℂ) : SubProblem2Feasible net w_b q =
      (‖effectiveWillieGain net q w_b‖ ^ 2 = 0 ∧ UnitModulusPhase q) := by rfl
@[simp, grind =] theorem subProblem2Feasible_iff {N M : ℕ} {net : IRSNetwork N M}
    {w_b : EuclideanSpace ℂ (Fin N)} {q : Fin M → ℂ} : SubProblem2Feasible net w_b q ↔
      ‖effectiveWillieGain net q w_b‖ ^ 2 = 0 ∧ UnitModulusPhase q := by rfl

/-- Repaired feasibility predicate for `\eqref{problem1A}` retaining `+ ‖willieDirectGain‖ ^ 2`
and unit-diagonal constraints over all `Fin M ⊕ Unit`. -/
def SubProblem2SDPFeasible {N M : ℕ} (net : IRSNetwork N M) (w_b : EuclideanSpace ℂ (Fin N))
    (Q_bar : Matrix (Fin M ⊕ Unit) (Fin M ⊕ Unit) ℂ) : Prop :=
  Q_bar.PosSemidef ∧
    Matrix.hermTraceInner (williePhaseQuadMatrix net w_b) Q_bar + ‖willieDirectGain net w_b‖ ^ 2 =
      0 ∧ ∀ m : Fin M ⊕ Unit, Matrix.hermTraceInner (basisDiag m) Q_bar = 1
theorem subProblem2SDPFeasible_def {N M : ℕ} (net : IRSNetwork N M)
    (w_b : EuclideanSpace ℂ (Fin N)) (Q_bar : Matrix (Fin M ⊕ Unit) (Fin M ⊕ Unit) ℂ) :
    SubProblem2SDPFeasible net w_b Q_bar = (Q_bar.PosSemidef ∧
      Matrix.hermTraceInner (williePhaseQuadMatrix net w_b) Q_bar +
        ‖willieDirectGain net w_b‖ ^ 2 = 0 ∧
      ∀ m : Fin M ⊕ Unit, Matrix.hermTraceInner (basisDiag m) Q_bar = 1) := by rfl
@[simp, grind =] theorem subProblem2SDPFeasible_iff {N M : ℕ} {net : IRSNetwork N M}
    {w_b : EuclideanSpace ℂ (Fin N)} {Q_bar : Matrix (Fin M ⊕ Unit) (Fin M ⊕ Unit) ℂ} :
    SubProblem2SDPFeasible net w_b Q_bar ↔ Q_bar.PosSemidef ∧
      Matrix.hermTraceInner (williePhaseQuadMatrix net w_b) Q_bar +
        ‖willieDirectGain net w_b‖ ^ 2 = 0 ∧
      ∀ m : Fin M ⊕ Unit, Matrix.hermTraceInner (basisDiag m) Q_bar = 1 := by rfl

/-- Rank-one lifting from Sub-Problem 2 (`\eqref{C_15}`) to repaired `\eqref{problem1A}`. -/
theorem subProblem2_rankOneLift {N M : ℕ} (net : IRSNetwork N M)
    (w_b : EuclideanSpace ℂ (Fin N)) {q : Fin M → ℂ} (hFeas : SubProblem2Feasible net w_b q) :
    let Q_bar := Matrix.vecMulVec (qLift q) (star (qLift q))
    SubProblem2SDPFeasible net w_b Q_bar ∧ Q_bar.rank = 1 ∧
      Matrix.hermTraceInner (bobPhaseQuadMatrix net w_b) Q_bar +
        ‖bobDirectGain net w_b‖ ^ 2 = ‖effectiveBobGain net q w_b‖ ^ 2 := by
  intro Q_bar; rw [subProblem2Feasible_iff, unitModulusPhase_iff] at hFeas
  refine ⟨subProblem2SDPFeasible_iff.mpr ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_, fun m ↦ ?_⟩,
    rank_vecMulVec_self_star_eq_one (i₀ := Sum.inr ()) (by simp), ?_⟩
  · rw [hermTraceInner_vecMulVec_right, re_qLift_williePhaseQuadMatrix_add]; exact hFeas.1
  · rw [hermTraceInner_basisDiag]
    rcases m with i | u
    · simp only [Q_bar, Matrix.vecMulVec_apply, Pi.star_apply, qLift_inl, star_star]
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq, hFeas.2 i, one_pow]
    · simp [Q_bar, Matrix.vecMulVec_apply]
  · rw [hermTraceInner_vecMulVec_right, re_qLift_bobPhaseQuadMatrix_add]

/-- Exact rank-1 recovery from repaired `\eqref{problem1A}` back to `\eqref{C_15}`. -/
theorem subProblem2_rankOne_recover {N M : ℕ} (net : IRSNetwork N M)
    (w_b : EuclideanSpace ℂ (Fin N)) {Q_bar : Matrix (Fin M ⊕ Unit) (Fin M ⊕ Unit) ℂ}
    (hFeas : SubProblem2SDPFeasible net w_b Q_bar) (hrank : Q_bar.rank ≤ 1) :
    ∃ q : Fin M → ℂ, Q_bar = Matrix.vecMulVec (qLift q) (star (qLift q)) ∧
      SubProblem2Feasible net w_b q ∧ ‖effectiveBobGain net q w_b‖ ^ 2 =
        Matrix.hermTraceInner (bobPhaseQuadMatrix net w_b) Q_bar +
          ‖bobDirectGain net w_b‖ ^ 2 := by
  rw [subProblem2SDPFeasible_iff] at hFeas
  obtain ⟨v, hv⟩ := exists_vecMulVec_of_posSemidef_of_rank_le_one hFeas.1 hrank
  have hnorm (m : Fin M ⊕ Unit) : ‖v.ofLp m‖ = 1 := by
    have hm := hFeas.2.2 m; rw [hv, hermTraceInner_basisDiag] at hm
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq] at hm
    nlinarith [norm_nonneg (v.ofLp m)]
  let α : ℂ := v.ofLp (Sum.inr ())
  have hα_norm : ‖α‖ = 1 := hnorm (Sum.inr ())
  have hα_ne : α ≠ 0 := fun h0 ↦ by simp [h0] at hα_norm
  have hα_mul : α⁻¹ * star α⁻¹ = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_inv, hα_norm]; norm_num
  let q : Fin M → ℂ := fun m ↦ star (α⁻¹ * v.ofLp (Sum.inl m))
  have hqLift_eq : qLift q = α⁻¹ • v.ofLp := by
    ext (i | u); · simp [q]
    · simp [α, inv_mul_cancel₀ hα_ne]
  have hQ_eq : Q_bar = Matrix.vecMulVec (qLift q) (star (qLift q)) := by
    rw [hqLift_eq, hv]; ext i j
    simp only [Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_smul]
    rw [← one_mul (v.ofLp i * star (v.ofLp j)), ← hα_mul]; ring
  refine ⟨q, hQ_eq, ⟨?_, unitModulusPhase_iff.mpr fun m ↦ by
    simp only [q, norm_star, norm_mul, norm_inv, hα_norm, hnorm (Sum.inl m), inv_one, mul_one]⟩, ?_⟩
  · rw [← re_qLift_williePhaseQuadMatrix_add, ← hermTraceInner_vecMulVec_right, ← hQ_eq]
    exact hFeas.2.1
  · rw [← re_qLift_bobPhaseQuadMatrix_add, ← hermTraceInner_vecMulVec_right, ← hQ_eq]

/-- Algorithm 2 initialization `(w_b^{(0)}, q^{(0)})`, with `q^{(0)} = 1_M` (fixing `1_N`). -/
noncomputable def alg2Init {N M : ℕ} (net : IRSNetwork N M) :
    EuclideanSpace ℂ (Fin N) × (Fin M → ℂ) :=
  (((Real.sqrt net.P_total / ‖net.h_AB‖ : ℝ) : ℂ) • net.h_AB, fun _ ↦ 1)
theorem alg2Init_def {N M : ℕ} (net : IRSNetwork N M) : alg2Init net =
    (((Real.sqrt net.P_total / ‖net.h_AB‖ : ℝ) : ℂ) • net.h_AB, fun _ ↦ 1) := by rfl

theorem powerConstraint_alg2Init {N M : ℕ} (net : IRSNetwork N M) (hP : 0 ≤ net.P_total) :
    PowerConstraint net.P_total (alg2Init net).1 := by
  rw [powerConstraint_iff, alg2Init_def]
  by_cases h0 : ‖net.h_AB‖ = 0
  · simp [h0, hP]
  · rw [norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      div_mul_cancel₀ _ h0, Real.sq_sqrt hP]

theorem unitModulusPhase_alg2Init {N M : ℕ} (net : IRSNetwork N M) :
    UnitModulusPhase (alg2Init net).2 := by
  rw [unitModulusPhase_iff, alg2Init_def]; intro _; simp

/-- Algorithm 2 per-iteration feasibility and `bobRate` monotonicity invariant. -/
theorem alg2_step_monotone {N M : ℕ} (net : IRSNetwork N M) (hσB : 0 < net.σB_sq)
    {q₀ q₁ : Fin M → ℂ} {w₀ w₁ : EuclideanSpace ℂ (Fin N)}
    (hFeas₀ : PerfectWCSIReformFeasible net q₀ w₀) (hSub1 : SubProblem1Feasible net q₀ w₁)
    (hMono1 : ‖effectiveBobGain net q₀ w₀‖ ^ 2 ≤ ‖effectiveBobGain net q₀ w₁‖ ^ 2)
    (hSub2 : SubProblem2Feasible net w₁ q₁)
    (hMono2 : ‖effectiveBobGain net q₀ w₁‖ ^ 2 ≤ ‖effectiveBobGain net q₁ w₁‖ ^ 2) :
    PerfectWCSIReformFeasible net q₀ w₁ ∧ PerfectWCSIReformFeasible net q₁ w₁ ∧
      bobRate net q₀ w₀ ≤ bobRate net q₀ w₁ ∧ bobRate net q₀ w₁ ≤ bobRate net q₁ w₁ ∧
      bobRate net q₀ w₀ ≤ bobRate net q₁ w₁ := by
  rw [perfectWCSIReformFeasible_iff] at hFeas₀
  rw [subProblem1Feasible_iff] at hSub1; rw [subProblem2Feasible_iff] at hSub2
  have hR1 := (bobRate_le_bobRate_iff net hσB q₀ q₀ w₀ w₁).mpr hMono1
  have hR2 := (bobRate_le_bobRate_iff net hσB q₀ q₁ w₁ w₁).mpr hMono2
  exact ⟨⟨hSub1.1, hSub1.2, hFeas₀.2.2⟩, ⟨hSub2.1, hSub1.2, hSub2.2⟩, hR1, hR2, hR1.trans hR2⟩

end Papers.arxiv_2109_00324
