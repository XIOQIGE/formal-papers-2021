module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Freire, Xiangru Xu, "Flatness-based
   Quadcopter Trajectory Planning and Tracking with Continuous-time Safety Guarantees",
   arXiv:2111.00951 (v1), https://arxiv.org/abs/2111.00951, DOI:
   https://doi.org/10.1109/TCST.2023.3250954. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BSplineCalculus
public import Mathlib.Analysis.Convex.Hull

/-!
# Clamped B-Spline Curves, Virtual Control Points (`B_r`), and Convex Inclusion

This module formalizes Section II.B, Section III, and Appendix A of
`arXiv:2111.00951v1` directly on `BSpline.basis` and `BSpline.zBasis` from `PaperLib`:

1. **Clamped & uniform knot vectors**: `IsPaperKnotSeq τ d N` (`\eqref{clamped}`) and
   `IsClampedUniform τ d N`, verified against `BSpline.clampedUniformKnot`.
2. **Appendix A matrix `B_r = M_{d, d-r} C_r` & Definition 1 VCPs**: explicit construction of
   `fM`, `MMat`, `CMat`, `BMat` (`B_r`) and `vcp τ d N P r j` (`P^{(r)}_j`), proving equality
   `P^{(r)} = P * B_r` and boundary zero columns for `j < r` and `j > N`.
3. **Strong Convexity (`Lemma 2`) & Convex Set Inclusion
   (`Proposition 1`)**: `\eqref{convex}`, `\eqref{strong_convex}`, `\eqref{smooth_strong_convex}`,
   and both global (`\eqref{inclusion_global}`) and local (`\eqref{inclusion_local}`) convex set
   inclusion.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2111_00951

/-! ### 1. Clamped and Uniform Knot Vectors -/

/-- A clamped B-spline knot vector `τ : ℕ → ℝ` of degree `d` with `N + 1` control points
(`v = N + d + 1`, `d ≤ N`): nondecreasing, `τ_0 = ... = τ_d`, and `τ_{N+1} = ... = τ_{N+d+1}`. -/
def IsPaperKnotSeq (τ : ℕ → ℝ) (d N : ℕ) : Prop :=
  0 < d ∧ d ≤ N ∧ Monotone τ ∧
    (∀ j ≤ d, τ j = τ 0) ∧
    (∀ j, N + 1 ≤ j → j ≤ N + d + 1 → τ j = τ (N + d + 1))

theorem isPaperKnotSeq_iff (τ : ℕ → ℝ) (d N : ℕ) :
    IsPaperKnotSeq τ d N ↔
      0 < d ∧ d ≤ N ∧ Monotone τ ∧
        (∀ j ≤ d, τ j = τ 0) ∧
        (∀ j, N + 1 ≤ j → j ≤ N + d + 1 → τ j = τ (N + d + 1)) := Iff.rfl

/-- Clamped uniform knot sequence satisfying Eq. `\eqref{clamped}` and `\eqref{uniform}` with
nondegenerate domain `τ_0 < τ_v`. -/
def IsClampedUniform (τ : ℕ → ℝ) (d N : ℕ) : Prop :=
  IsPaperKnotSeq τ d N ∧ τ 0 < τ (N + d + 1) ∧
    ∀ j, d ≤ j → j ≤ N → τ (j + 1) - τ j = τ (d + 1) - τ d

/-- `BSpline.clampedUniformKnot N d a b` satisfies `IsClampedUniform` whenever `0 < d`, `d ≤ N`,
and `a < b`. -/
theorem isClampedUniform_clampedUniformKnot {d N : ℕ} (hd : 0 < d) (hdN : d ≤ N)
    {a b : ℝ} (hab : a < b) :
    IsClampedUniform (BSpline.clampedUniformKnot N d a b) d N := by
  set τ := BSpline.clampedUniformKnot N d a b
  have hk_mono : Monotone τ := BSpline.monotone_clampedUniformKnot N d hab.le
  have hk0 : τ 0 = a := BSpline.clampedUniformKnot_of_le N d a b (Nat.zero_le d)
  have hkv : τ (N + d + 1) = b := BSpline.clampedUniformKnot_of_ge hdN a b (by omega)
  have hpaper : IsPaperKnotSeq τ d N :=
    ⟨hd, hdN, hk_mono, fun j hj ↦ (BSpline.clampedUniformKnot_of_le N d a b hj).trans hk0.symm,
      fun j hj _ ↦ (BSpline.clampedUniformKnot_of_ge hdN a b hj).trans hkv.symm⟩
  refine ⟨hpaper, by simpa [hk0, hkv] using hab, fun j hdj hjN ↦ ?_⟩
  have hstep : ∀ k, d ≤ k → k ≤ N →
      τ (k + 1) - τ k = (b - a) / ((N - d + 1 : ℕ) : ℝ) := fun k hdk hkN ↦ by
    have hk_sub : τ k = a + ((k - d : ℕ) : ℝ) / ((N - d + 1 : ℕ) : ℝ) * (b - a) := by
      rcases eq_or_lt_of_le hdk with rfl | hdk'
      · simp [τ]
      · dsimp only [τ]
        rw [BSpline.clampedUniformKnot_def]
        split_ifs <;> first | omega | rfl
    have hk1_sub : τ (k + 1) = a + ((k + 1 - d : ℕ) : ℝ) / ((N - d + 1 : ℕ) : ℝ) * (b - a) := by
      rcases eq_or_lt_of_le hkN with hk_eq | hkN'
      · dsimp [τ]
        rw [hk_eq, BSpline.clampedUniformKnot_of_ge hdN a b le_rfl]
        have hden : ((N - d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hnum : ((N + 1 - d : ℕ) : ℝ) = ((N - d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        rw [hnum, div_self hden, one_mul, add_sub_cancel]
      · dsimp only [τ]
        rw [BSpline.clampedUniformKnot_def]
        split_ifs <;> first | omega | rfl
    rw [hk1_sub, hk_sub]
    have hdiff : ((k + 1 - d : ℕ) : ℝ) - ((k - d : ℕ) : ℝ) = 1 := by
      have : k + 1 - d = k - d + 1 := by omega
      rw [this]; push_cast; ring
    linear_combination (b - a) / ((N - d + 1 : ℕ) : ℝ) * hdiff
  rw [hstep j hdj hjN, hstep d le_rfl hdN]

theorem strictMonoOn_of_isClampedUniform {τ : ℕ → ℝ} {d N : ℕ}
    (h : IsClampedUniform τ d N) : StrictMonoOn τ (Set.Icc d (N + 1)) := by
  rcases h with ⟨⟨_, hdN, hk_mono, hlo, hhi⟩, hlt, hunif⟩
  have hstep_pos : 0 < τ (d + 1) - τ d := by
    have hsum : τ (N + 1) - τ d = ((N + 1 - d : ℕ) : ℝ) * (τ (d + 1) - τ d) := by
      have hrec : ∀ m ≤ N + 1 - d,
          τ (d + m) - τ d = (m : ℝ) * (τ (d + 1) - τ d) := fun m hm ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          have h1 := ih (Nat.le_of_succ_le hm)
          have h2 := hunif (d + m) (by omega) (by omega)
          rw [show d + (m + 1) = d + m + 1 by omega]
          push_cast; linarith
      simpa [show d + (N + 1 - d) = N + 1 by omega] using hrec (N + 1 - d) le_rfl
    have hdiff_pos : 0 < τ (N + 1) - τ d := by
      rw [hlo d le_rfl, hhi (N + 1) le_rfl (by omega)]
      exact sub_pos.mpr hlt
    have hm_pos : (0 : ℝ) < ((N + 1 - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  intro i hi j hj hij
  have h1 : τ i < τ (i + 1) := by
    have hi1 := hi.1
    have hj2 := hj.2
    have := hunif i hi1 (by omega)
    linarith
  exact h1.trans_le (hk_mono hij)

/-! ### 2. Appendix A Matrix `B_r = M_{d, d-r} C_r` and Virtual Control Points -/

/-- Step matrix `f_M(τ, d, N, i) ∈ ℝ^{(N - i + 2) × (N - i + 1)}` (Appendix A). -/
noncomputable def fM (τ : ℕ → ℝ) (d N i : ℕ) :
    Matrix (Fin (N - i + 2)) (Fin (N - i + 1)) ℝ :=
  fun r c ↦
    let a := ((d - i + 1 : ℕ) : ℝ) / (τ (c.1 + d + 1) - τ (c.1 + i))
    if r.1 = c.1 then -a else if r.1 = c.1 + 1 then a else 0

/-- Matrix `M_{d, d-r} ∈ ℝ^{(N + 1) × (N - r + 1)}` (Appendix A). -/
noncomputable def MMat (τ : ℕ → ℝ) (d N : ℕ) : (r : ℕ) → Matrix (Fin (N + 1)) (Fin (N - r + 1)) ℝ
  | 0 => 1
  | r + 1 =>
      if h : r + 1 ≤ N then
        have heq1 : N - r + 1 = N - (r + 1) + 2 := by omega
        (MMat τ d N r).reindex (Equiv.refl _) (finCongr heq1) * fM τ d N (r + 1)
      else 0

/-- Zero-padding matrix `C_r = [0_{(N+1-r)×r} | I_{N+1-r} | 0_{(N+1-r)×r}]` (Appendix A). -/
def CMat (N r : ℕ) : Matrix (Fin (N - r + 1)) (Fin (N + r + 1)) ℝ :=
  fun i j ↦ if j.1 = i.1 + r then 1 else 0

/-- Derivative transformation matrix `B_r = M_{d, d-r} C_r ∈ ℝ^{(N+1) × (N+r+1)}`
(Appendix A). -/
noncomputable def BMat (τ : ℕ → ℝ) (d N r : ℕ) : Matrix (Fin (N + 1)) (Fin (N + r + 1)) ℝ :=
  MMat τ d N r * CMat N r

/-- Recursive definition of `r`-th order virtual control points `P^{(r)}_j` for `0 ≤ j ≤ N + r`,
matching `∑ i, BMat τ d N r i j • P i`. -/
noncomputable def vcp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (d N : ℕ) (P : ℕ → E) : ℕ → ℕ → E
  | 0, j => if j ≤ N then P j else 0
  | r + 1, j =>
      if r + 1 ≤ j ∧ j ≤ N then
        (((d - r : ℕ) : ℝ) / (τ (j + d - r) - τ j)) •
          (vcp τ d N P r j - vcp τ d N P r (j - 1))
      else 0

@[simp] theorem vcp_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (d N : ℕ) (P : ℕ → E) (j : ℕ) :
    vcp τ d N P 0 j = if j ≤ N then P j else 0 := rfl

@[simp] theorem vcp_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (d N : ℕ) (P : ℕ → E) (r j : ℕ) :
    vcp τ d N P (r + 1) j =
      if r + 1 ≤ j ∧ j ≤ N then
        (((d - r : ℕ) : ℝ) / (τ (j + d - r) - τ j)) •
          (vcp τ d N P r j - vcp τ d N P r (j - 1))
      else 0 := rfl

theorem vcp_eq_zero_of_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (d N : ℕ) (P : ℕ → E) {r j : ℕ} (hj : j < r) :
    vcp τ d N P r j = 0 := by
  cases r with
  | zero => omega
  | succ r =>
    simp only [vcp_succ]
    split_ifs with h
    · omega
    · rfl

theorem vcp_eq_zero_of_gt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (d N : ℕ) (P : ℕ → E) {r j : ℕ} (hj : N < j) :
    vcp τ d N P r j = 0 := by
  cases r with
  | zero =>
    simp only [vcp_zero]
    split_ifs with h
    · omega
    · rfl
  | succ r =>
    simp only [vcp_succ]
    split_ifs with h
    · omega
    · rfl

private theorem unpadded_vcp_eq_MMat {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (d N : ℕ) (P : ℕ → E) (r : ℕ) (hrd : r ≤ d) (hrN : r ≤ N) :
    ∀ k : Fin (N - r + 1),
      vcp τ d N P r (k.1 + r) = ∑ i : Fin (N + 1), MMat τ d N r i k • P i.1 := by
  induction r with
  | zero =>
    intro k
    have hk : k.1 ≤ N := by omega
    simp only [vcp_zero, add_zero, hk, ↓reduceIte, MMat, Matrix.one_apply]
    rw [Finset.sum_eq_single (⟨k.1, by omega⟩ : Fin (N + 1))]
    · simp
    · intro i _ hi
      have hne : i ≠ k := fun h ↦ hi (Fin.ext (congrArg Fin.val h))
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  | succ r ih =>
    intro k
    have hrN' : r ≤ N := Nat.le_of_succ_le hrN
    have ih' := ih (Nat.le_of_succ_le hrd) hrN'
    have hcond : r + 1 ≤ k.1 + (r + 1) ∧ k.1 + (r + 1) ≤ N := ⟨by omega, by omega⟩
    simp only [vcp_succ, hcond, and_self, ↓reduceIte]
    have hidx1 : (k.1 + (r + 1)) + d - r = k.1 + d + 1 := by omega
    have hidx2 : k.1 + (r + 1) - 1 = k.1 + r := by omega
    have hidx3 : (d - r : ℕ) = d - (r + 1) + 1 := by omega
    rw [hidx1, hidx2, hidx3]
    set a : ℝ := ((d - (r + 1) + 1 : ℕ) : ℝ) / (τ (k.1 + d + 1) - τ (k.1 + (r + 1)))
    have h1 := ih' ⟨k.1 + 1, by omega⟩
    have h0 := ih' ⟨k.1, by omega⟩
    rw [show (k.1 + 1) + r = k.1 + (r + 1) by omega] at h1
    rw [h1, h0, ← Finset.sum_sub_distrib, Finset.smul_sum]
    simp only [MMat, hrN, ↓reduceDIte, Matrix.mul_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, finCongr_symm, finCongr_apply, fM]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul, smul_smul]
    congr 1
    have hsum_fM : ∑ x : Fin (N - (r + 1) + 2),
        MMat τ d N r i ⟨x.1, by omega⟩ *
          (if x.1 = k.1 then -a else if x.1 = k.1 + 1 then a else 0) =
        MMat τ d N r i ⟨k.1, by omega⟩ * (-a) +
          MMat τ d N r i ⟨k.1 + 1, by omega⟩ * a := by
      let x0 : Fin (N - (r + 1) + 2) := ⟨k.1, by omega⟩
      let x1 : Fin (N - (r + 1) + 2) := ⟨k.1 + 1, by omega⟩
      have hx01 : x0 ≠ x1 := fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self k.1) (congrArg Fin.val h)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hx01.symm, Finset.mem_univ x1⟩)]
      have hrest : ∑ x ∈ (Finset.univ.erase x0).erase x1,
          MMat τ d N r i ⟨x.1, by omega⟩ *
            (if x.1 = k.1 then -a else if x.1 = k.1 + 1 then a else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hnx1 : x.1 ≠ k.1 + 1 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
        have hnx0 : x.1 ≠ k.1 :=
          fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
        simp [hnx0, hnx1]
      have hx0_eval : (if x0.1 = k.1 then -a else if x0.1 = k.1 + 1 then a else 0) = -a := by
        simp [x0]
      have hx1_eval : (if x1.1 = k.1 then -a else if x1.1 = k.1 + 1 then a else 0) = a := by
        simp [x1]
      rw [hrest, add_zero, hx0_eval, hx1_eval]
    have hcast_eq : ∑ x : Fin (N - (r + 1) + 2),
        MMat τ d N r i (Fin.cast (by omega) x) *
          (if x.1 = k.1 then -a else if x.1 = k.1 + 1 then a else 0) =
        MMat τ d N r i ⟨k.1, by omega⟩ * (-a) +
          MMat τ d N r i ⟨k.1 + 1, by omega⟩ * a := by
      rw [← hsum_fM]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 2
    rw [show ((d - (r + 1) + 1 : ℕ) : ℝ) / (τ (k.1 + d + 1) - τ (k.1 + (r + 1))) = a from rfl,
      hcast_eq]
    ring

/-- **Matrix-VCP correspondence (Definition 1, `\eqref{virtual_cp_eq}`)**: for `r ≤ d` and
`r ≤ N`, column `j` of `P B_r` equals `vcp τ d N P r j`. -/
theorem vcp_eq_sum_BMat {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (d N : ℕ) (P : ℕ → E) {r : ℕ} (hrd : r ≤ d) (hrN : r ≤ N)
    (j : Fin (N + r + 1)) :
    vcp τ d N P r j.1 = ∑ i : Fin (N + 1), BMat τ d N r i j • P i.1 := by
  have hB : ∀ i : Fin (N + 1), BMat τ d N r i j =
      if h : r ≤ j.1 ∧ j.1 ≤ N then MMat τ d N r i ⟨j.1 - r, by omega⟩ else 0 := by
    intro i
    simp only [BMat, Matrix.mul_apply, CMat]
    split_ifs with h
    · rw [Finset.sum_eq_single (a := (⟨j.1 - r, by omega⟩ : Fin (N - r + 1)))]
      · simp [Nat.sub_add_cancel h.1]
      · intro k _ hk
        have hne : j.1 ≠ k.1 + r := fun hEq ↦ hk (Fin.ext (by dsimp; omega))
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : j.1 ≠ k.1 + r := by omega
      simp [hne]
  simp_rw [hB]
  split_ifs with h
  · have hsub := unpadded_vcp_eq_MMat τ d N P r hrd hrN ⟨j.1 - r, by omega⟩
    simpa [Nat.sub_add_cancel h.1] using hsub
  · simp only [zero_smul, Finset.sum_const_zero]
    rcases not_and_or.mp h with hlt | hgt
    · exact vcp_eq_zero_of_lt τ d N P (Nat.lt_of_not_ge hlt)
    · exact vcp_eq_zero_of_gt τ d N P (Nat.lt_of_not_ge hgt)

/-! ### 3. B-Spline Curves, Knot Extension, Strong Convexity (Lemma 2), and Inclusion (Prop. 1) -/

/-- `r`-th derivative B-spline curve `s^{(r)}(t) = ∑_{j=0}^{N+r} λ_{j, d-r}(t) • P^{(r)}_j`
(Eq. `\eqref{b-spline_curve}`). -/
noncomputable def bsplineDerivCurve {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (d N : ℕ) (P : ℕ → E) (r : ℕ) (t : ℝ) : E :=
  ∑ j ∈ Finset.range (N + r + 1), BSpline.basis τ (d - r) j t • vcp τ d N P r j

theorem bsplineDerivCurve_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (d N : ℕ) (P : ℕ → E) (r : ℕ) (t : ℝ) :
    bsplineDerivCurve τ d N P r t =
      ∑ j ∈ Finset.range (N + r + 1), BSpline.basis τ (d - r) j t • vcp τ d N P r j := rfl

/-- B-spline curve `s(t) = s^{(0)}(t) = ∑_{j=0}^{N} λ_{j, d}(t) • P_j`. -/
noncomputable def bsplineCurve {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (d N : ℕ) (P : ℕ → E) (t : ℝ) : E :=
  ∑ j ∈ Finset.range (N + 1), BSpline.basis τ d j t • P j

theorem bsplineCurve_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (d N : ℕ) (P : ℕ → E) (t : ℝ) :
    bsplineCurve τ d N P t =
      ∑ j ∈ Finset.range (N + 1), BSpline.basis τ d j t • P j := rfl

theorem bsplineDerivCurve_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℕ → ℝ) (d N : ℕ) (P : ℕ → E) (t : ℝ) :
    bsplineDerivCurve τ d N P 0 t = bsplineCurve τ d N P t := by
  simp only [bsplineDerivCurve, bsplineCurve, Nat.sub_zero, Nat.add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp [vcp_zero, hjN]

/-- Extension of `τ : ℕ → ℝ` to `ℤ → ℝ` by clamping negative indices to `τ 0`. -/
def extKnot (τ : ℕ → ℝ) (k : ℤ) : ℝ := τ k.toNat

theorem extKnot_apply (τ : ℕ → ℝ) (k : ℤ) : extKnot τ k = τ k.toNat := rfl

theorem monotone_extKnot {τ : ℕ → ℝ} (hτ : Monotone τ) : Monotone (extKnot τ) :=
  fun _ _ h ↦ hτ (Int.toNat_le_toNat h)

/-- Bridge between `BSpline.basis` on `ℕ → ℝ` and `BSpline.zBasis` on `ℤ → ℝ`. -/
theorem basis_eq_zBasis_extKnot (τ : ℕ → ℝ) (p n : ℕ) (x : ℝ) :
    BSpline.basis τ p n x = BSpline.zBasis (extKnot τ) p ((n + 1 : ℕ) : ℤ) x := by
  have hz := BSpline.zBasis_eq_basis_shift (extKnot τ) 1 p n x
  have hshift : (fun j : ℕ ↦ extKnot τ (1 + (j : ℤ) - 1)) = τ := by
    ext j
    simp [extKnot]
  rw [hshift] at hz
  rw [← hz]
  congr 1
  omega

/-- **Property P2/P3 active-span formula**: on `[τ_i, τ_{i+1})` with `d ≤ i ≤ N` and `r ≤ d`,
only indices `j ∈ [i - d + r, i]` contribute to `bsplineDerivCurve τ d N P r t`, and their
basis weights sum to `1`. -/
theorem bsplineDerivCurve_eq_sum_Icc_of_mem_Ico {E : Type*} [AddCommGroup E] [Module ℝ E]
    {τ : ℕ → ℝ} {d N r i : ℕ} (hτ : IsPaperKnotSeq τ d N) (hr : r ≤ d)
    (hdi : d ≤ i) (hiN : i ≤ N) (P : ℕ → E) {t : ℝ} (ht : t ∈ Set.Ico (τ i) (τ (i + 1))) :
    bsplineDerivCurve τ d N P r t =
        ∑ j ∈ Finset.Icc (i - d + r) i, BSpline.basis τ (d - r) j t • vcp τ d N P r j ∧
      ∑ j ∈ Finset.Icc (i - d + r) i, BSpline.basis τ (d - r) j t = 1 := by
  have hk_mono := hτ.2.2.1
  have hsub : Finset.Icc (i - d + r) i ⊆ Finset.range (N + r + 1) := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    exact Finset.mem_range.mpr (by omega)
  have hvanish : ∀ j ∈ Finset.range (N + r + 1), j ∉ Finset.Icc (i - d + r) i →
      BSpline.basis τ (d - r) j t = 0 := by
    intro j _ hnot
    rw [Finset.mem_Icc] at hnot
    rcases not_and_or.mp hnot with hlt | hgt
    · have hle : j + (d - r) + 1 ≤ i := by omega
      exact BSpline.basis_eq_zero_of_le hk_mono ((hk_mono hle).trans ht.1)
    · have hle : i + 1 ≤ j := by omega
      exact BSpline.basis_eq_zero_of_lt hk_mono (ht.2.trans_le (hk_mono hle))
  have hsum_eq : bsplineDerivCurve τ d N P r t =
      ∑ j ∈ Finset.Icc (i - d + r) i, BSpline.basis τ (d - r) j t • vcp τ d N P r j := by
    rw [bsplineDerivCurve]
    symm
    refine Finset.sum_subset hsub fun j hj hnot ↦ ?_
    rw [hvanish j hj hnot, zero_smul]
  have hp_le : d - r ≤ N + r := by omega
  have ht_full : t ∈ Set.Ico (τ (d - r)) (τ (N + r + 1)) :=
    ⟨(hk_mono (by omega : d - r ≤ i)).trans ht.1,
      ht.2.trans_le (hk_mono (by omega : i + 1 ≤ N + r + 1))⟩
  have hpart : ∑ j ∈ Finset.range (N + r + 1), BSpline.basis τ (d - r) j t = 1 :=
    BSpline.sum_basis_eq_one hk_mono hp_le ht_full
  have hpart_Icc : ∑ j ∈ Finset.Icc (i - d + r) i, BSpline.basis τ (d - r) j t = 1 := by
    rw [← hpart]
    exact Finset.sum_subset hsub fun j hj hnot ↦ hvanish j hj hnot
  exact ⟨hsum_eq, hpart_Icc⟩

/-- **Lemma 2**: for a clamped B-spline curve and `r ≤ d`,
`(1)` `\eqref{convex}` `s^{(r)}(t) ∈ Conv{P^{(r)}_0,...,P^{(r)}_{N+r}}` on `[τ_0, τ_v)`,
`(2)` `\eqref{strong_convex}` `s^{(r)}(t) ∈ Conv{P^{(r)}_{i-d+r},...,P^{(r)}_i}` on
`[τ_i, τ_{i+1})` for `d ≤ i ≤ N`, and `(3)` `\eqref{smooth_strong_convex}`
`s^{(r)}(t) ∈ Conv{P^{(r)}_r,...,P^{(r)}_N}` on `[τ_0, τ_v)`. -/
theorem smooth_strong_convexity {E : Type*} [AddCommGroup E] [Module ℝ E]
    {τ : ℕ → ℝ} {d N r : ℕ} (hτ : IsPaperKnotSeq τ d N) (hr : r ≤ d) (P : ℕ → E) :
    (∀ t ∈ Set.Ico (τ 0) (τ (N + d + 1)),
      bsplineDerivCurve τ d N P r t ∈
        convexHull ℝ (vcp τ d N P r '' (Finset.range (N + r + 1) : Set ℕ))) ∧
    (∀ i, d ≤ i → i ≤ N → ∀ t ∈ Set.Ico (τ i) (τ (i + 1)),
      bsplineDerivCurve τ d N P r t ∈
        convexHull ℝ (vcp τ d N P r '' (Finset.Icc (i - d + r) i : Set ℕ))) ∧
    (∀ t ∈ Set.Ico (τ 0) (τ (N + d + 1)),
      bsplineDerivCurve τ d N P r t ∈
        convexHull ℝ (vcp τ d N P r '' (Finset.Icc r N : Set ℕ))) := by
  rcases hτ with ⟨hd, hdN, hk_mono, hlo, hhi⟩
  have hτ' : IsPaperKnotSeq τ d N := ⟨hd, hdN, hk_mono, hlo, hhi⟩
  have h1 : ∀ t ∈ Set.Ico (τ 0) (τ (N + d + 1)),
      bsplineDerivCurve τ d N P r t ∈
        convexHull ℝ (vcp τ d N P r '' (Finset.range (N + r + 1) : Set ℕ)) := by
    intro t ht
    have ht' : t ∈ Set.Ico (τ (d - r)) (τ (N + r + 1)) := by
      rw [hlo (d - r) (Nat.sub_le d r),
        hhi (N + r + 1) (by omega) (by omega)]
      exact ht
    have hsum := BSpline.sum_basis_eq_one hk_mono (by omega : d - r ≤ N + r) ht'
    exact (convex_convexHull ℝ _).sum_mem
      (fun j _ ↦ BSpline.basis_nonneg hk_mono (d - r) j t) hsum
      fun j hj ↦ subset_convexHull ℝ _ ⟨j, by simpa using hj, rfl⟩
  have h2 : ∀ i, d ≤ i → i ≤ N → ∀ t ∈ Set.Ico (τ i) (τ (i + 1)),
      bsplineDerivCurve τ d N P r t ∈
        convexHull ℝ (vcp τ d N P r '' (Finset.Icc (i - d + r) i : Set ℕ)) := by
    intro i hdi hiN t ht
    obtain ⟨hcur, hsum⟩ := bsplineDerivCurve_eq_sum_Icc_of_mem_Ico hτ' hr hdi hiN P ht
    rw [hcur]
    exact (convex_convexHull ℝ _).sum_mem
      (fun j _ ↦ BSpline.basis_nonneg hk_mono (d - r) j t) hsum
      fun j hj ↦ subset_convexHull ℝ _ ⟨j, by simpa using hj, rfl⟩
  have h3 : ∀ t ∈ Set.Ico (τ 0) (τ (N + d + 1)),
      bsplineDerivCurve τ d N P r t ∈
        convexHull ℝ (vcp τ d N P r '' (Finset.Icc r N : Set ℕ)) := by
    intro t ht
    have ht_ext : t ∈ Set.Ico (extKnot τ (d : ℤ)) (extKnot τ ((N + 1 : ℕ) : ℤ)) := by
      simpa [extKnot, hlo d le_rfl, hhi (N + 1) le_rfl (by omega)] using ht
    obtain ⟨k, hk_Icc, htk⟩ := BSpline.exists_mem_Ico_knot_span (monotone_extKnot hk_mono) ht_ext
    rw [Finset.mem_Icc] at hk_Icc
    let i := (k - 1).toNat
    have hdi : d ≤ i := by omega
    have hiN : i ≤ N := by omega
    have hk_pos : 1 ≤ k.toNat := by omega
    have hti : t ∈ Set.Ico (τ i) (τ (i + 1)) := by
      simpa [i, extKnot, show (k - 1).toNat = k.toNat - 1 by omega,
        Nat.sub_add_cancel hk_pos] using htk
    have hsub : vcp τ d N P r '' (Finset.Icc (i - d + r) i : Set ℕ) ⊆
        vcp τ d N P r '' (Finset.Icc r N : Set ℕ) := by
      rintro x ⟨j, hj, rfl⟩
      rw [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨j, by rw [Finset.mem_coe, Finset.mem_Icc]; omega, rfl⟩
    exact convexHull_mono hsub (h2 i hdi hiN t hti)
  exact ⟨h1, h2, h3⟩

/-- **Proposition 1**: for any convex set `S`,
`(i)` `\eqref{inclusion_global}` containment of `vcp τ d N P r j ∈ S` (`r ≤ j ≤ N`) guarantees
`s^{(r)}(t) ∈ S` for all `t ∈ [τ_0, τ_v)`, and `(ii)` `\eqref{inclusion_local}` containment for
`i - d + r ≤ j ≤ i` (`d ≤ i ≤ N`) guarantees `s^{(r)}(t) ∈ S` for all `t ∈ [τ_i, τ_{i+1})`. -/
theorem inclusion_prop {E : Type*} [AddCommGroup E] [Module ℝ E]
    {τ : ℕ → ℝ} {d N r : ℕ} (hτ : IsPaperKnotSeq τ d N) (hr : r ≤ d) (P : ℕ → E)
    {S : Set E} (hS : Convex ℝ S) :
    ((∀ j ∈ Finset.Icc r N, vcp τ d N P r j ∈ S) →
      ∀ t ∈ Set.Ico (τ 0) (τ (N + d + 1)), bsplineDerivCurve τ d N P r t ∈ S) ∧
    (∀ i, d ≤ i → i ≤ N →
      (∀ j ∈ Finset.Icc (i - d + r) i, vcp τ d N P r j ∈ S) →
      ∀ t ∈ Set.Ico (τ i) (τ (i + 1)), bsplineDerivCurve τ d N P r t ∈ S) := by
  have ⟨_, hstrong, hsmooth⟩ := smooth_strong_convexity hτ hr P
  refine ⟨fun hP t ht ↦ ?_, fun i hdi hiN hP t ht ↦ ?_⟩
  · have hsub : vcp τ d N P r '' (Finset.Icc r N : Set ℕ) ⊆ S := by
      rintro x ⟨j, hj, rfl⟩
      exact hP j (by simpa using hj)
    exact (convexHull_min hsub hS) (hsmooth t ht)
  · have hsub : vcp τ d N P r '' (Finset.Icc (i - d + r) i : Set ℕ) ⊆ S := by
      rintro x ⟨j, hj, rfl⟩
      exact hP j (by simpa using hj)
    exact (convexHull_min hsub hS) (hstrong i hdi hiN t ht)

/-- Special case `r = 0` of Proposition 1 (`inclusion_prop`) for `bsplineCurve`:
global (`j = 0..N`) and local (`j = i - d..i`) convex-set containment. -/
theorem inclusion_prop_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {τ : ℕ → ℝ} {d N : ℕ} (hτ : IsPaperKnotSeq τ d N) (P : ℕ → E)
    {S : Set E} (hS : Convex ℝ S) :
    ((∀ j ≤ N, P j ∈ S) →
      ∀ t ∈ Set.Ico (τ 0) (τ (N + d + 1)), bsplineCurve τ d N P t ∈ S) ∧
    (∀ i, d ≤ i → i ≤ N →
      (∀ j ∈ Finset.Icc (i - d) i, P j ∈ S) →
      ∀ t ∈ Set.Ico (τ i) (τ (i + 1)), bsplineCurve τ d N P t ∈ S) := by
  have hinc := inclusion_prop hτ (Nat.zero_le d) P hS
  refine ⟨fun hP t ht ↦ ?_, fun i hdi hiN hP t ht ↦ ?_⟩
  · rw [← bsplineDerivCurve_zero]
    refine hinc.1 (fun j hj ↦ ?_) t ht
    rw [Finset.mem_Icc] at hj
    simpa [vcp_zero, hj.2] using hP j hj.2
  · rw [← bsplineDerivCurve_zero]
    refine hinc.2 i hdi hiN (fun j hj ↦ ?_) t ht
    rw [Finset.mem_Icc] at hj
    have hjN : j ≤ N := hj.2.trans hiN
    simpa [vcp_zero, hjN] using hP j (Finset.mem_Icc.mpr ⟨by omega, hj.2⟩)

end Papers.arxiv_2111_00951
