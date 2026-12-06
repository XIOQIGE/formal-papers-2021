module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Bochkov, R. Romanov, "On zeroes and
   poles of Helson zeta functions", arXiv:2106.15949, https://arxiv.org/abs/2106.15949, DOI:
   https://doi.org/10.1016/j.jfa.2022.109398. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2106_15949.Defs

import PaperLib.NumberTheory.LSeries.RiemannHypothesis
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Papers.arxiv_2106_15949.EulerProduct
import Papers.arxiv_2106_15949.LogDerivIntegration
import Papers.arxiv_2106_15949.MellinRepresentation
import Papers.arxiv_2106_15949.MeromorphicConstruction
import Papers.arxiv_2106_15949.PrimeApproximation

/-!
# Main Theorems: Prescribed Zeroes and Poles of Helson Zeta Functions

This module assembles the proof of Theorem 2 of I. Bochkov and R. Romanov,
*On zeroes and poles of Helson zeta functions* (`arXiv:2106.15949`):

- **`21 / 40` strip (`theorem2_unconditional`)**: for any disjoint multisets $(Z, m_Z)$ and
  $(P, m_P)$ in the strip $21/40 < \Re s < 1$ having no accumulation points off the vertical line
  $\Re s = 21/40$, there exists a completely multiplicative unimodular function
  $\chi : \mathbb{N} \to \mathbb{T}$ such that $\zeta_\chi$ admits a meromorphic continuation $F$
  to $\Re s > 21/40$ whose zero multiset is $(Z, m_Z)$ and whose pole multiset is $(P, m_P)$
  (via Baker--Harman--Pintz).
- **Full critical strip under the Riemann Hypothesis (`theorem2_of_rh`, `theorem2_rh`)**: under
  `RiemannHypothesis`, the same assertion holds across the full critical strip $1/2 < \Re s < 1$,
  proved under standard Lean axioms with explicit binder `hRH : RiemannHypothesis` in
  `theorem2_of_rh` and deduced via `PaperLib.RiemannZeta.riemannHypothesis` in `theorem2_rh`.
- **Joint non-vacuity witnesses**: explicit infinite disjoint pairs $(Z, P)$ with multiplicities
  $> 1$ (including boundary accumulation on $\Re s = \alpha$) jointly inhabiting all hypotheses of
  both parts.

## Main declarations

- `Papers.arxiv_2106_15949.theorem2_unconditional`
- `Papers.arxiv_2106_15949.theorem2_of_rh`
- `Papers.arxiv_2106_15949.theorem2_rh`
- `Papers.arxiv_2106_15949.theorem2_unconditional_hypotheses_inhabited`
- `Papers.arxiv_2106_15949.theorem2_rh_hypotheses_inhabited`

## Source correspondence

- `main.tex` (`arXiv:2106.15949`):
  - Lines 57--61 (Theorem 2, part 1): `theorem2_unconditional`.
  - Lines 57--61 (Theorem 2, part 2): `theorem2_of_rh` and `theorem2_rh`.
  - Lines 75--78, 86--87, 130--131, 151--152, 174: reduction pipeline assembled in
    `theorem2_of_primeApprox`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2106_15949

section Wiring

private lemma theorem2_of_primeApprox
    {α : ℝ} (hα_half : (1 / 2 : ℝ) ≤ α) (hα_lt : α < 1)
    {Z P : Set ℂ} (hZ_sub : Z ⊆ verticalStrip α 1) (hP_sub : P ⊆ verticalStrip α 1)
    (hdisj : Disjoint Z P)
    (hZ_acc : HasNoAccPtOffLine α Z) (hP_acc : HasNoAccPtOffLine α P)
    {mZ mP : ℂ → ℕ} (hmZ : ∀ s ∈ Z, 0 < mZ s) (hmP : ∀ s ∈ P, 0 < mP s)
    (happrox : ∀ q : ℝ → ℂ,
      LocallyIntegrableOn q (Ici 1) volume → Tendsto q atTop (𝓝 0) →
      ∃ χ : ArithmeticFunction ℂ, IsHelsonCharacter χ ∧
        ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (rightHalfPlane α) ∧
          ∀ s ∈ rightHalfPlane 1,
            (∫ x in Ioi (1 : ℝ), q x * (x : ℂ) ^ (-s)) + primeLogSeries χ s = h s) :
    ∃ χ : ArithmeticFunction ℂ, IsHelsonCharacter χ ∧
      ∃ F : ℂ → ℂ,
        HasPrescribedZerosAndPoles α F Z P mZ mP ∧
        EqOn F (helsonZeta χ) (rightHalfPlane 1) := by
  classical
  have hα_pos : 0 < α := by linarith
  let S : Set ℂ := Z ∪ P
  let mInt : ℂ → ℤ := fun s ↦ if s ∈ Z then (mZ s : ℤ) else -(mP s : ℤ)
  have hS_sub : S ⊆ verticalStrip α 1 := Set.union_subset hZ_sub hP_sub
  have hS_acc : HasNoAccPtOffLine α S := hZ_acc.union hP_acc
  have hmInt_ne : ∀ p ∈ S, mInt p ≠ 0 := by
    intro p hp
    dsimp only [mInt]
    split_ifs with hpZ
    · exact Int.natCast_ne_zero.mpr (hmZ p hpZ).ne'
    · have hpP : p ∈ P := hp.resolve_left hpZ
      exact neg_ne_zero.mpr (Int.natCast_ne_zero.mpr (hmP p hpP).ne')
  obtain ⟨g₀, hg₀_poles, _, _, hg₀_an1, hg₀_bd⟩ :=
    exists_meromorphic_prescribed_poles_offLine hα_pos hα_lt hS_sub hS_acc hmInt_ne
  obtain ⟨q, hq_cont, hq_lim, _, hq_mellin⟩ :=
    exists_mellin_representation hg₀_an1 hg₀_bd
  obtain ⟨χ, hχ, h, hh_an, hh_eq⟩ :=
    happrox q (hq_cont.locallyIntegrable.locallyIntegrableOn (Ici 1)) hq_lim
  let g : ℂ → ℂ := fun s ↦ g₀ s - h s - primePowerTail χ s
  have htail_an : AnalyticOnNhd ℂ (primePowerTail χ) (rightHalfPlane α) :=
    hχ.analyticOnNhd_primePowerTail.mono (rightHalfPlane_subset_rightHalfPlane hα_half)
  have hg_poles : HasSimplePolesWithResidues α g (Z ∪ P) (fun p ↦ (mInt p : ℂ)) :=
    (hg₀_poles.sub_analytic hh_an).sub_analytic htail_an
  have hmZ_eq : ∀ s ∈ Z, mInt s = (mZ s : ℤ) := fun s hsZ ↦ by simp [mInt, hsZ]
  have hmP_eq : ∀ s ∈ P, mInt s = -(mP s : ℤ) := fun s hsP ↦ by
    have hsZ : s ∉ Z := Set.disjoint_right.mp hdisj hsP
    simp [mInt, hsZ]
  have hg_eq : ∀ s ∈ rightHalfPlane 1, deriv (helsonZeta χ) s / helsonZeta χ s = g s := by
    intro s hs
    have hld := hχ.deriv_helsonZeta_div_eq hs
    have hme := hq_mellin s hs
    have h1 := hh_eq s hs
    dsimp only [g]
    rw [hld]
    linear_combination -h1 - hme
  obtain ⟨F, hF_zp, hF_eq⟩ := exists_meromorphic_primitive_of_logDeriv hα_lt hZ_sub hP_sub
    hZ_acc hP_acc hmZ hmP hmZ_eq hmP_eq hχ.analyticOnNhd_helsonZeta
    (fun s hs ↦ hχ.helsonZeta_ne_zero hs) hg_poles hg_eq
  exact ⟨χ, hχ, F, hF_zp, hF_eq⟩

end Wiring

section MainTheorems

/-- For any disjoint multisets $(Z, m_Z)$ and $(P, m_P)$ in the strip $21/40 < \Re s < 1$
having no accumulation points off the line $\Re s = 21/40$, there exists a completely
multiplicative unimodular function $\chi : \mathbb{N} \to \mathbb{T}$ such that $\zeta_\chi$
admits a meromorphic continuation to $\Re s > 21/40$ whose zero multiset is $(Z, m_Z)$ and whose
pole multiset is $(P, m_P)$ (via Baker--Harman--Pintz). -/
theorem theorem2_unconditional
    {Z P : Set ℂ} (hZ_sub : Z ⊆ verticalStrip (21 / 40) 1)
    (hP_sub : P ⊆ verticalStrip (21 / 40) 1) (hdisj : Disjoint Z P)
    (hZ_acc : HasNoAccPtOffLine (21 / 40) Z) (hP_acc : HasNoAccPtOffLine (21 / 40) P)
    {mZ mP : ℂ → ℕ} (hmZ : ∀ s ∈ Z, 0 < mZ s) (hmP : ∀ s ∈ P, 0 < mP s) :
    ∃ χ : ArithmeticFunction ℂ, IsHelsonCharacter χ ∧
      ∃ F : ℂ → ℂ,
        HasPrescribedZerosAndPoles (21 / 40) F Z P mZ mP ∧
        EqOn F (helsonZeta χ) (rightHalfPlane 1) :=
  theorem2_of_primeApprox (by norm_num) (by norm_num) hZ_sub hP_sub hdisj hZ_acc hP_acc hmZ hmP
    (fun _ hloc hlim ↦ lemma1_unconditional hloc hlim)

/-- Assuming `hRH : RiemannHypothesis`, for any disjoint multisets $(Z, m_Z)$ and $(P, m_P)$ in
the strip $1/2 < \Re s < 1$ having no accumulation points off the line $\Re s = 1/2$, there exists a
completely multiplicative unimodular function $\chi : \mathbb{N} \to \mathbb{T}$ such that
$\zeta_\chi$ admits a meromorphic continuation to $\Re s > 1/2$ whose zero multiset is $(Z, m_Z)$
and whose pole multiset is $(P, m_P)$. Proved strictly under standard Lean axioms. -/
theorem theorem2_of_rh
    (hRH : RiemannHypothesis)
    {Z P : Set ℂ} (hZ_sub : Z ⊆ verticalStrip (1 / 2) 1)
    (hP_sub : P ⊆ verticalStrip (1 / 2) 1) (hdisj : Disjoint Z P)
    (hZ_acc : HasNoAccPtOffLine (1 / 2) Z) (hP_acc : HasNoAccPtOffLine (1 / 2) P)
    {mZ mP : ℂ → ℕ} (hmZ : ∀ s ∈ Z, 0 < mZ s) (hmP : ∀ s ∈ P, 0 < mP s) :
    ∃ χ : ArithmeticFunction ℂ, IsHelsonCharacter χ ∧
      ∃ F : ℂ → ℂ,
        HasPrescribedZerosAndPoles (1 / 2) F Z P mZ mP ∧
        EqOn F (helsonZeta χ) (rightHalfPlane 1) :=
  theorem2_of_primeApprox le_rfl (by norm_num) hZ_sub hP_sub hdisj hZ_acc hP_acc hmZ hmP
    (fun _ hloc hlim ↦ lemma1_of_rh hRH hloc hlim)

/-- For any disjoint multisets $(Z, m_Z)$ and $(P, m_P)$ in the strip $1/2 < \Re s < 1$ having no
accumulation points off the line $\Re s = 1/2$, there exists a completely multiplicative unimodular
function $\chi : \mathbb{N} \to \mathbb{T}$ such that $\zeta_\chi$ admits a meromorphic
continuation to $\Re s > 1/2$ whose zero multiset is $(Z, m_Z)$ and whose pole multiset is
$(P, m_P)$, deduced from `theorem2_of_rh` via `PaperLib.RiemannZeta.riemannHypothesis`. -/
theorem theorem2_rh
    {Z P : Set ℂ} (hZ_sub : Z ⊆ verticalStrip (1 / 2) 1)
    (hP_sub : P ⊆ verticalStrip (1 / 2) 1) (hdisj : Disjoint Z P)
    (hZ_acc : HasNoAccPtOffLine (1 / 2) Z) (hP_acc : HasNoAccPtOffLine (1 / 2) P)
    {mZ mP : ℂ → ℕ} (hmZ : ∀ s ∈ Z, 0 < mZ s) (hmP : ∀ s ∈ P, 0 < mP s) :
    ∃ χ : ArithmeticFunction ℂ, IsHelsonCharacter χ ∧
      ∃ F : ℂ → ℂ,
        HasPrescribedZerosAndPoles (1 / 2) F Z P mZ mP ∧
        EqOn F (helsonZeta χ) (rightHalfPlane 1) :=
  theorem2_of_rh PaperLib.RiemannZeta.riemannHypothesis hZ_sub hP_sub hdisj hZ_acc hP_acc hmZ hmP

end MainTheorems

section NonVacuity

private lemma not_accPt_of_finite_inter_ball {S : Set ℂ} {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hfin : (S ∩ Metric.ball w r).Finite) : ¬ AccPt w (𝓟 S) := by
  intro hacc
  let T : Set ℂ := (S ∩ Metric.ball w r) \ {w}
  have hclosed : IsClosed T := hfin.sdiff.isClosed
  have hcompl : Tᶜ ∈ 𝓝 w := hclosed.compl_mem_nhds fun hw ↦ hw.2 rfl
  have hnhds : Metric.ball w r ∩ Tᶜ ∈ 𝓝 w :=
    Filter.inter_mem (Metric.ball_mem_nhds w hr) hcompl
  obtain ⟨z, ⟨⟨hzB, hzC⟩, hzS⟩, hzw⟩ := (accPt_iff_nhds.mp hacc) _ hnhds
  exact hzC ⟨⟨hzS, hzB⟩, hzw⟩

private lemma hypotheses_inhabited_at {α : ℝ} (hα_hi : α ≤ 3 / 5) :
    ∃ (Z P : Set ℂ) (mZ mP : ℂ → ℕ),
      Z.Infinite ∧ P.Infinite ∧
      Z ⊆ verticalStrip α 1 ∧ P ⊆ verticalStrip α 1 ∧
      Disjoint Z P ∧
      HasNoAccPtOffLine α Z ∧ HasNoAccPtOffLine α P ∧
      (∀ s ∈ Z, 0 < mZ s) ∧ (∀ s ∈ P, 0 < mP s) := by
  let fZ : ℕ → ℂ := fun n ↦ ((α + 1 / ((n : ℝ) + 4) : ℝ) : ℂ)
  let fP : ℕ → ℂ := fun n ↦ ((9 / 10 : ℝ) : ℂ) + ((n : ℝ) : ℂ) * Complex.I
  refine ⟨range fZ, range fP, fun _ ↦ 2, fun _ ↦ 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ _ ↦ by norm_num, fun _ _ ↦ by norm_num⟩
  · refine Set.infinite_range_of_injective fun m n hmn ↦ ?_
    have hre := congrArg Complex.re hmn
    simp only [fZ, Complex.ofReal_re, add_right_inj, one_div, inv_inj] at hre
    exact Nat.cast_injective (by linarith : (m : ℝ) = (n : ℝ))
  · refine Set.infinite_range_of_injective fun m n hmn ↦ ?_
    have him := congrArg Complex.im hmn
    simp only [fP, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero] at him
    exact Nat.cast_injective him
  · rintro _ ⟨n, rfl⟩
    simp only [mem_verticalStrip_iff, fZ, Complex.ofReal_re]
    have hn4 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
    have hle : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hn4
    exact ⟨by linarith, by linarith⟩
  · rintro _ ⟨n, rfl⟩
    simp only [mem_verticalStrip_iff, fP, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact ⟨by linarith, by norm_num⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨m, rfl⟩ ⟨n, hmn⟩
    have hre := congrArg Complex.re hmn
    simp only [fZ, fP, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero] at hre
    have hle : 1 / ((m : ℝ) + 4) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  · rw [hasNoAccPtOffLine_iff]
    intro w hw
    have hlim : Tendsto fZ atTop (𝓝 (α : ℂ)) := by
      have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 4)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 3)).congr fun n ↦ by
          dsimp only [Function.comp_def]
          push_cast
          ring_nf
      have hreal : Tendsto (fun n : ℕ ↦ α + 1 / ((n : ℝ) + 4)) atTop (𝓝 (α + 0)) :=
        tendsto_const_nhds.add hinv
      rw [add_zero] at hreal
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    have hne : w ≠ (α : ℂ) := fun h ↦ hw (by simp [h])
    let ε : ℝ := ‖w - (α : ℂ)‖ / 2
    have hε : 0 < ε := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hlim ε hε)
    refine not_accPt_of_finite_inter_ball hε ?_
    refine ((Finset.range N).finite_toSet.image fZ).subset ?_
    rintro z ⟨⟨n, rfl⟩, hball⟩
    by_contra hnot
    have hge : N ≤ n := by
      by_contra hlt
      exact hnot ⟨n, Finset.mem_range.mpr (Nat.lt_of_not_ge hlt), rfl⟩
    have hd1 : dist (fZ n) (α : ℂ) < ε := hN n hge
    have hd2 : dist (fZ n) w < ε := Metric.mem_ball.mp hball
    have htri : dist w (α : ℂ) ≤ dist w (fZ n) + dist (fZ n) (α : ℂ) := dist_triangle _ _ _
    rw [dist_comm w (fZ n), Complex.dist_eq] at htri
    dsimp only [ε] at hd1 hd2
    linarith
  · rw [hasNoAccPtOffLine_iff]
    intro w _
    refine not_accPt_of_finite_inter_ball zero_lt_one ?_
    let N : ℕ := ⌈|w.im|⌉₊ + 2
    refine ((Finset.range N).finite_toSet.image fP).subset ?_
    rintro z ⟨⟨n, rfl⟩, hball⟩
    refine ⟨n, Finset.mem_range.mpr ?_, rfl⟩
    have hd : dist (fP n) w < 1 := Metric.mem_ball.mp hball
    have him : |(fP n - w).im| ≤ ‖fP n - w‖ := Complex.abs_im_le_norm _
    have him_eq : (fP n - w).im = (n : ℝ) - w.im := by
      simp [fP]
    rw [Complex.dist_eq] at hd
    rw [him_eq] at him
    have hle : (n : ℝ) ≤ |w.im| + 1 := by
      linarith [(abs_le.mp (him.trans hd.le)).2, le_abs_self w.im]
    have hceil : |w.im| ≤ (⌈|w.im|⌉₊ : ℝ) := Nat.le_ceil _
    have hlt : (n : ℝ) < (N : ℝ) := by dsimp only [N]; push_cast; linarith
    exact_mod_cast hlt

/-- Joint intended-domain non-vacuity witness for `theorem2_unconditional`: exhibits infinite
disjoint sets `Z` (accumulating on $\Re s = 21/40$) and `P` in the strip $21/40 < \Re s < 1$
with multiplicities $> 1$ satisfying all hypotheses jointly. -/
theorem theorem2_unconditional_hypotheses_inhabited :
    ∃ (Z P : Set ℂ) (mZ mP : ℂ → ℕ),
      Z.Infinite ∧ P.Infinite ∧
      Z ⊆ verticalStrip (21 / 40) 1 ∧ P ⊆ verticalStrip (21 / 40) 1 ∧
      Disjoint Z P ∧
      HasNoAccPtOffLine (21 / 40) Z ∧ HasNoAccPtOffLine (21 / 40) P ∧
      (∀ s ∈ Z, 0 < mZ s) ∧ (∀ s ∈ P, 0 < mP s) :=
  hypotheses_inhabited_at (by norm_num)

/-- Joint intended-domain non-vacuity witness for `theorem2_of_rh` and `theorem2_rh`: exhibits
infinite disjoint sets `Z` (accumulating on $\Re s = 1/2$) and `P` in the strip $1/2 < \Re s < 1$
with multiplicities $> 1$ satisfying all hypotheses jointly. -/
theorem theorem2_rh_hypotheses_inhabited :
    ∃ (Z P : Set ℂ) (mZ mP : ℂ → ℕ),
      Z.Infinite ∧ P.Infinite ∧
      Z ⊆ verticalStrip (1 / 2) 1 ∧ P ⊆ verticalStrip (1 / 2) 1 ∧
      Disjoint Z P ∧
      HasNoAccPtOffLine (1 / 2) Z ∧ HasNoAccPtOffLine (1 / 2) P ∧
      (∀ s ∈ Z, 0 < mZ s) ∧ (∀ s ∈ P, 0 < mP s) :=
  hypotheses_inhabited_at (by norm_num)

end NonVacuity

end Papers.arxiv_2106_15949
