module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ehud Friedgut, Gil Kalai, and Assaf Naor,
"FKN, first proof, rewritten", arXiv:2105.03246 (v1, 2021-05-06),
https://arxiv.org/abs/2105.03246. Original paper copyright (c) 2021 Ehud Friedgut, Gil Kalai,
and Assaf Naor, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2105_03246.BalancedExtension
public import Papers.arxiv_2105_03246.BalancedBounds

import PaperLib.Analysis.BanachLocalTheory.KoenigSchuettTomczak

/-!
# The Friedgut–Kalai–Naor Theorem via the KST $L^1$ Khintchine Inequality (`arxiv-2105.03246`)

Formalization of the König–Schütt–Tomczak-Jaegermann (KST) reduction and the main
Friedgut–Kalai–Naor (FKN) stability theorem for $\{0, 1\}$-valued Boolean functions from
Friedgut–Kalai–Naor, *FKN, first proof, rewritten* (`arXiv:2105.03246v1`), covering lines 105–121
and 158–176 of `main.tex`.

## Main declarations

- `Papers.arxiv_2105_03246.fkn_koenig_schuett_tomczak_exists`,
  `Papers.arxiv_2105_03246.fkn_koenig_schuett_tomczak_fin`: $L^1$ Khintchine inequality of
  König–Schütt–Tomczak-Jaegermann for degree-one Walsh sums on `Fin n → Bool`.
- `Papers.arxiv_2105_03246.IsZeroOneValued.exists_isMax_fourierCoeff_fknNormalizedLinear`:
  lower bound on the largest linear Walsh–Fourier coefficient of the $L^2$-normalized degree-one
  projection `Papers.arxiv_2105_03246.fknNormalizedLinear f` of a balanced $\{0, 1\}$-valued
  function.
- `Papers.arxiv_2105_03246.IsZeroOneValued.exists_sub_coordBit_or_antiCoordBit_le_of_balanced`:
  balanced FKN theorem (`p = 1 / 2`) over any finite index type, with explicit constant `12`.
- `Papers.arxiv_2105_03246.IsZeroOneValued.fkn_trichotomy_fin`,
  `Papers.arxiv_2105_03246.IsZeroOneValued.fkn_trichotomy`,
  `Papers.arxiv_2105_03246.friedgut_kalai_naor_zero_one`,
  `Papers.arxiv_2105_03246.IsZeroOneValued.fkn_trichotomy_strict_of_pos`,
  `Papers.arxiv_2105_03246.friedgut_kalai_naor_zero_one_strict_of_pos`:
  main FKN theorem in both non-strict unconditional form (`K' = K = 12`) and strict-inequality
  form for `0 < δ` (`K' = 13, K = 12`).
- `Papers.arxiv_2105_03246.majThreeZeroOne`, `Papers.arxiv_2105_03246.majThreeZeroOne_def`,
  `Papers.arxiv_2105_03246.majThreeZeroOne_apply`,
  `Papers.arxiv_2105_03246.isZeroOneValued_majThreeZeroOne`,
  `Papers.arxiv_2105_03246.cubeLpNorm_two_majThreeZeroOne_sq`,
  `Papers.arxiv_2105_03246.highDegreeFourierWeight_majThreeZeroOne`,
  `Papers.arxiv_2105_03246.majThreeZeroOne_witness`,
  `Papers.arxiv_2105_03246.majThreeZeroOne_satisfies_fkn_strict`,
  `Papers.arxiv_2105_03246.fkn_trichotomy_fin_zero_dim_witness`,
  `Papers.arxiv_2105_03246.coordBit_fin_two_witness`,
  `Papers.arxiv_2105_03246.koenig_schuett_tomczak_fin_two_witness`:
  non-vacuity and sharpness witnesses on `Fin 3 → Bool`, `Fin 2 → Bool`, and `Fin 0 → Bool`.

## Source correspondence

- `main.tex`:
  - Theorem `` (lines 161–172):
    `Papers.arxiv_2105_03246.fkn_koenig_schuett_tomczak_exists`,
    `Papers.arxiv_2105_03246.fkn_koenig_schuett_tomczak_fin`.
  - Normalized degree-one KST deduction (lines 158–176):
    `Papers.arxiv_2105_03246.IsZeroOneValued.exists_isMax_fourierCoeff_fknNormalizedLinear`.
  - Balanced dictator approximation and Theorem `` (lines 105–121, 158–176):
    `Papers.arxiv_2105_03246.IsZeroOneValued.exists_sub_coordBit_or_antiCoordBit_le_of_balanced`,
    `Papers.arxiv_2105_03246.IsZeroOneValued.fkn_trichotomy_fin`,
    `Papers.arxiv_2105_03246.IsZeroOneValued.fkn_trichotomy`,
    `Papers.arxiv_2105_03246.friedgut_kalai_naor_zero_one`,
    `Papers.arxiv_2105_03246.IsZeroOneValued.fkn_trichotomy_strict_of_pos`,
    `Papers.arxiv_2105_03246.friedgut_kalai_naor_zero_one_strict_of_pos`.

## Formalization notes

- In Theorem `` (lines 108–113 of `main.tex`), the conclusion states strict
  inequalities `p < K' δ` and `p > 1 - K' δ`, which fail when `δ = 0` and `f` is constant `0` or
  constant `1` (see `Papers.arxiv_2105_03246.not_fkn_strict_constant_bound_zero`). Here
  `Papers.arxiv_2105_03246.friedgut_kalai_naor_zero_one` establishes the unconditional non-strict
  bounds `p ≤ K' δ` and `1 - K' δ ≤ p` (with `K' = K = 12`), while
  `Papers.arxiv_2105_03246.friedgut_kalai_naor_zero_one_strict_of_pos` recovers the strict
  inequalities whenever `0 < δ` (with `K' = 13, K = 12`).
- In line 175 of `main.tex`, the strict inequality `(1 - √(2 / π) - 4 δ) / (1 - √(2 / π)) >
  1 - 20 δ` holds when `0 < δ` (equality `1 = 1` holds at `δ = 0`), and normalizing
  `h = f^{=1} / \|f^{=1}\|_2` requires `δ < 1 / 4`.
-/

public section
noncomputable section

namespace Papers.arxiv_2105_03246

open BooleanFunction
open scoped BigOperators BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true)
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### KST Inequality and Degree-One Concentration -/

section KstApplication

/-- **König–Schütt–Tomczak-Jaegermann $L^1$ Khintchine inequality on `Fin n → Bool` (maximizer
form)**: for every unit vector `a : Fin n → ℝ` with `∑ i, a i ^ 2 = 1`, there exists a maximizing
coordinate `k : Fin n` satisfying
`|𝔼_x |∑ i, a_i χ_i(x)| - √(2 / π)| ≤ (1 - √(2 / π)) * |a_k|`. -/
theorem fkn_koenig_schuett_tomczak_exists {n : ℕ} (a : Fin n → ℝ)
    (ha : ∑ i : Fin n, a i ^ 2 = 1) :
    ∃ k : Fin n, (∀ i : Fin n, |a i| ≤ |a k|) ∧
      |cubeExpect (fun x : Ω[Fin n] ↦ |∑ i : Fin n, a i * walshChar {i} x|) -
          Real.sqrt (2 / Real.pi)| ≤
        (1 - Real.sqrt (2 / Real.pi)) * |a k| := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at ha
    · exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun i ↦ |a i|) hne
  exact ⟨k, fun i ↦ hk i (Finset.mem_univ i),
    abs_cubeExpect_abs_sum_walshChar_singleton_sub_sqrt_two_div_pi_le_of_isMax
      ha (fun i ↦ hk i (Finset.mem_univ i))⟩

/-- **König–Schütt–Tomczak-Jaegermann $L^1$ Khintchine inequality on `Fin n → Bool` (`n ≥ 1`)**:
for every `a : Fin n → ℝ` with `∑ i, a i ^ 2 = 1`,
`|𝔼_x |∑ i, a_i χ_i(x)| - √(2 / π)| ≤ (1 - √(2 / π)) * max_i |a_i|`. -/
theorem fkn_koenig_schuett_tomczak_fin {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    (ha : ∑ i : Fin n, a i ^ 2 = 1) :
    |cubeExpect (fun x : Ω[Fin n] ↦ |∑ i : Fin n, a i * walshChar {i} x|) -
        Real.sqrt (2 / Real.pi)| ≤
      (1 - Real.sqrt (2 / Real.pi)) * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |a i|) :=
  koenig_schuett_tomczak_jaegermann_cube_fin ha

/-- For balanced $\{0, 1\}$-valued $f$ with $\delta(f) < 1 / 4$, the normalized degree-one
projection $h = f^{=1} / \|f^{=1}\|_2$ has a maximizing coordinate $k \in \iota$ satisfying both the
exact KST quotient lower bound and `1 - 20 * δ(f) ≤ |ĥ({k})|` (strict when `0 < δ(f)`). -/
theorem IsZeroOneValued.exists_isMax_fourierCoeff_fknNormalizedLinear {ι : Type*} [Fintype ι]
    {f : Ω[ι] → ℝ} (hf : IsZeroOneValued f) (hp : cubeLpNorm 2 f ^ 2 = 1 / 2)
    (hδ : highDegreeFourierWeight f < 1 / 4) :
    ∃ k : ι,
      (∀ i : ι, |fourierCoeff (fknNormalizedLinear f) {i}| ≤
        |fourierCoeff (fknNormalizedLinear f) {k}|) ∧
      (1 - Real.sqrt (2 / Real.pi) - 4 * highDegreeFourierWeight f) /
          (1 - Real.sqrt (2 / Real.pi)) ≤
        |fourierCoeff (fknNormalizedLinear f) {k}| ∧
      1 - 20 * highDegreeFourierWeight f ≤ |fourierCoeff (fknNormalizedLinear f) {k}| ∧
      (0 < highDegreeFourierWeight f →
        1 - 20 * highDegreeFourierWeight f < |fourierCoeff (fknNormalizedLinear f) {k}|) := by
  have hsum := hf.sum_fourierCoeff_fknNormalizedLinear_singleton_sq hp hδ
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hsum0 := hsum
    rw [hempty, Finset.sum_empty] at hsum0
    norm_num at hsum0
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun i ↦ |fourierCoeff (fknNormalizedLinear f) {i}|) hne
  have hkst := abs_cubeExpect_abs_sum_walshChar_singleton_sub_sqrt_two_div_pi_le_of_isMax
    hsum (fun i ↦ hk i (Finset.mem_univ i))
  have hnorm1 : cubeExpect (fun x : Ω[ι] ↦
      |∑ i : ι, fourierCoeff (fknNormalizedLinear f) {i} * walshChar {i} x|) =
      cubeLpNorm 1 (fknNormalizedLinear f) := by
    rw [cubeLpNorm_one]
    exact congr_arg cubeExpect (funext fun x ↦ by rw [← fknNormalizedLinear_eq_sum_singleton f x])
  rw [hnorm1] at hkst
  have hupper : cubeLpNorm 1 (fknNormalizedLinear f) - Real.sqrt (2 / Real.pi) ≤
      (1 - Real.sqrt (2 / Real.pi)) * |fourierCoeff (fknNormalizedLinear f) {k}| :=
    (abs_sub_le_iff.mp hkst).1
  have hl1 : 1 - 4 * highDegreeFourierWeight f ≤ cubeLpNorm 1 (fknNormalizedLinear f) :=
    hf.one_sub_four_mul_le_cubeLpNorm_one_fknNormalizedLinear hp hδ
  have hc_pos : 0 < 1 - Real.sqrt (2 / Real.pi) := by
    linarith [TauCeti.one_div_five_lt_one_sub_sqrt_two_div_pi]
  have hquot : (1 - Real.sqrt (2 / Real.pi) - 4 * highDegreeFourierWeight f) /
      (1 - Real.sqrt (2 / Real.pi)) ≤ |fourierCoeff (fknNormalizedLinear f) {k}| := by
    rw [div_le_iff₀ hc_pos, mul_comm]
    linarith
  have hlin : 1 - 20 * highDegreeFourierWeight f ≤
      (1 - Real.sqrt (2 / Real.pi) - 4 * highDegreeFourierWeight f) /
        (1 - Real.sqrt (2 / Real.pi)) := by
    rw [le_div_iff₀ hc_pos]
    have hfifth := TauCeti.one_div_five_lt_one_sub_sqrt_two_div_pi
    have hδnn := highDegreeFourierWeight_nonneg f
    nlinarith
  refine ⟨k, fun i ↦ hk i (Finset.mem_univ i), hquot, hlin.trans hquot, fun hδpos ↦ ?_⟩
  have hstrict : 1 - 20 * highDegreeFourierWeight f <
      (1 - Real.sqrt (2 / Real.pi) - 4 * highDegreeFourierWeight f) /
        (1 - Real.sqrt (2 / Real.pi)) := by
    rw [lt_div_iff₀ hc_pos]
    have hfifth := TauCeti.one_div_five_lt_one_sub_sqrt_two_div_pi
    nlinarith
  exact hstrict.trans_le hquot

end KstApplication

/-! ### Balanced FKN Theorem -/

section BalancedFkn

private lemma nonempty_of_isZeroOneValued_cubeLpNorm_two_sq_eq_half {ι : Type*} [Fintype ι]
    {f : Ω[ι] → ℝ} (hf : IsZeroOneValued f) (hp : cubeLpNorm 2 f ^ 2 = 1 / 2) : Nonempty ι := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  let x₀ : Ω[ι] := fun i ↦ isEmptyElim i
  have huniv : (@Finset.univ Ω[ι] instFintypeBoolCube) = {x₀} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact funext fun i ↦ isEmptyElim i
  have hexp : cubeExpect f = f x₀ := by
    rw [cubeExpect_def, huniv, Finset.sum_singleton, Fintype.card_eq_zero]
    norm_num
  rw [hf.cubeLpNorm_two_sq_eq_cubeExpect, hexp] at hp
  rcases isZeroOneValued_iff.mp hf x₀ with h0 | h1 <;> linarith

/-- **Balanced Friedgut–Kalai–Naor theorem (`p = 1 / 2`)**: every balanced $\{0, 1\}$-valued
function $f$ on $\iota \to \mathrm{Bool}$ ($\|f\|_2^2 = 1 / 2$) satisfies
`‖f - x_i‖_2^2 ≤ 12 * δ(f)` or `‖f - (1 - x_i)‖_2^2 ≤ 12 * δ(f)` for some coordinate
`i : ι`. -/
theorem IsZeroOneValued.exists_sub_coordBit_or_antiCoordBit_le_of_balanced
    {ι : Type*} [Fintype ι] {f : Ω[ι] → ℝ} (hf : IsZeroOneValued f)
    (hp : cubeLpNorm 2 f ^ 2 = 1 / 2) :
    ∃ i : ι,
      cubeLpNorm 2 (f - coordBit i) ^ 2 ≤ 12 * highDegreeFourierWeight f ∨
        cubeLpNorm 2 (f - antiCoordBit i) ^ 2 ≤ 12 * highDegreeFourierWeight f := by
  rcases lt_or_ge (highDegreeFourierWeight f) (1 / 20) with hδ | hδ
  · have hδ_lt : highDegreeFourierWeight f < 1 / 4 := by linarith
    obtain ⟨k, _, _, h20, _⟩ := hf.exists_isMax_fourierCoeff_fknNormalizedLinear hp hδ_lt
    have hpos := hf.cubeLpNorm_two_fourierLevelProj_one_pos hp hδ_lt
    have hnorm_sq := hf.cubeLpNorm_two_fourierLevelProj_one_sq hp
    have hnorm_ge : 1 / 2 - 2 * highDegreeFourierWeight f ≤
        cubeLpNorm 2 (fourierLevelProj 1 f) := by
      have hδ_nn := highDegreeFourierWeight_nonneg f
      have hprod : 0 ≤ (cubeLpNorm 2 (fourierLevelProj 1 f) -
          (1 / 2 - 2 * highDegreeFourierWeight f)) *
          (cubeLpNorm 2 (fourierLevelProj 1 f) + (1 / 2 - 2 * highDegreeFourierWeight f)) := by
        nlinarith
      nlinarith [cubeLpNorm_nonneg 2 (fourierLevelProj 1 f)]
    have hfc : |fourierCoeff f {k}| =
        cubeLpNorm 2 (fourierLevelProj 1 f) * |fourierCoeff (fknNormalizedLinear f) {k}| := by
      rw [fourierCoeff_fknNormalizedLinear_singleton, abs_div, abs_of_pos hpos,
        mul_div_cancel₀ _ hpos.ne']
    have hprod : (1 / 2 - 2 * highDegreeFourierWeight f) * (1 - 20 * highDegreeFourierWeight f) ≤
        |fourierCoeff f {k}| := by
      rw [hfc]
      exact mul_le_mul hnorm_ge h20 (by linarith) (cubeLpNorm_nonneg 2 (fourierLevelProj 1 f))
    have hcoeff : 1 / 2 - 12 * highDegreeFourierWeight f ≤ |fourierCoeff f {k}| := by
      nlinarith [sq_nonneg (highDegreeFourierWeight f)]
    have hmin := hf.min_cubeLpNorm_two_sub_coordBit_antiCoordBit_sq hp k
    refine ⟨k, ?_⟩
    rcases le_total (cubeLpNorm 2 (f - coordBit k) ^ 2)
        (cubeLpNorm 2 (f - antiCoordBit k) ^ 2) with hle | hle
    · rw [min_eq_left hle] at hmin
      exact Or.inl (by linarith)
    · rw [min_eq_right hle] at hmin
      exact Or.inr (by linarith)
  · obtain ⟨k⟩ := nonempty_of_isZeroOneValued_cubeLpNorm_two_sq_eq_half hf hp
    have hmin := hf.min_cubeLpNorm_two_sub_coordBit_antiCoordBit_sq hp k
    have hbound : min (cubeLpNorm 2 (f - coordBit k) ^ 2)
        (cubeLpNorm 2 (f - antiCoordBit k) ^ 2) ≤ 12 * highDegreeFourierWeight f := by
      rw [hmin]
      linarith [abs_nonneg (fourierCoeff f {k})]
    refine ⟨k, ?_⟩
    rcases le_total (cubeLpNorm 2 (f - coordBit k) ^ 2)
        (cubeLpNorm 2 (f - antiCoordBit k) ^ 2) with hle | hle
    · rw [min_eq_left hle] at hbound; exact Or.inl hbound
    · rw [min_eq_right hle] at hbound; exact Or.inr hbound

end BalancedFkn

/-! ### Main Friedgut–Kalai–Naor Theorem -/

section MainFkn

private def boolCubeCongr {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) : Ω[ι] ≃ Ω[Fin n] where
  toFun x j := x (e.symm j)
  invFun y i := y (e i)
  left_inv x := funext fun i ↦ by simp
  right_inv y := funext fun j ↦ by simp

private lemma boolCubeCongr_apply {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) (x : Ω[ι]) (j : Fin n) :
    boolCubeCongr e x j = x (e.symm j) := rfl

private lemma boolCubeCongr_symm_apply {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) (y : Ω[Fin n]) (i : ι) :
    (boolCubeCongr e).symm y i = y (e i) := rfl

private lemma cubeExpect_boolCubeCongr {ι : Type*} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n)
    (H : Ω[Fin n] → ℝ) : cubeExpect (fun x : Ω[ι] ↦ H (boolCubeCongr e x)) = cubeExpect H := by
  rw [cubeExpect_def, cubeExpect_def, Fintype.card_congr e]
  congr 1
  exact Finset.sum_equiv (boolCubeCongr e) (fun _ ↦ by simp) (fun _ _ ↦ rfl)

private lemma walshChar_map_boolCubeCongr {ι : Type*} {n : ℕ} (e : ι ≃ Fin n)
    (S : Finset ι) (x : Ω[ι]) :
    walshChar (S.map e.toEmbedding) (boolCubeCongr e x) = walshChar S x := by
  rw [walshChar_def, walshChar_def, Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [boolCubeCongr_apply]

private lemma fourierCoeff_map_boolCubeCongr {ι : Type*} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n)
    (f : Ω[ι] → ℝ) (S : Finset ι) :
    fourierCoeff (fun y : Ω[Fin n] ↦ f ((boolCubeCongr e).symm y)) (S.map e.toEmbedding) =
      fourierCoeff f S := by
  rw [fourierCoeff_def, fourierCoeff_def, cubeInner_def, cubeInner_def,
    ← cubeExpect_boolCubeCongr e]
  refine congr_arg cubeExpect (funext fun x ↦ ?_)
  rw [Equiv.symm_apply_apply, walshChar_map_boolCubeCongr]

private lemma highDegreeFourierWeight_boolCubeCongr {ι : Type*} [Fintype ι] {n : ℕ}
    (e : ι ≃ Fin n) (f : Ω[ι] → ℝ) :
    highDegreeFourierWeight (fun y : Ω[Fin n] ↦ f ((boolCubeCongr e).symm y)) =
      highDegreeFourierWeight f := by
  rw [highDegreeFourierWeight_def, highDegreeFourierWeight_def]
  symm
  refine Finset.sum_bij (fun S _ ↦ S.map e.toEmbedding)
    (fun S hS ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [Finset.card_map] using (Finset.mem_filter.mp hS).2⟩)
    (fun S₁ _ S₂ _ h ↦ Finset.map_injective e.toEmbedding h)
    (fun T hT ↦ ?_)
    (fun S _ ↦ by rw [fourierCoeff_map_boolCubeCongr])
  refine ⟨T.map e.symm.toEmbedding, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa [Finset.card_map] using (Finset.mem_filter.mp hT).2⟩, ?_⟩
  ext j
  simp

/-- **Friedgut–Kalai–Naor theorem on `Fin n → Bool`** (explicit constants `K' = K = 12`):
for every $\{0, 1\}$-valued $f$ with $\|f\|_2^2 = p$ and tail weight $\delta = \sum_{|S| > 1}
\widehat{f}(S)^2$, either $p \le 12\,\delta$, or $1 - 12\,\delta \le p$, or $\|f - x_i\|_2^2 \le
12\,\delta$ for some $i$, or $\|f - (1 - x_i)\|_2^2 \le 12\,\delta$ for some $i$. -/
theorem IsZeroOneValued.fkn_trichotomy_fin {n : ℕ} {f : Ω[Fin n] → ℝ} (hf : IsZeroOneValued f) :
    cubeLpNorm 2 f ^ 2 ≤ 12 * highDegreeFourierWeight f ∨
      1 - 12 * highDegreeFourierWeight f ≤ cubeLpNorm 2 f ^ 2 ∨
      (∃ i : Fin n, cubeLpNorm 2 (f - coordBit i) ^ 2 ≤ 12 * highDegreeFourierWeight f) ∨
      (∃ i : Fin n, cubeLpNorm 2 (f - antiCoordBit i) ^ 2 ≤ 12 * highDegreeFourierWeight f) := by
  obtain ⟨k, hk⟩ := hf.fknBalancedExt.exists_sub_coordBit_or_antiCoordBit_le_of_balanced
    hf.cubeLpNorm_two_fknBalancedExt_sq
  rw [highDegreeFourierWeight_fknBalancedExt] at hk
  rcases hk with hcoord | hanti
  · rcases cubeLpNorm_two_sq_or_exists_sub_coordBit_le f k hcoord with hp0 | hex
    · exact Or.inl hp0
    · exact Or.inr (Or.inr (Or.inl hex))
  · rcases hf.one_sub_cubeLpNorm_two_sq_or_exists_sub_antiCoordBit_le k hanti with hp1 | hex
    · exact Or.inr (Or.inl hp1)
    · exact Or.inr (Or.inr (Or.inr hex))

/-- **Friedgut–Kalai–Naor theorem** over any finite coordinate type $\iota$ (explicit constants
`K' = K = 12`). -/
theorem IsZeroOneValued.fkn_trichotomy {ι : Type*} [Fintype ι] {f : Ω[ι] → ℝ}
    (hf : IsZeroOneValued f) :
    cubeLpNorm 2 f ^ 2 ≤ 12 * highDegreeFourierWeight f ∨
      1 - 12 * highDegreeFourierWeight f ≤ cubeLpNorm 2 f ^ 2 ∨
      (∃ i : ι, cubeLpNorm 2 (f - coordBit i) ^ 2 ≤ 12 * highDegreeFourierWeight f) ∨
      (∃ i : ι, cubeLpNorm 2 (f - antiCoordBit i) ^ 2 ≤ 12 * highDegreeFourierWeight f) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let g : Ω[Fin (Fintype.card ι)] → ℝ := fun y ↦ f ((boolCubeCongr e).symm y)
  have hg : IsZeroOneValued g := isZeroOneValued_iff.mpr fun y ↦ isZeroOneValued_iff.mp hf _
  have hgp : cubeLpNorm 2 g ^ 2 = cubeLpNorm 2 f ^ 2 := by
    rw [cubeLpNorm_two_sq, cubeLpNorm_two_sq, ← cubeExpect_boolCubeCongr e]
    exact congr_arg cubeExpect (funext fun x ↦ by simp [g])
  have hgδ : highDegreeFourierWeight g = highDegreeFourierWeight f :=
    highDegreeFourierWeight_boolCubeCongr e f
  have hcoord : ∀ j : Fin (Fintype.card ι),
      cubeLpNorm 2 (g - coordBit j) ^ 2 = cubeLpNorm 2 (f - coordBit (e.symm j)) ^ 2 := by
    intro j
    rw [cubeLpNorm_two_sq, cubeLpNorm_two_sq, ← cubeExpect_boolCubeCongr e]
    refine congr_arg cubeExpect (funext fun x ↦ ?_)
    dsimp only [Pi.sub_apply, g]
    rw [Equiv.symm_apply_apply, coordBit_apply, coordBit_apply, boolCubeCongr_apply]
  have hanti : ∀ j : Fin (Fintype.card ι),
      cubeLpNorm 2 (g - antiCoordBit j) ^ 2 = cubeLpNorm 2 (f - antiCoordBit (e.symm j)) ^ 2 := by
    intro j
    rw [cubeLpNorm_two_sq, cubeLpNorm_two_sq, ← cubeExpect_boolCubeCongr e]
    refine congr_arg cubeExpect (funext fun x ↦ ?_)
    dsimp only [Pi.sub_apply, g]
    rw [Equiv.symm_apply_apply, antiCoordBit_apply, antiCoordBit_apply, boolCubeCongr_apply]
  rcases hg.fkn_trichotomy_fin with hp0 | hp1 | ⟨j, hj⟩ | ⟨j, hj⟩
  · exact Or.inl (by rwa [hgp, hgδ] at hp0)
  · exact Or.inr (Or.inl (by rwa [hgp, hgδ] at hp1))
  · exact Or.inr (Or.inr (Or.inl ⟨e.symm j, by rwa [hcoord j, hgδ] at hj⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨e.symm j, by rwa [hanti j, hgδ] at hj⟩))

/-- **Friedgut–Kalai–Naor theorem (existential form)**: there exist absolute constants
`0 < K', K` such that every $\{0, 1\}$-valued function on `Fin n → Bool` satisfies
`p ≤ K' * δ`, `1 - K' * δ ≤ p`, `‖f - x_i‖_2^2 ≤ K * δ`, or `‖f - (1 - x_i)‖_2^2 ≤ K * δ`. -/
theorem friedgut_kalai_naor_zero_one :
    ∃ K' K : ℝ, 0 < K' ∧ 0 < K ∧
      ∀ (n : ℕ) (f : Ω[Fin n] → ℝ), IsZeroOneValued f →
        let p := cubeLpNorm 2 f ^ 2
        let δ := highDegreeFourierWeight f
        p ≤ K' * δ ∨ 1 - K' * δ ≤ p ∨
          (∃ i : Fin n, cubeLpNorm 2 (f - coordBit i) ^ 2 ≤ K * δ) ∨
          (∃ i : Fin n, cubeLpNorm 2 (f - antiCoordBit i) ^ 2 ≤ K * δ) :=
  ⟨12, 12, by norm_num, by norm_num, fun _ _ hf ↦ hf.fkn_trichotomy_fin⟩

/-- Strict-inequality FKN trichotomy when `0 < highDegreeFourierWeight f` (explicit constants
`K' = 13, K = 12`). -/
theorem IsZeroOneValued.fkn_trichotomy_strict_of_pos {ι : Type*} [Fintype ι] {f : Ω[ι] → ℝ}
    (hf : IsZeroOneValued f) (hδ : 0 < highDegreeFourierWeight f) :
    cubeLpNorm 2 f ^ 2 < 13 * highDegreeFourierWeight f ∨
      1 - 13 * highDegreeFourierWeight f < cubeLpNorm 2 f ^ 2 ∨
      (∃ i : ι, cubeLpNorm 2 (f - coordBit i) ^ 2 ≤ 12 * highDegreeFourierWeight f) ∨
      (∃ i : ι, cubeLpNorm 2 (f - antiCoordBit i) ^ 2 ≤ 12 * highDegreeFourierWeight f) := by
  rcases hf.fkn_trichotomy with hp0 | hp1 | hex | hex
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl hex))
  · exact Or.inr (Or.inr (Or.inr hex))

/-- **Friedgut–Kalai–Naor theorem (strict constant inequalities when `0 < δ`)**:
there exist absolute constants `0 < K', K` such that every $\{0, 1\}$-valued function on
`Fin n → Bool` with `0 < δ(f)` satisfies `p < K' * δ`, `1 - K' * δ < p`,
`‖f - x_i‖_2^2 ≤ K * δ`, or `‖f - (1 - x_i)‖_2^2 ≤ K * δ`. -/
theorem friedgut_kalai_naor_zero_one_strict_of_pos :
    ∃ K' K : ℝ, 0 < K' ∧ 0 < K ∧
      ∀ (n : ℕ) (f : Ω[Fin n] → ℝ), IsZeroOneValued f → 0 < highDegreeFourierWeight f →
        cubeLpNorm 2 f ^ 2 < K' * highDegreeFourierWeight f ∨
          1 - K' * highDegreeFourierWeight f < cubeLpNorm 2 f ^ 2 ∨
          (∃ i : Fin n, cubeLpNorm 2 (f - coordBit i) ^ 2 ≤ K * highDegreeFourierWeight f) ∨
          (∃ i : Fin n, cubeLpNorm 2 (f - antiCoordBit i) ^ 2 ≤
            K * highDegreeFourierWeight f) :=
  ⟨13, 12, by norm_num, by norm_num, fun _ _ hf hδ ↦ hf.fkn_trichotomy_strict_of_pos hδ⟩

end MainFkn

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- $\{0, 1\}$-valued 3-bit majority function on `Fin 3 → Bool`. -/
def majThreeZeroOne (x : Ω[Fin 3]) : ℝ :=
  if (2 : ℕ) ≤ (if x 0 then 1 else 0) + (if x 1 then 1 else 0) + (if x 2 then 1 else 0)
  then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2105_03246.majThreeZeroOne`. -/
lemma majThreeZeroOne_def (x : Ω[Fin 3]) :
    majThreeZeroOne x =
      if (2 : ℕ) ≤ (if x 0 then 1 else 0) + (if x 1 then 1 else 0) + (if x 2 then 1 else 0)
      then 1 else 0 := by rfl

@[simp, grind =]
lemma majThreeZeroOne_apply (x : Ω[Fin 3]) :
    majThreeZeroOne x =
      if (2 : ℕ) ≤ (if x 0 then 1 else 0) + (if x 1 then 1 else 0) + (if x 2 then 1 else 0)
      then 1 else 0 := by rfl

/-- `Papers.arxiv_2105_03246.majThreeZeroOne` takes values in $\{0, 1\}$. -/
lemma isZeroOneValued_majThreeZeroOne : IsZeroOneValued majThreeZeroOne :=
  isZeroOneValued_iff.mpr fun x ↦ by
    rw [majThreeZeroOne_def]
    split_ifs <;> simp

private lemma majThreeZeroOne_eq_walsh (x : Ω[Fin 3]) :
    majThreeZeroOne x =
      (1 / 2 : ℝ) * walshChar (∅ : Finset (Fin 3)) x -
        (1 / 4 : ℝ) * walshChar ({0} : Finset (Fin 3)) x -
        (1 / 4 : ℝ) * walshChar ({1} : Finset (Fin 3)) x -
        (1 / 4 : ℝ) * walshChar ({2} : Finset (Fin 3)) x +
        (1 / 4 : ℝ) * walshChar ({0, 1, 2} : Finset (Fin 3)) x := by
  have h012 : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
  rw [h012, majThreeZeroOne_def, walshChar_empty, walshChar_singleton, walshChar_singleton,
    walshChar_singleton, walshChar_def, Fin.prod_univ_three]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    simp [boolSign_false, boolSign_true] <;> norm_num

private lemma fourierCoeff_majThreeZeroOne (S : Finset (Fin 3)) :
    fourierCoeff majThreeZeroOne S =
      if S = ∅ then 1 / 2
      else if S = {0} ∨ S = {1} ∨ S = {2} then -(1 / 4)
      else if S = {0, 1, 2} then 1 / 4
      else 0 := by
  have hfn : majThreeZeroOne = fun x ↦
      (1 / 2 : ℝ) * walshChar (∅ : Finset (Fin 3)) x +
        (-(1 / 4 : ℝ)) * walshChar ({0} : Finset (Fin 3)) x +
        (-(1 / 4 : ℝ)) * walshChar ({1} : Finset (Fin 3)) x +
        (-(1 / 4 : ℝ)) * walshChar ({2} : Finset (Fin 3)) x +
        (1 / 4 : ℝ) * walshChar ({0, 1, 2} : Finset (Fin 3)) x := funext fun x ↦ by
    rw [majThreeZeroOne_eq_walsh]; ring
  rw [hfn, fourierCoeff_add, fourierCoeff_add, fourierCoeff_add, fourierCoeff_add,
    fourierCoeff_smul, fourierCoeff_smul, fourierCoeff_smul, fourierCoeff_smul, fourierCoeff_smul,
    fourierCoeff_walshChar, fourierCoeff_walshChar, fourierCoeff_walshChar, fourierCoeff_walshChar,
    fourierCoeff_walshChar]
  have hfin3 : ∀ P : Fin 3 → Prop, (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
    fun P ↦ ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  fin_cases S <;> simp [Finset.ext_iff, hfin3, h01, h02, h12, h01.symm, h02.symm, h12.symm]

/-- Squared $L^2$ norm of `Papers.arxiv_2105_03246.majThreeZeroOne` is `1 / 2`. -/
theorem cubeLpNorm_two_majThreeZeroOne_sq : cubeLpNorm 2 majThreeZeroOne ^ 2 = 1 / 2 := by
  rw [isZeroOneValued_majThreeZeroOne.cubeLpNorm_two_sq_eq_cubeExpect, ← fourierCoeff_empty,
    fourierCoeff_majThreeZeroOne]
  simp

/-- High-degree Fourier tail weight of `Papers.arxiv_2105_03246.majThreeZeroOne` is `1 / 16`. -/
theorem highDegreeFourierWeight_majThreeZeroOne :
    highDegreeFourierWeight majThreeZeroOne = 1 / 16 := by
  have hsplit := fourierCoeff_empty_sq_add_sum_singleton_add_highDegreeFourierWeight majThreeZeroOne
  rw [Fin.sum_univ_three, fourierCoeff_majThreeZeroOne ∅, fourierCoeff_majThreeZeroOne {0},
    fourierCoeff_majThreeZeroOne {1}, fourierCoeff_majThreeZeroOne {2},
    cubeLpNorm_two_majThreeZeroOne_sq] at hsplit
  simp only [↓reduceIte, Finset.singleton_ne_empty, true_or, or_true] at hsplit
  linarith

/-- Non-vacuity witness on `Fin 3 → Bool`: `Papers.arxiv_2105_03246.majThreeZeroOne` is balanced
(`p = 1 / 2`), has strictly positive tail weight `δ = 1 / 16`, is neither constant `0`/`1` nor
equal to any `coordBit i` or `antiCoordBit i`, and satisfies `‖f - x_i‖_2^2 = 1 / 4 ≤ 12 * δ`. -/
theorem majThreeZeroOne_witness :
    IsZeroOneValued majThreeZeroOne ∧
      cubeLpNorm 2 majThreeZeroOne ^ 2 = 1 / 2 ∧
      highDegreeFourierWeight majThreeZeroOne = 1 / 16 ∧
      0 < highDegreeFourierWeight majThreeZeroOne ∧
      majThreeZeroOne ≠ 0 ∧
      majThreeZeroOne ≠ (fun _ ↦ 1) ∧
      (∀ i : Fin 3, majThreeZeroOne ≠ coordBit i ∧ majThreeZeroOne ≠ antiCoordBit i) ∧
      (∀ i : Fin 3, cubeLpNorm 2 (majThreeZeroOne - coordBit i) ^ 2 = 1 / 4 ∧
        cubeLpNorm 2 (majThreeZeroOne - antiCoordBit i) ^ 2 = 3 / 4) ∧
      cubeLpNorm 2 (majThreeZeroOne - coordBit 0) ^ 2 ≤
        12 * highDegreeFourierWeight majThreeZeroOne := by
  have hne0 : majThreeZeroOne ≠ 0 := fun h ↦ by
    have hval := congr_fun h (fun _ ↦ true)
    simp at hval
  have hne1 : majThreeZeroOne ≠ (fun _ ↦ 1) := fun h ↦ by
    have hval := congr_fun h (fun _ ↦ false)
    simp at hval
  have hdist : ∀ i : Fin 3,
      cubeLpNorm 2 (majThreeZeroOne - coordBit i) ^ 2 = 1 / 4 ∧
        cubeLpNorm 2 (majThreeZeroOne - antiCoordBit i) ^ 2 = 3 / 4 := by
    intro i
    rw [isZeroOneValued_majThreeZeroOne.cubeLpNorm_two_sub_coordBit_sq
        cubeLpNorm_two_majThreeZeroOne_sq i,
      isZeroOneValued_majThreeZeroOne.cubeLpNorm_two_sub_antiCoordBit_sq
        cubeLpNorm_two_majThreeZeroOne_sq i,
      fourierCoeff_majThreeZeroOne {i}]
    fin_cases i <;> norm_num
  have hne_dict : ∀ i : Fin 3, majThreeZeroOne ≠ coordBit i ∧ majThreeZeroOne ≠ antiCoordBit i := by
    intro i
    obtain ⟨hc, ha⟩ := hdist i
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h, sub_self, cubeLpNorm_zero zero_lt_two] at hc; norm_num at hc
    · rw [h, sub_self, cubeLpNorm_zero zero_lt_two] at ha; norm_num at ha
  have hle : cubeLpNorm 2 (majThreeZeroOne - coordBit 0) ^ 2 ≤
      12 * highDegreeFourierWeight majThreeZeroOne := by
    rw [(hdist 0).1, highDegreeFourierWeight_majThreeZeroOne]; norm_num
  exact ⟨isZeroOneValued_majThreeZeroOne, cubeLpNorm_two_majThreeZeroOne_sq,
    highDegreeFourierWeight_majThreeZeroOne,
    by rw [highDegreeFourierWeight_majThreeZeroOne]; norm_num,
    hne0, hne1, hne_dict, hdist, hle⟩

/-- Instantiation check of `friedgut_kalai_naor_zero_one_strict_of_pos` and `fkn_trichotomy_fin` on
the non-dictator witness `Papers.arxiv_2105_03246.majThreeZeroOne`. -/
theorem majThreeZeroOne_satisfies_fkn_strict :
    ∃ K' K : ℝ, 0 < K' ∧ 0 < K ∧
      (cubeLpNorm 2 majThreeZeroOne ^ 2 < K' * highDegreeFourierWeight majThreeZeroOne ∨
        1 - K' * highDegreeFourierWeight majThreeZeroOne < cubeLpNorm 2 majThreeZeroOne ^ 2 ∨
        (∃ i : Fin 3, cubeLpNorm 2 (majThreeZeroOne - coordBit i) ^ 2 ≤
          K * highDegreeFourierWeight majThreeZeroOne) ∨
        (∃ i : Fin 3, cubeLpNorm 2 (majThreeZeroOne - antiCoordBit i) ^ 2 ≤
          K * highDegreeFourierWeight majThreeZeroOne)) := by
  obtain ⟨K', K, hK', hK, hmain⟩ := friedgut_kalai_naor_zero_one_strict_of_pos
  exact ⟨K', K, hK', hK, hmain 3 majThreeZeroOne isZeroOneValued_majThreeZeroOne
    majThreeZeroOne_witness.2.2.2.1⟩

/-- Zero-dimensional sanity check (`n = 0`): both constant `{0, 1}`-valued functions `0` and `1`
on `Fin 0 → Bool` satisfy `IsZeroOneValued.fkn_trichotomy_fin` with `δ = 0`. -/
theorem fkn_trichotomy_fin_zero_dim_witness :
    (cubeLpNorm 2 (0 : Ω[Fin 0] → ℝ) ^ 2 = 0 ∧
      highDegreeFourierWeight (0 : Ω[Fin 0] → ℝ) = 0 ∧
      (cubeLpNorm 2 (0 : Ω[Fin 0] → ℝ) ^ 2 ≤
        12 * highDegreeFourierWeight (0 : Ω[Fin 0] → ℝ) ∨
        1 - 12 * highDegreeFourierWeight (0 : Ω[Fin 0] → ℝ) ≤
          cubeLpNorm 2 (0 : Ω[Fin 0] → ℝ) ^ 2 ∨
        (∃ i : Fin 0, cubeLpNorm 2 ((0 : Ω[Fin 0] → ℝ) - coordBit i) ^ 2 ≤
          12 * highDegreeFourierWeight (0 : Ω[Fin 0] → ℝ)) ∨
        (∃ i : Fin 0, cubeLpNorm 2 ((0 : Ω[Fin 0] → ℝ) - antiCoordBit i) ^ 2 ≤
          12 * highDegreeFourierWeight (0 : Ω[Fin 0] → ℝ)))) ∧
    (cubeLpNorm 2 (fun _ : Ω[Fin 0] ↦ (1 : ℝ)) ^ 2 = 1 ∧
      highDegreeFourierWeight (fun _ : Ω[Fin 0] ↦ (1 : ℝ)) = 0 ∧
      (cubeLpNorm 2 (fun _ : Ω[Fin 0] ↦ (1 : ℝ)) ^ 2 ≤
        12 * highDegreeFourierWeight (fun _ : Ω[Fin 0] ↦ (1 : ℝ)) ∨
        1 - 12 * highDegreeFourierWeight (fun _ : Ω[Fin 0] ↦ (1 : ℝ)) ≤
          cubeLpNorm 2 (fun _ : Ω[Fin 0] ↦ (1 : ℝ)) ^ 2 ∨
        (∃ i : Fin 0, cubeLpNorm 2 ((fun _ : Ω[Fin 0] ↦ (1 : ℝ)) - coordBit i) ^ 2 ≤
          12 * highDegreeFourierWeight (fun _ : Ω[Fin 0] ↦ (1 : ℝ))) ∨
        (∃ i : Fin 0, cubeLpNorm 2 ((fun _ : Ω[Fin 0] ↦ (1 : ℝ)) - antiCoordBit i) ^ 2 ≤
          12 * highDegreeFourierWeight (fun _ : Ω[Fin 0] ↦ (1 : ℝ))))) := by
  have h0_norm : cubeLpNorm 2 (0 : Ω[Fin 0] → ℝ) ^ 2 = 0 := by
    rw [cubeLpNorm_zero zero_lt_two]; norm_num
  have h1_norm : cubeLpNorm 2 (fun _ : Ω[Fin 0] ↦ (1 : ℝ)) ^ 2 = 1 := by
    rw [cubeLpNorm_const zero_lt_two]; norm_num
  have h1_tail : highDegreeFourierWeight (fun _ : Ω[Fin 0] ↦ (1 : ℝ)) = 0 := by
    rw [highDegreeFourierWeight_def]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hcard := (Finset.mem_filter.mp hS).2
    have hle : S.card ≤ 0 := by simpa using S.card_le_univ
    omega
  exact ⟨⟨h0_norm, highDegreeFourierWeight_zero,
      (isZeroOneValued_zero : IsZeroOneValued (0 : Ω[Fin 0] → ℝ)).fkn_trichotomy_fin⟩,
    ⟨h1_norm, h1_tail,
      (isZeroOneValued_const_one :
        IsZeroOneValued (fun _ : Ω[Fin 0] ↦ (1 : ℝ))).fkn_trichotomy_fin⟩⟩

/-- Non-vacuity witness on `Fin 2 → Bool`: `coordBit 0` is balanced (`p = 1 / 2`) with `δ = 0`,
so the constant disjuncts `p ≤ 12 * δ` and `1 - 12 * δ ≤ p` both fail while the dictator disjunct
holds at `i = 0`. -/
theorem coordBit_fin_two_witness :
    IsZeroOneValued (coordBit (0 : Fin 2)) ∧
      cubeLpNorm 2 (coordBit (0 : Fin 2)) ^ 2 = 1 / 2 ∧
      highDegreeFourierWeight (coordBit (0 : Fin 2)) = 0 ∧
      ¬ (cubeLpNorm 2 (coordBit (0 : Fin 2)) ^ 2 ≤
        12 * highDegreeFourierWeight (coordBit (0 : Fin 2))) ∧
      ¬ (1 - 12 * highDegreeFourierWeight (coordBit (0 : Fin 2)) ≤
        cubeLpNorm 2 (coordBit (0 : Fin 2)) ^ 2) ∧
      cubeLpNorm 2 (coordBit (0 : Fin 2) - coordBit (0 : Fin 2)) ^ 2 ≤
        12 * highDegreeFourierWeight (coordBit (0 : Fin 2)) := by
  have h0 : highDegreeFourierWeight (coordBit (0 : Fin 2)) = 0 := by
    rw [highDegreeFourierWeight_def]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    rw [fourierCoeff_coordBit]
    have hcard := (Finset.mem_filter.mp hS).2
    have hne0 : S ≠ ∅ := fun h ↦ by simp [h] at hcard
    have hne1 : S ≠ {0} := fun h ↦ by simp [h] at hcard
    simp [hne0, hne1]
  have hp : cubeLpNorm 2 (coordBit (0 : Fin 2)) ^ 2 = 1 / 2 := cubeLpNorm_two_coordBit_sq 0
  refine ⟨isZeroOneValued_coordBit 0, hp, h0, by linarith, by linarith, ?_⟩
  rw [sub_self, cubeLpNorm_zero zero_lt_two, h0]; norm_num

/-- Non-vacuity and sharpness witness for `fkn_koenig_schuett_tomczak_fin` on `Fin 2`:
the unit vector `a = (1, 0)` satisfies `∑ i, a i ^ 2 = 1`, `max_i |a i| = 1`, and
`𝔼 |∑ i, a_i χ_i| = 1`, achieving equality in Theorem ``. -/
theorem koenig_schuett_tomczak_fin_two_witness :
    ∃ a : Fin 2 → ℝ, (∑ i : Fin 2, a i ^ 2 = 1) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ |a i|) = 1 ∧
      cubeExpect (fun x : Ω[Fin 2] ↦ |∑ i : Fin 2, a i * walshChar {i} x|) = 1 ∧
      |cubeExpect (fun x : Ω[Fin 2] ↦ |∑ i : Fin 2, a i * walshChar {i} x|) -
        Real.sqrt (2 / Real.pi)| =
        (1 - Real.sqrt (2 / Real.pi)) *
          Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ |a i|) := by
  let a : Fin 2 → ℝ := ![1, 0]
  have hsum : ∑ i : Fin 2, a i ^ 2 = 1 := by simp [a, Fin.sum_univ_two]
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ |a i|) = 1 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp [a]
    · exact le_trans (by simp [a])
        (Finset.le_sup' (f := fun i : Fin 2 ↦ |a i|) (Finset.mem_univ (0 : Fin 2)))
  have hexp : cubeExpect (fun x : Ω[Fin 2] ↦ |∑ i : Fin 2, a i * walshChar {i} x|) = 1 := by
    have hpt : (fun x : Ω[Fin 2] ↦ |∑ i : Fin 2, a i * walshChar {i} x|) = fun _ ↦ 1 := by
      ext x
      rw [Fin.sum_univ_two]
      simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        one_mul, zero_mul, add_zero, walshChar_singleton]
      cases x 0 <;> simp [boolSign_false, boolSign_true]
    rw [hpt, cubeExpect_const]
  have hc_pos : 0 < 1 - Real.sqrt (2 / Real.pi) := by
    linarith [TauCeti.one_div_five_lt_one_sub_sqrt_two_div_pi]
  refine ⟨a, hsum, hsup, hexp, ?_⟩
  rw [hexp, hsup, mul_one, abs_of_pos hc_pos]

end Witnesses

end Papers.arxiv_2105_03246
