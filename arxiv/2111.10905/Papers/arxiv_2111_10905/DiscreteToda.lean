module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew N. W. Hone, "Casting light on shadow
   Somos sequences", arXiv:2111.10905, https://arxiv.org/abs/2111.10905, DOI:
   https://doi.org/10.1017/s0017089522000167. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.WeierstrassZetaAddition
public import Mathlib.Topology.Algebra.Module.Alternating.Basic
public import Papers.arxiv_2111_10905.AnalyticFormulae
public import Papers.arxiv_2111_10905.Defs

import PaperLib.Analysis.SpecialFunctions.WeierstrassHalfPeriod
import PaperLib.Analysis.SpecialFunctions.WeierstrassSigmaDependence
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Elliptic.AdditionTheorem
import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

/-!
# Discrete Toda Map, Symplectic Structure, Elliptic Solution, and Flow Compatibility

Formalizes Section 3 (`Proposition \label{vdan}`, `Remark \label{toda}`, and
`Corollary \label{y3}`) of `main.tex` (`arXiv:2111.10905`).

## Main declarations

- `Papers.arxiv_2111_10905.todaStep`, `Papers.arxiv_2111_10905.symplecticForm2`,
  `Papers.arxiv_2111_10905.todaStep_preserves_symplectic`: discrete Toda map `eq (dtoda)` and
  symplectic preservation `dv ∧ dd`.
- `Papers.arxiv_2111_10905.discreteTodaH_invariant`,
  `Papers.arxiv_2111_10905.discreteTodaH_const`,
  `Papers.arxiv_2111_10905.isQRT_of_isDiscreteToda`,
  `Papers.arxiv_2111_10905.toda_qrt_parameter_identities`: conservation of `H` and QRT
  reduction `eq (abjform)`.
- `Papers.arxiv_2111_10905.toda_elliptic_solution_forward`,
  `Papers.arxiv_2111_10905.toda_elliptic_solution_inverse`: Weierstrass elliptic solutions
  `eq (vdan)`.
- `Papers.arxiv_2111_10905.poissonBracket`,
  `Papers.arxiv_2111_10905.toda_hamiltonian_poisson_compat`,
  `Papers.arxiv_2111_10905.toda_flow_compat_discreteToda`,
  `Papers.arxiv_2111_10905.toda_elliptic_flow`: Poisson-bracket compatibility and continuous
  Toda lattice flow `eq (toda)`.
- `Papers.arxiv_2111_10905.toda_elliptic_y3_sum`,
  `Papers.arxiv_2111_10905.toda_elliptic_y3`: telescoping formula `eq (vsum)` for `y^(iii)`.

## Source correspondence

`Proposition \label{vdan}` (`main.tex:560-608`, `eq (dtoda)`, `eq (abjform)`, `eq (vdan)`),
`Remark \label{toda}` (`main.tex:610-625`, `eq (toda)`), and `Corollary \label{y3}`
(`main.tex:627-640`, `eq (vsum)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_10905

noncomputable section

open Complex Filter Topology WeierstrassCurve ContinuousLinearMap
open scoped PeriodPair

/-! ### Discrete Toda Step, Symplectic 2-Form, Invariant `H`, and QRT Reduction -/

/-- Discrete Toda step `(v_{n-1}, d_n) ↦ (v_n, d_{n+1})` defined by `eq (dtoda)`. -/
def todaStep {K : Type*} [Field K] (u f : K) : K × K → K × K :=
  fun p ↦ (-p.1 + u / p.2, -p.2 - (-p.1 + u / p.2) ^ 2 - f)

/-- Function-level unfolding of `todaStep`. -/
theorem todaStep_def {K : Type*} [Field K] (u f : K) :
    todaStep u f = fun p ↦ (-p.1 + u / p.2, -p.2 - (-p.1 + u / p.2) ^ 2 - f) :=
  (rfl)

/-- Pointwise evaluation of `todaStep`. -/
@[simp, grind =] theorem todaStep_apply {K : Type*} [Field K] (u f : K) (p : K × K) :
    todaStep u f p = (-p.1 + u / p.2, -p.2 - (-p.1 + u / p.2) ^ 2 - f) :=
  (rfl)

/-- Equivalence between `IsDiscreteToda` and iteration of `todaStep`. -/
theorem isDiscreteToda_iff_todaStep {K : Type*} [Field K] (u f : K) (v d : ℤ → K) :
    IsDiscreteToda u f v d ↔ ∀ n : ℤ, (v n, d (n + 1)) = todaStep u f (v (n - 1), d n) := by
  rw [isDiscreteToda_iff]
  refine ⟨fun h n ↦ by obtain ⟨hv, hd⟩ := h n; ext <;> simp [hv, hd], fun h n ↦ ?_⟩
  have hn := h n
  simp only [todaStep_apply, Prod.mk.injEq] at hn
  exact ⟨hn.1, by rw [hn.2, hn.1]⟩

/-- Canonical symplectic 2-form `ω = dv ∧ dd` on `ℂ × ℂ`, mapping `m` to
`(m 0).1 * (m 1).2 - (m 1).1 * (m 0).2`. -/
def symplecticForm2 : (ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ :=
  AlternatingMap.mkContinuous
    { toFun := fun m ↦ (m 0).1 * (m 1).2 - (m 1).1 * (m 0).2
      map_update_add' := fun m i x y ↦ by
        fin_cases i <;> simp [Function.update] <;> ring
      map_update_smul' := fun m i c x ↦ by
        fin_cases i <;> simp [Function.update, smul_eq_mul] <;> ring
      map_eq_zero_of_eq' := fun m i j hij hne ↦ by
        have h01 : m 0 = m 1 := by
          fin_cases i <;> fin_cases j <;>
            first | exact absurd rfl hne | exact hij | exact hij.symm
        rw [h01]; ring }
    2
    (fun m ↦ by
      have htri : ‖(m 0).1 * (m 1).2 - (m 1).1 * (m 0).2‖ ≤
          ‖(m 0).1‖ * ‖(m 1).2‖ + ‖(m 1).1‖ * ‖(m 0).2‖ := by
        simpa [norm_mul] using norm_sub_le ((m 0).1 * (m 1).2) ((m 1).1 * (m 0).2)
      calc ‖(m 0).1 * (m 1).2 - (m 1).1 * (m 0).2‖
          ≤ ‖m 0‖ * ‖m 1‖ + ‖m 1‖ * ‖m 0‖ := htri.trans (add_le_add
            (mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) (norm_nonneg _))
            (mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) (norm_nonneg _)))
        _ = 2 * ∏ i : Fin 2, ‖m i‖ := by rw [Fin.prod_univ_two]; ring)

/-- Pointwise evaluation of `symplecticForm2`. -/
@[simp, grind =] theorem symplecticForm2_apply (m : Fin 2 → ℂ × ℂ) :
    symplecticForm2 m = (m 0).1 * (m 1).2 - (m 1).1 * (m 0).2 :=
  (rfl)

private lemma hasFDerivAt_todaStep (u f v d : ℂ) (hd : d ≠ 0) :
    let v' := -v + u / d
    let L₁ : (ℂ × ℂ) →L[ℂ] ℂ := -(fst ℂ ℂ ℂ) + (-u / d ^ 2) • snd ℂ ℂ ℂ
    let L₂ : (ℂ × ℂ) →L[ℂ] ℂ := -(snd ℂ ℂ ℂ) - (2 * v') • L₁
    HasFDerivAt (todaStep u f) (L₁.prod L₂) (v, d) := by
  intro v' L₁ L₂
  have hinv : HasFDerivAt (fun p : ℂ × ℂ ↦ (p.2)⁻¹)
      ((-(d ^ 2)⁻¹) • snd ℂ ℂ ℂ) (v, d) :=
    (hasDerivAt_inv hd).comp_hasFDerivAt (v, d) hasFDerivAt_snd
  have hdiv : HasFDerivAt (fun p : ℂ × ℂ ↦ u / p.2) ((-u / d ^ 2) • snd ℂ ℂ ℂ) (v, d) := by
    convert hinv.const_mul u using 1
    · ext p; simp [div_eq_mul_inv]
    · ext <;> simp; ring
  have h₁ : HasFDerivAt (fun p : ℂ × ℂ ↦ -p.1 + u / p.2) L₁ (v, d) :=
    hasFDerivAt_fst.neg.add hdiv
  have hsq : HasFDerivAt (fun p : ℂ × ℂ ↦ (-p.1 + u / p.2) ^ 2) ((2 * v') • L₁) (v, d) := by
    convert (h₁.pow 2) using 1
    simp only [v']
    ring_nf
  have h₂ : HasFDerivAt (fun p : ℂ × ℂ ↦ -p.2 - (-p.1 + u / p.2) ^ 2 - f) L₂ (v, d) :=
    (hasFDerivAt_snd.neg.sub hsq).sub_const f
  simpa only [todaStep_def] using h₁.prodMk h₂

/-- The discrete Toda map `todaStep u f` preserves the canonical symplectic 2-form `dv ∧ dd`
whenever `d ≠ 0`. -/
theorem todaStep_preserves_symplectic (u f v d : ℂ) (hd : d ≠ 0) :
    symplecticForm2.compContinuousLinearMap (fderiv ℂ (todaStep u f) (v, d)) =
      symplecticForm2 := by
  have hfd := (hasFDerivAt_todaStep u f v d hd).fderiv
  ext m
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hfd, symplecticForm2_apply,
    symplecticForm2_apply]
  simp only [Function.comp_def, ContinuousLinearMap.prod_apply, add_apply, sub_apply, neg_apply,
    smul_apply, coe_fst', coe_snd', smul_eq_mul]
  ring

/-- Single-step invariance of `discreteTodaH` under `todaStep u f` for `d ≠ 0`. -/
theorem discreteTodaH_invariant {K : Type*} [Field K] (u f v d : K) (hd : d ≠ 0) :
    discreteTodaH u f (todaStep u f (v, d)).1 (todaStep u f (v, d)).2 =
      discreteTodaH u f v d := by
  simp only [discreteTodaH_def, todaStep_apply]
  field_simp [hd]
  ring

/-- Conservation of `discreteTodaH u f (v (n - 1)) (d n)` along any `IsDiscreteToda u f v d`
orbit with `∀ n, d n ≠ 0`. -/
theorem discreteTodaH_const {K : Type*} [Field K] {u f : K} {v d : ℤ → K}
    (h : IsDiscreteToda u f v d) (hd : ∀ n : ℤ, d n ≠ 0) (n : ℤ) :
    discreteTodaH u f (v (n - 1)) (d n) = discreteTodaH u f (v (-1)) (d 0) := by
  have hstep (k : ℤ) :
      discreteTodaH u f (v k) (d (k + 1)) = discreteTodaH u f (v (k - 1)) (d k) := by
    have hk := (isDiscreteToda_iff_todaStep u f v d).mp h k
    have h1 : v k = (todaStep u f (v (k - 1), d k)).1 := congrArg Prod.fst hk
    have h2 : d (k + 1) = (todaStep u f (v (k - 1), d k)).2 := congrArg Prod.snd hk
    rw [h1, h2]
    exact discreteTodaH_invariant u f (v (k - 1)) (d k) (hd k)
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => simpa only [add_sub_cancel_right] using (hstep k).trans ih
  | pred k ih =>
      have hk := hstep (-(k : ℤ) - 1)
      simp only [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by omega] at hk
      exact hk.symm.trans ih

/-- Reduction of the discrete Toda map to the symmetric QRT map (`eq (abjform)`). -/
theorem isQRT_of_isDiscreteToda {K : Type*} [Field K] {u f : K} {v d : ℤ → K}
    (h : IsDiscreteToda u f v d) (hd : ∀ n : ℤ, d n ≠ 0) :
    let H := discreteTodaH u f (v (-1)) (d 0)
    IsQRT (u ^ 2) (H ^ 2 + u ^ 2 * f) d ∧
      ∀ n : ℤ, qrtInvariant (u ^ 2) (H ^ 2 + u ^ 2 * f) (d n) (d (n + 1)) = -2 * H := by
  intro H
  have hH (m : ℤ) : discreteTodaH u f (v (m - 1)) (d m) = H := discreteTodaH_const h hd m
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [isQRT_def]; intro n
    obtain ⟨hvn, hdn1⟩ := (isDiscreteToda_iff u f v d).mp h n
    obtain ⟨_, hdn⟩ := (isDiscreteToda_iff u f v d).mp h (n - 1)
    simp only [sub_add_cancel] at hdn
    have hHn : d n * (v (n - 1) ^ 2 + d n + f) - u * v (n - 1) = H := by
      simpa only [discreteTodaH_def] using hH n
    have hdm : d (n - 1) = -(d n + v (n - 1) ^ 2 + f) := by linear_combination hdn
    have huv : u * v (n - 1) = -(H + d n * d (n - 1)) := by
      rw [hdm]; linear_combination -hHn
    have hd1 : d n ^ 2 * d (n + 1) =
        d n ^ 2 * d (n - 1) + 2 * d n * (u * v (n - 1)) - u ^ 2 := by
      rw [hdn1, hvn, hdm]; field_simp [hd n]; ring
    have hmain : d n ^ 2 * (d (n + 1) * d (n - 1)) = u ^ 2 * d n + (H ^ 2 + u ^ 2 * f) := by
      calc d n ^ 2 * (d (n + 1) * d (n - 1))
          = (d n ^ 2 * d (n - 1) + 2 * d n * (u * v (n - 1)) - u ^ 2) * d (n - 1) := by
              rw [← mul_assoc, hd1]
        _ = d n ^ 2 * d (n - 1) ^ 2 + 2 * d n * d (n - 1) * (-(H + d n * d (n - 1))) -
              u ^ 2 * d (n - 1) := by rw [huv]; ring
        _ = H ^ 2 - (-(H + d n * d (n - 1))) ^ 2 - u ^ 2 * d (n - 1) := by ring
        _ = H ^ 2 - u ^ 2 * (v (n - 1) ^ 2 + d (n - 1)) := by rw [← huv]; ring
        _ = u ^ 2 * d n + (H ^ 2 + u ^ 2 * f) := by linear_combination -u ^ 2 * hdn
    exact eq_div_of_mul_eq (pow_ne_zero 2 (hd n)) (by rw [mul_comm, hmain])
  · obtain ⟨_, hdn1⟩ := (isDiscreteToda_iff u f v d).mp h n
    have hHn1 : d (n + 1) * (v n ^ 2 + d (n + 1) + f) - u * v n = H := by
      simpa only [discreteTodaH_def, add_sub_cancel_right] using hH (n + 1)
    have hdprod : d (n + 1) * d n = -H - u * v n := by
      have hs : v n ^ 2 + d (n + 1) + f = -d n := by linear_combination hdn1
      rw [hs] at hHn1; linear_combination -hHn1
    have hsum : d n + d (n + 1) = -v n ^ 2 - f := by linear_combination hdn1
    have hnum : d (n + 1) ^ 2 * d n ^ 2 + u ^ 2 * (d n + d (n + 1)) + (H ^ 2 + u ^ 2 * f) =
        -2 * H * (d (n + 1) * d n) := by
      rw [← mul_pow, hdprod, hsum]; ring
    rw [qrtInvariant_def]
    field_simp [hd n, hd (n + 1)]
    linear_combination hnum

/-- Parameter rewrite `eq (abjform)` when `u ≠ 0`: setting `v_const := -H / u`,
`u ^ 2 * (v_const ^ 2 + f) = H ^ 2 + u ^ 2 * f` and `2 * u * v_const = -2 * H`. -/
theorem toda_qrt_parameter_identities {K : Type*} [Field K] (u f H : K) (hu : u ≠ 0) :
    let v_const := -H / u
    u ^ 2 * (v_const ^ 2 + f) = H ^ 2 + u ^ 2 * f ∧ 2 * u * v_const = -2 * H := by
  intro v_const
  dsimp only [v_const]
  exact ⟨by field_simp [hu], by field_simp [hu]⟩

/-! ### Forward and Inverse Elliptic Solutions (`eq (vdan)`) -/

private lemma add_notMem_lattice_of_weierstrassP_ne (L : PeriodPair) {u v : ℂ}
    (h℘ : ℘[L] u ≠ ℘[L] v) : u + v ∉ L.lattice := by
  intro huv; apply h℘
  have hu : u = -v + ((⟨u + v, huv⟩ : L.lattice) : ℂ) := by simp
  rw [hu, L.weierstrassP_add_coe, L.weierstrassP_neg]

private lemma sub_notMem_lattice_of_weierstrassP_ne (L : PeriodPair) {u v : ℂ}
    (h℘ : ℘[L] u ≠ ℘[L] v) : u - v ∉ L.lattice := by
  intro huv; apply h℘
  have hu : u = v + ((⟨u - v, huv⟩ : L.lattice) : ℂ) := by simp
  rw [hu, L.weierstrassP_add_coe]

private lemma notMem_lattice_of_two_mul_notMem (L : PeriodPair) {z : ℂ}
    (h2z : 2 * z ∉ L.lattice) : z ∉ L.lattice := fun hz ↦
  h2z (by simpa [two_mul] using L.lattice.add_mem hz hz)

/-- **Forward elliptic solution of the discrete Toda map** (`Proposition \label{vdan}`,
`eq (vdan)`): for `ε ∈ {1, -1}`, `d_n = ℘(z) - ℘(z₀ + n z)`, and
`v_n = ε (ζ(z₀ + (n+1)z) - ζ(z₀ + n z) - ζ(z))`, `(v, d)` satisfies
`IsDiscreteToda (ε ℘'(z)) (-3 ℘(z)) v d` on the level set `H = -℘''(z) / 2`. -/
theorem toda_elliptic_solution_forward (L : PeriodPair) (z₀ z ε : ℂ) (hε : ε = 1 ∨ ε = -1)
    (h2z : 2 * z ∉ L.lattice) (hzn : ∀ n : ℤ, z₀ + (n : ℂ) * z ∉ L.lattice)
    (hdne : ∀ n : ℤ, ℘[L] z - ℘[L] (z₀ + (n : ℂ) * z) ≠ 0) :
    let u := ε * ℘'[L] z
    let f := -3 * ℘[L] z
    let d : ℤ → ℂ := fun n ↦ ℘[L] z - ℘[L] (z₀ + (n : ℂ) * z)
    let v : ℤ → ℂ := fun n ↦
      ε * (L.weierstrassZeta (z₀ + ((n + 1 : ℤ) : ℂ) * z) -
        L.weierstrassZeta (z₀ + (n : ℂ) * z) - L.weierstrassZeta z)
    IsDiscreteToda u f v d ∧
      ∀ n : ℤ, discreteTodaH u f (v (n - 1)) (d n) = -(deriv ℘'[L] z) / 2 := by
  intro u f d v
  have hz : z ∉ L.lattice := notMem_lattice_of_two_mul_notMem L h2z
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have htoda : IsDiscreteToda u f v d := by
    rw [isDiscreteToda_iff]; intro n
    set w := z₀ + (n : ℂ) * z
    have hwp : z₀ + ((n + 1 : ℤ) : ℂ) * z = w + z := by dsimp only [w]; push_cast; ring
    have hwm : z₀ + ((n - 1 : ℤ) : ℂ) * z = w - z := by dsimp only [w]; push_cast; ring
    have h℘ : ℘[L] w ≠ ℘[L] z := fun heq ↦ hdne n (by rw [heq, sub_self])
    have hv_sum : v n + v (n - 1) = u / d n := by
      dsimp only [v, u, d]
      rw [hwp, show ((n - 1 + 1 : ℤ) : ℂ) = (n : ℂ) by push_cast; ring, hwm]
      have hadd := L.weierstrassZeta_add_sub_sub_two_mul (hzn n) hz h℘
      change ε * (L.weierstrassZeta (w + z) - L.weierstrassZeta w - L.weierstrassZeta z) +
          ε * (L.weierstrassZeta w - L.weierstrassZeta (w - z) - L.weierstrassZeta z) =
        ε * ℘'[L] z / (℘[L] z - ℘[L] w)
      dsimp only [w] at hadd ⊢
      rw [show ε * (L.weierstrassZeta (z₀ + ↑n * z + z) - L.weierstrassZeta (z₀ + ↑n * z) -
          L.weierstrassZeta z) + ε * (L.weierstrassZeta (z₀ + ↑n * z) -
          L.weierstrassZeta (z₀ + ↑n * z - z) - L.weierstrassZeta z) =
          ε * (L.weierstrassZeta (z₀ + ↑n * z + z) - L.weierstrassZeta (z₀ + ↑n * z - z) -
            2 * L.weierstrassZeta z) by ring, hadd]
      ring
    have hv_sq : v n ^ 2 = ℘[L] w + ℘[L] z + ℘[L] (w + z) := by
      have hc : -(w + z) ∉ L.lattice := fun hm ↦
        hzn (n + 1) (by rw [hwp]; exact L.lattice.neg_mem_iff.mp hm)
      have hfs := L.weierstrassZeta_add_sq (hzn n) hz hc (by ring)
      rw [L.weierstrassZeta_neg, L.weierstrassP_neg] at hfs
      dsimp only [v]; rw [hwp, mul_pow, hε2, one_mul]; linear_combination hfs
    exact ⟨by linear_combination hv_sum, by dsimp only [d, f]; rw [hwp, hv_sq]; ring⟩
  refine ⟨htoda, fun n ↦ ?_⟩
  set w := z₀ + (n : ℂ) * z
  have hwm : z₀ + ((n - 1 : ℤ) : ℂ) * z = w - z := by dsimp only [w]; push_cast; ring
  have h℘ : ℘[L] w ≠ ℘[L] z := fun heq ↦ hdne n (by rw [heq, sub_self])
  have h1 := L.weierstrassZeta_add_sub_two_mul (hzn n) hz h℘
  have h2 := L.weierstrassZeta_add_sub_sub_two_mul (hzn n) hz h℘
  have hvp : 2 * (℘[L] z - ℘[L] w) * v (n - 1) = ε * (℘'[L] z + ℘'[L] w) := by
    dsimp only [v]
    rw [show ((n - 1 + 1 : ℤ) : ℂ) = (n : ℂ) by push_cast; ring, hwm]
    change 2 * (℘[L] z - ℘[L] w) *
        (ε * (L.weierstrassZeta w - L.weierstrassZeta (w - z) - L.weierstrassZeta z)) =
      ε * (℘'[L] z + ℘'[L] w)
    dsimp only [w] at h1 h2 ⊢
    rw [show 2 * (℘[L] z - ℘[L] (z₀ + ↑n * z)) *
        (ε * (L.weierstrassZeta (z₀ + ↑n * z) - L.weierstrassZeta (z₀ + ↑n * z - z) -
          L.weierstrassZeta z)) =
      ε * (℘[L] z - ℘[L] (z₀ + ↑n * z)) *
        ((L.weierstrassZeta (z₀ + ↑n * z + z) - L.weierstrassZeta (z₀ + ↑n * z - z) -
            2 * L.weierstrassZeta z) -
          (L.weierstrassZeta (z₀ + ↑n * z + z) - 2 * L.weierstrassZeta (z₀ + ↑n * z) +
            L.weierstrassZeta (z₀ + ↑n * z - z))) by ring, h1, h2]
    have hne : ℘[L] z - ℘[L] (z₀ + ↑n * z) ≠ 0 := hdne n
    have hne' : ℘[L] (z₀ + ↑n * z) - ℘[L] z ≠ 0 := sub_ne_zero.mpr h℘
    field_simp [hne, hne']; ring
  rw [discreteTodaH_def]
  dsimp only [d, u, f]
  change (℘[L] z - ℘[L] w) * (v (n - 1) ^ 2 + (℘[L] z - ℘[L] w) + -3 * ℘[L] z) -
      ε * ℘'[L] z * v (n - 1) = -(deriv ℘'[L] z) / 2
  have hdn_ne : 4 * (℘[L] z - ℘[L] w) ≠ 0 := mul_ne_zero (by norm_num) (hdne n)
  apply mul_left_cancel₀ hdn_ne
  calc 4 * (℘[L] z - ℘[L] w) *
        ((℘[L] z - ℘[L] w) * (v (n - 1) ^ 2 + (℘[L] z - ℘[L] w) + -3 * ℘[L] z) -
          ε * ℘'[L] z * v (n - 1))
      = (2 * (℘[L] z - ℘[L] w) * v (n - 1)) ^ 2 +
          4 * (℘[L] z - ℘[L] w) ^ 2 * (-2 * ℘[L] z - ℘[L] w) -
          2 * (ε * ℘'[L] z) * (2 * (℘[L] z - ℘[L] w) * v (n - 1)) := by ring
    _ = ℘'[L] w ^ 2 - ℘'[L] z ^ 2 +
          4 * (℘[L] z - ℘[L] w) ^ 2 * (-2 * ℘[L] z - ℘[L] w) := by
          rw [hvp, mul_pow, hε2, one_mul]
          linear_combination -2 * ℘'[L] z * (℘'[L] z + ℘'[L] w) * hε2
    _ = (4 * ℘[L] w ^ 3 - L.g₂ * ℘[L] w - L.g₃) - (4 * ℘[L] z ^ 3 - L.g₂ * ℘[L] z - L.g₃) +
          4 * (℘[L] z - ℘[L] w) ^ 2 * (-2 * ℘[L] z - ℘[L] w) := by
          rw [L.derivWeierstrassP_sq w (hzn n), L.derivWeierstrassP_sq z hz]
    _ = 4 * (℘[L] z - ℘[L] w) * (-(deriv ℘'[L] z) / 2) := by
          rw [L.deriv_derivWeierstrassP hz]; ring

/-- **Inverse / IVP elliptic solution of the discrete Toda map** (`Proposition \label{vdan}`):
given `u ≠ 0`, `d₀ ≠ 0`, `H = discreteTodaH u f vprev d₀`, a nonvanishing `IsDiscreteToda u f v d`
orbit with `(v (-1), d 0) = (vprev, d₀)`, and generic discriminant `g₂^3 - 27 g₃^2 ≠ 0`
for `lam = -f / 3`, `g₂ = 12 lam^2 + 4 H`, `g₃ = 4 lam^3 - g₂ lam - u^2`, there exist
`L : PeriodPair`, `z₀ z : ℂ`, and `ε ∈ {1, -1}` reproducing `u, f, H` and `(v, d)`. -/
theorem toda_elliptic_solution_inverse (u f H vprev d₀ : ℂ) (hu : u ≠ 0) (hd₀ : d₀ ≠ 0)
    (hH : H = discreteTodaH u f vprev d₀) (v d : ℤ → ℂ) (htoda : IsDiscreteToda u f v d)
    (hdne : ∀ n : ℤ, d n ≠ 0) (hv_init : v (-1) = vprev) (hd_init : d 0 = d₀)
    (hΔ :
      let lam := -f / 3
      let g₂ := 12 * lam ^ 2 + 4 * H
      let g₃ := 4 * lam ^ 3 - g₂ * lam - u ^ 2
      g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) :
    let lam := -f / 3
    let g₂ := 12 * lam ^ 2 + 4 * H
    let g₃ := 4 * lam ^ 3 - g₂ * lam - u ^ 2
    ∃ (L : PeriodPair) (z₀ z ε : ℂ), ε ∈ ({1, -1} : Set ℂ) ∧
      2 * z ∉ L.lattice ∧ (∀ n : ℤ, z₀ + (n : ℂ) * z ∉ L.lattice) ∧
      L.g₂ = g₂ ∧ L.g₃ = g₃ ∧
      u = ε * ℘'[L] z ∧ f = -3 * ℘[L] z ∧ H = -(deriv ℘'[L] z) / 2 ∧
      (∀ n : ℤ, d n = ℘[L] z - ℘[L] (z₀ + (n : ℂ) * z)) ∧
      (∀ n : ℤ, v n = ε * (L.weierstrassZeta (z₀ + ((n + 1 : ℤ) : ℂ) * z) -
        L.weierstrassZeta (z₀ + (n : ℂ) * z) - L.weierstrassZeta z)) := by
  intro lam g₂ g₃
  let L := PeriodPair.ofInvariants g₂ g₃ hΔ
  have hLg2 : L.g₂ = g₂ := PeriodPair.ofInvariants_g₂ g₂ g₃ hΔ
  have hLg3 : L.g₃ = g₃ := PeriodPair.ofInvariants_g₃ g₂ g₃ hΔ
  have hEqz : L.weierstrassCurve.toAffine.Equation lam (u / 2) := by
    rw [Affine.equation_iff]
    simp only [PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
      PeriodPair.weierstrassCurve_a₃, PeriodPair.weierstrassCurve_a₄,
      PeriodPair.weierstrassCurve_a₆, hLg2, hLg3]
    dsimp only [g₃]; ring
  obtain ⟨z, hzpt⟩ :=
    L.weierstrassPoint_surjective (.some lam (u / 2) (Affine.equation_iff_nonsingular.mp hEqz))
  have hz : z ∉ L.lattice := fun hmem ↦ by
    rw [L.weierstrassPoint_of_mem hmem] at hzpt; exact Affine.Point.some_ne_zero _ hzpt.symm
  rw [L.weierstrassPoint_of_notMem hz, Affine.Point.some.injEq] at hzpt
  have h℘z : ℘[L] z = lam := hzpt.1
  have h℘'z : ℘'[L] z = u := by linear_combination 2 * hzpt.2
  have h2z : 2 * z ∉ L.lattice :=
    mt (L.derivWeierstrassP_eq_zero_iff_two_mul_mem_lattice hz).mpr (h℘'z.symm ▸ hu)
  let r₀ := 2 * d₀ * vprev - u
  have hEqz₀ : L.weierstrassCurve.toAffine.Equation (lam - d₀) (r₀ / 2) := by
    rw [Affine.equation_iff]
    simp only [PeriodPair.weierstrassCurve_a₁, PeriodPair.weierstrassCurve_a₂,
      PeriodPair.weierstrassCurve_a₃, PeriodPair.weierstrassCurve_a₄,
      PeriodPair.weierstrassCurve_a₆, hLg2, hLg3]
    have h3lam : 3 * lam = -f := by dsimp only [lam]; ring
    rw [discreteTodaH_def] at hH; dsimp only [r₀, g₃, g₂]
    linear_combination -d₀ * hH + d₀ ^ 2 * h3lam
  obtain ⟨z₀, hz₀pt⟩ := L.weierstrassPoint_surjective
    (.some (lam - d₀) (r₀ / 2) (Affine.equation_iff_nonsingular.mp hEqz₀))
  have hz₀ : z₀ ∉ L.lattice := fun hmem ↦ by
    rw [L.weierstrassPoint_of_mem hmem] at hz₀pt; exact Affine.Point.some_ne_zero _ hz₀pt.symm
  rw [L.weierstrassPoint_of_notMem hz₀, Affine.Point.some.injEq] at hz₀pt
  have h℘z₀ : ℘[L] z₀ = lam - d₀ := hz₀pt.1
  have h℘'z₀ : ℘'[L] z₀ = r₀ := by linear_combination 2 * hz₀pt.2
  have h℘_ne₀ : ℘[L] z₀ ≠ ℘[L] z :=
    fun heq ↦ hd₀ (by rw [h℘z₀, h℘z] at heq; linear_combination -heq)
  have hz₀m : z₀ - z ∉ L.lattice := sub_notMem_lattice_of_weierstrassP_ne L h℘_ne₀
  have hv_init_eq :
      v (-1) = L.weierstrassZeta z₀ - L.weierstrassZeta (z₀ - z) - L.weierstrassZeta z := by
    have h1 := L.weierstrassZeta_add_sub_two_mul hz₀ hz h℘_ne₀
    have h2 := L.weierstrassZeta_add_sub_sub_two_mul hz₀ hz h℘_ne₀
    have hdiff : 2 * (L.weierstrassZeta z₀ - L.weierstrassZeta (z₀ - z) - L.weierstrassZeta z) =
        (L.weierstrassZeta (z₀ + z) - L.weierstrassZeta (z₀ - z) - 2 * L.weierstrassZeta z) -
          (L.weierstrassZeta (z₀ + z) - 2 * L.weierstrassZeta z₀ +
            L.weierstrassZeta (z₀ - z)) := by ring
    rw [h1, h2, h℘z₀, h℘z, h℘'z₀, h℘'z] at hdiff
    have hcalc : 2 * (L.weierstrassZeta z₀ - L.weierstrassZeta (z₀ - z) - L.weierstrassZeta z) =
        2 * vprev := by
      dsimp only [r₀] at hdiff
      rw [show lam - d₀ - lam = -d₀ by ring, show lam - (lam - d₀) = d₀ by ring] at hdiff
      field_simp [hd₀, neg_ne_zero.mpr hd₀] at hdiff
      apply mul_right_cancel₀ hd₀
      linear_combination hdiff
    rw [hv_init]; exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hcalc.symm
  have hf_eq : f = -3 * ℘[L] z := by rw [h℘z]; dsimp only [lam]; ring
  have hH_eq : H = -(deriv ℘'[L] z) / 2 := by
    rw [L.deriv_derivWeierstrassP hz, hLg2, h℘z]; dsimp only [g₂]; ring
  have hfwd : ∀ k : ℕ,
      z₀ + (k : ℂ) * z ∉ L.lattice ∧ z₀ + ((k : ℤ) - 1 : ℤ) * z ∉ L.lattice ∧
        d k = ℘[L] z - ℘[L] (z₀ + (k : ℂ) * z) ∧
        v (k - 1) = L.weierstrassZeta (z₀ + (k : ℂ) * z) -
          L.weierstrassZeta (z₀ + ((k : ℤ) - 1 : ℤ) * z) - L.weierstrassZeta z := by
    intro k; induction k with
    | zero =>
        exact ⟨by simpa using hz₀, by simpa [sub_eq_add_neg] using hz₀m,
          by simp [hd_init, h℘z, h℘z₀], by simpa [sub_eq_add_neg] using hv_init_eq⟩
    | succ k ih =>
        rcases ih with ⟨hw, _, hd_eq, hv_eq⟩
        set w := z₀ + (k : ℂ) * z
        have hwp : z₀ + ((k + 1 : ℕ) : ℂ) * z = w + z := by dsimp only [w]; push_cast; ring
        have hwm : z₀ + ((k : ℤ) - 1 : ℤ) * z = w - z := by dsimp only [w]; push_cast; ring
        have h℘k : ℘[L] w ≠ ℘[L] z := fun heq ↦ hdne k (by rw [hd_eq, heq, sub_self])
        have hw1 : w + z ∉ L.lattice := add_notMem_lattice_of_weierstrassP_ne L h℘k
        obtain ⟨hvk, hdk1⟩ := (isDiscreteToda_iff u f v d).mp htoda k
        have hsub : L.weierstrassZeta (w + z) - L.weierstrassZeta (w - z) -
            2 * L.weierstrassZeta z = u / d k := by
          rw [L.weierstrassZeta_add_sub_sub_two_mul hw hz h℘k, h℘'z, hd_eq]
        rw [hwm] at hv_eq
        have hvk_eq :
            v k = L.weierstrassZeta (w + z) - L.weierstrassZeta w - L.weierstrassZeta z := by
          rw [hvk, hv_eq]; linear_combination -hsub
        have hv_sq : v k ^ 2 = ℘[L] w + ℘[L] z + ℘[L] (w + z) := by
          have hc : -(w + z) ∉ L.lattice := fun hm ↦ hw1 (L.lattice.neg_mem_iff.mp hm)
          have hfs := L.weierstrassZeta_add_sq hw hz hc (by ring)
          rw [L.weierstrassZeta_neg, L.weierstrassP_neg] at hfs
          rw [hvk_eq]; linear_combination hfs
        refine ⟨by rwa [hwp], by simpa [Int.cast_natCast, add_sub_cancel_right] using hw, ?_, ?_⟩
        · have hd1 : d (k + 1) = ℘[L] z - ℘[L] (w + z) := by rw [hdk1, hd_eq, hv_sq, hf_eq]; ring
          simpa only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast,
            Int.cast_one, ← hwp] using hd1
        · simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Int.cast_natCast,
            ← hwp] using hvk_eq
  have hbwd : ∀ k : ℕ,
      z₀ + ((-(k : ℤ) : ℤ) : ℂ) * z ∉ L.lattice ∧
        z₀ + ((-(k : ℤ) - 1 : ℤ) : ℂ) * z ∉ L.lattice ∧
        d (-(k : ℤ)) = ℘[L] z - ℘[L] (z₀ + ((-(k : ℤ) : ℤ) : ℂ) * z) ∧
        v (-(k : ℤ) - 1) = L.weierstrassZeta (z₀ + ((-(k : ℤ) : ℤ) : ℂ) * z) -
          L.weierstrassZeta (z₀ + ((-(k : ℤ) - 1 : ℤ) : ℂ) * z) - L.weierstrassZeta z := by
    intro k; induction k with
    | zero =>
        exact ⟨by simpa using hz₀, by simpa [sub_eq_add_neg] using hz₀m,
          by simp [hd_init, h℘z, h℘z₀], by simpa [sub_eq_add_neg] using hv_init_eq⟩
    | succ k ih =>
        rcases ih with ⟨hw, hwm, hd_eq, hv_eq⟩
        set w := z₀ + ((-(k : ℤ) : ℤ) : ℂ) * z
        have hwm_eq : z₀ + ((-(k : ℤ) - 1 : ℤ) : ℂ) * z = w - z := by
          dsimp only [w]; push_cast; ring
        have hwm2 : z₀ + ((-(k : ℤ) - 2 : ℤ) : ℂ) * z = (w - z) - z := by
          dsimp only [w]; push_cast; ring
        rw [hwm_eq] at hwm hv_eq
        have hv_sq : v (-(k : ℤ) - 1) ^ 2 = ℘[L] (w - z) + ℘[L] z + ℘[L] w := by
          have hc : -w ∉ L.lattice := fun hm ↦ hw (L.lattice.neg_mem_iff.mp hm)
          have hfs := L.weierstrassZeta_add_sq hwm hz hc (by ring)
          rw [L.weierstrassZeta_neg, L.weierstrassP_neg] at hfs
          rw [hv_eq]; linear_combination hfs
        obtain ⟨hvm, hdm⟩ := (isDiscreteToda_iff u f v d).mp htoda (-(k : ℤ) - 1)
        simp only [sub_add_cancel] at hdm
        have hdm_eq : d (-(k : ℤ) - 1) = ℘[L] z - ℘[L] (w - z) := by
          linear_combination hdm - hd_eq - hv_sq - hf_eq
        have h℘m : ℘[L] (w - z) ≠ ℘[L] z := fun heq ↦
          hdne (-(k : ℤ) - 1) (by rw [hdm_eq, heq, sub_self])
        have hwmm : (w - z) - z ∉ L.lattice := sub_notMem_lattice_of_weierstrassP_ne L h℘m
        have hsub : L.weierstrassZeta w - L.weierstrassZeta ((w - z) - z) -
            2 * L.weierstrassZeta z = u / d (-(k : ℤ) - 1) := by
          have h2 := L.weierstrassZeta_add_sub_sub_two_mul hwm hz h℘m
          rw [sub_add_cancel] at h2; rw [h2, h℘'z, hdm_eq]
        have hvm_eq : v (-(k : ℤ) - 2) = L.weierstrassZeta (w - z) -
            L.weierstrassZeta ((w - z) - z) - L.weierstrassZeta z := by
          have hvm' : v (-(k : ℤ) - 2) = -v (-(k : ℤ) - 1) + u / d (-(k : ℤ) - 1) := by
            rw [show -(k : ℤ) - 2 = -(k : ℤ) - 1 - 1 by omega]; linear_combination hvm
          rw [hvm', hv_eq]; linear_combination -hsub
        have h0 : (-((k + 1 : ℕ) : ℤ) : ℤ) = -(k : ℤ) - 1 := by omega
        have h1 : (-((k + 1 : ℕ) : ℤ) - 1 : ℤ) = -(k : ℤ) - 2 := by omega
        rw [h1, h0, hwm_eq, hwm2]
        exact ⟨hwm, hwmm, hdm_eq, hvm_eq⟩
  refine ⟨L, z₀, z, 1, Or.inl rfl, h2z, fun n ↦ ?_, hLg2, hLg3, (one_mul _).trans h℘'z |>.symm,
    hf_eq, hH_eq, fun n ↦ ?_, fun n ↦ ?_⟩
  · rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · exact (hfwd k).1
    · exact (hbwd k).1
  · rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · exact (hfwd k).2.2.1
    · exact (hbwd k).2.2.1
  · rcases Int.eq_nat_or_neg (n + 1) with ⟨k, hk | hk⟩
    · have hk' : n = (k : ℤ) - 1 := by omega
      rw [hk']; simpa [add_sub_cancel_right] using (hfwd k).2.2.2
    · have hk' : n = -(k : ℤ) - 1 := by omega
      rw [hk']; simpa [add_sub_cancel_right] using (hbwd k).2.2.2

/-! ### Poisson Bracket and Continuous Toda Lattice Flow (`Remark \label{toda}`) -/

/-- Canonical Poisson bracket `{F, G} = ∂_d F ∂_v G - ∂_v F ∂_d G` on `(v, d) ∈ ℂ × ℂ`
corresponding to `{d, v} = 1` (`Remark \label{toda}`). -/
def poissonBracket (F G : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  fderiv ℂ F p (0, 1) * fderiv ℂ G p (1, 0) - fderiv ℂ F p (1, 0) * fderiv ℂ G p (0, 1)

/-- Definitional unfolding of `poissonBracket`. -/
theorem poissonBracket_def (F G : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
    poissonBracket F G p =
      fderiv ℂ F p (0, 1) * fderiv ℂ G p (1, 0) - fderiv ℂ F p (1, 0) * fderiv ℂ G p (0, 1) :=
  (rfl)

/-- Pointwise evaluation of `poissonBracket`. -/
@[simp, grind =] theorem poissonBracket_apply (F G : ℂ × ℂ → ℂ) (p : ℂ × ℂ) :
    poissonBracket F G p =
      fderiv ℂ F p (0, 1) * fderiv ℂ G p (1, 0) - fderiv ℂ F p (1, 0) * fderiv ℂ G p (0, 1) :=
  (rfl)

/-- Canonical Poisson bracket `{d, v} = 1` on `ℂ × ℂ`. -/
theorem poissonBracket_snd_fst (p : ℂ × ℂ) :
    poissonBracket Prod.snd Prod.fst p = 1 := by
  rw [poissonBracket_def, hasFDerivAt_snd.fderiv, hasFDerivAt_fst.fderiv]; simp

private lemma hasFDerivAt_discreteTodaH (u f v d : ℂ) :
    HasFDerivAt (fun p : ℂ × ℂ ↦ discreteTodaH u f p.1 p.2)
      ((2 * d * v - u) • fst ℂ ℂ ℂ + (v ^ 2 + 2 * d + f) • snd ℂ ℂ ℂ) (v, d) := by
  have hpow : HasFDerivAt (fun p : ℂ × ℂ ↦ p.1 ^ 2) ((2 * v) • fst ℂ ℂ ℂ) (v, d) := by
    convert (hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ)).pow 2 using 1
    ext <;> simp [smul_eq_mul]
  have hmul : HasFDerivAt (fun p : ℂ × ℂ ↦ p.2 * (p.1 ^ 2 + p.2 + f))
      (d • ((2 * v) • fst ℂ ℂ ℂ + snd ℂ ℂ ℂ) + (v ^ 2 + d + f) • snd ℂ ℂ ℂ) (v, d) :=
    hasFDerivAt_snd.mul ((hpow.add hasFDerivAt_snd).add_const f)
  convert hmul.sub (hasFDerivAt_fst.const_mul u) using 1
  · ext p; simp [discreteTodaH_def]
  · ext <;> simp [smul_eq_mul] <;> ring

/-- **Hamiltonian Poisson-bracket compatibility** (`Remark \label{toda}`): at any
`(vprev, dcurr, vcurr, dnext)` satisfying one discrete Toda step,
`{vcurr, H} = -∂_d H = dcurr - dnext` and `{dcurr, H} = ∂_v H = dcurr (vprev - vcurr)`. -/
theorem toda_hamiltonian_poisson_compat (u f vprev dcurr vcurr dnext : ℂ) (hd : dcurr ≠ 0)
    (hv : vcurr = -vprev + u / dcurr) (hd' : dnext = -dcurr - vcurr ^ 2 - f) :
    let H : ℂ × ℂ → ℂ := fun p ↦ discreteTodaH u f p.1 p.2
    poissonBracket Prod.fst H (vcurr, dnext) = -deriv (fun d ↦ discreteTodaH u f vcurr d) dnext ∧
      -deriv (fun d ↦ discreteTodaH u f vcurr d) dnext = dcurr - dnext ∧
      poissonBracket Prod.snd H (vprev, dcurr) = deriv (fun v ↦ discreteTodaH u f v dcurr) vprev ∧
      deriv (fun v ↦ discreteTodaH u f v dcurr) vprev = dcurr * (vprev - vcurr) := by
  intro H
  have hHd : HasDerivAt (fun d ↦ discreteTodaH u f vcurr d) (vcurr ^ 2 + 2 * dnext + f) dnext := by
    have hsq : HasDerivAt (fun d : ℂ ↦ d * (vcurr ^ 2 + d + f) - u * vcurr)
        (1 * (vcurr ^ 2 + dnext + f) + dnext * (0 + 1)) dnext :=
      ((hasDerivAt_id' dnext).fun_mul (((hasDerivAt_const dnext (vcurr ^ 2)).fun_add
        (hasDerivAt_id' dnext)).add_const f)).sub_const (u * vcurr)
    convert hsq using 1
    · ext d; simp [discreteTodaH_def]
    · ring
  have hHv : HasDerivAt (fun v ↦ discreteTodaH u f v dcurr) (2 * dcurr * vprev - u) vprev := by
    have hpow : HasDerivAt (fun v : ℂ ↦ v * v) (1 * vprev + vprev * 1) vprev :=
      (hasDerivAt_id' vprev).mul (hasDerivAt_id' vprev)
    have hsq : HasDerivAt (fun v : ℂ ↦ dcurr * (v ^ 2 + dcurr + f) - u * v)
        (dcurr * (2 * vprev) - u * 1) vprev := by
      have hp : HasDerivAt (fun v : ℂ ↦ v ^ 2 + dcurr + f) (2 * vprev) vprev := by
        convert (hpow.add_const dcurr).add_const f using 1
        · ext v; simp [sq]
        · ring
      exact (hp.const_mul dcurr).sub ((hasDerivAt_id' vprev).const_mul u)
    convert hsq using 1
    · ext v; simp [discreteTodaH_def]
    · ring
  have hp1 : poissonBracket Prod.fst H (vcurr, dnext) = -(vcurr ^ 2 + 2 * dnext + f) := by
    rw [poissonBracket_def, hasFDerivAt_fst.fderiv,
      (hasFDerivAt_discreteTodaH u f vcurr dnext).fderiv]
    simp [smul_eq_mul]
  have hp2 : poissonBracket Prod.snd H (vprev, dcurr) = 2 * dcurr * vprev - u := by
    rw [poissonBracket_def, hasFDerivAt_snd.fderiv,
      (hasFDerivAt_discreteTodaH u f vprev dcurr).fderiv]
    simp [smul_eq_mul]
  have hu : u = dcurr * (vprev + vcurr) := by rw [hv]; field_simp [hd]; ring
  exact ⟨by rw [hp1, hHd.deriv], by rw [hHd.deriv, hd']; ring,
    by rw [hp2, hHv.deriv], by rw [hHv.deriv, hu]; ring⟩

/-- **Continuous Toda flow compatibility** (`Remark \label{toda}`, `eq (toda)`): if `v, d` satisfy
`v̇_n = d_n - d_{n+1}` and `ḋ_n = d_n (v_{n-1} - v_n)` at `t` and `(v t, d t)` satisfies
`IsDiscreteToda u f` with `∀ k, d t k ≠ 0`, then `H`, `v_n + v_{n-1} - u / d_n`, and
`d_{n+1} + d_n + v_n^2 + f` all have derivative `0` at `t`. -/
theorem toda_flow_compat_discreteToda {u f t : ℂ} {v d : ℂ → ℤ → ℂ}
    (hv : ∀ n : ℤ, HasDerivAt (fun s ↦ v s n) (d t n - d t (n + 1)) t)
    (hd : ∀ n : ℤ, HasDerivAt (fun s ↦ d s n) (d t n * (v t (n - 1) - v t n)) t)
    (htoda : IsDiscreteToda u f (v t) (d t)) (hdne : ∀ n : ℤ, d t n ≠ 0) (n : ℤ) :
    HasDerivAt (fun s ↦ discreteTodaH u f (v s (n - 1)) (d s n)) 0 t ∧
      HasDerivAt (fun s ↦ v s n + v s (n - 1) - u / d s n) 0 t ∧
      HasDerivAt (fun s ↦ d s (n + 1) + d s n + v s n ^ 2 + f) 0 t ∧
      deriv (fun s ↦ discreteTodaH u f (v s (n - 1)) (d s n)) t = 0 ∧
      deriv (fun s ↦ v s n + v s (n - 1) - u / d s n) t = 0 ∧
      deriv (fun s ↦ d s (n + 1) + d s n + v s n ^ 2 + f) t = 0 := by
  obtain ⟨hvn, hdn1⟩ := (isDiscreteToda_iff u f (v t) (d t)).mp htoda n
  obtain ⟨_, hdn⟩ := (isDiscreteToda_iff u f (v t) (d t)).mp htoda (n - 1)
  obtain ⟨hvn1, _⟩ := (isDiscreteToda_iff u f (v t) (d t)).mp htoda (n + 1)
  simp only [sub_add_cancel] at hdn
  simp only [add_sub_cancel_right] at hvn1
  have hu0 : u = d t n * (v t n + v t (n - 1)) := by rw [hvn]; field_simp [hdne n]; ring
  have hu1 : u = d t (n + 1) * (v t (n + 1) + v t n) := by
    rw [hvn1]; field_simp [hdne (n + 1)]; ring
  have hH_deriv : HasDerivAt (fun s ↦ discreteTodaH u f (v s (n - 1)) (d s n)) 0 t := by
    have hpow : HasDerivAt (fun s ↦ v s (n - 1) ^ 2)
        (2 * v t (n - 1) * (d t (n - 1) - d t n)) t := by
      have hm := (hv (n - 1)).mul (hv (n - 1))
      convert hm using 1
      · ext s; simp [sq]
      · simp only [sub_add_cancel]; ring
    have hmul := (hd n).fun_mul ((hpow.fun_add (hd n)).add_const f)
    have hval : d t n * (v t (n - 1) - v t n) * (v t (n - 1) ^ 2 + d t n + f) +
        d t n * (2 * v t (n - 1) * (d t (n - 1) - d t n) + d t n * (v t (n - 1) - v t n)) -
        u * (d t (n - 1) - d t n) = 0 := by
      rw [hu0]; linear_combination (d t n * (v t (n - 1) - v t n)) * hdn
    have hsub := hmul.sub ((hv (n - 1)).const_mul u)
    convert hsub using 1
    · ext s; simp [discreteTodaH_def]
    · simp only [sub_add_cancel]; exact hval.symm
  have hrel1_deriv : HasDerivAt (fun s ↦ v s n + v s (n - 1) - u / d s n) 0 t := by
    have hdiv : HasDerivAt (fun s ↦ u / d s n)
        (-u * (d t n * (v t (n - 1) - v t n)) / d t n ^ 2) t := by
      convert ((hd n).inv (hdne n)).const_mul u using 1
      · ext s; simp [div_eq_mul_inv]
      · ring
    have hval : (d t n - d t (n + 1)) + (d t (n - 1) - d t n) -
        (-u * (d t n * (v t (n - 1) - v t n)) / d t n ^ 2) = 0 := by
      rw [hu0]; field_simp [hdne n]; linear_combination hdn - hdn1
    convert ((hv n).add (hv (n - 1))).sub hdiv using 1
    simp only [sub_add_cancel]; exact hval.symm
  have hrel2_deriv : HasDerivAt (fun s ↦ d s (n + 1) + d s n + v s n ^ 2 + f) 0 t := by
    have hpow : HasDerivAt (fun s ↦ v s n ^ 2) (2 * v t n * (d t n - d t (n + 1))) t := by
      convert (hv n).mul (hv n) using 1
      · ext s; simp [sq]
      · ring
    have hval : d t (n + 1) * (v t n - v t (n + 1)) + d t n * (v t (n - 1) - v t n) +
        2 * v t n * (d t n - d t (n + 1)) = 0 := by
      linear_combination hu1 - hu0
    convert (((hd (n + 1)).add (hd n)).add hpow).add_const f using 1
    simp only [add_sub_cancel_right]; exact hval.symm
  exact ⟨hH_deriv, hrel1_deriv, hrel2_deriv, hH_deriv.deriv, hrel1_deriv.deriv, hrel2_deriv.deriv⟩

/-- **Explicit elliptic Toda lattice flow** (`Remark \label{toda}`, `eq (toda)`): the family
`t ↦ (v_n(z₀ - ε t), d_n(z₀ - ε t))` obtained from `eq (vdan)` solves the continuous Toda
lattice ODEs `v̇_n = d_n - d_{n+1}` and `ḋ_n = d_n (v_{n-1} - v_n)`. -/
theorem toda_elliptic_flow (L : PeriodPair) (z₀ z ε t : ℂ) (hε : ε = 1 ∨ ε = -1)
    (hz : z ∉ L.lattice) (hzn : ∀ n : ℤ, z₀ - ε * t + (n : ℂ) * z ∉ L.lattice)
    (hdne : ∀ n : ℤ, ℘[L] z - ℘[L] (z₀ - ε * t + (n : ℂ) * z) ≠ 0) :
    let d : ℂ → ℤ → ℂ := fun s n ↦ ℘[L] z - ℘[L] (z₀ - ε * s + (n : ℂ) * z)
    let v : ℂ → ℤ → ℂ := fun s n ↦
      ε * (L.weierstrassZeta (z₀ - ε * s + ((n + 1 : ℤ) : ℂ) * z) -
        L.weierstrassZeta (z₀ - ε * s + (n : ℂ) * z) - L.weierstrassZeta z)
    ∀ n : ℤ,
      HasDerivAt (fun s ↦ v s n) (d t n - d t (n + 1)) t ∧
        HasDerivAt (fun s ↦ d s n) (d t n * (v t (n - 1) - v t n)) t := by
  intro d v n
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hw (k : ℤ) : HasDerivAt (fun s ↦ z₀ - ε * s + (k : ℂ) * z) (-ε) t := by
    have h0 : HasDerivAt (fun s : ℂ ↦ z₀ - ε * s) (-ε) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul ε).const_sub z₀
    simpa only [add_zero] using h0.add_const ((k : ℂ) * z)
  have hζ (k : ℤ) : HasDerivAt (fun s ↦ L.weierstrassZeta (z₀ - ε * s + (k : ℂ) * z))
      (ε * ℘[L] (z₀ - ε * t + (k : ℂ) * z)) t := by
    convert (L.hasDerivAt_weierstrassZeta (hzn k)).comp t (hw k) using 1
    · rfl
    · ring
  have hv_deriv : HasDerivAt (fun s ↦ v s n) (d t n - d t (n + 1)) t := by
    have hval : ε * (ε * ℘[L] (z₀ - ε * t + ((n + 1 : ℤ) : ℂ) * z) -
        ε * ℘[L] (z₀ - ε * t + (n : ℂ) * z)) = d t n - d t (n + 1) := by
      dsimp only [d]
      linear_combination (℘[L] (z₀ - ε * t + ((n + 1 : ℤ) : ℂ) * z) -
        ℘[L] (z₀ - ε * t + (n : ℂ) * z)) * hε2
    exact hval ▸ (((hζ (n + 1)).sub (hζ n)).sub_const (L.weierstrassZeta z)).const_mul ε
  have hd_deriv : HasDerivAt (fun s ↦ d s n) (d t n * (v t (n - 1) - v t n)) t := by
    set w := z₀ - ε * t + (n : ℂ) * z
    have hd0 : HasDerivAt (fun s ↦ d s n) (ε * ℘'[L] w) t := by
      convert ((L.hasDerivAt_weierstrassP (hzn n)).comp t (hw n)).const_sub (℘[L] z) using 1
      · rfl
      · dsimp only [w]; ring
    have hwp : z₀ - ε * t + ((n + 1 : ℤ) : ℂ) * z = w + z := by dsimp only [w]; push_cast; ring
    have hwm : z₀ - ε * t + ((n - 1 : ℤ) : ℂ) * z = w - z := by dsimp only [w]; push_cast; ring
    have h℘ : ℘[L] w ≠ ℘[L] z :=
      fun heq ↦ hdne n (by change ℘[L] z - ℘[L] w = 0; rw [heq, sub_self])
    have h1 := L.weierstrassZeta_add_sub_two_mul (hzn n) hz h℘
    have hdiff : d t n * (v t (n - 1) - v t n) = ε * ℘'[L] w := by
      dsimp only [d, v]
      rw [show ((n - 1 + 1 : ℤ) : ℂ) = (n : ℂ) by push_cast; ring, hwp, hwm]
      change (℘[L] z - ℘[L] w) *
          (ε * (L.weierstrassZeta w - L.weierstrassZeta (w - z) - L.weierstrassZeta z) -
            ε * (L.weierstrassZeta (w + z) - L.weierstrassZeta w - L.weierstrassZeta z)) =
        ε * ℘'[L] w
      dsimp only [w] at h1 ⊢
      rw [show ε * (L.weierstrassZeta (z₀ - ε * t + ↑n * z) -
          L.weierstrassZeta (z₀ - ε * t + ↑n * z - z) - L.weierstrassZeta z) -
          ε * (L.weierstrassZeta (z₀ - ε * t + ↑n * z + z) -
          L.weierstrassZeta (z₀ - ε * t + ↑n * z) - L.weierstrassZeta z) =
        -ε * (L.weierstrassZeta (z₀ - ε * t + ↑n * z + z) -
          2 * L.weierstrassZeta (z₀ - ε * t + ↑n * z) +
          L.weierstrassZeta (z₀ - ε * t + ↑n * z - z)) by ring, h1]
      have hne : ℘[L] (z₀ - ε * t + (n : ℂ) * z) - ℘[L] z ≠ 0 := sub_ne_zero.mpr h℘
      field_simp [hne]; ring
    rwa [← hdiff] at hd0
  exact ⟨hv_deriv, hd_deriv⟩

/-! ### Telescoping Shadow Solution `y^(iii)` (`Corollary \label{y3}`) -/

private lemma ratioSeq_sigmaSeq_eq (L : PeriodPair) (A B : ℂ) (hA : A ≠ 0) (hB : B ≠ 0)
    (z₀ z : ℂ) (hz : z ∉ L.lattice) {n : ℤ} (hzn : z₀ + (n : ℂ) * z ∉ L.lattice) :
    ratioSeq (sigmaSeq L A B z₀ z) n = ℘[L] z - ℘[L] (z₀ + (n : ℂ) * z) := by
  rw [ratioSeq_def, sigmaSeq_apply, sigmaSeq_apply, sigmaSeq_apply,
    show z₀ + ((n + 1 : ℤ) : ℂ) * z = (z₀ + (n : ℂ) * z) + z by push_cast; ring,
    show z₀ + ((n - 1 : ℤ) : ℂ) * z = (z₀ + (n : ℂ) * z) - z by push_cast; ring,
    show ℘[L] z - ℘[L] (z₀ + (n : ℂ) * z) = -(℘[L] (z₀ + (n : ℂ) * z) - ℘[L] z) by ring,
    L.weierstrassP_sub_eq_weierstrassSigma hzn hz]
  set σ := L.weierstrassSigma
  have hσz : σ z ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff z).mp hz
  have hσn : σ (z₀ + (n : ℂ) * z) ≠ 0 := mt (L.weierstrassSigma_eq_zero_iff _).mp hzn
  simp only [show ∀ k : ℤ, σ z ^ (k.natAbs ^ 2) = σ z ^ (k ^ 2)
    from fun k ↦ by rw [← zpow_natCast, Nat.cast_pow, Int.natAbs_sq]]
  have hBmul : B ^ (n + 1) * B ^ (n - 1) = (B ^ n) ^ 2 := by
    rw [sq, ← zpow_add₀ hB, ← zpow_add₀ hB]; congr 1; ring
  have hsmul : σ z ^ ((n + 1) ^ 2) * σ z ^ ((n - 1) ^ 2) = (σ z ^ (n ^ 2)) ^ 2 * σ z ^ 2 := by
    rw [sq (σ z ^ (n ^ 2)), ← zpow_natCast (σ z) 2, ← zpow_add₀ hσz, ← zpow_add₀ hσz,
      ← zpow_add₀ hσz]; congr 1; ring
  set sp := σ (z₀ + (n : ℂ) * z + z)
  set sm := σ (z₀ + (n : ℂ) * z - z)
  set sn := σ (z₀ + (n : ℂ) * z)
  rw [show (A * B ^ (n + 1) * sp / σ z ^ ((n + 1) ^ 2)) *
        (A * B ^ (n - 1) * sm / σ z ^ ((n - 1) ^ 2)) / (A * B ^ n * sn / σ z ^ (n ^ 2)) ^ 2 =
      (A ^ 2 * (B ^ (n + 1) * B ^ (n - 1)) * (sp * sm) * (σ z ^ (n ^ 2)) ^ 2) /
      ((A ^ 2 * (B ^ n) ^ 2 * sn ^ 2) * (σ z ^ ((n + 1) ^ 2) * σ z ^ ((n - 1) ^ 2))) by
      simp only [div_eq_mul_inv, mul_inv, inv_inv, inv_pow, mul_pow]; ring, hBmul, hsmul]
  field_simp [hA, zpow_ne_zero _ hB, hσz, hσn, zpow_ne_zero _ hσz]

/-- **Telescoping sum formula for the third shadow solution** (`Corollary \label{y3}`,
`eq (vsum)`): for `ε = 1` in `eq (vdan)` and `x = sigmaSeq L A B z₀ z`,
`-x n * ∑ j ∈ Finset.range n, v j = x n * (n ζ(z) + ζ(z₀) - ζ(z₀ + n z))`, which equals
`-x n * ζ(z₀ + n z)` modulo linear combinations of `y^(i) = x_n` and `y^(ii) = n x_n`. -/
theorem toda_elliptic_y3_sum (L : PeriodPair) (A B z₀ z : ℂ) (n : ℕ) :
    let x := sigmaSeq L A B z₀ z
    let v : ℤ → ℂ := fun j ↦
      L.weierstrassZeta (z₀ + ((j + 1 : ℤ) : ℂ) * z) -
        L.weierstrassZeta (z₀ + (j : ℤ) * z) - L.weierstrassZeta z
    (-x n) * ∑ j ∈ Finset.range n, v (j : ℤ) =
        x n * ((n : ℂ) * L.weierstrassZeta z + L.weierstrassZeta z₀ -
          L.weierstrassZeta (z₀ + (n : ℂ) * z)) ∧
      (-x n) * ∑ j ∈ Finset.range n, v (j : ℤ) - L.weierstrassZeta z₀ * x n -
          L.weierstrassZeta z * ((n : ℂ) * x n) =
        -x n * L.weierstrassZeta (z₀ + (n : ℂ) * z) := by
  intro x v
  have hsum : ∑ j ∈ Finset.range n, v (j : ℤ) =
      L.weierstrassZeta (z₀ + (n : ℂ) * z) - L.weierstrassZeta z₀ -
        (n : ℂ) * L.weierstrassZeta z := by
    have hsplit : ∑ j ∈ Finset.range n, v (j : ℤ) =
        (∑ j ∈ Finset.range n,
          (L.weierstrassZeta (z₀ + ((j + 1 : ℕ) : ℂ) * z) -
            L.weierstrassZeta (z₀ + (j : ℕ) * z))) -
          ∑ _j ∈ Finset.range n, L.weierstrassZeta z := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [v]; push_cast; ring
    rw [hsplit, Finset.sum_range_sub (fun k : ℕ ↦ L.weierstrassZeta (z₀ + (k : ℂ) * z)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp
  have h1 : (-x n) * ∑ j ∈ Finset.range n, v (j : ℤ) =
      x n * ((n : ℂ) * L.weierstrassZeta z + L.weierstrassZeta z₀ -
        L.weierstrassZeta (z₀ + (n : ℂ) * z)) := by
    rw [hsum]; ring
  exact ⟨h1, by rw [h1]; ring⟩

/-- Full `Corollary \label{y3}` combining `toda_elliptic_solution_forward` (with `ε = 1` and
`d = ratioSeq (sigmaSeq L A B z₀ z)`) and `toda_elliptic_y3_sum`. -/
theorem toda_elliptic_y3 (L : PeriodPair) (A B z₀ z : ℂ) (hA : A ≠ 0) (hB : B ≠ 0)
    (h2z : 2 * z ∉ L.lattice) (hzn : ∀ k : ℤ, z₀ + (k : ℂ) * z ∉ L.lattice)
    (hdne : ∀ k : ℤ, ℘[L] z - ℘[L] (z₀ + (k : ℂ) * z) ≠ 0) :
    let x := sigmaSeq L A B z₀ z
    let v : ℤ → ℂ := fun j ↦
      L.weierstrassZeta (z₀ + ((j + 1 : ℤ) : ℂ) * z) -
        L.weierstrassZeta (z₀ + (j : ℤ) * z) - L.weierstrassZeta z
    IsDiscreteToda (℘'[L] z) (-3 * ℘[L] z) v (ratioSeq x) ∧
      ∀ n : ℕ,
        (-x n) * ∑ j ∈ Finset.range n, v (j : ℤ) =
            x n * ((n : ℂ) * L.weierstrassZeta z + L.weierstrassZeta z₀ -
              L.weierstrassZeta (z₀ + (n : ℂ) * z)) ∧
          (-x n) * ∑ j ∈ Finset.range n, v (j : ℤ) - L.weierstrassZeta z₀ * x n -
              L.weierstrassZeta z * ((n : ℂ) * x n) =
            -x n * L.weierstrassZeta (z₀ + (n : ℂ) * z) := by
  intro x v
  have hz : z ∉ L.lattice := notMem_lattice_of_two_mul_notMem L h2z
  have hdr : ratioSeq x = fun k : ℤ ↦ ℘[L] z - ℘[L] (z₀ + (k : ℂ) * z) :=
    funext fun k ↦ ratioSeq_sigmaSeq_eq L A B hA hB z₀ z hz (hzn k)
  obtain ⟨htoda, _⟩ := toda_elliptic_solution_forward L z₀ z 1 (Or.inl rfl) h2z hzn hdne
  refine ⟨?_, fun n ↦ toda_elliptic_y3_sum L A B z₀ z n⟩
  rw [hdr]
  simpa only [one_mul] using htoda

end

end Papers.arxiv_2111_10905
