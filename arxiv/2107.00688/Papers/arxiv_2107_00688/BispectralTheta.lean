module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Alberto Grünbaum, "Commuting integral and
   differential operators and the master symmetries of the Korteweg–de Vries equation",
   arXiv:2107.00688, https://arxiv.org/abs/2107.00688, DOI:
   https://doi.org/10.1088/1361-6420/ac11c6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2107_00688.BesselModule
public import Papers.arxiv_2107_00688.Darboux
public import Papers.arxiv_2107_00688.ThetaPotentials

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Basic.Real.Basic
import Papers.arxiv_2107_00688.OperatorAlgebra

/-!
# Darboux-Transformed Bessel Eigenfunctions and Unconditional Bispectrality

Formalization of the Darboux-transformed eigenfunctions `\widetilde{f}_1`–`\widetilde{f}_4`,
their closed forms in `(f_n, f_{n+1})` and `besselJReducedFactor`, their smoothness in `x` and `z`,
and unconditional bispectrality (`\eqref{eq1}` and `\eqref{eq2}`) for `arXiv:2107.00688`.

## Main declarations

* `Papers.arxiv_2107_00688.ftilde₁`–`ftilde₄`, `ftilde₁_def`–`ftilde₄_def`,
  `ftilde₁_eq`–`ftilde₄_eq`, `ftilde₁_eq_reduced`–`ftilde₄_eq_reduced`.
* `contDiffAt_slepianEigenfn_left`, `contDiffAt_slepianEigenfn_right`,
  `contDiffAt_ftilde₁_left`–`contDiffAt_ftilde₄_left`,
  `contDiffAt_ftilde₁_right`–`contDiffAt_ftilde₄_right`.
* `schrodingerOpℂ_V₀_eigenfn`, `schrodingerOpℂ_V₁_eigenfn`,
  `schrodingerOpℂ_V₂_ftilde₁`–`schrodingerOpℂ_V₅_ftilde₄` (`\eqref{eq1}`).
* `besselDiffOpZ`, `besselDiffOpZ_def`, `besselDiffOpZ_congr`, `besselDiffOpZ_smul`,
  `besselDiffOpZ_add`, `besselDiffOpZ_sub`, `besselDiffOpZ_slepianEigenfn`,
  `bispectralOp₀`–`bispectralOp₅`, `bispectralPoly₀`–`bispectralPoly₅`,
  `bispectral_eq2_₀`–`bispectral_eq2_₅` (`\eqref{eq2}`).

## Source correspondence

* Section 3 (`\eqref{eq1}`–`\eqref{eq2}`, `main.tex` lines 625–637) and Section 5
  (`main.tex` lines 855–900, 1126–1147, 1261–1275, 1407–1421) of
  `main.tex` (`arXiv:2107.00688`).
-/

public section

namespace Papers.arxiv_2107_00688

open Set Filter
open scoped Topology ContDiff

/-! ### 1. Darboux Eigenfunctions `f̃₁`–`f̃₄`, Closed Forms, and Smoothness -/

/-- First Darboux-transformed eigenfunction `\widetilde{f}_1` (`\eqref{firsteigen}`, L888). -/
noncomputable def ftilde₁ (t₁ x z : ℝ) : ℂ :=
  darbouxEigenfn (fun t ↦ theta₂ t₁ t / theta₁ t) (fun t ↦ slepianEigenfn 1 t z) (z : ℂ) x

theorem ftilde₁_def (t₁ : ℝ) (z : ℝ) :
    (fun x ↦ ftilde₁ t₁ x z) =
      darbouxEigenfn (fun t ↦ theta₂ t₁ t / theta₁ t) (fun t ↦ slepianEigenfn 1 t z) (z : ℂ) := by
  ext x; simp [ftilde₁]

@[simp] theorem ftilde₁_apply (t₁ x z : ℝ) :
    ftilde₁ t₁ x z =
      darbouxEigenfn (fun t ↦ theta₂ t₁ t / theta₁ t) (fun t ↦ slepianEigenfn 1 t z) (z : ℂ) x :=
  by simp [ftilde₁]

/-- Second Darboux-transformed Bessel eigenfunction `\widetilde{f}_2` (`main.tex` L1138). -/
noncomputable def ftilde₂ (t₂ x z : ℝ) : ℂ :=
  darbouxEigenfn (fun t ↦ theta₃ t₂ t / theta₂ 0 t) (fun t ↦ slepianEigenfn 2 t z) (z : ℂ) x

theorem ftilde₂_def (t₂ : ℝ) (z : ℝ) :
    (fun x ↦ ftilde₂ t₂ x z) =
      darbouxEigenfn (fun t ↦ theta₃ t₂ t / theta₂ 0 t) (fun t ↦ slepianEigenfn 2 t z) (z : ℂ) :=
  by ext x; simp [ftilde₂]

@[simp] theorem ftilde₂_apply (t₂ x z : ℝ) :
    ftilde₂ t₂ x z =
      darbouxEigenfn (fun t ↦ theta₃ t₂ t / theta₂ 0 t) (fun t ↦ slepianEigenfn 2 t z) (z : ℂ) x :=
  by simp [ftilde₂]

/-- Third Darboux-transformed Bessel eigenfunction `\widetilde{f}_3` (`main.tex` L1271). -/
noncomputable def ftilde₃ (t₂ t₃ x z : ℝ) : ℂ :=
  darbouxEigenfn (fun t ↦ theta₄ t₂ t₃ t / theta₃ t₂ t) (fun t ↦ ftilde₂ t₂ t z) (z : ℂ) x

theorem ftilde₃_def (t₂ t₃ : ℝ) (z : ℝ) :
    (fun x ↦ ftilde₃ t₂ t₃ x z) =
      darbouxEigenfn (fun t ↦ theta₄ t₂ t₃ t / theta₃ t₂ t) (fun t ↦ ftilde₂ t₂ t z) (z : ℂ) := by
  ext x; simp [ftilde₃]

@[simp] theorem ftilde₃_apply (t₂ t₃ x z : ℝ) :
    ftilde₃ t₂ t₃ x z =
      darbouxEigenfn (fun t ↦ theta₄ t₂ t₃ t / theta₃ t₂ t) (fun t ↦ ftilde₂ t₂ t z) (z : ℂ) x :=
  by simp [ftilde₃]

/-- Fourth Darboux-transformed Bessel eigenfunction `\widetilde{f}_4` (`main.tex` L1418). -/
noncomputable def ftilde₄ (t₃ t₄ x z : ℝ) : ℂ :=
  darbouxEigenfn (fun t ↦ theta₅ t₃ t₄ t / theta₄ 0 t₃ t) (fun t ↦ ftilde₃ 0 t₃ t z) (z : ℂ) x

theorem ftilde₄_def (t₃ t₄ : ℝ) (z : ℝ) :
    (fun x ↦ ftilde₄ t₃ t₄ x z) =
      darbouxEigenfn (fun t ↦ theta₅ t₃ t₄ t / theta₄ 0 t₃ t) (fun t ↦ ftilde₃ 0 t₃ t z)
        (z : ℂ) := by
  ext x; simp [ftilde₄]

@[simp] theorem ftilde₄_apply (t₃ t₄ x z : ℝ) :
    ftilde₄ t₃ t₄ x z =
      darbouxEigenfn (fun t ↦ theta₅ t₃ t₄ t / theta₄ 0 t₃ t) (fun t ↦ ftilde₃ 0 t₃ t z)
        (z : ℂ) x := by
  simp [ftilde₄]

theorem contDiffAt_slepianEigenfn_left (n : ℕ) {x z : ℝ} (hx : 0 < x) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun t ↦ slepianEigenfn n t z) x := by
  have hcd := (contDiffOn_slepianEigenfn n).contDiffAt
    ((isOpen_Ioi.prod isOpen_ne).mem_nhds (⟨hx, hz⟩ : (x, z) ∈ Ioi 0 ×ˢ ({0}ᶜ : Set ℝ)))
  exact hcd.comp x (contDiffAt_id.prodMk contDiffAt_const)

theorem contDiffAt_slepianEigenfn_right (n : ℕ) {x z : ℝ} (hx : 0 ≤ x) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun t ↦ slepianEigenfn n x t) z := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simpa [show (fun t ↦ slepianEigenfn n 0 t) = 0 from
      funext (slepianEigenfn_zero_left n)] using contDiffAt_const
  · have hcd := (contDiffOn_slepianEigenfn n).contDiffAt
      ((isOpen_Ioi.prod isOpen_ne).mem_nhds (⟨hx_pos, hz⟩ : (x, z) ∈ Ioi 0 ×ˢ ({0}ᶜ : Set ℝ)))
    exact hcd.comp z (contDiffAt_const.prodMk contDiffAt_id)

theorem ftilde₁_eq (t₁ : ℝ) {x z : ℝ} (hx : 0 < x) (hθ : theta₂ t₁ x ≠ 0) (hz : z ≠ 0) :
    ftilde₁ t₁ x z =
      ((2 * (t₁ : ℂ)) / ((x : ℂ) * (theta₂ t₁ x : ℂ) * (z : ℂ))) * slepianEigenfn 1 x z -
        slepianEigenfn 2 x z := by
  have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hlog : deriv (fun t ↦ theta₂ t₁ t / theta₁ t) x / (theta₂ t₁ x / theta₁ x) =
      (3 * x ^ 2 - t₁) / (2 * x * theta₂ t₁ x) := by
    rw [((hasDerivAt_theta₂ t₁ x).fun_div (hasDerivAt_theta₁ hx) (by simp [hs0])).deriv,
      theta₁_apply, theta₂_apply]
    have hθ' : x ^ 2 + t₁ ≠ 0 := by simpa only [theta₂_apply] using hθ
    field_simp [hx.ne', hs0, hθ']
    rw [Real.sq_sqrt hx.le]; ring
  rw [ftilde₁_apply, darbouxEigenfn_apply, darbouxTransformℂ_apply,
    (hasDerivAt_slepianEigenfn_x 1 hx hz).deriv, hlog]
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hθC : (theta₂ t₁ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  push_cast
  field_simp [hxC, hzC, hθC]
  simp only [theta₂_apply]; push_cast; ring

theorem ftilde₂_eq (t₂ : ℝ) {x z : ℝ} (hx : 0 < x) (hθ : theta₃ t₂ x ≠ 0) (hz : z ≠ 0) :
    ftilde₂ t₂ x z =
      ((4 * (t₂ : ℂ)) / ((x : ℂ) * (redTheta₃ t₂ x : ℂ) * (z : ℂ))) * slepianEigenfn 2 x z -
        slepianEigenfn 3 x z := by
  have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hP : redTheta₃ t₂ x ≠ 0 := (theta₃_ne_zero_iff t₂ hx).mp hθ
  have hθ₂ : theta₂ 0 x ≠ 0 := by simp only [theta₂_apply]; positivity [hx.ne']
  have hlog : deriv (fun t ↦ theta₃ t₂ t / theta₂ 0 t) x / (theta₃ t₂ x / theta₂ 0 x) =
      ((15 / 4 : ℝ) * x ^ 4 - 3 * t₂) / (2 * x * redTheta₃ t₂ x) := by
    rw [((hasDerivAt_theta₃ t₂ hx).fun_div (hasDerivAt_theta₂ 0 x) hθ₂).deriv,
      theta₃_eq_redTheta₃, theta₂_apply, redTheta₃_apply]
    have hP' : (3 / 4 : ℝ) * x ^ 4 + t₂ ≠ 0 := by simpa only [redTheta₃_apply] using hP
    field_simp [hx.ne', hs0, hP']
    rw [Real.sq_sqrt hx.le]; ring
  rw [ftilde₂_apply, darbouxEigenfn_apply, darbouxTransformℂ_apply,
    (hasDerivAt_slepianEigenfn_x 2 hx hz).deriv, hlog]
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hPC : (redTheta₃ t₂ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP
  push_cast
  field_simp [hxC, hzC, hPC]
  simp only [redTheta₃_apply]; push_cast; ring

theorem ftilde₃_eq (t₂ t₃ : ℝ) {x z : ℝ} (hx : 0 < x) (hθ₃ : theta₃ t₂ x ≠ 0)
    (hθ₄ : theta₄ t₂ t₃ x ≠ 0) (hz : z ≠ 0) :
    ftilde₃ t₂ t₃ x z =
      (-1 - (20 * (t₂ : ℂ) * (redTheta₃ t₂ x : ℂ)) /
          ((x : ℂ) ^ 2 * (theta₄ t₂ t₃ x : ℂ) * (z : ℂ) ^ 2)) * slepianEigenfn 2 x z +
        ((5 * (redTheta₃ t₂ x : ℂ) ^ 2) /
          ((x : ℂ) * (theta₄ t₂ t₃ x : ℂ) * (z : ℂ))) * slepianEigenfn 3 x z := by
  have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hP : redTheta₃ t₂ x ≠ 0 := (theta₃_ne_zero_iff t₂ hx).mp hθ₃
  have hP_ev : ∀ᶠ t in 𝓝 x, 0 < t ∧ theta₃ t₂ t ≠ 0 :=
    (eventually_gt_nhds hx).and ((contDiffAt_theta₃ t₂ hx).continuousAt.eventually_ne hθ₃)
  have hev : (fun t ↦ ftilde₂ t₂ t z) =ᶠ[𝓝 x] fun t ↦
      ((4 * (t₂ : ℂ)) / ((t : ℂ) * (redTheta₃ t₂ t : ℂ) * (z : ℂ))) * slepianEigenfn 2 t z -
        slepianEigenfn 3 t z := by
    filter_upwards [hP_ev] with t ⟨ht, hθt⟩
    exact ftilde₂_eq t₂ ht hθt hz
  have hd_red : HasDerivAt (fun t : ℝ ↦ (redTheta₃ t₂ t : ℂ)) ((3 * x ^ 3 : ℝ) : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_redTheta₃ t₂ x)
  have hd_tC : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id' x)
  have hd_den : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * (redTheta₃ t₂ t : ℂ) * (z : ℂ))
      ((1 * (redTheta₃ t₂ x : ℂ) + (x : ℂ) * ((3 * x ^ 3 : ℝ) : ℂ)) * (z : ℂ)) x :=
    ((hd_tC.fun_mul hd_red).mul_const (z : ℂ))
  have hden0 : (x : ℂ) * (redTheta₃ t₂ x : ℂ) * (z : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')
      (Complex.ofReal_ne_zero.mpr hP)) (Complex.ofReal_ne_zero.mpr hz)
  have hd_coeff : HasDerivAt
      (fun t : ℝ ↦ (4 * (t₂ : ℂ)) / ((t : ℂ) * (redTheta₃ t₂ t : ℂ) * (z : ℂ)))
      (-(4 * (t₂ : ℂ)) * ((1 * (redTheta₃ t₂ x : ℂ) + (x : ℂ) * ((3 * x ^ 3 : ℝ) : ℂ)) *
        (z : ℂ)) / ((x : ℂ) * (redTheta₃ t₂ x : ℂ) * (z : ℂ)) ^ 2) x := by
    simpa [zero_mul, zero_sub] using
      ((hasDerivAt_const x (4 * (t₂ : ℂ))).fun_div hd_den hden0)
  have hd_ft2 :=
    (hd_coeff.fun_mul (hasDerivAt_slepianEigenfn_x 2 hx hz)).fun_sub
      (hasDerivAt_slepianEigenfn_x_sub (by omega : 1 ≤ 3) hx hz)
  have hd_ft2_eq := hev.deriv_eq.trans hd_ft2.deriv
  have hd4 := hasDerivAt_theta₄ t₂ t₃ x
  have hd3 := hasDerivAt_theta₃ t₂ hx
  have hlog : deriv (fun t ↦ theta₄ t₂ t₃ t / theta₃ t₂ t) x / (theta₄ t₂ t₃ x / theta₃ t₂ x) =
      (deriv (theta₄ t₂ t₃) x * theta₃ t₂ x - theta₄ t₂ t₃ x * deriv (theta₃ t₂) x) /
        (theta₄ t₂ t₃ x * theta₃ t₂ x) := by
    rw [(hd4.fun_div hd3 hθ₃).deriv, hd4.deriv, hd3.deriv]
    field_simp [hs0, hθ₃, hθ₄]
  rw [ftilde₃_apply, darbouxEigenfn_apply, darbouxTransformℂ_apply, hev.eq_of_nhds,
    hd_ft2_eq, hlog, hd4.deriv, hd3.deriv, theta₃_eq_redTheta₃]
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hPC : (redTheta₃ t₂ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP
  have h4C : (theta₄ t₂ t₃ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ₄
  have hsC : (Real.sqrt x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  have hsqC : (Real.sqrt x : ℂ) ^ 2 = (x : ℂ) := by exact_mod_cast Real.sq_sqrt hx.le
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  push_cast
  field_simp [hxC, hzC, hPC, h4C, hsC]
  simp only [theta₄_apply, redTheta₃_apply]
  push_cast
  rw [hsqC]
  ring

theorem ftilde₄_eq (t₃ t₄ : ℝ) {x z : ℝ} (hx : 0 < x) (hθ₄ : theta₄ 0 t₃ x ≠ 0)
    (hθ₅ : theta₅ t₃ t₄ x ≠ 0) (hz : z ≠ 0) :
    ftilde₄ t₃ t₄ x z =
      (((28 / 3 : ℂ) * (theta₄ 0 t₃ x : ℂ) ^ 2) /
          ((x : ℂ) ^ 5 * (redTheta₅ t₃ t₄ x : ℂ) * (z : ℂ))) * slepianEigenfn 2 x z +
        (1 - ((105 / 4 : ℂ) * (x : ℂ) ^ 2 * (theta₄ 0 t₃ x : ℂ)) /
          ((redTheta₅ t₃ t₄ x : ℂ) * (z : ℂ) ^ 2)) * slepianEigenfn 3 x z := by
  have hs0 : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hP₅ : redTheta₅ t₃ t₄ x ≠ 0 := (theta₅_ne_zero_iff t₃ t₄ hx).mp hθ₅
  have hθ₃_pos : ∀ t : ℝ, 0 < t → theta₃ 0 t ≠ 0 := fun t ht ↦ by
    rw [theta₃_ne_zero_iff 0 ht, redTheta₃_apply]; positivity [ht.ne']
  have h4_ev : ∀ᶠ t in 𝓝 x, 0 < t ∧ theta₄ 0 t₃ t ≠ 0 :=
    (eventually_gt_nhds hx).and
      ((contDiff_theta₄ 0 t₃).contDiffAt.continuousAt.eventually_ne hθ₄)
  have hev : (fun t ↦ ftilde₃ 0 t₃ t z) =ᶠ[𝓝 x] fun t ↦
      -slepianEigenfn 2 t z +
        ((45 * (t : ℂ) ^ 7) / (16 * (theta₄ 0 t₃ t : ℂ) * (z : ℂ))) *
          slepianEigenfn 3 t z := by
    filter_upwards [h4_ev] with t ⟨ht, h4t⟩
    rw [ftilde₃_eq 0 t₃ ht (hθ₃_pos t ht) h4t hz]
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have h4C : (theta₄ 0 t₃ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h4t
    have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_div, sub_zero, redTheta₃_apply]
    push_cast
    field_simp [htC, h4C, hzC]
    ring
  have hd_tC : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_id' x)
  have hd_num : HasDerivAt (fun t : ℝ ↦ 45 * (t : ℂ) ^ 7) (45 * (7 * (x : ℂ) ^ 6)) x := by
    simpa [mul_one] using (hd_tC.fun_pow 7).const_mul (45 : ℂ)
  have hd_th4 : HasDerivAt (fun t : ℝ ↦ (theta₄ 0 t₃ t : ℂ))
      (((15 / 4 : ℝ) * x ^ 7 + 15 * 0 * x ^ 3 + 2 * t₃ * x : ℝ) : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_theta₄ 0 t₃ x)
  have hd_den : HasDerivAt (fun t : ℝ ↦ 16 * (theta₄ 0 t₃ t : ℂ) * (z : ℂ))
      (16 * (((15 / 4 : ℝ) * x ^ 7 + 15 * 0 * x ^ 3 + 2 * t₃ * x : ℝ) : ℂ) * (z : ℂ)) x :=
    (hd_th4.const_mul (16 : ℂ)).mul_const (z : ℂ)
  have hden0 : 16 * (theta₄ 0 t₃ x : ℂ) * (z : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hθ₄))
      (Complex.ofReal_ne_zero.mpr hz)
  have hd_coeff := hd_num.fun_div hd_den hden0
  have hd_ft3 :=
    (hasDerivAt_slepianEigenfn_x 2 hx hz).neg.fun_add
      (hd_coeff.fun_mul (hasDerivAt_slepianEigenfn_x_sub (by omega : 1 ≤ 3) hx hz))
  have hd_ft3_eq := hev.deriv_eq.trans hd_ft3.deriv
  have hd5 := hasDerivAt_theta₅ t₃ t₄ hx
  have hd4 := hasDerivAt_theta₄ 0 t₃ x
  have hlog : deriv (fun t ↦ theta₅ t₃ t₄ t / theta₄ 0 t₃ t) x /
      (theta₅ t₃ t₄ x / theta₄ 0 t₃ x) =
      (deriv (theta₅ t₃ t₄) x * theta₄ 0 t₃ x - theta₅ t₃ t₄ x * deriv (theta₄ 0 t₃) x) /
        (theta₅ t₃ t₄ x * theta₄ 0 t₃ x) := by
    rw [(hd5.fun_div hd4 hθ₄).deriv, hd5.deriv, hd4.deriv]
    field_simp [hs0, hθ₄, hθ₅]
  rw [ftilde₄_apply, darbouxEigenfn_apply, darbouxTransformℂ_apply, hev.eq_of_nhds,
    hd_ft3_eq, hlog, hd5.deriv, hd4.deriv, theta₅_eq_redTheta₅]
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hPC : (redTheta₅ t₃ t₄ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP₅
  have h4C : (theta₄ 0 t₃ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ₄
  have hsC : (Real.sqrt x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  have hsqC : (Real.sqrt x : ℂ) ^ 2 = (x : ℂ) := by exact_mod_cast Real.sq_sqrt hx.le
  simp only [Nat.cast_ofNat, Nat.reduceSub]
  push_cast
  field_simp [hxC, hzC, hPC, h4C, hsC]
  simp only [theta₄_apply, redTheta₅_apply]
  push_cast
  rw [hsqC]
  ring

theorem ftilde₁_eq_reduced (t₁ : ℝ) {x z : ℝ} (hx : 0 < x) (hθ : theta₂ t₁ x ≠ 0) (hz : z ≠ 0) :
    ftilde₁ t₁ x z =
      (Real.sqrt x : ℂ) * ((z : ℂ) ^ (1 / 2 : ℂ)) *
        (((t₁ : ℂ) / (theta₂ t₁ x : ℂ)) * besselJReducedFactor 1 ((x * z : ℝ) : ℂ) -
          (((x : ℂ) * (z : ℂ)) ^ 2 / 4) * besselJReducedFactor 2 ((x * z : ℝ) : ℂ)) := by
  rw [ftilde₁_eq t₁ hx hθ hz, slepianEigenfn_apply, slepianEigenfn_apply,
    complex_besselJ_eq_pow_mul_reduced 1, complex_besselJ_eq_pow_mul_reduced 2]
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hθC : (theta₂ t₁ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  push_cast
  field_simp [hxC, hzC, hθC]
  ring

theorem ftilde₂_eq_reduced (t₂ : ℝ) {x z : ℝ} (hx : 0 < x) (hθ : theta₃ t₂ x ≠ 0) (hz : z ≠ 0) :
    ftilde₂ t₂ x z =
      (Real.sqrt x : ℂ) * ((z : ℂ) ^ (1 / 2 : ℂ)) *
        ((((t₂ : ℂ) * (x : ℂ) * (z : ℂ)) / (redTheta₃ t₂ x : ℂ)) *
            besselJReducedFactor 2 ((x * z : ℝ) : ℂ) -
          (((x : ℂ) * (z : ℂ)) ^ 3 / 8) * besselJReducedFactor 3 ((x * z : ℝ) : ℂ)) := by
  have hP : redTheta₃ t₂ x ≠ 0 := (theta₃_ne_zero_iff t₂ hx).mp hθ
  rw [ftilde₂_eq t₂ hx hθ hz, slepianEigenfn_apply, slepianEigenfn_apply,
    complex_besselJ_eq_pow_mul_reduced 2, complex_besselJ_eq_pow_mul_reduced 3]
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hPC : (redTheta₃ t₂ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP
  push_cast
  field_simp [hxC, hzC, hPC]
  ring

theorem ftilde₃_eq_reduced (t₂ t₃ : ℝ) {x z : ℝ} (hx : 0 < x) (hθ₃ : theta₃ t₂ x ≠ 0)
    (hθ₄ : theta₄ t₂ t₃ x ≠ 0) (hz : z ≠ 0) :
    ftilde₃ t₂ t₃ x z =
      (Real.sqrt x : ℂ) * ((z : ℂ) ^ (1 / 2 : ℂ)) *
        ((-(((x : ℂ) * (z : ℂ)) ^ 2 / 4) -
            5 * (t₂ : ℂ) * (redTheta₃ t₂ x : ℂ) / (theta₄ t₂ t₃ x : ℂ)) *
            besselJReducedFactor 2 ((x * z : ℝ) : ℂ) +
          (5 * (redTheta₃ t₂ x : ℂ) ^ 2 * ((x : ℂ) * (z : ℂ)) ^ 2 /
            (8 * (theta₄ t₂ t₃ x : ℂ))) * besselJReducedFactor 3 ((x * z : ℝ) : ℂ)) := by
  rw [ftilde₃_eq t₂ t₃ hx hθ₃ hθ₄ hz, slepianEigenfn_apply, slepianEigenfn_apply,
    complex_besselJ_eq_pow_mul_reduced 2, complex_besselJ_eq_pow_mul_reduced 3]
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have h4C : (theta₄ t₂ t₃ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ₄
  push_cast
  field_simp [hxC, hzC, h4C]
  ring

theorem ftilde₄_eq_reduced (t₃ t₄ : ℝ) {x z : ℝ} (hx : 0 < x) (hθ₄ : theta₄ 0 t₃ x ≠ 0)
    (hθ₅ : theta₅ t₃ t₄ x ≠ 0) (hz : z ≠ 0) :
    ftilde₄ t₃ t₄ x z =
      (Real.sqrt x : ℂ) * ((z : ℂ) ^ (1 / 2 : ℂ)) * ((x : ℂ) * (z : ℂ)) *
        (((7 / 3 : ℂ) * ((15 / 32 : ℂ) * (x : ℂ) ^ 6 + (t₃ : ℂ)) ^ 2 /
            (redTheta₅ t₃ t₄ x : ℂ)) * besselJReducedFactor 2 ((x * z : ℝ) : ℂ) +
          (((x : ℂ) * (z : ℂ)) ^ 2 / 8 -
            (105 / 32 : ℂ) * (x : ℂ) ^ 4 * (theta₄ 0 t₃ x : ℂ) /
              (redTheta₅ t₃ t₄ x : ℂ)) * besselJReducedFactor 3 ((x * z : ℝ) : ℂ)) := by
  have hP : redTheta₅ t₃ t₄ x ≠ 0 := (theta₅_ne_zero_iff t₃ t₄ hx).mp hθ₅
  rw [ftilde₄_eq t₃ t₄ hx hθ₄ hθ₅ hz, slepianEigenfn_apply, slepianEigenfn_apply,
    complex_besselJ_eq_pow_mul_reduced 2, complex_besselJ_eq_pow_mul_reduced 3, theta₄_apply]
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hPC : (redTheta₅ t₃ t₄ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP
  push_cast
  field_simp [hxC, hzC, hPC]
  ring

private theorem contDiffAt_ofReal_C (f : ℝ → ℝ) {x : ℝ} (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun t : ℝ ↦ (f t : ℂ)) x :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp x hf

private theorem contDiffAt_const_mul {g : ℝ → ℂ} {x : ℝ} (c : ℂ) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun t ↦ c * g t) x :=
  (contDiffAt_const (𝕜 := ℝ) (n := ∞) (x := x) (c := c)).mul hg

private theorem contDiffAt_const_sub {g : ℝ → ℂ} {x : ℝ} (c : ℂ) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun t ↦ c - g t) x :=
  (contDiffAt_const (𝕜 := ℝ) (n := ∞) (x := x) (c := c)).sub hg

private theorem contDiffAt_fun_div {f g : ℝ → ℂ} {x : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hg0 : g x ≠ 0) :
    ContDiffAt ℝ ∞ (fun t ↦ f t / g t) x :=
  (hf.mul (hg.inv hg0)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (div_eq_mul_inv (f t) (g t)).symm)

private theorem contDiffAt_const_div {g : ℝ → ℂ} {x : ℝ} (c : ℂ)
    (hg : ContDiffAt ℝ ∞ g x) (hg0 : g x ≠ 0) :
    ContDiffAt ℝ ∞ (fun t ↦ c / g t) x :=
  contDiffAt_fun_div (contDiffAt_const (𝕜 := ℝ) (n := ∞) (x := x) (c := c)) hg hg0

theorem contDiffAt_ftilde₁_left (t₁ : ℝ) {x z : ℝ} (hx : 0 < x)
    (hθ : theta₂ t₁ x ≠ 0) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun t ↦ ftilde₁ t₁ t z) x := by
  have hev : (fun t ↦ ftilde₁ t₁ t z) =ᶠ[𝓝 x] fun t ↦
      ((2 * (t₁ : ℂ)) / ((t : ℂ) * (theta₂ t₁ t : ℂ) * (z : ℂ))) * slepianEigenfn 1 t z -
        slepianEigenfn 2 t z := by
    filter_upwards [(eventually_gt_nhds hx).and
      ((contDiff_theta₂ t₁).contDiffAt.continuousAt.eventually_ne hθ)] with t ⟨ht, hθt⟩
    exact ftilde₁_eq t₁ ht hθt hz
  have hcd_den : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (t : ℂ) * (theta₂ t₁ t : ℂ) * (z : ℂ)) x :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.mul
      (contDiffAt_ofReal_C _ (contDiff_theta₂ t₁).contDiffAt)).mul contDiffAt_const)
  have hden0 : (x : ℂ) * (theta₂ t₁ x : ℂ) * (z : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')
      (Complex.ofReal_ne_zero.mpr hθ)) (Complex.ofReal_ne_zero.mpr hz)
  have hcd_coeff : ContDiffAt ℝ ∞
      (fun t : ℝ ↦ (2 * (t₁ : ℂ)) / ((t : ℂ) * (theta₂ t₁ t : ℂ) * (z : ℂ))) x :=
    contDiffAt_const_div (2 * (t₁ : ℂ)) hcd_den hden0
  have hcd := (hcd_coeff.mul (contDiffAt_slepianEigenfn_left 1 hx hz)).sub
    (contDiffAt_slepianEigenfn_left 2 hx hz)
  exact hcd.congr_of_eventuallyEq hev

theorem contDiffAt_ftilde₂_left (t₂ : ℝ) {x z : ℝ} (hx : 0 < x)
    (hθ : theta₃ t₂ x ≠ 0) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun t ↦ ftilde₂ t₂ t z) x := by
  have hP : redTheta₃ t₂ x ≠ 0 := (theta₃_ne_zero_iff t₂ hx).mp hθ
  have hev : (fun t ↦ ftilde₂ t₂ t z) =ᶠ[𝓝 x] fun t ↦
      ((4 * (t₂ : ℂ)) / ((t : ℂ) * (redTheta₃ t₂ t : ℂ) * (z : ℂ))) * slepianEigenfn 2 t z -
        slepianEigenfn 3 t z := by
    filter_upwards [(eventually_gt_nhds hx).and
      ((contDiffAt_theta₃ t₂ hx).continuousAt.eventually_ne hθ)] with t ⟨ht, hθt⟩
    exact ftilde₂_eq t₂ ht hθt hz
  have hcd_den : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (t : ℂ) * (redTheta₃ t₂ t : ℂ) * (z : ℂ)) x :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.mul
      (contDiffAt_ofReal_C _ (contDiff_redTheta₃ t₂).contDiffAt)).mul contDiffAt_const)
  have hden0 : (x : ℂ) * (redTheta₃ t₂ x : ℂ) * (z : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')
      (Complex.ofReal_ne_zero.mpr hP)) (Complex.ofReal_ne_zero.mpr hz)
  have hcd_coeff : ContDiffAt ℝ ∞
      (fun t : ℝ ↦ (4 * (t₂ : ℂ)) / ((t : ℂ) * (redTheta₃ t₂ t : ℂ) * (z : ℂ))) x :=
    contDiffAt_const_div (4 * (t₂ : ℂ)) hcd_den hden0
  have hcd := (hcd_coeff.mul (contDiffAt_slepianEigenfn_left 2 hx hz)).sub
    (contDiffAt_slepianEigenfn_left 3 hx hz)
  exact hcd.congr_of_eventuallyEq hev

theorem contDiffAt_ftilde₃_left (t₂ t₃ : ℝ) {x z : ℝ} (hx : 0 < x)
    (hθ₃ : theta₃ t₂ x ≠ 0) (hθ₄ : theta₄ t₂ t₃ x ≠ 0) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun t ↦ ftilde₃ t₂ t₃ t z) x := by
  have hev : (fun t ↦ ftilde₃ t₂ t₃ t z) =ᶠ[𝓝 x] fun t ↦
      (-1 - (20 * (t₂ : ℂ) * (redTheta₃ t₂ t : ℂ)) /
          ((t : ℂ) ^ 2 * (theta₄ t₂ t₃ t : ℂ) * (z : ℂ) ^ 2)) * slepianEigenfn 2 t z +
        ((5 * (redTheta₃ t₂ t : ℂ) ^ 2) /
          ((t : ℂ) * (theta₄ t₂ t₃ t : ℂ) * (z : ℂ))) * slepianEigenfn 3 t z := by
    filter_upwards [(eventually_gt_nhds hx).and
      (((contDiffAt_theta₃ t₂ hx).continuousAt.eventually_ne hθ₃).and
        ((contDiff_theta₄ t₂ t₃).contDiffAt.continuousAt.eventually_ne hθ₄))] with
      t ⟨ht, h3t, h4t⟩
    exact ftilde₃_eq t₂ t₃ ht h3t h4t hz
  have hred : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (redTheta₃ t₂ t : ℂ)) x :=
    contDiffAt_ofReal_C _ (contDiff_redTheta₃ t₂).contDiffAt
  have hth4 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (theta₄ t₂ t₃ t : ℂ)) x :=
    contDiffAt_ofReal_C _ (contDiff_theta₄ t₂ t₃).contDiffAt
  have hden1 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (t : ℂ) ^ 2 * (theta₄ t₂ t₃ t : ℂ) * (z : ℂ) ^ 2) x :=
    (((Complex.ofRealCLM.contDiff.contDiffAt.pow 2).mul hth4).mul contDiffAt_const)
  have hden2 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (t : ℂ) * (theta₄ t₂ t₃ t : ℂ) * (z : ℂ)) x :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.mul hth4).mul contDiffAt_const)
  have h10 : (x : ℂ) ^ 2 * (theta₄ t₂ t₃ x : ℂ) * (z : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx.ne'))
      (Complex.ofReal_ne_zero.mpr hθ₄)) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hz))
  have h20 : (x : ℂ) * (theta₄ t₂ t₃ x : ℂ) * (z : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')
      (Complex.ofReal_ne_zero.mpr hθ₄)) (Complex.ofReal_ne_zero.mpr hz)
  have hcd_q1 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (20 * (t₂ : ℂ) * (redTheta₃ t₂ t : ℂ)) /
      ((t : ℂ) ^ 2 * (theta₄ t₂ t₃ t : ℂ) * (z : ℂ) ^ 2)) x :=
    contDiffAt_fun_div (contDiffAt_const_mul (20 * (t₂ : ℂ)) hred) hden1 h10
  have hcd_c1 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ -1 - (20 * (t₂ : ℂ) * (redTheta₃ t₂ t : ℂ)) /
      ((t : ℂ) ^ 2 * (theta₄ t₂ t₃ t : ℂ) * (z : ℂ) ^ 2)) x :=
    contDiffAt_const_sub (-1 : ℂ) hcd_q1
  have hcd_c2 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (5 * (redTheta₃ t₂ t : ℂ) ^ 2) /
      ((t : ℂ) * (theta₄ t₂ t₃ t : ℂ) * (z : ℂ))) x :=
    contDiffAt_fun_div (contDiffAt_const_mul (5 : ℂ) (hred.pow 2)) hden2 h20
  have hcd := (hcd_c1.mul (contDiffAt_slepianEigenfn_left 2 hx hz)).add
    (hcd_c2.mul (contDiffAt_slepianEigenfn_left 3 hx hz))
  exact hcd.congr_of_eventuallyEq hev

theorem contDiffAt_ftilde₄_left (t₃ t₄ : ℝ) {x z : ℝ} (hx : 0 < x)
    (hθ₄ : theta₄ 0 t₃ x ≠ 0) (hθ₅ : theta₅ t₃ t₄ x ≠ 0) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun t ↦ ftilde₄ t₃ t₄ t z) x := by
  have hP : redTheta₅ t₃ t₄ x ≠ 0 := (theta₅_ne_zero_iff t₃ t₄ hx).mp hθ₅
  have hev : (fun t ↦ ftilde₄ t₃ t₄ t z) =ᶠ[𝓝 x] fun t ↦
      (((28 / 3 : ℂ) * (theta₄ 0 t₃ t : ℂ) ^ 2) /
          ((t : ℂ) ^ 5 * (redTheta₅ t₃ t₄ t : ℂ) * (z : ℂ))) * slepianEigenfn 2 t z +
        (1 - ((105 / 4 : ℂ) * (t : ℂ) ^ 2 * (theta₄ 0 t₃ t : ℂ)) /
          ((redTheta₅ t₃ t₄ t : ℂ) * (z : ℂ) ^ 2)) * slepianEigenfn 3 t z := by
    filter_upwards [(eventually_gt_nhds hx).and
      (((contDiff_theta₄ 0 t₃).contDiffAt.continuousAt.eventually_ne hθ₄).and
        ((contDiffAt_theta₅ t₃ t₄ hx).continuousAt.eventually_ne hθ₅))] with t ⟨ht, h4t, h5t⟩
    exact ftilde₄_eq t₃ t₄ ht h4t h5t hz
  have hth4 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (theta₄ 0 t₃ t : ℂ)) x :=
    contDiffAt_ofReal_C _ (contDiff_theta₄ 0 t₃).contDiffAt
  have hred5 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (redTheta₅ t₃ t₄ t : ℂ)) x :=
    contDiffAt_ofReal_C _ (contDiff_redTheta₅ t₃ t₄).contDiffAt
  have hden1 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (t : ℂ) ^ 5 * (redTheta₅ t₃ t₄ t : ℂ) * (z : ℂ)) x :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.pow 5).mul hred5).mul contDiffAt_const
  have hden2 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ (redTheta₅ t₃ t₄ t : ℂ) * (z : ℂ) ^ 2) x :=
    hred5.mul contDiffAt_const
  have h10 : (x : ℂ) ^ 5 * (redTheta₅ t₃ t₄ x : ℂ) * (z : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 5 (Complex.ofReal_ne_zero.mpr hx.ne'))
      (Complex.ofReal_ne_zero.mpr hP)) (Complex.ofReal_ne_zero.mpr hz)
  have h20 : (redTheta₅ t₃ t₄ x : ℂ) * (z : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hP) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hz))
  have hcd_c1 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ ((28 / 3 : ℂ) * (theta₄ 0 t₃ t : ℂ) ^ 2) /
      ((t : ℂ) ^ 5 * (redTheta₅ t₃ t₄ t : ℂ) * (z : ℂ))) x :=
    contDiffAt_fun_div (contDiffAt_const_mul (28 / 3 : ℂ) (hth4.pow 2)) hden1 h10
  have hcd_q2 : ContDiffAt ℝ ∞ (fun t : ℝ ↦ ((105 / 4 : ℂ) * (t : ℂ) ^ 2 * (theta₄ 0 t₃ t : ℂ)) /
      ((redTheta₅ t₃ t₄ t : ℂ) * (z : ℂ) ^ 2)) x :=
    contDiffAt_fun_div
      ((contDiffAt_const_mul (105 / 4 : ℂ) (Complex.ofRealCLM.contDiff.contDiffAt.pow 2)).mul hth4)
      hden2 h20
  have hcd_c2 : ContDiffAt ℝ ∞ (fun t : ℝ ↦
      1 - ((105 / 4 : ℂ) * (t : ℂ) ^ 2 * (theta₄ 0 t₃ t : ℂ)) /
        ((redTheta₅ t₃ t₄ t : ℂ) * (z : ℂ) ^ 2)) x :=
    contDiffAt_const_sub (1 : ℂ) hcd_q2
  have hcd := (hcd_c1.mul (contDiffAt_slepianEigenfn_left 2 hx hz)).add
    (hcd_c2.mul (contDiffAt_slepianEigenfn_left 3 hx hz))
  exact hcd.congr_of_eventuallyEq hev

theorem contDiffAt_ftilde₁_right (t₁ : ℝ) {x z : ℝ} (hx : 0 < x)
    (hθ : theta₂ t₁ x ≠ 0) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun s ↦ ftilde₁ t₁ x s) z := by
  have hev : (fun s ↦ ftilde₁ t₁ x s) =ᶠ[𝓝 z] fun s ↦
      ((2 * (t₁ : ℂ)) / ((x : ℂ) * (theta₂ t₁ x : ℂ) * (s : ℂ))) * slepianEigenfn 1 x s -
        slepianEigenfn 2 x s := by
    filter_upwards [isOpen_ne.mem_nhds hz] with s hs
    exact ftilde₁_eq t₁ hx hθ hs
  have hden : ContDiffAt ℝ ∞ (fun s : ℝ ↦ (x : ℂ) * (theta₂ t₁ x : ℂ) * (s : ℂ)) z :=
    contDiffAt_const_mul ((x : ℂ) * (theta₂ t₁ x : ℂ)) Complex.ofRealCLM.contDiff.contDiffAt
  have hden0 : (x : ℂ) * (theta₂ t₁ x : ℂ) * (z : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')
      (Complex.ofReal_ne_zero.mpr hθ)) (Complex.ofReal_ne_zero.mpr hz)
  have hcd_coeff : ContDiffAt ℝ ∞
      (fun s : ℝ ↦ (2 * (t₁ : ℂ)) / ((x : ℂ) * (theta₂ t₁ x : ℂ) * (s : ℂ))) z :=
    contDiffAt_const_div (2 * (t₁ : ℂ)) hden hden0
  have hcd := (hcd_coeff.mul (contDiffAt_slepianEigenfn_right 1 hx.le hz)).sub
    (contDiffAt_slepianEigenfn_right 2 hx.le hz)
  exact hcd.congr_of_eventuallyEq hev

theorem contDiffAt_ftilde₂_right (t₂ : ℝ) {x z : ℝ} (hx : 0 < x)
    (hθ : theta₃ t₂ x ≠ 0) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun s ↦ ftilde₂ t₂ x s) z := by
  have hP : redTheta₃ t₂ x ≠ 0 := (theta₃_ne_zero_iff t₂ hx).mp hθ
  have hev : (fun s ↦ ftilde₂ t₂ x s) =ᶠ[𝓝 z] fun s ↦
      ((4 * (t₂ : ℂ)) / ((x : ℂ) * (redTheta₃ t₂ x : ℂ) * (s : ℂ))) * slepianEigenfn 2 x s -
        slepianEigenfn 3 x s := by
    filter_upwards [isOpen_ne.mem_nhds hz] with s hs
    exact ftilde₂_eq t₂ hx hθ hs
  have hden : ContDiffAt ℝ ∞ (fun s : ℝ ↦ (x : ℂ) * (redTheta₃ t₂ x : ℂ) * (s : ℂ)) z :=
    contDiffAt_const_mul ((x : ℂ) * (redTheta₃ t₂ x : ℂ)) Complex.ofRealCLM.contDiff.contDiffAt
  have hden0 : (x : ℂ) * (redTheta₃ t₂ x : ℂ) * (z : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')
      (Complex.ofReal_ne_zero.mpr hP)) (Complex.ofReal_ne_zero.mpr hz)
  have hcd_coeff : ContDiffAt ℝ ∞
      (fun s : ℝ ↦ (4 * (t₂ : ℂ)) / ((x : ℂ) * (redTheta₃ t₂ x : ℂ) * (s : ℂ))) z :=
    contDiffAt_const_div (4 * (t₂ : ℂ)) hden hden0
  have hcd := (hcd_coeff.mul (contDiffAt_slepianEigenfn_right 2 hx.le hz)).sub
    (contDiffAt_slepianEigenfn_right 3 hx.le hz)
  exact hcd.congr_of_eventuallyEq hev

theorem contDiffAt_ftilde₃_right (t₂ t₃ : ℝ) {x z : ℝ} (hx : 0 < x)
    (hθ₃ : theta₃ t₂ x ≠ 0) (hθ₄ : theta₄ t₂ t₃ x ≠ 0) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun s ↦ ftilde₃ t₂ t₃ x s) z := by
  have hev : (fun s ↦ ftilde₃ t₂ t₃ x s) =ᶠ[𝓝 z] fun s ↦
      (-1 - (20 * (t₂ : ℂ) * (redTheta₃ t₂ x : ℂ)) /
          ((x : ℂ) ^ 2 * (theta₄ t₂ t₃ x : ℂ) * (s : ℂ) ^ 2)) * slepianEigenfn 2 x s +
        ((5 * (redTheta₃ t₂ x : ℂ) ^ 2) /
          ((x : ℂ) * (theta₄ t₂ t₃ x : ℂ) * (s : ℂ))) * slepianEigenfn 3 x s := by
    filter_upwards [isOpen_ne.mem_nhds hz] with s hs
    exact ftilde₃_eq t₂ t₃ hx hθ₃ hθ₄ hs
  have hden1 : ContDiffAt ℝ ∞ (fun s : ℝ ↦ (x : ℂ) ^ 2 * (theta₄ t₂ t₃ x : ℂ) * (s : ℂ) ^ 2) z :=
    contDiffAt_const_mul ((x : ℂ) ^ 2 * (theta₄ t₂ t₃ x : ℂ))
      (Complex.ofRealCLM.contDiff.contDiffAt.pow 2)
  have hden2 : ContDiffAt ℝ ∞ (fun s : ℝ ↦ (x : ℂ) * (theta₄ t₂ t₃ x : ℂ) * (s : ℂ)) z :=
    contDiffAt_const_mul ((x : ℂ) * (theta₄ t₂ t₃ x : ℂ)) Complex.ofRealCLM.contDiff.contDiffAt
  have h10 : (x : ℂ) ^ 2 * (theta₄ t₂ t₃ x : ℂ) * (z : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx.ne'))
      (Complex.ofReal_ne_zero.mpr hθ₄)) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hz))
  have h20 : (x : ℂ) * (theta₄ t₂ t₃ x : ℂ) * (z : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')
      (Complex.ofReal_ne_zero.mpr hθ₄)) (Complex.ofReal_ne_zero.mpr hz)
  have hcd_q1 : ContDiffAt ℝ ∞ (fun s : ℝ ↦ (20 * (t₂ : ℂ) * (redTheta₃ t₂ x : ℂ)) /
      ((x : ℂ) ^ 2 * (theta₄ t₂ t₃ x : ℂ) * (s : ℂ) ^ 2)) z :=
    contDiffAt_const_div (20 * (t₂ : ℂ) * (redTheta₃ t₂ x : ℂ)) hden1 h10
  have hcd_c1 : ContDiffAt ℝ ∞ (fun s : ℝ ↦ -1 - (20 * (t₂ : ℂ) * (redTheta₃ t₂ x : ℂ)) /
      ((x : ℂ) ^ 2 * (theta₄ t₂ t₃ x : ℂ) * (s : ℂ) ^ 2)) z :=
    contDiffAt_const_sub (-1 : ℂ) hcd_q1
  have hcd_c2 : ContDiffAt ℝ ∞ (fun s : ℝ ↦ (5 * (redTheta₃ t₂ x : ℂ) ^ 2) /
      ((x : ℂ) * (theta₄ t₂ t₃ x : ℂ) * (s : ℂ))) z :=
    contDiffAt_const_div (5 * (redTheta₃ t₂ x : ℂ) ^ 2) hden2 h20
  have hcd := (hcd_c1.mul (contDiffAt_slepianEigenfn_right 2 hx.le hz)).add
    (hcd_c2.mul (contDiffAt_slepianEigenfn_right 3 hx.le hz))
  exact hcd.congr_of_eventuallyEq hev

theorem contDiffAt_ftilde₄_right (t₃ t₄ : ℝ) {x z : ℝ} (hx : 0 < x)
    (hθ₄ : theta₄ 0 t₃ x ≠ 0) (hθ₅ : theta₅ t₃ t₄ x ≠ 0) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun s ↦ ftilde₄ t₃ t₄ x s) z := by
  have hP : redTheta₅ t₃ t₄ x ≠ 0 := (theta₅_ne_zero_iff t₃ t₄ hx).mp hθ₅
  have hev : (fun s ↦ ftilde₄ t₃ t₄ x s) =ᶠ[𝓝 z] fun s ↦
      (((28 / 3 : ℂ) * (theta₄ 0 t₃ x : ℂ) ^ 2) /
          ((x : ℂ) ^ 5 * (redTheta₅ t₃ t₄ x : ℂ) * (s : ℂ))) * slepianEigenfn 2 x s +
        (1 - ((105 / 4 : ℂ) * (x : ℂ) ^ 2 * (theta₄ 0 t₃ x : ℂ)) /
          ((redTheta₅ t₃ t₄ x : ℂ) * (s : ℂ) ^ 2)) * slepianEigenfn 3 x s := by
    filter_upwards [isOpen_ne.mem_nhds hz] with s hs
    exact ftilde₄_eq t₃ t₄ hx hθ₄ hθ₅ hs
  have hden1 : ContDiffAt ℝ ∞ (fun s : ℝ ↦ (x : ℂ) ^ 5 * (redTheta₅ t₃ t₄ x : ℂ) * (s : ℂ)) z :=
    contDiffAt_const_mul ((x : ℂ) ^ 5 * (redTheta₅ t₃ t₄ x : ℂ))
      Complex.ofRealCLM.contDiff.contDiffAt
  have hden2 : ContDiffAt ℝ ∞ (fun s : ℝ ↦ (redTheta₅ t₃ t₄ x : ℂ) * (s : ℂ) ^ 2) z :=
    contDiffAt_const_mul (redTheta₅ t₃ t₄ x : ℂ) (Complex.ofRealCLM.contDiff.contDiffAt.pow 2)
  have h10 : (x : ℂ) ^ 5 * (redTheta₅ t₃ t₄ x : ℂ) * (z : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 5 (Complex.ofReal_ne_zero.mpr hx.ne'))
      (Complex.ofReal_ne_zero.mpr hP)) (Complex.ofReal_ne_zero.mpr hz)
  have h20 : (redTheta₅ t₃ t₄ x : ℂ) * (z : ℂ) ^ 2 ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hP) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hz))
  have hcd_c1 : ContDiffAt ℝ ∞ (fun s : ℝ ↦ ((28 / 3 : ℂ) * (theta₄ 0 t₃ x : ℂ) ^ 2) /
      ((x : ℂ) ^ 5 * (redTheta₅ t₃ t₄ x : ℂ) * (s : ℂ))) z :=
    contDiffAt_const_div ((28 / 3 : ℂ) * (theta₄ 0 t₃ x : ℂ) ^ 2) hden1 h10
  have hcd_q2 : ContDiffAt ℝ ∞ (fun s : ℝ ↦
      ((105 / 4 : ℂ) * (x : ℂ) ^ 2 * (theta₄ 0 t₃ x : ℂ)) /
        ((redTheta₅ t₃ t₄ x : ℂ) * (s : ℂ) ^ 2)) z :=
    contDiffAt_const_div ((105 / 4 : ℂ) * (x : ℂ) ^ 2 * (theta₄ 0 t₃ x : ℂ)) hden2 h20
  have hcd_c2 : ContDiffAt ℝ ∞ (fun s : ℝ ↦
      1 - ((105 / 4 : ℂ) * (x : ℂ) ^ 2 * (theta₄ 0 t₃ x : ℂ)) /
        ((redTheta₅ t₃ t₄ x : ℂ) * (s : ℂ) ^ 2)) z :=
    contDiffAt_const_sub (1 : ℂ) hcd_q2
  have hcd := (hcd_c1.mul (contDiffAt_slepianEigenfn_right 2 hx.le hz)).add
    (hcd_c2.mul (contDiffAt_slepianEigenfn_right 3 hx.le hz))
  exact hcd.congr_of_eventuallyEq hev

/-! ### 2. Spatial Eigenvalue Equations `\eqref{eq1}` -/

/-- Spatial eigenvalue equation `\eqref{eq1}` for `V₀` and `f₀`. -/
theorem schrodingerOpℂ_V₀_eigenfn {x z : ℝ} (hx : 0 < x) (hz : z ≠ 0) :
    schrodingerOpℂ V₀ (fun t ↦ slepianEigenfn 0 t z) x = (z : ℂ) ^ 2 * slepianEigenfn 0 x z := by
  rw [schrodingerOpℂ_congr (V₀_eq_besselPotential x) EventuallyEq.rfl]
  simpa only [Nat.cast_zero] using schrodingerOpℂ_slepianEigenfn 0 hx hz

/-- Spatial eigenvalue equation `\eqref{eq1}` for `V₁` and `f₁`. -/
theorem schrodingerOpℂ_V₁_eigenfn {x z : ℝ} (hx : 0 < x) (hz : z ≠ 0) :
    schrodingerOpℂ V₁ (fun t ↦ slepianEigenfn 1 t z) x = (z : ℂ) ^ 2 * slepianEigenfn 1 x z := by
  rw [schrodingerOpℂ_congr (V₁_eq_besselPotential hx) EventuallyEq.rfl]
  simpa only [Nat.cast_one] using schrodingerOpℂ_slepianEigenfn 1 hx hz

/-- Spatial eigenvalue equation `\eqref{eq1}` for `V₂(t₁)` and `\widetilde{f}_1`. -/
theorem schrodingerOpℂ_V₂_ftilde₁ (t₁ : ℝ) {x z : ℝ} (hx : 0 < x)
    (hθ : theta₂ t₁ x ≠ 0) (hz : z ≠ 0) :
    schrodingerOpℂ (V₂ t₁) (fun t ↦ ftilde₁ t₁ t z) x = (z : ℂ) ^ 2 * ftilde₁ t₁ x z := by
  have hφ : ContDiffAt ℝ 2 (fun t ↦ theta₂ t₁ t / theta₁ t) x :=
    ((contDiff_theta₂ t₁).contDiffAt.div (contDiffAt_theta₁ hx)
      (by simp [(Real.sqrt_pos.mpr hx).ne'])).of_le (by norm_num)
  have hψ : ContDiffAt ℝ 2 (fun t ↦ slepianEigenfn 1 t z) x :=
    (contDiffAt_slepianEigenfn_left 1 hx hz).of_le (by norm_num)
  have h0 : theta₂ t₁ x / theta₁ x ≠ 0 :=
    div_ne_zero hθ (by simp [(Real.sqrt_pos.mpr hx).ne'])
  have heig₀ : ODE.schrodingerOp V₁ (fun t ↦ theta₂ t₁ t / theta₁ t) =ᶠ[𝓝 x] 0 := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact schrodingerOp_V₁_zeroMode t₁ ht
  have heig : schrodingerOpℂ V₁ (fun t ↦ slepianEigenfn 1 t z) =ᶠ[𝓝 x]
      fun t ↦ (z : ℂ) ^ 2 * slepianEigenfn 1 t z := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact schrodingerOpℂ_V₁_eigenfn ht hz
  have hd := schrodingerOpℂ_darbouxEigenfn hφ hψ h0 heig₀ heig
  rw [schrodingerOpℂ_congr (darbouxPotential_V₁ t₁ hx hθ)
    (EventuallyEq.of_eq (ftilde₁_def t₁ z).symm), ← ftilde₁_apply] at hd
  exact hd

/-- Spatial eigenvalue equation `\eqref{eq1}` for `V₃(t₂)` and `\widetilde{f}_2`. -/
theorem schrodingerOpℂ_V₃_ftilde₂ (t₂ : ℝ) {x z : ℝ} (hx : 0 < x)
    (hθ : theta₃ t₂ x ≠ 0) (hz : z ≠ 0) :
    schrodingerOpℂ (V₃ t₂) (fun t ↦ ftilde₂ t₂ t z) x = (z : ℂ) ^ 2 * ftilde₂ t₂ x z := by
  have hθ₂ : theta₂ 0 x ≠ 0 := by simp only [theta₂_apply]; positivity [hx.ne']
  have hφ : ContDiffAt ℝ 2 (fun t ↦ theta₃ t₂ t / theta₂ 0 t) x :=
    ((contDiffAt_theta₃ t₂ hx).div (contDiff_theta₂ 0).contDiffAt hθ₂).of_le (by norm_num)
  have hψ : ContDiffAt ℝ 2 (fun t ↦ slepianEigenfn 2 t z) x :=
    (contDiffAt_slepianEigenfn_left 2 hx hz).of_le (by norm_num)
  have heig₀ : ODE.schrodingerOp (V₂ 0) (fun t ↦ theta₃ t₂ t / theta₂ 0 t) =ᶠ[𝓝 x] 0 := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact schrodingerOp_V₂_zeroMode t₂ ht
  have heig : schrodingerOpℂ (V₂ 0) (fun t ↦ slepianEigenfn 2 t z) =ᶠ[𝓝 x]
      fun t ↦ (z : ℂ) ^ 2 * slepianEigenfn 2 t z := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [schrodingerOpℂ_congr (V₂_zero ht) EventuallyEq.rfl]
    exact schrodingerOpℂ_slepianEigenfn 2 ht hz
  have hd := schrodingerOpℂ_darbouxEigenfn hφ hψ (div_ne_zero hθ hθ₂) heig₀ heig
  rw [schrodingerOpℂ_congr (darbouxPotential_V₂ t₂ hx hθ)
    (EventuallyEq.of_eq (ftilde₂_def t₂ z).symm), ← ftilde₂_apply] at hd
  exact hd

/-- Spatial eigenvalue equation `\eqref{eq1}` for `V₄(t₂, t₃)` and `\widetilde{f}_3`. -/
theorem schrodingerOpℂ_V₄_ftilde₃ (t₂ t₃ : ℝ) {x z : ℝ} (hx : 0 < x)
    (hθ₃ : theta₃ t₂ x ≠ 0) (hθ₄ : theta₄ t₂ t₃ x ≠ 0) (hz : z ≠ 0) :
    schrodingerOpℂ (V₄ t₂ t₃) (fun t ↦ ftilde₃ t₂ t₃ t z) x =
      (z : ℂ) ^ 2 * ftilde₃ t₂ t₃ x z := by
  have hφ : ContDiffAt ℝ 2 (fun t ↦ theta₄ t₂ t₃ t / theta₃ t₂ t) x :=
    ((contDiff_theta₄ t₂ t₃).contDiffAt.div (contDiffAt_theta₃ t₂ hx) hθ₃).of_le (by norm_num)
  have hψ : ContDiffAt ℝ 2 (fun t ↦ ftilde₂ t₂ t z) x :=
    (contDiffAt_ftilde₂_left t₂ hx hθ₃ hz).of_le (by norm_num)
  have hθ₃_ev : ∀ᶠ t in 𝓝 x, 0 < t ∧ theta₃ t₂ t ≠ 0 :=
    (eventually_gt_nhds hx).and ((contDiffAt_theta₃ t₂ hx).continuousAt.eventually_ne hθ₃)
  have heig₀ : ODE.schrodingerOp (V₃ t₂) (fun t ↦ theta₄ t₂ t₃ t / theta₃ t₂ t) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hθ₃_ev] with t ⟨ht, h3t⟩
    exact schrodingerOp_V₃_zeroMode t₂ t₃ ht h3t
  have heig : schrodingerOpℂ (V₃ t₂) (fun t ↦ ftilde₂ t₂ t z) =ᶠ[𝓝 x]
      fun t ↦ (z : ℂ) ^ 2 * ftilde₂ t₂ t z := by
    filter_upwards [hθ₃_ev] with t ⟨ht, h3t⟩
    exact schrodingerOpℂ_V₃_ftilde₂ t₂ ht h3t hz
  have hd := schrodingerOpℂ_darbouxEigenfn hφ hψ (div_ne_zero hθ₄ hθ₃) heig₀ heig
  rw [schrodingerOpℂ_congr (darbouxPotential_V₃ t₂ t₃ hx hθ₃ hθ₄)
    (EventuallyEq.of_eq (ftilde₃_def t₂ t₃ z).symm), ← ftilde₃_apply] at hd
  exact hd

/-- Spatial eigenvalue equation `\eqref{eq1}` for `V₅(t₃, t₄)` and `\widetilde{f}_4`. -/
theorem schrodingerOpℂ_V₅_ftilde₄ (t₃ t₄ : ℝ) {x z : ℝ} (hx : 0 < x)
    (hθ₄ : theta₄ 0 t₃ x ≠ 0) (hθ₅ : theta₅ t₃ t₄ x ≠ 0) (hz : z ≠ 0) :
    schrodingerOpℂ (V₅ t₃ t₄) (fun t ↦ ftilde₄ t₃ t₄ t z) x =
      (z : ℂ) ^ 2 * ftilde₄ t₃ t₄ x z := by
  have hφ : ContDiffAt ℝ 2 (fun t ↦ theta₅ t₃ t₄ t / theta₄ 0 t₃ t) x :=
    ((contDiffAt_theta₅ t₃ t₄ hx).div (contDiff_theta₄ 0 t₃).contDiffAt hθ₄).of_le (by norm_num)
  have hθ₃ : theta₃ 0 x ≠ 0 := by
    rw [theta₃_ne_zero_iff 0 hx, redTheta₃_apply]; positivity [hx.ne']
  have hψ : ContDiffAt ℝ 2 (fun t ↦ ftilde₃ 0 t₃ t z) x :=
    (contDiffAt_ftilde₃_left 0 t₃ hx hθ₃ hθ₄ hz).of_le (by norm_num)
  have hθ₄_ev : ∀ᶠ t in 𝓝 x, 0 < t ∧ theta₄ 0 t₃ t ≠ 0 :=
    (eventually_gt_nhds hx).and
      ((contDiff_theta₄ 0 t₃).contDiffAt.continuousAt.eventually_ne hθ₄)
  have heig₀ : ODE.schrodingerOp (V₄ 0 t₃) (fun t ↦ theta₅ t₃ t₄ t / theta₄ 0 t₃ t) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hθ₄_ev] with t ⟨ht, h4t⟩
    exact schrodingerOp_V₄_zeroMode t₃ t₄ ht h4t
  have heig : schrodingerOpℂ (V₄ 0 t₃) (fun t ↦ ftilde₃ 0 t₃ t z) =ᶠ[𝓝 x]
      fun t ↦ (z : ℂ) ^ 2 * ftilde₃ 0 t₃ t z := by
    filter_upwards [hθ₄_ev] with t ⟨ht, h4t⟩
    have h3t : theta₃ 0 t ≠ 0 := by
      rw [theta₃_ne_zero_iff 0 ht, redTheta₃_apply]; positivity [ht.ne']
    exact schrodingerOpℂ_V₄_ftilde₃ 0 t₃ ht h3t h4t hz
  have hd := schrodingerOpℂ_darbouxEigenfn hφ hψ (div_ne_zero hθ₅ hθ₄) heig₀ heig
  rw [schrodingerOpℂ_congr (darbouxPotential_V₄ t₃ t₄ hx hθ₄ hθ₅)
    (EventuallyEq.of_eq (ftilde₄_def t₃ t₄ z).symm), ← ftilde₄_apply] at hd
  exact hd

/-! ### 3. Spectral Bessel Differential Operators and Unconditional Bispectrality `\eqref{eq2}` -/

/-- Spectral Bessel differential operator `L_ν = -∂_z² + (ν² - 1/4)/z²`. -/
noncomputable def besselDiffOpZ (ν : ℕ) (u : ℝ → ℂ) (z : ℝ) : ℂ :=
  -deriv (deriv u) z + ((((ν : ℂ) ^ 2 - 1 / 4) / (z : ℂ) ^ 2)) * u z

theorem besselDiffOpZ_def (ν : ℕ) (u : ℝ → ℂ) :
    besselDiffOpZ ν u = fun z ↦
      -deriv (deriv u) z + ((((ν : ℂ) ^ 2 - 1 / 4) / (z : ℂ) ^ 2)) * u z := by
  ext z; simp [besselDiffOpZ]

@[simp] theorem besselDiffOpZ_apply (ν : ℕ) (u : ℝ → ℂ) (z : ℝ) :
    besselDiffOpZ ν u z =
      -deriv (deriv u) z + ((((ν : ℂ) ^ 2 - 1 / 4) / (z : ℂ) ^ 2)) * u z := by
  simp [besselDiffOpZ]

theorem besselDiffOpZ_congr (ν : ℕ) {u₁ u₂ : ℝ → ℂ} {z : ℝ} (h : u₁ =ᶠ[𝓝 z] u₂) :
    besselDiffOpZ ν u₁ z = besselDiffOpZ ν u₂ z := by
  simp [besselDiffOpZ_apply, h.eq_of_nhds, h.deriv.deriv_eq]

theorem besselDiffOpZ_smul (ν : ℕ) (c : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    besselDiffOpZ ν (fun t ↦ c * u t) z = c * besselDiffOpZ ν u z := by
  have hd : deriv (fun t ↦ c * u t) = fun t ↦ c * deriv u t :=
    funext fun _ ↦ deriv_const_mul_field c
  simp only [besselDiffOpZ_apply, hd, deriv_const_mul_field]; ring

theorem besselDiffOpZ_add (ν : ℕ) {u₁ u₂ : ℝ → ℂ} {z : ℝ}
    (h1 : ContDiffAt ℝ 2 u₁ z) (h2 : ContDiffAt ℝ 2 u₂ z) :
    besselDiffOpZ ν (fun t ↦ u₁ t + u₂ t) z = besselDiffOpZ ν u₁ z + besselDiffOpZ ν u₂ z := by
  have hev : deriv (fun t ↦ u₁ t + u₂ t) =ᶠ[𝓝 z] fun t ↦ deriv u₁ t + deriv u₂ t := by
    filter_upwards [h1.eventually (by simp), h2.eventually (by simp)] with t ht1 ht2
    exact deriv_fun_add (ht1.differentiableAt (by simp)) (ht2.differentiableAt (by simp))
  have hd1 : DifferentiableAt ℝ (deriv u₁) z :=
    (h1.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (deriv u₂) z :=
    (h2.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  simp only [besselDiffOpZ_apply, hev.deriv_eq, deriv_fun_add hd1 hd2]
  ring

theorem besselDiffOpZ_sub (ν : ℕ) {u₁ u₂ : ℝ → ℂ} {z : ℝ}
    (h1 : ContDiffAt ℝ 2 u₁ z) (h2 : ContDiffAt ℝ 2 u₂ z) :
    besselDiffOpZ ν (fun t ↦ u₁ t - u₂ t) z = besselDiffOpZ ν u₁ z - besselDiffOpZ ν u₂ z := by
  have hev : deriv (fun t ↦ u₁ t - u₂ t) =ᶠ[𝓝 z] fun t ↦ deriv u₁ t - deriv u₂ t := by
    filter_upwards [h1.eventually (by simp), h2.eventually (by simp)] with t ht1 ht2
    exact deriv_fun_sub (ht1.differentiableAt (by simp)) (ht2.differentiableAt (by simp))
  have hd1 : DifferentiableAt ℝ (deriv u₁) z :=
    (h1.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (deriv u₂) z :=
    (h2.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  simp only [besselDiffOpZ_apply, hev.deriv_eq, deriv_fun_sub hd1 hd2]
  ring

private theorem besselDiffOpZ_iter_congr (ν : ℕ) :
    ∀ (k : ℕ) {u₁ u₂ : ℝ → ℂ} {z : ℝ}, u₁ =ᶠ[𝓝 z] u₂ →
      (besselDiffOpZ ν)^[k] u₁ z = (besselDiffOpZ ν)^[k] u₂ z
  | 0, _, _, _, h => h.eq_of_nhds
  | k + 1, u₁, u₂, z, h => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine besselDiffOpZ_congr ν ?_
    filter_upwards [h.eventually_nhds] with s hs
    exact besselDiffOpZ_iter_congr ν k hs

private theorem besselDiffOpZ_iter_smul (ν : ℕ) :
    ∀ (k : ℕ) (c : ℂ) (u : ℝ → ℂ) (z : ℝ),
      (besselDiffOpZ ν)^[k] (fun t ↦ c * u t) z = c * (besselDiffOpZ ν)^[k] u z
  | 0, _, _, _ => rfl
  | k + 1, c, u, z => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have heq : (besselDiffOpZ ν)^[k] (fun t ↦ c * u t) =
        fun t ↦ c * (besselDiffOpZ ν)^[k] u t :=
      funext fun t ↦ besselDiffOpZ_iter_smul ν k c u t
    rw [heq, besselDiffOpZ_smul]

theorem besselDiffOpZ_slepianEigenfn (n : ℕ) {x z : ℝ} (hx : 0 ≤ x) (hz : z ≠ 0) :
    besselDiffOpZ n (fun t ↦ slepianEigenfn n x t) z = (x : ℂ) ^ 2 * slepianEigenfn n x z := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [besselDiffOpZ_apply]
  · have hev : deriv (fun t ↦ slepianEigenfn n x t) =ᶠ[𝓝 z] fun t ↦
        ((2 * (n : ℂ) + 1) / (2 * (t : ℂ))) * slepianEigenfn n x t -
          (x : ℂ) * slepianEigenfn (n + 1) x t := by
      filter_upwards [isOpen_ne.mem_nhds hz] with t ht
      exact (hasDerivAt_slepianEigenfn_z n hx_pos.le ht).deriv
    have hd_t : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 z :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_id' z)
    have hd_c : HasDerivAt (fun t : ℝ ↦ (2 * (n : ℂ) + 1) / (2 * (t : ℂ)))
        (-(2 * (n : ℂ) + 1) * 2 / (2 * (z : ℂ)) ^ 2) z := by
      refine ((hasDerivAt_const z (2 * (n : ℂ) + 1)).fun_div (hd_t.const_mul (2 : ℂ))
        (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hz))).congr_deriv ?_
      ring
    have hd_rhs := (hd_c.fun_mul (hasDerivAt_slepianEigenfn_z n hx_pos.le hz)).fun_sub
      ((hasDerivAt_slepianEigenfn_z_sub (by omega : 1 ≤ n + 1) hx_pos.le hz).const_mul (x : ℂ))
    rw [besselDiffOpZ_apply, hev.deriv_eq, hd_rhs.deriv]
    have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp [hzC]
    ring

/-- Bispectral spectral differential operator `B₀ = L₀` (`\eqref{eq2}`). -/
noncomputable def bispectralOp₀ (u : ℝ → ℂ) (z : ℝ) : ℂ := besselDiffOpZ 0 u z
/-- Bispectral eigenvalue polynomial `Θ₀(x) = x²` (`\eqref{eq2}`). -/
noncomputable def bispectralPoly₀ (x : ℝ) : ℂ := (x : ℂ) ^ 2

/-- Bispectral spectral differential operator `B₁ = L₁` (`\eqref{eq2}`). -/
noncomputable def bispectralOp₁ (u : ℝ → ℂ) (z : ℝ) : ℂ := besselDiffOpZ 1 u z
/-- Bispectral eigenvalue polynomial `Θ₁(x) = x²` (`\eqref{eq2}`). -/
noncomputable def bispectralPoly₁ (x : ℝ) : ℂ := (x : ℂ) ^ 2

/-- Bispectral spectral differential operator `B₂ = L₂² + 2 t₁ L₀` (`\eqref{eq2}`). -/
noncomputable def bispectralOp₂ (t₁ : ℂ) (u : ℝ → ℂ) (z : ℝ) : ℂ :=
  (besselDiffOpZ 2)^[2] u z + 2 * t₁ * besselDiffOpZ 0 u z
/-- Bispectral eigenvalue polynomial `Θ₂(x) = x⁴ + 2 t₁ x²` (`\eqref{eq2}`). -/
noncomputable def bispectralPoly₂ (t₁ : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ 4 + 2 * t₁ * (x : ℂ) ^ 2

/-- Bispectral spectral differential operator `B₃ = L₃³ + 4 t₂ L₁` (`\eqref{eq2}`). -/
noncomputable def bispectralOp₃ (t₂ : ℂ) (u : ℝ → ℂ) (z : ℝ) : ℂ :=
  (besselDiffOpZ 3)^[3] u z + 4 * t₂ * besselDiffOpZ 1 u z
/-- Bispectral eigenvalue polynomial `Θ₃(x) = x⁶ + 4 t₂ x²` (`\eqref{eq2}`). -/
noncomputable def bispectralPoly₃ (t₂ : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ 6 + 4 * t₂ * (x : ℂ) ^ 2

/-- Bispectral spectral differential operator `B₄` of order `10` (`\eqref{eq2}`). -/
noncomputable def bispectralOp₄ (t₂ t₃ : ℂ) (u : ℝ → ℂ) (z : ℝ) : ℂ :=
  (besselDiffOpZ 4)^[5] u z +
    t₂ ^ 2 * ((-320 / 9 : ℂ) * besselDiffOpZ 2 u z + (80 / 9 : ℂ) * besselDiffOpZ 4 u z) +
    t₃ * ((16 / 3 : ℂ) * (besselDiffOpZ 2)^[2] u z) +
    t₂ * ((-40 / 3 : ℂ) * (besselDiffOpZ 0)^[3] u z + (80 / 3 : ℂ) * (besselDiffOpZ 2)^[3] u z)
/-- Bispectral eigenvalue polynomial `Θ₄(x)` (`\eqref{eq2}`). -/
noncomputable def bispectralPoly₄ (t₂ t₃ : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ 10 + (40 / 3 : ℂ) * t₂ * (x : ℂ) ^ 6 + (16 / 3 : ℂ) * t₃ * (x : ℂ) ^ 4 -
    (80 / 3 : ℂ) * t₂ ^ 2 * (x : ℂ) ^ 2

/-- Bispectral spectral differential operator `B₅` of order `14` (`\eqref{eq2}`). -/
noncomputable def bispectralOp₅ (t₃ t₄ : ℂ) (u : ℝ → ℂ) (z : ℝ) : ℂ :=
  (besselDiffOpZ 5)^[7] u z +
    t₃ ^ 2 * ((-7168 / 225 : ℂ) * (3 * besselDiffOpZ 3 u z - besselDiffOpZ 5 u z)) +
    t₄ * ((512 / 75 : ℂ) * (besselDiffOpZ 3)^[3] u z) +
    t₃ * ((224 / 5 : ℂ) * (besselDiffOpZ 3)^[4] u z -
      (224 / 15 : ℂ) * (besselDiffOpZ 1)^[4] u z)
/-- Bispectral eigenvalue polynomial `Θ₅(x)` (`\eqref{eq2}`). -/
noncomputable def bispectralPoly₅ (t₃ t₄ : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ 14 + (448 / 15 : ℂ) * t₃ * (x : ℂ) ^ 8 + (512 / 75 : ℂ) * t₄ * (x : ℂ) ^ 6 -
    (14336 / 225 : ℂ) * t₃ ^ 2 * (x : ℂ) ^ 2

private def besselOpZ4 (ν : ℕ) : LOp :=
  [LPoly.ofSPoly (-2) (SPoly.const (4 * (ν : ℤ) ^ 2 - 1)), LPoly.zero, LPoly.term 0 (-1)]

private def bStep (n ν : ℕ) (v : BesselMod) : BesselMod :=
  BesselMod.applyOp n (besselOpZ4 ν) v

private def mergeAddAux (k₁ : LKey) (c₁ : ℤ) (t₁ : LPoly) (rec_t₁ : LPoly → LPoly) :
    LPoly → LPoly
  | [] => (k₁, c₁) :: t₁
  | (k₂, c₂) :: t₂ =>
    match LKey.cmp k₁ k₂ with
    | .lt => (k₁, c₁) :: rec_t₁ ((k₂, c₂) :: t₂)
    | .gt => (k₂, c₂) :: mergeAddAux k₁ c₁ t₁ rec_t₁ t₂
    | .eq =>
      let c := c₁ + c₂
      if c = 0 then rec_t₁ t₂ else (k₁, c) :: rec_t₁ t₂

private def mergeAddFast : LPoly → LPoly → LPoly
  | [], b => b
  | (k₁, c₁) :: t₁, b => mergeAddAux k₁ c₁ t₁ (mergeAddFast t₁) b

private theorem mergeAddAux_eq (k₁ : LKey) (c₁ : ℤ) (t₁ : LPoly) {rec_t₁ : LPoly → LPoly}
    (hrec : ∀ l, rec_t₁ l = LPoly.add t₁ l) :
    ∀ b : LPoly, mergeAddAux k₁ c₁ t₁ rec_t₁ b = LPoly.add ((k₁, c₁) :: t₁) b
  | [] => by simp [mergeAddAux, LPoly.add, mergeAddGen]
  | (k₂, c₂) :: t₂ => by
    simp only [mergeAddAux, LPoly.add]
    rw [mergeAddGen]
    cases hc : LKey.cmp k₁ k₂
    · simp only [hrec]; rfl
    · dsimp only
      split_ifs <;> simp [hrec, LPoly.add]
    · simp [mergeAddAux_eq k₁ c₁ t₁ hrec t₂, LPoly.add]

private theorem mergeAddFast_eq : ∀ a b : LPoly, mergeAddFast a b = LPoly.add a b
  | [], b => by simp [mergeAddFast, LPoly.add, mergeAddGen]
  | (k₁, c₁) :: t₁, b => mergeAddAux_eq k₁ c₁ t₁ (mergeAddFast_eq t₁) b

private def lpolyMulFast (a b : LPoly) : LPoly :=
  a.foldl (fun acc (k, c) ↦ mergeAddFast acc (LPoly.mulTerm k c b)) []

private theorem lpolyMulFast_foldl (b : LPoly) :
    ∀ a acc : LPoly,
      a.foldl (fun acc (k, c) ↦ mergeAddFast acc (LPoly.mulTerm k c b)) acc =
        a.foldl (fun acc (k, c) ↦ LPoly.add acc (LPoly.mulTerm k c b)) acc
  | [], _ => rfl
  | (k, c) :: t, acc => by
    change t.foldl (fun acc (k, c) ↦ mergeAddFast acc (LPoly.mulTerm k c b))
        (mergeAddFast acc (LPoly.mulTerm k c b)) =
      t.foldl (fun acc (k, c) ↦ LPoly.add acc (LPoly.mulTerm k c b))
        (LPoly.add acc (LPoly.mulTerm k c b))
    rw [mergeAddFast_eq]
    exact lpolyMulFast_foldl b t _

private theorem lpolyMulFast_eq (a b : LPoly) : lpolyMulFast a b = LPoly.mul a b :=
  lpolyMulFast_foldl b a []

private def besselAddFast (v w : BesselMod) : BesselMod :=
  (mergeAddFast v.1 w.1, mergeAddFast v.2 w.2)

private theorem besselAddFast_eq (v w : BesselMod) :
    besselAddFast v w = BesselMod.add v w :=
  Prod.ext (mergeAddFast_eq v.1 w.1) (mergeAddFast_eq v.2 w.2)

private def besselSmulLPFast (c : LPoly) (v : BesselMod) : BesselMod :=
  (lpolyMulFast c v.1, lpolyMulFast c v.2)

private theorem besselSmulLPFast_eq (c : LPoly) (v : BesselMod) :
    besselSmulLPFast c v = BesselMod.smulLP c v :=
  Prod.ext (lpolyMulFast_eq c v.1) (lpolyMulFast_eq c v.2)

private def besselStepFast (n : ℕ) (v : BesselMod) : BesselMod :=
  let c : ℤ := 2 * (n : ℤ) + 1
  let zInvC := LPoly.term (-1) c
  let zInvNegC := LPoly.term (-1) (-c)
  let twoT : LPoly := LPoly.ofSPoly 0 (SPoly.mono ⟨0, 1, 0, 0⟩ 2)
  let negTwoT : LPoly := LPoly.ofSPoly 0 (SPoly.mono ⟨0, 1, 0, 0⟩ (-2))
  (mergeAddFast (mergeAddFast (LPoly.deriv₂ v.1) (lpolyMulFast zInvC v.1))
     (lpolyMulFast twoT v.2),
   mergeAddFast (mergeAddFast (LPoly.deriv₂ v.2) (lpolyMulFast zInvNegC v.2))
     (lpolyMulFast negTwoT v.1))

private theorem besselStepFast_eq (n : ℕ) (v : BesselMod) :
    besselStepFast n v = BesselMod.step n v := by
  refine Prod.ext ?_ ?_ <;>
  · dsimp only [besselStepFast]
    rw [mergeAddFast_eq, mergeAddFast_eq, lpolyMulFast_eq, lpolyMulFast_eq]
    rfl

private def besselApplyOpFast (n : ℕ) : LOp → BesselMod → BesselMod
  | [], _ => BesselMod.zero
  | a :: t, v => besselAddFast (besselSmulLPFast a v) (besselApplyOpFast n t (besselStepFast n v))

private theorem besselApplyOpFast_eq (n : ℕ) :
    ∀ (op : LOp) (v : BesselMod), besselApplyOpFast n op v = BesselMod.applyOp n op v
  | [], _ => rfl
  | a :: t, v => by
    change besselAddFast (besselSmulLPFast a v) (besselApplyOpFast n t (besselStepFast n v)) =
      BesselMod.add (BesselMod.smulLP a v) (BesselMod.applyOp n t (BesselMod.step n v))
    rw [besselAddFast_eq, besselSmulLPFast_eq, besselStepFast_eq, besselApplyOpFast_eq n t]

private def bStepFast (n ν : ℕ) (v : BesselMod) : BesselMod :=
  besselApplyOpFast n (besselOpZ4 ν) v

private theorem bStepFast_eq (n ν : ℕ) (v : BesselMod) : bStepFast n ν v = bStep n ν v :=
  besselApplyOpFast_eq n (besselOpZ4 ν) v

private def bStepFastPow (n ν : ℕ) : ℕ → BesselMod → BesselMod
  | 0, v => v
  | k + 1, v => bStepFast n ν (bStepFastPow n ν k v)

private theorem bStepFastPow_eq (n ν : ℕ) :
    ∀ (k : ℕ) (v : BesselMod), bStepFastPow n ν k v = (bStep n ν)^[k] v
  | 0, _ => rfl
  | k + 1, v => by
    rw [bStepFastPow, bStepFast_eq, bStepFastPow_eq n ν k v, Function.iterate_succ_apply']

private theorem eval_besselOpZ4_eq (G T p₁ p₂ : ℂ) (ν : ℕ) (u : ℝ → ℂ) {z : ℝ} (hz : z ≠ 0) :
    LOp.eval G T p₁ p₂ (besselOpZ4 ν) u z = 4 * besselDiffOpZ ν u z := by
  have hzC : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  have hd : deriv (fun s ↦ 2 * deriv u s) z = 2 * deriv (deriv u) z := by
    rw [deriv_const_mul_field]
  simp only [besselOpZ4, LOp.eval_cons, LOp.eval_nil, add_zero, LPoly.eval_zero, zero_mul,
    zero_add, LPoly.eval_ofSPoly, SPoly.eval_const, LPoly.eval_term, hd, besselDiffOpZ_apply]
  push_cast
  field_simp [hzC]
  ring

private theorem eval_bStep_iter (T p₁ p₂ : ℂ) (n ν : ℕ) {x : ℝ} (hx : 0 ≤ x)
    (hT : T = (x : ℂ)) (v : BesselMod) :
    ∀ (k : ℕ) {z : ℝ}, z ≠ 0 →
      BesselMod.eval 1 T p₁ p₂ (slepianEigenfn n x) (slepianEigenfn (n + 1) x)
          ((bStep n ν)^[k] v) z =
        (4 : ℂ) ^ k * (besselDiffOpZ ν)^[k]
          (BesselMod.eval 1 T p₁ p₂ (slepianEigenfn n x) (slepianEigenfn (n + 1) x) v) z
  | 0, z, _ => by simp
  | k + 1, z, hz => by
    subst hT
    have hf₀ : ∀ t : ℝ, t ≠ 0 → HasDerivAt (slepianEigenfn n x)
        (((2 * (n : ℂ) + 1) / (2 * (t : ℂ))) * slepianEigenfn n x t -
          (x : ℂ) * slepianEigenfn (n + 1) x t) t :=
      fun t ht ↦ hasDerivAt_slepianEigenfn_z n hx ht
    have hf₁ : ∀ t : ℝ, t ≠ 0 → HasDerivAt (slepianEigenfn (n + 1) x)
        (-((2 * (n : ℂ) + 1) / (2 * (t : ℂ))) * slepianEigenfn (n + 1) x t +
          (x : ℂ) * slepianEigenfn n x t) t := fun t ht ↦ by
      have h := hasDerivAt_slepianEigenfn_z_sub (by omega : 1 ≤ n + 1) hx ht
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h
      refine h.congr_deriv ?_
      ring
    rw [Function.iterate_succ_apply', bStep,
      BesselMod.eval_applyOp 1 (x : ℂ) p₁ p₂ n hf₀ hf₁ (besselOpZ4 ν) _ hz,
      eval_besselOpZ4_eq 1 (x : ℂ) p₁ p₂ ν _ hz]
    have hev : BesselMod.eval 1 (x : ℂ) p₁ p₂ (slepianEigenfn n x) (slepianEigenfn (n + 1) x)
        ((bStep n ν)^[k] v) =ᶠ[𝓝 z] fun t ↦ (4 : ℂ) ^ k * (besselDiffOpZ ν)^[k]
        (BesselMod.eval 1 (x : ℂ) p₁ p₂ (slepianEigenfn n x) (slepianEigenfn (n + 1) x) v) t := by
      filter_upwards [isOpen_ne.mem_nhds hz] with t ht
      exact eval_bStep_iter (x : ℂ) p₁ p₂ n ν hx rfl v k ht
    rw [besselDiffOpZ_congr ν hev, besselDiffOpZ_smul, Function.iterate_succ_apply']
    ring

private theorem eval_besselMod_eq (T p₁ p₂ : ℂ) (f₀ f₁ : ℝ → ℂ) (v w : BesselMod)
    (hvw : v = w) (z : ℝ) :
    BesselMod.eval 1 T p₁ p₂ f₀ f₁ v z = BesselMod.eval 1 T p₁ p₂ f₀ f₁ w z := by
  subst hvw; rfl

private def bmV2 : BesselMod :=
  ([(⟨-1, ⟨0, 0, 1, 0⟩⟩, 2)], [(⟨0, ⟨0, 1, 1, 0⟩⟩, -1), (⟨0, ⟨0, 3, 0, 0⟩⟩, -1)])

private def bmTh2 : LPoly :=
  [(⟨0, ⟨0, 2, 1, 0⟩⟩, 32), (⟨0, ⟨0, 4, 0, 0⟩⟩, 16)]

private theorem bm_eq2_2 :
    BesselMod.add ((bStep 1 2)^[2] bmV2)
        (BesselMod.smulLP [(⟨0, ⟨0, 0, 1, 0⟩⟩, 8)] ((bStep 1 0)^[1] bmV2)) =
      BesselMod.smulLP bmTh2 bmV2 := by
  have h : besselAddFast (bStepFastPow 1 2 2 bmV2)
      (besselSmulLPFast [(⟨0, ⟨0, 0, 1, 0⟩⟩, 8)] (bStepFastPow 1 0 1 bmV2)) =
      besselSmulLPFast bmTh2 bmV2 := rfl
  simpa only [besselAddFast_eq, besselSmulLPFast_eq, bStepFastPow_eq] using h

private def bmV3 : BesselMod :=
  ([(⟨-1, ⟨0, 0, 1, 0⟩⟩, 16)], [(⟨0, ⟨0, 1, 1, 0⟩⟩, -4), (⟨0, ⟨0, 5, 0, 0⟩⟩, -3)])

private def bmTh3 : LPoly :=
  [(⟨0, ⟨0, 2, 1, 0⟩⟩, 256), (⟨0, ⟨0, 6, 0, 0⟩⟩, 64)]

private theorem bm_eq2_3 :
    BesselMod.add ((bStep 2 3)^[3] bmV3)
        (BesselMod.smulLP [(⟨0, ⟨0, 0, 1, 0⟩⟩, 64)] ((bStep 2 1)^[1] bmV3)) =
      BesselMod.smulLP bmTh3 bmV3 := by
  have h : besselAddFast (bStepFastPow 2 3 3 bmV3)
      (besselSmulLPFast [(⟨0, ⟨0, 0, 1, 0⟩⟩, 64)] (bStepFastPow 2 1 1 bmV3)) =
      besselSmulLPFast bmTh3 bmV3 := rfl
  simpa only [besselAddFast_eq, besselSmulLPFast_eq, bStepFastPow_eq] using h

private def bmV4 : BesselMod :=
  ([(⟨-2, ⟨0, 0, 2, 0⟩⟩, -640), (⟨-2, ⟨0, 4, 1, 0⟩⟩, -480),
    (⟨0, ⟨0, 2, 2, 0⟩⟩, 80), (⟨0, ⟨0, 4, 0, 1⟩⟩, -32),
    (⟨0, ⟨0, 6, 1, 0⟩⟩, -120), (⟨0, ⟨0, 10, 0, 0⟩⟩, -15)],
   [(⟨-1, ⟨0, 1, 2, 0⟩⟩, 160), (⟨-1, ⟨0, 5, 1, 0⟩⟩, 240), (⟨-1, ⟨0, 9, 0, 0⟩⟩, 90)])

private def bmTh4 : LPoly :=
  [(⟨0, ⟨0, 2, 2, 0⟩⟩, -245760), (⟨0, ⟨0, 4, 0, 1⟩⟩, 49152),
   (⟨0, ⟨0, 6, 1, 0⟩⟩, 122880), (⟨0, ⟨0, 10, 0, 0⟩⟩, 9216)]

private def bmScale (c : ℤ) (v : BesselMod) : BesselMod :=
  (LPoly.scale c v.1, LPoly.scale c v.2)

private theorem eval_bmScale (G T p₁ p₂ : ℂ) (f₀ f₁ : ℝ → ℂ) (c : ℤ) (v : BesselMod) (z : ℝ) :
    BesselMod.eval G T p₁ p₂ f₀ f₁ (bmScale c v) z =
      (c : ℂ) * BesselMod.eval G T p₁ p₂ f₀ f₁ v z := by
  simp only [BesselMod.eval_apply, bmScale, LPoly.eval_scale]; ring

private theorem bm_eq2_4 :
    BesselMod.add (bmScale 9 ((bStep 2 4)^[5] bmV4))
      (BesselMod.add
        (BesselMod.smulLP [(⟨0, ⟨0, 0, 2, 0⟩⟩, 1)]
          (BesselMod.add (bmScale (-81920) ((bStep 2 2)^[1] bmV4))
            (bmScale 20480 ((bStep 2 4)^[1] bmV4))))
        (BesselMod.add
          (BesselMod.smulLP [(⟨0, ⟨0, 0, 0, 1⟩⟩, 3072)] ((bStep 2 2)^[2] bmV4))
          (BesselMod.smulLP [(⟨0, ⟨0, 0, 1, 0⟩⟩, 1)]
            (BesselMod.add (bmScale (-1920) ((bStep 2 0)^[3] bmV4))
              (bmScale 3840 ((bStep 2 2)^[3] bmV4)))))) =
      BesselMod.smulLP bmTh4 bmV4 := by
  have h : besselAddFast (bmScale 9 (bStepFastPow 2 4 5 bmV4))
      (besselAddFast
        (besselSmulLPFast [(⟨0, ⟨0, 0, 2, 0⟩⟩, 1)]
          (besselAddFast (bmScale (-81920) (bStepFastPow 2 2 1 bmV4))
            (bmScale 20480 (bStepFastPow 2 4 1 bmV4))))
        (besselAddFast
          (besselSmulLPFast [(⟨0, ⟨0, 0, 0, 1⟩⟩, 3072)] (bStepFastPow 2 2 2 bmV4))
          (besselSmulLPFast [(⟨0, ⟨0, 0, 1, 0⟩⟩, 1)]
            (besselAddFast (bmScale (-1920) (bStepFastPow 2 0 3 bmV4))
              (bmScale 3840 (bStepFastPow 2 2 3 bmV4)))))) =
      besselSmulLPFast bmTh4 bmV4 := rfl
  simpa only [besselAddFast_eq, besselSmulLPFast_eq, bStepFastPow_eq] using h

private def bmV5 : BesselMod :=
  ([(⟨-1, ⟨0, 4, 2, 0⟩⟩, 57344), (⟨-1, ⟨0, 10, 1, 0⟩⟩, 53760), (⟨-1, ⟨0, 16, 0, 0⟩⟩, 12600)],
   [(⟨-2, ⟨0, 9, 1, 0⟩⟩, -161280), (⟨-2, ⟨0, 15, 0, 0⟩⟩, -75600),
    (⟨0, ⟨0, 5, 2, 0⟩⟩, -14336), (⟨0, ⟨0, 9, 0, 1⟩⟩, 4608),
    (⟨0, ⟨0, 11, 1, 0⟩⟩, 26880), (⟨0, ⟨0, 17, 0, 0⟩⟩, 1575)])

private def bmTh5 : LPoly :=
  [(⟨0, ⟨0, 2, 2, 0⟩⟩, -234881024), (⟨0, ⟨0, 6, 0, 1⟩⟩, 25165824),
   (⟨0, ⟨0, 8, 1, 0⟩⟩, 110100480), (⟨0, ⟨0, 14, 0, 0⟩⟩, 3686400)]

private theorem bm_eq2_5 :
    BesselMod.add (bmScale 225 ((bStep 2 5)^[7] bmV5))
      (BesselMod.add
        (BesselMod.smulLP [(⟨0, ⟨0, 0, 2, 0⟩⟩, 1)]
          (BesselMod.add (bmScale (-88080384) ((bStep 2 3)^[1] bmV5))
            (bmScale 29360128 ((bStep 2 5)^[1] bmV5))))
        (BesselMod.add
          (BesselMod.smulLP [(⟨0, ⟨0, 0, 0, 1⟩⟩, 393216)] ((bStep 2 3)^[3] bmV5))
          (BesselMod.smulLP [(⟨0, ⟨0, 0, 1, 0⟩⟩, 1)]
            (BesselMod.add (bmScale 645120 ((bStep 2 3)^[4] bmV5))
              (bmScale (-215040) ((bStep 2 1)^[4] bmV5)))))) =
      BesselMod.smulLP bmTh5 bmV5 := by
  have h : besselAddFast (bmScale 225 (bStepFastPow 2 5 7 bmV5))
      (besselAddFast
        (besselSmulLPFast [(⟨0, ⟨0, 0, 2, 0⟩⟩, 1)]
          (besselAddFast (bmScale (-88080384) (bStepFastPow 2 3 1 bmV5))
            (bmScale 29360128 (bStepFastPow 2 5 1 bmV5))))
        (besselAddFast
          (besselSmulLPFast [(⟨0, ⟨0, 0, 0, 1⟩⟩, 393216)] (bStepFastPow 2 3 3 bmV5))
          (besselSmulLPFast [(⟨0, ⟨0, 0, 1, 0⟩⟩, 1)]
            (besselAddFast (bmScale 645120 (bStepFastPow 2 3 4 bmV5))
              (bmScale (-215040) (bStepFastPow 2 1 4 bmV5)))))) =
      besselSmulLPFast bmTh5 bmV5 := rfl
  simpa only [besselAddFast_eq, besselSmulLPFast_eq, bStepFastPow_eq] using h

/-- Bispectral equation `\eqref{eq2}` at level `0` for `f₀`. -/
theorem bispectral_eq2_₀ {x z : ℝ} (hx : 0 ≤ x) (hz : z ≠ 0) :
    bispectralOp₀ (fun t ↦ slepianEigenfn 0 x t) z =
      bispectralPoly₀ x * slepianEigenfn 0 x z :=
  besselDiffOpZ_slepianEigenfn 0 hx hz

/-- Bispectral equation `\eqref{eq2}` at level `1` for `f₁`. -/
theorem bispectral_eq2_₁ {x z : ℝ} (hx : 0 ≤ x) (hz : z ≠ 0) :
    bispectralOp₁ (fun t ↦ slepianEigenfn 1 x t) z =
      bispectralPoly₁ x * slepianEigenfn 1 x z :=
  besselDiffOpZ_slepianEigenfn 1 hx hz

/-- Bispectral equation `\eqref{eq2}` at level `2` for `\widetilde{f}_1`. -/
theorem bispectral_eq2_₂ (t₁ : ℝ) {x z : ℝ} (hx : 0 < x)
    (hθ : theta₂ t₁ x ≠ 0) (hz : z ≠ 0) :
    bispectralOp₂ (t₁ : ℂ) (fun t ↦ ftilde₁ t₁ x t) z =
      bispectralPoly₂ (t₁ : ℂ) x * ftilde₁ t₁ x z := by
  let D : ℂ := (x : ℂ) * (theta₂ t₁ x : ℂ)
  have hD : D ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')
    (Complex.ofReal_ne_zero.mpr hθ)
  let ev : ℝ → ℂ :=
    BesselMod.eval 1 (x : ℂ) (t₁ : ℂ) 0 (slepianEigenfn 1 x) (slepianEigenfn 2 x) bmV2
  have hev_eq : ∀ s : ℝ, s ≠ 0 → ftilde₁ t₁ x s = D⁻¹ * ev s := fun s hs ↦ by
    rw [ftilde₁_eq t₁ hx hθ hs]
    simp only [ev, bmV2, BesselMod.eval_apply, LPoly.eval_cons, LPoly.eval_nil, add_zero,
      LKey.eval_apply, Mono4.eval_apply, pow_zero, pow_one, one_mul, mul_one, zpow_neg_one,
      zpow_zero]
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    have hθC : (theta₂ t₁ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
    dsimp only [D]
    field_simp [hxC, hsC, hθC]
    simp only [theta₂_apply]; push_cast; ring
  have hev_nhds : (fun s ↦ ftilde₁ t₁ x s) =ᶠ[𝓝 z] fun s ↦ D⁻¹ * ev s := by
    filter_upwards [isOpen_ne.mem_nhds hz] with s hs
    exact hev_eq s hs
  have hbm := eval_besselMod_eq (x : ℂ) (t₁ : ℂ) 0 (slepianEigenfn 1 x) (slepianEigenfn 2 x) _ _
    bm_eq2_2 z
  simp only [BesselMod.eval_add, BesselMod.eval_smulLP 1 (x : ℂ) (t₁ : ℂ) 0 hz] at hbm
  rw [eval_bStep_iter (x : ℂ) (t₁ : ℂ) 0 1 2 hx.le rfl bmV2 2 hz,
    eval_bStep_iter (x : ℂ) (t₁ : ℂ) 0 1 0 hx.le rfl bmV2 1 hz] at hbm
  simp only [LPoly.eval_cons, LPoly.eval_nil, add_zero, LKey.eval_apply, Mono4.eval_apply,
    pow_zero, pow_one, one_mul, mul_one, zpow_zero, Function.iterate_one, bmTh2] at hbm
  rw [bispectralOp₂, besselDiffOpZ_iter_congr 2 2 hev_nhds, besselDiffOpZ_iter_smul,
    besselDiffOpZ_congr 0 hev_nhds, besselDiffOpZ_smul, hev_eq z hz, bispectralPoly₂]
  have hbm' : 16 * ((besselDiffOpZ 2)^[2] ev z + 2 * (t₁ : ℂ) * besselDiffOpZ 0 ev z) =
      16 * (((x : ℂ) ^ 4 + 2 * (t₁ : ℂ) * (x : ℂ) ^ 2) * ev z) := by
    linear_combination hbm
  have h16 : ((besselDiffOpZ 2)^[2] ev z + 2 * (t₁ : ℂ) * besselDiffOpZ 0 ev z) =
      ((x : ℂ) ^ 4 + 2 * (t₁ : ℂ) * (x : ℂ) ^ 2) * ev z := mul_left_cancel₀ (by norm_num) hbm'
  linear_combination D⁻¹ * h16

/-- Bispectral equation `\eqref{eq2}` at level `3` for `\widetilde{f}_2`. -/
theorem bispectral_eq2_₃ (t₂ : ℝ) {x z : ℝ} (hx : 0 < x)
    (hθ : theta₃ t₂ x ≠ 0) (hz : z ≠ 0) :
    bispectralOp₃ (t₂ : ℂ) (fun t ↦ ftilde₂ t₂ x t) z =
      bispectralPoly₃ (t₂ : ℂ) x * ftilde₂ t₂ x z := by
  have hP : redTheta₃ t₂ x ≠ 0 := (theta₃_ne_zero_iff t₂ hx).mp hθ
  let D : ℂ := 4 * (x : ℂ) * (redTheta₃ t₂ x : ℂ)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hx.ne'))
    (Complex.ofReal_ne_zero.mpr hP)
  let ev : ℝ → ℂ :=
    BesselMod.eval 1 (x : ℂ) (t₂ : ℂ) 0 (slepianEigenfn 2 x) (slepianEigenfn 3 x) bmV3
  have hev_eq : ∀ s : ℝ, s ≠ 0 → ftilde₂ t₂ x s = D⁻¹ * ev s := fun s hs ↦ by
    rw [ftilde₂_eq t₂ hx hθ hs]
    simp only [ev, bmV3, BesselMod.eval_apply, LPoly.eval_cons, LPoly.eval_nil, add_zero,
      LKey.eval_apply, Mono4.eval_apply, pow_zero, pow_one, one_mul, mul_one, zpow_neg_one,
      zpow_zero]
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    have hPC : (redTheta₃ t₂ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP
    dsimp only [D]
    field_simp [hxC, hsC, hPC]
    simp only [redTheta₃_apply]; push_cast; ring
  have hev_nhds : (fun s ↦ ftilde₂ t₂ x s) =ᶠ[𝓝 z] fun s ↦ D⁻¹ * ev s := by
    filter_upwards [isOpen_ne.mem_nhds hz] with s hs
    exact hev_eq s hs
  have hbm := eval_besselMod_eq (x : ℂ) (t₂ : ℂ) 0 (slepianEigenfn 2 x) (slepianEigenfn 3 x) _ _
    bm_eq2_3 z
  simp only [BesselMod.eval_add, BesselMod.eval_smulLP 1 (x : ℂ) (t₂ : ℂ) 0 hz] at hbm
  rw [eval_bStep_iter (x : ℂ) (t₂ : ℂ) 0 2 3 hx.le rfl bmV3 3 hz,
    eval_bStep_iter (x : ℂ) (t₂ : ℂ) 0 2 1 hx.le rfl bmV3 1 hz] at hbm
  simp only [LPoly.eval_cons, LPoly.eval_nil, add_zero, LKey.eval_apply, Mono4.eval_apply,
    pow_zero, pow_one, one_mul, mul_one, zpow_zero, Function.iterate_one, bmTh3] at hbm
  rw [bispectralOp₃, besselDiffOpZ_iter_congr 3 3 hev_nhds, besselDiffOpZ_iter_smul,
    besselDiffOpZ_congr 1 hev_nhds, besselDiffOpZ_smul, hev_eq z hz, bispectralPoly₃]
  have hbm' : 64 * ((besselDiffOpZ 3)^[3] ev z + 4 * (t₂ : ℂ) * besselDiffOpZ 1 ev z) =
      64 * (((x : ℂ) ^ 6 + 4 * (t₂ : ℂ) * (x : ℂ) ^ 2) * ev z) := by
    linear_combination hbm
  have h64 : ((besselDiffOpZ 3)^[3] ev z + 4 * (t₂ : ℂ) * besselDiffOpZ 1 ev z) =
      ((x : ℂ) ^ 6 + 4 * (t₂ : ℂ) * (x : ℂ) ^ 2) * ev z := mul_left_cancel₀ (by norm_num) hbm'
  linear_combination D⁻¹ * h64

/-- Bispectral equation `\eqref{eq2}` at level `4` for `\widetilde{f}_3`. -/
theorem bispectral_eq2_₄ (t₂ t₃ : ℝ) {x z : ℝ} (hx : 0 < x)
    (hθ₃ : theta₃ t₂ x ≠ 0) (hθ₄ : theta₄ t₂ t₃ x ≠ 0) (hz : z ≠ 0) :
    bispectralOp₄ (t₂ : ℂ) (t₃ : ℂ) (fun t ↦ ftilde₃ t₂ t₃ x t) z =
      bispectralPoly₄ (t₂ : ℂ) (t₃ : ℂ) x * ftilde₃ t₂ t₃ x z := by
  let D : ℂ := 32 * (x : ℂ) ^ 2 * (theta₄ t₂ t₃ x : ℂ)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx.ne'))) (Complex.ofReal_ne_zero.mpr hθ₄)
  let ev : ℝ → ℂ :=
    BesselMod.eval 1 (x : ℂ) (t₂ : ℂ) (t₃ : ℂ) (slepianEigenfn 2 x) (slepianEigenfn 3 x) bmV4
  have hev_eq : ∀ s : ℝ, s ≠ 0 → ftilde₃ t₂ t₃ x s = D⁻¹ * ev s := fun s hs ↦ by
    rw [ftilde₃_eq t₂ t₃ hx hθ₃ hθ₄ hs]
    simp only [ev, bmV4, BesselMod.eval_apply, LPoly.eval_cons, LPoly.eval_nil, add_zero,
      LKey.eval_apply, Mono4.eval_apply, pow_zero, pow_one, one_mul, mul_one, zpow_neg_one,
      zpow_zero]
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    have h4C : (theta₄ t₂ t₃ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ₄
    dsimp only [D]
    field_simp [hxC, hsC, h4C]
    simp only [theta₄_apply, redTheta₃_apply]; push_cast; ring
  have hev_nhds : (fun s ↦ ftilde₃ t₂ t₃ x s) =ᶠ[𝓝 z] fun s ↦ D⁻¹ * ev s := by
    filter_upwards [isOpen_ne.mem_nhds hz] with s hs
    exact hev_eq s hs
  have hbm := eval_besselMod_eq (x : ℂ) (t₂ : ℂ) (t₃ : ℂ) (slepianEigenfn 2 x)
    (slepianEigenfn 3 x) _ _ bm_eq2_4 z
  simp only [BesselMod.eval_add, BesselMod.eval_smulLP 1 (x : ℂ) (t₂ : ℂ) (t₃ : ℂ) hz,
    eval_bmScale] at hbm
  rw [eval_bStep_iter (x : ℂ) (t₂ : ℂ) (t₃ : ℂ) 2 4 hx.le rfl bmV4 5 hz,
    eval_bStep_iter (x : ℂ) (t₂ : ℂ) (t₃ : ℂ) 2 2 hx.le rfl bmV4 1 hz,
    eval_bStep_iter (x : ℂ) (t₂ : ℂ) (t₃ : ℂ) 2 4 hx.le rfl bmV4 1 hz,
    eval_bStep_iter (x : ℂ) (t₂ : ℂ) (t₃ : ℂ) 2 2 hx.le rfl bmV4 2 hz,
    eval_bStep_iter (x : ℂ) (t₂ : ℂ) (t₃ : ℂ) 2 0 hx.le rfl bmV4 3 hz,
    eval_bStep_iter (x : ℂ) (t₂ : ℂ) (t₃ : ℂ) 2 2 hx.le rfl bmV4 3 hz] at hbm
  simp only [LPoly.eval_cons, LPoly.eval_nil, add_zero, LKey.eval_apply, Mono4.eval_apply,
    pow_zero, pow_one, one_mul, mul_one, zpow_zero, Function.iterate_one, bmTh4] at hbm
  rw [bispectralOp₄, besselDiffOpZ_iter_congr 4 5 hev_nhds, besselDiffOpZ_iter_smul,
    besselDiffOpZ_congr 2 hev_nhds, besselDiffOpZ_smul,
    besselDiffOpZ_congr 4 hev_nhds, besselDiffOpZ_smul,
    besselDiffOpZ_iter_congr 2 2 hev_nhds, besselDiffOpZ_iter_smul,
    besselDiffOpZ_iter_congr 0 3 hev_nhds, besselDiffOpZ_iter_smul,
    besselDiffOpZ_iter_congr 2 3 hev_nhds, besselDiffOpZ_iter_smul,
    hev_eq z hz, bispectralPoly₄]
  have hbm' : 9216 * (
      (besselDiffOpZ 4)^[5] ev z +
        (t₂ : ℂ) ^ 2 * ((-320 / 9 : ℂ) * besselDiffOpZ 2 ev z +
          (80 / 9 : ℂ) * besselDiffOpZ 4 ev z) +
        (t₃ : ℂ) * ((16 / 3 : ℂ) * (besselDiffOpZ 2)^[2] ev z) +
        (t₂ : ℂ) * ((-40 / 3 : ℂ) * (besselDiffOpZ 0)^[3] ev z +
          (80 / 3 : ℂ) * (besselDiffOpZ 2)^[3] ev z)) =
      9216 * (((x : ℂ) ^ 10 + (40 / 3 : ℂ) * (t₂ : ℂ) * (x : ℂ) ^ 6 +
        (16 / 3 : ℂ) * (t₃ : ℂ) * (x : ℂ) ^ 4 -
        (80 / 3 : ℂ) * (t₂ : ℂ) ^ 2 * (x : ℂ) ^ 2) * ev z) := by
    linear_combination hbm
  have h9216 := mul_left_cancel₀ (by norm_num : (9216 : ℂ) ≠ 0) hbm'
  linear_combination D⁻¹ * h9216

/-- Bispectral equation `\eqref{eq2}` at level `5` for `\widetilde{f}_4`. -/
theorem bispectral_eq2_₅ (t₃ t₄ : ℝ) {x z : ℝ} (hx : 0 < x)
    (hθ₄ : theta₄ 0 t₃ x ≠ 0) (hθ₅ : theta₅ t₃ t₄ x ≠ 0) (hz : z ≠ 0) :
    bispectralOp₅ (t₃ : ℂ) (t₄ : ℂ) (fun t ↦ ftilde₄ t₃ t₄ x t) z =
      bispectralPoly₅ (t₃ : ℂ) (t₄ : ℂ) x * ftilde₄ t₃ t₄ x z := by
  have hP : redTheta₅ t₃ t₄ x ≠ 0 := (theta₅_ne_zero_iff t₃ t₄ hx).mp hθ₅
  let D : ℂ := 6144 * (x : ℂ) ^ 5 * (redTheta₅ t₃ t₄ x : ℂ)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero 5 (Complex.ofReal_ne_zero.mpr hx.ne'))) (Complex.ofReal_ne_zero.mpr hP)
  let ev : ℝ → ℂ :=
    BesselMod.eval 1 (x : ℂ) (t₃ : ℂ) (t₄ : ℂ) (slepianEigenfn 2 x) (slepianEigenfn 3 x) bmV5
  have hev_eq : ∀ s : ℝ, s ≠ 0 → ftilde₄ t₃ t₄ x s = D⁻¹ * ev s := fun s hs ↦ by
    rw [ftilde₄_eq t₃ t₄ hx hθ₄ hθ₅ hs]
    simp only [ev, bmV5, BesselMod.eval_apply, LPoly.eval_cons, LPoly.eval_nil, add_zero,
      LKey.eval_apply, Mono4.eval_apply, pow_zero, pow_one, one_mul, mul_one, zpow_neg_one,
      zpow_zero]
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    have hPC : (redTheta₅ t₃ t₄ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hP
    dsimp only [D]
    field_simp [hxC, hsC, hPC]
    simp only [theta₄_apply, redTheta₅_apply]; push_cast; ring
  have hev_nhds : (fun s ↦ ftilde₄ t₃ t₄ x s) =ᶠ[𝓝 z] fun s ↦ D⁻¹ * ev s := by
    filter_upwards [isOpen_ne.mem_nhds hz] with s hs
    exact hev_eq s hs
  have hbm := eval_besselMod_eq (x : ℂ) (t₃ : ℂ) (t₄ : ℂ) (slepianEigenfn 2 x)
    (slepianEigenfn 3 x) _ _ bm_eq2_5 z
  simp only [BesselMod.eval_add, BesselMod.eval_smulLP 1 (x : ℂ) (t₃ : ℂ) (t₄ : ℂ) hz,
    eval_bmScale] at hbm
  rw [eval_bStep_iter (x : ℂ) (t₃ : ℂ) (t₄ : ℂ) 2 5 hx.le rfl bmV5 7 hz,
    eval_bStep_iter (x : ℂ) (t₃ : ℂ) (t₄ : ℂ) 2 3 hx.le rfl bmV5 1 hz,
    eval_bStep_iter (x : ℂ) (t₃ : ℂ) (t₄ : ℂ) 2 5 hx.le rfl bmV5 1 hz,
    eval_bStep_iter (x : ℂ) (t₃ : ℂ) (t₄ : ℂ) 2 3 hx.le rfl bmV5 3 hz,
    eval_bStep_iter (x : ℂ) (t₃ : ℂ) (t₄ : ℂ) 2 3 hx.le rfl bmV5 4 hz,
    eval_bStep_iter (x : ℂ) (t₃ : ℂ) (t₄ : ℂ) 2 1 hx.le rfl bmV5 4 hz] at hbm
  simp only [LPoly.eval_cons, LPoly.eval_nil, add_zero, LKey.eval_apply, Mono4.eval_apply,
    pow_zero, pow_one, one_mul, mul_one, zpow_zero, Function.iterate_one, bmTh5] at hbm
  rw [bispectralOp₅, besselDiffOpZ_iter_congr 5 7 hev_nhds, besselDiffOpZ_iter_smul,
    besselDiffOpZ_congr 3 hev_nhds, besselDiffOpZ_smul,
    besselDiffOpZ_congr 5 hev_nhds, besselDiffOpZ_smul,
    besselDiffOpZ_iter_congr 3 3 hev_nhds, besselDiffOpZ_iter_smul,
    besselDiffOpZ_iter_congr 3 4 hev_nhds, besselDiffOpZ_iter_smul,
    besselDiffOpZ_iter_congr 1 4 hev_nhds, besselDiffOpZ_iter_smul,
    hev_eq z hz, bispectralPoly₅]
  have hbm' : 3686400 * (
      (besselDiffOpZ 5)^[7] ev z +
        (t₃ : ℂ) ^ 2 * ((-7168 / 225 : ℂ) * (3 * besselDiffOpZ 3 ev z - besselDiffOpZ 5 ev z)) +
        (t₄ : ℂ) * ((512 / 75 : ℂ) * (besselDiffOpZ 3)^[3] ev z) +
        (t₃ : ℂ) * ((224 / 5 : ℂ) * (besselDiffOpZ 3)^[4] ev z -
          (224 / 15 : ℂ) * (besselDiffOpZ 1)^[4] ev z)) =
      3686400 * (((x : ℂ) ^ 14 + (448 / 15 : ℂ) * (t₃ : ℂ) * (x : ℂ) ^ 8 +
        (512 / 75 : ℂ) * (t₄ : ℂ) * (x : ℂ) ^ 6 -
        (14336 / 225 : ℂ) * (t₃ : ℂ) ^ 2 * (x : ℂ) ^ 2) * ev z) := by
    linear_combination hbm
  have h3686400 := mul_left_cancel₀ (by norm_num : (3686400 : ℂ) ≠ 0) hbm'
  linear_combination D⁻¹ * h3686400

end Papers.arxiv_2107_00688
