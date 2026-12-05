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
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2107_00688.BesselModule
public import Papers.arxiv_2107_00688.BivOperatorAlgebra
public import Papers.arxiv_2107_00688.IntegralOperatorBridge
public import Papers.arxiv_2107_00688.OperatorAlgebra

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Split-Kernel Polynomial-in-`𝔸_ν` Commutation and `L²([-G, G], dz)` Bridge

Reusable symbolic-to-analytic commutation engine for Section 5 (Examples 1–4) of
`arXiv:2107.00688`:
1. Left iterated operator action `BivMod.applyOp₁Pow` and its evaluation theorem.
2. Formal polynomials in `4 𝔸_μ` (`SlepianPolyTerm`, `slepianPolyToLOp`, `slepianPolyDiffOp`)
   and their agreement with divergence-form operators (`divOpEval_eq_slepianPolyDiffOp`).
3. Split-kernel algebraic commutator `slepianPolyCommTerm` / `slepianPolyComm` on
   `s · K_{ν₀} + dDenom⁻¹ · P`, diagonal continuity extension to `{0}ᶜ × {0}ᶜ`, and `L²([-G, G])`
   commutation (`slepianPolyComm_spec`).
4. Parametric smoothness and global continuity (`contDiffOn_bivEigenfnKernel`) for integral kernels
   whose reduced factors are `C^∞` on `[[0, T]] × ℝ`.

## Main declarations

* `Papers.arxiv_2107_00688.BivMod.applyOp₁Pow`, `BivMod.eval_applyOp₁Pow`.
* `Papers.arxiv_2107_00688.SlepianPolyTerm`, `slepianPolyToLOp`, `slepianPolyDiffOp`,
  `slepianPolyToLOp_eval`.
* `Papers.arxiv_2107_00688.slepianPolyCommTerm`, `slepianPolyComm`, `eval_slepianPolyComm`,
  `divOpEval_eq_slepianPolyDiffOp`, `divOpEval_commutes_of_slepianPolyComm`,
  `slepianPolyComm_spec`.
* `Papers.arxiv_2107_00688.contDiffOn_bivEigenfnKernel`.

## Source correspondence

* Supports Section 5 (Examples 1–4, `\eqref{ooppe}`–`\eqref{nice4}`) of
  `main.tex` (`arXiv:2107.00688`).
-/

public section

namespace Papers.arxiv_2107_00688

open MeasureTheory Set Filter
open scoped Topology ContDiff Interval

/-! ### 1. Iterated Left Operator Action in `BivMod` and Smoothness Helpers -/

namespace BivMod

/-- Iterated application `applyOp₁^[k]`. -/
@[expose] def applyOp₁Pow (n : ℕ) (op : LOp) : ℕ → BivMod → BivMod
  | 0, b => b
  | k + 1, b => applyOp₁ n op (applyOp₁Pow n op k b)

/-- Evaluation of `applyOp₁Pow` as iterated differential-operator evaluation in `z₁`. -/
theorem eval_applyOp₁Pow (G T p₁ p₂ : ℂ) (n : ℕ) {f₀ f₁ : ℝ → ℂ}
    (hf₀ : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₀ (((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₀ z - T * f₁ z) z)
    (hf₁ : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₁ (-((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₁ z + T * f₀ z) z)
    (op : LOp) :
    ∀ (k : ℕ) (b : BivMod) {z₁ : ℝ}, z₁ ≠ 0 → ∀ (z₂ : ℝ),
      eval G T p₁ p₂ f₀ f₁ (applyOp₁Pow n op k b) z₁ z₂ =
        (fun v t ↦ LOp.eval G T p₁ p₂ op v t)^[k] (fun t ↦ eval G T p₁ p₂ f₀ f₁ b t z₂) z₁
  | 0, _, _, _, _ => rfl
  | k + 1, b, z₁, hz₁, z₂ => by
    rw [applyOp₁Pow, eval_applyOp₁ G T p₁ p₂ n hf₀ hf₁ op _ hz₁ z₂]
    have hev : (fun t ↦ eval G T p₁ p₂ f₀ f₁ (applyOp₁Pow n op k b) t z₂) =ᶠ[𝓝 z₁]
        (fun v t ↦ LOp.eval G T p₁ p₂ op v t)^[k] (fun t ↦ eval G T p₁ p₂ f₀ f₁ b t z₂) := by
      filter_upwards [isOpen_ne.mem_nhds hz₁] with t ht
      exact eval_applyOp₁Pow G T p₁ p₂ n hf₀ hf₁ op k b ht z₂
    rw [LOp.eval_congr_nhds G T p₁ p₂ op hev, Function.iterate_succ_apply']

private theorem eval_foldl_add (G T p₁ p₂ : ℂ) (f₀ f₁ : ℝ → ℂ) (z₁ z₂ : ℝ) :
    ∀ (l : List BivMod) (acc : BivMod),
      eval G T p₁ p₂ f₀ f₁ (l.foldl add acc) z₁ z₂ =
        eval G T p₁ p₂ f₀ f₁ acc z₁ z₂ +
          (l.map fun b ↦ eval G T p₁ p₂ f₀ f₁ b z₁ z₂).sum
  | [], acc => by simp
  | b :: bs, acc => by
    simp only [List.foldl_cons, eval_foldl_add G T p₁ p₂ f₀ f₁ z₁ z₂ bs, eval_add,
      List.map_cons, List.sum_cons]
    ring

end BivMod

private theorem contDiffOn_ofReal_zpow (n : ℤ) :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ (t : ℂ) ^ n) {0}ᶜ :=
  (LPoly.contDiffOn_eval 0 0 0 0 (LPoly.term n 1)).congr fun t _ ↦ by
    simp [LPoly.eval_term]

private theorem contDiffOn_bivLPoly_eval (G T p₁ p₂ : ℂ) :
    ∀ b : BivLPoly,
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ BivLPoly.eval G T p₁ p₂ (p.1 : ℂ) (p.2 : ℂ) b)
        (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ))
  | [] => (contDiffOn_const (c := (0 : ℂ))).congr fun _ _ ↦ by simp
  | (k, c) :: xs => by
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ k.z₁Exp)
        (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) :=
      (contDiffOn_ofReal_zpow k.z₁Exp).comp contDiffOn_fst fun _ hp ↦ hp.1
    have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (p.2 : ℂ) ^ k.z₂Exp)
        (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) :=
      (contDiffOn_ofReal_zpow k.z₂Exp).comp contDiffOn_snd fun _ hp ↦ hp.2
    have hterm : ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ ↦ (c : ℂ) * ((p.1 : ℂ) ^ k.z₁Exp * (p.2 : ℂ) ^ k.z₂Exp *
          k.m.eval G T p₁ p₂)) (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) :=
      contDiffOn_const.mul ((h1.mul h2).mul contDiffOn_const)
    exact (hterm.add (contDiffOn_bivLPoly_eval G T p₁ p₂ xs)).congr fun p _ ↦ by
      simp [BivKey.eval_apply]

private theorem contDiffOn_slepianEigenfn_right (n : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ContDiffOn ℝ ∞ (fun z ↦ slepianEigenfn n T z) {0}ᶜ := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · exact contDiffOn_const.congr fun z _ ↦ slepianEigenfn_zero_left n z
  · exact (contDiffOn_slepianEigenfn n).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun _ hz ↦ ⟨hT_pos, hz⟩

private theorem contDiffOn_bivMod_eval (G T p₁ p₂ : ℂ) {f₀ f₁ : ℝ → ℂ}
    (hf₀ : ContDiffOn ℝ ∞ f₀ {0}ᶜ) (hf₁ : ContDiffOn ℝ ∞ f₁ {0}ᶜ) (b : BivMod) :
    ContDiffOn ℝ ∞ (Function.uncurry (BivMod.eval G T p₁ p₂ f₀ f₁ b))
      (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := by
  have hf₀₁ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ f₀ p.1) (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) :=
    hf₀.comp contDiffOn_fst fun _ hp ↦ hp.1
  have hf₀₂ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ f₀ p.2) (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) :=
    hf₀.comp contDiffOn_snd fun _ hp ↦ hp.2
  have hf₁₁ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ f₁ p.1) (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) :=
    hf₁.comp contDiffOn_fst fun _ hp ↦ hp.1
  have hf₁₂ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ f₁ p.2) (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) :=
    hf₁.comp contDiffOn_snd fun _ hp ↦ hp.2
  have h1 := ((contDiffOn_bivLPoly_eval G T p₁ p₂ b.1).mul hf₀₁).mul hf₀₂
  have h2 := ((contDiffOn_bivLPoly_eval G T p₁ p₂ b.2.1).mul hf₀₁).mul hf₁₂
  have h3 := ((contDiffOn_bivLPoly_eval G T p₁ p₂ b.2.2.1).mul hf₁₁).mul hf₀₂
  have h4 := ((contDiffOn_bivLPoly_eval G T p₁ p₂ b.2.2.2).mul hf₁₁).mul hf₁₂
  exact (((h1.add h2).add h3).add h4).congr fun p _ ↦ by
    simp [Function.uncurry, BivMod.eval_apply]

/-! ### 2. Formal Polynomials in `4 𝔸_μ` and Divergence-Form Bridge -/

/-- Term `(c, μ, j)` representing `c(G, T, p₁, p₂) * (4 𝔸_μ)^j`. -/
abbrev SlepianPolyTerm := SPoly × ℕ × ℕ

/-- Formal differential operator `∑ (c, μ, j) ∈ terms, c · (4 𝔸_μ)^j` as an `LOp`. -/
@[expose] def slepianPolyToLOp (terms : List SlepianPolyTerm) : LOp :=
  (terms.map fun (c, μ, j) ↦
    LOp.smulLP (LPoly.ofSPoly 0 c) (LOp.pow (LOp.slepian4 μ) j)).foldl LOp.add []

/-- Analytical differential operator `∑ (c, μ, j) ∈ terms, c(G, T, p₁, p₂) * (4 𝔸_μ)^[j] u z`. -/
noncomputable def slepianPolyDiffOp (G T p₁ p₂ : ℂ) (terms : List SlepianPolyTerm)
    (u : ℝ → ℂ) (z : ℝ) : ℂ :=
  (terms.map fun (c, μ, j) ↦
    SPoly.eval G T p₁ p₂ c * (fun v s ↦ 4 * slepianDiffOp G T μ v s)^[j] u z).sum

theorem slepianPolyDiffOp_def (G T p₁ p₂ : ℂ) (terms : List SlepianPolyTerm)
    (u : ℝ → ℂ) (z : ℝ) :
    slepianPolyDiffOp G T p₁ p₂ terms u z =
      (terms.map fun (c, μ, j) ↦
        SPoly.eval G T p₁ p₂ c * (fun v s ↦ 4 * slepianDiffOp G T μ v s)^[j] u z).sum := by
  simp [slepianPolyDiffOp]

@[simp]
theorem slepianPolyDiffOp_nil (G T p₁ p₂ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    slepianPolyDiffOp G T p₁ p₂ [] u z = 0 := by
  simp [slepianPolyDiffOp]

@[simp]
theorem slepianPolyDiffOp_cons (G T p₁ p₂ : ℂ) (c : SPoly) (μ j : ℕ)
    (ts : List SlepianPolyTerm) (u : ℝ → ℂ) (z : ℝ) :
    slepianPolyDiffOp G T p₁ p₂ ((c, μ, j) :: ts) u z =
      SPoly.eval G T p₁ p₂ c * (fun v s ↦ 4 * slepianDiffOp G T μ v s)^[j] u z +
        slepianPolyDiffOp G T p₁ p₂ ts u z := by
  simp [slepianPolyDiffOp]

private theorem lop_eval_foldl_add (G T p₁ p₂ : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    ∀ (l : List LOp) (acc : LOp),
      LOp.eval G T p₁ p₂ (l.foldl LOp.add acc) u z =
        LOp.eval G T p₁ p₂ acc u z + (l.map fun A ↦ LOp.eval G T p₁ p₂ A u z).sum
  | [], acc => by simp
  | A :: ls, acc => by
    simp only [List.foldl_cons, lop_eval_foldl_add G T p₁ p₂ u z ls, LOp.eval_add,
      List.map_cons, List.sum_cons]
    ring

private theorem contDiffAt_iter_slepian4 (G T p₁ p₂ : ℂ) (μ : ℕ) :
    ∀ (j n : ℕ) {u : ℝ → ℂ} {z : ℝ}, z ≠ 0 → ContDiffAt ℝ (n + 2 * j) u z →
      ContDiffAt ℝ n ((fun v s ↦ LOp.eval G T p₁ p₂ (LOp.slepian4 μ) v s)^[j] u) z
  | 0, _, _, _, _, hu => by simpa using hu
  | j + 1, n, u, z, hz, hu => by
    rw [Function.iterate_succ_apply']
    have hlen : ((LOp.slepian4 μ).length : ℕ∞ω) - 1 = 2 := rfl
    refine LOp.contDiffAt_eval G T p₁ p₂ hz (LOp.slepian4 μ) n ?_
    refine (contDiffAt_iter_slepian4 G T p₁ p₂ μ j (n + 2) hz
      (hu.of_le (by exact_mod_cast (by omega : n + 2 + 2 * j ≤ n + 2 * (j + 1))))).of_le ?_
    rw [hlen]; norm_cast

private theorem eval_slepian4_pow_eq (G T p₁ p₂ : ℂ) (μ : ℕ) :
    ∀ (j : ℕ) {u : ℝ → ℂ} {z : ℝ}, z ≠ 0 → ContDiffAt ℝ (2 * j) u z →
      (fun v s ↦ LOp.eval G T p₁ p₂ (LOp.slepian4 μ) v s)^[j] u z =
        (fun v s ↦ 4 * slepianDiffOp G T μ v s)^[j] u z
  | 0, _, _, _, _ => rfl
  | j + 1, u, z, hz, hu => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hcd2 : ContDiffAt ℝ 2
        ((fun v s ↦ LOp.eval G T p₁ p₂ (LOp.slepian4 μ) v s)^[j] u) z :=
      contDiffAt_iter_slepian4 G T p₁ p₂ μ j 2 hz
        (hu.of_le (by exact_mod_cast (by omega : 2 + 2 * j ≤ 2 * (j + 1))))
    rw [eval_slepian4_eq G T p₁ p₂ μ hz hcd2]
    have hz_ev : ∀ᶠ s in 𝓝 z, s ≠ 0 := isOpen_ne.mem_nhds hz
    have hu_ev : ∀ᶠ s in 𝓝 z, ContDiffAt ℝ (2 * j) u s :=
      (hu.of_le (by exact_mod_cast (by omega : 2 * j ≤ 2 * (j + 1)))).eventually
        (fun h ↦ ENat.natCast_ne_top _ (WithTop.coe_injective h))
    have hev : (fun v s ↦ LOp.eval G T p₁ p₂ (LOp.slepian4 μ) v s)^[j] u =ᶠ[𝓝 z]
        (fun v s ↦ 4 * slepianDiffOp G T μ v s)^[j] u :=
      (hz_ev.and hu_ev).mono fun s ⟨hs, hsu⟩ ↦ eval_slepian4_pow_eq G T p₁ p₂ μ j hs hsu
    have hev_d : (fun t : ℝ ↦ (G ^ 2 - (t : ℂ) ^ 2) *
          deriv ((fun v s ↦ LOp.eval G T p₁ p₂ (LOp.slepian4 μ) v s)^[j] u) t) =ᶠ[𝓝 z]
        fun t : ℝ ↦ (G ^ 2 - (t : ℂ) ^ 2) *
          deriv ((fun v s ↦ 4 * slepianDiffOp G T μ v s)^[j] u) t :=
      hev.deriv.mono fun t ht ↦ by dsimp only; rw [ht]
    rw [slepianDiffOp_apply, slepianDiffOp_apply, hev.eq_of_nhds, hev_d.deriv_eq]

/-- Pointwise agreement between formal `slepianPolyToLOp` evaluation and `slepianPolyDiffOp`
for smooth functions at `z ≠ 0`. -/
theorem slepianPolyToLOp_eval (G T p₁ p₂ : ℂ) (terms : List SlepianPolyTerm)
    {u : ℝ → ℂ} {z : ℝ} (hz : z ≠ 0) (hu : ContDiffAt ℝ ∞ u z) :
    LOp.eval G T p₁ p₂ (slepianPolyToLOp terms) u z =
      slepianPolyDiffOp G T p₁ p₂ terms u z := by
  dsimp only [slepianPolyToLOp, slepianPolyDiffOp]
  rw [lop_eval_foldl_add, LOp.eval_nil, zero_add, List.map_map]
  congr 1
  refine List.map_congr_left fun t _ ↦ ?_
  rcases t with ⟨c, μ, j⟩
  dsimp only [Function.comp_apply]
  rw [LOp.eval_smulLP G T p₁ p₂ hz, LPoly.eval_ofSPoly, zpow_zero, one_mul,
    LOp.eval_pow G T p₁ p₂ hz (LOp.slepian4 μ) j
      (hu.of_le (WithTop.coe_le_coe.mpr le_top)),
    eval_slepian4_pow_eq G T p₁ p₂ μ j hz (hu.of_le (WithTop.coe_le_coe.mpr le_top))]

/-- Identification of scaled divergence-form operator `LOp.divOpEval` with a polynomial in
`4 𝔸_μ` (`slepianPolyDiffOp`) on `{0}ᶜ`. -/
theorem divOpEval_eq_slepianPolyDiffOp (G T p₁ p₂ : ℂ) (m : ℕ)
    (coeffs : List LPoly) (hlen : coeffs.length = m + 1) (C_op : ℂ)
    (terms : List SlepianPolyTerm) (hdiv : LOp.divOpScaled coeffs = slepianPolyToLOp terms)
    (a : ℕ → ℝ → ℂ)
    (ha : ∀ k ≤ m, ∀ t : ℝ, t ≠ 0 →
      LPoly.eval G T p₁ p₂ (t : ℂ) (coeffs.getD k LPoly.zero) =
        C_op * (4 : ℂ) ^ (m - k) * a k t)
    {u : ℝ → ℂ} {z : ℝ} (hz : z ≠ 0) (hu : ContDiffAt ℝ ∞ u z) :
    C_op * (4 : ℂ) ^ m * LOp.divOpEval G a m u z =
      slepianPolyDiffOp G T p₁ p₂ terms u z := by
  rw [← LOp.eval_divOpScaled G T p₁ p₂ hz m coeffs hlen a C_op ha
    (hu.of_le (WithTop.coe_le_coe.mpr le_top)), hdiv, slepianPolyToLOp_eval G T p₁ p₂ terms hz hu]

/-! ### 3. Split-Kernel Algebraic Commutator and `L²([-G, G], dz)` Bridge -/

/-- Single term of the split-kernel algebraic commutator in `BivMod` for
`K = s · K_{ν₀} + dDenom⁻¹ · P`. -/
@[expose] def slepianPolyCommTerm (n ν₀ : ℕ) (useNext : Bool) (s : ℤ) (dDenom : SPoly)
    (P : BivMod) (t : SlepianPolyTerm) : BivMod :=
  let (c, μ, j) := t
  let Aμ := LOp.slepian4 μ
  let cLP := LPoly.ofSPoly 0 c
  let dLP := LPoly.ofSPoly 0 dDenom
  let sPart := BivMod.scale s (BivMod.smul₁ dLP (BivMod.commPow4 n ν₀ μ useNext j))
  let pPart := BivMod.sub (BivMod.applyOp₁Pow n Aμ j P) (BivMod.applyOp₂Pow n Aμ j P)
  BivMod.smul₁ cLP (BivMod.add sPart pPart)

/-- Total split-kernel algebraic commutator in `BivMod`. -/
@[expose] def slepianPolyComm (n ν₀ : ℕ) (useNext : Bool) (s : ℤ) (dDenom : SPoly)
    (P : BivMod) (terms : List SlepianPolyTerm) : BivMod :=
  (terms.map (slepianPolyCommTerm n ν₀ useNext s dDenom P)).foldl BivMod.add BivMod.zero

private theorem iter_opEval₁_congr (G T p₁ p₂ : ℂ) {S : Set (ℝ × ℝ)} (hS_open : IsOpen S)
    (A : LOp) :
    ∀ (k : ℕ) {u v : ℝ → ℝ → ℂ}, (∀ p ∈ S, u p.1 p.2 = v p.1 p.2) →
      ∀ {z₁ z₂ : ℝ}, (z₁, z₂) ∈ S →
        (opEval₁ G T p₁ p₂ A)^[k] u z₁ z₂ = (opEval₁ G T p₁ p₂ A)^[k] v z₁ z₂
  | 0, _, _, huv, _, _, hz => huv _ hz
  | k + 1, u, v, huv, z₁, z₂, hz => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact opEval₁_congr G T p₁ p₂ hS_open A
      (fun p hp ↦ iter_opEval₁_congr G T p₁ p₂ hS_open A k huv hp) hz

private theorem iter_opEval₁_linear (G T p₁ p₂ : ℂ) {S : Set (ℝ × ℝ)} (hS_open : IsOpen S)
    (hS_ne : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) (A : LOp) (c₁ c₂ : ℂ) :
    ∀ (k : ℕ) {u v : ℝ → ℝ → ℂ},
      ContDiffOn ℝ ∞ (Function.uncurry u) S → ContDiffOn ℝ ∞ (Function.uncurry v) S →
      ∀ {z₁ z₂ : ℝ}, (z₁, z₂) ∈ S →
        (opEval₁ G T p₁ p₂ A)^[k] (fun x y ↦ c₁ * u x y + c₂ * v x y) z₁ z₂ =
          c₁ * (opEval₁ G T p₁ p₂ A)^[k] u z₁ z₂ + c₂ * (opEval₁ G T p₁ p₂ A)^[k] v z₁ z₂
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, u, v, hu, hv, z₁, z₂, hz => by
    have hcont₁ : Continuous fun t : ℝ ↦ (t, z₂) := continuous_id.prodMk continuous_const
    have hev : (fun t : ℝ ↦
        (opEval₁ G T p₁ p₂ A)^[k] (fun x y ↦ c₁ * u x y + c₂ * v x y) t z₂) =ᶠ[𝓝 z₁]
        fun t : ℝ ↦ c₁ * (opEval₁ G T p₁ p₂ A)^[k] u t z₂ +
          c₂ * (opEval₁ G T p₁ p₂ A)^[k] v t z₂ := by
      filter_upwards [(hS_open.preimage hcont₁).mem_nhds hz] with t ht
      exact iter_opEval₁_linear G T p₁ p₂ hS_open hS_ne A c₁ c₂ k hu hv ht
    have hku := contDiffOn_iter_opEval₁ G T p₁ p₂ hS_open hS_ne A k hu
    have hkv := contDiffOn_iter_opEval₁ G T p₁ p₂ hS_open hS_ne A k hv
    have h1 : ContDiffAt ℝ A.length
        (fun t : ℝ ↦ c₁ * (opEval₁ G T p₁ p₂ A)^[k] u t z₂) z₁ :=
      (contDiffAt_const.mul ((hku.contDiffAt (hS_open.mem_nhds hz)).comp z₁
        (contDiffAt_id.prodMk contDiffAt_const))).of_le (WithTop.coe_le_coe.mpr le_top)
    have h2 : ContDiffAt ℝ A.length
        (fun t : ℝ ↦ c₂ * (opEval₁ G T p₁ p₂ A)^[k] v t z₂) z₁ :=
      (contDiffAt_const.mul ((hkv.contDiffAt (hS_open.mem_nhds hz)).comp z₁
        (contDiffAt_id.prodMk contDiffAt_const))).of_le (WithTop.coe_le_coe.mpr le_top)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', opEval₁_def, opEval₁_def, opEval₁_def,
      LOp.eval_congr_nhds G T p₁ p₂ A hev, LOp.eval_add_fun G T p₁ p₂ A h1 h2,
      LOp.eval_const_mul_fun, LOp.eval_const_mul_fun]

private theorem iter_opEval₂_linear (G T p₁ p₂ : ℂ) {S : Set (ℝ × ℝ)} (hS_open : IsOpen S)
    (hS_ne : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0) (B : LOp) (c₁ c₂ : ℂ) :
    ∀ (k : ℕ) {u v : ℝ → ℝ → ℂ},
      ContDiffOn ℝ ∞ (Function.uncurry u) S → ContDiffOn ℝ ∞ (Function.uncurry v) S →
      ∀ {z₁ z₂ : ℝ}, (z₁, z₂) ∈ S →
        (opEval₂ G T p₁ p₂ B)^[k] (fun x y ↦ c₁ * u x y + c₂ * v x y) z₁ z₂ =
          c₁ * (opEval₂ G T p₁ p₂ B)^[k] u z₁ z₂ + c₂ * (opEval₂ G T p₁ p₂ B)^[k] v z₁ z₂
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, u, v, hu, hv, z₁, z₂, hz => by
    have hcont₂ : Continuous fun s : ℝ ↦ (z₁, s) := continuous_const.prodMk continuous_id
    have hev : (fun s : ℝ ↦
        (opEval₂ G T p₁ p₂ B)^[k] (fun x y ↦ c₁ * u x y + c₂ * v x y) z₁ s) =ᶠ[𝓝 z₂]
        fun s : ℝ ↦ c₁ * (opEval₂ G T p₁ p₂ B)^[k] u z₁ s +
          c₂ * (opEval₂ G T p₁ p₂ B)^[k] v z₁ s := by
      filter_upwards [(hS_open.preimage hcont₂).mem_nhds hz] with s hs
      exact iter_opEval₂_linear G T p₁ p₂ hS_open hS_ne B c₁ c₂ k hu hv hs
    have hku := contDiffOn_iter_opEval₂ G T p₁ p₂ hS_open hS_ne B k hu
    have hkv := contDiffOn_iter_opEval₂ G T p₁ p₂ hS_open hS_ne B k hv
    have h1 : ContDiffAt ℝ B.length
        (fun s : ℝ ↦ c₁ * (opEval₂ G T p₁ p₂ B)^[k] u z₁ s) z₂ :=
      (contDiffAt_const.mul ((hku.contDiffAt (hS_open.mem_nhds hz)).comp z₂
        (contDiffAt_const.prodMk contDiffAt_id))).of_le (WithTop.coe_le_coe.mpr le_top)
    have h2 : ContDiffAt ℝ B.length
        (fun s : ℝ ↦ c₂ * (opEval₂ G T p₁ p₂ B)^[k] v z₁ s) z₂ :=
      (contDiffAt_const.mul ((hkv.contDiffAt (hS_open.mem_nhds hz)).comp z₂
        (contDiffAt_const.prodMk contDiffAt_id))).of_le (WithTop.coe_le_coe.mpr le_top)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', opEval₂_def, opEval₂_def, opEval₂_def,
      LOp.eval_congr_nhds G T p₁ p₂ B hev, LOp.eval_add_fun G T p₁ p₂ B h1 h2,
      LOp.eval_const_mul_fun, LOp.eval_const_mul_fun]

private theorem sum_map_mul_sub {α : Type*} (D : ℂ) (f g : α → ℂ) :
    ∀ l : List α,
      (l.map fun x ↦ D * (f x - g x)).sum = D * ((l.map f).sum - (l.map g).sum)
  | [] => by simp
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, sum_map_mul_sub D f g xs]
    ring

/-- Analytic evaluation of `slepianPolyComm` on the off-diagonal locus
`{p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1² - p.2² ≠ 0}`. -/
theorem eval_slepianPolyComm (G p₁ p₂ : ℂ) {T : ℝ} (hT : 0 ≤ T) (n ν₀ : ℕ) (useNext : Bool)
    (hν₀ : ν₀ = if useNext then n + 1 else n) (s : ℤ) (dDenom : SPoly)
    (hd : SPoly.eval G (T : ℂ) p₁ p₂ dDenom ≠ 0) (P : BivMod) (terms : List SlepianPolyTerm)
    {K : ℝ → ℝ → ℂ}
    (hK_diff : ∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 → (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0 →
      K z₁ z₂ = (s : ℂ) * slepianKernel ν₀ T z₁ z₂ +
        (SPoly.eval G (T : ℂ) p₁ p₂ dDenom)⁻¹ *
          BivMod.eval G (T : ℂ) p₁ p₂ (slepianEigenfn n T) (slepianEigenfn (n + 1) T) P z₁ z₂)
    {z₁ z₂ : ℝ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0) (hdiff : (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0) :
    BivMod.eval G (T : ℂ) p₁ p₂ (slepianEigenfn n T) (slepianEigenfn (n + 1) T)
        (slepianPolyComm n ν₀ useNext s dDenom P terms) z₁ z₂ =
      SPoly.eval G (T : ℂ) p₁ p₂ dDenom *
        (slepianPolyDiffOp G (T : ℂ) p₁ p₂ terms (fun t ↦ K t z₂) z₁ -
          slepianPolyDiffOp G (T : ℂ) p₁ p₂ terms (fun t ↦ K z₁ t) z₂) := by
  let f₀ : ℝ → ℂ := slepianEigenfn n T
  let f₁ : ℝ → ℂ := slepianEigenfn (n + 1) T
  let D : ℂ := SPoly.eval G (T : ℂ) p₁ p₂ dDenom
  let S_diff : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ (p.1 : ℂ) ^ 2 - (p.2 : ℂ) ^ 2 ≠ 0}
  have hS_open : IsOpen S_diff :=
    (isOpen_ne.preimage continuous_fst).inter ((isOpen_ne.preimage continuous_snd).inter
      (isOpen_ne.preimage (((Complex.continuous_ofReal.comp continuous_fst).pow 2).sub
        ((Complex.continuous_ofReal.comp continuous_snd).pow 2))))
  have hS_sub : S_diff ⊆ ({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ) := fun _ hp ↦ ⟨hp.1, hp.2.1⟩
  have hS_ne : ∀ p ∈ S_diff, p.1 ≠ 0 ∧ p.2 ≠ 0 := fun _ hp ↦ ⟨hp.1, hp.2.1⟩
  have hf₀_cd : ContDiffOn ℝ ∞ f₀ {0}ᶜ := contDiffOn_slepianEigenfn_right n hT
  have hf₁_cd : ContDiffOn ℝ ∞ f₁ {0}ᶜ := contDiffOn_slepianEigenfn_right (n + 1) hT
  have hK₀_cd : ContDiffOn ℝ ∞ (Function.uncurry (slepianKernel ν₀ T)) S_diff :=
    (slepianKernel_smooth ν₀ hT).mono hS_sub
  have hP_cd : ContDiffOn ℝ ∞ (Function.uncurry (BivMod.eval G (T : ℂ) p₁ p₂ f₀ f₁ P)) S_diff :=
    (contDiffOn_bivMod_eval G (T : ℂ) p₁ p₂ hf₀_cd hf₁_cd P).mono hS_sub
  have hK_cd : ContDiffOn ℝ ∞ (Function.uncurry K) S_diff :=
    (((contDiffOn_const (c := (s : ℂ))).mul hK₀_cd).add
      ((contDiffOn_const (c := D⁻¹)).mul hP_cd)).congr fun p hp ↦ by
        simp only [Function.uncurry]
        exact hK_diff p.1 p.2 hp.1 hp.2.1 hp.2.2
  have hf₀_der : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₀ (((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₀ z - (T : ℂ) * f₁ z) z :=
    fun z hz ↦ hasDerivAt_slepianEigenfn_z n hT hz
  have hf₁_der : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt f₁ (-((2 * (n : ℂ) + 1) / (2 * (z : ℂ))) * f₁ z + (T : ℂ) * f₀ z) z := by
    intro z hz
    refine (hasDerivAt_slepianEigenfn_z_sub (by omega : 1 ≤ n + 1) hT hz).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
  have hK₁_cd : ContDiffAt ℝ ∞ (fun t ↦ K t z₂) z₁ :=
    (hK_cd.contDiffAt (hS_open.mem_nhds ⟨hz₁, hz₂, hdiff⟩)).comp z₁
      (contDiffAt_id.prodMk contDiffAt_const)
  have hK₂_cd : ContDiffAt ℝ ∞ (fun t ↦ K z₁ t) z₂ :=
    (hK_cd.contDiffAt (hS_open.mem_nhds ⟨hz₁, hz₂, hdiff⟩)).comp z₂
      (contDiffAt_const.prodMk contDiffAt_id)
  have hterm : ∀ t ∈ terms,
      BivMod.eval G (T : ℂ) p₁ p₂ f₀ f₁ (slepianPolyCommTerm n ν₀ useNext s dDenom P t) z₁ z₂ =
        D * (SPoly.eval G (T : ℂ) p₁ p₂ t.1 *
          ((fun v x ↦ 4 * slepianDiffOp G (T : ℂ) t.2.1 v x)^[t.2.2] (fun x ↦ K x z₂) z₁ -
           (fun v x ↦ 4 * slepianDiffOp G (T : ℂ) t.2.1 v x)^[t.2.2] (fun x ↦ K z₁ x) z₂)) := by
    rintro ⟨c, μ, j⟩ _
    dsimp only [slepianPolyCommTerm]
    rw [BivMod.eval_smul₁ G (T : ℂ) p₁ p₂ hz₁ z₂, BivMod.eval_add, BivMod.eval_scale,
      BivMod.eval_smul₁ G (T : ℂ) p₁ p₂ hz₁ z₂, BivMod.eval_sub,
      BivMod.eval_applyOp₁Pow G (T : ℂ) p₁ p₂ n hf₀_der hf₁_der _ j P hz₁ z₂,
      BivMod.eval_applyOp₂Pow G (T : ℂ) p₁ p₂ n hf₀_der hf₁_der _ j P z₁ hz₂,
      LPoly.eval_ofSPoly, LPoly.eval_ofSPoly, zpow_zero, one_mul, one_mul]
    have hK₀_base : ∀ p ∈ S_diff,
        opEval₁ G (T : ℂ) p₁ p₂ (LOp.slepian4 μ) (slepianKernel ν₀ T) p.1 p.2 -
          opEval₂ G (T : ℂ) p₁ p₂ (LOp.slepian4 μ) (slepianKernel ν₀ T) p.1 p.2 =
          BivMod.eval G (T : ℂ) p₁ p₂ f₀ f₁ (BivMod.slepianCommBase ν₀ μ useNext) p.1 p.2 := by
      intro p hp
      subst hν₀
      exact slepianCommBase_spec G p₁ p₂ hT n μ useNext hp.1 hp.2.1 hp.2.2
    have hcomm_K₀ := BivMod.eval_commPow4 G (T : ℂ) p₁ p₂ n ν₀ μ useNext hf₀_der hf₁_der
      hS_open hS_ne hK₀_cd hK₀_base j ⟨hz₁, hz₂, hdiff⟩
    rw [hcomm_K₀]
    have hlin₁ :
        (fun v x ↦ LOp.eval G (T : ℂ) p₁ p₂ (LOp.slepian4 μ) v x)^[j] (fun x ↦ K x z₂) z₁ =
          (s : ℂ) * (fun v x ↦ LOp.eval G (T : ℂ) p₁ p₂ (LOp.slepian4 μ) v x)^[j]
            (fun x ↦ slepianKernel ν₀ T x z₂) z₁ +
          D⁻¹ * (fun v x ↦ LOp.eval G (T : ℂ) p₁ p₂ (LOp.slepian4 μ) v x)^[j]
            (fun x ↦ BivMod.eval G (T : ℂ) p₁ p₂ f₀ f₁ P x z₂) z₁ := by
      rw [iter_opEval₁_eq, iter_opEval₁_eq, iter_opEval₁_eq]
      rw [iter_opEval₁_congr G (T : ℂ) p₁ p₂ hS_open (LOp.slepian4 μ) j
        (v := fun x y ↦ (s : ℂ) * slepianKernel ν₀ T x y +
          D⁻¹ * BivMod.eval G (T : ℂ) p₁ p₂ f₀ f₁ P x y)
        (fun p hp ↦ hK_diff p.1 p.2 hp.1 hp.2.1 hp.2.2) ⟨hz₁, hz₂, hdiff⟩]
      exact iter_opEval₁_linear G (T : ℂ) p₁ p₂ hS_open hS_ne (LOp.slepian4 μ) (s : ℂ) D⁻¹ j
        hK₀_cd hP_cd ⟨hz₁, hz₂, hdiff⟩
    have hlin₂ :
        (fun v x ↦ LOp.eval G (T : ℂ) p₁ p₂ (LOp.slepian4 μ) v x)^[j] (fun x ↦ K z₁ x) z₂ =
          (s : ℂ) * (fun v x ↦ LOp.eval G (T : ℂ) p₁ p₂ (LOp.slepian4 μ) v x)^[j]
            (fun x ↦ slepianKernel ν₀ T z₁ x) z₂ +
          D⁻¹ * (fun v x ↦ LOp.eval G (T : ℂ) p₁ p₂ (LOp.slepian4 μ) v x)^[j]
            (fun x ↦ BivMod.eval G (T : ℂ) p₁ p₂ f₀ f₁ P z₁ x) z₂ := by
      rw [iter_opEval₂_eq, iter_opEval₂_eq, iter_opEval₂_eq]
      rw [iter_opEval₂_congr G (T : ℂ) p₁ p₂ hS_open (LOp.slepian4 μ) j
        (v := fun x y ↦ (s : ℂ) * slepianKernel ν₀ T x y +
          D⁻¹ * BivMod.eval G (T : ℂ) p₁ p₂ f₀ f₁ P x y)
        (fun p hp ↦ hK_diff p.1 p.2 hp.1 hp.2.1 hp.2.2) ⟨hz₁, hz₂, hdiff⟩]
      exact iter_opEval₂_linear G (T : ℂ) p₁ p₂ hS_open hS_ne (LOp.slepian4 μ) (s : ℂ) D⁻¹ j
        hK₀_cd hP_cd ⟨hz₁, hz₂, hdiff⟩
    rw [← eval_slepian4_pow_eq G (T : ℂ) p₁ p₂ μ j hz₁
        (hK₁_cd.of_le (WithTop.coe_le_coe.mpr le_top)),
      ← eval_slepian4_pow_eq G (T : ℂ) p₁ p₂ μ j hz₂
        (hK₂_cd.of_le (WithTop.coe_le_coe.mpr le_top)),
      hlin₁, hlin₂]
    have hD_inv : D * D⁻¹ = 1 := mul_inv_cancel₀ hd
    linear_combination
      -(SPoly.eval G (T : ℂ) p₁ p₂ c *
        ((fun v x ↦ LOp.eval G (T : ℂ) p₁ p₂ (LOp.slepian4 μ) v x)^[j]
          (fun x ↦ BivMod.eval G (T : ℂ) p₁ p₂ f₀ f₁ P x z₂) z₁ -
         (fun v x ↦ LOp.eval G (T : ℂ) p₁ p₂ (LOp.slepian4 μ) v x)^[j]
          (fun x ↦ BivMod.eval G (T : ℂ) p₁ p₂ f₀ f₁ P z₁ x) z₂)) * hD_inv
  dsimp only [slepianPolyComm, slepianPolyDiffOp]
  rw [BivMod.eval_foldl_add, BivMod.eval_zero, zero_add, List.map_map]
  have hsum : (terms.map ((fun b ↦ BivMod.eval G (T : ℂ) p₁ p₂ f₀ f₁ b z₁ z₂) ∘
      slepianPolyCommTerm n ν₀ useNext s dDenom P)).sum =
      (terms.map fun t : SlepianPolyTerm ↦
        D * (SPoly.eval G (T : ℂ) p₁ p₂ t.1 *
          (fun v x ↦ 4 * slepianDiffOp G (T : ℂ) t.2.1 v x)^[t.2.2] (fun x ↦ K x z₂) z₁ -
         SPoly.eval G (T : ℂ) p₁ p₂ t.1 *
          (fun v x ↦ 4 * slepianDiffOp G (T : ℂ) t.2.1 v x)^[t.2.2] (fun x ↦ K z₁ x) z₂)).sum := by
    refine congrArg List.sum (List.map_congr_left fun t ht ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [hterm t ht, mul_sub]
  rw [hsum, sum_map_mul_sub]

private theorem contDiffOn_iteratedDeriv_left {U s : Set ℝ} (hU : IsOpen U) :
    ∀ (k : ℕ) {F : ℝ × ℝ → ℂ},
      ContDiffOn ℝ ∞ F (U ×ˢ s) →
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun x ↦ F (x, p.2)) p.1) (U ×ˢ s)
  | 0, _, hF => hF
  | k + 1, F, hF => by
    let F₁ : ℝ × ℝ → ℂ := fun p ↦ deriv (fun y ↦ F (y, p.2)) p.1
    have hF₁ : ContDiffOn ℝ ∞ F₁ (U ×ˢ s) :=
      (hF.fderiv_left (f := fun x y ↦ F (x, y)) hU (n := ∞)).clm_apply
        (contDiffOn_const (c := (1 : ℝ)))
    exact (contDiffOn_iteratedDeriv_left hU k hF₁).congr fun p _ ↦ by
      dsimp [F₁]; rw [← iteratedDeriv_succ']

private theorem contDiffOn_iteratedDeriv_right {U V : Set ℝ} (hV : IsOpen V) (k : ℕ)
    {F : ℝ × ℝ → ℂ} (hF : ContDiffOn ℝ ∞ F (U ×ˢ V)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun y ↦ F (p.1, y)) p.2) (U ×ˢ V) := by
  let G : ℝ × ℝ → ℂ := fun q ↦ F (q.2, q.1)
  have hswap : ContDiff ℝ ∞ (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    contDiff_snd.prodMk contDiff_fst
  have hG : ContDiffOn ℝ ∞ G (V ×ˢ U) :=
    hF.comp hswap.contDiffOn fun p hp ↦ ⟨hp.2, hp.1⟩
  exact (contDiffOn_iteratedDeriv_left hV k hG).comp hswap.contDiffOn fun p hp ↦ ⟨hp.2, hp.1⟩

private theorem continuousOn_divOpEval_fst (G : ℂ) (m : ℕ) {a : ℕ → ℝ → ℂ}
    (ha : ∀ k ≤ m, ContDiffOn ℝ ∞ (a k) {0}ᶜ) {K : ℝ → ℝ → ℂ}
    (hK_cd : ContDiffOn ℝ ∞ (Function.uncurry K) (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ LOp.divOpEval G a m (fun t ↦ K t p.2) p.1)
      (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := by
  have hne : IsOpen ({0}ᶜ : Set ℝ) := isOpen_ne
  have hcd : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ LOp.divOpEval G a m (fun t ↦ K t p.2) p.1)
      (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := by
    have hsum : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range (m + 1),
        iteratedDeriv k (fun t : ℝ ↦ ((t : ℂ) ^ 2 - G ^ 2) ^ k * a k t *
          iteratedDeriv k (fun x ↦ K x p.2) t) p.1)
        (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := by
      refine ContDiffOn.sum fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpoly : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ ((p.1 : ℂ) ^ 2 - G ^ 2) ^ k)
          (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) :=
        (((Complex.ofRealCLM.contDiff.comp contDiff_fst).pow 2).sub contDiff_const).pow k
          |>.contDiffOn
      have ha_k : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ a k p.1) (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) :=
        (ha k hkm).comp contDiffOn_fst fun _ hp ↦ hp.1
      exact contDiffOn_iteratedDeriv_left hne k
        ((hpoly.mul ha_k).mul (contDiffOn_iteratedDeriv_left hne k hK_cd))
    exact hsum.congr fun p _ ↦ LOp.divOpEval_def G a m (fun t ↦ K t p.2) p.1
  exact hcd.continuousOn

private theorem continuousOn_divOpEval_snd (G : ℂ) (m : ℕ) {a : ℕ → ℝ → ℂ}
    (ha : ∀ k ≤ m, ContDiffOn ℝ ∞ (a k) {0}ᶜ) {K : ℝ → ℝ → ℂ}
    (hK_cd : ContDiffOn ℝ ∞ (Function.uncurry K) (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ LOp.divOpEval G a m (fun s ↦ K p.1 s) p.2)
      (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := by
  have hne : IsOpen ({0}ᶜ : Set ℝ) := isOpen_ne
  have hcd : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ LOp.divOpEval G a m (fun s ↦ K p.1 s) p.2)
      (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := by
    have hsum : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ ∑ k ∈ Finset.range (m + 1),
        iteratedDeriv k (fun s : ℝ ↦ ((s : ℂ) ^ 2 - G ^ 2) ^ k * a k s *
          iteratedDeriv k (fun y ↦ K p.1 y) s) p.2)
        (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := by
      refine ContDiffOn.sum fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpoly : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ ((p.2 : ℂ) ^ 2 - G ^ 2) ^ k)
          (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) :=
        (((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow 2).sub contDiff_const).pow k
          |>.contDiffOn
      have ha_k : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ a k p.2) (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) :=
        (ha k hkm).comp contDiffOn_snd fun _ hp ↦ hp.2
      exact contDiffOn_iteratedDeriv_right hne k
        ((hpoly.mul ha_k).mul (contDiffOn_iteratedDeriv_right hne k hK_cd))
    exact hsum.congr fun p _ ↦ LOp.divOpEval_def G a m (fun s ↦ K p.1 s) p.2
  exact hcd.continuousOn

/-- Pointwise divergence-operator symmetry on ALL of `{0}ᶜ × {0}ᶜ` derived from a vanishing
`slepianPolyComm` commutator via diagonal continuity extension. -/
theorem divOpEval_commutes_of_slepianPolyComm (G p₁ p₂ : ℂ) {T : ℝ} (hT : 0 ≤ T)
    (n ν₀ : ℕ) (useNext : Bool) (hν₀ : ν₀ = if useNext then n + 1 else n)
    (s : ℤ) (dDenom : SPoly) (hd : SPoly.eval G (T : ℂ) p₁ p₂ dDenom ≠ 0)
    (P : BivMod) (terms : List SlepianPolyTerm)
    (hcomm : slepianPolyComm n ν₀ useNext s dDenom P terms = BivMod.zero)
    {K : ℝ → ℝ → ℂ}
    (hK_cd : ContDiffOn ℝ ∞ (Function.uncurry K) (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)))
    (hK_diff : ∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 → (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0 →
      K z₁ z₂ = (s : ℂ) * slepianKernel ν₀ T z₁ z₂ +
        (SPoly.eval G (T : ℂ) p₁ p₂ dDenom)⁻¹ *
          BivMod.eval G (T : ℂ) p₁ p₂ (slepianEigenfn n T) (slepianEigenfn (n + 1) T) P z₁ z₂)
    (m : ℕ) (coeffs : List LPoly) (hlen : coeffs.length = m + 1)
    (C_op : ℂ) (hC_op : C_op ≠ 0) (hdiv : LOp.divOpScaled coeffs = slepianPolyToLOp terms)
    (a : ℕ → ℝ → ℂ) (ha_cd : ∀ k ≤ m, ContDiffOn ℝ ∞ (a k) {0}ᶜ)
    (ha_eq : ∀ k ≤ m, ∀ t : ℝ, t ≠ 0 →
      LPoly.eval G (T : ℂ) p₁ p₂ (t : ℂ) (coeffs.getD k LPoly.zero) =
        C_op * (4 : ℂ) ^ (m - k) * a k t) :
    ∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 →
      LOp.divOpEval G a m (fun t ↦ K t z₂) z₁ =
        LOp.divOpEval G a m (fun t ↦ K z₁ t) z₂ := by
  intro z₁ z₂ hz₁ hz₂
  have hS_open : IsOpen (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := isOpen_ne.prod isOpen_ne
  have hz_mem : (z₁, z₂) ∈ ({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ) := ⟨hz₁, hz₂⟩
  have h1_cd := continuousOn_divOpEval_fst G m ha_cd hK_cd
  have h2_cd := continuousOn_divOpEval_snd G m ha_cd hK_cd
  have hid₁ : ContinuousAt (fun t : ℝ ↦ (t, z₂)) z₁ := continuousAt_id.prodMk continuousAt_const
  have h1_c : ContinuousAt (fun t ↦ LOp.divOpEval G a m (fun x ↦ K x z₂) t) z₁ :=
    (h1_cd.continuousAt (x := (z₁, z₂)) (hS_open.mem_nhds hz_mem)).comp
      (f := fun t : ℝ ↦ (t, z₂)) hid₁
  have h2_c : ContinuousAt (fun t ↦ LOp.divOpEval G a m (fun s ↦ K t s) z₂) z₁ :=
    (h2_cd.continuousAt (x := (z₁, z₂)) (hS_open.mem_nhds hz_mem)).comp
      (f := fun t : ℝ ↦ (t, z₂)) hid₁
  let V : Set ℝ := ({0, z₂, -z₂} \ {z₁} : Set ℝ)ᶜ
  have hV_fin : ({0, z₂, -z₂} \ {z₁} : Set ℝ).Finite :=
    (((Set.finite_singleton (-z₂)).insert z₂).insert 0).subset Set.sdiff_subset
  have hV_open : IsOpen V := hV_fin.isClosed.isOpen_compl
  have hz₁V : z₁ ∈ V := by simp [V]
  have heq_nhds : ∀ᶠ t in 𝓝[≠] z₁,
      LOp.divOpEval G a m (fun x ↦ K x z₂) t = LOp.divOpEval G a m (fun s ↦ K t s) z₂ := by
    have hmem : V ∩ {z₁}ᶜ ∈ 𝓝[≠] z₁ :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (hV_open.mem_nhds hz₁V)) self_mem_nhdsWithin
    filter_upwards [hmem] with t ⟨htV, htz₁⟩
    have hnot : t ∉ ({0, z₂, -z₂} : Set ℝ) := fun hm ↦ htV ⟨hm, htz₁⟩
    have ht0 : t ≠ 0 := fun h ↦ hnot (by simp [h])
    have htz2 : t ≠ z₂ := fun h ↦ hnot (by simp [h])
    have htmz2 : t ≠ -z₂ := fun h ↦ hnot (by simp [h])
    have hdiff : (t : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0 := by
      intro hsq
      have hR : t ^ 2 - z₂ ^ 2 = 0 := Complex.ofReal_injective (by push_cast; exact hsq)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hR) with h | h
      · exact htz2 h
      · exact htmz2 h
    have hev_comm := eval_slepianPolyComm G p₁ p₂ hT n ν₀ useNext hν₀ s dDenom hd P terms
      hK_diff ht0 hz₂ hdiff
    rw [hcomm, BivMod.eval_zero] at hev_comm
    have hpoly_eq : slepianPolyDiffOp G (T : ℂ) p₁ p₂ terms (fun x ↦ K x z₂) t =
        slepianPolyDiffOp G (T : ℂ) p₁ p₂ terms (fun s ↦ K t s) z₂ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hev_comm.symm).resolve_left hd)
    have ht_mem : (t, z₂) ∈ ({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ) := ⟨ht0, hz₂⟩
    have ht_cd : ContDiffAt ℝ ∞ (fun x ↦ K x z₂) t :=
      (hK_cd.contDiffAt (hS_open.mem_nhds ht_mem)).comp t
        (contDiffAt_id.prodMk contDiffAt_const)
    have hz₂_cd : ContDiffAt ℝ ∞ (fun s ↦ K t s) z₂ :=
      (hK_cd.contDiffAt (hS_open.mem_nhds ht_mem)).comp z₂
        (contDiffAt_const.prodMk contDiffAt_id)
    rw [← divOpEval_eq_slepianPolyDiffOp G (T : ℂ) p₁ p₂ m coeffs hlen C_op terms hdiv a ha_eq
        ht0 ht_cd,
      ← divOpEval_eq_slepianPolyDiffOp G (T : ℂ) p₁ p₂ m coeffs hlen C_op terms hdiv a ha_eq
        hz₂ hz₂_cd] at hpoly_eq
    have h4m : C_op * (4 : ℂ) ^ m ≠ 0 := mul_ne_zero hC_op (pow_ne_zero m (by norm_num))
    exact mul_left_cancel₀ h4m hpoly_eq
  exact tendsto_nhds_unique_of_eventuallyEq h1_c.continuousWithinAt h2_c.continuousWithinAt heq_nhds

/-- Master split-kernel polynomial commutation specification for Section 5 Examples 1–4:
delivers (1) pointwise divergence-operator symmetry on `{0}ᶜ × {0}ᶜ`, (2) the polynomial-in-`𝔸_ν`
identity on `{0}ᶜ`, and (3) pointwise + `L²([-G, G], dz)` integral-operator commutation on the
dense domain `smoothVanishingNearZeroLpSet G`. -/
theorem slepianPolyComm_spec {G : ℝ} (hG : 0 < G) {T : ℝ} (hT : 0 ≤ T) (p₁ p₂ : ℂ)
    (n ν₀ : ℕ) (useNext : Bool) (hν₀ : ν₀ = if useNext then n + 1 else n)
    (s : ℤ) (dDenom : SPoly) (hd : SPoly.eval (G : ℂ) (T : ℂ) p₁ p₂ dDenom ≠ 0)
    (P : BivMod) (terms : List SlepianPolyTerm)
    (hcomm : slepianPolyComm n ν₀ useNext s dDenom P terms = BivMod.zero)
    {K : ℝ → ℝ → ℂ} (hK_cont : Continuous (Function.uncurry K))
    (hK_cd : ContDiffOn ℝ ∞ (Function.uncurry K) (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)))
    (hK_diff : ∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 → (z₁ : ℂ) ^ 2 - (z₂ : ℂ) ^ 2 ≠ 0 →
      K z₁ z₂ = (s : ℂ) * slepianKernel ν₀ T z₁ z₂ +
        (SPoly.eval (G : ℂ) (T : ℂ) p₁ p₂ dDenom)⁻¹ *
          BivMod.eval (G : ℂ) (T : ℂ) p₁ p₂ (slepianEigenfn n T)
            (slepianEigenfn (n + 1) T) P z₁ z₂)
    (m : ℕ) (coeffs : List LPoly) (hlen : coeffs.length = m + 1)
    (C_op : ℤ) (hC_op : (C_op : ℂ) ≠ 0) (hdiv : LOp.divOpScaled coeffs = slepianPolyToLOp terms)
    (a : ℕ → ℝ → ℂ) (ha_cd : ∀ k ≤ m, ContDiffOn ℝ ∞ (a k) {0}ᶜ)
    (ha_eq : ∀ k ≤ m, ∀ t : ℝ, t ≠ 0 →
      LPoly.eval (G : ℂ) (T : ℂ) p₁ p₂ (t : ℂ) (coeffs.getD k LPoly.zero) =
        (C_op : ℂ) * (4 : ℂ) ^ (m - k) * a k t) :
    (∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 →
      LOp.divOpEval (G : ℂ) a m (fun t ↦ K t z₂) z₁ =
        LOp.divOpEval (G : ℂ) a m (fun t ↦ K z₁ t) z₂) ∧
    (∀ (u : ℝ → ℂ) (z : ℝ), z ≠ 0 → ContDiffAt ℝ ∞ u z →
      (C_op : ℂ) * (4 : ℂ) ^ m * LOp.divOpEval (G : ℂ) a m u z =
        slepianPolyDiffOp (G : ℂ) (T : ℂ) p₁ p₂ terms u z) ∧
    (∀ (u : ℝ → ℂ), ContDiff ℝ ∞ u → VanishesNearZero u →
      (∀ z₁ : ℝ, z₁ ≠ 0 →
        LOp.divOpEval (G : ℂ) a m (integralOpFun K G u) z₁ =
          integralOpFun K G (LOp.divOpEval (G : ℂ) a m u) z₁) ∧
      (∃ (hPu : MemLp (LOp.divOpEval (G : ℂ) a m u) 2 (intervalMeasure G))
         (hPTu : MemLp (LOp.divOpEval (G : ℂ) a m (integralOpFun K G u)) 2 (intervalMeasure G)),
         hPTu.toLp (LOp.divOpEval (G : ℂ) a m (integralOpFun K G u)) =
           integralOpOnIcc K hK_cont G (hPu.toLp (LOp.divOpEval (G : ℂ) a m u)))) := by
  have hsymm := divOpEval_commutes_of_slepianPolyComm (G : ℂ) p₁ p₂ hT n ν₀ useNext hν₀ s dDenom
    hd P terms hcomm hK_cd hK_diff m coeffs hlen (C_op : ℂ) hC_op hdiv a ha_cd ha_eq
  refine ⟨hsymm, fun u z hz hu ↦ ?_, fun u hu hu_van ↦ ?_⟩
  · exact divOpEval_eq_slepianPolyDiffOp (G : ℂ) (T : ℂ) p₁ p₂ m coeffs hlen (C_op : ℂ) terms
      hdiv a ha_eq hz hu
  · refine ⟨fun z₁ hz₁ ↦ divOpEval_integralOpFun_commutes_of_vanishesNearZero hG hK_cont hK_cd m
      ha_cd hsymm hu hu_van hz₁, ?_⟩
    have hPu := memLp_divOpEval_of_vanishesNearZero G m ha_cd hu hu_van
    have hPTu := memLp_divOpEval_integralOpFun_of_vanishesNearZero hG hK_cont hK_cd m ha_cd hsymm hu
      hu_van
    exact ⟨hPu, hPTu, divOpEval_integralOp_commutes_of_vanishesNearZero hG hK_cont hK_cd m ha_cd
      hsymm hu hu_van hPu hPTu⟩

/-! ### 4. Reduced-Eigenfunction Integral Kernel Smoothness and Continuity -/

/-- Continuity on `ℝ × ℝ` and `C^∞` smoothness on `{0}ᶜ × {0}ᶜ` for bivariate integral kernels
`K(z₁, z₂) = ∫₀ᵀ φ(x, z₁) φ(x, z₂) dx` whose eigenfunctions factor as
`φ(x, z) = √x · z^{1/2} · R(x, z)` with `R` smooth on `[[0, T]] × ℝ`. -/
theorem contDiffOn_bivEigenfnKernel {T : ℝ} (hT : 0 ≤ T) {φ R K : ℝ → ℝ → ℂ}
    (hφ : ∀ x ∈ Set.Ioc 0 T, ∀ z : ℝ,
      φ x z = (Real.sqrt x : ℂ) * ((z : ℂ) ^ (1 / 2 : ℂ)) * R x z)
    (hR : ContDiffOn ℝ ∞ (Function.uncurry R) (Set.uIcc 0 T ×ˢ Set.univ))
    (hK : ∀ z₁ z₂ : ℝ, K z₁ z₂ = ∫ x in (0 : ℝ)..T, φ x z₁ * φ x z₂) :
    Continuous (Function.uncurry K) ∧
      ContDiffOn ℝ ∞ (Function.uncurry K) (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := by
  let Gfn : (ℝ × ℝ) → ℝ → ℂ := fun p x ↦ (x : ℂ) * R x p.1 * R x p.2
  have hG_cd : ContDiffOn ℝ ∞ (Function.uncurry Gfn) (Set.univ ×ˢ Set.uIcc 0 T) := by
    have h1 : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ (q.2 : ℂ))
        (Set.univ ×ˢ Set.uIcc 0 T) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_snd).contDiffOn
    have h2 : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ R q.2 q.1.1)
        (Set.univ ×ˢ Set.uIcc 0 T) :=
      hR.comp (contDiff_snd.prodMk (contDiff_fst.comp contDiff_fst)).contDiffOn
        fun q hq ↦ ⟨hq.2, Set.mem_univ _⟩
    have h3 : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × ℝ ↦ R q.2 q.1.2)
        (Set.univ ×ˢ Set.uIcc 0 T) :=
      hR.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contDiffOn
        fun q hq ↦ ⟨hq.2, Set.mem_univ _⟩
    exact (h1.mul h2).mul h3
  have hI_cd : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ ∫ x in (0 : ℝ)..T, Gfn p x) :=
    contDiffOn_univ.mp (hG_cd.parametric_intervalIntegral isOpen_univ)
  have hK_eq : Function.uncurry K = fun p : ℝ × ℝ ↦
      ((p.1 : ℂ) ^ (1 / 2 : ℂ) * ((p.2 : ℂ) ^ (1 / 2 : ℂ))) *
        ∫ x in (0 : ℝ)..T, Gfn p x := by
    ext p
    dsimp only [Function.uncurry]
    rw [hK p.1 p.2, intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
      ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hsq : (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) = (x : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hx.1.le
    rw [hφ x hx p.1, hφ x hx p.2]
    dsimp only [Gfn]
    linear_combination (R x p.1 * R x p.2 *
      ((p.1 : ℂ) ^ (1 / 2 : ℂ) * ((p.2 : ℂ) ^ (1 / 2 : ℂ)))) * hsq
  have hcp₁_cont : Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (1 / 2 : ℂ) :=
    (Complex.continuous_ofReal_cpow_const (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re)).comp
      continuous_fst
  have hcp₂_cont : Continuous fun p : ℝ × ℝ ↦ (p.2 : ℂ) ^ (1 / 2 : ℂ) :=
    (Complex.continuous_ofReal_cpow_const (by norm_num : (0 : ℝ) < (1 / 2 : ℂ).re)).comp
      continuous_snd
  have hcp₁_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (1 / 2 : ℂ))
      (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) :=
    contDiffOn_ofReal_cpow_half.comp contDiffOn_fst fun _ hp ↦ hp.1
  have hcp₂_cd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (p.2 : ℂ) ^ (1 / 2 : ℂ))
      (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) :=
    contDiffOn_ofReal_cpow_half.comp contDiffOn_snd fun _ hp ↦ hp.2
  rw [hK_eq]
  exact ⟨(hcp₁_cont.mul hcp₂_cont).mul hI_cd.continuous,
    (hcp₁_cd.mul hcp₂_cd).mul hI_cd.contDiffOn⟩

end Papers.arxiv_2107_00688
