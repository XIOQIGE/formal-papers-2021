module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Li, "A continuous version of
   multiple zeta functions and multiple zeta values", arXiv:2111.15062,
   https://arxiv.org/abs/2111.15062, DOI: https://doi.org/10.5802/crmath.440. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Pi

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Continuous Multiple Zeta Functions: Foundations and Convergence

This module formalizes the foundational definitions, absolute convergence, holomorphicity on the
convergence region, and depth-$1$ evaluation of Jiangtao Li's continuous multiple zeta functions
(`arXiv:2111.15062v2`, `main.tex`):

$$
\zeta^{\mathcal{C}}(s_1, \dots, s_r)
  = \int_{[1, +\infty)^r} \frac{dx_1 \cdots dx_r}
    {x_1^{s_1}(x_1 + x_2)^{s_2} \cdots (x_1 + \cdots + x_r)^{s_r}}.
$$

## Main declarations

- `Papers.arxiv_2111_15062.cmzvDomain`, `Papers.arxiv_2111_15062.shiftedCmzvDomain`,
  `Papers.arxiv_2111_15062.cmzvConvRegion`, `Papers.arxiv_2111_15062.cmzvRealConvRegion`:
  integration domains $[1, +\infty)^r$ and $\prod_j [m_j, +\infty)$ and the convergence regions
  $\mathrm{Re}(s_i + \dots + s_r) > r - i + 1$.
- `Papers.arxiv_2111_15062.cmzvIntegrand`, `Papers.arxiv_2111_15062.cmzvRealParamIntegrand`,
  `Papers.arxiv_2111_15062.cmzvRealIntegrand`, `Papers.arxiv_2111_15062.contMZV`,
  `Papers.arxiv_2111_15062.contMZVReal`, `Papers.arxiv_2111_15062.shiftedContMZVReal`,
  `Papers.arxiv_2111_15062.contMZVList`: integrands and complex/real continuous multiple zeta
  values (including shifted versions).
- `Papers.arxiv_2111_15062.integrableOn_cmzvIntegrand`,
  `Papers.arxiv_2111_15062.tendsto_integral_Icc_contMZV`,
  `Papers.arxiv_2111_15062.norm_contMZV_le`, `Papers.arxiv_2111_15062.norm_contMZV_Icc_lt`,
  `Papers.arxiv_2111_15062.analyticOnNhd_contMZV`: convergence, exhaustion, explicit bound, and
  holomorphicity on `cmzvConvRegion r`.
- `Papers.arxiv_2111_15062.integral_Ici_add_natCast_pow`,
  `Papers.arxiv_2111_15062.contMZV_singleton`, `Papers.arxiv_2111_15062.contMZVReal_singleton`,
  `Papers.arxiv_2111_15062.contMZVList_singleton_one_add`: depth-$1$ evaluations and
  one-dimensional tail integration helpers.
- `Papers.arxiv_2111_15062.integral_shiftedCmzvDomain_snoc`,
  `Papers.arxiv_2111_15062.integral_shiftedCmzvDomain_cons`: Fubini decomposition lemmas for
  shifted product domains.

## Source correspondence

- `main.tex` (`arXiv:2111.15062v2`, `lines 114–125`, `138–142`):
  `contMZV`, `contMZVReal`, `contMZVList`, `cmzvConvRegion`, `contMZV_singleton`,
  `contMZVReal_singleton`, `contMZVList_singleton_one_add`.
- Proposition `\label{conv}` (`v2 lines 197–223`) & Theorem `\label{cmzv}` (convergence part):
  `integrableOn_cmzvIntegrand`, `tendsto_integral_Icc_contMZV`, `norm_contMZV_le`,
  `norm_contMZV_Icc_lt`, `analyticOnNhd_contMZV`.

## Formalization Notes

In the proof of Proposition `\label{conv}`, `v2 line 214` of `main.tex` writes `<` rather than `≤`
for `|\int f| \le \int |f|`; both the proposition statement and the outer strict bound
`norm_contMZV_Icc_lt` hold (`Papers/arxiv_2111_15062/README.md`).
-/

public section

namespace Papers.arxiv_2111_15062

open Filter MeasureTheory Metric Set Topology

/-! ### 1. Domains, Convergence Regions, and Integrands -/

section Defs

/-- The standard integration domain $[1, +\infty)^r \subseteq \mathbb{R}^r$ of the continuous
multiple zeta function. -/
def cmzvDomain (r : ℕ) : Set (Fin r → ℝ) :=
  Set.univ.pi fun _ ↦ Set.Ici (1 : ℝ)

/-- Definitional characterization of `cmzvDomain`. -/
lemma cmzvDomain_def (r : ℕ) : cmzvDomain r = Set.univ.pi fun _ ↦ Set.Ici (1 : ℝ) := by rfl

@[simp, grind =]
lemma mem_cmzvDomain_iff {r : ℕ} {x : Fin r → ℝ} : x ∈ cmzvDomain r ↔ ∀ j, 1 ≤ x j := by
  rw [cmzvDomain_def, Set.mem_univ_pi]; simp

lemma measurableSet_cmzvDomain (r : ℕ) : MeasurableSet (cmzvDomain r) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici

/-- The shifted integration domain $\prod_{j} [m_j, +\infty) \subseteq \mathbb{R}^r$. -/
def shiftedCmzvDomain {r : ℕ} (m : Fin r → ℝ) : Set (Fin r → ℝ) :=
  Set.univ.pi fun j ↦ Set.Ici (m j)

/-- Definitional characterization of `shiftedCmzvDomain`. -/
lemma shiftedCmzvDomain_def {r : ℕ} (m : Fin r → ℝ) :
    shiftedCmzvDomain m = Set.univ.pi fun j ↦ Set.Ici (m j) := by rfl

@[simp, grind =]
lemma mem_shiftedCmzvDomain_iff {r : ℕ} {m x : Fin r → ℝ} :
    x ∈ shiftedCmzvDomain m ↔ ∀ j, m j ≤ x j := by
  rw [shiftedCmzvDomain_def, Set.mem_univ_pi]; simp

lemma measurableSet_shiftedCmzvDomain {r : ℕ} (m : Fin r → ℝ) :
    MeasurableSet (shiftedCmzvDomain m) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici

lemma cmzvDomain_eq_shiftedCmzvDomain (r : ℕ) :
    cmzvDomain r = shiftedCmzvDomain (fun _ ↦ (1 : ℝ)) := by rfl

/-- The complex convergence domain
$\{s \in \mathbb{C}^r \mid \forall i \in \mathrm{Fin}\,r,\;
\sum_{j \ge i} \mathrm{Re}(s_j) > r - i\}$. -/
def cmzvConvRegion (r : ℕ) : Set (Fin r → ℂ) :=
  {s | ∀ i : Fin r, ((r - i.1 : ℕ) : ℝ) < ∑ j ∈ Finset.Ici i, (s j).re}

/-- Definitional characterization of `cmzvConvRegion`. -/
lemma cmzvConvRegion_def (r : ℕ) :
    cmzvConvRegion r = {s | ∀ i : Fin r, ((r - i.1 : ℕ) : ℝ) < ∑ j ∈ Finset.Ici i, (s j).re} := by
  rfl

@[simp, grind =]
lemma mem_cmzvConvRegion_iff {r : ℕ} {s : Fin r → ℂ} :
    s ∈ cmzvConvRegion r ↔ ∀ i : Fin r, ((r - i.1 : ℕ) : ℝ) < ∑ j ∈ Finset.Ici i, (s j).re := by
  rw [cmzvConvRegion_def]; rfl

lemma isOpen_cmzvConvRegion (r : ℕ) : IsOpen (cmzvConvRegion r) := by
  have heq : cmzvConvRegion r =
      ⋂ i : Fin r, {s : Fin r → ℂ | ((r - i.1 : ℕ) : ℝ) < ∑ j ∈ Finset.Ici i, (s j).re} := by
    ext s; simp [mem_cmzvConvRegion_iff]
  rw [heq]
  refine isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ?_
  fun_prop

/-- The real convergence domain
$\{\sigma \in \mathbb{R}^r \mid \forall i \in \mathrm{Fin}\,r,\;
\sum_{j \ge i} \sigma_j > r - i\}$. -/
def cmzvRealConvRegion (r : ℕ) : Set (Fin r → ℝ) :=
  {σ | ∀ i : Fin r, ((r - i.1 : ℕ) : ℝ) < ∑ j ∈ Finset.Ici i, σ j}

/-- Definitional characterization of `cmzvRealConvRegion`. -/
lemma cmzvRealConvRegion_def (r : ℕ) :
    cmzvRealConvRegion r =
      {σ | ∀ i : Fin r, ((r - i.1 : ℕ) : ℝ) < ∑ j ∈ Finset.Ici i, σ j} := by
  rfl

@[simp, grind =]
lemma mem_cmzvRealConvRegion_iff {r : ℕ} {σ : Fin r → ℝ} :
    σ ∈ cmzvRealConvRegion r ↔
      ∀ i : Fin r, ((r - i.1 : ℕ) : ℝ) < ∑ j ∈ Finset.Ici i, σ j := by
  rw [cmzvRealConvRegion_def]; rfl

lemma cmzvConvRegion_re_mem_real {r : ℕ} {s : Fin r → ℂ} (hs : s ∈ cmzvConvRegion r) :
    (fun j ↦ (s j).re) ∈ cmzvRealConvRegion r := hs

lemma nat_admissible_mem_cmzvRealConvRegion {r : ℕ} {k : Fin r → ℕ}
    (hk : ∀ i : Fin r, r - i.1 < ∑ j ∈ Finset.Ici i, k j) :
    (fun j ↦ (k j : ℝ)) ∈ cmzvRealConvRegion r := fun i ↦ by
  simpa only [Nat.cast_sum] using (Nat.cast_lt (α := ℝ)).mpr (hk i)

lemma admissible_tail_two_mem_cmzvRealConvRegion {r : ℕ} {k : Fin r → ℕ}
    (h1 : ∀ j : Fin r, j.1 + 1 < r → 1 ≤ k j)
    (h2 : ∀ j : Fin r, j.1 + 1 = r → 2 ≤ k j) :
    (fun j ↦ (k j : ℝ)) ∈ cmzvRealConvRegion r := by
  refine nat_admissible_mem_cmzvRealConvRegion fun i ↦ ?_
  have hr : 1 ≤ r := Nat.succ_le_of_lt i.pos
  let lastIdx : Fin r := ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩
  have hlast_mem : lastIdx ∈ Finset.Ici i := by
    rw [Finset.mem_Ici, Fin.le_iff_val_le_val]; dsimp [lastIdx]; omega
  have hsum_tail : ∑ j ∈ Finset.Ici i, k j =
      k lastIdx + ∑ j ∈ (Finset.Ici i).erase lastIdx, k j :=
    (Finset.add_sum_erase _ _ hlast_mem).symm
  have hcard : ((Finset.Ici i).erase lastIdx).card = r - i.1 - 1 := by
    rw [Finset.card_erase_of_mem hlast_mem, Fin.card_Ici]
  have htail : r - i.1 - 1 ≤ ∑ j ∈ (Finset.Ici i).erase lastIdx, k j := by
    calc r - i.1 - 1 = ((Finset.Ici i).erase lastIdx).card := hcard.symm
      _ = ∑ _j ∈ (Finset.Ici i).erase lastIdx, 1 := by simp
      _ ≤ ∑ j ∈ (Finset.Ici i).erase lastIdx, k j :=
          Finset.sum_le_sum fun j hj ↦ h1 j (by
            have hne : j.1 ≠ r - 1 := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
            omega)
  have hlast2 : 2 ≤ k lastIdx := h2 lastIdx (by dsimp [lastIdx]; omega)
  omega

/-- The integrand $x \mapsto \prod_{j} \left(\sum_{i \le j} x_i\right)^{-s_j}$ of the continuous
multiple zeta function. -/
noncomputable def cmzvIntegrand {r : ℕ} (s : Fin r → ℂ) (x : Fin r → ℝ) : ℂ :=
  ∏ j : Fin r, ((∑ i ∈ Finset.Iic j, x i : ℝ) : ℂ) ^ (-s j)

/-- Definitional characterization of `cmzvIntegrand`. -/
lemma cmzvIntegrand_def {r : ℕ} (s : Fin r → ℂ) (x : Fin r → ℝ) :
    cmzvIntegrand s x = ∏ j : Fin r, ((∑ i ∈ Finset.Iic j, x i : ℝ) : ℂ) ^ (-s j) := by rfl

@[simp, grind =]
lemma cmzvIntegrand_apply {r : ℕ} (s : Fin r → ℂ) (x : Fin r → ℝ) :
    cmzvIntegrand s x = ∏ j : Fin r, ((∑ i ∈ Finset.Iic j, x i : ℝ) : ℂ) ^ (-s j) := by rfl

/-- The real-parameter positive integrand
$x \mapsto \prod_{j} \left(\sum_{i \le j} x_i\right)^{-\sigma_j}$. -/
noncomputable def cmzvRealParamIntegrand {r : ℕ} (σ x : Fin r → ℝ) : ℝ :=
  ∏ j : Fin r, (∑ i ∈ Finset.Iic j, x i) ^ (-σ j)

/-- Definitional characterization of `cmzvRealParamIntegrand`. -/
lemma cmzvRealParamIntegrand_def {r : ℕ} (σ x : Fin r → ℝ) :
    cmzvRealParamIntegrand σ x = ∏ j : Fin r, (∑ i ∈ Finset.Iic j, x i) ^ (-σ j) := by rfl

@[simp, grind =]
lemma cmzvRealParamIntegrand_apply {r : ℕ} (σ x : Fin r → ℝ) :
    cmzvRealParamIntegrand σ x = ∏ j : Fin r, (∑ i ∈ Finset.Iic j, x i) ^ (-σ j) := by rfl

/-- The natural-exponent integrand
$x \mapsto \prod_{j} \left(\left(\sum_{i \le j} x_i\right)^{k_j}\right)^{-1}$. -/
noncomputable def cmzvRealIntegrand {r : ℕ} (k : Fin r → ℕ) (x : Fin r → ℝ) : ℝ :=
  ∏ j : Fin r, ((∑ i ∈ Finset.Iic j, x i) ^ k j)⁻¹

/-- Definitional characterization of `cmzvRealIntegrand`. -/
lemma cmzvRealIntegrand_def {r : ℕ} (k : Fin r → ℕ) (x : Fin r → ℝ) :
    cmzvRealIntegrand k x = ∏ j : Fin r, ((∑ i ∈ Finset.Iic j, x i) ^ k j)⁻¹ := by rfl

@[simp, grind =]
lemma cmzvRealIntegrand_apply {r : ℕ} (k : Fin r → ℕ) (x : Fin r → ℝ) :
    cmzvRealIntegrand k x = ∏ j : Fin r, ((∑ i ∈ Finset.Iic j, x i) ^ k j)⁻¹ := by rfl

/-- The continuous multiple zeta function $\zeta^{\mathcal{C}}(s_1, \dots, s_r)
$= \int_{[1, +\infty)^r} \prod_j (\sum_{i \le j} x_i)^{-s_j}\,dx$. -/
noncomputable def contMZV {r : ℕ} (s : Fin r → ℂ) : ℂ :=
  ∫ x in cmzvDomain r, cmzvIntegrand s x

/-- Definitional characterization of `contMZV`. -/
lemma contMZV_def {r : ℕ} (s : Fin r → ℂ) :
    contMZV s = ∫ x in cmzvDomain r, cmzvIntegrand s x := by rfl

/-- The real continuous multiple zeta value $\zeta^{\mathcal{C}}(k_1, \dots, k_r)$ at natural
exponents $k : \mathrm{Fin}\,r \to \mathbb{N}$. -/
noncomputable def contMZVReal {r : ℕ} (k : Fin r → ℕ) : ℝ :=
  ∫ x in cmzvDomain r, cmzvRealIntegrand k x

/-- Definitional characterization of `contMZVReal`. -/
lemma contMZVReal_def {r : ℕ} (k : Fin r → ℕ) :
    contMZVReal k = ∫ x in cmzvDomain r, cmzvRealIntegrand k x := by rfl

/-- The shifted real continuous multiple zeta value
$\zeta^{\mathcal{C}}_{m_1, \dots, m_r}(k_1, \dots, k_r)
= \int_{\prod [m_j, +\infty)} \prod_j (\sum_{i \le j} x_i)^{-k_j}\,dx$. -/
noncomputable def shiftedContMZVReal {r : ℕ} (m k : Fin r → ℕ) : ℝ :=
  ∫ x in shiftedCmzvDomain (fun j ↦ (m j : ℝ)), cmzvRealIntegrand k x

/-- Definitional characterization of `shiftedContMZVReal`. -/
lemma shiftedContMZVReal_def {r : ℕ} (m k : Fin r → ℕ) :
    shiftedContMZVReal m k =
      ∫ x in shiftedCmzvDomain (fun j ↦ (m j : ℝ)), cmzvRealIntegrand k x := by rfl

@[simp]
lemma shiftedContMZVReal_ones {r : ℕ} (k : Fin r → ℕ) :
    shiftedContMZVReal (fun _ ↦ 1) k = contMZVReal k := by
  rw [shiftedContMZVReal_def, contMZVReal_def]
  simp only [Nat.cast_one, cmzvDomain_eq_shiftedCmzvDomain]

/-- List-indexed continuous multiple zeta value $\zeta^{\mathcal{C}}(k_1, \dots, k_r)$, with
$\zeta^{\mathcal{C}}([]) = 1$. -/
noncomputable def contMZVList (k : List ℕ) : ℝ :=
  contMZVReal fun j : Fin k.length ↦ k[j]

/-- Definitional characterization of `contMZVList`. -/
lemma contMZVList_def (k : List ℕ) :
    contMZVList k = contMZVReal fun j : Fin k.length ↦ k[j] := by rfl

@[simp]
lemma contMZVList_nil : contMZVList [] = 1 := by
  rw [contMZVList_def, contMZVReal_def]
  change ∫ x in cmzvDomain 0, cmzvRealIntegrand _ x = 1
  have huniv : cmzvDomain 0 = Set.univ := Set.eq_univ_of_forall fun _ j ↦ Fin.elim0 j
  rw [huniv]
  simp [volume_pi, Measure.pi_empty_univ, measureReal_def]

lemma ofReal_contMZVReal {r : ℕ} (k : Fin r → ℕ) :
    ((contMZVReal k : ℝ) : ℂ) = contMZV (fun j ↦ (k j : ℂ)) := by
  rw [contMZVReal_def, contMZV_def, ← integral_complex_ofReal]
  refine setIntegral_congr_fun (measurableSet_cmzvDomain r) fun x _ ↦ ?_
  simp only [cmzvRealIntegrand_apply, cmzvIntegrand_apply, Complex.ofReal_prod,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Complex.cpow_neg, Complex.cpow_natCast]

end Defs

/-! ### 2. Convergence, Tail Bounds, and Holomorphicity -/

section Convergence

private lemma sum_Iic_pos_of_pos {r : ℕ} {x : Fin r → ℝ} (hx : ∀ j, 0 < x j) (j : Fin r) :
    0 < ∑ i ∈ Finset.Iic j, x i :=
  Finset.sum_pos (fun i _ ↦ hx i) ⟨j, Finset.mem_Iic.mpr le_rfl⟩

lemma norm_cmzvIntegrand_eq_of_pos {r : ℕ} (s : Fin r → ℂ) {x : Fin r → ℝ}
    (hx : ∀ j, 0 < x j) :
    ‖cmzvIntegrand s x‖ = cmzvRealParamIntegrand (fun j ↦ (s j).re) x := by
  rw [cmzvIntegrand_apply, cmzvRealParamIntegrand_apply, norm_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (sum_Iic_pos_of_pos hx j), Complex.neg_re]

lemma cmzvRealIntegrand_eq_param_of_pos {r : ℕ} (k : Fin r → ℕ) {x : Fin r → ℝ}
    (hx : ∀ j, 0 < x j) :
    cmzvRealIntegrand k x = cmzvRealParamIntegrand (fun j ↦ (k j : ℝ)) x := by
  rw [cmzvRealIntegrand_apply, cmzvRealParamIntegrand_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hpos : 0 < ∑ i ∈ Finset.Iic j, x i := sum_Iic_pos_of_pos hx j
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast]

lemma shiftedCmzvDomain_snoc_mem_iff {r : ℕ} (m : Fin (r + 1) → ℝ)
    (y : Fin r → ℝ) (z : ℝ) :
    Fin.snoc y z ∈ shiftedCmzvDomain m ↔
      y ∈ shiftedCmzvDomain (fun i ↦ m i.castSucc) ∧ z ∈ Set.Ici (m (Fin.last r)) := by
  simp only [mem_shiftedCmzvDomain_iff, mem_Ici, Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

lemma shiftedCmzvDomain_cons_mem_iff {r : ℕ} (m : Fin (r + 1) → ℝ)
    (x₀ : ℝ) (y : Fin r → ℝ) :
    Fin.cons x₀ y ∈ shiftedCmzvDomain m ↔
      x₀ ∈ Set.Ici (m 0) ∧ y ∈ shiftedCmzvDomain (fun i ↦ m i.succ) := by
  simp only [mem_shiftedCmzvDomain_iff, mem_Ici, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]

lemma cmzvRealParamIntegrand_snoc {r : ℕ} (σ : Fin (r + 1) → ℝ)
    (y : Fin r → ℝ) (z : ℝ) :
    cmzvRealParamIntegrand σ (Fin.snoc y z) =
      (∏ j : Fin r, (∑ i ∈ Finset.Iic j, y i) ^ (-σ j.castSucc)) *
        ((∑ i : Fin r, y i) + z) ^ (-σ (Fin.last r)) := by
  rw [cmzvRealParamIntegrand_apply, Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1
    have hIic : Finset.Iic j.castSucc = (Finset.Iic j).map Fin.castSuccEmb := by
      ext i; constructor
      · intro hi
        obtain ⟨k, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
        · exact Finset.mem_map.mpr ⟨k, Finset.mem_Iic.mpr
            (Fin.castSucc_le_castSucc_iff.mp (Finset.mem_Iic.mp hi)), rfl⟩
        · have hle : Fin.last r ≤ j.castSucc := Finset.mem_Iic.mp hi
          rw [Fin.le_iff_val_le_val, Fin.val_last, Fin.val_castSucc] at hle
          omega
      · intro hi
        rcases Finset.mem_map.mp hi with ⟨k, hk, rfl⟩
        exact Finset.mem_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_Iic.mp hk))
    rw [hIic, Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  · have hIic_last : Finset.Iic (Fin.last r) = Finset.univ := by
      ext i; simp [Finset.mem_Iic, Fin.le_last]
    simp only [hIic_last, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

lemma cmzvRealIntegrand_snoc {r : ℕ} (k : Fin (r + 1) → ℕ) (y : Fin r → ℝ) (z : ℝ) :
    cmzvRealIntegrand k (Fin.snoc y z) =
      cmzvRealIntegrand (fun j ↦ k j.castSucc) y *
        ((∑ i : Fin r, y i + z) ^ k (Fin.last r))⁻¹ := by
  rw [cmzvRealIntegrand_apply, Fin.prod_univ_castSucc, cmzvRealIntegrand_apply]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hIic : Finset.Iic j.castSucc = (Finset.Iic j).map Fin.castSuccEmb := by
      ext i; constructor
      · intro hi
        obtain ⟨m, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
        · exact Finset.mem_map.mpr ⟨m, Finset.mem_Iic.mpr
            (Fin.castSucc_le_castSucc_iff.mp (Finset.mem_Iic.mp hi)), rfl⟩
        · have hle : Fin.last r ≤ j.castSucc := Finset.mem_Iic.mp hi
          rw [Fin.le_iff_val_le_val, Fin.val_last, Fin.val_castSucc] at hle
          omega
      · intro hi
        rcases Finset.mem_map.mp hi with ⟨m, hm, rfl⟩
        exact Finset.mem_Iic.mpr (Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_Iic.mp hm))
    rw [hIic, Finset.sum_map]
    simp only [Fin.castSuccEmb_apply, Fin.snoc_castSucc]
  · have hIic_last : Finset.Iic (Fin.last r) = Finset.univ := by
      ext i; simp [Finset.mem_Iic, Fin.le_last]
    simp only [hIic_last, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

lemma cmzvRealIntegrand_cons {r : ℕ} (k : Fin (r + 1) → ℕ) (x₀ : ℝ) (y : Fin r → ℝ) :
    cmzvRealIntegrand k (Fin.cons x₀ y) =
      (x₀ ^ k 0)⁻¹ *
        ∏ j : Fin r, ((x₀ + ∑ i ∈ Finset.Iic j, y i) ^ k j.succ)⁻¹ := by
  rw [cmzvRealIntegrand_apply, Fin.prod_univ_succ]
  congr 1
  · have h0 : Finset.Iic (0 : Fin (r + 1)) = {0} := by
      ext i; simp
    simp [h0]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hIic : Finset.Iic j.succ =
        insert (0 : Fin (r + 1)) ((Finset.Iic j).map (Fin.succEmb r)) := by
      ext i; constructor
      · intro hi
        obtain rfl | ⟨m, rfl⟩ := Fin.eq_zero_or_eq_succ i
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
            ⟨m, Finset.mem_Iic.mpr (Fin.succ_le_succ_iff.mp (Finset.mem_Iic.mp hi)), rfl⟩)
      · intro hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact Finset.mem_Iic.mpr (Fin.zero_le _)
        · rcases Finset.mem_map.mp hi' with ⟨m, hm, rfl⟩
          exact Finset.mem_Iic.mpr (Fin.succ_le_succ_iff.mpr (Finset.mem_Iic.mp hm))
    rw [hIic, Finset.sum_insert (by simp), Fin.cons_zero, Finset.sum_map]
    simp [Fin.succEmb]

lemma cmzvRealParamIntegrand_nonneg {r : ℕ} (σ x : Fin r → ℝ)
    (hx : ∀ j, 0 < x j) : 0 ≤ cmzvRealParamIntegrand σ x :=
  Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (sum_Iic_pos_of_pos hx j).le _

lemma cmzvRealIntegrand_nonneg {r : ℕ} (k : Fin r → ℕ) {x : Fin r → ℝ}
    (hx : ∀ j, 0 ≤ x j) : 0 ≤ cmzvRealIntegrand k x :=
  Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (pow_nonneg (Finset.sum_nonneg fun i _ ↦ hx i) _)

lemma continuousOn_cmzvRealParamIntegrand {r : ℕ} (σ : Fin r → ℝ)
    {m : Fin r → ℝ} (hm : ∀ j, 0 < m j) :
    ContinuousOn (cmzvRealParamIntegrand σ) (shiftedCmzvDomain m) := by
  intro x hx
  have hcont : ContinuousOn
      (fun y : Fin r → ℝ ↦ ∏ j : Fin r, (∑ i ∈ Finset.Iic j, y i) ^ (-σ j))
      (shiftedCmzvDomain m) := by
    refine continuousOn_finsetProd _ fun j _ ↦ ?_
    refine ContinuousOn.rpow_const (continuousOn_finsetSum _ fun i _ ↦
      (continuous_apply i).continuousOn) fun y hy ↦ Or.inl ?_
    exact (sum_Iic_pos_of_pos (fun i ↦ (hm i).trans_le (mem_shiftedCmzvDomain_iff.mp hy i)) j).ne'
  change ContinuousWithinAt
    (fun y : Fin r → ℝ ↦ ∏ j : Fin r, (∑ i ∈ Finset.Iic j, y i) ^ (-σ j))
    (shiftedCmzvDomain m) x
  exact hcont x hx

private lemma aestronglyMeasurable_cmzvRealParamIntegrand {r : ℕ} (σ : Fin r → ℝ)
    {m : Fin r → ℝ} (hm : ∀ j, 0 < m j) :
    AEStronglyMeasurable (cmzvRealParamIntegrand σ) (volume.restrict (shiftedCmzvDomain m)) :=
  (continuousOn_cmzvRealParamIntegrand σ hm).aestronglyMeasurable
    (measurableSet_shiftedCmzvDomain m)

lemma continuousOn_cmzvIntegrand {r : ℕ} (s : Fin r → ℂ)
    {m : Fin r → ℝ} (hm : ∀ j, 0 < m j) :
    ContinuousOn (cmzvIntegrand s) (shiftedCmzvDomain m) := by
  have hcont : ContinuousOn
      (fun x : Fin r → ℝ ↦ ∏ j : Fin r, ((∑ i ∈ Finset.Iic j, x i : ℝ) : ℂ) ^ (-s j))
      (shiftedCmzvDomain m) := by
    refine continuousOn_finsetProd _ fun j _ x hx ↦ ?_
    have hpos : 0 < ∑ i ∈ Finset.Iic j, x i :=
      sum_Iic_pos_of_pos (fun i ↦ (hm i).trans_le (mem_shiftedCmzvDomain_iff.mp hx i)) j
    have hc : ContinuousAt
        (fun y : Fin r → ℝ ↦ ((∑ i ∈ Finset.Iic j, y i : ℝ) : ℂ) ^ (-s j)) x :=
      (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hpos.ne')).comp (by fun_prop)
    exact hc.continuousWithinAt
  intro x hx
  change ContinuousWithinAt
    (fun y : Fin r → ℝ ↦ ∏ j : Fin r, ((∑ i ∈ Finset.Iic j, y i : ℝ) : ℂ) ^ (-s j))
    (shiftedCmzvDomain m) x
  exact hcont x hx

private lemma aestronglyMeasurable_cmzvIntegrand {r : ℕ} (s : Fin r → ℂ)
    {m : Fin r → ℝ} (hm : ∀ j, 0 < m j) :
    AEStronglyMeasurable (cmzvIntegrand s) (volume.restrict (shiftedCmzvDomain m)) :=
  (continuousOn_cmzvIntegrand s hm).aestronglyMeasurable (measurableSet_shiftedCmzvDomain m)

lemma integral_Ici_add_rpow {a b T : ℝ} (hb : 1 < b) (haT : 0 < T + a) :
    ∫ z in Set.Ici a, (T + z) ^ (-b) = (b - 1)⁻¹ * (T + a) ^ (-(b - 1)) := by
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have hmp : MeasurePreserving (fun z : ℝ ↦ z + T) volume volume :=
    measurePreserving_add_right volume T
  have hpre : (fun z : ℝ ↦ z + T) ⁻¹' Set.Ioi (T + a) = Set.Ioi a := by
    ext z; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
  have hcomp := hmp.setIntegral_preimage_emb
    (Homeomorph.addRight T).isClosedEmbedding.measurableEmbedding
    (fun u : ℝ ↦ u ^ (-b)) (Set.Ioi (T + a))
  rw [hpre] at hcomp
  have hswap : (fun z : ℝ ↦ (T + z) ^ (-b)) = fun z : ℝ ↦ (z + T) ^ (-b) :=
    funext fun z ↦ by rw [add_comm]
  rw [hswap, hcomp, integral_Ioi_rpow_of_lt (by linarith) haT]
  have hsub : -b + 1 = -(b - 1) := by ring
  rw [hsub, div_eq_mul_inv, inv_neg]
  ring

lemma integrableOn_Ici_add_rpow {a b T : ℝ} (hb : 1 < b) (haT : 0 < T + a) :
    IntegrableOn (fun z : ℝ ↦ (T + z) ^ (-b)) (Set.Ici a) := by
  rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have hmp : MeasurePreserving (fun z : ℝ ↦ z + T) volume volume :=
    measurePreserving_add_right volume T
  have hpre : (fun z : ℝ ↦ z + T) ⁻¹' Set.Ioi (T + a) = Set.Ioi a := by
    ext z; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (-b)) (Set.Ioi (T + a)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith : -b < -1) haT
  rw [← hmp.integrableOn_comp_preimage
    (Homeomorph.addRight T).isClosedEmbedding.measurableEmbedding, hpre] at hint
  exact hint.congr_fun (fun z _ ↦ by dsimp only [Function.comp_apply]; rw [add_comm])
    measurableSet_Ioi

private lemma Ici_last_eq (r : ℕ) : Finset.Ici (Fin.last r) = {Fin.last r} := by
  ext j
  simp only [Finset.mem_Ici, Finset.mem_singleton]
  exact ⟨fun h ↦ le_antisymm (Fin.le_last j) h, fun h ↦ h ▸ le_rfl⟩

private lemma Iic_eq_univ_of_val {r : ℕ} (last_r : Fin (r + 1)) (h : last_r.1 = r) :
    Finset.Iic last_r = Finset.univ := by
  ext i
  simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_iff_val_le_val]
  have hi : i.1 ≤ r := Nat.le_of_lt_succ i.isLt
  omega

private lemma sum_Ici_castSucc {r : ℕ} (f : Fin (r + 1) → ℝ) (i : Fin r) :
    ∑ j ∈ Finset.Ici i.castSucc, f j = (∑ j ∈ Finset.Ici i, f j.castSucc) + f (Fin.last r) := by
  have hmem : Fin.last r ∈ Finset.Ici i.castSucc := Finset.mem_Ici.mpr (Fin.le_last _)
  rw [← Finset.add_sum_erase _ _ hmem]
  have hmap : (Finset.Ici i.castSucc).erase (Fin.last r) =
      (Finset.Ici i).map Fin.castSuccEmb := by
    ext k
    constructor
    · intro hk
      obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last k
      · simp only [Finset.mem_erase, Finset.mem_Ici, Fin.castSucc_le_castSucc_iff] at hk
        exact Finset.mem_map.mpr ⟨j, Finset.mem_Ici.mpr hk.2, rfl⟩
      · simp at hk
    · intro hk
      rcases Finset.mem_map.mp hk with ⟨j, hj, rfl⟩
      exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j,
        Finset.mem_Ici.mpr (Fin.castSucc_le_castSucc_iff.mpr (Finset.mem_Ici.mp hj))⟩
  rw [hmap, Finset.sum_map, add_comm]
  rfl

private lemma sum_Ici_tail_contract {r' : ℕ} (σ : Fin (r' + 2) → ℝ) (i : Fin (r' + 1)) :
    ∑ j ∈ Finset.Ici i,
        (if j.1 + 1 = r' + 1 then σ j.castSucc + σ (Fin.last (r' + 1)) - 1 else σ j.castSucc) =
      ∑ j ∈ Finset.Ici i.castSucc, σ j - 1 := by
  let last_r : Fin (r' + 1) := ⟨r', Nat.lt_succ_self r'⟩
  have hlast_mem : last_r ∈ Finset.Ici i := by
    rw [Finset.mem_Ici, Fin.le_iff_val_le_val]; dsimp [last_r]; omega
  rw [← Finset.add_sum_erase _ _ hlast_mem]
  have hite : (if last_r.1 + 1 = r' + 1 then σ last_r.castSucc + σ (Fin.last (r' + 1)) - 1
      else σ last_r.castSucc) = σ last_r.castSucc + σ (Fin.last (r' + 1)) - 1 := by
    simp [last_r]
  have hrem : ∑ j ∈ (Finset.Ici i).erase last_r,
      (if j.1 + 1 = r' + 1 then σ j.castSucc + σ (Fin.last (r' + 1)) - 1 else σ j.castSucc) =
      ∑ j ∈ (Finset.Ici i).erase last_r, σ j.castSucc :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hne : j.1 ≠ r' := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
      simp [hne]
  rw [hite, hrem, sum_Ici_castSucc, ← Finset.add_sum_erase (Finset.Ici i)
    (fun j ↦ σ j.castSucc) hlast_mem]
  ring

private lemma tail_contract_cmzvRealConvRegion {r : ℕ} {σ : Fin (r + 1) → ℝ}
    (hσ : σ ∈ cmzvRealConvRegion (r + 1)) :
    (fun j : Fin r ↦ if j.1 + 1 = r then σ j.castSucc + σ (Fin.last r) - 1
      else σ j.castSucc) ∈ cmzvRealConvRegion r := by
  intro i
  cases r with
  | zero => exact Fin.elim0 i
  | succ r' =>
    rw [sum_Ici_tail_contract σ i]
    have hspec := hσ i.castSucc
    simp only [Fin.val_castSucc] at hspec
    have hi : i.1 ≤ r' := by omega
    have hcast : ((r' + 1 + 1 - i.1 : ℕ) : ℝ) = ((r' + 1 - i.1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : r' + 1 + 1 - i.1 = r' + 1 - i.1 + 1)
    linarith

lemma cmzvRealParamIntegrand_snoc_pos {r : ℕ} (σ : Fin (r + 1) → ℝ)
    {y : Fin r → ℝ} {z : ℝ} (hy : ∀ i, 0 < y i) (hz : 0 < z) :
    0 < cmzvRealParamIntegrand σ (Fin.snoc y z) := by
  refine Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (sum_Iic_pos_of_pos (fun i ↦ ?_) j) _
  obtain ⟨k, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
  · simpa using hy k
  · simpa using hz

/-- Fubini theorem peeling the last coordinate (`Fin.last r`) off `shiftedCmzvDomain m`. -/
theorem integral_shiftedCmzvDomain_snoc {r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m : Fin (r + 1) → ℝ) {f : (Fin (r + 1) → ℝ) → E}
    (hf : IntegrableOn f (shiftedCmzvDomain m)) :
    (∫ x in shiftedCmzvDomain m, f x) =
      ∫ y in shiftedCmzvDomain (fun i ↦ m i.castSucc),
        ∫ z in Set.Ici (m (Fin.last r)), f (Fin.snoc y z) := by
  let em := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) (Fin.last r)
  have hmp : MeasurePreserving em volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) (Fin.last r)
  have hsymm_eq : ∀ p : ℝ × (Fin r → ℝ), em.symm p = Fin.snoc p.2 p.1 := fun p ↦ by
    ext i
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i <;> simp
  have hpre : em.symm ⁻¹' shiftedCmzvDomain m =
      Set.Ici (m (Fin.last r)) ×ˢ shiftedCmzvDomain (fun i ↦ m i.castSucc) := by
    ext ⟨z, y⟩
    simp only [mem_preimage, hsymm_eq, shiftedCmzvDomain_snoc_mem_iff, mem_prod, mem_Ici,
      and_comm]
  have hf_emb : IntegrableOn (f ∘ em.symm)
      (Set.Ici (m (Fin.last r)) ×ˢ shiftedCmzvDomain (fun i ↦ m i.castSucc)) := by
    rw [← hpre, hmp.symm.integrableOn_comp_preimage em.symm.measurableEmbedding]
    exact hf
  have hf_swap : IntegrableOn (fun q : (Fin r → ℝ) × ℝ ↦ f (Fin.snoc q.1 q.2))
      (shiftedCmzvDomain (fun i ↦ m i.castSucc) ×ˢ Set.Ici (m (Fin.last r))) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hf_emb ⊢
    exact hf_emb.swap.congr (Filter.Eventually.of_forall fun ⟨y, z⟩ ↦ congrArg f (hsymm_eq (z, y)))
  have hLHS : (∫ x in shiftedCmzvDomain m, f x) =
      ∫ p in Set.Ici (m (Fin.last r)) ×ˢ shiftedCmzvDomain (fun i ↦ m i.castSucc),
        f (em.symm p) := by
    rw [← hpre, ← hmp.symm.setIntegral_preimage_emb em.symm.measurableEmbedding f
      (shiftedCmzvDomain m), hpre]
  rw [hLHS, Measure.volume_eq_prod, ← setIntegral_prod_swap]
  have heq : (fun q : (Fin r → ℝ) × ℝ ↦ f (em.symm q.swap)) =
      fun q : (Fin r → ℝ) × ℝ ↦ f (Fin.snoc q.1 q.2) := by
    ext ⟨y, z⟩; simp [hsymm_eq]
  rw [heq]
  exact setIntegral_prod _ (by simpa only [IntegrableOn, Measure.volume_eq_prod] using hf_swap)

/-- Fubini theorem peeling the first coordinate (`0`) off `shiftedCmzvDomain m`. -/
theorem integral_shiftedCmzvDomain_cons {r : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (m : Fin (r + 1) → ℝ) {f : (Fin (r + 1) → ℝ) → E}
    (hf : IntegrableOn f (shiftedCmzvDomain m)) :
    (∫ x in shiftedCmzvDomain m, f x) =
      ∫ x₀ in Set.Ici (m 0),
        ∫ y in shiftedCmzvDomain (fun i ↦ m i.succ), f (Fin.cons x₀ y) := by
  let em := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving em volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ ℝ) 0
  have hsymm_eq : ∀ p : ℝ × (Fin r → ℝ), em.symm p = Fin.cons p.1 p.2 := fun p ↦ by
    ext i
    rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i <;> simp
  have hpre : em.symm ⁻¹' shiftedCmzvDomain m =
      Set.Ici (m 0) ×ˢ shiftedCmzvDomain (fun i ↦ m i.succ) := by
    ext ⟨x₀, y⟩
    simp only [mem_preimage, hsymm_eq, mem_prod, mem_shiftedCmzvDomain_iff, Fin.forall_fin_succ,
      Fin.cons_zero, Fin.cons_succ, mem_Ici]
  have hf_emb : IntegrableOn (fun p : ℝ × (Fin r → ℝ) ↦ f (Fin.cons p.1 p.2))
      (Set.Ici (m 0) ×ˢ shiftedCmzvDomain (fun i ↦ m i.succ)) := by
    have h1 : IntegrableOn (f ∘ em.symm)
        (Set.Ici (m 0) ×ˢ shiftedCmzvDomain (fun i ↦ m i.succ)) := by
      rw [← hpre, hmp.symm.integrableOn_comp_preimage em.symm.measurableEmbedding]
      exact hf
    exact h1.congr_fun (fun p _ ↦ congrArg f (hsymm_eq p))
      (measurableSet_Ici.prod (measurableSet_shiftedCmzvDomain _))
  have hLHS : (∫ x in shiftedCmzvDomain m, f x) =
      ∫ p in Set.Ici (m 0) ×ˢ shiftedCmzvDomain (fun i ↦ m i.succ), f (Fin.cons p.1 p.2) := by
    rw [← hpre, ← hmp.symm.setIntegral_preimage_emb em.symm.measurableEmbedding f
      (shiftedCmzvDomain m), hpre]
    refine setIntegral_congr_fun (measurableSet_Ici.prod (measurableSet_shiftedCmzvDomain _))
      fun p _ ↦ congrArg f (hsymm_eq p)
  rw [hLHS, Measure.volume_eq_prod]
  exact setIntegral_prod _ (by simpa only [IntegrableOn, Measure.volume_eq_prod] using hf_emb)

private lemma shiftedCmzv_bound_y {r' : ℕ} (m σ : Fin (r' + 2) → ℝ)
    (hm : ∀ j, 0 < m j) (hlast_gt : 1 < σ (Fin.last (r' + 1))) (y : Fin (r' + 1) → ℝ)
    (hy : y ∈ shiftedCmzvDomain (fun i ↦ m i.castSucc)) :
    (∏ j : Fin (r' + 1), (∑ i ∈ Finset.Iic j, y i) ^ (-σ j.castSucc)) *
        (σ (Fin.last (r' + 1)) - 1)⁻¹ *
        (∑ i : Fin (r' + 1), y i + m (Fin.last (r' + 1))) ^ (-(σ (Fin.last (r' + 1)) - 1)) ≤
      (σ (Fin.last (r' + 1)) - 1)⁻¹ *
        cmzvRealParamIntegrand (fun j : Fin (r' + 1) ↦ if j.1 + 1 = r' + 1
          then σ j.castSucc + σ (Fin.last (r' + 1)) - 1 else σ j.castSucc) y := by
  have hlast_pos : 0 < σ (Fin.last (r' + 1)) - 1 := sub_pos.mpr hlast_gt
  let σ' : Fin (r' + 1) → ℝ := fun j ↦
    if j.1 + 1 = r' + 1 then σ j.castSucc + σ (Fin.last (r' + 1)) - 1 else σ j.castSucc
  have hy_pos : ∀ i, 0 < y i := fun i ↦ (hm i.castSucc).trans_le (mem_shiftedCmzvDomain_iff.mp hy i)
  have hTy_pos : 0 < ∑ i : Fin (r' + 1), y i :=
    Finset.sum_pos (fun i _ ↦ hy_pos i) ⟨0, Finset.mem_univ _⟩
  have hrpow_le : (∑ i : Fin (r' + 1), y i + m (Fin.last (r' + 1))) ^
        (-(σ (Fin.last (r' + 1)) - 1)) ≤
      (∑ i : Fin (r' + 1), y i) ^ (-(σ (Fin.last (r' + 1)) - 1)) :=
    Real.rpow_le_rpow_of_nonpos hTy_pos (by linarith [hm (Fin.last (r' + 1))]) (by linarith)
  have hlast_prod : cmzvRealParamIntegrand σ' y =
      (∏ j : Fin (r' + 1), (∑ i ∈ Finset.Iic j, y i) ^ (-σ j.castSucc)) *
        (∑ i : Fin (r' + 1), y i) ^ (-(σ (Fin.last (r' + 1)) - 1)) := by
    let last_r : Fin (r' + 1) := ⟨r', Nat.lt_succ_self r'⟩
    have hIic_r : Finset.Iic last_r = Finset.univ := Iic_eq_univ_of_val last_r rfl
    rw [cmzvRealParamIntegrand_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ last_r),
      ← Finset.mul_prod_erase Finset.univ
        (fun j : Fin (r' + 1) ↦ (∑ i ∈ Finset.Iic j, y i) ^ (-σ j.castSucc))
        (Finset.mem_univ last_r), hIic_r]
    have hlast_term : (∑ i : Fin (r' + 1), y i) ^ (-σ' last_r) =
        (∑ i : Fin (r' + 1), y i) ^ (-σ last_r.castSucc) *
          (∑ i : Fin (r' + 1), y i) ^ (-(σ (Fin.last (r' + 1)) - 1)) := by
      have hσ'l : σ' last_r = σ last_r.castSucc + σ (Fin.last (r' + 1)) - 1 := by
        simp [σ', last_r]
      rw [hσ'l, ← Real.rpow_add hTy_pos]; congr 1; ring
    have herase_eq : ∏ j ∈ Finset.univ.erase last_r, (∑ i ∈ Finset.Iic j, y i) ^ (-σ' j) =
        ∏ j ∈ Finset.univ.erase last_r, (∑ i ∈ Finset.Iic j, y i) ^ (-σ j.castSucc) :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hne : j.1 ≠ r' := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp [σ', hne]
    rw [hlast_term, herase_eq]; ring
  calc (∏ j : Fin (r' + 1), (∑ i ∈ Finset.Iic j, y i) ^ (-σ j.castSucc)) *
        (σ (Fin.last (r' + 1)) - 1)⁻¹ *
        (∑ i : Fin (r' + 1), y i + m (Fin.last (r' + 1))) ^ (-(σ (Fin.last (r' + 1)) - 1))
      ≤ (∏ j : Fin (r' + 1), (∑ i ∈ Finset.Iic j, y i) ^ (-σ j.castSucc)) *
          (σ (Fin.last (r' + 1)) - 1)⁻¹ *
          (∑ i : Fin (r' + 1), y i) ^ (-(σ (Fin.last (r' + 1)) - 1)) := by
        gcongr
        exact mul_nonneg (Finset.prod_nonneg fun j _ ↦
          Real.rpow_nonneg (sum_Iic_pos_of_pos hy_pos j).le _) (inv_nonneg.mpr hlast_pos.le)
    _ = (σ (Fin.last (r' + 1)) - 1)⁻¹ * cmzvRealParamIntegrand σ' y := by
        rw [hlast_prod]; ring

private lemma shiftedCmzv_bound_rhs_eq {r' : ℕ} (m σ : Fin (r' + 2) → ℝ) :
    let σ' : Fin (r' + 1) → ℝ := fun j ↦
      if j.1 + 1 = r' + 1 then σ j.castSucc + σ (Fin.last (r' + 1)) - 1 else σ j.castSucc
    (σ (Fin.last (r' + 1)) - 1)⁻¹ *
        ((m (⟨0, Nat.succ_pos r'⟩ : Fin (r' + 1)).castSucc) ^
            (-(∑ j : Fin (r' + 1), σ' j - ↑(r' + 1))) *
          ∏ i : Fin (r' + 1), (∑ j ∈ Finset.Ici i, σ' j - (((r' + 1) - i.1 : ℕ) : ℝ))⁻¹) =
      (m ⟨0, Nat.succ_pos (r' + 1)⟩) ^ (-(∑ j : Fin (r' + 2), σ j - ↑(r' + 2))) *
        ∏ i : Fin (r' + 2), (∑ j ∈ Finset.Ici i, σ j - (((r' + 2) - i.1 : ℕ) : ℝ))⁻¹ := by
  intro σ'
  have hsum_σ' : ∑ j : Fin (r' + 1), σ' j = (∑ j : Fin (r' + 2), σ j) - 1 := by
    have heq := sum_Ici_tail_contract σ (0 : Fin (r' + 1))
    have h0 : Finset.Ici (0 : Fin (r' + 1)) = Finset.univ := by ext j; simp
    have h0c : Finset.Ici ((0 : Fin (r' + 1)).castSucc) = Finset.univ := by ext j; simp
    rwa [h0, h0c] at heq
  have hprod_σ : (σ (Fin.last (r' + 1)) - 1)⁻¹ *
        ∏ i : Fin (r' + 1), (∑ j ∈ Finset.Ici i, σ' j - (((r' + 1) - i.1 : ℕ) : ℝ))⁻¹ =
      ∏ i : Fin (r' + 2), (∑ j ∈ Finset.Ici i, σ j - (((r' + 2) - i.1 : ℕ) : ℝ))⁻¹ := by
    rw [Fin.prod_univ_castSucc (f := fun i : Fin (r' + 2) ↦
      (∑ j ∈ Finset.Ici i, σ j - (((r' + 2) - i.1 : ℕ) : ℝ))⁻¹), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : i.1 ≤ r' := by omega
      have hcast : ((r' + 2 - i.1 : ℕ) : ℝ) = ((r' + 1 - i.1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : r' + 2 - i.1 = r' + 1 - i.1 + 1)
      simp only [Fin.val_castSucc]
      rw [sum_Ici_tail_contract σ i, hcast]
      congr 1; ring
    · rw [Ici_last_eq, Finset.sum_singleton]
      simp only [Fin.val_last]
      norm_num
  have hm0 : m (⟨0, Nat.succ_pos r'⟩ : Fin (r' + 1)).castSucc = m ⟨0, Nat.succ_pos (r' + 1)⟩ := rfl
  have hpow_eq : -(∑ j : Fin (r' + 1), σ' j - ↑(r' + 1)) =
      -(∑ j : Fin (r' + 2), σ j - ↑(r' + 2)) := by
    rw [hsum_σ']; push_cast; ring
  rw [hm0, hpow_eq, ← hprod_σ]; ring

private lemma shiftedCmzv_integrable_succ {r' : ℕ} (m σ : Fin (r' + 2) → ℝ)
    (hm : ∀ j, 0 < m j) (hσ : σ ∈ cmzvRealConvRegion (r' + 2))
    (ih_int : IntegrableOn (cmzvRealParamIntegrand
      (fun j : Fin (r' + 1) ↦ if j.1 + 1 = r' + 1
        then σ j.castSucc + σ (Fin.last (r' + 1)) - 1 else σ j.castSucc))
      (shiftedCmzvDomain (fun i ↦ m i.castSucc)))
    (ih_bound : ∫ x in shiftedCmzvDomain (fun i ↦ m i.castSucc),
      cmzvRealParamIntegrand
        (fun j : Fin (r' + 1) ↦ if j.1 + 1 = r' + 1
          then σ j.castSucc + σ (Fin.last (r' + 1)) - 1 else σ j.castSucc) x ≤
      (m (⟨0, Nat.succ_pos r'⟩ : Fin (r' + 1)).castSucc) ^
        (-(∑ j : Fin (r' + 1), (if j.1 + 1 = r' + 1
          then σ j.castSucc + σ (Fin.last (r' + 1)) - 1 else σ j.castSucc) - ↑(r' + 1))) *
        ∏ i : Fin (r' + 1), (∑ j ∈ Finset.Ici i,
          (if j.1 + 1 = r' + 1 then σ j.castSucc + σ (Fin.last (r' + 1)) - 1
            else σ j.castSucc) - (((r' + 1) - i.1 : ℕ) : ℝ))⁻¹) :
    IntegrableOn (cmzvRealParamIntegrand σ) (shiftedCmzvDomain m) ∧
      ∫ x in shiftedCmzvDomain m, cmzvRealParamIntegrand σ x ≤
        (m ⟨0, Nat.succ_pos (r' + 1)⟩) ^ (-(∑ j : Fin (r' + 2), σ j - ↑(r' + 2))) *
          ∏ i : Fin (r' + 2), (∑ j ∈ Finset.Ici i, σ j - (((r' + 2) - i.1 : ℕ) : ℝ))⁻¹ := by
  have hlast_gt : 1 < σ (Fin.last (r' + 1)) := by
    have hspec := hσ (Fin.last (r' + 1))
    rw [Ici_last_eq, Finset.sum_singleton] at hspec
    simpa using hspec
  have hlast_pos : 0 < σ (Fin.last (r' + 1)) - 1 := sub_pos.mpr hlast_gt
  let em := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r' + 2) ↦ ℝ) (Fin.last (r' + 1))
  have hmp : MeasurePreserving em volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (r' + 2) ↦ ℝ) (Fin.last (r' + 1))
  have hsymm_eq : ∀ p : ℝ × (Fin (r' + 1) → ℝ), em.symm p = Fin.snoc p.2 p.1 := fun p ↦ by
    ext i; rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
    obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i <;> simp
  let m' : Fin (r' + 1) → ℝ := fun i ↦ m i.castSucc
  let mlast := m (Fin.last (r' + 1))
  let σ' : Fin (r' + 1) → ℝ := fun j ↦
    if j.1 + 1 = r' + 1 then σ j.castSucc + σ (Fin.last (r' + 1)) - 1 else σ j.castSucc
  let S_pair : Set (ℝ × (Fin (r' + 1) → ℝ)) := Set.Ici mlast ×ˢ shiftedCmzvDomain m'
  have hpre : em.symm ⁻¹' shiftedCmzvDomain m = S_pair := by
    ext ⟨z, y⟩
    simp only [mem_preimage, hsymm_eq, shiftedCmzvDomain_snoc_mem_iff, mem_prod, S_pair,
      mlast, m', mem_Ici, and_comm]
  have hmeas_prod : Measure.restrict volume S_pair =
      (volume.restrict (Set.Ici mlast)).prod (volume.restrict (shiftedCmzvDomain m')) := by
    dsimp only [S_pair]
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hg_meas : AEStronglyMeasurable (fun p : ℝ × (Fin (r' + 1) → ℝ) ↦
      cmzvRealParamIntegrand σ (em.symm p))
      ((volume.restrict (Set.Ici mlast)).prod (volume.restrict (shiftedCmzvDomain m'))) := by
    rw [← hmeas_prod]
    have hsnoc_cont :
        Continuous (fun p : ℝ × (Fin (r' + 1) → ℝ) ↦ (Fin.snoc p.2 p.1 : Fin (r' + 2) → ℝ)) := by
      refine continuous_pi fun i ↦ ?_
      obtain ⟨j, rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
      · simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_snd
      · simp only [Fin.snoc_last]; exact continuous_fst
    have hcont : ContinuousOn (fun p : ℝ × (Fin (r' + 1) → ℝ) ↦
        cmzvRealParamIntegrand σ (em.symm p)) S_pair := by
      have hmap : ∀ p ∈ S_pair, em.symm p ∈ shiftedCmzvDomain m := fun p hp ↦
        mem_preimage.mp (hpre.symm ▸ hp)
      have hc := (continuousOn_cmzvRealParamIntegrand σ hm).comp hsnoc_cont.continuousOn
        fun p hp ↦ (hsymm_eq p ▸ hmap p hp)
      refine hc.congr fun p _ ↦ ?_
      dsimp only [Function.comp_apply]; rw [hsymm_eq]
    exact hcont.aestronglyMeasurable (measurableSet_Ici.prod (measurableSet_shiftedCmzvDomain m'))
  have hslice_int : ∀ y ∈ shiftedCmzvDomain m',
      IntegrableOn (fun z : ℝ ↦ cmzvRealParamIntegrand σ (Fin.snoc y z)) (Set.Ici mlast) ∧
      (∫ z in Set.Ici mlast, cmzvRealParamIntegrand σ (Fin.snoc y z)) =
        (∏ j : Fin (r' + 1), (∑ i ∈ Finset.Iic j, y i) ^ (-σ j.castSucc)) *
          (σ (Fin.last (r' + 1)) - 1)⁻¹ *
          (∑ i : Fin (r' + 1), y i + mlast) ^ (-(σ (Fin.last (r' + 1)) - 1)) := fun y hy ↦ by
    have hy_pos : ∀ i, 0 < y i := fun i ↦
      (hm i.castSucc).trans_le (mem_shiftedCmzvDomain_iff.mp hy i)
    have hpos : 0 < ∑ i : Fin (r' + 1), y i + mlast :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ (hy_pos i).le) (hm (Fin.last (r' + 1)))
    have hfun : (fun z : ℝ ↦ cmzvRealParamIntegrand σ (Fin.snoc y z)) = fun z : ℝ ↦
        (∏ j : Fin (r' + 1), (∑ i ∈ Finset.Iic j, y i) ^ (-σ j.castSucc)) *
          (∑ i : Fin (r' + 1), y i + z) ^ (-σ (Fin.last (r' + 1))) :=
      funext fun z ↦ cmzvRealParamIntegrand_snoc σ y z
    refine ⟨hfun ▸ (integrableOn_Ici_add_rpow hlast_gt hpos).const_mul _, ?_⟩
    rw [hfun, integral_const_mul, integral_Ici_add_rpow hlast_gt hpos, mul_assoc]
  have hint_norm_eq : ∀ y ∈ shiftedCmzvDomain m',
      (∫ z in Set.Ici mlast, ‖cmzvRealParamIntegrand σ (em.symm (z, y))‖) =
        ∫ z in Set.Ici mlast, cmzvRealParamIntegrand σ (Fin.snoc y z) := fun y hy ↦
    setIntegral_congr_fun measurableSet_Ici fun z hz ↦ by
      have hy_pos : ∀ i, 0 < y i := fun i ↦
        (hm i.castSucc).trans_le (mem_shiftedCmzvDomain_iff.mp hy i)
      rw [hsymm_eq]
      exact Real.norm_of_nonneg (cmzvRealParamIntegrand_snoc_pos σ hy_pos
        ((hm (Fin.last (r' + 1))).trans_le (mem_Ici.mp hz))).le
  have hint_prod : Integrable (fun p : ℝ × (Fin (r' + 1) → ℝ) ↦
      cmzvRealParamIntegrand σ (em.symm p))
      ((volume.restrict (Set.Ici mlast)).prod (volume.restrict (shiftedCmzvDomain m'))) := by
    rw [integrable_prod_iff' hg_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem (measurableSet_shiftedCmzvDomain m')] with y hy
      exact (hslice_int y hy).1.congr_fun (fun z _ ↦ by rw [hsymm_eq]) measurableSet_Ici
    · have hint_meas : AEStronglyMeasurable
          (fun y ↦ ∫ z in Set.Ici mlast, ‖cmzvRealParamIntegrand σ (em.symm (z, y))‖)
          (volume.restrict (shiftedCmzvDomain m')) :=
        hg_meas.norm.prod_swap.integral_prod_right'
      refine (ih_int.const_mul (σ (Fin.last (r' + 1)) - 1)⁻¹).mono' hint_meas ?_
      filter_upwards [ae_restrict_mem (measurableSet_shiftedCmzvDomain m')] with y hy
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hint_norm_eq y hy,
        (hslice_int y hy).2]
      exact shiftedCmzv_bound_y m σ hm hlast_gt y hy
  have hint : IntegrableOn (cmzvRealParamIntegrand σ) (shiftedCmzvDomain m) := by
    rw [← hmp.symm.integrableOn_comp_preimage em.symm.measurableEmbedding, hpre]
    change Integrable (fun p ↦ cmzvRealParamIntegrand σ (em.symm p)) (volume.restrict S_pair)
    rwa [hmeas_prod]
  refine ⟨hint, ?_⟩
  rw [integral_shiftedCmzvDomain_snoc m hint]
  have hle_int : (∫ y in shiftedCmzvDomain m',
        ∫ z in Set.Ici mlast, cmzvRealParamIntegrand σ (Fin.snoc y z)) ≤
      ∫ y in shiftedCmzvDomain m',
        (σ (Fin.last (r' + 1)) - 1)⁻¹ * cmzvRealParamIntegrand σ' y := by
    refine integral_mono_of_nonneg ?_ (ih_int.const_mul _) ?_
    · filter_upwards [ae_restrict_mem (measurableSet_shiftedCmzvDomain m')] with y hy
      refine setIntegral_nonneg measurableSet_Ici fun z hz ↦ ?_
      exact (cmzvRealParamIntegrand_snoc_pos σ
        (fun i ↦ (hm i.castSucc).trans_le (mem_shiftedCmzvDomain_iff.mp hy i))
        ((hm (Fin.last (r' + 1))).trans_le (mem_Ici.mp hz))).le
    · filter_upwards [ae_restrict_mem (measurableSet_shiftedCmzvDomain m')] with y hy
      rw [(hslice_int y hy).2]
      exact shiftedCmzv_bound_y m σ hm hlast_gt y hy
  calc ∫ y in shiftedCmzvDomain m',
          ∫ z in Set.Ici mlast, cmzvRealParamIntegrand σ (Fin.snoc y z)
      ≤ (σ (Fin.last (r' + 1)) - 1)⁻¹ *
          ∫ y in shiftedCmzvDomain m', cmzvRealParamIntegrand σ' y := by
        simpa only [integral_const_mul] using hle_int
    _ ≤ (σ (Fin.last (r' + 1)) - 1)⁻¹ *
          (m' ⟨0, Nat.succ_pos r'⟩ ^ (-(∑ j : Fin (r' + 1), σ' j - ↑(r' + 1))) *
            ∏ i : Fin (r' + 1),
              (∑ j ∈ Finset.Ici i, σ' j - (((r' + 1) - i.1 : ℕ) : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left ih_bound (inv_nonneg.mpr hlast_pos.le)
    _ = m ⟨0, Nat.succ_pos (r' + 1)⟩ ^ (-(∑ j : Fin (r' + 2), σ j - ↑(r' + 2))) *
          ∏ i : Fin (r' + 2),
            (∑ j ∈ Finset.Ici i, σ j - (((r' + 2) - i.1 : ℕ) : ℝ))⁻¹ :=
        shiftedCmzv_bound_rhs_eq m σ

private lemma shiftedCmzv_integrable_and_bound :
    ∀ (r : ℕ) (m σ : Fin r → ℝ), (∀ j, 0 < m j) → σ ∈ cmzvRealConvRegion r →
      IntegrableOn (cmzvRealParamIntegrand σ) (shiftedCmzvDomain m) ∧
      (∀ (hr : 1 ≤ r),
        ∫ x in shiftedCmzvDomain m, cmzvRealParamIntegrand σ x ≤
          (m ⟨0, hr⟩) ^ (-(∑ j : Fin r, σ j - r)) *
            ∏ i : Fin r, (∑ j ∈ Finset.Ici i, σ j - ((r - i.1 : ℕ) : ℝ))⁻¹) := by
  intro r
  induction r with
  | zero =>
    intro m σ _ _
    refine ⟨?_, fun hr ↦ absurd hr (by norm_num)⟩
    have huniv : shiftedCmzvDomain m = Set.univ := Set.eq_univ_of_forall fun _ j ↦ Fin.elim0 j
    rw [huniv]
    exact integrableOn_const (by simp)
  | succ r ih =>
    intro m σ hm hσ
    cases r with
    | zero =>
      have hlast_gt : 1 < σ 0 := by
        have hspec := hσ 0
        have h0 : Finset.Ici (0 : Fin 1) = Finset.univ := by ext j; simp
        rw [h0, Fin.sum_univ_one] at hspec
        simpa using hspec
      let em := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
      have hmp : MeasurePreserving em volume volume :=
        volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)
      have hpre : em.symm ⁻¹' shiftedCmzvDomain m = Set.Ici (m 0) := by
        ext u; simp [em, mem_shiftedCmzvDomain_iff]
      have hfun : (cmzvRealParamIntegrand σ ∘ em.symm) = fun u : ℝ ↦ (0 + u) ^ (-σ 0) := by
        ext u; simp [em, cmzvRealParamIntegrand_apply]
      have hint_u : IntegrableOn (cmzvRealParamIntegrand σ ∘ em.symm) (Set.Ici (m 0)) := by
        rw [hfun]
        exact integrableOn_Ici_add_rpow hlast_gt (by simpa using hm 0)
      have hint : IntegrableOn (cmzvRealParamIntegrand σ) (shiftedCmzvDomain m) := by
        rw [← hmp.symm.integrableOn_comp_preimage em.symm.measurableEmbedding, hpre]
        exact hint_u
      refine ⟨hint, fun _ ↦ ?_⟩
      rw [← hmp.symm.setIntegral_preimage_emb em.symm.measurableEmbedding
        (cmzvRealParamIntegrand σ) (shiftedCmzvDomain m), hpre]
      have hleft : (∫ u in Set.Ici (m 0), cmzvRealParamIntegrand σ (em.symm u)) =
          (σ 0 - 1)⁻¹ * (m 0) ^ (-(σ 0 - 1)) := by
        change (∫ u in Set.Ici (m 0), (cmzvRealParamIntegrand σ ∘ em.symm) u) = _
        rw [hfun, integral_Ici_add_rpow hlast_gt (by simpa using hm 0)]
        simp only [zero_add]
      rw [hleft, Fin.sum_univ_one, Fin.prod_univ_one]
      have h0 : Finset.Ici (0 : Fin 1) = Finset.univ := by ext j; simp
      rw [h0, Fin.sum_univ_one]
      simp only [Fin.val_zero, tsub_zero, Nat.cast_one, zero_add]
      rw [mul_comm]
      rfl
    | succ r' =>
      let m' : Fin (r' + 1) → ℝ := fun i ↦ m i.castSucc
      let σ' : Fin (r' + 1) → ℝ := fun j ↦
        if j.1 + 1 = r' + 1 then σ j.castSucc + σ (Fin.last (r' + 1)) - 1 else σ j.castSucc
      have ih_res := ih m' σ' (fun i ↦ hm i.castSucc) (tail_contract_cmzvRealConvRegion hσ)
      have hres := shiftedCmzv_integrable_succ m σ hm hσ ih_res.1 (ih_res.2 (Nat.succ_pos r'))
      exact ⟨hres.1, fun _ ↦ hres.2⟩

/-- Integrability of `cmzvRealParamIntegrand σ` on `shiftedCmzvDomain m` for `m > 0` and
`σ ∈ cmzvRealConvRegion r`. -/
theorem integrableOn_cmzvRealParamIntegrand_shifted {r : ℕ} {m σ : Fin r → ℝ}
    (hm : ∀ j, 0 < m j) (hσ : σ ∈ cmzvRealConvRegion r) :
    IntegrableOn (cmzvRealParamIntegrand σ) (shiftedCmzvDomain m) :=
  (shiftedCmzv_integrable_and_bound r m σ hm hσ).1

/-- Integrability of `cmzvRealIntegrand k` on `shiftedCmzvDomain m` for `m : Fin r → ℕ` with
positive entries and `(fun j ↦ (k j : ℝ)) ∈ cmzvRealConvRegion r`. -/
theorem integrableOn_cmzvRealIntegrand_shifted {r : ℕ} (m k : Fin r → ℕ)
    (hm : ∀ j, 1 ≤ m j) (hk : (fun j ↦ (k j : ℝ)) ∈ cmzvRealConvRegion r) :
    IntegrableOn (cmzvRealIntegrand k) (shiftedCmzvDomain (fun j ↦ (m j : ℝ))) := by
  have hm_pos : ∀ j, (0 : ℝ) < (m j : ℝ) := fun j ↦ by exact_mod_cast Nat.succ_le_iff.mp (hm j)
  refine (integrableOn_cmzvRealParamIntegrand_shifted hm_pos hk).congr_fun ?_
    (measurableSet_shiftedCmzvDomain _)
  intro x hx
  have hx_pos : ∀ j, 0 < x j := fun j ↦ (hm_pos j).trans_le (mem_shiftedCmzvDomain_iff.mp hx j)
  exact (cmzvRealIntegrand_eq_param_of_pos k hx_pos).symm

/-- **Absolute convergence on `cmzvConvRegion r`**: for every `s ∈ cmzvConvRegion r`, the
integrand `cmzvIntegrand s` is Bochner-integrable on $[1, +\infty)^r$. -/
theorem integrableOn_cmzvIntegrand {r : ℕ} {s : Fin r → ℂ} (hs : s ∈ cmzvConvRegion r) :
    IntegrableOn (cmzvIntegrand s) (cmzvDomain r) := by
  have hm : ∀ _ : Fin r, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hreal : IntegrableOn (cmzvRealParamIntegrand (fun j ↦ (s j).re)) (cmzvDomain r) :=
    integrableOn_cmzvRealParamIntegrand_shifted hm (cmzvConvRegion_re_mem_real hs)
  refine hreal.mono' (aestronglyMeasurable_cmzvIntegrand s hm) ?_
  filter_upwards [ae_restrict_mem (measurableSet_cmzvDomain r)] with x hx
  have hx_pos : ∀ j, 0 < x j := fun j ↦ zero_lt_one.trans_le (mem_cmzvDomain_iff.mp hx j)
  exact (norm_cmzvIntegrand_eq_of_pos s hx_pos).le

/-- **Absolute convergence for admissible natural indices**: `cmzvRealIntegrand k` is integrable
on $[1, +\infty)^r$ whenever `k ∈ cmzvRealConvRegion r`. -/
theorem integrableOn_cmzvRealIntegrand {r : ℕ} {k : Fin r → ℕ}
    (hk : (fun j ↦ (k j : ℝ)) ∈ cmzvRealConvRegion r) :
    IntegrableOn (cmzvRealIntegrand k) (cmzvDomain r) := by
  simpa only [Nat.cast_one, ← cmzvDomain_eq_shiftedCmzvDomain] using
    integrableOn_cmzvRealIntegrand_shifted (fun _ ↦ 1) k (fun _ ↦ le_rfl) hk

/-- Positivity of `shiftedContMZVReal m k` for positive shifts `m` and admissible exponents `k`. -/
theorem shiftedContMZVReal_pos {r : ℕ} (m k : Fin r → ℕ) (hm : ∀ j, 1 ≤ m j)
    (hk : (fun j ↦ (k j : ℝ)) ∈ cmzvRealConvRegion r) : 0 < shiftedContMZVReal m k := by
  rw [shiftedContMZVReal_def]
  have hm_pos : ∀ j, (0 : ℝ) < (m j : ℝ) := fun j ↦ by exact_mod_cast Nat.succ_le_iff.mp (hm j)
  let D : Set (Fin r → ℝ) := shiftedCmzvDomain (fun j ↦ (m j : ℝ))
  have hint : IntegrableOn (cmzvRealIntegrand k) D :=
    integrableOn_cmzvRealIntegrand_shifted m k hm hk
  have hpos_on : ∀ x ∈ D, 0 < cmzvRealIntegrand k x := fun x hx ↦
    Finset.prod_pos fun j _ ↦ inv_pos.mpr (pow_pos
      (sum_Iic_pos_of_pos (fun i ↦ (hm_pos i).trans_le (mem_shiftedCmzvDomain_iff.mp hx i)) j) _)
  let box : Set (Fin r → ℝ) := Set.univ.pi fun j : Fin r ↦ Set.Ioo (m j : ℝ) ((m j : ℝ) + 1)
  have hbox_sub : box ⊆ D := fun x hx ↦ mem_shiftedCmzvDomain_iff.mpr fun j ↦ (hx j trivial).1.le
  have hbox_pos_meas : 0 < volume box := by
    rw [volume_pi, Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      simp [Real.volume_Ioo])
  refine setIntegral_pos_iff_support_of_nonneg_ae ?_ hint |>.mpr ?_
  · filter_upwards [ae_restrict_mem (measurableSet_shiftedCmzvDomain _)] with x hx
    exact (hpos_on x hx).le
  · have hsub_sup : box ⊆ Function.support (cmzvRealIntegrand k) := fun x hx ↦
      (hpos_on x (hbox_sub hx)).ne'
    exact hbox_pos_meas.trans_le (measure_mono (Set.subset_inter hsub_sup hbox_sub))

/-- Positivity of `contMZVReal k` for admissible exponents `k`. -/
theorem contMZVReal_pos {r : ℕ} {k : Fin r → ℕ}
    (hk : (fun j ↦ (k j : ℝ)) ∈ cmzvRealConvRegion r) : 0 < contMZVReal k := by
  simpa only [shiftedContMZVReal_ones] using
    shiftedContMZVReal_pos (fun _ ↦ 1) k (fun _ ↦ le_rfl) hk

/-- Upper bound on the complex norm `‖contMZV s‖` for `1 ≤ r` and `s ∈ cmzvConvRegion r`. -/
theorem norm_contMZV_le {r : ℕ} {s : Fin r → ℂ} (hr : 1 ≤ r) (hs : s ∈ cmzvConvRegion r) :
    ‖contMZV s‖ ≤ ∏ i : Fin r, (∑ j ∈ Finset.Ici i, (s j).re - ((r - i.1 : ℕ) : ℝ))⁻¹ := by
  have hm : ∀ _ : Fin r, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hbound := (shiftedCmzv_integrable_and_bound r (fun _ ↦ 1)
    (fun j ↦ (s j).re) hm (cmzvConvRegion_re_mem_real hs)).2 hr
  have h1 : (1 : ℝ) ^ (-(∑ j : Fin r, (s j).re - r)) = 1 := Real.one_rpow _
  rw [h1, one_mul] at hbound
  calc ‖contMZV s‖ = ‖∫ x in cmzvDomain r, cmzvIntegrand s x‖ := by rw [contMZV_def]
    _ ≤ ∫ x in cmzvDomain r, ‖cmzvIntegrand s x‖ := norm_integral_le_integral_norm _
    _ = ∫ x in cmzvDomain r, cmzvRealParamIntegrand (fun j ↦ (s j).re) x := by
        refine setIntegral_congr_fun (measurableSet_cmzvDomain r) fun x hx ↦ ?_
        exact norm_cmzvIntegrand_eq_of_pos s
          (fun j ↦ zero_lt_one.trans_le (mem_cmzvDomain_iff.mp hx j))
    _ ≤ ∏ i : Fin r, (∑ j ∈ Finset.Ici i, (s j).re - ((r - i.1 : ℕ) : ℝ))⁻¹ := hbound

/-- Strict finite-box bound on $[1, M]^r$ with $M > 1$ and $r \ge 1$:
$\left|\int_{[1, M]^r} \cdots \right| <
\prod_{i=1}^r (\mathrm{Re}(s_i + \cdots + s_r) - (r - i + 1))^{-1}$. -/
theorem norm_contMZV_Icc_lt {r : ℕ} {s : Fin r → ℂ} (hr : 1 ≤ r) {M : ℝ} (hM : 1 < M)
    (hs : s ∈ cmzvConvRegion r) :
    ‖∫ x in Set.univ.pi fun _ : Fin r ↦ Set.Icc (1 : ℝ) M, cmzvIntegrand s x‖ <
      ∏ i : Fin r, (∑ j ∈ Finset.Ici i, (s j).re - ((r - i.1 : ℕ) : ℝ))⁻¹ := by
  let B : Set (Fin r → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (1 : ℝ) M
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hB_sub : B ⊆ cmzvDomain r := fun x hx j _ ↦ (hx j trivial).1
  let σ : Fin r → ℝ := fun j ↦ (s j).re
  have hm : ∀ _ : Fin r, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hσ_int : IntegrableOn (cmzvRealParamIntegrand σ) (cmzvDomain r) :=
    integrableOn_cmzvRealParamIntegrand_shifted hm (cmzvConvRegion_re_mem_real hs)
  let tail : Set (Fin r → ℝ) := cmzvDomain r \ B
  have htail_meas : MeasurableSet tail := (measurableSet_cmzvDomain r).diff hB_meas
  let far : Set (Fin r → ℝ) := Set.univ.pi fun _ : Fin r ↦ Set.Ioi (M + 1)
  have hfar_dom : ∀ x ∈ far, x ∈ cmzvDomain r := fun x hx ↦ mem_cmzvDomain_iff.mpr fun j ↦ by
    have hj : M + 1 < x j := mem_Ioi.mp (hx j trivial)
    linarith
  have hfar_sub : far ⊆ tail := fun x hx ↦ ⟨hfar_dom x hx, fun hxB ↦ by
    have h0 : x ⟨0, hr⟩ ≤ M := (hxB ⟨0, hr⟩ trivial).2
    have h1 : M + 1 < x ⟨0, hr⟩ := mem_Ioi.mp (hx ⟨0, hr⟩ trivial)
    linarith⟩
  have hfar_pos_meas : 0 < volume far := by
    rw [volume_pi, Measure.pi_pi]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by simp [Real.volume_Ioi])
  have hpos_on : ∀ x ∈ cmzvDomain r, 0 < cmzvRealParamIntegrand σ x := fun x hx ↦
    Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos
      (sum_Iic_pos_of_pos (fun i ↦ zero_lt_one.trans_le (mem_cmzvDomain_iff.mp hx i)) j) _
  have htail_pos : 0 < ∫ x in tail, cmzvRealParamIntegrand σ x := by
    have hfar_le : (0 : ℝ) < ∫ x in far, cmzvRealParamIntegrand σ x := by
      refine setIntegral_pos_iff_support_of_nonneg_ae ?_
        (hσ_int.mono_set (hfar_sub.trans Set.sdiff_subset)) |>.mpr ?_
      · filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)]
          with x hx
        exact (hpos_on x (hfar_dom x hx)).le
      · have hsub_sup : far ⊆ Function.support (cmzvRealParamIntegrand σ) := fun x hx ↦
          (hpos_on x (hfar_dom x hx)).ne'
        rw [Set.inter_eq_right.mpr hsub_sup]
        exact hfar_pos_meas
    calc (0 : ℝ) < ∫ x in far, cmzvRealParamIntegrand σ x := hfar_le
      _ ≤ ∫ x in tail, cmzvRealParamIntegrand σ x := by
          refine setIntegral_mono_set (hσ_int.mono_set Set.sdiff_subset) ?_
            hfar_sub.eventuallySubset
          filter_upwards [ae_restrict_mem htail_meas] with x hx
          exact (hpos_on x hx.1).le
  have hdisj : Disjoint B tail := disjoint_sdiff_self_right
  have hunion : B ∪ tail = cmzvDomain r := Set.union_sdiff_cancel hB_sub
  have hsplit : (∫ x in cmzvDomain r, cmzvRealParamIntegrand σ x) =
      (∫ x in B, cmzvRealParamIntegrand σ x) +
        (∫ x in tail, cmzvRealParamIntegrand σ x) := by
    rw [← hunion, setIntegral_union hdisj htail_meas (hσ_int.mono_set hB_sub)
      (hσ_int.mono_set Set.sdiff_subset)]
  have hnorm_le : ‖∫ x in B, cmzvIntegrand s x‖ ≤ ∫ x in B, cmzvRealParamIntegrand σ x := by
    calc ‖∫ x in B, cmzvIntegrand s x‖ ≤ ∫ x in B, ‖cmzvIntegrand s x‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ x in B, cmzvRealParamIntegrand σ x :=
          setIntegral_congr_fun hB_meas fun x hx ↦ norm_cmzvIntegrand_eq_of_pos s
            (fun j ↦ zero_lt_one.trans_le (hB_sub hx j trivial))
  have hupper := (shiftedCmzv_integrable_and_bound r (fun _ ↦ 1) σ hm
    (cmzvConvRegion_re_mem_real hs)).2 hr
  have h1 : (1 : ℝ) ^ (-(∑ j : Fin r, σ j - r)) = 1 := Real.one_rpow _
  rw [h1, one_mul, ← cmzvDomain_eq_shiftedCmzvDomain] at hupper
  linarith

/-- Exhaustion limit: $\lim_{M \to +\infty} \int_{[1, M]^r} \cdots = \zeta^{\mathcal{C}}(s)$
for every $s \in \mathrm{cmzvConvRegion}\,r$. -/
theorem tendsto_integral_Icc_contMZV {r : ℕ} {s : Fin r → ℂ} (hs : s ∈ cmzvConvRegion r) :
    Tendsto (fun M : ℝ ↦ ∫ x in Set.univ.pi fun _ : Fin r ↦ Set.Icc (1 : ℝ) M,
        cmzvIntegrand s x)
      atTop (𝓝 (contMZV s)) := by
  have hm : ∀ _ : Fin r, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  have hreal : IntegrableOn (cmzvRealParamIntegrand (fun j ↦ (s j).re)) (cmzvDomain r) :=
    integrableOn_cmzvRealParamIntegrand_shifted hm (cmzvConvRegion_re_mem_real hs)
  let B : ℝ → Set (Fin r → ℝ) := fun M ↦ Set.univ.pi fun _ : Fin r ↦ Set.Icc (1 : ℝ) M
  have hB_sub : ∀ M, B M ⊆ cmzvDomain r := fun M x hx j _ ↦ (hx j trivial).1
  have hB_meas : ∀ M, MeasurableSet (B M) := fun M ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hind : ∀ M, (∫ x in B M, cmzvIntegrand s x) =
      ∫ x in cmzvDomain r, (B M).indicator (cmzvIntegrand s) x := fun M ↦ by
    conv_lhs => rw [← Set.inter_eq_right.mpr (hB_sub M), ← setIntegral_indicator (hB_meas M)]
  change Tendsto (fun M : ℝ ↦ ∫ x in B M, cmzvIntegrand s x) atTop (𝓝 (contMZV s))
  simp_rw [hind, contMZV_def]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun M x ↦ (B M).indicator (cmzvIntegrand s) x)
    (cmzvRealParamIntegrand (fun j ↦ (s j).re)) ?_ ?_ hreal ?_
  · refine Filter.Eventually.of_forall fun M ↦ ?_
    exact (aestronglyMeasurable_cmzvIntegrand s hm).indicator (hB_meas M)
  · refine Filter.Eventually.of_forall fun M ↦ ?_
    filter_upwards [ae_restrict_mem (measurableSet_cmzvDomain r)] with x hx
    rw [norm_indicator_eq_indicator_norm]
    refine (Set.indicator_le_self' (fun _ _ ↦ norm_nonneg _) x).trans ?_
    exact (norm_cmzvIntegrand_eq_of_pos s
      (fun j ↦ zero_lt_one.trans_le (mem_cmzvDomain_iff.mp hx j))).le
  · filter_upwards [ae_restrict_mem (measurableSet_cmzvDomain r)] with x hx
    have hev : ∀ᶠ M in atTop, (B M).indicator (cmzvIntegrand s) x = cmzvIntegrand s x := by
      refine eventually_atTop.mpr ⟨∑ j : Fin r, x j + 1, fun M hM ↦ ?_⟩
      refine Set.indicator_of_mem (fun j _ ↦ ⟨mem_cmzvDomain_iff.mp hx j, ?_⟩) _
      have hle : x j ≤ ∑ i : Fin r, x i := Finset.single_le_sum
        (fun i _ ↦ zero_le_one.trans (mem_cmzvDomain_iff.mp hx i)) (Finset.mem_univ j)
      linarith
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private lemma log_mul_rpow_neg_le {t η : ℝ} (ht : 1 ≤ t) (hη : 0 < η) :
    Real.log t * t ^ (-η) ≤ η⁻¹ := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have hlog : Real.log (t ^ η) ≤ t ^ η - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos _)
  have hlog2 : η * Real.log t ≤ t ^ η := by
    rw [← Real.log_rpow ht_pos η]
    linarith
  have htη_pos : 0 < t ^ η := Real.rpow_pos_of_pos ht_pos η
  have hrpow_inv : t ^ (-η) = (t ^ η)⁻¹ := Real.rpow_neg ht_pos.le η
  calc Real.log t * t ^ (-η) = η⁻¹ * ((η * Real.log t) * (t ^ η)⁻¹) := by
        rw [hrpow_inv]; field_simp [hη.ne']
    _ ≤ η⁻¹ * (t ^ η * (t ^ η)⁻¹) := by gcongr
    _ = η⁻¹ := by rw [mul_inv_cancel₀ htη_pos.ne', mul_one]

private lemma cmzvIntegrand_hasFDerivAt {r : ℕ} {x : Fin r → ℝ} (hx : x ∈ cmzvDomain r)
    (s : Fin r → ℂ) :
    HasFDerivAt (fun w ↦ cmzvIntegrand w x)
      (-(cmzvIntegrand s x •
        ∑ j : Fin r, ((Real.log (∑ i ∈ Finset.Iic j, x i) : ℝ) : ℂ) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) j)) s := by
  have hpos : ∀ j, 1 ≤ ∑ i ∈ Finset.Iic j, x i := fun j ↦
    (mem_cmzvDomain_iff.mp hx j).trans (Finset.single_le_sum
      (fun i _ ↦ zero_le_one.trans (mem_cmzvDomain_iff.mp hx i)) (Finset.mem_Iic.mpr le_rfl))
  have hne : ∀ j, ((∑ i ∈ Finset.Iic j, x i : ℝ) : ℂ) ≠ 0 := fun j ↦
    Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le (hpos j)).ne'
  have hfac : ∀ j : Fin r, HasFDerivAt
      (fun w : Fin r → ℂ ↦ ((∑ i ∈ Finset.Iic j, x i : ℝ) : ℂ) ^ (-w j))
      (-(((∑ i ∈ Finset.Iic j, x i : ℝ) : ℂ) ^ (-s j)) •
        (((Real.log (∑ i ∈ Finset.Iic j, x i) : ℝ) : ℂ) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) j)) s := fun j ↦ by
    have hproj : HasFDerivAt (fun w : Fin r → ℂ ↦ -w j)
        (-(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) j)) s :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) j).hasFDerivAt.neg
    have hpow := hproj.const_cpow (c := ((∑ i ∈ Finset.Iic j, x i : ℝ) : ℂ)) (Or.inl (hne j))
    have hlog : Complex.log ((∑ i ∈ Finset.Iic j, x i : ℝ) : ℂ) =
        ((Real.log (∑ i ∈ Finset.Iic j, x i) : ℝ) : ℂ) :=
      (Complex.ofReal_log (zero_lt_one.trans_le (hpos j)).le).symm
    convert hpow using 1
    ext v
    simp only [neg_apply, smul_apply,
      ContinuousLinearMap.proj_apply, hlog, smul_eq_mul]
    ring
  have hprod := HasFDerivAt.finsetProd (u := Finset.univ)
    (g := fun j (w : Fin r → ℂ) ↦ ((∑ i ∈ Finset.Iic j, x i : ℝ) : ℂ) ^ (-w j))
    (g' := fun j ↦ -(((∑ i ∈ Finset.Iic j, x i : ℝ) : ℂ) ^ (-s j)) •
      (((Real.log (∑ i ∈ Finset.Iic j, x i) : ℝ) : ℂ) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) j))
    (fun j _ ↦ hfac j)
  have hprod_simp :
      (∑ j : Fin r, (∏ k ∈ Finset.univ.erase j,
          ((∑ i ∈ Finset.Iic k, x i : ℝ) : ℂ) ^ (-s k)) •
        (-(((∑ i ∈ Finset.Iic j, x i : ℝ) : ℂ) ^ (-s j)) •
          (((Real.log (∑ i ∈ Finset.Iic j, x i) : ℝ) : ℂ) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) j))) =
      -(cmzvIntegrand s x •
        ∑ j : Fin r, ((Real.log (∑ i ∈ Finset.Iic j, x i) : ℝ) : ℂ) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ ↦ ℂ) j) := by
    ext v
    simp only [FunLike.coe_sum, neg_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Finset.sum_apply, smul_eq_mul, cmzvIntegrand_apply]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k ↦ ((∑ i ∈ Finset.Iic k, x i : ℝ) : ℂ) ^ (-s k)) (Finset.mem_univ j)]
    ring
  simpa only [cmzvIntegrand_def, hprod_simp] using hprod

private noncomputable def cmzvFDerivFun (r : ℕ) (s : Fin r → ℂ) (x : Fin r → ℝ) :
    (Fin r → ℂ) →L[ℂ] ℂ :=
  -(cmzvIntegrand s x •
    ∑ j : Fin r, ((Real.log (∑ i ∈ Finset.Iic j, x i) : ℝ) : ℂ) •
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r ↦ ℂ) j)

private lemma norm_cmzvFDerivFun_le {r : ℕ} {s₀ : Fin r → ℂ} {η : ℝ} (hη_pos : 0 < η)
    {x : Fin r → ℝ} (hx : x ∈ cmzvDomain r) {s : Fin r → ℂ} (hs : s ∈ ball s₀ η) :
    ‖cmzvFDerivFun r s x‖ ≤
      (r : ℝ) * η⁻¹ * cmzvRealParamIntegrand (fun j ↦ (s₀ j).re - 2 * η) x := by
  let σ_dom : Fin r → ℝ := fun j ↦ (s₀ j).re - 2 * η
  have hpos : ∀ j, 1 ≤ ∑ i ∈ Finset.Iic j, x i := fun j ↦
    (mem_cmzvDomain_iff.mp hx j).trans (Finset.single_le_sum
      (fun i _ ↦ zero_le_one.trans (mem_cmzvDomain_iff.mp hx i)) (Finset.mem_Iic.mpr le_rfl))
  have hx_pos : ∀ k : Fin r, 0 < ∑ i ∈ Finset.Iic k, x i := fun k ↦
    zero_lt_one.trans_le (hpos k)
  have hre : ∀ k, (s₀ k).re - η < (s k).re := fun k ↦ by
    have h1 : |(s k).re - (s₀ k).re| ≤ ‖s k - s₀ k‖ := by
      simpa only [← Complex.sub_re] using Complex.abs_re_le_norm (s k - s₀ k)
    have h2 : ‖s k - s₀ k‖ < η := (norm_le_pi_norm (s - s₀) k).trans_lt (mem_ball_iff_norm.mp hs)
    linarith [abs_lt.mp (h1.trans_lt h2)]
  have hdom_nn : 0 ≤ cmzvRealParamIntegrand σ_dom x :=
    cmzvRealParamIntegrand_nonneg σ_dom x
      (fun i ↦ zero_lt_one.trans_le (mem_cmzvDomain_iff.mp hx i))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [cmzvFDerivFun, neg_apply, smul_apply, FunLike.coe_sum,
    ContinuousLinearMap.proj_apply, Finset.sum_apply, smul_eq_mul, norm_neg, norm_mul]
  have hterm_norm : ∀ j,
      ‖cmzvIntegrand s x‖ * ‖((Real.log (∑ i ∈ Finset.Iic j, x i) : ℝ) : ℂ) * v j‖ ≤
        η⁻¹ * cmzvRealParamIntegrand σ_dom x * ‖v‖ := fun j ↦ by
    rw [norm_cmzvIntegrand_eq_of_pos s
      (fun i ↦ zero_lt_one.trans_le (mem_cmzvDomain_iff.mp hx i)), norm_mul, Complex.norm_real]
    have hv : ‖v j‖ ≤ ‖v‖ := norm_le_pi_norm v j
    have hlog_nn : 0 ≤ Real.log (∑ i ∈ Finset.Iic j, x i) := Real.log_nonneg (hpos j)
    rw [Real.norm_of_nonneg hlog_nn]
    have hx_pow_le : ∀ k : Fin r,
        (∑ i ∈ Finset.Iic k, x i) ^ (-(s k).re) ≤ (∑ i ∈ Finset.Iic k, x i) ^ (-σ_dom k) :=
      fun k ↦ Real.rpow_le_rpow_of_exponent_le (hpos k) (by dsimp [σ_dom]; linarith [hre k])
    have hx_prod_j : cmzvRealParamIntegrand (fun j ↦ (s j).re) x *
          Real.log (∑ i ∈ Finset.Iic j, x i) ≤
        η⁻¹ * cmzvRealParamIntegrand σ_dom x := by
      rw [cmzvRealParamIntegrand_apply, cmzvRealParamIntegrand_apply,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ (fun k ↦ (∑ i ∈ Finset.Iic k, x i) ^ (-σ_dom k))
          (Finset.mem_univ j)]
      have hj_le : (∑ i ∈ Finset.Iic j, x i) ^ (-(s j).re) * Real.log (∑ i ∈ Finset.Iic j, x i) ≤
          η⁻¹ * (∑ i ∈ Finset.Iic j, x i) ^ (-σ_dom j) := by
        have hexp : -(s j).re ≤ -σ_dom j - η := by dsimp [σ_dom]; linarith [hre j]
        calc (∑ i ∈ Finset.Iic j, x i) ^ (-(s j).re) * Real.log (∑ i ∈ Finset.Iic j, x i)
            ≤ (∑ i ∈ Finset.Iic j, x i) ^ (-σ_dom j - η) *
                Real.log (∑ i ∈ Finset.Iic j, x i) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (hpos j) hexp) hlog_nn
          _ = (∑ i ∈ Finset.Iic j, x i) ^ (-σ_dom j) *
                (Real.log (∑ i ∈ Finset.Iic j, x i) * (∑ i ∈ Finset.Iic j, x i) ^ (-η)) := by
              rw [sub_eq_add_neg, Real.rpow_add (hx_pos j)]; ring
          _ ≤ (∑ i ∈ Finset.Iic j, x i) ^ (-σ_dom j) * η⁻¹ :=
              mul_le_mul_of_nonneg_left (log_mul_rpow_neg_le (hpos j) hη_pos)
                (Real.rpow_nonneg (hx_pos j).le _)
          _ = η⁻¹ * (∑ i ∈ Finset.Iic j, x i) ^ (-σ_dom j) := mul_comm _ _
      have herase_le : ∏ k ∈ Finset.univ.erase j, (∑ i ∈ Finset.Iic k, x i) ^ (-(s k).re) ≤
          ∏ k ∈ Finset.univ.erase j, (∑ i ∈ Finset.Iic k, x i) ^ (-σ_dom k) :=
        Finset.prod_le_prod₀ (fun k _ ↦ Real.rpow_nonneg (hx_pos k).le _) fun k _ ↦ hx_pow_le k
      have hσ_nn : 0 ≤ η⁻¹ * (∑ i ∈ Finset.Iic j, x i) ^ (-σ_dom j) :=
        mul_nonneg (inv_nonneg.mpr hη_pos.le) (Real.rpow_nonneg (hx_pos j).le _)
      calc (∑ i ∈ Finset.Iic j, x i) ^ (-(s j).re) *
              (∏ k ∈ Finset.univ.erase j, (∑ i ∈ Finset.Iic k, x i) ^ (-(s k).re)) *
              Real.log (∑ i ∈ Finset.Iic j, x i)
          = ((∑ i ∈ Finset.Iic j, x i) ^ (-(s j).re) * Real.log (∑ i ∈ Finset.Iic j, x i)) *
              ∏ k ∈ Finset.univ.erase j, (∑ i ∈ Finset.Iic k, x i) ^ (-(s k).re) := by ring
        _ ≤ (η⁻¹ * (∑ i ∈ Finset.Iic j, x i) ^ (-σ_dom j)) *
              ∏ k ∈ Finset.univ.erase j, (∑ i ∈ Finset.Iic k, x i) ^ (-σ_dom k) :=
            mul_le_mul hj_le herase_le (Finset.prod_nonneg fun k _ ↦
              Real.rpow_nonneg (hx_pos k).le _) hσ_nn
        _ = η⁻¹ * ((∑ i ∈ Finset.Iic j, x i) ^ (-σ_dom j) *
              ∏ k ∈ Finset.univ.erase j, (∑ i ∈ Finset.Iic k, x i) ^ (-σ_dom k)) := by ring
    calc cmzvRealParamIntegrand (fun j ↦ (s j).re) x * (Real.log (∑ i ∈ Finset.Iic j, x i) * ‖v j‖)
        = (cmzvRealParamIntegrand (fun j ↦ (s j).re) x * Real.log (∑ i ∈ Finset.Iic j, x i)) *
            ‖v j‖ := by ring
      _ ≤ (η⁻¹ * cmzvRealParamIntegrand σ_dom x) * ‖v‖ :=
          mul_le_mul hx_prod_j hv (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hη_pos.le) hdom_nn)
  calc ‖cmzvIntegrand s x‖ * ‖∑ j : Fin r, ((Real.log (∑ i ∈ Finset.Iic j, x i) : ℝ) : ℂ) * v j‖
      ≤ ‖cmzvIntegrand s x‖ * ∑ j : Fin r,
          ‖((Real.log (∑ i ∈ Finset.Iic j, x i) : ℝ) : ℂ) * v j‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ = ∑ j : Fin r, ‖cmzvIntegrand s x‖ *
          ‖((Real.log (∑ i ∈ Finset.Iic j, x i) : ℝ) : ℂ) * v j‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ _j : Fin r, η⁻¹ * cmzvRealParamIntegrand σ_dom x * ‖v‖ :=
        Finset.sum_le_sum fun j _ ↦ hterm_norm j
    _ = ((r : ℝ) * η⁻¹ * cmzvRealParamIntegrand σ_dom x) * ‖v‖ := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

/-- **Holomorphicity on the convergence domain**: `contMZV` is complex-analytic on
`cmzvConvRegion r`. -/
theorem analyticOnNhd_contMZV (r : ℕ) : AnalyticOnNhd ℂ (contMZV (r := r)) (cmzvConvRegion r) := by
  refine DifferentiableOn.analyticOnNhd_of_finiteDimensional ?_ (isOpen_cmzvConvRegion r)
  intro s₀ hs₀
  cases r with
  | zero =>
    have hconst : contMZV (r := 0) = fun _ ↦ (1 : ℂ) := by
      ext s; rw [contMZV_def]
      have huniv : cmzvDomain 0 = Set.univ := Set.eq_univ_of_forall fun _ j ↦ Fin.elim0 j
      rw [huniv]
      simp [volume_pi, Measure.pi_empty_univ, measureReal_def]
    rw [hconst]
    exact (differentiableAt_const (1 : ℂ)).differentiableWithinAt
  | succ r' =>
    let margin : Fin (r' + 1) → ℝ := fun i ↦
      ∑ j ∈ Finset.Ici i, (s₀ j).re - (((r' + 1) - i.1 : ℕ) : ℝ)
    have hmargin_pos : ∀ i, 0 < margin i := fun i ↦ sub_pos.mpr (hs₀ i)
    let d : ℝ := Finset.univ.inf' Finset.univ_nonempty margin
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty margin
    have hd_pos : 0 < d := by dsimp [d]; rw [hi₀]; exact hmargin_pos i₀
    let η : ℝ := d / (4 * ((r' + 1 : ℕ) : ℝ))
    have hη_pos : 0 < η := by positivity
    let σ_dom : Fin (r' + 1) → ℝ := fun j ↦ (s₀ j).re - 2 * η
    have hσ_dom : σ_dom ∈ cmzvRealConvRegion (r' + 1) := fun i ↦ by
      have hcard_le : ((Finset.Ici i).card : ℝ) ≤ (r' + 1 : ℕ) := by
        exact_mod_cast (Finset.Ici i).card_le_univ.trans_eq (Fintype.card_fin _)
      have hsum : ∑ j ∈ Finset.Ici i, σ_dom j =
          (∑ j ∈ Finset.Ici i, (s₀ j).re) - ((Finset.Ici i).card : ℝ) * (2 * η) := by
        simp [σ_dom, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hd_le : d ≤ margin i := Finset.inf'_le _ (Finset.mem_univ i)
      have h2rη : (r' + 1 : ℕ) * (2 * η) = d / 2 := by dsimp [η]; field_simp; ring
      nlinarith
    have hm : ∀ _ : Fin (r' + 1), (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
    have hdom_int : IntegrableOn (cmzvRealParamIntegrand σ_dom) (cmzvDomain (r' + 1)) :=
      integrableOn_cmzvRealParamIntegrand_shifted hm hσ_dom
    let bound : (Fin (r' + 1) → ℝ) → ℝ := fun x ↦
      ((r' + 1 : ℕ) : ℝ) * η⁻¹ * cmzvRealParamIntegrand σ_dom x
    have hbound_int : IntegrableOn bound (cmzvDomain (r' + 1)) := hdom_int.const_mul _
    have hL_meas : AEStronglyMeasurable (cmzvFDerivFun (r' + 1) s₀)
        (volume.restrict (cmzvDomain (r' + 1))) := by
      have hcont : ContinuousOn (cmzvFDerivFun (r' + 1) s₀) (cmzvDomain (r' + 1)) := by
        refine ContinuousOn.neg (ContinuousOn.smul (continuousOn_cmzvIntegrand s₀ hm) ?_)
        refine continuousOn_finsetSum _ fun j _ ↦ ContinuousOn.smul
          (f := fun x : Fin (r' + 1) → ℝ ↦ ((Real.log (∑ i ∈ Finset.Iic j, x i) : ℝ) : ℂ))
          (g := fun _ ↦ ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (r' + 1) ↦ ℂ) j)
          ?_ continuousOn_const
        exact Complex.continuous_ofReal.comp_continuousOn
          (ContinuousOn.log (continuousOn_finsetSum _ fun i _ ↦ (continuous_apply i).continuousOn)
            fun x hx ↦ (sum_Iic_pos_of_pos (fun i ↦ zero_lt_one.trans_le
              (mem_cmzvDomain_iff.mp hx i)) j).ne')
      exact hcont.aestronglyMeasurable (measurableSet_cmzvDomain _)
    have hasF := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
      (F := fun s x ↦ cmzvIntegrand s x) (F' := cmzvFDerivFun (r' + 1)) (x₀ := s₀)
      (s := ball s₀ η) (μ := volume.restrict (cmzvDomain (r' + 1))) (bound := bound)
      (ball_mem_nhds s₀ hη_pos)
      (Filter.eventually_of_mem (ball_mem_nhds s₀ hη_pos) fun s _ ↦
        aestronglyMeasurable_cmzvIntegrand s hm)
      (integrableOn_cmzvIntegrand hs₀)
      hL_meas
      (by
        filter_upwards [ae_restrict_mem (measurableSet_cmzvDomain (r' + 1))] with x hx s hs
        exact norm_cmzvFDerivFun_le hη_pos hx hs)
      hbound_int
      (by
        filter_upwards [ae_restrict_mem (measurableSet_cmzvDomain (r' + 1))] with x hx s _
        exact cmzvIntegrand_hasFDerivAt hx s)
    change HasFDerivAt contMZV _ s₀ at hasF
    exact hasF.differentiableAt.differentiableWithinAt

end Convergence

/-! ### 3. Depth-1 Evaluations and One-Dimensional Tail Integration Helpers -/

section DepthOne

/-- One-dimensional shifted power integral
$\int_a^\infty (T + z)^{-k}\,dz = \frac{1}{(k - 1)(T + a)^{k - 1}}$
for natural exponents $k \ge 2$ and $T + a > 0$. -/
theorem integral_Ici_add_natCast_pow {a T : ℝ} {k : ℕ} (hk : 2 ≤ k) (haT : 0 < T + a) :
    ∫ z in Set.Ici a, ((T + z) ^ k)⁻¹ = (((k : ℝ) - 1)⁻¹) * ((T + a) ^ (k - 1))⁻¹ := by
  have hkt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  have h1 := integral_Ici_add_rpow (a := a) (T := T) hkt haT
  rw [show ∫ z in Set.Ici a, ((T + z) ^ k)⁻¹ = ∫ z in Set.Ici a, (T + z) ^ (-(k : ℝ)) from
    setIntegral_congr_fun measurableSet_Ici fun z hz ↦ by
      have hz_pos : 0 < T + z := by linarith [mem_Ici.mp hz]
      rw [Real.rpow_neg hz_pos.le, Real.rpow_natCast]]
  rw [h1]
  congr 1
  rw [Real.rpow_neg haT.le, ← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ k), Real.rpow_natCast]

/-- Exact evaluation at depth $1$: $\zeta^{\mathcal{C}}(s) = \frac{1}{s - 1}$ for
$\mathrm{Re}(s) > 1$. -/
theorem contMZV_singleton {s : ℂ} (hs : 1 < s.re) : contMZV (fun _ : Fin 1 ↦ s) = (s - 1)⁻¹ := by
  rw [contMZV_def]
  let em := MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)
  have hmp : MeasurePreserving em volume volume := volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)
  have hpre : em.symm ⁻¹' cmzvDomain 1 = Set.Ici (1 : ℝ) := by
    ext u; simp [em, mem_cmzvDomain_iff]
  rw [← hmp.symm.setIntegral_preimage_emb em.symm.measurableEmbedding
    (cmzvIntegrand fun _ : Fin 1 ↦ s) (cmzvDomain 1), hpre,
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  have hintegrand : (fun u : ℝ ↦ cmzvIntegrand (fun _ : Fin 1 ↦ s) (em.symm u)) =
      fun u : ℝ ↦ (u : ℂ) ^ (-s) := by
    ext u; simp [em, cmzvIntegrand_apply]
  rw [hintegrand, integral_Ioi_cpow_of_lt (a := -s) (c := (1 : ℝ))
    (by linarith [Complex.neg_re s]) zero_lt_one]
  simp only [Complex.ofReal_one, Complex.one_cpow]
  rw [neg_div, one_div, ← inv_neg]
  congr 1
  ring

/-- Real depth-$1$ evaluation: $\zeta^{\mathcal{C}}(k) = \frac{1}{k - 1}$ for $k \ge 2$. -/
theorem contMZVReal_singleton {k : ℕ} (hk : 2 ≤ k) :
    contMZVReal (fun _ : Fin 1 ↦ k) = ((k : ℝ) - 1)⁻¹ := by
  apply Complex.ofReal_injective
  rw [ofReal_contMZVReal, contMZV_singleton (by exact_mod_cast (by omega : 1 < k))]
  push_cast
  rfl

/-- Depth-$1$ evaluation $\zeta^{\mathcal{C}}(1 + k) = \frac{1}{k}$ for $k \ge 1$. -/
theorem contMZVList_singleton_one_add {k : ℕ} (hk : 1 ≤ k) :
    contMZVList [1 + k] = (k : ℝ)⁻¹ := by
  rw [contMZVList_def]
  have hfun : (fun j : Fin [1 + k].length ↦ ([1 + k] : List ℕ)[j]) = fun _ : Fin 1 ↦ 1 + k := by
    ext j; fin_cases j; rfl
  rw [hfun, contMZVReal_singleton (by omega)]
  push_cast
  ring_nf

end DepthOne

end Papers.arxiv_2111_15062
