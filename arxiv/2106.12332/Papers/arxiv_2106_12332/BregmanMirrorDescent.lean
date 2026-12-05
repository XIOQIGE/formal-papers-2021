module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Kuen Cheung, Stefanos Leonardos,
   Georgios Piliouras, Shyam Sridhar, "From Griefing to Stability in Blockchain Mining
   Economies", arXiv:2106.12332 (v1), https://arxiv.org/abs/2106.12332. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12332.FisherMarket
public import Papers.arxiv_2106_12332.KLRefinement

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# 1-Bregman Convexity of the Reduced Shmyrev Objective and Negative-$\rho$ Breakdown

Proofs of the differential-geometric and Bregman-convexity properties of the reduced Shmyrev
objective `shmyrevObj` on quasi-CES Fisher markets from Appendix B of `arXiv:2106.12332v1` (*From
Griefing to Stability in Blockchain Mining Economies* by Yun Kuen Cheung, Stefanos Leonardos,
Georgios Piliouras, and Shyam Sridhar), building on `Papers.arxiv_2106_12332.KLRefinement`
under standard Lean axioms:

- **Exact derivatives and Bregman residual decomposition**: partial derivatives (`shmyrevPartial`),
  linear and Fréchet derivatives (`shmyrevGrad`, `shmyrevFDeriv`, `hasFDerivAt_shmyrevObj`,
  `hasDerivAt_shmyrevObj_line`), and exact decomposition of the Bregman residual
  (`shmyrevObj_bregman_residual_eq`, `bregmanDiv_shmyrevObj_eq`).
- **1-Bregman convexity for $0 < \rho_i \le 1$**: two-sided Bregman divergence sandwich
  $0 \le d_F(b', b) \le d_{h_\rho}(b', b)$ (`bregmanDiv_shmyrevObj_bounds`), 1-Bregman convexity
  (`isLBregmanConvexOn_shmyrevObj`), and global convexity (`convexOn_shmyrevObj`).
- **Negative-$\rho$ non-convexity and non-concavity**: failure of concavity for all positive
  budgets (`not_concaveOn_shmyrevObj`) and failure of convexity for $\rho_i < 0$
  (`not_convexOn_shmyrevObj_of_rho_neg`, `neither_convexOn_nor_concaveOn_shmyrevObj_of_rho_neg`).

## Main declarations

- `Papers.arxiv_2106_12332.shmyrevPartial`, `Papers.arxiv_2106_12332.shmyrevGrad`,
  `Papers.arxiv_2106_12332.shmyrevFDeriv`, `Papers.arxiv_2106_12332.hasFDerivAt_shmyrevObj`,
  `Papers.arxiv_2106_12332.hasDerivAt_shmyrevObj_line`
- `Papers.arxiv_2106_12332.shmyrevObj_bregman_residual_eq`,
  `Papers.arxiv_2106_12332.bregmanDiv_shmyrevObj_eq`,
  `Papers.arxiv_2106_12332.bregmanDiv_shmyrevObj_bounds`,
  `Papers.arxiv_2106_12332.isLBregmanConvexOn_shmyrevObj`,
  `Papers.arxiv_2106_12332.convexOn_shmyrevObj`
- `Papers.arxiv_2106_12332.not_convexOn_shmyrevObj_of_rho_neg`,
  `Papers.arxiv_2106_12332.not_concaveOn_shmyrevObj`,
  `Papers.arxiv_2106_12332.neither_convexOn_nor_concaveOn_shmyrevObj_of_rho_neg`

## Source correspondence

- `Griefing_arxiv.tex`, `arXiv:2106.12332v1`:
  - `\label{lem:one-Bregman-convex-quasiCES}`, `\label{eq:two}`:
    `shmyrevPartial`, `shmyrevGrad`, `shmyrevFDeriv`, `hasFDerivAt_shmyrevObj`,
    `shmyrevObj_bregman_residual_eq`, `bregmanDiv_shmyrevObj_eq`,
    `bregmanDiv_shmyrevObj_bounds`, `isLBregmanConvexOn_shmyrevObj`, `convexOn_shmyrevObj`.
  - `\label{eq:negative-rho}`: `not_convexOn_shmyrevObj_of_rho_neg`,
    `not_concaveOn_shmyrevObj`, `neither_convexOn_nor_concaveOn_shmyrevObj_of_rho_neg`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_12332

open scoped BigOperators

variable {ι κ : Type*}

private lemma line_combo_eq {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) (τ : ℝ) :
    (1 - τ) • a + τ • b = a + τ • (b - a) := by
  rw [sub_smul, one_smul, smul_sub]
  abel

private lemma deriv_le_sub_of_convexOn_line {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {f : E → ℝ} (hf : ConvexOn ℝ C f) {a b : E} (ha : a ∈ C) (hb : b ∈ C)
    {d : ℝ} (hd : HasDerivAt (fun τ : ℝ ↦ f (a + τ • (b - a))) d 0) :
    d ≤ f b - f a := by
  let φ : ℝ → ℝ := fun τ ↦ f (a + τ • (b - a))
  have hφ0 : φ 0 = f a := by simp [φ]
  have hnotMem : (0 : ℝ) ∉ Set.Ioi (0 : ℝ) := by simp
  have htend : Filter.Tendsto (slope φ 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds d) :=
    (hasDerivWithinAt_iff_tendsto_slope' hnotMem).mp hd.hasDerivWithinAt
  have hev : ∀ᶠ τ in nhdsWithin (0 : ℝ) (Set.Ioi 0), slope φ 0 τ ≤ f b - f a := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ hτ
    have hconv := hf.2 ha hb (sub_nonneg.mpr hτ.2.le) hτ.1.le (sub_add_cancel 1 τ)
    rw [line_combo_eq] at hconv
    simp only [slope, vsub_eq_sub, sub_zero, smul_eq_mul, hφ0]
    rw [inv_mul_le_iff₀ hτ.1]
    have hlin : (1 - τ) • f a + τ • f b - f a = τ * (f b - f a) := by
      simp only [smul_eq_mul]
      ring
    linarith [hconv]
  exact le_of_tendsto htend hev

private theorem convex_buyerBudgetSet [Fintype κ] (Ki : ℝ) :
    Convex ℝ (buyerBudgetSet (κ := κ) Ki) := by
  intro x hx y hy u v hu hv huv
  rw [mem_buyerBudgetSet_iff] at hx hy ⊢
  refine ⟨fun j ↦ add_nonneg (mul_nonneg hu (hx.1 j)) (mul_nonneg hv (hy.1 j)), ?_⟩
  calc
    ∑ j, (u • x + v • y) j = u * (∑ j, x j) + v * (∑ j, y j) := by
      simp [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ u * Ki + v * Ki := add_le_add (mul_le_mul_of_nonneg_left hx.2 hu)
        (mul_le_mul_of_nonneg_left hy.2 hv)
    _ = Ki := by linear_combination Ki * huv

private theorem convex_shmyrevDomain [Fintype κ] (K : ι → ℝ) :
    Convex ℝ (shmyrevDomain (κ := κ) K) := by
  intro x hx y hy u v hu hv huv
  rw [shmyrevDomain_def] at hx hy ⊢
  intro i
  exact convex_buyerBudgetSet (K i) (hx i) (hy i) hu hv huv

private lemma mul_log_sub_mul_log_sub_log_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log x - y * Real.log y - Real.log y * (x - y) =
      Optimization.klDivergenceScalar x y + (x - y) := by
  rw [Optimization.klDivergenceScalar_def]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
    ring
  · rw [Real.log_div hx_pos.ne' hy.ne']
    ring

private lemma hasFDerivAt_fun_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y + g y) (f' + g') x := by
  have h : (fun y ↦ f y + g y) = f + g := by ext y; rfl
  rw [h]
  exact hf.add hg

private lemma hasFDerivAt_fun_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y - g y) (f' - g') x := by
  have h : (fun y ↦ f y - g y) = f - g := by ext y; rfl
  rw [h]
  exact hf.sub hg

private lemma hasFDerivAt_fun_sum {E γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset γ) {φ : γ → E → ℝ} {φ' : γ → E →L[ℝ] ℝ} {x : E}
    (hφ : ∀ i ∈ s, HasFDerivAt (φ i) (φ' i) x) :
    HasFDerivAt (fun y ↦ ∑ i ∈ s, φ i y) (∑ i ∈ s, φ' i) x := by
  have h : (fun y ↦ ∑ i ∈ s, φ i y) = ∑ i ∈ s, φ i := by ext y; simp
  rw [h]
  exact HasFDerivAt.sum hφ

/-! ### 1-Bregman Convexity of `shmyrevObj` and Negative-$\rho$ Non-Convexity -/

/-- Partial derivative $\frac{\partial F}{\partial b_{ij}}$ of the reduced Shmyrev objective
`shmyrevObj` at an interior spending matrix $b > 0$. -/
noncomputable def shmyrevPartial [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ : ι → ℝ) (b : ι → κ → ℝ) (i : ι) (j : κ) : ℝ :=
  -(1 / ρ i) * Real.log (v i j) + ((1 - ρ i) / ρ i) * Real.log (b i j) +
    Real.log (marketPrice b j) - ((1 - ρ i) / ρ i) * Real.log (totalSpent b i)

theorem shmyrevPartial_def [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ : ι → ℝ) (b : ι → κ → ℝ) (i : ι) (j : κ) :
    shmyrevPartial v ρ b i j =
      -(1 / ρ i) * Real.log (v i j) + ((1 - ρ i) / ρ i) * Real.log (b i j) +
        Real.log (marketPrice b j) - ((1 - ρ i) / ρ i) * Real.log (totalSpent b i) := by rfl

/-- Linear gradient functional $\langle \nabla F(b), u \rangle = \sum_{i, j}
\frac{\partial F}{\partial b_{ij}}(b) \, u_{ij}$ of `shmyrevObj`. -/
noncomputable def shmyrevGrad [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ : ι → ℝ) (b : ι → κ → ℝ) : (ι → κ → ℝ) →ₗ[ℝ] ℝ where
  toFun u := ∑ i, ∑ j, shmyrevPartial v ρ b i j * u i j
  map_add' u w := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

@[simp]
theorem shmyrevGrad_apply [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ : ι → ℝ) (b u : ι → κ → ℝ) :
    shmyrevGrad v ρ b u = ∑ i, ∑ j, shmyrevPartial v ρ b i j * u i j := by rfl

/-- Continuous linear Fréchet derivative of `shmyrevObj` at $b$. -/
noncomputable def shmyrevFDeriv [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ : ι → ℝ) (b : ι → κ → ℝ) : (ι → κ → ℝ) →L[ℝ] ℝ :=
  ∑ i, ∑ j, shmyrevPartial v ρ b i j •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ κ → ℝ) i))

theorem shmyrevFDeriv_apply [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ : ι → ℝ) (b u : ι → κ → ℝ) :
    shmyrevFDeriv v ρ b u = shmyrevGrad v ρ b u := by
  simp [shmyrevFDeriv, shmyrevGrad_apply]

theorem shmyrevFDeriv_toLinearMap [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ : ι → ℝ) (b : ι → κ → ℝ) :
    (shmyrevFDeriv v ρ b).toLinearMap = shmyrevGrad v ρ b := by
  ext u
  exact shmyrevFDeriv_apply v ρ b u

private lemma marketPrice_pos_of_pos [Fintype ι] [Nonempty ι] {b : ι → κ → ℝ}
    (hb : ∀ i j, 0 < b i j) (j : κ) : 0 < marketPrice b j := by
  rw [marketPrice_def]
  exact Finset.sum_pos (fun i _ ↦ hb i j) Finset.univ_nonempty

private lemma totalSpent_pos_of_pos [Fintype κ] [Nonempty κ] {b : ι → κ → ℝ}
    (hb : ∀ i j, 0 < b i j) (i : ι) : 0 < totalSpent b i := by
  rw [totalSpent_def]
  exact Finset.sum_pos (fun j _ ↦ hb i j) Finset.univ_nonempty

/-- Exact Fréchet derivative of `shmyrevObj v ρ K` at any strictly positive spending matrix `b`. -/
theorem hasFDerivAt_shmyrevObj [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (v : ι → κ → ℝ) (ρ K : ι → ℝ) {b : ι → κ → ℝ} (hb : ∀ i j, 0 < b i j) :
    HasFDerivAt (shmyrevObj v ρ K) (shmyrevFDeriv v ρ b) b := by
  let evalCLM (i : ι) (j : κ) : (ι → κ → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ κ → ℝ) i)
  have heval : ∀ i j, HasFDerivAt (fun x : ι → κ → ℝ ↦ x i j) (evalCLM i j) b := fun i j ↦
    (ContinuousLinearMap.hasFDerivAt
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) j)).comp b
      (ContinuousLinearMap.hasFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ κ → ℝ) i))
  have hprice : ∀ j, HasFDerivAt (fun x : ι → κ → ℝ ↦ marketPrice x j) (∑ i, evalCLM i j) b := by
    intro j
    have hfun : (fun x : ι → κ → ℝ ↦ marketPrice x j) = fun x ↦ ∑ i, x i j := by
      ext x; exact marketPrice_def x j
    rw [hfun]
    exact hasFDerivAt_fun_sum Finset.univ fun i _ ↦ heval i j
  have hspent : ∀ i, HasFDerivAt (fun x : ι → κ → ℝ ↦ totalSpent x i) (∑ j, evalCLM i j) b := by
    intro i
    have hfun : (fun x : ι → κ → ℝ ↦ totalSpent x i) = fun x ↦ ∑ j, x i j := by
      ext x; exact totalSpent_def x i
    rw [hfun]
    exact hasFDerivAt_fun_sum Finset.univ fun j _ ↦ heval i j
  have hterm1 :
      HasFDerivAt
        (fun x : ι → κ → ℝ ↦ ∑ i, ∑ j,
          (-(1 / ρ i) * x i j * Real.log (v i j) +
            ((1 - ρ i) / ρ i) * (x i j * Real.log (x i j))))
        (∑ i, ∑ j,
          ((-(1 / ρ i) * Real.log (v i j) +
              ((1 - ρ i) / ρ i) * (Real.log (b i j) + 1)) • evalCLM i j)) b := by
    refine hasFDerivAt_fun_sum Finset.univ fun i _ ↦
      hasFDerivAt_fun_sum Finset.univ fun j _ ↦ ?_
    have hlin :
        HasFDerivAt (fun x : ι → κ → ℝ ↦ -(1 / ρ i) * x i j * Real.log (v i j))
          ((-(1 / ρ i) * Real.log (v i j)) • evalCLM i j) b := by
      have hfun : (fun x : ι → κ → ℝ ↦ -(1 / ρ i) * x i j * Real.log (v i j)) =
          fun x ↦ (-(1 / ρ i) * Real.log (v i j)) * x i j := by ext x; ring
      rw [hfun]
      exact (heval i j).const_mul _
    have hml :
        HasFDerivAt (fun x : ι → κ → ℝ ↦ ((1 - ρ i) / ρ i) * (x i j * Real.log (x i j)))
          ((((1 - ρ i) / ρ i) * (Real.log (b i j) + 1)) • evalCLM i j) b := by
      have h1 := (Real.hasDerivAt_mul_log (hb i j).ne').comp_hasFDerivAt b (heval i j)
      simpa [smul_smul, mul_assoc] using h1.const_mul ((1 - ρ i) / ρ i)
    refine (hasFDerivAt_fun_add hlin hml).congr_fderiv ?_
    ext u; simp [add_smul]
  have hterm2 :
      HasFDerivAt (fun x : ι → κ → ℝ ↦ ∑ j, marketPrice x j * Real.log (marketPrice x j))
        (∑ j, (Real.log (marketPrice b j) + 1) • ∑ i, evalCLM i j) b := by
    refine hasFDerivAt_fun_sum Finset.univ fun j _ ↦ ?_
    have h1 :=
      (Real.hasDerivAt_mul_log (marketPrice_pos_of_pos hb j).ne').comp_hasFDerivAt b (hprice j)
    refine h1.congr_fderiv ?_
    ext u; simp
  have hterm3 :
      HasFDerivAt
        (fun x : ι → κ → ℝ ↦ ∑ i, (unspentBudget K x i +
          ((ρ i - 1) / ρ i) * (totalSpent x i * Real.log (totalSpent x i))))
        (∑ i, (-(∑ j, evalCLM i j) +
          (((ρ i - 1) / ρ i) * (Real.log (totalSpent b i) + 1)) • ∑ j, evalCLM i j)) b := by
    refine hasFDerivAt_fun_sum Finset.univ fun i _ ↦ ?_
    have hunspent : HasFDerivAt (fun x : ι → κ → ℝ ↦ unspentBudget K x i)
        (-(∑ j, evalCLM i j)) b := by
      have hfun : (fun x : ι → κ → ℝ ↦ unspentBudget K x i) = fun x ↦ K i - totalSpent x i := by
        ext x; exact unspentBudget_def K x i
      rw [hfun]
      refine (hasFDerivAt_fun_sub (hasFDerivAt_const (K i) b) (hspent i)).congr_fderiv ?_
      ext u; simp
    have hml : HasFDerivAt
        (fun x : ι → κ → ℝ ↦ ((ρ i - 1) / ρ i) * (totalSpent x i * Real.log (totalSpent x i)))
        ((((ρ i - 1) / ρ i) * (Real.log (totalSpent b i) + 1)) • ∑ j, evalCLM i j) b := by
      have h1 := ((Real.hasDerivAt_mul_log (totalSpent_pos_of_pos hb i).ne').comp_hasFDerivAt b
        (hspent i)).const_mul ((ρ i - 1) / ρ i)
      refine h1.congr_fderiv ?_
      ext u; simp [mul_assoc]
    exact hasFDerivAt_fun_add hunspent hml
  have hobj_fun : shmyrevObj v ρ K = fun x ↦
      ((∑ i, ∑ j, (-(1 / ρ i) * x i j * Real.log (v i j) +
          ((1 - ρ i) / ρ i) * (x i j * Real.log (x i j)))) +
        (∑ j, marketPrice x j * Real.log (marketPrice x j))) +
        ∑ i, (unspentBudget K x i +
          ((ρ i - 1) / ρ i) * (totalSpent x i * Real.log (totalSpent x i))) := by
    ext x; exact shmyrevObj_def v ρ K x
  rw [hobj_fun]
  refine (hasFDerivAt_fun_add (hasFDerivAt_fun_add hterm1 hterm2) hterm3).congr_fderiv ?_
  ext u
  simp only [add_apply, sum_apply, smul_apply, neg_apply, evalCLM,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    shmyrevFDeriv_apply, shmyrevGrad_apply, shmyrevPartial_def]
  have hswap :
      (∑ j, (Real.log (marketPrice b j) + 1) * ∑ i, u i j) =
        ∑ i, ∑ j, (Real.log (marketPrice b j) + 1) * u i j := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdist :
      -(∑ j, u i j) + ((ρ i - 1) / ρ i) * (Real.log (totalSpent b i) + 1) * ∑ j, u i j =
        ∑ j, (-1 + ((ρ i - 1) / ρ i) * (Real.log (totalSpent b i) + 1)) * u i j := by
    have hfactor :
        -(∑ j, u i j) + ((ρ i - 1) / ρ i) * (Real.log (totalSpent b i) + 1) * ∑ j, u i j =
          (-1 + ((ρ i - 1) / ρ i) * (Real.log (totalSpent b i) + 1)) * ∑ j, u i j := by ring
    rw [hfactor, Finset.mul_sum]
  rw [hdist, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrho : (ρ i - 1) / ρ i = -((1 - ρ i) / ρ i) := by ring
  rw [hrho]
  ring

/-- Directional derivative of `shmyrevObj v ρ K` at $b > 0$ along $u$. -/
theorem hasDerivAt_shmyrevObj_line [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (v : ι → κ → ℝ) (ρ K : ι → ℝ) {b : ι → κ → ℝ} (hb : ∀ i j, 0 < b i j) (u : ι → κ → ℝ) :
    HasDerivAt (fun τ : ℝ ↦ shmyrevObj v ρ K (b + τ • u)) (shmyrevGrad v ρ b u) 0 := by
  have hline : HasDerivAt (fun τ : ℝ ↦ b + τ • u) u 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add b
  have hf : HasFDerivAt (shmyrevObj v ρ K) (shmyrevFDeriv v ρ b) (b + (0 : ℝ) • u) := by
    simpa using hasFDerivAt_shmyrevObj v ρ K hb
  simpa [Function.comp_def, shmyrevFDeriv_apply] using hf.comp_hasDerivAt (0 : ℝ) hline

/-- Exact Bregman residual identity decomposing
$F(b') - F(b) - \langle \nabla F(b), b' - b \rangle$ into buyer row-refinement gaps and the
aggregate market-price Kullback-Leibler divergence. -/
theorem shmyrevObj_bregman_residual_eq [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (v : ι → κ → ℝ) (ρ K : ι → ℝ) {b' b : ι → κ → ℝ}
    (hb' : ∀ i j, 0 ≤ b' i j) (hb : ∀ i j, 0 < b i j) :
    shmyrevObj v ρ K b' - shmyrevObj v ρ K b - shmyrevGrad v ρ b (b' - b) =
      (∑ i, ((1 - ρ i) / ρ i) *
        (vecKLDiv (b' i) (b i) -
          Optimization.klDivergenceScalar (totalSpent b' i) (totalSpent b i))) +
      vecKLDiv (marketPrice b') (marketPrice b) := by
  have hp_nonneg : ∀ j, 0 ≤ marketPrice b' j := fun j ↦ by
    rw [marketPrice_def]; exact Finset.sum_nonneg fun i _ ↦ hb' i j
  have hq_nonneg : ∀ i, 0 ≤ totalSpent b' i := fun i ↦ by
    rw [totalSpent_def]; exact Finset.sum_nonneg fun j _ ↦ hb' i j
  have hp_pos := marketPrice_pos_of_pos hb
  have hq_pos := totalSpent_pos_of_pos hb
  have hpart1 :
      (∑ i, ∑ j, (-(1 / ρ i) * b' i j * Real.log (v i j) +
          ((1 - ρ i) / ρ i) * (b' i j * Real.log (b' i j)))) -
      (∑ i, ∑ j, (-(1 / ρ i) * b i j * Real.log (v i j) +
          ((1 - ρ i) / ρ i) * (b i j * Real.log (b i j)))) -
      (∑ i, ∑ j, (-(1 / ρ i) * Real.log (v i j) + ((1 - ρ i) / ρ i) * Real.log (b i j)) *
          (b' i j - b i j)) =
      ∑ i, ((1 - ρ i) / ρ i) * (vecKLDiv (b' i) (b i) + (totalSpent b' i - totalSpent b i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, vecKLDiv_def, totalSpent_def,
      totalSpent_def, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hkl := mul_log_sub_mul_log_sub_log_mul (hb' i j) (hb i j)
    linear_combination ((1 - ρ i) / ρ i) * hkl
  have hpart2 :
      (∑ j, marketPrice b' j * Real.log (marketPrice b' j)) -
      (∑ j, marketPrice b j * Real.log (marketPrice b j)) -
      (∑ i, ∑ j, Real.log (marketPrice b j) * (b' i j - b i j)) =
      vecKLDiv (marketPrice b') (marketPrice b) +
        ∑ i, (totalSpent b' i - totalSpent b i) := by
    have hswap :
        (∑ i, ∑ j, Real.log (marketPrice b j) * (b' i j - b i j)) =
          ∑ j, Real.log (marketPrice b j) * (marketPrice b' j - marketPrice b j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, marketPrice_def, marketPrice_def]
    have htot_eq_price :
        (∑ j, (marketPrice b' j - marketPrice b j)) = ∑ i, (totalSpent b' i - totalSpent b i) := by
      simp_rw [marketPrice_def, totalSpent_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_comm
    rw [hswap, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, vecKLDiv_def, ← htot_eq_price,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ mul_log_sub_mul_log_sub_log_mul (hp_nonneg j) (hp_pos j)
  have hpart3 :
      (∑ i, (unspentBudget K b' i +
          ((ρ i - 1) / ρ i) * (totalSpent b' i * Real.log (totalSpent b' i)))) -
      (∑ i, (unspentBudget K b i +
          ((ρ i - 1) / ρ i) * (totalSpent b i * Real.log (totalSpent b i)))) +
      (∑ i, ∑ j, ((1 - ρ i) / ρ i) * Real.log (totalSpent b i) * (b' i j - b i j)) =
      -(∑ i, (totalSpent b' i - totalSpent b i)) -
        ∑ i, ((1 - ρ i) / ρ i) *
          (Optimization.klDivergenceScalar (totalSpent b' i) (totalSpent b i) +
            (totalSpent b' i - totalSpent b i)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsum_j :
        (∑ j, ((1 - ρ i) / ρ i) * Real.log (totalSpent b i) * (b' i j - b i j)) =
          ((1 - ρ i) / ρ i) * Real.log (totalSpent b i) * (totalSpent b' i - totalSpent b i) := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, totalSpent_def, totalSpent_def]
    rw [hsum_j, unspentBudget_def, unspentBudget_def]
    have hrho : (ρ i - 1) / ρ i = -((1 - ρ i) / ρ i) := by ring
    rw [hrho]
    have hkl := mul_log_sub_mul_log_sub_log_mul (hq_nonneg i) (hq_pos i)
    linear_combination -((1 - ρ i) / ρ i) * hkl
  have hgrad_split :
      shmyrevGrad v ρ b (b' - b) =
        (∑ i, ∑ j, (-(1 / ρ i) * Real.log (v i j) + ((1 - ρ i) / ρ i) * Real.log (b i j)) *
            (b' i j - b i j)) +
        (∑ i, ∑ j, Real.log (marketPrice b j) * (b' i j - b i j)) -
        (∑ i, ∑ j, ((1 - ρ i) / ρ i) * Real.log (totalSpent b i) * (b' i j - b i j)) := by
    rw [shmyrevGrad_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [shmyrevPartial_def, Pi.sub_apply]
    ring
  rw [shmyrevObj_def v ρ K b', shmyrevObj_def v ρ K b, hgrad_split]
  have hsum_combine :
      (∑ i, ((1 - ρ i) / ρ i) * (vecKLDiv (b' i) (b i) + (totalSpent b' i - totalSpent b i))) -
      (∑ i, ((1 - ρ i) / ρ i) *
        (Optimization.klDivergenceScalar (totalSpent b' i) (totalSpent b i) +
          (totalSpent b' i - totalSpent b i))) =
      ∑ i, ((1 - ρ i) / ρ i) *
        (vecKLDiv (b' i) (b i) -
          Optimization.klDivergenceScalar (totalSpent b' i) (totalSpent b i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith [hpart1, hpart2, hpart3, hsum_combine]

/-- Exact `bregmanDiv` identity for `shmyrevObj v ρ K` with gradient `shmyrevGrad v ρ`. -/
theorem bregmanDiv_shmyrevObj_eq [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) (ρ K : ι → ℝ) {b' b : ι → κ → ℝ}
    (hb' : ∀ i j, 0 ≤ b' i j) (hb : ∀ i j, 0 < b i j) :
    bregmanDiv (shmyrevObj v ρ K) (shmyrevGrad v ρ) b' b =
      (∑ i, ((1 - ρ i) / ρ i) *
        (vecKLDiv (b' i) (b i) -
          Optimization.klDivergenceScalar (totalSpent b' i) (totalSpent b i))) +
      vecKLDiv (marketPrice b') (marketPrice b) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [bregmanDiv_def, shmyrevObj_def, shmyrevGrad_apply, marketPrice_def, vecKLDiv_def]
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [bregmanDiv_def, shmyrevObj_def, shmyrevGrad_apply, unspentBudget_def, totalSpent_def,
      vecKLDiv_def, Optimization.klDivergenceScalar_self]
  rw [bregmanDiv_def]
  exact shmyrevObj_bregman_residual_eq v ρ K hb' hb

/-- Two-sided comparison `0 ≤ d_F(b', b) ≤ d_{h_ρ}(b', b)` for the Bregman divergence of
`shmyrevObj v ρ K` when $0 < \rho_i \le 1$. -/
theorem bregmanDiv_shmyrevObj_bounds [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) {ρ : ι → ℝ} (K : ι → ℝ)
    (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ 1)
    {b' b : ι → κ → ℝ} (hb' : ∀ i j, 0 ≤ b' i j) (hb : ∀ i j, 0 < b i j) :
    0 ≤ bregmanDiv (shmyrevObj v ρ K) (shmyrevGrad v ρ) b' b ∧
      bregmanDiv (shmyrevObj v ρ K) (shmyrevGrad v ρ) b' b ≤ weightedKLDiv ρ b' b := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [bregmanDiv_def, shmyrevObj_def, shmyrevGrad_apply, marketPrice_def, weightedKLDiv_def]
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [bregmanDiv_def, shmyrevObj_def, shmyrevGrad_apply, unspentBudget_def, totalSpent_def,
      weightedKLDiv_def, vecKLDiv_def]
  rw [bregmanDiv_shmyrevObj_eq v ρ K hb' hb]
  have hcoeff_nonneg : ∀ i, 0 ≤ (1 - ρ i) / ρ i :=
    fun i ↦ div_nonneg (sub_nonneg.mpr (hρ_le i)) (hρ_pos i).le
  have hgap_nonneg :
      0 ≤ (∑ i, ((1 - ρ i) / ρ i) *
        (vecKLDiv (b' i) (b i) -
          Optimization.klDivergenceScalar (totalSpent b' i) (totalSpent b i))) +
        vecKLDiv (marketPrice b') (marketPrice b) := by
    refine add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hcoeff_nonneg i) ?_) ?_
    · exact sub_nonneg.mpr (klDivergenceScalar_totalSpent_le_vecKLDiv (hb' i) (hb i))
    · exact vecKLDiv_nonneg (fun j ↦ by
        rw [marketPrice_def]; exact Finset.sum_nonneg fun i _ ↦ hb' i j)
        (marketPrice_pos_of_pos hb)
  have hgap_le :
      (∑ i, ((1 - ρ i) / ρ i) *
        (vecKLDiv (b' i) (b i) -
          Optimization.klDivergenceScalar (totalSpent b' i) (totalSpent b i))) +
        vecKLDiv (marketPrice b') (marketPrice b) ≤
      weightedKLDiv ρ b' b := by
    have hdrop :
        (∑ i, ((1 - ρ i) / ρ i) *
          (vecKLDiv (b' i) (b i) -
            Optimization.klDivergenceScalar (totalSpent b' i) (totalSpent b i))) ≤
        ∑ i, ((1 - ρ i) / ρ i) * vecKLDiv (b' i) (b i) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hq_kl : 0 ≤ Optimization.klDivergenceScalar (totalSpent b' i) (totalSpent b i) :=
        Optimization.klDivergenceScalar_nonneg
          (by rw [totalSpent_def]; exact Finset.sum_nonneg fun j _ ↦ hb' i j)
          (totalSpent_pos_of_pos hb i)
      nlinarith [hcoeff_nonneg i, hq_kl]
    have hsplit :
        (∑ i, ((1 - ρ i) / ρ i) * vecKLDiv (b' i) (b i)) =
          weightedKLDiv ρ b' b - ∑ i, vecKLDiv (b' i) (b i) := by
      rw [weightedKLDiv_def, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : ρ i ≠ 0 := (hρ_pos i).ne'
      field_simp [hne]
    linarith [hdrop, hsplit, vecKLDiv_marketPrice_le hb' hb]
  exact ⟨hgap_nonneg, hgap_le⟩

/-- When $0 < \rho_i \le 1$ for every buyer $i$, the Shmyrev objective `shmyrevObj v ρ K` is
$1$-Bregman convex on `shmyrevDomain K` relative to `shmyrevInterior K` and `weightedKLDiv ρ`. -/
theorem isLBregmanConvexOn_shmyrevObj [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) {ρ : ι → ℝ} (K : ι → ℝ)
    (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ 1) :
    IsLBregmanConvexOn (shmyrevDomain K) (shmyrevInterior K) 1 (weightedKLDiv ρ)
      (shmyrevObj v ρ K) (shmyrevGrad v ρ) := by
  rw [isLBregmanConvexOn_iff]
  intro b' hb'_dom b hb_int
  have hb' : ∀ i j, 0 ≤ b' i j := fun i j ↦ ((mem_shmyrevDomain_iff.mp hb'_dom) i).1 j
  have hb : ∀ i j, 0 < b i j := (mem_shmyrevInterior_iff.mp hb_int).2
  have hbnds := bregmanDiv_shmyrevObj_bounds v K hρ_pos hρ_le hb' hb
  rw [bregmanDiv_def] at hbnds
  constructor <;> linarith

/-- Global convexity of `shmyrevObj v ρ K` on `shmyrevDomain K` when $0 < \rho_i \le 1$. -/
theorem convexOn_shmyrevObj [Fintype ι] [Fintype κ]
    (v : ι → κ → ℝ) {ρ : ι → ℝ} (K : ι → ℝ)
    (hρ_pos : ∀ i, 0 < ρ i) (hρ_le : ∀ i, ρ i ≤ 1) :
    ConvexOn ℝ (shmyrevDomain K) (shmyrevObj v ρ K) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨convex_shmyrevDomain K, fun x _ y _ a b _ _ hab ↦ ?_⟩
    have h0 : ∀ z : ι → κ → ℝ, shmyrevObj v ρ K z = 0 := fun z ↦ by
      simp [shmyrevObj_def, marketPrice_def]
    rw [h0, h0, h0]
    simp
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · refine ⟨convex_shmyrevDomain K, fun x _ y _ a b _ _ hab ↦ ?_⟩
    have hconst : ∀ z : ι → κ → ℝ, shmyrevObj v ρ K z = ∑ i, K i := fun z ↦ by
      simp [shmyrevObj_def, unspentBudget_def, totalSpent_def]
    rw [hconst, hconst, hconst]
    simp only [smul_eq_mul, ← add_mul, hab, one_mul, le_rfl]
  refine ⟨convex_shmyrevDomain K, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx0 : ∀ i j, 0 ≤ x i j := fun i j ↦ ((mem_shmyrevDomain_iff.mp hx) i).1 j
  have hy0 : ∀ i j, 0 ≤ y i j := fun i j ↦ ((mem_shmyrevDomain_iff.mp hy) i).1 j
  let xSeq : ℕ → ι → κ → ℝ := fun n i j ↦ x i j + 1 / ((n : ℝ) + 1)
  let ySeq : ℕ → ι → κ → ℝ := fun n i j ↦ y i j + 1 / ((n : ℝ) + 1)
  let zSeq : ℕ → ι → κ → ℝ := fun n ↦ a • xSeq n + b • ySeq n
  have hineq_seq : ∀ n : ℕ,
      shmyrevObj v ρ K (zSeq n) ≤
        a • shmyrevObj v ρ K (xSeq n) + b • shmyrevObj v ρ K (ySeq n) := by
    intro n
    have heps : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hx_pos : ∀ i j, 0 < xSeq n i j := fun i j ↦ add_pos_of_nonneg_of_pos (hx0 i j) heps
    have hy_pos : ∀ i j, 0 < ySeq n i j := fun i j ↦ add_pos_of_nonneg_of_pos (hy0 i j) heps
    have hz_pos : ∀ i j, 0 < zSeq n i j := fun i j ↦ by
      have hz_eq : zSeq n i j = a * x i j + b * y i j + 1 / ((n : ℝ) + 1) := by
        simp only [zSeq, xSeq, ySeq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (1 / ((n : ℝ) + 1)) * hab
      rw [hz_eq]
      exact add_pos_of_nonneg_of_pos
        (add_nonneg (mul_nonneg ha (hx0 i j)) (mul_nonneg hb (hy0 i j))) heps
    have hcoeff : ∀ i, 0 ≤ (1 - ρ i) / ρ i :=
      fun i ↦ div_nonneg (sub_nonneg.mpr (hρ_le i)) (hρ_pos i).le
    have hsubgrad : ∀ w : ι → κ → ℝ, (∀ i j, 0 ≤ w i j) →
        0 ≤ shmyrevObj v ρ K w - shmyrevObj v ρ K (zSeq n) -
          shmyrevGrad v ρ (zSeq n) (w - zSeq n) := by
      intro w hw
      rw [shmyrevObj_bregman_residual_eq v ρ K hw hz_pos]
      refine add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hcoeff i) ?_) ?_
      · exact sub_nonneg.mpr (klDivergenceScalar_totalSpent_le_vecKLDiv (hw i) (hz_pos i))
      · exact vecKLDiv_nonneg (fun j ↦ by
          rw [marketPrice_def]; exact Finset.sum_nonneg fun i _ ↦ hw i j)
          (marketPrice_pos_of_pos hz_pos)
    have h1 := hsubgrad (xSeq n) (fun i j ↦ (hx_pos i j).le)
    have h2 := hsubgrad (ySeq n) (fun i j ↦ (hy_pos i j).le)
    have hlin_zero :
        a * shmyrevGrad v ρ (zSeq n) (xSeq n - zSeq n) +
          b * shmyrevGrad v ρ (zSeq n) (ySeq n - zSeq n) = 0 := by
      have hvec : a • (xSeq n - zSeq n) + b • (ySeq n - zSeq n) = 0 := by
        have hstep1 : a • (xSeq n - zSeq n) + b • (ySeq n - zSeq n) =
            zSeq n - (a + b) • zSeq n := by
          rw [smul_sub, smul_sub, add_smul]
          dsimp only [zSeq]
          abel
        rw [hstep1, hab, one_smul, sub_self]
      calc
        a * shmyrevGrad v ρ (zSeq n) (xSeq n - zSeq n) +
            b * shmyrevGrad v ρ (zSeq n) (ySeq n - zSeq n) =
          shmyrevGrad v ρ (zSeq n) (a • (xSeq n - zSeq n) + b • (ySeq n - zSeq n)) := by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        _ = 0 := by rw [hvec, map_zero]
    simp only [smul_eq_mul]
    have hab_f : a * shmyrevObj v ρ K (zSeq n) + b * shmyrevObj v ρ K (zSeq n) =
        shmyrevObj v ρ K (zSeq n) := by
      linear_combination shmyrevObj v ρ K (zSeq n) * hab
    nlinarith [mul_nonneg ha h1, mul_nonneg hb h2, hlin_zero, hab_f]
  have htend_eps : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htend_x : Filter.Tendsto xSeq Filter.atTop (nhds x) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      simpa [xSeq] using tendsto_const_nhds.add htend_eps
  have htend_y : Filter.Tendsto ySeq Filter.atTop (nhds y) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      simpa [ySeq] using tendsto_const_nhds.add htend_eps
  have htend_z : Filter.Tendsto zSeq Filter.atTop (nhds (a • x + b • y)) :=
    (htend_x.const_smul a).add (htend_y.const_smul b)
  have hcont := continuous_shmyrevObj v ρ K
  exact le_of_tendsto_of_tendsto (hcont.continuousAt.tendsto.comp htend_z)
    (((hcont.continuousAt.tendsto.comp htend_x).const_smul a).add
      ((hcont.continuousAt.tendsto.comp htend_y).const_smul b))
    (Filter.Eventually.of_forall hineq_seq)

/-- Non-concavity of `shmyrevObj v ρ K` on `shmyrevDomain K` whenever budgets $K_i > 0$ on a
nonempty market: homogeneous scaling $b' = \frac{1}{2} b$ annihilates buyer row-refinement gaps
while leaving strictly positive price divergence $\mathrm{KL}(p' \| p) > 0$. -/
theorem not_concaveOn_shmyrevObj [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    (v : ι → κ → ℝ) (ρ : ι → ℝ) {K : ι → ℝ} (hK : ∀ i, 0 < K i) :
    ¬ ConcaveOn ℝ (shmyrevDomain K) (shmyrevObj v ρ K) := by
  intro hconc
  let m : ℝ := Fintype.card κ
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  let b : ι → κ → ℝ := fun i _ ↦ K i / (2 * m)
  let b' : ι → κ → ℝ := fun i j ↦ (1 / 2) * b i j
  have hb_pos : ∀ i j, 0 < b i j := fun i _ ↦ div_pos (hK i) (by positivity)
  have hb'_pos : ∀ i j, 0 < b' i j := fun i j ↦ mul_pos (by norm_num) (hb_pos i j)
  have htot_b : ∀ i, totalSpent b i = K i / 2 := fun i ↦ by
    simp only [totalSpent_def, b, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change m * (K i / (2 * m)) = K i / 2
    field_simp [hm_pos.ne']
  have htot_b' : ∀ i, totalSpent b' i = (1 / 2) * totalSpent b i := fun i ↦ by
    simp only [totalSpent_def, b', ← Finset.mul_sum]
  have hb_dom : b ∈ shmyrevDomain K := mem_shmyrevDomain_iff.mpr fun i ↦
    ⟨fun j ↦ (hb_pos i j).le, by rw [htot_b i]; linarith [hK i]⟩
  have hb'_dom : b' ∈ shmyrevDomain K := mem_shmyrevDomain_iff.mpr fun i ↦
    ⟨fun j ↦ (hb'_pos i j).le, by rw [htot_b' i, htot_b i]; linarith [hK i]⟩
  have hrow_eq : ∀ i,
      vecKLDiv (b' i) (b i) =
        Optimization.klDivergenceScalar (totalSpent b' i) (totalSpent b i) := by
    intro i
    rw [vecKLDiv_def, htot_b' i,
      Optimization.klDivergenceScalar_eq_mul_klFun (totalSpent_pos_of_pos hb_pos i).ne']
    have hq_ratio : (1 / 2) * totalSpent b i / totalSpent b i = 1 / 2 := by
      field_simp [(totalSpent_pos_of_pos hb_pos i).ne']
    rw [hq_ratio, totalSpent_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Optimization.klDivergenceScalar_eq_mul_klFun (hb_pos i j).ne']
    congr 2
    dsimp only [b']
    field_simp [(hb_pos i j).ne']
  obtain ⟨j₀⟩ := ‹Nonempty κ›
  have hp_pos : 0 < marketPrice b j₀ := marketPrice_pos_of_pos hb_pos j₀
  have hp'_eq : marketPrice b' j₀ = (1 / 2) * marketPrice b j₀ := by
    simp only [marketPrice_def, b', ← Finset.mul_sum]
  have hp_kl_pos : 0 < vecKLDiv (marketPrice b') (marketPrice b) := by
    rw [vecKLDiv_def]
    refine Finset.sum_pos'
      (fun j _ ↦ Optimization.klDivergenceScalar_nonneg
        (by rw [marketPrice_def]; exact Finset.sum_nonneg fun i _ ↦ (hb'_pos i j).le)
        (marketPrice_pos_of_pos hb_pos j))
      ⟨j₀, Finset.mem_univ j₀, Optimization.klDivergenceScalar_pos
        (by rw [hp'_eq]; positivity) hp_pos (by rw [hp'_eq]; linarith)⟩
  have hres := shmyrevObj_bregman_residual_eq v ρ K (fun i j ↦ (hb'_pos i j).le) hb_pos
  have hres_pos :
      0 < shmyrevObj v ρ K b' - shmyrevObj v ρ K b - shmyrevGrad v ρ b (b' - b) := by
    rw [hres]
    simp only [hrow_eq, sub_self, mul_zero, Finset.sum_const_zero, zero_add]
    exact hp_kl_pos
  have hline := (hasDerivAt_shmyrevObj_line v ρ K hb_pos (b' - b)).neg
  have hle := deriv_le_sub_of_convexOn_line hconc.neg hb_dom hb'_dom hline
  simp only [Pi.neg_apply] at hle
  linarith

/-- Non-convexity of `shmyrevObj v ρ K` on `shmyrevDomain K` when $\rho_i < 0$ on a market with
at least two buyers and two goods: swapping spending across a $2 \times 2$ submatrix preserves
both `totalSpent` and `marketPrice` while making the Bregman residual strictly negative. -/
theorem not_convexOn_shmyrevObj_of_rho_neg [Fintype ι] [Fintype κ]
    (hι : 2 ≤ Fintype.card ι) (hκ : 2 ≤ Fintype.card κ)
    (v : ι → κ → ℝ) {ρ K : ι → ℝ} (hK : ∀ i, 0 < K i) (hρ_neg : ∀ i, ρ i < 0) :
    ¬ ConvexOn ℝ (shmyrevDomain K) (shmyrevObj v ρ K) := by
  classical
  intro hconv
  have hι_nt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hκ_nt : Nontrivial κ := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty ι := inferInstance
  have : Nonempty κ := inferInstance
  obtain ⟨i₀, i₁, hi_ne⟩ := exists_pair_ne ι
  obtain ⟨j₀, j₁, hj_ne⟩ := exists_pair_ne κ
  let Kmin : ℝ := Finset.univ.inf' Finset.univ_nonempty K
  have hKmin_pos : 0 < Kmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hK i
  let m : ℝ := Fintype.card κ
  have hm_pos : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  let δ : ℝ := Kmin / m
  have hδ_pos : 0 < δ := div_pos hKmin_pos hm_pos
  let u : ι → ℝ := fun i ↦ (if i = i₀ then 1 else 0) - (if i = i₁ then 1 else 0)
  let w : κ → ℝ := fun j ↦ (if j = j₀ then 1 else 0) - (if j = j₁ then 1 else 0)
  let b : ι → κ → ℝ := fun i j ↦ δ + (δ / 2) * (u i * w j)
  let b' : ι → κ → ℝ := fun i j ↦ δ - (δ / 2) * (u i * w j)
  have hu_sum : ∑ i, u i = 0 := by simp [u, Finset.sum_sub_distrib]
  have hw_sum : ∑ j, w j = 0 := by simp [w, Finset.sum_sub_distrib]
  have huw_bdd : ∀ i j, -1 ≤ u i * w j ∧ u i * w j ≤ 1 := by
    intro i j
    dsimp only [u, w]
    split_ifs <;> norm_num
  have hb_pos : ∀ i j, 0 < b i j := fun i j ↦ by
    dsimp only [b]; nlinarith [(huw_bdd i j).1, hδ_pos]
  have hb'_pos : ∀ i j, 0 < b' i j := fun i j ↦ by
    dsimp only [b']; nlinarith [(huw_bdd i j).2, hδ_pos]
  have htot_b : ∀ i, totalSpent b i = Kmin := fun i ↦ by
    have hsum : (∑ j, (δ + (δ / 2) * (u i * w j))) = m * δ + (δ / 2) * u i * ∑ j, w j := by
      dsimp only [m]
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← mul_assoc, ← Finset.mul_sum]
    rw [totalSpent_def, hsum, hw_sum, mul_zero, add_zero]
    change m * (Kmin / m) = Kmin
    field_simp [hm_pos.ne']
  have htot_b' : ∀ i, totalSpent b' i = Kmin := fun i ↦ by
    have hsum : (∑ j, (δ - (δ / 2) * (u i * w j))) = m * δ - (δ / 2) * u i * ∑ j, w j := by
      dsimp only [m]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← mul_assoc, ← Finset.mul_sum]
    rw [totalSpent_def, hsum, hw_sum, mul_zero, sub_zero]
    change m * (Kmin / m) = Kmin
    field_simp [hm_pos.ne']
  have hb_dom : b ∈ shmyrevDomain K := mem_shmyrevDomain_iff.mpr fun i ↦
    ⟨fun j ↦ (hb_pos i j).le, (htot_b i).le.trans (Finset.inf'_le K (Finset.mem_univ i))⟩
  have hb'_dom : b' ∈ shmyrevDomain K := mem_shmyrevDomain_iff.mpr fun i ↦
    ⟨fun j ↦ (hb'_pos i j).le, (htot_b' i).le.trans (Finset.inf'_le K (Finset.mem_univ i))⟩
  have hprice_eq : marketPrice b' = marketPrice b := by
    ext j
    have hs1 : (∑ i, (δ - (δ / 2) * (u i * w j))) =
        (Fintype.card ι : ℝ) * δ - (δ / 2) * w j * ∑ i, u i := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have hs2 : (∑ i, (δ + (δ / 2) * (u i * w j))) =
        (Fintype.card ι : ℝ) * δ + (δ / 2) * w j * ∑ i, u i := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [marketPrice_def, marketPrice_def, hs1, hs2, hu_sum, mul_zero, sub_zero, add_zero]
  have hne_00 : b i₀ j₀ ≠ b' i₀ j₀ := by
    have hu0 : u i₀ = 1 := by simp [u, hi_ne]
    have hw0 : w j₀ = 1 := by simp [w, hj_ne]
    dsimp only [b, b']
    rw [hu0, hw0]
    linarith
  have hkl_i0_pos : 0 < vecKLDiv (b' i₀) (b i₀) := by
    rw [vecKLDiv_def]
    exact Finset.sum_pos'
      (fun j _ ↦ Optimization.klDivergenceScalar_nonneg (hb'_pos i₀ j).le (hb_pos i₀ j))
      ⟨j₀, Finset.mem_univ j₀,
        Optimization.klDivergenceScalar_pos (hb'_pos i₀ j₀).le (hb_pos i₀ j₀) hne_00⟩
  have hcoeff_neg : ∀ i, (1 - ρ i) / ρ i < 0 :=
    fun i ↦ div_neg_of_pos_of_neg (by linarith [hρ_neg i]) (hρ_neg i)
  have hsum_neg : (∑ i, ((1 - ρ i) / ρ i) * vecKLDiv (b' i) (b i)) < 0 := by
    refine Finset.sum_neg' (fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hcoeff_neg i).le
      (vecKLDiv_nonneg (fun j ↦ (hb'_pos i j).le) (hb_pos i)))
      ⟨i₀, Finset.mem_univ i₀, mul_neg_of_neg_of_pos (hcoeff_neg i₀) hkl_i0_pos⟩
  have hres := shmyrevObj_bregman_residual_eq v ρ K (fun i j ↦ (hb'_pos i j).le) hb_pos
  have hres_neg : shmyrevObj v ρ K b' - shmyrevObj v ρ K b - shmyrevGrad v ρ b (b' - b) < 0 := by
    rw [hres, hprice_eq, vecKLDiv_self, add_zero]
    have htot_kl_zero : ∀ i,
        Optimization.klDivergenceScalar (totalSpent b' i) (totalSpent b i) = 0 := fun i ↦ by
      rw [htot_b' i, htot_b i, Optimization.klDivergenceScalar_self]
    simp only [htot_kl_zero, sub_zero]
    exact hsum_neg
  have hle := deriv_le_sub_of_convexOn_line hconv hb_dom hb'_dom
    (hasDerivAt_shmyrevObj_line v ρ K hb_pos (b' - b))
  linarith

/-- Combined negative-$\rho$ breakdown: when $\rho_i < 0$ on a market with at least two buyers and
two goods and positive budgets, `shmyrevObj v ρ K` is neither convex nor concave on
`shmyrevDomain K`. -/
theorem neither_convexOn_nor_concaveOn_shmyrevObj_of_rho_neg [Fintype ι] [Fintype κ]
    (hι : 2 ≤ Fintype.card ι) (hκ : 2 ≤ Fintype.card κ)
    (v : ι → κ → ℝ) {ρ K : ι → ℝ} (hK : ∀ i, 0 < K i) (hρ_neg : ∀ i, ρ i < 0) :
    ¬ ConvexOn ℝ (shmyrevDomain K) (shmyrevObj v ρ K) ∧
      ¬ ConcaveOn ℝ (shmyrevDomain K) (shmyrevObj v ρ K) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  exact ⟨not_convexOn_shmyrevObj_of_rho_neg hι hκ v hK hρ_neg, not_concaveOn_shmyrevObj v ρ hK⟩

end Papers.arxiv_2106_12332
