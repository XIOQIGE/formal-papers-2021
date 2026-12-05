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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Kullback-Leibler Refinement and Bregman Mirror Descent

Proofs of the information-theoretic refinement inequalities and Bregman Mirror Descent
convergence foundations from Appendix B of `arXiv:2106.12332v1` (*From Griefing to Stability in
Blockchain Mining Economies* by Yun Kuen Cheung, Stefanos Leonardos, Georgios Piliouras, and
Shyam Sridhar) under standard Lean axioms:

- **Kullback-Leibler refinement / data-processing inequality**: single-sum subadditivity
  (`klDivergenceScalar_sum_le`), indexed block-sum refinement (`vecKLDiv_block_sum_le`), and row/
  column specializations for `totalSpent` and `marketPrice`.
- **General Bregman Mirror Descent**: Bregman divergence (`bregmanDiv`), the three-point identity
  (`bregmanDiv_three_point`), first-order variational optimality (`mirrorDescentStep_variational`),
  per-step descent and Lyapunov bounds, and the $O(1 / T)$ Mirror Descent convergence rate
  (`mirrorDescent_rate_of_isLBregmanConvexOn`), recalled from
  `PaperLib.Optimization.FirstOrder.BregmanMirrorDescent`, together with instantiation to
  `weightedKLDiv` (`weightedKLDiv_eq_bregmanDiv`, `mirrorDescent_rate_weightedKLDiv`).

## Main declarations

- `Papers.arxiv_2106_12332.klDivergenceScalar_sum_le`,
  `Papers.arxiv_2106_12332.vecKLDiv_block_sum_le`,
  `Papers.arxiv_2106_12332.klDivergenceScalar_totalSpent_le_vecKLDiv`,
  `Papers.arxiv_2106_12332.vecKLDiv_totalSpent_le`,
  `Papers.arxiv_2106_12332.vecKLDiv_marketPrice_le`
- `Papers.arxiv_2106_12332.bregmanDiv`,
  `Papers.arxiv_2106_12332.bregmanDiv_three_point`,
  `Papers.arxiv_2106_12332.mirrorDescent_rate_of_isLBregmanConvexOn`,
  `Papers.arxiv_2106_12332.weightedKLDiv_eq_bregmanDiv`,
  `Papers.arxiv_2106_12332.mirrorDescent_rate_weightedKLDiv`

## Source correspondence

- `Griefing_arxiv.tex`, `arXiv:2106.12332v1`:
  - `\label{alg:md}`, `\label{thm::plain::convex}`: `bregmanDiv`, `bregmanDiv_three_point`,
    `mirrorDescentStep_variational`, `mirrorDescent_rate_of_isLBregmanConvexOn`,
    `weightedNegEntropy`, `weightedNegEntropyGrad`, `weightedKLDiv_eq_bregmanDiv`,
    `mirrorDescent_rate_weightedKLDiv`.
  - `\label{pr:refinement-KL}`: `klDivergenceScalar_sum_le`, `vecKLDiv_block_sum_le`,
    `klDivergenceScalar_totalSpent_le_vecKLDiv`, `vecKLDiv_totalSpent_le`,
    `vecKLDiv_marketPrice_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_12332

open scoped BigOperators

variable {ι κ α β : Type*}

/-! ### Part 1: Kullback-Leibler Refinement / Data-Processing Inequalities -/

/-- Single-sum subadditivity of `Optimization.klDivergenceScalar`: coarse-graining nonnegative
weights preserves or decreases Kullback-Leibler divergence whenever zero denominators force zero
numerators. -/
theorem klDivergenceScalar_sum_le (s : Finset β) {e' e : β → ℝ}
    (he' : ∀ k ∈ s, 0 ≤ e' k) (he : ∀ k ∈ s, 0 ≤ e k)
    (hzero : ∀ k ∈ s, e k = 0 → e' k = 0) :
    Optimization.klDivergenceScalar (∑ k ∈ s, e' k) (∑ k ∈ s, e k) ≤
      ∑ k ∈ s, Optimization.klDivergenceScalar (e' k) (e k) := by
  classical
  let sPos := s.filter fun k ↦ 0 < e k
  have he_eq_zero : ∀ k ∈ s, k ∉ sPos → e k = 0 := by
    intro k hks hk
    have hnot : ¬ 0 < e k := fun hpos ↦ hk (Finset.mem_filter.mpr ⟨hks, hpos⟩)
    exact le_antisymm (not_lt.mp hnot) (he k hks)
  have hsum_e : ∑ k ∈ s, e k = ∑ k ∈ sPos, e k :=
    (Finset.sum_subset (Finset.filter_subset _ s) fun k hks hk ↦ he_eq_zero k hks hk).symm
  have hsum_e' : ∑ k ∈ s, e' k = ∑ k ∈ sPos, e' k :=
    (Finset.sum_subset (Finset.filter_subset _ s) fun k hks hk ↦
      hzero k hks (he_eq_zero k hks hk)).symm
  have hsum_kl :
      ∑ k ∈ s, Optimization.klDivergenceScalar (e' k) (e k) =
        ∑ k ∈ sPos, Optimization.klDivergenceScalar (e' k) (e k) := by
    refine (Finset.sum_subset (Finset.filter_subset _ s) fun k hks hk ↦ ?_).symm
    have he0 := he_eq_zero k hks hk
    rw [he0, hzero k hks he0, Optimization.klDivergenceScalar_self]
  rw [hsum_e, hsum_e', hsum_kl]
  rcases sPos.eq_empty_or_nonempty with hs0 | hs_ne
  · simp [hs0, Optimization.klDivergenceScalar_self]
  · let D := ∑ k ∈ sPos, e k
    have hD : 0 < D := Finset.sum_pos (fun k hk ↦ (Finset.mem_filter.mp hk).2) hs_ne
    have hw_nonneg : ∀ k ∈ sPos, 0 ≤ e k / D := fun k hk ↦
      div_nonneg (le_of_lt (Finset.mem_filter.mp hk).2) hD.le
    have hw_sum : ∑ k ∈ sPos, e k / D = 1 := by
      rw [← Finset.sum_div, div_self hD.ne']
    have hz_mem : ∀ k ∈ sPos, e' k / e k ∈ Set.Ici (0 : ℝ) := fun k hk ↦
      div_nonneg (he' k (Finset.mem_filter.mp hk).1) (le_of_lt (Finset.mem_filter.mp hk).2)
    have hjensen := InformationTheory.convexOn_klFun.map_sum_le hw_nonneg hw_sum hz_mem
    have hpoint : ∑ k ∈ sPos, (e k / D) • (e' k / e k) = (∑ k ∈ sPos, e' k) / D := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hek : e k ≠ 0 := (Finset.mem_filter.mp hk).2.ne'
      simp only [smul_eq_mul]
      field_simp [hek, hD.ne']
    rw [hpoint] at hjensen
    have hmul := mul_le_mul_of_nonneg_left hjensen hD.le
    rw [← Optimization.klDivergenceScalar_eq_mul_klFun hD.ne', Finset.mul_sum] at hmul
    refine hmul.trans_eq (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hek : e k ≠ 0 := (Finset.mem_filter.mp hk).2.ne'
    simp only [smul_eq_mul]
    calc
      D * (e k / D * InformationTheory.klFun (e' k / e k)) =
          e k * InformationTheory.klFun (e' k / e k) := by field_simp [hD.ne']
      _ = Optimization.klDivergenceScalar (e' k) (e k) :=
          (Optimization.klDivergenceScalar_eq_mul_klFun hek).symm

/-- Specialization of `klDivergenceScalar_sum_le` when all reference weights are strictly
positive. -/
theorem klDivergenceScalar_sum_le_of_pos (s : Finset β) {e' e : β → ℝ}
    (he' : ∀ k ∈ s, 0 ≤ e' k) (he : ∀ k ∈ s, 0 < e k) :
    Optimization.klDivergenceScalar (∑ k ∈ s, e' k) (∑ k ∈ s, e k) ≤
      ∑ k ∈ s, Optimization.klDivergenceScalar (e' k) (e k) :=
  klDivergenceScalar_sum_le s he' (fun k hk ↦ (he k hk).le)
    (fun k hk h0 ↦ absurd h0 (he k hk).ne')

/-- Block-refinement inequality for `vecKLDiv`: summing nonnegative vectors over fibers of a
dependent Sigma type cannot increase Kullback-Leibler divergence. -/
theorem vecKLDiv_block_sum_le {γ : α → Type*} [Fintype α] [∀ i, Fintype (γ i)]
    {e' e : (Σ i, γ i) → ℝ}
    (he' : ∀ p, 0 ≤ e' p) (he : ∀ p, 0 ≤ e p)
    (hzero : ∀ p, e p = 0 → e' p = 0) :
    vecKLDiv (fun i ↦ ∑ k : γ i, e' ⟨i, k⟩) (fun i ↦ ∑ k : γ i, e ⟨i, k⟩) ≤
      vecKLDiv e' e := by
  rw [vecKLDiv_def, vecKLDiv_def, Fintype.sum_sigma]
  exact Finset.sum_le_sum fun i _ ↦
    klDivergenceScalar_sum_le Finset.univ (fun k _ ↦ he' ⟨i, k⟩) (fun k _ ↦ he ⟨i, k⟩)
      (fun k _ h0 ↦ hzero ⟨i, k⟩ h0)

/-- Specialization of `vecKLDiv_block_sum_le` when all fine-grained reference entries are strictly
positive. -/
theorem vecKLDiv_block_sum_le_of_pos {γ : α → Type*} [Fintype α] [∀ i, Fintype (γ i)]
    {e' e : (Σ i, γ i) → ℝ}
    (he' : ∀ p, 0 ≤ e' p) (he : ∀ p, 0 < e p) :
    vecKLDiv (fun i ↦ ∑ k : γ i, e' ⟨i, k⟩) (fun i ↦ ∑ k : γ i, e ⟨i, k⟩) ≤
      vecKLDiv e' e :=
  vecKLDiv_block_sum_le he' (fun p ↦ (he p).le) (fun p h0 ↦ absurd h0 (he p).ne')

/-- Single-buyer row-sum KL refinement: `KL(q'_i ‖ q_i) ≤ KL(b'_i ‖ b_i)`. -/
theorem klDivergenceScalar_totalSpent_le_vecKLDiv [Fintype κ] {b' b : ι → κ → ℝ} {i : ι}
    (hb' : ∀ j, 0 ≤ b' i j) (hb : ∀ j, 0 < b i j) :
    Optimization.klDivergenceScalar (totalSpent b' i) (totalSpent b i) ≤
      vecKLDiv (b' i) (b i) := by
  rw [totalSpent_def, totalSpent_def, vecKLDiv_def]
  exact klDivergenceScalar_sum_le_of_pos Finset.univ (fun j _ ↦ hb' j) (fun j _ ↦ hb j)

/-- Aggregate buyer-spending KL refinement: `KL(q' ‖ q) ≤ ∑_i KL(b'_i ‖ b_i)`. -/
theorem vecKLDiv_totalSpent_le [Fintype ι] [Fintype κ] {b' b : ι → κ → ℝ}
    (hb' : ∀ i j, 0 ≤ b' i j) (hb : ∀ i j, 0 < b i j) :
    vecKLDiv (totalSpent b') (totalSpent b) ≤ ∑ i, vecKLDiv (b' i) (b i) := by
  rw [vecKLDiv_def]
  exact Finset.sum_le_sum fun i _ ↦ klDivergenceScalar_totalSpent_le_vecKLDiv (hb' i) (hb i)

/-- Aggregate market-price KL refinement: `KL(p' ‖ p) ≤ ∑_i KL(b'_i ‖ b_i)`. -/
theorem vecKLDiv_marketPrice_le [Fintype ι] [Fintype κ] {b' b : ι → κ → ℝ}
    (hb' : ∀ i j, 0 ≤ b' i j) (hb : ∀ i j, 0 < b i j) :
    vecKLDiv (marketPrice b') (marketPrice b) ≤ ∑ i, vecKLDiv (b' i) (b i) := by
  rw [vecKLDiv_def]
  calc
    ∑ j, Optimization.klDivergenceScalar (marketPrice b' j) (marketPrice b j) ≤
        ∑ j, ∑ i, Optimization.klDivergenceScalar (b' i j) (b i j) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [marketPrice_def, marketPrice_def]
      exact klDivergenceScalar_sum_le_of_pos Finset.univ (fun i _ ↦ hb' i j) (fun i _ ↦ hb i j)
    _ = ∑ i, vecKLDiv (b' i) (b i) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ (vecKLDiv_def (b' i) (b i)).symm

/-! ### Part 2: Bregman Divergence and Mirror Descent Convergence -/

/-- Bregman divergence $d_h(b, a) = h(b) - h(a) - \langle \nabla h(a), b - a \rangle$ generated by
a scalar regularizer $h$ and linear gradient family $dh$, recalled from canonical
`Optimization.linearBregmanDiv`. -/
public abbrev bregmanDiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : E → ℝ) (dh : E → E →ₗ[ℝ] ℝ) (b a : E) : ℝ :=
  Optimization.linearBregmanDiv h dh b a

theorem bregmanDiv_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : E → ℝ) (dh : E → E →ₗ[ℝ] ℝ) (b a : E) :
    bregmanDiv h dh b a = h b - h a - dh a (b - a) :=
  Optimization.linearBregmanDiv_def h dh b a

theorem bregmanDiv_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : E → ℝ) (dh : E → E →ₗ[ℝ] ℝ) (a : E) :
    bregmanDiv h dh a a = 0 :=
  Optimization.linearBregmanDiv_self h dh a

/-- Exact three-point identity for Bregman divergences:
$d_h(b, a) - d_h(b, c) - d_h(c, a) = \langle \nabla h(c) - \nabla h(a), b - c \rangle$. -/
theorem bregmanDiv_three_point {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : E → ℝ) (dh : E → E →ₗ[ℝ] ℝ) (b a c : E) :
    bregmanDiv h dh b a - bregmanDiv h dh b c - bregmanDiv h dh c a =
      (dh c - dh a) (b - c) :=
  Optimization.linearBregmanDiv_three_point h dh b a c

/-- Nonnegativity of the Bregman divergence of a convex regularizer along segments from `U ⊆ C`. -/
theorem bregmanDiv_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C U : Set E} (hUC : U ⊆ C) {h : E → ℝ} {dh : E → E →ₗ[ℝ] ℝ}
    (hh : ConvexOn ℝ C h)
    (hdh : ∀ a ∈ U, ∀ b ∈ C, HasDerivAt (fun τ : ℝ ↦ h (a + τ • (b - a))) (dh a (b - a)) 0)
    {b a : E} (hb : b ∈ C) (ha : a ∈ U) :
    0 ≤ bregmanDiv h dh b a :=
  Optimization.linearBregmanDiv_nonneg hUC hh hdh hb ha

/-- First-order variational optimality condition for a single Mirror Descent step when both the
current and updated iterates lie in the differentiability locus `U ⊆ C`. -/
theorem mirrorDescentStep_variational {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C U : Set E} (hC : Convex ℝ C) {γ : ℝ} (hγ : 0 < γ)
    {h : E → ℝ} {dh df : E → E →ₗ[ℝ] ℝ}
    (hdh : ∀ a ∈ U, ∀ b ∈ C, HasDerivAt (fun τ : ℝ ↦ h (a + τ • (b - a))) (dh a (b - a)) 0)
    {bt btNext : E} (hbtNext : btNext ∈ U)
    (hstep : IsMirrorDescentStep C γ (bregmanDiv h dh) df bt btNext)
    {b : E} (hb : b ∈ C) :
    0 ≤ (df bt + (1 / γ) • (dh btNext - dh bt)) (b - btNext) :=
  Optimization.mirrorDescentStep_variational hC hγ hdh hbtNext hstep hb

/-- Per-step objective monotonicity $f(b^{t+1}) \le f(b^t)$ of Mirror Descent with step size
$\Gamma = 1 / L$. -/
theorem mirrorDescentStep_obj_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C U : Set E} (hUC : U ⊆ C) {L : ℝ} (hL : 0 < L)
    {d : E → E → ℝ} (hd_self : ∀ a, d a a = 0)
    {f : E → ℝ} {df : E → E →ₗ[ℝ] ℝ} (hf : IsLBregmanConvexOn C U L d f df)
    {bt btNext : E} (hbt : bt ∈ U) (hstep : IsMirrorDescentStep C (1 / L) d df bt btNext) :
    f btNext ≤ f bt :=
  Optimization.mirrorDescentStep_obj_le hUC hL hd_self hf hbt hstep

/-- Per-step Lyapunov telescope bound
$f(b^{t+1}) - f(b^*) \le L (d_h(b^*, b^t) - d_h(b^*, b^{t+1}))$ for Mirror Descent with
$\Gamma = 1 / L$. -/
theorem mirrorDescentStep_lyapunov_bound {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {U : Set E} {L : ℝ} (hL : 0 < L)
    {h : E → ℝ} {dh : E → E →ₗ[ℝ] ℝ}
    (hdh : ∀ a ∈ U, ∀ b ∈ C, HasDerivAt (fun τ : ℝ ↦ h (a + τ • (b - a))) (dh a (b - a)) 0)
    {f : E → ℝ} {df : E → E →ₗ[ℝ] ℝ}
    (hf : IsLBregmanConvexOn C U L (bregmanDiv h dh) f df)
    {bt btNext bStar : E} (hbt : bt ∈ U) (hbtNext : btNext ∈ U) (hbStar : bStar ∈ C)
    (hstep : IsMirrorDescentStep C (1 / L) (bregmanDiv h dh) df bt btNext) :
    f btNext - f bStar ≤
      L * (bregmanDiv h dh bStar bt - bregmanDiv h dh bStar btNext) :=
  Optimization.mirrorDescentStep_lyapunov_bound hC hL hdh hf hbt hbtNext hbStar hstep

/-- $O(1 / T)$ convergence rate of Mirror Descent with step-size parameter $\Gamma = 1 / L$ on an
$L$-Bregman convex objective. -/
theorem mirrorDescent_rate_of_isLBregmanConvexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C U : Set E} (hC : Convex ℝ C) (hUC : U ⊆ C) {L : ℝ} (hL : 0 < L)
    {h : E → ℝ} {dh : E → E →ₗ[ℝ] ℝ} (hh : ConvexOn ℝ C h)
    (hdh : ∀ a ∈ U, ∀ b ∈ C, HasDerivAt (fun τ : ℝ ↦ h (a + τ • (b - a))) (dh a (b - a)) 0)
    {f : E → ℝ} {df : E → E →ₗ[ℝ] ℝ}
    (hf : IsLBregmanConvexOn C U L (bregmanDiv h dh) f df)
    {b : ℕ → E} {T : ℕ} (hT : 1 ≤ T)
    (hbU : ∀ t ≤ T, b t ∈ U)
    (hstep : ∀ t < T, IsMirrorDescentStep C (1 / L) (bregmanDiv h dh) df (b t) (b (t + 1)))
    {bStar : E} (hbStar : bStar ∈ C) :
    f (b T) - f bStar ≤ L * bregmanDiv h dh bStar (b 0) / (T : ℝ) :=
  Optimization.mirrorDescent_rate_of_isLBregmanConvexOn hC hUC hL hh hdh hf hT hbU hstep hbStar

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

/-- Inclusion `shmyrevInterior K ⊆ shmyrevDomain K`. -/
theorem shmyrevInterior_subset_shmyrevDomain [Fintype κ] (K : ι → ℝ) :
    shmyrevInterior (κ := κ) K ⊆ shmyrevDomain (κ := κ) K :=
  fun _ hb ↦ (mem_shmyrevInterior_iff.mp hb).1

/-- Congruence of `IsLBregmanConvexOn` under divergence agreement on `C × U`. -/
theorem IsLBregmanConvexOn.congr_div {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C U : Set E} {L : ℝ} {d₁ d₂ : E → E → ℝ} {f : E → ℝ} {df : E → E →ₗ[ℝ] ℝ}
    (hf : IsLBregmanConvexOn C U L d₁ f df)
    (hd : ∀ b ∈ C, ∀ a ∈ U, d₁ b a = d₂ b a) :
    IsLBregmanConvexOn C U L d₂ f df :=
  Optimization.IsLBregmanConvexOn.congr_div hf hd

/-- Congruence of `IsMirrorDescentStep` under divergence agreement at `bt` across `C`. -/
theorem IsMirrorDescentStep.congr_div {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {γ : ℝ} {d₁ d₂ : E → E → ℝ} {df : E → E →ₗ[ℝ] ℝ} {bt btNext : E}
    (hstep : IsMirrorDescentStep C γ d₁ df bt btNext)
    (hd : ∀ b ∈ C, d₁ b bt = d₂ b bt) :
    IsMirrorDescentStep C γ d₂ df bt btNext :=
  Optimization.IsMirrorDescentStep.congr_div hstep hd

/-- Inverse-$\rho$ weighted negative-entropy regularizer
$h_\rho(b) = \sum_i \frac{1}{\rho_i} \sum_j (b_{ij} \ln b_{ij} - b_{ij})$. -/
noncomputable def weightedNegEntropy [Fintype ι] [Fintype κ]
    (ρ : ι → ℝ) (b : ι → κ → ℝ) : ℝ :=
  ∑ i, (1 / ρ i) * ∑ j, (b i j * Real.log (b i j) - b i j)

theorem weightedNegEntropy_def [Fintype ι] [Fintype κ]
    (ρ : ι → ℝ) (b : ι → κ → ℝ) :
    weightedNegEntropy ρ b = ∑ i, (1 / ρ i) * ∑ j, (b i j * Real.log (b i j) - b i j) := by rfl

/-- Linear gradient $\langle \nabla h_\rho(a), u \rangle = \sum_i \frac{1}{\rho_i} \sum_j
(\ln a_{ij}) u_{ij}$ of `weightedNegEntropy` at a positive spending matrix $a$. -/
noncomputable def weightedNegEntropyGrad [Fintype ι] [Fintype κ]
    (ρ : ι → ℝ) (a : ι → κ → ℝ) : (ι → κ → ℝ) →ₗ[ℝ] ℝ where
  toFun u := ∑ i, (1 / ρ i) * ∑ j, Real.log (a i j) * u i j
  map_add' u v := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring

theorem weightedNegEntropyGrad_apply [Fintype ι] [Fintype κ]
    (ρ : ι → ℝ) (a u : ι → κ → ℝ) :
    weightedNegEntropyGrad ρ a u = ∑ i, (1 / ρ i) * ∑ j, Real.log (a i j) * u i j := by rfl

private lemma mul_log_sub_mul_log_sub_log_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log x - y * Real.log y - Real.log y * (x - y) =
      Optimization.klDivergenceScalar x y + (x - y) := by
  rw [Optimization.klDivergenceScalar_def]
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp
    ring
  · rw [Real.log_div hx_pos.ne' hy.ne']
    ring

/-- Agreement of `weightedKLDiv` with the Bregman divergence of `weightedNegEntropy` for all
nonnegative $b$ and strictly positive $a$. -/
theorem weightedKLDiv_eq_bregmanDiv [Fintype ι] [Fintype κ]
    (ρ : ι → ℝ) {b a : ι → κ → ℝ} (hb : ∀ i j, 0 ≤ b i j) (ha : ∀ i j, 0 < a i j) :
    weightedKLDiv ρ b a =
      bregmanDiv (weightedNegEntropy ρ) (weightedNegEntropyGrad ρ) b a := by
  rw [weightedKLDiv_def, bregmanDiv_def, weightedNegEntropy_def, weightedNegEntropy_def,
    weightedNegEntropyGrad_apply, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecKLDiv_def, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hscalar := mul_log_sub_mul_log_sub_log_mul (hb i j) (ha i j)
  simp only [Pi.sub_apply]
  linarith

/-- Convexity of `weightedNegEntropy ρ` on the nonnegative orthant when $\rho_i > 0$. -/
theorem convexOn_weightedNegEntropy [Fintype ι] [Fintype κ] {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i) :
    ConvexOn ℝ {b : ι → κ → ℝ | ∀ i j, 0 ≤ b i j} (weightedNegEntropy ρ) := by
  refine ⟨fun x hx y hy u v hu hv _ i j ↦
    add_nonneg (mul_nonneg hu (hx i j)) (mul_nonneg hv (hy i j)), ?_⟩
  intro x hx y hy u v hu hv huv
  simp only [weightedNegEntropy_def, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hρi : 0 ≤ 1 / ρ i := one_div_nonneg.mpr (hρ i).le
  have hrhs :
      u * (1 / ρ i * ∑ j, (x i j * Real.log (x i j) - x i j)) +
        v * (1 / ρ i * ∑ j, (y i j * Real.log (y i j) - y i j)) =
      (1 / ρ i) * ∑ j,
        (u * (x i j * Real.log (x i j) - x i j) + v * (y i j * Real.log (y i j) - y i j)) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hrhs]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hρi
  have hlog := Real.convexOn_mul_log.2 (hx i j) (hy i j) hu hv huv
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hlog ⊢
  linarith

private lemma hasDerivAt_fun_add {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun τ ↦ f τ + g τ) (f' + g') x := by
  have h : (fun τ ↦ f τ + g τ) = f + g := by ext τ; rfl
  rw [h]
  exact hf.add hg

private lemma hasDerivAt_fun_sub {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun τ ↦ f τ - g τ) (f' - g') x := by
  have h : (fun τ ↦ f τ - g τ) = f - g := by ext τ; rfl
  rw [h]
  exact hf.sub hg

private lemma hasDerivAt_fun_sum {γ : Type*} (s : Finset γ) {φ : γ → ℝ → ℝ} {φ' : γ → ℝ} {x : ℝ}
    (hφ : ∀ i ∈ s, HasDerivAt (φ i) (φ' i) x) :
    HasDerivAt (fun τ ↦ ∑ i ∈ s, φ i τ) (∑ i ∈ s, φ' i) x := by
  have h : (fun τ ↦ ∑ i ∈ s, φ i τ) = ∑ i ∈ s, φ i := by ext τ; simp
  rw [h]
  exact HasDerivAt.sum hφ

/-- Directional derivative of `weightedNegEntropy ρ` at any positive matrix `a`. -/
theorem hasDerivAt_weightedNegEntropy_line [Fintype ι] [Fintype κ]
    (ρ : ι → ℝ) {a : ι → κ → ℝ} (ha : ∀ i j, 0 < a i j) (u : ι → κ → ℝ) :
    HasDerivAt (fun τ : ℝ ↦ weightedNegEntropy ρ (a + τ • u))
      (weightedNegEntropyGrad ρ a u) 0 := by
  have hterm : ∀ (i : ι) (j : κ),
      HasDerivAt (fun τ : ℝ ↦ (a + τ • u) i j * Real.log ((a + τ • u) i j) - (a + τ • u) i j)
        (Real.log (a i j) * u i j) 0 := by
    intro i j
    have hcoord : HasDerivAt (fun τ : ℝ ↦ (a + τ • u) i j) (u i j) 0 := by
      have hf : (fun τ : ℝ ↦ (a + τ • u) i j) = fun τ ↦ a i j + τ * u i j := by
        ext τ; simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hf]
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (u i j)).const_add (a i j)
    have hml :
        HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log (a i j) + 1)
          ((a + (0 : ℝ) • u) i j) := by
      simpa using Real.hasDerivAt_mul_log (ha i j).ne'
    have hcomp := hasDerivAt_fun_sub (hml.comp (0 : ℝ) hcoord) hcoord
    have hval : (Real.log (a i j) + 1) * u i j - u i j = Real.log (a i j) * u i j := by ring
    rwa [hval] at hcomp
  have hsum := hasDerivAt_fun_sum Finset.univ fun i _ ↦
    (hasDerivAt_fun_sum Finset.univ fun j _ ↦ hterm i j).const_mul (1 / ρ i)
  have hfun : (fun τ : ℝ ↦ ∑ i, (1 / ρ i) * ∑ j,
      ((a + τ • u) i j * Real.log ((a + τ • u) i j) - (a + τ • u) i j)) =
      fun τ ↦ weightedNegEntropy ρ (a + τ • u) := by
    ext τ; rw [weightedNegEntropy_def]
  rw [hfun] at hsum
  rwa [weightedNegEntropyGrad_apply]

/-- Specialization of `mirrorDescent_rate_of_isLBregmanConvexOn` to `weightedKLDiv ρ` on
`shmyrevDomain K` and `shmyrevInterior K`. -/
theorem mirrorDescent_rate_weightedKLDiv [Fintype ι] [Fintype κ]
    {ρ K : ι → ℝ} (hρ : ∀ i, 0 < ρ i) {L : ℝ} (hL : 0 < L)
    {f : (ι → κ → ℝ) → ℝ} {df : (ι → κ → ℝ) → (ι → κ → ℝ) →ₗ[ℝ] ℝ}
    (hf : IsLBregmanConvexOn (shmyrevDomain K) (shmyrevInterior K) L (weightedKLDiv ρ) f df)
    {b : ℕ → ι → κ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hb_int : ∀ t ≤ T, b t ∈ shmyrevInterior K)
    (hstep : ∀ t < T, IsMirrorDescentStep (shmyrevDomain K) (1 / L) (weightedKLDiv ρ) df
      (b t) (b (t + 1)))
    {bStar : ι → κ → ℝ} (hbStar : bStar ∈ shmyrevDomain K) :
    f (b T) - f bStar ≤ L * weightedKLDiv ρ bStar (b 0) / (T : ℝ) := by
  have hdom_nonneg : shmyrevDomain (κ := κ) K ⊆ {x : ι → κ → ℝ | ∀ i j, 0 ≤ x i j} :=
    fun x hx i j ↦ ((mem_shmyrevDomain_iff.mp hx) i).1 j
  have hh_conv : ConvexOn ℝ (shmyrevDomain (κ := κ) K) (weightedNegEntropy ρ) :=
    (convexOn_weightedNegEntropy (κ := κ) hρ).subset hdom_nonneg (convex_shmyrevDomain K)
  have hdh : ∀ a ∈ shmyrevInterior (κ := κ) K, ∀ x ∈ shmyrevDomain (κ := κ) K,
      HasDerivAt (fun τ : ℝ ↦ weightedNegEntropy ρ (a + τ • (x - a)))
        (weightedNegEntropyGrad ρ a (x - a)) 0 :=
    fun a ha x _ ↦ hasDerivAt_weightedNegEntropy_line ρ (mem_shmyrevInterior_iff.mp ha).2 (x - a)
  have hf_breg :
      IsLBregmanConvexOn (shmyrevDomain K) (shmyrevInterior K) L
        (bregmanDiv (weightedNegEntropy ρ) (weightedNegEntropyGrad ρ)) f df :=
    hf.congr_div fun x hx a ha ↦ weightedKLDiv_eq_bregmanDiv ρ (hdom_nonneg hx)
      (mem_shmyrevInterior_iff.mp ha).2
  have hstep_breg : ∀ t < T,
      IsMirrorDescentStep (shmyrevDomain K) (1 / L)
        (bregmanDiv (weightedNegEntropy ρ) (weightedNegEntropyGrad ρ)) df (b t) (b (t + 1)) :=
    fun t ht ↦ (hstep t ht).congr_div fun x hx ↦ weightedKLDiv_eq_bregmanDiv ρ (hdom_nonneg hx)
      (mem_shmyrevInterior_iff.mp (hb_int t ht.le)).2
  have hrate := mirrorDescent_rate_of_isLBregmanConvexOn (convex_shmyrevDomain K)
    (shmyrevInterior_subset_shmyrevDomain K) hL hh_conv hdh hf_breg hT hb_int hstep_breg hbStar
  rwa [← weightedKLDiv_eq_bregmanDiv ρ (hdom_nonneg hbStar)
    (mem_shmyrevInterior_iff.mp (hb_int 0 (Nat.zero_le T))).2] at hrate

end Papers.arxiv_2106_12332
