module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Desmond J. Higham, Henry-Louis de
   Kergorlay, "Mean Field Analysis of Hypergraph Contagion Models", arXiv:2108.05451,
   https://arxiv.org/abs/2108.05451. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05451.MeanFieldStability

import PaperLib.Analysis.ODE.NonlinearComparison
import Mathlib.Topology.Order.IntermediateValue

/-!
# Genuine-Carrier Counterexamples for Documented Source Discrepancies

Constructs explicit, `sorry`-free counterexamples on canonical `Hypergraph`, `Matrix`,
`EuclideanSpace`, `ODE`, and `ConcaveOn` carriers for all 7 mathematical discrepancies documented in
`README.md#formalization-notes` from Higham and de Kergorlay (`arXiv:2108.05451`):

1. `erratum1_exact_decoupling_false`: correlated joint distribution on a 3-vertex hyperedge
   falsifying exact expectation decoupling `(1 - p₀) * E[λ₀(X)]` (Eqs. (3.1), (4.1)) and the
   naive `(1 - p₀) * c_f * (W *ᵥ p)₀` upper differential inequality (Eq. (4.2), `\label{eq: ODI}`).
2. `erratum2_odi_nonunique`: Peano branching `u(t) = (max t 0)^2` above `y(t) = 0` for
   `F(t, y) = 2 * √(max y 0)`, falsifying `\label{thm: ODI}` (Theorem 4.1) without a one-sided
   Lipschitz bound.
3. `erratum3_odi_system_and_backward`: failure of ODE system comparison without quasimonotonicity,
   in backward time `t < 0`, and non-quasimonotonicity of `upperField` on `ℝ²` (`K₂`).
4. `erratum4_gas_Rn_false`: nonzero equilibria of `mfField` and `upperField` in `ℝ²` (linear
   concave rate at `(-1, -1)`) and a strictly positive equilibrium `(r, r, r)` with `r ∈ [2, 4]`
   for collective contagion on `ℝ³` even below the spectral threshold.
5. `erratum5_bernoulli_sum_typo`: discrepancy between `psi` (`lemma_bernoulli_sum` with
   `k.choose l`) and the paper's literal `\label{lemma: bernouilli sum}` (Lemma 5.1) formula using
   `(l + k).choose l`.
6. `erratum6_lemma_53_and_xk_positive`: positivity of `paperXk` (`1 > 0` for concave `2x - x²`),
   failure of `\label{lemma: rewrite sum of partials in terms of x_k}` (Lemma 5.2) even for
   `f(l) = l`, positivity of `forwardDiffCoeff` (`1 > 0` for monotone concave `min x 1`), and
   negative off-diagonal Jacobian partial sum (`-1/5 < 0`) for concave `4x - x²` nonnegative on
   `{0, ..., 4}`.
7. `erratum7_collective_partial_bound_false`: failure of the collective-contagion partial-derivative
   bound `∑ f(l) ∂Ψ/∂p_K ≤ c₂ / c₁` (`main.tex:967`) and positive symmetrized-Jacobian
   eigenvalue / logarithmic norm (`1/5 ≤ λ_max(S)`) inside `[0, 1]³` below the spectral threshold
   (`main.tex:982`).

All declarations live strictly in `namespace Papers.arxiv_2108_05451` and use standard Lean axioms
only.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set Topology
open scoped BigOperators Hypergraph Matrix NNReal

namespace Papers.arxiv_2108_05451

section SharedConstructions

/-- Complete single-hyperedge hypergraph on `Fin N` with `vertexSet = Set.univ` and
`edgeSet = {Set.univ}`. -/
def singleEdgeHypergraph (N : ℕ) : Hypergraph (Fin N) where
  vertexSet := Set.univ
  edgeSet := {Set.univ}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

theorem singleEdgeHypergraph_def (N : ℕ) :
    singleEdgeHypergraph N =
      { vertexSet := Set.univ
        edgeSet := {Set.univ}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := by
  rfl

@[simp]
theorem singleEdgeHypergraph_vertexSet (N : ℕ) :
    V(singleEdgeHypergraph N) = Set.univ := by rfl

@[simp]
theorem singleEdgeHypergraph_edgeSet (N : ℕ) :
    E(singleEdgeHypergraph N) = {Set.univ} := by rfl

/-- Literal coefficient `x_k` from Eq. (5.5) (`\label{eq:xkdef}`) of `arXiv:2108.05451`, using
binomial weights `Nat.choose (2 * k - l) (k - l)` instead of the alternating forward difference. -/
def paperXk (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  f k + ∑ l ∈ Finset.Icc 1 (k - 1),
    (-1 : ℝ) ^ l * ((Nat.choose (2 * k - l) (k - l) : ℕ) : ℝ) * f (k - l)

theorem paperXk_def (f : ℕ → ℝ) (k : ℕ) :
    paperXk f k = f k + ∑ l ∈ Finset.Icc 1 (k - 1),
      (-1 : ℝ) ^ l * ((Nat.choose (2 * k - l) (k - l) : ℕ) : ℝ) * f (k - l) := by
  rfl

private lemma activeEdges_singleEdgeHypergraph {N : ℕ} (hN : 2 ≤ N) :
    activeEdges (singleEdgeHypergraph N) = {Finset.univ} := by
  ext h
  rw [mem_activeEdges_iff, singleEdgeHypergraph_edgeSet, Set.mem_singleton_iff,
    Finset.coe_eq_univ, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl, _⟩; rfl
  · rintro rfl; exact ⟨rfl, by simpa using hN⟩

private lemma coMembershipMatrix_singleEdgeHypergraph {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) :
    coMembershipMatrix (singleEdgeHypergraph N) i j = 1 := by
  rw [coMembershipMatrix_apply, activeEdges_singleEdgeHypergraph hN, Finset.sum_singleton,
    incidenceEntry_of_mem (Finset.mem_univ i), incidenceEntry_of_mem (Finset.mem_univ j), mul_one]

private lemma sq_sum_le_card_mul_sum_sq_fin {N : ℕ} (x : Fin N → ℝ) :
    (∑ i : Fin N, x i) ^ 2 ≤ (N : ℝ) * ∑ i : Fin N, x i ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp :
      ∑ i : Fin N, ∑ j : Fin N, (x i - x j) ^ 2 =
        2 * (N : ℝ) * ∑ i : Fin N, x i ^ 2 - 2 * (∑ i : Fin N, x i) ^ 2 := by
    have h1 : ∀ i : Fin N,
        ∑ j : Fin N, (x i - x j) ^ 2 =
          (N : ℝ) * x i ^ 2 - 2 * x i * (∑ j : Fin N, x j) + ∑ j : Fin N, x j ^ 2 := fun i ↦ by
      have hid : ∀ j : Fin N, (x i - x j) ^ 2 = x i ^ 2 - 2 * x i * x j + x j ^ 2 :=
        fun j ↦ by ring
      simp_rw [hid, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hmul : ∑ j : Fin N, 2 * x i * x j = 2 * x i * ∑ j : Fin N, x j := by
        rw [Finset.mul_sum]
      rw [hmul]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ha : ∑ i : Fin N, (N : ℝ) * x i ^ 2 = (N : ℝ) * ∑ i : Fin N, x i ^ 2 := by
      rw [Finset.mul_sum]
    have hb : ∑ i : Fin N, 2 * x i * ∑ j : Fin N, x j = 2 * (∑ i : Fin N, x i) ^ 2 := by
      have hid2 : ∀ i : Fin N, 2 * x i * (∑ j : Fin N, x j) = (2 * ∑ j : Fin N, x j) * x i :=
        fun i ↦ by ring
      simp_rw [hid2, ← Finset.mul_sum]
      ring
    have hc : ∑ _i : Fin N, ∑ j : Fin N, x j ^ 2 = (N : ℝ) * ∑ j : Fin N, x j ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ha, hb, hc]
    ring
  linarith

private lemma maxEigenvalue_coMembershipMatrix_singleEdgeHypergraph {N : ℕ} [NeZero N]
    (hN : 2 ≤ N) :
    (coMembershipMatrix_isHermitian (singleEdgeHypergraph N)).maxEigenvalue = (N : ℝ) := by
  set hH := coMembershipMatrix_isHermitian (singleEdgeHypergraph N)
  have hmulVec : ∀ x : Fin N → ℝ, ∀ i : Fin N,
      (coMembershipMatrix (singleEdgeHypergraph N) *ᵥ x) i = ∑ j : Fin N, x j := fun x i ↦ by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coMembershipMatrix_singleEdgeHypergraph hN i j, one_mul]
  have hle : hH.maxEigenvalue ≤ (N : ℝ) := by
    obtain ⟨u, hu⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
    let v : Fin N → ℝ := (hH.eigenvectorBasis u).ofLp
    have hv_norm : v ⬝ᵥ v = 1 := by
      have hn := hH.eigenvectorBasis.norm_eq_one u
      have hsq : ‖hH.eigenvectorBasis u‖ ^ 2 = 1 := by rw [hn, one_pow]
      rw [EuclideanSpace.real_norm_sq_eq] at hsq
      simpa only [v, dotProduct, ← sq] using hsq
    have hv_eig : coMembershipMatrix (singleEdgeHypergraph N) *ᵥ v = hH.eigenvalues u • v := by
      have hm := hH.mulVec_eigenvectorBasis u
      simpa only [v, RCLike.ofReal_real_eq_id, id_eq] using hm
    have hmax : hH.maxEigenvalue = v ⬝ᵥ (coMembershipMatrix (singleEdgeHypergraph N) *ᵥ v) := by
      rw [← hu, hv_eig, dotProduct_smul, hv_norm, smul_eq_mul, mul_one]
    have hquad :
        v ⬝ᵥ (coMembershipMatrix (singleEdgeHypergraph N) *ᵥ v) = (∑ i : Fin N, v i) ^ 2 := by
      simp_rw [dotProduct, hmulVec, ← Finset.sum_mul, sq]
    have hv_sq : ∑ i : Fin N, v i ^ 2 = 1 := by
      simpa only [dotProduct, ← sq] using hv_norm
    rw [hmax, hquad]
    have hcs := sq_sum_le_card_mul_sum_sq_fin v
    rwa [hv_sq, mul_one] at hcs
  have hge : (N : ℝ) ≤ hH.maxEigenvalue := by
    let w : Fin N → ℝ := fun _ ↦ 1
    have hw_dot : w ⬝ᵥ w = (N : ℝ) := by simp [w, dotProduct]
    have hw_quad :
        w ⬝ᵥ (coMembershipMatrix (singleEdgeHypergraph N) *ᵥ w) = (N : ℝ) * (N : ℝ) := by
      simp [w, dotProduct, hmulVec]
    have hray := hH.dotProduct_le_maxEigenvalue_mul w
    rw [hw_dot, hw_quad] at hray
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    nlinarith
  exact le_antisymm hle hge

private lemma psi_univ_const {N : ℕ} (l : ℕ) (r : ℝ) :
    psi (Finset.univ : Finset (Fin N)) l (fun _ ↦ r) =
      ((Nat.choose N l : ℕ) : ℝ) * r ^ l * (1 - r) ^ (N - l) := by
  rw [psi_def]
  have hterm : ∀ J ∈ (Finset.univ : Finset (Fin N)).powersetCard l,
      (∏ _j ∈ J, r) * ∏ _j ∈ Finset.univ \ J, (1 - r) = r ^ l * (1 - r) ^ (N - l) := by
    intro J hJ
    have hcard : J.card = l := (Finset.mem_powersetCard.mp hJ).2
    have hsub : (Finset.univ \ J).card = N - l := by
      rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin, hcard]
    rw [Finset.prod_const, Finset.prod_const, hcard, hsub]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma concaveOn_quad (c : ℝ) : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ ↦ c * x - x ^ 2) := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hid :
      c * (a * x + b * y) - (a * x + b * y) ^ 2 - (a * (c * x - x ^ 2) + b * (c * y - y ^ 2)) =
        a * b * (x - y) ^ 2 + (a * x ^ 2 + b * y ^ 2) * (1 - (a + b)) := by ring
  have hdiff :
      c * (a * x + b * y) - (a * x + b * y) ^ 2 - (a * (c * x - x ^ 2) + b * (c * y - y ^ 2)) =
        a * b * (x - y) ^ 2 := by
    rw [hid, hab]; ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

private lemma concaveOn_min_one : ConcaveOn ℝ (Set.Ici 0) (fun x : ℝ ↦ min x 1) := by
  refine ⟨convex_Ici 0, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  refine le_min ?_ ?_
  · nlinarith [min_le_left x 1, min_le_left y 1]
  · nlinarith [min_le_right x 1, min_le_right y 1]

private lemma concaveOn_id_ici : ConcaveOn ℝ (Set.Ici 0) (id : ℝ → ℝ) := by
  refine ⟨convex_Ici 0, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [smul_eq_mul, id_def, le_refl]

private lemma hasDerivAt_sq_max_zero_real (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ 2) (2 * max r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hev : (fun s : ℝ ↦ (max s 0) ^ 2) =ᶠ[𝓝 r] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hr] with s hs
      simp [max_eq_right hs.le]
    rw [max_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto
      rw [abs_zero] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, max_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmax_le : |max h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [max_eq_right h0, abs_zero]; exact abs_nonneg h
      · rw [max_eq_left h0]
    calc |h|⁻¹ * (|max h 0| * |max h 0|)
        ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmax_le hmax_le (abs_nonneg _) (abs_nonneg _))
          (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have hev : (fun s : ℝ ↦ (max s 0) ^ 2) =ᶠ[𝓝 r] fun s ↦ s ^ 2 := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      simp [max_eq_left hs.le]
    rw [max_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring :
      HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r).congr_of_eventuallyEq hev

end SharedConstructions

section Errata

/-- **Erratum 1 (Exact expectation decoupling Eqs. (3.1)/(4.1) and naive ODI Eq. (4.2) fail)**:
on the single-hyperedge 3-vertex hypergraph `H₃ = singleEdgeHypergraph 3` with `β = 1` and
`f(k) = k`, the explicit correlated distribution `μ` on `Fin 3 → Bool` assigning weights `5/10`,
`4/10`, and `1/10` to `![true, false, false]`, `![false, true, true]`, and
`![false, false, false]` satisfies `p₀ = E[X₀] = 5/10`, `(1 - p₀) * E[λ₀(X)] = 13/20`, and
`(1 - p₀) * c_f * (W *ᵥ p)₀ = 13/20`, whereas the true exact birth term `E[(1 - X₀) * λ₀(X)]`
equals `4/5 ≠ 13/20` (exceeding both the decoupled right-hand side and the naive upper bound). -/
theorem erratum1_exact_decoupling_false :
    let H₃ : Hypergraph (Fin 3) := singleEdgeHypergraph 3
    let x₁ : Fin 3 → Bool := ![true, false, false]
    let x₂ : Fin 3 → Bool := ![false, true, true]
    let x₀ : Fin 3 → Bool := ![false, false, false]
    let μ : (Fin 3 → Bool) → ℝ := fun x ↦
      if x = x₁ then 5 / 10 else if x = x₂ then 4 / 10 else if x = x₀ then 1 / 10 else 0
    let p : Fin 3 → ℝ := fun i ↦ ∑ x : Fin 3 → Bool, μ x * (if x i then 1 else 0)
    let f : ℕ → ℝ := fun k ↦ (k : ℝ)
    (∀ x, 0 ≤ μ x) ∧
    (∑ x : Fin 3 → Bool, μ x = 1) ∧
    p 0 = 5 / 10 ∧
    cfRate 3 f = 1 ∧
    (1 - p 0) * (∑ x : Fin 3 → Bool, μ x * infectionRate H₃ 1 f x 0) = 13 / 20 ∧
    (∑ x : Fin 3 → Bool,
      μ x * ((1 - (if x 0 then (1 : ℝ) else 0)) * infectionRate H₃ 1 f x 0)) = 4 / 5 ∧
    (4 / 5 : ℝ) ≠ 13 / 20 ∧
    (1 - p 0) * cfRate 3 f * (coMembershipMatrix H₃ *ᵥ p) 0 <
      ∑ x : Fin 3 → Bool,
        μ x * ((1 - (if x 0 then (1 : ℝ) else 0)) * infectionRate H₃ 1 f x 0) := by
  dsimp only
  set H₃ : Hypergraph (Fin 3) := singleEdgeHypergraph 3
  set x₁ : Fin 3 → Bool := ![true, false, false]
  set x₂ : Fin 3 → Bool := ![false, true, true]
  set x₀ : Fin 3 → Bool := ![false, false, false]
  let μ : (Fin 3 → Bool) → ℝ := fun x ↦
    if x = x₁ then 5 / 10 else if x = x₂ then 4 / 10 else if x = x₀ then 1 / 10 else 0
  let p : Fin 3 → ℝ := fun i ↦ ∑ x : Fin 3 → Bool, μ x * (if x i then 1 else 0)
  let f : ℕ → ℝ := fun k ↦ (k : ℝ)
  have hx12 : x₁ ≠ x₂ := fun h ↦ by
    have h0 := congrFun h 0; simp [x₁, x₂] at h0
  have hx10 : x₁ ≠ x₀ := fun h ↦ by
    have h0 := congrFun h 0; simp [x₁, x₀] at h0
  have hx20 : x₂ ≠ x₀ := fun h ↦ by
    have h1 := congrFun h 1; simp [x₂, x₀] at h1
  have hsum_mu : ∀ g : (Fin 3 → Bool) → ℝ,
      (∑ x : Fin 3 → Bool, μ x * g x) =
        (5 / 10) * g x₁ + (4 / 10) * g x₂ + (1 / 10) * g x₀ := fun g ↦ by
    let S : Finset (Fin 3 → Bool) := {x₁, x₂, x₀}
    have hsub : ∑ x : Fin 3 → Bool, μ x * g x = ∑ x ∈ S, μ x * g x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun x _ hxS ↦ ?_
      have hne1 : x ≠ x₁ := fun h ↦ hxS (by simp [S, h])
      have hne2 : x ≠ x₂ := fun h ↦ hxS (by simp [S, h])
      have hne0 : x ≠ x₀ := fun h ↦ hxS (by simp [S, h])
      simp [μ, hne1, hne2, hne0]
    rw [hsub]
    have hx1_not : x₁ ∉ ({x₂, x₀} : Finset (Fin 3 → Bool)) := by
      simp [hx12, hx10]
    have hx2_not : x₂ ∉ ({x₀} : Finset (Fin 3 → Bool)) := by simp [hx20]
    simp only [S]
    rw [Finset.sum_insert hx1_not, Finset.sum_insert hx2_not, Finset.sum_singleton]
    have hμ1 : μ x₁ = 5 / 10 := by simp [μ]
    have hμ2 : μ x₂ = 4 / 10 := by simp [μ, hx12.symm]
    have hμ0 : μ x₀ = 1 / 10 := by simp [μ, hx10.symm, hx20.symm]
    rw [hμ1, hμ2, hμ0]
    ring
  have hmu_nn : ∀ x, 0 ≤ μ x := fun x ↦ by dsimp [μ]; split_ifs <;> norm_num
  have hmu_one : ∑ x : Fin 3 → Bool, μ x = 1 := by
    have h := hsum_mu (fun _ ↦ 1)
    simp only [mul_one] at h
    linarith
  have hp0 : p 0 = 5 / 10 := by
    dsimp [p]
    rw [hsum_mu]
    simp [x₁, x₂, x₀]
  have hp1 : p 1 = 4 / 10 := by
    dsimp [p]
    rw [hsum_mu]
    simp [x₁, x₂, x₀]
  have hp2 : p 2 = 4 / 10 := by
    dsimp [p]
    rw [hsum_mu]
    simp [x₁, x₂, x₀]
  have hcf : cfRate 3 f = 1 := by
    have hsup : Finset.sup' (Finset.Icc 1 (max 3 1))
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right 3 1⟩⟩
        (fun m ↦ f m / (m : ℝ)) = 1 := by
      refine le_antisymm (Finset.sup'_le _ _ fun m hm ↦ ?_) ?_
      · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
        dsimp [f]
        rw [div_self hm_pos.ne']
      · have h1 := Finset.le_sup' (fun m ↦ f m / (m : ℝ))
          (Finset.mem_Icc.mpr ⟨le_rfl, le_max_right 3 1⟩)
        simpa [f] using h1
    change Finset.sup' (Finset.Icc 1 (max 3 1))
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right 3 1⟩⟩
        (fun m ↦ f m / (m : ℝ)) ⊔ 0 = 1
    rw [hsup]
    norm_num
  have hrate : ∀ x : Fin 3 → Bool,
      infectionRate H₃ 1 f x 0 =
        (if x 0 then (1 : ℝ) else 0) + (if x 1 then 1 else 0) + (if x 2 then 1 else 0) :=
    fun x ↦ by
      rw [infectionRate_def, one_mul, activeEdges_singleEdgeHypergraph (by omega),
        Finset.sum_singleton, incidenceEntry_of_mem (Finset.mem_univ 0), one_mul]
      simp only [f, Fin.sum_univ_three]
      push_cast
      ring
  have hr1 : infectionRate H₃ 1 f x₁ 0 = 1 := by rw [hrate]; simp [x₁]
  have hr2 : infectionRate H₃ 1 f x₂ 0 = 2 := by rw [hrate]; simp [x₂]; norm_num
  have hr0 : infectionRate H₃ 1 f x₀ 0 = 0 := by rw [hrate]; simp [x₀]
  have hdecoup : (1 - p 0) * (∑ x : Fin 3 → Bool, μ x * infectionRate H₃ 1 f x 0) = 13 / 20 := by
    rw [hsum_mu (fun x ↦ infectionRate H₃ 1 f x 0), hp0, hr1, hr2, hr0]
    norm_num
  have hexact : (∑ x : Fin 3 → Bool,
      μ x * ((1 - (if x 0 then (1 : ℝ) else 0)) * infectionRate H₃ 1 f x 0)) = 4 / 5 := by
    rw [hsum_mu (fun x ↦ (1 - (if x 0 then (1 : ℝ) else 0)) * infectionRate H₃ 1 f x 0),
      hr1, hr2, hr0]
    simp [x₁, x₂, x₀]
    norm_num
  have hWp0 : (coMembershipMatrix H₃ *ᵥ p) 0 = 13 / 10 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      coMembershipMatrix_singleEdgeHypergraph (by omega) 0 0,
      coMembershipMatrix_singleEdgeHypergraph (by omega) 0 1,
      coMembershipMatrix_singleEdgeHypergraph (by omega) 0 2, hp0, hp1, hp2]
    norm_num
  have hlt : (1 - p 0) * cfRate 3 f * (coMembershipMatrix H₃ *ᵥ p) 0 <
      ∑ x : Fin 3 → Bool,
        μ x * ((1 - (if x 0 then (1 : ℝ) else 0)) * infectionRate H₃ 1 f x 0) := by
    rw [hp0, hcf, hWp0, hexact]
    norm_num
  exact ⟨hmu_nn, hmu_one, hp0, hcf, hdecoup, hexact, by norm_num, hlt⟩

/-- **Erratum 2 (Scalar ODI comparison fails without Lipschitz uniqueness)**: for the continuous
right-hand side `F t y = 2 * √(max y 0)`, both `u(t) = (max t 0)^2` and `y(t) = 0` satisfy
`u'(t) ≤ F t (u t)` and `y'(t) = F t (y t)` everywhere on `ℝ` with `u 0 = y 0`, yet
`y 1 = 0 < 1 = u 1` (refuting Theorem 4.1 without a one-sided Lipschitz condition; see also
`ODE.exists_ode_comparison_nonLipschitz_counterexample`). -/
theorem erratum2_odi_nonunique :
    let F : ℝ → ℝ → ℝ := fun _ y ↦ 2 * Real.sqrt (max y 0)
    (∃ (φ₁ φ₂ : ℝ → ℝ), ContinuousOn φ₁ (Set.Icc 0 1) ∧ ContinuousOn φ₂ (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ₁ (F t (φ₁ t)) t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ₂ (F t (φ₂ t)) t) ∧
      φ₁ 0 ≤ φ₂ 0 ∧ φ₂ 1 < φ₁ 1) ∧
    (∃ (u y : ℝ → ℝ), (∀ t : ℝ, HasDerivAt u (F t (u t)) t) ∧
      (∀ t : ℝ, HasDerivAt y (F t (y t)) t) ∧
      u 0 = y 0 ∧ y 1 < u 1) := by
  refine ⟨ODE.exists_ode_comparison_nonLipschitz_counterexample, ?_⟩
  refine ⟨fun t : ℝ ↦ (max t 0) ^ 2, fun _ : ℝ ↦ 0, fun t ↦ ?_, fun t ↦ ?_,
    by norm_num, by norm_num⟩
  · refine (hasDerivAt_sq_max_zero_real t).congr_deriv ?_
    dsimp only
    rw [max_eq_left (sq_nonneg (max t 0)), Real.sqrt_sq (le_max_right t 0)]
  · simpa using hasDerivAt_const t (0 : ℝ)

/-- **Erratum 3 (System ODE comparison fails without quasimonotonicity, in reverse time, and
for `upperField` on all of `ℝⁿ`)**:
1. Forward comparison fails for smooth linear non-quasimonotone systems on `ℝ²`.
2. Backward (`t < 0`) comparison fails even for smooth linear quasimonotone systems on `ℝ²`.
3. On `H₂ = singleEdgeHypergraph 2`, `upperField (coMembershipMatrix H₂) 1 1 1` is NOT
   quasimonotone on `Set.univ : Set (EuclideanSpace ℝ (Fin 2))` (at `x = (2, 0)` and
   `y = (2, 1)`, `x₀ = y₀` and `x ≤ y`, yet `(upperField ... y)₀ = -5 < -4 = (upperField ... x)₀`).
-/
theorem erratum3_odi_system_and_backward :
    (let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![-x 1, 0]
    let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t ^ 2 / 2, -t]
    let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    (∀ t : ℝ, HasDerivAt u (WithLp.toLp 2 ![t, -1]) t) ∧
    (∀ t : ℝ, ∀ i, (WithLp.toLp 2 ![t, -1]) i ≤ v (u t) i) ∧
    (∀ t : ℝ, HasDerivAt y (v (y t)) t) ∧
    (∀ i, u 0 i ≤ y 0 i) ∧
    (¬ ODE.IsEuclideanQuasimonotoneOn v Set.univ) ∧
    u 1 0 > y 1 0) ∧
    (let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 ![x 1, 0]
    let u : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![-(t ^ 2) / 2, -t]
    let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    ODE.IsEuclideanQuasimonotoneOn v Set.univ ∧
    (∀ t : ℝ, HasDerivAt u (WithLp.toLp 2 ![-t, -1]) t) ∧
    (∀ t : ℝ, ∀ i, (WithLp.toLp 2 ![-t, -1]) i ≤ v (u t) i) ∧
    (∀ t : ℝ, HasDerivAt y (v (y t)) t) ∧
    (∀ i, u 0 i = y 0 i) ∧
    u (-1) 0 < y (-1) 0) ∧
    (let H₂ := singleEdgeHypergraph 2
    let gtilde := upperField (coMembershipMatrix H₂) 1 1 1
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    x 0 = y 0 ∧ (∀ j, x j ≤ y j) ∧ gtilde y 0 < gtilde x 0 ∧
      ¬ ODE.IsEuclideanQuasimonotoneOn gtilde Set.univ) := by
  refine ⟨ODE.exists_noncooperative_forward_counterexample,
    ODE.exists_cooperative_backward_counterexample, ?_⟩
  dsimp only
  set H₂ := singleEdgeHypergraph 2
  set gtilde := upperField (coMembershipMatrix H₂) 1 1 1
  set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  have hx0 : x 0 = y 0 := rfl
  have hle : ∀ j : Fin 2, x j ≤ y j := fun j ↦ by fin_cases j <;> norm_num [x, y]
  have hgx : gtilde x 0 = -4 := by
    rw [upperField_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      coMembershipMatrix_singleEdgeHypergraph (by omega) 0 0,
      coMembershipMatrix_singleEdgeHypergraph (by omega) 0 1]
    simp only [x]
    norm_num
  have hgy : gtilde y 0 = -5 := by
    rw [upperField_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      coMembershipMatrix_singleEdgeHypergraph (by omega) 0 0,
      coMembershipMatrix_singleEdgeHypergraph (by omega) 0 1]
    simp only [y]
    norm_num
  have hlt : gtilde y 0 < gtilde x 0 := by linarith
  refine ⟨hx0, hle, hlt, fun hq ↦ ?_⟩
  have hq0 := (ODE.isEuclideanQuasimonotoneOn_iff.mp hq) x (Set.mem_univ x) y (Set.mem_univ y) 0
    hx0 hle
  linarith

/-- **Erratum 4 (Global asymptotic stability on all of `ℝⁿ` fails outside `[0, 1]ⁿ`)**:
1. On `H₂ = singleEdgeHypergraph 2` with linear concave `f(x) = x`, `β = 1/4`, `δ = 1`, we have
   `λ(W) = 2` so `β * f(1) * λ(W) = 1/2 < 1 = δ`, yet `p_* = (-1, -1) ≠ 0` is a nonzero
   equilibrium of both `mfField H₂ (1/4) 1 (fun k ↦ k)` and
   `upperField (coMembershipMatrix H₂) (1/4) 1 1`.
2. On `H₃ = singleEdgeHypergraph 3` with collective contagion `f = collectiveRate 2 1`, `β = 1/10`,
   `δ = 1`, we have `λ(W) = 3` so `β * (1/2) * λ(W) = 3/20 < 1 = δ`, yet there exists a strictly
   positive equilibrium `p = (r, r, r)` with `r ∈ [2, 4]` (`p ≠ 0` and `∀ i, 0 < p i`)
   satisfying `mfField H₃ (1/10) 1 (collectiveRate 2 1) p = 0`. -/
theorem erratum4_gas_Rn_false :
    (let H₂ := singleEdgeHypergraph 2
    let fReal : ℝ → ℝ := id
    let pStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (-1 : ℝ))
    ConcaveOn ℝ (Set.Ici 0) fReal ∧
    fReal 0 = 0 ∧
    (∀ m : ℕ, 0 ≤ fReal m) ∧
    (coMembershipMatrix_isHermitian H₂).maxEigenvalue = 2 ∧
    (1 / 4 : ℝ) * fReal 1 * (coMembershipMatrix_isHermitian H₂).maxEigenvalue < 1 ∧
    pStar ≠ 0 ∧
    mfField H₂ (1 / 4) 1 (fun k : ℕ ↦ fReal k) pStar = 0 ∧
    upperField (coMembershipMatrix H₂) (1 / 4) 1 1 pStar = 0) ∧
    (let H₃ := singleEdgeHypergraph 3
    (coMembershipMatrix_isHermitian H₃).maxEigenvalue = 3 ∧
    (1 / 10 : ℝ) * ((1 : ℝ) / (2 : ℕ)) *
      (coMembershipMatrix_isHermitian H₃).maxEigenvalue < 1 ∧
    ∃ r ∈ Set.Icc (2 : ℝ) 4,
      let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun _ : Fin 3 ↦ r)
      p ≠ 0 ∧ (∀ i, 0 < p i) ∧
        mfField H₃ (1 / 10) 1 (collectiveRate 2 1) p = 0) := by
  constructor
  · dsimp only
    set H₂ := singleEdgeHypergraph 2
    set pStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (-1 : ℝ))
    have hlam2 : (coMembershipMatrix_isHermitian H₂).maxEigenvalue = 2 :=
      maxEigenvalue_coMembershipMatrix_singleEdgeHypergraph (N := 2) (by omega)
    have hpStar_ne : pStar ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) h
      simp [pStar] at h0
    have hmf : mfField H₂ (1 / 4) 1 (fun k : ℕ ↦ (id : ℝ → ℝ) k) pStar = 0 := by
      ext i
      rw [mfField_apply, PiLp.zero_apply, activeEdges_singleEdgeHypergraph (by omega),
        Finset.sum_singleton, incidenceEntry_of_mem (Finset.mem_univ i), one_mul]
      simp only [id_def]
      rw [sum_mul_psi_eq_sum]
      have hsum : ∑ j ∈ (Finset.univ : Finset (Fin 2)), pStar.ofLp j = -2 := by
        simp [pStar]
      have hpi : pStar.ofLp i = -1 := rfl
      rw [hsum, hpi]
      norm_num
    have hup : upperField (coMembershipMatrix H₂) (1 / 4) 1 1 pStar = 0 := by
      ext i
      rw [upperField_apply, PiLp.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        coMembershipMatrix_singleEdgeHypergraph (by omega) i 0,
        coMembershipMatrix_singleEdgeHypergraph (by omega) i 1]
      simp [pStar]
      norm_num
    refine ⟨concaveOn_id_ici, rfl, fun m ↦ Nat.cast_nonneg m, hlam2, ?_, hpStar_ne, hmf, hup⟩
    rw [hlam2]; simp only [id_def]; norm_num
  · dsimp only
    set H₃ := singleEdgeHypergraph 3
    have hlam3 : (coMembershipMatrix_isHermitian H₃).maxEigenvalue = 3 :=
      maxEigenvalue_coMembershipMatrix_singleEdgeHypergraph (N := 3) (by omega)
    have hspec : (1 / 10 : ℝ) * ((1 : ℝ) / (2 : ℕ)) *
        (coMembershipMatrix_isHermitian H₃).maxEigenvalue < 1 := by
      rw [hlam3]; norm_num
    let φ : ℝ → ℝ := fun r ↦ (1 / 10 : ℝ) * (3 * r ^ 2 * (1 - r) + r ^ 3) * (1 - r) - r
    have hmf_eq : ∀ (r : ℝ) (i : Fin 3),
        mfField H₃ (1 / 10) 1 (collectiveRate 2 1) (WithLp.toLp 2 (fun _ : Fin 3 ↦ r)) i =
          φ r := fun r i ↦ by
      rw [mfField_apply, activeEdges_singleEdgeHypergraph (by omega), Finset.sum_singleton,
        incidenceEntry_of_mem (Finset.mem_univ i), one_mul]
      have hcard : ((Finset.univ : Finset (Fin 3)).card) = 3 := Fintype.card_fin 3
      have hrange : (Finset.range (3 + 1)) = {0, 1, 2, 3} := by decide
      have hsum :
          ∑ l ∈ Finset.range ((Finset.univ : Finset (Fin 3)).card + 1),
            collectiveRate 2 1 l * psi Finset.univ l (fun _ : Fin 3 ↦ r) =
          3 * r ^ 2 * (1 - r) + r ^ 3 := by
        rw [hcard, hrange,
          Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3} : Finset ℕ)),
          Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
          Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
        have hc0 : collectiveRate 2 1 0 = 0 := by simp [collectiveRate_def]
        have hc1 : collectiveRate 2 1 1 = 0 := by simp [collectiveRate_def]
        have hc2 : collectiveRate 2 1 2 = 1 := by simp [collectiveRate_def]
        have hc3 : collectiveRate 2 1 3 = 1 := by simp [collectiveRate_def]
        rw [hc0, hc1, hc2, hc3, zero_mul, zero_mul, one_mul, one_mul, zero_add, zero_add,
          psi_univ_const 2 r, psi_univ_const 3 r]
        norm_num
      have hof : (WithLp.toLp 2 (fun _ : Fin 3 ↦ r)).ofLp i = r := rfl
      rw [hsum, hof]
      dsimp [φ]
      ring
    have hφ_cont : ContinuousOn φ (Set.Icc (2 : ℝ) 4) := by
      dsimp [φ]; fun_prop
    have hφ2 : φ 2 = -8 / 5 := by dsimp [φ]; norm_num
    have hφ4 : φ 4 = 20 := by dsimp [φ]; norm_num
    have h0_mem : (0 : ℝ) ∈ Set.Icc (φ 2) (φ 4) := by rw [hφ2, hφ4]; constructor <;> norm_num
    obtain ⟨r, hr_mem, hφr⟩ := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 4) hφ_cont h0_mem
    refine ⟨hlam3, hspec, r, hr_mem, ?_⟩
    have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) hr_mem.1
    refine ⟨fun h ↦ ?_, fun _ ↦ hr_pos, ?_⟩
    · have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) ↦ q 0) h
      simp only [PiLp.zero_apply] at h0
      exact hr_pos.ne' h0
    · ext i
      rw [hmf_eq r i, hφr, PiLp.zero_apply]

/-- **Erratum 5 (Binomial coefficient typo in Lemma 5.1 / `\label{lemma: bernouilli sum}`)**: for
`h = Finset.univ : Finset (Fin 3)`, `l = 1`, and `p = ![1/5, 3/10, 1/2]`, `psi h 1 p = 47/100`
(matching the corrected `lemma_bernoulli_sum` with `Nat.choose k l`), whereas the paper's literal
formula with `Nat.choose (l + k) l` evaluates to `19/100 ≠ 47/100`. -/
theorem erratum5_bernoulli_sum_typo :
    let h : Finset (Fin 3) := Finset.univ
    let l : ℕ := 1
    let p : Fin 3 → ℝ := ![1 / 5, 3 / 10, 1 / 2]
    let paperFormula : ℝ :=
      (∑ J ∈ h.powersetCard l, ∏ j ∈ J, p j) +
        ∑ k ∈ Finset.Icc (l + 1) h.card,
          (-1 : ℝ) ^ (k - l) * ((Nat.choose (l + k) l : ℕ) : ℝ) *
            ∑ J ∈ h.powersetCard k, ∏ j ∈ J, p j
    let correctedFormula : ℝ :=
      ∑ k ∈ Finset.Icc l h.card,
        (-1 : ℝ) ^ (k - l) * ((Nat.choose k l : ℕ) : ℝ) *
          ∑ J ∈ h.powersetCard k, ∏ j ∈ J, p j
    psi h l p = 47 / 100 ∧
    paperFormula = 19 / 100 ∧
    correctedFormula = psi h l p ∧
    psi h l p ≠ paperFormula := by
  dsimp only
  set h : Finset (Fin 3) := Finset.univ
  set p : Fin 3 → ℝ := ![1 / 5, 3 / 10, 1 / 2]
  have hp1 : h.powersetCard 1 = {{0}, {1}, {2}} := by decide
  have hp2 : h.powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} := by decide
  have hp3 : h.powersetCard 3 = {{0, 1, 2}} := by decide
  have hs0 : h \ ({0} : Finset (Fin 3)) = {1, 2} := by decide
  have hs1 : h \ ({1} : Finset (Fin 3)) = {0, 2} := by decide
  have hs2 : h \ ({2} : Finset (Fin 3)) = {0, 1} := by decide
  have hpsi : psi h 1 p = 47 / 100 := by
    rw [psi_def, hp1,
      Finset.sum_insert
        (by decide : ({0} : Finset (Fin 3)) ∉ ({{1}, {2}} : Finset (Finset (Fin 3)))),
      Finset.sum_pair (by decide : ({1} : Finset (Fin 3)) ≠ {2}),
      hs0, hs1, hs2,
      Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton,
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
    norm_num [p]
  have he1 : ∑ J ∈ h.powersetCard 1, ∏ j ∈ J, p j = 1 := by
    rw [hp1,
      Finset.sum_insert
        (by decide : ({0} : Finset (Fin 3)) ∉ ({{1}, {2}} : Finset (Finset (Fin 3)))),
      Finset.sum_pair (by decide : ({1} : Finset (Fin 3)) ≠ {2}),
      Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton]
    norm_num [p]
  have he2 : ∑ J ∈ h.powersetCard 2, ∏ j ∈ J, p j = 31 / 100 := by
    rw [hp2,
      Finset.sum_insert
        (by decide : ({0, 1} : Finset (Fin 3)) ∉ ({{0, 2}, {1, 2}} : Finset (Finset (Fin 3)))),
      Finset.sum_pair (by decide : ({0, 2} : Finset (Fin 3)) ≠ {1, 2}),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
    norm_num [p]
  have he3 : ∑ J ∈ h.powersetCard 3, ∏ j ∈ J, p j = 3 / 100 := by
    rw [hp3, Finset.sum_singleton,
      Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
      Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
    norm_num [p]
  have hIcc23 : Finset.Icc (1 + 1) h.card = {2, 3} := by decide
  have hpaper :
      (∑ J ∈ h.powersetCard 1, ∏ j ∈ J, p j) +
        ∑ k ∈ Finset.Icc (1 + 1) h.card,
          (-1 : ℝ) ^ (k - 1) * ((Nat.choose (1 + k) 1 : ℕ) : ℝ) *
            ∑ J ∈ h.powersetCard k, ∏ j ∈ J, p j = 19 / 100 := by
    rw [hIcc23, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), he1, he2, he3]
    norm_num
  have hcorr :
      ∑ k ∈ Finset.Icc 1 h.card,
        (-1 : ℝ) ^ (k - 1) * ((Nat.choose k 1 : ℕ) : ℝ) *
          ∑ J ∈ h.powersetCard k, ∏ j ∈ J, p j = psi h 1 p :=
    (lemma_bernoulli_sum h 1 p).symm
  exact ⟨hpsi, hpaper, hcorr, by rw [hpsi, hpaper]; norm_num⟩

/-- **Erratum 6 (Failures of Lemma 5.2 (`\label{lemma: rewrite sum of partials in terms of x_k}`),
Lemma 5.3 (`\label{lemma: x_k negative}`), alternating forward differences `forwardDiffCoeff ≤ 0`,
and off-diagonal nonnegativity `B_{ij} ≥ 0`)**:
(a) For concave `f₁(x) = 2*x - x^2` on `[0, ∞)` with `f₁(0) = 0`, `paperXk f₁ 3 = 1 > 0`.
(b) On `Fin 3` with `f(k) = k` and `p = ![1/2, 1/2, 1/2]`, the paper's Lemma 5.2 RHS (truncating
    at `K - 1 = 2` and using `paperXk`) evaluates to `0 ≠ 1`, while `lemma_rewrite_sum_partials`
    evaluates to `1 = ∑ l ∈ Icc 1 3, l * ∂Ψ/∂p₂`.
(c) Even for monotone concave `f₂(x) = min x 1` with `f₂(0) = 0`, the true alternating forward
    difference satisfies `forwardDiffCoeff (fun k ↦ f₂ k) 3 = 1 > 0`.
(d) For concave `f₃(x) = 4*x - x^2` on `[0, ∞)` with `f₃(0) = 0` and `0 ≤ f₃(m)` for `m ≤ 4` at
    interior cube point `p = ![4/5, 4/5, 4/5]`, the weighted partial-derivative sum is `-1/5 < 0`
    and the off-diagonal Jacobian entry `mfJacobian ... 0 2 = -1/25 < 0`. -/
theorem erratum6_lemma_53_and_xk_positive :
    (let f₁ : ℝ → ℝ := fun x ↦ 2 * x - x ^ 2
    ConcaveOn ℝ (Set.Ici 0) f₁ ∧ f₁ 0 = 0 ∧
      paperXk (fun k : ℕ ↦ f₁ k) 3 = 1 ∧ 0 < paperXk (fun k : ℕ ↦ f₁ k) 3) ∧
    (let h : Finset (Fin 3) := Finset.univ
    let f : ℕ → ℝ := fun k ↦ (k : ℝ)
    let p : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
    let paperRhs : ℝ := f 1 + ∑ k ∈ Finset.Icc 2 (3 - 1),
      paperXk f k * ∑ J ∈ (h.erase 2).powersetCard (k - 1), ∏ j ∈ J, p j
    let correctedRhs : ℝ := incidenceEntry 2 h * (f 1 + ∑ k ∈ Finset.Icc 2 h.card,
      forwardDiffCoeff f k * ∑ J ∈ (h.erase 2).powersetCard (k - 1), ∏ j ∈ J, p j)
    (∑ l ∈ Finset.Icc (1 : ℕ) 3, (↑l : ℝ) * psiPartialDeriv h l 2 p) = 1 ∧
    paperRhs = 0 ∧
    correctedRhs = ∑ l ∈ Finset.Icc (1 : ℕ) 3, (↑l : ℝ) * psiPartialDeriv h l 2 p ∧
    paperRhs ≠ ∑ l ∈ Finset.Icc (1 : ℕ) 3, (↑l : ℝ) * psiPartialDeriv h l 2 p) ∧
    (let f₂ : ℝ → ℝ := fun x ↦ min x 1
    ConcaveOn ℝ (Set.Ici 0) f₂ ∧ f₂ 0 = 0 ∧ Monotone f₂ ∧
      forwardDiffCoeff (fun k : ℕ ↦ f₂ k) 3 = 1 ∧
      0 < forwardDiffCoeff (fun k : ℕ ↦ f₂ k) 3) ∧
    (let H₃ := singleEdgeHypergraph 3
    let f₃ : ℝ → ℝ := fun x ↦ 4 * x - x ^ 2
    let p : Fin 3 → ℝ := ![4 / 5, 4 / 5, 4 / 5]
    let pVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 p
    ConcaveOn ℝ (Set.Ici 0) f₃ ∧ f₃ 0 = 0 ∧ (∀ m : ℕ, m ≤ 4 → 0 ≤ f₃ m) ∧
      pVec ∈ ODE.boxCube (Fin 3) 0 1 ∧
      (∑ l ∈ Finset.Icc (1 : ℕ) 3, f₃ ↑l * psiPartialDeriv Finset.univ l 2 p) = -1 / 5 ∧
      (∑ l ∈ Finset.Icc (1 : ℕ) 3, f₃ ↑l * psiPartialDeriv Finset.univ l 2 p) < 0 ∧
      mfJacobian H₃ 1 1 (fun m ↦ f₃ m) pVec 0 2 = -1 / 25 ∧
      mfJacobian H₃ 1 1 (fun m ↦ f₃ m) pVec 0 2 < 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    have hxk : paperXk (fun k : ℕ ↦ 2 * (k : ℝ) - (k : ℝ) ^ 2) 3 = 1 := by
      rw [paperXk_def, show Finset.Icc 1 (3 - 1) = {1, 2} by decide,
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
      norm_num
    exact ⟨concaveOn_quad 2, by norm_num, hxk, by linarith⟩
  · dsimp only
    set h : Finset (Fin 3) := Finset.univ
    set p : Fin 3 → ℝ := ![1 / 2, 1 / 2, 1 / 2]
    have hlhs : ∑ l ∈ Finset.Icc (1 : ℕ) 3, (↑l : ℝ) * psiPartialDeriv h l 2 p = 1 := by
      have hcard : h.card = 3 := Fintype.card_fin 3
      have hnat := sum_nat_mul_psiPartialDeriv_eq h 2 p
      rw [hcard, incidenceEntry_of_mem (Finset.mem_univ 2)] at hnat
      exact hnat
    have hxk2 : paperXk (fun k : ℕ ↦ (k : ℝ)) 2 = -1 := by
      rw [paperXk_def, show Finset.Icc 1 (2 - 1) = {1} by decide, Finset.sum_singleton]
      norm_num
    have hpow : (h.erase 2).powersetCard 1 = {{0}, {1}} := by decide
    have hpaper :
        ((1 : ℕ) : ℝ) + ∑ k ∈ Finset.Icc 2 (3 - 1),
          paperXk (fun k : ℕ ↦ (k : ℝ)) k *
            ∑ J ∈ (h.erase 2).powersetCard (k - 1), ∏ j ∈ J, p j = 0 := by
      rw [show Finset.Icc 2 (3 - 1) = {2} by decide, Finset.sum_singleton, hxk2, hpow,
        Finset.sum_pair (by decide : ({0} : Finset (Fin 3)) ≠ {1}),
        Finset.prod_singleton, Finset.prod_singleton]
      norm_num [p]
    have hcorr :
        incidenceEntry 2 h * (((1 : ℕ) : ℝ) + ∑ k ∈ Finset.Icc 2 h.card,
          forwardDiffCoeff (fun k : ℕ ↦ (k : ℝ)) k *
            ∑ J ∈ (h.erase 2).powersetCard (k - 1), ∏ j ∈ J, p j) =
          ∑ l ∈ Finset.Icc (1 : ℕ) 3, (↑l : ℝ) * psiPartialDeriv h l 2 p := by
      have hrew := (lemma_rewrite_sum_partials h 2 (fun k : ℕ ↦ (k : ℝ)) p).symm
      simpa only [show h.card = 3 from Fintype.card_fin 3] using hrew
    exact ⟨hlhs, hpaper, hcorr, by rw [hlhs, hpaper]; norm_num⟩
  · dsimp only
    have hfd : forwardDiffCoeff (fun k : ℕ ↦ min (k : ℝ) 1) 3 = 1 := by
      rw [forwardDiffCoeff_three]
      norm_num
    exact ⟨concaveOn_min_one, by norm_num, fun _ _ h ↦ min_le_min h le_rfl, hfd, by linarith⟩
  · dsimp only
    set H₃ := singleEdgeHypergraph 3
    set f₃ : ℝ → ℝ := fun x ↦ 4 * x - x ^ 2
    set p : Fin 3 → ℝ := ![4 / 5, 4 / 5, 4 / 5]
    set pVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 p
    have hnn : ∀ m : ℕ, m ≤ 4 → 0 ≤ f₃ m := fun m hm ↦ by
      dsimp [f₃]
      interval_cases m <;> norm_num
    have hbox : pVec ∈ ODE.boxCube (Fin 3) 0 1 := fun i ↦ by
      fin_cases i <;> simp [pVec, p] <;> norm_num
    have herase : ((Finset.univ : Finset (Fin 3)).erase 2) = {0, 1} := by decide
    have hpsi0 : psi ((Finset.univ : Finset (Fin 3)).erase 2) 0 p = 1 / 25 := by
      rw [psi_zero, herase, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
      norm_num [p]
    have hpsi1 : psi ((Finset.univ : Finset (Fin 3)).erase 2) 1 p = 8 / 25 := by
      rw [psi_def, herase, show ({0, 1} : Finset (Fin 3)).powersetCard 1 = {{0}, {1}} by decide,
        Finset.sum_pair (by decide : ({0} : Finset (Fin 3)) ≠ {1})]
      have hs0 : ({0, 1} : Finset (Fin 3)) \ {0} = {1} := by decide
      have hs1 : ({0, 1} : Finset (Fin 3)) \ {1} = {0} := by decide
      rw [hs0, hs1, Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton,
        Finset.prod_singleton]
      norm_num [p]
    have hpsi2 : psi ((Finset.univ : Finset (Fin 3)).erase 2) 2 p = 16 / 25 := by
      rw [psi_def, herase, show ({0, 1} : Finset (Fin 3)).powersetCard 2 = {{0, 1}} by decide,
        Finset.sum_singleton]
      have hs01 : ({0, 1} : Finset (Fin 3)) \ {0, 1} = ∅ := by decide
      rw [hs01, Finset.prod_empty, mul_one, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
      norm_num [p]
    have hsum_part :
        ∑ l ∈ Finset.Icc (1 : ℕ) 3, f₃ ↑l * psiPartialDeriv Finset.univ l 2 p = -1 / 5 := by
      have hcard : (Finset.univ : Finset (Fin 3)).card = 3 := Fintype.card_fin 3
      have habel := sum_f_mul_psiPartialDeriv_eq_abel Finset.univ 2
        (fun n : ℕ ↦ f₃ n) (by norm_num [f₃]) p
      rw [hcard, incidenceEntry_of_mem (Finset.mem_univ 2), one_mul,
        show Finset.range 3 = {0, 1, 2} by decide,
        Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
        hpsi0, hpsi1, hpsi2] at habel
      rw [habel]
      norm_num [f₃]
    have hjac : mfJacobian H₃ 1 1 (fun m ↦ f₃ m) pVec 0 2 = -1 / 25 := by
      rw [mfJacobian_apply_of_ne H₃ 1 1 (fun m ↦ f₃ m) pVec (by decide : (0 : Fin 3) ≠ 2),
        one_mul, activeEdges_singleEdgeHypergraph (by omega), Finset.sum_singleton,
        incidenceEntry_of_mem (Finset.mem_univ 0), one_mul]
      have hr : Finset.range ((Finset.univ : Finset (Fin 3)).card + 1) = {0, 1, 2, 3} := by
        decide
      have hsub :
          ∑ l ∈ Finset.range ((Finset.univ : Finset (Fin 3)).card + 1),
            f₃ ↑l * psiPartialDeriv Finset.univ l 2 pVec.ofLp = -1 / 5 := by
        rw [hr, Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3} : Finset ℕ))]
        have hf0 : f₃ ↑(0 : ℕ) = 0 := by norm_num [f₃]
        rw [hf0, zero_mul, zero_add]
        have hIcc : ({1, 2, 3} : Finset ℕ) = Finset.Icc 1 3 := by decide
        have hof : pVec.ofLp = p := rfl
        rw [hIcc, hof]
        exact hsum_part
      rw [hsub]
      have hp0 : pVec.ofLp 0 = 4 / 5 := rfl
      rw [hp0]
      norm_num
    exact ⟨concaveOn_quad 4, by norm_num, hnn, hbox, hsum_part, by linarith, hjac, by linarith⟩

/-- **Erratum 7 (Collective-contagion partial-derivative bound and Hartman contraction criterion
fail on `[0, 1]ⁿ`)**:
(a) On `Fin 2` with `f = collectiveRate 2 1` (`c₁ = 2`, `c₂ = 1`) at `p = ![1, 0]`,
    `∑ l ∈ Icc 1 2, f l * psiPartialDeriv univ l 1 p = 1 > 1/2 = c₂ / c₁`, refuting
    `main.tex:967`.
(b) On `H₃ = singleEdgeHypergraph 3` with `f = collectiveRate 2 1`, `β = 3/5`, `δ = 1`, we have
    `λ(W) = 3` so the Theorem 5.3 spectral condition `β * (c₂ / c₁) * λ(W) = 9/10 < 1 = δ` holds,
    yet at `p = WithLp.toLp 2 ![1, 0, 0] ∈ [0, 1]³` the symmetrized Jacobian
    `S = (1/2) • (J + Jᵀ)` has Rayleigh quotient `v ⬝ᵥ (S *ᵥ v) / (v ⬝ᵥ v) = (2/5) / 2 = 1/5`
    at `v = ![0, 1, 1]`, whence `1/5 ≤ hS.maxEigenvalue` (`0 < hS.maxEigenvalue`) and
    `1/5 ≤ Matrix.lpLogNorm 2 J` (`0 < Matrix.lpLogNorm 2 J`), refuting Hartman's contraction
    criterion `λ(S) < 0` claimed on `main.tex:982`. -/
theorem erratum7_collective_partial_bound_false :
    (let p₂ : Fin 2 → ℝ := ![1, 0]
    (∀ j, 0 ≤ p₂ j ∧ p₂ j ≤ 1) ∧
    (∑ l ∈ Finset.Icc 1 2,
      collectiveRate 2 1 l * psiPartialDeriv (Finset.univ : Finset (Fin 2)) l 1 p₂) = 1 ∧
    (1 : ℝ) / (2 : ℕ) <
      ∑ l ∈ Finset.Icc 1 2,
        collectiveRate 2 1 l * psiPartialDeriv (Finset.univ : Finset (Fin 2)) l 1 p₂) ∧
    (let H₃ := singleEdgeHypergraph 3
    let f := collectiveRate 2 1
    let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let J : Matrix (Fin 3) (Fin 3) ℝ := mfJacobian H₃ (3 / 5) 1 f p
    let S : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • (J + Jᵀ)
    let v : Fin 3 → ℝ := ![0, 1, 1]
    (coMembershipMatrix_isHermitian H₃).maxEigenvalue = 3 ∧
    (3 / 5 : ℝ) * ((1 : ℝ) / (2 : ℕ)) * (coMembershipMatrix_isHermitian H₃).maxEigenvalue < 1 ∧
    p ∈ ODE.boxCube (Fin 3) 0 1 ∧
    ∃ hS : S.IsHermitian,
      v ⬝ᵥ (S *ᵥ v) = 2 / 5 ∧
      v ⬝ᵥ v = 2 ∧
      (1 / 5 : ℝ) ≤ hS.maxEigenvalue ∧
      0 < hS.maxEigenvalue ∧
      (1 / 5 : ℝ) ≤ Matrix.lpLogNorm 2 J ∧
      0 < Matrix.lpLogNorm 2 J) := by
  constructor
  · dsimp only
    set p₂ : Fin 2 → ℝ := ![1, 0]
    have hp₂ : ∀ j : Fin 2, 0 ≤ p₂ j ∧ p₂ j ≤ 1 := fun j ↦ by
      fin_cases j <;> norm_num [p₂]
    have hsum :
        ∑ l ∈ Finset.Icc 1 2,
          collectiveRate 2 1 l * psiPartialDeriv (Finset.univ : Finset (Fin 2)) l 1 p₂ = 1 := by
      have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := Fintype.card_fin 2
      have her : ((Finset.univ : Finset (Fin 2)).erase 1) = {0} := by decide
      have habel := sum_f_mul_psiPartialDeriv_eq_abel (Finset.univ : Finset (Fin 2)) 1
        (collectiveRate 2 1) (collectiveRate_zero (by omega) 1) p₂
      rw [hcard, incidenceEntry_of_mem (Finset.mem_univ 1), one_mul,
        show Finset.range 2 = {0, 1} by decide, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)] at habel
      have hc0 : collectiveRate 2 1 0 = 0 := by simp [collectiveRate_def]
      have hc1 : collectiveRate 2 1 1 = 0 := by simp [collectiveRate_def]
      have hc2 : collectiveRate 2 1 2 = 1 := by simp [collectiveRate_def]
      have hpsi1 : psi ((Finset.univ : Finset (Fin 2)).erase 1) 1 p₂ = 1 := by
        rw [her, psi_def, show ({0} : Finset (Fin 2)).powersetCard 1 = {{0}} by decide,
          Finset.sum_singleton]
        have hs : ({0} : Finset (Fin 2)) \ {0} = ∅ := by decide
        rw [hs, Finset.prod_empty, mul_one, Finset.prod_singleton]
        norm_num [p₂]
      rw [habel, hc0, hc1, hc2, hpsi1]
      ring
    exact ⟨hp₂, hsum, by rw [hsum]; norm_num⟩
  · dsimp only
    set H₃ := singleEdgeHypergraph 3
    set f := collectiveRate 2 1
    set p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    set J : Matrix (Fin 3) (Fin 3) ℝ := mfJacobian H₃ (3 / 5) 1 f p
    set S : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • (J + Jᵀ)
    set v : Fin 3 → ℝ := ![0, 1, 1]
    have hlam3 : (coMembershipMatrix_isHermitian H₃).maxEigenvalue = 3 :=
      maxEigenvalue_coMembershipMatrix_singleEdgeHypergraph (N := 3) (by omega)
    have hspec : (3 / 5 : ℝ) * ((1 : ℝ) / (2 : ℕ)) *
        (coMembershipMatrix_isHermitian H₃).maxEigenvalue < 1 := by
      rw [hlam3]; norm_num
    have hbox : p ∈ ODE.boxCube (Fin 3) 0 1 := fun i ↦ by
      fin_cases i <;> simp [p]
    have hS : S.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
        Matrix.transpose_add, Matrix.transpose_transpose, add_comm Jᵀ J]
    have hpsi_sum :
        ∑ l ∈ Finset.range ((Finset.univ : Finset (Fin 3)).card + 1),
          f l * psi Finset.univ l p.ofLp = 0 := by
      rw [show Finset.range ((Finset.univ : Finset (Fin 3)).card + 1) = {0, 1, 2, 3} by decide,
        Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3} : Finset ℕ)),
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
        Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
      have hc0 : f 0 = 0 := by simp [f, collectiveRate_def]
      have hc1 : f 1 = 0 := by simp [f, collectiveRate_def]
      have hc2 : f 2 = 1 := by simp [f, collectiveRate_def]
      have hc3 : f 3 = 1 := by simp [f, collectiveRate_def]
      have hp2 : psi (Finset.univ : Finset (Fin 3)) 2 p.ofLp = 0 := by
        rw [psi_def, show (Finset.univ : Finset (Fin 3)).powersetCard 2 =
            {{0, 1}, {0, 2}, {1, 2}} by decide,
          Finset.sum_insert (by decide : ({0, 1} : Finset (Fin 3)) ∉
            ({{0, 2}, {1, 2}} : Finset (Finset (Fin 3)))),
          Finset.sum_pair (by decide : ({0, 2} : Finset (Fin 3)) ≠ {1, 2}),
          Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1),
          Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
          Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
        simp [p]
      have hp3 : psi (Finset.univ : Finset (Fin 3)) 3 p.ofLp = 0 := by
        rw [psi_def, show (Finset.univ : Finset (Fin 3)).powersetCard 3 = {{0, 1, 2}} by decide,
          Finset.sum_singleton,
          Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
          Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
        simp [p]
      rw [hc0, hc1, hc2, hc3, hp2, hp3]
      norm_num
    have hpart_j : ∀ j : Fin 3,
        ∑ l ∈ Finset.range ((Finset.univ : Finset (Fin 3)).card + 1),
          f l * psiPartialDeriv Finset.univ l j p.ofLp =
        if j = 0 then 0 else 1 := fun j ↦ by
      have hcard : (Finset.univ : Finset (Fin 3)).card = 3 := Fintype.card_fin 3
      have hr : Finset.range ((Finset.univ : Finset (Fin 3)).card + 1) = {0, 1, 2, 3} := by
        decide
      have habel := sum_f_mul_psiPartialDeriv_eq_abel Finset.univ j f
        (collectiveRate_zero (by omega) 1) p.ofLp
      rw [hcard, incidenceEntry_of_mem (Finset.mem_univ j), one_mul,
        show Finset.range 3 = {0, 1, 2} by decide,
        Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
        Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at habel
      rw [hr, Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3} : Finset ℕ)),
        show f 0 = 0 by simp [f, collectiveRate_def], zero_mul, zero_add,
        show ({1, 2, 3} : Finset ℕ) = Finset.Icc 1 3 by decide, habel]
      have hc0 : f 0 = 0 := by simp [f, collectiveRate_def]
      have hc1 : f 1 = 0 := by simp [f, collectiveRate_def]
      have hc2 : f 2 = 1 := by simp [f, collectiveRate_def]
      have hc3 : f 3 = 1 := by simp [f, collectiveRate_def]
      rw [hc0, hc1, hc2, hc3, sub_zero, sub_self, sub_zero, zero_mul, zero_mul, zero_add, add_zero,
        one_mul]
      fin_cases j
      · dsimp
        have her0 : ((Finset.univ : Finset (Fin 3)).erase 0) = {1, 2} := by decide
        rw [her0, psi_def, show ({1, 2} : Finset (Fin 3)).powersetCard 1 = {{1}, {2}} by decide,
          Finset.sum_pair (by decide : ({1} : Finset (Fin 3)) ≠ {2}),
          Finset.prod_singleton, Finset.prod_singleton]
        simp [p]
      · dsimp
        have her1 : ((Finset.univ : Finset (Fin 3)).erase 1) = {0, 2} := by decide
        have hs0 : ({0, 2} : Finset (Fin 3)) \ {0} = {2} := by decide
        have hs2 : ({0, 2} : Finset (Fin 3)) \ {2} = {0} := by decide
        rw [her1, psi_def, show ({0, 2} : Finset (Fin 3)).powersetCard 1 = {{0}, {2}} by decide,
          Finset.sum_pair (by decide : ({0} : Finset (Fin 3)) ≠ {2}), hs0, hs2,
          Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton,
          Finset.prod_singleton]
        simp [p]
      · dsimp
        have her2 : ((Finset.univ : Finset (Fin 3)).erase 2) = {0, 1} := by decide
        have hs0 : ({0, 1} : Finset (Fin 3)) \ {0} = {1} := by decide
        have hs1 : ({0, 1} : Finset (Fin 3)) \ {1} = {0} := by decide
        rw [her2, psi_def, show ({0, 1} : Finset (Fin 3)).powersetCard 1 = {{0}, {1}} by decide,
          Finset.sum_pair (by decide : ({0} : Finset (Fin 3)) ≠ {1}), hs0, hs1,
          Finset.prod_singleton, Finset.prod_singleton, Finset.prod_singleton,
          Finset.prod_singleton]
        simp [p]
    have hJ_ent : ∀ i j : Fin 3,
        J i j = (3 / 5 : ℝ) * (if j = 0 then 0 else 1) * (1 - p.ofLp i) -
          (if i = j then (1 : ℝ) else 0) := fun i j ↦ by
      dsimp only [J]
      rw [mfJacobian_apply, activeEdges_singleEdgeHypergraph (by omega)]
      simp_rw [Finset.sum_singleton, incidenceEntry_of_mem (Finset.mem_univ i), one_mul]
      rw [hpsi_sum, hpart_j j, mul_zero, zero_add]
    have hJ_symm : Jᵀ = J := by
      ext i j
      rw [Matrix.transpose_apply, hJ_ent j i, hJ_ent i j]
      fin_cases i <;> fin_cases j <;> simp [p]
    have hS_eq : S = J := by
      dsimp [S]
      rw [hJ_symm, ← two_smul ℝ J, smul_smul]
      norm_num
    have hv_dot : v ⬝ᵥ v = 2 := by
      rw [dotProduct, Fin.sum_univ_three]
      norm_num [v]
    have hSv : v ⬝ᵥ (S *ᵥ v) = 2 / 5 := by
      rw [hS_eq]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hJ_ent]
      norm_num [v, p]
    have hmaxS : (1 / 5 : ℝ) ≤ hS.maxEigenvalue := by
      have hray := hS.dotProduct_le_maxEigenvalue_mul v
      rw [hSv, hv_dot] at hray
      linarith
    have hlogJ : (1 / 5 : ℝ) ≤ Matrix.lpLogNorm 2 J := by
      rw [Matrix.lpLogNorm_two_eq_half_maxEigenvalue J]
      have hray := (Matrix.isHermitian_add_transpose J).dotProduct_le_maxEigenvalue_mul v
      have hJ2 : v ⬝ᵥ ((J + Jᵀ) *ᵥ v) = 4 / 5 := by
        rw [hJ_symm, ← two_smul ℝ J, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← hS_eq, hSv]
        norm_num
      rw [hJ2, hv_dot] at hray
      linarith
    exact ⟨hlam3, hspec, hbox, hS, hSv, hv_dot, hmaxS, by linarith, hlogJ, by linarith⟩

end Errata

end Papers.arxiv_2108_05451

end
