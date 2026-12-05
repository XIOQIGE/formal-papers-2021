module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyam Swarup Mondal, "Boundedness and
   Nuclearity of pseudo-differential operators on Homogeneous Trees", arXiv:2111.11685,
   https://arxiv.org/abs/2111.11685. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11685.AdjointsProducts

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Dual

/-!
# Counterexample for the $1 \le p < 2$ Case of Erratum 8 in `arXiv:2111.11685v1`

Constructs an explicit, genuine-carrier counterexample on `regularTreeGraph 3` ($q = 2$) for
$p = 1$ establishing the failure of the product symbol formula in Theorem 5.9 (`main.tex:836-841`)
and Corollary 5.10 (`main.tex:886-890`) when $1 \le p < 2$ (`README.md#formalization-notes`,
Erratum 8).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal NNReal Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2111_11685

private theorem integrable_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (g : ι → α → ℂ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun p ↦ ∑ i ∈ s, g i p) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hc : (fun p ↦ ∑ i ∈ insert a t, g i p) = fun p ↦ g a p + ∑ i ∈ t, g i p :=
      funext fun p ↦ Finset.sum_insert ha
    rw [hc]
    exact (hg a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_local {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (g : ι → α → ℂ) (hg : ∀ i ∈ s, Integrable (g i) μ) :
    ∫ p, ∑ i ∈ s, g i p ∂μ = ∑ i ∈ s, ∫ p, g i p ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hg a (Finset.mem_insert_self a t))
      (integrable_finset_sum_local t g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private theorem integrable_const_mul_inv_helgasonKernel {V : Type*} (T : SimpleGraph V)
    {q : ℕ} (hq : 1 ≤ q) (hTree : T.IsTree) (o x : V)
    [IsFiniteMeasure (treePhaseMeasure T q o)] (c : ℂ) :
    Integrable (fun p : T.TreeBoundary × ℝ ↦ c * (T.helgasonKernel q o x p)⁻¹)
      (treePhaseMeasure T q o) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  refine (integrable_const (‖c‖ * (q : ℝ) ^ ((T.dist o x : ℝ) / 2))).mono'
    ((measurable_const.mul (T.measurable_helgasonKernel hTree q o x).inv).aestronglyMeasurable)
    (Eventually.of_forall fun p ↦ ?_)
  rw [norm_mul, norm_inv]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [T.helgasonKernel_def, Complex.cpow_def_of_ne_zero (by exact_mod_cast hq0.ne'),
    Complex.norm_exp]
  have hre : (Complex.log (q : ℂ) *
      ((1 / 2 - Complex.I * (p.2 : ℂ)) * (T.treeBusemann o p.1 x : ℂ))).re =
      Real.log q * ((T.treeBusemann o p.1 x : ℝ) / 2) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hq0.le, Complex.re_ofReal_mul]
    congr 1; simp [Complex.mul_re]; ring
  rw [hre, ← Real.rpow_def_of_pos hq0, ← Real.rpow_neg hq0.le]
  refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
  have hb : -(T.dist o x : ℝ) ≤ (T.treeBusemann o p.1 x : ℝ) := by
    exact_mod_cast (abs_le.mp (T.abs_treeBusemann_le o p.1 x)).1
  linarith

private theorem two_pow_half_mul_sphericalFun_pair_lower_bound (s : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (1 / 315 : ℝ) ≤
      ((2 : ℝ) ^ ((n : ℝ) / 2) * sphericalFun 2 s n) ^ 2 +
        ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * sphericalFun 2 s (n + 1)) ^ 2 := by
  set θ : ℝ := s * Real.log 2
  by_cases hsin : Real.sin θ = 0
  · have hcos2 : Real.cos θ ^ 2 = 1 := by
      have h := Real.sin_sq_add_cos_sq θ
      rw [hsin, sq, zero_mul, zero_add] at h
      exact h
    have hcos_sq : (Real.cos θ ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm n 2, pow_mul, hcos2, one_pow]
    have hs1 : ((2 : ℝ) ^ ((n : ℝ) / 2) * sphericalFun 2 s n) ^ 2 =
        (1 + 1 / 3 * (n : ℝ)) ^ 2 := by
      rw [sphericalFun_def]
      simp only [Nat.cast_ofNat]
      rw [show s * Real.log 2 = θ from rfl]
      simp only [hsin, ↓reduceIte]
      have hpow : (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add zero_lt_two]; ring_nf; exact Real.rpow_zero 2
      have hcalc : (2 : ℝ) ^ ((n : ℝ) / 2) *
          ((Real.cos θ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 2) *
            (1 + ((2 : ℝ) - 1) / ((2 : ℝ) + 1) * n)) =
          (Real.cos θ) ^ n * (1 + 1 / 3 * (n : ℝ)) := by
        calc (2 : ℝ) ^ ((n : ℝ) / 2) *
              ((Real.cos θ) ^ n * (2 : ℝ) ^ (-(n : ℝ) / 2) *
                (1 + ((2 : ℝ) - 1) / ((2 : ℝ) + 1) * n))
            = (Real.cos θ) ^ n * ((2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2)) *
                (1 + ((2 : ℝ) - 1) / ((2 : ℝ) + 1) * n) := by ring
          _ = (Real.cos θ) ^ n * (1 + 1 / 3 * (n : ℝ)) := by
              rw [hpow, mul_one]; norm_num
      rw [hcalc, mul_pow, hcos_sq, one_mul]
    rw [hs1]
    have hn0 : (0 : ℝ) ≤ 1 / 3 * (n : ℝ) := by positivity
    nlinarith [sq_nonneg ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * sphericalFun 2 s (n + 1))]
  · have hval (m : ℕ) :
        3 * Real.sin θ * ((2 : ℝ) ^ ((m : ℝ) / 2) * sphericalFun 2 s m) =
          Real.cos θ * Real.sin ((m : ℝ) * θ) + 3 * Real.sin θ * Real.cos ((m : ℝ) * θ) := by
      rw [sphericalFun_def]
      simp only [Nat.cast_ofNat]
      rw [show s * Real.log 2 = θ from rfl]
      simp only [hsin, ↓reduceIte]
      have hpow : (2 : ℝ) ^ ((m : ℝ) / 2) * (2 : ℝ) ^ (-(m : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add zero_lt_two]; ring_nf; exact Real.rpow_zero 2
      have ha1 : ((m + 1 : ℕ) : ℝ) * s * Real.log 2 = (m : ℝ) * θ + θ := by
        dsimp only [θ]; push_cast; ring
      have ha2 : (((m - 1 : ℤ) : ℝ) * s * Real.log 2) = (m : ℝ) * θ - θ := by
        dsimp only [θ]
        have hsub : ((m - 1 : ℤ) : ℝ) = (m : ℝ) - 1 := by push_cast; rfl
        rw [hsub]; ring
      rw [ha1, ha2, Real.sin_add, Real.sin_sub]
      calc 3 * Real.sin θ * ((2 : ℝ) ^ ((m : ℝ) / 2) * ((2 : ℝ) ^ (-(m : ℝ) / 2) *
            ((2 : ℝ) / ((2 : ℝ) + 1) * (Real.sin ((m : ℝ) * θ) * Real.cos θ +
                Real.cos ((m : ℝ) * θ) * Real.sin θ) / Real.sin θ -
              1 / ((2 : ℝ) + 1) * (Real.sin ((m : ℝ) * θ) * Real.cos θ -
                Real.cos ((m : ℝ) * θ) * Real.sin θ) / Real.sin θ)))
          = ((2 : ℝ) ^ ((m : ℝ) / 2) * (2 : ℝ) ^ (-(m : ℝ) / 2)) *
              (Real.sin θ / Real.sin θ) *
              (Real.cos θ * Real.sin ((m : ℝ) * θ) + 3 * Real.sin θ * Real.cos ((m : ℝ) * θ)) := by
            norm_num; ring
        _ = Real.cos θ * Real.sin ((m : ℝ) * θ) + 3 * Real.sin θ * Real.cos ((m : ℝ) * θ) := by
            rw [hpow, div_self hsin, one_mul, one_mul]
    set a : ℝ := (2 : ℝ) ^ ((n : ℝ) / 2) * sphericalFun 2 s n
    set b : ℝ := (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) / 2) * sphericalFun 2 s (n + 1)
    set c : ℝ := Real.cos θ
    set sn : ℝ := Real.sin θ
    set x : ℝ := Real.sin ((n : ℝ) * θ)
    set y : ℝ := Real.cos ((n : ℝ) * θ)
    set A₀ : ℝ := 3 * sn * a
    set A₁ : ℝ := 3 * sn * b
    have hA₀ : A₀ = c * x + 3 * sn * y := hval n
    have hA₁ : A₁ = (c ^ 2 - 3 * sn ^ 2) * x + (4 * sn * c) * y := by
      have h1 := hval (n + 1)
      have ha1 : (((n + 1 : ℕ) : ℝ) * θ) = (n : ℝ) * θ + θ := by push_cast; ring
      rw [ha1, Real.sin_add, Real.cos_add] at h1
      change A₁ = _
      linarith [h1]
    set d₁ : ℝ := 4 * sn * c * A₀ - 3 * sn * A₁
    set d₂ : ℝ := c * A₁ - (c ^ 2 - 3 * sn ^ 2) * A₀
    have hd₁ : d₁ = sn * (c ^ 2 + 9 * sn ^ 2) * x := by
      dsimp only [d₁]; rw [hA₀, hA₁]; ring
    have hd₂ : d₂ = sn * (c ^ 2 + 9 * sn ^ 2) * y := by
      dsimp only [d₂]; rw [hA₀, hA₁]; ring
    have hc_trig : c ^ 2 + sn ^ 2 = 1 := by
      simpa only [c, sn, add_comm] using Real.sin_sq_add_cos_sq θ
    have hn_trig : x ^ 2 + y ^ 2 = 1 := Real.sin_sq_add_cos_sq ((n : ℝ) * θ)
    have hnorm_sq : d₁ ^ 2 + d₂ ^ 2 = sn ^ 2 * (c ^ 2 + 9 * sn ^ 2) ^ 2 := by
      rw [hd₁, hd₂]
      calc (sn * (c ^ 2 + 9 * sn ^ 2) * x) ^ 2 + (sn * (c ^ 2 + 9 * sn ^ 2) * y) ^ 2
          = sn ^ 2 * (c ^ 2 + 9 * sn ^ 2) ^ 2 * (x ^ 2 + y ^ 2) := by ring
        _ = sn ^ 2 * (c ^ 2 + 9 * sn ^ 2) ^ 2 := by rw [hn_trig, mul_one]
    have hlow : sn ^ 2 ≤ d₁ ^ 2 + d₂ ^ 2 := by
      rw [hnorm_sq]
      have hge1 : 1 ≤ (c ^ 2 + 9 * sn ^ 2) ^ 2 := by
        have h1 : 1 ≤ c ^ 2 + 9 * sn ^ 2 := by nlinarith [sq_nonneg sn]
        nlinarith
      nlinarith [sq_nonneg sn]
    have hd₁_ub : d₁ ^ 2 ≤ 25 * (A₀ ^ 2 + A₁ ^ 2) := by
      have hcs : d₁ ^ 2 ≤ ((4 * sn * c) ^ 2 + (-3 * sn) ^ 2) * (A₀ ^ 2 + A₁ ^ 2) := by
        have hsq : 0 ≤ (4 * sn * c * A₁ - (-3 * sn) * A₀) ^ 2 := sq_nonneg _
        dsimp only [d₁]
        nlinarith
      have hcoef : (4 * sn * c) ^ 2 + (-3 * sn) ^ 2 ≤ 25 := by
        nlinarith [sq_nonneg sn, sq_nonneg c]
      exact hcs.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))
    have hd₂_ub : d₂ ^ 2 ≤ 10 * (A₀ ^ 2 + A₁ ^ 2) := by
      have hcs : d₂ ^ 2 ≤ (c ^ 2 + (-(c ^ 2 - 3 * sn ^ 2)) ^ 2) * (A₀ ^ 2 + A₁ ^ 2) := by
        have hsq : 0 ≤ (c * A₀ - (-(c ^ 2 - 3 * sn ^ 2)) * A₁) ^ 2 := sq_nonneg _
        dsimp only [d₂]
        nlinarith
      have hcoef : c ^ 2 + (-(c ^ 2 - 3 * sn ^ 2)) ^ 2 ≤ 10 := by
        nlinarith [sq_nonneg sn, sq_nonneg c]
      exact hcs.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))
    have hup : d₁ ^ 2 + d₂ ^ 2 ≤ 315 * sn ^ 2 * (a ^ 2 + b ^ 2) := by
      have hA_sq : A₀ ^ 2 + A₁ ^ 2 = 9 * sn ^ 2 * (a ^ 2 + b ^ 2) := by
        dsimp only [A₀, A₁]; ring
      linarith
    have hsn_pos : 0 < sn ^ 2 := sq_pos_iff.mpr hsin
    have hfinal : sn ^ 2 * (1 / 315 : ℝ) ≤ sn ^ 2 * (a ^ 2 + b ^ 2) := by linarith
    exact le_of_mul_le_mul_left hfinal hsn_pos

/-- Counterexample to Theorem 5.9 (`main.tex:836-841`) and Corollary 5.10 (`main.tex:886-890`)
for $1 \le p < 2$ ($p = 1$): on the cubic homogeneous tree ($q = 2$), along a geodesic ray
$\gamma_k$, let
$A_1 u = \sum_{k=0}^\infty (k+1)^{-2}(\sum_{a \in S_o(r_k)} u(a))\,\delta_{\gamma_{k+1}}$
with $r_k = 10(\lfloor k/2\rfloor + 1) + (k \bmod 2)$ and
$B_1 u = (\sum_{k=0}^\infty 2^{-(k+1)} u(\gamma_{k+1}))\,\delta_o$ on $\ell^1(V)$, and swap
$(A_2, B_2) = (B_1, A_1)$. Both $A_1, B_1$ are nuclear (hence bounded) and represented by
integrable symbols $\sigma_1, \eta_1$, and `ηstar = adjointIntegralSymbol T 2 o η₁` is integrable
and represents `seqAdjoint ... B₁ : lp ∞ →L lp ∞`. Yet for every $p \in \Omega \times \mathbb{R}$
the `productSymbol` series at $b = o$ diverges, so `productSymbol` vanishes identically at $o$
and fails to represent $B_1 \circL A_1$ (Theorem 5.9) and $A_2 \circL B_2$ (Corollary 5.10)—nor
can any other symbol $\eta^*$ (resp. $\sigma^*$) representing the adjoint. -/
theorem erratum8_thm59_cor510_p_lt_two_product_symbol_diverges :
    let T := regularTreeGraph 3
    let o := regularTreeRoot 3
    have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
    have : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
    ∃ (A₁ B₁ A₂ B₂ :
        lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 1 →L[ℂ] lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 1)
      (σ₁ η₁ σ₂ η₂ : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ),
      A₁ ∈ TauCeti.nuclearOperators ℂ _ _ ∧
        B₁ ∈ TauCeti.nuclearOperators ℂ _ _ ∧
        A₂ ∈ TauCeti.nuclearOperators ℂ _ _ ∧
        B₂ ∈ TauCeti.nuclearOperators ℂ _ _ ∧
        (∀ x : RegularTreeVertex 3, Integrable (σ₁ x) (treePhaseMeasure T 2 o)) ∧
        (∀ x : RegularTreeVertex 3, Integrable (η₁ x) (treePhaseMeasure T 2 o)) ∧
        (∀ x : RegularTreeVertex 3, Integrable (σ₂ x) (treePhaseMeasure T 2 o)) ∧
        (∀ x : RegularTreeVertex 3, Integrable (η₂ x) (treePhaseMeasure T 2 o)) ∧
        RepresentsPseudoDiffOp T o 2 σ₁ A₁ ∧
        RepresentsPseudoDiffOp T o 2 η₁ B₁ ∧
        RepresentsPseudoDiffOp T o 2 σ₂ A₂ ∧
        RepresentsPseudoDiffOp T o 2 η₂ B₂ ∧
        (let ηstar := adjointIntegralSymbol T 2 o η₁;
          (∀ x : RegularTreeVertex 3, Integrable (ηstar x) (treePhaseMeasure T 2 o)) ∧
          RepresentsPseudoDiffOp T o 2 ηstar
            (seqAdjoint (p₁' := ∞) (p₂' := ∞) ENNReal.one_ne_top ENNReal.one_ne_top B₁) ∧
          (∀ p : T.TreeBoundary × ℝ, ¬ Summable fun x : RegularTreeVertex 3 ↦
            T.helgasonKernel 2 o x p * σ₁ x p *
              helgasonInverse T o 2 (conjugateSymbolKernel T o 2 ηstar x) o) ∧
          ¬ RepresentsPseudoDiffOp T o 2 (productSymbol T o 2 σ₁ ηstar) (B₁ ∘L A₁)) ∧
        (¬ ∃ ηstar : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ,
          RepresentsPseudoDiffOp T o 2 ηstar
            (seqAdjoint (p₁' := ∞) (p₂' := ∞) ENNReal.one_ne_top ENNReal.one_ne_top B₁) ∧
            RepresentsPseudoDiffOp T o 2 (productSymbol T o 2 σ₁ ηstar) (B₁ ∘L A₁)) ∧
        (let σstar := adjointIntegralSymbol T 2 o σ₂;
          (∀ x : RegularTreeVertex 3, Integrable (σstar x) (treePhaseMeasure T 2 o)) ∧
          RepresentsPseudoDiffOp T o 2 σstar
            (seqAdjoint (p₁' := ∞) (p₂' := ∞) ENNReal.one_ne_top ENNReal.one_ne_top A₂) ∧
          (∀ p : T.TreeBoundary × ℝ, ¬ Summable fun x : RegularTreeVertex 3 ↦
            T.helgasonKernel 2 o x p * η₂ x p *
              helgasonInverse T o 2 (conjugateSymbolKernel T o 2 σstar x) o) ∧
          ¬ RepresentsPseudoDiffOp T o 2 (productSymbol T o 2 η₂ σstar) (A₂ ∘L B₂)) ∧
        (¬ ∃ σstar : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ,
          RepresentsPseudoDiffOp T o 2 σstar
            (seqAdjoint (p₁' := ∞) (p₂' := ∞) ENNReal.one_ne_top ENNReal.one_ne_top A₂) ∧
            RepresentsPseudoDiffOp T o 2 (productSymbol T o 2 η₂ σstar) (A₂ ∘L B₂)) := by
  classical
  intro T o
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  have : Fact ((1 : ℝ≥0∞) ≤ ∞) := ⟨le_top⟩
  have hTree : T.IsTree := isTree_regularTreeGraph 3
  have hReg : T.IsRegularOfDegree (2 + 1) := isRegularOfDegree_regularTreeGraph 3
  have hprob : IsProbabilityMeasure (treePhaseMeasure T 2 o) :=
    isProbabilityMeasure_treePhaseMeasure T le_rfl hTree hReg o
  obtain ⟨ω₀⟩ := T.nonempty_treeBoundary (by omega : 1 ≤ 2) hTree hReg o
  let ray : ℕ → RegularTreeVertex 3 := fun n ↦ T.rayFrom o ω₀ n
  have hray_inj : Function.Injective ray := fun m n hmn ↦ by
    have hm := T.dist_rayFrom hTree o ω₀ m
    have hn := T.dist_rayFrom hTree o ω₀ n
    dsimp only [ray] at hmn; rw [hmn, hn] at hm; exact hm.symm
  let vx : ℕ → RegularTreeVertex 3 := fun k ↦ ray (k + 1)
  have hvx_inj : Function.Injective vx := fun k₁ k₂ hk ↦ by
    have := hray_inj hk; omega
  have hvx_ne_o (k : ℕ) : vx k ≠ o := by
    intro heq
    have hd := T.dist_rayFrom hTree o ω₀ (k + 1)
    change T.dist o (vx k) = k + 1 at hd
    rw [heq, dist_self] at hd; omega
  let rad : ℕ → ℕ := fun k ↦ 10 * (k / 2 + 1) + k % 2
  have hrad_inj : Function.Injective rad := fun k₁ k₂ hk ↦ by dsimp only [rad] at hk; omega
  let coeffA : ℕ → ℝ := fun k ↦ (((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹
  have hcoeffA_nonneg (k : ℕ) : 0 ≤ coeffA k := by positivity
  have hcoeffA_le (k : ℕ) : coeffA k ≤ 1 := by
    dsimp only [coeffA]
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hk2 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (2 : ℝ) := Real.one_le_rpow hk (by norm_num)
    exact inv_le_one_of_one_le₀ hk2
  have hcoeffA_sum : Summable coeffA := by
    change Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹
    rw [summable_nat_add_iff (f := fun k : ℕ ↦ ((k : ℝ) ^ (2 : ℝ))⁻¹) 1,
      Real.summable_nat_rpow_inv]
    norm_num
  let coeffB : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have hcoeffB_nonneg (k : ℕ) : 0 ≤ coeffB k := by positivity
  have hcoeffB_le (k : ℕ) : coeffB k ≤ 1 := by
    dsimp only [coeffB]; exact pow_le_one₀ (by norm_num) (by norm_num)
  let wA (k : ℕ) : RegularTreeVertex 3 → ℂ := fun a ↦
    if T.dist o a = rad k then (coeffA k : ℂ) else 0
  have hwA_mem (k : ℕ) : Memℓp (wA k) ∞ := by
    refine memℓp_infty ⟨coeffA k, ?_⟩
    rintro _ ⟨a, rfl⟩
    dsimp only [wA]; split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hcoeffA_nonneg k)]
    · rw [norm_zero]; exact hcoeffA_nonneg k
  let wA_lp (k : ℕ) : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) ∞ := ⟨wA k, hwA_mem k⟩
  have hwA_norm (k : ℕ) : ‖wA_lp k‖ ≤ coeffA k := by
    rw [lp.norm_eq_ciSup]
    refine ciSup_le fun a ↦ ?_
    change ‖wA k a‖ ≤ coeffA k
    dsimp only [wA]; split_ifs
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hcoeffA_nonneg k)]
    · rw [norm_zero]; exact hcoeffA_nonneg k
  let φA (k : ℕ) : StrongDual ℂ (lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 1) :=
    lp.dualEquiv ℂ (RegularTreeVertex 3) ∞ 1 ENNReal.one_ne_top (wA_lp k)
  let eA (k : ℕ) : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 1 := lp.single 1 (vx k) 1
  have hφe_sum : Summable fun k : ℕ ↦ ‖φA k‖ * ‖eA k‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hcoeffA_sum
    have hφ : ‖φA k‖ ≤ coeffA k := by
      simpa only [φA, LinearIsometryEquiv.norm_map] using hwA_norm k
    have he : ‖eA k‖ = 1 := by
      simp [eA, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 1)]
    rw [he, mul_one]; exact hφ
  have hnormA_sum : Summable fun k : ℕ ↦ ‖TauCeti.NuclearOperator.smulRight (φA k) (eA k)‖ := by
    simpa only [TauCeti.NuclearOperator.norm_smulRight] using hφe_sum
  let N_A : TauCeti.NuclearOperator ℂ (lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 1)
      (lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 1) :=
    ∑' k : ℕ, TauCeti.NuclearOperator.smulRight (φA k) (eA k)
  let A₁ := N_A.toContinuousLinearMap
  have hA₁_nuc : A₁ ∈ TauCeti.nuclearOperators ℂ _ _ :=
    N_A.toContinuousLinearMap_mem
  have hU_clm : HasSum (fun k ↦ (φA k).smulRight (eA k)) A₁ := by
    have h1 := (Summable.of_norm hnormA_sum).hasSum.map
      (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
        (TauCeti.nuclearGauge ℂ (lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 1)
          (lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 1)))
      (ContinuousLinearMap.continuous _)
    simpa only [Function.comp_def, TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply,
      TauCeti.NuclearOperator.toContinuousLinearMap_smulRight, N_A, A₁] using h1
  have hA₁_apply (u : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 1) (k : ℕ) :
      A₁ u (vx k) = φA k u := by
    have hx := ((hU_clm.map (ContinuousLinearMap.apply ℂ _ u)
      (ContinuousLinearMap.continuous _)).map (lp.evalCLM ℂ _ 1 (vx k))
      (ContinuousLinearMap.continuous _))
    change HasSum (fun m : ℕ ↦ (φA m u • eA m) (vx k)) (A₁ u (vx k)) at hx
    rw [← hx.tsum_eq, tsum_eq_single k (fun m hm ↦ by
      simp [eA, lp.single_apply, hvx_inj.ne hm])]
    simp [eA]
  have hA₁_off (u : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 1) (y : RegularTreeVertex 3)
      (hy : y ∉ Set.range vx) : A₁ u y = 0 := by
    have hx := ((hU_clm.map (ContinuousLinearMap.apply ℂ _ u)
      (ContinuousLinearMap.continuous _)).map (lp.evalCLM ℂ _ 1 y)
      (ContinuousLinearMap.continuous _))
    change HasSum (fun m : ℕ ↦ (φA m u • eA m) y) (A₁ u y) at hx
    rw [← hx.tsum_eq]
    have hz : ∀ m : ℕ, (φA m u • eA m) y = 0 := fun m ↦ by
      have hne : vx m ≠ y := fun h ↦ hy ⟨m, h⟩
      simp [eA, lp.single_apply, hne]
    simp_rw [hz]; exact tsum_zero
  let σ₁ : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ := fun y p ↦
    if h : y ∈ Set.range vx then
      (coeffA h.choose : ℂ) * (T.helgasonKernel 2 o y p)⁻¹ *
        ∑ a ∈ hTree.levelFinset o (rad h.choose), T.helgasonKernel 2 o a p
    else 0
  have hσ₁_vx (k : ℕ) (p : T.TreeBoundary × ℝ) :
      σ₁ (vx k) p = (coeffA k : ℂ) * (T.helgasonKernel 2 o (vx k) p)⁻¹ *
        ∑ a ∈ hTree.levelFinset o (rad k), T.helgasonKernel 2 o a p := by
    have hex : vx k ∈ Set.range vx := ⟨k, rfl⟩
    simp only [σ₁, hex, ↓reduceDIte, hvx_inj hex.choose_spec]
  have hσ₁_int (y : RegularTreeVertex 3) : Integrable (σ₁ y) (treePhaseMeasure T 2 o) := by
    by_cases hy : y ∈ Set.range vx
    · obtain ⟨k, rfl⟩ := hy
      have heq : σ₁ (vx k) = fun p ↦ ∑ a ∈ hTree.levelFinset o (rad k),
          (coeffA k : ℂ) * ((T.helgasonKernel 2 o (vx k) p)⁻¹ * T.helgasonKernel 2 o a p) := by
        funext p; rw [hσ₁_vx k p, Finset.mul_sum]; simp only [mul_assoc]
      rw [heq]
      refine integrable_finset_sum_local _ _ fun a _ ↦ ?_
      refine ((integrable_const (coeffA k *
          (2 : ℝ) ^ ((T.dist o (vx k) : ℝ) / 2) * (2 : ℝ) ^ ((T.dist o a : ℝ) / 2))).mono'
        ((measurable_const.mul ((T.measurable_helgasonKernel hTree 2 o (vx k)).inv.mul
          (T.measurable_helgasonKernel hTree 2 o a))).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ ?_))
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hcoeffA_nonneg k)]
      have h1 : ‖(T.helgasonKernel 2 o (vx k) p)⁻¹‖ ≤ (2 : ℝ) ^ ((T.dist o (vx k) : ℝ) / 2) := by
        rw [norm_inv, T.helgasonKernel_def, Complex.cpow_def_of_ne_zero (by norm_num),
          Complex.norm_exp]
        simp only [Nat.cast_ofNat]
        have hre : (Complex.log (2 : ℂ) * ((1 / 2 - Complex.I * (p.2 : ℂ)) *
            (T.treeBusemann o p.1 (vx k) : ℂ))).re =
            Real.log 2 * ((T.treeBusemann o p.1 (vx k) : ℝ) / 2) := by
          rw [← Complex.ofReal_ofNat, ← Complex.ofReal_log zero_le_two, Complex.re_ofReal_mul]
          congr 1; simp [Complex.mul_re]; ring
        rw [hre, ← Real.rpow_def_of_pos zero_lt_two, ← Real.rpow_neg zero_le_two]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by
          have hb : -(T.dist o (vx k) : ℝ) ≤ (T.treeBusemann o p.1 (vx k) : ℝ) := by
            exact_mod_cast (abs_le.mp (T.abs_treeBusemann_le o p.1 (vx k))).1
          linarith)
      have h2 : ‖T.helgasonKernel 2 o a p‖ ≤ (2 : ℝ) ^ ((T.dist o a : ℝ) / 2) := by
        simpa only [Nat.cast_ofNat] using T.norm_helgasonKernel_le (q := 2) (by omega) o a p
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
        (hcoeffA_nonneg k)
    · have heq : σ₁ y = 0 := funext fun p ↦ by dsimp only [σ₁]; split_ifs; simp
      rw [heq]; exact integrable_zero _ _ _
  have hA₁_rep : RepresentsPseudoDiffOp T o 2 σ₁ A₁ := by
    intro f y
    by_cases hy : y ∈ Set.range vx
    · obtain ⟨k, rfl⟩ := hy
      have hlhs : A₁ (finsuppToLp 1 f) (vx k) =
          (coeffA k : ℂ) * ∑ a ∈ hTree.levelFinset o (rad k), f a := by
        rw [hA₁_apply (finsuppToLp 1 f) k]
        simp only [φA, lp.dualEquiv_apply, finsuppToLp_apply]
        change (∑' a : RegularTreeVertex 3, wA k a * f a) = _
        rw [tsum_eq_sum (s := hTree.levelFinset o (rad k)) (fun a ha ↦ by
          rw [hTree.mem_levelFinset_iff] at ha
          simp [wA, ha]), Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        dsimp only [wA]
        rw [hTree.mem_levelFinset_iff.mp ha]
        simp
      rw [hlhs, pseudoDiffOp_def]
      have hne (p : T.TreeBoundary × ℝ) : T.helgasonKernel 2 o (vx k) p ≠ 0 := by
        rw [T.helgasonKernel_def, Complex.cpow_def_of_ne_zero (by norm_num)]
        exact Complex.exp_ne_zero _
      have hcongr : (fun p : T.TreeBoundary × ℝ ↦
          T.helgasonKernel 2 o (vx k) p * σ₁ (vx k) p *
            treeHelgasonTransform T 2 o f p.1 p.2) =
          fun p ↦ ∑ a ∈ hTree.levelFinset o (rad k),
            (coeffA k : ℂ) * (T.helgasonKernel 2 o a p *
              treeHelgasonTransform T 2 o f p.1 p.2) := by
        funext p
        simp_rw [hσ₁_vx k p, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [show T.helgasonKernel 2 o (vx k) p * ((coeffA k : ℂ) *
            (T.helgasonKernel 2 o (vx k) p)⁻¹ * T.helgasonKernel 2 o a p) *
            treeHelgasonTransform T 2 o f p.1 p.2 =
          (coeffA k : ℂ) * ((T.helgasonKernel 2 o (vx k) p *
            (T.helgasonKernel 2 o (vx k) p)⁻¹) *
            (T.helgasonKernel 2 o a p * treeHelgasonTransform T 2 o f p.1 p.2)) by ring,
          mul_inv_cancel₀ (hne p), one_mul]
      have hint_term (a : RegularTreeVertex 3) :
          Integrable (fun p : T.TreeBoundary × ℝ ↦
            (coeffA k : ℂ) * (T.helgasonKernel 2 o a p *
              treeHelgasonTransform T 2 o f p.1 p.2)) (treePhaseMeasure T 2 o) := by
        have hbd : ∀ p : T.TreeBoundary × ℝ,
            ‖T.helgasonKernel 2 o a p * treeHelgasonTransform T 2 o f p.1 p.2‖ ≤
              (2 : ℝ) ^ ((T.dist o a : ℝ) / 2) *
                ∑ z ∈ f.support, ‖f z‖ * (2 : ℝ) ^ ((T.dist o z : ℝ) / 2) := fun p ↦ by
          rw [norm_mul, treeHelgasonTransform_of_finsupp]
          refine mul_le_mul (T.norm_helgasonKernel_le (q := 2) (by omega) o a p)
            ((norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left
                (norm_helgasonConjKernel_le T (by omega) o z p) (norm_nonneg _)))
            (norm_nonneg _) (by positivity)
        have hmeas : Measurable fun p : T.TreeBoundary × ℝ ↦
            T.helgasonKernel 2 o a p * treeHelgasonTransform T 2 o f p.1 p.2 := by
          refine (T.measurable_helgasonKernel hTree 2 o a).mul ?_
          simp_rw [treeHelgasonTransform_of_finsupp]
          exact Finset.measurable_sum _ fun z _ ↦
            measurable_const.mul (measurable_helgasonConjKernel hTree (by omega) o z)
        exact ((integrable_const _).mono' hmeas.aestronglyMeasurable
          (Eventually.of_forall hbd)).const_mul _
      rw [hcongr, integral_finset_sum_local _ _ fun a _ ↦ hint_term a]
      simp_rw [integral_const_mul]
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← treeHelgasonTransform_inversion_of_finsupp T le_rfl hTree hReg o f a]
    · have hσ_y : ∀ p, σ₁ y p = 0 := fun p ↦ by dsimp only [σ₁]; split_ifs; rfl
      rw [hA₁_off _ y hy, pseudoDiffOp_def]
      simp [hσ_y]
  let v : RegularTreeVertex 3 → ℂ := fun y ↦
    if h : y ∈ Set.range vx then (coeffB h.choose : ℝ) else 0
  have hv_vx (k : ℕ) : v (vx k) = (coeffB k : ℂ) := by
    have hex : vx k ∈ Set.range vx := ⟨k, rfl⟩
    simp only [v, hex, ↓reduceDIte, hvx_inj hex.choose_spec]
  have hv_off {y : RegularTreeVertex 3} (hy : y ∉ Set.range vx) : v y = 0 := by
    dsimp only [v]; split_ifs; rfl
  have hv_inf : Memℓp v ∞ := by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨y, rfl⟩
    dsimp only [v]; split_ifs with h
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hcoeffB_nonneg _)]
      exact hcoeffB_le _
    · norm_num
  have hv_mem2 : Memℓp v 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal), ENNReal.toReal_ofNat]
    have hsum_nat : Summable fun k : ℕ ↦ ‖v (vx k)‖ ^ (2 : ℝ) := by
      have heq : (fun k : ℕ ↦ ‖v (vx k)‖ ^ (2 : ℝ)) =
          fun k : ℕ ↦ (1 / 4 : ℝ) ^ (k + 1) := by
        funext k; rw [hv_vx k, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hcoeffB_nonneg k)]
        dsimp only [coeffB]
        rw [Real.rpow_two, ← pow_mul, mul_comm (k + 1) 2, pow_mul]; norm_num
      rw [heq]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        Nat.succ_injective
    exact (hvx_inj.summable_iff fun y hy ↦ by
      rw [hv_off hy, norm_zero]; norm_num).mp hsum_nat
  let v_lp2 : lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 2 := ⟨v, hv_mem2⟩
  let φB : StrongDual ℂ (lp (fun _ : RegularTreeVertex 3 ↦ ℂ) 1) :=
    lp.dualEquiv ℂ (RegularTreeVertex 3) ∞ 1 ENNReal.one_ne_top ⟨v, hv_inf⟩
  let B₁ := φB.smulRight (lp.single (E := fun _ : RegularTreeVertex 3 ↦ ℂ) 1 o 1)
  have hB₁_nuc : B₁ ∈ TauCeti.nuclearOperators ℂ _ _ :=
    TauCeti.smulRight_mem_nuclearOperators φB _
  let Φv : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T 2 o) :=
    T.helgasonEquiv le_rfl hTree hReg o v_lp2
  let η₁ : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ := fun y p ↦
    if y = o then (Φv : T.TreeBoundary × ℝ → ℂ) p else 0
  have hη₁_int (y : RegularTreeVertex 3) : Integrable (η₁ y) (treePhaseMeasure T 2 o) := by
    by_cases hyo : y = o
    · subst hyo
      have heq : η₁ o = (Φv : T.TreeBoundary × ℝ → ℂ) := funext fun _ ↦ by simp [η₁]
      rw [heq]; exact (Lp.memLp Φv).integrable one_le_two
    · have heq : η₁ y = 0 := funext fun _ ↦ by simp [η₁, hyo]
      rw [heq]; exact integrable_zero _ _ _
  have hB₁_rep : RepresentsPseudoDiffOp T o 2 η₁ B₁ := by
    intro f y
    by_cases hyo : y = o
    · subst hyo
      have hf_sum : B₁ (finsuppToLp 1 f) o = ∑ a ∈ f.support, f a * v a := by
        simp only [B₁, φB, ContinuousLinearMap.smulRight_apply, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul, lp.single_apply_self, mul_one, lp.dualEquiv_apply, finsuppToLp_apply]
        change (∑' a : RegularTreeVertex 3, v a * f a) = _
        rw [tsum_eq_sum (s := f.support) (fun a ha ↦ by
          rw [Finsupp.notMem_support_iff.mp ha, mul_zero])]
        exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      rw [hf_sum, pseudoDiffOp_def]
      have ho1 : ∀ p, T.helgasonKernel 2 o o p = 1 := fun p ↦ by simp [T.helgasonKernel_def]
      have hcongr : (fun p : T.TreeBoundary × ℝ ↦
          T.helgasonKernel 2 o o p * η₁ o p * treeHelgasonTransform T 2 o f p.1 p.2) =
          fun p ↦ ∑ a ∈ f.support, f a * (helgasonConjKernel T 2 o a p *
            (Φv : T.TreeBoundary × ℝ → ℂ) p) := by
        funext p
        rw [ho1 p, one_mul, show η₁ o p = (Φv : T.TreeBoundary × ℝ → ℂ) p from by simp [η₁],
          treeHelgasonTransform_of_finsupp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [helgasonConjKernel_def]; ring
      have hint_a (a : RegularTreeVertex 3) :
          Integrable (fun p : T.TreeBoundary × ℝ ↦
            f a * (helgasonConjKernel T 2 o a p * (Φv : T.TreeBoundary × ℝ → ℂ) p))
            (treePhaseMeasure T 2 o) :=
        (((Lp.memLp Φv).integrable one_le_two).bdd_mul
          (measurable_helgasonConjKernel hTree (by omega) o a).aestronglyMeasurable
          (ae_of_all _ (norm_helgasonConjKernel_le T (by omega) o a))).const_mul _
      rw [hcongr, integral_finset_sum_local _ _ fun a _ ↦ hint_a a]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_const_mul]
      congr 1
      have hmem_ka : MemLp (T.helgasonKernel 2 o a) 2
          ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure 2)) := by
        rw [← treePlancherelMeasure_def, ← treePhaseMeasure_def]
        exact MemLp.of_bound (T.measurable_helgasonKernel hTree 2 o a).aestronglyMeasurable
          ((2 : ℝ) ^ ((T.dist o a : ℝ) / 2))
          (ae_of_all _ (T.norm_helgasonKernel_le (by omega) o a))
      have hcoe_k : (T.helgasonKernelLp 2 o a : T.TreeBoundary × ℝ → ℂ) =ᵐ[treePhaseMeasure T 2 o]
          T.helgasonKernel 2 o a := by
        have hd : T.helgasonKernelLp 2 o a = MemLp.toLp (T.helgasonKernel 2 o a) hmem_ka := by
          rw [T.helgasonKernelLp_def]; split_ifs; rfl
        rw [hd]; exact hmem_ka.coeFn_toLp
      have hinner : ⟪T.helgasonKernelLp 2 o a, Φv⟫_ℂ = v a := by
        have hs : T.helgasonKernelLp 2 o a =
            T.helgasonEquiv le_rfl hTree hReg o (lp.single 2 a 1) := by
          simpa using (T.helgasonEquiv_single le_rfl hTree hReg o a 1).symm
        rw [hs, T.inner_helgasonEquiv, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
      rw [← hinner, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hcoe_k] with p hp
      rw [hp, RCLike.inner_apply, mul_comm, star_helgasonKernel_eq T (by omega) o a p]; rfl
    · have hzero : B₁ (finsuppToLp 1 f) y = 0 := by simp [B₁, lp.single_apply, hyo]
      rw [hzero, pseudoDiffOp_def]; simp [η₁, hyo]
  let B₁adj := seqAdjoint (p₁' := ∞) (p₂' := ∞) ENNReal.one_ne_top ENNReal.one_ne_top B₁
  let ηstar := adjointIntegralSymbol T 2 o η₁
  have hB₁_single_o (x : RegularTreeVertex 3) : B₁ (lp.single 1 x 1) o = v x := by
    simp only [B₁, φB, ContinuousLinearMap.smulRight_apply, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, lp.single_apply_self, mul_one, lp.dualEquiv_apply]
    rw [tsum_eq_single x (fun z hz ↦ by simp [hz])]
    simp
  have hB₁_single_ne (x y : RegularTreeVertex 3) (hyo : y ≠ o) : B₁ (lp.single 1 x 1) y = 0 := by
    simp [B₁, lp.single_apply, hyo]
  have hv_real (x : RegularTreeVertex 3) : starRingEnd ℂ (v x) = v x := by
    dsimp only [v]; split_ifs <;> simp
  have hηstar_ae (x : RegularTreeVertex 3) :
      ηstar x =ᵐ[treePhaseMeasure T 2 o] fun p ↦ (T.helgasonKernel 2 o x p)⁻¹ * v x := by
    let ko : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T 2 o) := T.helgasonKernelLp 2 o o
    let S : MeasureTheory.Lp ℂ 2 (treePhaseMeasure T 2 o) :=
      ∑' y : RegularTreeVertex 3,
        starRingEnd ℂ (pseudoDiffKernel T o 2 η₁ y x) • T.helgasonKernelLp 2 o y
    have hS : S = v x • ko := by
      change (∑' y : RegularTreeVertex 3,
          starRingEnd ℂ (pseudoDiffKernel T o 2 η₁ y x) • T.helgasonKernelLp 2 o y :
            MeasureTheory.Lp ℂ 2 ((T.harmonicMeasure o).prod
              (ProbabilityTheory.plancherelMeasure 2))) =
        v x • T.helgasonKernelLp 2 o o
      rw [tsum_eq_single o (fun y hyo ↦ by
        rw [← hB₁_rep.apply_single x y, hB₁_single_ne x y hyo, map_zero, zero_smul]),
        ← hB₁_rep.apply_single x o, hB₁_single_o x, hv_real x]
    have hmem_o : MemLp (T.helgasonKernel 2 o o) 2
        ((T.harmonicMeasure o).prod (ProbabilityTheory.plancherelMeasure 2)) := by
      rw [← treePlancherelMeasure_def, ← treePhaseMeasure_def]
      exact MemLp.of_bound (T.measurable_helgasonKernel hTree 2 o o).aestronglyMeasurable 1
        (ae_of_all _ fun p ↦ by simp [T.helgasonKernel_def])
    have hcoe_o : (ko : T.TreeBoundary × ℝ → ℂ) =ᵐ[treePhaseMeasure T 2 o]
        fun _ ↦ 1 := by
      have hd : T.helgasonKernelLp 2 o o = MemLp.toLp (T.helgasonKernel 2 o o) hmem_o := by
        rw [T.helgasonKernelLp_def]; split_ifs; rfl
      change (T.helgasonKernelLp 2 o o : T.TreeBoundary × ℝ → ℂ) =ᵐ[treePhaseMeasure T 2 o] _
      rw [hd]
      filter_upwards [hmem_o.coeFn_toLp] with p hp
      rw [hp]; simp [T.helgasonKernel_def]
    filter_upwards [Lp.coeFn_smul (v x) ko, hcoe_o] with p h1 h2
    dsimp only [ηstar]
    change (T.helgasonKernel 2 o x p)⁻¹ * (S : T.TreeBoundary × ℝ → ℂ) p = _
    rw [hS, h1, Pi.smul_apply, h2, smul_eq_mul, mul_one]
  have hηstar_int (x : RegularTreeVertex 3) : Integrable (ηstar x) (treePhaseMeasure T 2 o) := by
    refine (integrable_const_mul_inv_helgasonKernel T (q := 2) (by omega) hTree o x (v x)).congr ?_
    filter_upwards [hηstar_ae x] with p hp
    rw [hp, mul_comm]
  have hηstar_rep : RepresentsPseudoDiffOp T o 2 ηstar B₁adj := by
    intro f x
    have hB₁adj_eval : B₁adj (finsuppToLp ∞ f) x = v x * f o := by
      rw [seqAdjoint_apply_coord (p₁' := ∞) (p₂' := ∞)
          ENNReal.one_ne_top ENNReal.one_ne_top B₁ (finsuppToLp ∞ f) x,
        tsum_eq_single o (fun y hyo ↦ by rw [hB₁_single_ne x y hyo, map_zero, mul_zero]),
        finsuppToLp_apply, hB₁_single_o x, hv_real x, mul_comm]
    rw [hB₁adj_eval, pseudoDiffOp_def]
    have hne (p : T.TreeBoundary × ℝ) : T.helgasonKernel 2 o x p ≠ 0 := by
      rw [T.helgasonKernel_def, Complex.cpow_def_of_ne_zero (by norm_num)]
      exact Complex.exp_ne_zero _
    have hcongr : (fun p : T.TreeBoundary × ℝ ↦
        T.helgasonKernel 2 o x p * ηstar x p * treeHelgasonTransform T 2 o f p.1 p.2) =ᵐ[
          treePhaseMeasure T 2 o]
        fun p ↦ v x * (T.helgasonKernel 2 o o p * treeHelgasonTransform T 2 o f p.1 p.2) := by
      filter_upwards [hηstar_ae x] with p hp
      have ho1 : T.helgasonKernel 2 o o p = 1 := by simp [T.helgasonKernel_def]
      rw [hp, ho1, one_mul, ← mul_assoc, mul_inv_cancel₀ (hne p), one_mul]
    rw [integral_congr_ae hcongr, integral_const_mul,
      ← treeHelgasonTransform_inversion_of_finsupp T le_rfl hTree hReg o f o]
  have hinv_eq_v (ηstar' : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ)
      (hrep' : RepresentsPseudoDiffOp T o 2 ηstar' B₁adj) (x : RegularTreeVertex 3) :
      helgasonInverse T o 2 (conjugateSymbolKernel T o 2 ηstar' x) o = v x := by
    have h1 := star_helgasonInverse_conjugateSymbolKernel T (q := 2) (by omega) o ηstar' x o
    rw [← hrep'.apply_single o x, seqAdjoint_apply_coord (p₁' := ∞) (p₂' := ∞)
        ENNReal.one_ne_top ENNReal.one_ne_top B₁ (lp.single ∞ o 1) x,
      tsum_eq_single o (fun y hyo ↦ by rw [hB₁_single_ne x y hyo, map_zero, mul_zero]),
      lp.single_apply_self, one_mul, hB₁_single_o x, hv_real x] at h1
    have h2 := congrArg (starRingEnd ℂ) h1
    simpa only [starRingEnd_self_apply, hv_real x] using h2
  have hno_summable (ηstar' : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ)
      (hrep' : RepresentsPseudoDiffOp T o 2 ηstar' B₁adj) (p : T.TreeBoundary × ℝ) :
      ¬ Summable fun x : RegularTreeVertex 3 ↦
        T.helgasonKernel 2 o x p * σ₁ x p *
          helgasonInverse T o 2 (conjugateSymbolKernel T o 2 ηstar' x) o := by
    intro hsum
    have hsub := hsum.comp_injective hvx_inj
    have htend := hsub.tendsto_atTop_zero.norm
    have hterm_eq (k : ℕ) :
        ‖T.helgasonKernel 2 o (vx k) p * σ₁ (vx k) p *
            helgasonInverse T o 2 (conjugateSymbolKernel T o 2 ηstar' (vx k)) o‖ =
          coeffA k * coeffB k * ((hTree.levelFinset o (rad k)).card : ℝ) *
            |sphericalFun 2 p.2 (rad k)| := by
      have hne : T.helgasonKernel 2 o (vx k) p ≠ 0 := by
        rw [T.helgasonKernel_def, Complex.cpow_def_of_ne_zero (by norm_num)]
        exact Complex.exp_ne_zero _
      have hrad_sum : (∑ a ∈ hTree.levelFinset o (rad k), T.helgasonKernel 2 o a p) =
          ((hTree.levelFinset o (rad k)).card : ℂ) * (sphericalFun 2 p.2 (rad k) : ℂ) := by
        let ind : RegularTreeVertex 3 → ℂ := fun y ↦ if T.dist o y = rad k then 1 else 0
        have hind_sum : Summable ind := by
          refine summable_of_ne_finset_zero (s := hTree.levelFinset o (rad k)) fun y hy ↦ ?_
          rw [hTree.mem_levelFinset_iff] at hy; simp [ind, hy]
        have hhel := T.helgasonTransform_eq_sphericalTransform_of_radial
          le_rfl hTree hReg o (fun x y hxy ↦ by simp [ind, hxy]) hind_sum (-p.2) p.1
        have hlhs : T.helgasonTransform 2 o ind ((-p.2 : ℝ) : ℂ) p.1 =
            ∑ a ∈ hTree.levelFinset o (rad k), T.helgasonKernel 2 o a p := by
          rw [T.helgasonTransform_def, tsum_eq_sum (s := hTree.levelFinset o (rad k))]
          · refine Finset.sum_congr rfl fun a ha ↦ ?_
            dsimp only [ind]
            rw [hTree.mem_levelFinset_iff.mp ha]
            simp only [↓reduceIte, one_mul, T.helgasonKernel_def, Complex.ofReal_neg]
            congr 1; ring
          · intro y hy; rw [hTree.mem_levelFinset_iff] at hy; simp [ind, hy]
        have hrhs : T.sphericalTransform 2 o ind (-p.2) =
            ((hTree.levelFinset o (rad k)).card : ℂ) * (sphericalFun 2 p.2 (rad k) : ℂ) := by
          rw [T.sphericalTransform_def, tsum_eq_sum (s := hTree.levelFinset o (rad k))]
          · have hterm : ∀ y ∈ hTree.levelFinset o (rad k),
                ind y * (sphericalFun 2 (-p.2) (T.dist o y) : ℂ) =
                  (sphericalFun 2 p.2 (rad k) : ℂ) := fun y hy ↦ by
              dsimp only [ind]
              rw [hTree.mem_levelFinset_iff.mp hy]
              simp [sphericalFun_neg]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
          · intro y hy; rw [hTree.mem_levelFinset_iff] at hy; simp [ind, hy]
        rw [← hlhs, hhel, hrhs]
      have hfac : T.helgasonKernel 2 o (vx k) p * σ₁ (vx k) p *
          helgasonInverse T o 2 (conjugateSymbolKernel T o 2 ηstar' (vx k)) o =
          (((coeffA k * coeffB k * ((hTree.levelFinset o (rad k)).card : ℝ) *
            sphericalFun 2 p.2 (rad k) : ℝ) : ℂ)) := by
        rw [hinv_eq_v ηstar' hrep' (vx k), hv_vx k, hσ₁_vx k p,
          show T.helgasonKernel 2 o (vx k) p * ((coeffA k : ℂ) *
              (T.helgasonKernel 2 o (vx k) p)⁻¹ *
              ∑ a ∈ hTree.levelFinset o (rad k), T.helgasonKernel 2 o a p) *
              (coeffB k : ℂ) =
            (coeffA k : ℂ) * (coeffB k : ℂ) *
              ((T.helgasonKernel 2 o (vx k) p * (T.helgasonKernel 2 o (vx k) p)⁻¹) *
                ∑ a ∈ hTree.levelFinset o (rad k), T.helgasonKernel 2 o a p) by ring,
          mul_inv_cancel₀ hne, one_mul, hrad_sum]
        push_cast; ring
      rw [hfac, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (mul_nonneg (hcoeffA_nonneg k) (hcoeffB_nonneg k))
          (Nat.cast_nonneg _))]
    have hge_const (j : ℕ) : (1 / 315 : ℝ) ≤
        ‖T.helgasonKernel 2 o (vx (2 * j)) p * σ₁ (vx (2 * j)) p *
            helgasonInverse T o 2 (conjugateSymbolKernel T o 2 ηstar' (vx (2 * j))) o‖ ^ 2 +
          ‖T.helgasonKernel 2 o (vx (2 * j + 1)) p * σ₁ (vx (2 * j + 1)) p *
            helgasonInverse T o 2
              (conjugateSymbolKernel T o 2 ηstar' (vx (2 * j + 1))) o‖ ^ 2 := by
      rw [hterm_eq (2 * j), hterm_eq (2 * j + 1)]
      let m : ℕ := 10 * (j + 1)
      have hrad_e : rad (2 * j) = m := by dsimp only [rad, m]; omega
      have hrad_o : rad (2 * j + 1) = m + 1 := by dsimp only [rad, m]; omega
      have hm1 : 1 ≤ m := by dsimp only [m]; omega
      have h2j_le : (2 * (j : ℝ) + 2) ≤ (2 : ℝ) ^ (j + 1) := by
        have hnat : ∀ k : ℕ, 2 * k + 2 ≤ 2 ^ (k + 1) := fun k ↦ by
          induction k with
          | zero => norm_num
          | succ n ih => rw [pow_succ']; omega
        exact_mod_cast hnat j
      have hcard_m : ((hTree.levelFinset o m).card : ℝ) = 3 * (2 : ℝ) ^ (m - 1) := by
        rw [T.card_treeSphere hTree hReg o m]
        simp only [show m ≠ 0 by omega, ↓reduceIte, Nat.cast_mul, Nat.cast_pow]
        norm_num
      have hfac_e : (1 : ℝ) ≤ coeffA (2 * j) * coeffB (2 * j) *
          ((hTree.levelFinset o m).card : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / 2) := by
        rw [hcard_m]
        dsimp only [coeffA, coeffB]
        have he_ge : ((2 * j + 2 : ℕ) : ℝ) ^ (-(2 : ℝ)) ≤
            (((2 * j + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := by
          rw [Real.rpow_neg (by positivity), Real.rpow_two, Real.rpow_two]
          refine inv_anti₀ (by positivity) ?_
          have hle : ((2 * j + 1 : ℕ) : ℝ) ≤ ((2 * j + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * j + 2)
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2
        have h2j2_pow : ((2 * j + 2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ (2 * (j : ℝ) + 2) := by
          rw [Real.rpow_two]
          have h1 : ((2 * j + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by push_cast; exact h2j_le
          calc ((2 * j + 2 : ℕ) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (j + 1)) ^ 2 := by nlinarith
            _ = (2 : ℝ) ^ (2 * j + 2) := by rw [← pow_mul]; ring_nf
            _ = (2 : ℝ) ^ (2 * (j : ℝ) + 2) := by rw [← Real.rpow_natCast]; push_cast; rfl
        have hexp_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (-(2 * j + 2 : ℝ)) * (2 : ℝ) ^ (-(2 * j + 1 : ℝ)) *
            (2 : ℝ) ^ ((m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / 2) := by
          rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
          refine Real.one_le_rpow one_le_two ?_
          have hm_eq : (m : ℝ) = 10 * (j : ℝ) + 10 := by dsimp only [m]; push_cast; ring
          have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub hm1]; norm_num
          linarith
        have hA_ge : (2 : ℝ) ^ (-(2 * j + 2 : ℝ)) ≤ (((2 * j + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := by
          refine le_trans ?_ he_ge
          rw [Real.rpow_neg zero_le_two, Real.rpow_neg (by positivity)]
          refine inv_anti₀ (by positivity) ?_
          exact h2j2_pow
        have hB_eq : (1 / 2 : ℝ) ^ (2 * j + 1) = (2 : ℝ) ^ (-(2 * j + 1 : ℝ)) := by
          rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]; push_cast; rfl
        have hpow_m : ((2 : ℝ) ^ (m - 1)) = (2 : ℝ) ^ ((m - 1 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
        calc (1 : ℝ) ≤ (2 : ℝ) ^ (-(2 * j + 2 : ℝ)) * (2 : ℝ) ^ (-(2 * j + 1 : ℝ)) *
              (2 : ℝ) ^ ((m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / 2) := hexp_ge
          _ ≤ 3 * ((2 : ℝ) ^ (-(2 * j + 2 : ℝ)) * (2 : ℝ) ^ (-(2 * j + 1 : ℝ)) *
              (2 : ℝ) ^ ((m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / 2)) := by linarith
          _ ≤ (((2 * j + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ * (1 / 2 : ℝ) ^ (2 * j + 1) *
              (3 * (2 : ℝ) ^ (m - 1)) * (2 : ℝ) ^ (-(m : ℝ) / 2) := by
            rw [hB_eq, hpow_m]
            have hmul := mul_le_mul_of_nonneg_right hA_ge (by positivity :
              0 ≤ (2 : ℝ) ^ (-(2 * j + 1 : ℝ)) * (2 : ℝ) ^ ((m - 1 : ℕ) : ℝ) *
                (2 : ℝ) ^ (-(m : ℝ) / 2))
            linarith
      have hcard_m1 : ((hTree.levelFinset o (m + 1)).card : ℝ) = 3 * (2 : ℝ) ^ m := by
        rw [T.card_treeSphere hTree hReg o (m + 1)]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          Nat.cast_mul, Nat.cast_pow]
        norm_num
      have hfac_o : (1 : ℝ) ≤ coeffA (2 * j + 1) * coeffB (2 * j + 1) *
          ((hTree.levelFinset o (m + 1)).card : ℝ) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) := by
        rw [hcard_m1]
        dsimp only [coeffA, coeffB]
        have h2j2_pow :
            ((2 * j + 1 + 1 : ℕ) : ℝ) ^ (2 : ℝ) ≤ (2 : ℝ) ^ (2 * (j : ℝ) + 2) := by
          rw [Real.rpow_two]
          have h1 : ((2 * j + 1 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by push_cast; linarith
          calc ((2 * j + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (j + 1)) ^ 2 := by nlinarith
            _ = (2 : ℝ) ^ (2 * j + 2) := by rw [← pow_mul]; ring_nf
            _ = (2 : ℝ) ^ (2 * (j : ℝ) + 2) := by rw [← Real.rpow_natCast]; push_cast; rfl
        have hA_ge : (2 : ℝ) ^ (-(2 * j + 2 : ℝ)) ≤
            (((2 * j + 1 + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ := by
          rw [Real.rpow_neg zero_le_two]
          refine inv_anti₀ (by positivity) ?_
          exact h2j2_pow
        have hexp_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (-(2 * j + 2 : ℝ)) * (2 : ℝ) ^ (-(2 * j + 2 : ℝ)) *
            (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) := by
          rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
          refine Real.one_le_rpow one_le_two ?_
          have hm_eq : (m : ℝ) = 10 * (j : ℝ) + 10 := by dsimp only [m]; push_cast; ring
          push_cast; linarith
        have hB_eq : (1 / 2 : ℝ) ^ (2 * j + 1 + 1) = (2 : ℝ) ^ (-(2 * j + 2 : ℝ)) := by
          rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
          push_cast; ring_nf
        have hpow_m : ((2 : ℝ) ^ m) = (2 : ℝ) ^ (m : ℝ) := by rw [Real.rpow_natCast]
        calc (1 : ℝ) ≤ (2 : ℝ) ^ (-(2 * j + 2 : ℝ)) * (2 : ℝ) ^ (-(2 * j + 2 : ℝ)) *
              (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) := hexp_ge
          _ ≤ 3 * ((2 : ℝ) ^ (-(2 * j + 2 : ℝ)) * (2 : ℝ) ^ (-(2 * j + 2 : ℝ)) *
              (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2)) := by linarith
          _ ≤ (((2 * j + 1 + 1 : ℕ) : ℝ) ^ (2 : ℝ))⁻¹ * (1 / 2 : ℝ) ^ (2 * j + 1 + 1) *
              (3 * (2 : ℝ) ^ m) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) := by
            rw [hB_eq, hpow_m]
            have hmul := mul_le_mul_of_nonneg_right hA_ge (by positivity :
              0 ≤ (2 : ℝ) ^ (-(2 * j + 2 : ℝ)) * (2 : ℝ) ^ (m : ℝ) *
                (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2))
            linarith
      have hterm_e :
          |(2 : ℝ) ^ ((m : ℝ) / 2) * sphericalFun 2 p.2 m| ≤
            coeffA (2 * j) * coeffB (2 * j) * ((hTree.levelFinset o m).card : ℝ) *
              |sphericalFun 2 p.2 m| := by
        have hpow : (2 : ℝ) ^ ((m : ℝ) / 2) * (2 : ℝ) ^ (-(m : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add zero_lt_two]; ring_nf; exact Real.rpow_zero 2
        calc |(2 : ℝ) ^ ((m : ℝ) / 2) * sphericalFun 2 p.2 m|
            = (2 : ℝ) ^ ((m : ℝ) / 2) * |sphericalFun 2 p.2 m| := by
              rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _)]
          _ ≤ (coeffA (2 * j) * coeffB (2 * j) * ((hTree.levelFinset o m).card : ℝ) *
                (2 : ℝ) ^ (-(m : ℝ) / 2)) * ((2 : ℝ) ^ ((m : ℝ) / 2) * |sphericalFun 2 p.2 m|) :=
              le_mul_of_one_le_left (by positivity) hfac_e
          _ = coeffA (2 * j) * coeffB (2 * j) * ((hTree.levelFinset o m).card : ℝ) *
                |sphericalFun 2 p.2 m| := by
              rw [mul_assoc _ ((2 : ℝ) ^ (-(m : ℝ) / 2)),
                ← mul_assoc ((2 : ℝ) ^ (-(m : ℝ) / 2)),
                show (2 : ℝ) ^ (-(m : ℝ) / 2) * (2 : ℝ) ^ ((m : ℝ) / 2) = 1 by
                  rw [mul_comm]; exact hpow, one_mul]
      have hterm_o :
          |(2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * sphericalFun 2 p.2 (m + 1)| ≤
            coeffA (2 * j + 1) * coeffB (2 * j + 1) *
              ((hTree.levelFinset o (m + 1)).card : ℝ) * |sphericalFun 2 p.2 (m + 1)| := by
        have hpow : (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) *
            (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add zero_lt_two]; ring_nf; exact Real.rpow_zero 2
        calc |(2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * sphericalFun 2 p.2 (m + 1)|
            = (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * |sphericalFun 2 p.2 (m + 1)| := by
              rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _)]
          _ ≤ (coeffA (2 * j + 1) * coeffB (2 * j + 1) *
                ((hTree.levelFinset o (m + 1)).card : ℝ) *
                (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2)) *
                ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) * |sphericalFun 2 p.2 (m + 1)|) :=
              le_mul_of_one_le_left (by positivity) hfac_o
          _ = coeffA (2 * j + 1) * coeffB (2 * j + 1) *
                ((hTree.levelFinset o (m + 1)).card : ℝ) * |sphericalFun 2 p.2 (m + 1)| := by
              rw [mul_assoc _ ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2)),
                ← mul_assoc ((2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2)),
                show (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) *
                  (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) = 1 by rw [mul_comm]; exact hpow, one_mul]
      rw [hrad_e, hrad_o]
      have hsq_e := sq_le_sq' (by linarith [abs_nonneg ((2 : ℝ) ^ ((m : ℝ) / 2) *
        sphericalFun 2 p.2 m)]) hterm_e
      have hsq_o := sq_le_sq' (by linarith [abs_nonneg ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / 2) *
        sphericalFun 2 p.2 (m + 1))]) hterm_o
      rw [sq_abs] at hsq_e hsq_o
      exact (two_pow_half_mul_sphericalFun_pair_lower_bound p.2 hm1).trans (add_le_add hsq_e hsq_o)
    have hsum_tend : Tendsto (fun j : ℕ ↦
        ‖T.helgasonKernel 2 o (vx (2 * j)) p * σ₁ (vx (2 * j)) p *
            helgasonInverse T o 2 (conjugateSymbolKernel T o 2 ηstar' (vx (2 * j))) o‖ ^ 2 +
          ‖T.helgasonKernel 2 o (vx (2 * j + 1)) p * σ₁ (vx (2 * j + 1)) p *
            helgasonInverse T o 2
              (conjugateSymbolKernel T o 2 ηstar' (vx (2 * j + 1))) o‖ ^ 2) atTop (𝓝 0) := by
      have ht2j : Tendsto (fun j : ℕ ↦ 2 * j) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦ by omega⟩
      have ht2j1 : Tendsto (fun j : ℕ ↦ 2 * j + 1) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦ by omega⟩
      have ht1 := (htend.comp ht2j).pow 2
      have ht2 := (htend.comp ht2j1).pow 2
      simpa [Function.comp_def] using ht1.add ht2
    have hle : (1 / 315 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hsum_tend
      (Eventually.of_forall hge_const)
    norm_num at hle
  have hno_prod : ∀ ηstar' : RegularTreeVertex 3 → T.TreeBoundary × ℝ → ℂ,
      RepresentsPseudoDiffOp T o 2 ηstar' B₁adj →
      ¬ RepresentsPseudoDiffOp T o 2 (productSymbol T o 2 σ₁ ηstar') (B₁ ∘L A₁) := by
    intro ηstar' hrep' hprod
    have hzero : pseudoDiffOp T o 2 (productSymbol T o 2 σ₁ ηstar')
        (Finsupp.single (ray 10) (1 : ℂ)) o = 0 := by
      rw [pseudoDiffOp_def]
      have hsym_zero : ∀ p : T.TreeBoundary × ℝ,
          productSymbol T o 2 σ₁ ηstar' o p = 0 := fun p ↦ by
        rw [productSymbol_def, tsum_eq_zero_of_not_summable (hno_summable ηstar' hrep' p),
          mul_zero]
      simp [hsym_zero]
    have hrad0 : T.dist o (ray 10) = rad 0 := by
      dsimp only [ray, rad]; exact T.dist_rayFrom hTree o ω₀ 10
    have hrad_ne (k : ℕ) (hk : k ≠ 0) : T.dist o (ray 10) ≠ rad k := by
      rw [hrad0]; exact hrad_inj.ne hk.symm
    have hA_single : A₁ (finsuppToLp 1 (Finsupp.single (ray 10) (1 : ℂ))) =
        lp.single 1 (vx 0) 1 := by
      ext y
      by_cases hy : y ∈ Set.range vx
      · obtain ⟨k, rfl⟩ := hy
        rw [hA₁_apply]
        simp only [φA, lp.dualEquiv_apply, finsuppToLp_single]
        change (∑' i : RegularTreeVertex 3,
            wA k i * lp.single (E := fun _ ↦ ℂ) 1 (ray 10) 1 i) =
          lp.single (E := fun _ ↦ ℂ) 1 (vx 0) 1 (vx k)
        have hterm : ∀ i : RegularTreeVertex 3,
            wA k i * lp.single (E := fun _ ↦ ℂ) 1 (ray 10) 1 i =
              if i = ray 10 then wA k (ray 10) else 0 := fun i ↦ by
          by_cases hi : i = ray 10
          · subst hi; simp
          · rw [lp.single_apply_ne (E := fun _ ↦ ℂ) 1 (ray 10) 1 hi, mul_zero]; simp [hi]
        simp_rw [hterm, tsum_ite_eq]
        by_cases hk : k = 0
        · subst hk; simp [wA, hrad0, coeffA]
        · simp [wA, hrad_ne k hk, hvx_inj.ne hk]
      · have hne0 : vx 0 ≠ y := fun h ↦ hy ⟨0, h⟩
        rw [hA₁_off _ y hy, lp.single_apply_ne (E := fun _ ↦ ℂ) 1 (vx 0) 1 hne0.symm]
    have hBA_val : (B₁ ∘L A₁) (finsuppToLp 1 (Finsupp.single (ray 10) (1 : ℂ))) o =
        (1 / 2 : ℂ) := by
      rw [ContinuousLinearMap.comp_apply, hA_single, hB₁_single_o (vx 0), hv_vx 0]
      simp [coeffB]
    have hEq := hprod (Finsupp.single (ray 10) (1 : ℂ)) o
    rw [hBA_val, hzero] at hEq
    norm_num at hEq
  exact ⟨A₁, B₁, B₁, A₁, σ₁, η₁, η₁, σ₁, hA₁_nuc, hB₁_nuc, hB₁_nuc, hA₁_nuc,
    hσ₁_int, hη₁_int, hη₁_int, hσ₁_int, hA₁_rep, hB₁_rep, hB₁_rep, hA₁_rep,
    ⟨hηstar_int, hηstar_rep, hno_summable ηstar hηstar_rep, hno_prod ηstar hηstar_rep⟩,
    fun ⟨ηstar', hrep', hprod⟩ ↦ hno_prod ηstar' hrep' hprod,
    ⟨hηstar_int, hηstar_rep, hno_summable ηstar hηstar_rep, hno_prod ηstar hηstar_rep⟩,
    fun ⟨σstar', hrep', hprod⟩ ↦ hno_prod σstar' hrep' hprod⟩

end Papers.arxiv_2111_11685

end
