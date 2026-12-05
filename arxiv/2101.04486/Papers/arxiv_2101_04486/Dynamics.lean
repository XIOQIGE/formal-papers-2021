module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Müller, Yurii Nesterov, and Vladimir Shikhman, "Dynamic pricing under nested logit demand",
arXiv:2101.04486 (arXiv:2101.04486v1), https://arxiv.org/abs/2101.04486.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import Papers.arxiv_2101_04486.PricingProblem

/-!
# Dynamic Pricing Schemes, Convergence Rates, and Source Sharpness Analysis

Formalization of Section 4 of Müller–Nesterov–Shikhman (`arXiv:2101.04486v1`):
constant-stepsize projected-gradient price adjustment (Pricing Scheme 4.2),
global iterate convergence to an equilibrium price together with the $\mathcal{O}(1/t)$ objective
suboptimality bound (Theorem 4.3 and Eq. (4.1)), Nesterov-accelerated FISTA price adjustment with
$\mathcal{O}(1/t^2)$ suboptimality decay (Pricing Scheme 4.4), concrete execution on
`canonicalPricingMarket`, and compiling counterexamples/sharpness bounds documenting the two
discrepancies in `arXiv:2101.04486v1` recorded in `Papers/arxiv-2101.04486/README.md`
(`## Formalization Notes`).

## Main declarations

* `Papers.«arxiv-2101.04486».nonnegOrthantIndicator`: extended-real indicator functional of
  $\mathbb{R}^n_+$ (`0` on `nonnegOrthant n`, `⊤` outside), together with properness, lower
  semicontinuity, epigraph convexity, and exact identification of its proximal operator with
  `projNonnegOrthant`.
* `Papers.«arxiv-2101.04486».PricingMarket.pricingSchemeIter`: projected-gradient pricing scheme
  (Pricing Scheme 4.2),
  $p_{t+1} = [p_t - h \nabla TER(p_t)]_+$.
* `Papers.«arxiv-2101.04486».PricingMarket.tendsto_pricingSchemeIter_equilibrium`,
  `Papers.«arxiv-2101.04486».PricingMarket.ter_pricingSchemeIter_sub_le`,
  `Papers.«arxiv-2101.04486».PricingMarket.convergence_pricingSchemeIter`,
  `Papers.«arxiv-2101.04486».PricingMarket.ter_pricingSchemeIter_inv_smoothnessModulus_sub_le`:
  Theorem 4.3 and Eq. (4.1).
* `Papers.«arxiv-2101.04486».PricingMarket.accelPricingState`,
  `Papers.«arxiv-2101.04486».PricingMarket.accelPricingP`,
  `Papers.«arxiv-2101.04486».PricingMarket.accelPricingQ`,
  `Papers.«arxiv-2101.04486».PricingMarket.accelPricingState_eq_fistaState`,
  `Papers.«arxiv-2101.04486».PricingMarket.accelPricingP_eq_fistaX`,
  `Papers.«arxiv-2101.04486».PricingMarket.accelPricingQ_eq_fistaY`: FISTA-repaired accelerated
  pricing scheme (Pricing Scheme 4.4), $p_{t+1} = [q_t - h \nabla TER(q_t)]_+$,
  $\gamma_{t+1} = (1 + \sqrt{1 + 4\gamma_t^2}) / 2$,
  $q_{t+1} = p_{t+1} + \frac{\gamma_t - 1}{\gamma_{t+1}} (p_{t+1} - p_t)$, and its exact
  identification with `TauCeti.fistaState`, `TauCeti.fistaX`, and `TauCeti.fistaY`.
* `Papers.«arxiv-2101.04486».PricingMarket.ter_accelPricingP_sub_le`,
  `Papers.«arxiv-2101.04486».PricingMarket.ter_accelPricingP_inv_smoothnessModulus_sub_le`:
  $\mathcal{O}(1/t^2)$ Beck–Teboulle convergence rate for the accelerated pricing scheme
  (Pricing Scheme 4.4).
* `Papers.«arxiv-2101.04486».singletonTwoNestModel`,
  `Papers.«arxiv-2101.04486».singletonTwoNestModel_modulus_counterexample`,
  `Papers.«arxiv-2101.04486».singletonTwoNestModel_not_isModulus`: counterexample on genuine
  `NestedLogitModel 2 2` (singleton nests with $\mu_\ell = 1/2$) showing that when every
  $\min_\ell \mu_\ell$-attaining nest has cardinality $1$, $E^\star$ is $1$-strongly convex in
  $\|\cdot\|_1$ and $E$ is $1$-strongly smooth in $\|\cdot\|_\infty$, strictly improving on and
  refuting exact modulus equality for $\beta = 1/2$ and $B = 2$ in Lemma 2.5
  and Corollary 2.6.
* `Papers.«arxiv-2101.04486».PricingMarket.printedAccelPricingP`,
  `Papers.«arxiv-2101.04486».printedAccelMarket_violates_fista_bound`: genuine `PricingMarket 2 1 1`
  witness showing that the literal Step 1 formula $p_{t+1} = [p_t - h \nabla TER(q_t)]_+$ printed
  in Pricing Scheme 4.4 (`main.tex` line 643, with $p_t$ in place of $q_t$)
  violates FISTA's
  $2 \|p_0 - p^\star\|_2^2 / (h (t + 1)^2)$ rate bound at $h = 1 / \hat L$.

## Source correspondence

Read against `main.tex` (`arXiv:2101.04486v1`), Section 4
("Dynamics", lines 556–685):
* Pricing Scheme 4.2 (lines 573–582): `PricingMarket.pricingSchemeIter`.
* Theorem 4.3 (lines 602–606) and
  Eq. (4.1) (lines 609–613):
  `PricingMarket.tendsto_pricingSchemeIter_equilibrium`,
  `PricingMarket.ter_pricingSchemeIter_sub_le`,
  `PricingMarket.convergence_pricingSchemeIter`,
  `PricingMarket.ter_pricingSchemeIter_inv_smoothnessModulus_sub_le`.
* Pricing Scheme 4.4 (lines 641–654, 674):
  `PricingMarket.accelPricingState`, `PricingMarket.accelPricingP`,
  `PricingMarket.accelPricingQ`, `PricingMarket.accelPricingState_eq_fistaState`,
  `PricingMarket.accelPricingP_eq_fistaX`, `PricingMarket.accelPricingQ_eq_fistaY`,
  `PricingMarket.ter_accelPricingP_sub_le`,
  `PricingMarket.ter_accelPricingP_inv_smoothnessModulus_sub_le`,
  `PricingMarket.printedAccelPricingP`, `printedAccelMarket_violates_fista_bound`.

## Source notes

In Pricing Scheme 4.4 (`main.tex` line 643), Step 1 is printed with $p_t$ instead of
$q_t$ ($p_{t+1} = [p_t - h \nabla TER(q_t)]_+$ rather than FISTA's
$p_{t+1} = [q_t - h \nabla TER(q_t)]_+$); `printedAccelMarket_violates_fista_bound` exhibits a
genuine `PricingMarket 2 1 1` satisfying `ProductivityCondition` where the literal formula fails
FISTA's $2 \|p_0 - p^\star\|_2^2 / (h (t + 1)^2)$ bound at $t = 60$, whereas `accelPricingP`
restores $q_t$ and satisfies the bound for all $t \ge 1$. See `Papers/arxiv-2101.04486/README.md`
(`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2101_04486

open Filter Set TauCeti Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Indicator functional of the nonnegative orthant and proximal-projection bridge -/

section NonnegOrthantIndicator

/-- Extended-real indicator functional $\delta_{\mathbb{R}^n_+}(p)$ equal to $0$ on
`nonnegOrthant n` and $\top$ outside. -/
def nonnegOrthantIndicator (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) : EReal := by
  classical exact if p ∈ nonnegOrthant n then 0 else ⊤

/-- Definitional unfolding of `nonnegOrthantIndicator`. -/
theorem nonnegOrthantIndicator_def (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    nonnegOrthantIndicator n p =
      @ite EReal (p ∈ nonnegOrthant n) (Classical.propDecidable _) 0 ⊤ := rfl

/-- On `nonnegOrthant n`, `nonnegOrthantIndicator n p = 0`. -/
@[simp, grind =]
theorem nonnegOrthantIndicator_of_mem {n : ℕ} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ nonnegOrthant n) : nonnegOrthantIndicator n p = 0 := by
  rw [nonnegOrthantIndicator_def]
  split_ifs
  rfl

/-- Outside `nonnegOrthant n`, `nonnegOrthantIndicator n p = ⊤`. -/
@[simp, grind =]
theorem nonnegOrthantIndicator_of_notMem {n : ℕ} {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∉ nonnegOrthant n) : nonnegOrthantIndicator n p = ⊤ := by
  rw [nonnegOrthantIndicator_def]
  split_ifs
  rfl

/-- `nonnegOrthantIndicator n p ≠ ⊤` iff `p ∈ nonnegOrthant n`. -/
@[simp, grind =]
theorem nonnegOrthantIndicator_ne_top_iff {n : ℕ} {p : EuclideanSpace ℝ (Fin n)} :
    nonnegOrthantIndicator n p ≠ ⊤ ↔ p ∈ nonnegOrthant n := by
  by_cases hp : p ∈ nonnegOrthant n <;> simp [hp]

/-- Real value `(nonnegOrthantIndicator n p).toReal` vanishes identically (since `0.toReal = 0` and
`⊤.toReal = 0`). -/
@[simp, grind =]
theorem toReal_nonnegOrthantIndicator (n : ℕ) (p : EuclideanSpace ℝ (Fin n)) :
    (nonnegOrthantIndicator n p).toReal = 0 := by
  by_cases hp : p ∈ nonnegOrthant n <;> simp [hp]

/-- Consequently `compositeObj f (nonnegOrthantIndicator n) p = f p` for every `f` and `p`. -/
@[simp, grind =]
theorem compositeObj_nonnegOrthantIndicator (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    compositeObj f (nonnegOrthantIndicator n) p = f p := by
  simp [compositeObj_def]

/-- `nonnegOrthantIndicator n` is proper (`IsProper`). -/
theorem isProper_nonnegOrthantIndicator (n : ℕ) : IsProper (nonnegOrthantIndicator n) :=
  isProper_iff.mpr ⟨fun p ↦ by by_cases hp : p ∈ nonnegOrthant n <;> simp [hp],
    0, by simp [zero_mem_nonnegOrthant n]⟩

/-- `nonnegOrthantIndicator n` is lower semicontinuous because `nonnegOrthant n` is closed. -/
theorem lowerSemicontinuous_nonnegOrthantIndicator (n : ℕ) :
    LowerSemicontinuous (nonnegOrthantIndicator n) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  by_cases hy_top : y = ⊤
  · subst hy_top
    have huniv : nonnegOrthantIndicator n ⁻¹' Set.Iic ⊤ = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ Set.mem_preimage.mpr (Set.mem_Iic.mpr le_top)
    rw [huniv]
    exact isClosed_univ
  · by_cases hy_nonneg : (0 : EReal) ≤ y
    · have heq : nonnegOrthantIndicator n ⁻¹' Set.Iic y = nonnegOrthant n := by
        ext p
        simp only [mem_preimage, mem_Iic]
        by_cases hp : p ∈ nonnegOrthant n
        · simp [hp, hy_nonneg]
        · simp [hp, top_le_iff, hy_top]
      rw [heq]
      exact isClosed_nonnegOrthant n
    · push Not at hy_nonneg
      have hemp : nonnegOrthantIndicator n ⁻¹' Set.Iic y = ∅ := by
        ext p
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        by_cases hp : p ∈ nonnegOrthant n
        · simpa [hp] using hy_nonneg
        · rw [nonnegOrthantIndicator_of_notMem hp]
          exact lt_of_lt_of_le hy_nonneg le_top
      rw [hemp]
      exact isClosed_empty

/-- The epigraph `{q : E × ℝ | nonnegOrthantIndicator n q.1 ≤ q.2}` is convex. -/
theorem convex_epigraph_nonnegOrthantIndicator (n : ℕ) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin n) × ℝ | nonnegOrthantIndicator n q.1 ≤ (q.2 : EReal)} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx₁ hx₂ ⊢
  have hm₁ : x₁ ∈ nonnegOrthant n := by
    by_contra h1
    rw [nonnegOrthantIndicator_of_notMem h1, top_le_iff] at hx₁
    exact EReal.coe_ne_top r₁ hx₁
  have hm₂ : x₂ ∈ nonnegOrthant n := by
    by_contra h2
    rw [nonnegOrthantIndicator_of_notMem h2, top_le_iff] at hx₂
    exact EReal.coe_ne_top r₂ hx₂
  rw [nonnegOrthantIndicator_of_mem hm₁] at hx₁
  rw [nonnegOrthantIndicator_of_mem hm₂] at hx₂
  have hr₁ : 0 ≤ r₁ := EReal.coe_nonneg.mp hx₁
  have hr₂ : 0 ≤ r₂ := EReal.coe_nonneg.mp hx₂
  have hm : a • x₁ + b • x₂ ∈ nonnegOrthant n :=
    (convex_nonnegOrthant n) hm₁ hm₂ ha hb hab
  change nonnegOrthantIndicator n (a • x₁ + b • x₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
  rw [nonnegOrthantIndicator_of_mem hm, EReal.coe_nonneg]
  positivity

/-- For every positive step `0 < τ`, the Hilbert proximal operator of `nonnegOrthantIndicator n`
coincides with Euclidean projection `projNonnegOrthant` onto $\mathbb{R}^n_+$. -/
@[simp, grind =]
theorem proximalMap_nonnegOrthantIndicator (n : ℕ) {τ : ℝ≥0} (hτ : 0 < τ)
    (z : EuclideanSpace ℝ (Fin n)) :
    proximalMap (nonnegOrthantIndicator n) τ z = projNonnegOrthant z := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ
  have hex := existsUnique_mem_moreauYosidaResolvent (isProper_nonnegOrthantIndicator n)
    (convex_epigraph_nonnegOrthantIndicator n)
    (lowerSemicontinuous_nonnegOrthantIndicator n) hτ z
  have hprox_mem : proximalMap (nonnegOrthantIndicator n) τ z ∈
      moreauYosidaResolvent (nonnegOrthantIndicator n) τ z :=
    proximalMap_mem_of_nonempty ⟨hex.choose, hex.choose_spec.1⟩
  have hproj_orth : projNonnegOrthant z ∈ nonnegOrthant n :=
    (isConvexProj_nonnegOrthant n).mem z
  have hproj_mem : projNonnegOrthant z ∈
      moreauYosidaResolvent (nonnegOrthantIndicator n) τ z := by
    rw [mem_moreauYosidaResolvent_iff_mem_subdifferential (isProper_nonnegOrthantIndicator n)
      (convex_epigraph_nonnegOrthantIndicator n) hτ, mem_subdifferential_iff]
    refine ⟨by simp [hproj_orth], by simp [hproj_orth], fun y ↦ ?_⟩
    by_cases hy : y ∈ nonnegOrthant n
    · rw [nonnegOrthantIndicator_of_mem hproj_orth,
        nonnegOrthantIndicator_of_mem hy, zero_add]
      rw [innerₗ_apply_apply, real_inner_smul_right]
      have hvar := (isConvexProj_nonnegOrthant n).inner_nonpos z hy
      rw [real_inner_comm] at hvar
      have hmul : (τ : ℝ)⁻¹ * ⟪y - projNonnegOrthant z, z - projNonnegOrthant z⟫ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hτ_pos.le) hvar
      exact EReal.coe_nonpos.mpr hmul
    · rw [nonnegOrthantIndicator_of_notMem hy]
      exact le_top
  exact hex.unique hprox_mem hproj_mem

/-- For `0 < γ`, `proxGradStep g (nonnegOrthantIndicator n) γ x` coincides with
`projGradStep projNonnegOrthant g (γ : ℝ) x`. -/
theorem proxGradStep_nonnegOrthantIndicator (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {γ : ℝ≥0} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    proxGradStep g (nonnegOrthantIndicator n) γ x =
      projGradStep projNonnegOrthant g (γ : ℝ) x := by
  rw [proxGradStep_def, proximalMap_nonnegOrthantIndicator n hγ, projGradStep_def]

/-- For `0 < γ`, `proxGradIter g (nonnegOrthantIndicator n) γ x₀ t` coincides with the projected
gradient iterates `(projGradStep projNonnegOrthant g (γ : ℝ))^[t] x₀`. -/
theorem proxGradIter_nonnegOrthantIndicator (n : ℕ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {γ : ℝ≥0} (hγ : 0 < γ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    proxGradIter g (nonnegOrthantIndicator n) γ x₀ t =
      (projGradStep projNonnegOrthant g (γ : ℝ))^[t] x₀ := by
  rw [proxGradIter_eq_iterate]
  have hfn : proxGradStep g (nonnegOrthantIndicator n) γ =
      projGradStep projNonnegOrthant g (γ : ℝ) :=
    funext (proxGradStep_nonnegOrthantIndicator n g hγ)
  rw [hfn]

end NonnegOrthantIndicator

/-! ### Projected-gradient and FISTA-accelerated pricing schemes -/

namespace PricingMarket

variable {n J K : ℕ} (Mkt : PricingMarket n J K)

/-- **Projected-gradient pricing scheme (Pricing Scheme 4.2)**: constant-stepsize update
$p_{t+1} = [p_t - h (\sum_k y_k(p_t) - \sum_j \mathcal{N}_j x_j(p_t))]_+$ starting from $p_0$. -/
def pricingSchemeIter (h : ℝ) (p₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (projGradStep projNonnegOrthant Mkt.terGrad h)^[t] p₀

/-- Definitional unfolding of `PricingMarket.pricingSchemeIter`. -/
theorem pricingSchemeIter_def (h : ℝ) (p₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    Mkt.pricingSchemeIter h p₀ t = (projGradStep projNonnegOrthant Mkt.terGrad h)^[t] p₀ := rfl

/-- Initial price `Mkt.pricingSchemeIter h p₀ 0 = p₀`. -/
@[simp, grind =]
theorem pricingSchemeIter_zero (h : ℝ) (p₀ : EuclideanSpace ℝ (Fin n)) :
    Mkt.pricingSchemeIter h p₀ 0 = p₀ := rfl

/-- One-step update rule of `PricingMarket.pricingSchemeIter`:
$p_{t+1} = [p_t - h \cdot \nabla TER(p_t)]_+$. -/
@[simp, grind =]
theorem pricingSchemeIter_succ (h : ℝ) (p₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    Mkt.pricingSchemeIter h p₀ (t + 1) =
      projNonnegOrthant (Mkt.pricingSchemeIter h p₀ t -
        h • Mkt.terGrad (Mkt.pricingSchemeIter h p₀ t)) := by
  rw [pricingSchemeIter_def, Function.iterate_succ_apply', projGradStep_def, pricingSchemeIter_def]

/-- Nonnegativity of all iterates $p_t \in \mathbb{R}^n_+$ for $t \ge 1$ (and for $t = 0$ when
$p_0 \in \mathbb{R}^n_+$). -/
theorem pricingSchemeIter_mem_nonnegOrthant (h : ℝ) {p₀ : EuclideanSpace ℝ (Fin n)}
    (hp₀ : p₀ ∈ nonnegOrthant n) (t : ℕ) :
    Mkt.pricingSchemeIter h p₀ t ∈ nonnegOrthant n := by
  cases t with
  | zero => exact hp₀
  | succ m =>
    rw [pricingSchemeIter_succ]
    exact (isConvexProj_nonnegOrthant n).mem _

/-- **Global iterate convergence of `pricingSchemeIter` (Theorem 4.3)**:
under the productivity condition and for any positive stepsize
$0 < h \le 1 / \hat L$, the sequence $(p_t)_{t \ge 0}$ generated by `pricingSchemeIter` from any
initial price vector $p_0 \in \mathbb{R}^n$ converges to an equilibrium price $p^\star$. -/
theorem tendsto_pricingSchemeIter_equilibrium (hprod : Mkt.ProductivityCondition)
    {h : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ 1 / Mkt.smoothnessModulus)
    (p₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ pStar, Mkt.IsEquilibriumPrice pStar ∧
      Tendsto (Mkt.pricingSchemeIter h p₀) atTop (𝓝 pStar) := by
  let L : ℝ := if 0 < Mkt.smoothnessModulus then Mkt.smoothnessModulus else 1
  have hL : 0 < L := by
    dsimp [L]; split_ifs with hpos
    · exact hpos
    · exact zero_lt_one
  have hLipL : HasLipschitzGrad L Mkt.ter Mkt.terGrad := by
    dsimp [L]; split_ifs with hpos
    · exact Mkt.hasLipschitzGrad_ter
    · have h0 : Mkt.smoothnessModulus ≤ 0 := not_lt.mp hpos
      refine ⟨zero_le_one, Mkt.hasLipschitzGrad_ter.hasFDerivAt, fun p q ↦ ?_⟩
      exact (Mkt.hasLipschitzGrad_ter.lipschitz p q).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hh_lt : h < 2 / L := by
    dsimp [L]; split_ifs with hpos
    · calc h ≤ 1 / Mkt.smoothnessModulus := hh_le
        _ < 2 / Mkt.smoothnessModulus := div_lt_div_of_pos_right one_lt_two hpos
    · have h0 : Mkt.smoothnessModulus = 0 :=
        le_antisymm (not_lt.mp hpos) Mkt.smoothnessModulus_nonneg
      rw [h0, div_zero] at hh_le
      linarith
  obtain ⟨pStar, hp_orth, hp_min, htend⟩ :=
    exists_isMinOn_and_tendsto_projGradIter (convex_nonnegOrthant n)
      (isConvexProj_nonnegOrthant n) hL Mkt.convexOn_ter hLipL hh_pos hh_lt
      (Mkt.exists_minimizer_ter hprod) p₀
  exact ⟨pStar, (Mkt.isMinOn_ter_iff_isEquilibriumPrice pStar).mp ⟨hp_orth, hp_min⟩, htend⟩

/-- **$\mathcal{O}(1/t)$ objective convergence rate of projected-gradient pricing
(Theorem 4.3)**: for any $0 < h \le 1 / \hat L$, any
initial vector $p_0 \in \mathbb{R}^n$, any nonnegative reference price $p^\star \in \mathbb{R}^n_+$
(in particular any equilibrium price), and every $t \ge 1$,
$$TER(p_t) - TER(p^\star) \le \frac{\|p_0 - p^\star\|_2^2}{2 t h}.$$ -/
theorem ter_pricingSchemeIter_sub_le {h : ℝ} (hh_pos : 0 < h)
    (hh_le : h ≤ 1 / Mkt.smoothnessModulus) (p₀ : EuclideanSpace ℝ (Fin n))
    {pStar : EuclideanSpace ℝ (Fin n)} (hpStar : pStar ∈ nonnegOrthant n)
    {t : ℕ} (ht : 1 ≤ t) :
    Mkt.ter (Mkt.pricingSchemeIter h p₀ t) - Mkt.ter pStar ≤
      ‖p₀ - pStar‖ ^ 2 / (2 * (t : ℝ) * h) := by
  let γ : ℝ≥0 := ⟨h, hh_pos.le⟩
  have hγ : 0 < γ := hh_pos
  have hγL : (γ : ℝ) * Mkt.smoothnessModulus ≤ 1 := by
    by_cases hpos : 0 < Mkt.smoothnessModulus
    · exact (le_div_iff₀ hpos).mp hh_le
    · have h0 : Mkt.smoothnessModulus = 0 :=
        le_antisymm (not_lt.mp hpos) Mkt.smoothnessModulus_nonneg
      simp [h0]
  have hsmooth : ∀ x y : EuclideanSpace ℝ (Fin n),
      Mkt.ter y ≤ Mkt.ter x + ⟪Mkt.terGrad x, y - x⟫ +
        Mkt.smoothnessModulus / 2 * ‖y - x‖ ^ 2 :=
    fun x y ↦ Mkt.hasLipschitzGrad_ter.apply_le_add_inner_add_div_norm_sq x y
  have hf_conv : ∀ x z : EuclideanSpace ℝ (Fin n),
      Mkt.ter x + ⟪Mkt.terGrad x, z - x⟫ ≤ Mkt.ter z :=
    fun x z ↦ Mkt.convexOn_ter.add_inner_le_of_hasFDerivAt
      (Mkt.hasLipschitzGrad_ter.hasFDerivAt x) z
  have hpStar_dom : nonnegOrthantIndicator n pStar ≠ ⊤ :=
    nonnegOrthantIndicator_ne_top_iff.mpr hpStar
  have hrate := compositeObj_proxGradIter_sub_le (isProper_nonnegOrthantIndicator n)
    (lowerSemicontinuous_nonnegOrthantIndicator n) (convex_epigraph_nonnegOrthantIndicator n)
    hγ hsmooth hf_conv hγL p₀ hpStar_dom ht
  rw [compositeObj_nonnegOrthantIndicator, compositeObj_nonnegOrthantIndicator,
    proxGradIter_nonnegOrthantIndicator n Mkt.terGrad hγ, show (γ : ℝ) = h from rfl,
    ← pricingSchemeIter_def] at hrate
  exact hrate.trans_eq (by ring)

/-- **Joint convergence and $\mathcal{O}(1/t)$ rate of projected-gradient pricing
(Theorem 4.3)**: under the productivity condition and for any stepsize
$0 < h \le 1 / \hat L$, there exists an equilibrium price $p^\star$ such that the iterates
$(p_t)_{t \ge 0}$ generated by `pricingSchemeIter` converge to $p^\star$ and satisfy
$TER(p_t) - TER(p^\star) \le \frac{\|p_0 - p^\star\|_2^2}{2 t h}$ for all $t \ge 1$. -/
theorem convergence_pricingSchemeIter (hprod : Mkt.ProductivityCondition)
    {h : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ 1 / Mkt.smoothnessModulus)
    (p₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ pStar, Mkt.IsEquilibriumPrice pStar ∧
      Tendsto (Mkt.pricingSchemeIter h p₀) atTop (𝓝 pStar) ∧
      ∀ {t : ℕ}, 1 ≤ t →
        Mkt.ter (Mkt.pricingSchemeIter h p₀ t) - Mkt.ter pStar ≤
          ‖p₀ - pStar‖ ^ 2 / (2 * (t : ℝ) * h) := by
  obtain ⟨pStar, heq, htend⟩ := Mkt.tendsto_pricingSchemeIter_equilibrium hprod hh_pos hh_le p₀
  exact ⟨pStar, heq, htend,
    fun {t} ht ↦ Mkt.ter_pricingSchemeIter_sub_le hh_pos hh_le p₀ heq.1 ht⟩

/-- **Upper bound with maximal inverse-smoothness stepsize $h = 1 / \hat L$
(Eq. (4.1))**: when $\hat L > 0$ (which holds whenever
$J > 0$ or $K > 0$) and $h = 1 / \hat L$, for every $p^\star \in \mathbb{R}^n_+$ and $t \ge 1$,
$$TER(p_t) - TER(p^\star) \le \frac{\hat L \cdot \|p_0 - p^\star\|_2^2}{2 t}.$$ -/
theorem ter_pricingSchemeIter_inv_smoothnessModulus_sub_le
    (hJK : 0 < J ∨ 0 < K) (p₀ : EuclideanSpace ℝ (Fin n))
    {pStar : EuclideanSpace ℝ (Fin n)} (hpStar : pStar ∈ nonnegOrthant n)
    {t : ℕ} (ht : 1 ≤ t) :
    Mkt.ter (Mkt.pricingSchemeIter (1 / Mkt.smoothnessModulus) p₀ t) - Mkt.ter pStar ≤
      Mkt.smoothnessModulus * ‖p₀ - pStar‖ ^ 2 / (2 * (t : ℝ)) := by
  have hL_pos : 0 < Mkt.smoothnessModulus := Mkt.smoothnessModulus_pos hJK
  have hh_pos : 0 < 1 / Mkt.smoothnessModulus := one_div_pos.mpr hL_pos
  refine (Mkt.ter_pricingSchemeIter_sub_le hh_pos le_rfl p₀ hpStar ht).trans_eq ?_
  have hL_ne : Mkt.smoothnessModulus ≠ 0 := hL_pos.ne'
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp ht)
  field_simp

/-- Coupled state `(p_t, q_t)` of the FISTA-accelerated pricing scheme
(Pricing Scheme 4.4 with standard FISTA Step 1 $p_{t+1} = [q_t - h \nabla TER(q_t)]_+$),
using Nesterov's momentum sequence $\gamma_0 = 1$,
$\gamma_{t+1} = (1 + \sqrt{1 + 4 \gamma_t^2}) / 2$. -/
def accelPricingState (Mkt : PricingMarket n J K) (h : ℝ) (p₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (p₀, p₀)
  | t + 1 =>
    let pq := accelPricingState Mkt h p₀ t
    let pNext := projNonnegOrthant (pq.2 - h • Mkt.terGrad pq.2)
    let qNext := pNext +
      ((nesterovWeight t - 1) / nesterovWeight (t + 1)) • (pNext - pq.1)
    (pNext, qNext)

/-- Primal price sequence $p_t$ of the FISTA pricing scheme (Pricing Scheme 4.4). -/
def accelPricingP (h : ℝ) (p₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (Mkt.accelPricingState h p₀ t).1

/-- Extrapolated price sequence $q_t$ of FISTA pricing (Pricing Scheme 4.4). -/
def accelPricingQ (h : ℝ) (p₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (Mkt.accelPricingState h p₀ t).2

/-- Definitional unfolding of `PricingMarket.accelPricingP`. -/
theorem accelPricingP_def (h : ℝ) (p₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    Mkt.accelPricingP h p₀ t = (Mkt.accelPricingState h p₀ t).1 := rfl

/-- Definitional unfolding of `PricingMarket.accelPricingQ`. -/
theorem accelPricingQ_def (h : ℝ) (p₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    Mkt.accelPricingQ h p₀ t = (Mkt.accelPricingState h p₀ t).2 := rfl

/-- Initial primal iterate `accelPricingP h p₀ 0 = p₀`. -/
@[simp, grind =]
theorem accelPricingP_zero (h : ℝ) (p₀ : EuclideanSpace ℝ (Fin n)) :
    Mkt.accelPricingP h p₀ 0 = p₀ := rfl

/-- Initial extrapolated iterate `accelPricingQ h p₀ 0 = p₀`. -/
@[simp, grind =]
theorem accelPricingQ_zero (h : ℝ) (p₀ : EuclideanSpace ℝ (Fin n)) :
    Mkt.accelPricingQ h p₀ 0 = p₀ := rfl

/-- Primal update step of `accelPricingP`: $p_{t+1} = [q_t - h \nabla TER(q_t)]_+$. -/
@[simp, grind =]
theorem accelPricingP_succ (h : ℝ) (p₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    Mkt.accelPricingP h p₀ (t + 1) =
      projNonnegOrthant (Mkt.accelPricingQ h p₀ t - h • Mkt.terGrad (Mkt.accelPricingQ h p₀ t)) :=
  rfl

/-- Momentum extrapolation step of `accelPricingQ`:
$q_{t+1} = p_{t+1} + \frac{\gamma_t - 1}{\gamma_{t+1}} (p_{t+1} - p_t)$. -/
@[simp, grind =]
theorem accelPricingQ_succ (h : ℝ) (p₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    Mkt.accelPricingQ h p₀ (t + 1) =
      Mkt.accelPricingP h p₀ (t + 1) +
        ((nesterovWeight t - 1) / nesterovWeight (t + 1)) •
          (Mkt.accelPricingP h p₀ (t + 1) - Mkt.accelPricingP h p₀ t) := rfl

/-- Exact identification of the coupled FISTA pricing state `accelPricingState` with
`TauCeti.fistaState` applied to `(Mkt.terGrad, nonnegOrthantIndicator n, ⟨h, hh_pos.le⟩)` and
`nesterovWeight`. -/
theorem accelPricingState_eq_fistaState {h : ℝ} (hh_pos : 0 < h)
    (p₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    Mkt.accelPricingState h p₀ t =
      fistaState Mkt.terGrad (nonnegOrthantIndicator n) (⟨h, hh_pos.le⟩ : ℝ≥0)
        nesterovWeight p₀ t := by
  let γ : ℝ≥0 := ⟨h, hh_pos.le⟩
  have hγ : 0 < γ := hh_pos
  induction t with
  | zero =>
    change Mkt.accelPricingState h p₀ 0 =
      fistaState Mkt.terGrad (nonnegOrthantIndicator n) γ nesterovWeight p₀ 0
    rw [fistaState_zero]
    rfl
  | succ m ih =>
    change Mkt.accelPricingState h p₀ (m + 1) =
      fistaState Mkt.terGrad (nonnegOrthantIndicator n) γ nesterovWeight p₀ (m + 1)
    rw [fistaState_succ]
    change (projNonnegOrthant ((Mkt.accelPricingState h p₀ m).2 -
        h • Mkt.terGrad (Mkt.accelPricingState h p₀ m).2),
      projNonnegOrthant ((Mkt.accelPricingState h p₀ m).2 -
        h • Mkt.terGrad (Mkt.accelPricingState h p₀ m).2) +
        ((nesterovWeight m - 1) / nesterovWeight (m + 1)) •
          (projNonnegOrthant ((Mkt.accelPricingState h p₀ m).2 -
            h • Mkt.terGrad (Mkt.accelPricingState h p₀ m).2) -
          (Mkt.accelPricingState h p₀ m).1)) = _
    rw [ih, proxGradStep_nonnegOrthantIndicator n Mkt.terGrad hγ, projGradStep_def]
    rfl

/-- Exact identification of `accelPricingP` with `TauCeti.fistaX`. -/
theorem accelPricingP_eq_fistaX {h : ℝ} (hh_pos : 0 < h)
    (p₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    Mkt.accelPricingP h p₀ t =
      fistaX Mkt.terGrad (nonnegOrthantIndicator n) (⟨h, hh_pos.le⟩ : ℝ≥0)
        nesterovWeight p₀ t := by
  let γ : ℝ≥0 := ⟨h, hh_pos.le⟩
  change Mkt.accelPricingP h p₀ t =
    fistaX Mkt.terGrad (nonnegOrthantIndicator n) γ nesterovWeight p₀ t
  rw [accelPricingP_def, fistaX_def, Mkt.accelPricingState_eq_fistaState hh_pos p₀ t]

/-- Exact identification of `accelPricingQ` with `TauCeti.fistaY`. -/
theorem accelPricingQ_eq_fistaY {h : ℝ} (hh_pos : 0 < h)
    (p₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    Mkt.accelPricingQ h p₀ t =
      fistaY Mkt.terGrad (nonnegOrthantIndicator n) (⟨h, hh_pos.le⟩ : ℝ≥0)
        nesterovWeight p₀ t := by
  let γ : ℝ≥0 := ⟨h, hh_pos.le⟩
  change Mkt.accelPricingQ h p₀ t =
    fistaY Mkt.terGrad (nonnegOrthantIndicator n) γ nesterovWeight p₀ t
  rw [accelPricingQ_def, fistaY_def, Mkt.accelPricingState_eq_fistaState hh_pos p₀ t]

/-- Nonnegativity of all FISTA primal price iterates $p_t \in \mathbb{R}^n_+$ for $t \ge 0$ when
$p_0 \in \mathbb{R}^n_+$. -/
theorem accelPricingP_mem_nonnegOrthant (h : ℝ) {p₀ : EuclideanSpace ℝ (Fin n)}
    (hp₀ : p₀ ∈ nonnegOrthant n) (t : ℕ) :
    Mkt.accelPricingP h p₀ t ∈ nonnegOrthant n := by
  cases t with
  | zero => exact hp₀
  | succ m =>
    rw [accelPricingP_succ]
    exact (isConvexProj_nonnegOrthant n).mem _

/-- `(accelPricingP, accelPricingQ, nesterovWeight)` forms an `IsAcceleratedProxGradSeq` for
`(Mkt.terGrad, nonnegOrthantIndicator n, ⟨h, hh_pos.le⟩)`. -/
theorem isAcceleratedProxGradSeq_accelPricing {h : ℝ} (hh_pos : 0 < h)
    (p₀ : EuclideanSpace ℝ (Fin n)) :
    IsAcceleratedProxGradSeq Mkt.terGrad (nonnegOrthantIndicator n) ⟨h, hh_pos.le⟩
      (Mkt.accelPricingP h p₀) (Mkt.accelPricingQ h p₀) nesterovWeight := by
  let γ : ℝ≥0 := ⟨h, hh_pos.le⟩
  have hγ : 0 < γ := hh_pos
  refine ⟨rfl, isNesterovWeightSeq_nesterovWeight, fun t ↦ ⟨?_, rfl⟩⟩
  rw [accelPricingP_succ, proxGradStep_nonnegOrthantIndicator n Mkt.terGrad hγ, projGradStep_def]
  rfl

/-- **$\mathcal{O}(1/t^2)$ Beck–Teboulle convergence rate of `accelPricingP`
(Pricing Scheme 4.4)**: for any $0 < h \le 1 / \hat L$, any initial price vector
$p_0 \in \mathbb{R}^n$, any nonnegative reference price $p^\star \in \mathbb{R}^n_+$ (in particular
any equilibrium price), and every $t \ge 1$,
$$TER(p_t) - TER(p^\star) \le \frac{2 \|p_0 - p^\star\|_2^2}{h (t + 1)^2}.$$ -/
theorem ter_accelPricingP_sub_le {h : ℝ} (hh_pos : 0 < h)
    (hh_le : h ≤ 1 / Mkt.smoothnessModulus) (p₀ : EuclideanSpace ℝ (Fin n))
    {pStar : EuclideanSpace ℝ (Fin n)} (hpStar : pStar ∈ nonnegOrthant n)
    {t : ℕ} (ht : 1 ≤ t) :
    Mkt.ter (Mkt.accelPricingP h p₀ t) - Mkt.ter pStar ≤
      2 * ‖p₀ - pStar‖ ^ 2 / (h * ((t : ℝ) + 1) ^ 2) := by
  let γ : ℝ≥0 := ⟨h, hh_pos.le⟩
  have hγ : 0 < γ := hh_pos
  have hγL : (γ : ℝ) * Mkt.smoothnessModulus ≤ 1 := by
    by_cases hpos : 0 < Mkt.smoothnessModulus
    · exact (le_div_iff₀ hpos).mp hh_le
    · have h0 : Mkt.smoothnessModulus = 0 :=
        le_antisymm (not_lt.mp hpos) Mkt.smoothnessModulus_nonneg
      simp [h0]
  have hsmooth : ∀ w y : EuclideanSpace ℝ (Fin n),
      Mkt.ter w ≤ Mkt.ter y + ⟪Mkt.terGrad y, w - y⟫ +
        Mkt.smoothnessModulus / 2 * ‖w - y‖ ^ 2 :=
    fun w y ↦ Mkt.hasLipschitzGrad_ter.apply_le_add_inner_add_div_norm_sq y w
  have hf_conv : ∀ y z : EuclideanSpace ℝ (Fin n),
      Mkt.ter y + ⟪Mkt.terGrad y, z - y⟫ ≤ Mkt.ter z :=
    fun y z ↦ Mkt.convexOn_ter.add_inner_le_of_hasFDerivAt
      (Mkt.hasLipschitzGrad_ter.hasFDerivAt y) z
  have hpStar_dom : nonnegOrthantIndicator n pStar ≠ ⊤ :=
    nonnegOrthantIndicator_ne_top_iff.mpr hpStar
  have hrate := compositeObj_sub_le_of_isAcceleratedProxGradSeq_nesterovWeight
    (isProper_nonnegOrthantIndicator n) (lowerSemicontinuous_nonnegOrthantIndicator n)
    (convex_epigraph_nonnegOrthantIndicator n) hγ hsmooth hf_conv hγL
    (Mkt.isAcceleratedProxGradSeq_accelPricing hh_pos p₀) hpStar_dom ht
  rw [compositeObj_nonnegOrthantIndicator, compositeObj_nonnegOrthantIndicator,
    accelPricingP_zero, show (γ : ℝ) = h from rfl] at hrate
  exact hrate

/-- **$\mathcal{O}(1/t^2)$ FISTA upper bound at maximal stepsize $h = 1 / \hat L$**:
when $\hat L > 0$ and $h = 1 / \hat L$, for every $p^\star \in \mathbb{R}^n_+$ and $t \ge 1$,
$$TER(p_t) - TER(p^\star) \le \frac{2 \hat L \cdot \|p_0 - p^\star\|_2^2}{(t + 1)^2}.$$ -/
theorem ter_accelPricingP_inv_smoothnessModulus_sub_le
    (hJK : 0 < J ∨ 0 < K) (p₀ : EuclideanSpace ℝ (Fin n))
    {pStar : EuclideanSpace ℝ (Fin n)} (hpStar : pStar ∈ nonnegOrthant n)
    {t : ℕ} (ht : 1 ≤ t) :
    Mkt.ter (Mkt.accelPricingP (1 / Mkt.smoothnessModulus) p₀ t) - Mkt.ter pStar ≤
      2 * Mkt.smoothnessModulus * ‖p₀ - pStar‖ ^ 2 / ((t : ℝ) + 1) ^ 2 := by
  have hL_pos : 0 < Mkt.smoothnessModulus := Mkt.smoothnessModulus_pos hJK
  have hh_pos : 0 < 1 / Mkt.smoothnessModulus := one_div_pos.mpr hL_pos
  refine (Mkt.ter_accelPricingP_sub_le hh_pos le_rfl p₀ hpStar ht).trans_eq ?_
  have hL_ne : Mkt.smoothnessModulus ≠ 0 := hL_pos.ne'
  have ht_ne : ((t : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  field_simp

/-- Literal recursion printed in Pricing Scheme 4.4 (`main.tex` line 643), where Step 1
writes
$p_{t+1} = [p_t - h \nabla TER(q_t)]_+$ with $p_t$ in place of $q_t$. -/
def printedAccelPricingState (Mkt : PricingMarket n J K) (h : ℝ) (p₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (p₀, p₀)
  | t + 1 =>
    let pq := printedAccelPricingState Mkt h p₀ t
    let pNext := projNonnegOrthant (pq.1 - h • Mkt.terGrad pq.2)
    let qNext := pNext +
      ((nesterovWeight t - 1) / nesterovWeight (t + 1)) • (pNext - pq.1)
    (pNext, qNext)

/-- Primal sequence $p_t$ of the literal printed recursion in Pricing Scheme 4.4. -/
def printedAccelPricingP (h : ℝ) (p₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (Mkt.printedAccelPricingState h p₀ t).1

/-- Extrapolated sequence $q_t$ of the literal printed recursion in Pricing Scheme 4.4. -/
def printedAccelPricingQ (h : ℝ) (p₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (Mkt.printedAccelPricingState h p₀ t).2

/-- Initial literal iterate `printedAccelPricingP h p₀ 0 = p₀`. -/
@[simp, grind =]
theorem printedAccelPricingP_zero (h : ℝ) (p₀ : EuclideanSpace ℝ (Fin n)) :
    Mkt.printedAccelPricingP h p₀ 0 = p₀ := rfl

/-- Step 1 of the literal printed recursion:
$p_{t+1} = [p_t - h \nabla TER(q_t)]_+$. -/
@[simp, grind =]
theorem printedAccelPricingP_succ (h : ℝ) (p₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    Mkt.printedAccelPricingP h p₀ (t + 1) =
      projNonnegOrthant (Mkt.printedAccelPricingP h p₀ t -
        h • Mkt.terGrad (Mkt.printedAccelPricingQ h p₀ t)) := rfl

end PricingMarket

/-! ### Joint witness on `canonicalPricingMarket` -/

section CanonicalDynamicsWitness

/-- Joint execution of `pricingSchemeIter` and `accelPricingP` on the 3-product,
2-consumer-type, 2-supplier `canonicalPricingMarket` at maximal stepsize $h = 2/23$:
`(p_t)` converges globally to an equilibrium price $p^\star$, and both the $\mathcal{O}(1/t)$ bound
$\frac{23 \|p_0 - p^\star\|_2^2}{4 t}$ and the $\mathcal{O}(1/t^2)$ bound
$\frac{23 \|p_0 - p^\star\|_2^2}{(t + 1)^2}$ hold for all $t \ge 1$. -/
theorem canonicalPricingMarket_dynamics :
    (∃ pStar, canonicalPricingMarket.IsEquilibriumPrice pStar ∧
      Tendsto (canonicalPricingMarket.pricingSchemeIter (2 / 23) 0) atTop (𝓝 pStar)) ∧
    ∀ pStar, canonicalPricingMarket.IsEquilibriumPrice pStar → ∀ t : ℕ, 1 ≤ t →
      canonicalPricingMarket.ter (canonicalPricingMarket.pricingSchemeIter (2 / 23) 0 t) -
          canonicalPricingMarket.ter pStar ≤
        (23 / 4) * ‖pStar‖ ^ 2 / (t : ℝ) ∧
      canonicalPricingMarket.ter (canonicalPricingMarket.accelPricingP (2 / 23) 0 t) -
          canonicalPricingMarket.ter pStar ≤
        23 * ‖pStar‖ ^ 2 / ((t : ℝ) + 1) ^ 2 := by
  obtain ⟨hprod, _, hmod⟩ := canonicalPricingMarket_properties
  have hh_eq : (2 / 23 : ℝ) = 1 / canonicalPricingMarket.smoothnessModulus := by
    rw [hmod]; norm_num
  have hh_pos : (0 : ℝ) < 2 / 23 := by norm_num
  have hh_le : (2 / 23 : ℝ) ≤ 1 / canonicalPricingMarket.smoothnessModulus := hh_eq.le
  refine ⟨canonicalPricingMarket.tendsto_pricingSchemeIter_equilibrium hprod hh_pos hh_le 0,
    fun pStar heq t ht ↦ ?_⟩
  have hp_orth : pStar ∈ nonnegOrthant 3 := heq.1
  have h1 := canonicalPricingMarket.ter_pricingSchemeIter_inv_smoothnessModulus_sub_le
    (Or.inl two_pos) 0 hp_orth ht
  have h2 := canonicalPricingMarket.ter_accelPricingP_inv_smoothnessModulus_sub_le
    (Or.inl two_pos) 0 hp_orth ht
  rw [← hh_eq, hmod, zero_sub, norm_neg] at h1 h2
  refine ⟨h1.trans_eq ?_, h2.trans_eq ?_⟩
  · ring
  · ring

end CanonicalDynamicsWitness

/-! ### Verified source-note counterexamples on genuine carriers -/

section SourceNoteCounterexamples

/-- Two-alternative nested logit model with two singleton nests $N_0 = \{0\}$, $N_1 = \{1\}$ and
nest parameters $\mu_0 = \mu_1 = 1/2$, satisfying every standing assumption of `NestedLogitModel`
($N_\ell \ne \emptyset$, partition of $\{0, 1\}$, and $0 < \mu_\ell \le 1$). -/
def singletonTwoNestModel : NestedLogitModel 2 2 where
  nest := id
  nest_surjective := Function.surjective_id
  mu := fun _ ↦ 1 / 2
  mu_pos := fun _ ↦ by norm_num
  mu_le_one := fun _ ↦ by norm_num

/-- **Counterexample to exact modulus equality in Lemma 2.5 and
Corollary 2.6 when minimizing nests are singletons
(`Papers/arxiv-2101.04486/README.md`, `## Formalization Notes`)**:
for `singletonTwoNestModel`, $\beta = \min_\ell \mu_\ell = 1/2$ and $1/\beta = 2$, yet $E^\star(q)$
simplifies identically on $\triangle$ to standard Shannon neg-entropy $\sum_i q_i \ln q_i$ and
$E(v) = \ln(e^{v_0} + e^{v_1})$ to standard multinomial logit surplus, so $E^\star$ is $1$-strongly
convex on $\triangle$ in $\|\cdot\|_1$ ($1 > \beta$) and $E$ is $1$-strongly smooth in
$\|\cdot\|_\infty$ ($1 < 1/\beta$). -/
theorem singletonTwoNestModel_modulus_counterexample :
    singletonTwoNestModel.beta = 1 / 2 ∧
    IsStronglyConvexL1 (probSimplex 2) 1 singletonTwoNestModel.genEntropy ∧
    IsStronglySmoothLinf 1 singletonTwoNestModel.surplus := by
  have hbeta : singletonTwoNestModel.beta = 1 / 2 := by
    rw [NestedLogitModel.beta_eq_inf']
    apply le_antisymm
    · exact Finset.inf'_le _ (Finset.mem_univ 0)
    · exact (Finset.le_inf'_iff Finset.univ_nonempty singletonTwoNestModel.mu).mpr fun _ _ ↦ le_rfl
  -- Each nest `singletonTwoNestModel.nestSet ℓ` is `{ℓ}`:
  have hnestSet : ∀ ℓ : Fin 2, singletonTwoNestModel.nestSet ℓ = {ℓ} := fun ℓ ↦ by
    ext i
    simp [NestedLogitModel.nestSet_def, singletonTwoNestModel]
  -- Hence `genEntropy` equals standard neg-entropy `∑ i, q i * log (q i)`:
  have hgen : singletonTwoNestModel.genEntropy =
      fun q : EuclideanSpace ℝ (Fin 2) ↦ ∑ i : Fin 2, q i * Real.log (q i) := by
    ext q
    rw [NestedLogitModel.genEntropy_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [hnestSet 0, hnestSet 1, Finset.sum_singleton, Finset.sum_singleton,
      Finset.sum_singleton, Finset.sum_singleton]
    have hmu0 : singletonTwoNestModel.mu 0 = 1 / 2 := rfl
    have hmu1 : singletonTwoNestModel.mu 1 = 1 / 2 := rfl
    rw [hmu0, hmu1]
    ring
  -- And `surplus` equals standard log-sum-exp `log (exp (v 0) + exp (v 1))`:
  have hsurp : ∀ v : EuclideanSpace ℝ (Fin 2),
      singletonTwoNestModel.surplus v = Real.log (Real.exp (v 0) + Real.exp (v 1)) := fun v ↦ by
    rw [NestedLogitModel.surplus_def, Fin.sum_univ_two, hnestSet 0, hnestSet 1,
      Finset.sum_singleton, Finset.sum_singleton]
    have hpow : ∀ x : ℝ, (Real.exp (x / (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) = Real.exp x := fun x ↦ by
      rw [← Real.exp_mul]
      congr 1; ring
    have hmu0 : singletonTwoNestModel.mu 0 = 1 / 2 := rfl
    have hmu1 : singletonTwoNestModel.mu 1 = 1 / 2 := rfl
    rw [hmu0, hmu1, hpow (v 0), hpow (v 1)]
  -- Build standard 1-nest multinomial logit model `mnl2` (`mu = 1`) with identical `genEntropy` and
  -- `surplus`:
  let mnl2 : NestedLogitModel 2 1 :=
    { nest := fun _ ↦ 0
      nest_surjective := fun ℓ ↦ ⟨0, Subsingleton.elim _ _⟩
      mu := fun _ ↦ 1
      mu_pos := fun _ ↦ zero_lt_one
      mu_le_one := fun _ ↦ le_rfl }
  have hmnl_beta : mnl2.beta = 1 := by
    rw [NestedLogitModel.beta_eq_inf']
    apply le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
    exact (Finset.le_inf'_iff Finset.univ_nonempty mnl2.mu).mpr fun _ _ ↦ le_rfl
  have hmnl_gen : mnl2.genEntropy = singletonTwoNestModel.genEntropy := by
    rw [hgen]
    ext q
    rw [NestedLogitModel.genEntropy_def, Fin.sum_univ_one, Fin.sum_univ_one]
    have huniv : mnl2.nestSet 0 = Finset.univ := by
      ext i; simp [NestedLogitModel.nestSet_def, mnl2]
    have hmu : mnl2.mu 0 = 1 := rfl
    rw [huniv, hmu]
    ring
  have hmnl_surp : mnl2.surplus = singletonTwoNestModel.surplus := by
    ext v
    rw [hsurp v, NestedLogitModel.surplus_def, Fin.sum_univ_one]
    have huniv : mnl2.nestSet 0 = Finset.univ := by
      ext i; simp [NestedLogitModel.nestSet_def, mnl2]
    have hmu : mnl2.mu 0 = 1 := rfl
    rw [huniv, hmu]
    simp [Fin.sum_univ_two]
  have hsc1 : IsStronglyConvexL1 (probSimplex 2) 1 singletonTwoNestModel.genEntropy := by
    rw [← hmnl_gen, ← hmnl_beta]
    exact mnl2.strongConvexOn_genEntropy
  have hsm1 : IsStronglySmoothLinf 1 singletonTwoNestModel.surplus := by
    have hsm_mnl := mnl2.strongSmooth_surplus_linf
    rwa [hmnl_beta, div_one, hmnl_surp] at hsm_mnl
  exact ⟨hbeta, hsc1, hsm1⟩

/-- Explicit refutation of exact-modulus equality on `singletonTwoNestModel` for
Lemma 2.5 and Corollary 2.6: $\beta = 1/2$ is not
the modulus of $\|\cdot\|_1$-strong convexity of `singletonTwoNestModel.genEntropy` on
`probSimplex 2`, and $1/\beta = 2$ is not the modulus of $\|\cdot\|_\infty$-strong smoothness of
`singletonTwoNestModel.surplus`. -/
theorem singletonTwoNestModel_not_isModulus :
    ¬ IsModulusOfStrongConvexityL1 (probSimplex 2)
        singletonTwoNestModel.beta singletonTwoNestModel.genEntropy ∧
    ¬ IsModulusOfSmoothnessLinf (1 / singletonTwoNestModel.beta)
        singletonTwoNestModel.surplus := by
  obtain ⟨hbeta, hsc1, hsm1⟩ := singletonTwoNestModel_modulus_counterexample
  refine ⟨fun hmod_sc ↦ ?_, fun hmod_sm ↦ ?_⟩
  · have hle := (isModulusOfStrongConvexityL1_iff.mp hmod_sc).2 1 hsc1
    linarith [hbeta]
  · have hle := (isModulusOfSmoothnessLinf_iff.mp hmod_sm).2 1 hsm1
    rw [hbeta] at hle
    norm_num at hle

/-- Single-nest 2-alternative nested logit model with parameter $\mu_0 = 1/2$. -/
def symmetricTwoItemModel : NestedLogitModel 2 1 where
  nest := fun _ ↦ 0
  nest_surjective := fun ℓ ↦ ⟨0, Subsingleton.elim _ _⟩
  mu := fun _ ↦ 1 / 2
  mu_pos := fun _ ↦ by norm_num
  mu_le_one := fun _ ↦ by norm_num

/-- Symmetric 2-alternative, 1-consumer-type, 1-supplier market ($\mathcal{N}_0 = 100$,
$\beta_0 = 1/2$, $\Gamma_0 = 1$, capacity $\mathcal{Y}_0 = \mathbb{R}^2_+$) satisfying
`ProductivityCondition`, used to test the literal Step 1 formula of Pricing Scheme 4.4. -/
def printedAccelCounterexampleMarket : PricingMarket 2 1 1 where
  consumers := fun _ ↦
    { numNests := 1
      numNests_pos := one_pos
      model := symmetricTwoItemModel
      baseUtility := 0
      population := 100
      population_pos := by norm_num }
  suppliers := fun _ ↦
    { capacity := nonnegOrthant 2
      capacity_nonempty := ⟨0, zero_mem_nonnegOrthant 2⟩
      capacity_closed := isClosed_nonnegOrthant 2
      capacity_convex := convex_nonnegOrthant 2
      baseCost := fun _ ↦ 0
      baseCost_convex := convexOn_const 0 convex_univ
      naturalSupply := 0
      adjParam := 1
      adjParam_pos := zero_lt_one }

/-- **Counterexample to the FISTA $\mathcal{O}(1/t^2)$ bound for the literal Step 1 printed in
Pricing Scheme 4.4 (`Papers/arxiv-2101.04486/README.md`, `## Formalization Notes`)**:
`printedAccelCounterexampleMarket` satisfies `ProductivityCondition` and admits the exact
equilibrium price $p^\star = (100, 100) \in \mathbb{R}^2_+$. At the maximal permitted stepsize
$h = 1 / \hat L = 1 / 201$ starting from $p_0 = 0$, the literal printed recursion
$p_{t+1} = [p_t - h \nabla TER(q_t)]_+$ (`main.tex` line 643) violates FISTA's bound
$TER(p_t) - TER(p^\star) \le \frac{2 \|p_0 - p^\star\|_2^2}{h (t + 1)^2}$ at $t = 60$ (whereas
repaired FISTA `accelPricingP` satisfies it for every $t \ge 1$). -/
theorem printedAccelMarket_violates_fista_bound :
    let Mkt := printedAccelCounterexampleMarket
    let pStar : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun _ : Fin 2 ↦ (100 : ℝ))
    let h : ℝ := 1 / Mkt.smoothnessModulus
    Mkt.ProductivityCondition ∧
    Mkt.IsEquilibriumPrice pStar ∧
    0 < h ∧ h ≤ 1 / Mkt.smoothnessModulus ∧
    2 * ‖(0 : EuclideanSpace ℝ (Fin 2)) - pStar‖ ^ 2 / (h * ((60 : ℕ) + 1 : ℝ) ^ 2) <
      Mkt.ter (Mkt.printedAccelPricingP h 0 60) - Mkt.ter pStar := by
  intro Mkt pStar h
  have hbeta : (Mkt.consumers 0).model.beta = 1 / 2 := by
    change symmetricTwoItemModel.beta = 1 / 2
    rw [NestedLogitModel.beta_eq_inf']
    apply le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
    exact (Finset.le_inf'_iff Finset.univ_nonempty symmetricTwoItemModel.mu).mpr fun _ _ ↦ le_rfl
  have hmod : Mkt.smoothnessModulus = 201 := by
    rw [PricingMarket.smoothnessModulus_def, Fin.sum_univ_one, Fin.sum_univ_one, hbeta]
    have hpop : (Mkt.consumers 0).population = 100 := rfl
    have hadj : (Mkt.suppliers 0).adjParam = 1 := rfl
    rw [hpop, hadj]
    norm_num
  have hh_val : h = 1 / 201 := by dsimp [h]; rw [hmod]
  -- 1. ProductivityCondition:
  have hprod : Mkt.ProductivityCondition := by
    refine ⟨fun _ ↦ WithLp.toLp 2 (fun _ ↦ 101), fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1 / 2),
      fun _ ↦ mem_nonnegOrthant_iff.2 fun _ ↦ by norm_num,
      fun _ ↦ mem_probSimplex_iff.2 ⟨fun _ ↦ by norm_num, by simp⟩, fun i ↦ ?_⟩
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    have hpop : (Mkt.consumers 0).population = 100 := rfl
    rw [hpop]
    change (100 : ℝ) * (1 / 2) < 101
    norm_num
  -- 2. Explicit optimal supply `supply p = (1/2) • p` on `nonnegOrthant 2`:
  have hsupply_nonneg : ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ nonnegOrthant 2 →
      (Mkt.suppliers 0).supply p = (1 / 2 : ℝ) • p := fun p hp ↦ by
    symm
    refine (Mkt.suppliers 0).eq_supply_of_isMax
      (mem_nonnegOrthant_iff.2 fun i ↦ by
        change 0 ≤ (1 / 2 : ℝ) * p i; linarith [mem_nonnegOrthant_iff.1 hp i])
      fun z _ ↦ ?_
    simp only [Supplier.totalCost_def, Mkt, printedAccelCounterexampleMarket, sub_zero, one_mul,
      zero_add]
    have hnorm : ‖(1 / 2 : ℝ) • p‖ ^ 2 = (1 / 4 : ℝ) * ‖p‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring
    have hin : ⟪p, (1 / 2 : ℝ) • p⟫ = (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hdiff : ‖z - (1 / 2 : ℝ) • p‖ ^ 2 = ‖z‖ ^ 2 - ⟪p, z⟫ + (1 / 4 : ℝ) * ‖p‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm z p, hnorm]; ring
    linarith [sq_nonneg ‖z - (1 / 2 : ℝ) • p‖]
  -- 3. Demand at `pStar = (100, 100)` is `(1/2, 1/2)`:
  have hdemand_pStar : ∀ i : Fin 2, (Mkt.consumers 0).demand pStar i = 1 / 2 := fun i ↦ by
    change symmetricTwoItemModel.choiceProb ((0 : EuclideanSpace ℝ (Fin 2)) - pStar) i = 1 / 2
    rw [zero_sub, NestedLogitModel.choiceProb_apply, Fin.sum_univ_one]
    have huniv : symmetricTwoItemModel.nestSet 0 = Finset.univ := by
      ext j; simp [NestedLogitModel.nestSet_def, symmetricTwoItemModel]
    have hnest_i : symmetricTwoItemModel.nest i = 0 := rfl
    have hmu0 : symmetricTwoItemModel.mu 0 = 1 / 2 := rfl
    rw [hnest_i, huniv, hmu0, Fin.sum_univ_two]
    have hp0 : (-pStar) 0 = -100 := rfl
    have hp1 : (-pStar) 1 = -100 := rfl
    have hpi : (-pStar) i = -100 := by fin_cases i <;> rfl
    rw [hp0, hp1, hpi]
    set e := Real.exp (-100 / (1 / 2 : ℝ))
    have he_pos : 0 < e := Real.exp_pos _
    have h2e_pos : 0 < e + e := by linarith
    have hrpow : (e + e) ^ ((1 / 2 : ℝ) - 1) / (e + e) ^ (1 / 2 : ℝ) = (e + e)⁻¹ := by
      rw [div_eq_iff (Real.rpow_pos_of_pos h2e_pos _).ne', inv_mul_eq_div,
        eq_div_iff h2e_pos.ne', ← Real.rpow_add_one h2e_pos.ne']
      congr 1; ring
    calc e * (e + e) ^ ((1 / 2 : ℝ) - 1) / (e + e) ^ (1 / 2 : ℝ)
        = e * ((e + e) ^ ((1 / 2 : ℝ) - 1) / (e + e) ^ (1 / 2 : ℝ)) := mul_div_assoc _ _ _
      _ = e * (e + e)⁻¹ := by rw [hrpow]
      _ = 1 / 2 := by field_simp [h2e_pos.ne']; ring
  -- 4. `pStar` is an equilibrium price (`terGrad pStar = 0`):
  have hpStar_orth : pStar ∈ nonnegOrthant 2 := mem_nonnegOrthant_iff.2 fun _ ↦ by norm_num [pStar]
  have hterGrad_pStar : Mkt.terGrad pStar = 0 := by
    ext i
    rw [PricingMarket.terGrad_def, Fin.sum_univ_one, Fin.sum_univ_one,
      hsupply_nonneg pStar hpStar_orth, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
      hdemand_pStar i]
    have hpop : (Mkt.consumers 0).population = 100 := rfl
    have hpStar_i : pStar i = 100 := by fin_cases i <;> rfl
    simp only [smul_eq_mul, hpop, hpStar_i, PiLp.zero_apply]
    norm_num
  have heq_pStar : Mkt.IsEquilibriumPrice pStar := by
    refine ⟨hpStar_orth, ?_, ?_⟩
    · rw [hterGrad_pStar]; exact zero_mem_nonnegOrthant 2
    · rw [hterGrad_pStar, inner_zero_right]
  -- 5. Coordinatewise linear growth bound on `printedAccelPricingP`:
  have hiter_bounds : ∀ (t : ℕ) (i : Fin 2),
      0 ≤ Mkt.printedAccelPricingP h 0 t i ∧
        Mkt.printedAccelPricingP h 0 t i ≤ (t : ℝ) * (100 * h) := by
    intro t
    induction t with
    | zero =>
      intro i
      simp
    | succ m ih =>
      intro i
      rw [PricingMarket.printedAccelPricingP_succ, projNonnegOrthant_apply]
      refine ⟨le_max_right _ _, max_le ?_ (by positivity [hh_val])⟩
      have hsup_nn : 0 ≤ (Mkt.suppliers 0).supply (Mkt.printedAccelPricingQ h 0 m) i :=
        mem_nonnegOrthant_iff.1 ((Mkt.suppliers 0).supply_spec _).1 i
      have hdem_le : (Mkt.consumers 0).demand (Mkt.printedAccelPricingQ h 0 m) i ≤ 1 :=
        apply_le_one_of_mem_probSimplex ((Mkt.consumers 0).demand_mem_probSimplex _) i
      have hgrad_lb : -100 ≤ Mkt.terGrad (Mkt.printedAccelPricingQ h 0 m) i := by
        rw [PricingMarket.terGrad_def, Fin.sum_univ_one, Fin.sum_univ_one, PiLp.sub_apply,
          PiLp.smul_apply, smul_eq_mul]
        have hpop : (Mkt.consumers 0).population = 100 := rfl
        rw [hpop]
        linarith
      have hh_nn : 0 ≤ h := by rw [hh_val]; positivity
      have hstep : (Mkt.printedAccelPricingP h 0 m -
          h • Mkt.terGrad (Mkt.printedAccelPricingQ h 0 m)) i ≤
          (m : ℝ) * (100 * h) + 100 * h := by
        rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        have hm := (ih i).2
        nlinarith
      exact hstep.trans_eq (by push_cast; ring)
  -- 6. Quadratic lower bound on `Mkt.ter p - Mkt.ter pStar` for any `p ∈ nonnegOrthant 2`:
  have hter_quad_lb : ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ nonnegOrthant 2 →
      ((p 0 - 100) ^ 2 + (p 1 - 100) ^ 2) / 4 ≤ Mkt.ter p - Mkt.ter pStar := fun p hp ↦ by
    have hprof : ∀ q : EuclideanSpace ℝ (Fin 2), q ∈ nonnegOrthant 2 →
        (Mkt.suppliers 0).profit q = (q 0 ^ 2 + q 1 ^ 2) / 4 := fun q hq ↦ by
      rw [Supplier.profit_def, hsupply_nonneg q hq, Supplier.totalCost_def]
      simp only [Mkt, printedAccelCounterexampleMarket, sub_zero, one_mul, zero_add]
      rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        real_inner_self_eq_norm_sq, mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    have hsurp_conv := (Mkt.consumers 0).convexOn_surplus.add_inner_le_of_hasFDerivAt
      (g := fun q ↦ -(Mkt.consumers 0).demand q)
      ((Mkt.consumers 0).hasLipschitzGrad_surplus.hasFDerivAt pStar) p
    have hinner : ⟪-(Mkt.consumers 0).demand pStar, p - pStar⟫ =
        -(1 / 2 : ℝ) * ((p 0 - 100) + (p 1 - 100)) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, PiLp.neg_apply, PiLp.sub_apply,
        hdemand_pStar 0, hdemand_pStar 1, pStar]
      ring
    rw [hinner] at hsurp_conv
    rw [PricingMarket.ter_def, PricingMarket.ter_def, Fin.sum_univ_one, Fin.sum_univ_one,
      Fin.sum_univ_one, Fin.sum_univ_one, hprof p hp, hprof pStar hpStar_orth]
    have hpop : (Mkt.consumers 0).population = 100 := rfl
    have hpStar0 : pStar 0 = 100 := rfl
    rw [hpop, hpStar0]
    nlinarith
  -- 7. Evaluate at `t = 60`:
  let p60 := Mkt.printedAccelPricingP h 0 60
  have hp60_orth : p60 ∈ nonnegOrthant 2 := mem_nonnegOrthant_iff.2 fun i ↦ (hiter_bounds 60 i).1
  have hp60_ub0 : p60 0 ≤ 2000 / 67 := by
    have h0 : p60 0 ≤ (60 : ℕ) * (100 * h) := (hiter_bounds 60 0).2
    rw [hh_val] at h0
    norm_num at h0
    exact h0
  have hp60_ub1 : p60 1 ≤ 2000 / 67 := by
    have h1 : p60 1 ≤ (60 : ℕ) * (100 * h) := (hiter_bounds 60 1).2
    rw [hh_val] at h1
    norm_num at h1
    exact h1
  have hlb60 : 2 * (100 - 2000 / 67 : ℝ) ^ 2 / 4 ≤ Mkt.ter p60 - Mkt.ter pStar := by
    have hq := hter_quad_lb p60 hp60_orth
    have hsq0 : (100 - 2000 / 67 : ℝ) ^ 2 ≤ (p60 0 - 100) ^ 2 := by nlinarith
    have hsq1 : (100 - 2000 / 67 : ℝ) ^ 2 ≤ (p60 1 - 100) ^ 2 := by nlinarith
    linarith
  have hnorm_pStar : ‖(0 : EuclideanSpace ℝ (Fin 2)) - pStar‖ ^ 2 = 20000 := by
    rw [zero_sub, norm_neg, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [pStar]
    norm_num
  refine ⟨hprod, heq_pStar, by rw [hh_val]; norm_num, le_rfl, ?_⟩
  have hcalc : 2 * ‖(0 : EuclideanSpace ℝ (Fin 2)) - pStar‖ ^ 2 /
      (h * ((60 : ℕ) + 1 : ℝ) ^ 2) < 2 * (100 - 2000 / 67 : ℝ) ^ 2 / 4 := by
    rw [hnorm_pStar, hh_val]
    norm_num
  exact hcalc.trans_le hlb60

end SourceNoteCounterexamples

end Papers.arxiv_2101_04486

end
