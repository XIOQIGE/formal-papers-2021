module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Hosseini, Vijay V. Vazirani,
   "Nash-Bargaining-Based Models for Matching Markets: One-Sided and Two-Sided; Fisher and
   Arrow-Debreu", arXiv:2105.10704, https://arxiv.org/abs/2105.10704. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Market.EisenbergGale
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2105_10704.LinearModels
public import Papers.arxiv_2105_10704.NashBargaining

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Connection between Hylland–Zeckhauser, Eisenberg–Gale, and Nash Bargaining

Formalization of Section 1.1 (`sec.connection`, Program `eq.EG-LF`), Example 1 (`ex.GTV`),
and Section 2.4 (`sec.HZ`) of Hosseini and Vazirani, *Nash-Bargaining-Based Models for
Matching Markets: One-Sided and Two-Sided; Fisher and Arrow-Debreu* (`arXiv:2105.10704`,
`main.tex:435-458, 521-526, 591-601`).

## Main definitions

* `Papers.arxiv_2105_10704.lfpMarket`: unit-budget, unit-supply linear Fisher market
  (`Cslib.GameTheory.Market.LinearFisherMarket.unitSupply`) for the linear Fisher problem.
* `Papers.arxiv_2105_10704.lfpNashGame`: Nash bargaining game formulation of the linear
  Fisher problem (`main.tex:453`).
* `Papers.arxiv_2105_10704.IsHZEquilibrium`: Hylland–Zeckhauser equilibrium allocation and
  prices (`sec.HZ`, `main.tex:591-601`).
* `Papers.arxiv_2105_10704.exGTVUtility`, `exGTVPrice`, `exGTVAlloc`: Example 1 (`ex.GTV`,
  `main.tex:521-526`).

## Main results

* `Papers.arxiv_2105_10704.lfp_nashSolution_iff_isEquilibrium`: equivalence of the LFP
  Nash bargaining solution, the Eisenberg–Gale convex program (`eq.EG-LF`), and linear
  Fisher equilibrium via `Cslib.GameTheory.Market.LinearFisherMarket`.
* `Papers.arxiv_2105_10704.isHZEquilibrium_affine`: Hylland–Zeckhauser equilibria remain
  unchanged under positive affine utility transformations (`main.tex:439`).
* `Papers.arxiv_2105_10704.oneLF_not_shift_invariant`: concrete 2-agent *1LF* instance
  whose Nash-bargaining allocation changes under an additive utility shift, contrasting with
  HZ invariance (`main.tex:439`).
* `Papers.arxiv_2105_10704.exGTV_same_ordinal_order` and `exGTV_hzEquilibrium`: Example 1
  (`ex.GTV`) showing identical strict ordinal preferences yet separating HZ equilibrium.
-/

public section

namespace Papers.arxiv_2105_10704

open scoped BigOperators

/-! ### Section 1.1 (`sec.connection`): LFP, Eisenberg–Gale (`eq.EG-LF`), and Nash Bargaining -/

section LinearFisherConnection

/-- Unit-budget, unit-supply `Cslib.GameTheory.Market.LinearFisherMarket` associated with the
linear Fisher problem (LFP, `main.tex:441-451`). -/
def lfpMarket {A G : Type*} (u : A → G → ℝ) (hu : ∀ i j, 0 ≤ u i j) :
    Cslib.GameTheory.Market.LinearFisherMarket A G :=
  Cslib.GameTheory.Market.LinearFisherMarket.unitSupply (fun _ ↦ 1) u (fun _ ↦ zero_le_one) hu

/-- Non-degeneracy of `lfpMarket u hu` under the paper's standing assumption (`main.tex:582`)
that every agent likes some good and every good is liked by some agent. -/
theorem lfpMarket_isNonDegenerate {A G : Type*} {u : A → G → ℝ} {hu : ∀ i j, 0 ≤ u i j}
    (hbuyer : ∀ i, ∃ j, 0 < u i j) (hgood : ∀ j, ∃ i, 0 < u i j) :
    (lfpMarket u hu).IsNonDegenerate where
  budget_pos := fun _ ↦ by
    simp [lfpMarket, Cslib.GameTheory.Market.LinearFisherMarket.unitSupply_budget]
  supply_pos := fun _ ↦ by
    simp [lfpMarket, Cslib.GameTheory.Market.LinearFisherMarket.unitSupply_supply]
  buyer_nonsatiated := fun i ↦ by
    simpa [lfpMarket, Cslib.GameTheory.Market.LinearFisherMarket.unitSupply_utility] using hbuyer i
  good_desired := fun j ↦ by
    simpa [lfpMarket, Cslib.GameTheory.Market.LinearFisherMarket.unitSupply_utility] using hgood j

/-- Set of feasible allocations of the linear Fisher problem (`eq.EG-LF`, `main.tex:446-447`):
$x_{ij} \ge 0$ and $\sum_{i \in A} x_{ij} \le 1$ for all $j \in G$. -/
def lfpAllocSet (A G : Type*) [Fintype A] : Set (A → G → ℝ) :=
  {x | (∀ i j, 0 ≤ x i j) ∧ ∀ j, ∑ i : A, x i j ≤ 1}

/-- Compactness of `lfpAllocSet A G`. -/
private theorem isCompact_lfpAllocSet {A G : Type*} [Fintype A] : IsCompact (lfpAllocSet A G) := by
  have hsub : lfpAllocSet A G ⊆
      Set.pi Set.univ fun _ : A ↦ Set.pi Set.univ fun _ : G ↦ Set.Icc (0 : ℝ) 1 := by
    intro x hx i _ j _
    refine ⟨hx.1 i j, le_trans ?_ (hx.2 j)⟩
    exact Finset.single_le_sum (f := fun k : A ↦ x k j) (fun k _ ↦ hx.1 k j) (Finset.mem_univ i)
  have hclosed : IsClosed (lfpAllocSet A G) := by
    have heq : lfpAllocSet A G =
        (⋂ i : A, ⋂ j : G, {x : A → G → ℝ | 0 ≤ x i j}) ∩
        (⋂ j : G, {x : A → G → ℝ | ∑ i : A, x i j ≤ 1}) := by
      ext x
      simp only [lfpAllocSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    refine (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_le continuous_const ((continuous_apply j).comp
        (continuous_apply (A := fun _ : A ↦ G → ℝ) i))).inter
      (isClosed_iInter fun j ↦ isClosed_le
        (continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_apply j).comp (continuous_apply (A := fun _ : A ↦ G → ℝ) i))
        continuous_const)
  exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    hclosed hsub

/-- Convexity of `lfpAllocSet A G`. -/
private theorem convex_lfpAllocSet {A G : Type*} [Fintype A] : Convex ℝ (lfpAllocSet A G) := by
  rintro x hx y hy a b ha hb hab
  refine ⟨fun i j ↦ add_nonneg (mul_nonneg ha (hx.1 i j)) (mul_nonneg hb (hy.1 i j)), fun j ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc
    a * ∑ i : A, x i j + b * ∑ i : A, y i j ≤ a * 1 + b * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left (hx.2 j) ha) (mul_le_mul_of_nonneg_left (hy.2 j) hb)
    _ = 1 := by linarith

variable {A G : Type*} [Fintype A] [Fintype G]

/-- The `NashBargainingGame A` representing the linear Fisher problem (`main.tex:453`):
feasible utility vectors obtainable by partitioning at most 1 unit of each good, with
disagreement point $c = 0$. -/
def lfpNashGame [Nonempty A] (u : A → G → ℝ) (hu : ∀ i j, 0 ≤ u i j)
    (hbuyer : ∀ i, ∃ j, 0 < u i j) : NashBargainingGame A where
  feasible := (fun x : A → G → ℝ ↦ fun i : A ↦ ∑ j : G, u i j * x i j) '' lfpAllocSet A G
  disagreement := 0
  subset_nonneg := by
    rintro _ ⟨x, hx, rfl⟩ i
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hu i j) (hx.1 i j)
  disagreement_mem := ⟨0, ⟨fun _ _ ↦ le_rfl, fun _ ↦ by simp⟩, by ext i; simp⟩
  convex := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, convex_lfpAllocSet hx hy ha hb hab, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  isCompact :=
    isCompact_lfpAllocSet.image (continuous_pi fun i ↦
      continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul ((continuous_apply j).comp
          (continuous_apply (A := fun _ : A ↦ G → ℝ) i)))
  exists_strictlyIR := by
    let c : ℝ := (Fintype.card A : ℝ)⁻¹
    have hcard_pos : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
    have hc_pos : 0 < c := inv_pos.mpr hcard_pos
    refine ⟨fun i ↦ ∑ j : G, u i j * c, ⟨fun _ _ ↦ c, ⟨fun _ _ ↦ le_of_lt hc_pos, fun _ ↦ ?_⟩,
      rfl⟩, fun i ↦ ?_⟩
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c,
        mul_inv_cancel₀ (ne_of_gt hcard_pos), le_rfl]
    · rcases hbuyer i with ⟨j₀, hj₀⟩
      exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hu i j) (le_of_lt hc_pos))
        ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ hc_pos⟩

/-- **Section 1.1 (`sec.connection`, `eq.EG-LF`, `main.tex:442-453`)**: for a non-degenerate
linear Fisher problem, an allocation $x$ with positive utilities yields the Nash bargaining
solution of `lfpNashGame` if and only if $x$ maximizes the Eisenberg–Gale objective
(`eq.EG-LF`), if and only if there exist equilibrium prices $p$ forming a linear Fisher
equilibrium (and hence $x$ is Pareto optimal). -/
theorem lfp_nashSolution_iff_isEquilibrium [Nonempty A] {u : A → G → ℝ} {hu : ∀ i j, 0 ≤ u i j}
    (hbuyer : ∀ i, ∃ j, 0 < u i j) (hgood : ∀ j, ∃ i, 0 < u i j) {x : A → G → ℝ}
    (hx : (lfpMarket u hu).IsPositiveUtilityAllocation x) :
    (lfpMarket u hu).buyerUtility x = nashSolution (lfpNashGame u hu hbuyer) ↔
      ∃ p : G → ℝ, (lfpMarket u hu).IsEquilibrium x p := by
  set M := lfpMarket u hu
  set N := lfpNashGame u hu hbuyer
  have hnd : M.IsNonDegenerate := lfpMarket_isNonDegenerate hbuyer hgood
  rw [M.isEquilibrium_iff_isMaxOn_eisenbergGaleObjective hnd x]
  have hbu_eq : ∀ y : A → G → ℝ, M.buyerUtility y = fun i : A ↦ ∑ j : G, u i j * y i j := by
    intro y; ext i
    simp [M, lfpMarket, Cslib.GameTheory.Market.LinearFisherMarket.buyerUtility_eq,
      Cslib.GameTheory.Market.linearUtility_eq_sum,
      Cslib.GameTheory.Market.LinearFisherMarket.unitSupply_utility]
  have hobj_eq : ∀ y : A → G → ℝ,
      M.eisenbergGaleObjective y = N.logNashObj (M.buyerUtility y) := by
    intro y
    rw [Cslib.GameTheory.Market.LinearFisherMarket.eisenbergGaleObjective_eq,
      NashBargainingGame.logNashObj_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [M, lfpMarket, N, lfpNashGame,
      Cslib.GameTheory.Market.LinearFisherMarket.unitSupply_budget]
  have hpos_iff : ∀ y : A → G → ℝ, M.IsPositiveUtilityAllocation y ↔
      y ∈ lfpAllocSet A G ∧ ∀ i, 0 < M.buyerUtility y i := by
    intro y
    simp only [Cslib.GameTheory.Market.LinearFisherMarket.IsPositiveUtilityAllocation,
      Cslib.GameTheory.Market.FisherMarket.IsFeasibleAllocation, lfpAllocSet,
      Set.mem_ofPred_eq, M, lfpMarket,
      Cslib.GameTheory.Market.LinearFisherMarket.toFisherMarket_supply,
      Cslib.GameTheory.Market.LinearFisherMarket.unitSupply_supply,
      and_assoc]
  have hx_mem : M.buyerUtility x ∈ N.strictlyIR := by
    have hx' := (hpos_iff x).mp hx
    refine NashBargainingGame.mem_strictlyIR.mpr ⟨⟨x, hx'.1, (hbu_eq x).symm⟩, hx'.2⟩
  rw [eq_nashSolution_iff_isMaxOn_logNashObj N hx_mem]
  constructor
  · intro hmax
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hy' := (hpos_iff y).mp hy
    have hy_str : M.buyerUtility y ∈ N.strictlyIR :=
      NashBargainingGame.mem_strictlyIR.mpr ⟨⟨y, hy'.1, (hbu_eq y).symm⟩, hy'.2⟩
    change M.eisenbergGaleObjective y ≤ M.eisenbergGaleObjective x
    rw [hobj_eq y, hobj_eq x]
    exact hmax hy_str
  · rintro ⟨_, hmax⟩ v hv
    have hv' := NashBargainingGame.mem_strictlyIR.mp hv
    rcases hv'.1 with ⟨y, hy_alloc, hy_eq⟩
    have hy_pos : M.IsPositiveUtilityAllocation y := by
      rw [hpos_iff]
      refine ⟨hy_alloc, fun i ↦ ?_⟩
      have hi : (∑ j : G, u i j * y i j) = v i := congr_fun hy_eq i
      rw [hbu_eq y]
      dsimp only
      rw [hi]
      exact hv'.2 i
    change N.logNashObj v ≤ N.logNashObj (M.buyerUtility x)
    have hv_eq : v = M.buyerUtility y := by rw [hbu_eq y]; exact hy_eq.symm
    rw [hv_eq, ← hobj_eq y, ← hobj_eq x]
    exact hmax hy_pos

end LinearFisherConnection

/-! ### Section 2.4 (`sec.HZ`): Hylland–Zeckhauser Scheme & Affine Contrast (`main.tex:439`) -/

section HyllandZeckhauser

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- **Hylland–Zeckhauser equilibrium (`sec.HZ`, `main.tex:591-601`)**: a fractional perfect
matching $x \in \mathcal{X}$ and nonnegative good prices $p \in \mathbb{R}_+^A$ such that each
agent's bundle costs at most $1$ dollar and maximizes expected linear utility among all unit-sum
nonnegative probability shares costing at most $1$ dollar. -/
def IsHZEquilibrium (u : Matrix A A ℝ) (x : Matrix A A ℝ) (p : A → ℝ) : Prop :=
  IsFractionalPerfectMatching x ∧
  (∀ j, 0 ≤ p j) ∧
  (∀ i, ∑ j : A, p j * x i j ≤ 1) ∧
  ∀ (i : A) (b : A → ℝ),
    (∀ j, 0 ≤ b j) → (∑ j : A, b j = 1) → (∑ j : A, p j * b j ≤ 1) →
    ∑ j : A, u i j * b j ≤ ∑ j : A, u i j * x i j

/-- **Section 1.1 (`main.tex:439`) — HZ invariance under positive affine utility
transformations**: replacing each agent's utilities by $u'_{ij} = a_i u_{ij} + b_i$ with
$a_i > 0$ leaves every Hylland–Zeckhauser equilibrium `(x, p)` completely unchanged. -/
theorem isHZEquilibrium_affine {u x : Matrix A A ℝ} {p : A → ℝ}
    (h : IsHZEquilibrium u x p) {a b : A → ℝ} (ha : ∀ i, 0 < a i) :
    IsHZEquilibrium (Matrix.of fun i j ↦ a i * u i j + b i) x p := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun i y hy_nn hy_sum hy_bud ↦ ?_⟩
  have hx_sum : ∑ j : A, x i j = 1 := sum_row_of_mem_doublyStochastic h.1 i
  have hopt : ∑ j : A, u i j * y j ≤ ∑ j : A, u i j * x i j := h.2.2.2 i y hy_nn hy_sum hy_bud
  have hrew : ∀ z : A → ℝ, ∑ j : A, z j = 1 →
      ∑ j : A, (a i * u i j + b i) * z j = a i * (∑ j : A, u i j * z j) + b i := by
    intro z hz
    calc
      ∑ j : A, (a i * u i j + b i) * z j =
          ∑ j : A, (a i * (u i j * z j) + b i * z j) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : A, a i * (u i j * z j)) + ∑ j : A, b i * z j := Finset.sum_add_distrib
      _ = a i * (∑ j : A, u i j * z j) + b i * (∑ j : A, z j) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = a i * (∑ j : A, u i j * z j) + b i := by rw [hz, mul_one]
  simp only [Matrix.of_apply]
  rw [hrew y hy_sum, hrew (x i) hx_sum]
  linarith [mul_le_mul_of_nonneg_left hopt (le_of_lt (ha i))]

/-- **Section 1.1 (`main.tex:439`) — Non-reducibility / shift contrast for *1LF***: adding a
constant shift $b = (1, 0)$ to agent $0$'s utilities strictly changes the optimal allocation of
*1LF* (from $x_{00} = 3/4$ to $x_{00} = 1/4$), whereas HZ equilibria are invariant under all
positive affine shifts (`isHZEquilibrium_affine`). -/
theorem oneLF_not_shift_invariant :
    ∃ (M₁ M₂ : OneSidedLinearAD (Fin 2)) (x₁ x₂ : Matrix (Fin 2) (Fin 2) ℝ),
      M₁.disagreement = 0 ∧ M₂.disagreement = 0 ∧
      (∀ i j, M₂.u i j = M₁.u i j + (if i = 0 then 1 else 0)) ∧
      M₁.IsStrictlyFeasible x₁ ∧ M₁.agentUtility x₁ = nashSolution M₁.toNashGame ∧
      M₂.IsStrictlyFeasible x₂ ∧ M₂.agentUtility x₂ = nashSolution M₂.toNashGame ∧
      ∀ y, M₂.IsStrictlyFeasible y → M₂.agentUtility y = nashSolution M₂.toNashGame → y ≠ x₁ := by
  let u₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0) else (if j = 0 then 3 else 1)
  let u₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    u₁ i j + if i = 0 then 1 else 0
  let mkX (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then t else 1 - t
  have hmkX_ds : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsFractionalPerfectMatching (mkX t) := by
    intro t ht0 ht1
    rw [isFractionalPerfectMatching_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [mkX] <;> linarith
    · fin_cases i <;> simp [mkX, Fin.sum_univ_two]
    · fin_cases j <;> simp [mkX, Fin.sum_univ_two]
  have hu₁_val : ∀ x : Matrix (Fin 2) (Fin 2) ℝ, IsFractionalPerfectMatching x →
      (∑ j : Fin 2, u₁ 0 j * x 0 j) = x 0 0 ∧
      (∑ j : Fin 2, u₁ 1 j * x 1 j) = 3 - 2 * x 0 0 := by
    intro x hx
    have hr0 : x 0 0 + x 0 1 = 1 := by
      simpa [Fin.sum_univ_two] using sum_row_of_mem_doublyStochastic hx 0
    have hr1 : x 1 0 + x 1 1 = 1 := by
      simpa [Fin.sum_univ_two] using sum_row_of_mem_doublyStochastic hx 1
    have hc0 : x 0 0 + x 1 0 = 1 := by
      simpa [Fin.sum_univ_two] using sum_col_of_mem_doublyStochastic hx 0
    constructor
    · simp [u₁]
    · simp only [u₁, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        one_mul]
      linarith
  have hu₂_val : ∀ x : Matrix (Fin 2) (Fin 2) ℝ, IsFractionalPerfectMatching x →
      (∑ j : Fin 2, u₂ 0 j * x 0 j) = 1 + x 0 0 ∧
      (∑ j : Fin 2, u₂ 1 j * x 1 j) = 3 - 2 * x 0 0 := by
    intro x hx
    have h1 := hu₁_val x hx
    have hr0 : x 0 0 + x 0 1 = 1 := by
      simpa [Fin.sum_univ_two] using sum_row_of_mem_doublyStochastic hx 0
    constructor
    · simp only [u₂, u₁, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, ↓reduceIte,
        Fin.reduceEq, zero_add]
      linarith
    · simp only [u₂, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        add_zero]
      simpa [Fin.sum_univ_two] using h1.2
  let M₁ : OneSidedLinearAD (Fin 2) := OneSidedLinearAD.ofLinearFisher u₁
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [u₁])
    ⟨mkX (3 / 4), hmkX_ds (3 / 4) (by norm_num) (by norm_num), fun i ↦ by
      have h := hu₁_val (mkX (3 / 4)) (hmkX_ds (3 / 4) (by norm_num) (by norm_num))
      fin_cases i
      · change 0 < ∑ j : Fin 2, u₁ 0 j * mkX (3 / 4) 0 j
        rw [h.1]; simp [mkX]
      · change 0 < ∑ j : Fin 2, u₁ 1 j * mkX (3 / 4) 1 j
        rw [h.2]; simp [mkX]; norm_num⟩
  let M₂ : OneSidedLinearAD (Fin 2) := OneSidedLinearAD.ofLinearFisher u₂
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [u₂, u₁])
    ⟨mkX (1 / 4), hmkX_ds (1 / 4) (by norm_num) (by norm_num), fun i ↦ by
      have h := hu₂_val (mkX (1 / 4)) (hmkX_ds (1 / 4) (by norm_num) (by norm_num))
      fin_cases i
      · change 0 < ∑ j : Fin 2, u₂ 0 j * mkX (1 / 4) 0 j
        rw [h.1]; simp [mkX]; norm_num
      · change 0 < ∑ j : Fin 2, u₂ 1 j * mkX (1 / 4) 1 j
        rw [h.2]; simp [mkX]; norm_num⟩
  let x₁ := mkX (3 / 4)
  let x₂ := mkX (1 / 4)
  have hx₁_feas : M₁.IsStrictlyFeasible x₁ := by
    rw [OneSidedLinearAD.isStrictlyFeasible_iff]
    refine ⟨hmkX_ds (3 / 4) (by norm_num) (by norm_num), fun i ↦ ?_⟩
    have h := hu₁_val x₁ (hmkX_ds (3 / 4) (by norm_num) (by norm_num))
    rw [OneSidedLinearAD.agentUtility_apply]
    simp only [M₁, OneSidedLinearAD.ofLinearFisher_disagreement, OneSidedLinearAD.ofLinearFisher_u,
      Pi.zero_apply]
    fin_cases i
    · change 0 < ∑ j : Fin 2, u₁ 0 j * x₁ 0 j; rw [h.1]; simp [x₁, mkX]
    · change 0 < ∑ j : Fin 2, u₁ 1 j * x₁ 1 j; rw [h.2]; simp [x₁, mkX]; norm_num
  have hx₂_feas : M₂.IsStrictlyFeasible x₂ := by
    rw [OneSidedLinearAD.isStrictlyFeasible_iff]
    refine ⟨hmkX_ds (1 / 4) (by norm_num) (by norm_num), fun i ↦ ?_⟩
    have h := hu₂_val x₂ (hmkX_ds (1 / 4) (by norm_num) (by norm_num))
    rw [OneSidedLinearAD.agentUtility_apply]
    simp only [M₂, OneSidedLinearAD.ofLinearFisher_disagreement, OneSidedLinearAD.ofLinearFisher_u,
      Pi.zero_apply]
    fin_cases i
    · change 0 < ∑ j : Fin 2, u₂ 0 j * x₂ 0 j; rw [h.1]; simp [x₂, mkX]; norm_num
    · change 0 < ∑ j : Fin 2, u₂ 1 j * x₂ 1 j; rw [h.2]; simp [x₂, mkX]; norm_num
  have hx₁_opt : M₁.agentUtility x₁ = nashSolution M₁.toNashGame := by
    rw [M₁.eq_nashSolution_iff_isMaxOn_cp hx₁_feas]
    intro y hy
    change M₁.cpObj y ≤ M₁.cpObj x₁
    have hy' := (OneSidedLinearAD.isStrictlyFeasible_iff M₁ y).mp hy
    have hx' := (OneSidedLinearAD.isStrictlyFeasible_iff M₁ x₁).mp hx₁_feas
    have hy_v := hu₁_val y hy'.1
    have hx_v := hu₁_val x₁ hx'.1
    have ht_pos : 0 < y 0 0 := by
      have h := hy'.2 0
      rw [OneSidedLinearAD.agentUtility_apply] at h
      simp only [M₁, OneSidedLinearAD.ofLinearFisher_disagreement,
        OneSidedLinearAD.ofLinearFisher_u, Pi.zero_apply] at h
      linarith [hy_v.1]
    have h2_pos : 0 < 3 - 2 * y 0 0 := by
      have h := hy'.2 1
      rw [OneSidedLinearAD.agentUtility_apply] at h
      simp only [M₁, OneSidedLinearAD.ofLinearFisher_disagreement,
        OneSidedLinearAD.ofLinearFisher_u, Pi.zero_apply] at h
      linarith [hy_v.2]
    have hprod : y 0 0 * (3 - 2 * y 0 0) ≤ (3 / 4 : ℝ) * (3 / 2) := by
      nlinarith [sq_nonneg (y 0 0 - 3 / 4)]
    have hlog := Real.log_le_log (mul_pos ht_pos h2_pos) hprod
    rw [Real.log_mul (ne_of_gt ht_pos) (ne_of_gt h2_pos),
      Real.log_mul (by norm_num) (by norm_num)] at hlog
    have hcp_y : M₁.cpObj y = Real.log (y 0 0) + Real.log (3 - 2 * y 0 0) := by
      rw [OneSidedLinearAD.cpObj_ofLinearFisher, Fin.sum_univ_two, hy_v.1, hy_v.2]
    have hcp_x : M₁.cpObj x₁ = Real.log (3 / 4) + Real.log (3 / 2) := by
      have hx00 : x₁ 0 0 = 3 / 4 := by simp [x₁, mkX]
      rw [OneSidedLinearAD.cpObj_ofLinearFisher, Fin.sum_univ_two, hx_v.1, hx_v.2, hx00]
      norm_num
    linarith
  have hx₂_opt : M₂.agentUtility x₂ = nashSolution M₂.toNashGame := by
    rw [M₂.eq_nashSolution_iff_isMaxOn_cp hx₂_feas]
    intro y hy
    change M₂.cpObj y ≤ M₂.cpObj x₂
    have hy' := (OneSidedLinearAD.isStrictlyFeasible_iff M₂ y).mp hy
    have hx' := (OneSidedLinearAD.isStrictlyFeasible_iff M₂ x₂).mp hx₂_feas
    have hy_v := hu₂_val y hy'.1
    have hx_v := hu₂_val x₂ hx'.1
    have ht_pos : 0 < 1 + y 0 0 := by
      have h := hy'.2 0
      rw [OneSidedLinearAD.agentUtility_apply] at h
      simp only [M₂, OneSidedLinearAD.ofLinearFisher_disagreement,
        OneSidedLinearAD.ofLinearFisher_u, Pi.zero_apply] at h
      linarith [hy_v.1]
    have h2_pos : 0 < 3 - 2 * y 0 0 := by
      have h := hy'.2 1
      rw [OneSidedLinearAD.agentUtility_apply] at h
      simp only [M₂, OneSidedLinearAD.ofLinearFisher_disagreement,
        OneSidedLinearAD.ofLinearFisher_u, Pi.zero_apply] at h
      linarith [hy_v.2]
    have hprod : (1 + y 0 0) * (3 - 2 * y 0 0) ≤ (5 / 4 : ℝ) * (5 / 2) := by
      nlinarith [sq_nonneg (y 0 0 - 1 / 4)]
    have hlog := Real.log_le_log (mul_pos ht_pos h2_pos) hprod
    rw [Real.log_mul (ne_of_gt ht_pos) (ne_of_gt h2_pos),
      Real.log_mul (by norm_num) (by norm_num)] at hlog
    have hcp_y : M₂.cpObj y = Real.log (1 + y 0 0) + Real.log (3 - 2 * y 0 0) := by
      rw [OneSidedLinearAD.cpObj_ofLinearFisher, Fin.sum_univ_two, hy_v.1, hy_v.2]
    have hcp_x : M₂.cpObj x₂ = Real.log (5 / 4) + Real.log (5 / 2) := by
      have hx00 : x₂ 0 0 = 1 / 4 := by simp [x₂, mkX]
      rw [OneSidedLinearAD.cpObj_ofLinearFisher, Fin.sum_univ_two, hx_v.1, hx_v.2, hx00]
      norm_num
    linarith
  refine ⟨M₁, M₂, x₁, x₂, OneSidedLinearAD.ofLinearFisher_disagreement _ _ _,
    OneSidedLinearAD.ofLinearFisher_disagreement _ _ _, fun i j ↦ by
      simp [M₁, M₂, u₂], hx₁_feas, hx₁_opt, hx₂_feas, hx₂_opt, ?_⟩
  intro y hy heq hyeq
  subst hyeq
  have h0 := congr_fun (heq.trans hx₂_opt.symm) 0
  rw [OneSidedLinearAD.agentUtility_apply, OneSidedLinearAD.agentUtility_apply] at h0
  simp only [M₂, OneSidedLinearAD.ofLinearFisher_u] at h0
  have hx1' := (OneSidedLinearAD.isStrictlyFeasible_iff M₁ x₁).mp hx₁_feas
  have hx2' := (OneSidedLinearAD.isStrictlyFeasible_iff M₂ x₂).mp hx₂_feas
  have h1 := (hu₂_val x₁ hx1'.1).1
  have h2 := (hu₂_val x₂ hx2'.1).1
  have hx10 : x₁ 0 0 = 3 / 4 := by simp [x₁, mkX]
  have hx20 : x₂ 0 0 = 1 / 4 := by simp [x₂, mkX]
  linarith

end HyllandZeckhauser

/-! ### Example 1 (`ex.GTV`, `main.tex:521-526`): Cardinal vs Ordinal Utilities -/

section ExampleGTV

/-- Utility matrix of Example 1 (`ex.GTV`, `main.tex:521-526`) on $100$ agents and $100$ goods:
$A_1 = \{0\}$ ($1\%$), $A_2 = \{1, \dots, 99\}$ ($99\%$);
$T_1 = \{0\}$ ($1\%$), $T_2 = \{1, \dots, 97\}$ ($97\%$), $T_3 = \{98, 99\}$ ($2\%$). -/
def exGTVUtility (ε : ℝ) : Matrix (Fin 100) (Fin 100) ℝ :=
  Matrix.of fun i j ↦
    if j.val = 0 then 1
    else if j.val ≤ 97 then (if i.val = 0 then ε else 1 - ε)
    else 0

/-- Exact HZ equilibrium prices for Example 1 (`ex.GTV`):
$p(T_1) = \frac{100}{98 - 97\varepsilon}$, $p(T_2) = \frac{100(1-\varepsilon)}{98 - 97\varepsilon}$,
$p(T_3) = 0$. -/
noncomputable def exGTVPrice (ε : ℝ) (j : Fin 100) : ℝ :=
  if j.val = 0 then 100 / (98 - 97 * ε)
  else if j.val ≤ 97 then 100 * (1 - ε) / (98 - 97 * ε)
  else 0

/-- Exact HZ equilibrium fractional perfect matching for Example 1 (`ex.GTV`). -/
noncomputable def exGTVAlloc (ε : ℝ) : Matrix (Fin 100) (Fin 100) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then
      if j.val = 0 then (98 - 97 * ε) / 100
      else if j.val ≤ 97 then 0
      else (2 + 97 * ε) / 200
    else
      if j.val = 0 then (2 + 97 * ε) / 9900
      else if j.val ≤ 97 then 1 / 99
      else (198 - 97 * ε) / 19800

/-- Every agent in Example 1 (`ex.GTV`) has the exact same strict ordinal ranking
$T_1 \succ T_2 \succ T_3$ whenever $0 < \varepsilon < 1/2$ (`main.tex:525`). -/
theorem exGTV_same_ordinal_order {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (i j₁ j₂ j₃ : Fin 100) (hj₁ : j₁.val = 0) (hj₂ : 1 ≤ j₂.val ∧ j₂.val ≤ 97)
    (hj₃ : 98 ≤ j₃.val) :
    exGTVUtility ε i j₃ < exGTVUtility ε i j₂ ∧
      exGTVUtility ε i j₂ < exGTVUtility ε i j₁ := by
  have hj₂_ne0 : j₂.val ≠ 0 := by omega
  have hj₃_ne0 : j₃.val ≠ 0 := by omega
  have hj₃_gt : ¬ j₃.val ≤ 97 := by omega
  simp only [exGTVUtility, Matrix.of_apply, hj₁, ↓reduceIte, hj₂_ne0, hj₂.2, hj₃_ne0, hj₃_gt]
  split_ifs <;> constructor <;> linarith

/-- Helper summing a function on `Fin 100` that depends only on the three good types
$T_1 = \{0\}$, $T_2 = \{1, \dots, 97\}$, $T_3 = \{98, 99\}$. -/
private theorem sum_fin100_threeTypes (c₁ c₂ c₃ : ℝ) :
    ∑ j : Fin 100, (if j.val = 0 then c₁ else if j.val ≤ 97 then c₂ else c₃) =
      c₁ + 97 * c₂ + 2 * c₃ := by
  have hpart : ∀ f : Fin 100 → ℝ,
      ∑ j : Fin 100, f j =
        (∑ j : Fin 100 with j.val = 0, f j) +
        (∑ j : Fin 100 with j.val ≠ 0 ∧ j.val ≤ 97, f j) +
        (∑ j : Fin 100 with ¬ j.val ≤ 97, f j) := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 100 ↦ j.val = 0)]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin 100 ↦ ¬ j.val = 0), f j =
        (∑ j : Fin 100 with j.val ≠ 0 ∧ j.val ≤ 97, f j) +
        (∑ j : Fin 100 with ¬ j.val ≤ 97, f j) := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter fun j : Fin 100 ↦ ¬ j.val = 0) (fun j : Fin 100 ↦ j.val ≤ 97)]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j; simp [Finset.mem_filter]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
    rw [h2, add_assoc]
  rw [hpart]
  have h1 : (∑ j : Fin 100 with j.val = 0,
      if j.val = 0 then c₁ else if j.val ≤ 97 then c₂ else c₃) = c₁ := by
    have hs : (Finset.univ.filter fun j : Fin 100 ↦ j.val = 0) = {0} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_zero]
    rw [hs, Finset.sum_singleton]; simp
  have h2 : (∑ j : Fin 100 with j.val ≠ 0 ∧ j.val ≤ 97,
      if j.val = 0 then c₁ else if j.val ≤ 97 then c₂ else c₃) = 97 * c₂ := by
    have hval : ∑ j : Fin 100 with j.val ≠ 0 ∧ j.val ≤ 97,
        (if j.val = 0 then c₁ else if j.val ≤ 97 then c₂ else c₃) =
        ∑ _j : Fin 100 with _j.val ≠ 0 ∧ _j.val ≤ 97, c₂ := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [hj.1, hj.2]
    rw [hval, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun j : Fin 100 ↦ j.val ≠ 0 ∧ j.val ≤ 97).card = 97 := by
      decide
    rw [hcard]; norm_num
  have h3 : (∑ j : Fin 100 with ¬ j.val ≤ 97,
      if j.val = 0 then c₁ else if j.val ≤ 97 then c₂ else c₃) = 2 * c₃ := by
    have hval : ∑ j : Fin 100 with ¬ j.val ≤ 97,
        (if j.val = 0 then c₁ else if j.val ≤ 97 then c₂ else c₃) =
        ∑ _j : Fin 100 with ¬ _j.val ≤ 97, c₃ := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hne0 : j.val ≠ 0 := by omega
      simp [hne0, hj]
    rw [hval, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun j : Fin 100 ↦ ¬ j.val ≤ 97).card = 2 := by
      decide
    rw [hcard]; norm_num
  rw [h1, h2, h3]

/-- Helper summing a function on `Fin 100` that takes one value at `i = 0` and another for
`i ≠ 0`. -/
private theorem sum_fin100_twoAgentTypes (c₁ c₂ : ℝ) :
    ∑ i : Fin 100, (if i.val = 0 then c₁ else c₂) = c₁ + 99 * c₂ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin 100 ↦ i.val = 0)]
  have h1 : (∑ i : Fin 100 with i.val = 0, if i.val = 0 then c₁ else c₂) = c₁ := by
    have hs : (Finset.univ.filter fun i : Fin 100 ↦ i.val = 0) = {0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_zero]
    rw [hs, Finset.sum_singleton]; simp
  have h2 : (∑ i : Fin 100 with ¬ i.val = 0, if i.val = 0 then c₁ else c₂) = 99 * c₂ := by
    have hval : ∑ i : Fin 100 with ¬ i.val = 0, (if i.val = 0 then c₁ else c₂) =
        ∑ _i : Fin 100 with ¬ _i.val = 0, c₂ := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [hi]
    rw [hval, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun i : Fin 100 ↦ ¬ i.val = 0).card = 99 := by decide
    rw [hcard]; norm_num
  rw [h1, h2]

/-- **Example 1 (`ex.GTV`, `main.tex:521-526`)**: for every $0 < \varepsilon < 1/2$,
`(exGTVAlloc ε, exGTVPrice ε)` is an exact Hylland–Zeckhauser equilibrium with $p(T_3) = 0$,
allocating $(98 - 97\varepsilon)/100$ of $T_1$ and $0$ of $T_2$ to $A_1$, and $97/99$ total share
of $T_2$ to each agent in $A_2$. -/
theorem exGTV_hzEquilibrium {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    IsHZEquilibrium (exGTVUtility ε) (exGTVAlloc ε) (exGTVPrice ε) ∧
      (∀ j : Fin 100, 98 ≤ j.val → exGTVPrice ε j = 0) ∧
      exGTVAlloc ε 0 0 = (98 - 97 * ε) / 100 ∧
      (∀ j : Fin 100, 1 ≤ j.val → j.val ≤ 97 → exGTVAlloc ε 0 j = 0) := by
  have hden_pos : 0 < 98 - 97 * ε := by linarith
  have hden_ne : 98 - 97 * ε ≠ 0 := ne_of_gt hden_pos
  have hds : IsFractionalPerfectMatching (exGTVAlloc ε) := by
    rw [isFractionalPerfectMatching_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · simp only [exGTVAlloc, Matrix.of_apply]
      split_ifs <;> linarith
    · simp only [exGTVAlloc, Matrix.of_apply]
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]
        rw [sum_fin100_threeTypes]; ring
      · simp only [hi, ↓reduceIte]
        rw [sum_fin100_threeTypes]; ring
    · simp only [exGTVAlloc, Matrix.of_apply]
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte]
        rw [sum_fin100_twoAgentTypes]; ring
      · by_cases hj97 : j.val ≤ 97
        · simp only [hj0, hj97, ↓reduceIte]
          rw [sum_fin100_twoAgentTypes]; ring
        · simp only [hj0, hj97, ↓reduceIte]
          rw [sum_fin100_twoAgentTypes]; ring
  have hp_nn : ∀ j : Fin 100, 0 ≤ exGTVPrice ε j := fun j ↦ by
    simp only [exGTVPrice]
    split_ifs
    · exact div_nonneg (by norm_num) (le_of_lt hden_pos)
    · exact div_nonneg (by nlinarith) (le_of_lt hden_pos)
    · exact le_rfl
  have hbud : ∀ i : Fin 100, ∑ j : Fin 100, exGTVPrice ε j * exGTVAlloc ε i j = 1 := by
    intro i
    by_cases hi : i.val = 0
    · have hcongr : ∑ j : Fin 100, exGTVPrice ε j * exGTVAlloc ε i j =
          ∑ j : Fin 100, (if j.val = 0 then (100 / (98 - 97 * ε)) * ((98 - 97 * ε) / 100)
            else if j.val ≤ 97 then 0 else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [exGTVPrice, exGTVAlloc, Matrix.of_apply, hi, ↓reduceIte]
        split_ifs <;> ring
      rw [hcongr, sum_fin100_threeTypes]
      field_simp
      ring
    · have hcongr : ∑ j : Fin 100, exGTVPrice ε j * exGTVAlloc ε i j =
          ∑ j : Fin 100,
            (if j.val = 0 then (100 / (98 - 97 * ε)) * ((2 + 97 * ε) / 9900)
            else if j.val ≤ 97 then (100 * (1 - ε) / (98 - 97 * ε)) * (1 / 99) else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [exGTVPrice, exGTVAlloc, Matrix.of_apply, hi, ↓reduceIte]
        split_ifs <;> ring
      rw [hcongr, sum_fin100_threeTypes]
      field_simp
      ring
  have hutil : ∀ i : Fin 100,
      ∑ j : Fin 100, exGTVUtility ε i j * exGTVAlloc ε i j = (98 - 97 * ε) / 100 := by
    intro i
    by_cases hi : i.val = 0
    · have hcongr : ∑ j : Fin 100, exGTVUtility ε i j * exGTVAlloc ε i j =
          ∑ j : Fin 100, (if j.val = 0 then (98 - 97 * ε) / 100
            else if j.val ≤ 97 then 0 else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [exGTVUtility, exGTVAlloc, Matrix.of_apply, hi, ↓reduceIte]
        split_ifs <;> ring
      rw [hcongr, sum_fin100_threeTypes]; ring
    · have hcongr : ∑ j : Fin 100, exGTVUtility ε i j * exGTVAlloc ε i j =
          ∑ j : Fin 100, (if j.val = 0 then (2 + 97 * ε) / 9900
            else if j.val ≤ 97 then (1 - ε) * (1 / 99) else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [exGTVUtility, exGTVAlloc, Matrix.of_apply, hi, ↓reduceIte]
        split_ifs <;> ring
      rw [hcongr, sum_fin100_threeTypes]; ring
  have hopt : ∀ (i : Fin 100) (b : Fin 100 → ℝ),
      (∀ j, 0 ≤ b j) → (∑ j : Fin 100, b j = 1) →
      (∑ j : Fin 100, exGTVPrice ε j * b j ≤ 1) →
      ∑ j : Fin 100, exGTVUtility ε i j * b j ≤
        ∑ j : Fin 100, exGTVUtility ε i j * exGTVAlloc ε i j := by
    intro i b hb_nn _ hb_bud
    rw [hutil i]
    have hpoint : ∀ j : Fin 100,
        exGTVUtility ε i j ≤ ((98 - 97 * ε) / 100) * exGTVPrice ε j := by
      intro j
      simp only [exGTVUtility, exGTVPrice, Matrix.of_apply]
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceIte]
        have : (98 - 97 * ε) / 100 * (100 / (98 - 97 * ε)) = 1 := by field_simp
        linarith
      · by_cases hj97 : j.val ≤ 97
        · simp only [hj0, hj97, ↓reduceIte]
          have : (98 - 97 * ε) / 100 * (100 * (1 - ε) / (98 - 97 * ε)) = 1 - ε := by field_simp
          split_ifs <;> linarith
        · simp [hj0, hj97]
    calc
      ∑ j : Fin 100, exGTVUtility ε i j * b j ≤
          ∑ j : Fin 100, (((98 - 97 * ε) / 100) * exGTVPrice ε j) * b j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hpoint j) (hb_nn j)
      _ = ((98 - 97 * ε) / 100) * ∑ j : Fin 100, exGTVPrice ε j * b j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ((98 - 97 * ε) / 100) * 1 :=
        mul_le_mul_of_nonneg_left hb_bud (div_nonneg (le_of_lt hden_pos) (by norm_num))
      _ = (98 - 97 * ε) / 100 := mul_one _
  refine ⟨⟨hds, hp_nn, fun i ↦ le_of_eq (hbud i), hopt⟩, fun j hj ↦ ?_, ?_, fun j hj1 hj97 ↦ ?_⟩
  · have hne0 : j.val ≠ 0 := by omega
    have hnot97 : ¬ j.val ≤ 97 := by omega
    simp [exGTVPrice, hne0, hnot97]
  · simp [exGTVAlloc]
  · have hne0 : j ≠ 0 := by intro h; subst h; omega
    simp [exGTVAlloc, hne0, hj97]

end ExampleGTV

end Papers.arxiv_2105_10704
