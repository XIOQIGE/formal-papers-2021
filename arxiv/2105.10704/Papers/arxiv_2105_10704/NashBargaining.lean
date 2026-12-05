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

public import CslibFrontier.GameTheory.Cooperative.ShapleyValue
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The $n$-Person Nash Bargaining Game

Formalization of Section 2.1 (`sec.Nash`), Theorem 2 (`thm.nash`, Nash 1953), and the
convex program (`eq.CP-Nash`) of Hosseini and Vazirani, *Nash-Bargaining-Based Models for
Matching Markets: One-Sided and Two-Sided; Fisher and Arrow-Debreu* (`arXiv:2105.10704`,
`main.tex:532-574`).

## Main definitions

* `Papers.arxiv_2105_10704.NashBargainingGame`: a feasible $n$-person Nash bargaining game
  $(\mathcal{N}, c)$ with compact, convex $\mathcal{N} \subseteq \mathbb{R}_+^n$ and
  $c \in \mathcal{N}$.
* `Papers.arxiv_2105_10704.NashBargainingGame.nashProduct`: the Nash product
  $\prod_{i} (v_i - c_i)$.
* `Papers.arxiv_2105_10704.NashBargainingGame.logNashObj`: the concave log-Nash objective
  $\sum_{i} \log(v_i - c_i)$ (`eq.CP-Nash`).
* `Papers.arxiv_2105_10704.nashSolution`: the unique Nash bargaining solution of a feasible
  $n$-person game.
* `Papers.arxiv_2105_10704.IsSolutionRule`, `IsParetoOptimal`, `IsSymmetric`,
  `IsAffineInvariant`, `SatisfiesIIA`: the four Nash bargaining axioms.

## Main results

* `Papers.arxiv_2105_10704.nashSolution_firstOrder`: first-order optimality inequality
  $\sum_i (w_i - v^*_i) / (v^*_i - c_i) \le 0$ for every $w \in \mathcal{N}$.
* `Papers.arxiv_2105_10704.eq_nashSolution_iff_isMaxOn_logNashObj`: equivalence between
  maximizing the Nash product and the convex program (`eq.CP-Nash`).
* `Papers.arxiv_2105_10704.thm_nash`: Theorem 2 (`thm.nash`), axiomatic existence and
  uniqueness of the $n$-person Nash bargaining solution.
* `Papers.arxiv_2105_10704.nashSolution_fin2_eq_cslib`: bridge identifying the $2$-player
  instance with `Cslib.GameTheory.nashBargainingSolution`.
-/

public section

namespace Papers.arxiv_2105_10704

open scoped BigOperators Topology

/-- A feasible $n$-person Nash bargaining game $(\mathcal{N}, c)$ (`main.tex:536-539`), where
$\mathcal{N} \subseteq \mathbb{R}_+^\iota$ is compact and convex, $c \in \mathcal{N}$, and there
exists $v \in \mathcal{N}$ strictly improving on $c$ for every agent. -/
@[ext]
structure NashBargainingGame (ι : Type*) where
  /-- Feasible set $\mathcal{N} \subseteq \mathbb{R}_+^\iota$ of simultaneously achievable
  utility vectors. -/
  feasible : Set (ι → ℝ)
  /-- Disagreement utility vector $c \in \mathcal{N}$. -/
  disagreement : ι → ℝ
  /-- All feasible utility vectors are coordinatewise nonnegative
  ($\mathcal{N} \subseteq \mathbb{R}_+^\iota$). -/
  subset_nonneg : ∀ v ∈ feasible, ∀ i, 0 ≤ v i
  /-- The disagreement point belongs to the feasible set. -/
  disagreement_mem : disagreement ∈ feasible
  /-- The feasible set is convex. -/
  convex : Convex ℝ feasible
  /-- The feasible set is compact. -/
  isCompact : IsCompact feasible
  /-- Feasibility (strict individual rationality): some feasible vector strictly dominates $c$. -/
  exists_strictlyIR : ∃ v ∈ feasible, ∀ i, disagreement i < v i

namespace NashBargainingGame

variable {ι : Type*}

/-- Every coordinate of the disagreement point is nonnegative. -/
theorem disagreement_nonneg (G : NashBargainingGame ι) (i : ι) : 0 ≤ G.disagreement i :=
  G.subset_nonneg G.disagreement G.disagreement_mem i

/-- The individually rational subset $\{v \in \mathcal{N} \mid \forall i,\, c_i \le v_i\}$. -/
def individuallyRational (G : NashBargainingGame ι) : Set (ι → ℝ) :=
  {v ∈ G.feasible | ∀ i, G.disagreement i ≤ v i}

/-- Membership in `individuallyRational`. -/
theorem mem_individuallyRational {G : NashBargainingGame ι} {v : ι → ℝ} :
    v ∈ G.individuallyRational ↔ v ∈ G.feasible ∧ ∀ i, G.disagreement i ≤ v i := by
  rfl

/-- The strictly individually rational subset
$\{v \in \mathcal{N} \mid \forall i,\, c_i < v_i\}$. -/
def strictlyIR (G : NashBargainingGame ι) : Set (ι → ℝ) :=
  {v ∈ G.feasible | ∀ i, G.disagreement i < v i}

/-- Membership in `strictlyIR`. -/
theorem mem_strictlyIR {G : NashBargainingGame ι} {v : ι → ℝ} :
    v ∈ G.strictlyIR ↔ v ∈ G.feasible ∧ ∀ i, G.disagreement i < v i := by
  rfl

/-- Every strictly individually rational vector is individually rational. -/
theorem strictlyIR_subset_individuallyRational (G : NashBargainingGame ι) :
    G.strictlyIR ⊆ G.individuallyRational :=
  fun _ hv ↦ ⟨hv.1, fun i ↦ le_of_lt (hv.2 i)⟩

/-- The disagreement point belongs to `individuallyRational`. -/
theorem disagreement_mem_individuallyRational (G : NashBargainingGame ι) :
    G.disagreement ∈ G.individuallyRational :=
  ⟨G.disagreement_mem, fun _ ↦ le_rfl⟩

/-- `individuallyRational` is nonempty. -/
theorem individuallyRational_nonempty (G : NashBargainingGame ι) :
    G.individuallyRational.Nonempty :=
  ⟨G.disagreement, G.disagreement_mem_individuallyRational⟩

/-- `strictlyIR` is nonempty by feasibility. -/
theorem strictlyIR_nonempty (G : NashBargainingGame ι) : G.strictlyIR.Nonempty :=
  G.exists_strictlyIR

/-- `individuallyRational` is compact. -/
theorem isCompact_individuallyRational (G : NashBargainingGame ι) :
    IsCompact G.individuallyRational := by
  have hclosed : IsClosed {v : ι → ℝ | ∀ i, G.disagreement i ≤ v i} := by
    have : {v : ι → ℝ | ∀ i, G.disagreement i ≤ v i} =
        ⋂ i : ι, {v : ι → ℝ | G.disagreement i ≤ v i} := by
      ext v; simp
    rw [this]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  exact G.isCompact.inter_right hclosed

/-- `individuallyRational` is convex. -/
theorem convex_individuallyRational (G : NashBargainingGame ι) :
    Convex ℝ G.individuallyRational := by
  change Convex ℝ (G.feasible ∩ {v : ι → ℝ | ∀ i, G.disagreement i ≤ v i})
  refine G.convex.inter ?_
  intro x hx y hy a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    G.disagreement i = (a + b) * G.disagreement i := by rw [hab, one_mul]
    _ = a * G.disagreement i + b * G.disagreement i := add_mul a b _
    _ ≤ a * x i + b * y i :=
      add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)

/-- `strictlyIR` is convex. -/
theorem convex_strictlyIR (G : NashBargainingGame ι) : Convex ℝ G.strictlyIR := by
  change Convex ℝ (G.feasible ∩ {v : ι → ℝ | ∀ i, G.disagreement i < v i})
  refine G.convex.inter ?_
  intro x hx y hy a b ha hb hab i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h2 : b * G.disagreement i ≤ b * y i := mul_le_mul_of_nonneg_left (le_of_lt (hy i)) hb
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy i
  · have h1' : a * G.disagreement i < a * x i := mul_lt_mul_of_pos_left (hx i) ha_pos
    calc
      G.disagreement i = (a + b) * G.disagreement i := by rw [hab, one_mul]
      _ = a * G.disagreement i + b * G.disagreement i := add_mul a b _
      _ < a * x i + b * y i := add_lt_add_of_lt_of_le h1' h2

/-- The Nash product $\prod_{i \in \iota} (v_i - c_i)$ (`main.tex:561`). -/
def nashProduct [Fintype ι] (G : NashBargainingGame ι) (v : ι → ℝ) : ℝ :=
  ∏ i : ι, (v i - G.disagreement i)

/-- Formula for `nashProduct`. -/
theorem nashProduct_apply [Fintype ι] (G : NashBargainingGame ι) (v : ι → ℝ) :
    G.nashProduct v = ∏ i : ι, (v i - G.disagreement i) := by
  rfl

/-- `nashProduct` is continuous. -/
@[fun_prop]
theorem continuous_nashProduct [Fintype ι] (G : NashBargainingGame ι) :
    Continuous G.nashProduct :=
  continuous_finsetProd _ fun i _ ↦ (continuous_apply i).sub continuous_const

/-- `nashProduct` is strictly positive on `strictlyIR`. -/
theorem nashProduct_pos_of_mem_strictlyIR [Fintype ι] {G : NashBargainingGame ι} {v : ι → ℝ}
    (hv : v ∈ G.strictlyIR) : 0 < G.nashProduct v :=
  Finset.prod_pos fun i _ ↦ sub_pos.mpr (hv.2 i)

/-- The concave log-Nash objective $\sum_{i \in \iota} \log(v_i - c_i)$ (`eq.CP-Nash`,
`main.tex:566`). -/
noncomputable def logNashObj [Fintype ι] (G : NashBargainingGame ι) (v : ι → ℝ) : ℝ :=
  ∑ i : ι, Real.log (v i - G.disagreement i)

/-- Formula for `logNashObj`. -/
theorem logNashObj_apply [Fintype ι] (G : NashBargainingGame ι) (v : ι → ℝ) :
    G.logNashObj v = ∑ i : ι, Real.log (v i - G.disagreement i) := by
  rfl

/-- On `strictlyIR`, $\exp(\text{logNashObj}(v)) = \text{nashProduct}(v)$. -/
theorem exp_logNashObj [Fintype ι] {G : NashBargainingGame ι} {v : ι → ℝ}
    (hv : v ∈ G.strictlyIR) : Real.exp (G.logNashObj v) = G.nashProduct v := by
  rw [logNashObj, Real.exp_sum, nashProduct]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact Real.exp_log (sub_pos.mpr (hv.2 i))

/-- On `strictlyIR`, $\log(\text{nashProduct}(v)) = \text{logNashObj}(v)$. -/
theorem log_nashProduct [Fintype ι] {G : NashBargainingGame ι} {v : ι → ℝ}
    (hv : v ∈ G.strictlyIR) : Real.log (G.nashProduct v) = G.logNashObj v := by
  rw [← exp_logNashObj hv, Real.log_exp]

/-- The log-Nash objective is strictly concave on $\{v \mid \forall i,\, c_i < v_i\}$
(`main.tex:564`). -/
theorem strictConcaveOn_logNashObj [Fintype ι] (G : NashBargainingGame ι) :
    StrictConcaveOn ℝ {v : ι → ℝ | ∀ i, G.disagreement i < v i} G.logNashObj := by
  have hconv : Convex ℝ {v : ι → ℝ | ∀ i, G.disagreement i < v i} := by
    intro x hx y hy a b ha hb hab i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy i
    · calc
        G.disagreement i = (a + b) * G.disagreement i := by rw [hab, one_mul]
        _ = a * G.disagreement i + b * G.disagreement i := add_mul a b _
        _ < a * x i + b * y i :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx i) ha_pos)
            (mul_le_mul_of_nonneg_left (le_of_lt (hy i)) hb)
  refine ⟨hconv, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hne : ∃ i₀ : ι, x i₀ ≠ y i₀ := by
    by_contra h
    push Not at h
    exact hxy (funext h)
  rcases hne with ⟨i₀, hi₀⟩
  simp only [logNashObj, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hstep : a * Real.log (x i - G.disagreement i) + b * Real.log (y i - G.disagreement i) ≤
        Real.log (a * (x i - G.disagreement i) + b * (y i - G.disagreement i)) :=
      strictConcaveOn_log_Ioi.concaveOn.2 (sub_pos.mpr (hx i)) (sub_pos.mpr (hy i))
        (le_of_lt ha) (le_of_lt hb) hab
    have heq : a * (x i - G.disagreement i) + b * (y i - G.disagreement i) =
        (a • x + b • y) i - G.disagreement i := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        a * (x i - G.disagreement i) + b * (y i - G.disagreement i) =
            a * x i + b * y i - (a + b) * G.disagreement i := by ring
        _ = a * x i + b * y i - G.disagreement i := by rw [hab, one_mul]
    rwa [heq] at hstep
  · have hsub_ne : x i₀ - G.disagreement i₀ ≠ y i₀ - G.disagreement i₀ := by
      intro h; exact hi₀ (by linarith)
    have hstep : a * Real.log (x i₀ - G.disagreement i₀) +
          b * Real.log (y i₀ - G.disagreement i₀) <
        Real.log (a * (x i₀ - G.disagreement i₀) + b * (y i₀ - G.disagreement i₀)) :=
      strictConcaveOn_log_Ioi.2 (sub_pos.mpr (hx i₀)) (sub_pos.mpr (hy i₀)) hsub_ne ha hb hab
    have heq : a * (x i₀ - G.disagreement i₀) + b * (y i₀ - G.disagreement i₀) =
        (a • x + b • y) i₀ - G.disagreement i₀ := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        a * (x i₀ - G.disagreement i₀) + b * (y i₀ - G.disagreement i₀) =
            a * x i₀ + b * y i₀ - (a + b) * G.disagreement i₀ := by ring
        _ = a * x i₀ + b * y i₀ - G.disagreement i₀ := by rw [hab, one_mul]
    rwa [heq] at hstep

/-- Renumbering players by a permutation $\sigma \in S_\iota$ (`main.tex:546`):
$(\sigma \cdot v)_i = v_{\sigma^{-1}(i)}$. -/
def permuteVec (σ : Equiv.Perm ι) (v : ι → ℝ) : ι → ℝ :=
  fun i ↦ v (σ.symm i)

/-- Formula for `permuteVec`. -/
@[simp]
theorem permuteVec_apply (σ : Equiv.Perm ι) (v : ι → ℝ) (i : ι) :
    permuteVec σ v i = v (σ.symm i) := by
  rfl

/-- `permuteVec` is a homeomorphism on $\mathbb{R}^\iota$. -/
def permuteHomeomorph (σ : Equiv.Perm ι) : (ι → ℝ) ≃ₜ (ι → ℝ) where
  toFun := permuteVec σ
  invFun := permuteVec σ.symm
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp
  continuous_toFun := continuous_pi fun i ↦ continuous_apply (σ.symm i)
  continuous_invFun := continuous_pi fun i ↦ continuous_apply (σ i)

/-- Permute the players of a Nash bargaining game (`main.tex:546`). -/
def mapPerm (G : NashBargainingGame ι) (σ : Equiv.Perm ι) : NashBargainingGame ι where
  feasible := permuteVec σ '' G.feasible
  disagreement := permuteVec σ G.disagreement
  subset_nonneg := by
    rintro _ ⟨v, hv, rfl⟩ i
    exact G.subset_nonneg v hv (σ.symm i)
  disagreement_mem := ⟨G.disagreement, G.disagreement_mem, rfl⟩
  convex := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, G.convex hx hy ha hb hab, ?_⟩
    ext i; simp [permuteVec]
  isCompact := G.isCompact.image (permuteHomeomorph σ).continuous
  exists_strictlyIR := by
    rcases G.exists_strictlyIR with ⟨v, hv, hlt⟩
    exact ⟨permuteVec σ v, ⟨v, hv, rfl⟩, fun i ↦ hlt (σ.symm i)⟩

/-- Positive coordinatewise affine map $v_i \mapsto a_i v_i + b_i$ (`main.tex:548-550`). -/
def affineVec (a b v : ι → ℝ) : ι → ℝ :=
  fun i ↦ a i * v i + b i

/-- Formula for `affineVec`. -/
@[simp]
theorem affineVec_apply (a b v : ι → ℝ) (i : ι) :
    affineVec a b v i = a i * v i + b i := by
  rfl

/-- Coordinatewise affine map is injective when every scaling factor is positive. -/
theorem affineVec_injective {a : ι → ℝ} (ha : ∀ i, 0 < a i) (b : ι → ℝ) :
    Function.Injective (affineVec a b) := by
  intro x y hxy
  ext i
  have hi := congr_fun hxy i
  simp only [affineVec_apply] at hi
  exact mul_left_cancel₀ (ne_of_gt (ha i)) (by linarith)

/-- Positive affine transformation of a Nash bargaining game preserving $\mathbb{R}_+^\iota$
(`main.tex:548-550`). -/
def mapAffine (G : NashBargainingGame ι) (a b : ι → ℝ) (ha : ∀ i, 0 < a i)
    (hnn : ∀ v ∈ G.feasible, ∀ i, 0 ≤ a i * v i + b i) : NashBargainingGame ι where
  feasible := affineVec a b '' G.feasible
  disagreement := affineVec a b G.disagreement
  subset_nonneg := by
    rintro _ ⟨v, hv, rfl⟩ i
    exact hnn v hv i
  disagreement_mem := ⟨G.disagreement, G.disagreement_mem, rfl⟩
  convex := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
    refine ⟨s • x + t • y, G.convex hx hy hs ht hst, ?_⟩
    ext i
    simp only [affineVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      a i * (s * x i + t * y i) + b i =
          a i * (s * x i + t * y i) + (s + t) * b i := by rw [hst, one_mul]
      _ = s * (a i * x i + b i) + t * (a i * y i + b i) := by ring
  isCompact :=
    G.isCompact.image (continuous_pi fun i ↦ (continuous_const.mul (continuous_apply i)).add
      continuous_const)
  exists_strictlyIR := by
    rcases G.exists_strictlyIR with ⟨v, hv, hlt⟩
    refine ⟨affineVec a b v, ⟨v, hv, rfl⟩, fun i ↦ ?_⟩
    simp only [affineVec_apply]
    linarith [mul_lt_mul_of_pos_left (hlt i) (ha i)]

/-- Existence of a maximizer of the Nash product on `individuallyRational`. -/
theorem exists_isMaxOn_nashProduct [Fintype ι] (G : NashBargainingGame ι) :
    ∃ v ∈ G.individuallyRational, IsMaxOn G.nashProduct G.individuallyRational v :=
  G.isCompact_individuallyRational.exists_isMaxOn G.individuallyRational_nonempty
    G.continuous_nashProduct.continuousOn

/-- Any maximizer of `nashProduct` on `individuallyRational` lies in `strictlyIR`. -/
theorem mem_strictlyIR_of_isMaxOn_nashProduct [Fintype ι] {G : NashBargainingGame ι} {v : ι → ℝ}
    (hv : v ∈ G.individuallyRational) (hmax : IsMaxOn G.nashProduct G.individuallyRational v) :
    v ∈ G.strictlyIR := by
  rcases G.exists_strictlyIR with ⟨v₀, hv₀, hlt₀⟩
  have hpos₀ : 0 < G.nashProduct v₀ :=
    G.nashProduct_pos_of_mem_strictlyIR ⟨hv₀, hlt₀⟩
  have hle : G.nashProduct v₀ ≤ G.nashProduct v :=
    hmax (G.strictlyIR_subset_individuallyRational ⟨hv₀, hlt₀⟩)
  have hpos : 0 < G.nashProduct v := lt_of_lt_of_le hpos₀ hle
  refine ⟨hv.1, fun i ↦ ?_⟩
  rcases eq_or_lt_of_le (hv.2 i) with heq | hlt
  · exfalso
    have hzero : G.nashProduct v = 0 := by
      rw [nashProduct]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by linarith)
    linarith
  · exact hlt

/-- First-order optimality condition: at any Nash-product maximizer $v^*$,
$\sum_i (w_i - v^*_i) / (v^*_i - c_i) \le 0$ for every $w \in \mathcal{N}$. -/
theorem sum_div_sub_le_zero_of_isMaxOn_nashProduct [Fintype ι] {G : NashBargainingGame ι}
    {v : ι → ℝ} (hv : v ∈ G.individuallyRational)
    (hmax : IsMaxOn G.nashProduct G.individuallyRational v)
    {w : ι → ℝ} (hw : w ∈ G.feasible) :
    ∑ i : ι, (w i - v i) / (v i - G.disagreement i) ≤ 0 := by
  classical
  have hv_str : v ∈ G.strictlyIR := mem_strictlyIR_of_isMaxOn_nashProduct hv hmax
  have hv_pos : ∀ i, 0 < v i - G.disagreement i := fun i ↦ sub_pos.mpr (hv_str.2 i)
  -- For small `t ≥ 0`, `(1 - t) • v + t • w` stays in `strictlyIR`.
  have hε : ∃ ε > 0, ε ≤ 1 ∧ ∀ t ∈ Set.Icc (0 : ℝ) ε, ∀ i : ι,
      G.disagreement i < (1 - t) * v i + t * w i := by
    by_cases hne : (Finset.univ : Finset ι).Nonempty
    · let Sδ := Finset.univ.image fun i : ι ↦ v i - G.disagreement i
      let δ : ℝ := Sδ.min' (hne.image _)
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_min'_iff]
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
        exact hv_pos i
      let SM := Finset.univ.image fun i : ι ↦ |w i - v i|
      have hSM_ne : SM.Nonempty := hne.image _
      let M : ℝ := SM.max' hSM_ne + 1
      have hM_pos : 0 < M := by
        obtain ⟨i₀, hi₀⟩ := hne
        have h0 : |w i₀ - v i₀| ≤ SM.max' hSM_ne :=
          Finset.le_max' SM |w i₀ - v i₀| (Finset.mem_image_of_mem _ hi₀)
        linarith [abs_nonneg (w i₀ - v i₀)]
      refine ⟨min 1 (δ / (2 * M)), lt_min zero_lt_one (div_pos hδ_pos (by linarith)),
        min_le_left _ _, fun t ht i ↦ ?_⟩
      have hδi : δ ≤ v i - G.disagreement i :=
        Finset.min'_le Sδ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have hMi : |w i - v i| ≤ M := by
        have h1 : |w i - v i| ≤ SM.max' hSM_ne :=
          Finset.le_max' SM |w i - v i| (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        linarith
      have htM : t * |w i - v i| ≤ δ / 2 := by
        calc
          t * |w i - v i| ≤ (δ / (2 * M)) * M :=
            mul_le_mul (le_trans ht.2 (min_le_right _ _)) hMi (abs_nonneg _)
              (le_of_lt (div_pos hδ_pos (by linarith)))
          _ = δ / 2 := by field_simp
      have hneg : -(t * |w i - v i|) ≤ t * (w i - v i) := by
        have := neg_abs_le (w i - v i)
        nlinarith [ht.1]
      linarith
    · refine ⟨1, zero_lt_one, le_rfl, fun _ _ i ↦ False.elim (hne ⟨i, Finset.mem_univ i⟩)⟩
  rcases hε with ⟨ε, hε_pos, hε_le, hIR⟩
  let g : ℝ → ℝ := fun t ↦ ∑ i : ι, Real.log ((1 - t) * v i + t * w i - G.disagreement i)
  have hg_deriv : HasDerivAt g (∑ i : ι, (w i - v i) / (v i - G.disagreement i)) 0 := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) * v i + t * w i - G.disagreement i)
        (w i - v i) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * v i + t * w i - G.disagreement i)
          ((0 - 1) * v i + 1 * w i - 0) 0 :=
        ((((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0)).mul_const (v i)).add
          ((hasDerivAt_id 0).mul_const (w i))).sub (hasDerivAt_const 0 (G.disagreement i))
      convert h1 using 1; ring
    have hval0 : (1 - (0 : ℝ)) * v i + 0 * w i - G.disagreement i = v i - G.disagreement i := by
      ring
    have hne0 : (1 - (0 : ℝ)) * v i + 0 * w i - G.disagreement i ≠ 0 := by
      rw [hval0]; exact ne_of_gt (hv_pos i)
    have hlog := hlin.log hne0
    rwa [hval0] at hlog
  have hslope := hg_deriv.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • (g (0 + t) - g 0) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hε_pos] with t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) ε := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hmem_str : (1 - t) • v + t • w ∈ G.strictlyIR := by
      refine ⟨G.convex hv.1 hw (by linarith [ht.2, hε_le]) (le_of_lt ht.1) (by ring), fun i ↦ ?_⟩
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hIR t ht_icc i
    have hprod_le : G.nashProduct ((1 - t) • v + t • w) ≤ G.nashProduct v :=
      hmax (G.strictlyIR_subset_individuallyRational hmem_str)
    have hlog_le : G.logNashObj ((1 - t) • v + t • w) ≤ G.logNashObj v := by
      rw [← log_nashProduct hmem_str, ← log_nashProduct hv_str]
      exact Real.log_le_log (G.nashProduct_pos_of_mem_strictlyIR hmem_str) hprod_le
    have hgt_le : g (0 + t) ≤ g 0 := by
      simpa only [g, zero_add, sub_zero, one_mul, zero_mul, add_zero, logNashObj, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul] using hlog_le
    rw [smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht.1)) (sub_nonpos.mpr hgt_le)
  exact le_of_tendsto hslope hev

/-- Reformulation of first-order optimality: $\sum_i (w_i - c_i) / (v^*_i - c_i) \le |\iota|$. -/
theorem sum_div_le_card_of_isMaxOn_nashProduct [Fintype ι] {G : NashBargainingGame ι}
    {v : ι → ℝ} (hv : v ∈ G.individuallyRational)
    (hmax : IsMaxOn G.nashProduct G.individuallyRational v)
    {w : ι → ℝ} (hw : w ∈ G.feasible) :
    ∑ i : ι, (w i - G.disagreement i) / (v i - G.disagreement i) ≤ Fintype.card ι := by
  have hv_str : v ∈ G.strictlyIR := mem_strictlyIR_of_isMaxOn_nashProduct hv hmax
  have hle := sum_div_sub_le_zero_of_isMaxOn_nashProduct hv hmax hw
  have hid : ∑ i : ι, (w i - G.disagreement i) / (v i - G.disagreement i) - Fintype.card ι =
      ∑ i : ι, (w i - v i) / (v i - G.disagreement i) := by
    have hcard : (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by simp
    rw [hcard, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : v i - G.disagreement i ≠ 0 := ne_of_gt (sub_pos.mpr (hv_str.2 i))
    field_simp
    ring
  linarith

/-- Strict inequality for the log-Nash objective at any other strictly IR point. -/
theorem logNashObj_lt_of_isMaxOn_nashProduct [Fintype ι] {G : NashBargainingGame ι}
    {v : ι → ℝ} (hv : v ∈ G.individuallyRational)
    (hmax : IsMaxOn G.nashProduct G.individuallyRational v)
    {w : ι → ℝ} (hw : w ∈ G.strictlyIR) (hwv : w ≠ v) :
    G.logNashObj w < G.logNashObj v := by
  have hv_str : v ∈ G.strictlyIR := mem_strictlyIR_of_isMaxOn_nashProduct hv hmax
  have hne : ∃ i₀ : ι, w i₀ ≠ v i₀ := by
    by_contra h; push Not at h; exact hwv (funext h)
  rcases hne with ⟨i₀, hi₀⟩
  have hdiff : G.logNashObj w - G.logNashObj v =
      ∑ i : ι, Real.log ((w i - G.disagreement i) / (v i - G.disagreement i)) := by
    rw [logNashObj, logNashObj, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_div (ne_of_gt (sub_pos.mpr (hw.2 i))) (ne_of_gt (sub_pos.mpr (hv_str.2 i)))]
  have hlt : ∑ i : ι, Real.log ((w i - G.disagreement i) / (v i - G.disagreement i)) <
      ∑ i : ι, ((w i - G.disagreement i) / (v i - G.disagreement i) - 1) := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · exact Real.log_le_sub_one_of_pos
        (div_pos (sub_pos.mpr (hw.2 i)) (sub_pos.mpr (hv_str.2 i)))
    · refine Real.log_lt_sub_one_of_pos
        (div_pos (sub_pos.mpr (hw.2 i₀)) (sub_pos.mpr (hv_str.2 i₀))) ?_
      intro h1
      have hpos : v i₀ - G.disagreement i₀ ≠ 0 := ne_of_gt (sub_pos.mpr (hv_str.2 i₀))
      rw [div_eq_one_iff_eq hpos] at h1
      exact hi₀ (by linarith)
  have hsum_le : ∑ i : ι, ((w i - G.disagreement i) / (v i - G.disagreement i) - 1) ≤ 0 := by
    have h1 := sum_div_le_card_of_isMaxOn_nashProduct hv hmax hw.1
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    linarith
  linarith

/-- Uniqueness of the maximizer of `nashProduct` on `individuallyRational`. -/
theorem eq_of_isMaxOn_nashProduct [Fintype ι] {G : NashBargainingGame ι}
    {v w : ι → ℝ} (hv : v ∈ G.individuallyRational)
    (hmax : IsMaxOn G.nashProduct G.individuallyRational v)
    (hw : w ∈ G.individuallyRational) (hge : G.nashProduct v ≤ G.nashProduct w) :
    w = v := by
  by_contra hwv
  have hw_str : w ∈ G.strictlyIR := by
    refine mem_strictlyIR_of_isMaxOn_nashProduct hw fun u hu ↦ le_trans (hmax hu) hge
  have hv_str : v ∈ G.strictlyIR := mem_strictlyIR_of_isMaxOn_nashProduct hv hmax
  have hlt := logNashObj_lt_of_isMaxOn_nashProduct hv hmax hw_str hwv
  have hexp : Real.exp (G.logNashObj w) < Real.exp (G.logNashObj v) :=
    Real.exp_lt_exp.mpr hlt
  rw [exp_logNashObj hw_str, exp_logNashObj hv_str] at hexp
  linarith

end NashBargainingGame

/-- The unique Nash bargaining solution of a feasible $n$-person game (`thm.nash`,
`main.tex:558-562`), defined as the unique maximizer of the Nash product on the individually
rational set. -/
noncomputable def nashSolution {ι : Type*} [Fintype ι] (G : NashBargainingGame ι) : ι → ℝ :=
  Classical.choose G.exists_isMaxOn_nashProduct

section NashSolutionAPI

variable {ι : Type*} [Fintype ι]

/-- `nashSolution G` lies in `G.individuallyRational`. -/
theorem nashSolution_mem_individuallyRational (G : NashBargainingGame ι) :
    nashSolution G ∈ G.individuallyRational :=
  (Classical.choose_spec G.exists_isMaxOn_nashProduct).1

/-- `nashSolution G` maximizes `G.nashProduct` on `G.individuallyRational`. -/
theorem nashSolution_isMaxOn_nashProduct (G : NashBargainingGame ι) :
    IsMaxOn G.nashProduct G.individuallyRational (nashSolution G) :=
  (Classical.choose_spec G.exists_isMaxOn_nashProduct).2

/-- `nashSolution G` belongs to `G.feasible`. -/
theorem nashSolution_mem (G : NashBargainingGame ι) : nashSolution G ∈ G.feasible :=
  (nashSolution_mem_individuallyRational G).1

/-- `nashSolution G` is strictly individually rational (`∀ i, c i < (nashSolution G) i`). -/
theorem nashSolution_mem_strictlyIR (G : NashBargainingGame ι) :
    nashSolution G ∈ G.strictlyIR :=
  NashBargainingGame.mem_strictlyIR_of_isMaxOn_nashProduct
    (nashSolution_mem_individuallyRational G) (nashSolution_isMaxOn_nashProduct G)

/-- Every agent strictly improves over disagreement at `nashSolution G`. -/
theorem disagreement_lt_nashSolution (G : NashBargainingGame ι) (i : ι) :
    G.disagreement i < nashSolution G i :=
  (nashSolution_mem_strictlyIR G).2 i

/-- Every feasible individually rational point has Nash product at most that of
`nashSolution G`. -/
theorem le_nashProduct_nashSolution (G : NashBargainingGame ι) {w : ι → ℝ}
    (hw : w ∈ G.individuallyRational) :
    G.nashProduct w ≤ G.nashProduct (nashSolution G) :=
  nashSolution_isMaxOn_nashProduct G hw

/-- Uniqueness of the Nash product maximizer (`main.tex:561`). -/
theorem eq_nashSolution_of_le_nashProduct (G : NashBargainingGame ι) {w : ι → ℝ}
    (hw : w ∈ G.individuallyRational)
    (hge : G.nashProduct (nashSolution G) ≤ G.nashProduct w) :
    w = nashSolution G :=
  NashBargainingGame.eq_of_isMaxOn_nashProduct
    (nashSolution_mem_individuallyRational G) (nashSolution_isMaxOn_nashProduct G) hw hge

/-- First-order optimality inequality at `nashSolution G`:
$\sum_i (w_i - v^*_i) / (v^*_i - c_i) \le 0$ for all $w \in \mathcal{N}$. -/
theorem nashSolution_firstOrder (G : NashBargainingGame ι) {w : ι → ℝ} (hw : w ∈ G.feasible) :
    ∑ i : ι, (w i - nashSolution G i) / (nashSolution G i - G.disagreement i) ≤ 0 :=
  NashBargainingGame.sum_div_sub_le_zero_of_isMaxOn_nashProduct
    (nashSolution_mem_individuallyRational G) (nashSolution_isMaxOn_nashProduct G) hw

/-- Convex program characterization (`eq.CP-Nash`, `main.tex:565-570`): `nashSolution G` maximizes
$\sum_i \log(v_i - c_i)$ over `G.strictlyIR`. -/
theorem le_logNashObj_nashSolution (G : NashBargainingGame ι) {w : ι → ℝ}
    (hw : w ∈ G.strictlyIR) :
    G.logNashObj w ≤ G.logNashObj (nashSolution G) := by
  by_cases heq : w = nashSolution G
  · rw [heq]
  · exact le_of_lt (NashBargainingGame.logNashObj_lt_of_isMaxOn_nashProduct
      (nashSolution_mem_individuallyRational G) (nashSolution_isMaxOn_nashProduct G) hw heq)

/-- Strict uniqueness of the maximizer of the convex program (`eq.CP-Nash`, `main.tex:565-570`). -/
theorem eq_nashSolution_of_le_logNashObj (G : NashBargainingGame ι) {w : ι → ℝ}
    (hw : w ∈ G.strictlyIR) (hge : G.logNashObj (nashSolution G) ≤ G.logNashObj w) :
    w = nashSolution G := by
  by_contra hne
  have hlt := NashBargainingGame.logNashObj_lt_of_isMaxOn_nashProduct
    (nashSolution_mem_individuallyRational G) (nashSolution_isMaxOn_nashProduct G) hw hne
  linarith

/-- Characterization of `nashSolution G` via the convex program (`eq.CP-Nash`): a vector
$v \in G.\text{strictlyIR}$ equals `nashSolution G` iff it maximizes `G.logNashObj` on
`G.strictlyIR`. -/
theorem eq_nashSolution_iff_isMaxOn_logNashObj (G : NashBargainingGame ι) {v : ι → ℝ}
    (hv : v ∈ G.strictlyIR) :
    v = nashSolution G ↔ IsMaxOn G.logNashObj G.strictlyIR v := by
  constructor
  · rintro rfl w hw
    exact le_logNashObj_nashSolution G hw
  · intro hmax
    exact eq_nashSolution_of_le_logNashObj G hv (hmax (nashSolution_mem_strictlyIR G))

/-- Equivalence of maximizing `G.nashProduct` on `G.individuallyRational` and maximizing
`G.logNashObj` on `G.strictlyIR` (`main.tex:564-570`). -/
theorem isMaxOn_nashProduct_iff_isMaxOn_logNashObj (G : NashBargainingGame ι) {v : ι → ℝ}
    (hv : v ∈ G.strictlyIR) :
    IsMaxOn G.nashProduct G.individuallyRational v ↔ IsMaxOn G.logNashObj G.strictlyIR v := by
  rw [← eq_nashSolution_iff_isMaxOn_logNashObj G hv]
  constructor
  · intro hmax
    exact eq_nashSolution_of_le_nashProduct G (G.strictlyIR_subset_individuallyRational hv)
      (hmax (nashSolution_mem_individuallyRational G))
  · rintro rfl
    exact nashSolution_isMaxOn_nashProduct G

end NashSolutionAPI

/-! ### Axiomatic characterization of the $n$-person Nash bargaining solution (`thm.nash`) -/

section NashAxioms

variable {ι : Type*}

/-- A bargaining solution rule selects a feasible utility vector for every $n$-person game. -/
def IsSolutionRule (φ : NashBargainingGame ι → ι → ℝ) : Prop :=
  ∀ G : NashBargainingGame ι, φ G ∈ G.feasible

/-- **Axiom 1 — Pareto optimality** (`main.tex:544`): no point in $\mathcal{N}$ weakly dominates
$\phi(\mathcal{N}, c)$ (i.e., if $w \in \mathcal{N}$ has $w_i \ge \phi(\mathcal{N}, c)_i$ for all
$i$, then $w = \phi(\mathcal{N}, c)$). -/
def IsParetoOptimal (φ : NashBargainingGame ι → ι → ℝ) : Prop :=
  ∀ G : NashBargainingGame ι, ∀ w ∈ G.feasible, (∀ i, φ G i ≤ w i) → w = φ G

/-- **Axiom 2 — Symmetry** (`main.tex:546`): renumbering the players by any permutation $\sigma$
correspondingly renumbers the coordinates of the solution. -/
def IsSymmetric (φ : NashBargainingGame ι → ι → ℝ) : Prop :=
  ∀ (G : NashBargainingGame ι) (σ : Equiv.Perm ι),
    φ (G.mapPerm σ) = NashBargainingGame.permuteVec σ (φ G)

/-- **Axiom 3 — Invariance under positive affine transformations** (`main.tex:548-550`):
rescaling and translating each player's utility by $v_i \mapsto a_i v_i + b_i$ ($a_i > 0$,
preserving $\mathbb{R}_+^\iota$) transforms the solution by the same affine map. -/
def IsAffineInvariant (φ : NashBargainingGame ι → ι → ℝ) : Prop :=
  ∀ (G : NashBargainingGame ι) (a b : ι → ℝ) (ha : ∀ i, 0 < a i)
    (hnn : ∀ v ∈ G.feasible, ∀ i, 0 ≤ a i * v i + b i),
    φ (G.mapAffine a b ha hnn) = NashBargainingGame.affineVec a b (φ G)

/-- **Axiom 4 — Independence of irrelevant alternatives (IIA)** (`main.tex:552-554`): if
$\mathcal{S} \subseteq \mathcal{N}$ has the same disagreement point $c$ and contains
$\phi(\mathcal{N}, c)$, then $\phi(\mathcal{S}, c) = \phi(\mathcal{N}, c)$. -/
def SatisfiesIIA (φ : NashBargainingGame ι → ι → ℝ) : Prop :=
  ∀ (G S : NashBargainingGame ι),
    S.disagreement = G.disagreement →
    S.feasible ⊆ G.feasible →
    φ G ∈ S.feasible →
    φ S = φ G

/-- `nashSolution` is a valid solution rule. -/
theorem nashSolution_isSolutionRule [Fintype ι] : IsSolutionRule (nashSolution (ι := ι)) :=
  fun G ↦ nashSolution_mem G

/-- `nashSolution` satisfies Axiom 1 (Pareto optimality). -/
theorem nashSolution_isParetoOptimal [Fintype ι] : IsParetoOptimal (nashSolution (ι := ι)) := by
  intro G w hw hle
  by_contra hne
  have hgt : ∃ i₀ : ι, nashSolution G i₀ < w i₀ := by
    by_contra h
    push Not at h
    exact hne (funext fun i ↦ le_antisymm (h i) (hle i))
  rcases hgt with ⟨i₀, hi₀⟩
  have hpos_sum : 0 < ∑ i : ι, (w i - nashSolution G i) / (nashSolution G i - G.disagreement i) :=
    Finset.sum_pos'
      (fun i _ ↦ div_nonneg (sub_nonneg.mpr (hle i))
        (le_of_lt (sub_pos.mpr (disagreement_lt_nashSolution G i))))
      ⟨i₀, Finset.mem_univ i₀, div_pos (sub_pos.mpr hi₀)
        (sub_pos.mpr (disagreement_lt_nashSolution G i₀))⟩
  linarith [nashSolution_firstOrder G hw]

/-- Direct Pareto-optimality application lemma for `nashSolution`. -/
theorem nashSolution_eq_of_le [Fintype ι] (G : NashBargainingGame ι) {w : ι → ℝ}
    (hw : w ∈ G.feasible) (hle : ∀ i, nashSolution G i ≤ w i) : w = nashSolution G :=
  nashSolution_isParetoOptimal G w hw hle

/-- `nashSolution` satisfies Axiom 2 (Symmetry). -/
theorem nashSolution_isSymmetric [Fintype ι] : IsSymmetric (nashSolution (ι := ι)) := by
  intro G σ
  have hmem : NashBargainingGame.permuteVec σ (nashSolution G) ∈
      (G.mapPerm σ).individuallyRational := by
    refine ⟨⟨nashSolution G, nashSolution_mem G, rfl⟩, fun i ↦ ?_⟩
    exact (nashSolution_mem_individuallyRational G).2 (σ.symm i)
  have hprod_eq : ∀ u : ι → ℝ,
      (G.mapPerm σ).nashProduct (NashBargainingGame.permuteVec σ u) = G.nashProduct u := by
    intro u
    simp only [NashBargainingGame.nashProduct, NashBargainingGame.mapPerm,
      NashBargainingGame.permuteVec_apply]
    exact Fintype.prod_equiv σ.symm _ _ fun _ ↦ rfl
  refine (eq_nashSolution_of_le_nashProduct (G.mapPerm σ) hmem ?_).symm
  have hsol_mem := nashSolution_mem_individuallyRational (G.mapPerm σ)
  rcases hsol_mem.1 with ⟨u, hu, hu_eq⟩
  have hu_IR : u ∈ G.individuallyRational := by
    refine ⟨hu, fun i ↦ ?_⟩
    have := hsol_mem.2 (σ i)
    rw [← hu_eq] at this
    simpa [NashBargainingGame.mapPerm, NashBargainingGame.permuteVec] using this
  rw [← hu_eq, hprod_eq, hprod_eq]
  exact le_nashProduct_nashSolution G hu_IR

/-- `nashSolution` satisfies Axiom 3 (Invariance under positive affine transformations). -/
theorem nashSolution_isAffineInvariant [Fintype ι] : IsAffineInvariant (nashSolution (ι := ι)) := by
  intro G a b ha hnn
  set G' := G.mapAffine a b ha hnn
  have hmem : NashBargainingGame.affineVec a b (nashSolution G) ∈ G'.individuallyRational := by
    refine ⟨⟨nashSolution G, nashSolution_mem G, rfl⟩, fun i ↦ ?_⟩
    have hle := (nashSolution_mem_individuallyRational G).2 i
    simp only [G', NashBargainingGame.mapAffine, NashBargainingGame.affineVec_apply]
    linarith [mul_le_mul_of_nonneg_left hle (le_of_lt (ha i))]
  have hprod_eq : ∀ u : ι → ℝ,
      G'.nashProduct (NashBargainingGame.affineVec a b u) =
        (∏ i : ι, a i) * G.nashProduct u := by
    intro u
    simp only [G', NashBargainingGame.nashProduct, NashBargainingGame.mapAffine,
      NashBargainingGame.affineVec_apply]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring
  refine (eq_nashSolution_of_le_nashProduct G' hmem ?_).symm
  have hsol_mem := nashSolution_mem_individuallyRational G'
  rcases hsol_mem.1 with ⟨u, hu, hu_eq⟩
  have hu_IR : u ∈ G.individuallyRational := by
    refine ⟨hu, fun i ↦ ?_⟩
    have hle := hsol_mem.2 i
    rw [← hu_eq] at hle
    simp only [G', NashBargainingGame.mapAffine, NashBargainingGame.affineVec_apply] at hle
    have hsub : 0 ≤ a i * (u i - G.disagreement i) := by linarith
    have := nonneg_of_mul_nonneg_right hsub (ha i)
    linarith
  rw [← hu_eq, hprod_eq, hprod_eq]
  exact mul_le_mul_of_nonneg_left (le_nashProduct_nashSolution G hu_IR)
    (Finset.prod_nonneg fun i _ ↦ le_of_lt (ha i))

/-- `nashSolution` satisfies Axiom 4 (Independence of irrelevant alternatives). -/
theorem nashSolution_satisfiesIIA [Fintype ι] : SatisfiesIIA (nashSolution (ι := ι)) := by
  intro G S hdis hsub hmemS
  have hmem_IR : nashSolution G ∈ S.individuallyRational := by
    refine ⟨hmemS, fun i ↦ ?_⟩
    rw [hdis]
    exact (nashSolution_mem_individuallyRational G).2 i
  refine (eq_nashSolution_of_le_nashProduct S hmem_IR ?_).symm
  have hsol_G : nashSolution S ∈ G.individuallyRational := by
    refine ⟨hsub (nashSolution_mem S), fun i ↦ ?_⟩
    rw [← hdis]
    exact (nashSolution_mem_individuallyRational S).2 i
  have heq : ∀ u : ι → ℝ, S.nashProduct u = G.nashProduct u := by
    intro u
    simp only [NashBargainingGame.nashProduct, hdis]
  rw [heq, heq]
  exact le_nashProduct_nashSolution G hsol_G

/-- Direct IIA application lemma for `nashSolution`. -/
theorem nashSolution_eq_of_subset [Fintype ι] {G S : NashBargainingGame ι}
    (hdis : S.disagreement = G.disagreement) (hsub : S.feasible ⊆ G.feasible)
    (hmemS : nashSolution G ∈ S.feasible) : nashSolution S = nashSolution G :=
  nashSolution_satisfiesIIA G S hdis hsub hmemS

/-- Compactness of the scaled nonnegative simplex
$\{y \in \mathbb{R}_+^\iota \mid \sum_i y_i \le R\}$. -/
private theorem isCompact_scaledSimplex [Fintype ι] (R : ℝ) :
    IsCompact {y : ι → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i : ι, y i ≤ R} := by
  have hsub : {y : ι → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i : ι, y i ≤ R} ⊆
      Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) (max R 0) := by
    intro y hy i _
    refine ⟨hy.1 i, le_trans ?_ (le_max_left R 0)⟩
    calc
      y i ≤ ∑ j : ι, y j :=
        Finset.single_le_sum (fun j _ ↦ hy.1 j) (Finset.mem_univ i)
      _ ≤ R := hy.2
  have hclosed : IsClosed {y : ι → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i : ι, y i ≤ R} := by
    change IsClosed ({y : ι → ℝ | ∀ i, 0 ≤ y i} ∩ {y : ι → ℝ | ∑ i : ι, y i ≤ R})
    have hcont : Continuous (fun y : ι → ℝ ↦ ∑ i : ι, y i) :=
      continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i
    refine IsClosed.inter ?_ (isClosed_le hcont continuous_const)
    have : {y : ι → ℝ | ∀ i, 0 ≤ y i} = ⋂ i : ι, {y : ι → ℝ | 0 ≤ y i} := by ext y; simp
    rw [this]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Convexity of the scaled nonnegative simplex. -/
private theorem convex_scaledSimplex [Fintype ι] (R : ℝ) :
    Convex ℝ {y : ι → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i : ι, y i ≤ R} := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc
    a * ∑ i : ι, x i + b * ∑ i : ι, y i ≤ a * R + b * R :=
      add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = (a + b) * R := (add_mul a b R).symm
    _ = R := by rw [hab, one_mul]

/-- Uniqueness half of Theorem 2 (`thm.nash`): any solution rule on feasible $n$-person games
satisfying Pareto optimality, symmetry, positive affine invariance, and IIA must equal
`nashSolution`. -/
theorem eq_nashSolution_of_axioms [Fintype ι] [Nonempty ι] {φ : NashBargainingGame ι → ι → ℝ}
    (hsol : IsSolutionRule φ) (hpo : IsParetoOptimal φ) (hsym : IsSymmetric φ)
    (haff : IsAffineInvariant φ) (hiia : SatisfiesIIA φ) :
    φ = nashSolution := by
  classical
  funext G
  set v := nashSolution G
  have hv_pos : ∀ i, 0 < v i - G.disagreement i :=
    fun i ↦ sub_pos.mpr (disagreement_lt_nashSolution G i)
  -- Shift constant `M ≥ 0` keeping the affine rescaling inside `ℝ₊^ι`.
  let M : ℝ := ∑ i : ι, G.disagreement i / (v i - G.disagreement i)
  have hM_nonneg : 0 ≤ M :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (G.disagreement_nonneg i) (le_of_lt (hv_pos i))
  let a : ι → ℝ := fun i ↦ (v i - G.disagreement i)⁻¹
  let b : ι → ℝ := fun i ↦ M - G.disagreement i / (v i - G.disagreement i)
  have ha : ∀ i, 0 < a i := fun i ↦ inv_pos.mpr (hv_pos i)
  have hnn : ∀ u ∈ G.feasible, ∀ i, 0 ≤ a i * u i + b i := by
    intro u hu i
    have hu_nn : 0 ≤ u i := G.subset_nonneg u hu i
    have hleM : G.disagreement i / (v i - G.disagreement i) ≤ M :=
      Finset.single_le_sum (fun j _ ↦ div_nonneg (G.disagreement_nonneg j) (le_of_lt (hv_pos j)))
        (Finset.mem_univ i)
    have hterm : 0 ≤ a i * u i := mul_nonneg (le_of_lt (ha i)) hu_nn
    dsimp only [b]
    linarith
  set G' := G.mapAffine a b ha hnn
  have hdis' : G'.disagreement = fun _ ↦ M := by
    ext i
    simp only [G', NashBargainingGame.mapAffine, NashBargainingGame.affineVec_apply, a, b]
    have hne : v i - G.disagreement i ≠ 0 := ne_of_gt (hv_pos i)
    field_simp
    ring
  have hv' : NashBargainingGame.affineVec a b v = fun _ ↦ M + 1 := by
    ext i
    simp only [NashBargainingGame.affineVec_apply, a, b]
    have hne : v i - G.disagreement i ≠ 0 := ne_of_gt (hv_pos i)
    field_simp
    ring
  -- Symmetric compact convex enclosing simplex `S` containing `G'.feasible`.
  let R : ℝ := (Fintype.card ι : ℝ) * (M + 1)
  have hsum_M1 : ∑ _i : ι, (M + 1) = R := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, R]
  let S : NashBargainingGame ι :=
    { feasible := {y : ι → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i : ι, y i ≤ R}
      disagreement := fun _ ↦ M
      subset_nonneg := fun _ hy ↦ hy.1
      disagreement_mem := by
        refine ⟨fun _ ↦ hM_nonneg, ?_⟩
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, R]
        nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
      convex := convex_scaledSimplex R
      isCompact := isCompact_scaledSimplex R
      exists_strictlyIR :=
        ⟨fun _ ↦ M + 1, ⟨fun _ ↦ by linarith, le_of_eq hsum_M1⟩, fun _ ↦ by linarith⟩ }
  -- Step 1: By symmetry and Pareto optimality, `φ S = fun _ ↦ M + 1`.
  have hS_perm : ∀ σ : Equiv.Perm ι, S.mapPerm σ = S := by
    intro σ
    refine NashBargainingGame.ext ?_ (by ext i; rfl)
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨fun i ↦ hx.1 (σ.symm i), ?_⟩
      have hsum : ∑ i : ι, NashBargainingGame.permuteVec σ x i = ∑ i : ι, x i :=
        Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl
      rw [hsum]
      exact hx.2
    · intro hy
      refine ⟨NashBargainingGame.permuteVec σ.symm y, ⟨fun i ↦ hy.1 (σ i), ?_⟩, ?_⟩
      · have hsum : ∑ i : ι, NashBargainingGame.permuteVec σ.symm y i = ∑ i : ι, y i :=
          Fintype.sum_equiv σ _ _ fun _ ↦ rfl
        rw [hsum]
        exact hy.2
      · ext i; simp
  have hφS_const : ∀ i j : ι, φ S i = φ S j := by
    intro i j
    let σ := Equiv.swap i j
    have h1 : φ (S.mapPerm σ) = NashBargainingGame.permuteVec σ (φ S) := hsym S σ
    rw [hS_perm σ] at h1
    have hi := congr_fun h1 i
    simpa [σ, NashBargainingGame.permuteVec] using hi
  have hφS_eq : φ S = fun _ ↦ M + 1 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    set t : ℝ := φ S i₀
    have hφS_t : φ S = fun _ ↦ t := funext fun i ↦ hφS_const i i₀
    have hmemS := hsol S
    have hsum_le : (Fintype.card ι : ℝ) * t ≤ R := by
      have h2 := hmemS.2
      rw [hφS_t] at h2
      simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h2
    have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have ht_le : t ≤ M + 1 := by
      dsimp only [R] at hsum_le
      nlinarith
    have hpo_eq : (fun _ : ι ↦ M + 1) = φ S := by
      refine hpo S (fun _ ↦ M + 1) ⟨fun _ ↦ by linarith, le_of_eq hsum_M1⟩ fun i ↦ ?_
      rw [hφS_t]
      exact ht_le
    exact hpo_eq.symm
  -- Step 2: `G'.feasible ⊆ S.feasible` by first-order optimality of `v = nashSolution G`.
  have hsub : G'.feasible ⊆ S.feasible := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨hnn u hu, ?_⟩
    have hfo := NashBargainingGame.sum_div_le_card_of_isMaxOn_nashProduct
      (nashSolution_mem_individuallyRational G) (nashSolution_isMaxOn_nashProduct G) hu
    have hsum_eq : ∑ i : ι, NashBargainingGame.affineVec a b u i =
        (Fintype.card ι : ℝ) * M +
          ∑ i : ι, (u i - G.disagreement i) / (v i - G.disagreement i) := by
      have hcard : (Fintype.card ι : ℝ) * M = ∑ _i : ι, M := by simp
      rw [hcard, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [NashBargainingGame.affineVec_apply, a, b]
      have hne : v i - G.disagreement i ≠ 0 := ne_of_gt (hv_pos i)
      field_simp
      ring
    rw [hsum_eq]
    dsimp only [R]
    linarith
  -- Step 3: Apply IIA from `S` to `G'`, then invert the positive affine map.
  have hφG' : φ G' = fun _ ↦ M + 1 := by
    have hmemG' : φ S ∈ G'.feasible := by
      rw [hφS_eq, ← hv']
      exact ⟨v, nashSolution_mem G, rfl⟩
    have := hiia S G' hdis' hsub hmemG'
    rw [hφS_eq] at this
    exact this
  have haff_eq : NashBargainingGame.affineVec a b (φ G) =
      NashBargainingGame.affineVec a b v := by
    rw [← haff G a b ha hnn, hφG', hv']
  exact NashBargainingGame.affineVec_injective ha b haff_eq

/-- **Theorem 2 (`thm.nash`, Nash 1953, `main.tex:558-562`)**: On the class of feasible $n$-person
Nash bargaining games, there exists a unique bargaining solution rule satisfying Pareto optimality,
symmetry, invariance under positive affine transformations, and independence of irrelevant
alternatives; namely `nashSolution`, which maximizes the Nash product $\prod_i (v_i - c_i)$
over individually rational points (equivalently, maximizes $\sum_i \log(v_i - c_i)$ over strictly
individually rational points, `eq.CP-Nash`). -/
theorem thm_nash [Finite ι] [Nonempty ι] :
    ∃! φ : NashBargainingGame ι → ι → ℝ,
      IsSolutionRule φ ∧ IsParetoOptimal φ ∧ IsSymmetric φ ∧
      IsAffineInvariant φ ∧ SatisfiesIIA φ := by
  have := Fintype.ofFinite ι
  refine ⟨nashSolution, ⟨nashSolution_isSolutionRule, nashSolution_isParetoOptimal,
    nashSolution_isSymmetric, nashSolution_isAffineInvariant, nashSolution_satisfiesIIA⟩, ?_⟩
  rintro φ ⟨hsol, hpo, hsym, haff, hiia⟩
  exact eq_nashSolution_of_axioms hsol hpo hsym haff hiia

end NashAxioms

/-! ### Bridge to `Cslib.GameTheory.BargainingProblem` for 2-player games -/

section CslibBridge

/-- Embed a 2-player `NashBargainingGame (Fin 2)` into `Cslib.GameTheory.BargainingProblem`. -/
def NashBargainingGame.toCslibBargainingProblem (G : NashBargainingGame (Fin 2)) :
    Cslib.GameTheory.BargainingProblem where
  feasible := (fun v : Fin 2 → ℝ ↦ (v 0, v 1)) '' G.feasible
  disagreement := (G.disagreement 0, G.disagreement 1)
  disagreement_mem := ⟨G.disagreement, G.disagreement_mem, rfl⟩
  convex := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    exact ⟨a • x + b • y, G.convex hx hy ha hb hab, rfl⟩
  isCompact :=
    G.isCompact.image ((continuous_apply (0 : Fin 2)).prodMk (continuous_apply (1 : Fin 2)))
  exists_strictlyIR := by
    rcases G.exists_strictlyIR with ⟨v, hv, hlt⟩
    exact ⟨(v 0, v 1), ⟨v, hv, rfl⟩, hlt 0, hlt 1⟩

/-- For any 2-player game, `nashSolution G` coincides with
`Cslib.GameTheory.nashBargainingSolution G.toCslibBargainingProblem`. -/
theorem nashSolution_fin2_eq_cslib (G : NashBargainingGame (Fin 2)) :
    (nashSolution G 0, nashSolution G 1) =
      Cslib.GameTheory.nashBargainingSolution G.toCslibBargainingProblem := by
  set B := G.toCslibBargainingProblem
  have hmem_B : (nashSolution G 0, nashSolution G 1) ∈ B.individuallyRational := by
    rw [Cslib.GameTheory.BargainingProblem.mem_individuallyRational]
    exact ⟨⟨nashSolution G, nashSolution_mem G, rfl⟩,
      (nashSolution_mem_individuallyRational G).2 0,
      (nashSolution_mem_individuallyRational G).2 1⟩
  refine Cslib.GameTheory.nashBargainingSolution_unique_maximizer B hmem_B ?_
  have hcs_IR := Cslib.GameTheory.nashBargainingSolution_mem_individuallyRational B
  rw [Cslib.GameTheory.BargainingProblem.mem_individuallyRational] at hcs_IR
  rcases hcs_IR.1 with ⟨u, hu, hu_eq⟩
  have hu0 : u 0 = (Cslib.GameTheory.nashBargainingSolution B).1 := congrArg Prod.fst hu_eq
  have hu1 : u 1 = (Cslib.GameTheory.nashBargainingSolution B).2 := congrArg Prod.snd hu_eq
  have hu_IR : u ∈ G.individuallyRational := by
    refine ⟨hu, fun i ↦ ?_⟩
    fin_cases i
    · change G.disagreement 0 ≤ u 0; rw [hu0]; exact hcs_IR.2.1
    · change G.disagreement 1 ≤ u 1; rw [hu1]; exact hcs_IR.2.2
  have hle := le_nashProduct_nashSolution G hu_IR
  rw [← hu_eq]
  simpa [B, NashBargainingGame.toCslibBargainingProblem,
    Cslib.GameTheory.BargainingProblem.nashProduct_apply,
    NashBargainingGame.nashProduct, Fin.prod_univ_two] using hle

end CslibBridge

/-! ### Non-degenerate joint witness (`n = 3`) -/

/-- Concrete non-degenerate 3-player Nash bargaining game on the simplex
$\{v \in \mathbb{R}_+^3 \mid v_0 + v_1 + v_2 \le 3\}$ with disagreement point $(0, 0, 0)$
and unique solution $(1, 1, 1)$. -/
theorem nashSolution_simplex3_witness :
    ∃ G : NashBargainingGame (Fin 3),
      G.disagreement = (fun _ ↦ 0) ∧ nashSolution G = (fun _ ↦ 1) := by
  let G : NashBargainingGame (Fin 3) :=
    { feasible := {v : Fin 3 → ℝ | (∀ i, 0 ≤ v i) ∧ ∑ i : Fin 3, v i ≤ 3}
      disagreement := fun _ ↦ 0
      subset_nonneg := fun _ hv ↦ hv.1
      disagreement_mem := ⟨fun _ ↦ le_rfl, by simp⟩
      convex := convex_scaledSimplex 3
      isCompact := isCompact_scaledSimplex 3
      exists_strictlyIR := ⟨fun _ ↦ 1, ⟨fun _ ↦ zero_le_one, by norm_num⟩,
        fun _ ↦ zero_lt_one⟩ }
  refine ⟨G, rfl, ?_⟩
  have hmem : (fun _ : Fin 3 ↦ (1 : ℝ)) ∈ G.strictlyIR :=
    ⟨⟨fun _ ↦ zero_le_one, by norm_num⟩, fun _ ↦ zero_lt_one⟩
  symm
  rw [eq_nashSolution_iff_isMaxOn_logNashObj G hmem]
  intro w hw
  have hlog : ∀ i : Fin 3, Real.log (w i - 0) ≤ w i - 1 := fun i ↦ by
    rw [sub_zero]
    exact Real.log_le_sub_one_of_pos (hw.2 i)
  have hsum : G.logNashObj w ≤ ∑ i : Fin 3, (w i - 1) :=
    Finset.sum_le_sum fun i _ ↦ hlog i
  have hle0 : ∑ i : Fin 3, (w i - 1) ≤ 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 := hw.1.2
    norm_num at h1 ⊢
    linarith
  have hval : G.logNashObj (fun _ ↦ 1) = 0 := by
    simp [NashBargainingGame.logNashObj, G]
  change G.logNashObj w ≤ G.logNashObj (fun _ ↦ 1)
  rw [hval]
  linarith

end Papers.arxiv_2105_10704
