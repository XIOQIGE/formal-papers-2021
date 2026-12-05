module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuguang Gao, Khaled Alshehri, John R.
   Birge, "On Efficient Aggregation of Distributed Energy Resources", arXiv:2103.14254,
   https://arxiv.org/abs/2103.14254. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14254.Assumptions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Order.Compact

import PaperLib.Optimization.VariationalAnalysis.PolyhedralOptimality
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Direct Prosumer Participation Benchmark Model

Formalizes the ISO benchmark economic dispatch problem and competitive equilibrium analysis from
Section II.C and the Appendix of *On Efficient Aggregation of Distributed Energy Resources*
(`arXiv:2103.14254`, `direct_model.tex`, `appendix.tex`), building
on the participant assumptions and single-agent lemmas in `Papers.arxiv_2103_14254.Assumptions`:

1. **Dispatch feasibility, surpluses, and social welfare (`eq:directcons`, `eq:directcons_p`,
   `directcs`, `directms`, `eq:WB`, `eq:so`)**: `IsDirectDispatchFeasible`,
   `IsDirectDispatchStrictBoxFeasible`, `prosumerSurplusDirect`, `generatorSurplus`,
   `merchandisingSurplus`, `socialWelfareB`, `surplus_sum_eq_socialWelfareB`, and
   `IsDirectDispatchOpt`.
2. **Existence and uniqueness (`prop:compeq`)**: `existsUnique_isDirectDispatchOpt` via compactness
   of the feasible dispatch polytope and strict concavity of `socialWelfareB`.
3. **Interiority, KKT multipliers, and competitive equilibrium (`prop:compeq`)**:
   `IsDirectDispatchKKT`, `exists_kkt_of_isDirectDispatchOpt_of_strictFeasible` via polyhedral
   Abadie–Farkas KKT theory on `EuclideanSpace`, `competitiveEquilibrium_of_lam_pos`, and
   `competitiveEquilibrium_of_uncongested`.

## Main declarations

- `Papers.arxiv_2103_14254.IsDirectDispatchFeasible`,
  `Papers.arxiv_2103_14254.IsDirectDispatchStrictBoxFeasible`,
  `Papers.arxiv_2103_14254.IsDirectDispatchOpt`,
  `Papers.arxiv_2103_14254.IsDirectDispatchKKT`
- `Papers.arxiv_2103_14254.prosumerSurplusDirect`,
  `Papers.arxiv_2103_14254.generatorSurplus`,
  `Papers.arxiv_2103_14254.merchandisingSurplus`,
  `Papers.arxiv_2103_14254.socialWelfareB`,
  `Papers.arxiv_2103_14254.surplus_sum_eq_socialWelfareB`
- `Papers.arxiv_2103_14254.existsUnique_isDirectDispatchOpt`,
  `Papers.arxiv_2103_14254.exists_kkt_of_isDirectDispatchOpt_of_strictFeasible`,
  `Papers.arxiv_2103_14254.competitiveEquilibrium_of_lam_pos`,
  `Papers.arxiv_2103_14254.competitiveEquilibrium_of_uncongested`

## Source correspondence

- ``, ``, ``, ``,
  ``, ``, ``:
  `IsDirectDispatchFeasible`, `prosumerSurplusDirect`, `generatorSurplus`,
  `merchandisingSurplus`, `socialWelfareB`, `IsDirectDispatchOpt`
- ``: `existsUnique_isDirectDispatchOpt`, `IsDirectDispatchKKT`,
  `exists_kkt_of_isDirectDispatchOpt_of_strictFeasible`, `competitiveEquilibrium_of_lam_pos`,
  `competitiveEquilibrium_of_uncongested`

## Formalization Notes

See `README.md#formalization-notes` for `prop:compeq` (`appendix.tex` boundary-avoidance claim):
congested network constraints can produce nonpositive nodal multipliers and lower-box boundary
optima even under strict box feasibility.
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2103_14254

/-! ### ISO Benchmark Economic Dispatch and Competitive Equilibrium -/

section DirectDispatch

section DispatchDefs

variable {Node Line : Type*} [Fintype Node]
  {Pros Gen : Node → Type*} [∀ i, Fintype (Pros i)] [∀ i, Fintype (Gen i)]

/-- Feasibility predicate for the ISO's direct economic dispatch problem in terms of nodal
injections `h`, prosumer net sales `w = x - d`, and generator dispatches `y`. -/
def IsDirectDispatchFeasible (Z : ℝ) (C : ∀ i, Pros i → ℝ) (yLo yHi : ∀ i, Gen i → ℝ)
    (B : Matrix Line Node ℝ) (f : Line → ℝ)
    (h : Node → ℝ) (w : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ) : Prop :=
  (∀ i, h i = -(∑ j, y i j) - ∑ j, w i j) ∧ (∑ i, h i = 0) ∧
    (∀ l, (B *ᵥ h) l ≤ f l) ∧ (∀ i j, w i j ∈ Icc (C i j - Z) (C i j)) ∧
    (∀ i j, y i j ∈ Icc (yLo i j) (yHi i j))

theorem isDirectDispatchFeasible_def (Z : ℝ) (C : ∀ i, Pros i → ℝ) (yLo yHi : ∀ i, Gen i → ℝ)
    (B : Matrix Line Node ℝ) (f : Line → ℝ)
    (h : Node → ℝ) (w : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ) :
    IsDirectDispatchFeasible Z C yLo yHi B f h w y =
      ((∀ i, h i = -(∑ j, y i j) - ∑ j, w i j) ∧ (∑ i, h i = 0) ∧
        (∀ l, (B *ᵥ h) l ≤ f l) ∧ (∀ i j, w i j ∈ Icc (C i j - Z) (C i j)) ∧
        (∀ i j, y i j ∈ Icc (yLo i j) (yHi i j))) := rfl

@[simp, grind =]
theorem isDirectDispatchFeasible_iff (Z : ℝ) (C : ∀ i, Pros i → ℝ) (yLo yHi : ∀ i, Gen i → ℝ)
    (B : Matrix Line Node ℝ) (f : Line → ℝ)
    (h : Node → ℝ) (w : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ) :
    IsDirectDispatchFeasible Z C yLo yHi B f h w y ↔
      (∀ i, h i = -(∑ j, y i j) - ∑ j, w i j) ∧ (∑ i, h i = 0) ∧
        (∀ l, (B *ᵥ h) l ≤ f l) ∧ (∀ i j, w i j ∈ Icc (C i j - Z) (C i j)) ∧
        (∀ i j, y i j ∈ Icc (yLo i j) (yHi i j)) := Iff.rfl

/-- Strict box feasibility: there exists a feasible dispatch strictly inside the prosumer and
generator box bounds `C - Z < w < C` and `yLo < y < yHi`. -/
def IsDirectDispatchStrictBoxFeasible (Z : ℝ) (C : ∀ i, Pros i → ℝ) (yLo yHi : ∀ i, Gen i → ℝ)
    (B : Matrix Line Node ℝ) (f : Line → ℝ) : Prop :=
  ∃ h w y, IsDirectDispatchFeasible Z C yLo yHi B f h w y ∧
    (∀ i j, w i j ∈ Ioo (C i j - Z) (C i j)) ∧ (∀ i j, y i j ∈ Ioo (yLo i j) (yHi i j))

theorem isDirectDispatchStrictBoxFeasible_def (Z : ℝ) (C : ∀ i, Pros i → ℝ)
    (yLo yHi : ∀ i, Gen i → ℝ) (B : Matrix Line Node ℝ) (f : Line → ℝ) :
    IsDirectDispatchStrictBoxFeasible Z C yLo yHi B f =
      (∃ h w y, IsDirectDispatchFeasible Z C yLo yHi B f h w y ∧
        (∀ i j, w i j ∈ Ioo (C i j - Z) (C i j)) ∧
        (∀ i j, y i j ∈ Ioo (yLo i j) (yHi i j))) := rfl

@[simp, grind =]
theorem isDirectDispatchStrictBoxFeasible_iff (Z : ℝ) (C : ∀ i, Pros i → ℝ)
    (yLo yHi : ∀ i, Gen i → ℝ) (B : Matrix Line Node ℝ) (f : Line → ℝ) :
    IsDirectDispatchStrictBoxFeasible Z C yLo yHi B f ↔
      ∃ h w y, IsDirectDispatchFeasible Z C yLo yHi B f h w y ∧
        (∀ i j, w i j ∈ Ioo (C i j - Z) (C i j)) ∧
        (∀ i j, y i j ∈ Ioo (yLo i j) (yHi i j)) := Iff.rfl

theorem IsDirectDispatchStrictBoxFeasible.feasible {Z : ℝ} {C : ∀ i, Pros i → ℝ}
    {yLo yHi : ∀ i, Gen i → ℝ} {B : Matrix Line Node ℝ} {f : Line → ℝ}
    (hstrict : IsDirectDispatchStrictBoxFeasible Z C yLo yHi B f) :
    ∃ h w y, IsDirectDispatchFeasible Z C yLo yHi B f h w y := by
  obtain ⟨h, w, y, hf, _, _⟩ := hstrict
  exact ⟨h, w, y, hf⟩

/-- Prosumer surplus `PS` in the direct participation model. -/
def prosumerSurplusDirect (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ) (lam h : Node → ℝ)
    (w : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ) : ℝ :=
  ∑ i, ((∑ j, u i j (C i j - w i j)) - lam i * (h i + ∑ j, y i j))

theorem prosumerSurplusDirect_def (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (lam h : Node → ℝ) (w : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ) :
    prosumerSurplusDirect C u lam h w y =
      ∑ i, ((∑ j, u i j (C i j - w i j)) - lam i * (h i + ∑ j, y i j)) := rfl

/-- Generator surplus `GS` in the direct participation model. -/
def generatorSurplus (c : ∀ i, Gen i → ℝ → ℝ) (lam : Node → ℝ) (y : ∀ i, Gen i → ℝ) : ℝ :=
  ∑ i, ∑ j, (lam i * y i j - c i j (y i j))

theorem generatorSurplus_def (c : ∀ i, Gen i → ℝ → ℝ) (lam : Node → ℝ) (y : ∀ i, Gen i → ℝ) :
    generatorSurplus c lam y = ∑ i, ∑ j, (lam i * y i j - c i j (y i j)) := rfl

/-- Merchandising surplus `MS` collected by the ISO. -/
def merchandisingSurplus (lam h : Node → ℝ) : ℝ :=
  ∑ i, lam i * h i

theorem merchandisingSurplus_def (lam h : Node → ℝ) :
    merchandisingSurplus lam h = ∑ i, lam i * h i := rfl

/-- Total social welfare `W_B` in the direct participation model. -/
def socialWelfareB (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (c : ∀ i, Gen i → ℝ → ℝ) (w : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ) : ℝ :=
  ∑ i, ((∑ j, u i j (C i j - w i j)) - ∑ j, c i j (y i j))

theorem socialWelfareB_def (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (c : ∀ i, Gen i → ℝ → ℝ) (w : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ) :
    socialWelfareB C u c w y = ∑ i, ((∑ j, u i j (C i j - w i j)) - ∑ j, c i j (y i j)) := rfl

/-- Under the nodal power balance equation `h = -Y - W`, `prosumerSurplusDirect` equals the direct
net-sale surplus `∑ i, (∑ j, u i j (C i j - w i j) + lam i * ∑ j, w i j)`. -/
theorem prosumerSurplusDirect_eq_of_balance (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (lam : Node → ℝ) {h : Node → ℝ} {w : ∀ i, Pros i → ℝ} {y : ∀ i, Gen i → ℝ}
    (hbal : ∀ i, h i = -(∑ j, y i j) - ∑ j, w i j) :
    prosumerSurplusDirect C u lam h w y =
      ∑ i, ((∑ j, u i j (C i j - w i j)) + lam i * ∑ j, w i j) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hbal i]
  ring

/-- Exact surplus decomposition `W_B = PS + GS + MS`. -/
theorem surplus_sum_eq_socialWelfareB (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (c : ∀ i, Gen i → ℝ → ℝ) (lam h : Node → ℝ) (w : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ) :
    prosumerSurplusDirect C u lam h w y + generatorSurplus c lam y + merchandisingSurplus lam h =
      socialWelfareB C u c w y := by
  simp only [prosumerSurplusDirect, generatorSurplus, merchandisingSurplus, socialWelfareB,
    mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Optimality predicate for the ISO's benchmark dispatch problem. -/
def IsDirectDispatchOpt (Z : ℝ) (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (yLo yHi : ∀ i, Gen i → ℝ) (c : ∀ i, Gen i → ℝ → ℝ) (B : Matrix Line Node ℝ) (f : Line → ℝ)
    (h : Node → ℝ) (w : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ) : Prop :=
  IsDirectDispatchFeasible Z C yLo yHi B f h w y ∧
    ∀ h' w' y', IsDirectDispatchFeasible Z C yLo yHi B f h' w' y' →
      socialWelfareB C u c w' y' ≤ socialWelfareB C u c w y

theorem isDirectDispatchOpt_def (Z : ℝ) (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (yLo yHi : ∀ i, Gen i → ℝ) (c : ∀ i, Gen i → ℝ → ℝ) (B : Matrix Line Node ℝ) (f : Line → ℝ)
    (h : Node → ℝ) (w : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ) :
    IsDirectDispatchOpt Z C u yLo yHi c B f h w y =
      (IsDirectDispatchFeasible Z C yLo yHi B f h w y ∧
        ∀ h' w' y', IsDirectDispatchFeasible Z C yLo yHi B f h' w' y' →
          socialWelfareB C u c w' y' ≤ socialWelfareB C u c w y) := rfl

@[simp, grind =]
theorem isDirectDispatchOpt_iff (Z : ℝ) (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (yLo yHi : ∀ i, Gen i → ℝ) (c : ∀ i, Gen i → ℝ → ℝ) (B : Matrix Line Node ℝ) (f : Line → ℝ)
    (h : Node → ℝ) (w : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ) :
    IsDirectDispatchOpt Z C u yLo yHi c B f h w y ↔
      IsDirectDispatchFeasible Z C yLo yHi B f h w y ∧
        ∀ h' w' y', IsDirectDispatchFeasible Z C yLo yHi B f h' w' y' →
          socialWelfareB C u c w' y' ≤ socialWelfareB C u c w y := Iff.rfl

theorem IsDirectDispatchOpt.feasible {Z : ℝ} {C : ∀ i, Pros i → ℝ} {u : ∀ i, Pros i → ℝ → ℝ}
    {yLo yHi : ∀ i, Gen i → ℝ} {c : ∀ i, Gen i → ℝ → ℝ} {B : Matrix Line Node ℝ} {f : Line → ℝ}
    {h : Node → ℝ} {w : ∀ i, Pros i → ℝ} {y : ∀ i, Gen i → ℝ}
    (hopt : IsDirectDispatchOpt Z C u yLo yHi c B f h w y) :
    IsDirectDispatchFeasible Z C yLo yHi B f h w y := hopt.1

theorem IsDirectDispatchOpt.le {Z : ℝ} {C : ∀ i, Pros i → ℝ} {u : ∀ i, Pros i → ℝ → ℝ}
    {yLo yHi : ∀ i, Gen i → ℝ} {c : ∀ i, Gen i → ℝ → ℝ} {B : Matrix Line Node ℝ} {f : Line → ℝ}
    {h : Node → ℝ} {w : ∀ i, Pros i → ℝ} {y : ∀ i, Gen i → ℝ}
    (hopt : IsDirectDispatchOpt Z C u yLo yHi c B f h w y)
    {h' : Node → ℝ} {w' : ∀ i, Pros i → ℝ} {y' : ∀ i, Gen i → ℝ}
    (hfeas : IsDirectDispatchFeasible Z C yLo yHi B f h' w' y') :
    socialWelfareB C u c w' y' ≤ socialWelfareB C u c w y := hopt.2 h' w' y' hfeas

section KKTDefs

variable [Fintype Line]

/-- KKT optimality conditions for the benchmark dispatch problem at an upper-interior point
(`w < C`, `y < yHi`), recording nodal multipliers `lam`, network balance multiplier `γ`,
nonnegative line multipliers `ν` for `B *ᵥ h ≤ f`, and lower-box multipliers `μLo`, `κLo`. -/
def IsDirectDispatchKKT (Z : ℝ) (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (yLo yHi : ∀ i, Gen i → ℝ) (c : ∀ i, Gen i → ℝ → ℝ) (B : Matrix Line Node ℝ) (f : Line → ℝ)
    (h : Node → ℝ) (w : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ)
    (lam : Node → ℝ) (γ : ℝ) (ν : Line → ℝ)
    (μLo : ∀ i, Pros i → ℝ) (κLo : ∀ i, Gen i → ℝ) : Prop :=
  IsDirectDispatchFeasible Z C yLo yHi B f h w y ∧
    (∀ i j, w i j < C i j) ∧ (∀ i j, y i j < yHi i j) ∧
    (∀ l, 0 ≤ ν l ∧ ν l * ((B *ᵥ h) l - f l) = 0) ∧
    (∀ i, lam i = γ + ∑ l, ν l * B l i) ∧
    (∀ i j, 0 ≤ μLo i j ∧ μLo i j * (C i j - Z - w i j) = 0) ∧
    (∀ i j, 0 ≤ κLo i j ∧ κLo i j * (yLo i j - y i j) = 0) ∧
    (∀ i j, (if w i j = C i j - Z then 0 else deriv (u i j) (C i j - w i j)) -
      μLo i j = lam i) ∧
    (∀ i j, (if y i j = yLo i j then 0 else deriv (c i j) (y i j)) - κLo i j = lam i)

theorem isDirectDispatchKKT_def (Z : ℝ) (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (yLo yHi : ∀ i, Gen i → ℝ) (c : ∀ i, Gen i → ℝ → ℝ) (B : Matrix Line Node ℝ) (f : Line → ℝ)
    (h : Node → ℝ) (w : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ)
    (lam : Node → ℝ) (γ : ℝ) (ν : Line → ℝ)
    (μLo : ∀ i, Pros i → ℝ) (κLo : ∀ i, Gen i → ℝ) :
    IsDirectDispatchKKT Z C u yLo yHi c B f h w y lam γ ν μLo κLo =
      (IsDirectDispatchFeasible Z C yLo yHi B f h w y ∧
        (∀ i j, w i j < C i j) ∧ (∀ i j, y i j < yHi i j) ∧
        (∀ l, 0 ≤ ν l ∧ ν l * ((B *ᵥ h) l - f l) = 0) ∧
        (∀ i, lam i = γ + ∑ l, ν l * B l i) ∧
        (∀ i j, 0 ≤ μLo i j ∧ μLo i j * (C i j - Z - w i j) = 0) ∧
        (∀ i j, 0 ≤ κLo i j ∧ κLo i j * (yLo i j - y i j) = 0) ∧
        (∀ i j, (if w i j = C i j - Z then 0 else deriv (u i j) (C i j - w i j)) -
          μLo i j = lam i) ∧
        (∀ i j, (if y i j = yLo i j then 0 else deriv (c i j) (y i j)) -
          κLo i j = lam i)) := rfl

@[simp, grind =]
theorem isDirectDispatchKKT_iff (Z : ℝ) (C : ∀ i, Pros i → ℝ) (u : ∀ i, Pros i → ℝ → ℝ)
    (yLo yHi : ∀ i, Gen i → ℝ) (c : ∀ i, Gen i → ℝ → ℝ) (B : Matrix Line Node ℝ) (f : Line → ℝ)
    (h : Node → ℝ) (w : ∀ i, Pros i → ℝ) (y : ∀ i, Gen i → ℝ)
    (lam : Node → ℝ) (γ : ℝ) (ν : Line → ℝ)
    (μLo : ∀ i, Pros i → ℝ) (κLo : ∀ i, Gen i → ℝ) :
    IsDirectDispatchKKT Z C u yLo yHi c B f h w y lam γ ν μLo κLo ↔
      IsDirectDispatchFeasible Z C yLo yHi B f h w y ∧
        (∀ i j, w i j < C i j) ∧ (∀ i j, y i j < yHi i j) ∧
        (∀ l, 0 ≤ ν l ∧ ν l * ((B *ᵥ h) l - f l) = 0) ∧
        (∀ i, lam i = γ + ∑ l, ν l * B l i) ∧
        (∀ i j, 0 ≤ μLo i j ∧ μLo i j * (C i j - Z - w i j) = 0) ∧
        (∀ i j, 0 ≤ κLo i j ∧ κLo i j * (yLo i j - y i j) = 0) ∧
        (∀ i j, (if w i j = C i j - Z then 0 else deriv (u i j) (C i j - w i j)) -
          μLo i j = lam i) ∧
        (∀ i j, (if y i j = yLo i j then 0 else deriv (c i j) (y i j)) -
          κLo i j = lam i) := Iff.rfl

end KKTDefs

end DispatchDefs

section DispatchExistenceUniqueness

private lemma direct_feasible_midpoint {Node Line : Type*} [Fintype Node]
    {Pros Gen : Node → Type*} [∀ i, Fintype (Pros i)] [∀ i, Fintype (Gen i)]
    {Z : ℝ} {C : ∀ i, Pros i → ℝ} {yLo yHi : ∀ i, Gen i → ℝ}
    {B : Matrix Line Node ℝ} {f : Line → ℝ}
    {h₁ h₂ : Node → ℝ} {w₁ w₂ : ∀ i, Pros i → ℝ} {y₁ y₂ : ∀ i, Gen i → ℝ}
    (hf₁ : IsDirectDispatchFeasible Z C yLo yHi B f h₁ w₁ y₁)
    (hf₂ : IsDirectDispatchFeasible Z C yLo yHi B f h₂ w₂ y₂) :
    IsDirectDispatchFeasible Z C yLo yHi B f
      (fun i ↦ (1 / 2 : ℝ) * h₁ i + (1 / 2 : ℝ) * h₂ i)
      (fun i j ↦ (1 / 2 : ℝ) * w₁ i j + (1 / 2 : ℝ) * w₂ i j)
      (fun i j ↦ (1 / 2 : ℝ) * y₁ i j + (1 / 2 : ℝ) * y₂ i j) := by
  refine ⟨fun i ↦ ?_, ?_, fun l ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have hb₁ := hf₁.1 i; have hb₂ := hf₂.1 i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
  · have hs₁ := hf₁.2.1; have hs₂ := hf₂.2.1
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith
  · have hl₁ := hf₁.2.2.1 l; have hl₂ := hf₂.2.2.1 l
    have hmul : (B *ᵥ fun i ↦ (1 / 2 : ℝ) * h₁ i + (1 / 2 : ℝ) * h₂ i) l =
        (1 / 2 : ℝ) * (B *ᵥ h₁) l + (1 / 2 : ℝ) * (B *ᵥ h₂) l := by
      simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul]; linarith
  · exact ⟨by linarith [(hf₁.2.2.2.1 i j).1, (hf₂.2.2.2.1 i j).1],
      by linarith [(hf₁.2.2.2.1 i j).2, (hf₂.2.2.2.1 i j).2]⟩
  · exact ⟨by linarith [(hf₁.2.2.2.2 i j).1, (hf₂.2.2.2.2 i j).1],
      by linarith [(hf₁.2.2.2.2 i j).2, (hf₂.2.2.2.2 i j).2]⟩

/-- Under participant regularity and dispatch feasibility, the ISO benchmark economic dispatch
problem admits a unique optimal solution `(h*, (x - d)*, y*)`. -/
theorem existsUnique_isDirectDispatchOpt {Node Line : Type*} [Fintype Node]
    {Pros Gen : Node → Type*} [∀ i, Fintype (Pros i)] [∀ i, Fintype (Gen i)]
    {Z : ℝ} {C : ∀ i, Pros i → ℝ} {u : ∀ i, Pros i → ℝ → ℝ}
    {yLo yHi : ∀ i, Gen i → ℝ} {c : ∀ i, Gen i → ℝ → ℝ}
    {B : Matrix Line Node ℝ} {f : Line → ℝ}
    (hu : ∀ i j, IsProsumerUtility Z (u i j))
    (hc : ∀ i j, IsGeneratorCost (yLo i j) (yHi i j) (c i j))
    (hfeas : ∃ h w y, IsDirectDispatchFeasible Z C yLo yHi B f h w y) :
    ∃! sol : (Node → ℝ) × (∀ i, Pros i → ℝ) × (∀ i, Gen i → ℝ),
      IsDirectDispatchOpt Z C u yLo yHi c B f sol.1 sol.2.1 sol.2.2 := by
  let hOfWY : (∀ i, Pros i → ℝ) × (∀ i, Gen i → ℝ) → Node → ℝ := fun p i ↦
    -(∑ j, p.2 i j) - ∑ j, p.1 i j
  let boxW : Set (∀ i, Pros i → ℝ) :=
    Set.univ.pi fun i ↦ Set.univ.pi fun j ↦ Icc (C i j - Z) (C i j)
  let boxY : Set (∀ i, Gen i → ℝ) :=
    Set.univ.pi fun i ↦ Set.univ.pi fun j ↦ Icc (yLo i j) (yHi i j)
  let S : Set ((∀ i, Pros i → ℝ) × (∀ i, Gen i → ℝ)) :=
    (boxW ×ˢ boxY) ∩ ({p | ∑ i, hOfWY p i = 0} ∩ {p | ∀ l, (B *ᵥ hOfWY p) l ≤ f l})
  have hS_comp : IsCompact S := by
    have hbox : IsCompact (boxW ×ˢ boxY) :=
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hh_cont : ∀ i, Continuous (fun p : (∀ i, Pros i → ℝ) × (∀ i, Gen i → ℝ) ↦ hOfWY p i) :=
      fun i ↦ (continuous_finsetSum _ fun j _ ↦
        (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)).neg.sub
        (continuous_finsetSum _ fun j _ ↦
          (continuous_apply j).comp ((continuous_apply i).comp continuous_fst))
    have hcl₁ : IsClosed {p : (∀ i, Pros i → ℝ) × (∀ i, Gen i → ℝ) | ∑ i, hOfWY p i = 0} :=
      isClosed_eq (continuous_finsetSum _ fun i _ ↦ hh_cont i) continuous_const
    have hcl₂ : IsClosed {p : (∀ i, Pros i → ℝ) × (∀ i, Gen i → ℝ) |
        ∀ l, (B *ᵥ hOfWY p) l ≤ f l} := by
      rw [show {p : (∀ i, Pros i → ℝ) × (∀ i, Gen i → ℝ) | ∀ l, (B *ᵥ hOfWY p) l ≤ f l} =
          ⋂ l, {p | (B *ᵥ hOfWY p) l ≤ f l} by ext; simp]
      refine isClosed_iInter fun l ↦ isClosed_le ?_ continuous_const
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (hh_cont i)
    exact hbox.inter_right (hcl₁.inter hcl₂)
  have hS_ne : S.Nonempty := by
    obtain ⟨h₀, w₀, y₀, hf₀⟩ := hfeas
    have hh : hOfWY (w₀, y₀) = h₀ := funext fun i ↦ (hf₀.1 i).symm
    exact ⟨(w₀, y₀), ⟨⟨fun i _ j _ ↦ hf₀.2.2.2.1 i j, fun i _ j _ ↦ hf₀.2.2.2.2 i j⟩,
      by simpa [hh] using hf₀.2.1, by simpa [hh] using hf₀.2.2.1⟩⟩
  have hW_cont : ContinuousOn (fun p : (∀ i, Pros i → ℝ) × (∀ i, Gen i → ℝ) ↦
      socialWelfareB C u c p.1 p.2) S := by
    refine continuousOn_finsetSum _ fun i _ ↦ ContinuousOn.sub ?_ ?_
    · refine continuousOn_finsetSum _ fun j _ ↦ (hu i j).continuousOn.comp
        (by fun_prop : Continuous fun p : (∀ i, Pros i → ℝ) × (∀ i, Gen i → ℝ) ↦
          C i j - p.1 i j).continuousOn fun p hp ↦ ?_
      have hw := hp.1.1 i trivial j trivial
      exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
    · refine continuousOn_finsetSum _ fun j _ ↦ (hc i j).continuousOn.comp
        (by fun_prop : Continuous fun p : (∀ i, Pros i → ℝ) × (∀ i, Gen i → ℝ) ↦
          p.2 i j).continuousOn fun p hp ↦ hp.1.2 i trivial j trivial
  obtain ⟨⟨wStar, yStar⟩, hmem, hmax⟩ := hS_comp.exists_isMaxOn hS_ne hW_cont
  have hfeasStar : IsDirectDispatchFeasible Z C yLo yHi B f (hOfWY (wStar, yStar)) wStar yStar :=
    ⟨fun _ ↦ rfl, hmem.2.1, hmem.2.2,
      fun i j ↦ hmem.1.1 i trivial j trivial, fun i j ↦ hmem.1.2 i trivial j trivial⟩
  have hoptStar : IsDirectDispatchOpt Z C u yLo yHi c B f (hOfWY (wStar, yStar)) wStar yStar := by
    refine ⟨hfeasStar, fun h' w' y' hf' ↦ ?_⟩
    have hh : hOfWY (w', y') = h' := funext fun i ↦ (hf'.1 i).symm
    have hmem' : (w', y') ∈ S :=
      ⟨⟨fun i _ j _ ↦ hf'.2.2.2.1 i j, fun i _ j _ ↦ hf'.2.2.2.2 i j⟩,
        by simpa [hh] using hf'.2.1, by simpa [hh] using hf'.2.2.1⟩
    exact hmax hmem'
  refine ⟨(hOfWY (wStar, yStar), wStar, yStar), hoptStar, ?_⟩
  rintro ⟨h₁, w₁, y₁⟩ hopt₁
  dsimp only at hopt₁
  let wMid : ∀ i, Pros i → ℝ := fun i j ↦ (1 / 2 : ℝ) * w₁ i j + (1 / 2 : ℝ) * wStar i j
  let yMid : ∀ i, Gen i → ℝ := fun i j ↦ (1 / 2 : ℝ) * y₁ i j + (1 / 2 : ℝ) * yStar i j
  have hEqVal : socialWelfareB C u c w₁ y₁ = socialWelfareB C u c wStar yStar :=
    le_antisymm (hoptStar.le hopt₁.feasible) (hopt₁.le hfeasStar)
  have hmidLe : socialWelfareB C u c wMid yMid ≤ socialWelfareB C u c wStar yStar :=
    hoptStar.le (direct_feasible_midpoint hopt₁.feasible hfeasStar)
  have hu_le : ∀ i j,
      (1 / 2 : ℝ) * u i j (C i j - w₁ i j) + (1 / 2 : ℝ) * u i j (C i j - wStar i j) ≤
        u i j (C i j - wMid i j) := fun i j ↦ by
    have hz₁ : C i j - w₁ i j ∈ Icc 0 Z :=
      ⟨by linarith [(hopt₁.feasible.2.2.2.1 i j).2], by linarith [(hopt₁.feasible.2.2.2.1 i j).1]⟩
    have hz₂ : C i j - wStar i j ∈ Icc 0 Z :=
      ⟨by linarith [(hfeasStar.2.2.2.1 i j).2], by linarith [(hfeasStar.2.2.2.1 i j).1]⟩
    have hconv := (hu i j).strictConcaveOn.concaveOn.2 hz₁ hz₂
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa only [smul_eq_mul, wMid, show C i j - ((1 / 2 : ℝ) * w₁ i j + (1 / 2 : ℝ) * wStar i j) =
      (1 / 2 : ℝ) * (C i j - w₁ i j) + (1 / 2 : ℝ) * (C i j - wStar i j) by ring] using hconv
  have hc_le : ∀ i j,
      -((1 / 2 : ℝ) * c i j (y₁ i j) + (1 / 2 : ℝ) * c i j (yStar i j)) ≤
        -c i j (yMid i j) := fun i j ↦ by
    have hconv := (hc i j).strictConvexOn.convexOn.2 (hopt₁.feasible.2.2.2.2 i j)
      (hfeasStar.2.2.2.2 i j) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    simp only [smul_eq_mul] at hconv
    linarith
  have hw_eq : w₁ = wStar := by
    by_contra hne
    have hne_pt : ∃ i₀ j₀, w₁ i₀ j₀ ≠ wStar i₀ j₀ := by
      by_contra h_all; push Not at h_all; exact hne (funext fun i ↦ funext fun j ↦ h_all i j)
    obtain ⟨i₀, j₀, hne₀⟩ := hne_pt
    have hu_lt :
        (1 / 2 : ℝ) * u i₀ j₀ (C i₀ j₀ - w₁ i₀ j₀) +
          (1 / 2 : ℝ) * u i₀ j₀ (C i₀ j₀ - wStar i₀ j₀) < u i₀ j₀ (C i₀ j₀ - wMid i₀ j₀) := by
      have hz₁ : C i₀ j₀ - w₁ i₀ j₀ ∈ Icc 0 Z :=
        ⟨by linarith [(hopt₁.feasible.2.2.2.1 i₀ j₀).2],
         by linarith [(hopt₁.feasible.2.2.2.1 i₀ j₀).1]⟩
      have hz₂ : C i₀ j₀ - wStar i₀ j₀ ∈ Icc 0 Z :=
        ⟨by linarith [(hfeasStar.2.2.2.1 i₀ j₀).2], by linarith [(hfeasStar.2.2.2.1 i₀ j₀).1]⟩
      have hlt := (hu i₀ j₀).strictConcaveOn.2 hz₁ hz₂ (fun h ↦ hne₀ (by linarith))
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simpa only [smul_eq_mul, wMid, show C i₀ j₀ - ((1 / 2 : ℝ) * w₁ i₀ j₀ +
        (1 / 2 : ℝ) * wStar i₀ j₀) = (1 / 2 : ℝ) * (C i₀ j₀ - w₁ i₀ j₀) +
        (1 / 2 : ℝ) * (C i₀ j₀ - wStar i₀ j₀) by ring] using hlt
    have hsumU_lt :
        (1 / 2 : ℝ) * ∑ i, ∑ j, u i j (C i j - w₁ i j) +
          (1 / 2 : ℝ) * ∑ i, ∑ j, u i j (C i j - wStar i j) <
          ∑ i, ∑ j, u i j (C i j - wMid i j) := by
      have h1 : ∀ i, ∑ j, ((1 / 2 : ℝ) * u i j (C i j - w₁ i j) +
            (1 / 2 : ℝ) * u i j (C i j - wStar i j)) ≤ ∑ j, u i j (C i j - wMid i j) :=
        fun i ↦ Finset.sum_le_sum fun j _ ↦ hu_le i j
      have h2 : ∑ j, ((1 / 2 : ℝ) * u i₀ j (C i₀ j - w₁ i₀ j) +
            (1 / 2 : ℝ) * u i₀ j (C i₀ j - wStar i₀ j)) < ∑ j, u i₀ j (C i₀ j - wMid i₀ j) :=
        Finset.sum_lt_sum (fun j _ ↦ hu_le i₀ j) ⟨j₀, Finset.mem_univ j₀, hu_lt⟩
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using
        Finset.sum_lt_sum (fun i _ ↦ h1 i) ⟨i₀, Finset.mem_univ i₀, h2⟩
    have hsumC_le :
        -((1 / 2 : ℝ) * ∑ i, ∑ j, c i j (y₁ i j) +
          (1 / 2 : ℝ) * ∑ i, ∑ j, c i j (yStar i j)) ≤ -∑ i, ∑ j, c i j (yMid i j) := by
      have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
        Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hc_le i j
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib] using h
    simp only [socialWelfareB, Finset.sum_sub_distrib] at hEqVal hmidLe
    linarith
  have hy_eq : y₁ = yStar := by
    by_contra hne
    have hne_pt : ∃ i₀ j₀, y₁ i₀ j₀ ≠ yStar i₀ j₀ := by
      by_contra h_all; push Not at h_all; exact hne (funext fun i ↦ funext fun j ↦ h_all i j)
    obtain ⟨i₀, j₀, hne₀⟩ := hne_pt
    have hc_lt :
        -((1 / 2 : ℝ) * c i₀ j₀ (y₁ i₀ j₀) + (1 / 2 : ℝ) * c i₀ j₀ (yStar i₀ j₀)) <
          -c i₀ j₀ (yMid i₀ j₀) := by
      have hlt := (hc i₀ j₀).strictConvexOn.2 (hopt₁.feasible.2.2.2.2 i₀ j₀)
        (hfeasStar.2.2.2.2 i₀ j₀) hne₀ (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hlt
      linarith
    have hsumC_lt :
        -((1 / 2 : ℝ) * ∑ i, ∑ j, c i j (y₁ i j) +
          (1 / 2 : ℝ) * ∑ i, ∑ j, c i j (yStar i j)) < -∑ i, ∑ j, c i j (yMid i j) := by
      have h1 : ∀ i, ∑ j, -((1 / 2 : ℝ) * c i j (y₁ i j) + (1 / 2 : ℝ) * c i j (yStar i j)) ≤
          ∑ j, -c i j (yMid i j) := fun i ↦ Finset.sum_le_sum fun j _ ↦ hc_le i j
      have h2 : ∑ j, -((1 / 2 : ℝ) * c i₀ j (y₁ i₀ j) + (1 / 2 : ℝ) * c i₀ j (yStar i₀ j)) <
          ∑ j, -c i₀ j (yMid i₀ j) :=
        Finset.sum_lt_sum (fun j _ ↦ hc_le i₀ j) ⟨j₀, Finset.mem_univ j₀, hc_lt⟩
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib] using
        Finset.sum_lt_sum (fun i _ ↦ h1 i) ⟨i₀, Finset.mem_univ i₀, h2⟩
    have hsumU_eq :
        ∑ i, ∑ j, u i j (C i j - wMid i j) =
          (1 / 2 : ℝ) * ∑ i, ∑ j, u i j (C i j - w₁ i j) +
            (1 / 2 : ℝ) * ∑ i, ∑ j, u i j (C i j - wStar i j) := by
      have h1 : ∑ i, ∑ j, u i j (C i j - wMid i j) =
          ∑ i, ∑ j, ((1 / 2 : ℝ) * u i j (C i j - w₁ i j) +
            (1 / 2 : ℝ) * u i j (C i j - wStar i j)) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          dsimp only [wMid]; rw [hw_eq]; ring_nf
      simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using h1
    simp only [socialWelfareB, Finset.sum_sub_distrib] at hEqVal hmidLe
    linarith
  have hh_eq : h₁ = hOfWY (wStar, yStar) := funext fun i ↦ by
    rw [hopt₁.feasible.1 i, hw_eq, hy_eq]
  ext <;> simp [hh_eq, hw_eq, hy_eq]

end DispatchExistenceUniqueness

section DispatchKKT

private lemma prosumer_tendsto_zero_slope {Z : ℝ} {u : ℝ → ℝ} (hu : IsProsumerUtility Z u)
    {z₀ : ℝ} (hz₀ : z₀ ∈ Ioo 0 Z) (M : ℝ) :
    ∃ t₀ > (0 : ℝ), ∀ t ∈ Ioo 0 t₀, t * z₀ ≤ Z ∧ M * t < u (t * z₀) - u 0 := by
  obtain ⟨δ, hδ0, hδ⟩ := ((nhdsGT_basis 0).eventually_iff).1
    (hu.tendsto_deriv_nhdsGT.eventually (eventually_gt_atTop (M / z₀)))
  let t₀ : ℝ := min 1 (δ / z₀)
  refine ⟨t₀, lt_min one_pos (div_pos hδ0 hz₀.1), fun t ⟨ht0, htt₀⟩ ↦ ?_⟩
  have htz_pos : 0 < t * z₀ := mul_pos ht0 hz₀.1
  have htz_lt_δ : t * z₀ < δ := (lt_div_iff₀ hz₀.1).1 (htt₀.trans_le (min_le_right _ _))
  have htz_le_Z : t * z₀ ≤ Z :=
    (mul_le_of_le_one_left hz₀.1.le (htt₀.trans_le (min_le_left _ _)).le).trans hz₀.2.le
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope u htz_pos
    (hu.continuousOn.mono (Icc_subset_Icc le_rfl htz_le_Z))
    (fun x hx ↦ (hu.differentiableAt (Ioo_subset_Ioo le_rfl htz_le_Z hx)).differentiableWithinAt)
  have hderiv_gt : M / z₀ < deriv u ξ := hδ ⟨hξ.1, hξ.2.trans htz_lt_δ⟩
  rw [hslope, sub_zero, lt_div_iff₀ htz_pos] at hderiv_gt
  have hcancel : (M / z₀) * (t * z₀) = M * t := by field_simp [hz₀.1.ne']
  rw [hcancel] at hderiv_gt
  exact ⟨htz_le_Z, hderiv_gt⟩

private lemma prosumer_secant_lower_bound {Z : ℝ} {u : ℝ → ℝ} (hu : IsProsumerUtility Z u)
    {zStar z₀ : ℝ} (hzStar : zStar ∈ Icc 0 Z) (hz₀ : z₀ ∈ Ioo 0 Z) :
    ∃ K : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      -K * t ≤ u ((1 - t) * zStar + t * z₀) - u zStar := by
  let K : ℝ := max 0 ((zStar - z₀) * deriv u z₀)
  refine ⟨K, fun t ⟨ht0, ht1⟩ ↦ ?_⟩
  have hK0 : 0 ≤ K := le_max_left _ _
  rcases le_or_gt zStar z₀ with hle | hlt
  · have hmem : (1 - t) * zStar + t * z₀ ∈ Icc 0 Z :=
      ⟨by nlinarith [hzStar.1, hz₀.1], by nlinarith [hzStar.2, hz₀.2]⟩
    have hmono := hu.monotoneOn hzStar hmem (by nlinarith : zStar ≤ (1 - t) * zStar + t * z₀)
    nlinarith [mul_nonneg hK0 ht0]
  · rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp
    · let zt : ℝ := (1 - t) * zStar + t * z₀
      have hzt_lt : zt < zStar := by dsimp only [zt]; nlinarith
      have hzt_ge : z₀ ≤ zt := by dsimp only [zt]; nlinarith
      have hIoo : Ioo zt zStar ⊆ Ioo 0 Z := Ioo_subset_Ioo (hz₀.1.le.trans hzt_ge) hzStar.2
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope u hzt_lt
        (hu.continuousOn.mono (Icc_subset_Icc (hz₀.1.le.trans hzt_ge) hzStar.2))
        (fun x hx ↦ (hu.differentiableAt (hIoo hx)).differentiableWithinAt)
      have hderiv_le : deriv u ξ ≤ deriv u z₀ :=
        (hu.strictAntiOn_deriv hz₀ (hIoo hξ) (hzt_ge.trans_lt hξ.1)).le
      have hdiff_eq : zStar - zt = t * (zStar - z₀) := by dsimp only [zt]; ring
      rw [hslope, div_le_iff₀ (sub_pos.2 hzt_lt)] at hderiv_le
      have hbound : u zStar - u zt ≤ deriv u z₀ * (zStar - zt) := by nlinarith [hderiv_le]
      have hK_ge : (zStar - z₀) * deriv u z₀ ≤ K := le_max_right _ _
      nlinarith [mul_le_mul_of_nonneg_left hK_ge ht0]

private lemma generator_tendsto_yHi_slope {yLo yHi : ℝ} {c : ℝ → ℝ}
    (hc : IsGeneratorCost yLo yHi c) {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo yLo yHi) (M : ℝ) :
    ∃ t₀ > (0 : ℝ), ∀ t ∈ Ioo 0 t₀,
      yLo ≤ yHi - t * (yHi - y₀) ∧ M * t < c yHi - c (yHi - t * (yHi - y₀)) := by
  obtain ⟨δ, hδ_lt, hδ⟩ := ((nhdsLT_basis yHi).eventually_iff).1
    (hc.tendsto_deriv_nhdsLT.eventually (eventually_gt_atTop (M / (yHi - y₀))))
  have hdiff_pos : 0 < yHi - y₀ := sub_pos.2 hy₀.2
  let t₀ : ℝ := min 1 ((yHi - δ) / (yHi - y₀))
  refine ⟨t₀, lt_min one_pos (div_pos (sub_pos.2 hδ_lt) hdiff_pos), fun t ⟨ht0, htt₀⟩ ↦ ?_⟩
  have ht1 : t ≤ 1 := (htt₀.trans_le (min_le_left _ _)).le
  have hyt_ge : yLo ≤ yHi - t * (yHi - y₀) := by nlinarith [hy₀.1]
  have hyt_lt : yHi - t * (yHi - y₀) < yHi := by nlinarith [mul_pos ht0 hdiff_pos]
  have hyt_gt_δ : δ < yHi - t * (yHi - y₀) := by
    have hlt := (lt_div_iff₀ hdiff_pos).1 (htt₀.trans_le (min_le_right _ _))
    linarith
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope c hyt_lt
    (hc.continuousOn.mono (Icc_subset_Icc hyt_ge le_rfl))
    (fun x hx ↦ (hc.differentiableAt (Ioo_subset_Ioo hyt_ge le_rfl hx)).differentiableWithinAt)
  have hderiv_gt : M / (yHi - y₀) < deriv c ξ := hδ ⟨hyt_gt_δ.trans hξ.1, hξ.2⟩
  rw [hslope, lt_div_iff₀ (sub_pos.2 hyt_lt)] at hderiv_gt
  have hcancel : (M / (yHi - y₀)) * (yHi - (yHi - t * (yHi - y₀))) = M * t := by
    field_simp [hdiff_pos.ne']; ring
  rw [hcancel] at hderiv_gt
  exact ⟨hyt_ge, hderiv_gt⟩

private lemma generator_secant_lower_bound {yLo yHi : ℝ} {c : ℝ → ℝ}
    (hc : IsGeneratorCost yLo yHi c) {yStar y₀ : ℝ}
    (hyStar : yStar ∈ Icc yLo yHi) (hy₀ : y₀ ∈ Ioo yLo yHi) :
    ∃ K : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      -K * t ≤ -(c ((1 - t) * yStar + t * y₀) - c yStar) := by
  let K : ℝ := max 0 ((y₀ - yStar) * deriv c y₀)
  refine ⟨K, fun t ⟨ht0, ht1⟩ ↦ ?_⟩
  have hK0 : 0 ≤ K := le_max_left _ _
  rcases le_or_gt y₀ yStar with hle | hlt
  · have hmem : (1 - t) * yStar + t * y₀ ∈ Icc yLo yHi :=
      ⟨by nlinarith [hyStar.1, hy₀.1], by nlinarith [hyStar.2, hy₀.2]⟩
    have hmono := hc.monotoneOn hmem hyStar (by nlinarith : (1 - t) * yStar + t * y₀ ≤ yStar)
    nlinarith [mul_nonneg hK0 ht0]
  · rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp
    · let yt : ℝ := (1 - t) * yStar + t * y₀
      have hyt_gt : yStar < yt := by dsimp only [yt]; nlinarith
      have hyt_le : yt ≤ y₀ := by dsimp only [yt]; nlinarith
      have hIoo : Ioo yStar yt ⊆ Ioo yLo yHi := Ioo_subset_Ioo hyStar.1 (hyt_le.trans hy₀.2.le)
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope c hyt_gt
        (hc.continuousOn.mono (Icc_subset_Icc hyStar.1 (hyt_le.trans hy₀.2.le)))
        (fun x hx ↦ (hc.differentiableAt (hIoo hx)).differentiableWithinAt)
      have hderiv_le : deriv c ξ ≤ deriv c y₀ :=
        (hc.strictMonoOn_deriv (hIoo hξ) hy₀ (hξ.2.trans_le hyt_le)).le
      have hdiff_eq : yt - yStar = t * (y₀ - yStar) := by dsimp only [yt]; ring
      rw [hslope, div_le_iff₀ (sub_pos.2 hyt_gt)] at hderiv_le
      have hbound : c yt - c yStar ≤ deriv c y₀ * (yt - yStar) := by nlinarith [hderiv_le]
      have hK_ge : (y₀ - yStar) * deriv c y₀ ≤ K := le_max_right _ _
      nlinarith [mul_le_mul_of_nonneg_left hK_ge ht0]

private noncomputable def extendRight (Z : ℝ) (u : ℝ → ℝ) (z : ℝ) : ℝ :=
  if z ≤ Z then u z else u Z

private lemma extendRight_eq_of_le {Z : ℝ} {u : ℝ → ℝ} {z : ℝ} (hz : z ≤ Z) :
    extendRight Z u z = u z := ite_eq_left hz

private lemma hasDerivAt_extendRight_of_mem {Z : ℝ} {u : ℝ → ℝ}
    (hu : IsProsumerUtility Z u) {z : ℝ} (hz : z ∈ Ioc 0 Z) :
    HasDerivAt (extendRight Z u) (if z = Z then 0 else deriv u z) z := by
  rcases eq_or_lt_of_le hz.2 with rfl | hlt
  · rw [ite_eq_left rfl, hasDerivAt_iff_tendsto_slope, ← nhdsLT_sup_nhdsGT, tendsto_sup]
    constructor
    · rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨a, ha_lt, ha⟩ := ((nhdsLT_basis z).eventually_iff).1
        (hu.tendsto_deriv_nhdsLT.eventually (Metric.ball_mem_nhds 0 hε))
      refine ⟨min z (z - a), lt_min hu.z_pos (sub_pos.2 ha_lt), fun y hy hdist ↦ ?_⟩
      have hy_gt_0 : 0 < y := by
        rw [Real.dist_eq, abs_lt] at hdist; linarith [min_le_left z (z - a), hdist.1]
      have hy_gt_a : a < y := by
        rw [Real.dist_eq, abs_lt] at hdist; linarith [min_le_right z (z - a), hdist.1]
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope u hy
        (hu.continuousOn.mono (Icc_subset_Icc hy_gt_0.le le_rfl))
        (fun x hx ↦
          DifferentiableAt.differentiableWithinAt
            (hu.differentiableAt (Ioo_subset_Ioo hy_gt_0.le le_rfl hx)))
      have hball : dist (deriv u ξ) 0 < ε := ha ⟨hy_gt_a.trans hξ.1, hξ.2⟩
      have hslope_eq : slope (extendRight z u) z y = deriv u ξ := by
        rw [slope_def_field, extendRight_eq_of_le hy.le, extendRight_eq_of_le le_rfl, hslope,
          div_eq_div_iff (sub_ne_zero.2 hy.ne) (sub_ne_zero.2 hy.ne')]
        ring
      rwa [hslope_eq]
    · refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin (s := Ioi z)] with y hy
      simp only [slope_def_field, extendRight, ite_eq_right (not_le.2 hy), ite_eq_left le_rfl,
        sub_self, zero_div]
  · rw [ite_eq_right hlt.ne]
    refine (hu.differentiableAt ⟨hz.1, hlt⟩).hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hz.1 hlt] with y hy
    exact extendRight_eq_of_le hy.2.le

private noncomputable def extendLeft (yLo : ℝ) (c : ℝ → ℝ) (y : ℝ) : ℝ :=
  if yLo ≤ y then c y else c yLo

private lemma extendLeft_eq_of_le {yLo : ℝ} {c : ℝ → ℝ} {y : ℝ} (hy : yLo ≤ y) :
    extendLeft yLo c y = c y := ite_eq_left hy

private lemma hasDerivAt_extendLeft_of_mem {yLo yHi : ℝ} {c : ℝ → ℝ}
    (hc : IsGeneratorCost yLo yHi c) {y : ℝ} (hy : y ∈ Ico yLo yHi) :
    HasDerivAt (extendLeft yLo c) (if y = yLo then 0 else deriv c y) y := by
  rcases eq_or_lt_of_le hy.1 with rfl | hgt
  · rw [ite_eq_left rfl, hasDerivAt_iff_tendsto_slope, ← nhdsLT_sup_nhdsGT, tendsto_sup]
    constructor
    · refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin (s := Iio yLo)] with z hz
      simp only [slope_def_field, extendLeft, ite_eq_right (not_le.2 hz), ite_eq_left le_rfl,
        sub_self, zero_div]
    · rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨b, hb_gt, hb⟩ := ((nhdsGT_basis yLo).eventually_iff).1
        (hc.tendsto_deriv_nhdsGT.eventually (Metric.ball_mem_nhds 0 hε))
      refine ⟨min (yHi - yLo) (b - yLo), lt_min (sub_pos.2 hc.lt) (sub_pos.2 hb_gt),
        fun z hz hdist ↦ ?_⟩
      have hz_lt_hi : z < yHi := by
        rw [Real.dist_eq, abs_lt] at hdist; linarith [min_le_left (yHi - yLo) (b - yLo), hdist.2]
      have hz_lt_b : z < b := by
        rw [Real.dist_eq, abs_lt] at hdist; linarith [min_le_right (yHi - yLo) (b - yLo), hdist.2]
      obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope c hz
        (hc.continuousOn.mono (Icc_subset_Icc le_rfl hz_lt_hi.le))
        (fun x hx ↦
          DifferentiableAt.differentiableWithinAt
            (hc.differentiableAt (Ioo_subset_Ioo le_rfl hz_lt_hi.le hx)))
      have hball : dist (deriv c ξ) 0 < ε := hb ⟨hξ.1, hξ.2.trans hz_lt_b⟩
      have hslope_eq : slope (extendLeft yLo c) yLo z = deriv c ξ := by
        rw [slope_def_field, extendLeft_eq_of_le hz.le, extendLeft_eq_of_le le_rfl, hslope]
      rwa [hslope_eq]
  · rw [ite_eq_right hgt.ne']
    refine (hc.differentiableAt ⟨hgt, hy.2⟩).hasDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hgt hy.2] with z hz
    exact extendLeft_eq_of_le hz.1.le

private lemma sum_sub_singleton_ge {Node : Type*} [Fintype Node]
    {A : Node → Type*} [∀ i, Fintype (A i)]
    {K f_diff : ∀ i, A i → ℝ} {t : ℝ} (ht_pos : 0 < t)
    (hK0 : ∀ i j, 0 ≤ K i j) (hall : ∀ i j, -K i j * t ≤ f_diff i j)
    (i₀ : Node) (j₀ : A i₀) :
    -(∑ i, ∑ j, K i j) * t ≤ (∑ i, ∑ j, f_diff i j) - f_diff i₀ j₀ := by
  classical
  have hnode : ∀ i, ∑ j, (-K i j * t) ≤
      (∑ j, f_diff i j) - if i = i₀ then f_diff i₀ j₀ else 0 := fun i ↦ by
    by_cases hi : i = i₀
    · subst hi
      rw [ite_eq_left rfl, ← Finset.sum_erase_eq_sub (Finset.mem_univ j₀)]
      have h2 := Finset.add_sum_erase (Finset.univ : Finset (A i))
        (fun j ↦ -K i j * t) (Finset.mem_univ j₀)
      have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase j₀) ↦ hall i j
      nlinarith [hK0 i j₀, ht_pos]
    · rw [ite_eq_right hi, sub_zero]
      exact Finset.sum_le_sum fun j _ ↦ hall i j
  have htot := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hnode i
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← Finset.sum_mul, Finset.sum_neg_distrib] at htot
  linarith

private lemma direct_opt_upper_interior {Node Line : Type*} [Fintype Node]
    {Pros Gen : Node → Type*} [∀ i, Fintype (Pros i)] [∀ i, Fintype (Gen i)]
    {Z : ℝ} {C : ∀ i, Pros i → ℝ} {u : ∀ i, Pros i → ℝ → ℝ}
    {yLo yHi : ∀ i, Gen i → ℝ} {c : ∀ i, Gen i → ℝ → ℝ}
    {B : Matrix Line Node ℝ} {f : Line → ℝ}
    {hStar : Node → ℝ} {wStar : ∀ i, Pros i → ℝ} {yStar : ∀ i, Gen i → ℝ}
    (hu : ∀ i j, IsProsumerUtility Z (u i j))
    (hc : ∀ i j, IsGeneratorCost (yLo i j) (yHi i j) (c i j))
    (hstrict : IsDirectDispatchStrictBoxFeasible Z C yLo yHi B f)
    (hopt : IsDirectDispatchOpt Z C u yLo yHi c B f hStar wStar yStar) :
    (∀ i j, wStar i j < C i j) ∧ (∀ i j, yStar i j < yHi i j) := by
  classical
  obtain ⟨h₀, w₀, y₀, hf₀, hw₀, hy₀⟩ := hstrict
  have hcombFeas : ∀ t ∈ Icc (0 : ℝ) 1,
      IsDirectDispatchFeasible Z C yLo yHi B f
        (fun i ↦ (1 - t) * hStar i + t * h₀ i)
        (fun i j ↦ (1 - t) * wStar i j + t * w₀ i j)
        (fun i j ↦ (1 - t) * yStar i j + t * y₀ i j) := fun t ⟨ht0, ht1⟩ ↦ by
    refine ⟨fun i ↦ ?_, ?_, fun l ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have hb₁ := hopt.feasible.1 i; have hb₂ := hf₀.1 i
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hb₁, hb₂]; ring
    · have hs₁ := hopt.feasible.2.1; have hs₂ := hf₀.2.1
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hs₁, hs₂]; ring
    · have hl₁ := hopt.feasible.2.2.1 l; have hl₂ := hf₀.2.2.1 l
      have hmul : (B *ᵥ fun i ↦ (1 - t) * hStar i + t * h₀ i) l =
          (1 - t) * (B *ᵥ hStar) l + t * (B *ᵥ h₀) l := by
        simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
        congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hmul]; nlinarith [sub_nonneg.2 ht1]
    · have hw₁ := hopt.feasible.2.2.2.1 i j; have hw₂ := Ioo_subset_Icc_self (hw₀ i j)
      exact ⟨by nlinarith [hw₁.1, hw₂.1, sub_nonneg.2 ht1],
        by nlinarith [hw₁.2, hw₂.2, sub_nonneg.2 ht1]⟩
    · have hy₁ := hopt.feasible.2.2.2.2 i j; have hy₂ := Ioo_subset_Icc_self (hy₀ i j)
      exact ⟨by nlinarith [hy₁.1, hy₂.1, sub_nonneg.2 ht1],
        by nlinarith [hy₁.2, hy₂.2, sub_nonneg.2 ht1]⟩
  have hKu : ∀ (i : Node) (j : Pros i), ∃ K ≥ (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      -K * t ≤ u i j (C i j - ((1 - t) * wStar i j + t * w₀ i j)) -
        u i j (C i j - wStar i j) := fun i j ↦ by
    have hzStar : C i j - wStar i j ∈ Icc 0 Z :=
      ⟨by linarith [(hopt.feasible.2.2.2.1 i j).2], by linarith [(hopt.feasible.2.2.2.1 i j).1]⟩
    have hz₀ : C i j - w₀ i j ∈ Ioo 0 Z :=
      ⟨by linarith [(hw₀ i j).2], by linarith [(hw₀ i j).1]⟩
    obtain ⟨K, hK⟩ := prosumer_secant_lower_bound (hu i j) hzStar hz₀
    refine ⟨max K 0, le_max_right _ _, fun t ht ↦ ?_⟩
    rw [show C i j - ((1 - t) * wStar i j + t * w₀ i j) =
      (1 - t) * (C i j - wStar i j) + t * (C i j - w₀ i j) by ring]
    exact le_trans (by nlinarith [ht.1, le_max_left K 0]) (hK t ht)
  have hKc : ∀ (i : Node) (j : Gen i), ∃ K ≥ (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      -K * t ≤ -(c i j ((1 - t) * yStar i j + t * y₀ i j) - c i j (yStar i j)) := fun i j ↦ by
    obtain ⟨K, hK⟩ := generator_secant_lower_bound (hc i j) (hopt.feasible.2.2.2.2 i j) (hy₀ i j)
    exact ⟨max K 0, le_max_right _ _, fun t ht ↦
      le_trans (by nlinarith [ht.1, le_max_left K 0]) (hK t ht)⟩
  choose Ku hKu0 hKu using hKu
  choose Kc hKc0 hKc using hKc
  let Ktot : ℝ := (∑ i, ∑ j, Ku i j) + (∑ i, ∑ j, Kc i j)
  constructor
  · intro i₀ j₀; by_contra hnot
    have hweq : wStar i₀ j₀ = C i₀ j₀ := le_antisymm (hopt.feasible.2.2.2.1 i₀ j₀).2 (not_lt.1 hnot)
    have hz₀ : C i₀ j₀ - w₀ i₀ j₀ ∈ Ioo 0 Z :=
      ⟨by linarith [(hw₀ i₀ j₀).2], by linarith [(hw₀ i₀ j₀).1]⟩
    obtain ⟨t₀, ht₀, hslope⟩ := prosumer_tendsto_zero_slope (hu i₀ j₀) hz₀ (Ktot + 1)
    let t : ℝ := min (1 / 2 : ℝ) (t₀ / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (half_pos ht₀)
    have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hdiff_le := sub_nonpos.2 (hopt.le (hcombFeas t ⟨ht_pos.le, ht_le1⟩))
    have hterm₀ : (Ktot + 1) * t <
        u i₀ j₀ (C i₀ j₀ - ((1 - t) * wStar i₀ j₀ + t * w₀ i₀ j₀)) -
          u i₀ j₀ (C i₀ j₀ - wStar i₀ j₀) := by
      rw [show C i₀ j₀ - ((1 - t) * wStar i₀ j₀ + t * w₀ i₀ j₀) =
        t * (C i₀ j₀ - w₀ i₀ j₀) by rw [hweq]; ring, hweq, sub_self]
      exact (hslope t ⟨ht_pos, (min_le_right _ _).trans_lt (half_lt_self ht₀)⟩).2
    have hrestU := sum_sub_singleton_ge ht_pos hKu0 (fun i j ↦ hKu i j t ⟨ht_pos.le, ht_le1⟩) i₀ j₀
    have hsumC : -(∑ i, ∑ j, Kc i j) * t ≤
        ∑ i, ∑ j, -(c i j ((1 - t) * yStar i j + t * y₀ i j) - c i j (yStar i j)) :=
      calc -(∑ i, ∑ j, Kc i j) * t
          = ∑ i, ∑ j, (-Kc i j * t) := by
            simp only [← Finset.sum_mul, Finset.sum_neg_distrib, neg_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j _ ↦ hKc i j t ⟨ht_pos.le, ht_le1⟩
    simp only [socialWelfareB, Finset.sum_sub_distrib] at hdiff_le
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hrestU hsumC
    dsimp only [Ktot] at hterm₀
    linarith
  · intro i₀ j₀; by_contra hnot
    have hyeq : yStar i₀ j₀ = yHi i₀ j₀ :=
      le_antisymm (hopt.feasible.2.2.2.2 i₀ j₀).2 (not_lt.1 hnot)
    obtain ⟨t₀, ht₀, hslope⟩ := generator_tendsto_yHi_slope (hc i₀ j₀) (hy₀ i₀ j₀) (Ktot + 1)
    let t : ℝ := min (1 / 2 : ℝ) (t₀ / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (half_pos ht₀)
    have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hdiff_le := sub_nonpos.2 (hopt.le (hcombFeas t ⟨ht_pos.le, ht_le1⟩))
    have hterm₀ : (Ktot + 1) * t <
        -(c i₀ j₀ ((1 - t) * yStar i₀ j₀ + t * y₀ i₀ j₀) - c i₀ j₀ (yStar i₀ j₀)) := by
      rw [show (1 - t) * yStar i₀ j₀ + t * y₀ i₀ j₀ =
        yHi i₀ j₀ - t * (yHi i₀ j₀ - y₀ i₀ j₀) by rw [hyeq]; ring, hyeq]
      linarith [(hslope t ⟨ht_pos, (min_le_right _ _).trans_lt (half_lt_self ht₀)⟩).2]
    have hrestC := sum_sub_singleton_ge ht_pos hKc0 (fun i j ↦ hKc i j t ⟨ht_pos.le, ht_le1⟩) i₀ j₀
    have hsumU : -(∑ i, ∑ j, Ku i j) * t ≤
        ∑ i, ∑ j, (u i j (C i j - ((1 - t) * wStar i j + t * w₀ i j)) -
          u i j (C i j - wStar i j)) :=
      calc -(∑ i, ∑ j, Ku i j) * t
          = ∑ i, ∑ j, (-Ku i j * t) := by
            simp only [← Finset.sum_mul, Finset.sum_neg_distrib, neg_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j _ ↦ hKu i j t ⟨ht_pos.le, ht_le1⟩
    simp only [socialWelfareB, Finset.sum_sub_distrib] at hdiff_le
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hrestC hsumU
    dsimp only [Ktot] at hterm₀
    linarith

private abbrev DirectIdx (Node : Type*) (Pros Gen : Node → Type*) :=
  Node ⊕ (Σ i : Node, Pros i) ⊕ (Σ i : Node, Gen i)

private abbrev DirectSpace (Node : Type*) (Pros Gen : Node → Type*) :=
  EuclideanSpace ℝ (DirectIdx Node Pros Gen)

private abbrev DirectKKTIdx (Node Line : Type*) (Pros Gen : Node → Type*) :=
  Node ⊕ Node ⊕ Unit ⊕ Unit ⊕ Line ⊕
    (Σ i : Node, Pros i) ⊕ (Σ i : Node, Pros i) ⊕
    (Σ i : Node, Gen i) ⊕ (Σ i : Node, Gen i)

/-- Under participant regularity and strict box feasibility, any optimal solution `(h*, w*, y*)` of
the ISO dispatch problem avoids the upper box boundaries (`w* < C`, `y* < yHi`) and admits KKT
multipliers `(lam, γ, ν, μLo, κLo)` satisfying `IsDirectDispatchKKT`. -/
theorem exists_kkt_of_isDirectDispatchOpt_of_strictFeasible
    {Node Line : Type*} [Fintype Node] [Fintype Line]
    {Pros Gen : Node → Type*} [∀ i, Fintype (Pros i)] [∀ i, Fintype (Gen i)]
    {Z : ℝ} {C : ∀ i, Pros i → ℝ} {u : ∀ i, Pros i → ℝ → ℝ}
    {yLo yHi : ∀ i, Gen i → ℝ} {c : ∀ i, Gen i → ℝ → ℝ}
    {B : Matrix Line Node ℝ} {f : Line → ℝ}
    {hStar : Node → ℝ} {wStar : ∀ i, Pros i → ℝ} {yStar : ∀ i, Gen i → ℝ}
    (hu : ∀ i j, IsProsumerUtility Z (u i j))
    (hc : ∀ i j, IsGeneratorCost (yLo i j) (yHi i j) (c i j))
    (hstrict : IsDirectDispatchStrictBoxFeasible Z C yLo yHi B f)
    (hopt : IsDirectDispatchOpt Z C u yLo yHi c B f hStar wStar yStar) :
    ∃ lam γ ν μLo κLo,
      IsDirectDispatchKKT Z C u yLo yHi c B f hStar wStar yStar lam γ ν μLo κLo := by
  classical
  obtain ⟨hw_lt, hy_lt⟩ := direct_opt_upper_interior hu hc hstrict hopt
  let eBal : Node → DirectSpace Node Pros Gen := fun i ↦
    EuclideanSpace.single (Sum.inl i) 1 +
      (∑ j : Pros i, EuclideanSpace.single (Sum.inr (Sum.inl ⟨i, j⟩)) 1) +
      (∑ j : Gen i, EuclideanSpace.single (Sum.inr (Sum.inr ⟨i, j⟩)) 1)
  let eSum : DirectSpace Node Pros Gen := ∑ i : Node, EuclideanSpace.single (Sum.inl i) 1
  let eLine : Line → DirectSpace Node Pros Gen := fun l ↦
    ∑ i : Node, (B l i) • EuclideanSpace.single (Sum.inl i) 1
  let ePros : (Σ i : Node, Pros i) → DirectSpace Node Pros Gen := fun p ↦
    EuclideanSpace.single (Sum.inr (Sum.inl p)) 1
  let eGen : (Σ i : Node, Gen i) → DirectSpace Node Pros Gen := fun q ↦
    EuclideanSpace.single (Sum.inr (Sum.inr q)) 1
  let cVec : DirectKKTIdx Node Line Pros Gen → DirectSpace Node Pros Gen :=
    Sum.elim eBal (Sum.elim (-eBal) (Sum.elim (fun _ ↦ eSum) (Sum.elim (fun _ ↦ -eSum)
      (Sum.elim eLine (Sum.elim ePros (Sum.elim (-ePros) (Sum.elim eGen (-eGen))))))))
  let dVal : DirectKKTIdx Node Line Pros Gen → ℝ :=
    Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0)
      (Sum.elim f (Sum.elim (fun p ↦ C p.1 p.2) (Sum.elim (fun p ↦ -(C p.1 p.2 - Z))
        (Sum.elim (fun q ↦ yHi q.1 q.2) (fun q ↦ -yLo q.1 q.2))))))))
  have hc_inner : ∀ (v : DirectSpace Node Pros Gen),
      (∀ k : DirectKKTIdx Node Line Pros Gen, ⟪cVec k, v⟫_ℝ ≤ dVal k) ↔
        IsDirectDispatchFeasible Z C yLo yHi B f
          (fun i ↦ v (Sum.inl i))
          (fun i j ↦ v (Sum.inr (Sum.inl ⟨i, j⟩)))
          (fun i j ↦ v (Sum.inr (Sum.inr ⟨i, j⟩))) := fun v ↦ by
    have hbal_in : ∀ i, ⟪eBal i, v⟫_ℝ = v (Sum.inl i) +
        (∑ j, v (Sum.inr (Sum.inl ⟨i, j⟩))) + (∑ j, v (Sum.inr (Sum.inr ⟨i, j⟩))) := fun i ↦ by
      simp [eBal, inner_add_left, sum_inner, EuclideanSpace.inner_single_left]
    have hsum_in : ⟪eSum, v⟫_ℝ = ∑ i, v (Sum.inl i) := by
      simp [eSum, sum_inner, EuclideanSpace.inner_single_left]
    have hline_in : ∀ l, ⟪eLine l, v⟫_ℝ = (B *ᵥ fun i ↦ v (Sum.inl i)) l := fun l ↦ by
      simp [eLine, sum_inner, real_inner_smul_left, EuclideanSpace.inner_single_left,
        Matrix.mulVec, dotProduct]
    have hpros_in : ∀ p, ⟪ePros p, v⟫_ℝ = v (Sum.inr (Sum.inl p)) := fun p ↦ by
      simp [ePros, EuclideanSpace.inner_single_left]
    have hgen_in : ∀ q, ⟪eGen q, v⟫_ℝ = v (Sum.inr (Sum.inr q)) := fun q ↦ by
      simp [eGen, EuclideanSpace.inner_single_left]
    simp only [cVec, dVal, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      inner_neg_left, hbal_in, hsum_in, hline_in, hpros_in, hgen_in,
      isDirectDispatchFeasible_iff, Icc, Set.mem_ofPred_eq, Sigma.forall, forall_const]
    constructor
    · rintro ⟨hbP, hbN, hsP, hsN, hl, hpP, hpN, hgP, hgN⟩
      refine ⟨fun i ↦ by linarith [hbP i, hbN i], by linarith, hl,
        fun i j ↦ ⟨by linarith [hpN i j], hpP i j⟩, fun i j ↦ ⟨by linarith [hgN i j], hgP i j⟩⟩
    · rintro ⟨hb, hs, hl, hp, hg⟩
      refine ⟨fun i ↦ by linarith [hb i], fun i ↦ by linarith [hb i], by linarith, by linarith,
        hl, fun i j ↦ (hp i j).2, fun i j ↦ by linarith [(hp i j).1],
        fun i j ↦ (hg i j).2, fun i j ↦ by linarith [(hg i j).1]⟩
  let x₀ : DirectSpace Node Pros Gen := WithLp.toLp 2 (Sum.elim hStar
    (Sum.elim (fun p : Σ i, Pros i ↦ wStar p.1 p.2) (fun q : Σ i, Gen i ↦ yStar q.1 q.2)))
  have hx₀_h : ∀ i, x₀ (Sum.inl i) = hStar i := fun _ ↦ rfl
  have hx₀_w : ∀ i j, x₀ (Sum.inr (Sum.inl ⟨i, j⟩)) = wStar i j := fun _ _ ↦ rfl
  have hx₀_y : ∀ i j, x₀ (Sum.inr (Sum.inr ⟨i, j⟩)) = yStar i j := fun _ _ ↦ rfl
  have hx₀_mem : x₀ ∈ (Set.univ : Set (DirectSpace Node Pros Gen)) ∩
      {v | ∀ k : DirectKKTIdx Node Line Pros Gen, ⟪cVec k, v⟫_ℝ ≤ dVal k} := by
    refine ⟨Set.mem_univ _, (hc_inner x₀).2 ?_⟩
    simpa [hx₀_h, hx₀_w, hx₀_y] using hopt.feasible
  let F : DirectSpace Node Pros Gen → ℝ := fun v ↦
    (∑ q : Σ i, Gen i, extendLeft (yLo q.1 q.2) (c q.1 q.2) (v (Sum.inr (Sum.inr q)))) -
      (∑ p : Σ i, Pros i, extendRight Z (u p.1 p.2) (C p.1 p.2 - v (Sum.inr (Sum.inl p))))
  have hF_eq : ∀ v : DirectSpace Node Pros Gen,
      (∀ i j, v (Sum.inr (Sum.inl ⟨i, j⟩)) ∈ Icc (C i j - Z) (C i j)) →
      (∀ i j, v (Sum.inr (Sum.inr ⟨i, j⟩)) ∈ Icc (yLo i j) (yHi i j)) →
      F v = -socialWelfareB C u c
        (fun i j ↦ v (Sum.inr (Sum.inl ⟨i, j⟩))) (fun i j ↦ v (Sum.inr (Sum.inr ⟨i, j⟩))) :=
    fun v hv_w hv_y ↦ by
    dsimp only [F, socialWelfareB]
    have hU : ∑ p : Σ i, Pros i,
        extendRight Z (u p.1 p.2) (C p.1 p.2 - v (Sum.inr (Sum.inl p))) =
        ∑ i, ∑ j, u i j (C i j - v (Sum.inr (Sum.inl ⟨i, j⟩))) := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        extendRight_eq_of_le (by linarith [(hv_w i j).1])
    have hC : ∑ q : Σ i, Gen i,
        extendLeft (yLo q.1 q.2) (c q.1 q.2) (v (Sum.inr (Sum.inr q))) =
        ∑ i, ∑ j, c i j (v (Sum.inr (Sum.inr ⟨i, j⟩))) := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        extendLeft_eq_of_le (hv_y i j).1
    rw [hU, hC, Finset.sum_sub_distrib]; ring
  have hmin : IsLocalMinOn F
      ((Set.univ : Set (DirectSpace Node Pros Gen)) ∩
        {v | ∀ k : DirectKKTIdx Node Line Pros Gen, ⟪cVec k, v⟫_ℝ ≤ dVal k}) x₀ := by
    refine eventually_nhdsWithin_of_forall fun v hv ↦ ?_
    have hv_feas := (hc_inner v).1 hv.2
    rw [hF_eq x₀ hopt.feasible.2.2.2.1 hopt.feasible.2.2.2.2,
      hF_eq v hv_feas.2.2.2.1 hv_feas.2.2.2.2]
    simpa [hx₀_w, hx₀_y] using neg_le_neg (hopt.le hv_feas)
  let dC : (Σ i, Gen i) → ℝ := fun q ↦
    if yStar q.1 q.2 = yLo q.1 q.2 then 0 else deriv (c q.1 q.2) (yStar q.1 q.2)
  let dU : (Σ i, Pros i) → ℝ := fun p ↦
    if wStar p.1 p.2 = C p.1 p.2 - Z then 0 else deriv (u p.1 p.2) (C p.1 p.2 - wStar p.1 p.2)
  let g : DirectSpace Node Pros Gen :=
    (∑ q : Σ i, Gen i, dC q • EuclideanSpace.single (Sum.inr (Sum.inr q)) 1) +
    (∑ p : Σ i, Pros i, dU p • EuclideanSpace.single (Sum.inr (Sum.inl p)) 1)
  have hgrad : HasGradientAt F g x₀ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hcoord : ∀ k : DirectIdx Node Pros Gen,
        HasFDerivAt (fun v : DirectSpace Node Pros Gen ↦ v k)
          (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))) x₀ := fun k ↦ by
      have heq : (fun v : DirectSpace Node Pros Gen ↦ v k) =
          innerSL ℝ (EuclideanSpace.single k (1 : ℝ)) := by
        ext v; simp [EuclideanSpace.inner_single_left]
      rw [heq]; exact (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).hasFDerivAt
    have hF₁ : HasFDerivAt
        (fun v : DirectSpace Node Pros Gen ↦ ∑ q : Σ i, Gen i,
          extendLeft (yLo q.1 q.2) (c q.1 q.2) (v (Sum.inr (Sum.inr q))))
        (∑ q : Σ i, Gen i,
          dC q • innerSL ℝ (EuclideanSpace.single (Sum.inr (Sum.inr q)) (1 : ℝ))) x₀ := by
      refine HasFDerivAt.fun_sum fun q _ ↦ ?_
      exact (hasDerivAt_extendLeft_of_mem (hc q.1 q.2)
        ⟨(hopt.feasible.2.2.2.2 q.1 q.2).1, hy_lt q.1 q.2⟩).comp_hasFDerivAt x₀
        (hcoord (Sum.inr (Sum.inr q)))
    have hF₂ : HasFDerivAt
        (fun v : DirectSpace Node Pros Gen ↦ ∑ p : Σ i, Pros i,
          extendRight Z (u p.1 p.2) (C p.1 p.2 - v (Sum.inr (Sum.inl p))))
        (∑ p : Σ i, Pros i,
          dU p • (-innerSL ℝ (EuclideanSpace.single (Sum.inr (Sum.inl p)) (1 : ℝ)))) x₀ := by
      refine HasFDerivAt.fun_sum fun p _ ↦ ?_
      have hd0 := hasDerivAt_extendRight_of_mem (hu p.1 p.2)
        ⟨sub_pos.2 (hw_lt p.1 p.2), by linarith [(hopt.feasible.2.2.2.1 p.1 p.2).1]⟩
      have hd : HasDerivAt (extendRight Z (u p.1 p.2)) (dU p) (C p.1 p.2 - wStar p.1 p.2) := by
        have hif : (C p.1 p.2 - wStar p.1 p.2 = Z) ↔ (wStar p.1 p.2 = C p.1 p.2 - Z) := by
          constructor <;> intro h <;> linarith
        simpa [dU, hif] using hd0
      exact hd.comp_hasFDerivAt x₀ ((hcoord (Sum.inr (Sum.inl p))).const_sub (C p.1 p.2))
    refine (hF₁.sub hF₂).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [g, EuclideanSpace.inner_single_left]
  obtain ⟨μ, hμ_nonneg, hμ_comp, hvi, _⟩ :=
    VariationalAnalysis.exists_kkt_multipliers_of_isLocalMinOn_polyhedron
      TauCeti.isConvexPolyhedron_univ cVec dVal hx₀_mem hmin hgrad
  have hstat : g + ∑ k : DirectKKTIdx Node Line Pros Gen, μ k • cVec k = 0 := by
    have hv1 := hvi (x₀ - (g + ∑ k, μ k • cVec k)) (Set.mem_univ _)
    rw [sub_sub_cancel_left, inner_neg_right, neg_nonneg, real_inner_self_nonpos] at hv1
    exact hv1
  let lamFree : Node → ℝ := fun i ↦ μ (Sum.inl i) - μ (Sum.inr (Sum.inl i))
  let lam : Node → ℝ := fun i ↦ -lamFree i
  let γ : ℝ := μ (Sum.inr (Sum.inr (Sum.inl ()))) - μ (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))
  let ν : Line → ℝ := fun l ↦ μ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))))
  let μHi : ∀ i, Pros i → ℝ := fun i j ↦
    μ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, j⟩))))))
  let μLo : ∀ i, Pros i → ℝ := fun i j ↦
    μ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, j⟩)))))))
  let κHi : ∀ i, Gen i → ℝ := fun i j ↦
    μ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, j⟩))))))))
  let κLo : ∀ i, Gen i → ℝ := fun i j ↦
    μ (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, j⟩))))))))
  have hμHi0 : ∀ i j, μHi i j = 0 := fun i j ↦ by
    have hcomp := hμ_comp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, j⟩))))))
    have hne : ⟪ePros ⟨i, j⟩, x₀⟫_ℝ - C i j ≠ 0 := by
      rw [show ⟪ePros ⟨i, j⟩, x₀⟫_ℝ = wStar i j by
        simp [ePros, EuclideanSpace.inner_single_left, hx₀_w]]
      exact sub_ne_zero.2 (hw_lt i j).ne
    exact (mul_eq_zero.1 hcomp).resolve_right hne
  have hκHi0 : ∀ i j, κHi i j = 0 := fun i j ↦ by
    have hcomp := hμ_comp
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, j⟩))))))))
    have hne : ⟪eGen ⟨i, j⟩, x₀⟫_ℝ - yHi i j ≠ 0 := by
      rw [show ⟪eGen ⟨i, j⟩, x₀⟫_ℝ = yStar i j by
        simp [eGen, EuclideanSpace.inner_single_left, hx₀_y]]
      exact sub_ne_zero.2 (hy_lt i j).ne
    exact (mul_eq_zero.1 hcomp).resolve_right hne
  have hstat_coord : ∀ idx : DirectIdx Node Pros Gen,
      g idx + ∑ k : DirectKKTIdx Node Line Pros Gen, μ k * cVec k idx = 0 := fun idx ↦ by
    have hval := congrArg (fun z : DirectSpace Node Pros Gen ↦ z idx) hstat
    simpa [Finset.sum_apply, smul_eq_mul] using hval
  have hsumK_eval : ∀ idx : DirectIdx Node Pros Gen,
      ∑ k : DirectKKTIdx Node Line Pros Gen, μ k * cVec k idx =
        (∑ i, lamFree i * eBal i idx) + γ * eSum idx + (∑ l, ν l * eLine l idx) +
          (∑ p : Σ i, Pros i, (μHi p.1 p.2 - μLo p.1 p.2) * ePros p idx) +
          (∑ q : Σ i, Gen i, (κHi q.1 q.2 - κLo q.1 q.2) * eGen q idx) := fun idx ↦ by
    have hunit : (default : Unit) = () := rfl
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, PiLp.neg_apply,
      mul_neg, Finset.sum_neg_distrib, cVec, lamFree, γ, ν, μHi, μLo, κHi, κLo,
      Fintype.sum_unique, Finset.sum_sub_distrib, sub_mul, hunit]
    ring
  refine ⟨lam, γ, ν, μLo, κLo, hopt.feasible, hw_lt, hy_lt, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    refine ⟨hμ_nonneg _, ?_⟩
    have hcomp := hμ_comp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl l)))))
    have heq : ⟪eLine l, x₀⟫_ℝ = (B *ᵥ hStar) l := by
      simp [eLine, sum_inner, real_inner_smul_left, EuclideanSpace.inner_single_left,
        Matrix.mulVec, dotProduct, hx₀_h]
    simpa [ν, cVec, dVal, heq] using hcomp
  · intro i
    have hc0 := hstat_coord (Sum.inl i)
    rw [hsumK_eval] at hc0
    have hg0 : g (Sum.inl i) = 0 := by simp [g, Finset.sum_apply]
    have heBal_eq : ∀ i', eBal i' (Sum.inl i) = if i' = i then 1 else 0 := fun i' ↦ by
      simp [eBal, Finset.sum_apply, eq_comm]
    have heSum_eq : eSum (Sum.inl i) = 1 := by simp [eSum, Finset.sum_apply, Pi.single_apply]
    have heLine_eq : ∀ l, eLine l (Sum.inl i) = B l i := fun l ↦ by
      simp [eLine, Finset.sum_apply, Pi.single_apply]
    have hePros0 : ∀ p, ePros p (Sum.inl i) = 0 := fun p ↦ by simp [ePros]
    have heGen0 : ∀ q, eGen q (Sum.inl i) = 0 := fun q ↦ by simp [eGen]
    simp only [hg0, zero_add, heBal_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, heSum_eq, heLine_eq, hePros0, heGen0,
      Finset.sum_const_zero] at hc0
    simp only [lam]; linarith
  · intro i j
    refine ⟨hμ_nonneg _, ?_⟩
    have hcomp := hμ_comp
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨i, j⟩)))))))
    have heq : ⟪-ePros ⟨i, j⟩, x₀⟫_ℝ = -wStar i j := by
      simp [ePros, inner_neg_left, EuclideanSpace.inner_single_left, hx₀_w]
    dsimp only [cVec, dVal] at hcomp
    simp only [Sum.elim_inr, Sum.elim_inl, Pi.neg_apply] at hcomp
    rw [heq] at hcomp; convert hcomp using 2; ring
  · intro i j
    refine ⟨hμ_nonneg _, ?_⟩
    have hcomp := hμ_comp
      (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨i, j⟩))))))))
    have heq : ⟪-eGen ⟨i, j⟩, x₀⟫_ℝ = -yStar i j := by
      simp [eGen, inner_neg_left, EuclideanSpace.inner_single_left, hx₀_y]
    dsimp only [cVec, dVal] at hcomp
    simp only [Sum.elim_inr, Pi.neg_apply] at hcomp
    rw [heq] at hcomp; convert hcomp using 2; ring
  · intro i j
    let idx : DirectIdx Node Pros Gen := Sum.inr (Sum.inl ⟨i, j⟩)
    have hc0 := hstat_coord idx
    rw [hsumK_eval] at hc0
    have hg_eq : g idx = dU ⟨i, j⟩ := by simp [idx, g, Finset.sum_apply, Pi.single_apply]
    have heBal_eq : ∀ i', eBal i' idx = if i' = i then 1 else 0 := fun i' ↦ by
      by_cases hi : i' = i
      · subst hi; simp [idx, eBal, Finset.sum_apply, Pi.single_apply]
      · simp [idx, eBal, Finset.sum_apply, hi]
    have heSum0 : eSum idx = 0 := by simp [idx, eSum, Finset.sum_apply]
    have heLine0 : ∀ l, eLine l idx = 0 := fun l ↦ by simp [idx, eLine, Finset.sum_apply]
    have hePros_eq : ∀ p, ePros p idx = if p = ⟨i, j⟩ then 1 else 0 := fun p ↦ by
      simp [idx, ePros, eq_comm]
    have heGen0 : ∀ q, eGen q idx = 0 := fun q ↦ by simp [idx, eGen]
    simp only [hg_eq, heBal_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, heSum0, heLine0, hePros_eq, heGen0, hμHi0 i j, zero_sub,
      Finset.sum_const_zero] at hc0
    simp only [dU, lam] at hc0 ⊢; linarith
  · intro i j
    let idx : DirectIdx Node Pros Gen := Sum.inr (Sum.inr ⟨i, j⟩)
    have hc0 := hstat_coord idx
    rw [hsumK_eval] at hc0
    have hg_eq : g idx = dC ⟨i, j⟩ := by simp [idx, g, Finset.sum_apply, Pi.single_apply]
    have heBal_eq : ∀ i', eBal i' idx = if i' = i then 1 else 0 := fun i' ↦ by
      by_cases hi : i' = i
      · subst hi; simp [idx, eBal, Finset.sum_apply, Pi.single_apply]
      · simp [idx, eBal, Finset.sum_apply, hi]
    have heSum0 : eSum idx = 0 := by simp [idx, eSum, Finset.sum_apply]
    have heLine0 : ∀ l, eLine l idx = 0 := fun l ↦ by simp [idx, eLine, Finset.sum_apply]
    have hePros0 : ∀ p, ePros p idx = 0 := fun p ↦ by simp [idx, ePros]
    have heGen_eq : ∀ q, eGen q idx = if q = ⟨i, j⟩ then 1 else 0 := fun q ↦ by
      simp [idx, eGen, eq_comm]
    simp only [hg_eq, heBal_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, heSum0, heLine0, hePros0, heGen_eq, hκHi0 i j, zero_sub,
      Finset.sum_const_zero] at hc0
    simp only [dC, lam] at hc0 ⊢; linarith

/-- Given KKT multipliers with strictly positive nodal prices `0 < lam i`, the ISO dispatch
`(w*, y*)` lies strictly inside all box bounds and every prosumer and generator optimizes its
individual payoff at wholesale price `lam i`. -/
theorem competitiveEquilibrium_of_lam_pos
    {Node Line : Type*} [Fintype Node] [Fintype Line]
    {Pros Gen : Node → Type*} [∀ i, Fintype (Pros i)] [∀ i, Fintype (Gen i)]
    {Z : ℝ} {C : ∀ i, Pros i → ℝ} {u : ∀ i, Pros i → ℝ → ℝ}
    {yLo yHi : ∀ i, Gen i → ℝ} {c : ∀ i, Gen i → ℝ → ℝ}
    {B : Matrix Line Node ℝ} {f : Line → ℝ}
    {hStar : Node → ℝ} {wStar : ∀ i, Pros i → ℝ} {yStar : ∀ i, Gen i → ℝ}
    {lam : Node → ℝ} {γ : ℝ} {ν : Line → ℝ}
    {μLo : ∀ i, Pros i → ℝ} {κLo : ∀ i, Gen i → ℝ}
    (hu : ∀ i j, IsProsumerUtility Z (u i j))
    (hc : ∀ i j, IsGeneratorCost (yLo i j) (yHi i j) (c i j))
    (hkkt : IsDirectDispatchKKT Z C u yLo yHi c B f hStar wStar yStar lam γ ν μLo κLo)
    (hlam_pos : ∀ i, 0 < lam i) :
    (∀ i j, wStar i j ∈ Ioo (C i j - Z) (C i j) ∧ deriv (u i j) (C i j - wStar i j) = lam i ∧
      IsMaxOn (directProsumerNetPayoff (C i j) (lam i) (u i j))
        (Icc (C i j - Z) (C i j)) (wStar i j) ∧ μLo i j = 0) ∧
    (∀ i j, yStar i j ∈ Ioo (yLo i j) (yHi i j) ∧ deriv (c i j) (yStar i j) = lam i ∧
      IsMaxOn (directGeneratorPayoff (lam i) (c i j))
        (Icc (yLo i j) (yHi i j)) (yStar i j) ∧ κLo i j = 0) := by
  obtain ⟨hfeas, hw_lt, hy_lt, _, _, hμ_nonneg, hκ_nonneg, hstat_u, hstat_c⟩ := hkkt
  constructor
  · intro i j
    have hw_ne : wStar i j ≠ C i j - Z := by
      intro heq; have hst := hstat_u i j; rw [ite_eq_left heq] at hst
      linarith [(hμ_nonneg i j).1, hlam_pos i]
    have hw_ioo : wStar i j ∈ Ioo (C i j - Z) (C i j) :=
      ⟨lt_of_le_of_ne (hfeas.2.2.2.1 i j).1 (Ne.symm hw_ne), hw_lt i j⟩
    have hμ0 : μLo i j = 0 :=
      (mul_eq_zero.1 (hμ_nonneg i j).2).resolve_right (sub_ne_zero.2 (Ne.symm hw_ne))
    have hdu : deriv (u i j) (C i j - wStar i j) = lam i := by
      have hst := hstat_u i j; rwa [ite_eq_right hw_ne, hμ0, sub_zero] at hst
    have hz : C i j - wStar i j ∈ Ioo 0 Z := ⟨sub_pos.2 (hw_lt i j), by linarith [hw_ioo.1]⟩
    have hinv : wStar i j = C i j - utilityInv (u i j) Z (lam i) := by
      have h := utilityInv_eq_of_deriv_eq (hu i j) (hlam_pos i) hz hdu; linarith
    exact ⟨hw_ioo, hdu,
      (isMaxOn_directProsumerNetPayoff_iff (hu i j) (hlam_pos i) (hfeas.2.2.2.1 i j)).2 hinv,
      hμ0⟩
  · intro i j
    have hy_ne : yStar i j ≠ yLo i j := by
      intro heq; have hst := hstat_c i j; rw [ite_eq_left heq] at hst
      linarith [(hκ_nonneg i j).1, hlam_pos i]
    have hy_ioo : yStar i j ∈ Ioo (yLo i j) (yHi i j) :=
      ⟨lt_of_le_of_ne (hfeas.2.2.2.2 i j).1 (Ne.symm hy_ne), hy_lt i j⟩
    have hκ0 : κLo i j = 0 :=
      (mul_eq_zero.1 (hκ_nonneg i j).2).resolve_right (sub_ne_zero.2 (Ne.symm hy_ne))
    have hdc : deriv (c i j) (yStar i j) = lam i := by
      have hst := hstat_c i j; rwa [ite_eq_right hy_ne, hκ0, sub_zero] at hst
    have hinv : yStar i j = costInv (c i j) (yLo i j) (yHi i j) (lam i) :=
      (costInv_eq_of_deriv_eq (hc i j) (hlam_pos i) hy_ioo hdc).symm
    exact ⟨hy_ioo, hdc,
      (isMaxOn_directGeneratorPayoff_iff (hc i j) (hlam_pos i) (hfeas.2.2.2.2 i j)).2 hinv,
      hκ0⟩

/-- In an uncongested network (`(B *ᵥ h*) l < f l` for all lines `l`) with at least one agent,
the KKT multipliers from `exists_kkt_of_isDirectDispatchOpt_of_strictFeasible` satisfy `ν = 0`,
uniform nodal prices `lam i = γ` with `0 < γ`, and the full competitive equilibrium conditions. -/
theorem competitiveEquilibrium_of_uncongested
    {Node Line : Type*} [Fintype Node] [Fintype Line]
    {Pros Gen : Node → Type*} [∀ i, Fintype (Pros i)] [∀ i, Fintype (Gen i)]
    {Z : ℝ} {C : ∀ i, Pros i → ℝ} {u : ∀ i, Pros i → ℝ → ℝ}
    {yLo yHi : ∀ i, Gen i → ℝ} {c : ∀ i, Gen i → ℝ → ℝ}
    {B : Matrix Line Node ℝ} {f : Line → ℝ}
    {hStar : Node → ℝ} {wStar : ∀ i, Pros i → ℝ} {yStar : ∀ i, Gen i → ℝ}
    (hu : ∀ i j, IsProsumerUtility Z (u i j))
    (hc : ∀ i j, IsGeneratorCost (yLo i j) (yHi i j) (c i j))
    (hstrict : IsDirectDispatchStrictBoxFeasible Z C yLo yHi B f)
    (hopt : IsDirectDispatchOpt Z C u yLo yHi c B f hStar wStar yStar)
    (hagent : (∃ i, Nonempty (Pros i)) ∨ (∃ i, Nonempty (Gen i)))
    (huncong : ∀ l, (B *ᵥ hStar) l < f l) :
    ∃ lam γ ν μLo κLo,
      IsDirectDispatchKKT Z C u yLo yHi c B f hStar wStar yStar lam γ ν μLo κLo ∧
      ν = 0 ∧ (∀ i, lam i = γ) ∧ 0 < γ ∧
      (∀ i j, wStar i j ∈ Ioo (C i j - Z) (C i j) ∧ deriv (u i j) (C i j - wStar i j) = lam i ∧
        IsMaxOn (directProsumerNetPayoff (C i j) (lam i) (u i j))
          (Icc (C i j - Z) (C i j)) (wStar i j) ∧ μLo i j = 0) ∧
      (∀ i j, yStar i j ∈ Ioo (yLo i j) (yHi i j) ∧ deriv (c i j) (yStar i j) = lam i ∧
        IsMaxOn (directGeneratorPayoff (lam i) (c i j))
          (Icc (yLo i j) (yHi i j)) (yStar i j) ∧ κLo i j = 0) := by
  obtain ⟨lam, γ, ν, μLo, κLo, hkkt⟩ :=
    exists_kkt_of_isDirectDispatchOpt_of_strictFeasible hu hc hstrict hopt
  have ⟨hfeas, hw_lt, hy_lt, hν, hlam_eq, hμ, hκ, hstat_u, hstat_c⟩ := hkkt
  have hν0 : ∀ l, ν l = 0 := fun l ↦
    (mul_eq_zero.1 (hν l).2).resolve_right (sub_ne_zero.2 (huncong l).ne)
  have hν_eq : ν = 0 := funext hν0
  have hlam_const : ∀ i, lam i = γ := fun i ↦ by rw [hlam_eq i]; simp [hν0]
  have hγ_pos : 0 < γ := by
    by_contra hγ_not
    push Not at hγ_not
    have hw_bot : ∀ i j, wStar i j = C i j - Z := fun i j ↦ by
      by_contra hne
      have hμ0 : μLo i j = 0 :=
        (mul_eq_zero.1 (hμ i j).2).resolve_right (sub_ne_zero.2 (Ne.symm hne))
      have hz : C i j - wStar i j ∈ Ioo 0 Z :=
        ⟨sub_pos.2 (hw_lt i j), by linarith [lt_of_le_of_ne (hfeas.2.2.2.1 i j).1 (Ne.symm hne)]⟩
      have hpos : 0 < deriv (u i j) (C i j - wStar i j) := (hu i j).deriv_pos hz
      have hst := hstat_u i j
      rw [ite_eq_right hne, hμ0, sub_zero, hlam_const i] at hst
      linarith
    have hy_bot : ∀ i j, yStar i j = yLo i j := fun i j ↦ by
      by_contra hne
      have hκ0 : κLo i j = 0 :=
        (mul_eq_zero.1 (hκ i j).2).resolve_right (sub_ne_zero.2 (Ne.symm hne))
      have hy_ioo : yStar i j ∈ Ioo (yLo i j) (yHi i j) :=
        ⟨lt_of_le_of_ne (hfeas.2.2.2.2 i j).1 (Ne.symm hne), hy_lt i j⟩
      have hpos : 0 < deriv (c i j) (yStar i j) := (hc i j).deriv_pos hy_ioo
      have hst := hstat_c i j
      rw [ite_eq_right hne, hκ0, sub_zero, hlam_const i] at hst
      linarith
    obtain ⟨h₀, w₀, y₀, hf₀, hw₀, hy₀⟩ := hstrict
    have hw_lt₀ : ∀ i j, wStar i j < w₀ i j := fun i j ↦ by rw [hw_bot i j]; exact (hw₀ i j).1
    have hy_lt₀ : ∀ i j, yStar i j < y₀ i j := fun i j ↦ by rw [hy_bot i j]; exact (hy₀ i j).1
    have hsum_w : ∑ i, ∑ j, wStar i j ≤ ∑ i, ∑ j, w₀ i j :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hw_lt₀ i j).le
    have hsum_y : ∑ i, ∑ j, yStar i j ≤ ∑ i, ∑ j, y₀ i j :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hy_lt₀ i j).le
    have hsum_hStar : ∑ i, hStar i = -(∑ i, ∑ j, yStar i j) - ∑ i, ∑ j, wStar i j := by
      simp only [hfeas.1, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have hsum_h₀ : ∑ i, h₀ i = -(∑ i, ∑ j, y₀ i j) - ∑ i, ∑ j, w₀ i j := by
      simp only [hf₀.1, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have hlt_total : (∑ i, ∑ j, yStar i j) + ∑ i, ∑ j, wStar i j <
        (∑ i, ∑ j, y₀ i j) + ∑ i, ∑ j, w₀ i j := by
      rcases hagent with ⟨i₀, ⟨j₀⟩⟩ | ⟨i₀, ⟨j₀⟩⟩
      · have hlt_w : ∑ i, ∑ j, wStar i j < ∑ i, ∑ j, w₀ i j :=
          Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hw_lt₀ i j).le)
            ⟨i₀, Finset.mem_univ i₀, Finset.sum_lt_sum (fun j _ ↦ (hw_lt₀ i₀ j).le)
              ⟨j₀, Finset.mem_univ j₀, hw_lt₀ i₀ j₀⟩⟩
        linarith
      · have hlt_y : ∑ i, ∑ j, yStar i j < ∑ i, ∑ j, y₀ i j :=
          Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hy_lt₀ i j).le)
            ⟨i₀, Finset.mem_univ i₀, Finset.sum_lt_sum (fun j _ ↦ (hy_lt₀ i₀ j).le)
              ⟨j₀, Finset.mem_univ j₀, hy_lt₀ i₀ j₀⟩⟩
        linarith
    linarith [hfeas.2.1, hf₀.2.1]
  have hlam_pos : ∀ i, 0 < lam i := fun i ↦ by rw [hlam_const i]; exact hγ_pos
  obtain ⟨hCE_u, hCE_c⟩ := competitiveEquilibrium_of_lam_pos hu hc hkkt hlam_pos
  exact ⟨lam, γ, ν, μLo, κLo, hkkt, hν_eq, hlam_const, hγ_pos, hCE_u, hCE_c⟩

end DispatchKKT

end DirectDispatch

end Papers.arxiv_2103_14254
