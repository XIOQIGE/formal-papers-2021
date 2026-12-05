module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Iyer, Avishay Tal, Michael
   Whitmeyer, "Junta Distance Approximation with Sub-Exponential Queries", arXiv:2106.00287,
   https://arxiv.org/abs/2106.00287. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegreePart
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import PaperLib.Combinatorics.BooleanFunction.NormalizedInfluence

import CslibFrontier.Foundations.BooleanAnalysis.HammingFourier
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Tolerant Junta Testing and Distance Approximation

Formalizes the foundational definitions of Vishnu Iyer, Avishay Tal, and Michael Whitmeyer,
*Junta Distance Approximation with Sub-Exponential Queries* (`arXiv:2106.00287`,
`main-no-comments.tex` §§1–4.1), on canonical `CslibFrontier` and `PaperLib` hypercube and
adaptive oracle-query carriers under standard Lean axioms:

* Relative Hamming distance `relDist`, closeness `IsClose` / `IsCloseToClass`, class distance
  `distToClass`, correlation `corr` / `boolCorr`, and class correlation `corrWithClass`
  (`main-no-comments.tex:88,110,259-268`).
* Fourier level weights `fourierWeightLe`, `fourierWeightGe`, `fourierWeightGt`,
  `fourierWeightEq`, subset projection `projAvg`, coordinate restrictions `restrictCompl`
  ($f_{\overline{J} \to z}$) and `restrictOn` ($f_{B \to z}$), and normalized influences
  (`main-no-comments.tex:255,276-280,390-405,431-498`).
* Junta classes `IsJuntaOn`, `juntas` ($\mathcal{J}_{n,k}$), `juntasOn` ($\mathcal{J}_{U,k}$),
  `juntasSub` ($\mathcal{J}_U$), dictators `dictator`, and anti-dictators `antiDictator`
  (`main-no-comments.tex:281-295`).
* Adaptive black-box query algorithms `ProbOracleComp (fnQuerySpec ι) α`, standard property
  testers `IsPropertyTester`, `(k, k', c_l, c_u)` tolerant junta testers `IsTolerantJuntaTester`
  (`definition:tolerant-junta-testing`, `main-no-comments.tex:111-119`), randomized algorithms
  for bounded functions `IsRandomizedBoundedAlg` (`def:randomized algorithm for bounded function`,
  `main-no-comments.tex:367-370`), exact and $\nu$-approximate coordinate oracle families
  `IsCoordOracle` and `IsApproxCoordOracle` (`main-no-comments.tex:529-548`), and local
  correction `localCorrectStep` (`main-no-comments.tex:564-566`).
-/

public section

namespace Papers.arxiv_2106_00287

open Cslib Cslib.BitString PaperLib PaperLib.BooleanFunction Finset
open scoped BigOperators

section BooleanDistanceAndJuntas

/-- Views a Boolean function `f : (ι → Bool) → Bool` as a `{±1}`-valued real function via
`Cslib.BitString.signVal` (`false ↦ 1`, `true ↦ -1`). -/
@[expose] def toRealSign {ι : Type*} (f : (ι → Bool) → Bool) (x : ι → Bool) : ℝ :=
  signVal (f x)

/-- Every value of `toRealSign f` has absolute value `1`. -/
@[simp]
theorem abs_toRealSign {ι : Type*} (f : (ι → Bool) → Bool) (x : ι → Bool) :
    |toRealSign f x| = 1 :=
  abs_signVal (f x)

/-- Every value of `toRealSign f` squares to `1`. -/
@[simp]
theorem sq_toRealSign {ι : Type*} (f : (ι → Bool) → Bool) (x : ι → Bool) :
    toRealSign f x ^ 2 = 1 := by
  rw [sq, toRealSign, signVal_mul_self]

/-- On `Bool.xor`, `toRealSign` multiplies the `{±1}` signs. -/
theorem toRealSign_xor {ι : Type*} (f g : (ι → Bool) → Bool) (x : ι → Bool) :
    toRealSign (fun y ↦ xor (f y) (g y)) x = toRealSign f x * toRealSign g x :=
  signVal_xor (f x) (g x)

/-- Pointwise distance in `{±1}` equals twice the disagreement indicator. -/
theorem abs_toRealSign_sub_toRealSign {ι : Type*} (f g : (ι → Bool) → Bool) (x : ι → Bool) :
    |toRealSign f x - toRealSign g x| = 2 * (if f x ≠ g x then (1 : ℝ) else 0) := by
  cases hf : f x <;> cases hg : g x <;> simp [toRealSign, signVal, hf, hg] <;> norm_num

/-- If `|F x| = 1`, rounding `F` to its sign and mapping back via `toRealSign` recovers `F x`. -/
theorem toRealSign_signRound_of_abs_eq_one {ι : Type*} {F : (ι → Bool) → ℝ} {x : ι → Bool}
    (h : |F x| = 1) : toRealSign (signRound F) x = F x := by
  rcases eq_or_eq_neg_of_abs_eq h with h1 | hm1
  · simp [toRealSign, signRound_apply, h1, signVal]
  · simp [toRealSign, signRound_apply, hm1, signVal]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Relative Hamming distance $\mathrm{dist}(f, g) = \Pr_{x \sim \{\pm 1\}^\iota}[f(x) \neq g(x)]$
between two Boolean functions (`main-no-comments.tex:88,215`). -/
@[expose] noncomputable def relDist (f g : (ι → Bool) → Bool) : ℝ :=
  (hammingDist f g : ℝ) / 2 ^ Fintype.card ι

/-- Relative Hamming distance equals the fraction of hypercube inputs where `f` and `g` differ. -/
theorem relDist_eq_card_filter_ne_div (f g : (ι → Bool) → Bool) :
    relDist f g = ((univ.filter fun x ↦ f x ≠ g x).card : ℝ) / 2 ^ Fintype.card ι := by
  simp [relDist, hammingDist]

/-- Relative Hamming distance is nonnegative. -/
theorem relDist_nonneg (f g : (ι → Bool) → Bool) : 0 ≤ relDist f g := by
  rw [relDist]
  positivity

/-- Relative Hamming distance is at most `1`. -/
theorem relDist_le_one (f g : (ι → Bool) → Bool) : relDist f g ≤ 1 := by
  rw [relDist, div_le_one (by positivity)]
  have hle : hammingDist f g ≤ Fintype.card (ι → Bool) := by
    simpa [hammingDist] using card_filter_le (univ : Finset (ι → Bool)) (fun x ↦ f x ≠ g x)
  simpa [Fintype.card_fun, Fintype.card_bool] using (Nat.cast_le (α := ℝ)).mpr hle

/-- Relative Hamming distance is symmetric. -/
theorem relDist_comm (f g : (ι → Bool) → Bool) : relDist f g = relDist g f := by
  rw [relDist, relDist, hammingDist_comm]

/-- Relative Hamming distance from `f` to itself is `0`. -/
@[simp]
theorem relDist_self (f : (ι → Bool) → Bool) : relDist f f = 0 := by
  simp [relDist]

/-- Relative Hamming distance satisfies the triangle inequality. -/
theorem relDist_triangle (f g h : (ι → Bool) → Bool) :
    relDist f h ≤ relDist f g + relDist g h := by
  rw [relDist, relDist, relDist, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast hammingDist_triangle f g h

/-- `f` is $\nu$-close to `g` if $\mathrm{dist}(f, g) \le \nu$ (`main-no-comments.tex:262`). -/
@[expose] def IsClose (ν : ℝ) (f g : (ι → Bool) → Bool) : Prop :=
  relDist f g ≤ ν

/-- Monotonicity of `IsClose` in the proximity threshold. -/
theorem IsClose.mono {ν₁ ν₂ : ℝ} {f g : (ι → Bool) → Bool}
    (h : IsClose ν₁ f g) (hν : ν₁ ≤ ν₂) : IsClose ν₂ f g :=
  le_trans h hν

/-- `f` is $\nu$-close to a class `G` of Boolean functions if some `g ∈ G` satisfies
$\mathrm{dist}(f, g) \le \nu$ (`main-no-comments.tex:263`). -/
@[expose] def IsCloseToClass (ν : ℝ) (f : (ι → Bool) → Bool) (G : Set ((ι → Bool) → Bool)) : Prop :=
  ∃ g ∈ G, relDist f g ≤ ν

/-- Distance $\mathrm{dist}(f, G) = \min_{g \in G} \mathrm{dist}(f, g)$ from `f` to a finite-domain
class `G` of Boolean functions (`main-no-comments.tex:110`). -/
@[expose] noncomputable def distToClass (f : (ι → Bool) → Bool)
    (G : Set ((ι → Bool) → Bool)) : ℝ :=
  sInf (relDist f '' G)

/-- Correlation $\mathbb{E}_{x}[f(x)g(x)]$ between real-valued functions on the hypercube
(`main-no-comments.tex:264,268`). -/
@[expose] noncomputable def corr (f g : (ι → Bool) → ℝ) : ℝ :=
  𝔼 x, f x * g x

/-- Correlation between two Boolean functions read as `{±1}` signs (`main-no-comments.tex:264`). -/
@[expose] noncomputable def boolCorr (f g : (ι → Bool) → Bool) : ℝ :=
  corr (toRealSign f) (toRealSign g)

/-- For Boolean functions, $\mathbb{E}[f g] = 1 - 2\,\mathrm{dist}(f, g)$
(`main-no-comments.tex:268`). -/
theorem boolCorr_eq_one_sub_two_mul_relDist (f g : (ι → Bool) → Bool) :
    boolCorr f g = 1 - 2 * relDist f g := by
  have hsq := expect_sq_signVal_sub_signVal f g
  have hexp (x : ι → Bool) :
      (signVal (f x) - signVal (g x)) ^ 2 = 2 - 2 * (signVal (f x) * signVal (g x)) :=
    sq_signVal_sub_signVal (f x) (g x)
  simp only [hexp, expect_sub_distrib, expect_const univ_nonempty, ← mul_expect] at hsq
  simp only [boolCorr, corr, toRealSign, relDist]
  linarith

/-- Expressing `relDist` in terms of `boolCorr`:
$\mathrm{dist}(f, g) = (1 - \mathbb{E}[fg]) / 2$. -/
theorem relDist_eq_one_sub_boolCorr_div_two (f g : (ι → Bool) → Bool) :
    relDist f g = (1 - boolCorr f g) / 2 := by
  linarith [boolCorr_eq_one_sub_two_mul_relDist f g]

/-- Correlation characterization of `IsClose`: `IsClose ν f g ↔ 1 - 2 * ν ≤ boolCorr f g`. -/
theorem isClose_iff_boolCorr {ν : ℝ} {f g : (ι → Bool) → Bool} :
    IsClose ν f g ↔ 1 - 2 * ν ≤ boolCorr f g := by
  rw [IsClose, relDist_eq_one_sub_boolCorr_div_two]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Correlation between `{±1}` encodings of two Boolean functions is at most `1`. -/
theorem corr_toRealSign_le_one (f g : (ι → Bool) → Bool) :
    corr (toRealSign f) (toRealSign g) ≤ 1 := by
  have hc := boolCorr_eq_one_sub_two_mul_relDist f g
  have hd := relDist_nonneg f g
  simp only [boolCorr] at hc
  linarith

/-- Negating the right Boolean function negates `boolCorr`. -/
theorem boolCorr_not_right (f g : (ι → Bool) → Bool) :
    boolCorr f (fun x ↦ !g x) = -boolCorr f g := by
  simp only [boolCorr, corr, toRealSign]
  have hpt (x : ι → Bool) : signVal (f x) * signVal (!g x) =
      -(signVal (f x) * signVal (g x)) := by cases g x <;> simp [signVal]
  simp_rw [hpt, expect_neg_distrib]

/-- Correlation of `toRealSign f` with constant `false` (`+1`) is
`fourierCoeff (toRealSign f) ∅`. -/
theorem corr_toRealSign_const_false (f : (ι → Bool) → Bool) :
    corr (toRealSign f) (toRealSign fun _ ↦ false) = fourierCoeff (toRealSign f) ∅ := by
  simp [corr, toRealSign, signVal, fourierCoeff_empty]

/-- Correlation of `toRealSign f` with constant `true` (`-1`) is
`-fourierCoeff (toRealSign f) ∅`. -/
theorem corr_toRealSign_const_true (f : (ι → Bool) → Bool) :
    corr (toRealSign f) (toRealSign fun _ ↦ true) = -fourierCoeff (toRealSign f) ∅ := by
  simp [corr, toRealSign, signVal, fourierCoeff_empty, expect_neg_distrib]

/-- Maximum correlation $\mathrm{corr}(f, G) = \max_{g \in G} \mathbb{E}_x[f(x) g(x)]$ of a
real-valued function `f` with a class `G` of Boolean functions (`main-no-comments.tex:265`). -/
@[expose] noncomputable def corrWithClass (f : (ι → Bool) → ℝ)
    (G : Set ((ι → Bool) → Bool)) : ℝ :=
  sSup ((fun g ↦ corr f (toRealSign g)) '' G)

/-- Fourier weight up to level `k`, $\mathbf{W}^{\le k}[f] = \sum_{|S| \le k} \hat{f}(S)^2$
(`main-no-comments.tex:278`). -/
@[expose] noncomputable def fourierWeightLe (k : ℕ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ S with #S ≤ k, fourierCoeff f S ^ 2

/-- Fourier weight at and above level `k`, $\mathbf{W}^{\ge k}[f] = \sum_{|S| \ge k} \hat{f}(S)^2$
(`main-no-comments.tex:280`). -/
@[expose] noncomputable def fourierWeightGe (k : ℕ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ S with k ≤ #S, fourierCoeff f S ^ 2

/-- Fourier weight strictly above level `k`,
$\mathbf{W}^{> k}[f] = \sum_{|S| > k} \hat{f}(S)^2$. -/
@[expose] noncomputable def fourierWeightGt (k : ℕ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ S with k < #S, fourierCoeff f S ^ 2

/-- Low-degree and high-degree Fourier weights partition total squared $L^2$ norm. -/
public theorem fourierWeightLe_add_fourierWeightGt (k : ℕ) (f : (ι → Bool) → ℝ) :
    fourierWeightLe k f + fourierWeightGt k f = ∑ S, fourierCoeff f S ^ 2 := by
  simp only [fourierWeightLe, fourierWeightGt]
  have hnot : (univ.filter fun S : Finset ι ↦ ¬(#S ≤ k)) =
      univ.filter fun S : Finset ι ↦ k < #S := by
    ext S; simp [not_le]
  rw [← hnot]
  exact sum_filter_add_sum_filter_not univ (fun S : Finset ι ↦ #S ≤ k)
    (fun S ↦ fourierCoeff f S ^ 2)

/-- Exact level-`k` Fourier weight $\mathbf{W}^{= k}[f] = \sum_{|S| = k} \hat{f}(S)^2$, recalled
from `Cslib.BitString.levelWeight` (`main-no-comments.tex:280`). -/
public noncomputable abbrev fourierWeightEq (k : ℕ) (f : (ι → Bool) → ℝ) : ℝ :=
  levelWeight k f

omit [Fintype ι] [DecidableEq ι] in
/-- A function `f` is a **junta on `T`** if it depends only on coordinates in `T`
(`main-no-comments.tex:282`). -/
public abbrev IsJuntaOn {α : Type*} (T : Finset ι) (f : (ι → Bool) → α) : Prop :=
  DependsOn f (T : Set ι)

/-- The class $\mathcal{J}_{\iota, k}$ of Boolean $k$-juntas on `ι → Bool`: functions depending
on at most `k` coordinates (`main-no-comments.tex:283-284`). When `k ≤ Fintype.card ι`, this
coincides with functions depending on a subset of cardinality exactly `k`
(`mem_juntas_iff_exists_card_eq`). -/
@[expose] def juntas (ι : Type*) (k : ℕ) : Set ((ι → Bool) → Bool) :=
  {g | ∃ T : Finset ι, #T ≤ k ∧ DependsOn g (T : Set ι)}

omit [Fintype ι] [DecidableEq ι] in
/-- The class $\mathcal{J}_{U, k}$ of Boolean $k$-juntas whose relevant coordinates lie inside
`U` (`main-no-comments.tex:284`). -/
@[expose] def juntasOn (U : Finset ι) (k : ℕ) : Set ((ι → Bool) → Bool) :=
  {g | ∃ T : Finset ι, T ⊆ U ∧ #T ≤ k ∧ DependsOn g (T : Set ι)}

omit [Fintype ι] [DecidableEq ι] in
/-- The class $\mathcal{J}_U$ of Boolean juntas on `U` (`main-no-comments.tex:284`). -/
@[expose] def juntasSub (U : Finset ι) : Set ((ι → Bool) → Bool) :=
  {g | DependsOn g (U : Set ι)}

omit [Fintype ι] [DecidableEq ι] in
/-- Constant Boolean functions belong to `juntas ι k` for every `k`. -/
theorem const_mem_juntas (k : ℕ) (b : Bool) : (fun _ : ι → Bool ↦ b) ∈ juntas ι k :=
  ⟨∅, by simp, fun _ _ _ ↦ rfl⟩

omit [Fintype ι] [DecidableEq ι] in
/-- `juntas ι k` is always nonempty. -/
theorem juntas_nonempty (k : ℕ) : (juntas ι k).Nonempty :=
  ⟨fun _ ↦ false, const_mem_juntas k false⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Constant Boolean functions belong to `juntasOn U k` for every `U` and `k`. -/
theorem const_mem_juntasOn (U : Finset ι) (k : ℕ) (b : Bool) :
    (fun _ : ι → Bool ↦ b) ∈ juntasOn U k :=
  ⟨∅, empty_subset U, by simp, fun _ _ _ ↦ rfl⟩

omit [Fintype ι] [DecidableEq ι] in
/-- `juntasOn U k` is always nonempty. -/
theorem juntasOn_nonempty (U : Finset ι) (k : ℕ) : (juntasOn U k).Nonempty :=
  ⟨fun _ ↦ false, const_mem_juntasOn U k false⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Constant Boolean functions belong to `juntasSub U` for every `U`. -/
theorem const_mem_juntasSub (U : Finset ι) (b : Bool) :
    (fun _ : ι → Bool ↦ b) ∈ juntasSub U :=
  fun _ _ _ ↦ rfl

omit [Fintype ι] [DecidableEq ι] in
/-- `juntasSub U` is always nonempty. -/
theorem juntasSub_nonempty (U : Finset ι) : (juntasSub U).Nonempty :=
  ⟨fun _ ↦ false, const_mem_juntasSub U false⟩

omit [DecidableEq ι] in
/-- Whenever `k ≤ Fintype.card ι`, a Boolean function belongs to `juntas ι k` iff it is a junta
on some `T : Finset ι` of size `#T = k` (`main-no-comments.tex:283`). -/
theorem mem_juntas_iff_exists_card_eq {k : ℕ} (hk : k ≤ Fintype.card ι)
    {g : (ι → Bool) → Bool} :
    g ∈ juntas ι k ↔ ∃ T : Finset ι, #T = k ∧ DependsOn g (T : Set ι) := by
  classical
  constructor
  · rintro ⟨T₀, hT₀, hg⟩
    obtain ⟨T, hT₀T, hTk⟩ := exists_superset_card_eq hT₀ (by simpa using hk)
    exact ⟨T, hTk, hg.mono (Finset.coe_subset.mpr hT₀T)⟩
  · rintro ⟨T, hTk, hg⟩
    exact ⟨T, hTk.le, hg⟩

omit [DecidableEq ι] in
/-- `juntasOn univ k` coincides with `juntas ι k`. -/
theorem juntasOn_univ (k : ℕ) : juntasOn (univ : Finset ι) k = juntas ι k := by
  ext g
  simp [juntasOn, juntas]

omit [Fintype ι] [DecidableEq ι] in
/-- Monotonicity of `juntasOn` in both the coordinate set and degree bound. -/
theorem juntasOn_mono {U₁ U₂ : Finset ι} {k₁ k₂ : ℕ} (hU : U₁ ⊆ U₂) (hk : k₁ ≤ k₂) :
    juntasOn U₁ k₁ ⊆ juntasOn U₂ k₂ := by
  rintro g ⟨T, hTU, hTk, hg⟩
  exact ⟨T, hTU.trans hU, hTk.trans hk, hg⟩

omit [Fintype ι] [DecidableEq ι] in
/-- `juntasOn U k` is contained in `juntas ι k`. -/
theorem juntasOn_subset_juntas (U : Finset ι) (k : ℕ) : juntasOn U k ⊆ juntas ι k := by
  rintro g ⟨T, _, hTk, hg⟩
  exact ⟨T, hTk, hg⟩

omit [Fintype ι] [DecidableEq ι] in
/-- When `#U ≤ k`, `juntasOn U k` equals `juntasSub U` (`main-no-comments.tex:284`). -/
theorem juntasOn_eq_juntasSub_of_card_le {U : Finset ι} {k : ℕ} (hU : #U ≤ k) :
    juntasOn U k = juntasSub U := by
  ext g
  constructor
  · rintro ⟨T, hTU, _, hg⟩
    exact hg.mono (Finset.coe_subset.mpr hTU)
  · intro hg
    exact ⟨U, Subset.rfl, hU, hg⟩

/-- Every junta class closed under negation has complementary correlation and distance:
$\mathrm{dist}(f, G) = (1 - \mathrm{corr}(f, G)) / 2$. -/
theorem distToClass_eq_of_nonempty (f : (ι → Bool) → Bool) {G : Set ((ι → Bool) → Bool)}
    (hG : G.Nonempty) :
    distToClass f G = (1 - corrWithClass (toRealSign f) G) / 2 := by
  classical
  have hfin : G.Finite := Set.toFinite G
  obtain ⟨g₁, hg₁G, hg₁min⟩ := Set.Finite.exists_minimalFor (relDist f) G hfin hG
  obtain ⟨g₂, hg₂G, hg₂max⟩ :=
    Set.Finite.exists_maximalFor (fun g ↦ corr (toRealSign f) (toRealSign g)) G hfin hG
  have hle_min : ∀ g ∈ G, relDist f g₁ ≤ relDist f g := fun g hg ↦ by
    by_contra hlt
    exact not_lt.mpr (hg₁min hg (le_of_not_ge hlt)) (lt_of_not_ge hlt)
  have hge_max : ∀ g ∈ G, corr (toRealSign f) (toRealSign g) ≤
      corr (toRealSign f) (toRealSign g₂) := fun g hg ↦ by
    by_contra hlt
    exact not_lt.mpr (hg₂max hg (le_of_not_ge hlt)) (lt_of_not_ge hlt)
  have hdist_eq : distToClass f G = relDist f g₁ := by
    apply le_antisymm
    · exact csInf_le ⟨0, by rintro _ ⟨g, _, rfl⟩; exact relDist_nonneg f g⟩ ⟨g₁, hg₁G, rfl⟩
    · exact le_csInf (hG.image _) (by rintro _ ⟨g, hg, rfl⟩; exact hle_min g hg)
  have hcorr_eq : corrWithClass (toRealSign f) G = corr (toRealSign f) (toRealSign g₂) := by
    apply le_antisymm
    · exact csSup_le (hG.image _) (by rintro _ ⟨g, hg, rfl⟩; exact hge_max g hg)
    · exact le_csSup ⟨1, by
        rintro _ ⟨g, _, rfl⟩
        have hd := relDist_nonneg f g
        have hc := boolCorr_eq_one_sub_two_mul_relDist f g
        simp only [boolCorr] at hc
        linarith⟩ ⟨g₂, hg₂G, rfl⟩
  rw [hdist_eq, hcorr_eq]
  have h1 := hle_min g₂ hg₂G
  have h2 := hge_max g₁ hg₁G
  have hc1 := boolCorr_eq_one_sub_two_mul_relDist f g₁
  have hc2 := boolCorr_eq_one_sub_two_mul_relDist f g₂
  simp only [boolCorr] at hc1 hc2
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- The $i$-th **dictator** Boolean function $\mathrm{Dict}_i(x) = x_i$
(`main-no-comments.tex:294`). -/
@[expose] def dictator (i : ι) (x : ι → Bool) : Bool :=
  x i

omit [Fintype ι] [DecidableEq ι] in
/-- The $i$-th **anti-dictator** Boolean function $-\mathrm{Dict}_i(x) = \neg x_i$
(`main-no-comments.tex:294`). -/
@[expose] def antiDictator (i : ι) (x : ι → Bool) : Bool :=
  !x i

omit [Fintype ι] [DecidableEq ι] in
/-- `g` is a signed dictator on coordinate `i` if `g = dictator i` or `g = antiDictator i`
(`main-no-comments.tex:532`). -/
@[expose] def IsSignedDictator (i : ι) (g : (ι → Bool) → Bool) : Prop :=
  g = dictator i ∨ g = antiDictator i

/-- `g` is $\nu$-close to $\pm \mathrm{Dict}_i$ (`main-no-comments.tex:543`). -/
@[expose] def IsCloseToSignedDictator (ν : ℝ) (i : ι) (g : (ι → Bool) → Bool) : Prop :=
  IsClose ν g (dictator i) ∨ IsClose ν g (antiDictator i)

/-- Monotonicity of `IsCloseToSignedDictator` in the proximity threshold. -/
theorem IsCloseToSignedDictator.mono {ν₁ ν₂ : ℝ} {i : ι} {g : (ι → Bool) → Bool}
    (h : IsCloseToSignedDictator ν₁ i g) (hν : ν₁ ≤ ν₂) :
    IsCloseToSignedDictator ν₂ i g :=
  h.imp (fun h₁ ↦ h₁.mono hν) (fun h₂ ↦ h₂.mono hν)

omit [Fintype ι] [DecidableEq ι] in
/-- In `{±1}` encoding, `dictator i` equals the singleton character `chi ℝ {i}`. -/
theorem toRealSign_dictator (i : ι) :
    toRealSign (dictator i) = chi ℝ ({i} : Finset ι) := by
  ext x; exact (chi_singleton i x).symm

omit [Fintype ι] [DecidableEq ι] in
/-- In `{±1}` encoding, `antiDictator i` equals `-toRealSign (dictator i)`. -/
theorem toRealSign_antiDictator_eq_neg (i : ι) :
    toRealSign (antiDictator i) = fun x ↦ -toRealSign (dictator i) x := by
  ext x; cases hxi : x i <;> norm_num [toRealSign, dictator, antiDictator, signVal, hxi]

omit [Fintype ι] [DecidableEq ι] in
/-- In `{±1}` encoding, `antiDictator i` equals `-chi ℝ {i}`. -/
theorem toRealSign_antiDictator (i : ι) :
    toRealSign (antiDictator i) = fun x ↦ -chi ℝ ({i} : Finset ι) x := by
  rw [toRealSign_antiDictator_eq_neg, toRealSign_dictator]

/-- Singleton Fourier coefficient of `toRealSign g` equals `boolCorr g (dictator i)`. -/
theorem fourierCoeff_toRealSign_singleton (g : (ι → Bool) → Bool) (i : ι) :
    fourierCoeff (toRealSign g) {i} = boolCorr g (dictator i) := by
  simp [fourierCoeff, boolCorr, corr, toRealSign, dictator, chi_singleton]

/-- Correlation with `antiDictator i` negates correlation with `dictator i`. -/
theorem boolCorr_antiDictator_right (f : (ι → Bool) → Bool) (i : ι) :
    boolCorr f (antiDictator i) = -boolCorr f (dictator i) :=
  boolCorr_not_right f (dictator i)

/-- Projection $f_{\mathrm{avg}, T} = f^{\subseteq T}$ of `f` onto coordinates in `T`, recalled
from `PaperLib.BooleanFunction.subsetProjection` (`main-no-comments.tex:255`). -/
public noncomputable abbrev projAvg (T : Finset ι) (f : (ι → Bool) → ℝ) : (ι → Bool) → ℝ :=
  PaperLib.BooleanFunction.subsetProjection T f

/-- Fourier expansion of `projAvg T f`. -/
theorem projAvg_eq_sum_fourierCoeff (T : Finset ι) (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    projAvg T f x = ∑ S with S ⊆ T, fourierCoeff f S * chi ℝ S x :=
  subsetProjection_eq_sum_fourierCoeff T f x

/-- If `f` depends only on coordinates in `T`, then `projAvg T f = f`. -/
theorem projAvg_eq_self_of_dependsOn {T : Finset ι} {f : (ι → Bool) → ℝ}
    (hf : DependsOn f (T : Set ι)) : projAvg T f = f :=
  subsetProjection_eq_self_of_dependsOn hf

/-- Projection onto `∅` is constant with value `fourierCoeff f ∅`. -/
theorem projAvg_empty (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    projAvg (∅ : Finset ι) f x = fourierCoeff f ∅ := by
  have hfilt : (univ.filter fun S : Finset ι ↦ S ⊆ ∅) = {∅} := by ext S; simp
  rw [projAvg_eq_sum_fourierCoeff, hfilt, sum_singleton, chi_empty, mul_one]

omit [Fintype ι] in
/-- Restriction $f_{\overline{J} \to z}$ keeping coordinates in `J` free and fixing coordinates
outside `J` to `z` (`main-no-comments.tex:394,405`). -/
@[expose] def restrictCompl {α : Type*} (J : Finset ι) (z : ι → Bool) (f : (ι → Bool) → α)
    (x : ι → Bool) : α :=
  f (J.piecewise x z)

omit [Fintype ι] in
/-- Uniform pointwise bound preservation under `restrictCompl`. -/
theorem abs_restrictCompl_le {B_bound : ℝ} {h : (ι → Bool) → ℝ} (hh : ∀ x, |h x| ≤ B_bound)
    (J : Finset ι) (z x : ι → Bool) : |restrictCompl J z h x| ≤ B_bound :=
  hh (J.piecewise x z)

/-- Difference of Fourier coefficients under `restrictCompl`. -/
theorem fourierCoeff_restrictCompl_sub (J : Finset ι) (z : ι → Bool)
    (h₁ h₂ : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (restrictCompl J z h₁) S - fourierCoeff (restrictCompl J z h₂) S =
      𝔼 x, (h₁ (J.piecewise x z) - h₂ (J.piecewise x z)) * chi ℝ S x := by
  simp [fourierCoeff, restrictCompl, ← expect_sub_distrib, sub_mul]

omit [Fintype ι] in
/-- `restrictCompl J z f` depends only on coordinates in `J`. -/
theorem dependsOn_restrictCompl {α : Type*} (J : Finset ι) (z : ι → Bool)
    (f : (ι → Bool) → α) : DependsOn (restrictCompl J z f) (J : Set ι) := by
  intro x₁ x₂ hxy
  dsimp [restrictCompl]
  congr 1; ext j
  by_cases hj : j ∈ J
  · simp [hj, hxy j (mem_coe.mpr hj)]
  · simp [hj]

omit [Fintype ι] in
/-- `restrictCompl J z f` preserves any existing `DependsOn f S`. -/
theorem DependsOn.restrictCompl {α : Type*} {S : Set ι} {f : (ι → Bool) → α}
    (hf : DependsOn f S) (J : Finset ι) (z : ι → Bool) :
    DependsOn (restrictCompl J z f) S := by
  intro x₁ x₂ hxy
  refine hf fun j hj ↦ ?_
  by_cases hjJ : j ∈ J <;> simp [hjJ, hxy j hj]

omit [Fintype ι] in
/-- Restriction $f_{B \to z}$ fixing coordinates in `B` to `z` and keeping coordinates outside
`B` free (`main-no-comments.tex:830,1123`). -/
@[expose] def restrictOn {α : Type*} (B : Finset ι) (z : ι → Bool) (f : (ι → Bool) → α)
    (x : ι → Bool) : α :=
  f (B.piecewise z x)

/-- `restrictOn B z f` equals `restrictCompl Bᶜ z f`. -/
theorem restrictOn_eq_restrictCompl_compl {α : Type*} (B : Finset ι) (z : ι → Bool)
    (f : (ι → Bool) → α) :
    restrictOn B z f = restrictCompl Bᶜ z f := by
  ext x
  simp [restrictOn, restrictCompl, piecewise_compl]

omit [Fintype ι] in
/-- Restricting on `∅` leaves `f` unchanged. -/
@[simp]
theorem restrictOn_empty {α : Type*} (z : ι → Bool) (f : (ι → Bool) → α) :
    restrictOn (∅ : Finset ι) z f = f := by
  ext x; simp [restrictOn]

/-- `restrictOn B z f` depends only on coordinates in `Bᶜ`. -/
theorem dependsOn_restrictOn_compl {α : Type*} (B : Finset ι) (z : ι → Bool)
    (f : (ι → Bool) → α) : DependsOn (restrictOn B z f) ((Bᶜ : Finset ι) : Set ι) := by
  rw [restrictOn_eq_restrictCompl_compl]
  exact dependsOn_restrictCompl Bᶜ z f

omit [Fintype ι] in
/-- Restricting `toRealSign f` on `B` still squares to `1` pointwise. -/
theorem sq_restrictOn_toRealSign (B : Finset ι) (z : ι → Bool)
    (f : (ι → Bool) → Bool) (x : ι → Bool) :
    restrictOn B z (toRealSign f) x ^ 2 = 1 :=
  sq_toRealSign f (B.piecewise z x)

/-- Projecting `restrictOn B z F` onto `U` (`B ⊆ U`) agrees with `projAvg U F (B.piecewise z x)`. -/
theorem projAvg_restrictOn_apply {B U : Finset ι} (hBU : B ⊆ U) (F : (ι → Bool) → ℝ)
    (z x : ι → Bool) :
    projAvg U (restrictOn B z F) x = projAvg U F (B.piecewise z x) := by
  have hsdiff : projAvg U (restrictOn B z F) x = projAvg (U \ B) (restrictOn B z F) x := by
    rw [projAvg_eq_sum_fourierCoeff, projAvg_eq_sum_fourierCoeff]
    symm
    refine sum_subset (monotone_filter_right univ fun _ _ h ↦ h.trans sdiff_subset)
      fun S hSU hnot ↦ ?_
    have hnot_c : ¬(S ⊆ Bᶜ) := fun hSc ↦ hnot (mem_filter.mpr ⟨mem_univ S, fun i hi ↦
      mem_sdiff.mpr ⟨(mem_filter.mp hSU).2 hi, mem_compl.mp (hSc hi)⟩⟩)
    have hfc0 : fourierCoeff (restrictOn B z F) S = 0 := by
      rw [← subsetProjection_eq_self_of_dependsOn (dependsOn_restrictOn_compl B z F),
        fourierCoeff_subsetProjection, ite_eq_right hnot_c]
    rw [hfc0, zero_mul]
  rw [hsdiff]
  change (𝔼 w, F (B.piecewise z ((U \ B).piecewise x w))) =
    𝔼 w, F (U.piecewise (B.piecewise z x) w)
  refine expect_congr rfl fun w _ ↦ congrArg F (funext fun i ↦ ?_)
  by_cases hiU : i ∈ U
  · by_cases hiB : i ∈ B <;> simp [hiU, hiB]
  · have hiB : i ∉ B := fun h ↦ hiU (hBU h)
    simp [hiU, hiB]

/-- Low-degree coordinate influence $\mathbf{Inf}_i^{\le k}[f]$, recalled from
`PaperLib.BooleanFunction.lowDegreeInfluence` (`main-no-comments.tex:251`). -/
public noncomputable abbrev lowDegInf (k : ℕ) (i : ι) (f : (ι → Bool) → ℝ) : ℝ :=
  PaperLib.BooleanFunction.lowDegreeInfluence k i f

/-- Coordinate normalized influence $\mathbf{NInf}_i[f]$, recalled from
`PaperLib.BooleanFunction.normalizedInfluence` (`main-no-comments.tex:435`). -/
public noncomputable abbrev normInf (i : ι) (f : (ι → Bool) → ℝ) : ℝ :=
  PaperLib.BooleanFunction.normalizedInfluence i f

/-- Low-degree coordinate normalized influence $\mathbf{NInf}_i^{\le k}[f]$, recalled from
`PaperLib.BooleanFunction.lowDegreeNormalizedInfluence` (`main-no-comments.tex:437`). -/
public noncomputable abbrev lowDegNormInf (k : ℕ) (i : ι) (f : (ι → Bool) → ℝ) : ℝ :=
  PaperLib.BooleanFunction.lowDegreeNormalizedInfluence k i f

/-- Subset normalized influence $\mathbf{NInf}_U[f]$, recalled from
`PaperLib.BooleanFunction.setNormalizedInfluence` (`main-no-comments.tex:496`). -/
public noncomputable abbrev setNormInf (U : Finset ι) (f : (ι → Bool) → ℝ) : ℝ :=
  PaperLib.BooleanFunction.setNormalizedInfluence U f

/-- Low-degree subset normalized influence $\mathbf{NInf}_U^{\le k}[f]$, recalled from
`PaperLib.BooleanFunction.lowDegreeSetNormalizedInfluence` (`main-no-comments.tex:497`). -/
public noncomputable abbrev lowDegSetNormInf (k : ℕ) (U : Finset ι) (f : (ι → Bool) → ℝ) : ℝ :=
  PaperLib.BooleanFunction.lowDegreeSetNormalizedInfluence k U f

omit [Fintype ι] [DecidableEq ι] in
/-- One random query step of `LocalCorrect(g, x)` at random mask `y`: outputs the product of
`g(y)` and `g(x · y)` in `{±1}`, i.e. `xor (g y) (g (x + y))` on `Bool`
(`main-no-comments.tex:565`). -/
@[expose] def localCorrectStep (g : (ι → Bool) → Bool) (x y : ι → Bool) : Bool :=
  xor (g y) (g (x + y))

omit [Fintype ι] [DecidableEq ι] in
/-- Exact local-correction identity on signed dictators: for `g = ± Dict_i`,
`localCorrectStep g x y = Dict_i x` for all `x, y`. -/
theorem localCorrectStep_of_isSignedDictator {i : ι} {g : (ι → Bool) → Bool}
    (hg : IsSignedDictator i g) (x y : ι → Bool) :
    localCorrectStep g x y = dictator i x := by
  have hadd : (x + y) i = xor (x i) (y i) := rfl
  rcases hg with rfl | rfl <;>
    simp only [localCorrectStep, dictator, antiDictator, hadd] <;>
    cases x i <;> cases y i <;> rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Pointwise congruence for `localCorrectStep` at `y` and `x + y`. -/
theorem localCorrectStep_congr {g d : (ι → Bool) → Bool} {x y : ι → Bool}
    (h1 : g y = d y) (h2 : g (x + y) = d (x + y)) :
    localCorrectStep g x y = localCorrectStep d x y := by
  rw [localCorrectStep, h1, h2, ← localCorrectStep]

end BooleanDistanceAndJuntas

/-! ### Black-Box Adaptive Query Complexity and Property Testing -/

section QueryModel

/-- Black-box truth-table query specification for Boolean functions on `ι → Bool`: each query
is an input vector `x : ι → Bool`, answered by `f x : Bool`. -/
public abbrev fnQuerySpec (ι : Type*) : (ι → Bool) → Type :=
  fun _ ↦ Bool

/-- Adaptive randomized query algorithm accessing `f : (ι → Bool) → Bool` as a black box and
returning a value in `α`. -/
public abbrev QueryAlg (ι : Type*) (α : Type) : Type _ :=
  ProbOracleComp (fnQuerySpec ι) α

/-- Deterministic black-box evaluation handler for `f : (ι → Bool) → Bool`. -/
@[expose] noncomputable def fnOracle {ι : Type*} (f : (ι → Bool) → Bool) (x : ι → Bool) :
    PMF (fnQuerySpec ι x) :=
  PMF.pure (f x)

/-- Output probability mass function of a randomized query algorithm `A` run on black-box
oracle `f`. -/
@[expose] noncomputable def evalQueryAlg {ι : Type*} {α : Type} (A : QueryAlg ι α)
    (f : (ι → Bool) → Bool) : PMF α :=
  OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (fnOracle f)) A

/-- `evalQueryAlg` on `pure a` returns `PMF.pure a`. -/
theorem evalQueryAlg_pure {ι : Type*} {α : Type} (a : α) (f : (ι → Bool) → Bool) :
    evalQueryAlg (pure a) f = PMF.pure a :=
  OracleComp.evalWith_pure _ a

/-- `evalQueryAlg` commutes with monadic bind `>>=`. -/
theorem evalQueryAlg_bind {ι : Type*} {α β : Type} (P : QueryAlg ι α)
    (Q : α → QueryAlg ι β) (f : (ι → Bool) → Bool) :
    evalQueryAlg (P >>= Q) f = (evalQueryAlg P f).bind fun a ↦ evalQueryAlg (Q a) f :=
  OracleComp.evalWith_bind _ P Q

/-- `evalQueryAlg` commutes with functorial map `<$>`. -/
theorem evalQueryAlg_map {ι : Type*} {α β : Type} (g : α → β) (P : QueryAlg ι α)
    (f : (ι → Bool) → Bool) :
    evalQueryAlg (g <$> P) f = (evalQueryAlg P f).map g :=
  OracleComp.evalWith_map _ g P

/-- Acceptance probability of a Boolean property tester `T : QueryAlg ι Bool` on `f`
(`main-no-comments.tex:84-86`). -/
@[expose] noncomputable def acceptProb {ι : Type*} (T : QueryAlg ι Bool)
    (f : (ι → Bool) → Bool) : ℝ :=
  (evalQueryAlg T f true).toReal

/-- Single black-box query to `f` at input `x : ι → Bool`. -/
@[expose] def queryFn {ι : Type*} (x : ι → Bool) : QueryAlg ι Bool :=
  ProbOracleComp.query x

/-- Evaluating `queryFn x` on `f` returns `PMF.pure (f x)`. -/
@[simp]
theorem evalQueryAlg_queryFn {ι : Type*} (f : (ι → Bool) → Bool) (x : ι → Bool) :
    evalQueryAlg (queryFn x) f = PMF.pure (f x) := by
  simp [evalQueryAlg, queryFn, ProbOracleComp.query, OracleComp.sumHandler, fnOracle]

/-- A single `queryFn x` makes at most `1` external query. -/
theorem isQueryBounded_queryFn {ι : Type*} (x : ι → Bool) :
    ProbOracleComp.IsQueryBounded (queryFn x) 1 :=
  ProbOracleComp.IsQueryBounded.query x

/-- Standard property tester for a class `C` of Boolean functions with proximity parameter `ε`
and worst-case adaptive query bound `q` (`main-no-comments.tex:83-87`). -/
structure IsPropertyTester {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : QueryAlg ι Bool) (C : Set ((ι → Bool) → Bool)) (ε : ℝ) (q : ℕ) : Prop where
  /-- Worst-case adaptive query complexity bound across all execution paths. -/
  queryBounded : ProbOracleComp.IsQueryBounded T q
  /-- Completeness: accepts every `f ∈ C` with probability at least `2 / 3`. -/
  accept_mem : ∀ f ∈ C, 2 / 3 ≤ acceptProb T f
  /-- Soundness: rejects every `f` at distance `≥ ε` from all `g ∈ C` with probability at least
  `2 / 3` (i.e. accepts with probability at most `1 / 3`). -/
  reject_far : ∀ f, (∀ g ∈ C, ε ≤ relDist f g) → acceptProb T f ≤ 1 / 3

/-- Definition 1.1 (`definition:tolerant-junta-testing`, `main-no-comments.tex:111-119`):
a **`(k, k', c_l, c_u)` tolerant junta tester** with worst-case adaptive query bound `q`
accepts with probability at least `2 / 3` whenever $\mathrm{dist}(f, \mathcal{J}_{n,k}) \le c_\ell$
and rejects with probability at least `2 / 3` (accepts with probability at most `1 / 3`)
whenever $\mathrm{dist}(f, \mathcal{J}_{n,k'}) \ge c_u$. -/
structure IsTolerantJuntaTester {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : QueryAlg ι Bool) (k k' : ℕ) (c_l c_u : ℝ) (q : ℕ) : Prop where
  /-- Worst-case adaptive query complexity bound. -/
  queryBounded : ProbOracleComp.IsQueryBounded T q
  /-- Completeness for functions $c_\ell$-close to $k$-juntas. -/
  accept_close : ∀ f, distToClass f (juntas ι k) ≤ c_l → 2 / 3 ≤ acceptProb T f
  /-- Soundness for functions $c_u$-far from $k'$-juntas. -/
  reject_far : ∀ f, c_u ≤ distToClass f (juntas ι k') → acceptProb T f ≤ 1 / 3

/-- Expected sign value $\mathbb{E}_{\mathbf{y} \sim p}[\mathrm{signVal}(\mathbf{y})]$ of a
`Bool` distribution `p : PMF Bool`. -/
@[expose] noncomputable def pmfSignExpect (p : PMF Bool) : ℝ :=
  (p false).toReal - (p true).toReal

/-- Expected sign value of `PMF.pure b` is `signVal b`. -/
@[simp]
theorem pmfSignExpect_pure (b : Bool) : pmfSignExpect (PMF.pure b) = signVal b := by
  cases b <;> simp [pmfSignExpect, signVal]

/-- Expected sign value of any `PMF Bool` lies in `[-1, 1]`. -/
theorem abs_pmfSignExpect_le_one (p : PMF Bool) : |pmfSignExpect p| ≤ 1 := by
  have htot := Cslib.Probability.PMF.sum_toReal p
  rw [Fintype.sum_bool] at htot
  have hp_t : 0 ≤ (p true).toReal := ENNReal.toReal_nonneg
  have hp_f : 0 ≤ (p false).toReal := ENNReal.toReal_nonneg
  rw [pmfSignExpect]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Summing `(p b).toReal * signVal b` over `Bool` equals `pmfSignExpect p`. -/
theorem sum_bool_toReal_mul_signVal (p : PMF Bool) :
    (∑ b : Bool, (p b).toReal * signVal b) = pmfSignExpect p := by
  simp only [Fintype.sum_bool, signVal, pmfSignExpect, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Pushing a finite distribution `p : PMF α` along `f : α → Bool` has sign expectation
`∑ y, (p y).toReal * signVal (f y)`. -/
theorem pmfSignExpect_map_bool {α : Type*} [Fintype α] (p : PMF α) (f : α → Bool) :
    pmfSignExpect (p.map f) = ∑ y : α, (p y).toReal * signVal (f y) := by
  rw [← sum_bool_toReal_mul_signVal, Cslib.Probability.PMF.sum_map_mul]

/-- Definition 2.10 (`def:randomized algorithm for bounded function`,
`main-no-comments.tex:367-370`): a family of oracle programs `A` (run against handler `ora`) is a
**randomized algorithm for a bounded function** `h : (κ → Bool) → ℝ` if `h` takes values in
`[-1, 1]` and on every input `x`, `A x` outputs a random bit whose `{±1}` expectation equals
`h x`. -/
structure IsRandomizedBoundedAlg {κ Query : Type*} {spec : Query → Type}
    (ora : (q : Query) → PMF (spec q)) (h : (κ → Bool) → ℝ)
    (A : (κ → Bool) → ProbOracleComp spec Bool) : Prop where
  /-- `h` is bounded in `[-1, 1]`. -/
  abs_le_one : ∀ x, |h x| ≤ 1
  /-- Unbiased `{±1}` output expectation on every input `x`. -/
  expect_eq : ∀ x,
    pmfSignExpect (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle ora) (A x)) =
      h x

/-- Definition 4.1 (`main-no-comments.tex:529-536`): `D` is an exact **coordinate oracle** for
`S : Finset ι` if every `g ∈ D` is a signed dictator on some `i ∈ S` and every `i ∈ S` is
represented by some `g ∈ D`. -/
structure IsCoordOracle {ι : Type*}
    (D : Finset ((ι → Bool) → Bool)) (S : Finset ι) : Prop where
  /-- Every oracle in `D` equals `± Dict_i` for some `i ∈ S`. -/
  forall_mem_oracle : ∀ g ∈ D, ∃ i ∈ S, IsSignedDictator i g
  /-- Every coordinate `i ∈ S` is represented by some `g ∈ D`. -/
  forall_mem_coord : ∀ i ∈ S, ∃ g ∈ D, IsSignedDictator i g

/-- Definition 4.2 (`definition:approx-oracles`, `main-no-comments.tex:539-548`): an indexed
family `g : Fin m → ((ι → Bool) → Bool)` is a **$\nu$-oracle** for coordinates `S : Finset ι`
(computable from black-box queries to `f`) if each `g r` is $\nu$-close to `± Dict_i` for some
`i ∈ S`, each `i ∈ S` has a unique `r` with `g r` $\nu$-close to `± Dict_i`, and each `g r x` can
be computed with error probability at most `δ` on every `x`. -/
structure IsApproxCoordOracle {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (f : (ι → Bool) → Bool) (ν : ℝ) (S : Finset ι)
    (g : Fin m → ((ι → Bool) → Bool)) (evalBudget : ℝ → ℕ) : Prop where
  /-- Every oracle `g r` is $\nu$-close to `± Dict_i` for some `i ∈ S`. -/
  close_to_some : ∀ r : Fin m, ∃ i ∈ S, IsCloseToSignedDictator ν i (g r)
  /-- Every coordinate `i ∈ S` has a unique index `r : Fin m` whose oracle `g r` is $\nu$-close
  to `± Dict_i`. -/
  unique_for_coord : ∀ i ∈ S, ∃! r : Fin m, IsCloseToSignedDictator ν i (g r)
  /-- Every `g r` is computable at any `x` with failure probability `≤ δ` within `evalBudget δ`
  queries to `f`. -/
  computable : ∀ (r : Fin m) (δ : ℝ), 0 < δ →
    ∃ G : (ι → Bool) → QueryAlg ι Bool,
      (∀ x, ProbOracleComp.IsQueryBounded (G x) (evalBudget δ)) ∧
      (∀ x, (evalQueryAlg (G x) f (!g r x)).toReal ≤ δ)

end QueryModel

end Papers.arxiv_2106_00287
