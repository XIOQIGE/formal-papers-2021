module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Shu, "Causal Channels",
   arXiv:2103.02834 (v1), https://arxiv.org/abs/2103.02834. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02834.Defs
public import PaperLib.Geometry.Convex.MinkowskiCaratheodory
public import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Combination

/-!
# Causal Channels: Perfect Channel Polytope Decomposition

Formalization of Section 2.1 (`lmma:support`, `thm:perfect_conv`) and Section 4
(`thm:perfect_full`, `lmma:support`, `lmma:poly`, `lmma:extreme_pts`, extreme points of `\Sigma_S`
and `N_S`, and `thm:perfect_conv`) from Kevin Shu, *Causal Channels* (`arXiv:2103.02834v1`), built
on standard Lean axioms.

## Main declarations

* `jointWeights`, `condWeights`, `cond3Weights`: injective weight embeddings of joint and
  conditional distributions into ambient real vector spaces.
* `mem_compatibleModels_iff_exists_subset`, `interventionalSet_eq_iUnion_polytopeSet`: support
  characterization of `M_\pi` and decomposition `I_\pi = \bigcup_S Q_S` (`\ref{lmma:support}`).
* `convex_polytopeSet`: convexity of each image polytope `Q_S` (`\ref{lmma:poly}`).
* `mem_extremePoints_polytopeSet`: extreme points of `Q_S` arise from extreme points of `\Sigma_S`
  and `N_S` (`\ref{lmma:extreme_pts}`).
* `IsContainedIn`, `IsCompatibleWith`, `mem_extremePoints_sigmaSet`, `mem_extremePoints_nuSet`:
  explicit extreme-point characterizations for `\Sigma_S` and `N_S`.
* `perfectChannel_decomposition_and_polytopes`: full polyhedral decomposition of `I_\pi`
  (`\ref{thm:perfect_full}`).
* `mem_fiberPolytope_iff`, `iUnion_fiberPolytope_subset_and_convexHull_eq`: linear-inequality
  characterization of `Q_f` and convex-hull characterization of `I_\pi`
  (`\ref{thm:perfect_conv}`).

## Source correspondence

* `causal2.tex`, Section 2.1 (lines 213–239) and Section 4
  (lines 410–637). Notice that in `iUnion_fiberPolytope_subset_and_convexHull_eq`, full
  `X`-marginal support (`\forall x, \pi_X(x) > 0`, matching Section 2.2 line 243 and line 424)
  ensures that every support pattern `S` appearing in the decomposition has a nonempty fiber over
  each `x`.
-/

public section

namespace Papers.arxiv_2103_02834

open Convexity Finset

section SupportCharacterization

/-- **Support Characterization of Compatible Causal Models** (`\ref{lmma:support}`):
when `\pi` is a perfect channel, `(\mu, \nu) \in M_\pi` if and only if there exists
`S \subseteq \Omega \times \Gamma` such that `\mu \in \Sigma_S` and `\nu \in N_S`. -/
theorem mem_compatibleModels_iff_exists_subset {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    [DecidableEq Ω] {π : JointDist Ω Ω} (hπ : IsPerfectChannel π)
    {μ : JointDist Ω Γ} {ν : CondDist Ω (Γ × Ω)} :
    (μ, ν) ∈ compatibleModels π ↔ ∃ S : Set (Ω × Γ), μ ∈ sigmaSet π S ∧ ν ∈ nuSet S := by
  constructor
  · intro h
    refine ⟨supportSet μ, ⟨marginalX_eq_of_mem_compatibleModels h, Set.Subset.rfl⟩,
      fun x u hxu z ↦ ?_⟩
    have hzero : ∀ z' : Ω, z' ≠ x → (ν (u, x)).weights z' = 0 := fun z' hz' ↦ by
      have hobs : (obsDist μ ν).weights (x, z') = 0 := by
        rw [congrArg (fun q : JointDist Ω Ω ↦ q.weights (x, z')) h]; exact hπ x z' hz'.symm
      rw [obsDist_apply] at hobs
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun u' _ ↦
        mul_nonneg (μ.weights_nonneg (x, u')) ((ν (u', x)).weights_nonneg z')).mp hobs
      exact (mul_eq_zero.mp (hall u (Finset.mem_univ u))).resolve_left (ne_of_gt hxu)
    by_cases hzx : z = x
    · subst hzx; simp only [↓reduceIte]
      have htot := (ν (u, z)).total_of_fintype
      rwa [Finset.sum_eq_single_of_mem z (Finset.mem_univ z)
        (fun z' _ hz' ↦ hzero z' hz')] at htot
    · simp only [hzx, ↓reduceIte]; exact hzero z hzx
  · rintro ⟨S, hμ, hν⟩
    rw [mem_compatibleModels_iff]; ext ⟨x, z⟩
    have hoff : ∀ z' : Ω, z' ≠ x → (obsDist μ ν).weights (x, z') = 0 := fun z' hz' ↦ by
      rw [obsDist_apply]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hS : (x, u) ∈ S
      · have hv := hν x u hS z'; simp only [hz', ↓reduceIte] at hv; simp [hv]
      · have hnot : (x, u) ∉ supportSet μ := fun hm ↦ hS (hμ.2 hm)
        rw [mem_supportSet_iff, not_lt] at hnot
        simp [le_antisymm hnot (μ.weights_nonneg (x, u))]
    by_cases hzx : z = x
    · subst hzx
      have hsum_obs : ∑ z' : Ω, (obsDist μ ν).weights (z, z') = (marginalX μ).weights z := by
        simp only [obsDist_apply, marginalX_apply]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun u _ ↦ by
          rw [← Finset.mul_sum, (ν (u, z)).total_of_fintype, mul_one]
      have hsum_pi : ∑ z' : Ω, π.weights (z, z') = (marginalX π).weights z :=
        (marginalX_apply π z).symm
      rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ z)
        (fun z' _ hz' ↦ hoff z' hz')] at hsum_obs
      rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ z)
        (fun z' _ hz' ↦ hπ z z' hz'.symm)] at hsum_pi
      rw [hsum_obs, hsum_pi, hμ.1 z]
    · rw [hoff z hzx, hπ x z (Ne.symm hzx)]

/-- **Polytope Union Decomposition of `I_\pi`** (`\ref{lmma:support}`):
if `\pi` is a perfect channel, then `I_\pi = \bigcup_{S \subseteq \Omega \times \Gamma} Q_S`. -/
theorem interventionalSet_eq_iUnion_polytopeSet {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Γ : Type*) [Fintype Γ] {π : JointDist Ω Ω} (hπ : IsPerfectChannel π) :
    interventionalSet Γ π = ⋃ S : Set (Ω × Γ), polytopeSet π S := by
  ext ζ
  simp only [mem_interventionalSet_iff, Set.mem_iUnion, mem_polytopeSet_iff,
    mem_compatibleModels_iff_exists_subset hπ]
  exact ⟨by rintro ⟨μ, ν, ⟨S, hμ, hν⟩, rfl⟩; exact ⟨S, μ, hμ, ν, hν, rfl⟩,
    by rintro ⟨S, μ, hμ, ν, hν, rfl⟩; exact ⟨μ, ν, ⟨S, hμ, hν⟩, rfl⟩⟩

end SupportCharacterization

section PolytopeConvexity

private noncomputable def convexCombJoint {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (μ₁ μ₂ : JointDist Ω Γ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    JointDist Ω Γ :=
  mkSimplex (fun p ↦ a * μ₁.weights p + b * μ₂.weights p)
    (fun p ↦ add_nonneg (mul_nonneg ha (μ₁.weights_nonneg p))
      (mul_nonneg hb (μ₂.weights_nonneg p)))
    (by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
        μ₁.total_of_fintype, μ₂.total_of_fintype, mul_one, hab])

private lemma convexCombJoint_weights {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (μ₁ μ₂ : JointDist Ω Γ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (p : Ω × Γ) :
    (convexCombJoint μ₁ μ₂ a b ha hb hab).weights p = a * μ₁.weights p + b * μ₂.weights p :=
  mkSimplex_weights _ _ _ p

private lemma convexCombJoint_marginalU {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (μ₁ μ₂ : JointDist Ω Γ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u : Γ) :
    (marginalU (convexCombJoint μ₁ μ₂ a b ha hb hab)).weights u =
      a * (marginalU μ₁).weights u + b * (marginalU μ₂).weights u := by
  simp only [marginalU_apply, convexCombJoint_weights, Finset.sum_add_distrib, Finset.mul_sum]

private lemma convexCombJoint_mem_sigmaSet {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    {π : JointDist Ω Ω} {S : Set (Ω × Γ)} {μ₁ μ₂ : JointDist Ω Γ}
    (hμ₁ : μ₁ ∈ sigmaSet π S) (hμ₂ : μ₂ ∈ sigmaSet π S)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    convexCombJoint μ₁ μ₂ a b ha hb hab ∈ sigmaSet π S := by
  refine ⟨fun x ↦ ?_, fun p hp ↦ ?_⟩
  · simp only [marginalX_apply, convexCombJoint_weights, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [← marginalX_apply μ₁ x, ← marginalX_apply μ₂ x, hμ₁.1 x, hμ₂.1 x, ← marginalX_apply π x]
    linear_combination (marginalX π).weights x * hab
  · rw [mem_supportSet_iff, convexCombJoint_weights] at hp
    rcases lt_or_gt_of_ne (ne_of_gt hp) with hlt | _
    · linarith [mul_nonneg ha (μ₁.weights_nonneg p), mul_nonneg hb (μ₂.weights_nonneg p)]
    · by_cases h1 : 0 < a * μ₁.weights p
      · exact hμ₁.2 (pos_of_mul_pos_right h1 ha)
      · exact hμ₂.2 (pos_of_mul_pos_right (by linarith) hb)

private lemma intDist_diff_in_S {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Ω]
    {S : Set (Ω × Γ)} [DecidablePred (fun p : Ω × Γ ↦ p ∈ S)]
    (μ : JointDist Ω Γ) {ν : CondDist Ω (Γ × Ω)} (hν : ν ∈ nuSet S) (x z : Ω) :
    (intDist μ ν x).weights z -
        ∑ u ∈ Finset.univ.filter (fun u' ↦ (x, u') ∈ S),
          (marginalU μ).weights u * (if z = x then (1 : ℝ) else 0) =
      ∑ u ∈ Finset.univ.filter (fun u' ↦ (x, u') ∉ S),
        (marginalU μ).weights u * (ν (u, x)).weights z := by
  rw [intDist_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u' : Γ ↦ (x, u') ∈ S)]
  have hS : ∑ u ∈ Finset.univ.filter (fun u' ↦ (x, u') ∈ S),
      (marginalU μ).weights u * (ν (u, x)).weights z =
    ∑ u ∈ Finset.univ.filter (fun u' ↦ (x, u') ∈ S),
      (marginalU μ).weights u * (if z = x then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun u hu ↦ by rw [hν x u (Finset.mem_filter.mp hu).2 z]
  rw [hS, add_sub_cancel_left]

/-- **Convexity of `Q_S`** (`\ref{lmma:poly}`): for every `S \subseteq \Omega \times \Gamma`,
the image of `Q_S` under `condWeights` is convex. -/
theorem convex_polytopeSet {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Ω]
    (π : JointDist Ω Ω) (S : Set (Ω × Γ)) :
    Convex ℝ (condWeights '' polytopeSet π S) := by
  classical
  rintro _ ⟨_, ⟨μ₁, hμ₁, ν₁, hν₁, rfl⟩, rfl⟩ _ ⟨_, ⟨μ₂, hμ₂, ν₂, hν₂, rfl⟩, rfl⟩ a b ha hb hab
  let μ' := convexCombJoint μ₁ μ₂ a b ha hb hab
  have hμ' : μ' ∈ sigmaSet π S := convexCombJoint_mem_sigmaSet hμ₁ hμ₂ ha hb hab
  let inS (x : Ω) : Finset Γ := Finset.univ.filter (fun u' ↦ (x, u') ∈ S)
  let outS (x : Ω) : Finset Γ := Finset.univ.filter (fun u' ↦ (x, u') ∉ S)
  let ζ' : Ω → Ω → ℝ := a • condWeights (intDist μ₁ ν₁) + b • condWeights (intDist μ₂ ν₂)
  let denom : Ω → ℝ := fun x ↦ ∑ u ∈ outS x, (marginalU μ').weights u
  let num : Ω → Ω → ℝ := fun x z ↦
    ζ' x z - ∑ u ∈ inS x, (marginalU μ').weights u * (if z = x then (1 : ℝ) else 0)
  have hnum_eq : ∀ x z : Ω, num x z =
      a * (∑ u ∈ outS x, (marginalU μ₁).weights u * (ν₁ (u, x)).weights z) +
      b * (∑ u ∈ outS x, (marginalU μ₂).weights u * (ν₂ (u, x)).weights z) := by
    intro x z
    have hsplit : ∑ u ∈ inS x, (marginalU μ').weights u * (if z = x then (1 : ℝ) else 0) =
      a * (∑ u ∈ inS x, (marginalU μ₁).weights u * (if z = x then (1 : ℝ) else 0)) +
      b * (∑ u ∈ inS x, (marginalU μ₂).weights u * (if z = x then (1 : ℝ) else 0)) := by
      simp only [μ', convexCombJoint_marginalU, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
    dsimp [num, ζ', inS, outS]
    rw [hsplit, ← intDist_diff_in_S μ₁ hν₁ x z, ← intDist_diff_in_S μ₂ hν₂ x z]
    simp only [mul_comm _ (if z = x then (1 : ℝ) else 0)]; ring
  have hnum_nonneg : ∀ x z : Ω, 0 ≤ num x z := fun x z ↦ by
    rw [hnum_eq x z]
    exact add_nonneg
      (mul_nonneg ha (Finset.sum_nonneg fun u _ ↦
        mul_nonneg ((marginalU μ₁).weights_nonneg u) ((ν₁ (u, x)).weights_nonneg z)))
      (mul_nonneg hb (Finset.sum_nonneg fun u _ ↦
        mul_nonneg ((marginalU μ₂).weights_nonneg u) ((ν₂ (u, x)).weights_nonneg z)))
  have hdenom_nonneg : ∀ x : Ω, 0 ≤ denom x := fun x ↦
    Finset.sum_nonneg fun u _ ↦ (marginalU μ').weights_nonneg u
  have hnum_sum : ∀ x : Ω, ∑ z : Ω, num x z = denom x := by
    intro x; simp only [num, Finset.sum_sub_distrib]
    have hζ_sum : ∑ z : Ω, ζ' x z = 1 := by
      simp only [ζ', Pi.add_apply, Pi.smul_apply, smul_eq_mul, condWeights_apply,
        Finset.sum_add_distrib, ← Finset.mul_sum, StdSimplex.total_of_fintype, mul_one, hab]
    have hind_sum : ∑ z : Ω, ∑ u ∈ inS x,
        (marginalU μ').weights u * (if z = x then (1 : ℝ) else 0) =
      ∑ u ∈ inS x, (marginalU μ').weights u := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.mul_sum]; simp
    have htot_u : (∑ u ∈ inS x, (marginalU μ').weights u) + denom x = 1 := by
      dsimp [inS, denom, outS]
      rw [Finset.sum_filter_add_sum_filter_not Finset.univ (fun u' : Γ ↦ (x, u') ∈ S)]
      exact (marginalU μ').total_of_fintype
    linarith
  let ν' : CondDist Ω (Γ × Ω) := fun p ↦
    if h : (p.2, p.1) ∈ S ∨ denom p.2 = 0 then StdSimplex.single p.2
    else mkSimplex (fun z ↦ num p.2 z / denom p.2)
      (fun z ↦ div_nonneg (hnum_nonneg p.2 z) (hdenom_nonneg p.2))
      (by rw [← Finset.sum_div, hnum_sum p.2, div_self (not_or.mp h).2])
  have hν' : ν' ∈ nuSet S := fun x u hxu z ↦ by
    have hν_eq : ν' (u, x) = StdSimplex.single x :=
      dite_eq_left_iff.mpr fun hnot ↦ (hnot (Or.inl hxu)).elim
    rw [hν_eq]; simp [Finsupp.single_apply, eq_comm]
  refine ⟨intDist μ' ν', ⟨μ', hμ', ν', hν', rfl⟩, ?_⟩
  ext x z
  rw [condWeights_apply, intDist_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u' : Γ ↦ (x, u') ∈ S)]
  change (∑ u ∈ inS x, (marginalU μ').weights u * (ν' (u, x)).weights z) +
      (∑ u ∈ outS x, (marginalU μ').weights u * (ν' (u, x)).weights z) =
    (a • condWeights (intDist μ₁ ν₁) + b • condWeights (intDist μ₂ ν₂)) x z
  rw [Finset.sum_congr rfl fun u hu ↦ by rw [hν' x u (Finset.mem_filter.mp hu).2 z]]
  by_cases hd0 : denom x = 0
  · have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      (marginalU μ').weights_nonneg u).mp hd0
    have hpart2 : ∑ u ∈ outS x, (marginalU μ').weights u * (ν' (u, x)).weights z = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by rw [hall0 u hu, zero_mul]
    have hnum_le : num x z ≤ 0 := by
      rw [hnum_eq x z]
      have h1 : ∑ u ∈ outS x, (marginalU μ₁).weights u * (ν₁ (u, x)).weights z ≤
          ∑ u ∈ outS x, (marginalU μ₁).weights u :=
        Finset.sum_le_sum fun u _ ↦ mul_le_of_le_one_right
          ((marginalU μ₁).weights_nonneg u) ((ν₁ (u, x)).weights_apply_le_one z)
      have h2 : ∑ u ∈ outS x, (marginalU μ₂).weights u * (ν₂ (u, x)).weights z ≤
          ∑ u ∈ outS x, (marginalU μ₂).weights u :=
        Finset.sum_le_sum fun u _ ↦ mul_le_of_le_one_right
          ((marginalU μ₂).weights_nonneg u) ((ν₂ (u, x)).weights_apply_le_one z)
      have hcomb : a * (∑ u ∈ outS x, (marginalU μ₁).weights u) +
          b * (∑ u ∈ outS x, (marginalU μ₂).weights u) = denom x := by
        simp only [denom, outS, μ', convexCombJoint_marginalU,
          Finset.sum_add_distrib, Finset.mul_sum]
      nlinarith [hnum_nonneg x z]
    have hnum0 : num x z = 0 := le_antisymm hnum_le (hnum_nonneg x z)
    rw [hpart2, add_zero]; dsimp [num] at hnum0
    have hζ_eq : ζ' x z =
        ∑ u ∈ inS x, (marginalU μ').weights u * (if z = x then (1 : ℝ) else 0) := by linarith
    simp only [ζ', Pi.add_apply, Pi.smul_apply, smul_eq_mul, condWeights_apply] at hζ_eq
    exact hζ_eq.symm
  · have hpart2 : ∑ u ∈ outS x, (marginalU μ').weights u * (ν' (u, x)).weights z = num x z := by
      have hterm : ∀ u ∈ outS x, (marginalU μ').weights u * (ν' (u, x)).weights z =
          (marginalU μ').weights u * (num x z / denom x) := fun u hu ↦ by
        have hnot : ¬ ((x, u) ∈ S ∨ denom x = 0) := not_or.mpr ⟨(Finset.mem_filter.mp hu).2, hd0⟩
        simp only [ν', hnot, ↓reduceDIte, mkSimplex_weights]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]; exact mul_div_cancel₀ _ hd0
    rw [hpart2]; dsimp [num, ζ']
    simp only [mul_comm _ (if z = x then (1 : ℝ) else 0)]; ring

end PolytopeConvexity

section ExtremePointsPolytope

private lemma isClosed_sigmaSet {Ω Γ : Type*}
    (π : JointDist Ω Ω) (S : Set (Ω × Γ)) : IsClosed (sigmaSet π S) := by
  have heq : sigmaSet π S =
      (⋂ x : Ω, {μ : JointDist Ω Γ | (marginalX μ).weights x = (marginalX π).weights x}) ∩
      (⋂ p : Ω × Γ, ⋂ (_ : p ∉ S), {μ : JointDist Ω Γ | μ.weights p = 0}) := by
    ext μ
    simp only [mem_sigmaSet_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Set.subset_def, mem_supportSet_iff]
    refine and_congr_right fun _ ↦ ⟨fun h p hp ↦ ?_, fun h p hpos ↦ ?_⟩
    · by_contra hne; exact hp (h p (lt_of_le_of_ne (μ.weights_nonneg p) (Ne.symm hne)))
    · by_contra hp; linarith [h p hp]
  rw [heq]
  exact IsClosed.inter
    (isClosed_iInter fun x ↦ isClosed_eq
      ((StdSimplex.continuous_weights_apply ℝ x).comp (StdSimplex.continuous_map ℝ Prod.fst))
      continuous_const)
    (isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦ isClosed_eq
      (StdSimplex.continuous_weights_apply ℝ p) continuous_const)

private lemma isCompact_jointWeights_sigmaSet {Ω Γ : Type*} [Finite Ω] [Finite Γ]
    (π : JointDist Ω Ω) (S : Set (Ω × Γ)) : IsCompact (jointWeights '' sigmaSet π S) :=
  (isClosed_sigmaSet π S).isCompact.image
    (continuous_pi fun p ↦ StdSimplex.continuous_weights_apply ℝ p)

private lemma convex_jointWeights_sigmaSet {Ω Γ : Type*} [Finite Ω] [Finite Γ]
    (π : JointDist Ω Ω) (S : Set (Ω × Γ)) : Convex ℝ (jointWeights '' sigmaSet π S) := by
  have := Fintype.ofFinite Ω; have := Fintype.ofFinite Γ
  rintro _ ⟨μ₁, hμ₁, rfl⟩ _ ⟨μ₂, hμ₂, rfl⟩ a b ha hb hab
  exact ⟨convexCombJoint μ₁ μ₂ a b ha hb hab, convexCombJoint_mem_sigmaSet hμ₁ hμ₂ ha hb hab,
    funext fun p ↦ convexCombJoint_weights μ₁ μ₂ a b ha hb hab p⟩

private lemma isClosed_nuSet {Ω Γ : Type*} [DecidableEq Ω]
    (S : Set (Ω × Γ)) : IsClosed (nuSet S) := by
  have heq : nuSet S = ⋂ x : Ω, ⋂ u : Γ, ⋂ (_ : (x, u) ∈ S), ⋂ z : Ω,
      {ν : CondDist Ω (Γ × Ω) | (ν (u, x)).weights z = if z = x then 1 else 0} := by
    ext ν; simp [mem_nuSet_iff]
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun u ↦ isClosed_iInter fun _ ↦
    isClosed_iInter fun z ↦ isClosed_eq
      ((StdSimplex.continuous_weights_apply ℝ z).comp (continuous_apply (u, x))) continuous_const

private lemma isCompact_cond3Weights_nuSet {Ω Γ : Type*} [Finite Ω] [DecidableEq Ω]
    (S : Set (Ω × Γ)) : IsCompact (cond3Weights '' nuSet S) :=
  (isClosed_nuSet S).isCompact.image (continuous_pi fun p ↦ continuous_pi fun z ↦
    (StdSimplex.continuous_weights_apply ℝ z).comp (continuous_apply p))

private lemma convex_cond3Weights_nuSet {Ω Γ : Type*} [Finite Ω] [Finite Γ] [DecidableEq Ω]
    (S : Set (Ω × Γ)) : Convex ℝ (cond3Weights '' nuSet S) := by
  have := Fintype.ofFinite Ω; have := Fintype.ofFinite Γ
  rintro _ ⟨ν₁, hν₁, rfl⟩ _ ⟨ν₂, hν₂, rfl⟩ a b ha hb hab
  let ν' : CondDist Ω (Γ × Ω) := fun p ↦
    mkSimplex (fun z ↦ a * (ν₁ p).weights z + b * (ν₂ p).weights z)
      (fun z ↦ add_nonneg (mul_nonneg ha ((ν₁ p).weights_nonneg z))
        (mul_nonneg hb ((ν₂ p).weights_nonneg z)))
      (by simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
        (ν₁ p).total_of_fintype, (ν₂ p).total_of_fintype, mul_one, hab])
  refine ⟨ν', fun x u hxu z ↦ ?_, funext fun p ↦ funext fun z ↦ by simp [ν', mkSimplex_weights]⟩
  simp only [ν', mkSimplex_weights, hν₁ x u hxu z, hν₂ x u hxu z]
  by_cases hzx : z = x <;> simp [hzx, hab]

private lemma isCompact_condWeights_polytopeSet {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    [DecidableEq Ω] (π : JointDist Ω Ω) (S : Set (Ω × Γ)) :
    IsCompact (condWeights '' polytopeSet π S) := by
  classical
  have himg : condWeights '' polytopeSet π S =
      (fun p : JointDist Ω Γ × CondDist Ω (Γ × Ω) ↦ condWeights (intDist p.1 p.2)) ''
        (sigmaSet π S ×ˢ nuSet S) := by
    ext w; simp only [Set.mem_image, mem_polytopeSet_iff, Prod.exists, Set.mem_prod]
    exact ⟨by rintro ⟨_, ⟨μ, hμ, ν, hν, rfl⟩, rfl⟩; exact ⟨μ, ν, ⟨hμ, hν⟩, rfl⟩,
      by rintro ⟨μ, ν, ⟨hμ, hν⟩, rfl⟩; exact ⟨intDist μ ν, ⟨μ, hμ, ν, hν, rfl⟩, rfl⟩⟩
  rw [himg]
  refine ((isClosed_sigmaSet π S).isCompact.prod (isClosed_nuSet S).isCompact).image
    (continuous_pi fun x ↦ continuous_pi fun z ↦ ?_)
  simp only [condWeights_apply, intDist_apply]
  suffices h : ∀ s : Finset Γ, Continuous fun p : JointDist Ω Γ × CondDist Ω (Γ × Ω) ↦
      ∑ u ∈ s, (marginalU p.1).weights u * (p.2 (u, x)).weights z from h Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert u s hu ih =>
    simp only [Finset.sum_insert hu]
    exact (Continuous.mul (((StdSimplex.continuous_weights_apply ℝ u).comp
        (StdSimplex.continuous_map ℝ Prod.snd)).comp continuous_fst)
      ((StdSimplex.continuous_weights_apply ℝ z).comp
        ((continuous_apply (u, x) : Continuous fun q : CondDist Ω (Γ × Ω) ↦ q (u, x)).comp
          continuous_snd))).add ih

private def intBilin {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] :
    (Ω × Γ → ℝ) →ₗ[ℝ] (Γ × Ω → Ω → ℝ) →ₗ[ℝ] (Ω → Ω → ℝ) where
  toFun f :=
    { toFun := fun g x z ↦ ∑ u : Γ, (∑ x' : Ω, f (x', u)) * g (u, x) z
      map_add' := fun g₁ g₂ ↦ by ext x z; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r g ↦ by
        ext x z; simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun u _ ↦ by ring }
  map_add' f₁ f₂ := by ext g x z; simp [Finset.sum_add_distrib, add_mul]
  map_smul' r f := by
    ext g x z; simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
      LinearMap.smul_apply, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.mul_sum]; ring

private lemma intBilin_apply_weights {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (μ : JointDist Ω Γ) (ν : CondDist Ω (Γ × Ω)) :
    intBilin (jointWeights μ) (cond3Weights ν) = condWeights (intDist μ ν) := by
  ext x z; simp [intBilin, marginalU_apply]

private lemma exists_fintype_convexComb_extremePoints {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) {x : E} (hx : x ∈ K) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℝ) (z : ι → E),
      (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1 ∧ (∀ i, z i ∈ K.extremePoints ℝ) ∧ ∑ i, c i • z i = x := by
  have hx' : x ∈ convexHull ℝ (K.extremePoints ℝ) := by
    rwa [hK_comp.convexHull_extremePoints hK_conv]
  exact mem_convexHull_iff_exists_fintype.mp hx'

private lemma eq_of_mem_extremePoints_of_sum_smul_eq {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [Fintype ι]
    {A : Set E} (hA : Convex ℝ A) {w : E} (hw : w ∈ A.extremePoints ℝ)
    {c : ι → ℝ} {y : ι → E} (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∑ i, c i = 1)
    (hy : ∀ i, y i ∈ A) (hsum : ∑ i, c i • y i = w) {i₀ : ι} (hi₀ : 0 < c i₀) :
    y i₀ = w := by
  classical
  by_cases hc_eq : c i₀ = 1
  · have hrest : ∀ i ∈ Finset.univ.erase i₀, c i • y i = 0 := fun i hi ↦ by
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hle : ∑ j ∈ ({i₀, i} : Finset ι), c j ≤ ∑ j : ι, c j :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun j _ ↦ Finset.mem_univ j) (fun j _ _ ↦ hc0 j)
      rw [Finset.sum_pair hne.symm] at hle; simp [show c i = 0 by linarith [hc0 i]]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      Finset.sum_eq_zero hrest, add_zero, hc_eq, one_smul] at hsum
    exact hsum
  · have hle1 : c i₀ ≤ 1 := hc1 ▸ Finset.single_le_sum (fun j _ ↦ hc0 j) (Finset.mem_univ i₀)
    have hrem_pos : 0 < 1 - c i₀ := sub_pos.mpr (lt_of_le_of_ne hle1 hc_eq)
    have hrem_sum : ∑ i ∈ Finset.univ.erase i₀, c i = 1 - c i₀ := by
      have h := Finset.add_sum_erase Finset.univ c (Finset.mem_univ i₀); linarith
    let z : E := (Finset.univ.erase i₀).centerMass c y
    have hzA : z ∈ A := hA.convexHull_eq ▸ Finset.centerMass_mem_convexHull
      (Finset.univ.erase i₀) (fun i _ ↦ hc0 i) (hrem_sum ▸ hrem_pos) (fun i _ ↦ hy i)
    have hseg : w ∈ openSegment ℝ (y i₀) z := by
      refine ⟨c i₀, 1 - c i₀, hi₀, hrem_pos, add_sub_cancel _ _, ?_⟩
      dsimp [z, Finset.centerMass]
      rw [hrem_sum, ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ (ne_of_gt hrem_pos), one_smul,
        Finset.add_sum_erase Finset.univ (fun i ↦ c i • y i) (Finset.mem_univ i₀)]
      exact hsum
    exact ((mem_extremePoints.mp hw).2 (y i₀) (hy i₀) z hzA hseg).1

private lemma intBilin_sum_comb {Ω Γ ι₁ ι₂ : Type*} [Fintype Ω] [Fintype Γ]
    [Fintype ι₁] [Fintype ι₂]
    (c₁ : ι₁ → ℝ) (w₁ : ι₁ → Ω × Γ → ℝ) (c₂ : ι₂ → ℝ) (w₂ : ι₂ → Γ × Ω → Ω → ℝ) :
    ∑ p : ι₁ × ι₂, (c₁ p.1 * c₂ p.2) • intBilin (w₁ p.1) (w₂ p.2) =
      intBilin (∑ i : ι₁, c₁ i • w₁ i) (∑ j : ι₂, c₂ j • w₂ j) := by
  rw [Fintype.sum_prod_type]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]

/-- **Extreme Points of `Q_S`** (`\ref{lmma:extreme_pts}`):
every extreme point of `Q_S` is of the form `\phi_{\mathrm{int}}(\mu, \nu)` where `\mu` is an
extreme point of `\Sigma_S` and `\nu` is an extreme point of `N_S`. -/
theorem mem_extremePoints_polytopeSet {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Ω]
    {π : JointDist Ω Ω} {S : Set (Ω × Γ)}
    {w : Ω → Ω → ℝ} (hw : w ∈ (condWeights '' polytopeSet π S).extremePoints ℝ) :
    ∃ (μ : JointDist Ω Γ) (ν : CondDist Ω (Γ × Ω)),
      μ ∈ sigmaSet π S ∧ ν ∈ nuSet S ∧
      jointWeights μ ∈ (jointWeights '' sigmaSet π S).extremePoints ℝ ∧
      cond3Weights ν ∈ (cond3Weights '' nuSet S).extremePoints ℝ ∧
      condWeights (intDist μ ν) = w := by
  obtain ⟨ζ₀, ⟨μ₀, hμ₀, ν₀, hν₀, hζ₀_eq⟩, hw_eq⟩ := extremePoints_subset hw
  obtain ⟨ι₁, _, c₁, w₁, hc₁0, hc₁1, hw₁_ext, hw₁_sum⟩ :=
    exists_fintype_convexComb_extremePoints
      (isCompact_jointWeights_sigmaSet π S) (convex_jointWeights_sigmaSet π S) ⟨μ₀, hμ₀, rfl⟩
  obtain ⟨ι₂, _, c₂, w₂, hc₂0, hc₂1, hw₂_ext, hw₂_sum⟩ :=
    exists_fintype_convexComb_extremePoints
      (isCompact_cond3Weights_nuSet S) (convex_cond3Weights_nuSet S) ⟨ν₀, hν₀, rfl⟩
  have hmem_poly : ∀ p : ι₁ × ι₂,
      intBilin (w₁ p.1) (w₂ p.2) ∈ condWeights '' polytopeSet π S := fun p ↦ by
    obtain ⟨μ, hμ, hμ_eq⟩ := extremePoints_subset (hw₁_ext p.1)
    obtain ⟨ν, hν, hν_eq⟩ := extremePoints_subset (hw₂_ext p.2)
    exact ⟨intDist μ ν, ⟨μ, hμ, ν, hν, rfl⟩, by rw [← intBilin_apply_weights, hμ_eq, hν_eq]⟩
  have hbilin : ∑ p : ι₁ × ι₂, (c₁ p.1 * c₂ p.2) • intBilin (w₁ p.1) (w₂ p.2) = w := by
    rw [intBilin_sum_comb, hw₁_sum, hw₂_sum, intBilin_apply_weights, hζ₀_eq, hw_eq]
  have hprod_sum : ∑ p : ι₁ × ι₂, c₁ p.1 * c₂ p.2 = 1 := by
    rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum, hc₂1, mul_one, hc₁1]
  have hex_pos : ∃ p₀ : ι₁ × ι₂, 0 < c₁ p₀.1 * c₂ p₀.2 := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_nonpos (s := (Finset.univ : Finset (ι₁ × ι₂))) fun p _ ↦ hall p]
  obtain ⟨p₀, hp₀⟩ := hex_pos
  have heq_p₀ : intBilin (w₁ p₀.1) (w₂ p₀.2) = w :=
    eq_of_mem_extremePoints_of_sum_smul_eq (E := Ω → Ω → ℝ) (ι := ι₁ × ι₂)
      (A := condWeights '' polytopeSet π S) (y := fun p : ι₁ × ι₂ ↦ intBilin (w₁ p.1) (w₂ p.2))
      (convex_polytopeSet π S) hw
      (fun p ↦ mul_nonneg (hc₁0 p.1) (hc₂0 p.2)) hprod_sum hmem_poly hbilin hp₀
  obtain ⟨μ, hμ, hμ_eq⟩ := extremePoints_subset (hw₁_ext p₀.1)
  obtain ⟨ν, hν, hν_eq⟩ := extremePoints_subset (hw₂_ext p₀.2)
  exact ⟨μ, ν, hμ, hν, hμ_eq ▸ hw₁_ext p₀.1, hν_eq ▸ hw₂_ext p₀.2,
    by rw [← intBilin_apply_weights, hμ_eq, hν_eq, heq_p₀]⟩

/-- A function `f : \Omega \to \Gamma` is contained in `S \subseteq \Omega \times \Gamma` if
`(x, f(x)) \in S` for all `x \in \Omega`. -/
@[expose] def IsContainedIn {Ω Γ : Type*} (f : Ω → Γ) (S : Set (Ω × Γ)) : Prop :=
  ∀ x : Ω, (x, f x) ∈ S

lemma isContainedIn_def {Ω Γ : Type*} (f : Ω → Γ) (S : Set (Ω × Γ)) :
    IsContainedIn f S ↔ ∀ x : Ω, (x, f x) ∈ S := Iff.rfl

/-- A function `g : \Omega \times \Gamma \to \Omega` is compatible with
`S \subseteq \Omega \times \Gamma` if `g(x, u) = x` whenever `(x, u) \in S`. -/
@[expose] def IsCompatibleWith {Ω Γ : Type*} (g : Ω × Γ → Ω) (S : Set (Ω × Γ)) : Prop :=
  ∀ x : Ω, ∀ u : Γ, (x, u) ∈ S → g (x, u) = x

lemma isCompatibleWith_def {Ω Γ : Type*} (g : Ω × Γ → Ω) (S : Set (Ω × Γ)) :
    IsCompatibleWith g S ↔ ∀ x : Ω, ∀ u : Γ, (x, u) ∈ S → g (x, u) = x := Iff.rfl

private noncomputable def twoPointPerturb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : StdSimplex ℝ ι) (i₁ i₂ : ι) (hne : i₁ ≠ i₂) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ s.weights i₂) : StdSimplex ℝ ι :=
  mkSimplex (fun i ↦ s.weights i + (if i = i₁ then ε else 0) - (if i = i₂ then ε else 0))
    (fun i ↦ by
      by_cases h1 : i = i₁
      · subst h1; simp [hne]; linarith [s.weights_nonneg i, hε0]
      · by_cases h2 : i = i₂
        · subst h2; simp [h1]; linarith
        · simp [h1, h2, s.weights_nonneg i])
    (by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, s.total_of_fintype, add_sub_cancel_right])

private lemma twoPointPerturb_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : StdSimplex ℝ ι) (i₁ i₂ : ι) (hne : i₁ ≠ i₂) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε : ε ≤ s.weights i₂) (i : ι) :
    (twoPointPerturb s i₁ i₂ hne ε hε0 hε).weights i =
      s.weights i + (if i = i₁ then ε else 0) - (if i = i₂ then ε else 0) :=
  mkSimplex_weights _ _ _ i

private lemma twoPointPerturb_mem_sigmaSet {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    [DecidableEq Ω] [DecidableEq Γ] {π : JointDist Ω Ω} {S : Set (Ω × Γ)}
    {μ : JointDist Ω Γ} (hμ : μ ∈ sigmaSet π S) {x₀ : Ω} {u₁ u₂ : Γ}
    (hu₁ : 0 < μ.weights (x₀, u₁)) (hu₂ : 0 < μ.weights (x₀, u₂))
    (hp_ne : (x₀, u₁) ≠ (x₀, u₂)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ μ.weights (x₀, u₂)) :
    twoPointPerturb μ (x₀, u₁) (x₀, u₂) hp_ne ε hε0 hε ∈ sigmaSet π S := by
  refine ⟨fun x ↦ ?_, fun p hp ↦ ?_⟩
  · have hs : ∀ u' : Γ, ∑ u : Γ, (if (x, u) = (x₀, u') then ε else 0) =
        if x = x₀ then ε else 0 := fun u' ↦ by by_cases hx : x = x₀ <;> simp [hx]
    simp only [marginalX_apply, twoPointPerturb_weights, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, hs, add_sub_cancel_right, ← marginalX_apply μ x, hμ.1 x,
      marginalX_apply π x]
  · rw [mem_supportSet_iff, twoPointPerturb_weights] at hp
    by_cases h1 : p = (x₀, u₁)
    · subst h1; exact hμ.2 hu₁
    · by_cases h2 : p = (x₀, u₂)
      · subst h2; exact hμ.2 hu₂
      · simp only [h1, h2, ↓reduceIte, add_zero, sub_zero] at hp; exact hμ.2 hp

private lemma atMostOne_pos_of_mem_extremePoints_sigmaSet {Ω Γ : Type*} [Finite Ω] [Finite Γ]
    {π : JointDist Ω Ω} {S : Set (Ω × Γ)}
    {w : Ω × Γ → ℝ} (hw : w ∈ (jointWeights '' sigmaSet π S).extremePoints ℝ) :
    ∃ μ ∈ sigmaSet π S, jointWeights μ = w ∧
      ∀ (x : Ω) (u₁ u₂ : Γ), 0 < μ.weights (x, u₁) → 0 < μ.weights (x, u₂) → u₁ = u₂ := by
  have := Fintype.ofFinite Ω; have := Fintype.ofFinite Γ; classical
  obtain ⟨μ, hμ, rfl⟩ := extremePoints_subset hw
  refine ⟨μ, hμ, rfl, fun x₀ u₁ u₂ hu₁ hu₂ ↦ ?_⟩
  by_contra hne
  let ε : ℝ := min (μ.weights (x₀, u₁)) (μ.weights (x₀, u₂)) / 2
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ μ.weights (x₀, u₁) :=
    (half_le_self (le_min hu₁.le hu₂.le)).trans (min_le_left _ _)
  have hε_le2 : ε ≤ μ.weights (x₀, u₂) :=
    (half_le_self (le_min hu₁.le hu₂.le)).trans (min_le_right _ _)
  have hp_ne : (x₀, u₁) ≠ (x₀, u₂) := fun h ↦ hne (Prod.mk.inj h).2
  let μ₁' := twoPointPerturb μ (x₀, u₁) (x₀, u₂) hp_ne ε hε_pos.le hε_le2
  let μ₂' := twoPointPerturb μ (x₀, u₂) (x₀, u₁) hp_ne.symm ε hε_pos.le hε_le1
  have hseg : jointWeights μ ∈ openSegment ℝ (jointWeights μ₁') (jointWeights μ₂') := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, funext fun p ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, jointWeights_apply, μ₁', μ₂',
      twoPointPerturb_weights]; ring
  have heq := ((mem_extremePoints.mp hw).2
    (jointWeights μ₁') ⟨μ₁', twoPointPerturb_mem_sigmaSet hμ hu₁ hu₂ hp_ne hε_pos.le hε_le2, rfl⟩
    (jointWeights μ₂')
      ⟨μ₂', twoPointPerturb_mem_sigmaSet hμ hu₂ hu₁ hp_ne.symm hε_pos.le hε_le1, rfl⟩ hseg).1
  have hval := congr_fun heq (x₀, u₁)
  simp only [jointWeights_apply, μ₁', twoPointPerturb_weights, ↓reduceIte, hp_ne] at hval
  linarith

private lemma joint_weight_eq_marginalX_of_unique {Ω Γ : Type*} [Finite Ω] [Finite Γ]
    {π : JointDist Ω Ω} {S : Set (Ω × Γ)} {μ : JointDist Ω Γ} (hμ : μ ∈ sigmaSet π S)
    (huniq : ∀ (x : Ω) (u₁ u₂ : Γ), 0 < μ.weights (x, u₁) → 0 < μ.weights (x, u₂) → u₁ = u₂)
    {x : Ω} {u : Γ} (hpos : 0 < μ.weights (x, u)) :
    μ.weights (x, u) = (marginalX π).weights x := by
  have := Fintype.ofFinite Ω; have := Fintype.ofFinite Γ
  rw [← hμ.1 x, marginalX_apply,
    Finset.sum_eq_single_of_mem u (Finset.mem_univ u) fun u' _ hu' ↦ ?_]
  by_contra hne
  exact hu' (huniq x u' u (lt_of_le_of_ne (μ.weights_nonneg (x, u')) (Ne.symm hne)) hpos)

/-- **Extreme Points of `\Sigma_S`** (`causal2.tex:572-574`):
if each `x \in \Omega` has at least one `u \in \Gamma` with `(x, u) ∈ S`, then every extreme
point of `\Sigma_S` has the form `\mu^f` for some function `f : \Omega \to \Gamma` contained
in `S`. -/
theorem mem_extremePoints_sigmaSet {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Γ]
    {π : JointDist Ω Ω} {S : Set (Ω × Γ)} (hS : ∀ x : Ω, ∃ u : Γ, (x, u) ∈ S)
    {w : Ω × Γ → ℝ} (hw : w ∈ (jointWeights '' sigmaSet π S).extremePoints ℝ) :
    ∃ f : Ω → Γ, IsContainedIn f S ∧ jointWeights (muPoint π f) = w := by
  classical
  obtain ⟨μ, hμ, rfl, huniq⟩ := atMostOne_pos_of_mem_extremePoints_sigmaSet hw
  let f : Ω → Γ := fun x ↦
    if h : ∃ u : Γ, 0 < μ.weights (x, u) then Classical.choose h else Classical.choose (hS x)
  refine ⟨f, fun x ↦ ?_, ?_⟩
  · dsimp [f]; split_ifs with h
    · exact hμ.2 (Classical.choose_spec h)
    · exact Classical.choose_spec (hS x)
  · ext ⟨x, u⟩; simp only [jointWeights_apply, muPoint_apply]
    by_cases h : ∃ u' : Γ, 0 < μ.weights (x, u')
    · have hf_eq : f x = Classical.choose h := by simp [f, h]
      have hpos : 0 < μ.weights (x, f x) := hf_eq ▸ Classical.choose_spec h
      have hdiag := joint_weight_eq_marginalX_of_unique hμ huniq hpos
      by_cases hu : u = f x
      · subst hu; simp [hdiag]
      · simp only [hu, ↓reduceIte]; by_contra hne
        exact hu (huniq x u (f x) (lt_of_le_of_ne (μ.weights_nonneg (x, u)) hne) hpos)
    · push Not at h
      have hzero : ∀ u' : Γ, μ.weights (x, u') = 0 := fun u' ↦
        le_antisymm (h u') (μ.weights_nonneg (x, u'))
      have hpi0 : (marginalX π).weights x = 0 := by
        rw [← hμ.1 x, marginalX_apply]; exact Finset.sum_eq_zero fun u' _ ↦ hzero u'
      rw [hzero u, hpi0]; split_ifs <;> rfl

/-- **Extreme Points of `N_S`** (`causal2.tex:576-578`):
every extreme point of `N_S` has the form `\nu^g` for some function
`g : \Omega \times \Gamma \to \Omega` compatible with `S`. -/
theorem mem_extremePoints_nuSet {Ω Γ : Type*} [Finite Ω] [Finite Γ] [DecidableEq Ω]
    {S : Set (Ω × Γ)}
    {w : Γ × Ω → Ω → ℝ} (hw : w ∈ (cond3Weights '' nuSet S).extremePoints ℝ) :
    ∃ g : Ω × Γ → Ω, IsCompatibleWith g S ∧ cond3Weights (nuPoint g) = w := by
  have := Fintype.ofFinite Ω; have := Fintype.ofFinite Γ; classical
  obtain ⟨ν, hν, rfl⟩ := extremePoints_subset hw
  have huniq : ∀ (u : Γ) (x : Ω) (z₁ z₂ : Ω),
      0 < (ν (u, x)).weights z₁ → 0 < (ν (u, x)).weights z₂ → z₁ = z₂ := by
    intro u₀ x₀ z₁ z₂ hz₁ hz₂; by_contra hne
    by_cases hS : (x₀, u₀) ∈ S
    · have e1 := hν x₀ u₀ hS z₁; have e2 := hν x₀ u₀ hS z₂
      by_cases h1 : z₁ = x₀ <;> by_cases h2 : z₂ = x₀
      · exact hne (h1.trans h2.symm)
      · simp [h2] at e2; linarith
      · simp [h1] at e1; linarith
      · simp [h1] at e1; linarith
    · let ε : ℝ := min ((ν (u₀, x₀)).weights z₁) ((ν (u₀, x₀)).weights z₂) / 2
      have hε_pos : 0 < ε := by positivity
      have hε_le1 : ε ≤ (ν (u₀, x₀)).weights z₁ :=
        (half_le_self (le_min hz₁.le hz₂.le)).trans (min_le_left _ _)
      have hε_le2 : ε ≤ (ν (u₀, x₀)).weights z₂ :=
        (half_le_self (le_min hz₁.le hz₂.le)).trans (min_le_right _ _)
      let pert (d : StdSimplex ℝ Ω) : CondDist Ω (Γ × Ω) :=
        fun p ↦ if p = (u₀, x₀) then d else ν p
      have hpert_mem : ∀ d : StdSimplex ℝ Ω, pert d ∈ nuSet S := fun d x u hxu z ↦ by
        have hp_ne : (u, x) ≠ (u₀, x₀) := fun h ↦
          hS ((Prod.mk.inj h).2 ▸ (Prod.mk.inj h).1 ▸ hxu)
        simp only [pert, hp_ne, ↓reduceIte]; exact hν x u hxu z
      let ν₁' := pert (twoPointPerturb (ν (u₀, x₀)) z₁ z₂ hne ε hε_pos.le hε_le2)
      let ν₂' := pert (twoPointPerturb (ν (u₀, x₀)) z₂ z₁ (Ne.symm hne) ε hε_pos.le hε_le1)
      have hseg : cond3Weights ν ∈ openSegment ℝ (cond3Weights ν₁') (cond3Weights ν₂') := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
          funext fun p ↦ funext fun z ↦ ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cond3Weights_apply, ν₁', ν₂', pert]
        by_cases hp : p = (u₀, x₀)
        · subst hp; simp only [↓reduceIte, twoPointPerturb_weights]; ring
        · simp only [hp, ↓reduceIte]; ring
      have heq := ((mem_extremePoints.mp hw).2
        (cond3Weights ν₁') ⟨ν₁', hpert_mem _, rfl⟩
        (cond3Weights ν₂') ⟨ν₂', hpert_mem _, rfl⟩ hseg).1
      have hval := congr_fun (congr_fun heq (u₀, x₀)) z₁
      simp only [cond3Weights_apply, ν₁', pert, ↓reduceIte, twoPointPerturb_weights, hne] at hval
      linarith
  have hex : ∀ p : Γ × Ω, ∃ z : Ω, 0 < (ν p).weights z := fun p ↦ by
    by_contra hall; push Not at hall
    linarith [(ν p).total_of_fintype,
      Finset.sum_nonpos (s := (Finset.univ : Finset Ω)) fun z _ ↦ hall z]
  let g : Ω × Γ → Ω := fun p ↦ Classical.choose (hex (p.2, p.1))
  have hg_pos : ∀ (u : Γ) (x : Ω), 0 < (ν (u, x)).weights (g (x, u)) :=
    fun u x ↦ Classical.choose_spec (hex (u, x))
  have hg_weights : ∀ (u : Γ) (x z : Ω),
      (ν (u, x)).weights z = if z = g (x, u) then 1 else 0 := by
    intro u x z
    have hzero_other : ∀ z' : Ω, z' ≠ g (x, u) → (ν (u, x)).weights z' = 0 := fun z' hz' ↦ by
      by_contra hne
      exact hz' (huniq u x z' (g (x, u))
        (lt_of_le_of_ne ((ν (u, x)).weights_nonneg z') (Ne.symm hne)) (hg_pos u x))
    by_cases hzg : z = g (x, u)
    · subst hzg; simp only [↓reduceIte]
      have htot := (ν (u, x)).total_of_fintype
      rwa [Finset.sum_eq_single_of_mem (g (x, u)) (Finset.mem_univ (g (x, u)))
        (fun z' _ hz' ↦ hzero_other z' hz')] at htot
    · simp only [hzg, ↓reduceIte]; exact hzero_other z hzg
  refine ⟨g, fun x u hxu ↦ ?_, ?_⟩
  · have h1 := hg_weights u x (g (x, u))
    rw [hν x u hxu (g (x, u))] at h1; simp only [↓reduceIte] at h1
    by_contra hne; simp [hne] at h1
  · ext ⟨u, x⟩ z; simp [nuPoint_apply, hg_weights u x z]

private lemma finite_extremePoints_sigmaSet {Ω Γ : Type*} [Finite Ω] [Finite Γ]
    (π : JointDist Ω Ω) (S : Set (Ω × Γ)) :
    ((jointWeights '' sigmaSet π S).extremePoints ℝ).Finite := by
  have := Fintype.ofFinite Ω; have := Fintype.ofFinite Γ
  refine (Set.Finite.pi fun p : Ω × Γ ↦
    (Set.finite_singleton (0 : ℝ)).insert ((marginalX π).weights p.1)).subset fun w hw ↦ ?_
  obtain ⟨μ, hμ, rfl, huniq⟩ := atMostOne_pos_of_mem_extremePoints_sigmaSet hw
  intro ⟨x, u⟩ _
  by_cases hpos : 0 < μ.weights (x, u)
  · left; exact joint_weight_eq_marginalX_of_unique hμ huniq hpos
  · right; exact le_antisymm (not_lt.mp hpos) (μ.weights_nonneg (x, u))

private lemma finite_extremePoints_nuSet {Ω Γ : Type*} [Finite Ω] [Finite Γ] [DecidableEq Ω]
    (S : Set (Ω × Γ)) : ((cond3Weights '' nuSet S).extremePoints ℝ).Finite := by
  have := Fintype.ofFinite Ω; have := Fintype.ofFinite Γ
  refine (Set.finite_range fun g : Ω × Γ → Ω ↦ cond3Weights (nuPoint g)).subset ?_
  rintro w hw; obtain ⟨g, _, rfl⟩ := mem_extremePoints_nuSet hw; exact ⟨g, rfl⟩

/-- **Full Polytope Decomposition of `I_\pi` for Perfect Channels** (`\ref{thm:perfect_full}`):
if `\pi` is a perfect channel, then `I_\pi = \bigcup_{S \subseteq \Omega \times \Gamma} Q_S`,
and each `Q_S` is a compact convex polytope (compact, convex, with finitely many extreme points,
and equal to the convex hull of its extreme points). -/
theorem perfectChannel_decomposition_and_polytopes {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Γ : Type*) [Fintype Γ] {π : JointDist Ω Ω} (hπ : IsPerfectChannel π) :
    interventionalSet Γ π = (⋃ S : Set (Ω × Γ), polytopeSet π S) ∧
    ∀ S : Set (Ω × Γ),
      IsCompact (condWeights '' polytopeSet π S) ∧
      Convex ℝ (condWeights '' polytopeSet π S) ∧
      ((condWeights '' polytopeSet π S).extremePoints ℝ).Finite ∧
      convexHull ℝ ((condWeights '' polytopeSet π S).extremePoints ℝ) =
        condWeights '' polytopeSet π S := by
  refine ⟨interventionalSet_eq_iUnion_polytopeSet Γ hπ, fun S ↦ ?_⟩
  have hcomp := isCompact_condWeights_polytopeSet π S
  have hconv := convex_polytopeSet π S
  refine ⟨hcomp, hconv, ?_, hcomp.convexHull_extremePoints hconv⟩
  have hsub : (condWeights '' polytopeSet π S).extremePoints ℝ ⊆
      (fun p : (Ω × Γ → ℝ) × (Γ × Ω → Ω → ℝ) ↦ intBilin p.1 p.2) ''
        (((jointWeights '' sigmaSet π S).extremePoints ℝ) ×ˢ
          ((cond3Weights '' nuSet S).extremePoints ℝ)) := by
    intro w hw; obtain ⟨μ, ν, _, _, hμ_ext, hν_ext, rfl⟩ := mem_extremePoints_polytopeSet hw
    exact ⟨(jointWeights μ, cond3Weights ν), ⟨hμ_ext, hν_ext⟩, intBilin_apply_weights μ ν⟩
  exact ((finite_extremePoints_sigmaSet π S).prod (finite_extremePoints_nuSet S)).image _
    |>.subset hsub

end ExtremePointsPolytope

section FiberPolytopes

private lemma marginalU_muPoint_apply {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Γ]
    (π : JointDist Ω Ω) (f : Ω → Γ) (u : Γ) :
    (marginalU (muPoint π f)).weights u =
      ∑ x' : Ω with f x' = u, (marginalX π).weights x' := by
  simp only [marginalU_apply, muPoint_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x' _ ↦ by by_cases h : u = f x' <;> simp [h, eq_comm]

private lemma muPoint_mem_sigmaSet_fiberSet {Ω Γ : Type*} [Fintype Ω] [Fintype Γ] [DecidableEq Γ]
    (π : JointDist Ω Ω) (f : Ω → Γ) :
    muPoint π f ∈ sigmaSet π (fiberSet f) := by
  refine ⟨fun x ↦ by simp [marginalX_apply, muPoint_apply], fun ⟨x, u⟩ hp ↦ ?_⟩
  rw [mem_supportSet_iff, muPoint_apply] at hp; by_cases h : u = f x <;> simp_all

private lemma eq_muPoint_of_mem_sigmaSet_fiberSet {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    [DecidableEq Γ] {π : JointDist Ω Ω} {f : Ω → Γ} {μ : JointDist Ω Γ}
    (hμ : μ ∈ sigmaSet π (fiberSet f)) : μ = muPoint π f := by
  ext ⟨x, u⟩; rw [muPoint_apply]
  have hzero : ∀ u' : Γ, u' ≠ f x → μ.weights (x, u') = 0 := fun u' hu' ↦ by
    have hnot : (x, u') ∉ supportSet μ := fun hm ↦ hu' (hμ.2 hm)
    rw [mem_supportSet_iff, not_lt] at hnot; exact le_antisymm hnot (μ.weights_nonneg (x, u'))
  by_cases hu : u = f x
  · subst hu; simp only [↓reduceIte]; have hx := hμ.1 x
    rwa [marginalX_apply, Finset.sum_eq_single_of_mem (f x) (Finset.mem_univ (f x))
      (fun u' _ hu' ↦ hzero u' hu')] at hx
  · simp [hu, hzero u hu]

/-- **Linear-Inequality Characterization of `Q_f`** (`\ref{thm:perfect_conv}`):
`\zeta \in Q_f` if and only if for every `x \in \Omega`,
`\zeta(Z = x \mid \mathrm{do}(X = x)) \ge \sum_{x' : f(x') = f(x)} \pi_X(x')`. -/
theorem mem_fiberPolytope_iff {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    [DecidableEq Ω] [DecidableEq Γ]
    {π : JointDist Ω Ω} {f : Ω → Γ} {ζ : CondDist Ω Ω} :
    ζ ∈ fiberPolytope π f ↔
      ∀ x : Ω, (∑ x' : Ω with f x' = f x, (marginalX π).weights x') ≤ (ζ x).weights x := by
  rw [fiberPolytope_def, mem_polytopeSet_iff]
  constructor
  · rintro ⟨μ, hμ, ν, hν, rfl⟩ x
    obtain rfl := eq_muPoint_of_mem_sigmaSet_fiberSet hμ
    rw [← marginalU_muPoint_apply π f (f x), intDist_apply]
    have hle := Finset.single_le_sum
      (f := fun u : Γ ↦ (marginalU (muPoint π f)).weights u * (ν (u, x)).weights x)
      (fun u _ ↦ mul_nonneg ((marginalU (muPoint π f)).weights_nonneg u)
        ((ν (u, x)).weights_nonneg x)) (Finset.mem_univ (f x))
    have hv : (ν (f x, x)).weights x = 1 := by simpa using hν x (f x) rfl x
    rwa [hv, mul_one] at hle
  · intro hζ
    let m : Ω → ℝ := fun x ↦ (marginalU (muPoint π f)).weights (f x)
    have hm_le_one : ∀ x : Ω, m x ≤ 1 := fun x ↦
      (marginalU (muPoint π f)).weights_apply_le_one (f x)
    have hm_le_ζ : ∀ x : Ω, m x ≤ (ζ x).weights x := fun x ↦ by
      dsimp [m]; rw [marginalU_muPoint_apply]; exact hζ x
    let ν : CondDist Ω (Γ × Ω) := fun p ↦
      if h : p.1 = f p.2 ∨ m p.2 = 1 then StdSimplex.single p.2
      else mkSimplex
        (fun z ↦ ((ζ p.2).weights z - m p.2 * (if z = p.2 then 1 else 0)) / (1 - m p.2))
        (fun z ↦ div_nonneg
          (by by_cases hzp : z = p.2 <;> simp [hzp, hm_le_ζ p.2, (ζ p.2).weights_nonneg z])
          (sub_nonneg.mpr (hm_le_one p.2)))
        (by
          have hden : 1 - m p.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm (not_or.mp h).2)
          rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
            (ζ p.2).total_of_fintype]; simp [div_self hden])
    have hν : ν ∈ nuSet (fiberSet f) := fun x u hxu z ↦ by
      have hν_eq : ν (u, x) = StdSimplex.single x :=
        dite_eq_left_iff.mpr fun hnot ↦ (hnot (Or.inl hxu)).elim
      rw [hν_eq]; simp [Finsupp.single_apply, eq_comm]
    refine ⟨muPoint π f, muPoint_mem_sigmaSet_fiberSet π f, ν, hν, ?_⟩
    ext x z
    rw [intDist_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (f x)),
      hν x (f x) rfl z]
    have herase_sum : ∑ u ∈ Finset.univ.erase (f x),
        (marginalU (muPoint π f)).weights u = 1 - m x := by
      have htot := (marginalU (muPoint π f)).total_of_fintype
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (f x))] at htot
      change m x + _ = 1 at htot; linarith
    by_cases hm1 : m x = 1
    · have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
        (marginalU (muPoint π f)).weights_nonneg u).mp (by linarith)
      have hrest : ∑ u ∈ Finset.univ.erase (f x),
          (marginalU (muPoint π f)).weights u * (ν (u, x)).weights z = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by rw [hall0 u hu, zero_mul]
      have hζxx : (ζ x).weights x = 1 :=
        le_antisymm ((ζ x).weights_apply_le_one x) (hm1 ▸ hm_le_ζ x)
      rw [hrest, add_zero]
      change m x * (if z = x then 1 else 0) = (ζ x).weights z
      rw [hm1, one_mul]
      by_cases hzx : z = x
      · subst hzx; simp [hζxx]
      · simp only [hzx, ↓reduceIte]
        have htot := (ζ x).total_of_fintype
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), hζxx] at htot
        have hall_z := (Finset.sum_eq_zero_iff_of_nonneg fun z' _ ↦
          (ζ x).weights_nonneg z').mp (by linarith)
        exact (hall_z z (Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩)).symm
    · have hterm : ∀ u ∈ Finset.univ.erase (f x),
          (marginalU (muPoint π f)).weights u * (ν (u, x)).weights z =
          (marginalU (muPoint π f)).weights u *
            (((ζ x).weights z - m x * (if z = x then 1 else 0)) / (1 - m x)) := fun u hu ↦ by
        have hnot : ¬ (u = f x ∨ m x = 1) := not_or.mpr ⟨(Finset.mem_erase.mp hu).1, hm1⟩
        simp only [ν, hnot, ↓reduceDIte, mkSimplex_weights]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, herase_sum]
      change m x * (if z = x then 1 else 0) +
        (1 - m x) * (((ζ x).weights z - m x * (if z = x then 1 else 0)) / (1 - m x)) =
        (ζ x).weights z
      rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hm1))]; ring

/-- **Convex Hull Characterization of `I_\pi`** (`\ref{thm:perfect_conv}`):
if `\pi` is a perfect channel with full `X`-marginal support (`\forall x, \pi_X(x) > 0`), then
`\bigcup_{f : \Omega \to \Gamma} Q_f \subseteq I_\pi` and
`\mathrm{conv}(I_\pi) = \mathrm{conv}\!\left(\bigcup_{f : \Omega \to \Gamma} Q_f\right)`. -/
theorem iUnion_fiberPolytope_subset_and_convexHull_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (Γ : Type*) [Fintype Γ] {π : JointDist Ω Ω}
    (hπ : IsPerfectChannel π) (hπX : ∀ x : Ω, 0 < (marginalX π).weights x) :
    (⋃ f : Ω → Γ, fiberPolytope π f) ⊆ interventionalSet Γ π ∧
    convexHull ℝ (condWeights '' interventionalSet Γ π) =
      convexHull ℝ (condWeights '' (⋃ f : Ω → Γ, fiberPolytope π f)) := by
  classical
  have hsub : (⋃ f : Ω → Γ, fiberPolytope π f) ⊆ interventionalSet Γ π := by
    rw [interventionalSet_eq_iUnion_polytopeSet Γ hπ]
    exact fun ζ hζ ↦ let ⟨f, hf⟩ := Set.mem_iUnion.mp hζ; Set.mem_iUnion.mpr ⟨fiberSet f, hf⟩
  refine ⟨hsub, Set.Subset.antisymm ?_ (convexHull_mono (Set.image_mono hsub))⟩
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rw [interventionalSet_eq_iUnion_polytopeSet Γ hπ]
  rintro w ⟨ζ, hζ, rfl⟩
  obtain ⟨S, hS_mem⟩ := Set.mem_iUnion.mp hζ
  have hw_hull :
      condWeights ζ ∈ convexHull ℝ ((condWeights '' polytopeSet π S).extremePoints ℝ) := by
    rw [(perfectChannel_decomposition_and_polytopes Γ hπ).2 S |>.2.2.2]; exact ⟨ζ, hS_mem, rfl⟩
  refine convexHull_mono (fun w₀ hw₀ ↦ ?_) hw_hull
  obtain ⟨μ, ν, hμ, hν, hμ_ext, hν_ext, rfl⟩ := mem_extremePoints_polytopeSet hw₀
  have hS_nonempty : ∀ x : Ω, ∃ u : Γ, (x, u) ∈ S := fun x ↦ by
    have hsum_pos : 0 < ∑ u : Γ, μ.weights (x, u) := by
      rw [← marginalX_apply μ x, hμ.1 x]; exact hπX x
    by_contra hall; push Not at hall
    have hsum0 : ∑ u : Γ, μ.weights (x, u) ≤ 0 := Finset.sum_nonpos fun u _ ↦ by
      have hnot : (x, u) ∉ supportSet μ := fun hm ↦ hall u (hμ.2 hm)
      rw [mem_supportSet_iff, not_lt] at hnot; exact hnot
    linarith
  obtain ⟨f, hf_in, hf_eq⟩ := mem_extremePoints_sigmaSet hS_nonempty hμ_ext
  obtain ⟨g, hg_comp, hg_eq⟩ := mem_extremePoints_nuSet hν_ext
  have hν_fiber : ν ∈ nuSet (fiberSet f) := by
    rw [cond3Weights_injective hg_eq.symm]; intro x u hxu z
    have hu_eq : u = f x := hxu; rw [nuPoint_apply, hg_comp x u (hu_eq ▸ hf_in x)]
  refine ⟨intDist μ ν, Set.mem_iUnion.mpr ⟨f, ?_⟩, rfl⟩
  rw [fiberPolytope_def, mem_polytopeSet_iff]
  exact ⟨muPoint π f, muPoint_mem_sigmaSet_fiberSet π f, ν, hν_fiber,
    jointWeights_injective hf_eq.symm ▸ rfl⟩

end FiberPolytopes

end Papers.arxiv_2103_02834
