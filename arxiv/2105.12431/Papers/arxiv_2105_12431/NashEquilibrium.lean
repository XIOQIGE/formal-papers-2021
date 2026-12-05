module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Kordonis, Athanasios-Rafail Lagos,
   George P. Papavassilopoulos, "Dynamic Games of Social Distancing during an Epidemic: Analysis
   of Asymmetric Solutions", arXiv:2105.12431 (v1), https://arxiv.org/abs/2105.12431. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Complementarity.Basic
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Papers.arxiv_2105_12431.DistributionDynamics

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Nash Equilibrium Existence and Nonlinear Complementarity / Variational Characterizations

This module formalizes the Nash equilibrium characterizations and existence theorem in Section 4.1
(Proposition 3) and Appendix A.4 of Kordonis, Lagos, and Papavassilopoulos (`arXiv:2105.12431v1`)
under standard Lean axioms, building on the strategy-distribution simplex and continuous cost
operator in `Papers.arxiv_2105_12431.DistributionDynamics`:

1. **Minimum type cost and excess cost**: `minTypeCost` ($\delta^j(\pi) = \min_l F_{j, l}(\pi)$),
   attainment `exists_costVec_eq_minTypeCost`, and `excessCost` ($\Phi(\pi) = F(\pi) -
   \delta(\pi) \ge 0$).
2. **Nash equilibrium characterizations (Proposition 3)**: continuum-game Nash equilibrium
   predicate `IsNashEquilibrium`, equivalence with the nonlinear complementarity problem
   `Complementarity.IsNCPSolution` (`isNashEquilibrium_iff_isNCPSolution`) and inner-product
   orthogonality (`isNashEquilibrium_iff_ncp_inner`), and equivalence with the Stampacchia
   variational inequality `GameTheory.IsVariationalInequalitySol`
   (`isNashEquilibrium_iff_isVariationalInequalitySol`).
3. **Existence and non-vacuity (Proposition 3)**: existence of a Nash equilibrium
   `exists_isNashEquilibrium` via compactness and convexity of `DistSet P` and continuity of
   `costVec P`, together with joint non-vacuity `exists_gameParams_isNashEquilibrium_pos`.

## Main declarations

- `Papers.arxiv_2105_12431.minTypeCost`, `Papers.arxiv_2105_12431.excessCost`,
  `Papers.arxiv_2105_12431.IsNashEquilibrium`.
- `Papers.arxiv_2105_12431.isNashEquilibrium_iff_isNCPSolution`,
  `Papers.arxiv_2105_12431.isNashEquilibrium_iff_ncp_inner`,
  `Papers.arxiv_2105_12431.isNashEquilibrium_iff_isVariationalInequalitySol`,
  `Papers.arxiv_2105_12431.exists_isNashEquilibrium`,
  `Papers.arxiv_2105_12431.exists_gameParams_isNashEquilibrium_pos`.

## Source correspondence

- Section 4.1 and Proposition 3 (`dynamicGame_.tex:346-368`): `minTypeCost`, `excessCost`,
  `IsNashEquilibrium`, `isNashEquilibrium_iff_isNCPSolution`, `isNashEquilibrium_iff_ncp_inner`,
  `isNashEquilibrium_iff_isVariationalInequalitySol`, `exists_isNashEquilibrium`.
- Appendix A.4 (`dynamicGame_.tex:748-781`): proofs of
  `isNashEquilibrium_iff_isVariationalInequalitySol` and `exists_isNashEquilibrium`.
-/

open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2105_12431

public section

/-! ### Nash Equilibrium Definition, NCP / VI Characterizations, and Existence -/

/-- Minimum auxiliary cost $\delta^j(\pi) = \min_l F_{j, l}(\pi)$ attainable among extreme actions
for player type $j$ under distribution $\pi$. -/
noncomputable def minTypeCost (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) (j : Fin P.M) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun l ↦ costVec P π (j, l))

/-- Definitional expansion of `minTypeCost`. -/
lemma minTypeCost_def (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) (j : Fin P.M) :
    minTypeCost P π j = Finset.univ.inf' Finset.univ_nonempty (fun l ↦ costVec P π (j, l)) := by
  rfl

/-- Lower bound $\delta^j(\pi) \le F_{j, l}(\pi)$ for every extreme action index $l$. -/
lemma minTypeCost_le (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    minTypeCost P π j ≤ costVec P π (j, l) :=
  Finset.inf'_le (fun l' ↦ costVec P π (j, l')) (Finset.mem_univ l)

/-- Attainment of $\delta^j(\pi)$ at some extreme action index $l \in \{0, \dots, 2^N - 1\}$. -/
lemma exists_costVec_eq_minTypeCost (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) (j : Fin P.M) :
    ∃ l : Fin (2 ^ P.N), costVec P π (j, l) = minTypeCost P π j := by
  obtain ⟨l, _, hl⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun l' ↦ costVec P π (j, l'))
  exact ⟨l, hl.symm⟩

/-- Excess auxiliary cost vector $\Phi(\pi) = F(\pi) - \delta(\pi)$ whose $(j, l)$-component
measures suboptimality $F_{j, l}(\pi) - \delta^j(\pi) \ge 0$. -/
noncomputable def excessCost (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) :
    EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N)) :=
  WithLp.toLp 2 (fun p ↦ costVec P π p - minTypeCost P π p.1)

/-- Definitional expansion of `excessCost`. -/
lemma excessCost_def (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) :
    excessCost P π = WithLp.toLp 2 (fun p ↦ costVec P π p - minTypeCost P π p.1) := by
  rfl

@[simp]
lemma excessCost_apply (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    excessCost P π (j, l) = costVec P π (j, l) - minTypeCost P π j := by
  rfl

/-- Componentwise non-negativity $\Phi_{j, l}(\pi) \ge 0$ of the excess cost vector. -/
lemma excessCost_nonneg (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) (j : Fin P.M) (l : Fin (2 ^ P.N)) :
    0 ≤ excessCost P π (j, l) :=
  sub_nonneg.mpr (minTypeCost_le P π j l)

/-- Nash equilibrium predicate for a joint strategy distribution $\pi \in \Pi$: every extreme
action $v^l$ played by a positive mass $\pi_{j, l} > 0$ of type-$j$ players attains the minimum
auxiliary cost $\delta^j(\pi)$. -/
def IsNashEquilibrium (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) : Prop :=
  π ∈ DistSet P ∧ ∀ j l, 0 < π (j, l) → costVec P π (j, l) = minTypeCost P π j

/-- Definitional expansion of `IsNashEquilibrium`. -/
lemma isNashEquilibrium_def (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) :
    IsNashEquilibrium P π =
      (π ∈ DistSet P ∧ ∀ j l, 0 < π (j, l) → costVec P π (j, l) = minTypeCost P π j) := by
  rfl

@[simp]
lemma isNashEquilibrium_iff {P : GameParams}
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} :
    IsNashEquilibrium P π ↔
      π ∈ DistSet P ∧ ∀ j l, 0 < π (j, l) → costVec P π (j, l) = minTypeCost P π j := by
  rfl

/-- Nonlinear complementarity characterization of Nash equilibrium: a feasible distribution
$\pi \in \Pi$ is a Nash equilibrium if and only if $\pi$ solves the nonlinear complementarity
problem $0 \le \pi \perp \Phi(\pi) \ge 0$. -/
theorem isNashEquilibrium_iff_isNCPSolution (P : GameParams)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hπ : π ∈ DistSet P) :
    IsNashEquilibrium P π ↔
      Complementarity.IsNCPSolution (fun x ↦ (excessCost P (WithLp.toLp 2 x)).ofLp) π.ofLp := by
  have hπ_mem := hπ
  rw [mem_distSet_iff] at hπ
  rw [isNashEquilibrium_iff, Complementarity.isNCPSolution_iff]
  simp only [WithLp.toLp_ofLp]
  constructor
  · rintro ⟨_, hopt⟩
    refine ⟨fun p ↦ hπ.1 p.1 p.2, fun p ↦ excessCost_nonneg P π p.1 p.2, fun p ↦ ?_⟩
    change π (p.1, p.2) * excessCost P π (p.1, p.2) = 0
    rcases (hπ.1 p.1 p.2).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · rw [excessCost_apply, hopt p.1 p.2 hpos, sub_self, mul_zero]
  · rintro ⟨_, _, hcomp⟩
    refine ⟨hπ_mem, fun j l hpos ↦ ?_⟩
    have hex0 : excessCost P π (j, l) = 0 := (mul_eq_zero.mp (hcomp (j, l))).resolve_left hpos.ne'
    rwa [excessCost_apply, sub_eq_zero] at hex0

/-- Inner-product complementarity characterization of Nash equilibrium: for $\pi \in \Pi$,
`IsNashEquilibrium P π` holds if and only if $\pi \ge 0$, $\Phi(\pi) \ge 0$, and
$\langle \pi, \Phi(\pi) \rangle = 0$. -/
theorem isNashEquilibrium_iff_ncp_inner (P : GameParams)
    {π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))} (hπ : π ∈ DistSet P) :
    IsNashEquilibrium P π ↔
      (∀ j l, 0 ≤ π (j, l)) ∧ (∀ j l, 0 ≤ excessCost P π (j, l)) ∧
        inner ℝ π (excessCost P π) = 0 := by
  rw [isNashEquilibrium_iff_isNCPSolution P hπ,
    Complementarity.isNCPSolution_iff_dotProduct_eq_zero]
  simp only [WithLp.toLp_ofLp, Prod.forall, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by rw [dotProduct_comm]

/-- Stampacchia variational inequality characterization of Nash equilibrium: $\pi$ is a Nash
equilibrium if and only if $\pi$ solves $\mathrm{VI}(\Pi, F)$, i.e., $\pi \in \Pi$ and
$\langle F(\pi), \pi' - \pi \rangle \ge 0$ for all $\pi' \in \Pi$. -/
theorem isNashEquilibrium_iff_isVariationalInequalitySol (P : GameParams)
    (π : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N))) :
    IsNashEquilibrium P π ↔ GameTheory.IsVariationalInequalitySol (DistSet P) (costVec P) π := by
  classical
  rw [isNashEquilibrium_iff, GameTheory.isVariationalInequalitySol_iff]
  constructor
  · rintro ⟨hπ_mem, hopt⟩
    have hπ := mem_distSet_iff.mp hπ_mem
    refine ⟨hπ_mem, fun π' hπ'_mem ↦ ?_⟩
    have hπ' := mem_distSet_iff.mp hπ'_mem
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    have hsum_diff : ∑ l : Fin (2 ^ P.N), (π' (j, l) - π (j, l)) * minTypeCost P π j = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hπ'.2 j, hπ.2 j, sub_self, zero_mul]
    have hrewrite : ∑ l : Fin (2 ^ P.N), (π' (j, l) - π (j, l)) * costVec P π (j, l) =
        ∑ l : Fin (2 ^ P.N),
          (π' (j, l) * excessCost P π (j, l) - π (j, l) * excessCost P π (j, l)) := by
      calc ∑ l : Fin (2 ^ P.N), (π' (j, l) - π (j, l)) * costVec P π (j, l)
          = ∑ l : Fin (2 ^ P.N), (π' (j, l) - π (j, l)) * costVec P π (j, l) -
              ∑ l : Fin (2 ^ P.N), (π' (j, l) - π (j, l)) * minTypeCost P π j := by
            rw [hsum_diff, sub_zero]
        _ = _ := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun l _ ↦ by rw [excessCost_apply]; ring
    rw [hrewrite]
    refine Finset.sum_nonneg fun l _ ↦ ?_
    have hzero : π (j, l) * excessCost P π (j, l) = 0 := by
      rcases (hπ.1 j l).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul]
      · rw [excessCost_apply, hopt j l hpos, sub_self, mul_zero]
    rw [hzero, sub_zero]
    exact mul_nonneg (hπ'.1 j l) (excessCost_nonneg P π j l)
  · rintro ⟨hπ_mem, hvi⟩
    have hπ := mem_distSet_iff.mp hπ_mem
    refine ⟨hπ_mem, fun j l hpos ↦ ?_⟩
    obtain ⟨l', hl'⟩ := exists_costVec_eq_minTypeCost P π j
    by_cases hll' : l = l'
    · subst hll'; exact hl'
    · let e : Fin P.M × Fin (2 ^ P.N) → EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N)) :=
        fun q ↦ WithLp.toLp 2 (fun p ↦ if p = q then (1 : ℝ) else 0)
      let π' : EuclideanSpace ℝ (Fin P.M × Fin (2 ^ P.N)) :=
        π + π (j, l) • (e (j, l') - e (j, l))
      have hπ'_mem : π' ∈ DistSet P := by
        rw [mem_distSet_iff]
        refine ⟨fun j₁ l₁ ↦ ?_, fun j₁ ↦ ?_⟩
        · simp only [π', e, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          change 0 ≤ π (j₁, l₁) + π (j, l) *
            ((if (j₁, l₁) = (j, l') then 1 else 0) - if (j₁, l₁) = (j, l) then 1 else 0)
          by_cases h1 : (j₁, l₁) = (j, l')
          · have h2 : (j₁, l₁) ≠ (j, l) := fun h ↦ hll' (Prod.mk.inj (h.symm.trans h1)).2
            rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc,
              ite_eq_right_iff.mpr fun hc ↦ absurd hc h2]
            linarith [hπ.1 j₁ l₁]
          · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1]
            by_cases h2 : (j₁, l₁) = (j, l)
            · rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
              rw [ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]
              linarith
            · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h2]
              linarith [hπ.1 j₁ l₁]
        · simp only [π', e, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
            Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hπ.2 j₁]
          have hrow : ∀ l₀ : Fin (2 ^ P.N),
              (∑ x : Fin (2 ^ P.N), (e (j, l₀)) (j₁, x)) =
                if j₁ = j then 1 else 0 := fun l₀ ↦ by
            change (∑ x : Fin (2 ^ P.N), if (j₁, x) = (j, l₀) then (1 : ℝ) else 0) = _
            by_cases hj : j₁ = j
            · subst hj; simp
            · simp [hj]
          rw [hrow l', hrow l, sub_self, mul_zero, add_zero]
      have htest := hvi π' hπ'_mem
      have hsub : π' - π = π (j, l) • (e (j, l') - e (j, l)) := add_sub_cancel_left _ _
      have he_inner : ∀ q, inner ℝ (costVec P π) (e q) = costVec P π q := fun q ↦ by
        rw [PiLp.inner_apply]; simp [e]
      rw [hsub, real_inner_smul_right, inner_sub_right, he_inner, he_inner, hl'] at htest
      have hdiff_nn : 0 ≤ minTypeCost P π j - costVec P π (j, l) :=
        nonneg_of_mul_nonneg_right htest hpos
      exact le_antisymm (by linarith) (minTypeCost_le P π j l)

/-- Existence of a Nash equilibrium in the multi-type dynamic social distancing game for any
standing parameter set `P : GameParams`. -/
theorem exists_isNashEquilibrium (P : GameParams) : ∃ π, IsNashEquilibrium P π := by
  obtain ⟨π, hπ⟩ := GameTheory.exists_isVariationalInequalitySol_of_compact_convex
    (nonempty_distSet P) (isCompact_distSet P) (convex_distSet P) (continuousOn_costVec P)
  exact ⟨π, (isNashEquilibrium_iff_isVariationalInequalitySol P π).mpr hπ⟩

/-- Joint non-vacuity of Nash equilibrium existence and strict positivity of $I^f_k(\pi)$ and
$\bar{u}_k(\pi)$ on concrete standing game parameters with positive initial infection. -/
theorem exists_gameParams_isNashEquilibrium_pos :
    ∃ P : GameParams, (∃ j, 0 < P.I0 j) ∧
      ∃ π, IsNashEquilibrium P π ∧
        ∀ k : Fin P.N, 0 < IfStepDist P π k ∧ 0 < ubarStepDist P π k := by
  let P : GameParams :=
    { M := 1, N := 1, hM := by decide, hN := by decide,
      r := 2 / 5, κ := 3, u_m := 2 / 5, u_M := 3 / 4, T := 1,
      hr := by norm_num, hκ := by norm_num, hum := by norm_num,
      hu_lt := by norm_num, huM := by norm_num, hT := by norm_num,
      t := fun k ↦ (k : ℝ), ht0 := by norm_num, htN := by norm_num,
      ht_strictMono := fun a b hab ↦ Nat.cast_lt.mpr hab,
      ibar := fun j ↦ (j : ℝ), hibar0 := by norm_num, hibarM := by norm_num,
      hibar_strictMono := fun a b hab ↦ Nat.cast_lt.mpr hab,
      S0 := fun _ ↦ 99 / 100, I0 := fun _ ↦ 1 / 100,
      hS0_pos := fun _ ↦ by norm_num, hI0_nonneg := fun _ ↦ by norm_num,
      hSI0_le := fun _ ↦ by norm_num,
      G := fun _ ↦ 200, s := fun _ ↦ 1, α := fun _ ↦ 1 / 6,
      hG_pos := fun _ ↦ by norm_num, hs_pos := fun _ ↦ by norm_num,
      hα_pos := fun _ ↦ by norm_num,
      hb_strictMono := fun a b hab ↦ absurd (Subsingleton.elim a b) (ne_of_lt hab) }
  have hI0 : ∃ j, 0 < P.I0 j := ⟨⟨0, P.hM⟩, by norm_num [P]⟩
  obtain ⟨π, hNE⟩ := exists_isNashEquilibrium P
  exact ⟨P, hI0, π, hNE, fun k ↦ ⟨IfStepDist_pos P hNE.1 hI0 k, ubarStepDist_pos P hNE.1 k⟩⟩

end

end Papers.arxiv_2105_12431
