module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, Luis R. Fuentes, Carlos A.
   Martinez, "Multilattice graphs and perfect domination", arXiv:2107.13615,
   https://arxiv.org/abs/2107.13615. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.PerfectCode
public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.GroupTheory.Index
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Bornology.Constructions
public import Mathlib.Topology.Bornology.Real

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Combination

/-!
# Truncated Metric, Perfect Truncated-Metric Codes, and Box Structure in $\Lambda_n$

This module formalizes Section 1 (including Subsections 1.1 and 1.2) of Dejter, Fuentes, and
Araujo / Martinez (`arXiv:2107.13615`) in Lean under standard Lean axioms, working on the
$n$-dimensional integer lattice graph `SimpleGraph.intLatticeGraph n` ($\Lambda_n$ on
`Fin n → ℤ`):

- The truncated distance $\rho$ on $\mathbb{Z}^n$ and truncated $t$-spheres around subsets and
  singletons, including the identification of truncated $1$-spheres with $\ell_1$ unit balls and
  truncated $n$-spheres with $\ell_\infty$ unit balls.
- The singleton truncated $t$-ball cardinality formula $\sum_{i=0}^t 2^i \binom{n}{i}$ for
  $0 \le t \le n$.
- Connected components of induced subgraphs $[S]$, perfect dominating sets (PDS), isolated PDSs
  (equivalent to `SimpleGraph.IsPerfectCode`), $\kappa$-PTMCs, $t$-PTMCs, the equivalence
  between $1$-PTMCs and PDSs on $\Lambda_n$, fundamental regions, lattice $t$-PTMCs,
  $(t_0, t_1)$-PTMCs, $r$-boxes, and the open conjecture and problem from Section 1.
- The unconditional product-of-intervals structure of connected components of any $t$-PTMC in
  $\Lambda_n$, the repaired box theorem for finite nontrivial components (proving their real
  convex hulls are compact coordinate parallelotopes with vertices in the component), and an
  unbounded $1$-PTMC counterexample in $\Lambda_2$ demonstrating why finiteness of the component
  cannot be dropped.

## Main declarations

- `Papers.arxiv_2107_13615.truncDist`, `Papers.arxiv_2107_13615.truncSphere`,
  `Papers.arxiv_2107_13615.truncBallFinset`,
  `Papers.arxiv_2107_13615.card_truncBall_singleton`
- `Papers.arxiv_2107_13615.inducedCompVerts`, `Papers.arxiv_2107_13615.IsPDS`,
  `Papers.arxiv_2107_13615.isIsolatedPDS_iff_isPerfectCode`,
  `Papers.arxiv_2107_13615.IsKappaPTMC`, `Papers.arxiv_2107_13615.IsTPTMC`,
  `Papers.arxiv_2107_13615.isTPTMC_one_iff_isPDS`,
  `Papers.arxiv_2107_13615.IsFundamentalRegion`,
  `Papers.arxiv_2107_13615.IsLatticeTPTMC`,
  `Papers.arxiv_2107_13615.IsTwoRadiiPTMC`,
  `Papers.arxiv_2107_13615.IsRBox`,
  `Papers.arxiv_2107_13615.NoLatticeTPTMCConjecture`,
  `Papers.arxiv_2107_13615.LatticeRBoxProblem`
- `Papers.arxiv_2107_13615.trunc_ptmc_lcorner`,
  `Papers.arxiv_2107_13615.inducedCompVerts_eq_pi_interval`,
  `Papers.arxiv_2107_13615.convexHull_inducedCompVerts_of_finite`,
  `Papers.arxiv_2107_13615.rain_unbounded_counterexample`
-/

@[expose] public section

namespace Papers.arxiv_2107_13615

/-! ### 1. Truncated Distance and Truncated Spheres -/

section TruncatedMetric

/-- The truncated distance $\rho(u, v)$ on $\mathbb{Z}^n$: equals the $\ell_1$ (Hamming)
distance when $|u_i - v_i| \le 1$ for all coordinates $i$, and $n + 1$ otherwise. -/
def truncDist {n : ℕ} (u v : Fin n → ℤ) : ℕ :=
  if Combinatorics.Grid.intLInfDist u v ≤ 1 then Combinatorics.Grid.intL1Dist u v else n + 1

/-- Definitional unfolding of `truncDist`. -/
lemma truncDist_def {n : ℕ} (u v : Fin n → ℤ) :
    truncDist u v =
      if Combinatorics.Grid.intLInfDist u v ≤ 1 then Combinatorics.Grid.intL1Dist u v
      else n + 1 := rfl

/-- Reflexivity of `truncDist`. -/
@[simp, grind =]
lemma truncDist_self {n : ℕ} (u : Fin n → ℤ) : truncDist u u = 0 := by
  simp [truncDist]

/-- Symmetry of `truncDist`. -/
lemma truncDist_comm {n : ℕ} (u v : Fin n → ℤ) : truncDist u v = truncDist v u := by
  simp only [truncDist, Combinatorics.Grid.intLInfDist_comm, Combinatorics.Grid.intL1Dist_comm]

/-- `truncDist u v` vanishes if and only if `u = v`. -/
lemma truncDist_eq_zero_iff {n : ℕ} {u v : Fin n → ℤ} : truncDist u v = 0 ↔ u = v := by
  rw [truncDist_def]
  split_ifs with h
  · exact Combinatorics.Grid.intL1Dist_eq_zero_iff
  · exact ⟨fun h0 ↦ False.elim h0, fun hEq ↦ by
      subst hEq
      exact absurd (Combinatorics.Grid.intLInfDist_self u ▸ Nat.zero_le 1) h⟩

/-- Every pair of lattice points in $\mathbb{Z}^n$ has truncated distance at most $n + 1$. -/
lemma truncDist_le_add_one {n : ℕ} (u v : Fin n → ℤ) : truncDist u v ≤ n + 1 := by
  rw [truncDist_def]
  split_ifs with h
  · exact (Combinatorics.Grid.intL1Dist_le_mul_intLInfDist u v).trans
      ((Nat.mul_le_mul_left n h).trans (by omega))
  · exact le_rfl

/-- Left translation invariance of `truncDist`. -/
@[simp, grind =]
lemma truncDist_add_left {n : ℕ} (z u v : Fin n → ℤ) :
    truncDist (z + u) (z + v) = truncDist u v := by
  simp [truncDist]

/-- Right translation invariance of `truncDist`. -/
@[simp, grind =]
lemma truncDist_add_right {n : ℕ} (u v z : Fin n → ℤ) :
    truncDist (u + z) (v + z) = truncDist u v := by
  simp [truncDist]

/-- When $\|u - v\|_\infty \le 1$, `truncDist u v` equals the Hamming distance
$|\{i \mid u_i \ne v_i\}|$. -/
lemma truncDist_eq_hamming_of_lInf_le_one {n : ℕ} {u v : Fin n → ℤ}
    (h : Combinatorics.Grid.intLInfDist u v ≤ 1) :
    truncDist u v = (Finset.univ.filter fun i : Fin n ↦ u i ≠ v i).card := by
  rw [truncDist_def, ite_eq_left_iff.mpr fun hbad ↦ absurd h hbad,
    Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (u i - v i).natAbs ≤ 1 :=
    (Combinatorics.Grid.intLInfDist_le_iff.mp h) i
  by_cases heq : u i = v i
  · simp [heq]
  · simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte, Pi.sub_apply]
    have hne0 : u i - v i ≠ 0 := sub_ne_zero.mpr heq
    have hpos : 0 < (u i - v i).natAbs := Int.natAbs_pos.mpr hne0
    omega

/-- When $\|u - v\|_\infty \le 1$, `truncDist u v` equals the graph distance in
`SimpleGraph.intLatticeGraph n`. -/
lemma truncDist_eq_dist_of_lInf_le_one {n : ℕ} {u v : Fin n → ℤ}
    (h : Combinatorics.Grid.intLInfDist u v ≤ 1) :
    truncDist u v = (SimpleGraph.intLatticeGraph n).dist u v := by
  rw [truncDist_def, ite_eq_left_iff.mpr fun hbad ↦ absurd h hbad,
    SimpleGraph.intLatticeGraph_dist_eq_intL1Dist]

/-- For $t \le n$, `truncDist u v ≤ t` holds if and only if $\|u - v\|_\infty \le 1$ and
$\|u - v\|_1 \le t$. -/
lemma truncDist_le_iff_of_le {n t : ℕ} (ht : t ≤ n) (u v : Fin n → ℤ) :
    truncDist u v ≤ t ↔
      Combinatorics.Grid.intLInfDist u v ≤ 1 ∧ Combinatorics.Grid.intL1Dist u v ≤ t := by
  rw [truncDist_def]
  split_ifs with h
  · simp [h]
  · exact ⟨fun hle ↦ by omega, fun hbad ↦ absurd hbad.1 h⟩

/-- Characterization of `truncDist u v ≤ 1` in terms of $\ell_1$ distance. -/
lemma truncDist_le_one_iff {n : ℕ} (u v : Fin n → ℤ) :
    truncDist u v ≤ 1 ↔ Combinatorics.Grid.intL1Dist u v ≤ 1 := by
  rw [truncDist_def]
  split_ifs with h
  · rfl
  · constructor
    · intro hle
      have hn0 : n = 0 := by omega
      subst hn0
      have h0 : Combinatorics.Grid.intLInfDist u v = 0 := by
        rw [Combinatorics.Grid.intLInfDist_def, Combinatorics.Grid.intLInfNorm_def]
        simp
      exact absurd (by omega) h
    · intro hl1
      exact absurd ((Combinatorics.Grid.intLInfDist_le_intL1Dist u v).trans hl1) h

/-- `truncDist u v = 1` if and only if `u` and `v` are adjacent in
`SimpleGraph.intLatticeGraph n`. -/
lemma truncDist_eq_one_iff_adj {n : ℕ} (u v : Fin n → ℤ) :
    truncDist u v = 1 ↔ (SimpleGraph.intLatticeGraph n).Adj u v := by
  rw [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one]
  constructor
  · intro h
    have hle1 : Combinatorics.Grid.intL1Dist u v ≤ 1 := (truncDist_le_one_iff u v).mp h.le
    have hne0 : Combinatorics.Grid.intL1Dist u v ≠ 0 := by
      intro h0
      have heq := Combinatorics.Grid.intL1Dist_eq_zero_iff.mp h0
      subst heq
      simp at h
    omega
  · intro h1
    have hinf : Combinatorics.Grid.intLInfDist u v ≤ 1 :=
      (Combinatorics.Grid.intLInfDist_le_intL1Dist u v).trans h1.le
    rw [truncDist_def, ite_eq_left_iff.mpr fun hbad ↦ absurd hinf hbad, h1]

/-- The truncated $t$-sphere centered at a subset $H \subseteq \mathbb{Z}^n$, consisting of all
$u \in \mathbb{Z}^n$ having truncated distance at most $t$ to at least one vertex of $H$. -/
def truncSphere {n : ℕ} (H : Set (Fin n → ℤ)) (t : ℕ) : Set (Fin n → ℤ) :=
  { u | ∃ h ∈ H, truncDist u h ≤ t }

/-- Definitional unfolding of `truncSphere`. -/
lemma truncSphere_def {n : ℕ} (H : Set (Fin n → ℤ)) (t : ℕ) :
    truncSphere H t = { u | ∃ h ∈ H, truncDist u h ≤ t } := rfl

/-- Membership characterization for `truncSphere`. -/
@[simp, grind =]
lemma mem_truncSphere {n : ℕ} {H : Set (Fin n → ℤ)} {t : ℕ} {u : Fin n → ℤ} :
    u ∈ truncSphere H t ↔ ∃ h ∈ H, truncDist u h ≤ t := Iff.rfl

/-- Truncated $t$-sphere centered at a singleton `{v}`. -/
lemma truncSphere_singleton {n : ℕ} (v : Fin n → ℤ) (t : ℕ) :
    truncSphere ({v} : Set (Fin n → ℤ)) t = { u | truncDist u v ≤ t } := by
  ext u; simp

/-- Membership characterization for a singleton truncated $t$-sphere. -/
lemma mem_truncSphere_singleton {n : ℕ} {v u : Fin n → ℤ} {t : ℕ} :
    u ∈ truncSphere ({v} : Set (Fin n → ℤ)) t ↔ truncDist u v ≤ t := by
  simp

/-- Translation equivariance of `truncSphere`. -/
lemma truncSphere_add {n : ℕ} (H : Set (Fin n → ℤ)) (t : ℕ) (z : Fin n → ℤ) :
    truncSphere ((· + z) '' H) t = (· + z) '' truncSphere H t := by
  ext u
  simp only [mem_truncSphere, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, hd⟩
    refine ⟨u - z, ⟨h, hh, ?_⟩, sub_add_cancel u z⟩
    rwa [← truncDist_add_right (u - z) h z, sub_add_cancel]
  · rintro ⟨w, ⟨h, hh, hd⟩, rfl⟩
    refine ⟨h + z, ⟨h, hh, rfl⟩, ?_⟩
    simpa using hd

/-- The truncated $1$-sphere around a singleton `{v}` equals the $\ell_1$ ball of radius $1$
around `v`. -/
lemma truncSphere_singleton_one_eq_l1Ball {n : ℕ} (v : Fin n → ℤ) :
    truncSphere ({v} : Set (Fin n → ℤ)) 1 =
      (Combinatorics.Grid.intL1Ball v 1 : Set (Fin n → ℤ)) := by
  ext u
  rw [mem_truncSphere_singleton, SetLike.mem_coe, Combinatorics.Grid.mem_intL1Ball,
    truncDist_le_one_iff, Combinatorics.Grid.intL1Dist_comm]

/-- The truncated $n$-sphere around a singleton `{v}` equals the $\ell_\infty$ ball of radius
$1$ around `v`. -/
lemma truncSphere_singleton_n_eq_lInfBall {n : ℕ} (v : Fin n → ℤ) :
    truncSphere ({v} : Set (Fin n → ℤ)) n =
      (Combinatorics.Grid.intLInfBall v 1 : Set (Fin n → ℤ)) := by
  ext u
  rw [mem_truncSphere_singleton, SetLike.mem_coe, Combinatorics.Grid.mem_intLInfBall,
    truncDist_le_iff_of_le le_rfl, Combinatorics.Grid.intLInfDist_comm]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (Combinatorics.Grid.intL1Dist_le_mul_intLInfDist u v).trans
    (by simpa [Combinatorics.Grid.intLInfDist_comm] using Nat.mul_le_mul_left n h)⟩⟩

end TruncatedMetric

/-! ### 2. Singleton Ball Cardinality Identity -/

section BallCardinality

/-- Finite set representing the truncated $t$-sphere around a singleton `{v}` when $t \le n$. -/
def truncBallFinset {n : ℕ} (v : Fin n → ℤ) (t : ℕ) : Finset (Fin n → ℤ) :=
  (Combinatorics.Grid.intLInfBall v 1).filter fun u ↦ truncDist u v ≤ t

/-- Definitional unfolding of `truncBallFinset`. -/
lemma truncBallFinset_def {n : ℕ} (v : Fin n → ℤ) (t : ℕ) :
    truncBallFinset v t =
      (Combinatorics.Grid.intLInfBall v 1).filter fun u ↦ truncDist u v ≤ t := rfl

/-- Membership characterization for `truncBallFinset`. -/
@[simp, grind =]
lemma mem_truncBallFinset {n : ℕ} {v u : Fin n → ℤ} {t : ℕ} :
    u ∈ truncBallFinset v t ↔
      Combinatorics.Grid.intLInfDist v u ≤ 1 ∧ truncDist u v ≤ t := by
  simp [truncBallFinset]

/-- When $t \le n$, `truncBallFinset v t` coerces to the singleton truncated $t$-sphere around
`v`. -/
lemma coe_truncBallFinset_of_le {n t : ℕ} (ht : t ≤ n) (v : Fin n → ℤ) :
    (truncBallFinset v t : Set (Fin n → ℤ)) = truncSphere ({v} : Set (Fin n → ℤ)) t := by
  ext u
  rw [Finset.mem_coe, mem_truncBallFinset, mem_truncSphere_singleton,
    truncDist_le_iff_of_le ht, Combinatorics.Grid.intLInfDist_comm]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

private lemma sigma_powerset_ext {n t : ℕ}
    {i₁ i₂ : Fin (t + 1)} (hi : i₁ = i₂)
    {s₁ : { s : Finset (Fin n) // s ∈ Finset.powersetCard i₁.1 Finset.univ }}
    {s₂ : { s : Finset (Fin n) // s ∈ Finset.powersetCard i₂.1 Finset.univ }}
    (hs : s₁.1 = s₂.1)
    {σ₁ : s₁.1 → Bool} {σ₂ : s₂.1 → Bool}
    (hσ : ∀ j (h₁ : j ∈ s₁.1) (h₂ : j ∈ s₂.1), σ₁ ⟨j, h₁⟩ = σ₂ ⟨j, h₂⟩) :
    (⟨i₁, s₁, σ₁⟩ : Σ i : Fin (t + 1),
      Σ s : { s : Finset (Fin n) // s ∈ Finset.powersetCard i.1 Finset.univ },
        (s.1 → Bool)) = ⟨i₂, s₂, σ₂⟩ := by
  subst hi
  obtain ⟨s₁, hs₁⟩ := s₁
  obtain ⟨s₂, hs₂⟩ := s₂
  dsimp only at hs
  subst hs
  congr 1
  exact Sigma.ext rfl (heq_of_eq (funext fun ⟨j, hj⟩ ↦ hσ j hj hj))

private lemma intL1Dist_eq_card_filter_ne {n : ℕ} {u v : Fin n → ℤ}
    (hinf : Combinatorics.Grid.intLInfDist u v ≤ 1) :
    Combinatorics.Grid.intL1Dist u v =
      (Finset.univ.filter fun j : Fin n ↦ u j ≠ v j).card := by
  rw [← truncDist_eq_hamming_of_lInf_le_one hinf, truncDist_def,
    ite_eq_left_iff.mpr fun h ↦ absurd hinf h]

/-- Cardinality of `truncBallFinset v t` for $t \le n$:
$|B_\rho(v, t)| = \sum_{i=0}^t 2^i \binom{n}{i}$. -/
theorem card_truncBallFinset {n t : ℕ} (ht : t ≤ n) (v : Fin n → ℤ) :
    (truncBallFinset v t).card =
      ∑ i ∈ Finset.range (t + 1), 2 ^ i * Nat.choose n i := by
  let T := Σ i : Fin (t + 1),
    Σ s : { s : Finset (Fin n) // s ∈ Finset.powersetCard i.1 Finset.univ }, (s.1 → Bool)
  have hcardT : Fintype.card T = ∑ i ∈ Finset.range (t + 1), 2 ^ i * Nat.choose n i := by
    simp only [T, Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    have hinner (i : Fin (t + 1)) :
        (∑ s : { s : Finset (Fin n) // s ∈ Finset.powersetCard i.1 Finset.univ },
          2 ^ s.1.card) = 2 ^ i.1 * Nat.choose n i.1 := by
      have hpow : ∀ s : { s : Finset (Fin n) // s ∈ Finset.powersetCard i.1 Finset.univ },
          2 ^ s.1.card = 2 ^ i.1 := fun s ↦ by
        rw [(Finset.mem_powersetCard.mp s.2).2]
      simp only [hpow, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        Finset.card_powersetCard, Fintype.card_fin, smul_eq_mul]
      rw [mul_comm]
    simp_rw [hinner]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ i * Nat.choose n i)]
  let e : { u // u ∈ truncBallFinset v t } ≃ T :=
    { toFun := fun ⟨u, hu⟩ ↦
        let h := (mem_truncBallFinset.mp hu)
        let hle := (truncDist_le_iff_of_le ht u v).mp h.2
        let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ u j ≠ v j
        have hscard : s.card ≤ t := by
          simpa [s, intL1Dist_eq_card_filter_ne hle.1] using hle.2
        ⟨⟨s.card, Nat.lt_succ_of_le hscard⟩,
          ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩,
          fun j ↦ decide (v j.1 < u j.1)⟩
      invFun := fun ⟨i, ⟨s, hs⟩, σ⟩ ↦
        let u : Fin n → ℤ := fun j ↦
          v j + if h : j ∈ s then (if σ ⟨j, h⟩ then 1 else -1) else 0
        have hinf : Combinatorics.Grid.intLInfDist u v ≤ 1 := by
          rw [Combinatorics.Grid.intLInfDist_le_iff]
          intro j
          by_cases hj : j ∈ s
          · cases hσ : σ ⟨j, hj⟩ <;> simp [u, hj, hσ]
          · simp [u, hj]
        have hl1 : Combinatorics.Grid.intL1Dist u v ≤ t := by
          have hcard_eq : (Finset.univ.filter fun j : Fin n ↦ u j ≠ v j) = s := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, u]
            by_cases hj : j ∈ s
            · cases hσ : σ ⟨j, hj⟩ <;> simp [hj, hσ]
            · simp [hj]
          rw [intL1Dist_eq_card_filter_ne hinf, hcard_eq, (Finset.mem_powersetCard.mp hs).2]
          exact Nat.le_of_lt_succ i.isLt
        ⟨u, mem_truncBallFinset.mpr ⟨Combinatorics.Grid.intLInfDist_comm u v ▸ hinf,
          (truncDist_le_iff_of_le ht u v).mpr ⟨hinf, hl1⟩⟩⟩
      left_inv := fun ⟨u, hu⟩ ↦ by
        apply Subtype.ext
        ext j
        have h := mem_truncBallFinset.mp hu
        have hinf : Combinatorics.Grid.intLInfDist u v ≤ 1 :=
          Combinatorics.Grid.intLInfDist_comm v u ▸ h.1
        have hjabs : (u j - v j).natAbs ≤ 1 :=
          (Combinatorics.Grid.intLInfDist_le_iff.mp hinf) j
        by_cases hj : u j = v j
        · simp [hj]
        · have hjmem : j ∈ Finset.univ.filter (fun k : Fin n ↦ u k ≠ v k) := by
            simp [hj]
          simp only [hjmem, ↓reduceDIte]
          by_cases hlt : v j < u j <;> simp [hlt] <;> omega
      right_inv := fun ⟨i, ⟨s, hs⟩, σ⟩ ↦ by
        let u : Fin n → ℤ := fun j ↦
          v j + if h : j ∈ s then (if σ ⟨j, h⟩ then 1 else -1) else 0
        have hfilt : (Finset.univ.filter fun j : Fin n ↦ u j ≠ v j) = s := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, u]
          by_cases hj : j ∈ s
          · cases hσ : σ ⟨j, hj⟩ <;> simp [hj, hσ]
          · simp [hj]
        have hcard_eq : (Finset.univ.filter fun j : Fin n ↦ u j ≠ v j).card = i.1 := by
          rw [hfilt, (Finset.mem_powersetCard.mp hs).2]
        refine sigma_powerset_ext (Fin.ext hcard_eq) hfilt fun j h₁ h₂ ↦ ?_
        dsimp only [u]
        cases hσ : σ ⟨j, h₂⟩ <;> simp [h₂, hσ] }
  simpa [Fintype.card_coe] using (Fintype.card_congr e).trans hcardT

/-- Cardinality of a truncated $t$-sphere around a singleton `{v}` in $\mathbb{Z}^n$ for
$0 \le t \le n$: `Nat.card` form. -/
theorem card_truncBall_singleton {n t : ℕ} (ht : t ≤ n) (v : Fin n → ℤ) :
    Nat.card (truncSphere ({v} : Set (Fin n → ℤ)) t) =
      ∑ i ∈ Finset.range (t + 1), 2 ^ i * Nat.choose n i := by
  rw [← coe_truncBallFinset_of_le ht v, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    card_truncBallFinset ht v]

/-- Cardinality of a truncated $t$-sphere around a singleton `{v}` in $\mathbb{Z}^n$ for
$0 \le t \le n$: `Set.ncard` form. -/
theorem ncard_truncBall_singleton {n t : ℕ} (ht : t ≤ n) (v : Fin n → ℤ) :
    (truncSphere ({v} : Set (Fin n → ℤ)) t).ncard =
      ∑ i ∈ Finset.range (t + 1), 2 ^ i * Nat.choose n i := by
  rw [← Nat.card_coe_set_eq, card_truncBall_singleton ht v]

end BallCardinality

/-! ### 3. Induced Components, PDS, PTMC, and Lattice Predicates -/

section PTMCPredicates

/-- The vertex set in `V` underlying a connected component `C` of the induced subgraph `G[S]`. -/
def inducedCompVerts {V : Type*} {G : SimpleGraph V} (S : Set V)
    (C : (G.induce S).ConnectedComponent) : Set V :=
  Subtype.val '' C.supp

/-- Definitional unfolding of `inducedCompVerts`. -/
lemma inducedCompVerts_def {V : Type*} {G : SimpleGraph V} (S : Set V)
    (C : (G.induce S).ConnectedComponent) :
    inducedCompVerts S C = Subtype.val '' C.supp := rfl

/-- Membership characterization for `inducedCompVerts`. -/
@[simp, grind =]
lemma mem_inducedCompVerts {V : Type*} {G : SimpleGraph V} {S : Set V}
    {C : (G.induce S).ConnectedComponent} {v : V} :
    v ∈ inducedCompVerts S C ↔
      ∃ hv : v ∈ S, (G.induce S).connectedComponentMk ⟨v, hv⟩ = C := by
  simp only [inducedCompVerts, Set.mem_image, SimpleGraph.ConnectedComponent.mem_supp_iff,
    Subtype.exists]
  exact ⟨fun ⟨w, hw, hC, hEq⟩ ↦ ⟨hEq ▸ hw, by subst hEq; exact hC⟩,
    fun ⟨hv, hC⟩ ↦ ⟨v, hv, hC, rfl⟩⟩

/-- Every vertex in an induced connected component lies in `S`. -/
lemma inducedCompVerts_subset {V : Type*} {G : SimpleGraph V} (S : Set V)
    (C : (G.induce S).ConnectedComponent) : inducedCompVerts S C ⊆ S := by
  intro v hv
  exact (mem_inducedCompVerts.mp hv).1

/-- Every induced connected component has a nonempty vertex set. -/
lemma inducedCompVerts_nonempty {V : Type*} {G : SimpleGraph V} (S : Set V)
    (C : (G.induce S).ConnectedComponent) : (inducedCompVerts S C).Nonempty := by
  obtain ⟨⟨v, hv⟩, hmem⟩ := C.nonempty_supp
  exact ⟨v, mem_inducedCompVerts.mpr ⟨hv, (C.mem_supp_iff ⟨v, hv⟩).mp hmem⟩⟩

/-- Distinct connected components of `G[S]` have disjoint vertex sets. -/
lemma pairwiseDisjoint_inducedCompVerts {V : Type*} {G : SimpleGraph V} (S : Set V) :
    Set.PairwiseDisjoint Set.univ (inducedCompVerts (G := G) S) := by
  intro C₁ _ C₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨hvS₁, hC₁⟩ := mem_inducedCompVerts.mp hv₁
  obtain ⟨hvS₂, hC₂⟩ := mem_inducedCompVerts.mp hv₂
  exact hne (hC₁.symm.trans hC₂)

/-- The union of all connected components of `G[S]` equals `S`. -/
lemma iUnion_inducedCompVerts {V : Type*} {G : SimpleGraph V} (S : Set V) :
    (⋃ C : (G.induce S).ConnectedComponent, inducedCompVerts S C) = S := by
  ext v
  simp only [Set.mem_iUnion, mem_inducedCompVerts]
  exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨_, hv, rfl⟩⟩

/-- Vertices in distinct connected components of `G[S]` cannot be adjacent in `G`. -/
lemma not_adj_inducedCompVerts_of_ne {V : Type*} {G : SimpleGraph V} {S : Set V}
    {C₁ C₂ : (G.induce S).ConnectedComponent} (hne : C₁ ≠ C₂) {u v : V}
    (hu : u ∈ inducedCompVerts S C₁) (hv : v ∈ inducedCompVerts S C₂) :
    ¬ G.Adj u v := by
  intro hadj
  obtain ⟨huS, huC⟩ := mem_inducedCompVerts.mp hu
  obtain ⟨hvS, hvC⟩ := mem_inducedCompVerts.mp hv
  have hadj' : (G.induce S).Adj ⟨u, huS⟩ ⟨v, hvS⟩ := hadj
  exact hne (huC.symm.trans
    ((SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj').trans hvC))

/-- A subset $S \subseteq V$ is a perfect dominating set (PDS) of $G$ if every vertex outside $S$
is adjacent to a unique vertex in $S$. -/
def IsPDS {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ v ∉ S, ∃! s : V, s ∈ S ∧ G.Adj v s

/-- Definitional unfolding of `IsPDS`. -/
lemma isPDS_def {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsPDS G S = (∀ v ∉ S, ∃! s : V, s ∈ S ∧ G.Adj v s) := rfl

/-- Characterization of `IsPDS`. -/
@[simp, grind =]
lemma isPDS_iff {V : Type*} (G : SimpleGraph V) (S : Set V) :
    IsPDS G S ↔ ∀ v ∉ S, ∃! s : V, s ∈ S ∧ G.Adj v s := Iff.rfl

/-- An isolated PDS (independent PDS) of `G` is precisely a perfect code of `G`. -/
theorem isIsolatedPDS_iff_isPerfectCode {V : Type*} (G : SimpleGraph V) (S : Set V) :
    G.IsIndepSet S ∧ IsPDS G S ↔ G.IsPerfectCode S := by
  rw [SimpleGraph.isPerfectCode_iff, isPDS_iff]

/-- A subset $S \subseteq \mathbb{Z}^n$ is a $\kappa$-perfect truncated-metric code
($\kappa$-PTMC) if there exists a positive translation-invariant radius map $\kappa$ on
connected components of $[S]$ such that every $u \in \mathbb{Z}^n$ has a unique $\rho$-closest
vertex in $S$ and belongs to the $\kappa$-truncated sphere of a unique component of $[S]$. -/
def IsKappaPTMC (n : ℕ) (S : Set (Fin n → ℤ)) : Prop :=
  ∃ κ : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent → ℕ,
    (∀ C, 0 < κ C) ∧
    (∀ C₁ C₂ (z : Fin n → ℤ),
      (· + z) '' inducedCompVerts S C₁ = inducedCompVerts S C₂ → κ C₁ = κ C₂) ∧
    (∀ u : Fin n → ℤ,
      ∃! s : Fin n → ℤ, s ∈ S ∧ ∀ s' ∈ S, truncDist u s ≤ truncDist u s') ∧
    (∀ u : Fin n → ℤ,
      ∃! C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
        u ∈ truncSphere (inducedCompVerts S C) (κ C))

/-- Definitional unfolding of `IsKappaPTMC`. -/
lemma isKappaPTMC_def (n : ℕ) (S : Set (Fin n → ℤ)) :
    IsKappaPTMC n S =
      (∃ κ : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent → ℕ,
        (∀ C, 0 < κ C) ∧
        (∀ C₁ C₂ (z : Fin n → ℤ),
          (· + z) '' inducedCompVerts S C₁ = inducedCompVerts S C₂ → κ C₁ = κ C₂) ∧
        (∀ u : Fin n → ℤ,
          ∃! s : Fin n → ℤ, s ∈ S ∧ ∀ s' ∈ S, truncDist u s ≤ truncDist u s') ∧
        (∀ u : Fin n → ℤ,
          ∃! C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
            u ∈ truncSphere (inducedCompVerts S C) (κ C))) := rfl

/-- A subset $S \subseteq \mathbb{Z}^n$ is a $t$-perfect truncated-metric code ($t$-PTMC) for
$t > 0$ if every $u \in \mathbb{Z}^n$ has a unique $\rho$-closest vertex in $S$ and lies in the
truncated $t$-sphere of a unique connected component of $[S]$. -/
def IsTPTMC (n t : ℕ) (S : Set (Fin n → ℤ)) : Prop :=
  0 < t ∧
  (∀ u : Fin n → ℤ,
    ∃! s : Fin n → ℤ, s ∈ S ∧ ∀ s' ∈ S, truncDist u s ≤ truncDist u s') ∧
  (∀ u : Fin n → ℤ,
    ∃! C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
      u ∈ truncSphere (inducedCompVerts S C) t)

/-- Definitional unfolding of `IsTPTMC`. -/
lemma isTPTMC_def (n t : ℕ) (S : Set (Fin n → ℤ)) :
    IsTPTMC n t S =
      (0 < t ∧
      (∀ u : Fin n → ℤ,
        ∃! s : Fin n → ℤ, s ∈ S ∧ ∀ s' ∈ S, truncDist u s ≤ truncDist u s') ∧
      (∀ u : Fin n → ℤ,
        ∃! C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
          u ∈ truncSphere (inducedCompVerts S C) t)) := rfl

/-- The radius $t$ of a $t$-PTMC is positive. -/
lemma IsTPTMC.pos {n t : ℕ} {S : Set (Fin n → ℤ)} (h : IsTPTMC n t S) : 0 < t := h.1

/-- Every vertex in $\mathbb{Z}^n$ has a unique $\rho$-closest vertex in a $t$-PTMC. -/
lemma IsTPTMC.existsUnique_closest {n t : ℕ} {S : Set (Fin n → ℤ)} (h : IsTPTMC n t S)
    (u : Fin n → ℤ) :
    ∃! s : Fin n → ℤ, s ∈ S ∧ ∀ s' ∈ S, truncDist u s ≤ truncDist u s' :=
  h.2.1 u

/-- Every vertex in $\mathbb{Z}^n$ lies in the truncated $t$-sphere of a unique component of
`[S]`. -/
lemma IsTPTMC.existsUnique_comp {n t : ℕ} {S : Set (Fin n → ℤ)} (h : IsTPTMC n t S)
    (u : Fin n → ℤ) :
    ∃! C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
      u ∈ truncSphere (inducedCompVerts S C) t :=
  h.2.2 u

/-- Every $t$-PTMC is a $\kappa$-PTMC with constant radius map $\kappa \equiv t$. -/
theorem IsTPTMC.isKappaPTMC {n t : ℕ} {S : Set (Fin n → ℤ)} (h : IsTPTMC n t S) :
    IsKappaPTMC n S :=
  ⟨fun _ ↦ t, fun _ ↦ h.pos, fun _ _ _ _ ↦ rfl, h.2.1, h.2.2⟩

/-- On $\Lambda_n$, $1$-PTMCs coincide with perfect dominating sets (PDSs). -/
theorem isTPTMC_one_iff_isPDS {n : ℕ} (S : Set (Fin n → ℤ)) :
    IsTPTMC n 1 S ↔ IsPDS (SimpleGraph.intLatticeGraph n) S := by
  constructor
  · intro hS v hv
    obtain ⟨s, ⟨hsS, hsmin⟩, hsuniq⟩ := hS.existsUnique_closest v
    obtain ⟨C, hCv, -⟩ := hS.existsUnique_comp v
    obtain ⟨s₀, hs₀C, hs₀d⟩ := mem_truncSphere.mp hCv
    have hs₀S : s₀ ∈ S := inducedCompVerts_subset S C hs₀C
    have hd1 : truncDist v s ≤ 1 := (hsmin s₀ hs₀S).trans hs₀d
    have hne : v ≠ s := fun hEq ↦ hv (hEq ▸ hsS)
    have hne0 : truncDist v s ≠ 0 := mt truncDist_eq_zero_iff.mp hne
    have hdeq : truncDist v s = 1 := by omega
    refine ⟨s, ⟨hsS, (truncDist_eq_one_iff_adj v s).mp hdeq⟩, fun s' ⟨hs'S, hadj'⟩ ↦ ?_⟩
    refine hsuniq s' ⟨hs'S, fun s'' hs''S ↦ ?_⟩
    have h1 : truncDist v s' = 1 := (truncDist_eq_one_iff_adj v s').mpr hadj'
    have hne'' : v ≠ s'' := fun hEq ↦ hv (hEq ▸ hs''S)
    have h0'' : truncDist v s'' ≠ 0 := mt truncDist_eq_zero_iff.mp hne''
    omega
  · intro hPDS
    refine ⟨Nat.one_pos, fun u ↦ ?_, fun u ↦ ?_⟩
    · by_cases hu : u ∈ S
      · refine ⟨u, ⟨hu, fun s' _ ↦ by simp⟩, fun s ⟨_, hs⟩ ↦ ?_⟩
        have h0 : truncDist u s = 0 := by simpa using hs u hu
        exact (truncDist_eq_zero_iff.mp h0).symm
      · obtain ⟨s, ⟨hsS, hadj⟩, hsuniq⟩ := hPDS u hu
        have hd1 : truncDist u s = 1 := (truncDist_eq_one_iff_adj u s).mpr hadj
        refine ⟨s, ⟨hsS, fun s' hs'S ↦ ?_⟩, fun s' ⟨hs'S, hs'min⟩ ↦ ?_⟩
        · have hne' : u ≠ s' := fun hEq ↦ hu (hEq ▸ hs'S)
          have h0' : truncDist u s' ≠ 0 := mt truncDist_eq_zero_iff.mp hne'
          omega
        · have hle1 : truncDist u s' ≤ 1 := hd1 ▸ hs'min s hsS
          have hne' : u ≠ s' := fun hEq ↦ hu (hEq ▸ hs'S)
          have h0' : truncDist u s' ≠ 0 := mt truncDist_eq_zero_iff.mp hne'
          exact hsuniq s' ⟨hs'S, (truncDist_eq_one_iff_adj u s').mp (by omega)⟩
    · by_cases hu : u ∈ S
      · let C₀ := ((SimpleGraph.intLatticeGraph n).induce S).connectedComponentMk ⟨u, hu⟩
        refine ⟨C₀, mem_truncSphere.mpr ⟨u, mem_inducedCompVerts.mpr ⟨hu, rfl⟩, by simp⟩,
          fun C hC ↦ ?_⟩
        obtain ⟨s, hsC, hsd⟩ := mem_truncSphere.mp hC
        obtain ⟨hsS, hsComp⟩ := mem_inducedCompVerts.mp hsC
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsd with h0 | h1
        · have heq : u = s := truncDist_eq_zero_iff.mp h0
          subst heq
          exact hsComp.symm
        · have hadj : (SimpleGraph.intLatticeGraph n).Adj u s :=
            (truncDist_eq_one_iff_adj u s).mp h1
          have hadjS : ((SimpleGraph.intLatticeGraph n).induce S).Adj ⟨u, hu⟩ ⟨s, hsS⟩ := hadj
          exact hsComp.symm.trans
            (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadjS).symm
      · obtain ⟨s, ⟨hsS, hadj⟩, hsuniq⟩ := hPDS u hu
        let C₀ := ((SimpleGraph.intLatticeGraph n).induce S).connectedComponentMk ⟨s, hsS⟩
        refine ⟨C₀, mem_truncSphere.mpr ⟨s, mem_inducedCompVerts.mpr ⟨hsS, rfl⟩,
          ((truncDist_eq_one_iff_adj u s).mpr hadj).le⟩, fun C hC ↦ ?_⟩
        obtain ⟨s', hs'C, hs'd⟩ := mem_truncSphere.mp hC
        obtain ⟨hs'S, hs'Comp⟩ := mem_inducedCompVerts.mp hs'C
        have hne' : u ≠ s' := fun hEq ↦ hu (hEq ▸ hs'S)
        have h0' : truncDist u s' ≠ 0 := mt truncDist_eq_zero_iff.mp hne'
        have h1' : truncDist u s' = 1 := by omega
        have heq : s' = s := hsuniq s' ⟨hs'S, (truncDist_eq_one_iff_adj u s').mp h1'⟩
        subst heq
        exact hs'Comp.symm

/-- A subset $T \subseteq \mathbb{Z}^n$ is a fundamental region (FR) of a subgroup
$L \le \mathbb{Z}^n$ if $T$ contains a unique representative of every coset modulo $L$. -/
def IsFundamentalRegion {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) (T : Set (Fin n → ℤ)) : Prop :=
  ∀ v : Fin n → ℤ, ∃! t : Fin n → ℤ, t ∈ T ∧ v - t ∈ L

/-- Definitional unfolding of `IsFundamentalRegion`. -/
lemma isFundamentalRegion_def {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) (T : Set (Fin n → ℤ)) :
    IsFundamentalRegion L T = (∀ v : Fin n → ℤ, ∃! t : Fin n → ℤ, t ∈ T ∧ v - t ∈ L) := rfl

/-- Characterization of `IsFundamentalRegion`. -/
@[simp, grind =]
lemma isFundamentalRegion_iff {n : ℕ} (L : AddSubgroup (Fin n → ℤ)) (T : Set (Fin n → ℤ)) :
    IsFundamentalRegion L T ↔ ∀ v : Fin n → ℤ, ∃! t : Fin n → ℤ, t ∈ T ∧ v - t ∈ L :=
  Iff.rfl

/-- A subset $S \subseteq \mathbb{Z}^n$ is a lattice $t$-PTMC$[H]$ if it is a $t$-PTMC, $H$ is
finite, every component of $[S]$ is a translate of $H$, and there exists a finite-index subgroup
$L \le \mathbb{Z}^n$ whose translates of a base component of $[S]$ are precisely the components
of $[S]$. -/
def IsLatticeTPTMC (n t : ℕ) (H S : Set (Fin n → ℤ)) : Prop :=
  IsTPTMC n t S ∧
  H.Finite ∧
  (∀ C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
    ∃ z : Fin n → ℤ, inducedCompVerts S C = (· + z) '' H) ∧
  ∃ (L : AddSubgroup (Fin n → ℤ))
    (C₀ : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent),
    L.FiniteIndex ∧
    (∀ C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
      ∃ z ∈ L, inducedCompVerts S C = (· + z) '' inducedCompVerts S C₀) ∧
    (∀ z ∈ L, ∃ C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
      inducedCompVerts S C = (· + z) '' inducedCompVerts S C₀)

/-- Definitional unfolding of `IsLatticeTPTMC`. -/
lemma isLatticeTPTMC_def (n t : ℕ) (H S : Set (Fin n → ℤ)) :
    IsLatticeTPTMC n t H S =
      (IsTPTMC n t S ∧
      H.Finite ∧
      (∀ C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
        ∃ z : Fin n → ℤ, inducedCompVerts S C = (· + z) '' H) ∧
      ∃ (L : AddSubgroup (Fin n → ℤ))
        (C₀ : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent),
        L.FiniteIndex ∧
        (∀ C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
          ∃ z ∈ L, inducedCompVerts S C = (· + z) '' inducedCompVerts S C₀) ∧
        (∀ z ∈ L, ∃ C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
          inducedCompVerts S C = (· + z) '' inducedCompVerts S C₀)) := rfl

/-- A subset $S \subseteq \mathbb{Z}^n$ is a $(t_0, t_1)$-PTMC$[H_0, H_1]$ with
$t_0, t_1 \in \{1, \dots, n\}$ if every connected component of $[S]$ is a translate of $H_0$ or
$H_1$, and every $v \in \mathbb{Z}^n$ belongs to the truncated $t_i$-sphere of a unique pair
$(i, C)$ where $C$ is a translate of $H_i$ and has a unique $\rho$-closest vertex in $C$. -/
def IsTwoRadiiPTMC (n t₀ t₁ : ℕ) (H₀ H₁ S : Set (Fin n → ℤ)) : Prop :=
  1 ≤ t₀ ∧ t₀ ≤ n ∧ 1 ≤ t₁ ∧ t₁ ≤ n ∧
  (∀ C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
    ∃ (i : Fin 2) (z : Fin n → ℤ),
      inducedCompVerts S C = (· + z) '' (if i = 0 then H₀ else H₁)) ∧
  ∀ v : Fin n → ℤ,
    (∃! p : Fin 2 × ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
      (∃ z : Fin n → ℤ,
        inducedCompVerts S p.2 = (· + z) '' (if p.1 = 0 then H₀ else H₁)) ∧
      v ∈ truncSphere (inducedCompVerts S p.2) (if p.1 = 0 then t₀ else t₁)) ∧
    (∀ p : Fin 2 × ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
      (∃ z : Fin n → ℤ,
        inducedCompVerts S p.2 = (· + z) '' (if p.1 = 0 then H₀ else H₁)) →
      v ∈ truncSphere (inducedCompVerts S p.2) (if p.1 = 0 then t₀ else t₁) →
      ∃! w : Fin n → ℤ, w ∈ inducedCompVerts S p.2 ∧
        ∀ w' ∈ inducedCompVerts S p.2, truncDist v w ≤ truncDist v w')

/-- Definitional unfolding of `IsTwoRadiiPTMC`. -/
lemma isTwoRadiiPTMC_def (n t₀ t₁ : ℕ) (H₀ H₁ S : Set (Fin n → ℤ)) :
    IsTwoRadiiPTMC n t₀ t₁ H₀ H₁ S =
      (1 ≤ t₀ ∧ t₀ ≤ n ∧ 1 ≤ t₁ ∧ t₁ ≤ n ∧
      (∀ C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
        ∃ (i : Fin 2) (z : Fin n → ℤ),
          inducedCompVerts S C = (· + z) '' (if i = 0 then H₀ else H₁)) ∧
      ∀ v : Fin n → ℤ,
        (∃! p : Fin 2 × ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
          (∃ z : Fin n → ℤ,
            inducedCompVerts S p.2 = (· + z) '' (if p.1 = 0 then H₀ else H₁)) ∧
          v ∈ truncSphere (inducedCompVerts S p.2) (if p.1 = 0 then t₀ else t₁)) ∧
        (∀ p : Fin 2 × ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
          (∃ z : Fin n → ℤ,
            inducedCompVerts S p.2 = (· + z) '' (if p.1 = 0 then H₀ else H₁)) →
          v ∈ truncSphere (inducedCompVerts S p.2) (if p.1 = 0 then t₀ else t₁) →
          ∃! w : Fin n → ℤ, w ∈ inducedCompVerts S p.2 ∧
            ∀ w' ∈ inducedCompVerts S p.2, truncDist v w ≤ truncDist v w')) := rfl

/-- A subset $H \subseteq \mathbb{Z}^n$ is an $r$-box if it is a finite product of integer
intervals $\prod_{i} [a_i, b_i]$ with $a_i \le b_i$ and strictly positive length $a_i < b_i$ in
exactly $r$ coordinates. -/
def IsRBox (n r : ℕ) (H : Set (Fin n → ℤ)) : Prop :=
  ∃ a b : Fin n → ℤ,
    (∀ i : Fin n, a i ≤ b i) ∧
    (Finset.univ.filter fun i : Fin n ↦ a i < b i).card = r ∧
    H = Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)

/-- Definitional unfolding of `IsRBox`. -/
lemma isRBox_def (n r : ℕ) (H : Set (Fin n → ℤ)) :
    IsRBox n r H =
      (∃ a b : Fin n → ℤ,
        (∀ i : Fin n, a i ≤ b i) ∧
        (Finset.univ.filter fun i : Fin n ↦ a i < b i).card = r ∧
        H = Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)) := rfl

/-- Predicate stating that no lattice $t$-PTMC exists in $\Lambda_n$ for $1 < t < n$. -/
def NoLatticeTPTMCConjecture : Prop :=
  ∀ (n t : ℕ) (H S : Set (Fin n → ℤ)), 1 < t → t < n → ¬ IsLatticeTPTMC n t H S

/-- Definitional unfolding of `NoLatticeTPTMCConjecture`. -/
lemma noLatticeTPTMCConjecture_def :
    NoLatticeTPTMCConjecture =
      (∀ (n t : ℕ) (H S : Set (Fin n → ℤ)),
        1 < t → t < n → ¬ IsLatticeTPTMC n t H S) := rfl

/-- Predicate asking whether for every $0 < r < n$, there exists a lattice $t$-PTMC in $\Lambda_n$
whose induced components are $r$-boxes. -/
def LatticeRBoxProblem : Prop :=
  ∀ n r : ℕ, 0 < r → r < n → ∃ t H S, IsLatticeTPTMC n t H S ∧ IsRBox n r H

/-- Definitional unfolding of `LatticeRBoxProblem`. -/
lemma latticeRBoxProblem_def :
    LatticeRBoxProblem =
      (∀ n r : ℕ, 0 < r → r < n → ∃ t H S, IsLatticeTPTMC n t H S ∧ IsRBox n r H) := rfl

end PTMCPredicates

/-! ### 4. Box Structure of Components and Unbounded Counterexample -/

section BoxTheoremAndCounterexample

/-- Any lattice vertex adjacent in $\Lambda_n$ to two distinct vertices of a $t$-PTMC $S$
must itself belong to $S$. -/
theorem IsTPTMC.mem_of_adj_two {n t : ℕ} {S : Set (Fin n → ℤ)} (hS : IsTPTMC n t S)
    {u v₁ v₂ : Fin n → ℤ} (hv₁ : v₁ ∈ S) (hv₂ : v₂ ∈ S) (hne : v₁ ≠ v₂)
    (h₁ : (SimpleGraph.intLatticeGraph n).Adj u v₁)
    (h₂ : (SimpleGraph.intLatticeGraph n).Adj u v₂) : u ∈ S := by
  by_contra hu
  obtain ⟨s, -, hsuniq⟩ := hS.existsUnique_closest u
  have hmin (v : Fin n → ℤ) (hadj : (SimpleGraph.intLatticeGraph n).Adj u v) :
      ∀ s' ∈ S, truncDist u v ≤ truncDist u s' := by
    intro s' hs'
    have h1 : truncDist u v = 1 := (truncDist_eq_one_iff_adj u v).mpr hadj
    have hne' : u ≠ s' := fun hEq ↦ hu (hEq ▸ hs')
    have h0 : truncDist u s' ≠ 0 := mt truncDist_eq_zero_iff.mp hne'
    omega
  exact hne ((hsuniq v₁ ⟨hv₁, hmin v₁ h₁⟩).trans (hsuniq v₂ ⟨hv₂, hmin v₂ h₂⟩).symm)

/-- L-corner closure for $t$-PTMCs in $\Lambda_n$: if $y + a \in S$ and $y + b \in S$ for
distinct unit-step vectors $a \ne b$ adjacent to $0$, then $y + a + b \in S$. -/
theorem trunc_ptmc_lcorner {n t : ℕ} {S : Set (Fin n → ℤ)} (hS : IsTPTMC n t S)
    {y a b : Fin n → ℤ} (ha : (SimpleGraph.intLatticeGraph n).Adj 0 a)
    (hb : (SimpleGraph.intLatticeGraph n).Adj 0 b) (hne : a ≠ b)
    (hya : y + a ∈ S) (hyb : y + b ∈ S) : y + a + b ∈ S := by
  have ha1 : Combinatorics.Grid.intL1Dist 0 a = 1 :=
    SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one.mp ha
  have hb1 : Combinatorics.Grid.intL1Dist 0 b = 1 :=
    SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hb
  have hadj₁ : (SimpleGraph.intLatticeGraph n).Adj (y + a + b) (y + a) := by
    have hEq : y + a + b - (y + a) = b := by abel
    rw [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one, Combinatorics.Grid.intL1Dist_def,
      hEq]
    simpa [Combinatorics.Grid.intL1Dist_def] using hb1
  have hadj₂ : (SimpleGraph.intLatticeGraph n).Adj (y + a + b) (y + b) := by
    have hEq : y + a + b - (y + b) = a := by abel
    rw [SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one, Combinatorics.Grid.intL1Dist_def,
      hEq]
    simpa [Combinatorics.Grid.intL1Dist_def] using ha1
  have hne' : y + a ≠ y + b := fun h ↦ hne (add_left_cancel h)
  exact hS.mem_of_adj_two hya hyb hne' hadj₁ hadj₂

private lemma mem_inducedCompVerts_of_adj_two {n t : ℕ} {S : Set (Fin n → ℤ)}
    (hS : IsTPTMC n t S) (C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent)
    {u v₁ v₂ : Fin n → ℤ} (hv₁ : v₁ ∈ inducedCompVerts S C)
    (hv₂ : v₂ ∈ inducedCompVerts S C) (hne : v₁ ≠ v₂)
    (h₁ : (SimpleGraph.intLatticeGraph n).Adj u v₁)
    (h₂ : (SimpleGraph.intLatticeGraph n).Adj u v₂) : u ∈ inducedCompVerts S C := by
  obtain ⟨hv₁S, hv₁C⟩ := mem_inducedCompVerts.mp hv₁
  have hv₂S : v₂ ∈ S := inducedCompVerts_subset S C hv₂
  have huS : u ∈ S := hS.mem_of_adj_two hv₁S hv₂S hne h₁ h₂
  have hadjS : ((SimpleGraph.intLatticeGraph n).induce S).Adj ⟨u, huS⟩ ⟨v₁, hv₁S⟩ := h₁
  exact mem_inducedCompVerts.mpr
    ⟨huS, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadjS).trans hv₁C⟩

private lemma mem_inducedCompVerts_face {n t : ℕ} {S : Set (Fin n → ℤ)} (hS : IsTPTMC n t S)
    (C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent)
    {u x v : Fin n → ℤ} (hu : u ∈ inducedCompVerts S C)
    (hih : ∀ w : Fin n → ℤ,
      (∀ k : Fin n, min (x k) (v k) ≤ w k ∧ w k ≤ max (x k) (v k)) →
      w ∈ inducedCompVerts S C)
    {i : Fin n} (heq : ∀ j : Fin n, j ≠ i → u j = x j) (habs : |u i - x i| = 1) :
    ∀ m : ℕ, ∀ w : Fin n → ℤ,
      Combinatorics.Grid.intL1Dist u w = m →
      w i = u i →
      (∀ k : Fin n, min (u k) (v k) ≤ w k ∧ w k ≤ max (u k) (v k)) →
      w ∈ inducedCompVerts S C
  | 0, w, hm, _, _ => by
    have heq' : u = w := Combinatorics.Grid.intL1Dist_eq_zero_iff.mp hm
    subst heq'
    exact hu
  | m + 1, w, hm, hwi, hbox => by
    have hne : u ≠ w := fun hEq ↦ by subst hEq; simp at hm
    obtain ⟨j, hju⟩ : ∃ j : Fin n, u j ≠ w j := by
      by_contra! hall
      exact hne (funext hall)
    have hji : j ≠ i := fun hEq ↦ hju (hEq ▸ hwi.symm)
    let step : ℤ := if u j < w j then -1 else 1
    let w₁ : Fin n → ℤ := w + Combinatorics.Grid.intAxisPoint n j step
    let w₂ : Fin n → ℤ := Function.update w i (x i)
    have hw₁_dist : Combinatorics.Grid.intL1Dist u w₁ = m := by
      have hcast : (Combinatorics.Grid.intL1Dist u w₁ : ℤ) =
          (Combinatorics.Grid.intL1Dist u w : ℤ) - 1 := by
        rw [Combinatorics.Grid.natCast_intL1Dist, Combinatorics.Grid.natCast_intL1Dist,
          ← Finset.add_sum_erase Finset.univ (fun k ↦ |u k - w₁ k|) (Finset.mem_univ j),
          ← Finset.add_sum_erase Finset.univ (fun k ↦ |u k - w k|) (Finset.mem_univ j)]
        have hrest : ∑ k ∈ Finset.univ.erase j, |u k - w₁ k| =
            ∑ k ∈ Finset.univ.erase j, |u k - w k| :=
          Finset.sum_congr rfl fun k hk ↦ by
            simp [w₁, Finset.ne_of_mem_erase hk]
        rw [hrest, show w₁ j = w j + step by simp [w₁]]
        by_cases hlt : u j < w j
        · simp only [step, hlt, ↓reduceIte]
          rw [abs_of_nonpos (by omega), abs_of_neg (by omega)]
          omega
        · simp only [step, hlt, ↓reduceIte]
          rw [abs_of_nonneg (by omega), abs_of_pos (by omega)]
          omega
      omega
    have hw₁_i : w₁ i = u i := by simp [w₁, hji.symm, hwi]
    have hw₁_box : ∀ k : Fin n, min (u k) (v k) ≤ w₁ k ∧ w₁ k ≤ max (u k) (v k) := by
      intro k
      by_cases hk : k = j
      · subst hk
        have hboxk := hbox k
        simp only [w₁, Pi.add_apply, Combinatorics.Grid.intAxisPoint_apply, ↓reduceIte, step]
        split_ifs <;> omega
      · simpa [w₁, hk] using hbox k
    have hw₁_mem : w₁ ∈ inducedCompVerts S C :=
      mem_inducedCompVerts_face hS C hu hih heq habs m w₁ hw₁_dist hw₁_i hw₁_box
    have hw₂_box : ∀ k : Fin n, min (x k) (v k) ≤ w₂ k ∧ w₂ k ≤ max (x k) (v k) := by
      intro k
      by_cases hk : k = i
      · subst hk
        simp only [w₂, Function.update_self]
        exact ⟨min_le_left _ _, le_max_left _ _⟩
      · simpa [w₂, hk, ← heq k hk] using hbox k
    have hw₂_mem : w₂ ∈ inducedCompVerts S C := hih w₂ hw₂_box
    have hadj₁ : (SimpleGraph.intLatticeGraph n).Adj w w₁ := by
      rw [SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord]
      refine ⟨j, fun k hk ↦ by simp [w₁, hk], ?_⟩
      simp only [w₁, Pi.add_apply, Combinatorics.Grid.intAxisPoint_apply, ↓reduceIte, step]
      by_cases hlt : u j < w j
      · simp only [hlt, ↓reduceIte]
        rw [abs_of_pos (by omega)]
        omega
      · simp only [hlt, ↓reduceIte]
        rw [abs_of_neg (by omega)]
        omega
    have hadj₂ : (SimpleGraph.intLatticeGraph n).Adj w w₂ := by
      rw [SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord]
      refine ⟨i, fun k hk ↦ by simp [w₂, hk], ?_⟩
      simp only [w₂, Function.update_self, hwi]
      exact habs
    have hne₁₂ : w₁ ≠ w₂ := by
      intro hEq
      have hjEq := congr_fun hEq j
      simp only [w₁, w₂, Pi.add_apply, Combinatorics.Grid.intAxisPoint_apply, ↓reduceIte,
        Function.update_of_ne hji, step] at hjEq
      split_ifs at hjEq <;> omega
    exact mem_inducedCompVerts_of_adj_two hS C hw₁_mem hw₂_mem hne₁₂ hadj₁ hadj₂

private lemma mem_inducedCompVerts_of_walk {n t : ℕ} {S : Set (Fin n → ℤ)} (hS : IsTPTMC n t S) :
    ∀ {a b : { x : Fin n → ℤ // x ∈ S }},
      ((SimpleGraph.intLatticeGraph n).induce S).Walk a b →
      ∀ (C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent),
      ((SimpleGraph.intLatticeGraph n).induce S).connectedComponentMk a = C →
      ∀ w : Fin n → ℤ,
        (∀ k : Fin n, min (a.1 k) (b.1 k) ≤ w k ∧ w k ≤ max (a.1 k) (b.1 k)) →
        w ∈ inducedCompVerts S C
  | a, _, .nil, C, haC, w, hw => by
    have hEq : w = a.1 := funext fun k ↦ by have := hw k; omega
    subst hEq
    exact mem_inducedCompVerts.mpr ⟨a.2, haC⟩
  | a, b, .cons hadj q, C, haC, w, hbox => by
    rename_i x
    have hxC : ((SimpleGraph.intLatticeGraph n).induce S).connectedComponentMk x = C :=
      (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans haC
    have hih := mem_inducedCompVerts_of_walk hS q C hxC
    have hadj' : (SimpleGraph.intLatticeGraph n).Adj a.1 x.1 := hadj
    obtain ⟨i, heq, habs⟩ :=
      SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord.mp hadj'
    by_cases hxi : min (x.1 i) (b.1 i) ≤ w i ∧ w i ≤ max (x.1 i) (b.1 i)
    · refine hih w fun k ↦ ?_
      by_cases hk : k = i
      · subst hk; exact hxi
      · have hxk := heq k hk
        rw [← hxk]
        exact hbox k
    · have hwi : w i = a.1 i := by
        have hboxi := hbox i
        rcases le_total (x.1 i) (b.1 i) with hxb | hbx
        · simp only [min_eq_left hxb, max_eq_right hxb] at hxi
          rcases le_total (a.1 i) (b.1 i) with hab | hba
          · simp only [min_eq_left hab, max_eq_right hab] at hboxi
            rcases abs_eq zero_le_one |>.mp habs with h1 | h1 <;> omega
          · simp only [min_eq_right hba, max_eq_left hba] at hboxi
            rcases abs_eq zero_le_one |>.mp habs with h1 | h1 <;> omega
        · simp only [min_eq_right hbx, max_eq_left hbx] at hxi
          rcases le_total (a.1 i) (b.1 i) with hab | hba
          · simp only [min_eq_left hab, max_eq_right hab] at hboxi
            rcases abs_eq zero_le_one |>.mp habs with h1 | h1 <;> omega
          · simp only [min_eq_right hba, max_eq_left hba] at hboxi
            rcases abs_eq zero_le_one |>.mp habs with h1 | h1 <;> omega
      exact mem_inducedCompVerts_face hS C (mem_inducedCompVerts.mpr ⟨a.2, haC⟩) hih heq habs
        (Combinatorics.Grid.intL1Dist a.1 w) w rfl hwi hbox

/-- Box convexity inside any connected component of $[S]$ for a $t$-PTMC $S$: if $u$ and $v$ lie
in the same component $C$, then every lattice point $w$ coordinatewise between $u$ and $v$ also
lies in $C$. -/
theorem IsTPTMC.mem_inducedCompVerts_of_between {n t : ℕ} {S : Set (Fin n → ℤ)}
    (hS : IsTPTMC n t S) (C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent)
    {u v w : Fin n → ℤ} (hu : u ∈ inducedCompVerts S C) (hv : v ∈ inducedCompVerts S C)
    (hw : ∀ i : Fin n, min (u i) (v i) ≤ w i ∧ w i ≤ max (u i) (v i)) :
    w ∈ inducedCompVerts S C := by
  obtain ⟨huS, huC⟩ := mem_inducedCompVerts.mp hu
  obtain ⟨hvS, hvC⟩ := mem_inducedCompVerts.mp hv
  have hreach : ((SimpleGraph.intLatticeGraph n).induce S).Reachable ⟨u, huS⟩ ⟨v, hvS⟩ :=
    SimpleGraph.ConnectedComponent.exact (huC.trans hvC.symm)
  obtain ⟨p⟩ := hreach
  exact mem_inducedCompVerts_of_walk hS p C huC w hw

private lemma prefix_match_mem_inducedCompVerts {n t : ℕ} {S : Set (Fin n → ℤ)}
    (hS : IsTPTMC n t S) (C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent)
    {w : Fin n → ℤ}
    (hw : ∀ i : Fin n, ∃ v ∈ inducedCompVerts S C, v i = w i) :
    ∀ k ≤ n, ∃ u ∈ inducedCompVerts S C, ∀ i : Fin n, i.1 < k → u i = w i
  | 0, _ => by
    obtain ⟨u₀, hu₀⟩ := inducedCompVerts_nonempty (G := SimpleGraph.intLatticeGraph n) S C
    exact ⟨u₀, hu₀, fun i hi ↦ by omega⟩
  | k + 1, hk => by
    obtain ⟨u, huC, humatch⟩ := prefix_match_mem_inducedCompVerts hS C hw k (Nat.le_of_succ_le hk)
    let idx : Fin n := ⟨k, hk⟩
    obtain ⟨v, hvC, hveq⟩ := hw idx
    let u' : Fin n → ℤ := Function.update u idx (w idx)
    have hu'C : u' ∈ inducedCompVerts S C := by
      refine hS.mem_inducedCompVerts_of_between C huC hvC fun j ↦ ?_
      by_cases hj : j = idx
      · subst hj
        simp only [u', Function.update_self, ← hveq]
        exact ⟨min_le_right _ _, le_max_right _ _⟩
      · simp only [u', Function.update_of_ne hj]
        exact ⟨min_le_left _ _, le_max_left _ _⟩
    refine ⟨u', hu'C, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · have hne : i ≠ idx := fun h ↦ by subst h; simp [idx] at hlt
      simpa [u', Function.update_of_ne hne] using humatch i hlt
    · have hieq : i = idx := Fin.ext heq
      subst hieq
      simp [u']

/-- Unconditional product-of-intervals structure of every connected component of $[S]$ for a
$t$-PTMC $S$ in $\Lambda_n$: the vertex set of $C$ equals the Cartesian product of its coordinate
projections, each of which is order-connected. -/
theorem inducedCompVerts_eq_pi_interval {n t : ℕ} {S : Set (Fin n → ℤ)} (hS : IsTPTMC n t S)
    (C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent) :
    inducedCompVerts S C =
      Set.pi Set.univ (fun i : Fin n ↦ { z : ℤ | ∃ v ∈ inducedCompVerts S C, v i = z }) ∧
    ∀ i : Fin n, Set.OrdConnected { z : ℤ | ∃ v ∈ inducedCompVerts S C, v i = z } := by
  constructor
  · ext w
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, true_implies]
    refine ⟨fun hw i ↦ ⟨w, hw, rfl⟩, fun hw ↦ ?_⟩
    obtain ⟨u, huC, humatch⟩ := prefix_match_mem_inducedCompVerts hS C hw n le_rfl
    have heq : u = w := funext fun i ↦ humatch i i.isLt
    exact heq ▸ huC
  · intro i
    rw [Set.ordConnected_iff]
    rintro z₁ ⟨u, huC, rfl⟩ z₂ ⟨v, hvC, rfl⟩ hle z hz
    refine ⟨Function.update u i z, hS.mem_inducedCompVerts_of_between C huC hvC fun k ↦ ?_,
      by simp⟩
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self]
      have hz1 : u k ≤ z := hz.1
      have hz2 : z ≤ v k := hz.2
      omega
    · simp only [Function.update_of_ne hk]
      exact ⟨min_le_left _ _, le_max_left _ _⟩

/-- Repaired box theorem for finite nontrivial components of a $t$-PTMC $S$ in $\Lambda_n$:
any finite nontrivial component $C$ of $[S]$ is an integer coordinate box $\prod_i [a_i, b_i]$
with $a_i \le b_i$ and $a_i < b_i$ for at least one coordinate $i$, and the convex hull in
$\mathbb{R}^n$ of its embedded vertices is the compact parallelotope
$\prod_i [a_i, b_i] \subseteq \mathbb{R}^n$, all $2^n$ of whose extreme corners lie in $C$. -/
theorem convexHull_inducedCompVerts_of_finite {n t : ℕ} {S : Set (Fin n → ℤ)}
    (hS : IsTPTMC n t S) (C : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent)
    (hfin : (inducedCompVerts S C).Finite) (hnontriv : (inducedCompVerts S C).Nontrivial) :
    ∃ a b : Fin n → ℤ,
      (∀ i : Fin n, a i ≤ b i) ∧
      (∃ i : Fin n, a i < b i) ∧
      inducedCompVerts S C = Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)) ∧
      (∀ s : Fin n → Bool, (fun i ↦ if s i then b i else a i) ∈ inducedCompVerts S C) ∧
      convexHull ℝ ((fun v i ↦ (v i : ℝ)) '' inducedCompVerts S C) =
        Set.pi Set.univ fun i ↦ Set.Icc ((a i : ℝ)) ((b i : ℝ)) := by
  obtain ⟨hpi, hord⟩ := inducedCompVerts_eq_pi_interval hS C
  let I : Fin n → Set ℤ := fun i ↦ { z : ℤ | ∃ v ∈ inducedCompVerts S C, v i = z }
  have hIfin : ∀ i : Fin n, (I i).Finite := fun i ↦ by
    have heq : I i = (fun v : Fin n → ℤ ↦ v i) '' inducedCompVerts S C := by
      ext z; simp [I]
    rw [heq]
    exact hfin.image _
  have hIne : ∀ i : Fin n, (I i).Nonempty := fun i ↦ by
    obtain ⟨v₀, hv₀⟩ := inducedCompVerts_nonempty (G := SimpleGraph.intLatticeGraph n) S C
    exact ⟨v₀ i, v₀, hv₀, rfl⟩
  let a : Fin n → ℤ := fun i ↦
    (hIfin i).toFinset.min' ((Set.Finite.toFinset_nonempty _).mpr (hIne i))
  let b : Fin n → ℤ := fun i ↦
    (hIfin i).toFinset.max' ((Set.Finite.toFinset_nonempty _).mpr (hIne i))
  have haI : ∀ i : Fin n, a i ∈ I i := fun i ↦
    (hIfin i).mem_toFinset.mp (Finset.min'_mem _ _)
  have hbI : ∀ i : Fin n, b i ∈ I i := fun i ↦
    (hIfin i).mem_toFinset.mp (Finset.max'_mem _ _)
  have hab : ∀ i : Fin n, a i ≤ b i := fun i ↦
    Finset.min'_le _ _ (Finset.max'_mem _ _)
  have hIcc : ∀ i : Fin n, I i = Set.Icc (a i) (b i) := fun i ↦ by
    ext z
    refine ⟨fun hz ↦ ⟨Finset.min'_le _ _ ((hIfin i).mem_toFinset.mpr hz),
      Finset.le_max' _ _ ((hIfin i).mem_toFinset.mpr hz)⟩, fun hz ↦ ?_⟩
    exact (hord i).out (haI i) (hbI i) hz
  have hbox : inducedCompVerts S C = Set.pi Set.univ (fun i ↦ Set.Icc (a i) (b i)) := by
    rw [hpi]
    ext v
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    refine forall_congr' fun i ↦ ?_
    change v i ∈ I i ↔ a i ≤ v i ∧ v i ≤ b i
    rw [hIcc i, Set.mem_Icc]
  have hstrict : ∃ i : Fin n, a i < b i := by
    obtain ⟨u, hu, v, hv, huv⟩ := hnontriv
    have hex : ∃ i : Fin n, u i ≠ v i := by
      by_contra! hall
      exact huv (funext hall)
    obtain ⟨i, hi⟩ := hex
    have huI : u i ∈ Set.Icc (a i) (b i) := by
      rw [← hIcc i]
      exact ⟨u, hu, rfl⟩
    have hvI : v i ∈ Set.Icc (a i) (b i) := by
      rw [← hIcc i]
      exact ⟨v, hv, rfl⟩
    rw [Set.mem_Icc] at huI hvI
    exact ⟨i, by omega⟩
  have hcorners : ∀ s : Fin n → Bool,
      (fun i ↦ if s i then b i else a i) ∈ inducedCompVerts S C := by
    intro s
    rw [hbox]
    intro i _
    by_cases hsi : s i = true <;> simp [hsi, hab i]
  have hhull : convexHull ℝ ((fun v i ↦ (v i : ℝ)) '' inducedCompVerts S C) =
      Set.pi Set.univ fun i ↦ Set.Icc ((a i : ℝ)) ((b i : ℝ)) := by
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ (convex_pi fun i _ ↦ convex_Icc (a i : ℝ) (b i : ℝ))
      rintro _ ⟨v, hv, rfl⟩ i _
      rw [hbox] at hv
      have hvi := hv i (Set.mem_univ i)
      exact ⟨Int.cast_le.mpr hvi.1, Int.cast_le.mpr hvi.2⟩
    · intro x hx
      let lam : Fin n → Bool → ℝ := fun i bflag ↦
        if a i = b i then (if bflag then 1 else 0)
        else
          let t := (x i - (a i : ℝ)) / ((b i : ℝ) - (a i : ℝ))
          if bflag then t else 1 - t
      have hlam_nonneg : ∀ i bflag, 0 ≤ lam i bflag := by
        intro i bflag
        dsimp only [lam]
        split_ifs with heq hb
        · exact zero_le_one
        · exact le_rfl
        · have hxi := hx i (Set.mem_univ i)
          have hlt : (a i : ℝ) < (b i : ℝ) :=
            Int.cast_lt.mpr (lt_of_le_of_ne (hab i) heq)
          exact div_nonneg (sub_nonneg.mpr hxi.1) (sub_pos.mpr hlt).le
        · have hxi := hx i (Set.mem_univ i)
          have hlt : (a i : ℝ) < (b i : ℝ) :=
            Int.cast_lt.mpr (lt_of_le_of_ne (hab i) heq)
          rw [sub_nonneg, div_le_one (sub_pos.mpr hlt)]
          linarith [hxi.2]
      have hlam_sum : ∀ i : Fin n, (∑ bflag : Bool, lam i bflag) = 1 := by
        intro i
        rw [Fintype.sum_bool]
        by_cases heq : a i = b i <;> simp [lam, heq]
      have hlam_val : ∀ i : Fin n,
          (∑ bflag : Bool, lam i bflag * (if bflag then (b i : ℝ) else (a i : ℝ))) = x i := by
        intro i
        rw [Fintype.sum_bool]
        have hxi := hx i (Set.mem_univ i)
        by_cases heq : a i = b i
        · have hcast : (a i : ℝ) = (b i : ℝ) := by exact_mod_cast heq
          simp only [lam, heq]
          norm_num
          linarith [hxi.1, hxi.2]
        · have hlt : (a i : ℝ) < (b i : ℝ) :=
            Int.cast_lt.mpr (lt_of_le_of_ne (hab i) heq)
          have hne : (b i : ℝ) - (a i : ℝ) ≠ 0 := sub_ne_zero.mpr hlt.ne'
          simp only [lam, heq, ↓reduceIte]
          norm_num
          field_simp [hne]
          ring
      let w : (Fin n → Bool) → ℝ := fun s ↦ ∏ i : Fin n, lam i (s i)
      let cornerR : (Fin n → Bool) → (Fin n → ℝ) := fun s i ↦
        ((if s i then b i else a i : ℤ) : ℝ)
      have hw_nonneg : ∀ s ∈ (Finset.univ : Finset (Fin n → Bool)), 0 ≤ w s :=
        fun s _ ↦ Finset.prod_nonneg fun i _ ↦ hlam_nonneg i (s i)
      have hw_sum : (∑ s : Fin n → Bool, w s) = 1 := by
        calc
          (∑ s : Fin n → Bool, w s)
            = ∏ i : Fin n, ∑ bflag : Bool, lam i bflag := (Fintype.prod_sum _).symm
          _ = ∏ _i : Fin n, 1 := Finset.prod_congr rfl fun i _ ↦ hlam_sum i
          _ = 1 := Finset.prod_const_one
      have hcorner_mem : ∀ s ∈ (Finset.univ : Finset (Fin n → Bool)),
          cornerR s ∈ convexHull ℝ ((fun v i ↦ (v i : ℝ)) '' inducedCompVerts S C) :=
        fun s _ ↦ subset_convexHull ℝ _ ⟨_, hcorners s, rfl⟩
      have hcomb : (∑ s : Fin n → Bool, w s • cornerR s) = x := by
        ext j
        rw [Finset.sum_apply]
        let g : Fin n → Bool → ℝ := fun i bflag ↦
          if i = j then lam j bflag * (if bflag then (b j : ℝ) else (a j : ℝ))
          else lam i bflag
        have hg_prod : ∀ s : Fin n → Bool,
            w s * cornerR s j = ∏ i : Fin n, g i (s i) := by
          intro s
          have hcorner_j : cornerR s j = if s j then (b j : ℝ) else (a j : ℝ) := by
            dsimp only [cornerR]
            by_cases hsj : s j = true <;> simp [hsj]
          dsimp only [w]
          rw [hcorner_j, ← Finset.mul_prod_erase Finset.univ (fun i ↦ lam i (s i))
            (Finset.mem_univ j), ← Finset.mul_prod_erase Finset.univ (fun i ↦ g i (s i))
            (Finset.mem_univ j)]
          have hrest : (∏ i ∈ Finset.univ.erase j, g i (s i)) =
              ∏ i ∈ Finset.univ.erase j, lam i (s i) :=
            Finset.prod_congr rfl fun i hi ↦ by
              simp [g, Finset.ne_of_mem_erase hi]
          rw [hrest]
          simp only [g, ↓reduceIte]
          ring
        have hsum_eq : (∑ s : Fin n → Bool, (w s • cornerR s) j) =
            ∑ s : Fin n → Bool, ∏ i : Fin n, g i (s i) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simpa [Pi.smul_apply, smul_eq_mul] using hg_prod s
        rw [hsum_eq, ← Fintype.prod_sum g,
          ← Finset.mul_prod_erase Finset.univ (fun i ↦ ∑ bflag : Bool, g i bflag)
            (Finset.mem_univ j)]
        have hrest_sum : (∏ i ∈ Finset.univ.erase j, ∑ bflag : Bool, g i bflag) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by
            have hne : i ≠ j := Finset.ne_of_mem_erase hi
            have heq : (∑ bflag : Bool, g i bflag) = ∑ bflag : Bool, lam i bflag :=
              Finset.sum_congr rfl fun bflag _ ↦ by simp [g, hne]
            rw [heq, hlam_sum i]
        have hj_sum : (∑ bflag : Bool, g j bflag) =
            ∑ bflag : Bool, lam j bflag * (if bflag then (b j : ℝ) else (a j : ℝ)) :=
          Finset.sum_congr rfl fun bflag _ ↦ by simp [g]
        rw [hrest_sum, mul_one, hj_sum, hlam_val j]
      rw [← hcomb]
      exact (convex_convexHull ℝ _).sum_mem hw_nonneg hw_sum hcorner_mem
  exact ⟨a, b, hab, hstrict, hbox, hcorners, hhull⟩

/-- Counterexample showing that finiteness of the component cannot be dropped in the box
theorem: for $n = 2$, $t = 1$, and $S = \{v \in \mathbb{Z}^2 \mid 3 \mid v_1\}$, $S$ is a
$1$-PTMC in $\Lambda_2$ having a nontrivial proper connected component $C_0$ whose vertex set is
the unbounded line $\{v \in \mathbb{Z}^2 \mid v_1 = 0\}$, whose real embedding is unbounded and
whose convex hull is not a compact coordinate parallelotope. -/
theorem rain_unbounded_counterexample :
    let S : Set (Fin 2 → ℤ) := { v | (3 : ℤ) ∣ v 1 }
    IsTPTMC 2 1 S ∧
    ∃ C₀ : ((SimpleGraph.intLatticeGraph 2).induce S).ConnectedComponent,
      inducedCompVerts S C₀ = { v : Fin 2 → ℤ | v 1 = 0 } ∧
      (inducedCompVerts S C₀).Nontrivial ∧
      inducedCompVerts S C₀ ≠ S ∧
      ¬ Bornology.IsBounded ((fun v i ↦ (v i : ℝ)) '' inducedCompVerts S C₀) ∧
      ¬ ∃ a b : Fin 2 → ℝ,
        convexHull ℝ ((fun v i ↦ (v i : ℝ)) '' inducedCompVerts S C₀) =
          Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i) := by
  let S : Set (Fin 2 → ℤ) := { v | (3 : ℤ) ∣ v 1 }
  have hPDS : IsPDS (SimpleGraph.intLatticeGraph 2) S := by
    intro v hv
    have hndvd : ¬ (3 : ℤ) ∣ v 1 := hv
    have hmod_cases : v 1 % 3 = 1 ∨ v 1 % 3 = 2 := by
      have h0 : v 1 % 3 ≠ 0 := fun h ↦ hndvd (Int.dvd_of_emod_eq_zero h)
      omega
    rcases hmod_cases with hm1 | hm2
    · let s : Fin 2 → ℤ := ![v 0, v 1 - 1]
      have hsS : s ∈ S := by
        change (3 : ℤ) ∣ v 1 - 1
        omega
      have hadj : (SimpleGraph.intLatticeGraph 2).Adj v s := by
        rw [SimpleGraph.intLatticeGraph_adj, Fin.sum_univ_two]
        simp [s]
      refine ⟨s, ⟨hsS, hadj⟩, fun s' ⟨hs'S, hadj'⟩ ↦ ?_⟩
      have hs'div : (3 : ℤ) ∣ s' 1 := hs'S
      rw [SimpleGraph.intLatticeGraph_adj, Fin.sum_univ_two] at hadj'
      have hdiff0 : |v 0 - s' 0| = 0 ∨ |v 0 - s' 0| = 1 := by
        have h0nn : 0 ≤ |v 0 - s' 0| := abs_nonneg _
        have h1nn : 0 ≤ |v 1 - s' 1| := abs_nonneg _
        omega
      rcases hdiff0 with h0 | h1
      · have h1eq : |v 1 - s' 1| = 1 := by omega
        have hs'0 : s' 0 = v 0 := (sub_eq_zero.mp (abs_eq_zero.mp h0)).symm
        obtain ⟨k, hk⟩ := hs'div
        rcases abs_eq zero_le_one |>.mp h1eq with hv1 | hv1
        · have hs'1 : s' 1 = v 1 - 1 := by omega
          ext i; fin_cases i <;> simp [s, hs'0, hs'1]
        · exfalso; omega
      · have h1eq : |v 1 - s' 1| = 0 := by omega
        have heq1 : v 1 = s' 1 := sub_eq_zero.mp (abs_eq_zero.mp h1eq)
        exact False.elim (hndvd (heq1 ▸ hs'div))
    · let s : Fin 2 → ℤ := ![v 0, v 1 + 1]
      have hsS : s ∈ S := by
        change (3 : ℤ) ∣ v 1 + 1
        omega
      have hadj : (SimpleGraph.intLatticeGraph 2).Adj v s := by
        rw [SimpleGraph.intLatticeGraph_adj, Fin.sum_univ_two]
        simp [s]
      refine ⟨s, ⟨hsS, hadj⟩, fun s' ⟨hs'S, hadj'⟩ ↦ ?_⟩
      have hs'div : (3 : ℤ) ∣ s' 1 := hs'S
      rw [SimpleGraph.intLatticeGraph_adj, Fin.sum_univ_two] at hadj'
      have hdiff0 : |v 0 - s' 0| = 0 ∨ |v 0 - s' 0| = 1 := by
        have h0nn : 0 ≤ |v 0 - s' 0| := abs_nonneg _
        have h1nn : 0 ≤ |v 1 - s' 1| := abs_nonneg _
        omega
      rcases hdiff0 with h0 | h1
      · have h1eq : |v 1 - s' 1| = 1 := by omega
        have hs'0 : s' 0 = v 0 := (sub_eq_zero.mp (abs_eq_zero.mp h0)).symm
        obtain ⟨k, hk⟩ := hs'div
        rcases abs_eq zero_le_one |>.mp h1eq with hv1 | hv1
        · exfalso; omega
        · have hs'1 : s' 1 = v 1 + 1 := by omega
          ext i; fin_cases i <;> simp [s, hs'0, hs'1]
      · have h1eq : |v 1 - s' 1| = 0 := by omega
        have heq1 : v 1 = s' 1 := sub_eq_zero.mp (abs_eq_zero.mp h1eq)
        exact False.elim (hndvd (heq1 ▸ hs'div))
  have hPTMC : IsTPTMC 2 1 S := (isTPTMC_one_iff_isPDS S).mpr hPDS
  have h0S : (0 : Fin 2 → ℤ) ∈ S := by simp [S]
  let C₀ := ((SimpleGraph.intLatticeGraph 2).induce S).connectedComponentMk ⟨0, h0S⟩
  have hwalk_const : ∀ {a b : { x : Fin 2 → ℤ // x ∈ S }},
      ((SimpleGraph.intLatticeGraph 2).induce S).Walk a b → a.1 1 = b.1 1 := by
    intro a b w
    induction w with
    | nil => rfl
    | @cons a x b hadj q ih =>
      obtain ⟨k₁, hk₁⟩ := a.2
      obtain ⟨k₂, hk₂⟩ := x.2
      have hsum : |a.1 0 - x.1 0| + |a.1 1 - x.1 1| = 1 := by
        simpa [SimpleGraph.intLatticeGraph_adj, Fin.sum_univ_two] using hadj
      have h1le : |a.1 1 - x.1 1| ≤ 1 := by
        have h0nn : 0 ≤ |a.1 0 - x.1 0| := abs_nonneg _
        omega
      have h1abs : |3 * (k₁ - k₂)| ≤ 1 := by
        have heq : a.1 1 - x.1 1 = 3 * (k₁ - k₂) := by linarith
        rwa [← heq]
      have hk_eq : k₁ = k₂ := by
        rw [abs_le] at h1abs
        omega
      have hax : a.1 1 = x.1 1 := by linarith
      exact hax.trans ih
  have hreach_zero : ∀ k : ℕ, ∀ v : Fin 2 → ℤ,
      v 1 = 0 → (v 0).natAbs = k → ∃ hv : v ∈ S,
      ((SimpleGraph.intLatticeGraph 2).induce S).Reachable ⟨0, h0S⟩ ⟨v, hv⟩ := by
    intro k
    induction k with
    | zero =>
      intro v hv1 hk
      have hv0 : v 0 = 0 := Int.natAbs_eq_zero.mp hk
      have hv : v = 0 := funext fun i ↦ by fin_cases i <;> simp [hv0, hv1]
      subst hv
      exact ⟨h0S, SimpleGraph.Reachable.refl _⟩
    | succ k ih =>
      intro v hv1 hk
      have hv0ne : v 0 ≠ 0 := fun h0 ↦ by simp [h0] at hk
      let prev : Fin 2 → ℤ := ![if 0 < v 0 then v 0 - 1 else v 0 + 1, 0]
      have hprev1 : prev 1 = 0 := rfl
      have hprev_abs : (prev 0).natAbs = k := by
        change (if 0 < v 0 then v 0 - 1 else v 0 + 1).natAbs = k
        split_ifs <;> omega
      obtain ⟨hprevS, hreach⟩ := ih prev hprev1 hprev_abs
      have hvS : v ∈ S := by change (3 : ℤ) ∣ v 1; simp [hv1]
      have hadj : ((SimpleGraph.intLatticeGraph 2).induce S).Adj ⟨prev, hprevS⟩ ⟨v, hvS⟩ := by
        change ∑ i : Fin 2, |prev i - v i| = 1
        rw [Fin.sum_univ_two]
        simp only [prev, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hv1,
          sub_zero, abs_zero, add_zero]
        by_cases h0 : 0 < v 0
        · simp [h0]
        · simp [h0]
      exact ⟨hvS, hreach.trans (SimpleGraph.Adj.reachable hadj)⟩
  have hC₀_eq : inducedCompVerts S C₀ = { v : Fin 2 → ℤ | v 1 = 0 } := by
    ext v
    rw [mem_inducedCompVerts]
    constructor
    · rintro ⟨hvS, hvC⟩
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hvC.symm
      exact (hwalk_const w).symm
    · intro hv1
      obtain ⟨hvS, hreach⟩ := hreach_zero (v 0).natAbs v hv1 rfl
      exact ⟨hvS, SimpleGraph.ConnectedComponent.sound hreach.symm⟩
  have hnontriv : (inducedCompVerts S C₀).Nontrivial := by
    rw [hC₀_eq]
    refine ⟨0, rfl, ![1, 0], rfl, fun h ↦ ?_⟩
    have := congr_fun h 0
    simp at this
  have hproper : inducedCompVerts S C₀ ≠ S := by
    intro hEq
    have hmem : ![0, 3] ∈ S := by change (3 : ℤ) ∣ (![0, 3] : Fin 2 → ℤ) 1; simp
    rw [← hEq, hC₀_eq, Set.mem_ofPred_eq] at hmem
    simp at hmem
  have hunbdd : ¬ Bornology.IsBounded ((fun v i ↦ (v i : ℝ)) '' inducedCompVerts S C₀) := by
    intro hbdd
    have h0bdd : Bornology.IsBounded
        (Function.eval 0 '' ((fun v i ↦ (v i : ℝ)) '' inducedCompVerts S C₀)) :=
      hbdd.image_eval 0
    obtain ⟨M, hM⟩ := h0bdd.bddAbove
    obtain ⟨k, hk⟩ := exists_nat_gt M
    let v : Fin 2 → ℤ := ![(k : ℤ), 0]
    have hvC : v ∈ inducedCompVerts S C₀ := by rw [hC₀_eq]; rfl
    have hmem : (k : ℝ) ∈
        Function.eval 0 '' ((fun v i ↦ (v i : ℝ)) '' inducedCompVerts S C₀) :=
      ⟨fun i ↦ (v i : ℝ), ⟨v, hvC, rfl⟩, by simp [v]⟩
    linarith [hM hmem]
  have hnobox : ¬ ∃ a b : Fin 2 → ℝ,
      convexHull ℝ ((fun v i ↦ (v i : ℝ)) '' inducedCompVerts S C₀) =
        Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i) := by
    rintro ⟨a, b, hEq⟩
    obtain ⟨k, hk⟩ := exists_nat_gt (b 0)
    let v : Fin 2 → ℤ := ![(k : ℤ), 0]
    have hvC : v ∈ inducedCompVerts S C₀ := by rw [hC₀_eq]; rfl
    have hv_mem : (fun i ↦ (v i : ℝ)) ∈ Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i) := by
      rw [← hEq]
      exact subset_convexHull ℝ _ ⟨v, hvC, rfl⟩
    have hle : (k : ℝ) ≤ b 0 := by simpa [v] using (hv_mem 0 (Set.mem_univ 0)).2
    linarith
  exact ⟨hPTMC, C₀, hC₀_eq, hnontriv, hproper, hunbdd, hnobox⟩

end BoxTheoremAndCounterexample

end Papers.arxiv_2107_13615
