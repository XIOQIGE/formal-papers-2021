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

public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2107_13615.LatticePTMC

import Mathlib.Algebra.Group.Fin.Basic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Toroidal Grid Graphs $\mathcal{T}$, Truncated Metric, and Quotient Projections

Formalization of the toroidal grid graphs $\mathcal{T} = C_{m_1} \square \cdots \square C_{m_n}$,
their truncated graph metric $\rho_{\mathcal{T}}$, canonical projections $\pi_m : \mathbb{Z}^n \to
\mathcal{T}$, toroidal $(t)$ and $(t_0, t_1)$-PTMC predicates, and lifting lemmas for distances,
adjacencies, and walks from `Remark rem` and `Remark apptor` of Dejter, Fuentes, and Araujo /
Martinez (`arXiv:2107.13615`, `dm051022.tex`) in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_13615.toroidalGrid`, `Papers.arxiv_2107_13615.toroidalTruncDist`,
  `Papers.arxiv_2107_13615.toroidalTruncDist_eq_graphDist`,
  `Papers.arxiv_2107_13615.toroidalTruncSphere`, `Papers.arxiv_2107_13615.toroidalProj`
- `Papers.arxiv_2107_13615.IsToroidalTPTMCWith`,
  `Papers.arxiv_2107_13615.IsToroidalTwoRadiiPTMCWith`
- `Papers.arxiv_2107_13615.toroidalProjInduceHom`,
  `Papers.arxiv_2107_13615.three_le_dist_toroidal_of_three_le_intL1Dist`,
  `Papers.arxiv_2107_13615.isToroidalTwoRadiiPTMCWith_one_one_imp_isPDS`
-/

@[expose] public section

namespace Papers.arxiv_2107_13615

section ToroidalGridSection

/-- The toroidal grid graph $\mathcal{T} = C_{m_1} \square \cdots \square C_{m_n}$ on
`∀ i : Fin n, Fin (m i)`. -/
def toroidalGrid (n : ℕ) (m : Fin n → ℕ) : SimpleGraph (∀ i : Fin n, Fin (m i)) :=
  SimpleGraph.piBoxProd fun i ↦ SimpleGraph.cycleGraph (m i)

/-- Definitional unfolding of `toroidalGrid`. -/
lemma toroidalGrid_def (n : ℕ) (m : Fin n → ℕ) :
    toroidalGrid n m = SimpleGraph.piBoxProd fun i ↦ SimpleGraph.cycleGraph (m i) := rfl

/-- Truncated distance $\rho_{\mathcal{T}}(u, v)$ on the toroidal grid `toroidalGrid n m`: equals
the Hamming (graph) distance when every coordinate differs by at most one step on its cycle, and
`n + 1` otherwise. -/
noncomputable def toroidalTruncDist {n : ℕ} (m : Fin n → ℕ) (u v : ∀ i : Fin n, Fin (m i)) : ℕ :=
  @ite ℕ (∀ i : Fin n, u i = v i ∨ (SimpleGraph.cycleGraph (m i)).Adj (u i) (v i))
    (Classical.propDecidable _) (Finset.univ.filter fun i : Fin n ↦ u i ≠ v i).card (n + 1)

/-- Definitional unfolding of `toroidalTruncDist`. -/
lemma toroidalTruncDist_def {n : ℕ} (m : Fin n → ℕ) (u v : ∀ i : Fin n, Fin (m i)) :
    toroidalTruncDist m u v =
      @ite ℕ (∀ i : Fin n, u i = v i ∨ (SimpleGraph.cycleGraph (m i)).Adj (u i) (v i))
        (Classical.propDecidable _) (Finset.univ.filter fun i : Fin n ↦ u i ≠ v i).card
        (n + 1) := rfl

@[simp, grind =]
lemma toroidalTruncDist_self {n : ℕ} (m : Fin n → ℕ) (u : ∀ i : Fin n, Fin (m i)) :
    toroidalTruncDist m u u = 0 := by
  classical
  simp [toroidalTruncDist]

lemma toroidalTruncDist_comm {n : ℕ} (m : Fin n → ℕ) (u v : ∀ i : Fin n, Fin (m i)) :
    toroidalTruncDist m u v = toroidalTruncDist m v u := by
  classical
  simp only [toroidalTruncDist_def]
  have h1 : (∀ i : Fin n, u i = v i ∨ (SimpleGraph.cycleGraph (m i)).Adj (u i) (v i)) ↔
      (∀ i : Fin n, v i = u i ∨ (SimpleGraph.cycleGraph (m i)).Adj (v i) (u i)) :=
    forall_congr' fun i ↦ or_congr eq_comm (SimpleGraph.adj_comm _ _ _)
  have h2 : (Finset.univ.filter fun i : Fin n ↦ u i ≠ v i) =
      (Finset.univ.filter fun i : Fin n ↦ v i ≠ u i) := by
    ext i; simp [ne_comm]
  split_ifs with ha hb hb
  · rw [h2]
  · exact absurd (h1.mp ha) hb
  · exact absurd (h1.mpr hb) ha
  · rfl

lemma toroidalTruncDist_le_add_one {n : ℕ} (m : Fin n → ℕ) (u v : ∀ i : Fin n, Fin (m i)) :
    toroidalTruncDist m u v ≤ n + 1 := by
  classical
  rw [toroidalTruncDist_def]; split_ifs
  · exact (Finset.card_filter_le _ _).trans (by simp)
  · exact le_rfl

/-- `toroidalTruncDist m u v` vanishes if and only if `u = v`. -/
lemma toroidalTruncDist_eq_zero_iff {n : ℕ} {m : Fin n → ℕ} (u v : ∀ i : Fin n, Fin (m i)) :
    toroidalTruncDist m u v = 0 ↔ u = v := by
  classical
  constructor
  · intro h0
    rw [toroidalTruncDist_def] at h0
    split_ifs at h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact funext fun i ↦ by by_contra hne; exact h0 (Finset.mem_univ i) hne
  · rintro rfl; simp

/-- `toroidalTruncDist m u v = 1` if and only if `u` and `v` are adjacent in
`toroidalGrid n m`. -/
lemma toroidalTruncDist_eq_one_iff_adj {n : ℕ} {m : Fin n → ℕ} (u v : ∀ i : Fin n, Fin (m i)) :
    toroidalTruncDist m u v = 1 ↔ (toroidalGrid n m).Adj u v := by
  classical
  constructor
  · intro h1
    rw [toroidalTruncDist_def] at h1
    split_ifs at h1 with hc
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      have himem : i ∈ Finset.univ.filter fun j : Fin n ↦ u j ≠ v j := by
        rw [hi]; exact Finset.mem_singleton_self i
      have hne : u i ≠ v i := (Finset.mem_filter.mp himem).2
      have hadj : (SimpleGraph.cycleGraph (m i)).Adj (u i) (v i) := (hc i).resolve_left hne
      refine SimpleGraph.piBoxProd_adj.mpr ⟨i, hadj, fun j hj ↦ ?_⟩
      by_contra hjne
      have hjmem : j ∈ Finset.univ.filter fun r : Fin n ↦ u r ≠ v r := by simp [hjne]
      rw [hi, Finset.mem_singleton] at hjmem
      exact hj hjmem
    · have hn0 : n = 0 := by omega
      subst hn0
      exact absurd (fun i : Fin 0 ↦ i.elim0) hc
  · intro hadj
    rcases SimpleGraph.piBoxProd_adj.mp hadj with ⟨i, hi_adj, hi_eq⟩
    have hc : ∀ j : Fin n, u j = v j ∨ (SimpleGraph.cycleGraph (m j)).Adj (u j) (v j) :=
      fun j ↦ if hj : j = i then Or.inr (hj ▸ hi_adj) else Or.inl (hi_eq j hj)
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ u j ≠ v j) = {i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hne ↦ by by_contra hj; exact hne (hi_eq j hj), fun hj ↦ hj ▸ hi_adj.ne⟩
    rw [toroidalTruncDist_def]; split_ifs
    rw [hfilt, Finset.card_singleton]

lemma cycleGraph_connected_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    (SimpleGraph.cycleGraph k).Connected := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact SimpleGraph.connected_cycleGraph_add_one

/-- When every cycle factor has length at least `3`, `toroidalGrid n m` is connected. -/
lemma toroidalGrid_connected {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 3 ≤ m i) :
    (toroidalGrid n m).Connected :=
  SimpleGraph.Connected.piBoxProd fun i ↦ cycleGraph_connected_of_three_le (hm i)

private lemma cycleGraph_dist_le_one_iff {k : ℕ} (hk : 3 ≤ k) (a b : Fin k) :
    (SimpleGraph.cycleGraph k).dist a b ≤ 1 ↔ a = b ∨ (SimpleGraph.cycleGraph k).Adj a b := by
  constructor
  · intro h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
    · exact Or.inl ((cycleGraph_connected_of_three_le hk).dist_eq_zero_iff.mp h0)
    · exact Or.inr (SimpleGraph.dist_eq_one_iff_adj.mp h1)
  · rintro (rfl | hab)
    · simp
    · exact (SimpleGraph.dist_eq_one_iff_adj.mpr hab).le

/-- When every cycle factor has length at least `3`, `toroidalTruncDist` agrees with the graph
distance in `toroidalGrid n m` whenever every coordinate has cycle distance at most `1`, and
returns `n + 1` otherwise. -/
theorem toroidalTruncDist_eq_graphDist {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 3 ≤ m i)
    (u v : ∀ i : Fin n, Fin (m i)) :
    toroidalTruncDist m u v =
      @ite ℕ (∀ i : Fin n, (SimpleGraph.cycleGraph (m i)).dist (u i) (v i) ≤ 1)
        (Classical.propDecidable _) ((toroidalGrid n m).dist u v) (n + 1) := by
  classical
  have hcond : (∀ i : Fin n, u i = v i ∨ (SimpleGraph.cycleGraph (m i)).Adj (u i) (v i)) ↔
      (∀ i : Fin n, (SimpleGraph.cycleGraph (m i)).dist (u i) (v i) ≤ 1) :=
    forall_congr' fun i ↦ (cycleGraph_dist_le_one_iff (hm i) (u i) (v i)).symm
  rw [toroidalTruncDist_def]
  split_ifs with h1 h2 h2
  · rw [toroidalGrid_def,
      SimpleGraph.dist_piBoxProd fun i ↦ cycleGraph_connected_of_three_le (hm i)]
    have hterm : ∀ i : Fin n, (SimpleGraph.cycleGraph (m i)).dist (u i) (v i) =
        if u i ≠ v i then 1 else 0 := fun i ↦ by
      rcases h1 i with hEq | hadj
      · simp [hEq]
      · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj,
          ite_eq_left_iff.mpr fun h ↦ absurd hadj.ne h]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.card_filter]
  · exact absurd (hcond.mp h1) h2
  · exact absurd (hcond.mpr h2) h1
  · rfl

/-- The truncated $t$-sphere around a subset `A` of `toroidalGrid n m`. -/
def toroidalTruncSphere {n : ℕ} (m : Fin n → ℕ) (A : Set (∀ i : Fin n, Fin (m i))) (t : ℕ) :
    Set (∀ i : Fin n, Fin (m i)) :=
  { u | ∃ a ∈ A, toroidalTruncDist m u a ≤ t }

@[simp, grind =]
lemma mem_toroidalTruncSphere {n : ℕ} {m : Fin n → ℕ} {A : Set (∀ i : Fin n, Fin (m i))}
    {t : ℕ} {u : ∀ i : Fin n, Fin (m i)} :
    u ∈ toroidalTruncSphere m A t ↔ ∃ a ∈ A, toroidalTruncDist m u a ≤ t := Iff.rfl

/-- Canonical projection $\pi_m : \mathbb{Z}^n \to \prod_{i=1}^n \mathrm{Fin}(m_i)$ sending each
coordinate to its residue modulo $m_i$. -/
def toroidalProj {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 0 < m i) (u : Fin n → ℤ) :
    ∀ i : Fin n, Fin (m i) :=
  fun i ↦ ⟨(u i % (m i : ℤ)).toNat, by
    have hpos : (0 : ℤ) < m i := by exact_mod_cast hm i
    have h1 := Int.emod_nonneg (u i) hpos.ne'
    have h2 := Int.emod_lt_of_pos (u i) hpos
    omega⟩

/-- A subset $\bar{S}$ of `toroidalGrid n m` is a $t$-PTMC$[H]$ if $0 < t$, every cycle factor
has length at least $3$, $H$ is finite, every vertex has a unique closest point in $\bar{S}$, the
$t$-spheres around connected components of $[\bar{S}]$ partition $\mathcal{T}$, and every
component of $[\bar{S}]$ is graph-isomorphic to $[H]_{\Lambda_n}$. -/
def IsToroidalTPTMCWith (n t : ℕ) (m : Fin n → ℕ) (H : Set (Fin n → ℤ))
    (Sbar : Set (∀ i : Fin n, Fin (m i))) : Prop :=
  0 < t ∧ (∀ i, 3 ≤ m i) ∧ H.Finite ∧
  (∀ u : ∀ i : Fin n, Fin (m i),
    ∃! s ∈ Sbar, ∀ s' ∈ Sbar, toroidalTruncDist m u s ≤ toroidalTruncDist m u s') ∧
  (∀ u : ∀ i : Fin n, Fin (m i),
    ∃! C : ((toroidalGrid n m).induce Sbar).ConnectedComponent,
      u ∈ toroidalTruncSphere m (inducedCompVerts Sbar C) t) ∧
  (∀ C : ((toroidalGrid n m).induce Sbar).ConnectedComponent,
    Nonempty ((SimpleGraph.intLatticeGraph n).induce H ≃g
      (toroidalGrid n m).induce (inducedCompVerts Sbar C)))

lemma isToroidalTPTMCWith_def (n t : ℕ) (m : Fin n → ℕ) (H : Set (Fin n → ℤ))
    (Sbar : Set (∀ i : Fin n, Fin (m i))) :
    IsToroidalTPTMCWith n t m H Sbar =
      (0 < t ∧ (∀ i, 3 ≤ m i) ∧ H.Finite ∧
      (∀ u : ∀ i : Fin n, Fin (m i),
        ∃! s ∈ Sbar, ∀ s' ∈ Sbar, toroidalTruncDist m u s ≤ toroidalTruncDist m u s') ∧
      (∀ u : ∀ i : Fin n, Fin (m i),
        ∃! C : ((toroidalGrid n m).induce Sbar).ConnectedComponent,
          u ∈ toroidalTruncSphere m (inducedCompVerts Sbar C) t) ∧
      (∀ C : ((toroidalGrid n m).induce Sbar).ConnectedComponent,
        Nonempty ((SimpleGraph.intLatticeGraph n).induce H ≃g
          (toroidalGrid n m).induce (inducedCompVerts Sbar C)))) := rfl

/-- A subset $\bar{S}$ of `toroidalGrid n m` is a $(t_0, t_1)$-PTMC$[H_0, H_1]$ if
$0 < t_0, t_1 \le n$, every cycle length is at least $3$, every component of $[\bar{S}]$ is
graph-isomorphic to $[H_0]$ or $[H_1]$, and every vertex belongs to a unique $(i, C)$-sphere of
radius $t_i$ with a unique closest vertex in $C$. -/
def IsToroidalTwoRadiiPTMCWith (n t₀ t₁ : ℕ) (m : Fin n → ℕ) (H₀ H₁ : Set (Fin n → ℤ))
    (Sbar : Set (∀ i : Fin n, Fin (m i))) : Prop :=
  0 < t₀ ∧ 0 < t₁ ∧ t₀ ≤ n ∧ t₁ ≤ n ∧ (∀ i, 3 ≤ m i) ∧
  (∀ C : ((toroidalGrid n m).induce Sbar).ConnectedComponent,
    Nonempty ((SimpleGraph.intLatticeGraph n).induce H₀ ≃g
      (toroidalGrid n m).induce (inducedCompVerts Sbar C)) ∨
    Nonempty ((SimpleGraph.intLatticeGraph n).induce H₁ ≃g
      (toroidalGrid n m).induce (inducedCompVerts Sbar C))) ∧
  ∀ u : ∀ i : Fin n, Fin (m i),
    (∃! p : Fin 2 × ((toroidalGrid n m).induce Sbar).ConnectedComponent,
      Nonempty ((SimpleGraph.intLatticeGraph n).induce (if p.1 = 0 then H₀ else H₁) ≃g
        (toroidalGrid n m).induce (inducedCompVerts Sbar p.2)) ∧
      u ∈ toroidalTruncSphere m (inducedCompVerts Sbar p.2) (if p.1 = 0 then t₀ else t₁)) ∧
    ∀ p : Fin 2 × ((toroidalGrid n m).induce Sbar).ConnectedComponent,
      Nonempty ((SimpleGraph.intLatticeGraph n).induce (if p.1 = 0 then H₀ else H₁) ≃g
        (toroidalGrid n m).induce (inducedCompVerts Sbar p.2)) →
      u ∈ toroidalTruncSphere m (inducedCompVerts Sbar p.2) (if p.1 = 0 then t₀ else t₁) →
      ∃! w ∈ inducedCompVerts Sbar p.2, ∀ w' ∈ inducedCompVerts Sbar p.2,
        toroidalTruncDist m u w ≤ toroidalTruncDist m u w'

lemma isToroidalTwoRadiiPTMCWith_def (n t₀ t₁ : ℕ) (m : Fin n → ℕ) (H₀ H₁ : Set (Fin n → ℤ))
    (Sbar : Set (∀ i : Fin n, Fin (m i))) :
    IsToroidalTwoRadiiPTMCWith n t₀ t₁ m H₀ H₁ Sbar =
      (0 < t₀ ∧ 0 < t₁ ∧ t₀ ≤ n ∧ t₁ ≤ n ∧ (∀ i, 3 ≤ m i) ∧
      (∀ C : ((toroidalGrid n m).induce Sbar).ConnectedComponent,
        Nonempty ((SimpleGraph.intLatticeGraph n).induce H₀ ≃g
          (toroidalGrid n m).induce (inducedCompVerts Sbar C)) ∨
        Nonempty ((SimpleGraph.intLatticeGraph n).induce H₁ ≃g
          (toroidalGrid n m).induce (inducedCompVerts Sbar C))) ∧
      ∀ u : ∀ i : Fin n, Fin (m i),
        (∃! p : Fin 2 × ((toroidalGrid n m).induce Sbar).ConnectedComponent,
          Nonempty ((SimpleGraph.intLatticeGraph n).induce (if p.1 = 0 then H₀ else H₁) ≃g
            (toroidalGrid n m).induce (inducedCompVerts Sbar p.2)) ∧
          u ∈ toroidalTruncSphere m (inducedCompVerts Sbar p.2) (if p.1 = 0 then t₀ else t₁)) ∧
        ∀ p : Fin 2 × ((toroidalGrid n m).induce Sbar).ConnectedComponent,
          Nonempty ((SimpleGraph.intLatticeGraph n).induce (if p.1 = 0 then H₀ else H₁) ≃g
            (toroidalGrid n m).induce (inducedCompVerts Sbar p.2)) →
          u ∈ toroidalTruncSphere m (inducedCompVerts Sbar p.2) (if p.1 = 0 then t₀ else t₁) →
          ∃! w ∈ inducedCompVerts Sbar p.2, ∀ w' ∈ inducedCompVerts Sbar p.2,
            toroidalTruncDist m u w ≤ toroidalTruncDist m u w') := rfl

lemma toroidalProj_surjective {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 0 < m i) :
    Function.Surjective (toroidalProj hm) := fun x ↦ by
  refine ⟨fun i ↦ (x i).1, funext fun i ↦ Fin.ext ?_⟩
  have hlt : ((x i).1 : ℤ) < m i := by exact_mod_cast (x i).isLt
  have hnn : (0 : ℤ) ≤ (x i).1 := Int.natCast_nonneg _
  simp [toroidalProj, Int.emod_eq_of_lt hnn hlt]

lemma toroidalProj_eq_iff {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 0 < m i)
    (u v : Fin n → ℤ) :
    toroidalProj hm u = toroidalProj hm v ↔ ∀ i : Fin n, (m i : ℤ) ∣ u i - v i := by
  simp only [funext_iff, Fin.ext_iff, toroidalProj]
  refine forall_congr' fun i ↦ ?_
  have hpos : (0 : ℤ) < m i := by exact_mod_cast hm i
  have hu1 := Int.emod_nonneg (u i) hpos.ne'
  have hv1 := Int.emod_nonneg (v i) hpos.ne'
  rw [show ((u i % (m i : ℤ)).toNat = (v i % (m i : ℤ)).toNat) ↔
      u i % (m i : ℤ) = v i % (m i : ℤ) from by omega]
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.trans Int.dvd_iff_emod_eq_zero.symm

lemma toroidalProj_mem_image_iff {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 0 < m i)
    {S : Set (Fin n → ℤ)} (hp : IsPeriodic n m S) (u : Fin n → ℤ) :
    toroidalProj hm u ∈ toroidalProj hm '' S ↔ u ∈ S := by
  constructor
  · rintro ⟨v, hv, hEq⟩
    have hdvd := (toroidalProj_eq_iff hm u v).mp hEq.symm
    let q : Fin n → ℤ := fun i ↦ (u i - v i) / (m i : ℤ)
    have hu_eq : u = v + fun i ↦ q i * (m i : ℤ) := funext fun i ↦ by
      obtain ⟨k, hk⟩ := hdvd i
      have hm0 : (m i : ℤ) ≠ 0 := by exact_mod_cast (hm i).ne'
      have hdiv : (u i - v i) / (m i : ℤ) = k := by rw [hk, Int.mul_ediv_cancel_left _ hm0]
      simp only [Pi.add_apply, q, hdiv]; linarith
    exact hu_eq ▸ hp.add_mul_period_mem hv q
  · exact fun hu ↦ ⟨u, hu, rfl⟩

private lemma toroidalProj_coord_diff {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 3 ≤ m i)
    (u v : Fin n → ℤ) (i : Fin n) :
    let hmpos : ∀ j, 0 < m j := fun j ↦ by have := hm j; omega
    (toroidalProj hmpos u i = toroidalProj hmpos v i ∨
      (SimpleGraph.cycleGraph (m i)).Adj (toroidalProj hmpos u i) (toroidalProj hmpos v i)) ↔
      ∃ d : ℤ, (-1 ≤ d ∧ d ≤ 1) ∧ (m i : ℤ) ∣ (v i - (u i + d)) := by
  intro hmpos
  let x := toroidalProj hmpos u i; let y := toroidalProj hmpos v i
  have hmi : 3 ≤ m i := hm i
  have hx_val : (x.1 : ℤ) = u i % (m i : ℤ) := by
    have h1 := Int.emod_nonneg (u i) (by omega : (m i : ℤ) ≠ 0)
    dsimp only [x, toroidalProj]; omega
  have hy_val : (y.1 : ℤ) = v i % (m i : ℤ) := by
    have h1 := Int.emod_nonneg (v i) (by omega : (m i : ℤ) ≠ 0)
    dsimp only [y, toroidalProj]; omega
  have hx_dvd : (m i : ℤ) ∣ (u i - x.1) := by
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, hx_val, Int.emod_emod]
  have hy_dvd : (m i : ℤ) ∣ (v i - y.1) := by
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero, hy_val, Int.emod_emod]
  have hsub_one : ∀ a b : Fin (m i),
      (a - b).1 = 1 ↔ (a.1 : ℤ) = ((b.1 : ℤ) + 1) % (m i : ℤ) := fun a b ↦ by
    rw [Fin.val_sub]; have ha := a.isLt; have hb := b.isLt
    by_cases hle : b.1 ≤ a.1 <;> by_cases hlt : b.1 + 1 < m i
    · have h1 : (m i - b.1 + a.1) % m i = a.1 - b.1 := by
        rw [show m i - b.1 + a.1 = (a.1 - b.1) + m i by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · have h1 : (m i - b.1 + a.1) % m i = a.1 - b.1 := by
        rw [show m i - b.1 + a.1 = (a.1 - b.1) + m i by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : ((b.1 : ℤ) + 1) % (m i : ℤ) = 0 := by
        rw [show (b.1 : ℤ) + 1 = (m i : ℤ) by omega, Int.emod_self]
      rw [h1, h2]; omega
    · have h1 : (m i - b.1 + a.1) % m i = m i - b.1 + a.1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, Int.emod_eq_of_lt (by omega) (by omega)]; omega
    · have h1 : (m i - b.1 + a.1) % m i = m i - b.1 + a.1 := Nat.mod_eq_of_lt (by omega)
      have h2 : ((b.1 : ℤ) + 1) % (m i : ℤ) = 0 := by
        rw [show (b.1 : ℤ) + 1 = (m i : ℤ) by omega, Int.emod_self]
      rw [h1, h2]; omega
  have hmod_dvd : ∀ (a : Fin (m i)) (z : ℤ),
      (a.1 : ℤ) = z % (m i : ℤ) ↔ (m i : ℤ) ∣ (z - a.1) := fun a z ↦ by
    have ha : (0 : ℤ) ≤ a.1 ∧ (a.1 : ℤ) < m i := ⟨Int.natCast_nonneg _, by exact_mod_cast a.isLt⟩
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      Int.emod_eq_of_lt ha.1 ha.2, eq_comm]
  rw [SimpleGraph.cycleGraph_adj', hsub_one x y, hsub_one y x, hmod_dvd x (y.1 + 1),
    hmod_dvd y (x.1 + 1)]
  have h0 : x = y ↔ (m i : ℤ) ∣ (v i - (u i + 0)) := by
    rw [Fin.ext_iff, show (x.1 = y.1 ↔ (x.1 : ℤ) = y.1) from by omega,
      show ((x.1 : ℤ) = y.1 ↔ (m i : ℤ) ∣ (x.1 : ℤ) - y.1) from by
        have hxlt := x.isLt; have hylt := y.isLt
        exact ⟨fun h ↦ by rw [h, sub_self]; exact dvd_zero _, fun ⟨k, hk⟩ ↦ by
          have : k = 0 := by
            by_cases hk0 : k = 0
            · exact hk0
            · rcases Int.lt_or_lt_of_ne hk0 with hneg | hpos <;> nlinarith
          rw [this, mul_zero] at hk; omega⟩]
    have hid : v i - (u i + 0) = (v i - y.1) - (u i - x.1) - ((x.1 : ℤ) - y.1) := by ring
    constructor
    · intro h; rw [hid]; exact dvd_sub (dvd_sub hy_dvd hx_dvd) h
    · intro h
      have : (x.1 : ℤ) - y.1 = (v i - y.1) - (u i - x.1) - (v i - (u i + 0)) := by ring
      rw [this]; exact dvd_sub (dvd_sub hy_dvd hx_dvd) h
  have hm1 : (m i : ℤ) ∣ ((y.1 : ℤ) + 1 - x.1) ↔ (m i : ℤ) ∣ (v i - (u i + (-1))) := by
    have hdiff : v i - (u i + (-1)) = (v i - y.1) - (u i - x.1) + ((y.1 : ℤ) + 1 - x.1) := by ring
    have hdiff' : (y.1 : ℤ) + 1 - x.1 = v i - (u i + (-1)) - (v i - y.1) + (u i - x.1) := by ring
    exact ⟨fun h ↦ hdiff ▸ dvd_add (dvd_sub hy_dvd hx_dvd) h,
      fun h ↦ hdiff' ▸ dvd_add (dvd_sub h hy_dvd) hx_dvd⟩
  have hp1 : (m i : ℤ) ∣ ((x.1 : ℤ) + 1 - y.1) ↔ (m i : ℤ) ∣ (v i - (u i + 1)) := by
    have hdiff : v i - (u i + 1) = (v i - y.1) - (u i - x.1) - ((x.1 : ℤ) + 1 - y.1) := by ring
    have hdiff' : (x.1 : ℤ) + 1 - y.1 = (v i - y.1) - (u i - x.1) - (v i - (u i + 1)) := by ring
    exact ⟨fun h ↦ hdiff ▸ dvd_sub (dvd_sub hy_dvd hx_dvd) h,
      fun h ↦ hdiff' ▸ dvd_sub (dvd_sub hy_dvd hx_dvd) h⟩
  rw [h0, hm1, hp1]
  constructor
  · rintro (h | h | h)
    · exact ⟨0, ⟨by omega, by omega⟩, h⟩
    · exact ⟨-1, ⟨by omega, by omega⟩, h⟩
    · exact ⟨1, ⟨by omega, by omega⟩, h⟩
  · rintro ⟨d, hd, hdvd⟩
    rcases (by omega : d = -1 ∨ d = 0 ∨ d = 1) with rfl | rfl | rfl
    · right; left; exact hdvd
    · left; exact hdvd
    · right; right; exact hdvd

lemma toroidalTruncDist_lift {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 3 ≤ m i)
    (u : Fin n → ℤ) (y : ∀ i : Fin n, Fin (m i)) :
    let hmpos : ∀ i, 0 < m i := fun i ↦ by have := hm i; omega
    (toroidalTruncDist m (toroidalProj hmpos u) y ≤ n →
      ∃! w : Fin n → ℤ, toroidalProj hmpos w = y ∧ Combinatorics.Grid.intLInfDist u w ≤ 1) ∧
    (∀ w : Fin n → ℤ, Combinatorics.Grid.intLInfDist u w ≤ 1 →
      toroidalTruncDist m (toroidalProj hmpos u) (toroidalProj hmpos w) = truncDist u w) := by
  intro hmpos
  have huniq : ∀ i : Fin n, ∀ d₁ d₂ : ℤ, (-1 ≤ d₁ ∧ d₁ ≤ 1) → (-1 ≤ d₂ ∧ d₂ ≤ 1) →
      (m i : ℤ) ∣ d₁ - d₂ → d₁ = d₂ := fun i d₁ d₂ h1 h2 ⟨k, hk⟩ ↦ by
    have hmi : (3 : ℤ) ≤ m i := by exact_mod_cast hm i
    have hk0 : k = 0 := by
      by_cases hk0 : k = 0
      · exact hk0
      · rcases Int.lt_or_lt_of_ne hk0 with hneg | hpos <;> nlinarith
    rw [hk0, mul_zero] at hk; omega
  constructor
  · intro hle
    classical
    have hcond : ∀ i : Fin n, toroidalProj hmpos u i = y i ∨
        (SimpleGraph.cycleGraph (m i)).Adj (toroidalProj hmpos u i) (y i) := by
      by_contra hnot
      rw [toroidalTruncDist_def] at hle; split_ifs at hle; omega
    obtain ⟨v, rfl⟩ := toroidalProj_surjective hmpos y
    choose d hd_bd hd_dvd using fun i ↦ (toroidalProj_coord_diff hm u v i).mp (hcond i)
    let w : Fin n → ℤ := fun i ↦ u i + d i
    refine ⟨w, ⟨(toroidalProj_eq_iff hmpos w v).mpr fun i ↦ ?_,
      Combinatorics.Grid.intLInfDist_le_iff.mpr fun i ↦ ?_⟩, fun w' ⟨hw'_proj, hw'_inf⟩ ↦ ?_⟩
    · simpa [w, dvd_neg, neg_sub] using (Int.dvd_neg.mpr (hd_dvd i))
    · have := hd_bd i; simp only [w]; omega
    · funext i
      have hdvd_w := (toroidalProj_eq_iff hmpos w' w).mp (hw'_proj.trans
        ((toroidalProj_eq_iff hmpos w v).mpr fun j ↦ by
          simpa [w, dvd_neg, neg_sub] using Int.dvd_neg.mpr (hd_dvd j)).symm) i
      have h1 := (Combinatorics.Grid.intLInfDist_le_iff.mp hw'_inf) i
      have h2 := hd_bd i
      have hEq : w' i - u i = d i := huniq i (w' i - u i) (d i) (by omega) h2 (by
        simpa [w, sub_sub] using hdvd_w)
      simp only [w]; omega
  · intro w hw_inf
    classical
    have hw_coord := Combinatorics.Grid.intLInfDist_le_iff.mp hw_inf
    have hcond : ∀ i : Fin n, toroidalProj hmpos u i = toroidalProj hmpos w i ∨
        (SimpleGraph.cycleGraph (m i)).Adj (toroidalProj hmpos u i) (toroidalProj hmpos w i) :=
      fun i ↦ (toroidalProj_coord_diff hm u w i).mpr
        ⟨w i - u i, by have := hw_coord i; omega, by simp⟩
    have htd_eq : toroidalTruncDist m (toroidalProj hmpos u) (toroidalProj hmpos w) =
        (Finset.univ.filter fun i : Fin n ↦
          toroidalProj hmpos u i ≠ toroidalProj hmpos w i).card := by
      rw [toroidalTruncDist_def]; split_ifs; rfl
    rw [htd_eq, truncDist_def, ite_eq_left_iff.mpr fun h ↦ absurd hw_inf h,
      Combinatorics.Grid.intL1Dist_def, Combinatorics.Grid.intL1Norm_def]
    have hne_iff : ∀ i : Fin n, (toroidalProj hmpos u i ≠ toroidalProj hmpos w i) ↔ u i ≠ w i :=
      fun i ↦ not_congr ⟨fun hEq ↦ by
        let w₀ := Function.update u i (w i)
        have hproj : toroidalProj hmpos u = toroidalProj hmpos w₀ := funext fun j ↦ by
          by_cases hj : j = i
          · subst hj; apply Fin.ext; simp only [toroidalProj, w₀, Function.update_self]
            exact congrArg Fin.val hEq
          · apply Fin.ext; simp [toroidalProj, w₀, hj]
        have hdvd := (toroidalProj_eq_iff hmpos u w₀).mp hproj i
        simp only [w₀, Function.update_self] at hdvd
        have hwi := hw_coord i
        have hdiff0 : u i - w i = 0 :=
          huniq i (u i - w i) 0 (by omega) (by omega) (by simpa using hdvd)
        omega,
        fun hEq ↦ Fin.ext (by dsimp only [toroidalProj]; rw [hEq])⟩
    simp only [Finset.card_filter, Pi.sub_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hwi := hw_coord i
    by_cases hne : u i ≠ w i
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hne_iff i).mpr hne) h]; omega
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd ((hne_iff i).mp h) hne]; omega

lemma toroidalGrid_adj_lift {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 3 ≤ m i)
    (u : Fin n → ℤ) (y : ∀ i : Fin n, Fin (m i)) :
    let hmpos : ∀ i, 0 < m i := fun i ↦ by have := hm i; omega
    (toroidalGrid n m).Adj (toroidalProj hmpos u) y ↔
      ∃! w : Fin n → ℤ, toroidalProj hmpos w = y ∧ (SimpleGraph.intLatticeGraph n).Adj u w := by
  intro hmpos
  have hlift := toroidalTruncDist_lift hm u y
  constructor
  · intro hadj
    rcases SimpleGraph.piBoxProd_adj.mp hadj with ⟨i, hi_adj, hi_eq⟩
    have hn_pos : 0 < n := Fin.pos i
    have hcond : ∀ j : Fin n, toroidalProj hmpos u j = y j ∨
        (SimpleGraph.cycleGraph (m j)).Adj (toroidalProj hmpos u j) (y j) := fun j ↦ by
      by_cases hj : j = i
      · subst hj; exact Or.inr hi_adj
      · exact Or.inl (hi_eq j hj)
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ toroidalProj hmpos u j ≠ y j) = {i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hne; by_contra hji; exact hne (hi_eq j hji)
      · rintro rfl; exact hi_adj.ne
    have hd1 : toroidalTruncDist m (toroidalProj hmpos u) y = 1 := by
      classical
      rw [toroidalTruncDist_def]; split_ifs; rw [hfilt, Finset.card_singleton]
    have hle_n : toroidalTruncDist m (toroidalProj hmpos u) y ≤ n := by omega
    obtain ⟨w, ⟨hw_proj, hw_inf⟩, hw_uniq⟩ := hlift.1 hle_n
    refine ⟨w, ⟨hw_proj, ?_⟩, fun w' ⟨hw'_proj, hw'_adj⟩ ↦ ?_⟩
    · rw [← truncDist_eq_one_iff_adj, ← hlift.2 w hw_inf, hw_proj, hd1]
    · have hw'_inf : Combinatorics.Grid.intLInfDist u w' ≤ 1 :=
        (Combinatorics.Grid.intLInfDist_le_intL1Dist u w').trans
          ((truncDist_le_one_iff u w').mp ((truncDist_eq_one_iff_adj u w').mpr hw'_adj).le)
      exact hw_uniq w' ⟨hw'_proj, hw'_inf⟩
  · rintro ⟨w, ⟨rfl, hadj⟩, -⟩
    have hd1 := (truncDist_eq_one_iff_adj u w).mpr hadj
    have hw_inf : Combinatorics.Grid.intLInfDist u w ≤ 1 :=
      (Combinatorics.Grid.intLInfDist_le_intL1Dist u w).trans
        ((truncDist_le_one_iff u w).mp hd1.le)
    obtain ⟨i, heq, habs⟩ := SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord.mp hadj
    have hcoord := Combinatorics.Grid.intLInfDist_le_iff.mp hw_inf
    refine SimpleGraph.piBoxProd_adj.mpr ⟨i, ?_, fun j hj ↦ ?_⟩
    · rcases (toroidalProj_coord_diff hm u w i).mpr
          ⟨w i - u i, by have := hcoord i; omega, by simp⟩ with hEq | hadj_cyc
      · exfalso
        have htd : toroidalTruncDist m (toroidalProj hmpos u) (toroidalProj hmpos w) = 1 :=
          (hlift.2 w hw_inf).trans hd1
        have hfilt_emp : (Finset.univ.filter fun j : Fin n ↦
            toroidalProj hmpos u j ≠ toroidalProj hmpos w j) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_not]
          by_cases hj : j = i
          · subst hj; exact hEq
          · apply Fin.ext; dsimp only [toroidalProj]; rw [heq j hj]
        classical
        have hcond : ∀ j : Fin n, toroidalProj hmpos u j = toroidalProj hmpos w j ∨
            (SimpleGraph.cycleGraph (m j)).Adj
              (toroidalProj hmpos u j) (toroidalProj hmpos w j) :=
          fun j ↦ (toroidalProj_coord_diff hm u w j).mpr
            ⟨w j - u j, by have := hcoord j; omega, by simp⟩
        rw [toroidalTruncDist_def] at htd; split_ifs at htd
        rw [hfilt_emp, Finset.card_empty] at htd; exact absurd htd (by decide)
      · exact hadj_cyc
    · apply Fin.ext; dsimp only [toroidalProj]; rw [heq j hj]

lemma intL1Dist_le_walk_length {n : ℕ} {u v : Fin n → ℤ}
    (q : (SimpleGraph.intLatticeGraph n).Walk u v) :
    Combinatorics.Grid.intL1Dist u v ≤ q.length := by
  induction q with
  | nil => simp
  | @cons x z y hadj q ih =>
    have h1 := SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj
    have htri := Combinatorics.Grid.intL1Dist_triangle x z y
    rw [SimpleGraph.Walk.length_cons]; omega

lemma toroidalWalk_lift {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 3 ≤ m i)
    {u : Fin n → ℤ} {y : ∀ i : Fin n, Fin (m i)}
    (q : (toroidalGrid n m).Walk (toroidalProj (fun i ↦ by have := hm i; omega) u) y) :
    ∃ (w : Fin n → ℤ) (q' : (SimpleGraph.intLatticeGraph n).Walk u w),
      toroidalProj (fun i ↦ by have := hm i; omega) w = y ∧ q'.length = q.length := by
  let hmpos : ∀ i, 0 < m i := fun i ↦ by have := hm i; omega
  generalize hx : toroidalProj hmpos u = x at q
  induction q generalizing u with
  | nil => exact ⟨u, .nil, hx, rfl⟩
  | @cons a b c hadj q ih =>
    subst hx
    obtain ⟨w₀, ⟨hw₀_proj, hw₀_adj⟩, -⟩ := (toroidalGrid_adj_lift hm u b).mp hadj
    obtain ⟨w, q', hw_proj, hlen⟩ := ih hw₀_proj
    exact ⟨w, .cons hw₀_adj q', hw_proj, by simp [hlen]⟩

lemma toroidalInducedWalk_lift {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 3 ≤ m i)
    {S : Set (Fin n → ℤ)} (hp : IsPeriodic n m S)
    {u : Fin n → ℤ} (hu : u ∈ S) {y : ∀ i : Fin n, Fin (m i)}
    (hy : y ∈ toroidalProj (fun i ↦ by have := hm i; omega) '' S)
    (q : ((toroidalGrid n m).induce (toroidalProj (fun i ↦ by have := hm i; omega) '' S)).Walk
      ⟨toroidalProj (fun i ↦ by have := hm i; omega) u, ⟨u, hu, rfl⟩⟩ ⟨y, hy⟩) :
    ∃ (w : Fin n → ℤ) (hw : w ∈ S),
      toroidalProj (fun i ↦ by have := hm i; omega) w = y ∧
      Nonempty (((SimpleGraph.intLatticeGraph n).induce S).Walk ⟨u, hu⟩ ⟨w, hw⟩) := by
  let hmpos : ∀ i, 0 < m i := fun i ↦ by have := hm i; omega
  generalize hx : (⟨toroidalProj hmpos u, ⟨u, hu, rfl⟩⟩ :
    { a // a ∈ toroidalProj hmpos '' S }) = x at q
  generalize hz : (⟨y, hy⟩ : { a // a ∈ toroidalProj hmpos '' S }) = z at q
  induction q generalizing u with
  | nil =>
    have hEq : toroidalProj hmpos u = y := congrArg Subtype.val (hx.trans hz.symm)
    exact ⟨u, hu, hEq, ⟨.nil⟩⟩
  | @cons a b c hadj q ih =>
    subst hx
    obtain ⟨w₀, ⟨hw₀_proj, hw₀_adj⟩, -⟩ := (toroidalGrid_adj_lift hm u b.1).mp hadj
    have hw₀S : w₀ ∈ S := (toroidalProj_mem_image_iff hmpos hp w₀).mp (hw₀_proj.symm ▸ b.2)
    have hadjS : ((SimpleGraph.intLatticeGraph n).induce S).Adj ⟨u, hu⟩ ⟨w₀, hw₀S⟩ := hw₀_adj
    obtain ⟨w, hwS, hw_proj, ⟨q'⟩⟩ := ih hw₀S (Subtype.ext hw₀_proj) hz
    exact ⟨w, hwS, hw_proj, ⟨.cons hadjS q'⟩⟩

/-- Canonical graph homomorphism from `[S]` to `[π_m(S)]` when every cycle factor has length
at least `3`. -/
def toroidalProjInduceHom {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 3 ≤ m i)
    (S : Set (Fin n → ℤ)) :
    (SimpleGraph.intLatticeGraph n).induce S →g
      (toroidalGrid n m).induce (toroidalProj (fun i ↦ by have := hm i; omega) '' S) where
  toFun := fun ⟨u, hu⟩ ↦ ⟨toroidalProj (fun i ↦ by have := hm i; omega) u, ⟨u, hu, rfl⟩⟩
  map_rel' {u v} hadj := by
    let hmpos : ∀ i, 0 < m i := fun i ↦ by have := hm i; omega
    change (toroidalGrid n m).Adj (toroidalProj hmpos u.1) (toroidalProj hmpos v.1)
    refine (toroidalGrid_adj_lift hm u.1 (toroidalProj hmpos v.1)).mpr ?_
    refine ⟨v.1, ⟨rfl, hadj⟩, fun w ⟨hw_proj, hw_adj⟩ ↦ ?_⟩
    have hdvd := (toroidalProj_eq_iff hmpos w v.1).mp hw_proj
    have h1 := SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hadj
    have h2 := SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one.mp hw_adj
    have hinf1 := (Combinatorics.Grid.intLInfDist_le_intL1Dist u.1 v.1).trans h1.le
    have hinf2 := (Combinatorics.Grid.intLInfDist_le_intL1Dist u.1 w).trans h2.le
    funext i
    have hi1 := (Combinatorics.Grid.intLInfDist_le_iff.mp hinf1) i
    have hi2 := (Combinatorics.Grid.intLInfDist_le_iff.mp hinf2) i
    obtain ⟨k, hk⟩ := hdvd i
    have hmi : (3 : ℤ) ≤ m i := by exact_mod_cast hm i
    have hbd : -2 ≤ w i - v.1 i ∧ w i - v.1 i ≤ 2 := by omega
    have hk0 : k = 0 := by
      by_cases hk0 : k = 0
      · exact hk0
      · rcases Int.lt_or_lt_of_ne hk0 with hneg | hpos <;> nlinarith
    rw [hk0, mul_zero] at hk
    omega

/-- Periodicity scales by any positive coordinate multiplier `k`. -/
lemma isPeriodic_mul_of_isPeriodic {n : ℕ} {p k : Fin n → ℕ} {S : Set (Fin n → ℤ)}
    (hp : IsPeriodic n p S) (hk : ∀ i, 0 < k i) :
    IsPeriodic n (fun i ↦ p i * k i) S := by
  refine ⟨fun i ↦ Nat.mul_pos (hp.1 i) (hk i), fun v hv i ↦ ?_⟩
  have h1 := hp.add_int_intAxisPoint_mem hv i (k i : ℤ)
  have h2 := hp.add_int_intAxisPoint_mem hv i (-(k i : ℤ))
  refine ⟨?_, ?_⟩
  · simpa [mul_comm, Nat.cast_mul] using h1
  · simpa [sub_eq_add_neg, mul_comm, Nat.cast_mul, neg_mul] using h2

/-- If `S` is `m`-periodic with `∀ i, 3 ≤ m i` and distinct induced components of `[S]` lie at
$\ell_1$-distance at least `3`, then distinct induced components of `[π_m(S)]` in `toroidalGrid n m`
have graph distance at least `3`. -/
theorem three_le_dist_toroidal_of_three_le_intL1Dist {n : ℕ} {m : Fin n → ℕ}
    (hm : ∀ i, 3 ≤ m i) {S : Set (Fin n → ℤ)} (hp : IsPeriodic n m S)
    (hdist : ∀ C₁ C₂ : ((SimpleGraph.intLatticeGraph n).induce S).ConnectedComponent,
      C₁ ≠ C₂ → ∀ u ∈ inducedCompVerts S C₁, ∀ v ∈ inducedCompVerts S C₂,
      3 ≤ Combinatorics.Grid.intL1Dist u v) :
    let hmpos : ∀ i, 0 < m i := fun i ↦ by have := hm i; omega
    let Sbar := toroidalProj hmpos '' S
    ∀ D₁ D₂ : ((toroidalGrid n m).induce Sbar).ConnectedComponent,
      D₁ ≠ D₂ → ∀ x ∈ inducedCompVerts Sbar D₁, ∀ y ∈ inducedCompVerts Sbar D₂,
      3 ≤ (toroidalGrid n m).dist x y := by
  intro hmpos Sbar D₁ D₂ hne x hx y hy
  obtain ⟨hxS, hxD⟩ := mem_inducedCompVerts.mp hx
  obtain ⟨hyS, hyD⟩ := mem_inducedCompVerts.mp hy
  obtain ⟨u, huS, rfl⟩ := hxS
  obtain ⟨q, hqlen⟩ :=
    (toroidalGrid_connected hm).exists_walk_length_eq_dist (toroidalProj hmpos u) y
  obtain ⟨w, q', hw_proj, hq'len⟩ := toroidalWalk_lift hm q
  have hwS : w ∈ S := (toroidalProj_mem_image_iff hmpos hp w).mp (hw_proj.symm ▸ hyS)
  let C₁ := ((SimpleGraph.intLatticeGraph n).induce S).connectedComponentMk ⟨u, huS⟩
  let C₂ := ((SimpleGraph.intLatticeGraph n).induce S).connectedComponentMk ⟨w, hwS⟩
  have hCne : C₁ ≠ C₂ := by
    intro hEq
    obtain ⟨wk⟩ := SimpleGraph.ConnectedComponent.exact hEq
    have hreach : ((toroidalGrid n m).induce Sbar).Reachable
        ⟨toroidalProj hmpos u, ⟨u, huS, rfl⟩⟩ ⟨y, hyS⟩ :=
      ⟨(wk.map (toroidalProjInduceHom hm S)).copy
        (show (toroidalProjInduceHom hm S) ⟨u, huS⟩ = ⟨toroidalProj hmpos u, ⟨u, huS, rfl⟩⟩
          from rfl)
        (show (toroidalProjInduceHom hm S) ⟨w, hwS⟩ = ⟨y, hyS⟩ from Subtype.ext hw_proj)⟩
    exact hne (hxD.symm.trans ((SimpleGraph.ConnectedComponent.sound hreach).trans hyD))
  have h3 := hdist C₁ C₂ hCne u (mem_inducedCompVerts.mpr ⟨huS, rfl⟩) w
    (mem_inducedCompVerts.mpr ⟨hwS, rfl⟩)
  have hle := intL1Dist_le_walk_length q'
  omega

/-- Any toroidal $(1, 1)$-PTMC$[H_0, H_1]$ in `toroidalGrid n m` is a PDS of
`toroidalGrid n m`. -/
theorem isToroidalTwoRadiiPTMCWith_one_one_imp_isPDS {n : ℕ} {m : Fin n → ℕ}
    {H₀ H₁ : Set (Fin n → ℤ)} {Sbar : Set (∀ i : Fin n, Fin (m i))}
    (h : IsToroidalTwoRadiiPTMCWith n 1 1 m H₀ H₁ Sbar) :
    IsPDS (toroidalGrid n m) Sbar := by
  intro v hv
  obtain ⟨p, ⟨hiso, hvp⟩, hpuniq⟩ := (h.2.2.2.2.2.2 v).1
  obtain ⟨w, ⟨hwC, hwmin⟩, hwuniq⟩ := (h.2.2.2.2.2.2 v).2 p hiso hvp
  have hvp1 : v ∈ toroidalTruncSphere m (inducedCompVerts Sbar p.2) 1 := by
    rcases (by omega : p.1 = 0 ∨ p.1 = 1) with hp1 | hp1 <;> simpa [hp1] using hvp
  obtain ⟨u₀, hu₀C, hdu₀⟩ := mem_toroidalTruncSphere.mp hvp1
  have hdw : toroidalTruncDist m v w ≤ 1 := (hwmin u₀ hu₀C).trans hdu₀
  have hwS := inducedCompVerts_subset Sbar p.2 hwC
  have hne0 : toroidalTruncDist m v w ≠ 0 :=
    mt (toroidalTruncDist_eq_zero_iff v w).mp fun hEq ↦ hv (hEq ▸ hwS)
  refine ⟨w, ⟨hwS, (toroidalTruncDist_eq_one_iff_adj v w).mp (by omega)⟩, fun s ⟨hsS, hadj⟩ ↦ ?_⟩
  let Cs := ((toroidalGrid n m).induce Sbar).connectedComponentMk ⟨s, hsS⟩
  have hex_i : ∃ i : Fin 2,
      Nonempty ((SimpleGraph.intLatticeGraph n).induce (if i = 0 then H₀ else H₁) ≃g
        (toroidalGrid n m).induce (inducedCompVerts Sbar Cs)) := by
    rcases h.2.2.2.2.2.1 Cs with hiso0 | hiso1
    · exact ⟨0, hiso0⟩
    · exact ⟨1, hiso1⟩
  obtain ⟨i, hiso_i⟩ := hex_i
  have hvs : v ∈ toroidalTruncSphere m (inducedCompVerts Sbar Cs) (if i = 0 then 1 else 1) := by
    have hmem : v ∈ toroidalTruncSphere m (inducedCompVerts Sbar Cs) 1 :=
      mem_toroidalTruncSphere.mpr ⟨s, mem_inducedCompVerts.mpr ⟨hsS, rfl⟩,
        ((toroidalTruncDist_eq_one_iff_adj v s).mpr hadj).le⟩
    rcases (by omega : i = 0 ∨ i = 1) with hi | hi <;> simp [hi, hmem]
  have hsC : s ∈ inducedCompVerts Sbar p.2 :=
    (congrArg Prod.snd (hpuniq ⟨i, Cs⟩ ⟨hiso_i, hvs⟩)) ▸ mem_inducedCompVerts.mpr ⟨hsS, rfl⟩
  have hds1 : toroidalTruncDist m v s = 1 := (toroidalTruncDist_eq_one_iff_adj v s).mpr hadj
  refine hwuniq s ⟨hsC, fun w' hw'C ↦ ?_⟩
  have h0' : toroidalTruncDist m v w' ≠ 0 :=
    mt (toroidalTruncDist_eq_zero_iff v w').mp fun hEq ↦
      hv (hEq ▸ inducedCompVerts_subset Sbar p.2 hw'C)
  omega

end ToroidalGridSection

end Papers.arxiv_2107_13615
