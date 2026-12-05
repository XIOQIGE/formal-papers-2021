module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ol'ga Sipacheva, "The Covering Dimension of
   the Sorgenfrey Plane", arXiv:2110.08867, https://arxiv.org/abs/2110.08867. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Dimension.CoveringDimension
public import PaperLib.Topology.Dimension.CozeroCoveringDimension
public import PaperLib.Topology.Order.SorgenfreyLine
public import Papers.arxiv_2110_08867.SorgenfreyProperties

import PaperLib.SetTheory.Descriptive.BernsteinPartition

/-!
# Infinite Covering Dimension of the Sorgenfrey Plane

This module formalizes Sipacheva's main theorem proving that the Čech covering dimension of the
Sorgenfrey plane $S \times S$ is infinite ($\dim(S \times S) = \infty$):

1. **Bernstein anti-diagonal cover**:
   for any $n \in \mathbb{N}$ and any partition
   $B : \mathrm{Fin}\,(n + 2) \to \mathrm{Set}\,\mathbb{R}$ of $\mathbb{R}$ into pairwise disjoint
   Bernstein sets, define the finite open cover $\mathscr{U} = \{U_0, U_1, \dots, U_{n+2}\}$ of
   $S \times S$ by $U_0 = \{(x, y) : y < -x\}$ and
   $U_{i+1} = \bigcup_{x \in B_i} [x, \infty) \times [-x, \infty)$.
2. **Shrinking intersection and exhaustion**:
   any open shrinking $\mathscr{V} = \{V_0, \dots, V_{n+2}\}$ covering $S \times S$ satisfies
   $V_0 = U_0$, $V_{i+1} \cap D = U_{i+1} \cap D$, and exhaustions
   $B_i(k) = \{x \in B_i : [x, x + \frac{1}{k+1}) \times [-x, -x + \frac{1}{k+1}) \subseteq
   V_{i+1}\}$ that are monotone increasing in $k$ and cover $B_i$.
3. **Exact shrinking order and main theorem**:
   using `exists_nested_intervals_dense_inter`, locate a common $k$ and open interval $(a, b)$ on
   which every $B_i(k) \cap (a, b)$ is dense, pick
   $x_j \in B_j(k) \cap (a, \min(b, a + \frac{1}{k+1}))$, and show
   $(a + \frac{1}{k+1}, -a) \in \bigcap_{j=0}^{n+1} V_{j+1} \setminus V_0$, proving
   $\mathrm{ord}\,\mathscr{V} = n + 1$ and hence $\dim(S \times S) = \infty$.

## Main declarations

- `Papers.arxiv_2110_08867.sorgenfreyAntiDiagCover`:
  the $(n + 3)$-element Bernstein open cover of $S \times S$.
- `Papers.arxiv_2110_08867.isOpen_sorgenfreyAntiDiagCover`,
  `Papers.arxiv_2110_08867.iUnion_sorgenfreyAntiDiagCover`,
  `Papers.arxiv_2110_08867.disjoint_sorgenfreyAntiDiagCover_zero_succ`,
  `Papers.arxiv_2110_08867.sorgenfreyAntiDiagCover_succ_inter_antiDiagonal`:
  openness, covering, disjointness from $U_0$, and anti-diagonal trace of $\mathscr{U}$.
- `Papers.arxiv_2110_08867.sorgenfreyBoxRadiusSet`,
  `Papers.arxiv_2110_08867.sorgenfreyBoxRadiusSet_mono`,
  `Papers.arxiv_2110_08867.subset_iUnion_sorgenfreyBoxRadiusSet`:
  monotone exhaustions $B_i(k)$ of $B_i$ associated with an open shrinking $\mathscr{V}$.
- `Papers.arxiv_2110_08867.coverOrder_eq_succ_of_open_shrinking_sorgenfreyAntiDiagCover`:
  exact order $\mathrm{ord}\,\mathscr{V} = n + 1$ for every open shrinking $\mathscr{V}$ of
  $\mathscr{U}$.
- `Papers.arxiv_2110_08867.not_coveringDim_le_sorgenfreyPlane`,
  `Papers.arxiv_2110_08867.coveringDim_sorgenfreyPlane`:
  main theorem $\dim(S \times S) = \infty$.

## Source correspondence

- Paper: `main.tex` (`arXiv:2110.08867`, lines 145–232).
- `main.tex:180–194`: `sorgenfreyAntiDiagCover`, `isOpen_sorgenfreyAntiDiagCover`,
  `iUnion_sorgenfreyAntiDiagCover`.
- `main.tex:195–205`: `sorgenfreyShrinking_zero_eq`, `sorgenfreyShrinking_succ_inter_antiDiagonal`,
  `sorgenfreyBoxRadiusSet`, `sorgenfreyBoxRadiusSet_mono`, `subset_iUnion_sorgenfreyBoxRadiusSet`.
- `main.tex:207–232`: `coverOrder_eq_succ_of_open_shrinking_sorgenfreyAntiDiagCover`,
  `not_coveringDim_le_sorgenfreyPlane`, `coveringDim_sorgenfreyPlane`.

## Formalization notes

- At `main.tex:181–183`, complementing $n + 1$ arbitrary disjoint Bernstein sets need not produce a
  Bernstein set when $n \ge 1$; the formalization takes a pairwise disjoint $(n + 2)$-partition into
  Bernstein sets directly via `Descriptive.exists_fin_succ_partition_isBernsteinSet_real`.
- At `main.tex:200`, the displayed inequality $B_i(k) \subset B_i(m)$ for $m \le k$ is reversed
  compared to `main.tex:219, 225`; `sorgenfreyBoxRadiusSet_mono` proves $B_i(m) \subseteq B_i(k)$
  for $m \le k$.
- At `main.tex:220`, $(a_j, b_i)$ is a typographical slip for $(a_j, b_j)$.
-/

public section

namespace Papers.arxiv_2110_08867

open Descriptive Function Set TopologicalSpace Topology

section BernsteinCover

/-- The $(n + 3)$-element Bernstein open cover $\mathscr{U} = \{U_0, U_1, \dots, U_{n+2}\}$ of
the Sorgenfrey plane $S \times S$ associated to a family $B : \mathrm{Fin}\,(n + 2) \to
\mathrm{Set}\,\mathbb{R}$: $U_0 = \{(x, y) : y < -x\}$ and
$U_{i+1} = \bigcup_{x \in B_i} [x, \infty) \times [-x, \infty)$. -/
@[expose] noncomputable def sorgenfreyAntiDiagCover {n : ℕ} (B : Fin (n + 2) → Set ℝ) :
    Fin (n + 3) → Set (SorgenfreyLine × SorgenfreyLine) :=
  Fin.cases {p | p.2.toReal < -p.1.toReal}
    fun i ↦ ⋃ x ∈ B i,
      Set.Ici (SorgenfreyLine.ofReal x) ×ˢ Set.Ici (SorgenfreyLine.ofReal (-x))

/-- Evaluation of `sorgenfreyAntiDiagCover` at index `0`. -/
@[simp, grind =]
theorem sorgenfreyAntiDiagCover_zero {n : ℕ} (B : Fin (n + 2) → Set ℝ) :
    sorgenfreyAntiDiagCover B 0 = {p | p.2.toReal < -p.1.toReal} :=
  rfl

/-- Evaluation of `sorgenfreyAntiDiagCover` at successor index `i.succ`. -/
@[simp, grind =]
theorem sorgenfreyAntiDiagCover_succ {n : ℕ} (B : Fin (n + 2) → Set ℝ) (i : Fin (n + 2)) :
    sorgenfreyAntiDiagCover B i.succ =
      ⋃ x ∈ B i, Set.Ici (SorgenfreyLine.ofReal x) ×ˢ Set.Ici (SorgenfreyLine.ofReal (-x)) :=
  rfl

/-- Each member of `sorgenfreyAntiDiagCover B` is open in $S \times S$. -/
theorem isOpen_sorgenfreyAntiDiagCover {n : ℕ} (B : Fin (n + 2) → Set ℝ) (i : Fin (n + 3)) :
    IsOpen (sorgenfreyAntiDiagCover B i) := by
  induction i using Fin.cases with
  | zero =>
    rw [sorgenfreyAntiDiagCover_zero]
    exact isOpen_lt (SorgenfreyLine.continuous_toReal.comp continuous_snd)
      (SorgenfreyLine.continuous_toReal.comp continuous_fst).neg
  | succ j =>
    rw [sorgenfreyAntiDiagCover_succ]
    refine isOpen_biUnion fun x _ ↦
      (SorgenfreyLine.isOpen_Ici (SorgenfreyLine.ofReal x)).prod
        (SorgenfreyLine.isOpen_Ici (SorgenfreyLine.ofReal (-x)))

/-- If $B$ covers $\mathbb{R}$, then `sorgenfreyAntiDiagCover B` covers $S \times S$. -/
theorem iUnion_sorgenfreyAntiDiagCover {n : ℕ} {B : Fin (n + 2) → Set ℝ}
    (hB_cov : (⋃ i, B i) = Set.univ) :
    (⋃ i, sorgenfreyAntiDiagCover B i) = Set.univ := by
  refine eq_univ_of_forall fun p ↦ ?_
  by_cases hlt : p.2.toReal < -p.1.toReal
  · exact mem_iUnion.mpr ⟨0, by simpa using hlt⟩
  · have hle : -p.1.toReal ≤ p.2.toReal := not_lt.mp hlt
    have hp_mem : p.1.toReal ∈ ⋃ i, B i := hB_cov ▸ mem_univ p.1.toReal
    obtain ⟨j, hj⟩ := mem_iUnion.mp hp_mem
    refine mem_iUnion.mpr ⟨j.succ, ?_⟩
    rw [sorgenfreyAntiDiagCover_succ]
    refine mem_biUnion hj ⟨?_, ?_⟩
    · simp only [mem_Ici]
      rw [← SorgenfreyLine.toReal_le_toReal, SorgenfreyLine.toReal_ofReal]
    · simp only [mem_Ici]
      rw [← SorgenfreyLine.toReal_le_toReal, SorgenfreyLine.toReal_ofReal]
      exact hle

/-- The zeroth cover set $U_0 = \{(x, y) : y < -x\}$ is disjoint from every successor cover set
$U_{i+1}$. -/
theorem disjoint_sorgenfreyAntiDiagCover_zero_succ {n : ℕ} (B : Fin (n + 2) → Set ℝ)
    (i : Fin (n + 2)) :
    Disjoint (sorgenfreyAntiDiagCover B 0) (sorgenfreyAntiDiagCover B i.succ) := by
  rw [Set.disjoint_left]
  intro p hp0 hpi
  rw [sorgenfreyAntiDiagCover_zero] at hp0
  rw [sorgenfreyAntiDiagCover_succ] at hpi
  obtain ⟨x, -, hx_le, hy_le⟩ := mem_iUnion₂.mp hpi
  have hx' : x ≤ p.1.toReal := by simpa using SorgenfreyLine.toReal_le_toReal.mpr hx_le
  have hy' : -x ≤ p.2.toReal := by simpa using SorgenfreyLine.toReal_le_toReal.mpr hy_le
  have hp0' : p.2.toReal < -p.1.toReal := hp0
  linarith

/-- On the anti-diagonal $D$, $U_{i+1} \cap D = \{(x, -x) : x \in B_i\}$. -/
theorem sorgenfreyAntiDiagCover_succ_inter_antiDiagonal {n : ℕ} (B : Fin (n + 2) → Set ℝ)
    (i : Fin (n + 2)) :
    sorgenfreyAntiDiagCover B i.succ ∩ sorgenfreyAntiDiagonal =
      (fun x : ℝ ↦ (SorgenfreyLine.ofReal x, SorgenfreyLine.ofReal (-x))) '' B i := by
  ext p
  simp only [mem_inter_iff, mem_sorgenfreyAntiDiagonal_iff, sorgenfreyAntiDiagCover_succ,
    mem_iUnion, mem_prod, mem_Ici, exists_prop, mem_image]
  constructor
  · rintro ⟨⟨x, hxB, hx_le, hy_le⟩, hpD⟩
    have hx' : x ≤ p.1.toReal := by simpa using SorgenfreyLine.toReal_le_toReal.mpr hx_le
    have hy' : -x ≤ p.2.toReal := by simpa using SorgenfreyLine.toReal_le_toReal.mpr hy_le
    have hpx : x = p.1.toReal := by linarith
    refine ⟨x, hxB, Prod.ext ?_ ?_⟩
    · exact SorgenfreyLine.ext (by simpa using hpx)
    · exact SorgenfreyLine.ext (by simpa [hpD] using congrArg Neg.neg hpx)
  · rintro ⟨x, hxB, rfl⟩
    exact ⟨⟨x, hxB, le_rfl, le_rfl⟩, by simp⟩

/-- In any covering shrinking $\mathscr{V}$ of `sorgenfreyAntiDiagCover B`, the zeroth set is
forced to satisfy $V_0 = U_0$. -/
theorem sorgenfreyShrinking_zero_eq {n : ℕ} {B : Fin (n + 2) → Set ℝ}
    {V : Fin (n + 3) → Set (SorgenfreyLine × SorgenfreyLine)}
    (hVU : ∀ i, V i ⊆ sorgenfreyAntiDiagCover B i) (hV_cov : (⋃ i, V i) = Set.univ) :
    V 0 = sorgenfreyAntiDiagCover B 0 := by
  refine Subset.antisymm (hVU 0) fun p hp0 ↦ ?_
  obtain ⟨i, hpi⟩ := mem_iUnion.mp (hV_cov ▸ mem_univ p)
  induction i using Fin.cases with
  | zero => exact hpi
  | succ j =>
    exact False.elim (Set.disjoint_left.mp (disjoint_sorgenfreyAntiDiagCover_zero_succ B j)
      hp0 (hVU j.succ hpi))

/-- In any covering shrinking $\mathscr{V}$ of `sorgenfreyAntiDiagCover B` where $B$ is pairwise
disjoint, each $V_{i+1}$ has the exact same trace on the anti-diagonal $D$ as $U_{i+1}$. -/
theorem sorgenfreyShrinking_succ_inter_antiDiagonal {n : ℕ} {B : Fin (n + 2) → Set ℝ}
    (hB_disj : Pairwise (Disjoint on B))
    {V : Fin (n + 3) → Set (SorgenfreyLine × SorgenfreyLine)}
    (hVU : ∀ i, V i ⊆ sorgenfreyAntiDiagCover B i) (hV_cov : (⋃ i, V i) = Set.univ)
    (i : Fin (n + 2)) :
    V i.succ ∩ sorgenfreyAntiDiagonal =
      (fun x : ℝ ↦ (SorgenfreyLine.ofReal x, SorgenfreyLine.ofReal (-x))) '' B i := by
  refine Subset.antisymm ?_ ?_
  · rw [← sorgenfreyAntiDiagCover_succ_inter_antiDiagonal B i]
    exact Set.inter_subset_inter_left sorgenfreyAntiDiagonal (hVU i.succ)
  · rintro _ ⟨x, hxB, rfl⟩
    refine ⟨?_, by simp⟩
    obtain ⟨m, hm⟩ :=
      mem_iUnion.mp (hV_cov ▸ mem_univ (SorgenfreyLine.ofReal x, SorgenfreyLine.ofReal (-x)))
    induction m using Fin.cases with
    | zero =>
      have hm0 := hVU 0 hm
      rw [sorgenfreyAntiDiagCover_zero] at hm0
      simp only [mem_ofPred_eq, SorgenfreyLine.toReal_ofReal] at hm0
      exact absurd hm0 (lt_irrefl _)
    | succ j =>
      have hmj : (SorgenfreyLine.ofReal x, SorgenfreyLine.ofReal (-x)) ∈
          sorgenfreyAntiDiagCover B j.succ ∩ sorgenfreyAntiDiagonal :=
        ⟨hVU j.succ hm, by simp⟩
      rw [sorgenfreyAntiDiagCover_succ_inter_antiDiagonal B j] at hmj
      obtain ⟨y, hyB, hy_eq⟩ := hmj
      have hxy : x = y := by
        simpa using congrArg (fun p : SorgenfreyLine × SorgenfreyLine ↦ p.1.toReal) hy_eq.symm
      rcases eq_or_ne j i with rfl | hne
      · exact hm
      · exact False.elim (Set.disjoint_left.mp (hB_disj hne) (hxy ▸ hyB) hxB)

end BernsteinCover

section ExhaustionAndOrder

/-- The exhaustion subset $B_i(k)$ consisting of all $x \in B_i$ whose $\frac{1}{k+1} \times
\frac{1}{k+1}$ Sorgenfrey basic square at $(x, -x)$ lies inside $V_{i+1}$. -/
@[expose] def sorgenfreyBoxRadiusSet {n : ℕ}
    (V : Fin (n + 3) → Set (SorgenfreyLine × SorgenfreyLine))
    (B : Fin (n + 2) → Set ℝ) (i : Fin (n + 2)) (k : ℕ) : Set ℝ :=
  {x ∈ B i |
    Set.Ico (SorgenfreyLine.ofReal x) (SorgenfreyLine.ofReal (x + 1 / ((k : ℝ) + 1))) ×ˢ
      Set.Ico (SorgenfreyLine.ofReal (-x))
        (SorgenfreyLine.ofReal (-x + 1 / ((k : ℝ) + 1))) ⊆ V i.succ}

/-- Membership characterization for `sorgenfreyBoxRadiusSet`. -/
@[simp, grind =]
theorem mem_sorgenfreyBoxRadiusSet_iff {n : ℕ}
    {V : Fin (n + 3) → Set (SorgenfreyLine × SorgenfreyLine)}
    {B : Fin (n + 2) → Set ℝ} {i : Fin (n + 2)} {k : ℕ} {x : ℝ} :
    x ∈ sorgenfreyBoxRadiusSet V B i k ↔
      x ∈ B i ∧
        Set.Ico (SorgenfreyLine.ofReal x) (SorgenfreyLine.ofReal (x + 1 / ((k : ℝ) + 1))) ×ˢ
          Set.Ico (SorgenfreyLine.ofReal (-x))
            (SorgenfreyLine.ofReal (-x + 1 / ((k : ℝ) + 1))) ⊆ V i.succ :=
  Iff.rfl

/-- `sorgenfreyBoxRadiusSet V B i` is monotone increasing in `k` (`B_i(m) ⊆ B_i(k)` for
`m ≤ k`). -/
theorem sorgenfreyBoxRadiusSet_mono {n : ℕ}
    (V : Fin (n + 3) → Set (SorgenfreyLine × SorgenfreyLine))
    (B : Fin (n + 2) → Set ℝ) (i : Fin (n + 2)) ⦃m k : ℕ⦄ (hmk : m ≤ k) :
    sorgenfreyBoxRadiusSet V B i m ⊆ sorgenfreyBoxRadiusSet V B i k := by
  intro x hx
  rw [mem_sorgenfreyBoxRadiusSet_iff] at hx ⊢
  refine ⟨hx.1, Subset.trans (Set.prod_mono ?_ ?_) hx.2⟩ <;>
    · refine Set.Ico_subset_Ico_right ?_
      rw [← SorgenfreyLine.toReal_le_toReal, SorgenfreyLine.toReal_ofReal,
        SorgenfreyLine.toReal_ofReal]
      have hden : (m : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmk 1
      exact add_le_add_right (one_div_le_one_div_of_le (by positivity) hden) _

/-- When $\mathscr{V}$ is an open shrinking covering $S \times S$ of `sorgenfreyAntiDiagCover B`
for pairwise disjoint $B$, each $B_i$ is exhausted by $\bigcup_{k \in \mathbb{N}} B_i(k)$. -/
theorem subset_iUnion_sorgenfreyBoxRadiusSet {n : ℕ} {B : Fin (n + 2) → Set ℝ}
    (hB_disj : Pairwise (Disjoint on B))
    {V : Fin (n + 3) → Set (SorgenfreyLine × SorgenfreyLine)}
    (hVo : ∀ i, IsOpen (V i)) (hVU : ∀ i, V i ⊆ sorgenfreyAntiDiagCover B i)
    (hV_cov : (⋃ i, V i) = Set.univ) (i : Fin (n + 2)) :
    B i ⊆ ⋃ k : ℕ, sorgenfreyBoxRadiusSet V B i k := by
  intro x hxB
  have hxV : (SorgenfreyLine.ofReal x, SorgenfreyLine.ofReal (-x)) ∈ V i.succ := by
    have hmem : (SorgenfreyLine.ofReal x, SorgenfreyLine.ofReal (-x)) ∈
        (fun y : ℝ ↦ (SorgenfreyLine.ofReal y, SorgenfreyLine.ofReal (-y))) '' B i :=
      ⟨x, hxB, rfl⟩
    rw [← sorgenfreyShrinking_succ_inter_antiDiagonal hB_disj hVU hV_cov i] at hmem
    exact hmem.1
  obtain ⟨U₁, U₂, hU₁o, hU₂o, hx₁, hx₂, hprod⟩ :=
    isOpen_prod_iff.mp (hVo i.succ) _ _ hxV
  obtain ⟨k₁, -, hk₁⟩ :=
    (SorgenfreyLine.hasBasis_nhds_Ico_nat (SorgenfreyLine.ofReal x)).mem_iff.mp
      (hU₁o.mem_nhds hx₁)
  obtain ⟨k₂, -, hk₂⟩ :=
    (SorgenfreyLine.hasBasis_nhds_Ico_nat (SorgenfreyLine.ofReal (-x))).mem_iff.mp
      (hU₂o.mem_nhds hx₂)
  let k := max k₁ k₂
  refine mem_iUnion.mpr ⟨k, hxB, Subset.trans (Set.prod_mono ?_ ?_) hprod⟩
  · refine (Set.Ico_subset_Ico_right ?_).trans hk₁
    rw [← SorgenfreyLine.toReal_le_toReal, SorgenfreyLine.toReal_add,
      SorgenfreyLine.toReal_ofReal, SorgenfreyLine.toReal_ofReal, SorgenfreyLine.toReal_ofReal]
    have hk1 : (k₁ : ℝ) + 1 ≤ (k : ℝ) + 1 :=
      by exact_mod_cast Nat.add_le_add_right (le_max_left k₁ k₂) 1
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity) hk1) x
  · refine (Set.Ico_subset_Ico_right ?_).trans hk₂
    rw [← SorgenfreyLine.toReal_le_toReal, SorgenfreyLine.toReal_add,
      SorgenfreyLine.toReal_ofReal, SorgenfreyLine.toReal_ofReal, SorgenfreyLine.toReal_ofReal]
    have hk2 : (k₂ : ℝ) + 1 ≤ (k : ℝ) + 1 :=
      by exact_mod_cast Nat.add_le_add_right (le_max_right k₁ k₂) 1
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity) hk2) (-x)

/-- **Exact shrinking order lemma**: if
$B : \mathrm{Fin}\,(n + 2) \to \mathrm{Set}\,\mathbb{R}$ is a pairwise disjoint family of Bernstein
sets covering $\mathbb{R}$, then every open shrinking $\mathscr{V} = \{V_0, \dots, V_{n+2}\}$ of
`sorgenfreyAntiDiagCover B` covering $S \times S$ has exact cover order
$\mathrm{ord}\,\mathscr{V} = n + 1$. -/
theorem coverOrder_eq_succ_of_open_shrinking_sorgenfreyAntiDiagCover {n : ℕ}
    {B : Fin (n + 2) → Set ℝ} (hB : ∀ i, IsBernsteinSet (B i))
    (hB_disj : Pairwise (Disjoint on B))
    {V : Fin (n + 3) → Set (SorgenfreyLine × SorgenfreyLine)}
    (hVo : ∀ i, IsOpen (V i)) (hVU : ∀ i, V i ⊆ sorgenfreyAntiDiagCover B i)
    (hV_cov : (⋃ i, V i) = Set.univ) :
    coverOrder V = ((n + 1 : ℕ) : WithBot ℕ∞) := by
  let C : Fin (n + 2) → ℕ → Set ℝ := sorgenfreyBoxRadiusSet V B
  obtain ⟨kseq, aseq, bseq, -, hab, -, hcl⟩ :=
    exists_nested_intervals_dense_inter (n + 1) B hB C
      (fun i ⦃p q⦄ hpq ↦ sorgenfreyBoxRadiusSet_mono V B i hpq)
      (fun i ↦ subset_iUnion_sorgenfreyBoxRadiusSet hB_disj hVo hVU hV_cov i)
  let a : ℝ := aseq (Fin.last (n + 1))
  let b : ℝ := bseq (Fin.last (n + 1))
  let k : ℕ := kseq (Fin.last (n + 1))
  have hab' : a < b := hab (Fin.last (n + 1))
  have hcl' : ∀ j : Fin (n + 2), closure (C j k ∩ Set.Ioo a b) = Set.Icc a b :=
    fun j ↦ hcl (Fin.last (n + 1)) j (Fin.le_last j)
  let r : ℝ := 1 / ((k : ℝ) + 1)
  have hr_pos : 0 < r := by positivity
  let upper : ℝ := min b (a + r)
  have hupper : a < upper := lt_min hab' (lt_add_of_pos_right a hr_pos)
  let mid : ℝ := (a + upper) / 2
  have hmid_gt : a < mid := by dsimp only [mid]; linarith
  have hmid_lt : mid < upper := by dsimp only [mid]; linarith
  have hmid_mem : mid ∈ Set.Icc a b :=
    ⟨hmid_gt.le, hmid_lt.le.trans (min_le_left _ _)⟩
  let pt : SorgenfreyLine × SorgenfreyLine :=
    (SorgenfreyLine.ofReal (a + r), SorgenfreyLine.ofReal (-a))
  have hpt_succ : ∀ j : Fin (n + 2), pt ∈ V j.succ := by
    intro j
    have hmid_cl : mid ∈ closure (C j k ∩ Set.Ioo a b) := by
      rw [hcl' j]
      exact hmid_mem
    obtain ⟨xj, hxj_open, hxj_mem⟩ :=
      mem_closure_iff.mp hmid_cl (Set.Ioo a upper) isOpen_Ioo ⟨hmid_gt, hmid_lt⟩
    have hxj_gt_a : a < xj := hxj_open.1
    have hxj_lt_ar : xj < a + r := hxj_open.2.trans_le (min_le_right _ _)
    refine hxj_mem.1.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [← SorgenfreyLine.toReal_le_toReal, SorgenfreyLine.toReal_ofReal,
        SorgenfreyLine.toReal_ofReal]
      exact hxj_lt_ar.le
    · rw [← SorgenfreyLine.toReal_lt_toReal, SorgenfreyLine.toReal_ofReal,
        SorgenfreyLine.toReal_ofReal]
      linarith
    · rw [← SorgenfreyLine.toReal_le_toReal, SorgenfreyLine.toReal_ofReal,
        SorgenfreyLine.toReal_ofReal]
      linarith
    · rw [← SorgenfreyLine.toReal_lt_toReal, SorgenfreyLine.toReal_ofReal,
        SorgenfreyLine.toReal_ofReal]
      linarith
  have hpt_zero : pt ∉ V 0 := by
    intro h0
    have h0' := hVU 0 h0
    rw [sorgenfreyAntiDiagCover_zero] at h0'
    simp only [pt, mem_ofPred_eq, SorgenfreyLine.toReal_ofReal] at h0'
    linarith
  rw [coverOrder_eq_iff_forall_ncard_le]
  refine ⟨fun p ↦ ?_, pt, ?_⟩
  · by_cases hp0 : p ∈ V 0
    · have hsub : {i : Fin (n + 3) | p ∈ V i} ⊆ {0} := by
        intro i hi
        induction i using Fin.cases with
        | zero => rfl
        | succ j =>
          exact False.elim (Set.disjoint_left.mp (disjoint_sorgenfreyAntiDiagCover_zero_succ B j)
            (hVU 0 hp0) (hVU j.succ hi))
      calc {i : Fin (n + 3) | p ∈ V i}.ncard
          ≤ ({0} : Set (Fin (n + 3))).ncard := Set.ncard_le_ncard hsub
        _ = 1 := Set.ncard_singleton 0
        _ ≤ (n + 1) + 1 := by omega
    · have hsub : {i : Fin (n + 3) | p ∈ V i} ⊆ Set.range Fin.succ := by
        intro i hi
        induction i using Fin.cases with
        | zero => exact absurd hi hp0
        | succ j => exact ⟨j, rfl⟩
      calc {i : Fin (n + 3) | p ∈ V i}.ncard
          ≤ (Set.range (Fin.succ : Fin (n + 2) → Fin (n + 3))).ncard := Set.ncard_le_ncard hsub
        _ = (Fin.succ '' (Set.univ : Set (Fin (n + 2)))).ncard := by rw [Set.image_univ]
        _ ≤ (Set.univ : Set (Fin (n + 2))).ncard := Set.ncard_image_le
        _ = (n + 1) + 1 := by simp [Set.ncard_univ]
  · have heq :
        {i : Fin (n + 3) | pt ∈ V i} = Set.range (Fin.succ : Fin (n + 2) → Fin (n + 3)) := by
      ext i
      induction i using Fin.cases with
      | zero =>
        simp [hpt_zero]
      | succ j =>
        simp [hpt_succ j]
    rw [heq, ← Set.image_univ,
      Set.ncard_image_of_injective Set.univ (Fin.succ_injective (n := n + 2)),
      Set.ncard_univ, Nat.card_fin]

end ExhaustionAndOrder

section MainTheorem

/-- The covering dimension of the Sorgenfrey plane $S \times S$ is not bounded above by any
natural number $n$. -/
theorem not_coveringDim_le_sorgenfreyPlane (n : ℕ) :
    ¬ coveringDim (SorgenfreyLine × SorgenfreyLine) ≤ n := by
  intro hle
  obtain ⟨B, hB_disj, hB_cov, hB⟩ := exists_fin_succ_partition_isBernsteinSet_real n
  obtain ⟨V, hVo, hVU, hV_cov, hV_ord⟩ :=
    coveringDim_le_iff_forall_isOpen_cover_exists_shrinking.mp hle (n + 3)
      (sorgenfreyAntiDiagCover B) (isOpen_sorgenfreyAntiDiagCover B)
      (iUnion_sorgenfreyAntiDiagCover hB_cov)
  have hord := coverOrder_eq_succ_of_open_shrinking_sorgenfreyAntiDiagCover
    hB hB_disj hVo hVU hV_cov
  rw [hord] at hV_ord
  have hle_nat : n + 1 ≤ n := by exact_mod_cast hV_ord
  omega

/-- **Main Theorem**: The Čech covering dimension of the Sorgenfrey plane $S \times S$ is
infinite ($\dim(S \times S) = \infty$). -/
theorem coveringDim_sorgenfreyPlane :
    coveringDim (SorgenfreyLine × SorgenfreyLine) = ⊤ := by
  rw [coveringDim_eq_top_iff, hasFiniteCoveringDim_iff]
  rintro ⟨n, hn⟩
  exact not_coveringDim_le_sorgenfreyPlane n (coveringDim_le_iff.mpr hn)

end MainTheorem

end Papers.arxiv_2110_08867
