module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherry H. F. Yan, Lihong Yang, Yunwei
   Huang, Xue Zhu, "Quasi-Stirling Permutations on Multisets", arXiv:2106.04348,
   https://arxiv.org/abs/2106.04348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04348.Defs

import Mathlib.Data.List.DropRight

/-!
# Disjoint Path and Cycle Notation for Partial Permutations

Disjoint path and cycle decompositions for partial permutations $\sigma \in \mathcal{J}_{n+m-1, m}$
and existence and uniqueness of their standard representation, formalized under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2106_04348.IsCycleOf`, `Papers.arxiv_2106_04348.IsPathOf`,
  `Papers.arxiv_2106_04348.PathCycleDecomp`,
  `Papers.arxiv_2106_04348.PathCycleDecomp.IsStandard`: disjoint path and cycle notation
  $\sigma = P_1 \dots P_s C_1 \dots C_t$ and its standard ordering.
* `Papers.arxiv_2106_04348.IsPathOf.init_lt_and_foldr_max_eq_wordLast`,
  `Papers.arxiv_2106_04348.PathCycleDecomp.IsStandard.paths_wordLast_eq`,
  `Papers.arxiv_2106_04348.PathCycleDecomp.IsStandard.paths_length_eq`: characterization of path
  entries and terminal maxima $n, n + 1, \dots, n + m - 1$ in a standard decomposition.
* `Papers.arxiv_2106_04348.pathCycleDecomp_nodup_and_disjoint`,
  `Papers.arxiv_2106_04348.pathCycleDecomp_mem_range`,
  `Papers.arxiv_2106_04348.pathCycleDecomp_unique_of_isStandard`: disjointness, range bounds,
  and uniqueness of standard decompositions.
* `Papers.arxiv_2106_04348.existsUnique_isStandard_pathCycleDecomp`,
  `Papers.arxiv_2106_04348.stdPathCycleDecomp`,
  `Papers.arxiv_2106_04348.stdPathCycleDecomp_isStandard`,
  `Papers.arxiv_2106_04348.eq_stdPathCycleDecomp_of_isStandard`: existence and uniqueness of the
  standard disjoint path and cycle decomposition of every $\sigma \in \mathcal{J}_{n+m-1, m}$.

## Source correspondence

* `stirling-bi-arxiv.tex` (`arXiv:2106.04348`, lines 417–420):
  Section 3 disjoint path and cycle notation and standard representation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_04348

/-! ### Part 1: Disjoint path and cycle notation and standard representation -/

/-- A sequence $c = (a_1, \dots, a_k)$ is a *cycle* of $\sigma$ if $c$ is nonempty and
duplicate-free, every entry lies in $\{1, \dots, |\sigma|\}$, and $\sigma_{a_i} = a_{i+1}$
with $a_{k+1} = a_1$. -/
def IsCycleOf (σ c : List ℕ) : Prop :=
  c ≠ [] ∧ c.Nodup ∧ (∀ a ∈ c, 1 ≤ a ∧ a ≤ σ.length) ∧
    ∀ (i : Fin c.length) (hi : 1 ≤ c[i] ∧ c[i] ≤ σ.length),
      σ[c[i] - 1]'(by omega) = c[(i.val + 1) % c.length]'(Nat.mod_lt _ (Fin.pos i))

theorem isCycleOf_def (σ c : List ℕ) : IsCycleOf σ c ↔
    c ≠ [] ∧ c.Nodup ∧ (∀ a ∈ c, 1 ≤ a ∧ a ≤ σ.length) ∧
      ∀ (i : Fin c.length) (hi : 1 ≤ c[i] ∧ c[i] ≤ σ.length),
        σ[c[i] - 1]'(by omega) = c[(i.val + 1) % c.length]'(Nat.mod_lt _ (Fin.pos i)) := by rfl

/-- A sequence $p = \langle a_1, \dots, a_k \rangle$ is a *path* of $\sigma$ if $p$ is nonempty
and duplicate-free, $\sigma_{a_i} = a_{i+1}$ for $1 \le i < k$, and $a_k \ge n$. -/
def IsPathOf (n : ℕ) (σ p : List ℕ) : Prop :=
  p ≠ [] ∧ p.Nodup ∧
    (∀ (i : ℕ) (hi : i + 1 < p.length),
      1 ≤ p[i]'(by omega) ∧ p[i]'(by omega) ≤ σ.length ∧
        ∀ hbd : 1 ≤ p[i]'(by omega) ∧ p[i]'(by omega) ≤ σ.length,
          σ[p[i] - 1]'(by omega) = p[i + 1]) ∧
    n ≤ wordLast p

theorem isPathOf_def (n : ℕ) (σ p : List ℕ) : IsPathOf n σ p ↔
    p ≠ [] ∧ p.Nodup ∧
      (∀ (i : ℕ) (hi : i + 1 < p.length),
        1 ≤ p[i]'(by omega) ∧ p[i]'(by omega) ≤ σ.length ∧
          ∀ hbd : 1 ≤ p[i]'(by omega) ∧ p[i]'(by omega) ≤ σ.length,
            σ[p[i] - 1]'(by omega) = p[i + 1]) ∧
      n ≤ wordLast p := by rfl

/-- Disjoint path and cycle decomposition $\sigma = P_1 \dots P_s C_1 \dots C_t$ of a partial
permutation $\sigma \in \mathcal{J}_{n+m-1, m}$. -/
@[ext]
structure PathCycleDecomp (n m : ℕ) (σ : List ℕ) where
  /-- The list of paths $P_1, \dots, P_s$. -/
  paths : List (List ℕ)
  /-- The list of cycles $C_1, \dots, C_t$. -/
  cycles : List (List ℕ)
  /-- Every path satisfies `IsPathOf n σ`. -/
  isPath : ∀ p ∈ paths, IsPathOf n σ p
  /-- Every cycle satisfies `IsCycleOf σ`. -/
  isCycle : ∀ c ∈ cycles, IsCycleOf σ c
  /-- The entries of all paths and cycles partition $\{1, \dots, n + m - 1\}$. -/
  partition :
    (Multiset.ofList (paths.map Multiset.ofList)).sum +
      (Multiset.ofList (cycles.map Multiset.ofList)).sum = (Finset.Icc 1 (n + m - 1)).val

/-- Standard representation condition for a disjoint path and cycle decomposition:
(a) paths are ordered by strictly increasing largest element, (b) each cycle begins with its
smallest element, and (c) cycles are ordered by strictly decreasing smallest element. -/
def PathCycleDecomp.IsStandard {n m : ℕ} {σ : List ℕ} (d : PathCycleDecomp n m σ) : Prop :=
  (d.paths.map fun p ↦ p.foldr max 0).SortedLT ∧
    (∀ c ∈ d.cycles, ∀ x ∈ c, wordFirst c ≤ x) ∧
    (d.cycles.map wordFirst).SortedGT

theorem PathCycleDecomp.isStandard_def {n m : ℕ} {σ : List ℕ} (d : PathCycleDecomp n m σ) :
    d.IsStandard ↔
      (d.paths.map fun p ↦ p.foldr max 0).SortedLT ∧
        (∀ c ∈ d.cycles, ∀ x ∈ c, wordFirst c ≤ x) ∧
        (d.cycles.map wordFirst).SortedGT := by rfl

/-! ### Helper lemmas for paths, cycles, and standard decomposition -/

private theorem mem_Icc_iff_nat {a b x : ℕ} :
    x ∈ (Finset.Icc a b).val ↔ a ≤ x ∧ x ≤ b := by
  rw [Finset.mem_val, Finset.mem_Icc]

/-- Multiplicity of `x` in the multiset sum of a list of lists. -/
theorem multiset_sum_map_ofList_count (ls : List (List ℕ)) (x : ℕ) :
    (Multiset.ofList (ls.map Multiset.ofList)).sum.count x = (ls.map fun l ↦ l.count x).sum := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    change (Multiset.ofList l + (Multiset.ofList (ls.map Multiset.ofList)).sum).count x = _
    rw [Multiset.count_add, Multiset.coe_count, ih]; simp

/-- Membership in the multiset sum of a list of lists. -/
theorem mem_sum_map_ofList {ls : List (List ℕ)} {x : ℕ} :
    x ∈ (Multiset.ofList (ls.map Multiset.ofList)).sum ↔ ∃ l ∈ ls, x ∈ l := by
  rw [← Multiset.count_pos, multiset_sum_map_ofList_count]
  induction ls with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_pos_iff_pos_or_pos, List.count_pos_iff,
      List.mem_cons]
    constructor
    · rintro (h | h)
      · exact ⟨l, Or.inl rfl, h⟩
      · obtain ⟨l', hl', hx⟩ := ih.mp h; exact ⟨l', Or.inr hl', hx⟩
    · rintro ⟨l', rfl | hl', hx⟩
      · exact Or.inl hx
      · exact Or.inr (ih.mpr ⟨l', hl', hx⟩)

/-- Duplicate-freeness of the multiset sum of a list of lists is equivalent to each member being
duplicate-free and the list being pairwise disjoint. -/
theorem nodup_sum_map_ofList_iff {ls : List (List ℕ)} :
    (Multiset.ofList (ls.map Multiset.ofList)).sum.Nodup ↔
      (∀ l ∈ ls, l.Nodup) ∧ ls.Pairwise List.Disjoint := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    change (Multiset.ofList l + (Multiset.ofList (ls.map Multiset.ofList)).sum).Nodup ↔ _
    rw [Multiset.nodup_add, Multiset.coe_nodup, ih, Multiset.disjoint_left]
    simp only [List.mem_cons, forall_eq_or_imp, List.pairwise_cons, Multiset.mem_coe,
      mem_sum_map_ofList]
    refine ⟨fun ⟨hl, ⟨hls, hpw⟩, hdisj⟩ ↦ ⟨⟨hl, hls⟩,
      fun l' hl' x hxl hxl' ↦ hdisj hxl ⟨l', hl', hxl'⟩, hpw⟩,
      fun ⟨⟨hl, hls⟩, hdisj, hpw⟩ ↦ ⟨hl, ⟨hls, hpw⟩,
      fun {x} hxl ⟨l', hl', hxl'⟩ ↦ hdisj l' hl' hxl hxl'⟩⟩

/-- In a `PathCycleDecomp`, the paths are pairwise disjoint, the cycles are pairwise disjoint, and
every path is disjoint from every cycle. -/
theorem pathCycleDecomp_nodup_and_disjoint {n m : ℕ} {σ : List ℕ}
    (d : PathCycleDecomp n m σ) :
    d.paths.Pairwise List.Disjoint ∧ d.cycles.Pairwise List.Disjoint ∧
      (∀ p ∈ d.paths, ∀ c ∈ d.cycles, List.Disjoint p c) := by
  have hnd : ((Multiset.ofList (d.paths.map Multiset.ofList)).sum +
      (Multiset.ofList (d.cycles.map Multiset.ofList)).sum).Nodup := by
    rw [d.partition]; exact (Finset.Icc 1 (n + m - 1)).nodup
  rw [Multiset.nodup_add] at hnd
  rcases hnd with ⟨hp_nd, hc_nd, hpc_disj⟩
  rw [nodup_sum_map_ofList_iff] at hp_nd hc_nd
  rw [Multiset.disjoint_left] at hpc_disj
  refine ⟨hp_nd.2, hc_nd.2, fun p hp c hc x hxp hxc ↦
    hpc_disj (mem_sum_map_ofList.mpr ⟨p, hp, hxp⟩) (mem_sum_map_ofList.mpr ⟨c, hc, hxc⟩)⟩

/-- Every entry appearing in any path or cycle of a `PathCycleDecomp n m σ` lies in
$\{1, \dots, n + m - 1\}$. -/
theorem pathCycleDecomp_mem_range {n m : ℕ} {σ : List ℕ} (d : PathCycleDecomp n m σ) :
    (∀ p ∈ d.paths, ∀ x ∈ p, 1 ≤ x ∧ x ≤ n + m - 1) ∧
      (∀ c ∈ d.cycles, ∀ x ∈ c, 1 ≤ x ∧ x ≤ n + m - 1) := by
  have hmem : ∀ x, x ∈ (Multiset.ofList (d.paths.map Multiset.ofList)).sum +
      (Multiset.ofList (d.cycles.map Multiset.ofList)).sum ↔ 1 ≤ x ∧ x ≤ n + m - 1 := by
    intro x; rw [d.partition, mem_Icc_iff_nat]
  refine ⟨fun p hp x hxp ↦ (hmem x).mp (Multiset.mem_add.mpr (Or.inl
    (mem_sum_map_ofList.mpr ⟨p, hp, hxp⟩))), fun c hc x hxc ↦
    (hmem x).mp (Multiset.mem_add.mpr (Or.inr (mem_sum_map_ofList.mpr ⟨c, hc, hxc⟩)))⟩

private theorem foldr_max_le_of_forall_le {l : List ℕ} {M : ℕ} (hle : ∀ x ∈ l, x ≤ M) :
    l.foldr max 0 ≤ M := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldr_cons]
    exact max_le (hle a List.mem_cons_self) (ih fun x hx ↦ hle x (List.mem_cons_of_mem a hx))

private theorem le_foldr_max_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases hx
  | cons a xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hxs
    · exact le_max_left _ _
    · exact le_trans (ih hxs) (le_max_right _ _)

private theorem foldr_max_eq_of_mem_le {l : List ℕ}
    {M : ℕ} (hM : M ∈ l) (hle : ∀ x ∈ l, x ≤ M) :
    l.foldr max 0 = M :=
  le_antisymm (foldr_max_le_of_forall_le hle) (le_foldr_max_of_mem hM)

/-- For a nonempty list `l`, indexing at `l.length - 1` agrees with `wordLast l`. -/
theorem list_getElem_wordLast_eq {l : List ℕ} (hne : l ≠ []) :
    l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) = wordLast l := by
  rw [wordLast_def]
  cases l with
  | nil => exact absurd rfl hne
  | cons a xs =>
    induction xs generalizing a with
    | nil => rfl
    | cons b ys ih =>
      simpa [List.getLastD] using ih b (List.cons_ne_nil b ys)

/-- For a path $p$ of $\sigma \in \mathcal{J}_{n+m-1, m}$, every non-terminal entry is $< n$,
the terminal entry is $\ge n$, and therefore the largest element of $p$ is `wordLast p`. -/
theorem IsPathOf.init_lt_and_foldr_max_eq_wordLast {n : ℕ} {σ p : List ℕ}
    (hlen : σ.length = n - 1) (hp : IsPathOf n σ p) :
    (∀ (i : ℕ) (hi : i + 1 < p.length), p[i]'(by omega) < n) ∧
      p.foldr max 0 = wordLast p := by
  rcases hp with ⟨hne, _, hstep, hlast⟩
  have hlt : ∀ (i : ℕ) (hi : i + 1 < p.length), p[i]'(by omega) < n := by
    intro i hi
    have hb1 := (hstep i hi).1
    have hb2 := (hstep i hi).2.1
    omega
  have hle : ∀ x ∈ p, x ≤ wordLast p := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    by_cases hlast_idx : i + 1 = p.length
    · have hw : p[i] = wordLast p := by
        have hlen_p : i = p.length - 1 := by omega
        subst hlen_p
        exact list_getElem_wordLast_eq hne
      exact le_of_eq hw
    · have hi' : i + 1 < p.length := by omega
      have hlt_i := hlt i hi'
      exact le_trans (le_of_lt hlt_i) hlast
  exact ⟨hlt, foldr_max_eq_of_mem_le (wordLast_mem_of_ne_nil hne) hle⟩

/-- In a standard path-cycle decomposition of $\sigma \in \mathcal{J}_{n+m-1, m}$, the paths have
last elements $n, n + 1, \dots, n + m - 1$ in order; in particular, there are $m$ paths. -/
theorem PathCycleDecomp.IsStandard.paths_wordLast_eq {n m : ℕ} {σ : List ℕ}
    (hn : 1 ≤ n) (hσ : σ ∈ partialPerms (n + m - 1) m)
    {d : PathCycleDecomp n m σ} (hd : d.IsStandard) :
    d.paths.map wordLast = List.ofFn fun i : Fin m ↦ n + i.val := by
  have hσ_mem := (mem_partialPerms_iff (by omega : m ≤ n + m - 1)).mp hσ
  have hσ_len : σ.length = n - 1 := by omega
  have hrange := pathCycleDecomp_mem_range d
  have hlast_ge : ∀ p ∈ d.paths, n ≤ wordLast p ∧ wordLast p ≤ n + m - 1 := fun p hp ↦
    ⟨(d.isPath p hp).2.2.2,
      (hrange.1 p hp (wordLast p) (wordLast_mem_of_ne_nil (d.isPath p hp).1)).2⟩
  have hlt_map : (d.paths.map wordLast).SortedLT := by
    have hmap : d.paths.map (fun p ↦ p.foldr max 0) = d.paths.map wordLast := by
      refine List.map_congr_left fun p hp ↦ ?_
      exact (IsPathOf.init_lt_and_foldr_max_eq_wordLast hσ_len (d.isPath p hp)).2
    rw [← hmap]; exact hd.1
  have hmem_ge : ∀ x, n ≤ x → x ≤ n + m - 1 → x ∈ d.paths.map wordLast := by
    intro x hxn hxm
    have hx_part : x ∈ (Multiset.ofList (d.paths.map Multiset.ofList)).sum +
        (Multiset.ofList (d.cycles.map Multiset.ofList)).sum := by
      rw [d.partition, mem_Icc_iff_nat]; omega
    rcases Multiset.mem_add.mp hx_part with hxp | hxc
    · obtain ⟨p, hp, hxp'⟩ := mem_sum_map_ofList.mp hxp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxp'
      have hlast_idx : i + 1 = p.length := by
        by_contra hne
        have hlt :=
          (IsPathOf.init_lt_and_foldr_max_eq_wordLast hσ_len (d.isPath p hp)).1 i (by omega)
        omega
      have hw : p[i] = wordLast p := by
        have hlen_p : i = p.length - 1 := by omega
        subst hlen_p
        exact list_getElem_wordLast_eq (d.isPath p hp).1
      rw [hw]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    · obtain ⟨c, hc, hxc'⟩ := mem_sum_map_ofList.mp hxc
      have hbd := (d.isCycle c hc).2.2.1 x hxc'
      omega
  have hofFn_sorted : (List.ofFn fun i : Fin m ↦ n + i.val).SortedLT := by
    have hmono : StrictMono fun i : Fin m ↦ n + i.val := fun a b hab ↦ by
      rw [Fin.lt_def] at hab; dsimp; omega
    have hfin : List.ofFn (fun i : Fin m ↦ n + i.val) =
        (List.finRange m).map fun i : Fin m ↦ n + i.val := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp
    rw [hfin]
    exact hmono.sortedLT_listMap.mpr (List.pairwise_lt_finRange m).sortedLT
  refine hlt_map.eq_of_mem_iff hofFn_sorted fun x ↦ ?_
  simp only [List.mem_map, List.mem_ofFn]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hnw, hwm⟩ := hlast_ge p hp
    exact ⟨⟨wordLast p - n, by omega⟩, by dsimp; omega⟩
  · rintro ⟨i, rfl⟩
    have hi := i.isLt
    simpa only [List.mem_map] using hmem_ge (n + i.val) (by omega) (by omega)

/-- A standard path-cycle decomposition of $\sigma \in \mathcal{J}_{n+m-1, m}$ has exactly $m$
paths. -/
theorem PathCycleDecomp.IsStandard.paths_length_eq {n m : ℕ} {σ : List ℕ}
    (hn : 1 ≤ n) (hσ : σ ∈ partialPerms (n + m - 1) m)
    {d : PathCycleDecomp n m σ} (hd : d.IsStandard) :
    d.paths.length = m := by
  have h := congrArg List.length (hd.paths_wordLast_eq hn hσ)
  simpa using h

private theorem pairwise_disjoint_forall_of_ne :
    ∀ {ls : List (List ℕ)} {l₁ l₂ : List ℕ},
      ls.Pairwise List.Disjoint → l₁ ∈ ls → l₂ ∈ ls → l₁ ≠ l₂ → List.Disjoint l₁ l₂
  | [], _, _, _, h₁, _, _ => by cases h₁
  | a :: ls, l₁, l₂, hpw, h₁, h₂, hne => by
    rw [List.pairwise_cons] at hpw
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · exact absurd rfl hne
    · exact hpw.1 l₂ h₂'
    · exact (hpw.1 l₁ h₁').symm
    · exact pairwise_disjoint_forall_of_ne hpw.2 h₁' h₂' hne

private theorem pathCycleDecomp_not_succ_of_wordFirst {n m : ℕ} {σ : List ℕ}
    (hn : 1 ≤ n) (hσ : σ ∈ partialPerms (n + m - 1) m) (d : PathCycleDecomp n m σ)
    {p : List ℕ} (hp : p ∈ d.paths) {x : ℕ} (hx : 1 ≤ x ∧ x ≤ σ.length) :
    σ[x - 1]'(by omega) ≠ wordFirst p := by
  have hσ_mem := (mem_partialPerms_iff (by omega : m ≤ n + m - 1)).mp hσ
  have hσ_len : σ.length = n - 1 := by omega
  have hpw := pathCycleDecomp_nodup_and_disjoint d
  have hx_part : x ∈ (Multiset.ofList (d.paths.map Multiset.ofList)).sum +
      (Multiset.ofList (d.cycles.map Multiset.ofList)).sum := by
    rw [d.partition, mem_Icc_iff_nat]; omega
  intro hEq
  have hwf_mem : wordFirst p ∈ p := wordFirst_mem_of_ne_nil (d.isPath p hp).1
  rcases Multiset.mem_add.mp hx_part with hxp | hxc
  · obtain ⟨p', hp', hxp'⟩ := mem_sum_map_ofList.mp hxp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxp'
    have hi_lt : i + 1 < p'.length := by
      by_contra hnot
      have hlast : i + 1 = p'.length := by omega
      have hlt : n ≤ p'[i] := by
        have hw : p'[i] = wordLast p' := by
          have hlen_p : i = p'.length - 1 := by omega
          subst hlen_p
          exact list_getElem_wordLast_eq (d.isPath p' hp').1
        rw [hw]; exact (d.isPath p' hp').2.2.2
      omega
    have hstep := (d.isPath p' hp').2.2.1 i hi_lt
    have hnext : p'[i + 1] = wordFirst p := by
      rw [← hEq]; exact (hstep.2.2 ⟨hstep.1, hstep.2.1⟩).symm
    by_cases hpeq : p' = p
    · subst hpeq
      have h0 : p'[0]'(List.length_pos_of_ne_nil (d.isPath p' hp').1) = wordFirst p' := by
        cases p' with | nil => simp at hi | cons a _ => exact (wordFirst_cons a _).symm
      have hinj := (d.isPath p' hp').2.1.getElem_inj_iff
        (hi := List.length_pos_of_ne_nil (d.isPath p' hp').1) (hj := hi_lt)
      have : (0 : ℕ) = i + 1 := hinj.mp (h0.trans hnext.symm)
      omega
    · have hdisj := pairwise_disjoint_forall_of_ne hpw.1 hp' hp hpeq
      exact hdisj (hnext ▸ List.getElem_mem hi_lt) hwf_mem
  · obtain ⟨c', hc', hxc'⟩ := mem_sum_map_ofList.mp hxc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxc'
    have hc_prop := d.isCycle c' hc'
    have hc_bd := hc_prop.2.2.1 c'[i] (List.getElem_mem hi)
    have hnext := hc_prop.2.2.2 ⟨i, hi⟩ hc_bd
    change σ[c'[i] - 1]'(by omega) = c'[(i + 1) % c'.length]'(Nat.mod_lt _ (by omega)) at hnext
    have hmem_c : wordFirst p ∈ c' := by
      rw [← hEq, hnext]; exact List.getElem_mem (Nat.mod_lt _ (by omega))
    exact hpw.2.2 p hp c' hc' hwf_mem hmem_c

/-- Any two standard disjoint path and cycle decompositions of $\sigma \in \mathcal{J}_{n+m-1, m}$
($n \ge 1$) are equal. -/
theorem pathCycleDecomp_unique_of_isStandard {n m : ℕ} {σ : List ℕ}
    (hn : 1 ≤ n) (hσ : σ ∈ partialPerms (n + m - 1) m)
    {d₁ d₂ : PathCycleDecomp n m σ} (hd₁ : d₁.IsStandard) (hd₂ : d₂.IsStandard) :
    d₁ = d₂ := by
  have hσ_mem := (mem_partialPerms_iff (by omega : m ≤ n + m - 1)).mp hσ
  have hσ_nd : σ.Nodup := hσ_mem.2.1
  have hsuffix : ∀ {p₁ p₂ : List ℕ}
      (_ : IsPathOf n σ p₁) (_ : IsPathOf n σ p₂) (_ : wordLast p₁ = wordLast p₂)
      (k : ℕ) (hk1 : k ≤ p₁.length) (hk2 : k ≤ p₂.length) (hk : 1 ≤ k)
      (j : ℕ) (hj : j < k),
        p₁[p₁.length - 1 - j]'(by omega) = p₂[p₂.length - 1 - j]'(by omega) := by
    intro p₁ p₂ hp₁ hp₂ hlast k hk1 hk2 hk j hj
    induction j with
    | zero =>
      simp only [Nat.sub_zero]
      rw [list_getElem_wordLast_eq hp₁.1, list_getElem_wordLast_eq hp₂.1, hlast]
    | succ j ih =>
      have ihj := ih (by omega)
      have hidx1_lt : p₁.length - 1 - (j + 1) + 1 < p₁.length := by omega
      have hidx2_lt : p₂.length - 1 - (j + 1) + 1 < p₂.length := by omega
      have hstep1 := hp₁.2.2.1 (p₁.length - 1 - (j + 1)) hidx1_lt
      have hstep2 := hp₂.2.2.1 (p₂.length - 1 - (j + 1)) hidx2_lt
      have hb1 : 1 ≤ p₁[p₁.length - 1 - (j + 1)]'(by omega) ∧
          p₁[p₁.length - 1 - (j + 1)]'(by omega) ≤ σ.length := ⟨hstep1.1, hstep1.2.1⟩
      have hb2 : 1 ≤ p₂[p₂.length - 1 - (j + 1)]'(by omega) ∧
          p₂[p₂.length - 1 - (j + 1)]'(by omega) ≤ σ.length := ⟨hstep2.1, hstep2.2.1⟩
      have he1 := hstep1.2.2 hb1
      have he2 := hstep2.2.2 hb2
      have hidx1 : p₁.length - 1 - (j + 1) + 1 = p₁.length - 1 - j := by omega
      have hidx2 : p₂.length - 1 - (j + 1) + 1 = p₂.length - 1 - j := by omega
      simp only [hidx1] at he1; simp only [hidx2] at he2
      have hbd1 : p₁[p₁.length - 1 - (j + 1)]'(by omega) - 1 < σ.length := by
        have := hb1.2; have := hb1.1; omega
      have hbd2 : p₂[p₂.length - 1 - (j + 1)]'(by omega) - 1 < σ.length := by
        have := hb2.2; have := hb2.1; omega
      have hinj := hσ_nd.getElem_inj_iff (hi := hbd1) (hj := hbd2)
      have heq_sub := hinj.mp (he1.trans (ihj.trans he2.symm))
      have := hb1.1; have := hb2.1; omega
  have hpath_eq : ∀ {p₁ p₂ : List ℕ},
      p₁ ∈ d₁.paths → p₂ ∈ d₂.paths → wordLast p₁ = wordLast p₂ → p₁ = p₂ := by
    intro p₁ p₂ hp₁' hp₂' hlast
    have hp₁ := d₁.isPath p₁ hp₁'
    have hp₂ := d₂.isPath p₂ hp₂'
    have hlen : p₁.length = p₂.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpos₁ : 1 ≤ p₁.length := List.length_pos_of_ne_nil hp₁.1
        have hstep := hp₂.2.2.1 (p₂.length - p₁.length - 1) (by omega)
        have hb : 1 ≤ p₂[p₂.length - p₁.length - 1]'(by omega) ∧
            p₂[p₂.length - p₁.length - 1]'(by omega) ≤ σ.length := ⟨hstep.1, hstep.2.1⟩
        have heq_next := hstep.2.2 hb
        have heq_last := hsuffix hp₁ hp₂ hlast p₁.length le_rfl (by omega) hpos₁
          (p₁.length - 1) (by omega)
        have hidx1 : p₁.length - 1 - (p₁.length - 1) = 0 := by omega
        have hidx2 : p₂.length - 1 - (p₁.length - 1) = p₂.length - p₁.length := by omega
        have hwf1 : p₁[0]'(List.length_pos_of_ne_nil hp₁.1) = wordFirst p₁ := by
          cases p₁ with
          | nil => exact absurd rfl hp₁.1
          | cons a _ => exact (wordFirst_cons a _).symm
        have hidx_add : p₂.length - p₁.length - 1 + 1 = p₂.length - p₁.length := by omega
        simp only [hidx1, hidx2, hwf1] at heq_last
        simp only [hidx_add] at heq_next
        exact pathCycleDecomp_not_succ_of_wordFirst hn hσ d₁ hp₁' hb (heq_next.trans heq_last.symm)
      · have hpos₂ : 1 ≤ p₂.length := List.length_pos_of_ne_nil hp₂.1
        have hstep := hp₁.2.2.1 (p₁.length - p₂.length - 1) (by omega)
        have hb : 1 ≤ p₁[p₁.length - p₂.length - 1]'(by omega) ∧
            p₁[p₁.length - p₂.length - 1]'(by omega) ≤ σ.length := ⟨hstep.1, hstep.2.1⟩
        have heq_next := hstep.2.2 hb
        have heq_last := hsuffix hp₁ hp₂ hlast p₂.length (by omega) le_rfl hpos₂
          (p₂.length - 1) (by omega)
        have hidx1 : p₁.length - 1 - (p₂.length - 1) = p₁.length - p₂.length := by omega
        have hidx2 : p₂.length - 1 - (p₂.length - 1) = 0 := by omega
        have hwf2 : p₂[0]'(List.length_pos_of_ne_nil hp₂.1) = wordFirst p₂ := by
          cases p₂ with
          | nil => exact absurd rfl hp₂.1
          | cons a _ => exact (wordFirst_cons a _).symm
        have hidx_add : p₁.length - p₂.length - 1 + 1 = p₁.length - p₂.length := by omega
        simp only [hidx1, hidx2, hwf2] at heq_last
        simp only [hidx_add] at heq_next
        exact pathCycleDecomp_not_succ_of_wordFirst hn hσ d₂ hp₂' hb (heq_next.trans heq_last)
    refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
    have hpos : 1 ≤ p₁.length := List.length_pos_of_ne_nil hp₁.1
    have hhs := hsuffix hp₁ hp₂ hlast p₁.length le_rfl (by omega) hpos (p₁.length - 1 - i)
      (by omega)
    have h1 : p₁.length - 1 - (p₁.length - 1 - i) = i := by omega
    have h2 : p₂.length - 1 - (p₁.length - 1 - i) = i := by omega
    simpa only [h1, h2] using hhs
  have hpaths_eq : d₁.paths = d₂.paths := by
    have hm1 := hd₁.paths_wordLast_eq hn hσ
    have hm2 := hd₂.paths_wordLast_eq hn hσ
    have hlen : d₁.paths.length = d₂.paths.length := by
      have := congrArg List.length (hm1.trans hm2.symm)
      simpa using this
    refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
    refine hpath_eq (List.getElem_mem hi1) (List.getElem_mem hi2) ?_
    have hgi : (d₁.paths.map wordLast)[i]'(by simpa using hi1) =
        (d₂.paths.map wordLast)[i]'(by simpa using hi2) := by
      have := congrArg (fun l : List ℕ ↦ l[i]?) (hm1.trans hm2.symm)
      simpa [hi1, hi2] using this
    simpa using hgi
  have hcycles_sum_eq : (Multiset.ofList (d₁.cycles.map Multiset.ofList)).sum =
      (Multiset.ofList (d₂.cycles.map Multiset.ofList)).sum := by
    have h1 := d₁.partition
    have h2 := d₂.partition
    rw [hpaths_eq] at h1
    exact add_left_cancel (h1.trans h2.symm)
  have hcyc_eq_of_first : ∀ {c₁ c₂ : List ℕ},
      IsCycleOf σ c₁ → IsCycleOf σ c₂ → wordFirst c₁ = wordFirst c₂ → c₁ = c₂ := by
    intro c₁ c₂ hc₁ hc₂ hwf
    have hstep_eq : ∀ k : ℕ,
        c₁[k % c₁.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hc₁.1)) =
        c₂[k % c₂.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hc₂.1)) := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.zero_mod]
        cases c₁ with | nil => exact absurd rfl hc₁.1 | cons a _ =>
        cases c₂ with | nil => exact absurd rfl hc₂.1 | cons b _ =>
          simpa [wordFirst_cons] using hwf
      | succ k ih =>
        have hk1 := hc₁.2.2.1 _ (List.getElem_mem (Nat.mod_lt k (List.length_pos_of_ne_nil hc₁.1)))
        have hk2 := hc₂.2.2.1 _ (List.getElem_mem (Nat.mod_lt k (List.length_pos_of_ne_nil hc₂.1)))
        have hs1 := hc₁.2.2.2 ⟨k % c₁.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hc₁.1)⟩ hk1
        have hs2 := hc₂.2.2.2 ⟨k % c₂.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hc₂.1)⟩ hk2
        have hm1 : (k % c₁.length + 1) % c₁.length = (k + 1) % c₁.length := by simp [Nat.add_mod]
        have hm2 : (k % c₂.length + 1) % c₂.length = (k + 1) % c₂.length := by simp [Nat.add_mod]
        simp only [hm1] at hs1; simp only [hm2] at hs2
        rw [← hs1, ← hs2]
        congr 1; simp [ih]
    have hlen : c₁.length = c₂.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h0 := hstep_eq c₁.length
        simp only [Nat.mod_self, Nat.mod_eq_of_lt hlt] at h0
        have hc2_0 : c₂[0]'(List.length_pos_of_ne_nil hc₂.1) = c₂[c₁.length]'hlt := by
          have := hstep_eq 0
          simp only [Nat.zero_mod] at this
          exact this.symm.trans h0
        have hinj := hc₂.2.1.getElem_inj_iff
          (hi := List.length_pos_of_ne_nil hc₂.1) (hj := hlt)
        have := hinj.mp hc2_0
        have := List.length_pos_of_ne_nil hc₁.1
        omega
      · have h0 := hstep_eq c₂.length
        simp only [Nat.mod_self, Nat.mod_eq_of_lt hgt] at h0
        have hc1_0 : c₁[0]'(List.length_pos_of_ne_nil hc₁.1) = c₁[c₂.length]'hgt := by
          have := hstep_eq 0
          simp only [Nat.zero_mod] at this
          exact this.trans h0.symm
        have hinj := hc₁.2.1.getElem_inj_iff
          (hi := List.length_pos_of_ne_nil hc₁.1) (hj := hgt)
        have := hinj.mp hc1_0
        have := List.length_pos_of_ne_nil hc₂.1
        omega
    refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
    have hi := hstep_eq i
    simp only [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2] at hi
    exact hi
  have hcyc_first_mem_iff : ∀ x, x ∈ d₁.cycles.map wordFirst ↔ x ∈ d₂.cycles.map wordFirst := by
    have hsub : ∀ {dₐ d_b : PathCycleDecomp n m σ},
        (Multiset.ofList (dₐ.cycles.map Multiset.ofList)).sum =
          (Multiset.ofList (d_b.cycles.map Multiset.ofList)).sum →
        dₐ.IsStandard → d_b.IsStandard →
        ∀ x ∈ dₐ.cycles.map wordFirst, x ∈ d_b.cycles.map wordFirst := by
      intro dₐ d_b hsum hdₐ hd_b x hx
      obtain ⟨c₁, hc₁, rfl⟩ := List.mem_map.mp hx
      have hx_in : wordFirst c₁ ∈ (Multiset.ofList (d_b.cycles.map Multiset.ofList)).sum := by
        rw [← hsum]
        exact mem_sum_map_ofList.mpr ⟨c₁, hc₁, wordFirst_mem_of_ne_nil (dₐ.isCycle c₁ hc₁).1⟩
      obtain ⟨c₂, hc₂, hxc₂⟩ := mem_sum_map_ofList.mp hx_in
      have hc₁_prop := dₐ.isCycle c₁ hc₁
      have hc₂_prop := d_b.isCycle c₂ hc₂
      obtain ⟨j₀, hj₀, hj₀_eq⟩ := List.getElem_of_mem hxc₂
      have hiter : ∀ k : ℕ,
          c₁[k % c₁.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hc₁_prop.1)) =
          c₂[(j₀ + k) % c₂.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hc₂_prop.1)) := by
        intro k
        induction k with
        | zero =>
          simp only [Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt hj₀]
          cases c₁ with | nil => exact absurd rfl hc₁_prop.1 | cons a _ =>
            simpa [wordFirst_cons] using hj₀_eq.symm
        | succ k ih =>
          have hk1 := hc₁_prop.2.2.1 _
            (List.getElem_mem (Nat.mod_lt k (List.length_pos_of_ne_nil hc₁_prop.1)))
          have hk2 := hc₂_prop.2.2.1 _
            (List.getElem_mem (Nat.mod_lt (j₀ + k) (List.length_pos_of_ne_nil hc₂_prop.1)))
          have hs1 := hc₁_prop.2.2.2
            ⟨k % c₁.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hc₁_prop.1)⟩ hk1
          have hs2 := hc₂_prop.2.2.2
            ⟨(j₀ + k) % c₂.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hc₂_prop.1)⟩ hk2
          have hm1 : (k % c₁.length + 1) % c₁.length = (k + 1) % c₁.length := by simp [Nat.add_mod]
          have hm2 : ((j₀ + k) % c₂.length + 1) % c₂.length = (j₀ + (k + 1)) % c₂.length := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          simp only [hm1] at hs1; simp only [hm2] at hs2
          rw [← hs1, ← hs2]
          congr 1; simp [ih]
      have hc₁_mem_c₂ : ∀ y ∈ c₁, y ∈ c₂ := by
        intro y hy
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
        have hke := hiter k
        simp only [Nat.mod_eq_of_lt hk] at hke
        rw [hke]; exact List.getElem_mem (Nat.mod_lt _ (List.length_pos_of_ne_nil hc₂_prop.1))
      have hc₂_sub_c₁ : ∀ y ∈ c₂, y ∈ c₁ := by
        intro y hy
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy
        have hj_mod : j = (j₀ + (c₂.length - j₀ + j)) % c₂.length := by
          have : j₀ + (c₂.length - j₀ + j) = c₂.length + j := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
        have hke := hiter (c₂.length - j₀ + j)
        have hidx : (j₀ + (c₂.length - j₀ + j)) % c₂.length = j := hj_mod.symm
        simp only [hidx] at hke
        rw [← hke]; exact List.getElem_mem (Nat.mod_lt _ (List.length_pos_of_ne_nil hc₁_prop.1))
      have hmin : wordFirst c₁ = wordFirst c₂ := by
        have hle1 : wordFirst c₁ ≤ wordFirst c₂ :=
          hdₐ.2.1 c₁ hc₁ (wordFirst c₂) (hc₂_sub_c₁ _ (wordFirst_mem_of_ne_nil hc₂_prop.1))
        have hle2 : wordFirst c₂ ≤ wordFirst c₁ :=
          hd_b.2.1 c₂ hc₂ (wordFirst c₁) (hc₁_mem_c₂ _ (wordFirst_mem_of_ne_nil hc₁_prop.1))
        omega
      rw [hmin]; exact List.mem_map.mpr ⟨c₂, hc₂, rfl⟩
    exact fun x ↦ ⟨hsub hcycles_sum_eq hd₁ hd₂ x, hsub hcycles_sum_eq.symm hd₂ hd₁ x⟩
  have hcyc_first_eq : d₁.cycles.map wordFirst = d₂.cycles.map wordFirst :=
    hd₁.2.2.eq_of_mem_iff hd₂.2.2 hcyc_first_mem_iff
  have hcycles_eq : d₁.cycles = d₂.cycles := by
    have hlen : d₁.cycles.length = d₂.cycles.length := by
      have := congrArg List.length hcyc_first_eq
      simpa using this
    refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
    refine hcyc_eq_of_first (d₁.isCycle _ (List.getElem_mem hi1))
      (d₂.isCycle _ (List.getElem_mem hi2)) ?_
    have hgi : (d₁.cycles.map wordFirst)[i]'(by simpa using hi1) =
        (d₂.cycles.map wordFirst)[i]'(by simpa using hi2) := by
      have := congrArg (fun l : List ℕ ↦ l[i]?) hcyc_first_eq
      simpa [hi1, hi2] using this
    simpa using hgi
  ext1 <;> [exact hpaths_eq; exact hcycles_eq]

/-! ### Constructive existence of standard decomposition -/

/-- Inverse lookup in a `Nodup` list `σ`: finds `i + 1` such that `σ[i] = y`, if any. -/
private def predOf (σ : List ℕ) (y : ℕ) : Option ℕ :=
  (List.finRange σ.length).find? (fun i ↦ decide (σ[i.val] = y)) |>.map (fun i ↦ i.val + 1)

private theorem predOf_eq_some_iff {σ : List ℕ} {y x : ℕ} (hnd : σ.Nodup) :
    predOf σ y = some x ↔ ∃ (hx : 1 ≤ x ∧ x ≤ σ.length), σ[x - 1]'(by omega) = y := by
  simp only [predOf, Option.map_eq_some_iff, List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨i, ⟨heq, ⟨_, _, _⟩⟩, rfl⟩
    refine ⟨⟨by omega, i.isLt⟩, ?_⟩
    simpa using of_decide_eq_true heq
  · rintro ⟨hx, heq⟩
    let i : Fin σ.length := ⟨x - 1, by omega⟩
    obtain ⟨as, bs, has⟩ := List.append_of_mem (List.mem_finRange i)
    refine ⟨i, ⟨decide_eq_true heq, as, bs, has, fun a ha ↦ ?_⟩, by dsimp [i]; omega⟩
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    intro hval
    have hnd_fin : (List.finRange σ.length).Nodup := List.nodup_finRange σ.length
    rw [has] at hnd_fin
    have hne : a ≠ i := fun hEq ↦ by
      subst hEq; exact (List.nodup_append.mp hnd_fin).2.2 _ ha _ List.mem_cons_self rfl
    have hinj := hnd.getElem_inj_iff (hi := a.isLt) (hj := i.isLt)
    exact hne (Fin.ext (hinj.mp (hval.trans heq.symm)))

private theorem predOf_eq_none_iff {σ : List ℕ} {y : ℕ} :
    predOf σ y = none ↔ y ∉ σ := by
  simp only [predOf, Option.map_eq_none_iff, List.find?_eq_none, List.mem_finRange, true_imp_iff,
    decide_eq_true_eq]
  exact ⟨fun h hy ↦ by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy; exact h ⟨i, hi⟩ rfl,
    fun h i heq ↦ h (heq ▸ List.getElem_mem i.isLt)⟩

private def buildPathAux (σ : List ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | 0, cur, acc => cur :: acc
  | k + 1, cur, acc =>
    match predOf σ cur with
    | none => cur :: acc
    | some x => buildPathAux σ k x (cur :: acc)

private theorem buildPathAux_ne_nil (σ : List ℕ) (k cur : ℕ) (acc : List ℕ) :
    buildPathAux σ k cur acc ≠ [] := by
  induction k generalizing cur acc with
  | zero => exact List.cons_ne_nil _ _
  | succ k ih =>
    unfold buildPathAux
    cases predOf σ cur with
    | none => exact List.cons_ne_nil _ _
    | some x => exact ih x (cur :: acc)

private theorem buildPathAux_wordLast (σ : List ℕ) (k cur : ℕ) (acc : List ℕ) :
    wordLast (buildPathAux σ k cur acc) = if acc = [] then cur else wordLast acc := by
  induction k generalizing cur acc with
  | zero =>
    by_cases h : acc = []
    · subst h; simp [buildPathAux]
    · simp [buildPathAux, h, wordLast_cons_of_ne_nil]
  | succ k ih =>
    unfold buildPathAux
    cases predOf σ cur with
    | none =>
      by_cases h : acc = []
      · subst h; simp
      · simp [h, wordLast_cons_of_ne_nil]
    | some x =>
      rw [ih x (cur :: acc)]
      simp only [List.cons_ne_nil, ↓reduceIte]
      by_cases h : acc = []
      · subst h; simp
      · simp [h, wordLast_cons_of_ne_nil]

private theorem buildPathAux_isChain {σ : List ℕ} (hnd : σ.Nodup) :
    ∀ (k cur : ℕ) (acc : List ℕ),
      (∀ (i : ℕ) (hi : i + 1 < (cur :: acc).length),
        1 ≤ (cur :: acc)[i]'(by omega) ∧ (cur :: acc)[i]'(by omega) ≤ σ.length ∧
          ∀ hbd : 1 ≤ (cur :: acc)[i]'(by omega) ∧ (cur :: acc)[i]'(by omega) ≤ σ.length,
            σ[(cur :: acc)[i] - 1]'(by omega) = (cur :: acc)[i + 1]) →
      (∀ (i : ℕ) (hi : i + 1 < (buildPathAux σ k cur acc).length),
        1 ≤ (buildPathAux σ k cur acc)[i]'(by omega) ∧
          (buildPathAux σ k cur acc)[i]'(by omega) ≤ σ.length ∧
          ∀ hbd : 1 ≤ (buildPathAux σ k cur acc)[i]'(by omega) ∧
              (buildPathAux σ k cur acc)[i]'(by omega) ≤ σ.length,
            σ[(buildPathAux σ k cur acc)[i] - 1]'(by omega) =
              (buildPathAux σ k cur acc)[i + 1]) := by
  intro k; induction k with
  | zero => intro cur acc h; exact h
  | succ k ih =>
    intro cur acc h
    rcases hp : predOf σ cur with _ | x
    · have heq : buildPathAux σ (k + 1) cur acc = cur :: acc := by simp [buildPathAux, hp]
      simpa only [heq] using h
    · have heq : buildPathAux σ (k + 1) cur acc = buildPathAux σ k x (cur :: acc) := by
        simp [buildPathAux, hp]
      simp only [heq]
      refine ih x (cur :: acc) fun i hi ↦ ?_
      obtain ⟨hxbd, hxeq⟩ := (predOf_eq_some_iff hnd).mp hp
      cases i with
      | zero => exact ⟨hxbd.1, hxbd.2, fun _ ↦ hxeq⟩
      | succ j => exact h j (by simpa using hi)

private theorem buildPathAux_nodup_of_steps {n : ℕ} {σ : List ℕ}
    {p : List ℕ} (hstep : ∀ (i : ℕ) (hi : i + 1 < p.length),
        1 ≤ p[i]'(by omega) ∧ p[i]'(by omega) ≤ σ.length ∧
          ∀ hbd : 1 ≤ p[i]'(by omega) ∧ p[i]'(by omega) ≤ σ.length,
            σ[p[i] - 1]'(by omega) = p[i + 1])
    (hlast_ge : n ≤ wordLast p) (hn : σ.length < n) :
    p.Nodup := by
  by_cases hne : p = []
  · subst hne; exact List.nodup_nil
  rw [List.nodup_iff_injective_getElem]
  rintro ⟨i, hi⟩ ⟨j, hj⟩ heq; dsimp only at heq
  suffices i = j by ext; exact this
  by_contra hne_ij; wlog hij : i < j generalizing i j
  · exact this j hj i hi heq.symm (Ne.symm hne_ij) (by omega)
  have hshift : ∀ t : ℕ, (hjt : j + t < p.length) → p[i + t]'(by omega) = p[j + t]'hjt := by
    intro t hjt; induction t with
    | zero => exact heq
    | succ t iht =>
      have hs1 := hstep (i + t) (by omega); have hs2 := hstep (j + t) hjt
      have h_prev := iht (by omega)
      have he1 := hs1.2.2 ⟨hs1.1, hs1.2.1⟩; have he2 := hs2.2.2 ⟨hs2.1, hs2.2.1⟩
      change p[i + t + 1]'(by omega) = p[j + t + 1]'(by omega)
      rw [← he1, ← he2]; congr 1; simp [h_prev]
  have hlen_pos : 0 < p.length := List.length_pos_of_ne_nil hne
  have heq_end := hshift (p.length - 1 - j) (by omega)
  have hlt_n := (hstep (i + (p.length - 1 - j)) (by omega)).2.1
  have hlast_eq : p[j + (p.length - 1 - j)]'(by omega) = wordLast p := by
    have hidx : j + (p.length - 1 - j) = p.length - 1 := by omega
    rw [← list_getElem_wordLast_eq hne]; congr 1
  omega

private theorem buildPathAux_isPathOf_of_acc {n : ℕ} {σ : List ℕ} (hnd : σ.Nodup)
    (hn : σ.length < n) (k cur : ℕ) (acc : List ℕ)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < (cur :: acc).length),
      1 ≤ (cur :: acc)[i]'(by omega) ∧ (cur :: acc)[i]'(by omega) ≤ σ.length ∧
        ∀ hbd : 1 ≤ (cur :: acc)[i]'(by omega) ∧ (cur :: acc)[i]'(by omega) ≤ σ.length,
          σ[(cur :: acc)[i] - 1]'(by omega) = (cur :: acc)[i + 1])
    (hlast : n ≤ wordLast (cur :: acc)) :
    IsPathOf n σ (buildPathAux σ k cur acc) := by
  have hlast' : n ≤ if acc = [] then cur else wordLast acc := by
    by_cases h : acc = []
    · subst h; simpa only [↓reduceIte, wordLast_singleton] using hlast
    · simpa only [h, ↓reduceIte, wordLast_cons_of_ne_nil _ h] using hlast
  refine ⟨buildPathAux_ne_nil σ k cur acc, ?_, buildPathAux_isChain hnd k cur acc hstep, ?_⟩
  · refine buildPathAux_nodup_of_steps (buildPathAux_isChain hnd k cur acc hstep) ?_ hn
    rw [buildPathAux_wordLast]; exact hlast'
  · rw [buildPathAux_wordLast]; exact hlast'

private theorem buildPathAux_init_lt {σ : List ℕ} (hnd : σ.Nodup) (k cur : ℕ) (acc : List ℕ)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < (cur :: acc).length),
      1 ≤ (cur :: acc)[i]'(by omega) ∧ (cur :: acc)[i]'(by omega) ≤ σ.length ∧
        ∀ hbd : 1 ≤ (cur :: acc)[i]'(by omega) ∧ (cur :: acc)[i]'(by omega) ≤ σ.length,
          σ[(cur :: acc)[i] - 1]'(by omega) = (cur :: acc)[i + 1]) :
    ∀ x ∈ buildPathAux σ k cur acc, x = wordLast (buildPathAux σ k cur acc) ∨
      (1 ≤ x ∧ x ≤ σ.length) := by
  intro x hx
  have hne : buildPathAux σ k cur acc ≠ [] := buildPathAux_ne_nil σ k cur acc
  have hch := buildPathAux_isChain hnd k cur acc hstep
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  by_cases hlast_i : i + 1 = (buildPathAux σ k cur acc).length
  · left; rw [← list_getElem_wordLast_eq hne]; congr 1; omega
  · right; have h := hch i (by omega); exact ⟨h.1, h.2.1⟩

private theorem buildPathAux_no_pred {n : ℕ} {σ : List ℕ} (hnd : σ.Nodup)
    (hn : σ.length < n) :
    ∀ (k cur : ℕ) (acc : List ℕ),
      (∀ (i : ℕ) (hi : i + 1 < (cur :: acc).length),
        1 ≤ (cur :: acc)[i]'(by omega) ∧ (cur :: acc)[i]'(by omega) ≤ σ.length ∧
          ∀ hbd : 1 ≤ (cur :: acc)[i]'(by omega) ∧ (cur :: acc)[i]'(by omega) ≤ σ.length,
            σ[(cur :: acc)[i] - 1]'(by omega) = (cur :: acc)[i + 1]) →
      n ≤ wordLast (cur :: acc) → σ.length ≤ k + acc.length →
      wordFirst (buildPathAux σ k cur acc) ∉ σ := by
  intro k; induction k with
  | zero =>
    intro cur acc hstep hlast hk hmem; simp only [Nat.zero_add] at hk
    have hnd_p : (cur :: acc).Nodup := buildPathAux_nodup_of_steps hstep hlast hn
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hmem
    have hwf : wordFirst (buildPathAux σ 0 cur acc) = cur := wordFirst_cons cur acc
    rw [hwf] at hi_eq
    have hdrop_sub : (cur :: acc).dropLast.toFinset ⊆ Finset.Icc 1 σ.length := by
      intro x hx; rw [List.mem_toFinset] at hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx; rw [List.getElem_dropLast]
      have hj_dl : j < (cur :: acc).length - 1 := by simpa [List.length_dropLast] using hj
      have hs := hstep j (by omega); exact Finset.mem_Icc.mpr ⟨hs.1, hs.2.1⟩
    have hdrop_nd : (cur :: acc).dropLast.Nodup := hnd_p.sublist (List.dropLast_sublist _)
    have hcard_eq : (cur :: acc).dropLast.toFinset.card = acc.length := by
      rw [List.toFinset_card_of_nodup hdrop_nd, List.length_dropLast]; simp
    have hicc_card : (Finset.Icc 1 σ.length).card = σ.length := by rw [Nat.card_Icc]; omega
    have heq_set : (cur :: acc).dropLast.toFinset = Finset.Icc 1 σ.length :=
      Finset.eq_of_subset_of_card_le hdrop_sub (by omega)
    have hi_mem : i + 1 ∈ (cur :: acc).dropLast := by
      rw [← List.mem_toFinset, heq_set, Finset.mem_Icc]; omega
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hi_mem
    have hj_dl : j < (cur :: acc).length - 1 := by simpa [List.length_dropLast] using hj
    have hj_lt : j + 1 < (cur :: acc).length := by omega
    have hj_eq' : (cur :: acc)[j]'(by omega) = i + 1 := by
      simpa [List.getElem_dropLast] using hj_eq
    have hs := hstep j hj_lt
    have hsucc : (cur :: acc)[j + 1]'hj_lt = cur := by
      have h1 := (hs.2.2 ⟨hs.1, hs.2.1⟩).symm
      have hj1 : (cur :: acc)[j]'(by omega) - 1 = i := by omega
      exact h1.trans (by simpa [hj1] using hi_eq)
    have h0 : (cur :: acc)[0]'(by simp) = cur := rfl
    have hinj := hnd_p.getElem_inj_iff (i := 0) (j := j + 1) (hi := by simp) (hj := hj_lt)
    have : (0 : ℕ) = j + 1 := hinj.mp (h0.trans hsucc.symm); omega
  | succ k ih =>
    intro cur acc hstep hlast hk; unfold buildPathAux
    cases hp : predOf σ cur with
    | none => rw [wordFirst_cons]; exact predOf_eq_none_iff.mp hp
    | some x =>
      obtain ⟨hxbd, hxeq⟩ := (predOf_eq_some_iff hnd).mp hp
      refine ih x (cur :: acc) (fun i hi ↦ ?_) ?_ (by simp; omega)
      · cases i with
        | zero => exact ⟨hxbd.1, hxbd.2, fun _ ↦ hxeq⟩
        | succ j => exact hstep j (by simpa using hi)
      · rwa [wordLast_cons_of_ne_nil x (List.cons_ne_nil cur acc)]

private def buildPaths (σ : List ℕ) (n m : ℕ) : List (List ℕ) :=
  (List.finRange m).map fun i : Fin m ↦ buildPathAux σ σ.length (n + i.val) []

private theorem buildPaths_isPath {n m : ℕ} (hn : 1 ≤ n) {σ : List ℕ}
    (hσ : σ ∈ partialPerms (n + m - 1) m) :
    ∀ p ∈ buildPaths σ n m, IsPathOf n σ p := by
  have hσ_mem := (mem_partialPerms_iff (by omega : m ≤ n + m - 1)).mp hσ
  intro p hp; simp only [buildPaths, List.mem_map, List.mem_finRange, true_and] at hp
  obtain ⟨i, rfl⟩ := hp
  exact buildPathAux_isPathOf_of_acc hσ_mem.2.1 (by omega) _ _ []
    (fun _ hi ↦ by simp at hi) (by simp)

private theorem buildPaths_wordLast_eq {n m : ℕ} (σ : List ℕ) :
    (buildPaths σ n m).map wordLast = List.ofFn fun i : Fin m ↦ n + i.val := by
  simp only [buildPaths, List.map_map]
  exact List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp [buildPathAux_wordLast]

private theorem buildPaths_mem_range {n m : ℕ} (hn : 1 ≤ n) {σ : List ℕ}
    (hσ : σ ∈ partialPerms (n + m - 1) m) :
    ∀ p ∈ buildPaths σ n m, ∀ x ∈ p, 1 ≤ x ∧ x ≤ n + m - 1 := by
  have hσ_mem := (mem_partialPerms_iff (by omega : m ≤ n + m - 1)).mp hσ
  intro p hp x hx; simp only [buildPaths, List.mem_map, List.mem_finRange, true_and] at hp
  obtain ⟨i, rfl⟩ := hp
  rcases buildPathAux_init_lt hσ_mem.2.1 σ.length (n + i.val) []
      (fun _ hi ↦ by simp at hi) x hx with rfl | hbd
  · rw [buildPathAux_wordLast]; simp; have := i.isLt; omega
  · omega

private theorem buildPaths_pairwise_disjoint {n m : ℕ} {σ : List ℕ}
    (hn : 1 ≤ n) (hσ : σ ∈ partialPerms (n + m - 1) m) :
    (buildPaths σ n m).Pairwise List.Disjoint := by
  have hσ_mem := (mem_partialPerms_iff (by omega : m ≤ n + m - 1)).mp hσ
  have hσ_len : σ.length = n - 1 := by omega
  rw [List.pairwise_iff_getElem]; intro i j hi hj hij x hxi hxj
  let pi := (buildPaths σ n m)[i]; let pj := (buildPaths σ n m)[j]
  have him : i < m := by simpa [buildPaths] using hi
  have hjm : j < m := by simpa [buildPaths] using hj
  have hpi : IsPathOf n σ pi := buildPaths_isPath hn hσ pi (List.getElem_mem hi)
  have hpj : IsPathOf n σ pj := buildPaths_isPath hn hσ pj (List.getElem_mem hj)
  have hwi : wordLast pi = n + i := by
    have h1 := congrArg (fun l : List ℕ ↦ l[i]?) (buildPaths_wordLast_eq (n := n) (m := m) σ)
    rw [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_ofFn] at h1
    rw [dite_eq_left_of_eq_true (eq_true him), Option.map_some, Option.some.injEq] at h1; exact h1
  have hwj : wordLast pj = n + j := by
    have h1 := congrArg (fun l : List ℕ ↦ l[j]?) (buildPaths_wordLast_eq (n := n) (m := m) σ)
    rw [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_ofFn] at h1
    rw [dite_eq_left_of_eq_true (eq_true hjm), Option.map_some, Option.some.injEq] at h1; exact h1
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hxi; obtain ⟨b, hb, hbeq⟩ := List.getElem_of_mem hxj
  have hshift : ∀ t : ℕ, (hat : a + t < pi.length) → (hbt : b + t < pj.length) →
      pi[a + t]'hat = pj[b + t]'hbt := by
    intro t hat hbt; induction t with
    | zero => exact hbeq.symm
    | succ t iht =>
      have hs1 := hpi.2.2.1 (a + t) hat; have hs2 := hpj.2.2.1 (b + t) hbt
      have h_prev := iht (by omega) (by omega)
      have he1 := hs1.2.2 ⟨hs1.1, hs1.2.1⟩; have he2 := hs2.2.2 ⟨hs2.1, hs2.2.1⟩
      change pi[a + t + 1]'hat = pj[b + t + 1]'hbt
      rw [← he1, ← he2]; congr 1; simp [h_prev]
  let k := min (pi.length - 1 - a) (pj.length - 1 - b)
  have ha' : a < pi.length := ha; have hb' : b < pj.length := hb
  have hka_lt : a + k < pi.length := by omega
  have hkb_lt : b + k < pj.length := by omega
  have hkeq := hshift k hka_lt hkb_lt
  rcases (by omega : a + k = pi.length - 1 ∨ b + k = pj.length - 1) with hka | hkb
  · have hpi_end : pi[a + k]'hka_lt = wordLast pi := by
      have hidx : a + k = pi.length - 1 := hka; rw [← list_getElem_wordLast_eq hpi.1]; congr 1
    by_cases hkb' : b + k + 1 < pj.length
    · have hlt := (IsPathOf.init_lt_and_foldr_max_eq_wordLast hσ_len hpj).1 (b + k) hkb'; omega
    · have hpj_end : pj[b + k]'hkb_lt = wordLast pj := by
        have hidx : b + k = pj.length - 1 := by omega
        rw [← list_getElem_wordLast_eq hpj.1]; congr 1
      omega
  · have hpj_end : pj[b + k]'hkb_lt = wordLast pj := by
      have hidx : b + k = pj.length - 1 := hkb; rw [← list_getElem_wordLast_eq hpj.1]; congr 1
    by_cases hka' : a + k + 1 < pi.length
    · have hlt := (IsPathOf.init_lt_and_foldr_max_eq_wordLast hσ_len hpi).1 (a + k) hka'; omega
    · have hpi_end : pi[a + k]'hka_lt = wordLast pi := by
        have hidx : a + k = pi.length - 1 := by omega
        rw [← list_getElem_wordLast_eq hpi.1]; congr 1
      omega

private theorem buildPaths_closed_under_pred {n m : ℕ} (hn : 1 ≤ n)
    {σ : List ℕ} (hσ : σ ∈ partialPerms (n + m - 1) m) :
    ∀ x : ℕ, 1 ≤ x → x ≤ n + m - 1 →
      (∀ p ∈ buildPaths σ n m, x ∉ p) →
      ∃ (hx : 1 ≤ x ∧ x ≤ σ.length),
        1 ≤ σ[x - 1]'(by omega) ∧ σ[x - 1]'(by omega) ≤ σ.length ∧
          ∀ p ∈ buildPaths σ n m, σ[x - 1]'(by omega) ∉ p := by
  have hσ_mem := (mem_partialPerms_iff (by omega : m ≤ n + m - 1)).mp hσ
  have hσ_len : σ.length = n - 1 := by omega
  have hnd : σ.Nodup := hσ_mem.2.1
  intro x hx1 hxm hx_not
  have hx_lt_n : x < n := by
    by_contra hge; let i : Fin m := ⟨x - n, by omega⟩
    have hi_mem : buildPathAux σ σ.length (n + i.val) [] ∈ buildPaths σ n m := by
      simp only [buildPaths, List.mem_map, List.mem_finRange, true_and]; exact ⟨i, rfl⟩
    have hlast : wordLast (buildPathAux σ σ.length (n + i.val) []) = x := by
      rw [buildPathAux_wordLast]; simp [i]; omega
    exact hx_not _ hi_mem
      (hlast ▸ wordLast_mem_of_ne_nil (buildPathAux_ne_nil σ σ.length (n + i.val) []))
  have hx_bd : 1 ≤ x ∧ x ≤ σ.length := by omega
  let y := σ[x - 1]'(by omega); have hy_mem : y ∈ σ := List.getElem_mem (by omega)
  have hy_range : 1 ≤ y ∧ y ≤ n + m - 1 := hσ_mem.2.2 y hy_mem
  have hy_not : ∀ p ∈ buildPaths σ n m, y ∉ p := by
    intro p hp hyp; simp only [buildPaths, List.mem_map, List.mem_finRange, true_and] at hp
    obtain ⟨i, rfl⟩ := hp
    have hno := buildPathAux_no_pred hnd (by omega : σ.length < n) σ.length (n + i.val) []
      (fun _ hi ↦ by simp at hi) (by simp) (by simp)
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hyp
    have hj_pos : 0 < j := by
      rcases eq_or_ne j 0 with rfl | hne
      · exfalso; obtain ⟨a, as, hpa⟩ := List.exists_cons_of_ne_nil
          (buildPathAux_ne_nil σ σ.length (n + i.val) [])
        have h0 : (buildPathAux σ σ.length (n + i.val) [])[0]'hj =
            wordFirst (buildPathAux σ σ.length (n + i.val) []) := by simp [hpa, wordFirst_cons]
        rw [h0] at hj_eq; exact hno (hj_eq ▸ hy_mem)
      · omega
    have hch := buildPathAux_isChain hnd σ.length (n + i.val) [] (fun _ hi ↦ by simp at hi)
    have hs := hch (j - 1) (by omega); have hprev := hs.2.2 ⟨hs.1, hs.2.1⟩
    have hprev' : σ[(buildPathAux σ σ.length (n + i.val) [])[j - 1] - 1]'(by
        have := hs.1; have := hs.2.1; omega) =
        (buildPathAux σ σ.length (n + i.val) [])[j]'hj := by
      calc σ[(buildPathAux σ σ.length (n + i.val) [])[j - 1] - 1]'(by
            have := hs.1; have := hs.2.1; omega)
          = (buildPathAux σ σ.length (n + i.val) [])[j - 1 + 1]'(by omega) := hprev
        _ = (buildPathAux σ σ.length (n + i.val) [])[j]'hj := by congr 1; omega
    have hinj := hnd.getElem_inj_iff
      (hi := show (buildPathAux σ σ.length (n + i.val) [])[j - 1] - 1 < σ.length by
        have := hs.1; have := hs.2.1; omega) (hj := show x - 1 < σ.length by omega)
    have heq_sub := hinj.mp (hprev'.trans hj_eq)
    have hx_eq : x = (buildPathAux σ σ.length (n + i.val) [])[j - 1]'(by omega) := by
      have := hs.1; omega
    exact hx_not _ (by
        simp only [buildPaths, List.mem_map, List.mem_finRange, true_and]; exact ⟨i, rfl⟩)
      (hx_eq ▸ List.getElem_mem (by omega))
  have hy_lt_n : y < n := by
    by_contra hge; let i : Fin m := ⟨y - n, by omega⟩
    have hi_mem : buildPathAux σ σ.length (n + i.val) [] ∈ buildPaths σ n m := by
      simp only [buildPaths, List.mem_map, List.mem_finRange, true_and]; exact ⟨i, rfl⟩
    have hlast : wordLast (buildPathAux σ σ.length (n + i.val) []) = y := by
      rw [buildPathAux_wordLast]; simp [i]; omega
    exact hy_not _ hi_mem
      (hlast ▸ wordLast_mem_of_ne_nil (buildPathAux_ne_nil σ σ.length (n + i.val) []))
  exact ⟨hx_bd, hy_range.1, by omega, hy_not⟩

private def sigmaStep (σ : List ℕ) (x : ℕ) : ℕ :=
  if h : 1 ≤ x ∧ x ≤ σ.length then σ[x - 1]'(by omega) else x

private theorem sigmaStep_inj {σ : List ℕ} (hnd : σ.Nodup) {S : Set ℕ}
    (hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ σ.length) : Set.InjOn (sigmaStep σ) S := by
  intro x hx y hy heq; have hx' := hS x hx; have hy' := hS y hy
  simp only [sigmaStep, hx', hy', and_self, ↓reduceDIte] at heq
  have := (hnd.getElem_inj_iff
    (hi := show x - 1 < σ.length by omega) (hj := show y - 1 < σ.length by omega)).mp heq
  omega

private def traceCycleAux (σ : List ℕ) (start : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, cur =>
    let nxt := sigmaStep σ cur
    if nxt = start then [cur] else cur :: traceCycleAux σ start k nxt

private theorem traceCycleAux_ne_nil (σ : List ℕ) (start k cur : ℕ) (hk : 1 ≤ k) :
    traceCycleAux σ start k cur ≠ [] := by
  cases k with | zero => omega | succ k => simp only [traceCycleAux]; split_ifs <;> simp

private theorem traceCycleAux_head (σ : List ℕ) (start k cur : ℕ) (hk : 1 ≤ k) :
    wordFirst (traceCycleAux σ start k cur) = cur := by
  cases k with
  | zero => omega
  | succ k => simp only [traceCycleAux]; split_ifs <;> simp [wordFirst_cons]

private theorem iterate_sigmaStep_returns {σ : List ℕ} (hnd : σ.Nodup) (S : Finset ℕ)
    (hS_bd : ∀ x ∈ S, 1 ≤ x ∧ x ≤ σ.length) (hS_inv : ∀ x ∈ S, sigmaStep σ x ∈ S)
    {start : ℕ} (hstart : start ∈ S) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ S.card ∧ (sigmaStep σ)^[t] start = start := by
  have hmem_it : ∀ k : ℕ, (sigmaStep σ)^[k] start ∈ S := fun k ↦ by
    induction k with
    | zero => exact hstart
    | succ k ih => rw [Function.iterate_succ_apply']; exact hS_inv _ ih
  have hinj : ∀ a b : ℕ, (sigmaStep σ)^[a] start = (sigmaStep σ)^[b] start →
      a < b → ∃ t, 1 ≤ t ∧ t ≤ b ∧ (sigmaStep σ)^[t] start = start := by
    intro a b heq hab; induction a generalizing b with
    | zero => exact ⟨b, by omega, le_rfl, heq.symm⟩
    | succ a iha =>
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      have heq' : sigmaStep σ ((sigmaStep σ)^[a] start) =
          sigmaStep σ ((sigmaStep σ)^[b'] start) := by
        simpa only [Function.iterate_succ_apply'] using heq
      obtain ⟨t, ht1, ht2, ht_eq⟩ := iha b'
        (sigmaStep_inj hnd (fun x hx ↦ hS_bd x hx) (hmem_it a) (hmem_it b') heq') (by omega)
      exact ⟨t, ht1, by omega, ht_eq⟩
  let f : Fin (S.card + 1) → S := fun k ↦ ⟨(sigmaStep σ)^[k.val] start, hmem_it k.val⟩
  obtain ⟨i, j, hij_ne, hij_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have heq_val : (sigmaStep σ)^[i.val] start = (sigmaStep σ)^[j.val] start :=
    congrArg Subtype.val hij_eq
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij_ne) with hlt | hgt
  · obtain ⟨t, ht1, _, hteq⟩ := hinj i.val j.val heq_val hlt
    exact ⟨t, ht1, by have := j.isLt; omega, hteq⟩
  · obtain ⟨t, ht1, _, hteq⟩ := hinj j.val i.val heq_val.symm hgt
    exact ⟨t, ht1, by have := i.isLt; omega, hteq⟩

private theorem traceCycleAux_spec {σ : List ℕ}
    (S : Finset ℕ) (hS_inv : ∀ x ∈ S, sigmaStep σ x ∈ S)
    {start : ℕ} (hstart : start ∈ S) (t : ℕ)
    (hret : (sigmaStep σ)^[t] start = start)
    (hmin : ∀ s, 1 ≤ s → s < t → (sigmaStep σ)^[s] start ≠ start) :
    ∀ (len k j : ℕ), 1 ≤ len → j + len = t → len ≤ k →
      (traceCycleAux σ start k ((sigmaStep σ)^[j] start)).length = len ∧
        (∀ x ∈ traceCycleAux σ start k ((sigmaStep σ)^[j] start), x ∈ S) ∧
        (∀ r < len,
          (traceCycleAux σ start k ((sigmaStep σ)^[j] start))[r]? =
            some ((sigmaStep σ)^[j + r] start)) := by
  have hmem_it : ∀ m : ℕ, (sigmaStep σ)^[m] start ∈ S := fun m ↦ by
    induction m with
    | zero => exact hstart
    | succ m ihm => rw [Function.iterate_succ_apply']; exact hS_inv _ ihm
  intro len; induction len with
  | zero => intro _ _ h0; omega
  | succ len ih =>
    intro k j _ hj hk; cases k with
    | zero => omega
    | succ k' =>
      by_cases hlen0 : len = 0
      · subst hlen0
        have hstep_ret : sigmaStep σ ((sigmaStep σ)^[j] start) = start := by
          rw [← Function.iterate_succ_apply' (sigmaStep σ) j start, show j.succ = t from hj]
          exact hret
        have htc : traceCycleAux σ start (k' + 1) ((sigmaStep σ)^[j] start) =
            [(sigmaStep σ)^[j] start] := by simp [traceCycleAux, hstep_ret]
        rw [htc]
        refine ⟨rfl, fun x hx ↦ ?_, fun r hr ↦ ?_⟩
        · simp only [List.mem_singleton] at hx; subst hx; exact hmem_it j
        · obtain rfl : r = 0 := by omega
          simp
      · have hnot_ret : sigmaStep σ ((sigmaStep σ)^[j] start) ≠ start := by
          have := hmin (j + 1) (by omega) (by omega)
          simpa only [Function.iterate_succ_apply'] using this
        have htc : traceCycleAux σ start (k' + 1) ((sigmaStep σ)^[j] start) =
            (sigmaStep σ)^[j] start ::
              traceCycleAux σ start k' (sigmaStep σ ((sigmaStep σ)^[j] start)) := by
          simp only [traceCycleAux, hnot_ret, ↓reduceIte]
        have hsucc : sigmaStep σ ((sigmaStep σ)^[j] start) = (sigmaStep σ)^[j + 1] start :=
          (Function.iterate_succ_apply' (sigmaStep σ) j start).symm
        obtain ⟨ih_len, ih_mem, ih_get⟩ := ih k' (j + 1) (by omega) (by omega) (by omega)
        rw [htc]
        refine ⟨?_, fun x hx ↦ ?_, fun r hr ↦ ?_⟩
        · simp only [List.length_cons, hsucc, ih_len]
        · rcases List.mem_cons.mp hx with rfl | htl
          · exact hmem_it j
          · rw [hsucc] at htl; exact ih_mem x htl
        · cases r with
          | zero => simp
          | succ r' =>
            have hgr := ih_get r' (by omega); rw [← hsucc] at hgr
            have hadd : j + 1 + r' = j + (r' + 1) := by omega
            rw [hadd] at hgr; simpa only [List.getElem?_cons_succ] using hgr

private def buildCyclesOn (σ : List ℕ) (S : Finset ℕ) : List (List ℕ) :=
  if h : S.Nonempty then
    let a := S.min' h; let c := traceCycleAux σ a S.card a; let S' := S \ c.toFinset
    have hlt : S'.card < S.card := by
      have ha_mem : a ∈ c := by
        have hne : c ≠ [] := traceCycleAux_ne_nil σ a S.card a h.card_pos
        rw [← traceCycleAux_head σ a S.card a h.card_pos]; exact wordFirst_mem_of_ne_nil hne
      have hss : S' ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]; refine ⟨Finset.sdiff_subset, fun hEq ↦ ?_⟩
        have ha' : a ∈ S' := hEq ▸ S.min'_mem h
        exact (Finset.mem_sdiff.mp ha').2 (List.mem_toFinset.mpr ha_mem)
      exact Finset.card_lt_card hss
    buildCyclesOn σ S' ++ [c]
  else []
termination_by S.card

private theorem traceCycleAux_isCycleOf {σ : List ℕ} (hnd : σ.Nodup) (S : Finset ℕ)
    (hS_bd : ∀ x ∈ S, 1 ≤ x ∧ x ≤ σ.length) (hS_inv : ∀ x ∈ S, sigmaStep σ x ∈ S)
    {start : ℕ} (hstart : start ∈ S) :
    let c := traceCycleAux σ start S.card start
    IsCycleOf σ c ∧ (∀ x ∈ c, x ∈ S) ∧
      (∀ x ∈ S \ c.toFinset, sigmaStep σ x ∈ S \ c.toFinset) := by
  classical
  have hex : ∃ t : ℕ, 1 ≤ t ∧ t ≤ S.card ∧ (sigmaStep σ)^[t] start = start :=
    iterate_sigmaStep_returns hnd S hS_bd hS_inv hstart
  let t := Nat.find hex
  have ht_spec : 1 ≤ t ∧ t ≤ S.card ∧ (sigmaStep σ)^[t] start = start := Nat.find_spec hex
  have ht_min : ∀ s, 1 ≤ s → s < t → (sigmaStep σ)^[s] start ≠ start := fun s hs1 hst hret ↦
    Nat.find_min hex hst ⟨hs1, by omega, hret⟩
  rcases traceCycleAux_spec S hS_inv hstart t ht_spec.2.2 ht_min t S.card 0
    ht_spec.1 (Nat.zero_add t) ht_spec.2.1 with ⟨hlen, hmem_S, hget⟩
  have hlen' : (traceCycleAux σ start S.card start).length = t := hlen
  have hne : traceCycleAux σ start S.card start ≠ [] := by
    intro he; rw [he] at hlen'; simp at hlen'; omega
  have hmem_it : ∀ k : ℕ, (sigmaStep σ)^[k] start ∈ S := fun k ↦ by
    induction k with
    | zero => exact hstart
    | succ k ih => rw [Function.iterate_succ_apply']; exact hS_inv _ ih
  have hnodup : (traceCycleAux σ start S.card start).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    rintro ⟨i, hi⟩ ⟨j, hj⟩ heq; dsimp only at heq; suffices i = j by ext; exact this
    by_contra hne_ij; wlog hij : i < j generalizing i j
    · exact this j hj i hi heq.symm (Ne.symm hne_ij) (by omega)
    have hgi : (traceCycleAux σ start S.card start)[i]? = some ((sigmaStep σ)^[i] start) := by
      simpa using hget i (by omega)
    have hgj : (traceCycleAux σ start S.card start)[j]? = some ((sigmaStep σ)^[j] start) := by
      simpa using hget j (by omega)
    rw [List.getElem?_eq_getElem hi] at hgi; rw [List.getElem?_eq_getElem hj] at hgj
    have hci : (sigmaStep σ)^[i] start = (sigmaStep σ)^[j] start :=
      Option.some.inj (hgi.symm.trans (congrArg some heq |>.trans hgj))
    have hinj_it : ∀ a b : ℕ, a ≤ b → (sigmaStep σ)^[a] start = (sigmaStep σ)^[b] start →
        (sigmaStep σ)^[b - a] start = start := by
      intro a b hab heq_ab; induction a generalizing b with
      | zero => simpa using heq_ab.symm
      | succ a iha =>
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        have heq' : sigmaStep σ ((sigmaStep σ)^[a] start) =
            sigmaStep σ ((sigmaStep σ)^[b'] start) := by
          simpa only [Function.iterate_succ_apply'] using heq_ab
        simpa [Nat.succ_sub_succ] using iha b' (by omega)
          (sigmaStep_inj hnd (fun x hx ↦ hS_bd x hx) (hmem_it a) (hmem_it b') heq')
    exact ht_min (j - i) (by omega) (by omega) (hinj_it i j (by omega) hci)
  have hmem_bd : ∀ a ∈ traceCycleAux σ start S.card start, 1 ≤ a ∧ a ≤ σ.length := fun a ha ↦
    hS_bd a (hmem_S a ha)
  have hcyc_step : ∀ (i : Fin (traceCycleAux σ start S.card start).length)
      (hi : 1 ≤ (traceCycleAux σ start S.card start)[i] ∧
        (traceCycleAux σ start S.card start)[i] ≤ σ.length),
      σ[(traceCycleAux σ start S.card start)[i] - 1]'(by omega) =
        (traceCycleAux σ start S.card start)[(i.val + 1) %
          (traceCycleAux σ start S.card start).length]'(Nat.mod_lt _ (Fin.pos i)) := by
    intro i hi; have hi_lt : i.val < t := by have := i.isLt; omega
    have hgi : (traceCycleAux σ start S.card start)[i.val]? =
        some ((sigmaStep σ)^[i.val] start) := by simpa using hget i.val hi_lt
    rw [List.getElem?_eq_getElem i.isLt] at hgi
    have hci : (traceCycleAux σ start S.card start)[i] = (sigmaStep σ)^[i.val] start :=
      Option.some.inj hgi
    have hstep_eq : σ[(traceCycleAux σ start S.card start)[i] - 1]'(by omega) =
        sigmaStep σ (traceCycleAux σ start S.card start)[i] := by
      unfold sigmaStep; rw [dite_eq_left_of_eq_true (eq_true hi)]
    rw [hstep_eq, hci, ← Function.iterate_succ_apply' (sigmaStep σ) i.val start]
    by_cases hlast : i.val + 1 = (traceCycleAux σ start S.card start).length
    · have hmod : (i.val + 1) % (traceCycleAux σ start S.card start).length = 0 := by
        rw [hlast, Nat.mod_self]
      have h0 : (traceCycleAux σ start S.card start)[0]? = some start := by
        simpa using hget 0 ht_spec.1
      rw [List.getElem?_eq_getElem (List.length_pos_of_ne_nil hne)] at h0
      have hc0 : (traceCycleAux σ start S.card start)[0]'(List.length_pos_of_ne_nil hne) =
          start := Option.some.inj h0
      have hret' : (sigmaStep σ)^[i.val.succ] start = start := by
        have hsucc_eq : i.val.succ = t := by omega
        rw [hsucc_eq]; exact ht_spec.2.2
      exact hret'.trans (hc0.symm.trans (by congr 1; exact hmod.symm))
    · have hlt_len : i.val + 1 < (traceCycleAux σ start S.card start).length := by omega
      have hmod : (i.val + 1) % (traceCycleAux σ start S.card start).length = i.val + 1 :=
        Nat.mod_eq_of_lt hlt_len
      have hg1 : (traceCycleAux σ start S.card start)[i.val + 1]? =
          some ((sigmaStep σ)^[i.val + 1] start) := by simpa using hget (i.val + 1) (by omega)
      rw [List.getElem?_eq_getElem hlt_len] at hg1
      have hc1 : (traceCycleAux σ start S.card start)[i.val + 1]'hlt_len =
          (sigmaStep σ)^[i.val + 1] start := Option.some.inj hg1
      exact hc1.symm.trans (by congr 1; exact hmod.symm)
  have hsdiff_inv : ∀ x ∈ S \ (traceCycleAux σ start S.card start).toFinset,
      sigmaStep σ x ∈ S \ (traceCycleAux σ start S.card start).toFinset := by
    intro x hx; rw [Finset.mem_sdiff, List.mem_toFinset] at hx ⊢
    refine ⟨hS_inv x hx.1, fun hy_c ↦ hx.2 ?_⟩
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hy_c
    have hgj : (traceCycleAux σ start S.card start)[j]? = some ((sigmaStep σ)^[j] start) := by
      simpa using hget j (by omega)
    rw [List.getElem?_eq_getElem hj] at hgj
    have hval_j : sigmaStep σ x = (sigmaStep σ)^[j] start :=
      hj_eq.symm.trans (Option.some.inj hgj)
    have hprev : ∃ k < t, sigmaStep σ ((sigmaStep σ)^[k] start) = sigmaStep σ x := by
      cases j with
      | zero =>
        refine ⟨t - 1, by omega, ?_⟩
        have ht_eq : (t - 1).succ = t := by omega
        rw [← Function.iterate_succ_apply' (sigmaStep σ) (t - 1) start, ht_eq, ht_spec.2.2, hval_j]
        rfl
      | succ j' =>
        refine ⟨j', by omega, ?_⟩
        rw [← Function.iterate_succ_apply' (sigmaStep σ) j' start, ← hval_j]
    obtain ⟨k, hk, hkeq⟩ := hprev
    have hsame := sigmaStep_inj hnd (fun z hz ↦ hS_bd z hz) (hmem_it k) hx.1 hkeq
    have hk_len : k < (traceCycleAux σ start S.card start).length := by omega
    have hgk : (traceCycleAux σ start S.card start)[k]? = some ((sigmaStep σ)^[k] start) := by
      simpa using hget k hk
    rw [List.getElem?_eq_getElem hk_len] at hgk
    exact (Option.some.inj hgk).trans hsame ▸ List.getElem_mem hk_len
  exact ⟨⟨hne, hnodup, hmem_bd, hcyc_step⟩, hmem_S, hsdiff_inv⟩

private theorem buildCyclesOn_spec {σ : List ℕ} (hnd : σ.Nodup) :
    ∀ (S : Finset ℕ), (∀ x ∈ S, 1 ≤ x ∧ x ≤ σ.length) → (∀ x ∈ S, sigmaStep σ x ∈ S) →
      (∀ c ∈ buildCyclesOn σ S, IsCycleOf σ c) ∧
        (∀ c ∈ buildCyclesOn σ S, ∀ x ∈ c, wordFirst c ≤ x) ∧
        ((buildCyclesOn σ S).map wordFirst).SortedGT ∧
        (Multiset.ofList ((buildCyclesOn σ S).map Multiset.ofList)).sum = S.val := by
  intro S; induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    intro hS_bd hS_inv; unfold buildCyclesOn
    split_ifs with hne
    · dsimp only
      set a := S.min' hne; set c := traceCycleAux σ a S.card a; set S' := S \ c.toFinset
      have ha_S : a ∈ S := S.min'_mem hne
      obtain ⟨hc_cyc, hc_mem, hS'_inv⟩ := traceCycleAux_isCycleOf hnd S hS_bd hS_inv ha_S
      have ha_c : a ∈ c := by
        rw [← traceCycleAux_head σ a S.card a hne.card_pos]; exact wordFirst_mem_of_ne_nil hc_cyc.1
      have hss : S' ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]; refine ⟨Finset.sdiff_subset, fun hEq ↦ ?_⟩
        exact (Finset.mem_sdiff.mp (hEq ▸ ha_S)).2 (List.mem_toFinset.mpr ha_c)
      obtain ⟨ih_cyc, ih_min, ih_gt, ih_sum⟩ := ih S'.card (hcard ▸ Finset.card_lt_card hss)
        S' rfl (fun x hx ↦ hS_bd x (Finset.mem_sdiff.mp hx).1) hS'_inv
      have hwf_c : wordFirst c = a := traceCycleAux_head σ a S.card a hne.card_pos
      have hc_min : ∀ x ∈ c, wordFirst c ≤ x := fun x hx ↦ by
        rw [hwf_c]; exact S.min'_le x (hc_mem x hx)
      have hgt_all : ∀ x ∈ (buildCyclesOn σ S').map wordFirst, x > wordFirst c := by
        intro x hx; obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hx
        have hwf_c' : wordFirst c' ∈
            (Multiset.ofList ((buildCyclesOn σ S').map Multiset.ofList)).sum :=
          mem_sum_map_ofList.mpr ⟨c', hc', wordFirst_mem_of_ne_nil (ih_cyc c' hc').1⟩
        rw [ih_sum, Finset.mem_val, Finset.mem_sdiff, List.mem_toFinset] at hwf_c'
        rw [hwf_c]; have := S.min'_le (wordFirst c') hwf_c'.1
        have : wordFirst c' ≠ a := fun hEq ↦ hwf_c'.2 (hEq ▸ ha_c); omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro c' hc'; rcases List.mem_append.mp hc' with hc' | hc'
        · exact ih_cyc c' hc'
        · simp only [List.mem_singleton] at hc'; subst hc'; exact hc_cyc
      · intro c' hc' x hx; rcases List.mem_append.mp hc' with hc' | hc'
        · exact ih_min c' hc' x hx
        · simp only [List.mem_singleton] at hc'; subst hc'; exact hc_min x hx
      · rw [List.map_append, List.map_singleton, List.sortedGT_iff_pairwise, List.pairwise_append]
        refine ⟨ih_gt.pairwise, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
        simp only [List.mem_singleton] at hy; subst hy; exact hgt_all x hx
      · rw [List.map_append, List.map_singleton]
        change (Multiset.ofList ((buildCyclesOn σ S').map Multiset.ofList) +
            (Multiset.ofList c ::ₘ 0)).sum = S.val
        rw [Multiset.sum_add, Multiset.sum_cons, Multiset.sum_zero, add_zero, ih_sum]
        ext x; rw [Multiset.count_add, Multiset.coe_count]
        by_cases hxS : x ∈ S
        · by_cases hxc : x ∈ c
          · have hx_not_S' : x ∉ S' := fun hx' ↦
              (Finset.mem_sdiff.mp hx').2 (List.mem_toFinset.mpr hxc)
            rw [Multiset.count_eq_zero.mpr hx_not_S', List.count_eq_one_of_mem hc_cyc.2.1 hxc,
              Multiset.count_eq_one_of_mem S.nodup hxS]
          · have hx_S' : x ∈ S' := Finset.mem_sdiff.mpr ⟨hxS, by simpa using hxc⟩
            rw [Multiset.count_eq_one_of_mem S'.nodup hx_S', List.count_eq_zero.mpr hxc,
              Multiset.count_eq_one_of_mem S.nodup hxS]
        · have hx_not_S' : x ∉ S' := fun hx' ↦ hxS (Finset.mem_sdiff.mp hx').1
          have hx_not_c : x ∉ c := fun hx' ↦ hxS (hc_mem x hx')
          rw [Multiset.count_eq_zero.mpr hx_not_S', List.count_eq_zero.mpr hx_not_c,
            Multiset.count_eq_zero.mpr hxS]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne; simp [List.sortedGT_nil]

private theorem exists_isStandard_pathCycleDecomp {n m : ℕ} {σ : List ℕ}
    (hn : 1 ≤ n) (hσ : σ ∈ partialPerms (n + m - 1) m) :
    ∃ d : PathCycleDecomp n m σ, d.IsStandard := by
  have hσ_mem := (mem_partialPerms_iff (by omega : m ≤ n + m - 1)).mp hσ
  have hσ_len : σ.length = n - 1 := by omega
  have hnd : σ.Nodup := hσ_mem.2.1
  let ps := buildPaths σ n m
  let S : Finset ℕ := (Finset.Icc 1 (n + m - 1)).filter fun x ↦ ∀ p ∈ ps, x ∉ p
  have hS_bd : ∀ x ∈ S, 1 ≤ x ∧ x ≤ σ.length := fun x hx ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hx
    exact (buildPaths_closed_under_pred hn hσ x hx.1.1 hx.1.2 hx.2).1
  have hS_inv : ∀ x ∈ S, sigmaStep σ x ∈ S := fun x hx ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hx
    obtain ⟨hbd, hy1, hy2, hynot⟩ := buildPaths_closed_under_pred hn hσ x hx.1.1 hx.1.2 hx.2
    have hstep : sigmaStep σ x = σ[x - 1]'(by omega) := by simp [sigmaStep, hbd.1, hbd.2]
    rw [hstep, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hy1, by omega⟩, hynot⟩
  let cs := buildCyclesOn σ S
  obtain ⟨hcs_cyc, hcs_min, hcs_gt, hcs_sum⟩ := buildCyclesOn_spec hnd S hS_bd hS_inv
  have hps_isPath : ∀ p ∈ ps, IsPathOf n σ p := buildPaths_isPath hn hσ
  have hps_pw : ps.Pairwise List.Disjoint := buildPaths_pairwise_disjoint hn hσ
  have hps_sum_nd : (Multiset.ofList (ps.map Multiset.ofList)).sum.Nodup :=
    nodup_sum_map_ofList_iff.mpr ⟨fun p hp ↦ (hps_isPath p hp).2.1, hps_pw⟩
  have hpart : (Multiset.ofList (ps.map Multiset.ofList)).sum +
      (Multiset.ofList (cs.map Multiset.ofList)).sum = (Finset.Icc 1 (n + m - 1)).val := by
    rw [hcs_sum]; ext x; rw [Multiset.count_add]
    by_cases hxp : x ∈ (Multiset.ofList (ps.map Multiset.ofList)).sum
    · have h1 : (Multiset.ofList (ps.map Multiset.ofList)).sum.count x = 1 :=
        Multiset.count_eq_one_of_mem hps_sum_nd hxp
      obtain ⟨p, hp, hxp'⟩ := mem_sum_map_ofList.mp hxp
      have hx_range := buildPaths_mem_range hn hσ p hp x hxp'
      have hx_notS : x ∉ S := fun hxS ↦ (Finset.mem_filter.mp hxS).2 p hp hxp'
      rw [h1, Multiset.count_eq_zero.mpr hx_notS,
        Multiset.count_eq_one_of_mem (Finset.Icc 1 (n + m - 1)).nodup
          (Finset.mem_Icc.mpr hx_range)]
    · rw [Multiset.count_eq_zero.mpr hxp, Nat.zero_add]
      by_cases hx_range : 1 ≤ x ∧ x ≤ n + m - 1
      · have hx_S : x ∈ S := by
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨hx_range, fun p hp hxp' ↦ hxp (mem_sum_map_ofList.mpr ⟨p, hp, hxp'⟩)⟩
        rw [Multiset.count_eq_one_of_mem S.nodup hx_S,
          Multiset.count_eq_one_of_mem (Finset.Icc 1 (n + m - 1)).nodup
            (Finset.mem_Icc.mpr hx_range)]
      · have hx_notS : x ∉ S := fun hxS ↦
          hx_range (Finset.mem_Icc.mp (Finset.mem_filter.mp hxS).1)
        have hx_notIcc : x ∉ Finset.Icc 1 (n + m - 1) := fun h ↦ hx_range (Finset.mem_Icc.mp h)
        rw [Multiset.count_eq_zero.mpr hx_notS, Multiset.count_eq_zero.mpr hx_notIcc]
  let d : PathCycleDecomp n m σ := ⟨ps, cs, hps_isPath, hcs_cyc, hpart⟩; refine ⟨d, ?_⟩
  have hmax : d.paths.map (fun p ↦ p.foldr max 0) = List.ofFn fun i : Fin m ↦ n + i.val := by
    have h1 : d.paths.map (fun p ↦ p.foldr max 0) = d.paths.map wordLast :=
      List.map_congr_left fun p hp ↦
        (IsPathOf.init_lt_and_foldr_max_eq_wordLast hσ_len (d.isPath p hp)).2
    rw [h1]; exact buildPaths_wordLast_eq σ
  have hofFn_sorted : (List.ofFn fun i : Fin m ↦ n + i.val).SortedLT := by
    have hmono : StrictMono fun i : Fin m ↦ n + i.val := fun a b hab ↦ by
      rw [Fin.lt_def] at hab; dsimp; omega
    have hfin : List.ofFn (fun i : Fin m ↦ n + i.val) =
        (List.finRange m).map fun i : Fin m ↦ n + i.val := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp
    rw [hfin]; exact hmono.sortedLT_listMap.mpr (List.pairwise_lt_finRange m).sortedLT
  exact ⟨hmax ▸ hofFn_sorted, hcs_min, hcs_gt⟩

/-- Existence and uniqueness of the standard disjoint path and cycle representation for every
$\sigma \in \mathcal{J}_{n+m-1, m}$ ($n \ge 1$). -/
theorem existsUnique_isStandard_pathCycleDecomp {n m : ℕ}
    (hn : 1 ≤ n) {σ : List ℕ} (hσ : σ ∈ partialPerms (n + m - 1) m) :
    ∃! d : PathCycleDecomp n m σ, d.IsStandard := by
  obtain ⟨d, hd⟩ := exists_isStandard_pathCycleDecomp hn hσ
  exact ⟨d, hd, fun d' hd' ↦ pathCycleDecomp_unique_of_isStandard hn hσ hd' hd⟩

/-- The canonical standard disjoint path and cycle decomposition of
$\sigma \in \mathcal{J}_{n+m-1, m}$ ($n \ge 1$). -/
noncomputable def stdPathCycleDecomp {n m : ℕ} (hn : 1 ≤ n)
    {σ : List ℕ} (hσ : σ ∈ partialPerms (n + m - 1) m) : PathCycleDecomp n m σ :=
  Classical.choose (existsUnique_isStandard_pathCycleDecomp hn hσ)

/-- The canonical decomposition `stdPathCycleDecomp hn hσ` satisfies `IsStandard`. -/
theorem stdPathCycleDecomp_isStandard {n m : ℕ} (hn : 1 ≤ n)
    {σ : List ℕ} (hσ : σ ∈ partialPerms (n + m - 1) m) :
    (stdPathCycleDecomp hn hσ).IsStandard :=
  (Classical.choose_spec (existsUnique_isStandard_pathCycleDecomp hn hσ)).1

/-- Any standard path-cycle decomposition of $\sigma$ equals `stdPathCycleDecomp hn hσ`. -/
theorem eq_stdPathCycleDecomp_of_isStandard {n m : ℕ} (hn : 1 ≤ n)
    {σ : List ℕ} (hσ : σ ∈ partialPerms (n + m - 1) m)
    {d : PathCycleDecomp n m σ} (hd : d.IsStandard) :
    d = stdPathCycleDecomp hn hσ :=
  (Classical.choose_spec (existsUnique_isStandard_pathCycleDecomp hn hσ)).2 d hd

end Papers.arxiv_2106_04348
