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

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Init
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2106_04348.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Ordered Permutation Partitions and Exponential Generating Function Identities

Ordered $m$-tuples of disjoint duplicate-free words partitioning $\{1, \dots, n\}$, exponential
generating function formulas in terms of $\widetilde{A}(t, u; z)$, coordinate-symmetry identities on
pointed tuples containing $1$, and the statistic-preserving bijection $\zeta$ onto quasi-Stirling
permutations of $\{1^m, 2, \dots, n\}$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_04348.orderedPermPartitions`,
  `Papers.arxiv_2106_04348.mem_orderedPermPartitions_iff`,
  `Papers.arxiv_2106_04348.mem_orderedPermPartitions_iff_sum_multiset`: the finite set
  $\mathcal{P}_{m,n}$ of ordered $m$-tuples of pairwise disjoint permutations partitioning
  $\{1, \dots, n\}$ and its multiset-sum characterization.
* `Papers.arxiv_2106_04348.emptyIndices`, `Papers.arxiv_2106_04348.partitionPoly`,
  `Papers.arxiv_2106_04348.partitionPoly_eq_factorial_mul_coeff`: empty-component index set
  $\mathcal{E}(\alpha)$, enumerator $P_{m,n}(t, u, v)$, and exponential generating function formula
  $P_{m,n}(t, u, v) = n! [z^n] (\widetilde{A}(t, u; z) - 1 + v)^m$.
* `Papers.arxiv_2106_04348.orderedPermPartitionsAt`, `Papers.arxiv_2106_04348.partitionAtPoly`,
  `Papers.arxiv_2106_04348.partitionAtPoly_eq`,
  `Papers.arxiv_2106_04348.partitionAtPoly_first_eq`: pointed tuples $\mathcal{P}^j_{m,n}$,
  coordinate invariance $P^i_{m,n} = P^j_{m,n}$, and pointed generating function identity
  $P^1_{m,n}(t, u, v) = \frac{n!}{m} [z^n] (\widetilde{A}(t, u; z) - 1 + v)^m$.
* `Papers.arxiv_2106_04348.zetaEquiv`, `Papers.arxiv_2106_04348.plat_zetaEquiv`,
  `Papers.arxiv_2106_04348.asc_zetaEquiv`, `Papers.arxiv_2106_04348.des_zetaEquiv`,
  `Papers.arxiv_2106_04348.quasiStirlingPoly_lowerMultiset_eq`: explicit bijection
  $\zeta : \mathcal{P}^1_{m,n} \simeq \overline{\mathcal{Q}}_{\{1^m, 2, \dots, n\}}$, statistic
  identities for plateaux, ascents, and descents, and the resulting generating function formula for
  $\overline{Q}_{\{1^m, 2, \dots, n\}}(t, u, v)$.

## Source correspondence

* `stirling-bi-arxiv.tex` (`arXiv:2106.04348`, Section 4,
  lines 457–512): ordered permutation tuples $\mathcal{P}_{m,n}$, Equations ``,
  ``, ``, Lemma ``, and the generating-function step on
  $\{1^m, 2, \dots, n\}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_04348

/-! ### Ordered permutation tuples $\mathcal{P}_{m,n}$ and multiset-sum characterization -/

private def orderedPermPartitionsOn (m : ℕ) (U : Finset ℕ) : Finset (Fin m → List ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ U.powerset.biUnion fun S ↦ multisetPerms S.val).filter fun α ↦
    (∀ i j : Fin m, i ≠ j → Disjoint (α i).toFinset (α j).toFinset) ∧
      (Finset.univ.biUnion fun i ↦ (α i).toFinset) = U

private theorem mem_powerset_multisetPerms_iff {U : Finset ℕ} {w : List ℕ} :
    (w ∈ U.powerset.biUnion fun S ↦ multisetPerms S.val) ↔ w.Nodup ∧ w.toFinset ⊆ U := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨S, hSU, hw⟩
    rw [Finset.mem_powerset] at hSU
    rw [mem_multisetPerms_iff] at hw
    refine ⟨Multiset.coe_nodup.mp (hw ▸ S.nodup), fun x hx ↦ hSU ?_⟩
    rw [← Finset.mem_val, ← hw]
    exact List.mem_toFinset.mp hx
  · rintro ⟨hnodup, hsub⟩
    refine ⟨w.toFinset, Finset.mem_powerset.mpr hsub, ?_⟩
    rw [mem_multisetPerms_iff, List.toFinset_val, hnodup.dedup]

private theorem mem_orderedPermPartitionsOn_iff {m : ℕ} {U : Finset ℕ} {α : Fin m → List ℕ} :
    α ∈ orderedPermPartitionsOn m U ↔
      (∀ i, (α i).Nodup) ∧ (∀ i j, i ≠ j → List.Disjoint (α i) (α j)) ∧
        (Finset.univ.biUnion fun i ↦ (α i).toFinset) = U := by
  simp only [orderedPermPartitionsOn, Finset.mem_filter, Fintype.mem_piFinset,
    mem_powerset_multisetPerms_iff, Finset.disjoint_left, List.mem_toFinset]
  refine ⟨fun ⟨h1, hdisj, hbi⟩ ↦ ⟨fun i ↦ (h1 i).1, hdisj, hbi⟩,
    fun ⟨hnodup, hdisj, hbi⟩ ↦ ⟨fun i ↦ ⟨hnodup i, ?_⟩, hdisj, hbi⟩⟩
  rw [← hbi]
  exact Finset.subset_biUnion_of_mem (fun k ↦ (α k).toFinset) (Finset.mem_univ i)

private theorem mem_orderedPermPartitionsOn_iff_sum_multiset {m : ℕ} {U : Finset ℕ}
    {α : Fin m → List ℕ} :
    α ∈ orderedPermPartitionsOn m U ↔ ∑ i : Fin m, (α i : Multiset ℕ) = U.val := by
  rw [mem_orderedPermPartitionsOn_iff]
  constructor
  · rintro ⟨hnodup, hdisj, hbi⟩
    ext x
    rw [Multiset.count_sum']
    simp only [Multiset.coe_count]
    by_cases hxU : x ∈ U
    · rw [Multiset.count_eq_one_of_mem U.nodup hxU]
      have hx_bi : x ∈ Finset.univ.biUnion fun i ↦ (α i).toFinset := hbi.symm ▸ hxU
      rw [Finset.mem_biUnion] at hx_bi
      rcases hx_bi with ⟨i₀, _, hxi₀⟩
      rw [List.mem_toFinset] at hxi₀
      have hcnt : ∀ i : Fin m, (α i).count x = if i = i₀ then 1 else 0 := fun i ↦ by
        split_ifs with hi
        · subst hi
          exact List.count_eq_one_of_mem (hnodup i) hxi₀
        · exact List.count_eq_zero.mpr fun hxi ↦ hdisj i i₀ hi hxi hxi₀
      simp_rw [hcnt]
      simp
    · rw [Multiset.count_eq_zero.mpr hxU]
      refine Finset.sum_eq_zero fun i _ ↦ List.count_eq_zero.mpr fun hxi ↦ hxU ?_
      rw [← hbi, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr hxi⟩
  · intro hsum
    have hcount : ∀ x : ℕ, ∑ i : Fin m, (α i).count x = U.val.count x := fun x ↦ by
      have hx := congrArg (Multiset.count x) hsum
      simpa [Multiset.count_sum'] using hx
    refine ⟨fun i ↦ ?_, fun i j hij x hxi hxj ↦ ?_, ?_⟩
    · rw [List.nodup_iff_count_le_one]
      intro x
      have hle : (α i).count x ≤ ∑ k : Fin m, (α k).count x :=
        Finset.single_le_sum (f := fun k : Fin m ↦ (α k).count x)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      have hU1 : U.val.count x ≤ 1 := Multiset.nodup_iff_count_le_one.mp U.nodup x
      have hc := hcount x
      omega
    · classical
      let cnt : Fin m → ℕ := fun k ↦ (α k).count x
      have hpair : ({i, j} : Finset (Fin m)).sum cnt ≤ ∑ k : Fin m, cnt k :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      rw [Finset.sum_pair hij] at hpair
      have h1 : 1 ≤ cnt i := List.count_pos_iff.mpr hxi
      have h2 : 1 ≤ cnt j := List.count_pos_iff.mpr hxj
      have hU1 : U.val.count x ≤ 1 := Multiset.nodup_iff_count_le_one.mp U.nodup x
      have hc := hcount x
      dsimp only [cnt] at hpair h1 h2
      omega
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
      rw [← Finset.mem_val, ← Multiset.count_pos, ← hcount x]
      constructor
      · rintro ⟨i, hxi⟩
        have h1 : 0 < (α i).count x := List.count_pos_iff.mpr hxi
        have hle : (α i).count x ≤ ∑ k : Fin m, (α k).count x :=
          Finset.single_le_sum (f := fun k : Fin m ↦ (α k).count x)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      · intro hpos
        by_contra hall
        push Not at hall
        have h0 : ∑ k : Fin m, (α k).count x = 0 :=
          Finset.sum_eq_zero fun k _ ↦ List.count_eq_zero.mpr (hall k)
        omega

/-- The finite set $\mathcal{P}_{m,n}$ of ordered $m$-tuples
$\alpha = (\pi^{(1)}, \dots, \pi^{(m)})$ of pairwise disjoint duplicate-free words whose union of
entries is $\{1, \dots, n\}$. -/
def orderedPermPartitions (m n : ℕ) : Finset (Fin m → List ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦
    (Finset.Icc 1 n).powerset.biUnion fun S ↦ multisetPerms S.val).filter fun α ↦
    (∀ i j : Fin m, i ≠ j → Disjoint (α i).toFinset (α j).toFinset) ∧
      (Finset.univ.biUnion fun i ↦ (α i).toFinset) = Finset.Icc 1 n

/-- Definitional unfolding of `orderedPermPartitions`. -/
theorem orderedPermPartitions_def (m n : ℕ) :
    orderedPermPartitions m n =
      (Fintype.piFinset fun _ : Fin m ↦
        (Finset.Icc 1 n).powerset.biUnion fun S ↦ multisetPerms S.val).filter fun α ↦
        (∀ i j : Fin m, i ≠ j → Disjoint (α i).toFinset (α j).toFinset) ∧
          (Finset.univ.biUnion fun i ↦ (α i).toFinset) = Finset.Icc 1 n := by
  rfl

private theorem orderedPermPartitions_eq_on (m n : ℕ) :
    orderedPermPartitions m n = orderedPermPartitionsOn m (Finset.Icc 1 n) :=
  rfl

/-- Membership characterization for $\mathcal{P}_{m,n}$: duplicate-free components that are pairwise
disjoint and partition $\{1, \dots, n\}$. -/
@[simp, grind =]
theorem mem_orderedPermPartitions_iff {m n : ℕ} {α : Fin m → List ℕ} :
    α ∈ orderedPermPartitions m n ↔
      (∀ i, (α i).Nodup) ∧ (∀ i j, i ≠ j → List.Disjoint (α i) (α j)) ∧
        (Finset.univ.biUnion fun i ↦ (α i).toFinset) = Finset.Icc 1 n :=
  mem_orderedPermPartitionsOn_iff

/-- Multiset-sum characterization of $\mathcal{P}_{m,n}$: an $m$-tuple belongs to
`orderedPermPartitions m n` if and only if the multiset sum of its component words equals
`{1, ..., n}`. -/
theorem mem_orderedPermPartitions_iff_sum_multiset {m n : ℕ} {α : Fin m → List ℕ} :
    α ∈ orderedPermPartitions m n ↔
      ∑ i : Fin m, (α i : Multiset ℕ) = (Finset.Icc 1 n).val :=
  mem_orderedPermPartitionsOn_iff_sum_multiset

/-- The index set $\mathcal{E}(\alpha) = \{i \in \{0, \dots, m - 1\} \mid \alpha_i = []\}$ of empty
components of an $m$-tuple $\alpha$. -/
def emptyIndices {m : ℕ} (α : Fin m → List ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ α i = []

/-- Definitional unfolding of `emptyIndices`. -/
theorem emptyIndices_def {m : ℕ} (α : Fin m → List ℕ) :
    emptyIndices α = Finset.univ.filter fun i ↦ α i = [] := by
  rfl

/-- Membership in `emptyIndices α` holds precisely when `α i = []`. -/
@[simp, grind =]
theorem mem_emptyIndices_iff {m : ℕ} {α : Fin m → List ℕ} {i : Fin m} :
    i ∈ emptyIndices α ↔ α i = [] := by
  simp [emptyIndices]

/-- The trivariate enumerator
$P_{m,n}(t, u, v) = \sum_{\alpha \in \mathcal{P}_{m,n}} v^{|\mathcal{E}(\alpha)|}
\prod_{i \notin \mathcal{E}(\alpha)} t^{\mathrm{des}(\alpha_i)} u^{\mathrm{asc}(\alpha_i)}$. -/
def partitionPoly {R : Type*} [CommSemiring R] (m n : ℕ) (t u v : R) : R :=
  ∑ α ∈ orderedPermPartitions m n,
    v ^ (emptyIndices α).card *
      ∏ i ∈ Finset.univ \ emptyIndices α, (t ^ des (α i) * u ^ asc (α i))

/-- Definitional unfolding of `partitionPoly`. -/
theorem partitionPoly_def {R : Type*} [CommSemiring R] (m n : ℕ) (t u v : R) :
    partitionPoly m n t u v =
      ∑ α ∈ orderedPermPartitions m n,
        v ^ (emptyIndices α).card *
          ∏ i ∈ Finset.univ \ emptyIndices α, (t ^ des (α i) * u ^ asc (α i)) := by
  rfl

/-! ### Order-preserving standardization and exponential generating function of $P_{m,n}$ -/

private def wordWeight {R : Type*} [CommSemiring R] (t u v : R) (w : List ℕ) : R :=
  if w = [] then v else t ^ des w * u ^ asc w

private theorem prod_wordWeight_eq {R : Type*} [CommSemiring R] {m : ℕ} (α : Fin m → List ℕ)
    (t u v : R) :
    ∏ i : Fin m, wordWeight t u v (α i) =
      v ^ (emptyIndices α).card *
        ∏ i ∈ Finset.univ \ emptyIndices α, (t ^ des (α i) * u ^ asc (α i)) := by
  dsimp only [wordWeight]
  rw [Finset.prod_ite, Finset.prod_const]
  have hsdiff : (Finset.univ.filter fun i : Fin m ↦ ¬ α i = []) = Finset.univ \ emptyIndices α := by
    ext i
    simp [emptyIndices]
  rw [hsdiff]
  rfl

private theorem asc_map_of_strictMonoOn {π : List ℕ} {f : ℕ → ℕ}
    (hpos₁ : ∀ x ∈ π, 0 < x) (hpos₂ : ∀ x ∈ π, 0 < f x)
    (hmono : ∀ x ∈ π, ∀ y ∈ π, (f x < f y ↔ x < y)) :
    asc (π.map f) = asc π := by
  induction π with
  | nil => simp
  | cons x xs ih =>
    have hx₁ : 0 < x := hpos₁ x List.mem_cons_self
    have hx₂ : 0 < f x := hpos₂ x List.mem_cons_self
    cases xs with
    | nil => simp [asc_singleton hx₁, asc_singleton hx₂]
    | cons y ys =>
      have htl₁ : ∀ z ∈ y :: ys, 0 < z := fun z hz ↦ hpos₁ z (List.mem_cons_of_mem x hz)
      have htl₂ : ∀ z ∈ y :: ys, 0 < f z := fun z hz ↦ hpos₂ z (List.mem_cons_of_mem x hz)
      have hmap_pos : ∀ z ∈ (y :: ys).map f, 0 < z := by
        intro z hz
        rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
        exact htl₂ w hw
      rw [List.map_cons, asc_cons_of_ne_nil hx₂ (by simp) hmap_pos,
        asc_cons_of_ne_nil hx₁ (List.cons_ne_nil y ys) htl₁,
        ih htl₁ htl₂ (fun a ha b hb ↦
          hmono a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))]
      simp only [List.map_cons, wordFirst_cons,
        hmono x List.mem_cons_self y (List.mem_cons_of_mem x List.mem_cons_self)]

private theorem des_map_of_strictMonoOn {π : List ℕ} {f : ℕ → ℕ}
    (hpos₁ : ∀ x ∈ π, 0 < x) (hpos₂ : ∀ x ∈ π, 0 < f x)
    (hmono : ∀ x ∈ π, ∀ y ∈ π, (f x < f y ↔ x < y)) :
    des (π.map f) = des π := by
  induction π with
  | nil => simp
  | cons x xs ih =>
    have hx₁ : 0 < x := hpos₁ x List.mem_cons_self
    have hx₂ : 0 < f x := hpos₂ x List.mem_cons_self
    cases xs with
    | nil => simp [des_singleton hx₁, des_singleton hx₂]
    | cons y ys =>
      have htl₁ : ∀ z ∈ y :: ys, 0 < z := fun z hz ↦ hpos₁ z (List.mem_cons_of_mem x hz)
      have htl₂ : ∀ z ∈ y :: ys, 0 < f z := fun z hz ↦ hpos₂ z (List.mem_cons_of_mem x hz)
      have hmap_pos : ∀ z ∈ (y :: ys).map f, 0 < z := by
        intro z hz
        rcases List.mem_map.mp hz with ⟨w, hw, rfl⟩
        exact htl₂ w hw
      rw [List.map_cons, des_cons_of_ne_nil hx₂ (by simp) hmap_pos,
        des_cons_of_ne_nil hx₁ (List.cons_ne_nil y ys) htl₁,
        ih htl₁ htl₂ (fun a ha b hb ↦
          hmono a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))]
      simp only [List.map_cons, wordFirst_cons,
        hmono y (List.mem_cons_of_mem x List.mem_cons_self) x List.mem_cons_self]

private def rankIn (S : Finset ℕ) (x : ℕ) : ℕ :=
  (S.filter (· ≤ x)).card

private theorem rankIn_mem_Icc {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) :
    rankIn S x ∈ Finset.Icc 1 S.card := by
  rw [Finset.mem_Icc]
  refine ⟨Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, le_rfl⟩⟩,
    Finset.card_le_card (Finset.filter_subset _ S)⟩

private theorem rankIn_lt_rankIn_of_lt {S : Finset ℕ} {x y : ℕ}
    (_hx : x ∈ S) (hy : y ∈ S) (hxy : x < y) : rankIn S x < rankIn S y := by
  refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
  · rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans hxy.le⟩
  · have hy_mem : y ∈ S.filter (· ≤ x) := hsub (Finset.mem_filter.mpr ⟨hy, le_rfl⟩)
    rw [Finset.mem_filter] at hy_mem
    omega

private theorem rankIn_lt_iff {S : Finset ℕ} {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) :
    rankIn S x < rankIn S y ↔ x < y := by
  refine ⟨fun hlt ↦ ?_, rankIn_lt_rankIn_of_lt hx hy⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hxy
  · exact absurd hlt (lt_irrefl _)
  · exact absurd (rankIn_lt_rankIn_of_lt hy hx hyx) (not_lt_of_gt hlt)

private theorem rankIn_injOn (S : Finset ℕ) : Set.InjOn (rankIn S) S := by
  intro x hx y hy heq
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact absurd (rankIn_lt_rankIn_of_lt hx hy hxy) (by omega)
  · rfl
  · exact absurd (rankIn_lt_rankIn_of_lt hy hx hyx) (by omega)

private theorem image_rankIn_eq_Icc (S : Finset ℕ) :
    S.image (rankIn S) = Finset.Icc 1 S.card := by
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
  · rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact rankIn_mem_Icc hx
  · rw [Finset.card_image_of_injOn (rankIn_injOn S), Nat.card_Icc]
    omega

private theorem list_eq_of_map_injOn {f : ℕ → ℕ} {S : Finset ℕ} (hinj : Set.InjOn f S) :
    ∀ {l₁ l₂ : List ℕ}, (∀ x ∈ l₁, x ∈ S) → (∀ x ∈ l₂, x ∈ S) →
      l₁.map f = l₂.map f → l₁ = l₂
  | [], [], _, _, _ => rfl
  | _ :: _, [], _, _, h => by simp at h
  | [], _ :: _, _, _, h => by simp at h
  | x :: xs, y :: ys, h₁, h₂, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hinj (h₁ x List.mem_cons_self) (h₂ y List.mem_cons_self) h.1,
      list_eq_of_map_injOn hinj (fun z hz ↦ h₁ z (List.mem_cons_of_mem x hz))
        (fun z hz ↦ h₂ z (List.mem_cons_of_mem y hz)) h.2]

private theorem exists_list_map_eq_of_subset_image {f : ℕ → ℕ} {S : Finset ℕ} :
    ∀ (σ : List ℕ), (∀ y ∈ σ, y ∈ S.image f) → ∃ π : List ℕ, (∀ x ∈ π, x ∈ S) ∧ π.map f = σ
  | [], _ => ⟨[], by simp, rfl⟩
  | y :: ys, h => by
    rcases Finset.mem_image.mp (h y List.mem_cons_self) with ⟨x, hx, rfl⟩
    rcases exists_list_map_eq_of_subset_image ys
      (fun z hz ↦ h z (List.mem_cons_of_mem (f x) hz)) with ⟨xs, hxs, rfl⟩
    exact ⟨x :: xs, fun z hz ↦ (List.mem_cons.mp hz).elim (· ▸ hx) (hxs z), rfl⟩

private theorem sum_multisetPerms_eq_bivariateEulerianPoly {R : Type*} [CommSemiring R]
    {S : Finset ℕ} (hS : ∀ x ∈ S, 1 ≤ x) (t u : R) :
    ∑ π ∈ multisetPerms S.val, t ^ des π * u ^ asc π = bivariateEulerianPoly S.card t u := by
  rw [bivariateEulerianPoly_def, symPerms_eq_multisetPerms]
  refine Finset.sum_bij (fun π _ ↦ π.map (rankIn S)) ?_ ?_ ?_ ?_
  · intro π hπ
    rw [mem_multisetPerms_iff] at hπ ⊢
    rw [← Multiset.map_coe, hπ, ← Finset.image_val_of_injOn (rankIn_injOn S), image_rankIn_eq_Icc]
  · intro π₁ hπ₁ π₂ hπ₂ heq
    have hm₁ : ∀ x ∈ π₁, x ∈ S := fun x hx ↦ by
      rwa [← Finset.mem_val, ← mem_of_mem_multisetPerms hπ₁]
    have hm₂ : ∀ x ∈ π₂, x ∈ S := fun x hx ↦ by
      rwa [← Finset.mem_val, ← mem_of_mem_multisetPerms hπ₂]
    exact list_eq_of_map_injOn (rankIn_injOn S) hm₁ hm₂ heq
  · intro σ hσ
    have hσ_mem : ∀ y ∈ σ, y ∈ S.image (rankIn S) := by
      rw [image_rankIn_eq_Icc]
      intro y hy
      rwa [← Finset.mem_val, ← mem_of_mem_multisetPerms hσ]
    rcases exists_list_map_eq_of_subset_image σ hσ_mem with ⟨π, hπS, rfl⟩
    refine ⟨π, mem_multisetPerms_iff.mpr ?_, rfl⟩
    rw [mem_multisetPerms_iff, ← image_rankIn_eq_Icc] at hσ
    ext x
    by_cases hx : x ∈ S
    · have hcnt_eq : ∀ {l : List ℕ}, (∀ z ∈ l, z ∈ S) →
          (l.map (rankIn S)).count (rankIn S x) = l.count x := by
        intro l hl
        induction l with
        | nil => rfl
        | cons z zs ih =>
          have hz : z ∈ S := hl z List.mem_cons_self
          have hzs : ∀ w ∈ zs, w ∈ S := fun w hw ↦ hl w (List.mem_cons_of_mem z hw)
          by_cases hzx : z = x
          · subst hzx
            simp [ih hzs]
          · have hne : rankIn S z ≠ rankIn S x := fun he ↦ hzx (rankIn_injOn S hz hx he)
            rw [List.map_cons, List.count_cons_of_ne hne,
              List.count_cons_of_ne hzx, ih hzs]
      have hx_img : rankIn S x ∈ S.image (rankIn S) := Finset.mem_image_of_mem (rankIn S) hx
      have hc_rhs : S.val.count x = 1 := Multiset.count_eq_one_of_mem S.nodup hx
      have hc_map : ((π.map (rankIn S) : List ℕ) : Multiset ℕ).count (rankIn S x) = 1 := by
        rw [hσ]
        exact Multiset.count_eq_one_of_mem (S.image (rankIn S)).nodup hx_img
      rw [Multiset.coe_count, hc_rhs, ← hcnt_eq hπS]
      simpa using hc_map
    · rw [Multiset.coe_count, List.count_eq_zero.mpr (fun hm ↦ hx (hπS x hm)),
        Multiset.count_eq_zero.mpr hx]
  · intro π hπ
    have hπS : ∀ x ∈ π, x ∈ S := fun x hx ↦ by
      rwa [← Finset.mem_val, ← mem_of_mem_multisetPerms hπ]
    have hpos₁ : ∀ x ∈ π, 0 < x := fun x hx ↦ hS x (hπS x hx)
    have hpos₂ : ∀ x ∈ π, 0 < rankIn S x := fun x hx ↦
      (Finset.mem_Icc.mp (rankIn_mem_Icc (hπS x hx))).1
    have hmono : ∀ x ∈ π, ∀ y ∈ π, (rankIn S x < rankIn S y ↔ x < y) :=
      fun x hx y hy ↦ rankIn_lt_iff (hπS x hx) (hπS y hy)
    rw [des_map_of_strictMonoOn hpos₁ hpos₂ hmono, asc_map_of_strictMonoOn hpos₁ hpos₂ hmono]

private theorem sum_wordWeight_multisetPerms {R : Type*} [CommRing R] [Algebra ℚ R]
    {S : Finset ℕ} (hS : ∀ x ∈ S, 1 ≤ x) (t u v : R) :
    ∑ π ∈ multisetPerms S.val, wordWeight t u v π =
      algebraMap ℚ R (S.card.factorial : ℚ) *
        PowerSeries.coeff S.card (tildeA t u - 1 + PowerSeries.C v) := by
  by_cases h0 : S = ∅
  · subst h0
    simp [wordWeight]
  · have hpos_card : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
    have hne_nil : ∀ π ∈ multisetPerms S.val, π ≠ [] := by
      intro π hπ heq
      have hlen := length_of_mem_multisetPerms hπ
      rw [heq] at hlen
      simp only [List.length_nil, ← Finset.card_def] at hlen
      omega
    have hw : ∑ π ∈ multisetPerms S.val, wordWeight t u v π =
        ∑ π ∈ multisetPerms S.val, t ^ des π * u ^ asc π :=
      Finset.sum_congr rfl fun π hπ ↦ by simp [wordWeight, hne_nil π hπ]
    rw [hw, sum_multisetPerms_eq_bivariateEulerianPoly hS]
    have hk0 : S.card ≠ 0 := by omega
    rw [map_add, map_sub, coeff_tildeA, PowerSeries.coeff_one, PowerSeries.coeff_C,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), sub_zero,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), add_zero, ← mul_assoc, ← map_mul]
    have hfac_ne : (S.card.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [mul_inv_cancel₀ hfac_ne, map_one, one_mul]

private theorem val_add_sdiff {U S : Finset ℕ} (hSU : S ⊆ U) :
    S.val + (U \ S).val = U.val := by
  ext x
  rw [Multiset.count_add]
  by_cases hxS : x ∈ S
  · have hxU : x ∈ U := hSU hxS
    have hnot : x ∉ U \ S := fun h ↦ (Finset.mem_sdiff.mp h).2 hxS
    rw [Multiset.count_eq_one_of_mem S.nodup hxS, Multiset.count_eq_zero.mpr hnot,
      Multiset.count_eq_one_of_mem U.nodup hxU]
  · by_cases hxU : x ∈ U
    · have hmem : x ∈ U \ S := Finset.mem_sdiff.mpr ⟨hxU, hxS⟩
      rw [Multiset.count_eq_zero.mpr hxS, Multiset.count_eq_one_of_mem (U \ S).nodup hmem,
        Multiset.count_eq_one_of_mem U.nodup hxU]
    · have hnot : x ∉ U \ S := fun h ↦ hxU (Finset.mem_sdiff.mp h).1
      rw [Multiset.count_eq_zero.mpr hxS, Multiset.count_eq_zero.mpr hnot,
        Multiset.count_eq_zero.mpr hxU]

private theorem orderedPermPartitionsOn_succ (m : ℕ) (U : Finset ℕ) :
    orderedPermPartitionsOn (m + 1) U =
      U.powerset.biUnion fun S ↦
        (multisetPerms S.val ×ˢ orderedPermPartitionsOn m (U \ S)).image
          fun p ↦ Fin.cons (α := fun _ ↦ List ℕ) p.1 p.2 := by
  ext α
  simp only [Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_image, Finset.mem_product]
  constructor
  · intro hα
    have hnodup := (mem_orderedPermPartitionsOn_iff.mp hα).1 0
    have hbi := (mem_orderedPermPartitionsOn_iff.mp hα).2.2
    have hsum := mem_orderedPermPartitionsOn_iff_sum_multiset.mp hα
    rw [Fin.sum_univ_succ] at hsum
    let S : Finset ℕ := (α 0).toFinset
    have hSU : S ⊆ U := by
      rw [← hbi]
      exact Finset.subset_biUnion_of_mem (fun i ↦ (α i).toFinset) (Finset.mem_univ 0)
    have hw : (α 0 : Multiset ℕ) = S.val := by
      dsimp [S]
      rw [hnodup.dedup]
    have htail : ∑ i : Fin m, (Fin.tail α i : Multiset ℕ) = (U \ S).val := by
      apply add_left_cancel (a := S.val)
      calc
        S.val + ∑ i : Fin m, (Fin.tail α i : Multiset ℕ)
          = (α 0 : Multiset ℕ) + ∑ i : Fin m, (α i.succ : Multiset ℕ) := by rw [hw]; rfl
        _ = U.val := hsum
        _ = S.val + (U \ S).val := (val_add_sdiff hSU).symm
    exact ⟨S, hSU, (α 0, Fin.tail α),
      ⟨mem_multisetPerms_iff.mpr hw, mem_orderedPermPartitionsOn_iff_sum_multiset.mpr htail⟩,
      Fin.cons_self_tail α⟩
  · rintro ⟨S, hSU, ⟨w, β⟩, ⟨hw, hβ⟩, rfl⟩
    rw [mem_orderedPermPartitionsOn_iff_sum_multiset, Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [mem_multisetPerms_iff.mp hw, mem_orderedPermPartitionsOn_iff_sum_multiset.mp hβ,
      val_add_sdiff hSU]

private theorem sum_orderedPermPartitionsOn_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) {U : Finset ℕ} (hU : ∀ x ∈ U, 1 ≤ x) (t u v : R) :
    ∑ α ∈ orderedPermPartitionsOn m U, ∏ i : Fin m, wordWeight t u v (α i) =
      algebraMap ℚ R (U.card.factorial : ℚ) *
        PowerSeries.coeff U.card ((tildeA t u - 1 + PowerSeries.C v) ^ m) := by
  induction m generalizing U with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    by_cases h0 : U = ∅
    · subst h0
      have hon : orderedPermPartitionsOn 0 ∅ = {Fin.elim0} := by
        ext α
        rw [mem_orderedPermPartitionsOn_iff_sum_multiset, Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ by simp⟩
      rw [hon]
      simp
    · have hcard : U.card ≠ 0 :=
        (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)).ne'
      have hon : orderedPermPartitionsOn 0 U = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro α hα
        rw [mem_orderedPermPartitionsOn_iff_sum_multiset] at hα
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at hα
        have hc := congrArg Multiset.card hα
        simp only [Multiset.card_zero, ← Finset.card_def] at hc
        exact hcard hc.symm
      rw [hon, Finset.sum_empty, ite_eq_right_iff.mpr (fun h ↦ absurd h hcard), mul_zero]
  | succ m ih =>
    let F : PowerSeries R := tildeA t u - 1 + PowerSeries.C v
    change _ = algebraMap ℚ R (U.card.factorial : ℚ) * PowerSeries.coeff U.card (F ^ (m + 1))
    rw [orderedPermPartitionsOn_succ, Finset.sum_biUnion]
    · have hstep : ∀ S ∈ U.powerset,
          (∑ α ∈ (multisetPerms S.val ×ˢ orderedPermPartitionsOn m (U \ S)).image
              (fun p ↦ Fin.cons (α := fun _ ↦ List ℕ) p.1 p.2),
            ∏ i : Fin (m + 1), wordWeight t u v (α i)) =
          (algebraMap ℚ R (S.card.factorial : ℚ) * PowerSeries.coeff S.card F) *
            (algebraMap ℚ R ((U \ S).card.factorial : ℚ) *
              PowerSeries.coeff (U \ S).card (F ^ m)) := by
        intro S hSU
        rw [Finset.mem_powerset] at hSU
        rw [Finset.sum_image]
        · rw [Finset.sum_product]
          have hprod : ∀ w ∈ multisetPerms S.val,
              (∑ β ∈ orderedPermPartitionsOn m (U \ S),
                ∏ i : Fin (m + 1),
                  wordWeight t u v (Fin.cons (α := fun _ ↦ List ℕ) w β i)) =
              wordWeight t u v w *
                ∑ β ∈ orderedPermPartitionsOn m (U \ S), ∏ i : Fin m, wordWeight t u v (β i) := by
            intro w _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [Fin.prod_univ_succ, Fin.cons_zero]
            simp only [Fin.cons_succ]
          rw [Finset.sum_congr rfl hprod, ← Finset.sum_mul,
            sum_wordWeight_multisetPerms (fun x hx ↦ hU x (hSU hx)) t u v,
            ih (fun x hx ↦ hU x (Finset.mem_sdiff.mp hx).1)]
        · rintro ⟨w₁, β₁⟩ _ ⟨w₂, β₂⟩ _ heq
          have hw : w₁ = w₂ := by simpa using congrFun heq 0
          have hβ : β₁ = β₂ := by simpa [Fin.tail_cons] using congrArg Fin.tail heq
          exact Prod.ext hw hβ
      rw [Finset.sum_congr rfl hstep]
      have hpow_part : U.powerset = (Finset.range (U.card + 1)).biUnion U.powersetCard := by
        ext S
        simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_powersetCard]
        exact ⟨fun hSU ↦ ⟨S.card, Nat.lt_succ_of_le (Finset.card_le_card hSU), hSU, rfl⟩,
          fun ⟨_, _, hSU, _⟩ ↦ hSU⟩
      rw [hpow_part, Finset.sum_biUnion]
      · rw [pow_succ', PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun k j ↦ PowerSeries.coeff k F * PowerSeries.coeff j (F ^ m)),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hku : k ≤ U.card := by omega
        have hconst : ∀ S ∈ U.powersetCard k,
            (algebraMap ℚ R (S.card.factorial : ℚ) * PowerSeries.coeff S.card F) *
              (algebraMap ℚ R ((U \ S).card.factorial : ℚ) *
                PowerSeries.coeff (U \ S).card (F ^ m)) =
            (algebraMap ℚ R (k.factorial : ℚ) * PowerSeries.coeff k F) *
              (algebraMap ℚ R ((U.card - k).factorial : ℚ) *
                PowerSeries.coeff (U.card - k) (F ^ m)) := by
          intro S hS
          rw [Finset.mem_powersetCard] at hS
          have hsdiff_card : (U \ S).card = U.card - k := by
            have hadd := Finset.card_sdiff_add_card_eq_card hS.1
            omega
          rw [hS.2, hsdiff_card]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
        have hbinom : U.card.choose k * k.factorial * (U.card - k).factorial =
            U.card.factorial := Nat.choose_mul_factorial_mul_factorial hku
        simp only [map_natCast]
        calc
          (U.card.choose k : R) *
              (((k.factorial : R) * PowerSeries.coeff k F) *
                (((U.card - k).factorial : R) * PowerSeries.coeff (U.card - k) (F ^ m)))
            = ((U.card.choose k : R) * (k.factorial : R) * ((U.card - k).factorial : R)) *
                (PowerSeries.coeff k F * PowerSeries.coeff (U.card - k) (F ^ m)) := by ring
          _ = ((U.card.choose k * k.factorial * (U.card - k).factorial : ℕ) : R) *
                (PowerSeries.coeff k F * PowerSeries.coeff (U.card - k) (F ^ m)) := by
                push_cast; rfl
          _ = (U.card.factorial : R) *
                (PowerSeries.coeff k F * PowerSeries.coeff (U.card - k) (F ^ m)) := by
                rw [hbinom]
      · intro k₁ _ k₂ _ hne
        refine Finset.disjoint_left.mpr fun S h₁ h₂ ↦ ?_
        rw [Finset.mem_powersetCard] at h₁ h₂
        exact hne (h₁.2.symm.trans h₂.2)
    · intro S₁ _ S₂ _ hne
      refine Finset.disjoint_left.mpr fun α h₁ h₂ ↦ ?_
      rcases Finset.mem_image.mp h₁ with ⟨⟨w₁, β₁⟩, hp₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨⟨w₂, β₂⟩, hp₂, heq⟩
      rw [Finset.mem_product] at hp₁ hp₂
      have hw : w₁ = w₂ := by simpa using congrFun heq.symm 0
      have hval : S₁.val = S₂.val :=
        (mem_multisetPerms_iff.mp hp₁.1).symm.trans (hw ▸ mem_multisetPerms_iff.mp hp₂.1)
      exact hne (Finset.val_inj.mp hval)

/-- Exponential generating function formula for ordered permutation partitions:
$P_{m,n}(t, u, v) = n! [z^n] (\widetilde{A}(t, u; z) - 1 + v)^m$. -/
theorem partitionPoly_eq_factorial_mul_coeff {R : Type*} [CommRing R] [Algebra ℚ R]
    (m n : ℕ) (t u v : R) :
    partitionPoly m n t u v =
      algebraMap ℚ R (n.factorial : ℚ) *
        PowerSeries.coeff n ((tildeA t u - 1 + PowerSeries.C v) ^ m) := by
  rw [partitionPoly_def, orderedPermPartitions_eq_on]
  have hrew :
      (∑ α ∈ orderedPermPartitionsOn m (Finset.Icc 1 n),
        v ^ (emptyIndices α).card *
          ∏ i ∈ Finset.univ \ emptyIndices α, (t ^ des (α i) * u ^ asc (α i))) =
      ∑ α ∈ orderedPermPartitionsOn m (Finset.Icc 1 n),
        ∏ i : Fin m, wordWeight t u v (α i) :=
    Finset.sum_congr rfl fun α _ ↦ (prod_wordWeight_eq α t u v).symm
  rw [hrew, sum_orderedPermPartitionsOn_eq m (fun x hx ↦ (Finset.mem_Icc.mp hx).1) t u v]
  have hcard : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
  rw [hcard]

/-! ### Pointed permutation tuples $\mathcal{P}^j_{m,n}$ and coordinate symmetry -/

/-- The finite set $\mathcal{P}^j_{m,n}$ of ordered permutation partitions
$\alpha \in \mathcal{P}_{m,n}$ whose $j$-th component contains $1$. -/
def orderedPermPartitionsAt (m n : ℕ) (j : Fin m) : Finset (Fin m → List ℕ) :=
  (orderedPermPartitions m n).filter fun α ↦ 1 ∈ α j

/-- Definitional unfolding of `orderedPermPartitionsAt`. -/
theorem orderedPermPartitionsAt_def (m n : ℕ) (j : Fin m) :
    orderedPermPartitionsAt m n j =
      (orderedPermPartitions m n).filter fun α ↦ 1 ∈ α j := by
  rfl

/-- Membership in `orderedPermPartitionsAt m n j`: an ordered permutation partition of
$\{1, \dots, n\}$ with $1 \in \alpha_j$. -/
@[simp, grind =]
theorem mem_orderedPermPartitionsAt_iff {m n : ℕ} {j : Fin m} {α : Fin m → List ℕ} :
    α ∈ orderedPermPartitionsAt m n j ↔ α ∈ orderedPermPartitions m n ∧ 1 ∈ α j := by
  simp [orderedPermPartitionsAt]

/-- The pointed enumerator
$P^j_{m,n}(t, u, v) = \sum_{\alpha \in \mathcal{P}^j_{m,n}} v^{|\mathcal{E}(\alpha)|}
\prod_{i \notin \mathcal{E}(\alpha)} t^{\mathrm{des}(\alpha_i)} u^{\mathrm{asc}(\alpha_i)}$. -/
def partitionAtPoly {R : Type*} [CommSemiring R] (m n : ℕ) (j : Fin m) (t u v : R) : R :=
  ∑ α ∈ orderedPermPartitionsAt m n j,
    v ^ (emptyIndices α).card *
      ∏ i ∈ Finset.univ \ emptyIndices α, (t ^ des (α i) * u ^ asc (α i))

/-- Definitional unfolding of `partitionAtPoly`. -/
theorem partitionAtPoly_def {R : Type*} [CommSemiring R] (m n : ℕ) (j : Fin m) (t u v : R) :
    partitionAtPoly m n j t u v =
      ∑ α ∈ orderedPermPartitionsAt m n j,
        v ^ (emptyIndices α).card *
          ∏ i ∈ Finset.univ \ emptyIndices α, (t ^ des (α i) * u ^ asc (α i)) := by
  rfl

/-- Coordinate symmetry of pointed partition polynomials: $P^i_{m,n}(t, u, v) = P^j_{m,n}(t, u, v)$
for all $i, j \in \mathrm{Fin}\, m$. -/
theorem partitionAtPoly_eq {R : Type*} [CommSemiring R] (m n : ℕ) (i j : Fin m) (t u v : R) :
    partitionAtPoly m n i t u v = partitionAtPoly m n j t u v := by
  classical
  rw [partitionAtPoly_def, partitionAtPoly_def]
  let σ : Fin m ≃ Fin m := Equiv.swap i j
  refine Finset.sum_bij (fun α _ ↦ α ∘ σ) ?_ ?_ ?_ ?_
  · intro α hα
    rw [mem_orderedPermPartitionsAt_iff, mem_orderedPermPartitions_iff_sum_multiset] at hα ⊢
    refine ⟨?_, ?_⟩
    · rw [← hα.1]
      exact σ.sum_comp fun k ↦ (α k : Multiset ℕ)
    · change 1 ∈ α (Equiv.swap i j j)
      rw [Equiv.swap_apply_right]
      exact hα.2
  · intro α₁ _ α₂ _ heq
    funext k
    have hk := congrFun heq (σ k)
    simpa [σ, Equiv.swap_apply_self] using hk
  · intro β hβ
    refine ⟨β ∘ σ, ?_, ?_⟩
    · rw [mem_orderedPermPartitionsAt_iff, mem_orderedPermPartitions_iff_sum_multiset] at hβ ⊢
      refine ⟨?_, ?_⟩
      · rw [← hβ.1]
        exact σ.sum_comp fun k ↦ (β k : Multiset ℕ)
      · change 1 ∈ β (Equiv.swap i j i)
        rw [Equiv.swap_apply_left]
        exact hβ.2
    · funext k
      simp [σ, Equiv.swap_apply_self]
  · intro α _
    rw [← prod_wordWeight_eq α t u v, ← prod_wordWeight_eq (α ∘ σ) t u v]
    exact (σ.prod_comp fun k ↦ wordWeight t u v (α k)).symm

private theorem orderedPermPartitions_eq_biUnion_at {m n : ℕ} (hn : 1 ≤ n) :
    orderedPermPartitions m n = Finset.univ.biUnion (orderedPermPartitionsAt m n) := by
  ext α
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_orderedPermPartitionsAt_iff]
  refine ⟨fun hα ↦ ?_, fun ⟨_, hα, _⟩ ↦ hα⟩
  have hbi := (mem_orderedPermPartitions_iff.mp hα).2.2
  have h1 : 1 ∈ Finset.univ.biUnion fun j ↦ (α j).toFinset := by
    rw [hbi, Finset.mem_Icc]
    exact ⟨le_rfl, hn⟩
  rw [Finset.mem_biUnion] at h1
  rcases h1 with ⟨j, _, h1j⟩
  exact ⟨j, hα, List.mem_toFinset.mp h1j⟩

/-- Exponential generating function formula for the first pointed partition polynomial
($m, n \ge 1$): $P^1_{m,n}(t, u, v) = \frac{n!}{m} [z^n] (\widetilde{A}(t, u; z) - 1 + v)^m$. -/
theorem partitionAtPoly_first_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (t u v : R) :
    partitionAtPoly m n ⟨0, hm⟩ t u v =
      algebraMap ℚ R ((n.factorial : ℚ) / (m : ℚ)) *
        PowerSeries.coeff n ((tildeA t u - 1 + PowerSeries.C v) ^ m) := by
  have hpart : partitionPoly m n t u v = ∑ j : Fin m, partitionAtPoly m n j t u v := by
    rw [partitionPoly_def, orderedPermPartitions_eq_biUnion_at hn, Finset.sum_biUnion]
    · rfl
    · intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.mpr fun α h₁ h₂ ↦ ?_
      rw [mem_orderedPermPartitionsAt_iff] at h₁ h₂
      exact (mem_orderedPermPartitions_iff.mp h₁.1).2.1 j₁ j₂ hne h₁.2 h₂.2
  have hsum_eq : ∑ j : Fin m, partitionAtPoly m n j t u v =
      algebraMap ℚ R (m : ℚ) * partitionAtPoly m n ⟨0, hm⟩ t u v := by
    have hcongr : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        partitionAtPoly m n j t u v = partitionAtPoly m n ⟨0, hm⟩ t u v :=
      fun j _ ↦ partitionAtPoly_eq m n j ⟨0, hm⟩ t u v
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, map_natCast]
  have hmul : algebraMap ℚ R (m : ℚ) * partitionAtPoly m n ⟨0, hm⟩ t u v =
      algebraMap ℚ R (n.factorial : ℚ) *
        PowerSeries.coeff n ((tildeA t u - 1 + PowerSeries.C v) ^ m) := by
    rw [← hsum_eq, ← hpart, partitionPoly_eq_factorial_mul_coeff]
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    partitionAtPoly m n ⟨0, hm⟩ t u v
      = algebraMap ℚ R ((m : ℚ)⁻¹ * (m : ℚ)) * partitionAtPoly m n ⟨0, hm⟩ t u v := by
          rw [inv_mul_cancel₀ hm_ne, map_one, one_mul]
    _ = algebraMap ℚ R ((m : ℚ)⁻¹) *
          (algebraMap ℚ R (m : ℚ) * partitionAtPoly m n ⟨0, hm⟩ t u v) := by
          rw [map_mul, mul_assoc]
    _ = algebraMap ℚ R ((m : ℚ)⁻¹) *
          (algebraMap ℚ R (n.factorial : ℚ) *
            PowerSeries.coeff n ((tildeA t u - 1 + PowerSeries.C v) ^ m)) := by
          rw [hmul]
    _ = algebraMap ℚ R ((n.factorial : ℚ) / (m : ℚ)) *
          PowerSeries.coeff n ((tildeA t u - 1 + PowerSeries.C v) ^ m) := by
          rw [← mul_assoc, ← map_mul, div_eq_mul_inv, mul_comm (m : ℚ)⁻¹]

/-! ### Bijection $\zeta$ onto $\overline{\mathcal{Q}}_{\{1^m, 2, \dots, n\}}$ -/

private def zetaWord {m : ℕ} (hm : 1 ≤ m) (α : Fin m → List ℕ) : List ℕ :=
  let p := disassembleBlocks 1 (α ⟨0, hm⟩)
  let mid := List.ofFn fun k : Fin (m - 1) ↦ α ⟨k.val + 1, by omega⟩
  ((p.1.headD [] :: mid).flatMap fun b ↦ b ++ [1]) ++ p.2

private def zetaInvTuple {m : ℕ} (π : List ℕ) : Fin m → List ℕ :=
  let q := disassembleBlocks 1 π
  fun i ↦ if i.val = 0 then q.1.headD [] ++ (1 :: q.2) else q.1.getD i.val []

private theorem zetaWord_eq_append_assembleBlocks {m : ℕ} (hm : 1 ≤ m) (α : Fin m → List ℕ) :
    zetaWord hm α =
      (disassembleBlocks 1 (α ⟨0, hm⟩)).1.headD [] ++
        assembleBlocks 1 (List.ofFn fun k : Fin (m - 1) ↦ α ⟨k.val + 1, by omega⟩)
          (disassembleBlocks 1 (α ⟨0, hm⟩)).2 := by
  simp [zetaWord, assembleBlocks_def, List.append_assoc]

private theorem split_at_one_of_nodup {w : List ℕ} (hw : w.Nodup) (h1 : 1 ∈ w) :
    let p := disassembleBlocks 1 w
    p.1 = [p.1.headD []] ∧ 1 ∉ p.1.headD [] ∧ 1 ∉ p.2 ∧ p.1.headD [] ++ (1 :: p.2) = w := by
  intro p
  have hlen : p.1.length = 1 :=
    (length_fst_disassembleBlocks 1 w).trans (List.count_eq_one_of_mem hw h1)
  rcases List.length_eq_one_iff.mp hlen with ⟨σ, hσ⟩
  have hnot := disassembleBlocks_not_mem 1 w
  have hflat := disassembleBlocks_flatMap_append 1 w
  change p.1 = [σ] at hσ
  change (∀ b ∈ p.1, 1 ∉ b) ∧ 1 ∉ p.2 at hnot
  change (p.1.flatMap fun b ↦ b ++ [1]) ++ p.2 = w at hflat
  rw [hσ] at hnot hflat ⊢
  simp only [List.mem_singleton, forall_eq, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc, List.singleton_append] at hnot hflat
  exact ⟨by simp, hnot.1, hnot.2, hflat⟩

private theorem coe_flatMap_append_one :
    ∀ (bs : List (List ℕ)) (τ : List ℕ),
      (((bs.flatMap fun b ↦ b ++ [1]) ++ τ : List ℕ) : Multiset ℕ) =
        Multiset.replicate bs.length 1 + (bs.map Multiset.ofList).sum + (τ : Multiset ℕ)
  | [], τ => by simp
  | b :: bs, τ => by
    have heq : (((b :: bs).flatMap fun b' ↦ b' ++ [1]) ++ τ : List ℕ) =
        b ++ ([1] ++ (((bs.flatMap fun b' ↦ b' ++ [1]) ++ τ))) := by simp [List.append_assoc]
    rw [heq, ← Multiset.coe_add, ← Multiset.coe_add, coe_flatMap_append_one bs τ,
      List.length_cons, Multiset.replicate_succ, ← Multiset.singleton_add,
      List.map_cons, List.sum_cons]
    change (b : Multiset ℕ) + ({1} + (Multiset.replicate bs.length 1 +
      (bs.map Multiset.ofList).sum + (τ : Multiset ℕ))) =
      {1} + Multiset.replicate bs.length 1 +
        ((b : Multiset ℕ) + (bs.map Multiset.ofList).sum) + (τ : Multiset ℕ)
    ac_rfl

private theorem val_Icc_one_eq {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Icc 1 n).val = {1} + (Finset.Icc 2 n).val := by
  ext x
  rw [Multiset.count_add, Multiset.count_singleton]
  by_cases hx1 : x = 1
  · subst hx1
    have hmem : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    have hnot : 1 ∉ Finset.Icc 2 n := by simp
    rw [Multiset.count_eq_one_of_mem (Finset.Icc 1 n).nodup hmem,
      Multiset.count_eq_zero.mpr hnot]
    simp
  · by_cases hx2 : x ∈ Finset.Icc 2 n
    · have hx1n : x ∈ Finset.Icc 1 n := by
        rw [Finset.mem_Icc] at hx2 ⊢; omega
      rw [Multiset.count_eq_one_of_mem (Finset.Icc 1 n).nodup hx1n,
        Multiset.count_eq_one_of_mem (Finset.Icc 2 n).nodup hx2,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hx1), zero_add]
    · have hx1n : x ∉ Finset.Icc 1 n := by
        rw [Finset.mem_Icc] at hx2 ⊢; omega
      rw [Multiset.count_eq_zero.mpr hx1n, Multiset.count_eq_zero.mpr hx2,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hx1), zero_add]

private theorem zetaWord_mem_quasiStirlingPerms {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {α : Fin m → List ℕ} (hα : α ∈ orderedPermPartitionsAt m n ⟨0, hm⟩) :
    zetaWord hm α ∈ quasiStirlingPerms (lowerMultiset n m) := by
  rw [quasiStirlingPerms_lowerMultiset, mem_multisetPerms_iff]
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [mem_orderedPermPartitionsAt_iff] at hα
  have hnodup0 := (mem_orderedPermPartitions_iff.mp hα.1).1 0
  obtain ⟨_, _, _, hsplit0⟩ := split_at_one_of_nodup hnodup0 hα.2
  have hsum := mem_orderedPermPartitions_iff_sum_multiset.mp hα.1
  rw [Fin.sum_univ_succ] at hsum
  dsimp only [zetaWord]
  rw [coe_flatMap_append_one]
  simp only [List.length_cons, List.length_ofFn, List.map_cons, List.sum_cons,
    List.map_ofFn, List.sum_ofFn]
  have h0_coe : Multiset.ofList ((disassembleBlocks 1 (α 0)).1.headD []) + {1} +
      ((disassembleBlocks 1 (α 0)).2 : Multiset ℕ) = (α 0 : Multiset ℕ) := by
    calc
      Multiset.ofList ((disassembleBlocks 1 (α 0)).1.headD []) + {1} +
          ((disassembleBlocks 1 (α 0)).2 : Multiset ℕ)
        = (((disassembleBlocks 1 (α 0)).1.headD [] ++
            ([1] ++ (disassembleBlocks 1 (α 0)).2) : List ℕ) : Multiset ℕ) := by
            rw [← Multiset.coe_add, ← Multiset.coe_add, add_assoc]; rfl
      _ = (α 0 : Multiset ℕ) := congrArg _ hsplit0
  change Multiset.replicate (m' + 1) 1 +
      (Multiset.ofList ((disassembleBlocks 1 (α 0)).1.headD []) +
        ∑ k : Fin m', (α k.succ : Multiset ℕ)) +
      ((disassembleBlocks 1 (α 0)).2 : Multiset ℕ) = lowerMultiset n (m' + 1)
  calc
    Multiset.replicate (m' + 1) 1 +
        (Multiset.ofList ((disassembleBlocks 1 (α 0)).1.headD []) +
          ∑ k : Fin m', (α k.succ : Multiset ℕ)) +
        ((disassembleBlocks 1 (α 0)).2 : Multiset ℕ)
      = Multiset.replicate m' 1 +
          ((Multiset.ofList ((disassembleBlocks 1 (α 0)).1.headD []) + {1} +
            ((disassembleBlocks 1 (α 0)).2 : Multiset ℕ)) +
            ∑ k : Fin m', (α k.succ : Multiset ℕ)) := by
          rw [Multiset.replicate_succ, ← Multiset.singleton_add]; ac_rfl
    _ = Multiset.replicate m' 1 + (Finset.Icc 1 n).val := by rw [h0_coe, hsum]
    _ = Multiset.replicate (m' + 1) 1 + (Finset.Icc 2 n).val := by
          rw [val_Icc_one_eq hn, Multiset.replicate_succ, ← Multiset.singleton_add]; ac_rfl
    _ = lowerMultiset n (m' + 1) := (lowerMultiset_def n (m' + 1)).symm

private theorem zetaInvTuple_zetaWord {m n : ℕ} (hm : 1 ≤ m)
    {α : Fin m → List ℕ} (hα : α ∈ orderedPermPartitionsAt m n ⟨0, hm⟩) :
    zetaInvTuple (zetaWord hm α) = α := by
  rw [mem_orderedPermPartitionsAt_iff] at hα
  have hpart := mem_orderedPermPartitions_iff.mp hα.1
  obtain ⟨_, hnot_σ, hnot_τ, hsplit0⟩ := split_at_one_of_nodup (hpart.1 ⟨0, hm⟩) hα.2
  have hnot_bs : ∀ b ∈ (disassembleBlocks 1 (α ⟨0, hm⟩)).1.headD [] ::
      (List.ofFn fun k : Fin (m - 1) ↦ α ⟨k.val + 1, by omega⟩), 1 ∉ b := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb_mid
    · exact hnot_σ
    · rcases List.mem_ofFn.mp hb_mid with ⟨k, rfl⟩
      have hne : (⟨k.val + 1, by omega⟩ : Fin m) ≠ ⟨0, hm⟩ := by
        intro heq
        have := congrArg Fin.val heq
        dsimp at this
        omega
      exact fun h1k ↦ hpart.2.1 _ _ hne h1k hα.2
  have hdis : disassembleBlocks 1 (zetaWord hm α) =
      ((disassembleBlocks 1 (α ⟨0, hm⟩)).1.headD [] ::
        (List.ofFn fun k : Fin (m - 1) ↦ α ⟨k.val + 1, by omega⟩),
        (disassembleBlocks 1 (α ⟨0, hm⟩)).2) :=
    disassembleBlocks_flatMap_of_not_mem hnot_bs hnot_τ
  funext i
  dsimp only [zetaInvTuple]
  rw [hdis]
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, hm⟩ := Fin.ext hi0
    subst hi_eq
    simpa using hsplit0
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0]
    let k : Fin (m - 1) := ⟨i.val - 1, by omega⟩
    have hi_val : i.val = k.val + 1 := by dsimp [k]; omega
    have hi_eq : (⟨k.val + 1, by omega⟩ : Fin m) = i := Fin.ext hi_val.symm
    rw [hi_val]
    simp [List.getD_eq_getElem?_getD, hi_eq]

private theorem list_eq_headD_cons_ofFn_getD :
    ∀ {l : List (List ℕ)} {m' : ℕ}, l.length = m' + 1 →
      l.headD [] :: List.ofFn (fun k : Fin m' ↦ l.getD (k.val + 1) []) = l
  | [], _, h => by simp at h
  | b :: bs, m', h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [List.headD_cons, List.cons.injEq, true_and]
    refine List.ext_getElem (by simp [h]) fun idx h1 h2 ↦ ?_
    rw [List.getElem_ofFn]
    simp [List.getD_eq_getElem?_getD, h2]

private theorem zetaWord_zetaInvTuple {m n : ℕ} (hm : 1 ≤ m)
    {π : List ℕ} (hπ : π ∈ quasiStirlingPerms (lowerMultiset n m)) :
    zetaWord hm (zetaInvTuple π) = π := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hcoe : (π : Multiset ℕ) = lowerMultiset n (m' + 1) := (mem_quasiStirlingPerms_iff.mp hπ).1
  have hc1 : π.count 1 = m' + 1 := by rw [← Multiset.coe_count, hcoe, count_lowerMultiset_one]
  let q := disassembleBlocks 1 π
  have hq_len : q.1.length = m' + 1 := (length_fst_disassembleBlocks 1 π).trans hc1
  have hq_not := disassembleBlocks_not_mem 1 π
  have hσ_mem : q.1.headD [] ∈ q.1 := by
    rcases hq1 : q.1 with _ | ⟨b, bs⟩
    · rw [hq1] at hq_len; simp at hq_len
    · exact List.mem_cons_self
  have hnot_σ : 1 ∉ q.1.headD [] := hq_not.1 _ hσ_mem
  have h0_eq : zetaInvTuple (m := m' + 1) π 0 =
      ([q.1.headD []].flatMap fun b ↦ b ++ [1]) ++ q.2 := by
    simp [zetaInvTuple, q, List.append_assoc]
  have hdis0 : disassembleBlocks 1 (zetaInvTuple (m := m' + 1) π 0) = ([q.1.headD []], q.2) := by
    rw [h0_eq]
    exact disassembleBlocks_flatMap_of_not_mem (by simpa using hnot_σ) hq_not.2
  dsimp only [zetaWord]
  change (((disassembleBlocks 1 (zetaInvTuple (m := m' + 1) π 0)).1.headD [] ::
      List.ofFn fun k : Fin m' ↦ zetaInvTuple (m := m' + 1) π k.succ).flatMap
      fun b ↦ b ++ [1]) ++ (disassembleBlocks 1 (zetaInvTuple (m := m' + 1) π 0)).2 = π
  rw [hdis0]
  have hmid : (List.ofFn fun k : Fin m' ↦ zetaInvTuple (m := m' + 1) π k.succ) =
      List.ofFn (fun k : Fin m' ↦ q.1.getD (k.val + 1) []) := by
    refine congrArg List.ofFn (funext fun k ↦ ?_)
    simp [zetaInvTuple, q, Fin.val_succ]
  rw [hmid, List.headD_cons, list_eq_headD_cons_ofFn_getD hq_len]
  exact disassembleBlocks_flatMap_append 1 π

private theorem zetaInvTuple_mem_orderedPermPartitionsAt {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {π : List ℕ} (hπ : π ∈ quasiStirlingPerms (lowerMultiset n m)) :
    zetaInvTuple π ∈ orderedPermPartitionsAt m n ⟨0, hm⟩ := by
  rw [mem_orderedPermPartitionsAt_iff, mem_orderedPermPartitions_iff_sum_multiset]
  refine ⟨?_, by simp [zetaInvTuple]⟩
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hcoe : (π : Multiset ℕ) = lowerMultiset n (m' + 1) := (mem_quasiStirlingPerms_iff.mp hπ).1
  have hc1 : π.count 1 = m' + 1 := by rw [← Multiset.coe_count, hcoe, count_lowerMultiset_one]
  let q := disassembleBlocks 1 π
  have hq_len : q.1.length = m' + 1 := (length_fst_disassembleBlocks 1 π).trans hc1
  have hflat : ((q.1.flatMap fun b ↦ b ++ [1]) ++ q.2 : List ℕ) = π :=
    disassembleBlocks_flatMap_append 1 π
  have hq_eq := list_eq_headD_cons_ofFn_getD hq_len
  have hcoe_lhs := congrArg (fun l : List ℕ ↦ (l : Multiset ℕ)) hflat
  rw [← hq_eq, coe_flatMap_append_one] at hcoe_lhs
  simp only [List.length_cons, List.length_ofFn, List.map_cons, List.sum_cons, List.map_ofFn,
    List.sum_ofFn] at hcoe_lhs
  apply add_left_cancel (a := Multiset.replicate m' 1)
  calc
    Multiset.replicate m' 1 + ∑ i : Fin (m' + 1), (zetaInvTuple π i : Multiset ℕ)
      = Multiset.replicate m' 1 +
          ((q.1.headD [] ++ ([1] ++ q.2) : List ℕ) : Multiset ℕ) +
          ∑ k : Fin m', Multiset.ofList (q.1.getD (k.val + 1) []) := by
          rw [Fin.sum_univ_succ]
          have h0 : zetaInvTuple (m := m' + 1) π 0 = q.1.headD [] ++ ([1] ++ q.2) := by
            simp [zetaInvTuple, q]
          have hs : ∀ k : Fin m', zetaInvTuple (m := m' + 1) π k.succ = q.1.getD (k.val + 1) [] :=
            fun k ↦ by simp [zetaInvTuple, q, Fin.val_succ]
          simp_rw [h0, hs]
          ac_rfl
    _ = Multiset.replicate (m' + 1) 1 +
          (Multiset.ofList (q.1.headD []) +
            ∑ k : Fin m', Multiset.ofList (q.1.getD (k.val + 1) [])) +
          (q.2 : Multiset ℕ) := by
          rw [← Multiset.coe_add, ← Multiset.coe_add, Multiset.replicate_succ,
            ← Multiset.singleton_add]
          change Multiset.replicate m' 1 +
              (Multiset.ofList (q.1.headD []) + ({1} + (q.2 : Multiset ℕ))) +
              ∑ k : Fin m', Multiset.ofList (q.1.getD (k.val + 1) []) =
            ({1} + Multiset.replicate m' 1) +
              (Multiset.ofList (q.1.headD []) +
                ∑ k : Fin m', Multiset.ofList (q.1.getD (k.val + 1) [])) +
              (q.2 : Multiset ℕ)
          ac_rfl
    _ = (π : Multiset ℕ) := hcoe_lhs
    _ = Multiset.replicate (m' + 1) 1 + (Finset.Icc 2 n).val :=
          hcoe.trans (lowerMultiset_def n (m' + 1))
    _ = Multiset.replicate m' 1 + (Finset.Icc 1 n).val := by
          rw [val_Icc_one_eq hn, Multiset.replicate_succ, ← Multiset.singleton_add]; ac_rfl

/-- Explicit bijection $\zeta : \mathcal{P}^1_{m,n} \simeq
\overline{\mathcal{Q}}_{\{1^m, 2, \dots, n\}}$ for $m, n \ge 1$, splitting
$\alpha_0 = \sigma 1 \tau$ uniquely at $1$ and mapping $\alpha$ to
$\sigma 1 \alpha_1 1 \dots \alpha_{m-1} 1 \tau$. -/
def zetaEquiv {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    { α // α ∈ orderedPermPartitionsAt m n ⟨0, hm⟩ } ≃
      { π // π ∈ quasiStirlingPerms (lowerMultiset n m) } where
  toFun α := ⟨zetaWord hm α.1, zetaWord_mem_quasiStirlingPerms hm hn α.2⟩
  invFun π := ⟨zetaInvTuple π.1, zetaInvTuple_mem_orderedPermPartitionsAt hm hn π.2⟩
  left_inv α := Subtype.ext (zetaInvTuple_zetaWord hm α.2)
  right_inv π := Subtype.ext (zetaWord_zetaInvTuple hm π.2)

/-! ### Statistic identities for `zetaEquiv` and generating function of `lowerMultiset` -/

private theorem plat_eq_zero_of_nodup :
    ∀ {b : List ℕ}, b ≠ [] → b.Nodup → (∀ x ∈ b, 0 < x) → plat b = 0
  | [], hne, _, _ => absurd rfl hne
  | [x], _, _, hpos => plat_singleton (hpos x List.mem_cons_self)
  | x :: y :: ys, _, hnodup, hpos => by
    rw [List.nodup_cons] at hnodup
    have hxy : x ≠ y := fun heq ↦ hnodup.1 (heq ▸ List.mem_cons_self)
    have htl_pos : ∀ z ∈ y :: ys, 0 < z := fun z hz ↦ hpos z (List.mem_cons_of_mem x hz)
    rw [plat_cons_of_ne_nil (hpos x List.mem_cons_self) (List.cons_ne_nil y ys) htl_pos,
      wordFirst_cons, ite_eq_right_iff.mpr (fun h ↦ absurd h hxy), add_zero]
    exact plat_eq_zero_of_nodup (List.cons_ne_nil y ys) hnodup.2 htl_pos

private theorem two_le_of_mem_component_ne_one {m n : ℕ} {α : Fin m → List ℕ}
    (hα : α ∈ orderedPermPartitions m n) {i : Fin m} {x : ℕ} (hx : x ∈ α i) (hne1 : x ≠ 1) :
    2 ≤ x := by
  have hbi := (mem_orderedPermPartitions_iff.mp hα).2.2
  have hx_icc : x ∈ Finset.Icc 1 n := by
    rw [← hbi, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, List.mem_toFinset.mpr hx⟩
  rw [Finset.mem_Icc] at hx_icc
  omega

private theorem length_filter_eq_nil_eq_sum :
    ∀ (l : List (List ℕ)),
      (l.filter (· = [])).length = (l.map fun b ↦ if b = [] then 1 else 0).sum
  | [] => rfl
  | b :: bs => by
    by_cases hb : b = []
    · subst hb
      simp [length_filter_eq_nil_eq_sum bs, Nat.add_comm]
    · simp [hb, length_filter_eq_nil_eq_sum bs]

private theorem sum_filter_ne_nil_map_eq_sum_map {g : List ℕ → ℕ} (hg0 : g [] = 0) :
    ∀ (l : List (List ℕ)), ((l.filter (· ≠ [])).map g).sum = (l.map g).sum
  | [] => rfl
  | b :: bs => by
    rw [List.filter_cons]
    by_cases hb : b = []
    · subst hb
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.sum_cons, hg0, zero_add]
      exact sum_filter_ne_nil_map_eq_sum_map hg0 bs
    · simp only [ne_eq, hb, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons,
        List.sum_cons]
      rw [sum_filter_ne_nil_map_eq_sum_map hg0 bs]

private def zetaPrefix {m : ℕ} (α : Fin (m + 1) → List ℕ) : List ℕ :=
  (disassembleBlocks 1 (α 0)).1.headD []

private def zetaSuffix {m : ℕ} (α : Fin (m + 1) → List ℕ) : List ℕ :=
  (disassembleBlocks 1 (α 0)).2

private def zetaMid {m : ℕ} (α : Fin (m + 1) → List ℕ) : List (List ℕ) :=
  List.ofFn fun k : Fin m ↦ α k.succ

private theorem zeta_parts_props {m' n : ℕ} (hm : 1 ≤ m' + 1)
    {α : Fin (m' + 1) → List ℕ} (hα : α ∈ orderedPermPartitionsAt (m' + 1) n ⟨0, hm⟩) :
    zetaWord hm α = zetaPrefix α ++ assembleBlocks 1 (zetaMid α) (zetaSuffix α) ∧
      α 0 = zetaPrefix α ++ assembleBlocks 1 [] (zetaSuffix α) ∧
      (∀ x ∈ zetaPrefix α, 2 ≤ x) ∧ (zetaPrefix α).Nodup ∧
      (∀ x ∈ zetaSuffix α, 2 ≤ x) ∧ 1 ∉ zetaSuffix α ∧ (zetaSuffix α).Nodup ∧
      (∀ b ∈ zetaMid α, 1 ∉ b) ∧ (∀ b ∈ zetaMid α, b.Nodup) ∧
      (∀ b ∈ zetaMid α, ∀ x ∈ b, 2 ≤ x) ∧
      (∀ b ∈ zetaMid α, ∀ x ∈ b, 0 < x) ∧ (∀ x ∈ zetaSuffix α, 0 < x) ∧
      (∀ x ∈ assembleBlocks 1 (zetaMid α) (zetaSuffix α), 0 < x) := by
  rw [mem_orderedPermPartitionsAt_iff] at hα
  have hpart := mem_orderedPermPartitions_iff.mp hα.1
  obtain ⟨_, hnot_σ, hnot_τ, hsplit0⟩ := split_at_one_of_nodup (hpart.1 0) hα.2
  change 1 ∉ zetaPrefix α at hnot_σ
  change 1 ∉ zetaSuffix α at hnot_τ
  change zetaPrefix α ++ (1 :: zetaSuffix α) = α 0 at hsplit0
  have hzw : zetaWord hm α = zetaPrefix α ++ assembleBlocks 1 (zetaMid α) (zetaSuffix α) :=
    zetaWord_eq_append_assembleBlocks hm α
  have h0w : α 0 = zetaPrefix α ++ assembleBlocks 1 [] (zetaSuffix α) := by
    rw [assembleBlocks_nil]
    exact hsplit0.symm
  have hσ_sub : ∀ x ∈ zetaPrefix α, 2 ≤ x := fun x hx ↦ by
    have hx0 : x ∈ α 0 := by rw [← hsplit0]; exact List.mem_append_left _ hx
    exact two_le_of_mem_component_ne_one hα.1 hx0 (by rintro rfl; exact hnot_σ hx)
  have hτ_sub : ∀ x ∈ zetaSuffix α, 2 ≤ x := fun x hx ↦ by
    have hx0 : x ∈ α 0 := by
      rw [← hsplit0]
      exact List.mem_append_right _ (List.mem_cons_of_mem 1 hx)
    exact two_le_of_mem_component_ne_one hα.1 hx0 (by rintro rfl; exact hnot_τ hx)
  have hnodup_split : (zetaPrefix α ++ (1 :: zetaSuffix α)).Nodup := by
    rw [hsplit0]; exact hpart.1 0
  have hσ_nodup : (zetaPrefix α).Nodup := (List.nodup_append.mp hnodup_split).1
  have hτ_nodup : (zetaSuffix α).Nodup :=
    (List.nodup_cons.mp (List.nodup_append.mp hnodup_split).2.1).2
  have hmid_not1 : ∀ b ∈ zetaMid α, 1 ∉ b := by
    intro b hb h1b
    rcases List.mem_ofFn.mp hb with ⟨k, rfl⟩
    exact hpart.2.1 k.succ 0 (Fin.succ_ne_zero k) h1b hα.2
  have hmid_nodup : ∀ b ∈ zetaMid α, b.Nodup := by
    intro b hb
    rcases List.mem_ofFn.mp hb with ⟨k, rfl⟩
    exact hpart.1 k.succ
  have hmid_sub : ∀ b ∈ zetaMid α, ∀ x ∈ b, 2 ≤ x := by
    intro b hb x hxb
    have hnot1 : x ≠ 1 := by rintro rfl; exact hmid_not1 b hb hxb
    rcases List.mem_ofFn.mp hb with ⟨k, rfl⟩
    exact two_le_of_mem_component_ne_one hα.1 hxb hnot1
  have hmid_pos : ∀ b ∈ zetaMid α, ∀ x ∈ b, 0 < x :=
    fun b hb x hxb ↦ by have := hmid_sub b hb x hxb; omega
  have hτ_pos : ∀ x ∈ zetaSuffix α, 0 < x := fun x hx ↦ by have := hτ_sub x hx; omega
  have hW_pos : ∀ x ∈ assembleBlocks 1 (zetaMid α) (zetaSuffix α), 0 < x := by
    intro x hx
    rcases mem_assembleBlocks_iff.mp hx with rfl | ⟨b, hb, hxb⟩ | hxτ
    · exact zero_lt_one
    · exact hmid_pos b hb x hxb
    · exact hτ_pos x hxτ
  exact ⟨hzw, h0w, hσ_sub, hσ_nodup, hτ_sub, hnot_τ, hτ_nodup,
    hmid_not1, hmid_nodup, hmid_sub, hmid_pos, hτ_pos, hW_pos⟩

private theorem sum_sdiff_emptyIndices_eq_sum_univ {m : ℕ} {g : List ℕ → ℕ} (hg0 : g [] = 0)
    (α : Fin m → List ℕ) :
    ∑ i ∈ Finset.univ \ emptyIndices α, g (α i) = ∑ i : Fin m, g (α i) :=
  Finset.sum_subset Finset.sdiff_subset fun i _ hi_not ↦ by
    rw [Finset.mem_sdiff] at hi_not
    push Not at hi_not
    rw [mem_emptyIndices_iff.mp (hi_not (Finset.mem_univ i)), hg0]

/-- The bijection $\zeta$ sends the empty-component count $|\mathcal{E}(\alpha)|$ to the plateau
count $\mathrm{plat}(\zeta(\alpha))$. -/
theorem plat_zetaEquiv {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (α : { α // α ∈ orderedPermPartitionsAt m n ⟨0, hm⟩ }) :
    plat (zetaEquiv hm hn α).1 = (emptyIndices α.1).card := by
  change plat (zetaWord hm α.1) = (emptyIndices α.1).card
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨hzw, _, hσ_sub, hσ_nodup, _, hnot_τ, hτ_nodup, hmid_not1, hmid_nodup,
    _, hmid_pos, hτ_pos, hW_pos⟩ := zeta_parts_props hm α.2
  have hplat_σW : plat (zetaPrefix α.1 ++ assembleBlocks 1 (zetaMid α.1) (zetaSuffix α.1)) =
      plat (assembleBlocks 1 (zetaMid α.1) (zetaSuffix α.1)) := by
    by_cases hσ_nil : zetaPrefix α.1 = []
    · simp [hσ_nil]
    · have hσ_pos : ∀ x ∈ zetaPrefix α.1, 0 < x := fun x hx ↦ by have := hσ_sub x hx; omega
      rw [plat_append hσ_nil (assembleBlocks_ne_nil 1 (zetaMid α.1) (zetaSuffix α.1)) hσ_pos hW_pos,
        wordFirst_assembleBlocks, plat_eq_zero_of_nodup hσ_nil hσ_nodup hσ_pos]
      have hlast : wordLast (zetaPrefix α.1) ≠ 1 := by
        have := hσ_sub (wordLast (zetaPrefix α.1)) (wordLast_mem_of_ne_nil hσ_nil); omega
      simp [hlast]
  rw [hzw, hplat_σW, plat_assembleBlocks zero_lt_one hmid_not1 hmid_pos hnot_τ hτ_pos]
  have hplat_τ : (if zetaSuffix α.1 = [] then 0 else plat (zetaSuffix α.1)) = 0 := by
    split_ifs with hτ_nil
    · rfl
    · exact plat_eq_zero_of_nodup hτ_nil hτ_nodup hτ_pos
  have hplat_mid : (((zetaMid α.1).filter (· ≠ [])).map plat).sum = 0 :=
    List.sum_eq_zero fun c hc ↦ by
      rcases List.mem_map.mp hc with ⟨b, hb, rfl⟩
      rw [List.mem_filter] at hb
      exact plat_eq_zero_of_nodup (of_decide_eq_true hb.2) (hmid_nodup b hb.1) (hmid_pos b hb.1)
  rw [hplat_τ, zero_add, hplat_mid, add_zero, length_filter_eq_nil_eq_sum]
  simp only [zetaMid, List.map_ofFn, List.sum_ofFn]
  rw [emptyIndices_def, Finset.card_filter, Fin.sum_univ_succ]
  have h0_ne : α.1 0 ≠ [] := List.ne_nil_of_mem (mem_orderedPermPartitionsAt_iff.mp α.2).2
  simp [h0_ne]

/-- The bijection $\zeta$ maps the sum of ascents over nonempty components of $\alpha$ to
$\mathrm{asc}(\zeta(\alpha))$. -/
theorem asc_zetaEquiv {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (α : { α // α ∈ orderedPermPartitionsAt m n ⟨0, hm⟩ }) :
    asc (zetaEquiv hm hn α).1 = ∑ i ∈ Finset.univ \ emptyIndices α.1, asc (α.1 i) := by
  change asc (zetaWord hm α.1) = ∑ i ∈ Finset.univ \ emptyIndices α.1, asc (α.1 i)
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨hzw, h0w, hσ_sub, _, _, _, _, _, _, hmid_sub, hmid_pos, hτ_pos, hW_pos⟩ :=
    zeta_parts_props hm α.2
  have hW0_pos : ∀ x ∈ assembleBlocks 1 [] (zetaSuffix α.1), 0 < x := by
    intro x hx
    rcases mem_assembleBlocks_iff.mp hx with rfl | ⟨_, hb, _⟩ | hxτ
    · exact zero_lt_one
    · simp at hb
    · exact hτ_pos x hxτ
  have hasc_W : asc (assembleBlocks 1 (zetaMid α.1) (zetaSuffix α.1)) =
      asc (assembleBlocks 1 [] (zetaSuffix α.1)) + ∑ k : Fin m', asc (α.1 k.succ) := by
    rw [asc_assembleBlocks zero_lt_one hmid_pos hτ_pos,
      asc_assembleBlocks zero_lt_one (by simp) hτ_pos]
    simp only [List.filter_nil, List.map_nil, List.sum_nil, add_zero]
    congr 1
    have hmap_eq : (((zetaMid α.1).filter (· ≠ [])).map fun b ↦
          asc b - 1 + (if 1 < wordFirst b then 1 else 0) + (if wordLast b < 1 then 1 else 0)) =
        ((zetaMid α.1).filter (· ≠ [])).map asc :=
      List.map_congr_left fun b hb ↦ by
        rw [List.mem_filter] at hb
        have hb_ne : b ≠ [] := of_decide_eq_true hb.2
        have h1asc : 1 ≤ asc b := one_le_asc_of_ne_nil hb_ne (hmid_pos b hb.1)
        have hwf : 1 < wordFirst b := by
          have := hmid_sub b hb.1 (wordFirst b) (wordFirst_mem_of_ne_nil hb_ne); omega
        have hwl : ¬ wordLast b < 1 := by
          have := hmid_sub b hb.1 (wordLast b) (wordLast_mem_of_ne_nil hb_ne); omega
        simp [hwf, hwl]; omega
    rw [hmap_eq, sum_filter_ne_nil_map_eq_sum_map asc_nil]
    simp [zetaMid, List.map_ofFn, List.sum_ofFn]
  have hasc_diff : asc (zetaPrefix α.1 ++ assembleBlocks 1 (zetaMid α.1) (zetaSuffix α.1)) =
      asc (zetaPrefix α.1 ++ assembleBlocks 1 [] (zetaSuffix α.1)) +
        ∑ k : Fin m', asc (α.1 k.succ) := by
    by_cases hσ_nil : zetaPrefix α.1 = []
    · simp [hσ_nil, hasc_W]
    · have hwl : ¬ wordLast (zetaPrefix α.1) < 1 := by
        have := hσ_sub (wordLast (zetaPrefix α.1)) (wordLast_mem_of_ne_nil hσ_nil); omega
      have h1W0 : 1 ≤ asc (assembleBlocks 1 [] (zetaSuffix α.1)) :=
        one_le_asc_of_ne_nil (assembleBlocks_ne_nil 1 [] (zetaSuffix α.1)) hW0_pos
      rw [asc_append (zetaPrefix α.1)
          (assembleBlocks_ne_nil 1 (zetaMid α.1) (zetaSuffix α.1)) hW_pos,
        asc_append (zetaPrefix α.1) (assembleBlocks_ne_nil 1 [] (zetaSuffix α.1)) hW0_pos,
        wordFirst_assembleBlocks, wordFirst_assembleBlocks, hasc_W]
      simp only [hwl, ↓reduceIte, add_zero]
      omega
  rw [hzw, hasc_diff, ← h0w, sum_sdiff_emptyIndices_eq_sum_univ asc_nil, Fin.sum_univ_succ]

/-- The bijection $\zeta$ maps the sum of descents over nonempty components of $\alpha$ to
$\mathrm{des}(\zeta(\alpha))$. -/
theorem des_zetaEquiv {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (α : { α // α ∈ orderedPermPartitionsAt m n ⟨0, hm⟩ }) :
    des (zetaEquiv hm hn α).1 = ∑ i ∈ Finset.univ \ emptyIndices α.1, des (α.1 i) := by
  change des (zetaWord hm α.1) = ∑ i ∈ Finset.univ \ emptyIndices α.1, des (α.1 i)
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨hzw, h0w, hσ_sub, _, _, _, _, _, _, hmid_sub, hmid_pos, hτ_pos, _⟩ :=
    zeta_parts_props hm α.2
  have hdes_W : des (assembleBlocks 1 (zetaMid α.1) (zetaSuffix α.1)) =
      des (assembleBlocks 1 [] (zetaSuffix α.1)) + ∑ k : Fin m', des (α.1 k.succ) := by
    rw [des_assembleBlocks zero_lt_one hmid_pos hτ_pos,
      des_assembleBlocks zero_lt_one (by simp) hτ_pos]
    simp only [List.filter_nil, List.map_nil, List.sum_nil, add_zero]
    congr 1
    have hmap_eq : (((zetaMid α.1).filter (· ≠ [])).map fun b ↦
          des b - 1 + (if wordFirst b < 1 then 1 else 0) + (if 1 < wordLast b then 1 else 0)) =
        ((zetaMid α.1).filter (· ≠ [])).map des :=
      List.map_congr_left fun b hb ↦ by
        rw [List.mem_filter] at hb
        have hb_ne : b ≠ [] := of_decide_eq_true hb.2
        have h1des : 1 ≤ des b := one_le_des_of_ne_nil hb_ne (hmid_pos b hb.1)
        have hwf : ¬ wordFirst b < 1 := by
          have := hmid_sub b hb.1 (wordFirst b) (wordFirst_mem_of_ne_nil hb_ne); omega
        have hwl : 1 < wordLast b := by
          have := hmid_sub b hb.1 (wordLast b) (wordLast_mem_of_ne_nil hb_ne); omega
        simp [hwf, hwl]; omega
    rw [hmap_eq, sum_filter_ne_nil_map_eq_sum_map des_nil]
    simp [zetaMid, List.map_ofFn, List.sum_ofFn]
  have hdes_diff : des (zetaPrefix α.1 ++ assembleBlocks 1 (zetaMid α.1) (zetaSuffix α.1)) =
      des (zetaPrefix α.1 ++ assembleBlocks 1 [] (zetaSuffix α.1)) +
        ∑ k : Fin m', des (α.1 k.succ) := by
    by_cases hσ_nil : zetaPrefix α.1 = []
    · simp [hσ_nil, hdes_W]
    · have hσ_pos : ∀ x ∈ zetaPrefix α.1, 0 < x := fun x hx ↦ by have := hσ_sub x hx; omega
      have h1σ : 1 ≤ des (zetaPrefix α.1) := one_le_des_of_ne_nil hσ_nil hσ_pos
      have hwl : 1 < wordLast (zetaPrefix α.1) := by
        have := hσ_sub (wordLast (zetaPrefix α.1)) (wordLast_mem_of_ne_nil hσ_nil); omega
      rw [des_append hσ_nil (assembleBlocks_ne_nil 1 (zetaMid α.1) (zetaSuffix α.1)) hσ_pos,
        des_append hσ_nil (assembleBlocks_ne_nil 1 [] (zetaSuffix α.1)) hσ_pos,
        wordFirst_assembleBlocks, wordFirst_assembleBlocks, hdes_W]
      simp only [hwl, ↓reduceIte]
      omega
  rw [hzw, hdes_diff, ← h0w, sum_sdiff_emptyIndices_eq_sum_univ des_nil, Fin.sum_univ_succ]

/-- Over any commutative semiring, the trivariate quasi-Stirling enumerator on
$\{1^m, 2, \dots, n\}$ ($m, n \ge 1$) equals the pointed partition polynomial
$P^1_{m,n}(t, u, v)$. -/
theorem quasiStirlingPoly_lowerMultiset_eq_partitionAtPoly {R : Type*} [CommSemiring R]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (t u v : R) :
    quasiStirlingPoly (lowerMultiset n m) t u v = partitionAtPoly m n ⟨0, hm⟩ t u v := by
  rw [quasiStirlingPoly_def, partitionAtPoly_def,
    ← Finset.sum_coe_sort (quasiStirlingPerms (lowerMultiset n m)),
    ← Finset.sum_coe_sort (orderedPermPartitionsAt m n ⟨0, hm⟩),
    ← (zetaEquiv hm hn).sum_comp]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [des_zetaEquiv hm hn α, asc_zetaEquiv hm hn α, plat_zetaEquiv hm hn α,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib,
    mul_comm _ (v ^ (emptyIndices α.1).card)]

/-- Exponential generating function formula for the trivariate quasi-Stirling polynomial on
$\{1^m, 2, \dots, n\}$ ($m, n \ge 1$):
$\overline{Q}_{\{1^m, 2, \dots, n\}}(t, u, v) =
\frac{n!}{m} [z^n] (\widetilde{A}(t, u; z) - 1 + v)^m$. -/
theorem quasiStirlingPoly_lowerMultiset_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (t u v : R) :
    quasiStirlingPoly (lowerMultiset n m) t u v =
      algebraMap ℚ R ((n.factorial : ℚ) / (m : ℚ)) *
        PowerSeries.coeff n ((tildeA t u - 1 + PowerSeries.C v) ^ m) := by
  rw [quasiStirlingPoly_lowerMultiset_eq_partitionAtPoly hm hn t u v,
    partitionAtPoly_first_eq hm hn t u v]

end Papers.arxiv_2106_04348
