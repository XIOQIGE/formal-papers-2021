module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Martínez-Pérez, José M. Rodríguez,
   "Upper and lower bounds for topological indices on unicyclic graphs", arXiv:2103.07705,
   https://arxiv.org/abs/2103.07705. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07705.ExtremalGraphs
public import Papers.arxiv_2103_07705.ConvexHelpers

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Unicyclic Graphs with Fixed Pendant Count: Majorization and Sharp Index Bounds

Formalization (under standard Lean axioms) of Section 5 of Martínez-Pérez and Rodríguez
(`arXiv:2103.07705v1`, lines 1084–1220) on unicyclic graphs with $n \ge 4$ vertices and
$1 \le p \le n - 3$ pendant vertices:

1. **Pendant vertex count and $S_{2n, p}$**: `pendantCount`, isomorphism invariance
   `Iso.pendantCount_eq`, sorted degree-sequence characterization
   `sortedDegSeqNat_eq_one_iff_gt_sub_pendantCount`, the degree-sequence class `IsInS2np`
   ($S_{2n, p}$), and membership `IsUnicyclic.sortedDegSeqNat_mem_S2np`.
2. **Extremal degree sequences $\mathbf{a}$ and $\mathbf{b}$**: `aSeqNat`, `aSeq`, `bSeqNat`, `bSeq`
   defined from $m = \lfloor (2n - p) / (n - p) \rfloor$ and $t = 2n - p - m(n - p)$, antitonicity,
   membership in $S_{2n, p}$, and closed-form vertex-sum and vertex-product evaluations.
3. **Extremal unicyclic graph realizations**: `pendantMinGraph` and `pendantMaxGraph` built by
   attaching $p$ pendant vertices to `SimpleGraph.cycleGraph (n - p)`, together with unicyclicity,
   vertex and pendant counts, sorted degree sequences, and topological index evaluations.
4. **Majorization and sharp topological-index bounds**: $\mathbf{a} \prec \mathbf{x}_G \prec
   \mathbf{b}$ (`majorizedBy_sortedDegSeq_of_pendantCount`) and sharp attainable lower and upper
   bounds for $I_f(G)$ (convex and concave $f$ on $[2, \infty)$), $II_f(G)$ (log-convex and
   log-concave $f$ on $[2, \infty)$ with $f(1) \ge 0$), and $SEI_a(G)$ ($a > 1$ or
   $0 < a \le e^{-1}$).

## Main declarations

* `Papers.arxiv_2103_07705.pendantCount`, `Papers.arxiv_2103_07705.pendantCount_def`,
  `Papers.arxiv_2103_07705.Iso.pendantCount_eq`,
  `Papers.arxiv_2103_07705.sortedDegSeqNat_eq_one_iff_gt_sub_pendantCount`,
  `Papers.arxiv_2103_07705.IsInS2np`, `Papers.arxiv_2103_07705.isInS2np_def`,
  `Papers.arxiv_2103_07705.isInS2np_iff`,
  `Papers.arxiv_2103_07705.IsUnicyclic.sortedDegSeqNat_mem_S2np`
* `Papers.arxiv_2103_07705.pendantQuot`, `Papers.arxiv_2103_07705.pendantRem`,
  `Papers.arxiv_2103_07705.aSeqNat`, `Papers.arxiv_2103_07705.aSeq`,
  `Papers.arxiv_2103_07705.bSeqNat`, `Papers.arxiv_2103_07705.bSeq`,
  `Papers.arxiv_2103_07705.aSeq_antitone`, `Papers.arxiv_2103_07705.bSeq_antitone`,
  `Papers.arxiv_2103_07705.aSeqNat_mem_S2np`, `Papers.arxiv_2103_07705.bSeqNat_mem_S2np`
* `Papers.arxiv_2103_07705.pendantMaxGraph`, `Papers.arxiv_2103_07705.pendantMinGraph`,
  `Papers.arxiv_2103_07705.card_pendantMaxGraph`,
  `Papers.arxiv_2103_07705.card_pendantMinGraph`,
  `Papers.arxiv_2103_07705.pendantMaxGraph_isUnicyclic`,
  `Papers.arxiv_2103_07705.pendantMinGraph_isUnicyclic`,
  `Papers.arxiv_2103_07705.sortedDegSeq_pendantMaxGraph`,
  `Papers.arxiv_2103_07705.sortedDegSeq_pendantMinGraph`
* `Papers.arxiv_2103_07705.majorizedBy_sortedDegSeq_of_pendantCount`,
  `Papers.arxiv_2103_07705.majorizedBy_sortedDegSeq_of_card_eq`,
  `Papers.arxiv_2103_07705.addVertexIndex_bounds_of_convexOn_of_pendantCount`,
  `Papers.arxiv_2103_07705.addVertexIndex_bounds_of_concaveOn_of_pendantCount`,
  `Papers.arxiv_2103_07705.mulVertexIndex_bounds_of_log_convexOn_of_pendantCount`,
  `Papers.arxiv_2103_07705.mulVertexIndex_bounds_of_log_concaveOn_of_pendantCount`,
  `Papers.arxiv_2103_07705.variableSumExdegIndex_bounds_of_pendantCount`

## Source correspondence

Corresponds to Section 5 of Martínez-Pérez and Rodríguez (`arXiv:2103.07705`, lines 1084–1220):

* Definition of $S_{2n, p}$ (lines 1086–1087): `pendantCount`, `IsInS2np`,
  `sortedDegSeqNat_eq_one_iff_gt_sub_pendantCount`, `IsUnicyclic.sortedDegSeqNat_mem_S2np`.
* `` (lines 1092–1139): `aSeqNat`, `aSeq`, `bSeqNat`, `bSeq`,
  `majorizedBy_sortedDegSeq_of_pendantCount`, `majorizedBy_sortedDegSeq_of_card_eq`.
* `` (lines 1145–1160): `addVertexIndex_bounds_of_convexOn_of_pendantCount`.
* `` (lines 1165–1170): `addVertexIndex_bounds_of_concaveOn_of_pendantCount`.
* `` (lines 1175–1182): `mulVertexIndex_bounds_of_log_convexOn_of_pendantCount`.
* `` (lines 1184–1191): `mulVertexIndex_bounds_of_log_concaveOn_of_pendantCount`.
* `` (lines 1204–1220): `variableSumExdegIndex_bounds_of_pendantCount`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2103_07705

/-! ### 1. Pendant Vertex Count and `S_{2n, p}` -/

section PendantCountAndClass

private lemma congr_degree_vert {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (h : u = v) : G.degree u = G.degree v := by
  subst h; rfl

private lemma card_filter_Ico {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < b).card = b - a := by
  rw [← Fintype.card_fin (b - a)]
  refine (Finset.card_bij (fun j _ ↦ (⟨a + j.val, by omega⟩ : Fin n))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega,
      by dsimp only; omega⟩)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
    (fun i hi ↦ ?_)).symm
  have hi' := (Finset.mem_filter.mp hi).2
  exact ⟨⟨i.val - a, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩

private lemma card_filter_lt {n b : ℕ} (hbn : b ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < b).card = b := by
  simpa using card_filter_Ico (Nat.zero_le b) hbn

private lemma card_filter_ge {n a : ℕ} (han : a ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ a ≤ i.val).card = n - a := by
  simpa using card_filter_Ico han le_rfl

private lemma antitone_eq_one_iff_sub_le {n : ℕ} {x : Fin n → ℕ}
    (hanti : Antitone x) (hpos : ∀ i, 1 ≤ x i) (i : Fin n) :
    x i = 1 ↔ n - (Finset.univ.filter fun j : Fin n ↦ x j = 1).card ≤ i.val := by
  let S := Finset.univ.filter fun j : Fin n ↦ x j = 1
  change x i = 1 ↔ n - S.card ≤ i.val
  constructor
  · intro hxi
    have hsub : (Finset.univ.filter fun j : Fin n ↦ i.val ≤ j.val) ⊆ S := fun j hj ↦ by
      have hij : i ≤ j := Fin.le_def.mpr (Finset.mem_filter.mp hj).2
      have hle : x j ≤ 1 := hxi ▸ hanti hij
      have hge := hpos j
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
    have hcard := Finset.card_le_card hsub
    rw [card_filter_ge i.isLt.le] at hcard; omega
  · intro hle
    by_contra hne
    have h2 : 2 ≤ x i := by have := hpos i; omega
    have hsub : S ⊆ Finset.univ.filter fun j : Fin n ↦ i.val + 1 ≤ j.val := fun j hj ↦ by
      have hxj : x j = 1 := (Finset.mem_filter.mp hj).2
      have hlt : i.val < j.val := by
        by_contra hji
        have := hanti (Fin.le_def.mpr (by omega : j.val ≤ i.val)); omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
    have hcard := Finset.card_le_card hsub
    rw [card_filter_ge i.isLt] at hcard; omega

/-- The number of pendant (degree-`1`) vertices of a finite simple graph `G`. -/
def pendantCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun v : V ↦ G.IsPendant v).card

/-- Definitional unfolding of `pendantCount`. -/
theorem pendantCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    pendantCount G = (Finset.univ.filter fun v : V ↦ G.IsPendant v).card := rfl

/-- Bridge from `pendantCount G` to `SimpleGraph.degreeCount G 1`. -/
theorem pendantCount_eq_degreeCount_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : pendantCount G = G.degreeCount 1 := rfl

/-- Graph isomorphisms preserve `pendantCount`. -/
theorem Iso.pendantCount_eq {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    pendantCount G₁ = pendantCount G₂ := by
  rw [pendantCount_def, pendantCount_def]
  refine Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ ?_)
    (fun _ _ _ _ h ↦ e.injective h) (fun w hw ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact (e.isPendant_iff v).mpr hv
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨e.symm w, (e.isPendant_iff (e.symm w)).mp (by simpa using hw), e.apply_symm_apply w⟩

/-- The number of `1`s in `sortedDegSeqNat G` equals `pendantCount G`. -/
theorem card_sortedDegSeqNat_eq_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ sortedDegSeqNat G i = 1).card =
      pendantCount G := by
  let x : Fin (Fintype.card V) → ℕ := fun i ↦ G.degree ((Fintype.equivFin V).symm i)
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort x
  rw [pendantCount_def]
  refine Finset.card_bij (fun i _ ↦ (Fintype.equivFin V).symm (σ i))
    (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ σ.injective ((Fintype.equivFin V).symm.injective h))
    (fun v hv ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.isPendant_iff] at hi ⊢
    rw [sortedDegSeqNat_def] at hi; change TauCeti.decSort x i = 1 at hi; rwa [hσ] at hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.isPendant_iff] at hv ⊢
    refine ⟨σ.symm (Fintype.equivFin V v), ?_, by simp⟩
    rw [sortedDegSeqNat_def]
    change TauCeti.decSort x (σ.symm (Fintype.equivFin V v)) = 1
    rw [hσ]; dsimp only [x, Function.comp_apply]
    rw [Equiv.apply_symm_apply, congr_degree_vert G (Equiv.symm_apply_apply (Fintype.equivFin V) v)]
    exact hv

/-- Every unicyclic graph on `n` vertices has at most `n - 3` pendant vertices. -/
theorem IsUnicyclic.pendantCount_le_card_sub_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    pendantCount G ≤ Fintype.card V - 3 := by
  classical
  have h3 := IsUnicyclic.three_le_card_two_le_degree hG
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (p := fun v : V ↦ G.IsPendant v)
  rw [Finset.card_univ] at hpart
  have hsub : (Finset.univ.filter fun v : V ↦ 2 ≤ G.degree v) ⊆
      Finset.univ.filter fun v : V ↦ ¬G.IsPendant v := fun v hv ↦ by
    have hv2 := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩
    rw [SimpleGraph.isPendant_iff]; omega
  have hle := Finset.card_le_card hsub
  rw [pendantCount_def]; omega

/-- For a unicyclic graph `G` with `n` vertices and `p = pendantCount G` pendants, the `i`-th
entry (0-based) of `sortedDegSeqNat G` equals `1` iff `n - p ≤ i.val` (1-based `j > n - p`). -/
theorem sortedDegSeqNat_eq_one_iff_gt_sub_pendantCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (i : Fin (Fintype.card V)) :
    sortedDegSeqNat G i = 1 ↔ Fintype.card V - pendantCount G ≤ i.val := by
  rw [← card_sortedDegSeqNat_eq_one G]
  exact antitone_eq_one_iff_sub_le (sortedDegSeqNat_antitone G)
    (IsUnicyclic.sortedDegSeq_mem_S2n hG).2.2.1 i

/-- Real-valued version of `sortedDegSeqNat_eq_one_iff_gt_sub_pendantCount`. -/
theorem sortedDegSeq_eq_one_iff_gt_sub_pendantCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (i : Fin (Fintype.card V)) :
    sortedDegSeq G i = 1 ↔ Fintype.card V - pendantCount G ≤ i.val := by
  rw [sortedDegSeq_eq_natCast]; dsimp only
  exact_mod_cast sortedDegSeqNat_eq_one_iff_gt_sub_pendantCount hG i

/-- The class `S_{2n, p}` of tuples `x ∈ S_{2n}` such that `x_i = 1` iff `n - p ≤ i`
(corresponding to 1-based index `j > n - p`). -/
def IsInS2np {n : ℕ} (p : ℕ) (x : Fin n → ℕ) : Prop :=
  IsInS2n x ∧ ∀ i : Fin n, x i = 1 ↔ n - p ≤ i.val

/-- Definitional unfolding of `IsInS2np`. -/
theorem isInS2np_def {n : ℕ} (p : ℕ) (x : Fin n → ℕ) :
    IsInS2np p x ↔ IsInS2n x ∧ ∀ i : Fin n, x i = 1 ↔ n - p ≤ i.val := Iff.rfl

/-- Equivalence characterization of `IsInS2np`. -/
@[simp, grind =]
theorem isInS2np_iff {n : ℕ} {p : ℕ} {x : Fin n → ℕ} :
    IsInS2np p x ↔ IsInS2n x ∧ ∀ i : Fin n, x i = 1 ↔ n - p ≤ i.val := Iff.rfl

/-- The `ℕ`-valued sorted degree sequence of a unicyclic graph `G` belongs to `S_{2n, p}`
with `p = pendantCount G`. -/
theorem IsUnicyclic.sortedDegSeqNat_mem_S2np {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    IsInS2np (pendantCount G) (sortedDegSeqNat G) :=
  ⟨IsUnicyclic.sortedDegSeq_mem_S2n hG, sortedDegSeqNat_eq_one_iff_gt_sub_pendantCount hG⟩

end PendantCountAndClass

/-! ### 2. Extremal Degree Sequences `a` and `b` in `S_{2n, p}` -/

section ExtremalSequences

/-- Quotient parameter `m = ⌊(2n - p) / (n - p)⌋` for extremal degree sequences in `S_{2n, p}`. -/
def pendantQuot (n p : ℕ) : ℕ := (2 * n - p) / (n - p)

/-- Definitional unfolding of `pendantQuot`. -/
theorem pendantQuot_def (n p : ℕ) : pendantQuot n p = (2 * n - p) / (n - p) := rfl

/-- Remainder parameter `t = 2n - p - m(n - p)` for extremal degree sequences in `S_{2n, p}`. -/
def pendantRem (n p : ℕ) : ℕ := (2 * n - p) - pendantQuot n p * (n - p)

/-- Definitional unfolding of `pendantRem`. -/
theorem pendantRem_def (n p : ℕ) :
    pendantRem n p = (2 * n - p) - pendantQuot n p * (n - p) := rfl

/-- For `n ≥ 4`, `1 ≤ p`, and `p ≤ n - 3`, the quotient `m = ⌊(2n - p) / (n - p)⌋` satisfies
`2 ≤ m`. -/
theorem two_le_pendantQuot {n p : ℕ} (hn : 4 ≤ n) (hp1 : 1 ≤ p) (hp2 : p ≤ n - 3) :
    2 ≤ pendantQuot n p := by
  rw [pendantQuot_def, Nat.le_div_iff_mul_le (by omega : 0 < n - p)]; omega

/-- For `n ≥ 4` and `p ≤ n - 3`, the remainder `t = 2n - p - m(n - p)` satisfies
`t < n - p`. -/
theorem pendantRem_lt {n p : ℕ} (hn : 4 ≤ n) (hp2 : p ≤ n - 3) :
    pendantRem n p < n - p := by
  have hmod : pendantRem n p = (2 * n - p) % (n - p) := by
    rw [pendantRem_def, pendantQuot_def]
    have hdiv := Nat.div_add_mod (2 * n - p) (n - p)
    rw [mul_comm] at hdiv; omega
  rw [hmod]; exact Nat.mod_lt _ (by omega)

/-- Division identity `m * (n - p) + t = 2 * n - p`. -/
theorem pendantQuot_mul_add_pendantRem (n p : ℕ) :
    pendantQuot n p * (n - p) + pendantRem n p = 2 * n - p := by
  rw [pendantRem_def, pendantQuot_def]
  have hdiv := Nat.div_add_mod (2 * n - p) (n - p)
  rw [mul_comm] at hdiv; omega

/-- The `ℕ`-valued lower-extremal degree sequence `a` in `S_{2n, p}`. -/
def aSeqNat (n p : ℕ) (i : Fin n) : ℕ :=
  if i.val < pendantRem n p then pendantQuot n p + 1
  else if i.val < n - p then pendantQuot n p
  else 1

/-- Definitional unfolding of `aSeqNat`. -/
theorem aSeqNat_def (n p : ℕ) (i : Fin n) :
    aSeqNat n p i =
      if i.val < pendantRem n p then pendantQuot n p + 1
      else if i.val < n - p then pendantQuot n p
      else 1 := rfl

/-- The `ℝ`-valued lower-extremal degree sequence `a` in `S_{2n, p}`. -/
def aSeq (n p : ℕ) (i : Fin n) : ℝ := (aSeqNat n p i : ℝ)

/-- Definitional unfolding of `aSeq`. -/
theorem aSeq_def (n p : ℕ) (i : Fin n) : aSeq n p i = (aSeqNat n p i : ℝ) := rfl

/-- `aSeq n p` is the `ℕ → ℝ` cast of `aSeqNat n p`. -/
theorem aSeq_eq_natCast (n p : ℕ) : aSeq n p = fun i ↦ (aSeqNat n p i : ℝ) := rfl

/-- Explicit real-valued piecewise formula for `aSeq n p i`. -/
theorem aSeq_apply (n p : ℕ) (i : Fin n) :
    aSeq n p i =
      if i.val < pendantRem n p then (pendantQuot n p : ℝ) + 1
      else if i.val < n - p then (pendantQuot n p : ℝ)
      else 1 := by
  rw [aSeq_def, aSeqNat_def]; split_ifs <;> simp

/-- The `ℕ`-valued upper-extremal degree sequence `b` in `S_{2n, p}`. -/
def bSeqNat (n p : ℕ) (i : Fin n) : ℕ :=
  if i.val = 0 then p + 2 else if i.val < n - p then 2 else 1

/-- Definitional unfolding of `bSeqNat`. -/
theorem bSeqNat_def (n p : ℕ) (i : Fin n) :
    bSeqNat n p i = if i.val = 0 then p + 2 else if i.val < n - p then 2 else 1 := rfl

/-- The `ℝ`-valued upper-extremal degree sequence `b` in `S_{2n, p}`. -/
def bSeq (n p : ℕ) (i : Fin n) : ℝ := (bSeqNat n p i : ℝ)

/-- Definitional unfolding of `bSeq`. -/
theorem bSeq_def (n p : ℕ) (i : Fin n) : bSeq n p i = (bSeqNat n p i : ℝ) := rfl

/-- `bSeq n p` is the `ℕ → ℝ` cast of `bSeqNat n p`. -/
theorem bSeq_eq_natCast (n p : ℕ) : bSeq n p = fun i ↦ (bSeqNat n p i : ℝ) := rfl

/-- Explicit real-valued piecewise formula for `bSeq n p i`. -/
theorem bSeq_apply (n p : ℕ) (i : Fin n) :
    bSeq n p i = if i.val = 0 then (p : ℝ) + 2 else if i.val < n - p then 2 else 1 := by
  rw [bSeq_def, bSeqNat_def]; split_ifs <;> simp

/-- `aSeqNat n p` is nonincreasing (`Antitone`). -/
theorem aSeqNat_antitone {n p : ℕ} (hn : 4 ≤ n) (hp1 : 1 ≤ p) (hp2 : p ≤ n - 3) :
    Antitone (aSeqNat n p) := by
  have hm := two_le_pendantQuot hn hp1 hp2
  intro i j hij; have hij' : i.val ≤ j.val := hij
  rw [aSeqNat_def, aSeqNat_def]; split_ifs <;> omega

/-- `aSeq n p` is nonincreasing (`Antitone`). -/
theorem aSeq_antitone {n p : ℕ} (hn : 4 ≤ n) (hp1 : 1 ≤ p) (hp2 : p ≤ n - 3) :
    Antitone (aSeq n p) :=
  fun _ _ hij ↦ Nat.cast_le.mpr (aSeqNat_antitone hn hp1 hp2 hij)

/-- `bSeqNat n p` is nonincreasing (`Antitone`). -/
theorem bSeqNat_antitone (n p : ℕ) : Antitone (bSeqNat n p) := by
  intro i j hij; have hij' : i.val ≤ j.val := hij
  rw [bSeqNat_def, bSeqNat_def]; split_ifs <;> omega

/-- `bSeq n p` is nonincreasing (`Antitone`). -/
theorem bSeq_antitone (n p : ℕ) : Antitone (bSeq n p) :=
  fun _ _ hij ↦ Nat.cast_le.mpr (bSeqNat_antitone n p hij)

private lemma filter_lt_lt {n t k : ℕ} (htk : t ≤ k) :
    ((Finset.univ.filter fun i : Fin n ↦ i.val < k).filter (fun i : Fin n ↦ i.val < t)) =
      Finset.univ.filter fun i : Fin n ↦ i.val < t := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

private lemma filter_lt_not_lt {n t k : ℕ} :
    ((Finset.univ.filter fun i : Fin n ↦ i.val < k).filter (fun i : Fin n ↦ ¬i.val < t)) =
      Finset.univ.filter fun i : Fin n ↦ t ≤ i.val ∧ i.val < k := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

private lemma filter_not_lt {n k : ℕ} :
    (Finset.univ.filter fun i : Fin n ↦ ¬i.val < k) =
      Finset.univ.filter fun i : Fin n ↦ k ≤ i.val := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]

private lemma sum_piecewise_three {α : Type*} [AddCommMonoid α] {n t k : ℕ}
    (htk : t ≤ k) (hkn : k ≤ n) (c₁ c₂ c₃ : α) :
    ∑ i : Fin n, (if i.val < t then c₁ else if i.val < k then c₂ else c₃) =
      t • c₁ + (k - t) • c₂ + (n - k) • c₃ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < k),
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun i : Fin n ↦ i.val < k)
      (fun i : Fin n ↦ i.val < t), filter_lt_lt htk, filter_lt_not_lt, filter_not_lt]
  have s1 :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < t),
        (if i.val < t then c₁ else if i.val < k then c₂ else c₃) = t • c₁ := by
    rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2,
      Finset.sum_const, card_filter_lt (htk.trans hkn)]
  have s2 :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ t ≤ i.val ∧ i.val < k),
        (if i.val < t then c₁ else if i.val < k then c₂ else c₃) = (k - t) • c₂ := by
    rw [Finset.sum_congr rfl fun i hi ↦ ?_, Finset.sum_const, card_filter_Ico htk hkn]
    have hi' := (Finset.mem_filter.mp hi).2
    rw [ite_eq_right (not_lt.mpr hi'.1), ite_eq_left hi'.2]
  have s3 :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val),
        (if i.val < t then c₁ else if i.val < k then c₂ else c₃) = (n - k) • c₃ := by
    rw [Finset.sum_congr rfl fun i hi ↦ ?_, Finset.sum_const, card_filter_ge hkn]
    have hi' : k ≤ i.val := (Finset.mem_filter.mp hi).2
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [s1, s2, s3]

private lemma prod_piecewise_three {α : Type*} [CommMonoid α] {n t k : ℕ}
    (htk : t ≤ k) (hkn : k ≤ n) (c₁ c₂ c₃ : α) :
    ∏ i : Fin n, (if i.val < t then c₁ else if i.val < k then c₂ else c₃) =
      c₁ ^ t * c₂ ^ (k - t) * c₃ ^ (n - k) := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ i.val < k),
    ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.filter fun i : Fin n ↦ i.val < k)
      (fun i : Fin n ↦ i.val < t), filter_lt_lt htk, filter_lt_not_lt, filter_not_lt]
  have p1 :
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < t),
        (if i.val < t then c₁ else if i.val < k then c₂ else c₃) = c₁ ^ t := by
    rw [Finset.prod_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2,
      Finset.prod_const, card_filter_lt (htk.trans hkn)]
  have p2 :
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ t ≤ i.val ∧ i.val < k),
        (if i.val < t then c₁ else if i.val < k then c₂ else c₃) = c₂ ^ (k - t) := by
    rw [Finset.prod_congr rfl fun i hi ↦ ?_, Finset.prod_const, card_filter_Ico htk hkn]
    have hi' := (Finset.mem_filter.mp hi).2
    rw [ite_eq_right (not_lt.mpr hi'.1), ite_eq_left hi'.2]
  have p3 :
      ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ k ≤ i.val),
        (if i.val < t then c₁ else if i.val < k then c₂ else c₃) = c₃ ^ (n - k) := by
    rw [Finset.prod_congr rfl fun i hi ↦ ?_, Finset.prod_const, card_filter_ge hkn]
    have hi' : k ≤ i.val := (Finset.mem_filter.mp hi).2
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [p1, p2, p3]

/-- Total sum of `aSeqNat n p` equals `2 * n`. -/
theorem sum_aSeqNat {n p : ℕ} (hn : 4 ≤ n) (hp1 : 1 ≤ p) (hp2 : p ≤ n - 3) :
    ∑ i : Fin n, aSeqNat n p i = 2 * n := by
  have hm := two_le_pendantQuot hn hp1 hp2
  have ht := pendantRem_lt hn hp2
  have hdiv := pendantQuot_mul_add_pendantRem n p
  simp_rw [aSeqNat_def]
  rw [sum_piecewise_three ht.le (by omega : n - p ≤ n), smul_eq_mul, smul_eq_mul, smul_eq_mul,
    Nat.sub_sub_self (by omega : p ≤ n)]
  zify [show 1 ≤ pendantQuot n p by omega, show pendantRem n p ≤ n - p by omega,
    show p ≤ n by omega, show p ≤ 2 * n by omega] at hdiv ⊢
  linarith

/-- Total sum of `aSeq n p` equals `2 * (n : ℝ)`. -/
theorem sum_aSeq {n p : ℕ} (hn : 4 ≤ n) (hp1 : 1 ≤ p) (hp2 : p ≤ n - 3) :
    ∑ i : Fin n, aSeq n p i = 2 * (n : ℝ) := by
  simp_rw [aSeq_def]; exact_mod_cast sum_aSeqNat hn hp1 hp2

/-- Total sum of `bSeqNat n p` equals `2 * n`. -/
theorem sum_bSeqNat {n p : ℕ} (hn : 4 ≤ n) (hp2 : p ≤ n - 3) :
    ∑ i : Fin n, bSeqNat n p i = 2 * n := by
  have hfun : (fun i : Fin n ↦ bSeqNat n p i) =
      fun i : Fin n ↦ if i.val < 1 then p + 2 else if i.val < n - p then 2 else 1 := by
    ext i; rw [bSeqNat_def]; simp only [Nat.lt_one_iff]
  rw [hfun, sum_piecewise_three (by omega : 1 ≤ n - p) (by omega : n - p ≤ n),
    one_nsmul, smul_eq_mul, smul_eq_mul, Nat.sub_sub_self (by omega : p ≤ n)]
  omega

/-- Total sum of `bSeq n p` equals `2 * (n : ℝ)`. -/
theorem sum_bSeq {n p : ℕ} (hn : 4 ≤ n) (hp2 : p ≤ n - 3) :
    ∑ i : Fin n, bSeq n p i = 2 * (n : ℝ) := by
  simp_rw [bSeq_def]; exact_mod_cast sum_bSeqNat hn hp2

/-- `aSeqNat n p` belongs to `S_{2n, p}` for `n ≥ 4` and `1 ≤ p ≤ n - 3`. -/
theorem aSeqNat_mem_S2np {n p : ℕ} (hn : 4 ≤ n) (hp1 : 1 ≤ p) (hp2 : p ≤ n - 3) :
    IsInS2np p (aSeqNat n p) := by
  have hm := two_le_pendantQuot hn hp1 hp2
  have ht := pendantRem_lt hn hp2
  refine ⟨⟨by omega, aSeqNat_antitone hn hp1 hp2, fun i ↦ ?_, sum_aSeqNat hn hp1 hp2⟩, fun i ↦ ?_⟩
  · rw [aSeqNat_def]; split_ifs <;> omega
  · rw [aSeqNat_def]; split_ifs <;> omega

/-- `bSeqNat n p` belongs to `S_{2n, p}` for `n ≥ 4` and `1 ≤ p ≤ n - 3`. -/
theorem bSeqNat_mem_S2np {n p : ℕ} (hn : 4 ≤ n) (hp1 : 1 ≤ p) (hp2 : p ≤ n - 3) :
    IsInS2np p (bSeqNat n p) := by
  refine ⟨⟨by omega, bSeqNat_antitone n p, fun i ↦ ?_, sum_bSeqNat hn hp2⟩, fun i ↦ ?_⟩
  · rw [bSeqNat_def]; split_ifs <;> omega
  · rw [bSeqNat_def]; split_ifs <;> omega

private lemma comp_aSeq_eq_ite {n p : ℕ} (g : ℝ → ℝ) (i : Fin n) :
    g (aSeq n p i) =
      if i.val < pendantRem n p then g ((pendantQuot n p : ℝ) + 1)
      else if i.val < n - p then g (pendantQuot n p : ℝ)
      else g 1 := by
  rw [aSeq_apply]; split_ifs <;> rfl

private lemma comp_bSeq_eq_ite {n p : ℕ} (g : ℝ → ℝ) (i : Fin n) :
    g (bSeq n p i) =
      if i.val < 1 then g ((p : ℝ) + 2) else if i.val < n - p then g 2 else g 1 := by
  rw [bSeq_apply]; simp only [Nat.lt_one_iff]; split_ifs <;> rfl

/-- Closed-form sum evaluation of `g ∘ aSeq n p` on `Fin n`. -/
theorem sum_comp_aSeq {n p : ℕ} (hn : 4 ≤ n) (hp2 : p ≤ n - 3) (g : ℝ → ℝ) :
    ∑ i : Fin n, g (aSeq n p i) =
      (pendantRem n p : ℝ) * g ((pendantQuot n p : ℝ) + 1) +
        ((n : ℝ) - (p : ℝ) - (pendantRem n p : ℝ)) * g (pendantQuot n p : ℝ) +
        (p : ℝ) * g 1 := by
  have ht := pendantRem_lt hn hp2
  simp_rw [comp_aSeq_eq_ite g]
  rw [sum_piecewise_three ht.le (by omega : n - p ≤ n),
    nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.sub_sub_self (by omega : p ≤ n),
    Nat.cast_sub ht.le, Nat.cast_sub (by omega : p ≤ n)]

/-- Closed-form product evaluation of `g ∘ aSeq n p` on `Fin n`. -/
theorem prod_comp_aSeq {n p : ℕ} (hn : 4 ≤ n) (hp2 : p ≤ n - 3) (g : ℝ → ℝ) :
    ∏ i : Fin n, g (aSeq n p i) =
      g ((pendantQuot n p : ℝ) + 1) ^ pendantRem n p *
        g (pendantQuot n p : ℝ) ^ (n - p - pendantRem n p) *
        g 1 ^ p := by
  have ht := pendantRem_lt hn hp2
  simp_rw [comp_aSeq_eq_ite g]
  rw [prod_piecewise_three ht.le (by omega : n - p ≤ n), Nat.sub_sub_self (by omega : p ≤ n)]

/-- Closed-form sum evaluation of `g ∘ bSeq n p` on `Fin n`. -/
theorem sum_comp_bSeq {n p : ℕ} (hn : 4 ≤ n) (hp2 : p ≤ n - 3) (g : ℝ → ℝ) :
    ∑ i : Fin n, g (bSeq n p i) =
      g ((p : ℝ) + 2) + ((n : ℝ) - (p : ℝ) - 1) * g 2 + (p : ℝ) * g 1 := by
  simp_rw [comp_bSeq_eq_ite g]
  rw [sum_piecewise_three (by omega : 1 ≤ n - p) (by omega : n - p ≤ n),
    one_nsmul, nsmul_eq_mul, nsmul_eq_mul, Nat.sub_sub_self (by omega : p ≤ n),
    Nat.cast_sub (by omega : 1 ≤ n - p), Nat.cast_sub (by omega : p ≤ n), Nat.cast_one]

/-- Closed-form product evaluation of `g ∘ bSeq n p` on `Fin n`. -/
theorem prod_comp_bSeq {n p : ℕ} (hn : 4 ≤ n) (hp2 : p ≤ n - 3) (g : ℝ → ℝ) :
    ∏ i : Fin n, g (bSeq n p i) =
      g ((p : ℝ) + 2) * g 2 ^ (n - p - 1) * g 1 ^ p := by
  simp_rw [comp_bSeq_eq_ite g]
  rw [prod_piecewise_three (by omega : 1 ≤ n - p) (by omega : n - p ≤ n),
    pow_one, Nat.sub_sub_self (by omega : p ≤ n)]

end ExtremalSequences

/-! ### 3. Extremal Unicyclic Graph Realizations -/

section ExtremalGraphRealizations

private lemma cycleGraph_degree_of_three_le {k : ℕ} (hk : 3 ≤ k) (v : Fin k) :
    (SimpleGraph.cycleGraph k).degree v = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  exact SimpleGraph.cycleGraph_degree_three_le

private lemma card_attachPendants_fin {k p : ℕ} (count : Fin k → ℕ)
    (hsum : ∑ w : Fin k, count w = p) :
    Fintype.card (Fin k ⊕ Σ w : Fin k, Fin (count w)) = k + p := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  simp only [Fintype.card_fin, hsum]

private lemma pendantCount_attachPendants_of_two_le {W : Type*} [Fintype W] [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (hB : ∀ w : W, 2 ≤ B.degree w)
    (count : W → ℕ) :
    pendantCount (B.attachPendants count) = ∑ w : W, count w := by
  rw [pendantCount_def]
  have hbij :
      (Finset.univ.filter fun x ↦ (B.attachPendants count).IsPendant x).card =
        (Finset.univ : Finset (Σ w : W, Fin (count w))).card := by
    refine (Finset.card_bij (fun q _ ↦ Sum.inr q)
      (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      (fun _ _ _ _ h ↦ Sum.inr.inj h) ?_).symm
    · rw [SimpleGraph.isPendant_iff]
      exact SimpleGraph.degree_attachPendants_inr B count q
    · intro x hx
      rcases x with w | q
      · have hdeg := SimpleGraph.isPendant_iff.mp (Finset.mem_filter.mp hx).2
        rw [SimpleGraph.degree_attachPendants_inl] at hdeg
        have := hB w; omega
      · exact ⟨q, Finset.mem_univ q, rfl⟩
  rw [hbij, Finset.card_univ, Fintype.card_sigma]; simp

private lemma sortedDegSeqNat_attachPendants_fin {k p n : ℕ} (hk : k + p = n)
    (B : SimpleGraph (Fin k)) [DecidableRel B.Adj]
    (count : Fin k → ℕ) (hsum : ∑ w : Fin k, count w = p)
    (y : Fin n → ℕ) (hy_anti : Antitone y)
    (hy_head : ∀ w : Fin k, B.degree w + count w = y ⟨w.val, by omega⟩)
    (hy_tail : ∀ i : Fin n, k ≤ i.val → y i = 1) :
    sortedDegSeqNat (B.attachPendants count) =
      y ∘ Fin.cast ((card_attachPendants_fin count hsum).trans hk) := by
  let V := Fin k ⊕ Σ w : Fin k, Fin (count w)
  have hcard : Fintype.card V = n := (card_attachPendants_fin count hsum).trans hk
  let e : V ≃ Fin n :=
    ((Equiv.refl (Fin k)).sumCongr (finSigmaFinEquiv.trans (finCongr hsum))).trans
      (finSumFinEquiv.trans (finCongr hk))
  have he_inl : ∀ w : Fin k, e (Sum.inl w) = ⟨w.val, by omega⟩ := fun w ↦ by
    ext; change (finCongr hk (finSumFinEquiv (Sum.inl w))).val = w.val
    rw [finSumFinEquiv_apply_left]; rfl
  have he_inr : ∀ q : Σ w : Fin k, Fin (count w), k ≤ (e (Sum.inr q)).val := fun q ↦ by
    change k ≤ (finCongr hk (finSumFinEquiv (Sum.inr (finCongr hsum (finSigmaFinEquiv q))))).val
    rw [finSumFinEquiv_apply_right]; exact Nat.le_add_right k _
  let eV : V ≃ Fin (Fintype.card V) := e.trans (finCongr hcard).symm
  rw [← sortedDegSeqNat_eq_decSort_of_equiv (B.attachPendants count) eV]
  have hfun : (fun j : Fin (Fintype.card V) ↦ (B.attachPendants count).degree (eV.symm j)) =
      y ∘ Fin.cast hcard := by
    ext j
    have hev : eV.symm j = e.symm (Fin.cast hcard j) := rfl
    rw [hev, Function.comp_apply]
    rcases hx : e.symm (Fin.cast hcard j) with w | q
    · have hj : Fin.cast hcard j = e (Sum.inl w) := e.symm_apply_eq.mp hx
      rw [hj, he_inl, SimpleGraph.degree_attachPendants_inl, hy_head w]
    · have hj : Fin.cast hcard j = e (Sum.inr q) := e.symm_apply_eq.mp hx
      rw [hj, SimpleGraph.degree_attachPendants_inr, hy_tail _ (he_inr q)]
  rw [hfun]; exact TauCeti.decSort_eq_self_of_antitone (fun _ _ hij ↦ hy_anti hij)

/-- The upper-extremal unicyclic graph on `n` vertices with `p` pendants, obtained from
`SimpleGraph.cycleGraph (n - p)` by attaching `p` pendant vertices to vertex `0`. -/
def pendantMaxGraph (n p : ℕ) :
    SimpleGraph (Fin (n - p) ⊕ Σ w : Fin (n - p), Fin (if w.val = 0 then p else 0)) :=
  (SimpleGraph.cycleGraph (n - p)).attachPendants (fun w ↦ if w.val = 0 then p else 0)

/-- Definitional unfolding of `pendantMaxGraph`. -/
theorem pendantMaxGraph_def (n p : ℕ) :
    pendantMaxGraph n p =
      (SimpleGraph.cycleGraph (n - p)).attachPendants (fun w ↦ if w.val = 0 then p else 0) :=
  rfl

/-- Decidable adjacency on `pendantMaxGraph n p`. -/
instance instDecidableRelPendantMaxGraph (n p : ℕ) : DecidableRel (pendantMaxGraph n p).Adj :=
  inferInstanceAs
    (DecidableRel ((SimpleGraph.cycleGraph (n - p)).attachPendants
      (fun w ↦ if w.val = 0 then p else 0)).Adj)

private lemma sum_pendantMaxCount {n p : ℕ} (hn : 4 ≤ n) (hp2 : p ≤ n - 3) :
    (∑ w : Fin (n - p), if w.val = 0 then p else 0) = p := by
  have heq : (fun w : Fin (n - p) ↦ if w.val = 0 then p else 0) =
      fun w : Fin (n - p) ↦ if w = ⟨0, by omega⟩ then p else 0 := by
    ext w; simp [Fin.ext_iff]
  rw [heq, Finset.sum_ite_eq' Finset.univ (⟨0, by omega⟩ : Fin (n - p))]; simp

/-- `pendantMaxGraph n p` has `n` vertices when `n ≥ 4` and `p ≤ n - 3`. -/
theorem card_pendantMaxGraph {n p : ℕ} (hn : 4 ≤ n) (hp2 : p ≤ n - 3) :
    Fintype.card (Fin (n - p) ⊕ Σ w : Fin (n - p), Fin (if w.val = 0 then p else 0)) = n := by
  rw [card_attachPendants_fin _ (sum_pendantMaxCount hn hp2)]; omega

/-- `pendantMaxGraph n p` is unicyclic when `n ≥ 4` and `p ≤ n - 3`. -/
theorem pendantMaxGraph_isUnicyclic {n p : ℕ} (hn : 4 ≤ n) (hp2 : p ≤ n - 3) :
    (pendantMaxGraph n p).IsUnicyclic := by
  change
    ((SimpleGraph.cycleGraph (n - p)).attachPendants
      (fun w ↦ if w.val = 0 then p else 0)).IsUnicyclic
  rw [SimpleGraph.isUnicyclic_attachPendants_iff]
  exact cycleGraph_isUnicyclic (by omega)

/-- `pendantMaxGraph n p` has `p` pendant vertices when `n ≥ 4` and `p ≤ n - 3`. -/
theorem pendantCount_pendantMaxGraph {n p : ℕ} (hn : 4 ≤ n) (hp2 : p ≤ n - 3) :
    pendantCount (pendantMaxGraph n p) = p := by
  change
    pendantCount ((SimpleGraph.cycleGraph (n - p)).attachPendants
      (fun w ↦ if w.val = 0 then p else 0)) = p
  rw [pendantCount_attachPendants_of_two_le _
    (fun w ↦ by rw [cycleGraph_degree_of_three_le (by omega)]), sum_pendantMaxCount hn hp2]

/-- The `ℕ`-valued sorted degree sequence of `pendantMaxGraph n p` equals `bSeqNat n p`. -/
theorem sortedDegSeqNat_pendantMaxGraph {n p : ℕ} (hn : 4 ≤ n) (hp2 : p ≤ n - 3) :
    sortedDegSeqNat (pendantMaxGraph n p) =
      bSeqNat n p ∘ Fin.cast (card_pendantMaxGraph hn hp2) := by
  change
    sortedDegSeqNat ((SimpleGraph.cycleGraph (n - p)).attachPendants
      (fun w ↦ if w.val = 0 then p else 0)) = _
  refine sortedDegSeqNat_attachPendants_fin (by omega) (SimpleGraph.cycleGraph (n - p))
    (fun w ↦ if w.val = 0 then p else 0) (sum_pendantMaxCount hn hp2)
    (bSeqNat n p) (bSeqNat_antitone n p) (fun w ↦ ?_) (fun i hi ↦ ?_)
  · rw [cycleGraph_degree_of_three_le (by omega), bSeqNat_def]
    dsimp only; split_ifs with h0 hlt
    · omega
    · rfl
    · exact absurd w.isLt hlt
  · rw [bSeqNat_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The sorted degree sequence of `pendantMaxGraph n p` equals `bSeq n p`. -/
theorem sortedDegSeq_pendantMaxGraph {n p : ℕ} (hn : 4 ≤ n) (hp2 : p ≤ n - 3) :
    sortedDegSeq (pendantMaxGraph n p) =
      bSeq n p ∘ Fin.cast (card_pendantMaxGraph hn hp2) := by
  rw [sortedDegSeq_eq_natCast, sortedDegSeqNat_pendantMaxGraph hn hp2]; rfl

/-- Evaluation of `addVertexIndex` on `pendantMaxGraph n p`. -/
theorem addVertexIndex_pendantMaxGraph {n p : ℕ} (hn : 4 ≤ n) (hp2 : p ≤ n - 3) (f : ℝ → ℝ) :
    addVertexIndex (pendantMaxGraph n p) f =
      f ((p : ℝ) + 2) + ((n : ℝ) - (p : ℝ) - 1) * f 2 + (p : ℝ) * f 1 := by
  rw [addVertexIndex_eq_sum_sortedDegSeq, sortedDegSeq_pendantMaxGraph hn hp2]
  change ∑ i, f (bSeq n p (finCongr (card_pendantMaxGraph hn hp2) i)) = _
  rw [Equiv.sum_comp (finCongr (card_pendantMaxGraph hn hp2)) (fun i ↦ f (bSeq n p i)),
    sum_comp_bSeq hn hp2 f]

/-- Evaluation of `mulVertexIndex` on `pendantMaxGraph n p`. -/
theorem mulVertexIndex_pendantMaxGraph {n p : ℕ} (hn : 4 ≤ n) (hp2 : p ≤ n - 3) (f : ℝ → ℝ) :
    mulVertexIndex (pendantMaxGraph n p) f =
      f ((p : ℝ) + 2) * f 2 ^ (n - p - 1) * f 1 ^ p := by
  rw [mulVertexIndex_eq_prod_sortedDegSeq, sortedDegSeq_pendantMaxGraph hn hp2]
  change ∏ i, f (bSeq n p (finCongr (card_pendantMaxGraph hn hp2) i)) = _
  rw [Equiv.prod_comp (finCongr (card_pendantMaxGraph hn hp2)) (fun i ↦ f (bSeq n p i)),
    prod_comp_bSeq hn hp2 f]

/-- Evaluation of `SimpleGraph.variableSumExdegIndex` on `pendantMaxGraph n p`. -/
theorem variableSumExdegIndex_pendantMaxGraph {n p : ℕ} (hn : 4 ≤ n) (hp2 : p ≤ n - 3) (a : ℝ) :
    (pendantMaxGraph n p).variableSumExdegIndex a =
      ((p : ℝ) + 2) * a ^ (p + 2) + ((n : ℝ) - (p : ℝ) - 1) * (2 * a ^ 2) + (p : ℝ) * a := by
  rw [variableSumExdegIndex_eq_addVertexIndex, addVertexIndex_pendantMaxGraph hn hp2]
  have hp_pow : a ^ ((p : ℝ) + 2) = a ^ (p + 2) := by
    rw [show (p : ℝ) + 2 = ((p + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hp_pow, Real.rpow_two, Real.rpow_one]; ring

/-- The lower-extremal unicyclic graph on `n` vertices with `p` pendants, obtained from
`SimpleGraph.cycleGraph (n - p)` by attaching `m - 1` pendants to `t` vertices and `m - 2`
pendants to the remaining `n - p - t` vertices. -/
def pendantMinGraph (n p : ℕ) :
    SimpleGraph (Fin (n - p) ⊕ Σ w : Fin (n - p),
      Fin (if w.val < pendantRem n p then pendantQuot n p - 1 else pendantQuot n p - 2)) :=
  (SimpleGraph.cycleGraph (n - p)).attachPendants
    (fun w ↦ if w.val < pendantRem n p then pendantQuot n p - 1 else pendantQuot n p - 2)

/-- Definitional unfolding of `pendantMinGraph`. -/
theorem pendantMinGraph_def (n p : ℕ) :
    pendantMinGraph n p =
      (SimpleGraph.cycleGraph (n - p)).attachPendants
        (fun w ↦ if w.val < pendantRem n p then pendantQuot n p - 1 else pendantQuot n p - 2) :=
  rfl

/-- Decidable adjacency on `pendantMinGraph n p`. -/
instance instDecidableRelPendantMinGraph (n p : ℕ) : DecidableRel (pendantMinGraph n p).Adj :=
  inferInstanceAs
    (DecidableRel ((SimpleGraph.cycleGraph (n - p)).attachPendants
      (fun w ↦ if w.val < pendantRem n p then pendantQuot n p - 1 else pendantQuot n p - 2)).Adj)

private lemma sum_pendantMinCount {n p : ℕ} (hn : 4 ≤ n) (hp1 : 1 ≤ p) (hp2 : p ≤ n - 3) :
    (∑ w : Fin (n - p),
      if w.val < pendantRem n p then pendantQuot n p - 1 else pendantQuot n p - 2) = p := by
  have hm := two_le_pendantQuot hn hp1 hp2
  have ht := pendantRem_lt hn hp2
  have hdiv := pendantQuot_mul_add_pendantRem n p
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun w : Fin (n - p) ↦ w.val < pendantRem n p), filter_not_lt]
  have h1 :
      ∑ w ∈ Finset.univ.filter (fun w : Fin (n - p) ↦ w.val < pendantRem n p),
        (if w.val < pendantRem n p then pendantQuot n p - 1 else pendantQuot n p - 2) =
      pendantRem n p * (pendantQuot n p - 1) := by
    rw [Finset.sum_congr rfl fun w hw ↦ ite_eq_left (Finset.mem_filter.mp hw).2,
      Finset.sum_const, card_filter_lt ht.le, smul_eq_mul]
  have h2 :
      ∑ w ∈ Finset.univ.filter (fun w : Fin (n - p) ↦ pendantRem n p ≤ w.val),
        (if w.val < pendantRem n p then pendantQuot n p - 1 else pendantQuot n p - 2) =
      (n - p - pendantRem n p) * (pendantQuot n p - 2) := by
    rw [Finset.sum_congr rfl fun w hw ↦
        ite_eq_right (not_lt.mpr (Finset.mem_filter.mp hw).2),
      Finset.sum_const, card_filter_ge ht.le, smul_eq_mul]
  rw [h1, h2]
  zify [show 1 ≤ pendantQuot n p by omega, hm, show pendantRem n p ≤ n - p by omega,
    show p ≤ n by omega, show p ≤ 2 * n by omega] at hdiv ⊢
  linarith

/-- `pendantMinGraph n p` has `n` vertices when `n ≥ 4` and `1 ≤ p ≤ n - 3`. -/
theorem card_pendantMinGraph {n p : ℕ} (hn : 4 ≤ n) (hp1 : 1 ≤ p) (hp2 : p ≤ n - 3) :
    Fintype.card (Fin (n - p) ⊕ Σ w : Fin (n - p),
      Fin (if w.val < pendantRem n p then pendantQuot n p - 1 else pendantQuot n p - 2)) = n := by
  rw [card_attachPendants_fin _ (sum_pendantMinCount hn hp1 hp2)]; omega

/-- `pendantMinGraph n p` is unicyclic when `n ≥ 4` and `p ≤ n - 3`. -/
theorem pendantMinGraph_isUnicyclic {n p : ℕ} (hn : 4 ≤ n) (hp2 : p ≤ n - 3) :
    (pendantMinGraph n p).IsUnicyclic := by
  change
    ((SimpleGraph.cycleGraph (n - p)).attachPendants
      (fun w ↦
        if w.val < pendantRem n p then pendantQuot n p - 1 else pendantQuot n p - 2)).IsUnicyclic
  rw [SimpleGraph.isUnicyclic_attachPendants_iff]
  exact cycleGraph_isUnicyclic (by omega)

/-- `pendantMinGraph n p` has `p` pendant vertices when `n ≥ 4` and `1 ≤ p ≤ n - 3`. -/
theorem pendantCount_pendantMinGraph {n p : ℕ} (hn : 4 ≤ n) (hp1 : 1 ≤ p) (hp2 : p ≤ n - 3) :
    pendantCount (pendantMinGraph n p) = p := by
  change
    pendantCount ((SimpleGraph.cycleGraph (n - p)).attachPendants
      (fun w ↦
        if w.val < pendantRem n p then pendantQuot n p - 1 else pendantQuot n p - 2)) = p
  rw [pendantCount_attachPendants_of_two_le _
    (fun w ↦ by rw [cycleGraph_degree_of_three_le (by omega)]), sum_pendantMinCount hn hp1 hp2]

/-- The `ℕ`-valued sorted degree sequence of `pendantMinGraph n p` equals `aSeqNat n p`. -/
theorem sortedDegSeqNat_pendantMinGraph {n p : ℕ} (hn : 4 ≤ n) (hp1 : 1 ≤ p) (hp2 : p ≤ n - 3) :
    sortedDegSeqNat (pendantMinGraph n p) =
      aSeqNat n p ∘ Fin.cast (card_pendantMinGraph hn hp1 hp2) := by
  have hm := two_le_pendantQuot hn hp1 hp2
  change
    sortedDegSeqNat ((SimpleGraph.cycleGraph (n - p)).attachPendants
      (fun w ↦
        if w.val < pendantRem n p then pendantQuot n p - 1 else pendantQuot n p - 2)) = _
  refine sortedDegSeqNat_attachPendants_fin (by omega) (SimpleGraph.cycleGraph (n - p))
    (fun w ↦ if w.val < pendantRem n p then pendantQuot n p - 1 else pendantQuot n p - 2)
    (sum_pendantMinCount hn hp1 hp2) (aSeqNat n p) (aSeqNat_antitone hn hp1 hp2)
    (fun w ↦ ?_) (fun i hi ↦ ?_)
  · rw [cycleGraph_degree_of_three_le (by omega), aSeqNat_def]
    dsimp only; split_ifs with ht hlt
    · omega
    · omega
    · exact absurd w.isLt hlt
  · have ht := pendantRem_lt hn hp2
    rw [aSeqNat_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The sorted degree sequence of `pendantMinGraph n p` equals `aSeq n p`. -/
theorem sortedDegSeq_pendantMinGraph {n p : ℕ} (hn : 4 ≤ n) (hp1 : 1 ≤ p) (hp2 : p ≤ n - 3) :
    sortedDegSeq (pendantMinGraph n p) =
      aSeq n p ∘ Fin.cast (card_pendantMinGraph hn hp1 hp2) := by
  rw [sortedDegSeq_eq_natCast, sortedDegSeqNat_pendantMinGraph hn hp1 hp2]; rfl

/-- Evaluation of `addVertexIndex` on `pendantMinGraph n p`. -/
theorem addVertexIndex_pendantMinGraph {n p : ℕ} (hn : 4 ≤ n) (hp1 : 1 ≤ p) (hp2 : p ≤ n - 3)
    (f : ℝ → ℝ) :
    addVertexIndex (pendantMinGraph n p) f =
      (pendantRem n p : ℝ) * f ((pendantQuot n p : ℝ) + 1) +
        ((n : ℝ) - (p : ℝ) - (pendantRem n p : ℝ)) * f (pendantQuot n p : ℝ) +
        (p : ℝ) * f 1 := by
  rw [addVertexIndex_eq_sum_sortedDegSeq, sortedDegSeq_pendantMinGraph hn hp1 hp2]
  change ∑ i, f (aSeq n p (finCongr (card_pendantMinGraph hn hp1 hp2) i)) = _
  rw [Equiv.sum_comp (finCongr (card_pendantMinGraph hn hp1 hp2)) (fun i ↦ f (aSeq n p i)),
    sum_comp_aSeq hn hp2 f]

/-- Evaluation of `mulVertexIndex` on `pendantMinGraph n p`. -/
theorem mulVertexIndex_pendantMinGraph {n p : ℕ} (hn : 4 ≤ n) (hp1 : 1 ≤ p) (hp2 : p ≤ n - 3)
    (f : ℝ → ℝ) :
    mulVertexIndex (pendantMinGraph n p) f =
      f ((pendantQuot n p : ℝ) + 1) ^ pendantRem n p *
        f (pendantQuot n p : ℝ) ^ (n - p - pendantRem n p) *
        f 1 ^ p := by
  rw [mulVertexIndex_eq_prod_sortedDegSeq, sortedDegSeq_pendantMinGraph hn hp1 hp2]
  change ∏ i, f (aSeq n p (finCongr (card_pendantMinGraph hn hp1 hp2) i)) = _
  rw [Equiv.prod_comp (finCongr (card_pendantMinGraph hn hp1 hp2)) (fun i ↦ f (aSeq n p i)),
    prod_comp_aSeq hn hp2 f]

/-- Evaluation of `SimpleGraph.variableSumExdegIndex` on `pendantMinGraph n p`. -/
theorem variableSumExdegIndex_pendantMinGraph {n p : ℕ} (hn : 4 ≤ n) (hp1 : 1 ≤ p)
    (hp2 : p ≤ n - 3) (a : ℝ) :
    (pendantMinGraph n p).variableSumExdegIndex a =
      (pendantRem n p : ℝ) * ((pendantQuot n p : ℝ) + 1) * a ^ (pendantQuot n p + 1) +
        ((n : ℝ) - (p : ℝ) - (pendantRem n p : ℝ)) * (pendantQuot n p : ℝ) * a ^ pendantQuot n p +
        (p : ℝ) * a := by
  rw [variableSumExdegIndex_eq_addVertexIndex, addVertexIndex_pendantMinGraph hn hp1 hp2]
  have hm1 : a ^ ((pendantQuot n p : ℝ) + 1) = a ^ (pendantQuot n p + 1) := by
    rw [← Nat.cast_add_one, Real.rpow_natCast]
  rw [hm1, Real.rpow_natCast, Real.rpow_one]; ring

end ExtremalGraphRealizations

/-! ### 4. Majorization and Sharp Topological-Index Bounds for Fixed Pendant Count -/

section MajorizationAndBounds

private lemma majorizedBy_of_antitone_nat {n : ℕ} {x y : Fin n → ℕ}
    (hx : Antitone x) (hy : Antitone y) (hsum : ∑ i, x i = ∑ i, y i)
    (hpref : ∀ k : ℕ, TauCeti.prefixSum k x ≤ TauCeti.prefixSum k y) :
    TauCeti.MajorizedBy (fun i ↦ (x i : ℝ)) (fun i ↦ (y i : ℝ)) := by
  have hxR : Antitone (fun i ↦ (x i : ℝ)) := fun _ _ hij ↦ Nat.cast_le.mpr (hx hij)
  have hyR : Antitone (fun i ↦ (y i : ℝ)) := fun _ _ hij ↦ Nat.cast_le.mpr (hy hij)
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]
  refine ⟨fun k ↦ ?_, by exact_mod_cast hsum⟩
  rw [TauCeti.decSort_eq_self_of_antitone hxR, TauCeti.decSort_eq_self_of_antitone hyR,
    TauCeti.prefixSum_def, TauCeti.prefixSum_def]
  have hk := hpref k
  rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def] at hk
  exact_mod_cast hk

/-- For any tuple `x ∈ S_{2n, p}` with `n ≥ 4` and `1 ≤ p ≤ n - 3`, `a ≺ x ≺ b`. -/
theorem aSeq_majorizedBy_and_majorizedBy_bSeq_of_mem_S2np {n p : ℕ} (hn : 4 ≤ n)
    (hp1 : 1 ≤ p) (hp2 : p ≤ n - 3) {x : Fin n → ℕ} (hx : IsInS2np p x) :
    TauCeti.MajorizedBy (aSeq n p) (fun i ↦ (x i : ℝ)) ∧
      TauCeti.MajorizedBy (fun i ↦ (x i : ℝ)) (bSeq n p) := by
  have ha_mem := aSeqNat_mem_S2np hn hp1 hp2
  have hb_mem := bSeqNat_mem_S2np hn hp1 hp2
  have hm := two_le_pendantQuot hn hp1 hp2
  have ht := pendantRem_lt hn hp2
  refine ⟨?_, ?_⟩
  · have hsum_ax : ∑ i, aSeqNat n p i = ∑ i, x i := ha_mem.1.2.2.2.trans hx.1.2.2.2.symm
    refine majorizedBy_of_antitone_nat ha_mem.1.2.1 hx.1.2.1 hsum_ax fun k ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · rcases le_or_gt k (n - p) with hknp | hknp
      · by_contra hlt; push Not at hlt
        let k₀ : Fin n := ⟨k - 1, by omega⟩
        have hxk₀ : x k₀ ≤ pendantQuot n p := by
          by_contra hgt
          have hge : pendantQuot n p + 1 ≤ x k₀ := by omega
          have hle_sum : TauCeti.prefixSum k (aSeqNat n p) ≤ TauCeti.prefixSum k x := by
            rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hik : i ≤ k₀ :=
              Fin.le_def.mpr (by have := (Finset.mem_filter.mp hi).2; dsimp [k₀]; omega)
            have hai : aSeqNat n p i ≤ pendantQuot n p + 1 := by
              rw [aSeqNat_def]; split_ifs <;> omega
            exact hai.trans (hge.trans (hx.1.2.1 hik))
          omega
        have htail :
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i.val < k), x i ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬i.val < k), aSeqNat n p i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hik : k ≤ i.val := not_lt.mp (Finset.mem_filter.mp hi).2
          by_cases hinp : i.val < n - p
          · have hk₀i : k₀ ≤ i := Fin.le_def.mpr (by dsimp [k₀]; omega)
            have hai : pendantQuot n p ≤ aSeqNat n p i := by
              rw [aSeqNat_def]; split_ifs <;> omega
            exact ((hx.1.2.1 hk₀i).trans hxk₀).trans hai
          · rw [(hx.2 i).mpr (not_lt.mp hinp), (ha_mem.2 i).mpr (not_lt.mp hinp)]
        have hsum_x := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin n ↦ i.val < k) x
        have hsum_a := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin n ↦ i.val < k) (aSeqNat n p)
        rw [← TauCeti.prefixSum_def] at hsum_x hsum_a
        omega
      · refine TauCeti.prefixSum_le_of_sum_le hsum_ax.le fun i hi ↦ ?_
        have hinp : n - p ≤ i.val := by omega
        rw [(hx.2 i).mpr hinp, (ha_mem.2 i).mpr hinp]
  · have hsum_xb : ∑ i, x i = ∑ i, bSeqNat n p i := hx.1.2.2.2.trans hb_mem.1.2.2.2.symm
    refine majorizedBy_of_antitone_nat hx.1.2.1 hb_mem.1.2.1 hsum_xb fun k ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · refine TauCeti.prefixSum_le_of_sum_le hsum_xb.le fun i hi ↦ ?_
      have hi0 : i.val ≠ 0 := by omega
      have hxi_pos := hx.1.2.2.1 i
      by_cases hinp : i.val < n - p
      · have hbi : bSeqNat n p i = 2 := by
          rw [bSeqNat_def, ite_eq_right hi0, ite_eq_left hinp]
        have hxi_ne1 : x i ≠ 1 := fun h1 ↦ by have := (hx.2 i).mp h1; omega
        omega
      · have hbi : bSeqNat n p i = 1 := (hb_mem.2 i).mpr (not_lt.mp hinp)
        omega

/-- **Extremal majorization for unicyclic graphs with `p` pendants:** if `G` is a unicyclic
graph with `n ≥ 4` vertices and `1 ≤ p ≤ n - 3` pendants, then `a ≺ x_G ≺ b`. -/
theorem majorizedBy_sortedDegSeq_of_pendantCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ Fintype.card V - 3)
    (hp : pendantCount G = p) :
    TauCeti.MajorizedBy (aSeq (Fintype.card V) p) (sortedDegSeq G) ∧
      TauCeti.MajorizedBy (sortedDegSeq G) (bSeq (Fintype.card V) p) := by
  have hx : IsInS2np p (sortedDegSeqNat G) := hp ▸ IsUnicyclic.sortedDegSeqNat_mem_S2np hG
  simpa only [← sortedDegSeq_eq_natCast G] using
    aSeq_majorizedBy_and_majorizedBy_bSeq_of_mem_S2np hn hp1 hp2 hx

/-- Cardinality-parameterized form of `majorizedBy_sortedDegSeq_of_pendantCount`. -/
theorem majorizedBy_sortedDegSeq_of_card_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {n p : ℕ} (hV : Fintype.card V = n) (hn : 4 ≤ n) (hp1 : 1 ≤ p) (hp2 : p ≤ n - 3)
    (hp : pendantCount G = p) :
    TauCeti.MajorizedBy (aSeq n p) (sortedDegSeq G ∘ Fin.cast hV.symm) ∧
      TauCeti.MajorizedBy (sortedDegSeq G ∘ Fin.cast hV.symm) (bSeq n p) := by
  subst hV
  exact majorizedBy_sortedDegSeq_of_pendantCount hG hn hp1 hp2 hp

private lemma exists_iso_fin_of_card_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    {n : ℕ} (hV : Fintype.card V = n) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj), Nonempty (G ≃g H) := by
  classical
  let e : V ≃ Fin n := (Fintype.equivFin V).trans (finCongr hV)
  let H : SimpleGraph (Fin n) := G.comap e.symm
  refine ⟨H, Classical.decRel H.Adj, ⟨{ toEquiv := e, map_rel_iff' := ?_ }⟩⟩
  intro u v; change G.Adj (e.symm (e u)) (e.symm (e v)) ↔ G.Adj u v; simp

private lemma exists_fin_pendantMin_addVertexIndex {n p : ℕ} (hn : 4 ≤ n) (hp1 : 1 ≤ p)
    (hp2 : p ≤ n - 3) (f : ℝ → ℝ) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      H.IsUnicyclic ∧ pendantCount H = p ∧
        addVertexIndex H f = addVertexIndex (pendantMinGraph n p) f := by
  obtain ⟨H, instH, ⟨iso⟩⟩ :=
    exists_iso_fin_of_card_eq (pendantMinGraph n p) (card_pendantMinGraph hn hp1 hp2)
  exact ⟨H, instH, (iso.isUnicyclic_iff).mp (pendantMinGraph_isUnicyclic hn hp2),
    (Iso.pendantCount_eq iso).symm.trans (pendantCount_pendantMinGraph hn hp1 hp2),
    (Iso.addVertexIndex_eq iso f).symm⟩

private lemma exists_fin_pendantMax_addVertexIndex {n p : ℕ} (hn : 4 ≤ n) (hp2 : p ≤ n - 3)
    (f : ℝ → ℝ) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      H.IsUnicyclic ∧ pendantCount H = p ∧
        addVertexIndex H f = addVertexIndex (pendantMaxGraph n p) f := by
  obtain ⟨H, instH, ⟨iso⟩⟩ :=
    exists_iso_fin_of_card_eq (pendantMaxGraph n p) (card_pendantMaxGraph hn hp2)
  exact ⟨H, instH, (iso.isUnicyclic_iff).mp (pendantMaxGraph_isUnicyclic hn hp2),
    (Iso.pendantCount_eq iso).symm.trans (pendantCount_pendantMaxGraph hn hp2),
    (Iso.addVertexIndex_eq iso f).symm⟩

private lemma exists_fin_pendantMin_mulVertexIndex {n p : ℕ} (hn : 4 ≤ n) (hp1 : 1 ≤ p)
    (hp2 : p ≤ n - 3) (f : ℝ → ℝ) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      H.IsUnicyclic ∧ pendantCount H = p ∧
        mulVertexIndex H f = mulVertexIndex (pendantMinGraph n p) f := by
  obtain ⟨H, instH, ⟨iso⟩⟩ :=
    exists_iso_fin_of_card_eq (pendantMinGraph n p) (card_pendantMinGraph hn hp1 hp2)
  exact ⟨H, instH, (iso.isUnicyclic_iff).mp (pendantMinGraph_isUnicyclic hn hp2),
    (Iso.pendantCount_eq iso).symm.trans (pendantCount_pendantMinGraph hn hp1 hp2),
    (Iso.mulVertexIndex_eq iso f).symm⟩

private lemma exists_fin_pendantMax_mulVertexIndex {n p : ℕ} (hn : 4 ≤ n) (hp2 : p ≤ n - 3)
    (f : ℝ → ℝ) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
      H.IsUnicyclic ∧ pendantCount H = p ∧
        mulVertexIndex H f = mulVertexIndex (pendantMaxGraph n p) f := by
  obtain ⟨H, instH, ⟨iso⟩⟩ :=
    exists_iso_fin_of_card_eq (pendantMaxGraph n p) (card_pendantMaxGraph hn hp2)
  exact ⟨H, instH, (iso.isUnicyclic_iff).mp (pendantMaxGraph_isUnicyclic hn hp2),
    (Iso.pendantCount_eq iso).symm.trans (pendantCount_pendantMaxGraph hn hp2),
    (Iso.mulVertexIndex_eq iso f).symm⟩

private lemma head_mem_Ici_two_of_S2np {n p : ℕ} {x : Fin n → ℕ} (hx : IsInS2np p x)
    (hm : n - p ≤ n) (i : Fin (n - p)) :
    ((x (Fin.castLE hm i) : ℕ) : ℝ) ∈ Set.Ici (2 : ℝ) := by
  rw [Set.mem_Ici]
  have hne1 : x (Fin.castLE hm i) ≠ 1 := fun h1 ↦ by
    have := (hx.2 (Fin.castLE hm i)).mp h1; dsimp only [Fin.castLE] at this; omega
  have hpos := hx.1.2.2.1 (Fin.castLE hm i)
  exact_mod_cast (show 2 ≤ x (Fin.castLE hm i) by omega)

private lemma pendant_tail_and_head_props {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (hn : 4 ≤ Fintype.card V) {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ Fintype.card V - 3)
    (hp : pendantCount G = p) :
    let n := Fintype.card V
    let hm : n - p ≤ n := Nat.sub_le n p
    (∀ i : Fin n, n - p ≤ i.val → aSeq n p i = sortedDegSeq G i) ∧
    (∀ i : Fin n, n - p ≤ i.val → sortedDegSeq G i = bSeq n p i) ∧
    (∀ i : Fin (n - p), sortedDegSeq G (Fin.castLE hm i) ∈ Set.Ici (2 : ℝ)) ∧
    (∀ i : Fin (n - p), bSeq n p (Fin.castLE hm i) ∈ Set.Ici (2 : ℝ)) ∧
    (∀ i : Fin n, n - p ≤ i.val → sortedDegSeq G i = 1) ∧
    (∀ i : Fin n, n - p ≤ i.val → bSeq n p i = 1) := by
  let n := Fintype.card V
  let hm : n - p ≤ n := Nat.sub_le n p
  have hx : IsInS2np p (sortedDegSeqNat G) := hp ▸ IsUnicyclic.sortedDegSeqNat_mem_S2np hG
  have ha := aSeqNat_mem_S2np hn hp1 hp2
  have hb := bSeqNat_mem_S2np hn hp1 hp2
  have hG1 : ∀ i : Fin n, n - p ≤ i.val → sortedDegSeq G i = 1 := fun i hi ↦
    (sortedDegSeq_eq_one_iff_gt_sub_pendantCount hG i).mpr (hp ▸ hi)
  have hb1 : ∀ i : Fin n, n - p ≤ i.val → bSeq n p i = 1 := fun i hi ↦ by
    rw [bSeq_def, (hb.2 i).mpr hi, Nat.cast_one]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i ↦ ?_,
    fun i ↦ head_mem_Ici_two_of_S2np hb hm i, hG1, hb1⟩
  · rw [aSeq_def, (ha.2 i).mpr hi, Nat.cast_one, hG1 i hi]
  · rw [hG1 i hi, hb1 i hi]
  · simpa only [sortedDegSeq_eq_natCast] using head_mem_Ici_two_of_S2np hx hm i

/-- **Sharp additive bounds for convex functions on `[2, ∞)`:** for a unicyclic graph `G` with
`n ≥ 4` vertices and `1 ≤ p ≤ n - 3` pendants, and `f` convex on `[2, ∞)`,
`t f(m+1) + (n - p - t) f(m) + p f(1) ≤ I_f(G) ≤ f(p+2) + (n - p - 1) f(2) + p f(1)`,
and both bounds are attained. -/
theorem addVertexIndex_bounds_of_convexOn_of_pendantCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {n p : ℕ} (hV : Fintype.card V = n) (hn : 4 ≤ n) (hp1 : 1 ≤ p) (hp2 : p ≤ n - 3)
    (hp : pendantCount G = p) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici (2 : ℝ)) f) :
    let m := (2 * n - p) / (n - p)
    let t := (2 * n - p) - m * (n - p)
    let lower :=
      (t : ℝ) * f ((m : ℝ) + 1) + ((n : ℝ) - (p : ℝ) - (t : ℝ)) * f (m : ℝ) + (p : ℝ) * f 1
    let upper := f ((p : ℝ) + 2) + ((n : ℝ) - (p : ℝ) - 1) * f 2 + (p : ℝ) * f 1
    (lower ≤ addVertexIndex G f ∧ addVertexIndex G f ≤ upper) ∧
      (∃ (H₁ : SimpleGraph (Fin n)) (_ : DecidableRel H₁.Adj),
        H₁.IsUnicyclic ∧ pendantCount H₁ = p ∧ addVertexIndex H₁ f = lower) ∧
      (∃ (H₂ : SimpleGraph (Fin n)) (_ : DecidableRel H₂.Adj),
        H₂.IsUnicyclic ∧ pendantCount H₂ = p ∧ addVertexIndex H₂ f = upper) := by
  subst hV
  let n := Fintype.card V
  have hm : n - p ≤ n := Nat.sub_le n p
  obtain ⟨hmaj_lo, hmaj_hi⟩ := majorizedBy_sortedDegSeq_of_pendantCount hG hn hp1 hp2 hp
  obtain ⟨htail_a, htail_b, hhead_G, hhead_b, _, _⟩ :=
    pendant_tail_and_head_props hG hn hp1 hp2 hp
  have hlo : ∑ i : Fin n, f (aSeq n p i) ≤ addVertexIndex G f := by
    rw [addVertexIndex_eq_sum_sortedDegSeq]
    exact sum_comp_le_of_convexOn_tail_eq hm hmaj_lo htail_a hf hhead_G
  have hhi : addVertexIndex G f ≤ ∑ i : Fin n, f (bSeq n p i) := by
    rw [addVertexIndex_eq_sum_sortedDegSeq]
    exact sum_comp_le_of_convexOn_tail_eq hm hmaj_hi htail_b hf hhead_b
  rw [sum_comp_aSeq hn hp2 f] at hlo
  rw [sum_comp_bSeq hn hp2 f] at hhi
  exact ⟨⟨hlo, hhi⟩,
    addVertexIndex_pendantMinGraph hn hp1 hp2 f ▸
      exists_fin_pendantMin_addVertexIndex hn hp1 hp2 f,
    addVertexIndex_pendantMaxGraph hn hp2 f ▸
      exists_fin_pendantMax_addVertexIndex hn hp2 f⟩

/-- **Sharp additive bounds for concave functions on `[2, ∞)`:** for a unicyclic graph `G` with
`n ≥ 4` vertices and `1 ≤ p ≤ n - 3` pendants, and `f` concave on `[2, ∞)`,
`f(p+2) + (n - p - 1) f(2) + p f(1) ≤ I_f(G) ≤ t f(m+1) + (n - p - t) f(m) + p f(1)`,
and both bounds are attained. -/
theorem addVertexIndex_bounds_of_concaveOn_of_pendantCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {n p : ℕ} (hV : Fintype.card V = n) (hn : 4 ≤ n) (hp1 : 1 ≤ p) (hp2 : p ≤ n - 3)
    (hp : pendantCount G = p) {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Ici (2 : ℝ)) f) :
    let m := (2 * n - p) / (n - p)
    let t := (2 * n - p) - m * (n - p)
    let lower := f ((p : ℝ) + 2) + ((n : ℝ) - (p : ℝ) - 1) * f 2 + (p : ℝ) * f 1
    let upper :=
      (t : ℝ) * f ((m : ℝ) + 1) + ((n : ℝ) - (p : ℝ) - (t : ℝ)) * f (m : ℝ) + (p : ℝ) * f 1
    (lower ≤ addVertexIndex G f ∧ addVertexIndex G f ≤ upper) ∧
      (∃ (H₁ : SimpleGraph (Fin n)) (_ : DecidableRel H₁.Adj),
        H₁.IsUnicyclic ∧ pendantCount H₁ = p ∧ addVertexIndex H₁ f = lower) ∧
      (∃ (H₂ : SimpleGraph (Fin n)) (_ : DecidableRel H₂.Adj),
        H₂.IsUnicyclic ∧ pendantCount H₂ = p ∧ addVertexIndex H₂ f = upper) := by
  subst hV
  let n := Fintype.card V
  have hm : n - p ≤ n := Nat.sub_le n p
  obtain ⟨hmaj_lo, hmaj_hi⟩ := majorizedBy_sortedDegSeq_of_pendantCount hG hn hp1 hp2 hp
  obtain ⟨htail_a, htail_b, hhead_G, hhead_b, _, _⟩ :=
    pendant_tail_and_head_props hG hn hp1 hp2 hp
  have hhi : addVertexIndex G f ≤ ∑ i : Fin n, f (aSeq n p i) := by
    rw [addVertexIndex_eq_sum_sortedDegSeq]
    exact sum_comp_ge_of_concaveOn_tail_eq hm hmaj_lo htail_a hf hhead_G
  have hlo : ∑ i : Fin n, f (bSeq n p i) ≤ addVertexIndex G f := by
    rw [addVertexIndex_eq_sum_sortedDegSeq]
    exact sum_comp_ge_of_concaveOn_tail_eq hm hmaj_hi htail_b hf hhead_b
  rw [sum_comp_aSeq hn hp2 f] at hhi
  rw [sum_comp_bSeq hn hp2 f] at hlo
  exact ⟨⟨hlo, hhi⟩,
    addVertexIndex_pendantMaxGraph hn hp2 f ▸
      exists_fin_pendantMax_addVertexIndex hn hp2 f,
    addVertexIndex_pendantMinGraph hn hp1 hp2 f ▸
      exists_fin_pendantMin_addVertexIndex hn hp1 hp2 f⟩

/-- **Sharp multiplicative bounds for log-convex functions on `[2, ∞)`:** for a unicyclic graph `G`
with `n ≥ 4` vertices and `1 ≤ p ≤ n - 3` pendants, and `f` nonnegative at `1` and positive on
`[2, ∞)` with `log ∘ f` convex on `[2, ∞)`,
`f(m+1)^t f(m)^{n-p-t} f(1)^p ≤ II_f(G) ≤ f(p+2) f(2)^{n-p-1} f(1)^p`,
and both bounds are attained. -/
theorem mulVertexIndex_bounds_of_log_convexOn_of_pendantCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {n p : ℕ} (hV : Fintype.card V = n) (hn : 4 ≤ n) (hp1 : 1 ≤ p) (hp2 : p ≤ n - 3)
    (hp : pendantCount G = p) {f : ℝ → ℝ} (hf1 : 0 ≤ f 1)
    (hf_pos : ∀ t ∈ Set.Ici (2 : ℝ), 0 < f t) (hf : ConvexOn ℝ (Set.Ici (2 : ℝ)) (Real.log ∘ f)) :
    let m := (2 * n - p) / (n - p)
    let t := (2 * n - p) - m * (n - p)
    let lower := f ((m : ℝ) + 1) ^ t * f (m : ℝ) ^ (n - p - t) * f 1 ^ p
    let upper := f ((p : ℝ) + 2) * f 2 ^ (n - p - 1) * f 1 ^ p
    (lower ≤ mulVertexIndex G f ∧ mulVertexIndex G f ≤ upper) ∧
      (∃ (H₁ : SimpleGraph (Fin n)) (_ : DecidableRel H₁.Adj),
        H₁.IsUnicyclic ∧ pendantCount H₁ = p ∧ mulVertexIndex H₁ f = lower) ∧
      (∃ (H₂ : SimpleGraph (Fin n)) (_ : DecidableRel H₂.Adj),
        H₂.IsUnicyclic ∧ pendantCount H₂ = p ∧ mulVertexIndex H₂ f = upper) := by
  subst hV
  let n := Fintype.card V
  have hm : n - p ≤ n := Nat.sub_le n p
  obtain ⟨hmaj_lo, hmaj_hi⟩ := majorizedBy_sortedDegSeq_of_pendantCount hG hn hp1 hp2 hp
  obtain ⟨htail_a, htail_b, hhead_G, hhead_b, hG1, hb1⟩ :=
    pendant_tail_and_head_props hG hn hp1 hp2 hp
  have hlo : ∏ i : Fin n, f (aSeq n p i) ≤ mulVertexIndex G f := by
    rw [mulVertexIndex_eq_prod_sortedDegSeq]
    exact prod_comp_le_of_log_convexOn_tail_eq hm hmaj_lo htail_a hf hf_pos hhead_G
      fun i hi ↦ by rw [hG1 i hi]; exact hf1
  have hhi : mulVertexIndex G f ≤ ∏ i : Fin n, f (bSeq n p i) := by
    rw [mulVertexIndex_eq_prod_sortedDegSeq]
    exact prod_comp_le_of_log_convexOn_tail_eq hm hmaj_hi htail_b hf hf_pos hhead_b
      fun i hi ↦ by rw [hb1 i hi]; exact hf1
  rw [prod_comp_aSeq hn hp2 f] at hlo
  rw [prod_comp_bSeq hn hp2 f] at hhi
  exact ⟨⟨hlo, hhi⟩,
    mulVertexIndex_pendantMinGraph hn hp1 hp2 f ▸
      exists_fin_pendantMin_mulVertexIndex hn hp1 hp2 f,
    mulVertexIndex_pendantMaxGraph hn hp2 f ▸
      exists_fin_pendantMax_mulVertexIndex hn hp2 f⟩

/-- **Sharp multiplicative bounds for log-concave functions on `[2, ∞)`:** for a unicyclic graph
`G` with `n ≥ 4` vertices and `1 ≤ p ≤ n - 3` pendants, and `f` nonnegative at `1` and positive on
`[2, ∞)` with `log ∘ f` concave on `[2, ∞)`,
`f(p+2) f(2)^{n-p-1} f(1)^p ≤ II_f(G) ≤ f(m+1)^t f(m)^{n-p-t} f(1)^p`,
and both bounds are attained. -/
theorem mulVertexIndex_bounds_of_log_concaveOn_of_pendantCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {n p : ℕ} (hV : Fintype.card V = n) (hn : 4 ≤ n) (hp1 : 1 ≤ p) (hp2 : p ≤ n - 3)
    (hp : pendantCount G = p) {f : ℝ → ℝ} (hf1 : 0 ≤ f 1)
    (hf_pos : ∀ t ∈ Set.Ici (2 : ℝ), 0 < f t) (hf : ConcaveOn ℝ (Set.Ici (2 : ℝ)) (Real.log ∘ f)) :
    let m := (2 * n - p) / (n - p)
    let t := (2 * n - p) - m * (n - p)
    let lower := f ((p : ℝ) + 2) * f 2 ^ (n - p - 1) * f 1 ^ p
    let upper := f ((m : ℝ) + 1) ^ t * f (m : ℝ) ^ (n - p - t) * f 1 ^ p
    (lower ≤ mulVertexIndex G f ∧ mulVertexIndex G f ≤ upper) ∧
      (∃ (H₁ : SimpleGraph (Fin n)) (_ : DecidableRel H₁.Adj),
        H₁.IsUnicyclic ∧ pendantCount H₁ = p ∧ mulVertexIndex H₁ f = lower) ∧
      (∃ (H₂ : SimpleGraph (Fin n)) (_ : DecidableRel H₂.Adj),
        H₂.IsUnicyclic ∧ pendantCount H₂ = p ∧ mulVertexIndex H₂ f = upper) := by
  subst hV
  let n := Fintype.card V
  have hm : n - p ≤ n := Nat.sub_le n p
  obtain ⟨hmaj_lo, hmaj_hi⟩ := majorizedBy_sortedDegSeq_of_pendantCount hG hn hp1 hp2 hp
  obtain ⟨htail_a, htail_b, hhead_G, hhead_b, hG1, hb1⟩ :=
    pendant_tail_and_head_props hG hn hp1 hp2 hp
  have hhi : mulVertexIndex G f ≤ ∏ i : Fin n, f (aSeq n p i) := by
    rw [mulVertexIndex_eq_prod_sortedDegSeq]
    exact prod_comp_ge_of_log_concaveOn_tail_eq hm hmaj_lo htail_a hf hf_pos hhead_G
      fun i hi ↦ by rw [hG1 i hi]; exact hf1
  have hlo : ∏ i : Fin n, f (bSeq n p i) ≤ mulVertexIndex G f := by
    rw [mulVertexIndex_eq_prod_sortedDegSeq]
    exact prod_comp_ge_of_log_concaveOn_tail_eq hm hmaj_hi htail_b hf hf_pos hhead_b
      fun i hi ↦ by rw [hb1 i hi]; exact hf1
  rw [prod_comp_aSeq hn hp2 f] at hhi
  rw [prod_comp_bSeq hn hp2 f] at hlo
  exact ⟨⟨hlo, hhi⟩,
    mulVertexIndex_pendantMaxGraph hn hp2 f ▸
      exists_fin_pendantMax_mulVertexIndex hn hp2 f,
    mulVertexIndex_pendantMinGraph hn hp1 hp2 f ▸
      exists_fin_pendantMin_mulVertexIndex hn hp1 hp2 f⟩

/-- **Sharp variable sum exdeg index bounds for unicyclic graphs with `p` pendants:** for a
unicyclic graph `G` with `n ≥ 4` vertices and `1 ≤ p ≤ n - 3` pendants, and `a > 1` or
`0 < a ≤ e⁻¹`,
`t(m+1)a^{m+1} + (n - p - t)m a^m + p a ≤ SEI_a(G) ≤ (p + 2)a^{p+2} + (n - p - 1)2a^2 + p a`,
and both bounds are attained. -/
theorem variableSumExdegIndex_bounds_of_pendantCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {n p : ℕ} (hV : Fintype.card V = n) (hn : 4 ≤ n) (hp1 : 1 ≤ p) (hp2 : p ≤ n - 3)
    (hp : pendantCount G = p) {a : ℝ} (ha : 1 < a ∨ (0 < a ∧ a ≤ Real.exp (-1))) :
    let m := (2 * n - p) / (n - p)
    let t := (2 * n - p) - m * (n - p)
    let lower :=
      (t : ℝ) * ((m : ℝ) + 1) * a ^ (m + 1) +
        ((n : ℝ) - (p : ℝ) - (t : ℝ)) * (m : ℝ) * a ^ m + (p : ℝ) * a
    let upper :=
      ((p : ℝ) + 2) * a ^ (p + 2) + ((n : ℝ) - (p : ℝ) - 1) * (2 * a ^ 2) + (p : ℝ) * a
    (lower ≤ G.variableSumExdegIndex a ∧ G.variableSumExdegIndex a ≤ upper) ∧
      (∃ (H₁ : SimpleGraph (Fin n)) (_ : DecidableRel H₁.Adj),
        H₁.IsUnicyclic ∧ pendantCount H₁ = p ∧ H₁.variableSumExdegIndex a = lower) ∧
      (∃ (H₂ : SimpleGraph (Fin n)) (_ : DecidableRel H₂.Adj),
        H₂.IsUnicyclic ∧ pendantCount H₂ = p ∧ H₂.variableSumExdegIndex a = upper) := by
  have hmain := addVertexIndex_bounds_of_convexOn_of_pendantCount hG hV hn hp1 hp2 hp
    (strictConvexOn_mul_rpow_Ici_two ha).convexOn
  dsimp only at hmain ⊢
  set m := (2 * n - p) / (n - p)
  set t := (2 * n - p) - m * (n - p)
  have hm1 : a ^ ((m : ℝ) + 1) = a ^ (m + 1) := by
    rw [← Nat.cast_add_one, Real.rpow_natCast]
  have hp_pow : a ^ ((p : ℝ) + 2) = a ^ (p + 2) := by
    rw [show (p : ℝ) + 2 = ((p + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hrew :
      (t : ℝ) * (((m : ℝ) + 1) * a ^ ((m : ℝ) + 1)) +
        ((n : ℝ) - (p : ℝ) - (t : ℝ)) * ((m : ℝ) * a ^ (m : ℝ)) +
        (p : ℝ) * (1 * a ^ (1 : ℝ)) =
      (t : ℝ) * ((m : ℝ) + 1) * a ^ (m + 1) +
        ((n : ℝ) - (p : ℝ) - (t : ℝ)) * (m : ℝ) * a ^ m + (p : ℝ) * a := by
    rw [hm1, Real.rpow_natCast, Real.rpow_one]; ring
  have hrew2 :
      ((p : ℝ) + 2) * a ^ ((p : ℝ) + 2) +
        ((n : ℝ) - (p : ℝ) - 1) * (2 * a ^ (2 : ℝ)) +
        (p : ℝ) * (1 * a ^ (1 : ℝ)) =
      ((p : ℝ) + 2) * a ^ (p + 2) + ((n : ℝ) - (p : ℝ) - 1) * (2 * a ^ 2) + (p : ℝ) * a := by
    rw [hp_pow, Real.rpow_two, Real.rpow_one]; ring
  rw [variableSumExdegIndex_eq_addVertexIndex, ← hrew, ← hrew2]
  rcases hmain with ⟨⟨hlo, hhi⟩, ⟨H₁, inst₁, hu₁, hp₁, heq₁⟩, ⟨H₂, inst₂, hu₂, hp₂, heq₂⟩⟩
  refine ⟨⟨hlo, hhi⟩, ⟨H₁, inst₁, hu₁, hp₁, ?_⟩, ⟨H₂, inst₂, hu₂, hp₂, ?_⟩⟩
  · rw [variableSumExdegIndex_eq_addVertexIndex, heq₁]
  · rw [variableSumExdegIndex_eq_addVertexIndex, heq₂]

end MajorizationAndBounds

end Papers.arxiv_2103_07705
