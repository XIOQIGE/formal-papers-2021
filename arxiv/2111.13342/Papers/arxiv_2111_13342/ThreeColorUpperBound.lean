module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sammy Luo, "On Connected Components with
   Many Edges", arXiv:2111.13342, https://arxiv.org/abs/2111.13342, DOI:
   https://doi.org/10.1137/22m1471365. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Papers.arxiv_2111_13342.MultipartiteInequality
public import Papers.arxiv_2111_13342.ThreeColorLowerBound
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Three-Color Upper Bound (`lem:3ub`) and Sharp Three-Color Theorem (`thm:color3`)

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of Lemma ``,
Theorem ``, and the `n ≥ 46` construction check of Sammy Luo's paper
*On connected components with many edges* (`main.tex`, lines 130–134
and 409–438, and Figure 2 `3ubnokey.png`).

## Main declarations

- `exists_three_coloring_component_le_ceil_sixth`: for every `n ≥ 46`, there exists a
  `3`-edge-coloring `C : TopEdgeLabeling (Fin n) (Fin 3)` whose every monochromatic connected
  component has at most `⌈C(n, 2) / 6⌉` edges.
- `maxMonoCompEdges_three_le_ceil_sixth`: extremal reformulation
  `maxMonoCompEdges n 3 ≤ ⌈C(n, 2) / 6⌉` for all `n ≥ 46`.
- `maxMonoCompEdges_three_eq_ceil_sixth`, `three_coloring_sharp_bound`:
  Theorem ``, combining `` and `` to establish
  `M(n, 3) ≥ ⌈C(n, 2) / 6⌉` for all `n` and exact equality `M(n, 3) = ⌈C(n, 2) / 6⌉` for `n ≥ 46`.
- `nat_ceil_choose_46_div_six`, `maxMonoCompEdges_46_3_eq`,
  `exists_explicit_three_coloring_46_witness`: explicit boundary verification and concrete witness
  coloring at `n = 46` (`M(46, 3) = ⌈C(46, 2) / 6⌉ = 173`).
- `exists_three_coloring_component_le_ceil_sixth_of_ge_eleven`,
  `maxMonoCompEdges_three_le_ceil_sixth_of_ge_eleven`,
  `maxMonoCompEdges_three_eq_ceil_sixth_of_ge_eleven`,
  `maxMonoCompEdges_three_eq_ceil_sixth_of_ge_eighteen`: extension of the sharp equality
  `M(n, 3) = ⌈C(n, 2) / 6⌉` down to all `n ≥ 11` with `n ≠ 13, 17` (and in particular all
  `n ≥ 18`, lines 134 and 438).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.13342`, lines 130–134,
409–438, and Figure 2 `3ubnokey.png`):
- `` (lines 409–435, ``):
  `exists_three_coloring_component_le_ceil_sixth`, `maxMonoCompEdges_three_le_ceil_sixth` (using
  `|V₃||V₄| + C(|V₄|, 2) > ⌈C(n, 2) / 6⌉` for all `n ≥ 46`).
- `` (lines 130–134, 436) and post-proof sharp threshold analysis (line 438):
  `maxMonoCompEdges_three_eq_ceil_sixth`, `three_coloring_sharp_bound`,
  `nat_ceil_choose_46_div_six`, `maxMonoCompEdges_46_3_eq`,
  `exists_explicit_three_coloring_46_witness`,
  `exists_three_coloring_component_le_ceil_sixth_of_ge_eleven`,
  `maxMonoCompEdges_three_le_ceil_sixth_of_ge_eleven`,
  `maxMonoCompEdges_three_eq_ceil_sixth_of_ge_eleven`,
  `maxMonoCompEdges_three_eq_ceil_sixth_of_ge_eighteen`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_13342

open Finset SimpleGraph
open scoped Papers.arxiv_2111_13342

/-! ### Balanced 4-partition and arithmetic bounds -/

private def partOf (n : ℕ) (i : Fin n) : Fin 4 := ⟨i.1 % 4, Nat.mod_lt _ (by decide)⟩

private def part (n : ℕ) (a : Fin 4) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ partOf n i = a)

private def partSize (n : ℕ) (a : Fin 4) : ℕ :=
  if a.1 < n % 4 then n / 4 + 1 else n / 4

private lemma card_part (n : ℕ) (a : Fin 4) : #(part n a) = partSize n a := by
  have hmod : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  have hrem : n % 4 < 4 := Nat.mod_lt _ (by decide)
  rw [← Finset.card_fin (partSize n a)]
  refine Finset.card_bij (fun i hi ↦ ⟨i.1 / 4, ?_⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun k _ ↦ ?_)
  · simp only [part, mem_filter, mem_univ, true_and, partOf, Fin.ext_iff] at hi
    dsimp only [partSize]; split_ifs <;> omega
  · simp only [part, mem_filter, mem_univ, true_and, partOf, Fin.ext_iff] at hi₁ hi₂
    have hdiv := congrArg Fin.val heq; dsimp only at hdiv
    have hd1 := Nat.div_add_mod i₁.1 4
    have hd2 := Nat.div_add_mod i₂.1 4
    ext; omega
  · have hk_lt := k.2; dsimp only [partSize] at hk_lt
    have hk : 4 * k.1 + a.1 < n := by split_ifs at hk_lt <;> omega
    refine ⟨⟨4 * k.1 + a.1, hk⟩, ?_, Fin.ext (by dsimp only; omega)⟩
    simp only [part, mem_filter, mem_univ, true_and, partOf, Fin.ext_iff]; omega

private lemma partSize_antitone {n : ℕ} {a b : Fin 4} (hab : a ≤ b) :
    partSize n b ≤ partSize n a := by
  dsimp only [partSize]; have : a.1 ≤ b.1 := hab; split_ifs <;> omega

private lemma nat_ceil_div_six (m : ℕ) : Nat.ceil ((m : ℝ) / 6) = (m + 5) / 6 := by
  refine le_antisymm ?_ ?_
  · rw [Nat.ceil_le]
    have h : (m : ℝ) ≤ 6 * (((m + 5) / 6 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ _)
    linarith
  · have hceil : (m : ℝ) / 6 ≤ (Nat.ceil ((m : ℝ) / 6) : ℝ) := Nat.le_ceil _
    have hreal : (m : ℝ) ≤ 6 * (Nat.ceil ((m : ℝ) / 6) : ℝ) := by linarith
    have hnat : m ≤ 6 * Nat.ceil ((m : ℝ) / 6) := by exact_mod_cast hreal
    omega

private def targetCap (n : ℕ) : ℕ := (Nat.choose n 2 + 5) / 6

private lemma two_mul_choose_two (m : ℕ) : 2 * Nat.choose m 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]; refine Nat.mul_div_cancel' ?_
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by simp; ring⟩

private lemma partSize_mul_le_targetCap {n : ℕ} (hn : 46 ≤ n) (a b : Fin 4) :
    partSize n a * partSize n b ≤ targetCap n := by
  set q := n / 4
  have hq : 11 ≤ q := by omega
  have hqn : 4 * q ≤ n := by omega
  have ha : partSize n a ≤ q + 1 := by dsimp [partSize]; split_ifs <;> omega
  have hb : partSize n b ≤ q + 1 := by dsimp [partSize]; split_ifs <;> omega
  have hmul : partSize n a * partSize n b ≤ (q + 1) * (q + 1) := Nat.mul_le_mul ha hb
  have h12 : 12 * ((q + 1) * (q + 1)) ≤ n * (n - 1) := by zify [(by omega : 1 ≤ n)]; nlinarith
  have hchoose := two_mul_choose_two n
  dsimp only [targetCap]; omega

private lemma partSize_two_mul_three_le {n : ℕ} {a b : Fin 4} (hab : a ≠ b) :
    partSize n 2 * partSize n 3 ≤ partSize n a * partSize n b := by
  fin_cases a <;> fin_cases b <;> simp only [ne_eq, not_true_eq_false] at hab
  all_goals first
    | exact Nat.mul_le_mul (partSize_antitone (by decide)) (partSize_antitone (by decide))
    | (rw [mul_comm (partSize n _)]
       exact Nat.mul_le_mul (partSize_antitone (by decide)) (partSize_antitone (by decide)))

private lemma targetCap_lt_partSize_mul_add_choose {n : ℕ} (hn : 46 ≤ n) {b b' : Fin 4}
    (hbb' : b ≠ b') :
    targetCap n < partSize n b * partSize n b' + Nat.choose (partSize n b) 2 := by
  set q := n / 4
  have hmul23 := partSize_two_mul_three_le (n := n) hbb'
  have hch3 := Nat.choose_le_choose 2 (partSize_antitone (n := n) (by omega : b ≤ 3))
  have h2ch := two_mul_choose_two (partSize n 3)
  have h2n := two_mul_choose_two n
  have hcore : n * (n - 1) + 10 <
      12 * (partSize n 2 * partSize n 3) + 6 * (partSize n 3 * (partSize n 3 - 1)) := by
    have hq_pos : 1 ≤ q := by omega
    have hn_pos : 1 ≤ n := by omega
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with hr | hr | hr | hr <;>
      · have hs3 : partSize n 3 = q := by dsimp [partSize]; rw [hr]; simp; rfl
        have hs2 : partSize n 2 = if 2 < n % 4 then q + 1 else q := rfl
        have hdiv : n = 4 * q + n % 4 := (Nat.div_add_mod n 4).symm
        have hq_lb : (if n % 4 ≤ 1 then 12 ≤ q else 11 ≤ q) := by rw [hr]; split_ifs <;> omega
        rw [hs3, hs2, hr]; rw [hr] at hdiv hq_lb
        simp only [Nat.reduceLT, Nat.reduceLeDiff, ↓reduceIte] at hq_lb ⊢
        zify [hq_pos, hn_pos] at hq_lb hdiv ⊢; nlinarith
  dsimp only [targetCap] at *; omega

private lemma targetCap_le_partSize_mul_add_choose {n : ℕ} (hn : 46 ≤ n) {a b c : Fin 4}
    (hab : a ≠ b) :
    targetCap n ≤ partSize n a * partSize n b + Nat.choose (partSize n c) 2 := by
  have hmul := partSize_two_mul_three_le (n := n) hab
  have hch := Nat.choose_le_choose 2 (partSize_antitone (n := n) (by omega : c ≤ 3))
  have hlt := targetCap_lt_partSize_mul_add_choose hn (by decide : (3 : Fin 4) ≠ 2)
  rw [mul_comm (partSize n 3)] at hlt; omega

private lemma choose_add_mul_sub_lt_three_targetCap {n : ℕ} (hn : 46 ≤ n) (a : Fin 4) :
    Nat.choose (partSize n a) 2 + partSize n a * (n - partSize n a) < 3 * targetCap n := by
  set q := n / 4; set s := partSize n a
  have hq : 11 ≤ q := by omega
  have hqn : 4 * q ≤ n := by omega
  have hnq : n ≤ 4 * q + 3 := by omega
  have hs_le : s ≤ q + 1 := by dsimp [s, partSize]; split_ifs <;> omega
  have hs_ge : 11 ≤ s := by dsimp [s, partSize]; split_ifs <;> omega
  have h2ch := two_mul_choose_two s
  have h2n := two_mul_choose_two n
  have hmono : 2 * (s * (s - 1)) + 4 * (s * (n - s)) ≤
      2 * ((q + 1) * q) + 4 * ((q + 1) * (n - (q + 1))) := by
    zify [(by omega : s ≤ n), (by omega : q + 1 ≤ n), (by omega : 1 ≤ s)]
      at hq hqn hnq hs_le hs_ge ⊢
    nlinarith
  have hbound : 2 * ((q + 1) * q) + 4 * ((q + 1) * (n - (q + 1))) < n * (n - 1) := by
    zify [(by omega : q + 1 ≤ n), (by omega : 1 ≤ n)] at hq hqn hnq ⊢; nlinarith
  dsimp only [targetCap]; omega

/-! ### Template cross-coloring and block edge-sets -/

private abbrev Edge (n : ℕ) := (⊤ : SimpleGraph (Fin n)).edgeSet

private def blockTag : Fin 3 → Fin 4 → Bool
  | 0, a => decide (a.1 < 2)
  | 1, a => decide (a.1 % 2 = 0)
  | 2, a => decide (a = 0 ∨ a = 3)

private def blockPair : Fin 3 → Bool → Fin 4 × Fin 4
  | 0, true => (0, 1)
  | 0, false => (2, 3)
  | 1, true => (0, 2)
  | 1, false => (1, 3)
  | 2, true => (0, 3)
  | 2, false => (1, 2)

private lemma blockPair_ne (k : Fin 3) (t : Bool) : (blockPair k t).1 ≠ (blockPair k t).2 := by
  fin_cases k <;> cases t <;> decide

private lemma blockTag_eq_iff_mem_blockPair (k : Fin 3) (t : Bool) (a : Fin 4) :
    blockTag k a = t ↔ a = (blockPair k t).1 ∨ a = (blockPair k t).2 := by
  fin_cases k <;> cases t <;> fin_cases a <;> decide

private def crossColor (a b : Fin 4) : Fin 3 :=
  if blockTag 0 a = blockTag 0 b then 0 else if blockTag 1 a = blockTag 1 b then 1 else 2

private lemma crossColor_symm (a b : Fin 4) : crossColor a b = crossColor b a := by
  fin_cases a <;> fin_cases b <;> decide

private lemma crossColor_eq_iff {a b : Fin 4} (hab : a ≠ b) (k : Fin 3) :
    crossColor a b = k ↔ blockTag k a = blockTag k b := by
  fin_cases a <;> fin_cases b <;> fin_cases k <;> simp_all [crossColor, blockTag]

private def IsTemplateColoring {n : ℕ} (C : TopEdgeLabeling (Fin n) (Fin 3)) : Prop :=
  ∀ (u v : Fin n) (h : u ≠ v), partOf n u ≠ partOf n v →
    C.get u v h = crossColor (partOf n u) (partOf n v)

private def sym2Pred {n : ℕ} (P : Fin n → Fin n → Prop) [DecidableRel P]
    (hP : ∀ u v, P u v ↔ P v u) (e : Edge n) : Bool :=
  Sym2.lift ⟨fun u v ↦ decide (P u v), fun u v ↦ decide_eq_decide.mpr (hP u v)⟩ e.1

private def partEdges (n : ℕ) (a : Fin 4) : Finset (Edge n) :=
  Finset.univ.filter (fun e ↦
    sym2Pred (fun u v ↦ partOf n u = a ∧ partOf n v = a) (fun _ _ ↦ and_comm) e)

private def crossEdges (n : ℕ) (a b : Fin 4) : Finset (Edge n) :=
  Finset.univ.filter (fun e ↦
    sym2Pred (fun u v ↦ (partOf n u = a ∧ partOf n v = b) ∨ (partOf n u = b ∧ partOf n v = a))
      (fun u v ↦ by simp only [and_comm, or_comm]) e)

private def blockEdges (n : ℕ) (k : Fin 3) (t : Bool) : Finset (Edge n) :=
  Finset.univ.filter (fun e ↦
    sym2Pred (fun u v ↦ blockTag k (partOf n u) = t ∧ blockTag k (partOf n v) = t)
      (fun _ _ ↦ and_comm) e)

private def incidentEdges (n : ℕ) (a : Fin 4) : Finset (Edge n) :=
  Finset.univ.filter (fun e ↦
    sym2Pred (fun u v ↦ partOf n u = a ∨ partOf n v = a) (fun _ _ ↦ or_comm) e)

private def partColorEdges {n : ℕ} (C : TopEdgeLabeling (Fin n) (Fin 3)) (k : Fin 3)
    (a : Fin 4) : Finset (Edge n) :=
  (partEdges n a).filter (fun e ↦ decide (C e = k))

private def blockColorEdges {n : ℕ} (C : TopEdgeLabeling (Fin n) (Fin 3)) (k : Fin 3)
    (t : Bool) : Finset (Edge n) :=
  (blockEdges n k t).filter (fun e ↦ decide (C e = k))

private lemma mem_partEdges_mk {n : ℕ} {a : Fin 4} {u v : Fin n} {h : s(u, v) ∈ Edge n} :
    (⟨s(u, v), h⟩ : Edge n) ∈ partEdges n a ↔ partOf n u = a ∧ partOf n v = a := by
  simp [partEdges, sym2Pred]

private lemma mem_crossEdges_mk {n : ℕ} {a b : Fin 4} {u v : Fin n} {h : s(u, v) ∈ Edge n} :
    (⟨s(u, v), h⟩ : Edge n) ∈ crossEdges n a b ↔
      (partOf n u = a ∧ partOf n v = b) ∨ (partOf n u = b ∧ partOf n v = a) := by
  simp [crossEdges, sym2Pred]

private lemma mem_blockEdges_mk {n : ℕ} {k : Fin 3} {t : Bool} {u v : Fin n}
    {h : s(u, v) ∈ Edge n} :
    (⟨s(u, v), h⟩ : Edge n) ∈ blockEdges n k t ↔
      blockTag k (partOf n u) = t ∧ blockTag k (partOf n v) = t := by
  simp [blockEdges, sym2Pred]

private lemma mem_incidentEdges_mk {n : ℕ} {a : Fin 4} {u v : Fin n} {h : s(u, v) ∈ Edge n} :
    (⟨s(u, v), h⟩ : Edge n) ∈ incidentEdges n a ↔ partOf n u = a ∨ partOf n v = a := by
  simp [incidentEdges, sym2Pred]

private lemma mem_partColorEdges_iff {n : ℕ} {C : TopEdgeLabeling (Fin n) (Fin 3)} {k : Fin 3}
    {a : Fin 4} {e : Edge n} :
    e ∈ partColorEdges C k a ↔ e ∈ partEdges n a ∧ C e = k := by simp [partColorEdges]

private lemma mem_blockColorEdges_iff {n : ℕ} {C : TopEdgeLabeling (Fin n) (Fin 3)} {k : Fin 3}
    {t : Bool} {e : Edge n} :
    e ∈ blockColorEdges C k t ↔ e ∈ blockEdges n k t ∧ C e = k := by simp [blockColorEdges]

private lemma mem_blockEdges_of_mem_partEdges {n : ℕ} {x : Fin 4} {k : Fin 3} {t : Bool}
    {e : Edge n} (he : e ∈ partEdges n x) : e ∈ blockEdges n k t ↔ blockTag k x = t := by
  rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ u v =>
  obtain ⟨hu, hv⟩ := mem_partEdges_mk.mp he
  rw [mem_blockEdges_mk, hu, hv, and_self]

private lemma card_partEdges (n : ℕ) (a : Fin 4) :
    #(partEdges n a) = Nat.choose (partSize n a) 2 := by
  classical
  have htop : #(⊤ : SimpleGraph {v : Fin n // partOf n v = a}).edgeFinset =
      Nat.choose (partSize n a) 2 := by
    rw [card_edgeFinset_top_eq_card_choose_two]; congr 1; rw [← card_part n a, ← Finset.card_univ]
    refine Finset.card_bij (fun x _ ↦ x.1) (fun x _ ↦ mem_filter.mpr ⟨mem_univ _, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ?_)
    simp only [part, mem_filter, mem_univ, true_and] at hv
    exact ⟨⟨v, hv⟩, mem_univ _, rfl⟩
  rw [← htop]; symm
  refine Finset.card_bij (fun e he ↦ ⟨Sym2.map Subtype.val e, by
      induction e using Sym2.ind with | _ u v =>
      simp only [mem_edgeFinset, mem_edgeSet, top_adj, ne_eq, Subtype.ext_iff] at he
      simpa [Sym2.map_mk] using he⟩)
    (fun e _ ↦ by
      induction e using Sym2.ind with | _ u v =>
      dsimp only [partEdges]; rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      dsimp only [sym2Pred]; simp [Sym2.map_mk, u.2, v.2])
    (fun _ _ _ _ heq ↦ Sym2.map.injective Subtype.val_injective (congrArg Subtype.val heq))
    (fun e he ↦ by
      rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ u v =>
      obtain ⟨hu, hv⟩ := mem_partEdges_mk.mp he
      exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩),
        by simpa [mem_edgeFinset, mem_edgeSet, top_adj, ne_eq, Subtype.ext_iff] using he',
        Subtype.ext (by simp [Sym2.map_mk])⟩)

private lemma card_betweenEdges {n : ℕ} (S T : Finset (Fin n)) (hdisj : Disjoint S T)
    (E : Finset (Edge n))
    (hE : ∀ u v (h : s(u, v) ∈ Edge n),
      (⟨s(u, v), h⟩ : Edge n) ∈ E ↔ (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)) :
    #E = #S * #T := by
  rw [← Finset.card_product]; symm
  refine Finset.card_bij (fun p hp ↦ ⟨s(p.1, p.2), by
      rw [mem_product] at hp; exact fun h ↦ Finset.disjoint_left.mp hdisj hp.1 (h ▸ hp.2)⟩)
    (fun p hp ↦ (hE p.1 p.2 _).mpr (Or.inl (mem_product.mp hp)))
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      rw [mem_product] at hp₁ hp₂
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext h1 h2
      · exact absurd (h1 ▸ hp₂.2) (Finset.disjoint_left.mp hdisj hp₁.1))
    (fun e he ↦ by
      rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ u v =>
      rcases (hE u v he').mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, rfl⟩
      · exact ⟨(v, u), mem_product.mpr ⟨hv, hu⟩, Subtype.ext Sym2.eq_swap⟩)

private lemma card_crossEdges (n : ℕ) {a b : Fin 4} (hab : a ≠ b) :
    #(crossEdges n a b) = partSize n a * partSize n b := by
  rw [← card_part n a, ← card_part n b]
  refine card_betweenEdges (part n a) (part n b)
    (Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
      simp only [part, mem_filter, mem_univ, true_and] at hv1 hv2; exact hab (hv1 ▸ hv2))
    (crossEdges n a b) fun u v h ↦ by simp [mem_crossEdges_mk, part]

private lemma card_incidentEdges (n : ℕ) (a : Fin 4) :
    #(incidentEdges n a) = Nat.choose (partSize n a) 2 + partSize n a * (n - partSize n a) := by
  let crossOther : Finset (Edge n) := incidentEdges n a \ partEdges n a
  have hunion : partEdges n a ∪ crossOther = incidentEdges n a :=
    Finset.union_sdiff_of_subset fun e he ↦ by
      rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ u v =>
      exact mem_incidentEdges_mk.mpr (Or.inl (mem_partEdges_mk.mp he).1)
  have hcomp : #(Finset.univ \ part n a) = n - partSize n a := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      card_part]
  have hcross : #crossOther = partSize n a * (n - partSize n a) := by
    rw [← hcomp, ← card_part n a]
    refine card_betweenEdges (part n a) (Finset.univ \ part n a) disjoint_sdiff_self_right
      crossOther fun u v h ↦ ?_
    simp only [crossOther, mem_sdiff, mem_incidentEdges_mk, mem_partEdges_mk, part, mem_filter,
      mem_univ, true_and]
    tauto
  rw [← hunion, Finset.card_union_of_disjoint disjoint_sdiff_self_right, card_partEdges, hcross]

private lemma card_blockColorEdges {n : ℕ} {C : TopEdgeLabeling (Fin n) (Fin 3)}
    (hC : IsTemplateColoring C) (k : Fin 3) (t : Bool) :
    #(blockColorEdges C k t) =
      #(partColorEdges C k (blockPair k t).1) + #(partColorEdges C k (blockPair k t).2) +
        partSize n (blockPair k t).1 * partSize n (blockPair k t).2 := by
  set a := (blockPair k t).1; set b := (blockPair k t).2
  have hab : a ≠ b := blockPair_ne k t
  have hunion :
      partColorEdges C k a ∪ partColorEdges C k b ∪ crossEdges n a b = blockColorEdges C k t := by
    ext e; rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ u v =>
    simp only [mem_union, mem_partColorEdges_iff, mem_partEdges_mk, mem_crossEdges_mk,
      mem_blockColorEdges_iff, mem_blockEdges_mk]
    have htag : ∀ x : Fin 4,
        blockTag k x = t ↔ x = (blockPair k t).1 ∨ x = (blockPair k t).2 :=
      blockTag_eq_iff_mem_blockPair k t
    have hcross_col : ∀ {x y : Fin n} (hxy : x ≠ y), partOf n x ≠ partOf n y →
        (partOf n x = a ∨ partOf n x = b) → (partOf n y = a ∨ partOf n y = b) →
        C.get x y hxy = k := fun {x y} hxy hne hx hy ↦ by
      rw [hC x y hxy hne, crossColor_eq_iff hne, (htag (partOf n x)).mpr hx,
        (htag (partOf n y)).mpr hy]
    constructor
    · rintro ((⟨⟨hu, hv⟩, hc⟩ | ⟨⟨hu, hv⟩, hc⟩) | (⟨hu, hv⟩ | ⟨hu, hv⟩))
      · exact ⟨⟨(htag _).mpr (Or.inl hu), (htag _).mpr (Or.inl hv)⟩, hc⟩
      · exact ⟨⟨(htag _).mpr (Or.inr hu), (htag _).mpr (Or.inr hv)⟩, hc⟩
      · have hne : partOf n u ≠ partOf n v := hu ▸ hv ▸ hab
        exact ⟨⟨(htag _).mpr (Or.inl hu), (htag _).mpr (Or.inr hv)⟩,
          hcross_col (fun h ↦ hne (congrArg (partOf n) h)) hne (Or.inl hu) (Or.inr hv)⟩
      · have hne : partOf n u ≠ partOf n v := hu ▸ hv ▸ hab.symm
        exact ⟨⟨(htag _).mpr (Or.inr hu), (htag _).mpr (Or.inl hv)⟩,
          hcross_col (fun h ↦ hne (congrArg (partOf n) h)) hne (Or.inr hu) (Or.inl hv)⟩
    · rintro ⟨⟨hu, hv⟩, hc⟩
      rcases (htag _).mp hu with hu | hu <;> rcases (htag _).mp hv with hv | hv
      · exact Or.inl (Or.inl ⟨⟨hu, hv⟩, hc⟩)
      · exact Or.inr (Or.inl ⟨hu, hv⟩)
      · exact Or.inr (Or.inr ⟨hu, hv⟩)
      · exact Or.inl (Or.inr ⟨⟨hu, hv⟩, hc⟩)
  have hd_ab : Disjoint (partColorEdges C k a) (partColorEdges C k b) := by
    rw [Finset.disjoint_left]; intro e ha hb
    rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ u v =>
    rw [mem_partColorEdges_iff, mem_partEdges_mk] at ha hb; exact hab (ha.1.1 ▸ hb.1.1)
  have hd_cross : Disjoint (partColorEdges C k a ∪ partColorEdges C k b) (crossEdges n a b) := by
    rw [Finset.disjoint_left]; intro e hm hcr
    rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ u v =>
    simp only [mem_union, mem_partColorEdges_iff, mem_partEdges_mk] at hm
    rw [mem_crossEdges_mk] at hcr
    rcases hm with ⟨⟨hu, hv⟩, _⟩ | ⟨⟨hu, hv⟩, _⟩ <;> rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hab (hv.symm.trans h2)
    · exact hab (hu.symm.trans h1)
    · exact hab (h1.symm.trans hu)
    · exact hab (h2.symm.trans hv)
  rw [← hunion, Finset.card_union_of_disjoint hd_cross, Finset.card_union_of_disjoint hd_ab,
    card_crossEdges n hab]

private lemma sum_blockColorEdges_eq_choose {n : ℕ} {C : TopEdgeLabeling (Fin n) (Fin 3)}
    (hC : IsTemplateColoring C) :
    ∑ k : Fin 3, (#(blockColorEdges C k true) + #(blockColorEdges C k false)) =
      Nat.choose n 2 := by
  have hdisj_k : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 3))
      (fun k ↦ blockColorEdges C k true ∪ blockColorEdges C k false) := by
    intro k₁ _ k₂ _ hk; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
    simp only [mem_union, mem_blockColorEdges_iff] at h1 h2
    exact hk ((h1.elim (·.2) (·.2)).symm.trans (h2.elim (·.2) (·.2)))
  have hdisj_t : ∀ k : Fin 3, Disjoint (blockColorEdges C k true) (blockColorEdges C k false) := by
    intro k; rw [Finset.disjoint_left]; intro e h1 h2
    rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ u v =>
    rw [mem_blockColorEdges_iff, mem_blockEdges_mk] at h1 h2
    exact absurd (h1.1.1.symm.trans h2.1.1) (by decide)
  have huniv : Finset.univ.biUnion (fun k ↦ blockColorEdges C k true ∪ blockColorEdges C k false) =
      (Finset.univ : Finset (Edge n)) := by
    ext e; refine ⟨fun _ ↦ mem_univ e, fun _ ↦ ?_⟩
    rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ u v =>
    refine mem_biUnion.mpr ⟨C ⟨s(u, v), he'⟩, mem_univ _, ?_⟩
    have htag : blockTag (C ⟨s(u, v), he'⟩) (partOf n u) =
        blockTag (C ⟨s(u, v), he'⟩) (partOf n v) := by
      by_cases hpart : partOf n u = partOf n v
      · rw [hpart]
      · rw [← crossColor_eq_iff hpart]; exact (hC u v he' hpart).symm
    cases ht : blockTag (C ⟨s(u, v), he'⟩) (partOf n u)
    · exact mem_union_right _ (mem_blockColorEdges_iff.mpr
        ⟨mem_blockEdges_mk.mpr ⟨ht, htag.symm.trans ht⟩, rfl⟩)
    · exact mem_union_left _ (mem_blockColorEdges_iff.mpr
        ⟨mem_blockEdges_mk.mpr ⟨ht, htag.symm.trans ht⟩, rfl⟩)
  have hcard_univ : #(Finset.univ : Finset (Edge n)) = Nat.choose n 2 := by
    rw [Finset.card_univ, ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin]
  rw [← hcard_univ, ← huniv, Finset.card_biUnion hdisj_k]
  exact Finset.sum_congr rfl fun k _ ↦ (Finset.card_union_of_disjoint (hdisj_t k)).symm

private lemma card_connectedComponent_le_blockColorEdges {n : ℕ}
    {C : TopEdgeLabeling (Fin n) (Fin 3)} (hC : IsTemplateColoring C) (k : Fin 3)
    (c : (C.labelGraph k).ConnectedComponent) :
    ∃ t : Bool, #c.toSimpleGraph.edgeFinset ≤ #(blockColorEdges C k t) := by
  obtain ⟨v₀, hc₀⟩ := c.exists_rep; refine ⟨blockTag k (partOf n v₀), ?_⟩
  have hsupp : ∀ v ∈ c.supp, blockTag k (partOf n v) = blockTag k (partOf n v₀) := by
    intro v hv
    have hv' : (C.labelGraph k).connectedComponentMk v₀ =
        (C.labelGraph k).connectedComponentMk v :=
      hc₀.trans ((ConnectedComponent.mem_supp_iff _ _).mp hv).symm
    obtain ⟨w⟩ := ConnectedComponent.exact hv'
    clear hv hv' hc₀
    induction w with
    | nil => rfl
    | @cons x y z hxy _ ih =>
      rw [TopEdgeLabeling.labelGraph_adj] at hxy; obtain ⟨hne, hcol⟩ := hxy
      have hstep : blockTag k (partOf n x) = blockTag k (partOf n y) := by
        by_cases hp : partOf n x = partOf n y
        · rw [hp]
        · rw [← crossColor_eq_iff hp, ← hC x y hne hp]; exact hcol
      exact ih.trans hstep.symm
  refine (Finset.card_le_card_of_injOn (Sym2.map Subtype.val) (fun e he ↦ ?_)
    (fun _ _ _ _ heq ↦ Sym2.map.injective Subtype.val_injective heq)).trans
      (Finset.card_image_le (f := Subtype.val))
  induction e using Sym2.ind with | _ u v =>
  have hadj : (C.labelGraph k).Adj u.1 v.1 := mem_edgeFinset.mp (Finset.mem_coe.mp he)
  rw [TopEdgeLabeling.labelGraph_adj] at hadj
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨⟨s(u.1, v.1), hadj.1⟩,
      mem_blockColorEdges_iff.mpr ⟨mem_blockEdges_mk.mpr ⟨hsupp u.1 u.2, hsupp v.1 v.2⟩, hadj.2⟩,
      by simp [Sym2.map_mk]⟩)

/-! ### Nice colorings, existence, and edge-switching -/

private def IsNice {n : ℕ} (C : TopEdgeLabeling (Fin n) (Fin 3)) : Prop :=
  IsTemplateColoring C ∧
    #(blockColorEdges C 1 true) = targetCap n ∧ #(blockColorEdges C 1 false) = targetCap n ∧
    #(blockColorEdges C 2 true) = targetCap n ∧ #(blockColorEdges C 2 false) = targetCap n

private lemma exists_nice_coloring {n : ℕ} (hn : 46 ≤ n) :
    ∃ C : TopEdgeLabeling (Fin n) (Fin 3), IsNice C := by
  classical
  have hcap : ∀ a b c : Fin 4, a ≠ b →
      targetCap n - partSize n a * partSize n b ≤ #(partEdges n c) := fun a b c hab ↦ by
    rw [card_partEdges]; have := targetCap_le_partSize_mul_add_choose hn hab (c := c); omega
  obtain ⟨G₀, hG₀_sub, hG₀_card⟩ := Finset.exists_subset_card_eq (hcap 0 2 0 (by decide))
  obtain ⟨G₁, hG₁_sub, hG₁_card⟩ := Finset.exists_subset_card_eq (hcap 1 3 1 (by decide))
  obtain ⟨B₂, hB₂_sub, hB₂_card⟩ := Finset.exists_subset_card_eq (hcap 1 2 2 (by decide))
  obtain ⟨B₃, hB₃_sub, hB₃_card⟩ := Finset.exists_subset_card_eq (hcap 0 3 3 (by decide))
  let C : TopEdgeLabeling (Fin n) (Fin 3) := fun e ↦
    Sym2.lift ⟨fun u v ↦ if partOf n u ≠ partOf n v then crossColor (partOf n u) (partOf n v)
      else if e ∈ G₀ ∨ e ∈ G₁ then 1 else if e ∈ B₂ ∨ e ∈ B₃ then 2 else 0,
      fun u v ↦ by
        by_cases h : partOf n u = partOf n v
        · simp only [ne_eq, h, not_true_eq_false, ↓reduceIte]
        · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte, Ne.symm h, crossColor_symm]⟩ e.1
  have htemp : IsTemplateColoring C := fun u v huv hpart ↦ by
    change C ⟨s(u, v), huv⟩ = crossColor (partOf n u) (partOf n v)
    dsimp only [C]; simp [hpart]
  have hnot_sub : ∀ {a b : Fin 4} {S : Finset (Edge n)}, a ≠ b → S ⊆ partEdges n b →
      ∀ {e : Edge n}, e ∈ partEdges n a → e ∉ S := fun {a b S} hab hS {e} he hs ↦ by
    have hb := hS hs; rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ u v =>
    rw [mem_partEdges_mk] at he hb; exact hab (he.1 ▸ hb.1)
  have he_val : ∀ {a : Fin 4} {e : Edge n}, e ∈ partEdges n a →
      C e = if e ∈ G₀ ∨ e ∈ G₁ then 1 else if e ∈ B₂ ∨ e ∈ B₃ then 2 else 0 := fun {a e} he ↦ by
    rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ u v =>
    obtain ⟨hu, hv⟩ := mem_partEdges_mk.mp he; dsimp only [C]; simp [hu, hv]
  have hfilter : ∀ (a : Fin 4) (k : Fin 3) (S : Finset (Edge n)), S ⊆ partEdges n a →
      (∀ e ∈ partEdges n a, C e = k ↔ e ∈ S) → partColorEdges C k a = S := fun a k S hS hiff ↦ by
    ext e; rw [mem_partColorEdges_iff]
    exact ⟨fun ⟨he, hc⟩ ↦ (hiff e he).mp hc, fun he ↦ ⟨hS he, (hiff e (hS he)).mpr he⟩⟩
  have h10 : partColorEdges C 1 0 = G₀ := hfilter 0 1 G₀ hG₀_sub fun e he ↦ by
    rw [he_val he]; by_cases hg : e ∈ G₀ <;> simp [hg, hnot_sub (by decide) hG₁_sub he,
      hnot_sub (by decide) hB₂_sub he, hnot_sub (by decide) hB₃_sub he]
  have h11 : partColorEdges C 1 1 = G₁ := hfilter 1 1 G₁ hG₁_sub fun e he ↦ by
    rw [he_val he]; by_cases hg : e ∈ G₁ <;> simp [hg, hnot_sub (by decide) hG₀_sub he,
      hnot_sub (by decide) hB₂_sub he, hnot_sub (by decide) hB₃_sub he]
  have h22 : partColorEdges C 2 2 = B₂ := hfilter 2 2 B₂ hB₂_sub fun e he ↦ by
    rw [he_val he]; by_cases hb : e ∈ B₂ <;> simp [hb, hnot_sub (by decide) hG₀_sub he,
      hnot_sub (by decide) hG₁_sub he, hnot_sub (by decide) hB₃_sub he]
  have h23 : partColorEdges C 2 3 = B₃ := hfilter 3 2 B₃ hB₃_sub fun e he ↦ by
    rw [he_val he]; by_cases hb : e ∈ B₃ <;> simp [hb, hnot_sub (by decide) hG₀_sub he,
      hnot_sub (by decide) hG₁_sub he, hnot_sub (by decide) hB₂_sub he]
  have h12 : partColorEdges C 1 2 = ∅ := hfilter 2 1 ∅ (empty_subset _) fun e he ↦ by
    have hng : ¬(e ∈ G₀ ∨ e ∈ G₁) :=
      not_or.mpr ⟨hnot_sub (by decide) hG₀_sub he, hnot_sub (by decide) hG₁_sub he⟩
    rw [he_val he, ite_eq_right_iff.mpr fun h ↦ absurd h hng]
    by_cases hb : e ∈ B₂ ∨ e ∈ B₃ <;> simp [hb]
  have h13 : partColorEdges C 1 3 = ∅ := hfilter 3 1 ∅ (empty_subset _) fun e he ↦ by
    have hng : ¬(e ∈ G₀ ∨ e ∈ G₁) :=
      not_or.mpr ⟨hnot_sub (by decide) hG₀_sub he, hnot_sub (by decide) hG₁_sub he⟩
    rw [he_val he, ite_eq_right_iff.mpr fun h ↦ absurd h hng]
    by_cases hb : e ∈ B₂ ∨ e ∈ B₃ <;> simp [hb]
  have h20 : partColorEdges C 2 0 = ∅ := hfilter 0 2 ∅ (empty_subset _) fun e he ↦ by
    have hnb : ¬(e ∈ B₂ ∨ e ∈ B₃) :=
      not_or.mpr ⟨hnot_sub (by decide) hB₂_sub he, hnot_sub (by decide) hB₃_sub he⟩
    rw [he_val he, ite_eq_right_iff.mpr fun h ↦ absurd h hnb]
    by_cases hg : e ∈ G₀ ∨ e ∈ G₁ <;> simp [hg]
  have h21 : partColorEdges C 2 1 = ∅ := hfilter 1 2 ∅ (empty_subset _) fun e he ↦ by
    have hnb : ¬(e ∈ B₂ ∨ e ∈ B₃) :=
      not_or.mpr ⟨hnot_sub (by decide) hB₂_sub he, hnot_sub (by decide) hB₃_sub he⟩
    rw [he_val he, ite_eq_right_iff.mpr fun h ↦ absurd h hnb]
    by_cases hg : e ∈ G₀ ∨ e ∈ G₁ <;> simp [hg]
  refine ⟨C, htemp, ?_, ?_, ?_, ?_⟩
  · rw [card_blockColorEdges htemp 1 true]; change #(partColorEdges C 1 0) +
      #(partColorEdges C 1 2) + partSize n 0 * partSize n 2 = _
    rw [h10, h12, card_empty, hG₀_card]; have := partSize_mul_le_targetCap hn 0 2; omega
  · rw [card_blockColorEdges htemp 1 false]; change #(partColorEdges C 1 1) +
      #(partColorEdges C 1 3) + partSize n 1 * partSize n 3 = _
    rw [h11, h13, card_empty, hG₁_card]; have := partSize_mul_le_targetCap hn 1 3; omega
  · rw [card_blockColorEdges htemp 2 true]; change #(partColorEdges C 2 0) +
      #(partColorEdges C 2 3) + partSize n 0 * partSize n 3 = _
    rw [h20, h23, card_empty, hB₃_card]; have := partSize_mul_le_targetCap hn 0 3; omega
  · rw [card_blockColorEdges htemp 2 false]; change #(partColorEdges C 2 1) +
      #(partColorEdges C 2 2) + partSize n 1 * partSize n 2 = _
    rw [h21, h22, card_empty, hB₂_card]; have := partSize_mul_le_targetCap hn 1 2; omega

private def maxRedEdges {n : ℕ} (C : TopEdgeLabeling (Fin n) (Fin 3)) : ℕ :=
  max #(blockColorEdges C 0 true) #(blockColorEdges C 0 false)

private lemma not_exists_red_switch {n : ℕ} {C : TopEdgeLabeling (Fin n) (Fin 3)}
    (hC : IsNice C)
    (hmin : ∀ C' : TopEdgeLabeling (Fin n) (Fin 3), IsNice C' → maxRedEdges C ≤ maxRedEdges C')
    {t₀ : Bool} (hgt : targetCap n < #(blockColorEdges C 0 t₀))
    (hlt : #(blockColorEdges C 0 (!t₀)) < targetCap n)
    {a b : Fin 4} {k : Fin 3} (hk0 : k ≠ 0)
    (ha0 : blockTag 0 a = t₀) (hb0 : blockTag 0 b = !t₀) (hkab : blockTag k a = blockTag k b)
    (hea : (partColorEdges C 0 a).Nonempty) (heb : (partColorEdges C k b).Nonempty) :
    False := by
  obtain ⟨e₁, he₁_mem⟩ := hea; obtain ⟨e₂, he₂_mem⟩ := heb
  rw [mem_partColorEdges_iff] at he₁_mem he₂_mem
  have hab : a ≠ b := fun h ↦ by rw [h, hb0] at ha0; cases t₀ <;> simp at ha0
  have hne : e₁ ≠ e₂ := by
    rintro rfl; rcases e₁ with ⟨e', he'⟩; induction e' using Sym2.ind with | _ u v =>
    rw [mem_partEdges_mk] at he₁_mem he₂_mem; exact hab (he₁_mem.1.1 ▸ he₂_mem.1.1)
  let C' : TopEdgeLabeling (Fin n) (Fin 3) :=
    fun e ↦ if e = e₁ then k else if e = e₂ then 0 else C e
  have htemp' : IsTemplateColoring C' := fun u v huv hpart ↦ by
    have heq : (⟨s(u, v), by simpa using huv⟩ : Edge n) ≠ e₁ ∧
        (⟨s(u, v), by simpa using huv⟩ : Edge n) ≠ e₂ := by
      constructor <;> rintro rfl
      · rw [mem_partEdges_mk] at he₁_mem; exact hpart (he₁_mem.1.1.trans he₁_mem.1.2.symm)
      · rw [mem_partEdges_mk] at he₂_mem; exact hpart (he₂_mem.1.1.trans he₂_mem.1.2.symm)
    change C' ⟨s(u, v), by simpa using huv⟩ = crossColor (partOf n u) (partOf n v)
    simp only [C', heq.1, heq.2, ↓reduceIte]; exact hC.1 u v huv hpart
  have hmem1 : ∀ k' t, e₁ ∈ blockEdges n k' t ↔ blockTag k' a = t :=
    fun k' t ↦ mem_blockEdges_of_mem_partEdges he₁_mem.1
  have hmem2 : ∀ k' t, e₂ ∈ blockEdges n k' t ↔ blockTag k' b = t :=
    fun k' t ↦ mem_blockEdges_of_mem_partEdges he₂_mem.1
  have hcard_nonred : ∀ (k' : Fin 3), k' ≠ 0 → ∀ (t : Bool),
      #(blockColorEdges C' k' t) = #(blockColorEdges C k' t) := fun k' hk' t ↦ by
    by_cases hkk' : k' = k
    · subst hkk'
      by_cases htx : blockTag k' a = t
      · have heq : blockColorEdges C' k' t = insert e₁ ((blockColorEdges C k' t).erase e₂) := by
          ext e; rw [mem_blockColorEdges_iff, mem_insert, mem_erase, mem_blockColorEdges_iff]
          by_cases h1 : e = e₁
          · subst h1; simp [C', (hmem1 k' t).mpr htx, he₁_mem.2, hk'.symm]
          · by_cases h2 : e = e₂
            · subst h2; simp [C', hne.symm, hk'.symm]
            · simp [C', h1, h2]
        have he2_mem : e₂ ∈ blockColorEdges C k' t :=
          mem_blockColorEdges_iff.mpr ⟨(hmem2 k' t).mpr (hkab.symm.trans htx), he₂_mem.2⟩
        have he1_not : e₁ ∉ (blockColorEdges C k' t).erase e₂ := by
          rw [mem_erase, mem_blockColorEdges_iff]; exact fun h ↦ hk' (h.2.2.symm.trans he₁_mem.2)
        rw [heq, Finset.card_insert_of_notMem he1_not, Finset.card_erase_of_mem he2_mem]
        have := Finset.card_pos.mpr ⟨e₂, he2_mem⟩; omega
      · congr 1; ext e; rw [mem_blockColorEdges_iff, mem_blockColorEdges_iff]
        by_cases h1 : e = e₁
        · subst h1; simp [C', (hmem1 k' t).not.mpr htx]
        · by_cases h2 : e = e₂
          · subst h2; simp [C', (hmem2 k' t).not.mpr (hkab ▸ htx)]
          · simp [C', h1, h2]
    · congr 1; ext e; rw [mem_blockColorEdges_iff, mem_blockColorEdges_iff]
      by_cases h1 : e = e₁
      · subst h1; simp [C', Ne.symm hkk', he₁_mem.2, hk'.symm]
      · by_cases h2 : e = e₂
        · subst h2; simp [C', h1, hk'.symm, he₂_mem.2, Ne.symm hkk']
        · simp [C', h1, h2]
  have hnice' : IsNice C' := ⟨htemp',
    by rw [hcard_nonred 1 (by decide) true]; exact hC.2.1,
    by rw [hcard_nonred 1 (by decide) false]; exact hC.2.2.1,
    by rw [hcard_nonred 2 (by decide) true]; exact hC.2.2.2.1,
    by rw [hcard_nonred 2 (by decide) false]; exact hC.2.2.2.2⟩
  have hred_t0 : #(blockColorEdges C' 0 t₀) = #(blockColorEdges C 0 t₀) - 1 := by
    have heq : blockColorEdges C' 0 t₀ = (blockColorEdges C 0 t₀).erase e₁ := by
      ext e; rw [mem_blockColorEdges_iff, mem_erase, mem_blockColorEdges_iff]
      by_cases h1 : e = e₁
      · subst h1; simp [C', hk0]
      · by_cases h2 : e = e₂
        · subst h2; simp [C', (hmem2 0 t₀).not.mpr (hb0 ▸ Bool.not_ne_self t₀), h1]
        · simp [C', h1, h2]
    rw [heq, Finset.card_erase_of_mem
      (mem_blockColorEdges_iff.mpr ⟨(hmem1 0 t₀).mpr ha0, he₁_mem.2⟩)]
  have hred_nt0 : #(blockColorEdges C' 0 (!t₀)) = #(blockColorEdges C 0 (!t₀)) + 1 := by
    have heq : blockColorEdges C' 0 (!t₀) = insert e₂ (blockColorEdges C 0 (!t₀)) := by
      ext e; rw [mem_blockColorEdges_iff, mem_insert, mem_blockColorEdges_iff]
      by_cases h1 : e = e₁
      · subst h1; simp [C', (hmem1 0 (!t₀)).not.mpr (ha0 ▸ (Bool.not_ne_self t₀).symm), hne]
      · by_cases h2 : e = e₂
        · subst h2; simp [C', h1, (hmem2 0 (!t₀)).mpr hb0]
        · simp [C', h1, h2]
    have hnot : e₂ ∉ blockColorEdges C 0 (!t₀) := by
      rw [mem_blockColorEdges_iff]; exact fun h ↦ hk0 (he₂_mem.2.symm.trans h.2)
    rw [heq, Finset.card_insert_of_notMem hnot]
  have hle_min := hmin C' hnice'
  dsimp only [maxRedEdges] at hle_min
  cases t₀ <;> simp_all <;> omega

/-! ### Main theorems (`lem:3ub`) -/

/-- For every `n ≥ 46`, there exists a `3`-edge-coloring of `K_n` such that every monochromatic
connected component contains at most `⌈C(n, 2) / 6⌉` edges. -/
theorem exists_three_coloring_component_le_ceil_sixth {n : ℕ} (hn : 46 ≤ n) :
    ∃ C : TopEdgeLabeling (Fin n) (Fin 3),
      ∀ (k : Fin 3) (c : (C.labelGraph k).ConnectedComponent),
        #c.toSimpleGraph.edgeFinset ≤ Nat.ceil ((Nat.choose n 2 : ℝ) / 6) := by
  classical
  obtain ⟨C₀, hC₀⟩ := exists_nice_coloring hn
  let niceSet : Finset (TopEdgeLabeling (Fin n) (Fin 3)) := Finset.univ.filter IsNice
  obtain ⟨C, hC_mem, hC_min⟩ :=
    niceSet.exists_min_image maxRedEdges ⟨C₀, mem_filter.mpr ⟨mem_univ _, hC₀⟩⟩
  have hC : IsNice C := (mem_filter.mp hC_mem).2
  have hmin : ∀ C' : TopEdgeLabeling (Fin n) (Fin 3), IsNice C' →
      maxRedEdges C ≤ maxRedEdges C' := fun C' hC' ↦ hC_min C' (mem_filter.mpr ⟨mem_univ _, hC'⟩)
  have hmax_le : maxRedEdges C ≤ targetCap n := by
    by_contra hgt_max
    have ht₀_ex : ∃ t₀ : Bool, targetCap n < #(blockColorEdges C 0 t₀) := by
      dsimp only [maxRedEdges] at hgt_max
      by_cases h : targetCap n < #(blockColorEdges C 0 true)
      · exact ⟨true, h⟩
      · exact ⟨false, by omega⟩
    obtain ⟨t₀, hgt⟩ := ht₀_ex
    have hsum := sum_blockColorEdges_eq_choose hC.1
    rw [Fin.sum_univ_three] at hsum
    have hlt : #(blockColorEdges C 0 (!t₀)) < targetCap n := by
      have h1t := hC.2.1; have h1f := hC.2.2.1; have h2t := hC.2.2.2.1; have h2f := hC.2.2.2.2
      have hch : Nat.choose n 2 ≤ 6 * targetCap n := by dsimp [targetCap]; omega
      cases t₀ <;> simp_all <;> omega
    set a₁ := (blockPair 0 t₀).1; set a₂ := (blockPair 0 t₀).2
    set b₁ := (blockPair 0 (!t₀)).1; set b₂ := (blockPair 0 (!t₀)).2
    have hred_ne : (partColorEdges C 0 a₁).Nonempty ∨ (partColorEdges C 0 a₂).Nonempty := by
      rw [card_blockColorEdges hC.1 0 t₀] at hgt
      have hcross := partSize_mul_le_targetCap hn (blockPair 0 t₀).1 (blockPair 0 t₀).2
      by_contra hnone; rw [not_or] at hnone
      have h1 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hnone.1)
      have h2 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hnone.2)
      dsimp only [a₁, a₂] at h1 h2; omega
    let quad : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
      if (partColorEdges C 0 a₁).Nonempty then (a₁, a₂, b₁, b₂) else (a₂, a₁, b₂, b₁)
    set A := quad.1; set A' := quad.2.1; set B := quad.2.2.1; set B' := quad.2.2.2
    have hA_ne : (partColorEdges C 0 A).Nonempty := by
      dsimp only [A, quad]; split_ifs with h
      · exact h
      · exact hred_ne.resolve_left h
    have hA0 : blockTag 0 A = t₀ := by dsimp [A, quad, a₁, a₂]; cases t₀ <;> split_ifs <;> decide
    have hA'0 : blockTag 0 A' = t₀ := by dsimp [A', quad, a₁, a₂]; cases t₀ <;> split_ifs <;> decide
    have hB0 : blockTag 0 B = !t₀ := by dsimp [B, quad, b₁, b₂]; cases t₀ <;> split_ifs <;> decide
    have hB'0 : blockTag 0 B' = !t₀ := by
      dsimp [B', quad, b₁, b₂]; cases t₀ <;> split_ifs <;> decide
    have hAB1 : blockTag 1 A = blockTag 1 B := by
      dsimp [A, B, quad, a₁, a₂, b₁, b₂]; cases t₀ <;> split_ifs <;> decide
    have hAB'2 : blockTag 2 A = blockTag 2 B' := by
      dsimp [A, B', quad, a₁, a₂, b₁, b₂]; cases t₀ <;> split_ifs <;> decide
    have hA'B2 : blockTag 2 A' = blockTag 2 B := by
      dsimp [A', B, quad, a₁, a₂, b₁, b₂]; cases t₀ <;> split_ifs <;> decide
    have hBB'_ne : B ≠ B' := by dsimp [B, B', quad, b₁, b₂]; cases t₀ <;> split_ifs <;> decide
    have hB1_empty : partColorEdges C 1 B = ∅ := by
      by_contra hne; exact not_exists_red_switch hC hmin hgt hlt (by decide : (1 : Fin 3) ≠ 0)
        hA0 hB0 hAB1 hA_ne (Finset.nonempty_iff_ne_empty.mpr hne)
    have hB'2_empty : partColorEdges C 2 B' = ∅ := by
      by_contra hne; exact not_exists_red_switch hC hmin hgt hlt (by decide : (2 : Fin 3) ≠ 0)
        hA0 hB'0 hAB'2 hA_ne (Finset.nonempty_iff_ne_empty.mpr hne)
    have hB2_ne : (partColorEdges C 2 B).Nonempty := by
      by_contra hnone; rw [Finset.not_nonempty_iff_eq_empty] at hnone
      have hfull : partColorEdges C 0 B = partEdges n B := by
        ext e; rw [mem_partColorEdges_iff]; refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, ?_⟩⟩
        have hc1 : C e ≠ 1 := fun hc ↦
          Finset.notMem_empty e (hB1_empty ▸ mem_partColorEdges_iff.mpr ⟨he, hc⟩)
        have hc2 : C e ≠ 2 := fun hc ↦
          Finset.notMem_empty e (hnone ▸ mem_partColorEdges_iff.mpr ⟨he, hc⟩)
        rcases (by omega : C e = 0 ∨ C e = 1 ∨ C e = 2) with h | h | h <;> simp_all
      have hcard_B : #(partColorEdges C 0 B) = Nat.choose (partSize n B) 2 := by
        rw [hfull, card_partEdges]
      have hlow : #(blockColorEdges C 0 (!t₀)) ≥
          partSize n B * partSize n B' + Nat.choose (partSize n B) 2 := by
        rw [card_blockColorEdges hC.1 0 (!t₀)]
        have hpair : (blockPair 0 (!t₀)).1 = B ∧ (blockPair 0 (!t₀)).2 = B' ∨
            (blockPair 0 (!t₀)).1 = B' ∧ (blockPair 0 (!t₀)).2 = B := by
          dsimp [B, B', quad, b₁, b₂]; cases t₀ <;> split_ifs <;> decide
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, hcard_B]; omega
        · rw [h1, h2, hcard_B, mul_comm]; omega
      have := targetCap_lt_partSize_mul_add_choose hn hBB'_ne; omega
    have hA'0_empty : partColorEdges C 0 A' = ∅ := by
      by_contra hne; exact not_exists_red_switch hC hmin hgt hlt (by decide : (2 : Fin 3) ≠ 0)
        hA'0 hB0 hA'B2 (Finset.nonempty_iff_ne_empty.mpr hne) hB2_ne
    have hsub : ∀ (k : Fin 3) (X : Fin 4), partColorEdges C k X = ∅ →
        ((blockPair k (blockTag k A)).1 = A ∧ (blockPair k (blockTag k A)).2 = X ∨
         (blockPair k (blockTag k A)).1 = X ∧ (blockPair k (blockTag k A)).2 = A) →
        blockColorEdges C k (blockTag k A) ⊆ incidentEdges n A := by
      intro k X hX_empty hpair e he
      rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ u v =>
      rw [mem_blockColorEdges_iff, mem_blockEdges_mk] at he; rw [mem_incidentEdges_mk]
      have hpu := (blockTag_eq_iff_mem_blockPair k (blockTag k A) _).mp he.1.1
      have hpv := (blockTag_eq_iff_mem_blockPair k (blockTag k A) _).mp he.1.2
      by_contra hnot; rw [not_or] at hnot
      have hpX : ∀ w, (partOf n w = (blockPair k (blockTag k A)).1 ∨
          partOf n w = (blockPair k (blockTag k A)).2) → partOf n w ≠ A → partOf n w = X := by
        intro w hw hwa; rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hw.elim (fun h ↦ absurd (h.trans h1) hwa) (·.trans h2)
        · exact hw.elim (·.trans h1) (fun h ↦ absurd (h.trans h2) hwa)
      exact Finset.notMem_empty _ (hX_empty ▸ mem_partColorEdges_iff.mpr
        ⟨mem_partEdges_mk.mpr ⟨hpX u hpu hnot.1, hpX v hpv hnot.2⟩, he.2⟩)
    have hS0 : blockColorEdges C 0 t₀ ⊆ incidentEdges n A := by
      rw [← hA0]; refine hsub 0 A' hA'0_empty ?_
      dsimp [A, A', quad, a₁, a₂]; cases t₀ <;> split_ifs <;> decide
    have hS1 : blockColorEdges C 1 (blockTag 1 A) ⊆ incidentEdges n A := by
      refine hsub 1 B hB1_empty ?_
      dsimp [A, B, quad, a₁, a₂, b₁, b₂]; cases t₀ <;> split_ifs <;> decide
    have hS2 : blockColorEdges C 2 (blockTag 2 A) ⊆ incidentEdges n A := by
      refine hsub 2 B' hB'2_empty ?_
      dsimp [A, B', quad, a₁, a₂, b₁, b₂]; cases t₀ <;> split_ifs <;> decide
    have hdisj_bc : ∀ {k₁ k₂ : Fin 3} {t₁ t₂ : Bool}, k₁ ≠ k₂ →
        Disjoint (blockColorEdges C k₁ t₁) (blockColorEdges C k₂ t₂) := fun hne ↦ by
      rw [Finset.disjoint_left]; intro e h1 h2; rw [mem_blockColorEdges_iff] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hcard_le := (Finset.card_le_card
      (Finset.union_subset (Finset.union_subset hS0 hS1) hS2)).trans_eq (card_incidentEdges n A)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hdisj_bc (by decide), hdisj_bc (by decide)⟩),
      Finset.card_union_of_disjoint (hdisj_bc (by decide))] at hcard_le
    have hc1 : #(blockColorEdges C 1 (blockTag 1 A)) = targetCap n := by
      cases blockTag 1 A <;> [exact hC.2.2.1; exact hC.2.1]
    have hc2 : #(blockColorEdges C 2 (blockTag 2 A)) = targetCap n := by
      cases blockTag 2 A <;> [exact hC.2.2.2.2; exact hC.2.2.2.1]
    have hlt_inc := choose_add_mul_sub_lt_three_targetCap hn A
    rw [hc1, hc2] at hcard_le; omega
  refine ⟨C, fun k c ↦ ?_⟩
  obtain ⟨t, ht⟩ := card_connectedComponent_le_blockColorEdges hC.1 k c
  rw [nat_ceil_div_six]; refine ht.trans ?_; change #(blockColorEdges C k t) ≤ targetCap n
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
  · dsimp only [maxRedEdges] at hmax_le; cases t <;> omega
  · cases t <;> [exact hC.2.2.1.le; exact hC.2.1.le]
  · cases t <;> [exact hC.2.2.2.2.le; exact hC.2.2.2.1.le]

/-- Extremal `maxMonoCompEdges` upper bound for three colors: for every `n ≥ 46`,
`maxMonoCompEdges n 3 ≤ ⌈C(n, 2) / 6⌉`. -/
theorem maxMonoCompEdges_three_le_ceil_sixth {n : ℕ} (hn : 46 ≤ n) :
    maxMonoCompEdges n 3 ≤ Nat.ceil ((Nat.choose n 2 : ℝ) / 6) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let _ : Nonempty (Fin 3) := ⟨0⟩
  obtain ⟨C, hC⟩ := exists_three_coloring_component_le_ceil_sixth hn
  refine (maxMonoCompEdges_le_iff (n := n) (k := 3) (by decide)).mpr ⟨C, ?_⟩
  rw [maxCompEdges_le_iff]; intro k c; rw [← card_edgeFinset_toSimpleGraph_eq_ncard]; exact hC k c

/-- Sharp three-color extremal equality for `n ≥ 46`: `maxMonoCompEdges n 3 = ⌈C(n, 2) / 6⌉`. -/
theorem maxMonoCompEdges_three_eq_ceil_sixth {n : ℕ} (hn : 46 ≤ n) :
    maxMonoCompEdges n 3 = Nat.ceil ((Nat.choose n 2 : ℝ) / 6) :=
  le_antisymm (maxMonoCompEdges_three_le_ceil_sixth hn) (ceil_sixth_le_maxMonoCompEdges_three n)

/-- Every `3`-coloring of the edges of `K_n` contains a monochromatic connected component with at
least `⌈C(n, 2) / 6⌉` edges (`maxMonoCompEdges n 3 ≥ ⌈C(n, 2) / 6⌉`), and for sufficiently large
`n` (specifically all `n ≥ 46`), equality `maxMonoCompEdges n 3 = ⌈C(n, 2) / 6⌉` holds. -/
theorem three_coloring_sharp_bound :
    (∀ n : ℕ, Nat.ceil ((Nat.choose n 2 : ℝ) / 6) ≤ maxMonoCompEdges n 3) ∧
      ∃ N₀ : ℕ, ∀ n ≥ N₀, maxMonoCompEdges n 3 = Nat.ceil ((Nat.choose n 2 : ℝ) / 6) :=
  ⟨ceil_sixth_le_maxMonoCompEdges_three, 46, fun _ hn ↦ maxMonoCompEdges_three_eq_ceil_sixth hn⟩

/-! ### Explicit `n = 46` boundary witness check -/

/-- Exact value of the upper bound at the boundary `n = 46`: `⌈C(46, 2) / 6⌉ = 173`. -/
theorem nat_ceil_choose_46_div_six : Nat.ceil ((Nat.choose 46 2 : ℝ) / 6) = 173 := by
  rw [nat_ceil_div_six]; decide

/-- Exact extremal value at the boundary `n = 46`: `M(46, 3) = 173`. -/
theorem maxMonoCompEdges_46_3_eq : maxMonoCompEdges 46 3 = 173 := by
  rw [maxMonoCompEdges_three_eq_ceil_sixth (by decide), nat_ceil_choose_46_div_six]

private def partColor46 (a : Fin 4) (i j : ℕ) : Fin 3 :=
  let idx := max i j * (max i j - 1) / 2 + min i j
  if a = 0 then if idx < 41 then 1 else if idx < 51 then 2 else 0
  else if a = 1 then if idx < 41 then 1 else if idx < 52 then 2 else 0
  else if a = 2 then if idx < 30 then 2 else 0
  else if idx < 31 then 2 else 0

private lemma partColor46_comm (a : Fin 4) (i j : ℕ) :
    partColor46 a j i = partColor46 a i j := by
  dsimp only [partColor46]; rw [min_comm j i, max_comm j i]

/-- Explicit `3`-edge-coloring witness at `n = 46` on a balanced 4-partition after switching `21`
red edges from `V₁ ∪ V₂` (`10` in `V₁`, `11` in `V₂`) with blue edges in `V₃ ∪ V₄` (`11` in `V₃`,
`10` in `V₄`), giving exact monochromatic component edge counts `173, 173, 173, 173, 173, 170`. -/
theorem exists_explicit_three_coloring_46_witness :
    let colorFun : Fin 46 → Fin 46 → Fin 3 := fun u v ↦
      let a : Fin 4 := ⟨u.1 % 4, Nat.mod_lt _ (by decide)⟩
      let b : Fin 4 := ⟨v.1 % 4, Nat.mod_lt _ (by decide)⟩
      let idx := max (u.1 / 4) (v.1 / 4) * (max (u.1 / 4) (v.1 / 4) - 1) / 2 +
        min (u.1 / 4) (v.1 / 4)
      if a ≠ b then
        if decide (a.1 < 2) = decide (b.1 < 2) then 0
        else if decide (a.1 % 2 = 0) = decide (b.1 % 2 = 0) then 1 else 2
      else if a = 0 then if idx < 41 then 1 else if idx < 51 then 2 else 0
      else if a = 1 then if idx < 41 then 1 else if idx < 52 then 2 else 0
      else if a = 2 then if idx < 30 then 2 else 0
      else if idx < 31 then 2 else 0
    ∃ C : TopEdgeLabeling (Fin 46) (Fin 3),
      (∀ (u v : Fin 46) (h : u ≠ v), C.get u v h = colorFun u v) ∧
      ∀ (k : Fin 3) (c : (C.labelGraph k).ConnectedComponent),
        #c.toSimpleGraph.edgeFinset ≤ 173 := by
  dsimp only
  let colorFun : Fin 46 → Fin 46 → Fin 3 := fun u v ↦
    if partOf 46 u ≠ partOf 46 v then crossColor (partOf 46 u) (partOf 46 v)
    else partColor46 (partOf 46 u) (u.1 / 4) (v.1 / 4)
  have hsymm : ∀ u v : Fin 46, colorFun v u = colorFun u v := fun u v ↦ by
    dsimp only [colorFun]
    by_cases hab : partOf 46 v = partOf 46 u
    · simp only [hab, ne_eq, not_true_eq_false, ↓reduceIte, partColor46_comm]
    · simp only [hab, Ne.symm hab, ne_eq, not_false_eq_true, ↓reduceIte, crossColor_symm]
  let C : TopEdgeLabeling (Fin 46) (Fin 3) :=
    EdgeLabeling.mk (fun u v _ ↦ colorFun u v) (fun u v _ ↦ hsymm u v)
  have hget : ∀ (u v : Fin 46) (h : (⊤ : SimpleGraph (Fin 46)).Adj u v),
      C.get u v h = colorFun u v := fun _ _ _ ↦ rfl
  have htemp : IsTemplateColoring C := fun u v huv hpart ↦ by
    rw [hget u v huv]; simp [colorFun, hpart]
  have hcount : ∀ (a : Fin 4) (k : Fin 3), #(partColorEdges C k a) =
      #(Finset.univ.filter (fun p : Fin (partSize 46 a) × Fin (partSize 46 a) ↦
        p.1.1 < p.2.1 ∧ partColor46 a p.1.1 p.2.1 = k)) := fun a k ↦ by
    have ha_val : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3 := by omega
    have ha_bound : ∀ x : Fin (partSize 46 a), 4 * x.1 + a.1 < 46 := fun x ↦ by
      have hx := x.2; rcases ha_val with h | h | h | h <;> simp [partSize, h] at hx <;> omega
    let S := Finset.univ.filter (fun p : Fin (partSize 46 a) × Fin (partSize 46 a) ↦
      p.1.1 < p.2.1 ∧ partColor46 a p.1.1 p.2.1 = k)
    have h_edge : ∀ p ∈ S,
        s(⟨4 * p.1.1 + a.1, ha_bound p.1⟩, ⟨4 * p.2.1 + a.1, ha_bound p.2⟩) ∈ Edge 46 :=
      fun p hp ↦ by
        simp only [S, mem_filter, mem_univ, true_and] at hp
        exact fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega
    change #(partColorEdges C k a) = #S
    symm
    refine Finset.card_bij
      (fun p hp ↦ ⟨s(⟨4 * p.1.1 + a.1, ha_bound p.1⟩, ⟨4 * p.2.1 + a.1, ha_bound p.2⟩),
        h_edge p hp⟩)
      (fun p hp ↦ by
        simp only [S, mem_filter, mem_univ, true_and] at hp
        rw [mem_partColorEdges_iff, mem_partEdges_mk]
        have hp1 : partOf 46 ⟨4 * p.1.1 + a.1, ha_bound p.1⟩ = a := by ext; simp [partOf]
        have hp2 : partOf 46 ⟨4 * p.2.1 + a.1, ha_bound p.2⟩ = a := by ext; simp [partOf]
        refine ⟨⟨hp1, hp2⟩, ?_⟩
        change colorFun ⟨4 * p.1.1 + a.1, ha_bound p.1⟩ ⟨4 * p.2.1 + a.1, ha_bound p.2⟩ = k
        dsimp only [colorFun]; rw [hp1, hp2]
        simp [hp.2, show (4 * p.1.1 + a.1) / 4 = p.1.1 by omega,
          show (4 * p.2.1 + a.1) / 4 = p.2.1 by omega])
      (fun p₁ hp₁ p₂ hp₂ heq ↦ by
        simp only [S, mem_filter, mem_univ, true_and] at hp₁ hp₂
        rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
          dsimp at hv1 hv2; ext <;> omega
        · have hv1 := congrArg Fin.val h1; have hv2 := congrArg Fin.val h2
          dsimp at hv1 hv2; omega)
      (fun e he ↦ by
        rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ u v =>
        rw [mem_partColorEdges_iff, mem_partEdges_mk] at he
        obtain ⟨⟨hu, hv⟩, hcol⟩ := he
        have hu_mod : u.1 % 4 = a.1 := congrArg Fin.val hu
        have hv_mod : v.1 % 4 = a.1 := congrArg Fin.val hv
        have hu_div := Nat.div_add_mod u.1 4; have hv_div := Nat.div_add_mod v.1 4
        have hu_lt : u.1 / 4 < partSize 46 a := by
          have := u.2; rcases ha_val with h | h | h | h <;> simp [partSize, h] <;> omega
        have hv_lt : v.1 / 4 < partSize 46 a := by
          have := v.2; rcases ha_val with h | h | h | h <;> simp [partSize, h] <;> omega
        have huv_ne : u.1 ≠ v.1 := fun h ↦ he' (Fin.ext h)
        have hdiv_ne : u.1 / 4 ≠ v.1 / 4 := by omega
        change C.get u v (show u ≠ v from he') = k at hcol
        rw [hget] at hcol; dsimp only [colorFun] at hcol; rw [hu, hv] at hcol
        simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hcol
        rcases lt_or_gt_of_ne hdiv_ne with hlt | hgt
        · refine ⟨(⟨u.1 / 4, hu_lt⟩, ⟨v.1 / 4, hv_lt⟩), by simp [S, hlt, hcol], Subtype.ext ?_⟩
          dsimp only; congr 1 <;> ext <;> dsimp only <;> omega
        · refine ⟨(⟨v.1 / 4, hv_lt⟩, ⟨u.1 / 4, hu_lt⟩), by simp [S, hgt, partColor46_comm, hcol],
            Subtype.ext ?_⟩
          dsimp only; rw [Sym2.eq_swap]; congr 1 <;> ext <;> dsimp only <;> omega)
  refine ⟨C, fun u v h ↦ by rw [hget u v h]; rfl, fun k c ↦ ?_⟩
  obtain ⟨t, ht⟩ := card_connectedComponent_le_blockColorEdges htemp k c
  refine ht.trans ?_; rw [card_blockColorEdges htemp k t]
  fin_cases k <;> cases t <;> simp only [blockPair, hcount] <;> decide

/-! ### Sharp threshold extension down to `n ≥ 11` (`n ≠ 13, 17`) and `n ≥ 18` -/

private def mkQuad (x₀ x₁ x₂ x₃ : ℕ × ℕ) : Fin 4 → ℕ × ℕ
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | 3 => x₃

private def smallSplit : ℕ → Fin 4 → ℕ × ℕ
  | 11 => mkQuad (0, 2) (2, 1) (0, 0) (0, 0)
  | 12 => mkQuad (0, 1) (1, 2) (2, 0) (1, 1)
  | 14 => mkQuad (2, 4) (2, 4) (0, 0) (0, 0)
  | 15 => mkQuad (0, 4) (4, 2) (0, 0) (1, 2)
  | 16 => mkQuad (0, 2) (2, 4) (4, 0) (2, 2)
  | 18 => mkQuad (3, 6) (4, 6) (0, 0) (2, 0)
  | 19 => mkQuad (0, 6) (6, 4) (1, 0) (3, 3)
  | 20 => mkQuad (0, 3) (3, 7) (5, 0) (4, 4)
  | 21 => mkQuad (5, 5) (0, 10) (0, 0) (10, 0)
  | 22 => mkQuad (3, 9) (6, 9) (3, 0) (3, 0)
  | 23 => mkQuad (0, 8) (8, 7) (2, 0) (5, 5)
  | 24 => mkQuad (0, 5) (5, 10) (10, 0) (5, 5)
  | 25 => mkQuad (5, 8) (1, 14) (3, 0) (13, 0)
  | 26 => mkQuad (2, 13) (8, 13) (6, 0) (5, 0)
  | 27 => mkQuad (0, 11) (11, 10) (7, 0) (6, 6)
  | 28 => mkQuad (0, 7) (7, 14) (14, 0) (7, 7)
  | 29 => mkQuad (4, 12) (2, 19) (6, 0) (17, 0)
  | 30 => mkQuad (2, 17) (11, 17) (12, 0) (6, 0)
  | 31 => mkQuad (0, 14) (14, 14) (11, 0) (8, 8)
  | 32 => mkQuad (0, 9) (9, 19) (17, 0) (10, 10)
  | 33 => mkQuad (4, 16) (4, 24) (12, 0) (20, 0)
  | 34 => mkQuad (1, 22) (14, 22) (18, 0) (8, 0)
  | 35 => mkQuad (0, 17) (17, 19) (14, 0) (11, 11)
  | 36 => mkQuad (0, 12) (12, 24) (24, 0) (12, 12)
  | 37 => mkQuad (3, 21) (6, 30) (18, 0) (24, 0)
  | 38 => mkQuad (0, 27) (17, 28) (23, 0) (11, 1)
  | 39 => mkQuad (0, 21) (21, 24) (21, 0) (13, 13)
  | 40 => mkQuad (0, 15) (15, 30) (30, 0) (15, 15)
  | 41 => mkQuad (1, 27) (8, 37) (24, 0) (29, 0)
  | 42 => mkQuad (0, 32) (21, 34) (31, 0) (13, 2)
  | 43 => mkQuad (0, 25) (25, 30) (27, 0) (16, 16)
  | 44 => mkQuad (0, 18) (18, 37) (35, 0) (19, 19)
  | 45 => mkQuad (0, 33) (11, 44) (33, 0) (33, 0)
  | _ => mkQuad (0, 0) (0, 0) (0, 0) (0, 0)

private def IsValidSplit (n : ℕ) (gb : Fin 4 → ℕ × ℕ) : Prop :=
  (∀ a : Fin 4, (gb a).1 + (gb a).2 ≤ Nat.choose (partSize n a) 2) ∧
  Nat.choose (partSize n 0) 2 - (gb 0).1 - (gb 0).2 +
    (Nat.choose (partSize n 1) 2 - (gb 1).1 - (gb 1).2) +
    partSize n 0 * partSize n 1 ≤ targetCap n ∧
  Nat.choose (partSize n 2) 2 - (gb 2).1 - (gb 2).2 +
    (Nat.choose (partSize n 3) 2 - (gb 3).1 - (gb 3).2) +
    partSize n 2 * partSize n 3 ≤ targetCap n ∧
  (gb 0).1 + (gb 2).1 + partSize n 0 * partSize n 2 ≤ targetCap n ∧
  (gb 1).1 + (gb 3).1 + partSize n 1 * partSize n 3 ≤ targetCap n ∧
  (gb 0).2 + (gb 3).2 + partSize n 0 * partSize n 3 ≤ targetCap n ∧
  (gb 1).2 + (gb 2).2 + partSize n 1 * partSize n 2 ≤ targetCap n

private lemma smallSplit_valid :
    ∀ m : Fin 46, 11 ≤ m.1 → m.1 ≠ 13 → m.1 ≠ 17 → IsValidSplit m.1 (smallSplit m.1) := by
  dsimp only [IsValidSplit]; decide

private lemma exists_coloring_of_isValidSplit {n : ℕ} {gb : Fin 4 → ℕ × ℕ}
    (hv : IsValidSplit n gb) :
    ∃ C : TopEdgeLabeling (Fin n) (Fin 3),
      ∀ (k : Fin 3) (c : (C.labelGraph k).ConnectedComponent),
        #c.toSimpleGraph.edgeFinset ≤ Nat.ceil ((Nat.choose n 2 : ℝ) / 6) := by
  classical
  obtain ⟨hsum, hr0, hr1, hg0, hg1, hb0, hb1⟩ := hv
  have hG_ex : ∀ a : Fin 4, ∃ G : Finset (Edge n), G ⊆ partEdges n a ∧ #G = (gb a).1 := fun a ↦
    Finset.exists_subset_card_eq
      (by rw [card_partEdges]; exact le_trans (Nat.le_add_right _ _) (hsum a))
  choose G hG_sub hG_card using hG_ex
  have hB_ex : ∀ a : Fin 4, ∃ B : Finset (Edge n), B ⊆ partEdges n a \ G a ∧ #B = (gb a).2 :=
    fun a ↦ Finset.exists_subset_card_eq (by
      rw [card_sdiff_of_subset (hG_sub a), card_partEdges, hG_card]; have := hsum a; omega)
  choose B hB_sub hB_card using hB_ex
  let C : TopEdgeLabeling (Fin n) (Fin 3) := fun e ↦
    Sym2.lift ⟨fun u v ↦ if partOf n u ≠ partOf n v then crossColor (partOf n u) (partOf n v)
      else if e ∈ G (partOf n u) then 1 else if e ∈ B (partOf n u) then 2 else 0,
      fun u v ↦ by
        by_cases h : partOf n u = partOf n v
        · simp only [ne_eq, h, not_true_eq_false, ↓reduceIte]
        · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte, Ne.symm h, crossColor_symm]⟩ e.1
  have htemp : IsTemplateColoring C := fun u v huv hpart ↦ by
    change C ⟨s(u, v), huv⟩ = crossColor (partOf n u) (partOf n v); dsimp only [C]; simp [hpart]
  have he_val : ∀ (a : Fin 4) {e : Edge n}, e ∈ partEdges n a →
      C e = if e ∈ G a then 1 else if e ∈ B a then 2 else 0 := fun a {e} he ↦ by
    rcases e with ⟨e', he'⟩; induction e' using Sym2.ind with | _ u v =>
    obtain ⟨hu, hv⟩ := mem_partEdges_mk.mp he; dsimp only [C]; simp [hu, hv]
  have hdisjGB : ∀ a : Fin 4, ∀ {e}, e ∈ B a → e ∉ G a :=
    fun a {e} heB ↦ (mem_sdiff.mp (hB_sub a heB)).2
  have hB_part : ∀ a : Fin 4, B a ⊆ partEdges n a :=
    fun a e he ↦ (mem_sdiff.mp (hB_sub a he)).1
  have hpc1 : ∀ a : Fin 4, partColorEdges C 1 a = G a := fun a ↦ by
    ext e; rw [mem_partColorEdges_iff]; refine ⟨fun ⟨he, hc⟩ ↦ ?_, fun he ↦ ⟨hG_sub a he, ?_⟩⟩
    · rw [he_val a he] at hc; by_cases hg : e ∈ G a
      · exact hg
      · by_cases hb : e ∈ B a <;> simp [hg, hb] at hc
    · rw [he_val a (hG_sub a he)]; simp [he]
  have hpc2 : ∀ a : Fin 4, partColorEdges C 2 a = B a := fun a ↦ by
    ext e; rw [mem_partColorEdges_iff]; refine ⟨fun ⟨he, hc⟩ ↦ ?_, fun he ↦ ⟨hB_part a he, ?_⟩⟩
    · rw [he_val a he] at hc; by_cases hg : e ∈ G a
      · simp [hg] at hc
      · by_cases hb : e ∈ B a <;> simp [hg, hb] at hc; exact hb
    · rw [he_val a (hB_part a he)]; simp [he, hdisjGB a he]
  have hpc0 : ∀ a : Fin 4, #(partColorEdges C 0 a) =
      Nat.choose (partSize n a) 2 - (gb a).1 - (gb a).2 := fun a ↦ by
    have heq : partColorEdges C 0 a = (partEdges n a \ G a) \ B a := by
      ext e; simp only [mem_partColorEdges_iff, mem_sdiff]
      refine ⟨fun ⟨he, hc⟩ ↦ ⟨⟨he, fun hg ↦ ?_⟩, fun hb ↦ ?_⟩, fun ⟨⟨he, hng⟩, hnb⟩ ↦ ⟨he, ?_⟩⟩
      · simp [he_val a he, hg] at hc
      · simp [he_val a he, hdisjGB a hb, hb] at hc
      · simp [he_val a he, hng, hnb]
    rw [heq, card_sdiff_of_subset (hB_sub a), card_sdiff_of_subset (hG_sub a), card_partEdges,
      hG_card, hB_card]
  refine ⟨C, fun k c ↦ ?_⟩
  obtain ⟨t, ht⟩ := card_connectedComponent_le_blockColorEdges htemp k c
  rw [nat_ceil_div_six]; refine ht.trans ?_
  change #(blockColorEdges C k t) ≤ targetCap n
  rw [card_blockColorEdges htemp k t]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> cases t
  · change #(partColorEdges C 0 2) + #(partColorEdges C 0 3) + partSize n 2 * partSize n 3 ≤ _
    rw [hpc0, hpc0]; exact hr1
  · change #(partColorEdges C 0 0) + #(partColorEdges C 0 1) + partSize n 0 * partSize n 1 ≤ _
    rw [hpc0, hpc0]; exact hr0
  · change #(partColorEdges C 1 1) + #(partColorEdges C 1 3) + partSize n 1 * partSize n 3 ≤ _
    rw [hpc1, hpc1, hG_card, hG_card]; exact hg1
  · change #(partColorEdges C 1 0) + #(partColorEdges C 1 2) + partSize n 0 * partSize n 2 ≤ _
    rw [hpc1, hpc1, hG_card, hG_card]; exact hg0
  · change #(partColorEdges C 2 1) + #(partColorEdges C 2 2) + partSize n 1 * partSize n 2 ≤ _
    rw [hpc2, hpc2, hB_card, hB_card]; exact hb1
  · change #(partColorEdges C 2 0) + #(partColorEdges C 2 3) + partSize n 0 * partSize n 3 ≤ _
    rw [hpc2, hpc2, hB_card, hB_card]; exact hb0

/-- Strengthened three-color upper bound down to `n ≥ 11` (`n ≠ 13, 17`): for every `n ≥ 11` with
`n ≠ 13` and `n ≠ 17`, there exists a `3`-edge-coloring of `K_n` whose every monochromatic
connected component has at most `⌈C(n, 2) / 6⌉` edges. -/
theorem exists_three_coloring_component_le_ceil_sixth_of_ge_eleven
    {n : ℕ} (hn : 11 ≤ n) (h13 : n ≠ 13) (h17 : n ≠ 17) :
    ∃ C : TopEdgeLabeling (Fin n) (Fin 3),
      ∀ (k : Fin 3) (c : (C.labelGraph k).ConnectedComponent),
        #c.toSimpleGraph.edgeFinset ≤ Nat.ceil ((Nat.choose n 2 : ℝ) / 6) := by
  by_cases h46 : 46 ≤ n
  · exact exists_three_coloring_component_le_ceil_sixth h46
  · exact exists_coloring_of_isValidSplit (smallSplit_valid ⟨n, by omega⟩ hn h13 h17)

/-- Extremal upper bound `maxMonoCompEdges n 3 ≤ ⌈C(n, 2) / 6⌉` for all `n ≥ 11` with
`n ≠ 13, 17`. -/
theorem maxMonoCompEdges_three_le_ceil_sixth_of_ge_eleven
    {n : ℕ} (hn : 11 ≤ n) (h13 : n ≠ 13) (h17 : n ≠ 17) :
    maxMonoCompEdges n 3 ≤ Nat.ceil ((Nat.choose n 2 : ℝ) / 6) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let _ : Nonempty (Fin 3) := ⟨0⟩
  obtain ⟨C, hC⟩ := exists_three_coloring_component_le_ceil_sixth_of_ge_eleven hn h13 h17
  refine (maxMonoCompEdges_le_iff (n := n) (k := 3) (by decide)).mpr ⟨C, ?_⟩
  rw [maxCompEdges_le_iff]; intro k c; rw [← card_edgeFinset_toSimpleGraph_eq_ncard]; exact hC k c

/-- Sharp three-color extremal equality `M(n, 3) = ⌈C(n, 2) / 6⌉` for all `n ≥ 11` except
`n = 13, 17`. -/
theorem maxMonoCompEdges_three_eq_ceil_sixth_of_ge_eleven
    {n : ℕ} (hn : 11 ≤ n) (h13 : n ≠ 13) (h17 : n ≠ 17) :
    maxMonoCompEdges n 3 = Nat.ceil ((Nat.choose n 2 : ℝ) / 6) :=
  le_antisymm (maxMonoCompEdges_three_le_ceil_sixth_of_ge_eleven hn h13 h17)
    (ceil_sixth_le_maxMonoCompEdges_three n)

/-- Sharp three-color extremal equality `M(n, 3) = ⌈C(n, 2) / 6⌉` for all `n ≥ 18`. -/
theorem maxMonoCompEdges_three_eq_ceil_sixth_of_ge_eighteen {n : ℕ} (hn : 18 ≤ n) :
    maxMonoCompEdges n 3 = Nat.ceil ((Nat.choose n 2 : ℝ) / 6) :=
  maxMonoCompEdges_three_eq_ceil_sixth_of_ge_eleven (by omega) (by omega) (by omega)

end Papers.arxiv_2111_13342
