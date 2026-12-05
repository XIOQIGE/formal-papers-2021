module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven R. Lippold, Mihai D. Staic, Alin
   Stancu, "Edge partitions of the complete graph and a determinant like function",
   arXiv:2102.09422, https://arxiv.org/abs/2102.09422, DOI:
   https://doi.org/10.1007/s00605-022-01721-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2102_09422.EdgePartitions
public import Papers.arxiv_2102_09422.SixVerticesTablesProofs
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases

/-!
# Classification of Six-Vertex Five-Edge Cycle-Free Graphs and K₆ Bitmask Bridges

Equivalences between 15-bit `K6Tables` masks, `SimpleGraph (Fin 6)`, `S_6 × S_3` permutation
codes, and `HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3`, together with the classification
of 6-vertex, 5-edge cycle-free simple graphs into `I_6, Y_6, E_6, H_6, C_6, S_6`, the degree-3
obstruction excluding `C_6` and `S_6` from homogeneous cycle-free 3-partitions of `K_6`, and
canonical tree automorphism groups and orbit sizes, proved under standard Lean axioms.

## Source correspondence
- Section 1.2, Lemma 1.12 (`lemma5E`, `main.tex` lines 504–596, Figure 4 `fig0`): `graphI6`..`S6`,
  `treeGraph6`, `treeGraph6_isTree`, `treeGraph6_noniso`, `isAcyclic_six_verts_five_edges_iso`.
- Section 4 (`main.tex` lines 1660–1672) and Appendix A (`main.tex` lines 2214–2225):
  `HomCycleFreePartition.degree_comp_le_three`, `HomCycleFreePartition.exists_canonMask_perm`,
  `canonAut_mem_iff`, `card_orbit_canonMask`, `homCycleFreeK6EquivValidMasks`.
-/

public section

namespace Papers.arxiv_2102_09422

open SimpleGraph Finset

section MaskGraphBridge

/-- The simple graph on `Fin 6` decoded from the lower 15 bits of `m : Nat`. -/
def graphOfMask (m : Nat) : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ (m / 2 ^ K6Tables.pairEdgeIdx u v) % 2 = 1
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, K6Tables.pairEdgeIdx_symm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelGraphOfMaskAdj (m : Nat) : DecidableRel (graphOfMask m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (m / 2 ^ K6Tables.pairEdgeIdx u v) % 2 = 1))

@[simp] theorem graphOfMask_adj (m : Nat) (u v : Fin 6) :
    (graphOfMask m).Adj u v ↔ u ≠ v ∧ (m / 2 ^ K6Tables.pairEdgeIdx u v) % 2 = 1 := by rfl

/-- Encode a simple graph on `Fin 6` as its 15-bit upper-triangular adjacency mask. -/
def maskOfGraph (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] : Nat :=
  ∑ k : Fin 15, if G.Adj (K6Tables.edgePair k).1 (K6Tables.edgePair k).2 then 2 ^ k.1 else 0

theorem maskOfGraph_def (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] : maskOfGraph G =
    ∑ k : Fin 15, if G.Adj (K6Tables.edgePair k).1 (K6Tables.edgePair k).2 then 2 ^ k.1 else 0 :=
  by rfl

theorem maskOfGraph_congr (G : SimpleGraph (Fin 6)) (inst₁ inst₂ : DecidableRel G.Adj) :
    @maskOfGraph G inst₁ = @maskOfGraph G inst₂ := by
  simp only [maskOfGraph_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases h : G.Adj (K6Tables.edgePair k).1 (K6Tables.edgePair k).2 <;> simp [h]

private lemma maskOfGraph_eq_of_eq {G₁ G₂ : SimpleGraph (Fin 6)} [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] (h : G₁ = G₂) : maskOfGraph G₁ = maskOfGraph G₂ := by
  subst h; exact maskOfGraph_congr _ _ _

private lemma fin_bit_sum_lt : ∀ (n : ℕ) (b : Fin n → Bool),
    (∑ k : Fin n, if b k = true then 2 ^ k.1 else 0) < 2 ^ n
  | 0, _ => by simp
  | n + 1, b => by
    rw [Fin.sum_univ_castSucc]; have := fin_bit_sum_lt n (fun i ↦ b i.castSucc)
    simp only [Fin.val_castSucc, Fin.val_last]; split_ifs <;> omega

private lemma fin_bit_sum_div_mod : ∀ (n : ℕ) (b : Fin n → Bool) (j : Fin n),
    ((∑ k : Fin n, if b k = true then 2 ^ k.1 else 0) / 2 ^ j.1) % 2 = if b j = true then 1 else 0
  | 0, _, j => j.elim0
  | n + 1, b, j => by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    let A := ∑ i : Fin n, if b i.castSucc = true then 2 ^ i.1 else 0
    have hdiv0 : A / 2 ^ n = 0 := Nat.div_eq_of_lt (fin_bit_sum_lt n (fun i ↦ b i.castSucc))
    change ((A + if b (Fin.last n) = true then 2 ^ n else 0) / 2 ^ j.1) % 2 = _
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.val_last]; by_cases hl : b (Fin.last n) = true
      · simp only [hl, ↓reduceIte]; rw [Nat.add_div_right A (by positivity), hdiv0]
      · simp only [hl, Bool.false_eq_true, ↓reduceIte, add_zero, hdiv0, Nat.zero_mod]
    · have hpow : 2 ^ n = 2 ^ i.1 * (2 * 2 ^ (n - 1 - i.1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have ih := fin_bit_sum_div_mod n (fun k ↦ b k.castSucc) i; simp only [Fin.val_castSucc]
      by_cases hl : b (Fin.last n) = true
      · simp only [hl, ↓reduceIte]
        rw [hpow, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]; exact ih
      · simp only [hl, Bool.false_eq_true, ↓reduceIte, add_zero]; exact ih

private lemma fin_bit_sum_of_nat : ∀ (n m : ℕ),
    (∑ k : Fin n, if (m / 2 ^ k.1) % 2 = 1 then 2 ^ k.1 else 0) = m % 2 ^ n
  | 0, _ => by simp [Nat.mod_one]
  | n + 1, m => by
    rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]
    rw [fin_bit_sum_of_nat n m, Nat.mod_pow_succ]
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ n) with hb | hb <;> simp [hb]

private lemma pairEdgeIdx_lt_iff : ∀ u v : Fin 6, K6Tables.pairEdgeIdx u v < 15 ↔ u ≠ v := by decide
private lemma edgePair_ne : ∀ k : Fin 15, (K6Tables.edgePair k).1 ≠ (K6Tables.edgePair k).2 := by
  decide
private lemma edgePair_pairEdgeIdx : ∀ (u v : Fin 6) (h : u ≠ v),
    K6Tables.edgePair ⟨K6Tables.pairEdgeIdx u v, (pairEdgeIdx_lt_iff u v).mpr h⟩ = (u, v) ∨
      K6Tables.edgePair ⟨K6Tables.pairEdgeIdx u v, (pairEdgeIdx_lt_iff u v).mpr h⟩ = (v, u) := by
  decide

theorem maskOfGraph_lt (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] : maskOfGraph G < 32768 := by
  simpa [maskOfGraph_def] using
    fin_bit_sum_lt 15 (fun k ↦ decide (G.Adj (K6Tables.edgePair k).1 (K6Tables.edgePair k).2))

@[simp] theorem graphOfMask_maskOfGraph (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] :
    graphOfMask (maskOfGraph G) = G := by
  ext u v; rw [graphOfMask_adj]; by_cases huv : u = v; · subst huv; simp
  let k : Fin 15 := ⟨K6Tables.pairEdgeIdx u v, (pairEdgeIdx_lt_iff u v).mpr huv⟩
  let b (i : Fin 15) : Bool := decide (G.Adj (K6Tables.edgePair i).1 (K6Tables.edgePair i).2)
  rw [show maskOfGraph G = ∑ i : Fin 15, if b i = true then 2 ^ i.1 else 0 by
    simp [maskOfGraph_def, b]]
  change (u ≠ v ∧ ((_ / 2 ^ k.1) % 2 = 1)) ↔ G.Adj u v
  rw [fin_bit_sum_div_mod 15 b k]; simp only [b, decide_eq_true_eq]
  rcases edgePair_pairEdgeIdx u v huv with hk | hk <;> rw [hk] <;> simp [huv, G.adj_comm]

@[simp] theorem maskOfGraph_graphOfMask {m : Nat} (hm : m < 32768) :
    maskOfGraph (graphOfMask m) = m := by
  rw [maskOfGraph_def, show (∑ k : Fin 15,
      if (graphOfMask m).Adj (K6Tables.edgePair k).1 (K6Tables.edgePair k).2 then 2 ^ k.1 else 0) =
    ∑ k : Fin 15, if (m / 2 ^ k.1) % 2 = 1 then 2 ^ k.1 else 0 from Finset.sum_congr rfl fun k _ ↦
      by simp [graphOfMask_adj, K6Tables.pairEdgeIdx_edgePair k, edgePair_ne k],
    fin_bit_sum_of_nat 15 m, Nat.mod_eq_of_lt (by omega : m < 2 ^ 15)]

/-- Equivalence between 15-bit natural numbers `m < 32768` and `SimpleGraph (Fin 6)`. -/
noncomputable def maskEquivSimpleGraph6 : {m : Nat // m < 32768} ≃ SimpleGraph (Fin 6) where
  toFun x := graphOfMask x.1
  invFun G := ⟨@maskOfGraph G (Classical.decRel G.Adj), @maskOfGraph_lt G (Classical.decRel G.Adj)⟩
  left_inv x := Subtype.ext <| (maskOfGraph_congr _ _ _).trans (maskOfGraph_graphOfMask x.2)
  right_inv G := @graphOfMask_maskOfGraph G (Classical.decRel G.Adj)

private lemma nat_div2_pow (m : ℕ) :
    (m / 2 / 2 = m / 4) ∧ (m / 2 / 2 / 2 = m / 8) := by omega

private lemma edgeBit_iff (m : ℕ) (u v : Fin 6) :
    (if K6Tables.pairEdgeIdx u v < 15 then (m / 2 ^ K6Tables.pairEdgeIdx u v) % 2 else 0) =
      if (graphOfMask m).Adj u v then 1 else 0 := by
  by_cases huv : u = v; · subst huv; simp [pairEdgeIdx_lt_iff]
  simp only [(pairEdgeIdx_lt_iff u v).mpr huv, ↓reduceIte, graphOfMask_adj, huv, ne_eq,
    not_false_eq_true, true_and]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ K6Tables.pairEdgeIdx u v) with hb | hb <;> simp [hb]

@[simp] theorem degMask_eq_degree (m : Nat) (v : Fin 6) :
    K6Tables.degMask m v = (graphOfMask m).degree v := by
  have hnb : (graphOfMask m).neighborFinset v = univ.filter ((graphOfMask m).Adj v) := by
    ext u; simp [mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, hnb, card_filter, Fin.sum_univ_six]
  change (let e (u : Fin 6) := if K6Tables.pairEdgeIdx v u < 15 then
      m / 2 ^ K6Tables.pairEdgeIdx v u % 2 else 0
    e 0 + e 1 + e 2 + e 3 + e 4 + e 5) = _
  dsimp only; rw [edgeBit_iff m v 0, edgeBit_iff m v 1, edgeBit_iff m v 2, edgeBit_iff m v 3,
    edgeBit_iff m v 4, edgeBit_iff m v 5]

private lemma edgeCountMask_eq_sum (m : ℕ) :
    K6Tables.edgeCountMask m = ∑ k : Fin 15, (m / 2 ^ k.1) % 2 := by
  change (m % 2) + (m / 2 % 2) + (m / 2 / 2 % 2) + (m / 2 / 2 / 2 % 2) +
    (m / 2 / 2 / 2 / 2 % 2) + (m / 2 / 2 / 2 / 2 / 2 % 2) + (m / 2 / 2 / 2 / 2 / 2 / 2 % 2) +
    (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2) + (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2) +
    (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2) +
    (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2) +
    (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2) +
    (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2) +
    (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2) +
    (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2) = _
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero,
    Nat.div_div_eq_div_mul]; norm_num; omega

private lemma edgeSym2_injective : Function.Injective
    (fun k : Fin 15 ↦ s((K6Tables.edgePair k).1, (K6Tables.edgePair k).2)) := by decide

@[simp] theorem card_edgeFinset_graphOfMask (m : Nat) :
    #(graphOfMask m).edgeFinset = K6Tables.edgeCountMask m := by
  let emb : Fin 15 ↪ Sym2 (Fin 6) :=
    ⟨fun k ↦ s((K6Tables.edgePair k).1, (K6Tables.edgePair k).2), edgeSym2_injective⟩
  have hedge : (graphOfMask m).edgeFinset =
      (univ.filter fun k : Fin 15 ↦ (m / 2 ^ k.1) % 2 = 1).map emb := by
    ext e; simp only [mem_edgeFinset, mem_map, mem_filter, mem_univ, true_and]
    induction e using Sym2.inductionOn with | hf u v =>
      rw [mem_edgeSet]; refine ⟨fun hadj ↦ ?_, fun ⟨k, hk, heq⟩ ↦ ?_⟩
      · rw [graphOfMask_adj] at hadj
        refine ⟨⟨K6Tables.pairEdgeIdx u v, (pairEdgeIdx_lt_iff u v).mpr hadj.1⟩, hadj.2, ?_⟩
        rcases edgePair_pairEdgeIdx u v hadj.1 with h | h <;> simp [emb, h, Sym2.eq_swap]
      · have hadj_k : (graphOfMask m).Adj (K6Tables.edgePair k).1 (K6Tables.edgePair k).2 :=
          ⟨edgePair_ne k, (K6Tables.pairEdgeIdx_edgePair k).symm ▸ hk⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hadj_k; exact hadj_k.symm]
  rw [hedge, card_map, card_filter, edgeCountMask_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ k.1) with hb | hb <;> simp [hb]

private def gsConn4
    (b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 : Bool) : Bool :=
  let s1 := b01; let s2 := b02; let s3 := b03; let s4 := b04; let s5 := b05
  let s1 := s1 || (s2 && b12) || (s3 && b13) || (s4 && b14) || (s5 && b15)
  let s2 := s2 || (s1 && b12) || (s3 && b23) || (s4 && b24) || (s5 && b25)
  let s3 := s3 || (s1 && b13) || (s2 && b23) || (s4 && b34) || (s5 && b35)
  let s4 := s4 || (s1 && b14) || (s2 && b24) || (s3 && b34) || (s5 && b45)
  let s5 := s5 || (s1 && b15) || (s2 && b25) || (s3 && b35) || (s4 && b45)
  let s1 := s1 || (s2 && b12) || (s3 && b13) || (s4 && b14) || (s5 && b15)
  let s2 := s2 || (s1 && b12) || (s3 && b23) || (s4 && b24) || (s5 && b25)
  let s3 := s3 || (s1 && b13) || (s2 && b23) || (s4 && b34) || (s5 && b35)
  let s4 := s4 || (s1 && b14) || (s2 && b24) || (s3 && b34) || (s5 && b45)
  let s5 := s5 || (s1 && b15) || (s2 && b25) || (s3 && b35) || (s4 && b45)
  let s1 := s1 || (s2 && b12) || (s3 && b13) || (s4 && b14) || (s5 && b15)
  let s2 := s2 || (s1 && b12) || (s3 && b23) || (s4 && b24) || (s5 && b25)
  let s3 := s3 || (s1 && b13) || (s2 && b23) || (s4 && b34) || (s5 && b35)
  let s4 := s4 || (s1 && b14) || (s2 && b24) || (s3 && b34) || (s5 && b45)
  let s5 := s5 || (s1 && b15) || (s2 && b25) || (s3 && b35) || (s4 && b45)
  let s1 := s1 || (s2 && b12) || (s3 && b13) || (s4 && b14) || (s5 && b15)
  let s2 := s2 || (s1 && b12) || (s3 && b23) || (s4 && b24) || (s5 && b25)
  let s3 := s3 || (s1 && b13) || (s2 && b23) || (s4 && b34) || (s5 && b35)
  let s4 := s4 || (s1 && b14) || (s2 && b24) || (s3 && b34) || (s5 && b45)
  let s5 := s5 || (s1 && b15) || (s2 && b25) || (s3 && b35) || (s4 && b45)
  s1 && s2 && s3 && s4 && s5

private def gsInit (a : Fin 6 → Fin 6 → Bool) : Bool × Bool × Bool × Bool × Bool :=
  (a 0 1, a 0 2, a 0 3, a 0 4, a 0 5)

private def gsStep5 (a : Fin 6 → Fin 6 → Bool) (s : Bool × Bool × Bool × Bool × Bool) :
    Bool × Bool × Bool × Bool × Bool :=
  let (s1, s2, s3, s4, s5) := s
  let s1 := s1 || (s2 && a 1 2) || (s3 && a 1 3) || (s4 && a 1 4) || (s5 && a 1 5)
  let s2 := s2 || (s1 && a 1 2) || (s3 && a 2 3) || (s4 && a 2 4) || (s5 && a 2 5)
  let s3 := s3 || (s1 && a 1 3) || (s2 && a 2 3) || (s4 && a 3 4) || (s5 && a 3 5)
  let s4 := s4 || (s1 && a 1 4) || (s2 && a 2 4) || (s3 && a 3 4) || (s5 && a 4 5)
  let s5 := s5 || (s1 && a 1 5) || (s2 && a 2 5) || (s3 && a 3 5) || (s4 && a 4 5)
  (s1, s2, s3, s4, s5)

private def gsIter (a : Fin 6 → Fin 6 → Bool) :
    Nat → Bool × Bool × Bool × Bool × Bool → Bool × Bool × Bool × Bool × Bool
  | 0, s => s
  | n + 1, s => gsStep5 a (gsIter a n s)

private def gsVal (s : Bool × Bool × Bool × Bool × Bool) (v : Fin 6) : Bool :=
  match v.1 with
  | 0 => true | 1 => s.1 | 2 => s.2.1 | 3 => s.2.2.1 | 4 => s.2.2.2.1 | _ => s.2.2.2.2

private lemma gsVal_eq (s : Bool × Bool × Bool × Bool × Bool) :
    gsVal s 0 = true ∧ gsVal s 1 = s.1 ∧ gsVal s 2 = s.2.1 ∧ gsVal s 3 = s.2.2.1 ∧
      gsVal s 4 = s.2.2.2.1 ∧ gsVal s 5 = s.2.2.2.2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma isConnMask_eq_gsIter (m : Nat) : K6Tables.isConnMask m =
    let a (u v : Fin 6) : Bool := decide ((graphOfMask m).Adj u v)
    let s := gsIter a 4 (gsInit a)
    s.1 && s.2.1 && s.2.2.1 && s.2.2.2.1 && s.2.2.2.2 := by
  have h1 : K6Tables.isConnMask m = gsConn4
      (m % 2 == 1) (m / 2 % 2 == 1) (m / 2 / 2 % 2 == 1) (m / 2 / 2 / 2 % 2 == 1)
      (m / 2 / 2 / 2 / 2 % 2 == 1) (m / 2 / 2 / 2 / 2 / 2 % 2 == 1)
      (m / 2 / 2 / 2 / 2 / 2 / 2 % 2 == 1) (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 == 1)
      (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 == 1)
      (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 == 1)
      (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 == 1)
      (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 == 1)
      (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 == 1)
      (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 == 1)
      (m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 == 1) := rfl
  have hb (u v : Fin 6) (k : Nat) (huv : u ≠ v := by decide)
      (hk : K6Tables.pairEdgeIdx u v = k := by decide) :
      ((m / 2 ^ k) % 2 == 1) = decide ((graphOfMask m).Adj u v) := by
    subst hk; rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, graphOfMask_adj]
    exact ⟨fun h ↦ ⟨huv, h⟩, And.right⟩
  have hdiv (k : Nat) : m / 2 ^ k / 2 = m / 2 ^ (k + 1) := by
    rw [Nat.div_div_eq_div_mul, pow_succ]
  have h2 : ∀ (b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 : Bool)
      (a : Fin 6 → Fin 6 → Bool),
      a 0 1 = b01 → a 0 2 = b02 → a 0 3 = b03 → a 0 4 = b04 → a 0 5 = b05 →
      a 1 2 = b12 → a 1 3 = b13 → a 1 4 = b14 → a 1 5 = b15 →
      a 2 3 = b23 → a 2 4 = b24 → a 2 5 = b25 →
      a 3 4 = b34 → a 3 5 = b35 → a 4 5 = b45 →
      gsConn4 b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 =
        let s := gsIter a 4 (gsInit a)
        s.1 && s.2.1 && s.2.2.1 && s.2.2.2.1 && s.2.2.2.2 := by
    intro b01 b02 b03 b04 b05 b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 a
      e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45
    subst e01 e02 e03 e04 e05 e12 e13 e14 e15 e23 e24 e25 e34 e35 e45; rfl
  rw [h1]; conv_lhs =>
    rw [show m = m / 2 ^ 0 by simp]; simp only [hdiv]
    rw [hb 0 1 0, hb 0 2 1, hb 0 3 2, hb 0 4 3, hb 0 5 4, hb 1 2 5, hb 1 3 6, hb 1 4 7,
      hb 1 5 8, hb 2 3 9, hb 2 4 10, hb 2 5 11, hb 3 4 12, hb 3 5 13, hb 4 5 14]
  exact h2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl

private lemma gsReach_step {G : SimpleGraph (Fin 6)} (u : Fin 6)
    {b : Bool} (hb : b = true → G.Reachable 0 u)
    {c₁ c₂ c₃ c₄ : Fin 6} {r₁ r₂ r₃ r₄ : Bool}
    (h₁ : r₁ = true → G.Reachable 0 c₁) (h₂ : r₂ = true → G.Reachable 0 c₂)
    (h₃ : r₃ = true → G.Reachable 0 c₃) (h₄ : r₄ = true → G.Reachable 0 c₄)
    {a₁ a₂ a₃ a₄ : Bool} (ha₁ : a₁ = true → G.Adj c₁ u) (ha₂ : a₂ = true → G.Adj c₂ u)
    (ha₃ : a₃ = true → G.Adj c₃ u) (ha₄ : a₄ = true → G.Adj c₄ u) :
    (b || (r₁ && a₁) || (r₂ && a₂) || (r₃ && a₃) || (r₄ && a₄)) = true → G.Reachable 0 u := by
  simp only [Bool.or_eq_true, Bool.and_eq_true]
  rintro ((((h | ⟨hr, ha⟩) | ⟨hr, ha⟩) | ⟨hr, ha⟩) | ⟨hr, ha⟩)
  · exact hb h
  · exact (h₁ hr).trans (ha₁ ha).reachable
  · exact (h₂ hr).trans (ha₂ ha).reachable
  · exact (h₃ hr).trans (ha₃ ha).reachable
  · exact (h₄ hr).trans (ha₄ ha).reachable

private lemma gsStep5_sound {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    {s : Bool × Bool × Bool × Bool × Bool} (hs : ∀ v : Fin 6, gsVal s v = true → G.Reachable 0 v) :
    ∀ v : Fin 6, gsVal (gsStep5 (fun u v ↦ decide (G.Adj u v)) s) v = true → G.Reachable 0 v := by
  rcases s with ⟨s1, s2, s3, s4, s5⟩
  have h1 : s1 = true → G.Reachable 0 1 := hs 1
  have h2 : s2 = true → G.Reachable 0 2 := hs 2
  have h3 : s3 = true → G.Reachable 0 3 := hs 3
  have h4 : s4 = true → G.Reachable 0 4 := hs 4
  have h5 : s5 = true → G.Reachable 0 5 := hs 5
  have hd (u v : Fin 6) : decide (G.Adj u v) = true → G.Adj u v := of_decide_eq_true
  have h1' : _ → G.Reachable 0 1 := gsReach_step 1 h1 h2 h3 h4 h5
    (fun h ↦ (hd 1 2 h).symm) (fun h ↦ (hd 1 3 h).symm) (fun h ↦ (hd 1 4 h).symm)
    (fun h ↦ (hd 1 5 h).symm)
  have h2' : _ → G.Reachable 0 2 := gsReach_step 2 h2 h1' h3 h4 h5
    (hd 1 2) (fun h ↦ (hd 2 3 h).symm) (fun h ↦ (hd 2 4 h).symm) (fun h ↦ (hd 2 5 h).symm)
  have h3' : _ → G.Reachable 0 3 := gsReach_step 3 h3 h1' h2' h4 h5
    (hd 1 3) (hd 2 3) (fun h ↦ (hd 3 4 h).symm) (fun h ↦ (hd 3 5 h).symm)
  have h4' : _ → G.Reachable 0 4 := gsReach_step 4 h4 h1' h2' h3' h5
    (hd 1 4) (hd 2 4) (hd 3 4) (fun h ↦ (hd 4 5 h).symm)
  have h5' : _ → G.Reachable 0 5 := gsReach_step 5 h5 h1' h2' h3' h4'
    (hd 1 5) (hd 2 5) (hd 3 5) (hd 4 5)
  intro v; fin_cases v
  · intro _; exact Reachable.refl 0
  exacts [h1', h2', h3', h4', h5']

private lemma gsStep5_mono (a : Fin 6 → Fin 6 → Bool) (s : Bool × Bool × Bool × Bool × Bool)
    (v : Fin 6) (hv : gsVal s v = true) : gsVal (gsStep5 a s) v = true := by
  rcases s with ⟨s1, s2, s3, s4, s5⟩
  fin_cases v
  · rfl
  · change (s1 || _ || _ || _ || _) = true; rw [show s1 = true from hv]; simp
  · change (s2 || _ || _ || _ || _) = true; rw [show s2 = true from hv]; simp
  · change (s3 || _ || _ || _ || _) = true; rw [show s3 = true from hv]; simp
  · change (s4 || _ || _ || _ || _) = true; rw [show s4 = true from hv]; simp
  · change (s5 || _ || _ || _ || _) = true; rw [show s5 = true from hv]; simp

private lemma gsStep5_adj (a : Fin 6 → Fin 6 → Bool) (ha : ∀ u v, a u v = a v u)
    (s : Bool × Bool × Bool × Bool × Bool) {u v : Fin 6} (hu0 : u ≠ 0) (hu : gsVal s u = true)
    (huv : a u v = true) : gsVal (gsStep5 a s) v = true := by
  have aux (b12 b13 b14 b15 b23 b24 b25 b34 b35 b45 : Bool)
      (h12 : a 1 2 = b12) (h13 : a 1 3 = b13) (h14 : a 1 4 = b14) (h15 : a 1 5 = b15)
      (h23 : a 2 3 = b23) (h24 : a 2 4 = b24) (h25 : a 2 5 = b25) (h34 : a 3 4 = b34)
      (h35 : a 3 5 = b35) (h45 : a 4 5 = b45) : gsVal (gsStep5 a s) v = true := by
    rcases s with ⟨s1, s2, s3, s4, s5⟩
    have h12' : a 2 1 = b12 := (ha 2 1).trans h12
    have h13' : a 3 1 = b13 := (ha 3 1).trans h13
    have h14' : a 4 1 = b14 := (ha 4 1).trans h14
    have h15' : a 5 1 = b15 := (ha 5 1).trans h15
    have h23' : a 3 2 = b23 := (ha 3 2).trans h23
    have h24' : a 4 2 = b24 := (ha 4 2).trans h24
    have h25' : a 5 2 = b25 := (ha 5 2).trans h25
    have h34' : a 4 3 = b34 := (ha 4 3).trans h34
    have h35' : a 5 3 = b35 := (ha 5 3).trans h35
    have h45' : a 5 4 = b45 := (ha 5 4).trans h45
    fin_cases u <;> fin_cases v
    all_goals first
      | exact absurd rfl hu0
      | rfl
      | (dsimp only at hu huv; change _ = true at hu; change _ = true at huv
         simp_all [gsVal, gsStep5])
  exact aux (a 1 2) (a 1 3) (a 1 4) (a 1 5) (a 2 3) (a 2 4) (a 2 5) (a 3 4) (a 3 5) (a 4 5)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

private lemma gsIter_complete {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj] (k : Nat) :
    ∀ (v : Fin 6) (q : G.Walk 0 v), q.length ≤ k + 1 →
      gsVal (gsIter (fun x y ↦ decide (G.Adj x y)) k (gsInit (fun x y ↦ decide (G.Adj x y)))) v =
        true := by
  let a (x y : Fin 6) : Bool := decide (G.Adj x y)
  have ha : ∀ x y, a x y = a y x := fun x y ↦ Bool.eq_iff_iff.mpr (by simp [a, G.adj_comm])
  induction k with
  | zero =>
    intro v q hq; cases q with
    | nil => rfl
    | @cons _ w _ h0w q' =>
      cases q' with
      | nil => fin_cases v <;> first | rfl | exact decide_eq_true h0w
      | cons _ _ => simp only [Walk.length_cons] at hq; omega
  | succ k ih =>
    intro v q hq
    by_cases hv0 : v = 0; · subst hv0; rfl
    rcases le_or_gt q.length (k + 1) with hle | _
    · exact gsStep5_mono a _ v (ih v q hle)
    · have hrev : q.reverse.length = q.length := Walk.length_reverse q
      cases hq' : q.reverse with
      | nil =>
        have : q.reverse.length = 0 := by rw [hq', Walk.length_nil]
        omega
      | @cons _ u _ hvu q'' =>
        have hlen'' : q''.length ≤ k + 1 := by
          have := congrArg Walk.length hq'; rw [Walk.length_cons, hrev] at this; omega
        by_cases hu0 : u = 0
        · subst hu0
          have h0v : gsVal (gsInit a) v = true := by
            fin_cases v <;> first | exact absurd rfl hv0 | exact decide_eq_true hvu.symm
          suffices ∀ n : Nat, gsVal (gsIter a n (gsInit a)) v = true from this (k + 1)
          intro n; induction n with
          | zero => exact h0v
          | succ n ihn => exact gsStep5_mono a _ v ihn
        · have hu_reach : gsVal (gsIter a k (gsInit a)) u = true :=
            ih u q''.reverse (by rw [Walk.length_reverse]; exact hlen'')
          exact gsStep5_adj a ha _ hu0 hu_reach (decide_eq_true hvu.symm)

theorem isConnMask_eq_true_iff (m : Nat) :
    K6Tables.isConnMask m = true ↔ (graphOfMask m).Connected := by
  rw [isConnMask_eq_gsIter]
  let G := graphOfMask m
  let a (x y : Fin 6) : Bool := decide (G.Adj x y)
  let s := gsIter a 4 (gsInit a)
  change (s.1 && s.2.1 && s.2.2.1 && s.2.2.2.1 && s.2.2.2.2) = true ↔ G.Connected
  have hs_iff : (s.1 && s.2.1 && s.2.2.1 && s.2.2.2.1 && s.2.2.2.2) = true ↔
      ∀ v : Fin 6, gsVal s v = true := by
    simp only [Bool.and_eq_true]
    refine ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ v ↦ ?_, fun h ↦
      ⟨⟨⟨⟨h 1, h 2⟩, h 3⟩, h 4⟩, h 5⟩⟩
    fin_cases v <;> first | rfl | exact h1 | exact h2 | exact h3 | exact h4 | exact h5
  rw [hs_iff]
  refine ⟨fun hs ↦ ?_, fun hconn v ↦ ?_⟩
  · have hinit : ∀ v : Fin 6, gsVal (gsInit a) v = true → G.Reachable 0 v := by
      intro v hv; fin_cases v <;>
        first | exact Reachable.refl 0 | exact (of_decide_eq_true hv).reachable
    have hs_reach : ∀ n (v : Fin 6),
        gsVal (gsIter a n (gsInit a)) v = true → G.Reachable 0 v := by
      intro n; induction n with
      | zero => exact hinit
      | succ n ihn => exact gsStep5_sound ihn
    exact ⟨fun u v ↦ (hs_reach 4 u (hs u)).symm.trans (hs_reach 4 v (hs v))⟩
  · obtain ⟨p⟩ := hconn.preconnected 0 v
    let q := p.toPath
    have hq_len : q.1.length ≤ 5 := by
      have hnd := q.2.support_nodup
      have hsub : q.1.support.length ≤ Fintype.card (Fin 6) := hnd.length_le_card
      rw [Walk.length_support, Fintype.card_fin] at hsub; omega
    exact gsIter_complete 4 v q.1 hq_len

theorem isTree_graphOfMask_iff (m : Nat) :
    (graphOfMask m).IsTree ↔ K6Tables.edgeCountMask m = 5 ∧ K6Tables.isConnMask m = true := by
  rw [isTree_iff_connected_and_card, isConnMask_eq_true_iff, Nat.card_coe_set_eq,
    ← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_graphOfMask,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, by omega⟩⟩

theorem isTree_graphOfMask_iff_isAcyclic (m : Nat) :
    (graphOfMask m).IsTree ↔ (graphOfMask m).IsAcyclic ∧ #(graphOfMask m).edgeFinset = 5 := by
  rw [isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, ← coe_edgeFinset, Set.ncard_coe_finset]
  exact and_congr_right fun _ ↦ by omega

end MaskGraphBridge

section PermAndPartitionBridges

/-- Encode a vertex permutation `σ : Equiv.Perm (Fin 6)` as its 6-tuple `Perm6Code`. -/
def codeOfPerm6 (σ : Equiv.Perm (Fin 6)) : K6Tables.Perm6Code := (σ 0, σ 1, σ 2, σ 3, σ 4, σ 5)
@[simp] theorem applyPerm6_codeOfPerm6 (σ : Equiv.Perm (Fin 6)) (x : Fin 6) :
    K6Tables.applyPerm6 (codeOfPerm6 σ) x = σ x := by fin_cases x <;> rfl

theorem isPerm6_codeOfPerm6 (σ : Equiv.Perm (Fin 6)) :
    K6Tables.isPerm6 (codeOfPerm6 σ) = true := by
  let b (x : Fin 6) : Nat := if x.1 == 0 then 1 else if x.1 == 1 then 2 else if x.1 == 2 then 4
    else if x.1 == 3 then 8 else if x.1 == 4 then 16 else 32
  have hsum := Equiv.sum_comp σ b; have h63 : ∑ i : Fin 6, b i = 63 := by decide
  rw [Fin.sum_univ_six] at hsum
  change (b (σ 0) + b (σ 1) + b (σ 2) + b (σ 3) + b (σ 4) + b (σ 5) == 63) = true
  rw [beq_iff_eq]; omega

private lemma no_carry_fin : ∀ (n r : ℕ) (d : Fin n → ℕ),
    2 * r + ∑ k : Fin n, d k ≤ n → r + ∑ k : Fin n, d k * 2 ^ k.1 = 2 ^ n - 1 →
      r = 0 ∧ ∀ k : Fin n, d k = 1
  | 0, _, _, hle, _ => ⟨by simp at hle; omega, fun k ↦ k.elim0⟩
  | n + 1, r, d, hle, hval => by
    rw [Fin.sum_univ_succ] at hle hval
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hval
    simp_rw [← mul_assoc, mul_comm _ 2, mul_assoc, ← Finset.mul_sum] at hval
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have ih := no_carry_fin n ((r + d 0) / 2) (fun i ↦ d i.succ) (by omega) (by omega)
    have : ∑ i : Fin n, d i.succ = n := by simp [ih.2]
    exact ⟨by omega, fun k ↦ Fin.cases (by omega) ih.2 k⟩

private lemma invPerm6_right_inv {p : K6Tables.Perm6Code} (hp : K6Tables.isPerm6 p = true)
    (y : Fin 6) : K6Tables.applyPerm6 p (K6Tables.applyPerm6 (K6Tables.invPerm6 p) y) = y := by
  rcases p with ⟨a0, a1, a2, a3, a4, a5⟩
  have ha (k : Fin 6) : K6Tables.applyPerm6 (a0, a1, a2, a3, a4, a5) k =
      match k.1 with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => a5 := by
    fin_cases k <;> rfl
  let f := K6Tables.applyPerm6 (a0, a1, a2, a3, a4, a5)
  let b (x : Fin 6) : Nat := if x.1 == 0 then 1 else if x.1 == 1 then 2 else if x.1 == 2 then 4
    else if x.1 == 3 then 8 else if x.1 == 4 then 16 else 32
  have hb_eq (x : Fin 6) : b x = 2 ^ x.1 := by fin_cases x <;> decide
  have hb63 : ∑ i : Fin 6, 2 ^ (f i).1 = 63 := by
    simp_rw [← hb_eq]; rw [Fin.sum_univ_six]; exact beq_iff_eq.mp hp
  let cnt (z : Fin 6) : Nat := ∑ i : Fin 6, if f i = z then 1 else 0
  have hcnt_sum : ∑ z : Fin 6, cnt z = 6 := by simp only [cnt]; rw [Finset.sum_comm]; simp
  have hcnt_wt : ∑ z : Fin 6, cnt z * 2 ^ z.1 = 63 := by
    rw [← hb63]; simp only [cnt, Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]; simp
  have hn := no_carry_fin 6 0 cnt (by omega) (by rw [zero_add, hcnt_wt]; decide)
  have hnz : ∃ i : Fin 6, f i = y := by
    by_contra hnone; push Not at hnone
    have : cnt y = 0 := Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hnone i)
    have := hn.2 y; omega
  have hinv : K6Tables.applyPerm6 (K6Tables.invPerm6 (a0, a1, a2, a3, a4, a5)) y =
      if a0 == y then 0 else if a1 == y then 1 else if a2 == y then 2
      else if a3 == y then 3 else if a4 == y then 4 else 5 := by fin_cases y <;> rfl
  rw [hinv]; simp only [beq_iff_eq]; split_ifs with c0 c1 c2 c3 c4
  · exact (ha 0).trans c0
  · exact (ha 1).trans c1
  · exact (ha 2).trans c2
  · exact (ha 3).trans c3
  · exact (ha 4).trans c4
  · obtain ⟨i, hi⟩ := hnz
    fin_cases i <;> first | exact absurd ((ha _).symm.trans hi) c0 |
      exact absurd ((ha _).symm.trans hi) c1 | exact absurd ((ha _).symm.trans hi) c2 |
      exact absurd ((ha _).symm.trans hi) c3 | exact absurd ((ha _).symm.trans hi) c4 | exact hi

private lemma invPerm6_left_inv {p : K6Tables.Perm6Code} (hp : K6Tables.isPerm6 p = true)
    (x : Fin 6) : K6Tables.applyPerm6 (K6Tables.invPerm6 p) (K6Tables.applyPerm6 p x) = x :=
  Finite.injective_iff_surjective.mpr (fun y ↦ ⟨_, invPerm6_right_inv hp y⟩)
    (invPerm6_right_inv hp _)

/-- Decode a validated `Perm6Code` into `Equiv.Perm (Fin 6)`. -/
def perm6OfCode {p : K6Tables.Perm6Code} (hp : K6Tables.isPerm6 p = true) : Equiv.Perm (Fin 6) :=
  ⟨K6Tables.applyPerm6 p, K6Tables.applyPerm6 (K6Tables.invPerm6 p),
    invPerm6_left_inv hp, invPerm6_right_inv hp⟩
@[simp] theorem perm6OfCode_apply {p : K6Tables.Perm6Code} (hp : K6Tables.isPerm6 p = true)
    (x : Fin 6) : perm6OfCode hp x = K6Tables.applyPerm6 p x := by rfl
@[simp] theorem codeOfPerm6_perm6OfCode {p : K6Tables.Perm6Code} (hp : K6Tables.isPerm6 p = true) :
    codeOfPerm6 (perm6OfCode hp) = p := by rcases p with ⟨_, _, _, _, _, _⟩; rfl
@[simp] theorem perm6OfCode_codeOfPerm6 (σ : Equiv.Perm (Fin 6)) :
    perm6OfCode (isPerm6_codeOfPerm6 σ) = σ := by ext x; simp
theorem codeOfPerm6_injective : Function.Injective codeOfPerm6 := fun σ₁ σ₂ h ↦ by
  simpa using (show perm6OfCode (isPerm6_codeOfPerm6 σ₁) = perm6OfCode (isPerm6_codeOfPerm6 σ₂) by
    ext x; simp [h])

/-- Equivalence between validated `Perm6Code` tuples and `Equiv.Perm (Fin 6)`. -/
def perm6CodeEquiv : {p : K6Tables.Perm6Code // K6Tables.isPerm6 p = true} ≃ Equiv.Perm (Fin 6) :=
  ⟨fun x ↦ perm6OfCode x.2, fun σ ↦ ⟨codeOfPerm6 σ, isPerm6_codeOfPerm6 σ⟩,
    fun x ↦ Subtype.ext (codeOfPerm6_perm6OfCode x.2), perm6OfCode_codeOfPerm6⟩

/-- Encode a color permutation `τ : Equiv.Perm (Fin 3)` as its 3-tuple `Perm3Code`. -/
def codeOfPerm3 (τ : Equiv.Perm (Fin 3)) : K6Tables.Perm3Code := (τ 0, τ 1, τ 2)
@[simp] theorem applyPerm3_codeOfPerm3 (τ : Equiv.Perm (Fin 3)) (x : Fin 3) :
    K6Tables.applyPerm3 (codeOfPerm3 τ) x = τ x := by fin_cases x <;> rfl
theorem isPerm3_codeOfPerm3 : ∀ τ : Equiv.Perm (Fin 3), K6Tables.isPerm3 (codeOfPerm3 τ) = true :=
  by decide
private lemma invPerm3_left_inv : ∀ (q : K6Tables.Perm3Code), K6Tables.isPerm3 q = true →
    ∀ x : Fin 3, K6Tables.applyPerm3 (K6Tables.invPerm3 q) (K6Tables.applyPerm3 q x) = x := by
  decide
private lemma invPerm3_right_inv : ∀ (q : K6Tables.Perm3Code), K6Tables.isPerm3 q = true →
    ∀ y : Fin 3, K6Tables.applyPerm3 q (K6Tables.applyPerm3 (K6Tables.invPerm3 q) y) = y := by
  decide

/-- Decode a validated `Perm3Code` into `Equiv.Perm (Fin 3)`. -/
def perm3OfCode {q : K6Tables.Perm3Code} (hq : K6Tables.isPerm3 q = true) : Equiv.Perm (Fin 3) :=
  ⟨K6Tables.applyPerm3 q, K6Tables.applyPerm3 (K6Tables.invPerm3 q),
    invPerm3_left_inv q hq, invPerm3_right_inv q hq⟩
@[simp] theorem perm3OfCode_apply {q : K6Tables.Perm3Code} (hq : K6Tables.isPerm3 q = true)
    (x : Fin 3) : perm3OfCode hq x = K6Tables.applyPerm3 q x := by rfl
@[simp] theorem codeOfPerm3_perm3OfCode {q : K6Tables.Perm3Code} (hq : K6Tables.isPerm3 q = true) :
    codeOfPerm3 (perm3OfCode hq) = q := by rcases q with ⟨_, _, _⟩; rfl
@[simp] theorem perm3OfCode_codeOfPerm3 (τ : Equiv.Perm (Fin 3)) :
    perm3OfCode (isPerm3_codeOfPerm3 τ) = τ := by ext x; simp

/-- Equivalence between validated `Perm3Code` tuples and `Equiv.Perm (Fin 3)`. -/
def perm3CodeEquiv : {q : K6Tables.Perm3Code // K6Tables.isPerm3 q = true} ≃ Equiv.Perm (Fin 3) :=
  ⟨fun x ↦ perm3OfCode x.2, fun τ ↦ ⟨codeOfPerm3 τ, isPerm3_codeOfPerm3 τ⟩,
    fun x ↦ Subtype.ext (codeOfPerm3_perm3OfCode x.2), perm3OfCode_codeOfPerm3⟩

theorem isOddPerm3_codeOfPerm3_eq_true_iff : ∀ τ : Equiv.Perm (Fin 3),
    K6Tables.isOddPerm3 (codeOfPerm3 τ) = true ↔ Equiv.Perm.sign τ = -1 := by decide
theorem isOddPerm3_codeOfPerm3_eq_false_iff (τ : Equiv.Perm (Fin 3)) :
    K6Tables.isOddPerm3 (codeOfPerm3 τ) = false ↔ τ ∈ alternatingGroup (Fin 3) := by
  rw [Equiv.Perm.mem_alternatingGroup, Bool.eq_false_iff, ne_eq, isOddPerm3_codeOfPerm3_eq_true_iff]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]

private def permEdgeEquiv (σ : Equiv.Perm (Fin 6)) : Fin 15 ≃ Fin 15 where
  toFun k := ⟨K6Tables.pairEdgeIdx (σ (K6Tables.edgePair k).1) (σ (K6Tables.edgePair k).2),
    (pairEdgeIdx_lt_iff _ _).mpr (σ.injective.ne (edgePair_ne k))⟩
  invFun j := ⟨K6Tables.pairEdgeIdx (σ.symm (K6Tables.edgePair j).1)
    (σ.symm (K6Tables.edgePair j).2),
    (pairEdgeIdx_lt_iff _ _).mpr (σ.symm.injective.ne (edgePair_ne j))⟩
  left_inv k := by
    ext; dsimp only; rcases edgePair_pairEdgeIdx (σ (K6Tables.edgePair k).1)
      (σ (K6Tables.edgePair k).2) (σ.injective.ne (edgePair_ne k)) with h | h <;>
      rw [h] <;> simp [K6Tables.pairEdgeIdx_symm, K6Tables.pairEdgeIdx_edgePair]
  right_inv j := by
    ext; dsimp only; rcases edgePair_pairEdgeIdx (σ.symm (K6Tables.edgePair j).1)
      (σ.symm (K6Tables.edgePair j).2) (σ.symm.injective.ne (edgePair_ne j)) with h | h <;>
      rw [h] <;> simp [K6Tables.pairEdgeIdx_symm, K6Tables.pairEdgeIdx_edgePair]

private def pBitRaw (a b : Nat) : Nat :=
  let ord (x y : Nat) : Nat :=
    if x == 0 then if y == 1 then 1 else if y == 2 then 2 else if y == 3 then 4
      else if y == 4 then 8 else 16
    else if x == 1 then if y == 2 then 32 else if y == 3 then 64 else if y == 4 then 128 else 256
    else if x == 2 then if y == 3 then 512 else if y == 4 then 1024 else 2048
    else if x == 3 then (if y == 4 then 4096 else 8192) else 16384
  if a < b then ord a b else if b < a then ord b a else 0

private lemma pBitRaw_eq : ∀ u v : Fin 6, u ≠ v → pBitRaw u.1 v.1 = 2 ^ K6Tables.pairEdgeIdx u v :=
  by decide

theorem permMask_codeOfPerm6_eq_maskOfGraph (σ : Equiv.Perm (Fin 6)) (m : Nat)
    [inst : DecidableRel ((graphOfMask m).map σ.toEmbedding).Adj] :
    K6Tables.permMask (codeOfPerm6 σ) m =
      @maskOfGraph ((graphOfMask m).map σ.toEmbedding) inst := by
  have hp := isPerm6_codeOfPerm6 σ
  let f := fun x y ↦ pBitRaw (σ x).1 (σ y).1
  let S := (if m % 2 == 1 then f 0 1 else 0) + (if m / 2 % 2 == 1 then f 0 2 else 0) +
    (if m / 2 / 2 % 2 == 1 then f 0 3 else 0) + (if m / 2 / 2 / 2 % 2 == 1 then f 0 4 else 0) +
    (if m / 2 / 2 / 2 / 2 % 2 == 1 then f 0 5 else 0) +
    (if m / 2 / 2 / 2 / 2 / 2 % 2 == 1 then f 1 2 else 0) +
    (if m / 2 / 2 / 2 / 2 / 2 / 2 % 2 == 1 then f 1 3 else 0) +
    (if m / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 == 1 then f 1 4 else 0) +
    (if m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 == 1 then f 1 5 else 0) +
    (if m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 == 1 then f 2 3 else 0) +
    (if m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 == 1 then f 2 4 else 0) +
    (if m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 == 1 then f 2 5 else 0) +
    (if m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 == 1 then f 3 4 else 0) +
    (if m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 == 1 then f 3 5 else 0) +
    (if m / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 / 2 % 2 == 1 then f 4 5 else 0)
  have hraw : K6Tables.permMask (codeOfPerm6 σ) m = S := by
    change (if K6Tables.isPerm6 (codeOfPerm6 σ) = true then S else _) = S
    exact ite_eq_left_iff.mpr (absurd hp)
  have pne (u v : Fin 6) (h : u ≠ v := by decide) : f u v = 2 ^ K6Tables.pairEdgeIdx (σ u) (σ v) :=
    pBitRaw_eq (σ u) (σ v) (σ.injective.ne h)
  have lhs_eq : K6Tables.permMask (codeOfPerm6 σ) m =
      ∑ k : Fin 15, if (m / 2 ^ k.1) % 2 = 1 then 2 ^ (permEdgeEquiv σ k).1 else 0 := by
    rw [hraw]; dsimp only [S]
    rw [pne 0 1, pne 0 2, pne 0 3, pne 0 4, pne 0 5, pne 1 2, pne 1 3, pne 1 4, pne 1 5, pne 2 3,
      pne 2 4, pne 2 5, pne 3 4, pne 3 5, pne 4 5]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero,
      Nat.div_div_eq_div_mul, beq_iff_eq]; dsimp only [permEdgeEquiv]; norm_num; ac_rfl
  rw [lhs_eq, ← Equiv.sum_comp (permEdgeEquiv σ).symm, maskOfGraph_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [(permEdgeEquiv σ).apply_symm_apply j]
  have hadj_iff : ((graphOfMask m).map σ.toEmbedding).Adj
      (K6Tables.edgePair j).1 (K6Tables.edgePair j).2 ↔
      (m / 2 ^ ((permEdgeEquiv σ).symm j).1) % 2 = 1 := by
    rw [map_adj]; refine ⟨fun ⟨u, v, huv, ha, hb⟩ ↦ ?_, fun hmod ↦
      ⟨_, _, ⟨σ.symm.injective.ne (edgePair_ne j), hmod⟩, by simp, by simp⟩⟩
    have hu := σ.symm_apply_eq.mpr ha.symm; have hv := σ.symm_apply_eq.mpr hb.symm
    simpa only [permEdgeEquiv, Equiv.coe_fn_symm_mk, hu, hv] using huv.2
  by_cases hm : (m / 2 ^ ((permEdgeEquiv σ).symm j).1) % 2 = 1
  · rw [ite_eq_left_iff.mpr (absurd hm), ite_eq_left_iff.mpr (absurd (hadj_iff.mpr hm))]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm,
      ite_eq_right_iff.mpr fun h ↦ absurd (hadj_iff.mp h) hm]

theorem permMask_codeOfPerm6_lt (σ : Equiv.Perm (Fin 6)) (m : Nat) :
    K6Tables.permMask (codeOfPerm6 σ) m < 32768 := by
  classical rw [permMask_codeOfPerm6_eq_maskOfGraph σ m]; exact maskOfGraph_lt _

@[simp] theorem graphOfMask_permMask (σ : Equiv.Perm (Fin 6)) (m : Nat) :
    graphOfMask (K6Tables.permMask (codeOfPerm6 σ) m) = (graphOfMask m).map σ.toEmbedding := by
  classical rw [permMask_codeOfPerm6_eq_maskOfGraph σ m, graphOfMask_maskOfGraph]

private lemma isValidPartMasks_iff {m0 m1 m2 : ℕ} :
    K6Tables.isValidPartMasks (m0, m1, m2) = true ↔
      m0 + m1 + m2 = 32767 ∧ K6Tables.edgeCountMask m0 = 5 ∧ K6Tables.edgeCountMask m1 = 5 ∧
        K6Tables.edgeCountMask m2 = 5 ∧ K6Tables.isConnMask m0 = true ∧
        K6Tables.isConnMask m1 = true ∧ K6Tables.isConnMask m2 = true := by
  change ((m0 + m1 + m2 == 32767) && (K6Tables.edgeCountMask m0 == 5) &&
    (K6Tables.edgeCountMask m1 == 5) && (K6Tables.edgeCountMask m2 == 5) &&
    K6Tables.isConnMask m0 && K6Tables.isConnMask m1 && K6Tables.isConnMask m2) = true ↔ _
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc]

private lemma validPartMasks_bit_partition {m0 m1 m2 : ℕ}
    (hv : K6Tables.isValidPartMasks (m0, m1, m2) = true) (k : ℕ) (hk : k < 15) :
    (m0 / 2 ^ k) % 2 + (m1 / 2 ^ k) % 2 + (m2 / 2 ^ k) % 2 = 1 := by
  rcases isValidPartMasks_iff.mp hv with ⟨hsum, hc0, hc1, hc2, -, -, -⟩
  have hval (m : ℕ) (hm : m < 32768) : ∑ j : Fin 15, ((m / 2 ^ j.1) % 2) * 2 ^ j.1 = m :=
    (Finset.sum_congr rfl fun j _ ↦ by
      rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ j.1) with hb | hb <;> simp [hb]).trans <|
      (fin_bit_sum_of_nat 15 m).trans (Nat.mod_eq_of_lt (by omega : m < 2 ^ 15))
  let d (j : Fin 15) : ℕ := (m0 / 2 ^ j.1) % 2 + (m1 / 2 ^ j.1) % 2 + (m2 / 2 ^ j.1) % 2
  have hd_sum : ∑ j : Fin 15, d j = 15 := by
    simp only [d, Finset.sum_add_distrib, ← edgeCountMask_eq_sum]; omega
  have hd_val : ∑ j : Fin 15, d j * 2 ^ j.1 = 2 ^ 15 - 1 := by
    simp only [d, add_mul, Finset.sum_add_distrib]
    rw [hval m0 (by omega), hval m1 (by omega), hval m2 (by omega), hsum]; decide
  exact (no_carry_fin 15 0 d (by omega) (by omega)).2 ⟨k, hk⟩

private def maskTripleAt (m0 m1 m2 : Nat) (i : Fin 3) : Nat :=
  match i.1 with | 0 => m0 | 1 => m1 | _ => m2

/-- Decode a validated mask triple into a homogeneous, cycle-free `3`-partition of `K_6`. -/
def homCycleFreeOfValidMasks {t : Nat × Nat × Nat} (ht : K6Tables.isValidPartMasks t = true) :
    HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3 := by
  rcases t with ⟨m0, m1, m2⟩
  refine ⟨⟨fun i ↦ graphOfMask (maskTripleAt m0 m1 m2 i), fun _ ↦ le_top, fun i j hij ↦ ?_, ?_⟩, ?_⟩
  · dsimp only; rw [SimpleGraph.disjoint_left]; intro u v hi hj
    have hbit := validPartMasks_bit_partition ht (K6Tables.pairEdgeIdx u v)
      ((pairEdgeIdx_lt_iff u v).mpr hi.ne)
    rw [graphOfMask_adj] at hi hj
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      (simp only [maskTripleAt] at hi hj; omega)
  · ext u v; rw [iSup_adj, top_adj]; refine ⟨fun ⟨_, hi⟩ ↦ hi.ne, fun huv ↦ ?_⟩
    have hbit := validPartMasks_bit_partition ht (K6Tables.pairEdgeIdx u v)
      ((pairEdgeIdx_lt_iff u v).mpr huv)
    by_cases h0 : (m0 / 2 ^ K6Tables.pairEdgeIdx u v) % 2 = 1; · exact ⟨0, huv, h0⟩
    by_cases h1 : (m1 / 2 ^ K6Tables.pairEdgeIdx u v) % 2 = 1; · exact ⟨1, huv, h1⟩
    have := Nat.mod_lt (m0 / 2 ^ K6Tables.pairEdgeIdx u v) (by decide : 0 < 2)
    have := Nat.mod_lt (m1 / 2 ^ K6Tables.pairEdgeIdx u v) (by decide : 0 < 2)
    exact ⟨2, huv, show (m2 / 2 ^ K6Tables.pairEdgeIdx u v) % 2 = 1 by omega⟩
  · rcases isValidPartMasks_iff.mp ht with ⟨-, hc0, hc1, hc2, hn0, hn1, hn2⟩
    have ht0 := (isTree_graphOfMask_iff m0).mpr ⟨hc0, hn0⟩
    have ht1 := (isTree_graphOfMask_iff m1).mpr ⟨hc1, hn1⟩
    have ht2 := (isTree_graphOfMask_iff m2).mpr ⟨hc2, hn2⟩
    refine ⟨EdgePartition.isHomogeneous_def _ |>.mpr fun i j ↦ ?_,
      EdgePartition.isCycleFree_def _ |>.mpr fun i ↦ ?_⟩
    · have hc (c : Fin 3) : (graphOfMask (maskTripleAt m0 m1 m2 c)).edgeSet.ncard = 5 := by
        rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_graphOfMask]
        fin_cases c <;> [exact hc0; exact hc1; exact hc2]
      exact (hc i).trans (hc j).symm
    · fin_cases i <;> [exact ht0.isAcyclic; exact ht1.isAcyclic; exact ht2.isAcyclic]

/-- Encode an `EdgePartition (⊤ : SimpleGraph (Fin 6)) 3` as its triple of 15-bit masks. -/
noncomputable def masksOfEdgePartition (P : EdgePartition (⊤ : SimpleGraph (Fin 6)) 3) :
    Nat × Nat × Nat :=
  (@maskOfGraph (P.comp 0) (Classical.decRel _), @maskOfGraph (P.comp 1) (Classical.decRel _),
   @maskOfGraph (P.comp 2) (Classical.decRel _))

private lemma masksOfEdgePartition_valid (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3) :
    K6Tables.isValidPartMasks (masksOfEdgePartition P.1) = true := by
  classical
  have heq : masksOfEdgePartition P.1 =
      (maskOfGraph (P.1.comp 0), maskOfGraph (P.1.comp 1), maskOfGraph (P.1.comp 2)) :=
    Prod.ext (maskOfGraph_congr _ _ _)
      (Prod.ext (maskOfGraph_congr _ _ _) (maskOfGraph_congr _ _ _))
  rw [heq, isValidPartMasks_iff]
  have hsum : maskOfGraph (P.1.comp 0) + maskOfGraph (P.1.comp 1) +
      maskOfGraph (P.1.comp 2) = 32767 := by
    simp only [maskOfGraph_def, ← Finset.sum_add_distrib]
    rw [← (by decide : (∑ k : Fin 15, (2 : ℕ) ^ k.1) = 32767)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    obtain ⟨c, hc⟩ := P.1.exists_comp_adj (edgePair_ne k : (⊤ : SimpleGraph _).Adj _ _)
    have hunq (d : Fin 3) : (P.1.comp d).Adj (K6Tables.edgePair k).1 (K6Tables.edgePair k).2 ↔
        d = c := ⟨fun hd ↦ P.1.comp_adj_eq_of_adj hd hc, fun h ↦ h ▸ hc⟩
    fin_cases c <;> simp [hunq 0, hunq 1, hunq 2]
  have htree (c : Fin 3) : K6Tables.edgeCountMask (maskOfGraph (P.1.comp c)) = 5 ∧
      K6Tables.isConnMask (maskOfGraph (P.1.comp c)) = true := by
    rw [← isTree_graphOfMask_iff, graphOfMask_maskOfGraph]; exact P.comp_isTree c
  exact ⟨hsum, (htree 0).1, (htree 1).1, (htree 2).1, (htree 0).2, (htree 1).2, (htree 2).2⟩

/-- Equivalence between `HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3` and validated
15-bit mask triples `{t : Nat × Nat × Nat // K6Tables.isValidPartMasks t = true}`. -/
noncomputable def homCycleFreeK6EquivValidMasks :
    HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3 ≃
      {t : Nat × Nat × Nat // K6Tables.isValidPartMasks t = true} where
  toFun P := ⟨masksOfEdgePartition P.1, masksOfEdgePartition_valid P⟩
  invFun x := homCycleFreeOfValidMasks x.2
  left_inv P := Subtype.ext <| EdgePartition.ext_adj fun c u v ↦ by
    have h := congrArg (·.Adj u v) (@graphOfMask_maskOfGraph (P.1.comp c) (Classical.decRel _))
    fin_cases c <;> exact h.to_iff
  right_inv := fun ⟨⟨m0, m1, m2⟩, hx⟩ ↦ by
    have hsum := (isValidPartMasks_iff.mp hx).1
    have eqm (m : ℕ) (hm : m < 32768) : @maskOfGraph (graphOfMask m) (Classical.decRel _) = m :=
      (maskOfGraph_congr (graphOfMask m) _ _).trans (maskOfGraph_graphOfMask hm)
    exact Subtype.ext <| Prod.ext (eqm m0 (by omega))
      (Prod.ext (eqm m1 (by omega)) (eqm m2 (by omega)))

@[simp] theorem homCycleFreeK6EquivValidMasks_apply
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3) :
    (homCycleFreeK6EquivValidMasks P).1 = masksOfEdgePartition P.1 := by rfl

@[simp] theorem homCycleFreeK6EquivValidMasks_symm_comp
    {t : Nat × Nat × Nat} (ht : K6Tables.isValidPartMasks t = true) (c : Fin 3) :
    (homCycleFreeK6EquivValidMasks.symm ⟨t, ht⟩).1.comp c =
      graphOfMask (match c.1 with | 0 => t.1 | 1 => t.2.1 | _ => t.2.2) := by
  rcases t with ⟨_, _, _⟩; fin_cases c <;> rfl

theorem homCycleFreeK6EquivValidMasks_smul (σ : Equiv.Perm (Fin 6)) (τ : Equiv.Perm (Fin 3))
    (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3) :
    (homCycleFreeK6EquivValidMasks ((σ, τ) • P)).1 =
      K6Tables.applyActionMasks (codeOfPerm6 σ) (codeOfPerm3 τ)
        (homCycleFreeK6EquivValidMasks P).1 := by
  classical
  have hcomp (c : Fin 3) : @maskOfGraph (((σ, τ) • P).1.comp c) (Classical.decRel _) =
      K6Tables.permMask (codeOfPerm6 σ) (@maskOfGraph (P.1.comp (τ⁻¹ c)) (Classical.decRel _)) := by
    have hsmul : ((σ, τ) • P).1.comp c = (P.1.comp (τ⁻¹ c)).map σ.toEmbedding := by
      rw [homCycleFree_prod_smul_val, prod_smul_def, EdgePartition.comp_permColor,
        EdgePartition.comp_permVertexTop]
    let m_c := @maskOfGraph (P.1.comp (τ⁻¹ c)) (Classical.decRel _)
    have hgm : graphOfMask m_c = P.1.comp (τ⁻¹ c) :=
      @graphOfMask_maskOfGraph (P.1.comp (τ⁻¹ c)) (Classical.decRel _)
    rw [permMask_codeOfPerm6_eq_maskOfGraph σ m_c]
    exact (maskOfGraph_congr _ _ _).trans
      ((maskOfGraph_eq_of_eq (hsmul.trans (hgm ▸ rfl))).trans (maskOfGraph_congr _ _ _))
  simp only [homCycleFreeK6EquivValidMasks_apply, masksOfEdgePartition]
  rw [hcomp 0, hcomp 1, hcomp 2]; fin_cases τ <;> rfl

end PermAndPartitionBridges

section SixVertexTrees

/-- Path tree $I_6$ on `Fin 6`. -/
@[expose] def graphI6 : SimpleGraph (Fin 6) := graphOfMask (K6Tables.canonMask 0)
/-- Tree $E_6$ on `Fin 6` (central degree-3 vertex on a 5-vertex path). -/
@[expose] def graphE6 : SimpleGraph (Fin 6) := graphOfMask (K6Tables.canonMask 1)
/-- Tree $Y_6$ on `Fin 6` (end-branched degree-3 tree). -/
@[expose] def graphY6 : SimpleGraph (Fin 6) := graphOfMask (K6Tables.canonMask 2)
/-- Double-star tree $H_6$ on `Fin 6` (two adjacent degree-3 vertices). -/
@[expose] def graphH6 : SimpleGraph (Fin 6) := graphOfMask (K6Tables.canonMask 3)
/-- Tree $C_6$ on `Fin 6` (unique degree-4 vertex with one length-2 branch). -/
@[expose] def graphC6 : SimpleGraph (Fin 6) := graphOfMask (K6Tables.edgesMask K6Tables.canonCEdges)
/-- Star tree $S_6$ on `Fin 6` (central degree-5 vertex). -/
@[expose] def graphS6 : SimpleGraph (Fin 6) := graphOfMask (K6Tables.edgesMask K6Tables.canonSEdges)

/-- Enumeration of the six isomorphism types of 6-vertex, 5-edge cycle-free simple graphs:
`0 ↦ I_6, 1 ↦ Y_6, 2 ↦ E_6, 3 ↦ H_6, 4 ↦ C_6, 5 ↦ S_6`. -/
@[expose] def treeGraph6 (t : Fin 6) : SimpleGraph (Fin 6) :=
  graphOfMask <| match t.1 with
    | 0 => K6Tables.canonMask 0 | 1 => K6Tables.canonMask 2 | 2 => K6Tables.canonMask 1
    | 3 => K6Tables.canonMask 3 | 4 => K6Tables.edgesMask K6Tables.canonCEdges
    | _ => K6Tables.edgesMask K6Tables.canonSEdges

instance instDecidableRelTreeGraph6Adj (t : Fin 6) : DecidableRel (treeGraph6 t).Adj :=
  inferInstanceAs (DecidableRel (graphOfMask _).Adj)

@[simp] theorem treeGraph6_zero : treeGraph6 0 = graphI6 := by rfl
@[simp] theorem treeGraph6_one : treeGraph6 1 = graphY6 := by rfl
@[simp] theorem treeGraph6_two : treeGraph6 2 = graphE6 := by rfl
@[simp] theorem treeGraph6_three : treeGraph6 3 = graphH6 := by rfl
@[simp] theorem treeGraph6_four : treeGraph6 4 = graphC6 := by rfl
@[simp] theorem treeGraph6_five : treeGraph6 5 = graphS6 := by rfl

theorem treeGraph6_isTree (t : Fin 6) :
    (treeGraph6 t).IsAcyclic ∧ (treeGraph6 t).edgeSet.ncard = 5 ∧ (treeGraph6 t).IsTree := by
  let tm : Nat := match t.1 with
    | 0 => K6Tables.canonMask 0 | 1 => K6Tables.canonMask 2 | 2 => K6Tables.canonMask 1
    | 3 => K6Tables.canonMask 3 | 4 => K6Tables.edgesMask K6Tables.canonCEdges
    | _ => K6Tables.edgesMask K6Tables.canonSEdges
  have hv : K6Tables.edgeCountMask tm = 5 ∧ K6Tables.isConnMask tm = true := by
    have hc := K6Tables.canonMask_valid.2; have hcs := K6Tables.canonCS_valid
    fin_cases t <;> [exact ⟨(hc 0).1, (hc 0).2.1⟩; exact ⟨(hc 2).1, (hc 2).2.1⟩;
      exact ⟨(hc 1).1, (hc 1).2.1⟩; exact ⟨(hc 3).1, (hc 3).2.1⟩;
      exact ⟨hcs.2.1, hcs.2.2.1⟩; exact ⟨hcs.2.2.2.2.1, hcs.2.2.2.2.2⟩]
  have htr : (graphOfMask tm).IsTree := (isTree_graphOfMask_iff tm).mpr hv
  refine ⟨htr.isAcyclic, ?_, htr⟩; change (graphOfMask tm).edgeSet.ncard = 5
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_graphOfMask]; exact hv.1

private lemma iso_degree_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (v : V) : H.degree (φ v) = G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact (Finset.card_bij (fun u _ ↦ φ u) (fun u hu ↦ (H.mem_neighborFinset _ _).mpr
      (φ.map_adj_iff.mpr ((G.mem_neighborFinset _ _).mp hu)))
    (fun _ _ _ _ h ↦ φ.injective h) (fun w hw ↦ ⟨φ.symm w, (G.mem_neighborFinset _ _).mpr <|
      φ.map_adj_iff.mp (by simpa using (H.mem_neighborFinset _ _).mp hw), by simp⟩)).symm

private def treeSigMask (m : Nat) : ℕ × ℕ × ℕ × ℕ :=
  let r : List (Fin 6) := [0, 1, 2, 3, 4, 5]
  (r.countP (K6Tables.degMask m · == 5), r.countP (K6Tables.degMask m · == 4),
   r.countP (K6Tables.degMask m · == 3), r.countP fun v ↦ (K6Tables.degMask m v == 1) &&
     r.any fun u ↦ (v != u) && ((m / 2 ^ K6Tables.pairEdgeIdx v u) % 2 == 1) &&
       (K6Tables.degMask m u == 3))

private lemma treeSigMask_iso {m₁ m₂ : Nat} (φ : graphOfMask m₁ ≃g graphOfMask m₂) :
    treeSigMask m₁ = treeSigMask m₂ := by
  let r : List (Fin 6) := [0, 1, 2, 3, 4, 5]
  have hr_mem : ∀ x : Fin 6, x ∈ r := by decide
  have hr_nd : r.Nodup := by decide
  have hperm : (r.map φ.toEquiv).Perm r :=
    (List.perm_ext_iff_of_nodup (hr_nd.map φ.injective) hr_nd).mpr fun x ↦
      ⟨fun _ ↦ hr_mem x, fun _ ↦ List.mem_map.mpr ⟨φ.symm x, hr_mem _, φ.apply_symm_apply x⟩⟩
  have hcnt (p q : Fin 6 → Bool) (hpq : ∀ v, p v = q (φ v)) : r.countP p = r.countP q := by
    rw [show p = q ∘ φ.toEquiv from funext hpq, ← List.countP_map, hperm.countP_eq]
  have hd (v : Fin 6) : K6Tables.degMask m₁ v = K6Tables.degMask m₂ (φ v) := by
    rw [degMask_eq_degree, degMask_eq_degree, iso_degree_eq φ v]
  have hadj {m : Nat} {a b : Fin 6} : ((a != b) && ((m / 2 ^ K6Tables.pairEdgeIdx a b) % 2 == 1))
      = true ↔ (graphOfMask m).Adj a b := by
    rw [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, graphOfMask_adj]
  have hdeg (d : ℕ) := hcnt (fun v ↦ K6Tables.degMask m₁ v == d)
    (fun v ↦ K6Tables.degMask m₂ v == d) fun v ↦ by simp only [hd v]
  have h1 := hcnt
    (fun v ↦ (K6Tables.degMask m₁ v == 1) && r.any fun u ↦ (v != u) &&
      ((m₁ / 2 ^ K6Tables.pairEdgeIdx v u) % 2 == 1) && (K6Tables.degMask m₁ u == 3))
    (fun v ↦ (K6Tables.degMask m₂ v == 1) && r.any fun u ↦ (v != u) &&
      ((m₂ / 2 ^ K6Tables.pairEdgeIdx v u) % 2 == 1) && (K6Tables.degMask m₂ u == 3))
    fun v ↦ by
      rw [hd v]; congr 1; rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      refine ⟨fun ⟨u, _, hu⟩ ↦ ⟨φ u, hr_mem _, ?_⟩, fun ⟨w, _, hw⟩ ↦ ⟨φ.symm w, hr_mem _, ?_⟩⟩
      · rw [Bool.and_eq_true, hadj, beq_iff_eq] at hu ⊢; exact ⟨φ.map_adj_iff.mpr hu.1, hd u ▸ hu.2⟩
      · rw [Bool.and_eq_true, hadj, beq_iff_eq] at hw ⊢
        have hw1 : (graphOfMask m₁).Adj (φ.symm (φ v)) (φ.symm w) := φ.symm.map_adj_iff.mpr hw.1
        rw [φ.symm_apply_apply] at hw1
        exact ⟨hw1, (hd (φ.symm w)).trans (by rw [φ.apply_symm_apply]; exact hw.2)⟩
  exact Prod.ext (hdeg 5) (Prod.ext (hdeg 4) (Prod.ext (hdeg 3) h1))

private def treeMask6 (t : Fin 6) : Nat :=
  match t.1 with
  | 0 => K6Tables.canonMask 0 | 1 => K6Tables.canonMask 2 | 2 => K6Tables.canonMask 1
  | 3 => K6Tables.canonMask 3 | 4 => 3617 | _ => 31

private def treeSigExpected (t : Fin 6) : ℕ × ℕ × ℕ × ℕ :=
  match t.1 with
  | 0 => (0, 0, 0, 0) | 1 => (0, 0, 1, 2) | 2 => (0, 0, 1, 1)
  | 3 => (0, 0, 2, 4) | 4 => (0, 1, 0, 0) | _ => (1, 0, 0, 0)

theorem treeGraph6_noniso {t₁ t₂ : Fin 6} (hne : t₁ ≠ t₂) :
    IsEmpty (treeGraph6 t₁ ≃g treeGraph6 t₂) := ⟨fun φ ↦ by
  have htg (t : Fin 6) : treeGraph6 t = graphOfMask (treeMask6 t) := by
    have hc := K6Tables.canonCS_valid.1; have hsc := K6Tables.canonCS_valid.2.2.2.1
    fin_cases t <;> simp [treeGraph6, treeMask6, hc, hsc]
  have hs : ∀ t : Fin 6, treeSigMask (treeMask6 t) = treeSigExpected t := by decide
  have hd : ∀ a b : Fin 6, a ≠ b → treeSigExpected a ≠ treeSigExpected b := by decide
  exact hd t₁ t₂ hne <| (hs t₁).symm.trans <|
    (treeSigMask_iso (htg t₁ ▸ htg t₂ ▸ φ)).trans (hs t₂)⟩

private def mapIso {V : Type*} (G : SimpleGraph V) (σ : Equiv.Perm V) :
    G ≃g G.map σ.toEmbedding :=
  { toEquiv := σ, map_rel_iff' := fun {a b} ↦ by
      rw [map_adj]; simp only [Equiv.coe_toEmbedding]
      exact ⟨fun ⟨x, y, h, hx, hy⟩ ↦ σ.injective hx ▸ σ.injective hy ▸ h,
        fun h ↦ ⟨a, b, h, rfl, rfl⟩⟩ }

private lemma ncard_edgeSet_congr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  have himg : Sym2.map φ '' G.edgeSet = H.edgeSet := by
    ext y; induction y using Sym2.inductionOn with | hf a b =>
      simp only [Set.mem_image, mem_edgeSet]
      refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hab ↦ ⟨s(φ.symm a, φ.symm b), φ.symm.map_rel_iff.mpr hab,
        by simp⟩⟩
      induction x using Sym2.inductionOn with | hf i j =>
        rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact φ.map_rel_iff.mpr hx
        · exact (φ.map_rel_iff.mpr hx).symm
  rw [← Set.ncard_image_of_injective G.edgeSet (Sym2.map.injective φ.injective), himg]

private def coversMask (m : Nat) (es : List (Fin 6 × Fin 6)) : Bool :=
  (List.finRange 6).all fun i ↦ (List.finRange 6).all fun j ↦
    !decide ((graphOfMask m).Adj i j) || es.any fun p ↦ decide ((i, j) = p ∨ (i, j) = (p.2, p.1))

private lemma iso_of_perm {H : SimpleGraph (Fin 6)} (hH : H.edgeSet.ncard = 5)
    {m : Nat} (hm : K6Tables.edgeCountMask m = 5) (e : Equiv.Perm (Fin 6))
    {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 : Fin 6} (e1 : H.Adj (e a1) (e b1))
    (e2 : H.Adj (e a2) (e b2)) (e3 : H.Adj (e a3) (e b3)) (e4 : H.Adj (e a4) (e b4))
    (e5 : H.Adj (e a5) (e b5))
    (hc : coversMask m [(a1, b1), (a2, b2), (a3, b3), (a4, b4), (a5, b5)] = true) :
    Nonempty (H ≃g graphOfMask m) := by
  have hle : (graphOfMask m).map e.toEmbedding ≤ H := fun a b hab ↦ by
    rw [map_adj] at hab; rcases hab with ⟨i, j, hij, rfl, rfl⟩; simp only [Equiv.coe_toEmbedding]
    have hj := List.all_eq_true.mp (List.all_eq_true.mp hc i (List.mem_finRange i)) j
      (List.mem_finRange j)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, hij, not_true_eq_false,
      false_or, List.any_eq_true, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hj
    rcases hj with ⟨p, hp, hxy⟩
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first | exact e1 | exact e1.symm | exact e2 | exact e2.symm | exact e3 | exact e3.symm |
        exact e4 | exact e4.symm | exact e5 | exact e5.symm
  have hcardM : ((graphOfMask m).map e.toEmbedding).edgeSet.ncard = 5 := by
    rw [← ncard_edgeSet_congr (mapIso (graphOfMask m) e), ← coe_edgeFinset, Set.ncard_coe_finset,
      card_edgeFinset_graphOfMask, hm]
  exact ⟨(edgeSet_inj.mp (Set.eq_of_subset_of_ncard_le (edgeSet_mono hle)
    (by rw [hcardM, hH])) ▸ mapIso (graphOfMask m) e).symm⟩

private noncomputable def permOfPrefix (l : List (Fin 6)) (hnd : l.Nodup) :
    {e : Equiv.Perm (Fin 6) // ∀ (i : Fin 6) (hi : i.1 < l.length), e i = l[i.1]} := by
  let l' := l ++ (List.finRange 6).filter (· ∉ l)
  have hnd' : l'.Nodup := hnd.append ((List.nodup_finRange 6).filter _) fun x hx hy ↦
    (by simpa using (List.mem_filter.mp hy).2 : x ∉ l) hx
  have hlen : l'.length = 6 := by
    have hc : l'.toFinset = univ := eq_univ_iff_forall.mpr fun z ↦
      List.mem_toFinset.mpr (by by_cases hz : z ∈ l <;> simp [l', hz, List.mem_finRange])
    simpa [hc] using (List.toFinset_card_of_nodup hnd').symm
  let f (i : Fin 6) : Fin 6 := l'[i.1]'(by omega)
  have hinj : Function.Injective f := fun i j hij ↦ by
    have hidx : (⟨i.1, by omega⟩ : Fin l'.length) = ⟨j.1, by omega⟩ :=
      (List.nodup_iff_injective_get.mp hnd') hij
    exact Fin.ext (congrArg (Fin.val : Fin l'.length → ℕ) hidx)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj),
    fun i hi ↦ List.getElem_append_left hi⟩

private lemma walk_mem_of_closed {H : SimpleGraph (Fin 6)} {S : Finset (Fin 6)}
    (hcl : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S) : ∀ {u w : Fin 6}, H.Walk u w → u ∈ S → w ∈ S
  | _, _, .nil, hu => hu | _, _, .cons hadj q, hu => walk_mem_of_closed hcl q (hcl _ hu _ hadj)

private lemma no_proper_closed {H : SimpleGraph (Fin 6)} (hconn : H.Connected)
    (S : Finset (Fin 6)) (hne : S.Nonempty) (hlt : #S < 6)
    (hcl : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S) : False := by
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := univ) (by simpa)
  obtain ⟨a, ha⟩ := hne; obtain ⟨p⟩ := hconn.preconnected a w
  exact hw (walk_mem_of_closed hcl p ha)

/-- Any simple cycle-free graph on 6 vertices with 5 edges is isomorphic to one of the six
canonical trees `I_6, Y_6, E_6, H_6, C_6, S_6`. -/
theorem isAcyclic_six_verts_five_edges_iso {V : Type*} [Fintype V] (hV : Fintype.card V = 6)
    (G : SimpleGraph V) (hacyc : G.IsAcyclic) (hedges : G.edgeSet.ncard = 5) :
    Nonempty (G ≃g graphI6) ∨ Nonempty (G ≃g graphY6) ∨ Nonempty (G ≃g graphE6) ∨
      Nonempty (G ≃g graphH6) ∨ Nonempty (G ≃g graphC6) ∨ Nonempty (G ≃g graphS6) := by
  classical
  let e₀ : Fin 6 ≃ V := (Fintype.equivFinOfCardEq hV).symm
  let H : SimpleGraph (Fin 6) := G.comap e₀
  let iso₀ : H ≃g G := { toEquiv := e₀, map_rel_iff' := Iff.rfl }
  have hH_ncard : H.edgeSet.ncard = 5 := (ncard_edgeSet_congr iso₀).trans hedges
  have hH_ef : #H.edgeFinset = 5 := by rw [← Set.ncard_coe_finset, coe_edgeFinset, hH_ncard]
  have htree : H.IsTree := isTree_of_isAcyclic_ncard_edgeSet (iso₀.isAcyclic_iff.mpr hacyc)
    (by simp [hH_ncard])
  have hdeg_pos (v : Fin 6) : 1 ≤ H.degree v := by
    obtain ⟨w, hvw⟩ : ∃ w : Fin 6, v ≠ w := ⟨if v = 0 then 1 else 0, by fin_cases v <;> decide⟩
    obtain ⟨p⟩ := htree.connected.preconnected v w
    cases p with | nil => exact absurd rfl hvw | cons hadj _ =>
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, (H.mem_neighborFinset _ _).mpr hadj⟩
  have hdeg_le5 (v : Fin 6) : H.degree v ≤ 5 := by
    have := H.degree_lt_card_verts v; simp at this; omega
  have hsum_deg : ∑ v : Fin 6, H.degree v = 10 := by
    rw [H.sum_degrees_eq_twice_card_edges, hH_ef]
  obtain ⟨u, _, hmax⟩ := Finset.exists_max_image univ (fun v ↦ H.degree v) univ_nonempty
  have hu_ge2 : 2 ≤ H.degree u := by
    have a0 := hmax 0 (mem_univ _); have a1 := hmax 1 (mem_univ _); have a2 := hmax 2 (mem_univ _)
    have a3 := hmax 3 (mem_univ _); have a4 := hmax 4 (mem_univ _); have a5 := hmax 5 (mem_univ _)
    rw [Fin.sum_univ_six] at hsum_deg; omega
  suffices hH : Nonempty (H ≃g graphI6) ∨ Nonempty (H ≃g graphY6) ∨ Nonempty (H ≃g graphE6) ∨
      Nonempty (H ≃g graphH6) ∨ Nonempty (H ≃g graphC6) ∨ Nonempty (H ≃g graphS6) from
    hH.imp (Nonempty.map iso₀.symm.trans) <| Or.imp (Nonempty.map iso₀.symm.trans) <|
      Or.imp (Nonempty.map iso₀.symm.trans) <| Or.imp (Nonempty.map iso₀.symm.trans) <|
      Or.imp (Nonempty.map iso₀.symm.trans) (Nonempty.map iso₀.symm.trans)
  let N := H.neighborFinset u; have huN : u ∉ N := notMem_neighborFinset_self H u
  have nmem_ne {z w : Fin 6} (hz : z ∉ N) (hw : w ∈ N) : z ≠ w := fun h ↦ hz (h ▸ hw)
  have hu_cases : H.degree u = 5 ∨ H.degree u = 4 ∨ H.degree u = 3 ∨ H.degree u = 2 := by
    have := hdeg_le5 u; omega
  rcases hu_cases with hu5 | hu4 | hu3 | hu2
  · right; right; right; right; right
    obtain ⟨e, he⟩ := permOfPrefix [u] (List.nodup_singleton u)
    have he0 : e 0 = u := he 0 (by simp)
    have hadj (j : Fin 6) (hj : j ≠ 0) : H.Adj (e 0) (e j) := by
      rw [he0]; apply (H.mem_neighborFinset _ _).mp; change e j ∈ N
      have hN : N = univ.erase u := eq_of_subset_of_card_le (subset_erase.mpr ⟨subset_univ _, huN⟩)
        (by rw [card_neighborFinset_eq_degree, hu5, card_erase_of_mem (mem_univ u)]; rfl)
      rw [hN]; exact mem_erase.mpr ⟨he0 ▸ e.injective.ne hj, mem_univ _⟩
    exact iso_of_perm hH_ncard K6Tables.canonCS_valid.2.2.2.2.1 e (hadj 1 (by decide))
      (hadj 2 (by decide)) (hadj 3 (by decide)) (hadj 4 (by decide))
      (hadj 5 (by decide)) (by decide)
  · right; right; right; right; left
    have hN : #N = 4 := by rw [card_neighborFinset_eq_degree, hu4]
    obtain ⟨w, hw_eq⟩ := card_eq_one.mp (show #(univ \ insert u N) = 1 by
      rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem huN, hN]; rfl)
    have hw_mem : w ≠ u ∧ w ∉ N := by
      simpa [mem_sdiff, mem_insert] using (hw_eq ▸ mem_singleton_self w : w ∈ univ \ insert u N)
    obtain ⟨x, hx_w⟩ := Finset.card_pos.mp (card_neighborFinset_eq_degree H w ▸ hdeg_pos w)
    have hwx : H.Adj w x := (H.mem_neighborFinset _ _).mp hx_w
    have hxN : x ∈ N := by
      by_contra hxnot
      have hxu : x ≠ u := fun h ↦ hw_mem.2 ((H.mem_neighborFinset _ _).mpr (h ▸ hwx.symm))
      have hx_sd : x ∈ univ \ insert u N := mem_sdiff.mpr ⟨mem_univ _, by simp [hxu, hxnot]⟩
      rw [hw_eq] at hx_sd; exact hwx.ne (mem_singleton.mp hx_sd).symm
    obtain ⟨e, he⟩ := permOfPrefix [w, x, u] (by simp [hwx.ne, hw_mem.1, (nmem_ne huN hxN).symm])
    have e0 : e 0 = w := he 0 (by simp); have e1 : e 1 = x := he 1 (by simp)
    have e2 : e 2 = u := he 2 (by simp)
    have hadj (j : Fin 6) (hj0 : j ≠ 0) (hj2 : j ≠ 2) : H.Adj (e 2) (e j) := by
      rw [e2]; apply (H.mem_neighborFinset _ _).mp; change e j ∈ N; by_contra hnj
      have hj_sd : e j ∈ univ \ insert u N :=
        mem_sdiff.mpr ⟨mem_univ _, by simp [e2 ▸ e.injective.ne hj2, hnj]⟩
      rw [hw_eq] at hj_sd; exact (e.injective.ne hj0) ((mem_singleton.mp hj_sd).trans e0.symm)
    exact iso_of_perm hH_ncard K6Tables.canonCS_valid.2.1 e (e0 ▸ e1 ▸ hwx)
      (e1 ▸ e2 ▸ ((H.mem_neighborFinset _ _).mp hxN).symm)
      (hadj 3 (by decide) (by decide)) (hadj 4 (by decide) (by decide))
      (hadj 5 (by decide) (by decide)) (by decide)
  · have hN : #N = 3 := by rw [card_neighborFinset_eq_degree, hu3]
    obtain ⟨a, b, hab_ne, hR_eq⟩ := card_eq_two.mp (show #(univ \ insert u N) = 2 by
      rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem huN, hN]; rfl)
    have haR : a ≠ u ∧ a ∉ N := by
      simpa [mem_sdiff, mem_insert] using (hR_eq ▸ mem_insert_self a {b} : a ∈ univ \ insert u N)
    have hbR : b ≠ u ∧ b ∉ N := by
      simpa [mem_sdiff, mem_insert] using
        (hR_eq ▸ mem_insert_of_mem (mem_singleton_self b) : b ∈ univ \ insert u N)
    have inN {z : Fin 6} (hzu : z ≠ u) (hza : z ≠ a) (hzb : z ≠ b) : H.Adj u z := by
      apply (H.mem_neighborFinset _ _).mp; change z ∈ N; by_contra hnz
      have hz : z ∈ univ \ insert u N := mem_sdiff.mpr ⟨mem_univ z, by simp [hzu, hnz]⟩
      rw [hR_eq] at hz; rcases mem_insert.mp hz with rfl | hzb'
      · exact hza rfl
      · exact hzb (mem_singleton.mp hzb')
    by_cases hab_adj : H.Adj a b
    · right; left
      have hex : ∃ x ∈ N, H.Adj x a ∨ H.Adj x b := by
        by_contra hno
        refine no_proper_closed htree.connected (insert u N) ⟨u, mem_insert_self u N⟩
          (by rw [card_insert_of_notMem huN, hN]; decide) fun x hx y hxy ↦ ?_
        by_contra hy_out; rcases mem_insert.mp hx with rfl | hxN
        · exact hy_out (mem_insert_of_mem ((H.mem_neighborFinset _ _).mpr hxy))
        · have hy_ab : y ∈ ({a, b} : Finset _) := hR_eq ▸ mem_sdiff.mpr ⟨mem_univ y, hy_out⟩
          rcases mem_insert.mp hy_ab with rfl | hyb
          · exact hno ⟨x, hxN, Or.inl hxy⟩
          · rw [mem_singleton.mp hyb] at hxy; exact hno ⟨x, hxN, Or.inr hxy⟩
      obtain ⟨x, hxN, hxab⟩ := hex
      have hmkY (r0 r1 : Fin 6) (hr01 : r0 ≠ r1) (hr0 : r0 ≠ u ∧ r0 ∉ N) (hr1 : r1 ≠ u ∧ r1 ∉ N)
          (hcov : ∀ z, z ≠ r0 → z ≠ r1 → z ≠ a ∧ z ≠ b) (e01 : H.Adj r0 r1) (e12 : H.Adj r1 x) :
          Nonempty (H ≃g graphY6) := by
        obtain ⟨e, he⟩ := permOfPrefix [r0, r1, x, u] (by
          simp [hr01, hr0.1, hr1.1, nmem_ne hr0.2 hxN, nmem_ne hr1.2 hxN, (nmem_ne huN hxN).symm])
        have p0 : e 0 = r0 := he 0 (by simp); have p1 : e 1 = r1 := he 1 (by simp)
        have p2 : e 2 = x := he 2 (by simp); have p3 : e 3 = u := he 3 (by simp)
        have hadj (j : Fin 6) (h0 : j ≠ 0) (h1 : j ≠ 1) (h3 : j ≠ 3) : H.Adj (e 3) (e j) := by
          have hc := hcov (e j) (p0 ▸ e.injective.ne h0) (p1 ▸ e.injective.ne h1)
          exact p3 ▸ inN (p3 ▸ e.injective.ne h3) hc.1 hc.2
        exact iso_of_perm hH_ncard (K6Tables.canonMask_valid.2 2).1 e (p0 ▸ p1 ▸ e01)
          (p1 ▸ p2 ▸ e12) (p2 ▸ p3 ▸ ((H.mem_neighborFinset _ _).mp hxN).symm)
          (hadj 4 (by decide) (by decide) (by decide)) (hadj 5 (by decide) (by decide) (by decide))
          (by decide)
      rcases hxab with hxa | hxb
      · exact hmkY b a hab_ne.symm hbR haR (fun _ h1 h2 ↦ ⟨h2, h1⟩) hab_adj.symm hxa.symm
      · exact hmkY a b hab_ne haR hbR (fun _ h1 h2 ↦ ⟨h1, h2⟩) hab_adj hxb.symm
    · have memN {q r : Fin 6} (hq : q ≠ u ∧ q ∉ N) (hqr : ¬ H.Adj q r)
          (hR : univ \ insert u N = {q, r}) : ∃ x ∈ N, H.Adj q x := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (card_neighborFinset_eq_degree H q ▸ hdeg_pos q)
        have hqx : H.Adj q x := (H.mem_neighborFinset _ _).mp hx
        refine ⟨x, ?_, hqx⟩; by_contra hnx
        have hxu : x ≠ u := fun h ↦ hq.2 ((H.mem_neighborFinset _ _).mpr (h ▸ hqx.symm))
        have hx_qr : x ∈ ({q, r} : Finset _) := hR ▸ mem_sdiff.mpr ⟨mem_univ _, by simp [hxu, hnx]⟩
        rcases mem_insert.mp hx_qr with rfl | hxr
        · exact hqx.ne rfl
        · exact hqr (mem_singleton.mp hxr ▸ hqx)
      obtain ⟨x, hxN, hax'⟩ := memN haR hab_adj hR_eq
      obtain ⟨y, hyN, hby'⟩ := memN hbR (fun h ↦ hab_adj h.symm) (pair_comm a b ▸ hR_eq)
      by_cases hxy : x = y
      · subst hxy; right; right; right; left
        obtain ⟨e, he⟩ := permOfPrefix [u, x, a, b] (by
          simp [nmem_ne huN hxN, haR.1.symm, hbR.1.symm, (nmem_ne haR.2 hxN).symm,
            (nmem_ne hbR.2 hxN).symm, hab_ne])
        let τ : Equiv.Perm (Fin 6) := Equiv.swap 2 4 * Equiv.swap 3 5
        let σ : Equiv.Perm (Fin 6) := e * τ
        have sw (k t : Fin 6) (h : τ k = t) : σ k = e t := by change e (τ k) = e t; rw [h]
        have s0 : σ 0 = u := (sw 0 0 (by decide)).trans (he 0 (by simp))
        have s1 : σ 1 = x := (sw 1 1 (by decide)).trans (he 1 (by simp))
        have s4 : σ 4 = a := (sw 4 2 (by decide)).trans (he 2 (by simp))
        have s5 : σ 5 = b := (sw 5 3 (by decide)).trans (he 3 (by simp))
        have hadj (j : Fin 6) (h0 : j ≠ 0) (h4 : j ≠ 4) (h5 : j ≠ 5) : H.Adj (σ 0) (σ j) :=
          s0 ▸ inN (s0 ▸ σ.injective.ne h0) (s4 ▸ σ.injective.ne h4) (s5 ▸ σ.injective.ne h5)
        exact iso_of_perm hH_ncard (K6Tables.canonMask_valid.2 3).1 σ
          (s0 ▸ s1 ▸ (H.mem_neighborFinset _ _).mp hxN) (hadj 2 (by decide) (by decide) (by decide))
          (hadj 3 (by decide) (by decide) (by decide)) (s1 ▸ s4 ▸ hax'.symm)
          (s1 ▸ s5 ▸ hby'.symm) (by decide)
      · right; right; left
        obtain ⟨e, he⟩ := permOfPrefix [a, x, u, y, b] (by
          simp [haR.1, hbR.1.symm, hab_ne, hxy, nmem_ne haR.2 hxN, nmem_ne haR.2 hyN,
            (nmem_ne hbR.2 hxN).symm, (nmem_ne hbR.2 hyN).symm,
            (nmem_ne huN hxN).symm, nmem_ne huN hyN])
        have s0 : e 0 = a := he 0 (by simp); have s1 : e 1 = x := he 1 (by simp)
        have s2 : e 2 = u := he 2 (by simp); have s3 : e 3 = y := he 3 (by simp)
        have s4 : e 4 = b := he 4 (by simp)
        have s5_adj : H.Adj (e 2) (e 5) :=
          s2 ▸ inN (s2 ▸ e.injective.ne (by decide)) (s0 ▸ e.injective.ne (by decide))
            (s4 ▸ e.injective.ne (by decide))
        exact iso_of_perm hH_ncard (K6Tables.canonMask_valid.2 1).1 e (s0 ▸ s1 ▸ hax')
          (s1 ▸ s2 ▸ ((H.mem_neighborFinset _ _).mp hxN).symm)
          (s2 ▸ s3 ▸ (H.mem_neighborFinset _ _).mp hyN) (s3 ▸ s4 ▸ hby'.symm) s5_adj (by decide)
  · left
    have hle2 (v : Fin 6) : H.degree v ≤ 2 := (hmax v (mem_univ v)).trans hu2.le
    have hex1 : ∃ v0 : Fin 6, H.degree v0 = 1 := by
      by_contra hno; push Not at hno
      have hd2 (v : Fin 6) : H.degree v = 2 := by
        have := hdeg_pos v; have := hle2 v; have := hno v; omega
      simp [hd2] at hsum_deg
    obtain ⟨v0, hv0_deg⟩ := hex1
    obtain ⟨v1, hv1_eq⟩ := card_eq_one.mp (card_neighborFinset_eq_degree H v0 ▸ hv0_deg)
    have h01 : H.Adj v0 v1 := (H.mem_neighborFinset _ _).mp (hv1_eq ▸ mem_singleton_self v1)
    have hchain : ∀ k ≤ 4, ∃ (a b : Fin 6) (r : List (Fin 6)), (a :: b :: r).length = k + 2 ∧
        (a :: b :: r).Nodup ∧ H.Adj a b ∧ (b :: r).IsChain H.Adj ∧
        ∀ x ∈ b :: r, ∀ y, H.Adj x y → y ∈ a :: b :: r := by
      intro k hk; induction k with
      | zero =>
        refine ⟨v1, v0, [], rfl, by simp [h01.ne.symm], h01.symm, List.IsChain.singleton _, ?_⟩
        intro x hx y hxy; rw [List.mem_singleton.mp hx] at hxy
        simp [mem_singleton.mp (hv1_eq ▸ (H.mem_neighborFinset _ _).mpr hxy : y ∈ {v1})]
      | succ n ih =>
        obtain ⟨a, b, r, hlen, hnd, hab, hch, hcl⟩ := ih (by omega)
        have hex_next : ∃ c : Fin 6, c ∉ a :: b :: r ∧ H.Adj a c := by
          by_contra hno; push Not at hno
          refine no_proper_closed htree.connected (a :: b :: r).toFinset
            ⟨a, List.mem_toFinset.mpr (by simp)⟩
            (by rw [List.toFinset_card_of_nodup hnd, hlen]; omega) fun x hx y hxy ↦ ?_
          rw [List.mem_toFinset] at hx ⊢
          rcases List.mem_cons.mp hx with rfl | hxr
          · by_contra hny; exact hno y hny hxy
          · exact hcl x hxr y hxy
        obtain ⟨c, hc_not, hac⟩ := hex_next
        refine ⟨c, a, b :: r, by simp [hlen], List.nodup_cons.mpr ⟨hc_not, hnd⟩, hac.symm,
          List.IsChain.cons_cons hab hch, fun x hx y hxy ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxr
        · have hsub : ({b, c} : Finset _) ⊆ H.neighborFinset x := fun t ht ↦ by
            rcases mem_insert.mp ht with rfl | ht'
            · exact (H.mem_neighborFinset _ _).mpr hab
            · rw [mem_singleton.mp ht']; exact (H.mem_neighborFinset _ _).mpr hac
          have hbc : b ≠ c := fun h ↦ hc_not (h ▸ by simp)
          have heq_nb := eq_of_subset_of_card_le hsub
            (by rw [card_neighborFinset_eq_degree, card_pair hbc]; exact hle2 x)
          have hy : y ∈ ({b, c} : Finset _) := heq_nb ▸ (H.mem_neighborFinset _ _).mpr hxy
          rcases mem_insert.mp hy with rfl | hyc <;> simp_all
        · exact List.mem_cons_of_mem c (hcl x hxr y hxy)
    obtain ⟨a, b, r, hlen, hnd, hab, hch, _⟩ := hchain 4 le_rfl
    rcases r with _ | ⟨v3, _ | ⟨v2, _ | ⟨v1', _ | ⟨v0', _ | _⟩⟩⟩⟩ <;> simp at hlen
    obtain ⟨ebc, ec2, e21, e10, -⟩ :=
      (by simpa [List.isChain_cons_cons] using hch : H.Adj _ _ ∧ H.Adj _ _ ∧ H.Adj _ _ ∧
        H.Adj _ _ ∧ True)
    obtain ⟨e, he⟩ := permOfPrefix [a, b, v3, v2, v1', v0'] hnd
    have e0 : e 0 = a := he 0 (by simp); have e1 : e 1 = b := he 1 (by simp)
    have e2 : e 2 = v3 := he 2 (by simp); have e3 : e 3 = v2 := he 3 (by simp)
    have e4 : e 4 = v1' := he 4 (by simp); have e5 : e 5 = v0' := he 5 (by simp)
    exact iso_of_perm hH_ncard (K6Tables.canonMask_valid.2 0).1 e (e0 ▸ e1 ▸ hab) (e1 ▸ e2 ▸ ebc)
      (e2 ▸ e3 ▸ ec2) (e3 ▸ e4 ▸ e21) (e4 ▸ e5 ▸ e10) (by decide)

end SixVertexTrees

section DegreeObstructionAndCanonAut

theorem EdgePartition.sum_degree_comp {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (P : EdgePartition G k)
    [∀ i, DecidableRel (P.comp i).Adj] (v : V) :
    ∑ i : Fin k, (P.comp i).degree v = G.degree v := by
  classical
  simp_rw [← card_neighborFinset_eq_degree]
  have hbi : univ.biUnion (fun i ↦ (P.comp i).neighborFinset v) = G.neighborFinset v := by
    ext w; simp only [mem_biUnion, mem_univ, true_and, mem_neighborFinset]
    exact ⟨fun ⟨i, hi⟩ ↦ P.comp_le i hi, fun h ↦ P.exists_comp_adj h⟩
  have hdisj : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun i ↦ (P.comp i).neighborFinset v) := fun i _ j _ hij ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro w hi hj
    exact SimpleGraph.disjoint_left.mp (P.pairwise_disjoint hij) v w
      (((P.comp i).mem_neighborFinset _ _).mp hi) (((P.comp j).mem_neighborFinset _ _).mp hj)
  rw [← hbi, card_biUnion hdisj]

namespace HomCycleFreePartition

theorem degree_comp_le_three (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3)
    (c : Fin 3) (v : Fin 6) [DecidableRel (P.1.comp c).Adj] :
    (P.1.comp c).degree v ≤ 3 := by
  have hdeg_ncard (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] :
      G.degree v = (G.neighborSet v).ncard := by
    simp only [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
  rw [hdeg_ncard]; classical
  have hsum : ∑ i : Fin 3, ((P.1.comp i).neighborSet v).ncard = 5 := by
    simp_rw [← hdeg_ncard]; simpa using P.1.sum_degree_comp v
  have hpos (i : Fin 3) : 1 ≤ ((P.1.comp i).neighborSet v).ncard := by
    rw [← hdeg_ncard]
    obtain ⟨w, hvw⟩ : ∃ w : Fin 6, v ≠ w := ⟨if v = 0 then 1 else 0, by fin_cases v <;> decide⟩
    obtain ⟨p⟩ := (P.comp_connected i).preconnected v w
    cases p with | nil => exact absurd rfl hvw | cons hadj _ =>
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, ((P.1.comp i).mem_neighborFinset _ _).mpr hadj⟩
  have p0 := hpos 0; have p1 := hpos 1; have p2 := hpos 2
  rw [Fin.sum_univ_three] at hsum; fin_cases c <;> dsimp <;> omega

private lemma not_iso_of_deg_ge4 (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3)
    (c : Fin 3) {m : Nat} {v : Fin 6} (hdeg : 4 ≤ K6Tables.degMask m v) :
    ¬ Nonempty (P.1.comp c ≃g graphOfMask m) := fun ⟨φ⟩ ↦ by
  let _ : DecidableRel (P.1.comp c).Adj := Classical.decRel _
  have hle := P.degree_comp_le_three c (φ.symm v)
  have hiso := iso_degree_eq φ (φ.symm v)
  rw [φ.apply_symm_apply v, ← degMask_eq_degree] at hiso; omega

theorem not_nonempty_iso_graphC6 (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3)
    (c : Fin 3) : ¬ Nonempty (P.1.comp c ≃g graphC6) :=
  not_iso_of_deg_ge4 P c (v := 2) (by rw [K6Tables.canonCS_valid.1]; decide)

theorem not_nonempty_iso_graphS6 (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3)
    (c : Fin 3) : ¬ Nonempty (P.1.comp c ≃g graphS6) :=
  not_iso_of_deg_ge4 P c (v := 0) (by rw [K6Tables.canonCS_valid.2.2.2.1]; decide)

theorem exists_canonMask_perm (P : HomCycleFreePartition (⊤ : SimpleGraph (Fin 6)) 3)
    (c : Fin 3) :
    ∃ (t : Fin 4) (σ : Equiv.Perm (Fin 6)),
      P.1.comp c = (graphOfMask (K6Tables.canonMask t)).map σ.toEmbedding := by
  have hiso := isAcyclic_six_verts_five_edges_iso (Fintype.card_fin 6)
    (P.1.comp c) ((EdgePartition.isCycleFree_iff P.1).mp P.2.2 c) (P.comp_ncard_edgeSet c)
  have hmap (t : Fin 4) (h : Nonempty (P.1.comp c ≃g graphOfMask (K6Tables.canonMask t))) :
      ∃ σ : Equiv.Perm (Fin 6),
        P.1.comp c = (graphOfMask (K6Tables.canonMask t)).map σ.toEmbedding := by
    obtain ⟨φ⟩ := h; refine ⟨φ.toEquiv.symm, ?_⟩
    ext u v; rw [map_adj]; simp only [Equiv.coe_toEmbedding]
    exact ⟨fun huv ↦ ⟨φ u, φ v, φ.map_rel_iff.mpr huv, φ.toEquiv.symm_apply_apply u,
        φ.toEquiv.symm_apply_apply v⟩,
      fun ⟨a, b, hab, ha, hb⟩ ↦ ha ▸ hb ▸ φ.symm.map_rel_iff.mpr hab⟩
  rcases hiso with h0 | h1 | h2 | h3 | h4 | h5
  · obtain ⟨σ, hσ⟩ := hmap 0 h0; exact ⟨0, σ, hσ⟩
  · obtain ⟨σ, hσ⟩ := hmap 2 h1; exact ⟨2, σ, hσ⟩
  · obtain ⟨σ, hσ⟩ := hmap 1 h2; exact ⟨1, σ, hσ⟩
  · obtain ⟨σ, hσ⟩ := hmap 3 h3; exact ⟨3, σ, hσ⟩
  · exact absurd h4 (P.not_nonempty_iso_graphC6 c)
  · exact absurd h5 (P.not_nonempty_iso_graphS6 c)

end HomCycleFreePartition

private def pairs6 : List (Fin 6 × Fin 6) :=
  (List.finRange 6).flatMap fun x ↦ (List.finRange 6).map (x, ·)

private def ok01 (t : Fin 4) (p : Fin 6 × Fin 6) : Bool :=
  let m := K6Tables.canonMask t
  (p.1 != p.2) && (K6Tables.degMask m p.1 == K6Tables.degMask m 0) &&
    (K6Tables.degMask m p.2 == K6Tables.degMask m 1) &&
    ((m / 2 ^ K6Tables.pairEdgeIdx p.1 p.2) % 2 == (m / 2 ^ K6Tables.pairEdgeIdx 0 1) % 2)

private def ok23 (t : Fin 4) (p q : Fin 6 × Fin 6) : Bool :=
  let m := K6Tables.canonMask t
  (q.1 != q.2) && (q.1 != p.1) && (q.1 != p.2) && (q.2 != p.1) && (q.2 != p.2) &&
    (K6Tables.degMask m q.1 == K6Tables.degMask m 2) &&
    (K6Tables.degMask m q.2 == K6Tables.degMask m 3) &&
    ((m / 2 ^ K6Tables.pairEdgeIdx p.1 q.1) % 2 == (m / 2 ^ K6Tables.pairEdgeIdx 0 2) % 2) &&
    ((m / 2 ^ K6Tables.pairEdgeIdx p.2 q.1) % 2 == (m / 2 ^ K6Tables.pairEdgeIdx 1 2) % 2)

private def ok45 (t : Fin 4) (a : Fin 6 × Fin 6 × Fin 6 × Fin 6) (q : Fin 6 × Fin 6) : Bool :=
  let (a0, a1, a2, a3) := a
  (q.1 != q.2) && (q.1 != a0) && (q.1 != a1) && (q.1 != a2) && (q.1 != a3) && (q.2 != a0) &&
    (q.2 != a1) && (q.2 != a2) && (q.2 != a3) &&
    (K6Tables.permMask (a0, a1, a2, a3, q.1, q.2) (K6Tables.canonMask t) == K6Tables.canonMask t)

private def candAut (t : Fin 4) : List K6Tables.Perm6Code :=
  ((pairs6.filter (ok01 t)).flatMap fun p ↦
    (pairs6.filter (ok23 t p)).map fun q ↦ (p.1, p.2, q.1, q.2)).flatMap fun a ↦
    (pairs6.filter (ok45 t a)).map fun q ↦ (a.1, a.2.1, a.2.2.1, a.2.2.2, q.1, q.2)

theorem canonAut_mem_iff (t : Fin 4) (σ : Equiv.Perm (Fin 6)) :
    (graphOfMask (K6Tables.canonMask t)).map σ.toEmbedding =
        graphOfMask (K6Tables.canonMask t) ↔
      codeOfPerm6 σ ∈ K6Tables.canonAut t := by
  let m := K6Tables.canonMask t; let G := graphOfMask m
  refine ⟨fun hmap ↦ ?_, fun hmem ↦ ?_⟩
  · let φ : G ≃g G :=
      { toEquiv := σ
        map_rel_iff' := fun {u v} ↦ by
          have h := (mapIso G σ).map_rel_iff (a := u) (b := v)
          change (G.map σ.toEmbedding).Adj (σ u) (σ v) ↔ G.Adj u v at h
          rwa [hmap] at h }
    have hp6 (x y : Fin 6) : (x, y) ∈ pairs6 :=
      List.mem_flatMap.mpr ⟨x, List.mem_finRange x, List.mem_map.mpr ⟨y, List.mem_finRange y, rfl⟩⟩
    have hd (u : Fin 6) : (K6Tables.degMask m (σ u) == K6Tables.degMask m u) = true := by
      rw [beq_iff_eq, degMask_eq_degree, degMask_eq_degree]; exact iso_degree_eq φ u
    have hn (u v : Fin 6) (h : u ≠ v) : (σ u != σ v) = true := bne_iff_ne.mpr (σ.injective.ne h)
    have ha (u v : Fin 6) (h : u ≠ v) : ((m / 2 ^ K6Tables.pairEdgeIdx (σ u) (σ v)) % 2 ==
        (m / 2 ^ K6Tables.pairEdgeIdx u v) % 2) = true := by
      have hiff : ((m / 2 ^ K6Tables.pairEdgeIdx (σ u) (σ v)) % 2 = 1) ↔
          ((m / 2 ^ K6Tables.pairEdgeIdx u v) % 2 = 1) := by
        have hrel := φ.map_rel_iff (a := u) (b := v)
        change G.Adj (σ u) (σ v) ↔ G.Adj u v at hrel
        simpa [G, graphOfMask_adj, h, σ.injective.ne h] using hrel
      rw [beq_iff_eq]
      rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ K6Tables.pairEdgeIdx (σ u) (σ v)) with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ K6Tables.pairEdgeIdx u v) with h2 | h2 <;>
        simp_all
    have hm_lt : m < 32768 := by dsimp [m]; fin_cases t <;> decide
    have hpm : (K6Tables.permMask (codeOfPerm6 σ) m == m) = true := by
      rw [beq_iff_eq, ← maskOfGraph_graphOfMask (permMask_codeOfPerm6_lt σ m)]
      exact (maskOfGraph_congr _ _ _).trans <| (maskOfGraph_eq_of_eq <|
        (graphOfMask_permMask σ m).trans hmap).trans <|
        (maskOfGraph_congr _ _ _).trans (maskOfGraph_graphOfMask hm_lt)
    have h01 : (σ 0, σ 1) ∈ pairs6.filter (ok01 t) := List.mem_filter.mpr ⟨hp6 _ _, by
      simp only [ok01, Bool.and_eq_true]; exact ⟨⟨⟨hn 0 1 (by decide), hd 0⟩, hd 1⟩, ha 0 1
        (by decide)⟩⟩
    have h23 : (σ 2, σ 3) ∈ pairs6.filter (ok23 t (σ 0, σ 1)) := List.mem_filter.mpr ⟨hp6 _ _, by
      simp only [ok23, Bool.and_eq_true]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨hn 2 3 (by decide), hn 2 0 (by decide)⟩, hn 2 1 (by decide)⟩,
        hn 3 0 (by decide)⟩, hn 3 1 (by decide)⟩, hd 2⟩, hd 3⟩, ha 0 2 (by decide)⟩,
        ha 1 2 (by decide)⟩⟩
    have h45 : (σ 4, σ 5) ∈ pairs6.filter (ok45 t (σ 0, σ 1, σ 2, σ 3)) :=
      List.mem_filter.mpr ⟨hp6 _ _, by
        simp only [ok45, Bool.and_eq_true]
        exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hn 4 5 (by decide), hn 4 0 (by decide)⟩, hn 4 1 (by decide)⟩,
          hn 4 2 (by decide)⟩, hn 4 3 (by decide)⟩, hn 5 0 (by decide)⟩, hn 5 1 (by decide)⟩,
          hn 5 2 (by decide)⟩, hn 5 3 (by decide)⟩, hpm⟩⟩
    have hcand : codeOfPerm6 σ ∈ candAut t :=
      List.mem_flatMap.mpr ⟨(σ 0, σ 1, σ 2, σ 3),
        List.mem_flatMap.mpr ⟨(σ 0, σ 1), h01, List.mem_map.mpr ⟨(σ 2, σ 3), h23, rfl⟩⟩,
        List.mem_map.mpr ⟨(σ 4, σ 5), h45, rfl⟩⟩
    have hsub : ∀ s : Fin 4, (candAut s).all (· ∈ K6Tables.canonAut s) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp (hsub t) _ hcand)
  · have hall := List.all_eq_true.mp (K6Tables.canonAut_valid.2.2.2.2 t) _ hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hall
    rw [← graphOfMask_permMask σ (K6Tables.canonMask t), hall.2]

theorem card_aut_canonMask (t : Fin 4)
    [DecidablePred fun σ : Equiv.Perm (Fin 6) ↦
      (graphOfMask (K6Tables.canonMask t)).map σ.toEmbedding =
        graphOfMask (K6Tables.canonMask t)] :
    #(univ.filter fun σ : Equiv.Perm (Fin 6) ↦
        (graphOfMask (K6Tables.canonMask t)).map σ.toEmbedding =
          graphOfMask (K6Tables.canonMask t)) = (K6Tables.canonAut t).length := by
  classical
  let A := univ.filter fun σ : Equiv.Perm (Fin 6) ↦
    (graphOfMask (K6Tables.canonMask t)).map σ.toEmbedding = graphOfMask (K6Tables.canonMask t)
  have himg : A.image codeOfPerm6 = (K6Tables.canonAut t).toFinset := by
    ext p; simp only [mem_image, List.mem_toFinset]
    refine ⟨fun ⟨σ, hσ, hp⟩ ↦ hp ▸ (canonAut_mem_iff t σ).mp (mem_filter.mp hσ).2, fun hp ↦ ?_⟩
    have hall := List.all_eq_true.mp (K6Tables.canonAut_valid.2.2.2.2 t) p hp
    simp only [Bool.and_eq_true] at hall
    refine ⟨perm6OfCode hall.1.1.1, mem_filter.mpr ⟨mem_univ _, ?_⟩,
      codeOfPerm6_perm6OfCode hall.1.1.1⟩
    rw [canonAut_mem_iff, codeOfPerm6_perm6OfCode]; exact hp
  rw [← card_image_of_injective A codeOfPerm6_injective, himg,
    List.toFinset_card_of_nodup (K6Tables.canonAut_nodup t)]

theorem card_orbit_canonMask :
    #(univ.image fun σ : Equiv.Perm (Fin 6) ↦
        K6Tables.permMask (codeOfPerm6 σ) (K6Tables.canonMask 0)) = 360 ∧
    #(univ.image fun σ : Equiv.Perm (Fin 6) ↦
        K6Tables.permMask (codeOfPerm6 σ) (K6Tables.canonMask 1)) = 360 ∧
    #(univ.image fun σ : Equiv.Perm (Fin 6) ↦
        K6Tables.permMask (codeOfPerm6 σ) (K6Tables.canonMask 2)) = 360 ∧
    #(univ.image fun σ : Equiv.Perm (Fin 6) ↦
        K6Tables.permMask (codeOfPerm6 σ) (K6Tables.canonMask 3)) = 90 := by
  classical
  have horb (t : Fin 4) :
      #(univ.image fun σ : Equiv.Perm (Fin 6) ↦
          K6Tables.permMask (codeOfPerm6 σ) (K6Tables.canonMask t)) *
        (K6Tables.canonAut t).length = 720 := by
    let f (σ : Equiv.Perm (Fin 6)) := K6Tables.permMask (codeOfPerm6 σ) (K6Tables.canonMask t)
    have hfib (m : Nat) (hm : m ∈ univ.image f) :
        #(univ.filter fun σ ↦ f σ = m) = (K6Tables.canonAut t).length := by
      obtain ⟨σ₀, _, rfl⟩ := mem_image.mp hm; rw [← card_aut_canonMask t]
      refine Finset.card_bij (fun σ _ ↦ σ₀⁻¹ * σ) (fun σ hσ ↦ ?_)
        (fun _ _ _ _ h ↦ mul_left_cancel h) (fun τ hτ ↦ ⟨σ₀ * τ, ?_, by simp⟩)
      · simp only [mem_filter, mem_univ, true_and, f] at hσ ⊢
        have hg := congrArg (SimpleGraph.map σ₀⁻¹.toEmbedding) (congrArg graphOfMask hσ)
        simpa [f, graphOfMask_permMask, SimpleGraph.map_map, Equiv.Perm.coe_mul] using hg
      · simp only [mem_filter, mem_univ, true_and, f] at hτ ⊢
        have hg : (graphOfMask (K6Tables.canonMask t)).map (σ₀ * τ).toEmbedding =
            (graphOfMask (K6Tables.canonMask t)).map σ₀.toEmbedding := by
          simpa [SimpleGraph.map_map, Equiv.Perm.coe_mul] using
            congrArg (SimpleGraph.map σ₀.toEmbedding) hτ
        have eqm {k : Nat} (hk : k < 32768) (inst : DecidableRel (graphOfMask k).Adj) :
            k = @maskOfGraph (graphOfMask k) inst :=
          (maskOfGraph_graphOfMask hk).symm.trans (maskOfGraph_congr (graphOfMask k) _ inst)
        rw [eqm (permMask_codeOfPerm6_lt (σ₀ * τ) _) _, eqm (permMask_codeOfPerm6_lt σ₀ _) _]
        exact maskOfGraph_eq_of_eq ((graphOfMask_permMask _ _).trans
          (hg.trans (graphOfMask_permMask _ _).symm))
    have h720 : #(univ : Finset (Equiv.Perm (Fin 6))) = 720 := by
      rw [card_univ, Fintype.card_perm, Fintype.card_fin]; decide
    rw [← h720, card_eq_sum_card_image f univ, sum_congr rfl hfib, sum_const, smul_eq_mul]
  have h0 := horb 0; have h1 := horb 1; have h2 := horb 2; have h3 := horb 3
  rw [K6Tables.canonAut_valid.1] at h0; rw [K6Tables.canonAut_valid.2.1] at h1
  rw [K6Tables.canonAut_valid.2.2.1] at h2; rw [K6Tables.canonAut_valid.2.2.2.1] at h3
  exact ⟨by omega, by omega, by omega, by omega⟩

end DegreeObstructionAndCanonAut

end Papers.arxiv_2102_09422
