module

/- Source paper attribution (adapted work):
   Title: Mean-field models of dynamics on networks via moment closure: an automated procedure.
   Authors/Creators: Bert Wuyts and Jan Sieber (2021-11-15).
   Source: arXiv:2111.07643 (https://arxiv.org/abs/2111.07643), DOI 10.1103/PhysRevE.106.054312.
   Copyright © 2021 Bert Wuyts and Jan Sieber.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   and https://creativecommons.org/licenses/by/4.0/legalcode.
   Warranty disclaimer: distributed without warranties per Section 5 of CC BY 4.0.
   Modification notice: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement notice: this adapted work does not imply endorsement by the authors. -/

public import Papers.arxiv_2111_07643.Motifs
public import Papers.arxiv_2111_07643.MotifConservation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Motif Chain-Count and Stub-Conservation Counterexamples

Compiled-source discrepancy witnesses and exact repairs for motif combinatorics and conservation
relations in Bert Wuyts and Jan Sieber, *"Mean-field models of dynamics on networks via moment
closure: an automated procedure"* (`arXiv:2111.07643`):

1. **Undirected chain-motif count formula (Appendix `\ref{sec:Conservation-equations}`,
   `Number of equations`)**: proves the exact Burnside formula `undirectedChainCount_eq_burnside`
   (`2 * undirectedChainCount m n = n^m + n^((m + 1) / 2)`), showing that `\binom{m + n - 1}{n}`
   fails already for `m = 5, n = 2` (`20 ≠ 15`, making `n_ch` at `k = 5` equal `41` rather than
   `36` in Table `\ref{tab:Number-of-equations}`) and for `m = 2, n = 3` (`6 ≠ 4`).
2. **Stub conservation without spatial homogeneity (Section `\ref{sec:alg:iv}`,
   `\eqref{eq:cons2}` and Appendix `\ref{sec:Conservation-equations}`, `\eqref{eq:alginv2}`)**:
   constructs the connected 3-regular 8-vertex graph `bridgeDiamondsGraph` (two diamonds joined by
   two bridges), where a degree-homogeneous graph violates
   `[P₃]/[K₂] · [(S,I)] = ∑ k, [(S,I,k)^{P₃}]` (`2 ≠ 4`) due to non-uniform triangle extensions.

## Main declarations

* `Papers.arxiv_2111_07643.undirectedChainCount`, `undirectedChainCount_eq_burnside`,
  `undirectedChainCount_five_two_ne_choose`, `undirectedChainCount_two_three_ne_choose`
* `Papers.arxiv_2111_07643.bridgeDiamondsGraph`, `bridgeDiamondsGraph_regular`,
  `bridgeDiamondsGraph_connected`, `counterexample_alginv2_threeRegular_eight`

## Source correspondence

- `article2col.tex` (`arXiv:2111.07643`):
  - Section `\ref{sec:alg:iv}` (`\eqref{eq:cons2}`), Appendix `\ref{sec:Conservation-equations}`
    (`\eqref{eq:alginv2}`): `bridgeDiamondsGraph`, `bridgeDiamondsGraph_regular`,
    `bridgeDiamondsGraph_connected`, `counterexample_alginv2_threeRegular_eight`.
  - Appendix `\ref{sec:Conservation-equations}` (`Number of equations`, Table
    `\ref{tab:Number-of-equations}`): `undirectedChainCount`, `undirectedChainCount_eq_burnside`,
    `undirectedChainCount_five_two_ne_choose`, `undirectedChainCount_two_three_ne_choose`.

## Formalization Notes

- Appendix `\ref{sec:Conservation-equations}` (`Number of equations`): the formula
  `\left(\binom{n}{m}\right) = \binom{m+n-1}{n}` stated for `m > 1` gives `15` at `(m,n)=(5,2)`
  (and `4` at `(2,3)`), whereas the exact undirected chain motif count is `20` (and `6`,
  respectively), giving cumulative `n_ch = 41` at `k = 5` rather than `36`
  (`undirectedChainCount_eq_burnside`, `undirectedChainCount_five_two_ne_choose`,
  `undirectedChainCount_two_three_ne_choose`).
- Section `\ref{sec:alg:iv}` (`\eqref{eq:cons2}`) and Appendix `\ref{sec:Conservation-equations}`
  (`\eqref{eq:alginv2}`): degree homogeneity alone does not imply stub conservation when distinct
  induced copies of `a \setminus p` admit different numbers of extensions to `a`
  (`counterexample_alginv2_threeRegular_eight`); uniform extensions or spatial homogeneity
  suffice (`sum_normMotifCount_replaceLabel_of_uniform_extensions`,
  `sum_normMotifCount_replaceLabel_of_spatialHom`).
-/

@[expose] public section

namespace Papers.arxiv_2111_07643

section ChainCountAndStubErrata

/-- Canonical undirected chain-motif count: number of equivalence classes of labelings
`x : Fin m → Fin n` up to chain reversal `i ↦ m - 1 - i`. -/
noncomputable def undirectedChainCount (m n : ℕ) : ℕ :=
  let _ := Classical.decEq (Fin m → Fin n)
  ((Finset.univ : Finset (Fin m → Fin n)).image
    (fun x : Fin m → Fin n ↦ ({x, x ∘ Fin.rev} : Finset (Fin m → Fin n)))).card

/-- Definitional expansion of `undirectedChainCount`. -/
theorem undirectedChainCount_def (m n : ℕ) [DecidableEq (Fin m → Fin n)] :
    undirectedChainCount m n =
      ((Finset.univ : Finset (Fin m → Fin n)).image
        (fun x : Fin m → Fin n ↦ ({x, x ∘ Fin.rev} : Finset (Fin m → Fin n)))).card := by
  unfold undirectedChainCount
  exact congrArg Finset.card (Finset.ext fun s ↦ by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨x, rfl⟩ <;> exact ⟨x, by ext z; simp⟩)

/-- **Exact Burnside formula for undirected chain motifs**:
`2 * undirectedChainCount m n = n^m + n^((m + 1) / 2)` for every `m, n : ℕ`. -/
theorem undirectedChainCount_eq_burnside (m n : ℕ) :
    2 * undirectedChainCount m n = n ^ m + n ^ ((m + 1) / 2) := by
  classical
  let revOp : (Fin m → Fin n) → (Fin m → Fin n) := fun x ↦ x ∘ Fin.rev
  let pairOf : (Fin m → Fin n) → Finset (Fin m → Fin n) := fun x ↦ {x, revOp x}
  let imgs := (Finset.univ : Finset (Fin m → Fin n)).image pairOf
  have hrev_idem : ∀ x : Fin m → Fin n, revOp (revOp x) = x := fun x ↦ by
    ext i; simp [revOp]
  have hpair_idem : ∀ x : Fin m → Fin n, pairOf (revOp x) = pairOf x := fun x ↦ by
    simp only [pairOf, hrev_idem]
    exact Finset.pair_comm (revOp x) x
  let pal := Finset.univ.filter fun x : Fin m → Fin n ↦ revOp x = x
  have himgs_sum : 2 * imgs.card =
      ∑ s ∈ imgs, (Finset.univ.filter fun x : Fin m → Fin n ↦ pairOf x = s).card +
        (imgs.filter fun s ↦ (Finset.univ.filter fun x ↦ pairOf x = s).card = 1).card := by
    have hfib : ∀ s ∈ imgs,
        (Finset.univ.filter fun x : Fin m → Fin n ↦ pairOf x = s).card = 1 ∨
        (Finset.univ.filter fun x : Fin m → Fin n ↦ pairOf x = s).card = 2 := by
      intro s hs; rcases Finset.mem_image.mp hs with ⟨x₀, -, rfl⟩
      by_cases hx : revOp x₀ = x₀
      · left
        have heq : (Finset.univ.filter fun x : Fin m → Fin n ↦ pairOf x = pairOf x₀) = {x₀} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, pairOf,
            hx, Finset.pair_eq_singleton]
          exact ⟨fun h ↦ Finset.mem_singleton.mp (h ▸ Finset.mem_insert_self x _),
            fun h ↦ by subst h; simp [hx]⟩
        rw [heq, Finset.card_singleton]
      · right
        have heq : (Finset.univ.filter fun x : Fin m → Fin n ↦ pairOf x = pairOf x₀) =
            {x₀, revOp x₀} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, pairOf]
          exact ⟨fun h ↦ by simpa using (h ▸ Finset.mem_insert_self x _ :
              x ∈ ({x₀, revOp x₀} : Finset (Fin m → Fin n))),
            by rintro (rfl | rfl); exacts [rfl, hpair_idem x₀]⟩
        rw [heq, Finset.card_pair (Ne.symm hx)]
    have h2 : ∑ _s ∈ imgs, (2 : ℕ) =
        ∑ s ∈ imgs, ((Finset.univ.filter fun x ↦ pairOf x = s).card +
          if (Finset.univ.filter fun x ↦ pairOf x = s).card = 1 then 1 else 0) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rcases hfib s hs with h | h <;> simp [h]
    rw [Finset.sum_const, smul_eq_mul, mul_comm, Finset.sum_add_distrib, ← Finset.card_filter]
      at h2
    exact h2
  have htot : ∑ s ∈ imgs, (Finset.univ.filter fun x : Fin m → Fin n ↦ pairOf x = s).card =
      n ^ m := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := pairOf) (t := imgs)
      (fun x _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))]
    simp
  have himgs_pal :
      (imgs.filter fun s ↦ (Finset.univ.filter fun x ↦ pairOf x = s).card = 1).card = pal.card := by
    symm
    refine Finset.card_bij (fun x _ ↦ pairOf x) ?_ ?_ ?_
    · intro x hx
      have hxrev : revOp x = x := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x), ?_⟩
      have heq : (Finset.univ.filter fun y : Fin m → Fin n ↦ pairOf y = pairOf x) = {x} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, pairOf,
          hxrev, Finset.pair_eq_singleton]
        exact ⟨fun hy ↦ Finset.mem_singleton.mp (hy ▸ Finset.mem_insert_self y _),
          fun hy ↦ by subst hy; simp [hxrev]⟩
      rw [heq, Finset.card_singleton]
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [Finset.mem_filter] at hx₁ hx₂
      have h1 : pairOf x₁ = {x₁} := by simp [pairOf, hx₁.2]
      have h2 : pairOf x₂ = {x₂} := by simp [pairOf, hx₂.2]
      exact Finset.singleton_injective (h1 ▸ h2 ▸ heq)
    · intro s hs
      rw [Finset.mem_filter] at hs
      rcases Finset.mem_image.mp hs.1 with ⟨x, -, rfl⟩
      by_cases hrev : revOp x = x
      · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrev⟩, rfl⟩
      · exfalso
        have h2 : (Finset.univ.filter fun y : Fin m → Fin n ↦ pairOf y = pairOf x).card = 2 := by
          have heq : (Finset.univ.filter fun y : Fin m → Fin n ↦ pairOf y = pairOf x) =
              {x, revOp x} := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, pairOf]
            exact ⟨fun h ↦ by simpa using (h ▸ Finset.mem_insert_self y _ :
                y ∈ ({x, revOp x} : Finset (Fin m → Fin n))),
              by rintro (rfl | rfl) <;> [rfl; exact hpair_idem x]⟩
          rw [heq, Finset.card_pair (Ne.symm hrev)]
        omega
  have hpal_eq : pal.card = n ^ ((m + 1) / 2) := by
    let half : (Fin m → Fin n) → (Fin ((m + 1) / 2) → Fin n) := fun x i ↦ x ⟨i.1, by omega⟩
    let mkPal : (Fin ((m + 1) / 2) → Fin n) → (Fin m → Fin n) :=
      fun y j ↦ if hj : j.1 < (m + 1) / 2 then y ⟨j.1, hj⟩ else y ⟨m - 1 - j.1, by omega⟩
    have hmkPal_mem : ∀ y, mkPal y ∈ pal := by
      intro y; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      ext j; simp only [revOp, Function.comp_apply, mkPal, Fin.val_rev]
      by_cases hj : j.1 < (m + 1) / 2
      · by_cases hj2 : m - (j.1 + 1) < (m + 1) / 2
        · simp only [hj, ↓reduceDIte, hj2]; congr 2; ext; dsimp; omega
        · simp only [hj, hj2, ↓reduceDIte]; congr 2; ext; dsimp; omega
      · have hj2 : m - (j.1 + 1) < (m + 1) / 2 := by omega
        simp only [hj, hj2, ↓reduceDIte]; congr 2; ext; dsimp; omega
    have hcard_pal : pal.card = Fintype.card (Fin ((m + 1) / 2) → Fin n) := by
      rw [← Fintype.card_coe pal]; symm
      refine Fintype.card_of_bijective
        (f := fun y : Fin ((m + 1) / 2) → Fin n ↦ (⟨mkPal y, hmkPal_mem y⟩ : pal)) ?_
      refine ⟨fun y₁ y₂ heq ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · ext i
        have h := congrArg (fun z : pal ↦ z.1 ⟨i.1, by omega⟩) heq
        simp only [mkPal, i.2, ↓reduceDIte] at h
        exact congrArg Fin.val h
      · rw [Finset.mem_filter] at hx
        refine ⟨half x, Subtype.ext ?_⟩
        ext j; simp only [mkPal, half]
        split_ifs with hj
        · rfl
        · have hrev := congrFun hx.2 j
          simp only [revOp, Function.comp_apply] at hrev
          rw [← hrev]; congr 2; ext; simp [Fin.val_rev]; omega
    rw [hcard_pal, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  rw [undirectedChainCount_def, himgs_sum, htot, himgs_pal, hpal_eq]

/-- **Counterexample to the Appendix chain-count formula (`Number of equations`)**:
for `n = 2` species and chain order `m = 5`, the actual undirected chain-motif count is `20`,
whereas `\binom{m + n - 1}{n} = \binom{6}{2} = 15`. -/
theorem undirectedChainCount_five_two_ne_choose :
    undirectedChainCount 5 2 = 20 ∧
      Nat.choose (5 + 2 - 1) 2 = 15 ∧
      undirectedChainCount 5 2 ≠ Nat.choose (5 + 2 - 1) 2 := by
  have hb := undirectedChainCount_eq_burnside 5 2
  have hpow : (2 : ℕ) ^ 5 + 2 ^ ((5 + 1) / 2) = 40 := by decide
  rw [hpow] at hb
  have hch : Nat.choose (5 + 2 - 1) 2 = 15 := by decide
  omega

/-- **Three-species counterexample to `\binom{m + n - 1}{n}`**: for `n = 3` and `m = 2`, the
undirected chain count is `6` whereas `\binom{2 + 3 - 1}{3} = 4`. -/
theorem undirectedChainCount_two_three_ne_choose :
    undirectedChainCount 2 3 = 6 ∧
      Nat.choose (2 + 3 - 1) 3 = 4 ∧
      undirectedChainCount 2 3 ≠ Nat.choose (2 + 3 - 1) 3 := by
  have hb := undirectedChainCount_eq_burnside 2 3
  have hpow : (3 : ℕ) ^ 2 + 3 ^ ((2 + 1) / 2) = 12 := by decide
  rw [hpow] at hb
  have hch : Nat.choose (2 + 3 - 1) 3 = 4 := by decide
  omega

/-- Boolean adjacency predicate for `bridgeDiamondsGraph`. -/
def bridgeDiamondsAdj (u v : Fin 8) : Bool :=
  (u == 0 && (v == 1 || v == 2 || v == 4)) ||
  (u == 1 && (v == 0 || v == 2 || v == 3)) ||
  (u == 2 && (v == 0 || v == 1 || v == 3)) ||
  (u == 3 && (v == 1 || v == 2 || v == 7)) ||
  (u == 4 && (v == 0 || v == 5 || v == 6)) ||
  (u == 5 && (v == 4 || v == 6 || v == 7)) ||
  (u == 6 && (v == 4 || v == 5 || v == 7)) ||
  (u == 7 && (v == 3 || v == 5 || v == 6))

/-- **Concrete 8-vertex 3-regular graph (`two diamonds joined by two bridges`)**: vertices `0..3`
form a diamond missing `(0, 3)`, vertices `4..7` form a diamond missing `(4, 7)`, and `(0, 4)` and
`(3, 7)` are bridge edges. -/
def bridgeDiamondsGraph : SimpleGraph (Fin 8) where
  Adj u v := bridgeDiamondsAdj u v = true
  symm := ⟨fun {u v} h ↦ by revert u v h; decide⟩
  loopless := ⟨by decide⟩

/-- Characterization of adjacency in `bridgeDiamondsGraph`. -/
lemma bridgeDiamondsGraph_adj (u v : Fin 8) :
    bridgeDiamondsGraph.Adj u v ↔ bridgeDiamondsAdj u v = true := Iff.rfl

/-- Decidable adjacency instance for `bridgeDiamondsGraph`. -/
instance instDecidableRelBridgeDiamondsGraph : DecidableRel bridgeDiamondsGraph.Adj := fun u v ↦
  decidable_of_iff (bridgeDiamondsAdj u v = true) (bridgeDiamondsGraph_adj u v).symm

/-- Every vertex of `bridgeDiamondsGraph` has degree `3`. -/
theorem bridgeDiamondsGraph_regular : bridgeDiamondsGraph.IsRegularOfDegree 3 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
  have hcard :
      (∑ _x ∈ bridgeDiamondsGraph.neighborFinset v, (1 : ℕ)) =
        ∑ z : Fin 8, if bridgeDiamondsAdj v z = true then 1 else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext z
    simp [SimpleGraph.mem_neighborFinset, bridgeDiamondsGraph_adj]
  have hreg_sum : ∀ w : Fin 8,
      (∑ z : Fin 8, if bridgeDiamondsAdj w z = true then (1 : ℕ) else 0) = 3 := by
    decide
  rw [hcard, hreg_sum v]

/-- `bridgeDiamondsGraph` is connected. -/
theorem bridgeDiamondsGraph_connected : bridgeDiamondsGraph.Connected := by
  refine SimpleGraph.Connected.mk ?_
  have hreach0 : ∀ v : Fin 8, bridgeDiamondsGraph.Reachable 0 v := by
    have a01 : bridgeDiamondsGraph.Adj 0 1 := by decide
    have a02 : bridgeDiamondsGraph.Adj 0 2 := by decide
    have a13 : bridgeDiamondsGraph.Adj 1 3 := by decide
    have a04 : bridgeDiamondsGraph.Adj 0 4 := by decide
    have a45 : bridgeDiamondsGraph.Adj 4 5 := by decide
    have a46 : bridgeDiamondsGraph.Adj 4 6 := by decide
    have a37 : bridgeDiamondsGraph.Adj 3 7 := by decide
    intro v; fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact a01.reachable
    · exact a02.reachable
    · exact a01.reachable.trans a13.reachable
    · exact a04.reachable
    · exact a04.reachable.trans a45.reachable
    · exact a04.reachable.trans a46.reachable
    · exact (a01.reachable.trans a13.reachable).trans a37.reachable
  exact fun u v ↦ (hreach0 u).symm.trans (hreach0 v)

private lemma bridgeDiamondsGraph_sum2 (p : Fin 8 → Fin 8 → Bool) :
    (∑ ι : Fin 2 ↪ Fin 8, if p (ι 0) (ι 1) = true then 1 else 0) =
      ∑ u : Fin 8, ∑ v : Fin 8, if (u != v && p u v) = true then 1 else 0 := by
  classical
  let f : (Fin 2 ↪ Fin 8) → Fin 8 × Fin 8 := fun ι ↦ (ι 0, ι 1)
  have hf_inj : Function.Injective f := fun ι₁ ι₂ heq ↦ by
    ext q; fin_cases q
    · exact congrArg Fin.val (congrArg Prod.fst heq)
    · exact congrArg Fin.val (congrArg Prod.snd heq)
  let S : Finset (Fin 8 × Fin 8) := Finset.univ.filter fun t : Fin 8 × Fin 8 ↦ t.1 ≠ t.2
  have himg : (∑ t ∈ S, if p t.1 t.2 = true then 1 else 0) =
      ∑ u : Fin 8, ∑ v : Fin 8, if (u != v && p u v) = true then 1 else 0 := by
    rw [← Finset.sum_product', Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases hne : t.1 = t.2 <;> simp [hne]
  rw [← himg]
  refine Finset.sum_bij (fun ι _ ↦ f ι)
    (fun ι _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ι.injective.ne (by decide)⟩)
    (fun _ _ _ _ heq ↦ hf_inj heq) ?_ (fun _ _ ↦ rfl)
  rintro ⟨u, v⟩ ht
  have hne : u ≠ v := (Finset.mem_filter.mp ht).2
  refine ⟨⟨fun | 0 => u | 1 => v, fun a b h ↦ by
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq] at h ⊢
    · exact absurd h hne
    · exact absurd h hne.symm⟩, Finset.mem_univ _, rfl⟩

private lemma bridgeDiamondsGraph_sum3 (p : Fin 8 → Fin 8 → Fin 8 → Bool) :
    (∑ ι : Fin 3 ↪ Fin 8, if p (ι 0) (ι 1) (ι 2) = true then 1 else 0) =
      ∑ u : Fin 8, ∑ v : Fin 8, ∑ w : Fin 8,
        if (u != v && u != w && v != w && p u v w) = true then 1 else 0 := by
  classical
  let f : (Fin 3 ↪ Fin 8) → Fin 8 × Fin 8 × Fin 8 := fun ι ↦ (ι 0, ι 1, ι 2)
  have hf_inj : Function.Injective f := fun ι₁ ι₂ heq ↦ by
    ext q; fin_cases q
    · exact congrArg Fin.val (congrArg Prod.fst heq)
    · exact congrArg Fin.val (congrArg (fun t : Fin 8 × Fin 8 × Fin 8 ↦ t.2.1) heq)
    · exact congrArg Fin.val (congrArg (fun t : Fin 8 × Fin 8 × Fin 8 ↦ t.2.2) heq)
  let S : Finset (Fin 8 × Fin 8 × Fin 8) := Finset.univ.filter fun t ↦
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  have himg : (∑ t ∈ S, if p t.1 t.2.1 t.2.2 = true then 1 else 0) =
      ∑ u : Fin 8, ∑ v : Fin 8, ∑ w : Fin 8,
        if (u != v && u != w && v != w && p u v w) = true then 1 else 0 := by
    simp_rw [← Finset.sum_product']
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h01 : t.1 = t.2.1 <;> by_cases h02 : t.1 = t.2.2 <;>
      by_cases h12 : t.2.1 = t.2.2 <;> simp [h01, h02, h12]
  rw [← himg]
  refine Finset.sum_bij (fun ι _ ↦ f ι) (fun ι _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ι.injective.ne (by decide), ι.injective.ne (by decide), ι.injective.ne (by decide)⟩)
    (fun _ _ _ _ heq ↦ hf_inj heq) ?_ (fun _ _ ↦ rfl)
  rintro ⟨u, v, w⟩ ht
  rcases (Finset.mem_filter.mp ht).2 with ⟨h01, h02, h12⟩
  refine ⟨⟨fun | 0 => u | 1 => v | 2 => w, fun a b h ↦ by
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq] at h ⊢
    · exact absurd h h01
    · exact absurd h h02
    · exact absurd h h01.symm
    · exact absurd h h12
    · exact absurd h h02.symm
    · exact absurd h h12.symm⟩, Finset.mem_univ _, rfl⟩

private lemma path3_occursAt_bridgeDiamonds_iff (ι : Fin 3 ↪ Fin 8) :
    graphOccursAt bridgeDiamondsGraph (SimpleGraph.pathGraph 3) ι ↔
      (bridgeDiamondsAdj (ι 0) (ι 1) && bridgeDiamondsAdj (ι 1) (ι 2) &&
        !bridgeDiamondsAdj (ι 0) (ι 2)) = true := by
  rw [graphOccursAt_iff]
  refine ⟨fun h ↦ ?_, fun h p q ↦ ?_⟩
  · have h01 : bridgeDiamondsAdj (ι 0) (ι 1) = true :=
      (bridgeDiamondsGraph_adj _ _).mp ((h 0 1).mpr (by simp [SimpleGraph.pathGraph_adj]))
    have h12 : bridgeDiamondsAdj (ι 1) (ι 2) = true :=
      (bridgeDiamondsGraph_adj _ _).mp ((h 1 2).mpr (by simp [SimpleGraph.pathGraph_adj]))
    have h02 : bridgeDiamondsAdj (ι 0) (ι 2) = false := by
      rw [Bool.eq_false_iff]; intro hbad
      have := (h 0 2).mp ((bridgeDiamondsGraph_adj _ _).mpr hbad)
      simp [SimpleGraph.pathGraph_adj] at this
    simp [h01, h12, h02]
  · simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      ← bridgeDiamondsGraph_adj] at h
    rcases h with ⟨⟨h01, h12⟩, h02⟩
    have h02' : ¬ bridgeDiamondsGraph.Adj (ι 0) (ι 2) := h02
    have h20 : ¬ bridgeDiamondsGraph.Adj (ι 2) (ι 0) := fun ha ↦ h02 ha.symm
    fin_cases p <;> fin_cases q <;>
      simp [SimpleGraph.pathGraph_adj, h01, h01.symm, h12, h12.symm, h02', h20]

/-- **Counterexample to unguarded stub conservation `\eqref{eq:cons2}` / `\eqref{eq:alginv2}`
for degree-homogeneous networks containing triangles**: on the connected 3-regular graph
`bridgeDiamondsGraph` with labeling `X = ![(1 : Fin 2), 1, 1, 1, 0, 0, 0, 0]` and 3-chain motif
`M = (0, 1, 0)^{P_3}`, deleting stub `ℓ = 2` gives `[P₃] = 24`, `[K₂] = 24`, `[(0, 1)^{K₂}] = 2`,
while `∑ k, [(0, 1, k)^{P₃}] = 4 ≠ ([P₃] / [K₂]) * [(0, 1)^{K₂}] = 2`, and
`∑ k, [[(0, 1, k)^{P₃}]] = 1/6 ≠ [[(0, 1)^{K₂}]] = 1/12`. -/
theorem counterexample_alginv2_threeRegular_eight :
    let G := bridgeDiamondsGraph
    let X : Fin 8 → Fin 2 := fun i ↦ if i.1 < 4 then 1 else 0
    let M : Motif 3 2 := ⟨SimpleGraph.pathGraph 3, fun i ↦ if i = 1 then 1 else 0⟩
    G.Connected ∧ G.IsRegularOfDegree 3 ∧ unlabeledCount G M.a = 24 ∧
      unlabeledCount G (M.deleteNode 2).a = 24 ∧
      motifCount G X (M.deleteNode 2) = 2 ∧
      (∑ k : Fin 2, motifCount G X (M.replaceLabel 2 k)) = 4 ∧
      (∑ k : Fin 2, normMotifCount G X (M.replaceLabel 2 k)) ≠
        normMotifCount G X (M.deleteNode 2) := by
  have hconn : bridgeDiamondsGraph.Connected := bridgeDiamondsGraph_connected
  have hreg : bridgeDiamondsGraph.IsRegularOfDegree 3 := bridgeDiamondsGraph_regular
  let X : Fin 8 → Fin 2 := fun i ↦ if i.1 < 4 then 1 else 0
  let M : Motif 3 2 := ⟨SimpleGraph.pathGraph 3, fun i ↦ if i = 1 then 1 else 0⟩
  change bridgeDiamondsGraph.Connected ∧ bridgeDiamondsGraph.IsRegularOfDegree 3 ∧
    unlabeledCount bridgeDiamondsGraph M.a = 24 ∧
    unlabeledCount bridgeDiamondsGraph (M.deleteNode 2).a = 24 ∧
    motifCount bridgeDiamondsGraph X (M.deleteNode 2) = 2 ∧
    (∑ k : Fin 2, motifCount bridgeDiamondsGraph X (M.replaceLabel 2 k)) = 4 ∧
    (∑ k : Fin 2, normMotifCount bridgeDiamondsGraph X (M.replaceLabel 2 k)) ≠
      normMotifCount bridgeDiamondsGraph X (M.deleteNode 2)
  have hP3 : unlabeledCount bridgeDiamondsGraph M.a = 24 := by
    classical
    rw [unlabeledCount_eq_sum]
    trans ∑ ι : Fin 3 ↪ Fin 8, if (bridgeDiamondsAdj (ι 0) (ι 1) &&
        bridgeDiamondsAdj (ι 1) (ι 2) && !bridgeDiamondsAdj (ι 0) (ι 2)) = true then 1 else 0
    · exact Finset.sum_congr rfl fun ι _ ↦ if_congr (path3_occursAt_bridgeDiamonds_iff ι) rfl rfl
    · rw [bridgeDiamondsGraph_sum3 (fun u v w ↦
          bridgeDiamondsAdj u v && bridgeDiamondsAdj v w && !bridgeDiamondsAdj u w)]
      have heval : ∀ u : Fin 8, (∑ v : Fin 8, ∑ w : Fin 8,
          if (u != v && u != w && v != w && (bridgeDiamondsAdj u v &&
              bridgeDiamondsAdj v w && !bridgeDiamondsAdj u w)) = true then 1 else 0) =
            if u = 0 ∨ u = 3 ∨ u = 4 ∨ u = 7 then 4 else 2 := fun u ↦ by fin_cases u <;> decide
      simp_rw [heval]; decide
  have hs0 : (2 : Fin 3).succAbove 0 = 0 := by decide
  have hs1 : (2 : Fin 3).succAbove 1 = 1 := by decide
  have hdel_a : (M.deleteNode 2).a = (⊤ : SimpleGraph (Fin 2)) := by
    ext p q; fin_cases p <;> fin_cases q <;>
      simp [M, hs0, hs1, SimpleGraph.pathGraph_adj]
  have hK2 : unlabeledCount bridgeDiamondsGraph (M.deleteNode 2).a = 24 := by
    rw [hdel_a, unlabeledCount_complete_two_eq_sum_degree]
    have hd : ∀ v : Fin 8, bridgeDiamondsGraph.degree v = 3 := hreg
    simp_rw [hd]; decide
  have hSI : motifCount bridgeDiamondsGraph X (M.deleteNode 2) = 2 := by
    classical
    rw [motifCount_eq_sum]
    have hcond : ∀ ι : Fin 2 ↪ Fin 8, motifOccursAt bridgeDiamondsGraph X (M.deleteNode 2) ι ↔
        (bridgeDiamondsAdj (ι 0) (ι 1) && (X (ι 0) == 0) && (X (ι 1) == 1)) = true := by
      intro ι; rw [motifOccursAt_iff, hdel_a]
      refine ⟨fun ⟨ha, hx⟩ ↦ ?_, fun h ↦ ?_⟩
      · have h01 : bridgeDiamondsGraph.Adj (ι 0) (ι 1) := (ha 0 1).mpr (by decide)
        have hx0 : X (ι 0) = 0 := by have h0 := hx 0; simpa [M, hs0] using h0
        have hx1 : X (ι 1) = 1 := by have h1 := hx 1; simpa [M, hs1] using h1
        simp only [Bool.and_eq_true, beq_iff_eq, ← bridgeDiamondsGraph_adj]; exact ⟨⟨h01, hx0⟩, hx1⟩
      · simp only [Bool.and_eq_true, beq_iff_eq, ← bridgeDiamondsGraph_adj] at h
        rcases h with ⟨⟨h01, hx0⟩, hx1⟩
        refine ⟨fun p q ↦ ?_, fun p ↦ ?_⟩
        · fin_cases p <;> fin_cases q <;> simp [h01, h01.symm]
        · fin_cases p <;> simp [M, hs0, hs1, hx0, hx1]
    trans ∑ ι : Fin 2 ↪ Fin 8, if (bridgeDiamondsAdj (ι 0) (ι 1) && (X (ι 0) == 0) &&
        (X (ι 1) == 1)) = true then 1 else 0
    · exact Finset.sum_congr rfl fun ι _ ↦ if_congr (hcond ι) rfl rfl
    · rw [bridgeDiamondsGraph_sum2 (fun u v ↦
          bridgeDiamondsAdj u v && (X u == 0) && (X v == 1))]; decide
  have hsum4 : (∑ k : Fin 2, motifCount bridgeDiamondsGraph X (M.replaceLabel 2 k)) = 4 := by
    have eval_k (k : Fin 2) : motifCount bridgeDiamondsGraph X (M.replaceLabel 2 k) =
        ∑ u : Fin 8, ∑ v : Fin 8, ∑ w : Fin 8, if (u != v && u != w && v != w &&
          (bridgeDiamondsAdj u v && bridgeDiamondsAdj v w && !bridgeDiamondsAdj u w &&
            (X u == 0) && (X v == 1) && (X w == k))) = true then 1 else 0 := by
      classical
      rw [motifCount_eq_sum]
      have hcond : ∀ ι : Fin 3 ↪ Fin 8, motifOccursAt bridgeDiamondsGraph X (M.replaceLabel 2 k) ι ↔
          (bridgeDiamondsAdj (ι 0) (ι 1) && bridgeDiamondsAdj (ι 1) (ι 2) &&
            !bridgeDiamondsAdj (ι 0) (ι 2) && (X (ι 0) == 0) && (X (ι 1) == 1) &&
            (X (ι 2) == k)) = true := by
        intro ι
        rw [motifOccursAt_def, Motif.replaceLabel_a, path3_occursAt_bridgeDiamonds_iff]
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Motif.replaceLabel_x,
          funext_iff]
        refine ⟨fun ⟨hpath, hx⟩ ↦ ⟨⟨⟨hpath, by simpa [M] using hx 0⟩,
            by simpa [M] using hx 1⟩, by simpa [M] using hx 2⟩,
          fun ⟨⟨⟨hpath, hx0⟩, hx1⟩, hx2⟩ ↦
            ⟨hpath, fun p ↦ by fin_cases p <;> simp [M, hx0, hx1, hx2]⟩⟩
      trans ∑ ι : Fin 3 ↪ Fin 8, if (bridgeDiamondsAdj (ι 0) (ι 1) &&
          bridgeDiamondsAdj (ι 1) (ι 2) && !bridgeDiamondsAdj (ι 0) (ι 2) &&
          (X (ι 0) == 0) && (X (ι 1) == 1) && (X (ι 2) == k)) = true then 1 else 0
      · exact Finset.sum_congr rfl fun ι _ ↦ if_congr (hcond ι) rfl rfl
      · exact bridgeDiamondsGraph_sum3 (fun u v w ↦
          bridgeDiamondsAdj u v && bridgeDiamondsAdj v w && !bridgeDiamondsAdj u w &&
            (X u == 0) && (X v == 1) && (X w == k))
    have h0 : motifCount bridgeDiamondsGraph X (M.replaceLabel 2 0) = 0 := by
      rw [eval_k 0]
      have heval : ∀ u : Fin 8, (∑ v : Fin 8, ∑ w : Fin 8, if (u != v && u != w && v != w &&
          (bridgeDiamondsAdj u v && bridgeDiamondsAdj v w && !bridgeDiamondsAdj u w &&
            (X u == 0) && (X v == 1) && (X w == 0))) = true then 1 else 0) = 0 :=
        fun u ↦ by fin_cases u <;> decide
      simp_rw [heval]; decide
    have h1 : motifCount bridgeDiamondsGraph X (M.replaceLabel 2 1) = 4 := by
      rw [eval_k 1]
      have heval : ∀ u : Fin 8, (∑ v : Fin 8, ∑ w : Fin 8, if (u != v && u != w && v != w &&
          (bridgeDiamondsAdj u v && bridgeDiamondsAdj v w && !bridgeDiamondsAdj u w &&
            (X u == 0) && (X v == 1) && (X w == 1))) = true then 1 else 0) =
          if u = 4 ∨ u = 7 then 2 else 0 := fun u ↦ by fin_cases u <;> decide
      simp_rw [heval]; decide
    rw [Fin.sum_univ_two, h0, h1]
  refine ⟨hconn, hreg, hP3, hK2, hSI, hsum4, ?_⟩
  simp_rw [normMotifCount_def, Motif.replaceLabel_a, ← Finset.sum_div]
  have hsum4_r : (∑ k : Fin 2, (motifCount bridgeDiamondsGraph X (M.replaceLabel 2 k) : ℝ)) = 4 :=
    by exact_mod_cast hsum4
  rw [hsum4_r, hP3, hK2, hSI]
  intro h; linarith

end ChainCountAndStubErrata

end Papers.arxiv_2111_07643
