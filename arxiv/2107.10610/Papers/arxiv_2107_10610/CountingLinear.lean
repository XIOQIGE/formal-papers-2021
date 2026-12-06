module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, "Generalized Turán problems
   for $K_{2,t}$", arXiv:2107.10610, https://arxiv.org/abs/2107.10610, DOI:
   https://doi.org/10.37236/10588. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Copy

import Papers.arxiv_2107_10610.Defs
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Linear Case for Counting $K_{2, t}$ (`arXiv:2107.10610`, Section 3)

Formalizes the linear regime $\mathrm{ex}(n, K_{2, t}, K_{2, r}^{p, q})$ for $K_{2, t}$ copies
(`main.tex`, lines 230 and 383–420):

* `k2rPendant`, `disjointCliques`, `disjointCliquesFin`: canonical models for $K_{2, r}^{p, q}$
  and $\lfloor n / m \rfloor K_m$ on `Fin n`.
* `pairCommonChooseSum`, `k2tFactor_mul_copyCount_k2t`: exact $K_{2, t}$ copy counting via common
  neighbors for both $t = 2$ and $t \ge 3$.
* `generalizedExtremalNumber_k2t_k2rPendant_bounds`,
  `generalizedExtremalNumber_k2t_k2rPendant_isBigO`,
  `generalizedExtremalNumber_k2t_k2rPendant_eq_of_dvd`: Proposition 3.1 (`main.tex:383-386`) for
  $2 \le t$, $1 \le r \le t < p + q + r$.
* `hubFiveK4` and `claim32_repair`: counterexample to Claim 3.2 (`main.tex:400-402`) and sharp
  repair; `r = 0` counterexample to Proposition 3.1 (`K_{2, 0}^{2, 1}`); and the `n = 14` benchmark
  (`main.tex:420`).
-/

public section

noncomputable section

open Filter Finset Function SimpleGraph
open scoped Asymptotics Topology

namespace Papers.arxiv_2107_10610

/-! ### 1. Canonical Definitions for $K_{2, r}^{p, q}$ and Disjoint Cliques -/

section PendantAndCliques

/-- The graph $K_{2, r}^{p, q}$ obtained from $K_{2, r}$ by attaching $p$ leaves to vertex `0`
and $q$ leaves to vertex `1` of the `Fin 2` part (`main.tex:230`). -/
def k2rPendant (p q r : ℕ) : SimpleGraph (Fin 2 ⊕ Fin r ⊕ Fin p ⊕ Fin q) where
  Adj x y :=
    match x, y with
    | .inl _, .inr (.inl _) => True
    | .inr (.inl _), .inl _ => True
    | .inl 0, .inr (.inr (.inl _)) => True
    | .inr (.inr (.inl _)), .inl 0 => True
    | .inl 1, .inr (.inr (.inr _)) => True
    | .inr (.inr (.inr _)), .inl 1 => True
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with i | (k | (a | b)) <;> rcases y with j | (l | (c | d)) <;>
      first | exact h | (fin_cases i <;> exact h) | (fin_cases j <;> exact h)⟩
  loopless := ⟨fun x h ↦ by
    rcases x with i | (k | (a | b)) <;> exact h⟩

/-- Definitional unfolding of adjacency in `k2rPendant`. -/
theorem k2rPendant_def (p q r : ℕ) (x y : Fin 2 ⊕ Fin r ⊕ Fin p ⊕ Fin q) :
    (k2rPendant p q r).Adj x y =
      match x, y with
      | .inl _, .inr (.inl _) => True
      | .inr (.inl _), .inl _ => True
      | .inl 0, .inr (.inr (.inl _)) => True
      | .inr (.inr (.inl _)), .inl 0 => True
      | .inl 1, .inr (.inr (.inr _)) => True
      | .inr (.inr (.inr _)), .inl 1 => True
      | _, _ => False := by
  unfold k2rPendant; rfl

@[simp] theorem k2rPendant_adj_inl_inl (p q r : ℕ) (i j : Fin 2) :
    ¬ (k2rPendant p q r).Adj (.inl i) (.inl j) := by
  rw [k2rPendant_def]; exact not_false

@[simp] theorem k2rPendant_adj_inr_inr (p q r : ℕ) (x y : Fin r ⊕ Fin p ⊕ Fin q) :
    ¬ (k2rPendant p q r).Adj (.inr x) (.inr y) := by
  rw [k2rPendant_def]
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> exact not_false

@[simp] theorem k2rPendant_adj_inl_inr_inl (p q r : ℕ) (i : Fin 2) (k : Fin r) :
    (k2rPendant p q r).Adj (.inl i) (.inr (.inl k)) := by
  rw [k2rPendant_def]; trivial

@[simp] theorem k2rPendant_adj_inr_inl_inl (p q r : ℕ) (k : Fin r) (i : Fin 2) :
    (k2rPendant p q r).Adj (.inr (.inl k)) (.inl i) := by
  rw [k2rPendant_def]; trivial

@[simp] theorem k2rPendant_adj_inl_inr_inr_inl (p q r : ℕ) (i : Fin 2) (a : Fin p) :
    (k2rPendant p q r).Adj (.inl i) (.inr (.inr (.inl a))) ↔ i = 0 := by
  rw [k2rPendant_def]; fin_cases i <;> simp

@[simp] theorem k2rPendant_adj_inr_inr_inl_inl (p q r : ℕ) (a : Fin p) (i : Fin 2) :
    (k2rPendant p q r).Adj (.inr (.inr (.inl a))) (.inl i) ↔ i = 0 := by
  rw [k2rPendant_def]; fin_cases i <;> simp

@[simp] theorem k2rPendant_adj_inl_inr_inr_inr (p q r : ℕ) (i : Fin 2) (b : Fin q) :
    (k2rPendant p q r).Adj (.inl i) (.inr (.inr (.inr b))) ↔ i = 1 := by
  rw [k2rPendant_def]; fin_cases i <;> simp

@[simp] theorem k2rPendant_adj_inr_inr_inr_inl (p q r : ℕ) (b : Fin q) (i : Fin 2) :
    (k2rPendant p q r).Adj (.inr (.inr (.inr b))) (.inl i) ↔ i = 1 := by
  rw [k2rPendant_def]; fin_cases i <;> simp

/-- Symmetry isomorphism $K_{2, r}^{p, q} \simeq_g K_{2, r}^{q, p}$. -/
def k2rPendantCommIso (p q r : ℕ) : k2rPendant p q r ≃g k2rPendant q p r where
  toEquiv := Equiv.sumCongr (Equiv.addLeft (1 : Fin 2))
    (Equiv.sumCongr (Equiv.refl (Fin r)) (Equiv.sumComm (Fin p) (Fin q)))
  map_rel_iff' {x y} := by
    rcases x with i | (k | (a | b)) <;> rcases y with j | (l | (c | d)) <;>
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.coe_refl, id_eq,
        Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, Equiv.coe_addLeft,
        k2rPendant_adj_inl_inl, k2rPendant_adj_inr_inr, k2rPendant_adj_inl_inr_inl,
        k2rPendant_adj_inr_inl_inl, k2rPendant_adj_inl_inr_inr_inl,
        k2rPendant_adj_inr_inr_inl_inl, k2rPendant_adj_inl_inr_inr_inr,
        k2rPendant_adj_inr_inr_inr_inl]
    all_goals first | (fin_cases i <;> simp) | (fin_cases j <;> simp)

/-- Every vertex of $K_{2, r}^{p, q}$ has a neighbor when $1 \le r$. -/
theorem k2rPendant_forall_exists_adj {p q r : ℕ} (hr : 1 ≤ r)
    (x : Fin 2 ⊕ Fin r ⊕ Fin p ⊕ Fin q) : ∃ y, (k2rPendant p q r).Adj x y := by
  rcases x with i | (k | (a | b))
  · exact ⟨.inr (.inl ⟨0, hr⟩), by simp⟩
  · exact ⟨.inl 0, by simp⟩
  · exact ⟨.inl 0, by simp⟩
  · exact ⟨.inl 1, by simp⟩

/-- Sufficient vertex-set criterion for embedding $K_{2, r}^{p, q}$ into `G`. -/
theorem isContained_k2rPendant_of_sets {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p q r : ℕ} {u v : V} (huv : u ≠ v)
    {R P Q : Finset V}
    (hR_sub : R ⊆ G.neighborFinset u ∩ G.neighborFinset v) (hR_card : r ≤ #R)
    (hP_sub : P ⊆ (G.neighborFinset u).erase v \ R) (hP_card : p ≤ #P)
    (hQ_sub : Q ⊆ (G.neighborFinset v).erase u \ (R ∪ P)) (hQ_card : q ≤ #Q) :
    k2rPendant p q r ⊑ G := by
  classical
  obtain ⟨R', hR's, hR'c⟩ := Finset.exists_subset_card_eq hR_card
  obtain ⟨P', hP's, hP'c⟩ := Finset.exists_subset_card_eq hP_card
  obtain ⟨Q', hQ's, hQ'c⟩ := Finset.exists_subset_card_eq hQ_card
  have hR'sub : R' ⊆ G.neighborFinset u ∩ G.neighborFinset v := hR's.trans hR_sub
  have hP'sub : P' ⊆ (G.neighborFinset u).erase v \ R := hP's.trans hP_sub
  have hQ'sub : Q' ⊆ (G.neighborFinset v).erase u \ (R ∪ P) := hQ's.trans hQ_sub
  let eR : Fin r ≃ R' := (Finset.equivFinOfCardEq hR'c).symm
  let eP : Fin p ≃ P' := (Finset.equivFinOfCardEq hP'c).symm
  let eQ : Fin q ≃ Q' := (Finset.equivFinOfCardEq hQ'c).symm
  let f : Fin 2 ⊕ Fin r ⊕ Fin p ⊕ Fin q → V := fun x ↦
    match x with
    | .inl 0 => u
    | .inl 1 => v
    | .inr (.inl k) => (eR k).1
    | .inr (.inr (.inl a)) => (eP a).1
    | .inr (.inr (.inr b)) => (eQ b).1
  have huR : ∀ x ∈ R', x ≠ u := fun x hx ↦
    ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (hR'sub hx)).1).ne.symm
  have hvR : ∀ x ∈ R', x ≠ v := fun x hx ↦
    ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (hR'sub hx)).2).ne.symm
  have huP : ∀ x ∈ P', x ≠ u := fun x hx ↦
    ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp
      (Finset.mem_sdiff.mp (hP'sub hx)).1).2).ne.symm
  have hvP : ∀ x ∈ P', x ≠ v := fun x hx ↦
    (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hP'sub hx)).1).1
  have hRP : ∀ x ∈ P', x ∉ R' := fun x hx hxR ↦
    (Finset.mem_sdiff.mp (hP'sub hx)).2 (hR's hxR)
  have huQ : ∀ x ∈ Q', x ≠ u := fun x hx ↦
    (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hQ'sub hx)).1).1
  have hvQ : ∀ x ∈ Q', x ≠ v := fun x hx ↦
    ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp
      (Finset.mem_sdiff.mp (hQ'sub hx)).1).2).ne.symm
  have hRQ : ∀ x ∈ Q', x ∉ R' := fun x hx hxR ↦
    (Finset.mem_sdiff.mp (hQ'sub hx)).2 (Finset.mem_union_left P (hR's hxR))
  have hPQ : ∀ x ∈ Q', x ∉ P' := fun x hx hxP ↦
    (Finset.mem_sdiff.mp (hQ'sub hx)).2 (Finset.mem_union_right R (hP's hxP))
  refine ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, fun x y heq ↦ ?_⟩⟩
  · rcases x with i | (k | (a | b)) <;> rcases y with j | (l | (c | d))
    · simp at hxy
    · fin_cases i
      · exact (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (hR'sub (eR l).2)).1
      · exact (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (hR'sub (eR l).2)).2
    · fin_cases i
      · exact (G.mem_neighborFinset _ _).mp
          (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hP'sub (eP c).2)).1).2
      · simp at hxy
    · fin_cases i
      · simp at hxy
      · exact (G.mem_neighborFinset _ _).mp
          (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hQ'sub (eQ d).2)).1).2
    · fin_cases j
      · exact ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (hR'sub (eR k).2)).1).symm
      · exact ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (hR'sub (eR k).2)).2).symm
    · simp at hxy
    · simp at hxy
    · simp at hxy
    · fin_cases j
      · exact ((G.mem_neighborFinset _ _).mp
          (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hP'sub (eP a).2)).1).2).symm
      · simp at hxy
    · simp at hxy
    · simp at hxy
    · simp at hxy
    · fin_cases j
      · simp at hxy
      · exact ((G.mem_neighborFinset _ _).mp
          (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hQ'sub (eQ b).2)).1).2).symm
    · simp at hxy
    · simp at hxy
    · simp at hxy
  · rcases x with i | (k | (a | b)) <;> rcases y with j | (l | (c | d))
    · fin_cases i <;> fin_cases j <;> simp_all [f]
    · fin_cases i
      · exact absurd heq.symm (huR _ (eR l).2)
      · exact absurd heq.symm (hvR _ (eR l).2)
    · fin_cases i
      · exact absurd heq.symm (huP _ (eP c).2)
      · exact absurd heq.symm (hvP _ (eP c).2)
    · fin_cases i
      · exact absurd heq.symm (huQ _ (eQ d).2)
      · exact absurd heq.symm (hvQ _ (eQ d).2)
    · fin_cases j
      · exact absurd heq (huR _ (eR k).2)
      · exact absurd heq (hvR _ (eR k).2)
    · exact congrArg (Sum.inr ∘ Sum.inl) (eR.injective (Subtype.ext heq))
    · change (eR k).1 = (eP c).1 at heq
      exact absurd heq (fun h ↦ hRP _ (eP c).2 (h ▸ (eR k).2))
    · change (eR k).1 = (eQ d).1 at heq
      exact absurd heq (fun h ↦ hRQ _ (eQ d).2 (h ▸ (eR k).2))
    · fin_cases j
      · exact absurd heq (huP _ (eP a).2)
      · exact absurd heq (hvP _ (eP a).2)
    · change (eP a).1 = (eR l).1 at heq
      exact absurd heq.symm (fun h ↦ hRP _ (eP a).2 (h ▸ (eR l).2))
    · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (eP.injective (Subtype.ext heq))
    · change (eP a).1 = (eQ d).1 at heq
      exact absurd heq (fun h ↦ hPQ _ (eQ d).2 (h ▸ (eP a).2))
    · fin_cases j
      · exact absurd heq (huQ _ (eQ b).2)
      · exact absurd heq (hvQ _ (eQ b).2)
    · change (eQ b).1 = (eR l).1 at heq
      exact absurd heq.symm (fun h ↦ hRQ _ (eQ b).2 (h ▸ (eR l).2))
    · change (eQ b).1 = (eP c).1 at heq
      exact absurd heq.symm (fun h ↦ hPQ _ (eQ b).2 (h ▸ (eP c).2))
    · exact congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (eQ.injective (Subtype.ext heq))

/-- In any finite $K_{2, r}^{p, q}$-free graph, two distinct vertices share at most `p + q + r - 1`
common neighbors. -/
theorem card_commonNeighbors_le_of_free_k2rPendant {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p q r : ℕ}
    (hfree : (k2rPendant p q r).Free G) {u v : V} (huv : u ≠ v) :
    #(G.neighborFinset u ∩ G.neighborFinset v) ≤ p + q + r - 1 := by
  by_contra hlt
  set C := G.neighborFinset u ∩ G.neighborFinset v
  have hge : r + p + q ≤ #C := by omega
  obtain ⟨R, hRC, hRc⟩ := Finset.exists_subset_card_eq (show r ≤ #C by omega)
  have hCR_card : p + q ≤ #(C \ R) := by
    rw [Finset.card_sdiff_of_subset hRC, hRc]; omega
  obtain ⟨P, hPCR, hPc⟩ := Finset.exists_subset_card_eq (show p ≤ #(C \ R) by omega)
  have hP_sub : P ⊆ (G.neighborFinset u).erase v \ R := by
    intro x hx
    have hx' := hPCR hx
    rw [Finset.mem_sdiff] at hx' ⊢
    refine ⟨Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hx'.1).1⟩, hx'.2⟩
    exact ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hx'.1).2).ne.symm
  have hCR_disj : Disjoint R P :=
    Finset.disjoint_left.mpr fun _ hxR hxP ↦ (Finset.mem_sdiff.mp (hPCR hxP)).2 hxR
  have hCRP_card : q ≤ #(C \ (R ∪ P)) := by
    have hsub : R ∪ P ⊆ C := Finset.union_subset hRC (hPCR.trans Finset.sdiff_subset)
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hCR_disj, hRc, hPc]
    omega
  have hQ_sub : C \ (R ∪ P) ⊆ (G.neighborFinset v).erase u \ (R ∪ P) := by
    intro x hx
    rw [Finset.mem_sdiff] at hx ⊢
    refine ⟨Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hx.1).2⟩, hx.2⟩
    exact ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hx.1).1).ne.symm
  exact hfree (isContained_k2rPendant_of_sets huv hRC hRc.ge hP_sub hPc.ge hQ_sub hCRP_card)

/-- `k` vertex-disjoint cliques of size `m` on `Fin k × Fin m`. -/
def disjointCliques (k m : ℕ) : SimpleGraph (Fin k × Fin m) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Definitional unfolding of adjacency in `disjointCliques`. -/
theorem disjointCliques_def (k m : ℕ) (x y : Fin k × Fin m) :
    (disjointCliques k m).Adj x y = (x.1 = y.1 ∧ x.2 ≠ y.2) := by
  unfold disjointCliques; rfl

@[simp] theorem disjointCliques_adj (k m : ℕ) (x y : Fin k × Fin m) :
    (disjointCliques k m).Adj x y ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := by
  rw [disjointCliques_def]

/-- Embedded `k` vertex-disjoint cliques of size `m` plus `n - k * m` isolated vertices on
`Fin n`. -/
def disjointCliquesFin (k m n : ℕ) (hkm : k * m ≤ n) : SimpleGraph (Fin n) :=
  (disjointCliques k m).map (finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hkm))

/-- Definitional unfolding of `disjointCliquesFin`. -/
theorem disjointCliquesFin_def (k m n : ℕ) (hkm : k * m ≤ n) :
    disjointCliquesFin k m n hkm =
      (disjointCliques k m).map (finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hkm)) := by
  unfold disjointCliquesFin; rfl

/-- When `1 ≤ r` and `m ≤ p + q + r + 1`, `disjointCliques k m` is $K_{2, r}^{p, q}$-free. -/
theorem free_k2rPendant_disjointCliques {p q r k m : ℕ} (hr : 1 ≤ r)
    (hm : m ≤ p + q + r + 1) :
    (k2rPendant p q r).Free (disjointCliques k m) := by
  rintro ⟨f⟩
  let r₀ : Fin r := ⟨0, hr⟩
  let b : Fin k := (f (.inl 0)).1
  have hbr : (f (.inr (.inl r₀))).1 = b := by
    have hadj := f.toHom.map_rel (k2rPendant_adj_inl_inr_inl p q r 0 r₀)
    exact ((disjointCliques_adj k m _ _).mp hadj).1.symm
  have hb1 : (f (.inl 1)).1 = b := by
    have hadj := f.toHom.map_rel (k2rPendant_adj_inl_inr_inl p q r 1 r₀)
    exact ((disjointCliques_adj k m _ _).mp hadj).1.trans hbr
  have hball : ∀ x : Fin 2 ⊕ Fin r ⊕ Fin p ⊕ Fin q, (f x).1 = b := by
    rintro (i | (k' | (a | c)))
    · fin_cases i
      · rfl
      · exact hb1
    · exact ((disjointCliques_adj k m _ _).mp
        (f.toHom.map_rel (k2rPendant_adj_inl_inr_inl p q r 0 k'))).1.symm
    · exact ((disjointCliques_adj k m _ _).mp
        (f.toHom.map_rel ((k2rPendant_adj_inl_inr_inr_inl p q r 0 a).mpr rfl))).1.symm
    · exact (((disjointCliques_adj k m _ _).mp
        (f.toHom.map_rel ((k2rPendant_adj_inl_inr_inr_inr p q r 1 c).mpr rfl))).1.symm).trans hb1
  have hinj : Function.Injective fun x : Fin 2 ⊕ Fin r ⊕ Fin p ⊕ Fin q ↦ (f x).2 := by
    intro x y heq
    exact f.injective (Prod.ext ((hball x).trans (hball y).symm) heq)
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_sum, Fintype.card_fin] at hle
  omega

/-- When `1 ≤ r` and `m ≤ p + q + r + 1`, `disjointCliquesFin k m n hkm` is
$K_{2, r}^{p, q}$-free. -/
theorem free_k2rPendant_disjointCliquesFin {p q r k m n : ℕ} (hr : 1 ≤ r)
    (hm : m ≤ p + q + r + 1) (hkm : k * m ≤ n) :
    (k2rPendant p q r).Free (disjointCliquesFin k m n hkm) := by
  rw [disjointCliquesFin_def,
    free_map_iff_of_forall_exists_adj (k2rPendant_forall_exists_adj hr)]
  exact free_k2rPendant_disjointCliques hr hm

end PendantAndCliques

/-! ### 2. Exact $K_{2, t}$ Copy Counts via Common-Neighbor Choose Sums -/

section K2tCopyCounting

/-- Sum over ordered pairs `u ≠ v` of `(#(N(u) ∩ N(v))).choose t`. -/
def pairCommonChooseSum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) : ℕ :=
  ∑ u : V, ∑ v ∈ Finset.univ.erase u, (#(G.neighborFinset u ∩ G.neighborFinset v)).choose t

/-- Definitional unfolding of `pairCommonChooseSum`. -/
theorem pairCommonChooseSum_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) :
    pairCommonChooseSum G t =
      ∑ u : V, ∑ v ∈ Finset.univ.erase u, (#(G.neighborFinset u ∩ G.neighborFinset v)).choose t :=
  by unfold pairCommonChooseSum; rfl

private def copyK2tEquiv {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) :
    Copy (completeBipartiteGraph (Fin 2) (Fin t)) G ≃
      (p : Σ u : V, ↥(Finset.univ.erase u)) ×
        (Fin t ↪ ↥(G.neighborFinset p.1 ∩ G.neighborFinset p.2.1)) where
  toFun c :=
    let u := c (.inl 0)
    let v := c (.inl 1)
    have huv : v ∈ Finset.univ.erase u :=
      Finset.mem_erase.mpr ⟨fun h ↦ by
        have h01 := Sum.inl.inj (c.injective h)
        exact absurd h01 (by decide), Finset.mem_univ v⟩
    ⟨⟨u, ⟨v, huv⟩⟩,
      { toFun := fun j ↦ ⟨c (.inr j), Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr (c.toHom.map_rel (by simp)),
           (G.mem_neighborFinset _ _).mpr (c.toHom.map_rel (by simp))⟩⟩
        inj' := fun _ _ h ↦ Sum.inr_injective (c.injective (Subtype.ext_iff.mp h)) }⟩
  invFun p :=
    { toHom :=
        { toFun := fun x ↦
            match x with
            | .inl 0 => p.1.1
            | .inl 1 => p.1.2.1
            | .inr j => (p.2 j).1
          map_rel' := by
            rintro (i | j) (i' | j') h
            · simp [completeBipartiteGraph_adj] at h
            · fin_cases i
              · exact (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (p.2 j').2).1
              · exact (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (p.2 j').2).2
            · fin_cases i'
              · exact ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (p.2 j).2).1).symm
              · exact ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (p.2 j).2).2).symm
            · simp [completeBipartiteGraph_adj] at h }
      injective' := by
        have hvu : p.1.2.1 ≠ p.1.1 := (Finset.mem_erase.mp p.1.2.2).1
        have hu_ne : ∀ j : Fin t, (p.2 j).1 ≠ p.1.1 := fun j ↦
          ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (p.2 j).2).1).ne.symm
        have hv_ne : ∀ j : Fin t, (p.2 j).1 ≠ p.1.2.1 := fun j ↦
          ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (p.2 j).2).2).ne.symm
        rintro (i | j) (i' | j') heq
        · fin_cases i <;> fin_cases i'
          · rfl
          · exact absurd heq hvu.symm
          · exact absurd heq hvu
          · rfl
        · fin_cases i
          · exact absurd heq.symm (hu_ne j')
          · exact absurd heq.symm (hv_ne j')
        · fin_cases i'
          · exact absurd heq (hu_ne j)
          · exact absurd heq (hv_ne j)
        · exact congrArg Sum.inr (p.2.injective (Subtype.ext heq)) }
  left_inv c := by
    ext x
    rcases x with i | j
    · fin_cases i <;> rfl
    · rfl
  right_inv p := by
    rcases p with ⟨⟨u, ⟨v, hv⟩⟩, g⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    ext j; rfl

/-- Exact formula for labelled copies of $K_{2, t}$:
`G.labelledCopyCount K_{2, t} = t! * pairCommonChooseSum G t`. -/
theorem labelledCopyCount_k2t_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) :
    G.labelledCopyCount (completeBipartiteGraph (Fin 2) (Fin t)) =
      t.factorial * pairCommonChooseSum G t := by
  classical
  rw [labelledCopyCount, Fintype.card_eq_nat_card, Nat.card_congr (copyK2tEquiv G t),
    Nat.card_eq_fintype_card]
  calc Fintype.card ((p : Σ u : V, ↥(Finset.univ.erase u)) ×
          (Fin t ↪ ↥(G.neighborFinset p.1 ∩ G.neighborFinset p.2.1)))
      = ∑ p : Σ u : V, ↥(Finset.univ.erase u),
          (#(G.neighborFinset p.1 ∩ G.neighborFinset p.2.1)).descFactorial t := by
        rw [Fintype.card_sigma]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
    _ = ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          (#(G.neighborFinset u ∩ G.neighborFinset v)).descFactorial t := by
        rw [Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        exact (Finset.univ.erase u).sum_coe_sort
          (fun v ↦ (#(G.neighborFinset u ∩ G.neighborFinset v)).descFactorial t)
    _ = ∑ u : V, ∑ v ∈ Finset.univ.erase u,
          t.factorial * (#(G.neighborFinset u ∩ G.neighborFinset v)).choose t := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        exact Nat.descFactorial_eq_factorial_mul_choose _ t
    _ = t.factorial * pairCommonChooseSum G t := by
        simp_rw [← Finset.mul_sum, pairCommonChooseSum_def]

private lemma isLeft_apply_inl_k2t {t : ℕ} (ht : 3 ≤ t)
    (σ : completeBipartiteGraph (Fin 2) (Fin t) ≃g completeBipartiteGraph (Fin 2) (Fin t))
    (i : Fin 2) : (σ (.inl i)).isLeft = true := by
  cases h : σ (.inl i) with
  | inl _ => rfl
  | inr j =>
    exfalso
    have hex : ∀ k : Fin t, ∃ a : Fin 2, σ (.inr k) = .inl a := fun k ↦ by
      have hadj : (completeBipartiteGraph (Fin 2) (Fin t)).Adj (.inr j) (σ (.inr k)) := by
        rw [← h]; exact σ.map_rel_iff.mpr (by simp)
      cases hk : σ (.inr k) with
      | inl a => exact ⟨a, rfl⟩
      | inr _ => rw [hk] at hadj; simp [completeBipartiteGraph_adj] at hadj
    let g : Fin t → Fin 2 := fun k ↦ (hex k).choose
    have hgj : ∀ k : Fin t, σ (.inr k) = .inl (g k) := fun k ↦ (hex k).choose_spec
    have hinj : Function.Injective g := fun k₁ k₂ heq ↦
      Sum.inr_injective
        (σ.injective ((hgj k₁).trans ((congrArg Sum.inl heq).trans (hgj k₂).symm)))
    have hle := Fintype.card_le_of_injective g hinj
    simp only [Fintype.card_fin] at hle
    omega

/-- For `t ≥ 3`, `|Aut(K_{2, t})| = 2 * t!`. -/
theorem card_iso_k2t_of_ge_three {t : ℕ} (ht : 3 ≤ t) :
    Nat.card (completeBipartiteGraph (Fin 2) (Fin t) ≃g
      completeBipartiteGraph (Fin 2) (Fin t)) = 2 * t.factorial := by
  classical
  let K := completeBipartiteGraph (Fin 2) (Fin t)
  have hR : ∀ σ : K ≃g K, ∀ k : Fin t, (σ (.inr k)).isRight = true := fun σ k ↦ by
    cases h : σ (.inr k) with
    | inr _ => rfl
    | inl a =>
      have hl := isLeft_apply_inl_k2t ht σ.symm a
      have hsym : σ.symm (.inl a) = .inr k := by rw [← h]; exact σ.symm_apply_apply _
      rw [hsym] at hl
      simp at hl
  let e : (K ≃g K) ≃ Equiv.Perm (Fin 2) × Equiv.Perm (Fin t) :=
    { toFun := fun σ ↦
        (Equiv.ofBijective (fun i ↦ (σ (.inl i)).getLeft (isLeft_apply_inl_k2t ht σ i))
          ((Finite.injective_iff_bijective.mp fun i₁ i₂ heq ↦ by
            apply Sum.inl_injective; apply σ.injective
            rw [← Sum.inl_getLeft _ (isLeft_apply_inl_k2t ht σ i₁),
              ← Sum.inl_getLeft _ (isLeft_apply_inl_k2t ht σ i₂)]
            exact congrArg Sum.inl heq)),
         Equiv.ofBijective (fun k ↦ (σ (.inr k)).getRight (hR σ k))
          ((Finite.injective_iff_bijective.mp fun k₁ k₂ heq ↦ by
            apply Sum.inr_injective; apply σ.injective
            rw [← Sum.inr_getRight _ (hR σ k₁), ← Sum.inr_getRight _ (hR σ k₂)]
            exact congrArg Sum.inr heq)))
      invFun := fun p ↦
        { toEquiv := Equiv.sumCongr p.1 p.2
          map_rel_iff' := by
            rintro (i | k) (j | l) <;> simp [K, completeBipartiteGraph_adj] }
      left_inv := fun σ ↦ by
        ext x
        rcases x with i | k
        · exact Sum.inl_getLeft _ (isLeft_apply_inl_k2t ht σ i)
        · exact Sum.inr_getRight _ (hR σ k)
      right_inv := fun p ↦ by
        ext x
        · rfl
        · rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  rfl

private def cycle4IsoK22 : cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toEquiv :=
    { toFun := fun
        | 0 => .inl 0
        | 1 => .inr 0
        | 2 => .inl 1
        | 3 => .inr 1
      invFun := fun
        | .inl 0 => 0
        | .inr 0 => 1
        | .inl 1 => 2
        | .inr 1 => 3
      left_inv := fun x ↦ by fin_cases x <;> rfl
      right_inv := fun x ↦ by
        rcases x with i | j
        · fin_cases i <;> rfl
        · fin_cases j <;> rfl }
  map_rel_iff' {a b} := by
    rw [completeBipartiteGraph_adj, cycleGraph_adj]
    fin_cases a <;> fin_cases b <;> decide

/-- `|Aut(K_{2, 2})| = 8`. -/
theorem card_iso_k22 :
    Nat.card (completeBipartiteGraph (Fin 2) (Fin 2) ≃g
      completeBipartiteGraph (Fin 2) (Fin 2)) = 8 := by
  let e : (completeBipartiteGraph (Fin 2) (Fin 2) ≃g completeBipartiteGraph (Fin 2) (Fin 2)) ≃
      (cycleGraph 4 ≃g cycleGraph 4) :=
    { toFun := fun σ ↦ cycle4IsoK22.symm.comp (σ.comp cycle4IsoK22)
      invFun := fun τ ↦ cycle4IsoK22.comp (τ.comp cycle4IsoK22.symm)
      left_inv := fun σ ↦ by ext x; simp
      right_inv := fun τ ↦ by ext x; simp }
  rw [Nat.card_congr e, card_iso_cycleGraph (r := 4) (by decide)]

/-- Symmetry multiplier relating `pairCommonChooseSum G t` to `G.copyCount K_{2, t}`:
`4` when `t = 2` and `2` when `t ≥ 3`. -/
def k2tFactor (t : ℕ) : ℕ := if t = 2 then 4 else 2

/-- Definitional unfolding of `k2tFactor`. -/
theorem k2tFactor_def (t : ℕ) : k2tFactor t = if t = 2 then 4 else 2 := by
  unfold k2tFactor; rfl

@[simp] theorem k2tFactor_two : k2tFactor 2 = 4 := by
  rw [k2tFactor_def]; rfl

@[simp] theorem k2tFactor_of_ne_two {t : ℕ} (ht : t ≠ 2) : k2tFactor t = 2 := by
  rw [k2tFactor_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h ht

theorem k2tFactor_pos (t : ℕ) : 0 < k2tFactor t := by
  rw [k2tFactor_def]; split_ifs <;> decide

/-- Cleared-factor identity relating `G.copyCount K_{2, t}` to `pairCommonChooseSum G t` for all
`t ≥ 2`. -/
theorem k2tFactor_mul_copyCount_k2t {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) :
    k2tFactor t * G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) =
      pairCommonChooseSum G t := by
  have horb :=
    labelledCopyCount_eq_card_iso_mul_copyCount G (completeBipartiteGraph (Fin 2) (Fin t))
  rw [labelledCopyCount_k2t_eq] at horb
  rcases eq_or_lt_of_le ht with rfl | ht3
  · rw [card_iso_k22] at horb
    simp only [k2tFactor_two, Nat.factorial_two] at horb ⊢
    omega
  · rw [card_iso_k2t_of_ge_three ht3] at horb
    rw [k2tFactor_of_ne_two (by omega)]
    have hfac : 0 < t.factorial := Nat.factorial_pos t
    have hmul : t.factorial * (2 * G.copyCount (completeBipartiteGraph (Fin 2) (Fin t))) =
        t.factorial * pairCommonChooseSum G t := by
      linarith
    exact Nat.mul_left_cancel hfac hmul

/-- Common-neighbor choose sum of the complete graph $K_m$. -/
theorem pairCommonChooseSum_top (m t : ℕ) :
    pairCommonChooseSum (⊤ : SimpleGraph (Fin m)) t = m * (m - 1) * (m - 2).choose t := by
  rw [pairCommonChooseSum_def]
  have hpair : ∀ u : Fin m, ∀ v ∈ Finset.univ.erase u,
      #((⊤ : SimpleGraph (Fin m)).neighborFinset u ∩
        (⊤ : SimpleGraph (Fin m)).neighborFinset v) = m - 2 := by
    intro u v hv
    have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
    have hsub : (⊤ : SimpleGraph (Fin m)).neighborFinset u ∩
        (⊤ : SimpleGraph (Fin m)).neighborFinset v =
        (Finset.univ.erase u).erase v := by
      ext w
      simp only [Finset.mem_inter, mem_neighborFinset, top_adj, Finset.mem_erase,
        Finset.mem_univ, and_true]
      tauto
    rw [hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  calc ∑ u : Fin m, ∑ v ∈ Finset.univ.erase u,
        (#((⊤ : SimpleGraph (Fin m)).neighborFinset u ∩
          (⊤ : SimpleGraph (Fin m)).neighborFinset v)).choose t
      = ∑ u : Fin m, ∑ _v ∈ Finset.univ.erase u, (m - 2).choose t := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v hv ↦ ?_
        rw [hpair u v hv]
    _ = m * (m - 1) * (m - 2).choose t := by
        simp [Finset.card_erase_of_mem (Finset.mem_univ _), mul_assoc]

/-- Cleared-factor identity for `K_m.copyCount K_{2, t}` (`t ≥ 2`). -/
theorem k2tFactor_mul_copyCount_k2t_top (m : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    k2tFactor t * (⊤ : SimpleGraph (Fin m)).copyCount (completeBipartiteGraph (Fin 2) (Fin t)) =
      m * (m - 1) * (m - 2).choose t := by
  classical
  rw [k2tFactor_mul_copyCount_k2t _ ht, pairCommonChooseSum_top]

/-- Exact $K_{2, t}$ copy count in `disjointCliques k m` (`t ≥ 2`). -/
theorem copyCount_k2t_disjointCliques (k m : ℕ) {t : ℕ} (ht : 2 ≤ t) :
    (disjointCliques k m).copyCount (completeBipartiteGraph (Fin 2) (Fin t)) =
      k * (⊤ : SimpleGraph (Fin m)).copyCount (completeBipartiteGraph (Fin 2) (Fin t)) := by
  classical
  have hsum : pairCommonChooseSum (disjointCliques k m) t =
      k * (m * (m - 1) * (m - 2).choose t) := by
    rw [pairCommonChooseSum_def]
    have hinner : ∀ u : Fin k × Fin m,
        ∑ v ∈ Finset.univ.erase u,
          (#((disjointCliques k m).neighborFinset u ∩
            (disjointCliques k m).neighborFinset v)).choose t =
          (m - 1) * (m - 2).choose t := by
      intro ⟨b, i⟩
      have hsplit : Finset.univ.erase (b, i) =
          ((Finset.univ.erase (b, i)).filter fun v ↦ v.1 = b) ∪
          ((Finset.univ.erase (b, i)).filter fun v ↦ v.1 ≠ b) := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint ((Finset.univ.erase (b, i)).filter fun v ↦ v.1 = b)
          ((Finset.univ.erase (b, i)).filter fun v ↦ v.1 ≠ b) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      rw [hsplit, Finset.sum_union hdisj]
      have hzero : ∑ v ∈ (Finset.univ.erase (b, i)).filter fun v ↦ v.1 ≠ b,
          (#((disjointCliques k m).neighborFinset (b, i) ∩
            (disjointCliques k m).neighborFinset v)).choose t = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hne : v.1 ≠ b := (Finset.mem_filter.mp hv).2
        have hemp : (disjointCliques k m).neighborFinset (b, i) ∩
            (disjointCliques k m).neighborFinset v = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          simp only [Finset.mem_inter, mem_neighborFinset, disjointCliques_adj] at hw
          exact hne (hw.2.1.trans hw.1.1.symm)
        rw [hemp, Finset.card_empty]
        exact Nat.choose_eq_zero_of_lt (by omega)
      have hsame : ∀ v ∈ (Finset.univ.erase (b, i)).filter fun v ↦ v.1 = b,
          #((disjointCliques k m).neighborFinset (b, i) ∩
            (disjointCliques k m).neighborFinset v) = m - 2 := by
        intro ⟨b', j⟩ hv
        rcases Finset.mem_filter.mp hv with ⟨hmem, rfl⟩
        have hij : j ≠ i := fun h ↦ (Finset.mem_erase.mp hmem).1 (Prod.ext rfl h)
        let s : Finset (Fin m) := (Finset.univ.erase i).erase j
        have hcard : #s = m - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩),
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega
        rw [← hcard]
        refine Finset.card_bij (fun w _ ↦ w.2) ?_ ?_ ?_
        · rintro ⟨c, l⟩ hw
          simp only [Finset.mem_inter, mem_neighborFinset, disjointCliques_adj] at hw
          exact Finset.mem_erase.mpr ⟨hw.2.2.symm,
            Finset.mem_erase.mpr ⟨hw.1.2.symm, Finset.mem_univ _⟩⟩
        · rintro ⟨c₁, l₁⟩ hw₁ ⟨c₂, l₂⟩ hw₂ heq
          simp only [Finset.mem_inter, mem_neighborFinset, disjointCliques_adj] at hw₁ hw₂
          exact Prod.ext (hw₁.1.1.symm.trans hw₂.1.1) heq
        · intro l hl
          simp only [s, Finset.mem_erase, Finset.mem_univ, and_true] at hl
          refine ⟨(b', l), Finset.mem_inter.mpr ⟨?_, ?_⟩, rfl⟩
          · exact (mem_neighborFinset _ _ _).mpr
              ((disjointCliques_adj _ _ _ _).mpr ⟨rfl, hl.2.symm⟩)
          · exact (mem_neighborFinset _ _ _).mpr
              ((disjointCliques_adj _ _ _ _).mpr ⟨rfl, hl.1.symm⟩)
      have hcard_same : #((Finset.univ.erase (b, i)).filter fun v ↦ v.1 = b) = m - 1 := by
        have hcm : #((Finset.univ : Finset (Fin m)).erase i) = m - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        rw [← hcm]
        refine Finset.card_bij (fun v _ ↦ v.2) ?_ ?_ ?_
        · rintro ⟨b', j⟩ hv
          rcases Finset.mem_filter.mp hv with ⟨hmem, rfl⟩
          exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hmem).1 (Prod.ext rfl h),
            Finset.mem_univ _⟩
        · rintro ⟨b₁, j₁⟩ hv₁ ⟨b₂, j₂⟩ hv₂ heq
          exact Prod.ext ((Finset.mem_filter.mp hv₁).2.trans (Finset.mem_filter.mp hv₂).2.symm) heq
        · intro j hj
          exact ⟨(b, j), Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
            ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (congrArg Prod.snd h), Finset.mem_univ _⟩, rfl⟩,
            rfl⟩
      rw [hzero, add_zero]
      calc ∑ v ∈ (Finset.univ.erase (b, i)).filter fun v ↦ v.1 = b,
            (#((disjointCliques k m).neighborFinset (b, i) ∩
              (disjointCliques k m).neighborFinset v)).choose t
          = ∑ _v ∈ (Finset.univ.erase (b, i)).filter fun v ↦ v.1 = b, (m - 2).choose t :=
            Finset.sum_congr rfl fun v hv ↦ by rw [hsame v hv]
        _ = (m - 1) * (m - 2).choose t := by rw [Finset.sum_const, hcard_same, smul_eq_mul]
    calc ∑ u : Fin k × Fin m, ∑ v ∈ Finset.univ.erase u,
          (#((disjointCliques k m).neighborFinset u ∩
            (disjointCliques k m).neighborFinset v)).choose t
        = ∑ _u : Fin k × Fin m, (m - 1) * (m - 2).choose t :=
          Finset.sum_congr rfl fun u _ ↦ hinner u
      _ = k * (m * (m - 1) * (m - 2).choose t) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin, smul_eq_mul]
          ring
  have hleft := k2tFactor_mul_copyCount_k2t (disjointCliques k m) ht
  have hright := k2tFactor_mul_copyCount_k2t_top m ht
  rw [hsum, ← hright] at hleft
  have hmul :
      k2tFactor t * (disjointCliques k m).copyCount (completeBipartiteGraph (Fin 2) (Fin t)) =
      k2tFactor t *
        (k * (⊤ : SimpleGraph (Fin m)).copyCount (completeBipartiteGraph (Fin 2) (Fin t))) := by
    linarith
  exact Nat.mul_left_cancel (k2tFactor_pos t) hmul

/-- Exact $K_{2, t}$ copy count in `disjointCliquesFin k m n hkm` (`t ≥ 2`). -/
theorem copyCount_k2t_disjointCliquesFin (k m n : ℕ) (hkm : k * m ≤ n) {t : ℕ} (ht : 2 ≤ t) :
    (disjointCliquesFin k m n hkm).copyCount (completeBipartiteGraph (Fin 2) (Fin t)) =
      k * (⊤ : SimpleGraph (Fin m)).copyCount (completeBipartiteGraph (Fin 2) (Fin t)) := by
  have hno : ∀ w : Fin 2 ⊕ Fin t, ∃ w', (completeBipartiteGraph (Fin 2) (Fin t)).Adj w w' := by
    rintro (i | j)
    · exact ⟨.inr ⟨0, by omega⟩, by simp⟩
    · exact ⟨.inl 0, by simp⟩
  rw [disjointCliquesFin_def, copyCount_map_of_forall_exists_adj hno]
  exact copyCount_k2t_disjointCliques k m ht

end K2tCopyCounting

end Papers.arxiv_2107_10610
