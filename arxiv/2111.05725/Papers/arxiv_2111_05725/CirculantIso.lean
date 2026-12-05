module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Baptist Gauci and Jean Paul Zerafa,
   "On two graph isomorphism problems", arXiv:2111.05725 (arXiv:2111.05725v1),
   https://arxiv.org/abs/2111.05725. Original paper copyright (c) 2021 John Baptist Gauci and
   Jean Paul Zerafa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2111_05725.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2111_05725.CartesianDrawing
import Papers.arxiv_2111_05725.FourCycles
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Isomorphisms Between Quartic Circulant Graphs and Accordion Graphs

Necessary and sufficient conditions for a quartic circulant graph $\mathrm{Ci}[2n, \{a, b\}]$ to be
isomorphic to an accordion graph $A[n, k]$, together with the characterization of circulant
accordion graphs, following Section 2 of Gauci and Zerafa (`arXiv:2111.05725v1`).

## Main declarations

- `Papers.arxiv_2111_05725.accordionGraphTwoIsoQuarticCirculant`: explicit base graph
  isomorphism $A[n, 2] \simeq \mathrm{Ci}[2n, \{1, n - 1\}]$ for $4 \le n$.
- `Papers.arxiv_2111_05725.quarticCirculant_iso_accordionGraph_of_odd_odd_iff`: bipartite
  isomorphism characterization for odd jumps $a, b$.
- `Papers.arxiv_2111_05725.counterexample_nonBipartite_circulant_disconnected`: disconnected
  witness $\mathrm{Ci}[24, \{3, 6\}]$ ($n = 12, k = 3, a = 3, b = 6$) satisfying conditions
  (i)–(iii) of `` while not isomorphic to any $A[12, k']$.
- `Papers.arxiv_2111_05725.quarticCirculant_iso_accordionGraph_of_odd_even_iff`,
  `Papers.arxiv_2111_05725.exists_accordionGraph_iso_quarticCirculant_of_odd_even_iff`,
  `Papers.arxiv_2111_05725.quarticCirculant_iso_accordionGraph_of_odd_even_connected_iff`:
  non-bipartite isomorphism characterizations for odd $a$ and even $b$.
- `Papers.arxiv_2111_05725.isCirculantQuartic_accordionGraph_iff`,
  `Papers.arxiv_2111_05725.isCirculantQuartic_accordionGraph_of_isBipartite_iff`: characterization
  of circulant accordion graphs $A[n, k]$ and its bipartite specialization ($k = 2$).
- `Papers.arxiv_2111_05725.quarticCirculant_twelve_one_five_iso_accordion_six_two`,
  `Papers.arxiv_2111_05725.quarticCirculant_eighteen_three_two_iso_accordion_nine_three`: concrete
  intended-domain isomorphism witnesses.

## Source correspondence

- `` and bipartite remark (lines 105–114):
  `isCirculantQuartic_accordionGraph_iff`, `isCirculantQuartic_accordionGraph_of_isBipartite_iff`,
  `accordionGraphTwoIsoQuarticCirculant`.
- `` (lines 215–222): `quarticCirculant_iso_accordionGraph_of_odd_odd_iff`,
  `quarticCirculant_twelve_one_five_iso_accordion_six_two`.
- `` (lines 277–284):
  `counterexample_nonBipartite_circulant_disconnected`,
  `quarticCirculant_iso_accordionGraph_of_odd_even_iff`,
  `exists_accordionGraph_iso_quarticCirculant_of_odd_even_iff`,
  `quarticCirculant_iso_accordionGraph_of_odd_even_connected_iff`,
  `quarticCirculant_eighteen_three_two_iso_accordion_nine_three`.

## Formalization Notes

In ``, the preceding paragraph notes that $\mathrm{Ci}[2n, \{a, b\}]$ is
connected iff $\gcd(2n, a, b) = 1$, and connectedness is used implicitly in sufficiency when
asserting that the $q$ coset cycles $X_i$ partition $V(\mathrm{Ci}[2n, \{a, b\}])$, but
$\gcd(2n, a, b) = 1$ is omitted from conditions (i)–(iii). For $(n, k, a, b) = (12, 3, 3, 6)$,
conditions (i)–(iii) hold with $\lambda = 1$, yet $\gcd(24, 3, 6) = 3$ so
$\mathrm{Ci}[24, \{3, 6\}]$ is disconnected and not isomorphic to any $A[12, k']$
(`counterexample_nonBipartite_circulant_disconnected`). Including $\gcd(2n, \gcd(a, b)) = 1$ (or
assuming $\mathrm{Ci}[2n, \{a, b\}]$ is connected) makes both the fixed-$k$ and existential-$k$
characterizations exact; $\lambda$ denotes the least *positive* integer with
$\lambda k \equiv \gcd(n, k) \pmod{n}$, matching `` (`leastCongrPos`).
-/

public section

namespace Papers.arxiv_2111_05725

open SimpleGraph

/-! ### Regular-graph helpers and base isomorphism $A[n, 2] \simeq \mathrm{Ci}[2n, \{1, n - 1\}]$ -/

private def isoOfBijectiveAdjOfRegular {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] {d : ℕ}
    (hG : G.IsRegularOfDegree d) (hH : H.IsRegularOfDegree d) (e : V ≃ W)
    (hfwd : ∀ u v, G.Adj u v → H.Adj (e u) (e v)) : G ≃g H where
  toEquiv := e
  map_rel_iff' {u v} := by
    classical
    refine ⟨fun hadj ↦ ?_, hfwd u v⟩
    have hsub : (G.neighborFinset u).map e.toEmbedding ⊆ H.neighborFinset (e u) := fun w hw ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hw
      exact (mem_neighborFinset H (e u) (e x)).mpr (hfwd u x ((mem_neighborFinset G u x).mp hx))
    have hcard : (H.neighborFinset (e u)).card ≤ ((G.neighborFinset u).map e.toEmbedding).card := by
      rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree,
        hH (e u), hG u]
    have hmem : e v ∈ (G.neighborFinset u).map e.toEmbedding := by
      rw [Finset.eq_of_subset_of_card_le hsub hcard, mem_neighborFinset]; exact hadj
    obtain ⟨x, hx, hxv⟩ := Finset.mem_map.mp hmem
    exact e.injective hxv ▸ (mem_neighborFinset G u x).mp hx
private lemma isRegularOfDegree_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] {d : ℕ}
    (e : G ≃g H) (hH : H.IsRegularOfDegree d) : G.IsRegularOfDegree d := fun u ↦ by
  rw [← hH (e u), ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun w hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩)
  · rw [mem_neighborFinset] at hv ⊢; exact e.map_rel_iff.mpr hv
  · rw [mem_neighborFinset] at hw ⊢; simpa using e.symm.map_rel_iff.mpr hw
private lemma cycleGraph_adj_step_iff {m : ℕ} (hm : 3 ≤ m) {i j : Fin m} :
    (SimpleGraph.cycleGraph m).Adj i j ↔ j.val = (i.val + 1) % m ∨ i.val = (j.val + 1) % m := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
  have hstep (x y : Fin (r + 3)) : y = x + 1 ↔ y.val = (x.val + 1) % (r + 3) := by
    rw [Fin.ext_iff, Fin.val_add]; rfl
  refine ⟨fun h ↦ (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h).imp
    (hstep i j).mp (hstep j i).mp, fun h ↦ ?_⟩
  rcases h with h1 | h2
  · rw [(hstep i j).mpr h1]; exact TauCeti.cycleGraph_adj_add_one (by omega) i
  · rw [(hstep j i).mpr h2]; exact (TauCeti.cycleGraph_adj_add_one (by omega) j).symm
private lemma quarticCirculant_adj_of_sub {m a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a < m)
    (hb1 : 1 ≤ b) (hb2 : b < m) {x y : ZMod m}
    (h : x - y = (a : ZMod m) ∨ x - y = (b : ZMod m) ∨
      y - x = (a : ZMod m) ∨ y - x = (b : ZMod m)) :
    (quarticCirculant m a b).Adj x y := by
  have hne0 {c : ℕ} (hc1 : 1 ≤ c) (hc2 : c < m) : (c : ZMod m) ≠ 0 := fun h0 ↦
    absurd (Nat.le_of_dvd hc1 ((ZMod.natCast_eq_zero_iff c m).mp h0)) (by omega)
  refine quarticCirculant_adj.mpr ⟨fun hxy ↦ ?_, h⟩; rw [hxy, sub_self] at h
  rcases h with h | h | h | h <;> [exact hne0 ha1 ha2 h.symm; exact hne0 hb1 hb2 h.symm;
    exact hne0 ha1 ha2 h.symm; exact hne0 hb1 hb2 h.symm]
private def accordionTwoEquiv {n : ℕ} (hn : 4 ≤ n) : Fin n ⊕ Fin n ≃ ZMod (2 * n) where
  toFun | .inl i => (i.val : ZMod (2 * n))
        | .inr j => ((n + (j.val + n - 1) % n : ℕ) : ZMod (2 * n))
  invFun x := if h : x.val < n then .inl ⟨x.val, h⟩
    else .inr ⟨(x.val - n + 1) % n, Nat.mod_lt _ (by omega)⟩
  left_inv u := by
    have : NeZero (2 * n) := ⟨by omega⟩
    rcases u with i | j
    · dsimp only; rw [ZMod.val_natCast_of_lt (lt_trans i.isLt (by omega))]; simp [i.isLt]
    · dsimp only; set r := (j.val + n - 1) % n
      have hr : r < n := Nat.mod_lt _ (by omega)
      have hv : (((n + r : ℕ) : ZMod (2 * n))).val = n + r := ZMod.val_natCast_of_lt (by omega)
      simp only [hv, show ¬ n + r < n by omega, ↓reduceDIte, Sum.inr.injEq, Fin.ext_iff]
      rw [show n + r - n + 1 = r + 1 by omega]; dsimp only [r]
      rw [Nat.mod_add_mod, show j.val + n - 1 + 1 = j.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  right_inv x := by
    have : NeZero (2 * n) := ⟨by omega⟩; have hx : x.val < 2 * n := ZMod.val_lt x
    by_cases h : x.val < n
    · simp only [h, ↓reduceDIte]; exact ZMod.natCast_zmod_val x
    · simp only [h, ↓reduceDIte]
      have hmod : ((x.val - n + 1) % n + n - 1) % n = x.val - n := by
        rw [show (x.val - n + 1) % n + n - 1 = (x.val - n + 1) % n + (n - 1) by omega,
          Nat.mod_add_mod, show x.val - n + 1 + (n - 1) = (x.val - n) + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, show n + (x.val - n) = x.val by omega, ZMod.natCast_zmod_val]

@[simp] private lemma accordionTwoEquiv_inl {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    accordionTwoEquiv hn (.inl i) = (i.val : ZMod (2 * n)) := rfl
@[simp] private lemma accordionTwoEquiv_inr {n : ℕ} (hn : 4 ≤ n) (j : Fin n) :
    accordionTwoEquiv hn (.inr j) = ((n + (j.val + n - 1) % n : ℕ) : ZMod (2 * n)) := rfl

private lemma accordionTwoEquiv_adj {n : ℕ} (hn : 4 ≤ n) (u v : Fin n ⊕ Fin n)
    (hadj : (accordionGraph n 2).Adj u v) :
    (quarticCirculant (2 * n) 1 (n - 1)).Adj
      (accordionTwoEquiv hn u) (accordionTwoEquiv hn v) := by
  have hmk {x y : ZMod (2 * n)}
      (h : x - y = ((1 : ℕ) : ZMod (2 * n)) ∨ x - y = ((n - 1 : ℕ) : ZMod (2 * n)) ∨
        y - x = ((1 : ℕ) : ZMod (2 * n)) ∨ y - x = ((n - 1 : ℕ) : ZMod (2 * n))) :
      (quarticCirculant (2 * n) 1 (n - 1)).Adj x y :=
    quarticCirculant_adj_of_sub (by omega) (by omega) (by omega) (by omega) h
  have hinl_step {i j : Fin n} (hj : j.val = (i.val + 1) % n) :
      (quarticCirculant (2 * n) 1 (n - 1)).Adj
        (accordionTwoEquiv hn (.inl i)) (accordionTwoEquiv hn (.inl j)) := by
    refine hmk ?_; rw [accordionTwoEquiv_inl, accordionTwoEquiv_inl, hj]
    by_cases hlt : i.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]; exact Or.inr (Or.inr (Or.inl (by push_cast; ring)))
    · rw [show i.val + 1 = n by have := i.isLt; omega, Nat.mod_self,
        show i.val = n - 1 by have := i.isLt; omega]
      exact Or.inr (Or.inl (by push_cast; ring))
  have hinr_step {i j : Fin n} (hj : j.val = (i.val + 1) % n) :
      (quarticCirculant (2 * n) 1 (n - 1)).Adj
        (accordionTwoEquiv hn (.inr i)) (accordionTwoEquiv hn (.inr j)) := by
    refine hmk ?_; rw [accordionTwoEquiv_inr, accordionTwoEquiv_inr]
    set r := (i.val + n - 1) % n; have hr_lt : r < n := Nat.mod_lt _ (by omega)
    rw [show (j.val + n - 1) % n = (r + 1) % n by
      rw [hj, show (i.val + 1) % n + n - 1 = (i.val + 1) % n + (n - 1) by omega,
        Nat.mod_add_mod, show i.val + 1 + (n - 1) = (i.val + n - 1) + 1 by omega,
        ← Nat.mod_add_mod]]
    by_cases hlt : r + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]; exact Or.inr (Or.inr (Or.inl (by push_cast; ring)))
    · rw [show r + 1 = n by omega, Nat.mod_self, show r = n - 1 by omega]
      exact Or.inr (Or.inl (by push_cast; ring))
  have hspoke (i j : Fin n) (h : j.val = i.val ∨ j.val = (i.val + 2) % n) :
      (quarticCirculant (2 * n) 1 (n - 1)).Adj
        (accordionTwoEquiv hn (.inl i)) (accordionTwoEquiv hn (.inr j)) := by
    refine hmk ?_; rw [accordionTwoEquiv_inl, accordionTwoEquiv_inr]
    have h2n : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self (2 * n)
    rcases h with hj | hj
    · rw [hj]
      by_cases hi0 : i.val = 0
      · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]; refine Or.inl ?_
        have hsum : ((n + (n - 1) : ℕ) : ZMod (2 * n)) + ((1 : ℕ) : ZMod (2 * n)) = 0 := by
          rw [← Nat.cast_add, show n + (n - 1) + 1 = 2 * n by omega, h2n]
        push_cast at hsum ⊢; linear_combination -hsum
      · rw [show (i.val + n - 1) % n = i.val - 1 by
          rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by have := i.isLt; omega)],
          show n + (i.val - 1) = i.val + (n - 1) by omega]
        exact Or.inr (Or.inr (Or.inr (by push_cast; ring)))
    · rw [show (j.val + n - 1) % n = (i.val + 1) % n by
        rw [hj, show (i.val + 2) % n + n - 1 = (i.val + 2) % n + (n - 1) by omega,
          Nat.mod_add_mod, show i.val + 2 + (n - 1) = (i.val + 1) + n by omega, Nat.add_mod_right]]
      by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt]; refine Or.inr (Or.inl ?_)
        have hsum : ((n + (i.val + 1) : ℕ) : ZMod (2 * n)) + ((n - 1 : ℕ) : ZMod (2 * n)) =
            (i.val : ZMod (2 * n)) + ((2 * n : ℕ) : ZMod (2 * n)) := by
          rw [← Nat.cast_add, ← Nat.cast_add]; exact congrArg Nat.cast (by omega)
        rw [h2n, add_zero] at hsum; linear_combination -hsum
      · rw [show i.val + 1 = n by have := i.isLt; omega, Nat.mod_self,
          show i.val = n - 1 by have := i.isLt; omega, Nat.add_zero]
        refine Or.inr (Or.inr (Or.inl ?_))
        rw [show ((n : ℕ) : ZMod (2 * n)) = (((n - 1) + 1 : ℕ) : ZMod (2 * n)) from
          congrArg Nat.cast (by omega)]; push_cast; ring
  rcases u with i | i <;> rcases v with j | j
  · exact ((cycleGraph_adj_step_iff (by omega)).mp
      ((accordionGraph_adj_inl_inl i j).mp hadj)).elim hinl_step fun h ↦ (hinl_step h).symm
  · exact hspoke i j ((accordionGraph_adj_inl_inr i j).mp hadj)
  · exact (hspoke j i ((accordionGraph_adj_inr_inl i j).mp hadj)).symm
  · exact ((cycleGraph_adj_step_iff (by omega)).mp
      ((accordionGraph_adj_inr_inr i j).mp hadj)).elim hinr_step fun h ↦ (hinr_step h).symm

/-- Explicit base graph isomorphism $A[n, 2] \simeq \mathrm{Ci}[2n, \{1, n - 1\}]$ for `4 ≤ n`,
mapping `.inl i` to `(i.val : ZMod (2 * n))` and `.inr j` to
`((n + (j.val + n - 1) % n : ℕ) : ZMod (2 * n))`. -/
def accordionGraphTwoIsoQuarticCirculant {n : ℕ} (hn : 4 ≤ n) :
    accordionGraph n 2 ≃g quarticCirculant (2 * n) 1 (n - 1) :=
  have : NeZero (2 * n) := ⟨by omega⟩
  isoOfBijectiveAdjOfRegular
    (isRegularOfDegree_accordionGraph (by omega) (by omega) (by omega))
    (isRegularOfDegree_quarticCirculant (by omega) (by omega) (by omega) (by omega) (by omega))
    (accordionTwoEquiv hn) (accordionTwoEquiv_adj hn)

/-- Explicit vertex-by-vertex characterization of `accordionGraphTwoIsoQuarticCirculant`. -/
theorem accordionGraphTwoIsoQuarticCirculant_def {n : ℕ} (hn : 4 ≤ n) (u : Fin n ⊕ Fin n) :
    accordionGraphTwoIsoQuarticCirculant hn u =
      match u with
      | .inl i => (i.val : ZMod (2 * n))
      | .inr j => ((n + (j.val + n - 1) % n : ℕ) : ZMod (2 * n)) := by cases u <;> rfl

@[simp, grind =] theorem accordionGraphTwoIsoQuarticCirculant_apply_inl {n : ℕ} (hn : 4 ≤ n)
    (i : Fin n) : accordionGraphTwoIsoQuarticCirculant hn (.inl i) =
      (i.val : ZMod (2 * n)) := by rfl
@[simp, grind =] theorem accordionGraphTwoIsoQuarticCirculant_apply_inr {n : ℕ} (hn : 4 ≤ n)
    (j : Fin n) : accordionGraphTwoIsoQuarticCirculant hn (.inr j) =
      ((n + (j.val + n - 1) % n : ℕ) : ZMod (2 * n)) := by rfl
@[simp, grind =] theorem accordionGraphTwoIsoQuarticCirculant_symm_apply {n : ℕ} (hn : 4 ≤ n)
    (x : ZMod (2 * n)) : (accordionGraphTwoIsoQuarticCirculant hn).symm x =
      if h : x.val < n then .inl ⟨x.val, h⟩
      else .inr ⟨(x.val - n + 1) % n, Nat.mod_lt _ (by omega)⟩ := by rfl

/-! ### Bipartite isomorphism characterization (``) -/

private lemma coprime_two_of_odd {d : ℕ} (hd : Odd d) : Nat.Coprime d 2 := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hpos : 0 < Nat.gcd d 2 := Nat.gcd_pos_of_pos_right d zero_lt_two
  have hle : Nat.gcd d 2 ≤ 2 := Nat.le_of_dvd zero_lt_two (Nat.gcd_dvd_right d 2)
  by_contra hne
  exact Nat.not_even_iff_odd.mpr hd
    (even_iff_two_dvd.mpr ((show Nat.gcd d 2 = 2 by omega) ▸ Nat.gcd_dvd_left d 2))
private lemma odd_of_dvd_odd {d a : ℕ} (hd : d ∣ a) (ha : Odd a) : Odd d := by
  by_contra hnot
  exact Nat.not_even_iff_odd.mpr ha
    (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot)) hd))
private lemma gcd_two_mul_eq_one_of_add_eq {n a b : ℕ}
    (hgcd : Nat.gcd (2 * n) (Nat.gcd a b) = 1) (hsum : a + b = n) (ha : Odd a) :
    Nat.gcd (2 * n) a = 1 := by
  set d := Nat.gcd (2 * n) a; have hd_a : d ∣ a := Nat.gcd_dvd_right (2 * n) a
  have hd_n : d ∣ n := (coprime_two_of_odd (odd_of_dvd_odd hd_a ha)).dvd_of_dvd_mul_left
    (Nat.gcd_dvd_left (2 * n) a)
  exact Nat.dvd_one.mp (hgcd ▸ Nat.dvd_gcd (Nat.gcd_dvd_left (2 * n) a)
    (Nat.dvd_gcd hd_a ((Nat.dvd_add_right hd_a).mp (hsum ▸ hd_n))))
private lemma zmod_two_mul_odd_mul_n {n a : ℕ} (ha : Odd a) :
    (a : ZMod (2 * n)) * (n : ZMod (2 * n)) = (n : ZMod (2 * n)) := by
  obtain ⟨t, rfl⟩ := ha
  calc (((2 * t + 1 : ℕ) : ZMod (2 * n)) * (n : ZMod (2 * n)))
      = (t : ZMod (2 * n)) * ((2 * n : ℕ) : ZMod (2 * n)) + (n : ZMod (2 * n)) := by push_cast; ring
    _ = (n : ZMod (2 * n)) := by rw [ZMod.natCast_self, mul_zero, zero_add]
private lemma bip_iso_eq_two {n k a b : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2)
    (ha1 : 1 ≤ a) (ha2 : a < n) (hb1 : 1 ≤ b) (hb2 : b < n) (hab : a ≠ b)
    (ha_odd : Odd a) (hb_odd : Odd b) (hn_even : Even n) (hk_even : Even k)
    (hconn : (quarticCirculant (2 * n) a b).Connected)
    (φ : quarticCirculant (2 * n) a b ≃g accordionGraph n k) : k = 2 := by
  by_contra hk_ne; obtain ⟨t, rfl⟩ := even_iff_two_dvd.mp hk_even
  have : NeZero (2 * n) := ⟨by omega⟩
  by_cases h2k : 2 * (2 * t) = n
  · exact c4AtVert_ne_ten_of_four_dvd_of_odd_odd ⟨t, by omega⟩ ha1 ha2 hb1 hb2 hab ha_odd hb_odd
      ((c4AtVert_map φ 0).symm.trans (c4AtVert_accordionGraph_half (by omega) h2k (φ 0)))
  · have h2k_lt : 2 * (2 * t) < n := by omega
    have hc4_H {u v} (huv : (accordionGraph n (2 * t)).Adj u v) :=
      c4OnEdge_accordionGraph_eq_two (by omega) hk1 h2k_lt hk_ne huv
    have hc4_G {u v} (huv : (quarticCirculant (2 * n) a b).Adj u v) :=
      (c4OnEdge_map φ u v).symm.trans (hc4_H (φ.map_rel_iff.mpr huv))
    have hodd_a := odd_of_dvd_odd (Nat.gcd_dvd_right (2 * n) a) ha_odd
    rcases nonempty_factor_iso_of_alternating_squares hconn
      (hasAlternatingSquares_quarticCirculant ha1 hb1 hab (by omega) (by omega))
      (hasAlternatingSquares_accordionGraph hn hk1 hk2) (fun _ _ ↦ hc4_G) (fun _ _ ↦ hc4_H) φ with
      ⟨⟨e1⟩, _⟩ | ⟨⟨e1⟩, _⟩
    · have hcard := Nat.card_congr e1.connectedComponentEquiv
      rw [card_connectedComponent_singleJumpCirculant (by omega),
        card_connectedComponent_accordionCycleSubgraph (by omega)] at hcard
      rw [hcard] at hodd_a; exact absurd hodd_a (by decide)
    · have hcard := Nat.card_congr e1.connectedComponentEquiv
      rw [card_connectedComponent_singleJumpCirculant (by omega),
        card_connectedComponent_accordionSpokeSubgraph (by omega)] at hcard
      exact Nat.not_even_iff_odd.mpr hodd_a (even_iff_two_dvd.mpr
        (hcard ▸ Nat.dvd_gcd (even_iff_two_dvd.mp hn_even) (dvd_mul_right 2 t)))

/-- Bipartite isomorphism characterization (``): for `3 ≤ n`,
`1 ≤ k ≤ n / 2`, and distinct odd jumps `1 ≤ a, b < n`, `quarticCirculant (2 * n) a b` is
isomorphic to `accordionGraph n k` if and only if `n` is even with `k = 2`, both `a` and `b` are
coprime to `2 * n`, and `a + b = n`. -/
theorem quarticCirculant_iso_accordionGraph_of_odd_odd_iff {n k a b : ℕ}
    (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2)
    (ha1 : 1 ≤ a) (ha2 : a < n) (hb1 : 1 ≤ b) (hb2 : b < n) (hab : a ≠ b)
    (ha_odd : Odd a) (hb_odd : Odd b) :
    Nonempty (quarticCirculant (2 * n) a b ≃g accordionGraph n k) ↔
      (Even n ∧ k = 2) ∧
      (Nat.gcd (2 * n) a = 1 ∧ Nat.gcd (2 * n) b = 1) ∧
      a + b = n := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨⟨hn_even, hk⟩, ⟨hgcd_a, _⟩, hsum⟩ ↦ ?_⟩
  · obtain ⟨hn_even, hk_even⟩ := (isBipartite_accordionGraph_iff hn hk1 hk2).mp
      ((SimpleGraph.colorable_congr φ).mp (isBipartite_quarticCirculant_of_odd ha_odd hb_odd))
    have hconn_G := φ.connected_iff.mpr (connected_accordionGraph (by omega))
    have hgcd_ab := (connected_quarticCirculant_two_mul_iff hn ha1 ha2).mp hconn_G
    obtain rfl :=
      bip_iso_eq_two hn hk1 hk2 ha1 ha2 hb1 hb2 hab ha_odd hb_odd hn_even hk_even hconn_G φ
    have hsum : a + b = n := by
      obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp hn_even
      by_cases hm2 : m = 2
      · subst hm2; obtain ⟨s, rfl⟩ := ha_odd; obtain ⟨t, rfl⟩ := hb_odd; omega
      · have : NeZero (2 * (2 * m)) := ⟨by omega⟩
        exact add_eq_of_c4AtVert_eq_twenty ha1 ha2 hb1 hb2 hab
          ((c4AtVert_map φ 0).symm.trans (c4AtVert_accordionGraph_two (by omega) (φ 0)))
    exact ⟨⟨hn_even, rfl⟩, ⟨gcd_two_mul_eq_one_of_add_eq hgcd_ab hsum ha_odd,
      gcd_two_mul_eq_one_of_add_eq (by rwa [Nat.gcd_comm a b] at hgcd_ab) (by omega) hb_odd⟩,
      hsum⟩
  · subst hk; obtain ⟨m, hm⟩ := even_iff_two_dvd.mp hn_even
    have hcop_a := Nat.coprime_comm.mp (Nat.coprime_iff_gcd_eq_one.mpr hgcd_a)
    let u : (ZMod (2 * n))ˣ := ZMod.unitOfCoprime a hcop_a
    have hu_val : u.val = (a : ZMod (2 * n)) := ZMod.coe_unitOfCoprime a hcop_a
    have hu_n1 : u.val * ((n - 1 : ℕ) : ZMod (2 * n)) = (b : ZMod (2 * n)) := by
      rw [hu_val, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, mul_sub, mul_one,
        zmod_two_mul_odd_mul_n ha_odd, ← hsum, Nat.cast_add, add_sub_cancel_left]
    exact ⟨(quarticCirculantMulUnit u (Or.inl (by rw [hu_val, Nat.cast_one, mul_one]))
      (Or.inl hu_n1)).symm.trans (accordionGraphTwoIsoQuarticCirculant (by omega)).symm⟩

/-! ### Non-bipartite characterization & counterexample (``) -/

/-- Explicit disconnected counterexample on `(n, k, a, b) = (12, 3, 3, 6)`: `leastCongrPos 12 3 = 1`
and conditions (i)–(iii) of `` hold, yet `quarticCirculant 24 3 6` is
disconnected (`gcd(24, 3, 6) = 3`) and hence not isomorphic to `accordionGraph 12 k'` for any `k'`.
-/
theorem counterexample_nonBipartite_circulant_disconnected :
    leastCongrPos 12 3 = 1 ∧
      ((Even 12 → Odd 3) ∧ Nat.gcd (2 * 12) 3 = Nat.gcd 12 3 ∧
        (((6 * Nat.gcd 12 3 : ℕ) : ZMod (2 * 12)) =
          -((2 * leastCongrPos 12 3 * 3 : ℕ) : ZMod (2 * 12)))) ∧
      ¬ (quarticCirculant (2 * 12) 3 6).Connected ∧
      ∀ k' : ℕ, IsEmpty (quarticCirculant (2 * 12) 3 6 ≃g accordionGraph 12 k') := by
  have hlam : leastCongrPos 12 3 = 1 :=
    le_antisymm (leastCongrPos_le (by omega) le_rfl (by decide)) (leastCongrPos_pos (by omega))
  have hnot_conn : ¬ (quarticCirculant (2 * 12) 3 6).Connected := by
    rw [connected_quarticCirculant_two_mul_iff (by omega : 3 ≤ 12) (by omega) (by omega)]; decide
  exact ⟨hlam, ⟨fun _ ↦ ⟨1, rfl⟩, by decide, by rw [hlam]; decide⟩, hnot_conn,
    fun _ ↦ ⟨fun φ ↦ hnot_conn (φ.connected_iff.mpr (connected_accordionGraph (by omega)))⟩⟩

private def NonbipTwistCongr (n k a b : ℕ) : Prop :=
  ((b * Nat.gcd n k : ℕ) : ZMod (2 * n)) = ((2 * leastCongrPos n k * a : ℕ) : ZMod (2 * n)) ∨
    ((b * Nat.gcd n k : ℕ) : ZMod (2 * n)) = -((2 * leastCongrPos n k * a : ℕ) : ZMod (2 * n))
private lemma eq_of_le_and_mul_eq_zmod {n k a u v : ℕ} (hn : 1 ≤ n)
    (hgcd_a : Nat.gcd (2 * n) a = Nat.gcd n k) (hle : v ≤ u) (hu : u < 2 * n / Nat.gcd n k)
    (hmul : (u : ZMod (2 * n)) * (a : ZMod (2 * n)) = (v : ZMod (2 * n)) * (a : ZMod (2 * n))) :
    u = v := by
  set q := Nat.gcd n k; set p := 2 * n / q; have hq_pos : 0 < q := Nat.gcd_pos_of_pos_left k hn
  have hdvd_2n : 2 * n ∣ (u - v) * a := (ZMod.natCast_eq_zero_iff _ (2 * n)).mp
    (by rw [Nat.cast_mul, Nat.cast_sub hle, sub_mul, hmul, sub_self])
  have hq_a : q ∣ a := hgcd_a ▸ Nat.gcd_dvd_right (2 * n) a
  have hp_dvd : p ∣ (u - v) * (a / q) := Nat.dvd_of_mul_dvd_mul_left hq_pos (by
    rw [(mul_comm q p).trans (two_mul_div_gcd_mul_gcd n k),
      show q * ((u - v) * (a / q)) = (u - v) * (q * (a / q)) by ring,
      Nat.mul_div_cancel' hq_a]; exact hdvd_2n)
  have hcop : Nat.Coprime p (a / q) := by
    have hc := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left a (by omega : 0 < 2 * n))
    rwa [hgcd_a] at hc
  have hzero := Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_right hp_dvd) (by omega)
  omega
private noncomputable def twistedToQuarticEquiv {n k a b : ℕ} (hn : 3 ≤ n)
    (hgcd_ab : Nat.gcd (2 * n) (Nat.gcd a b) = 1) (hgcd_a : Nat.gcd (2 * n) a = Nat.gcd n k)
    (α : ZMod (2 * n)) (hα_pm : α = (a : ZMod (2 * n)) ∨ α = -(a : ZMod (2 * n))) :
    Fin (2 * n / Nat.gcd n k) × Fin (Nat.gcd n k) ≃ ZMod (2 * n) := by
  let q := Nat.gcd n k; let p := 2 * n / q
  have hq_pos : 0 < q := Nat.gcd_pos_of_pos_left k (by omega)
  have : NeZero q := ⟨ne_of_gt hq_pos⟩; have : NeZero (2 * n) := ⟨by omega⟩
  let f : Fin p × Fin q → ZMod (2 * n) :=
    fun x ↦ (x.1.val : ZMod (2 * n)) * α + (x.2.val : ZMod (2 * n)) * (b : ZMod (2 * n))
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · rintro ⟨s₁, j₁⟩ ⟨s₂, j₂⟩ hf; dsimp only [f] at hf
    let π : ZMod (2 * n) →+* ZMod q :=
      ZMod.castHom (dvd_mul_of_dvd_right (Nat.gcd_dvd_left n k) 2) (ZMod q)
    have hq_a : q ∣ a := by dsimp only [q]; exact hgcd_a ▸ Nat.gcd_dvd_right (2 * n) a
    have hπ_a : π (a : ZMod (2 * n)) = 0 := by
      rw [map_natCast]; exact (ZMod.natCast_eq_zero_iff a q).mpr hq_a
    have hπ_α : π α = 0 := hα_pm.elim (fun h ↦ h ▸ hπ_a)
      (fun h ↦ by rw [h, map_neg, hπ_a, neg_zero])
    have hπ_eq := congrArg π hf
    simp only [map_add, map_mul, map_natCast, hπ_α, mul_zero, zero_add] at hπ_eq
    have hcop_bq : Nat.Coprime b q := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
      change Nat.gcd (Nat.gcd n k) b = 1; rw [← hgcd_a, Nat.gcd_assoc, hgcd_ab]
    let ub : (ZMod q)ˣ := ZMod.unitOfCoprime b hcop_bq
    have hub : ub.val = (b : ZMod q) := ZMod.coe_unitOfCoprime b hcop_bq
    have hj_zmod : (j₁.val : ZMod q) = (j₂.val : ZMod q) := by
      have hm := congrArg (· * (↑ub⁻¹ : ZMod q)) hπ_eq
      rwa [← hub, mul_assoc, Units.mul_inv, mul_one, mul_assoc, Units.mul_inv, mul_one] at hm
    obtain rfl : j₁ = j₂ := Fin.ext (by
      rw [← ZMod.val_natCast_of_lt j₁.isLt, hj_zmod, ZMod.val_natCast_of_lt j₂.isLt])
    have hs_α := add_right_cancel hf
    have hs_a : (s₁.val : ZMod (2 * n)) * (a : ZMod (2 * n)) =
        (s₂.val : ZMod (2 * n)) * (a : ZMod (2 * n)) := by
      rcases hα_pm with rfl | rfl <;> [exact hs_α; simpa only [mul_neg, neg_inj] using hs_α]
    exact Prod.ext (Fin.ext ((le_total s₂.val s₁.val).elim
      (fun hle ↦ eq_of_le_and_mul_eq_zmod (by omega) hgcd_a hle s₁.isLt hs_a)
      (fun hle ↦ (eq_of_le_and_mul_eq_zmod (by omega) hgcd_a hle s₂.isLt hs_a.symm).symm))) rfl
  · simp only [Fintype.card_prod, Fintype.card_fin, ZMod.card]; exact two_mul_div_gcd_mul_gcd n k
@[simp] private lemma twistedToQuarticEquiv_apply {n k a b : ℕ} (hn : 3 ≤ n)
    (hgcd_ab : Nat.gcd (2 * n) (Nat.gcd a b) = 1) (hgcd_a : Nat.gcd (2 * n) a = Nat.gcd n k)
    (α : ZMod (2 * n)) (hα_pm : α = (a : ZMod (2 * n)) ∨ α = -(a : ZMod (2 * n)))
    (x : Fin (2 * n / Nat.gcd n k) × Fin (Nat.gcd n k)) :
    twistedToQuarticEquiv hn hgcd_ab hgcd_a α hα_pm x =
      (x.1.val : ZMod (2 * n)) * α + (x.2.val : ZMod (2 * n)) * (b : ZMod (2 * n)) := rfl
private lemma twistedToQuartic_adj {n k a b : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2)
    (ha1 : 1 ≤ a) (ha2 : a < n) (hb1 : 1 ≤ b) (hb2 : b < n)
    (hgcd_ab : Nat.gcd (2 * n) (Nat.gcd a b) = 1) (hgcd_a : Nat.gcd (2 * n) a = Nat.gcd n k)
    (α : ZMod (2 * n)) (hα_pm : α = (a : ZMod (2 * n)) ∨ α = -(a : ZMod (2 * n)))
    (hα_twist : ((b * Nat.gcd n k : ℕ) : ZMod (2 * n)) =
      ((2 * leastCongrPos n k : ℕ) : ZMod (2 * n)) * α)
    (x y : Fin (2 * n / Nat.gcd n k) × Fin (Nat.gcd n k))
    (hadj : (boxProdTwistedGraph (2 * n / Nat.gcd n k) (Nat.gcd n k)
      (leastCongrPos n k)).Adj x y) :
    (quarticCirculant (2 * n) a b).Adj
      (twistedToQuarticEquiv hn hgcd_ab hgcd_a α hα_pm x)
      (twistedToQuarticEquiv hn hgcd_ab hgcd_a α hα_pm y) := by
  let q := Nat.gcd n k; let p := 2 * n / q; let γ := leastCongrPos n k
  have hq_pos : 0 < q := Nat.gcd_pos_of_pos_left k (by omega)
  have hq_le : q ≤ k := Nat.gcd_le_right n (by omega)
  have hp4 : 4 ≤ 2 * n / Nat.gcd n k := (Nat.le_div_iff_mul_le hq_pos).mpr (by omega)
  have hpα : (p : ZMod (2 * n)) * α = 0 := by
    obtain ⟨a', ha'⟩ : q ∣ a := by dsimp only [q]; exact hgcd_a ▸ Nat.gcd_dvd_right (2 * n) a
    have hpa : (p : ZMod (2 * n)) * (a : ZMod (2 * n)) = 0 := by
      rw [← Nat.cast_mul, ha', show p * (q * a') = (p * q) * a' by ring,
        two_mul_div_gcd_mul_gcd n k, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rcases hα_pm with rfl | rfl <;> [exact hpa; rw [mul_neg, hpa, neg_zero]]
  have hmod_p (m : ℕ) : ((m % p : ℕ) : ZMod (2 * n)) * α = (m : ZMod (2 * n)) * α := by
    conv_rhs => rw [← Nat.div_add_mod m p]
    rw [Nat.cast_add, Nat.cast_mul, add_mul, mul_comm (p : ZMod (2 * n)), mul_assoc, hpα,
      mul_zero, zero_add]
  let e := twistedToQuarticEquiv hn hgcd_ab hgcd_a α hα_pm
  have hmk_α {u v : ZMod (2 * n)} (h : v - u = α) : (quarticCirculant (2 * n) a b).Adj u v :=
    quarticCirculant_adj_of_sub ha1 (by omega) hb1 (by omega)
      (hα_pm.elim (fun h1 ↦ Or.inr (Or.inr (Or.inl (h1 ▸ h))))
        fun h2 ↦ Or.inl (by rw [h2] at h; linear_combination -h))
  have hmk_b {u v : ZMod (2 * n)} (h : v - u = (b : ZMod (2 * n))) :
      (quarticCirculant (2 * n) a b).Adj u v :=
    quarticCirculant_adj_of_sub ha1 (by omega) hb1 (by omega) (Or.inr (Or.inr (Or.inr h)))
  have hcyc_step {s₁ s₂ : Fin p} (j : Fin q) (hs : s₂.val = (s₁.val + 1) % p) :
      (quarticCirculant (2 * n) a b).Adj (e (s₁, j)) (e (s₂, j)) :=
    hmk_α (by simp only [e, twistedToQuarticEquiv_apply, hs, hmod_p]; push_cast; ring)
  have hpath_step (s : Fin p) {j₁ j₂ : Fin q} (hj : j₁.val + 1 = j₂.val) :
      (quarticCirculant (2 * n) a b).Adj (e (s, j₁)) (e (s, j₂)) :=
    hmk_b (by simp only [e, twistedToQuarticEquiv_apply, ← hj]; push_cast; ring)
  have htwist_step {u v : Fin p × Fin q}
      (ht : u.2.val + 1 = q ∧ v.2.val = 0 ∧ v.1.val = (u.1.val + 2 * γ) % p) :
      (quarticCirculant (2 * n) a b).Adj (e u) (e v) := by
    refine hmk_b ?_
    simp only [e, twistedToQuarticEquiv_apply, ht.2.1, ht.2.2, hmod_p, Nat.cast_zero, zero_mul,
      add_zero]
    have h2 : (q : ZMod (2 * n)) = (u.2.val : ZMod (2 * n)) + 1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        congrArg (Nat.cast : ℕ → ZMod (2 * n)) ht.1.symm
    rw [Nat.cast_add, add_mul, ← hα_twist, Nat.cast_mul, h2]; ring
  rcases boxProdTwistedGraph_adj.mp hadj with (⟨hc, h2⟩ | ⟨hp, h1⟩) | ⟨_, ht | ht⟩
  · obtain ⟨s₁, j₁⟩ := x; obtain ⟨s₂, j₂⟩ := y; dsimp only at hc h2; subst h2
    exact ((cycleGraph_adj_step_iff (by omega)).mp hc).elim (hcyc_step j₁)
      fun hs ↦ (hcyc_step j₁ hs).symm
  · obtain ⟨s₁, j₁⟩ := x; obtain ⟨s₂, j₂⟩ := y; dsimp only at hp h1; subst h1
    exact (SimpleGraph.pathGraph_adj.mp hp).elim (hpath_step s₁)
      fun hj ↦ (hpath_step s₁ hj).symm
  · exact htwist_step ht
  · exact (htwist_step ht).symm
private lemma zmod_walk_const_step {m : ℕ} (f : ℕ → ZMod m) (c : ZMod m) (N : ℕ)
    (hstep : ∀ t < N, f (t + 1) - f t = c ∨ f (t + 1) - f t = -c)
    (hnoback : ∀ t, t + 2 ≤ N → f (t + 2) ≠ f t) :
    f N - f 0 = (N : ZMod m) * c ∨ f N - f 0 = -((N : ZMod m) * c) := by
  rcases N with _ | N'
  · simp
  · have h0 : f 1 - f 0 = c ∨ f 1 - f 0 = -c := hstep 0 (by omega)
    set ε := f 1 - f 0
    have hall : ∀ k ≤ N', f (k + 1) - f k = ε ∧ f (k + 1) - f 0 = ((k + 1 : ℕ) : ZMod m) * ε := by
      intro k; induction k with
      | zero => intro _; simp [ε]
      | succ k ih =>
        intro hk; obtain ⟨ih_step, ih_sum⟩ := ih (by omega)
        have hnext_pm : f (k + 2) - f (k + 1) = ε ∨ f (k + 2) - f (k + 1) = -ε := by
          rcases hstep (k + 1) (by omega) with h1 | h1 <;> rcases h0 with h2 | h2 <;>
            [exact Or.inl (h1.trans h2.symm); exact Or.inr (by rw [h1, h2, neg_neg]);
             exact Or.inr (by rw [h1, h2]); exact Or.inl (h1.trans h2.symm)]
        have hnext : f (k + 2) - f (k + 1) = ε :=
          hnext_pm.resolve_right fun hneg ↦ hnoback k (by omega) (sub_eq_zero.mp (by
            rw [show f (k + 2) - f k = (f (k + 2) - f (k + 1)) + (f (k + 1) - f k) by abel,
              hneg, ih_step, neg_add_cancel]))
        refine ⟨hnext, ?_⟩
        rw [show f (k + 2) - f 0 = (f (k + 2) - f (k + 1)) + (f (k + 1) - f 0) by abel,
          hnext, ih_sum]; push_cast; ring
    have htot := (hall N' le_rfl).2
    rcases h0 with h1 | h1 <;> [exact Or.inl (by rw [htot, show ε = c from h1]);
      exact Or.inr (by rw [htot, show ε = -c from h1, mul_neg])]

private lemma nonbip_congr_of_cycle_spoke_factors {n k a b : ℕ}
    (hn : 5 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2)
    (ψ : accordionGraph n k ≃g quarticCirculant (2 * n) a b)
    (hcyc : ∀ u v, (accordionCycleSubgraph n).Adj u v ↔
      (singleJumpCirculant (2 * n) b).Adj (ψ u) (ψ v))
    (hspk : ∀ u v, (accordionSpokeSubgraph n k).Adj u v ↔
      (singleJumpCirculant (2 * n) a).Adj (ψ u) (ψ v)) :
    Nat.gcd (2 * n) a = Nat.gcd n k ∧ NonbipTwistCongr n k a b := by
  have hgcd_a : Nat.gcd (2 * n) a = Nat.gcd n k := by
    have hc := Nat.card_congr (restrictIsoOfAdjIff ψ.toEquiv hspk).connectedComponentEquiv
    rw [card_connectedComponent_accordionSpokeSubgraph (by omega),
      card_connectedComponent_singleJumpCirculant (by omega)] at hc
    exact hc.symm
  let q := Nat.gcd n k; let γ := leastCongrPos n k
  have hq_le : q ≤ k := Nat.gcd_le_right n (by omega)
  have hstep_sub {m c : ℕ} {x y : ZMod m} (hadj : (singleJumpCirculant m c).Adj x y) :
      y - x = (c : ZMod m) ∨ y - x = -(c : ZMod m) :=
    ((singleJumpCirculant_adj.mp hadj).2).elim (fun h ↦ Or.inr (by linear_combination -h)) Or.inl
  let v : ℕ → Fin n ⊕ Fin n := fun t ↦ .inr ⟨t % n, Nat.mod_lt _ (by omega)⟩
  have hv_adj (t : ℕ) : (accordionCycleSubgraph n).Adj (v t) (v (t + 1)) := by
    rw [accordionCycleSubgraph_adj_inr_inr, cycleGraph_adj_step_iff (by omega)]
    exact Or.inl (Nat.mod_add_mod t n 1).symm
  have hv_walk := zmod_walk_const_step (fun t ↦ ψ (v t)) (b : ZMod (2 * n)) q
    (fun t _ ↦ hstep_sub ((hcyc _ _).mp (hv_adj t)))
    (fun t ht ↦ ψ.injective.ne fun heq ↦ by
      have hval := congrArg Fin.val (Sum.inr.inj heq); dsimp only at hval
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega)
  let w : ℕ → Fin n ⊕ Fin n := fun s ↦
    if s % 2 = 0 then .inr ⟨((s / 2) * k) % n, Nat.mod_lt _ (by omega)⟩
    else .inl ⟨((s / 2) * k) % n, Nat.mod_lt _ (by omega)⟩
  have hw_adj (s : ℕ) : (accordionSpokeSubgraph n k).Adj (w s) (w (s + 1)) := by
    by_cases hs : s % 2 = 0
    · simp only [w, hs, ↓reduceIte, show (s + 1) % 2 = 1 by omega, one_ne_zero,
        show (s + 1) / 2 = s / 2 by omega, accordionSpokeSubgraph_adj_inr_inl, true_or]
    · simp only [w, hs, ↓reduceIte, show (s + 1) % 2 = 0 by omega,
        show (s + 1) / 2 = s / 2 + 1 by omega, accordionSpokeSubgraph_adj_inl_inr]
      exact Or.inr (by rw [Nat.mod_add_mod, right_distrib, one_mul])
  have hw_noback (s : ℕ) : w (s + 2) ≠ w s := fun heq ↦ by
    have hidx : (((s / 2 + 1) * k) % n) = (((s / 2) * k) % n) := by
      dsimp only [w] at heq
      rw [Nat.add_mod_right s 2, show (s + 2) / 2 = s / 2 + 1 by omega] at heq
      split_ifs at heq <;> [exact congrArg Fin.val (Sum.inr.inj heq);
        exact congrArg Fin.val (Sum.inl.inj heq)]
    have hmod_z : (((s / 2) * k : ℕ) : ZMod n) + (k : ZMod n) = (((s / 2) * k : ℕ) : ZMod n) := by
      calc (((s / 2) * k : ℕ) : ZMod n) + (k : ZMod n)
          = ((((s / 2 + 1) * k) % n : ℕ) : ZMod n) := by
            rw [ZMod.natCast_mod]; push_cast; ring
        _ = (((s / 2) * k : ℕ) : ZMod n) := by rw [hidx, ZMod.natCast_mod]
    exact absurd (Nat.le_of_dvd hk1
      ((ZMod.natCast_eq_zero_iff k n).mp (by linear_combination hmod_z))) (by omega)
  have hw_walk := zmod_walk_const_step (fun s ↦ ψ (w s)) (a : ZMod (2 * n)) (2 * γ)
    (fun s _ ↦ hstep_sub ((hspk _ _).mp (hw_adj s))) (fun s _ ↦ ψ.injective.ne (hw_noback s))
  have hw_end : w (2 * γ) = v q := by
    simp only [w, v, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ zero_lt_two, Sum.inr.injEq,
      Fin.ext_iff]
    exact leastCongrPos_modEq (by omega : 1 ≤ n)
  rw [show w 0 = v 0 by simp [w, v], hw_end,
    show ((2 * γ : ℕ) : ZMod (2 * n)) * (a : ZMod (2 * n)) =
      ((2 * γ * a : ℕ) : ZMod (2 * n)) by push_cast; ring] at hw_walk
  rw [show (q : ZMod (2 * n)) * (b : ZMod (2 * n)) = ((b * q : ℕ) : ZMod (2 * n)) by
    push_cast; ring] at hv_walk
  refine ⟨hgcd_a, ?_⟩
  rcases hv_walk with hv1 | hv1 <;> rcases hw_walk with hw1 | hw1 <;>
    [exact Or.inl (hv1.symm.trans hw1); exact Or.inr (hv1.symm.trans hw1);
     exact Or.inr (neg_eq_iff_eq_neg.mp (hv1.symm.trans hw1));
     exact Or.inl (neg_inj.mp (hv1.symm.trans hw1))]
private lemma nonbip_iso_k_eq_two {n a b : ℕ} (hn : 5 ≤ n) (ha1 : 1 ≤ a) (ha2 : a < n)
    (hb1 : 1 ≤ b) (hb2 : b < n) (ha_odd : Odd a) (hb_even : Even b) (hn_odd : Odd n)
    (hgcd_ab : Nat.gcd (2 * n) (Nat.gcd a b) = 1)
    (φ : quarticCirculant (2 * n) a b ≃g accordionGraph n 2) :
    Nat.gcd (2 * n) a = Nat.gcd n 2 ∧ NonbipTwistCongr n 2 a b := by
  have : NeZero (2 * n) := ⟨by omega⟩
  have hab : a ≠ b := fun h ↦ Nat.not_even_iff_odd.mpr ha_odd (h ▸ hb_even)
  have hsum : a + b = n := add_eq_of_c4AtVert_eq_twenty ha1 ha2 hb1 hb2 hab
    ((c4AtVert_map φ 0).symm.trans (c4AtVert_accordionGraph_two hn (φ 0)))
  have hgcd_n2 : Nat.gcd n 2 = 1 := Nat.coprime_iff_gcd_eq_one.mp (coprime_two_of_odd hn_odd)
  have hgcd_a1 : Nat.gcd (2 * n) a = 1 := gcd_two_mul_eq_one_of_add_eq hgcd_ab hsum ha_odd
  obtain ⟨m, rfl⟩ := hn_odd
  have hlam : leastCongrPos (2 * m + 1) 2 = m + 1 := by
    refine le_antisymm (leastCongrPos_le (by omega) (by omega) ?_) ?_
    · rw [hgcd_n2, show (m + 1) * 2 = 1 + (2 * m + 1) by ring, Nat.ModEq, Nat.add_mod_right]
    · by_contra hlt
      have hm_pos := leastCongrPos_pos (n := 2 * m + 1) (k := 2) (by omega)
      have hmod := leastCongrPos_modEq (n := 2 * m + 1) (k := 2) (by omega)
      rw [hgcd_n2, Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      omega
  refine ⟨hgcd_a1.trans hgcd_n2.symm, Or.inr ?_⟩
  change (((b * Nat.gcd (2 * m + 1) 2 : ℕ) : ZMod (2 * (2 * m + 1))) =
    -((2 * leastCongrPos (2 * m + 1) 2 * a : ℕ) : ZMod (2 * (2 * m + 1))))
  rw [hgcd_n2, hlam, mul_one]
  have h2n : ((2 * (2 * m + 1) : ℕ) : ZMod (2 * (2 * m + 1))) = 0 := ZMod.natCast_self _
  have hna := zmod_two_mul_odd_mul_n (n := 2 * m + 1) ha_odd
  have hb_eq : (a : ZMod (2 * (2 * m + 1))) + (b : ZMod (2 * (2 * m + 1))) =
      ((2 * m + 1 : ℕ) : ZMod (2 * (2 * m + 1))) := by rw [← Nat.cast_add, hsum]
  push_cast at h2n hna hb_eq ⊢
  linear_combination hb_eq + hna + h2n
private lemma nonbip_iso_five_le {n k a b : ℕ} (hn : 5 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2)
    (ha1 : 1 ≤ a) (ha2 : a < n) (hb1 : 1 ≤ b) (hb2 : b < n)
    (ha_odd : Odd a) (hb_even : Even b) (hpar : Even n → Odd k)
    (hgcd_ab : Nat.gcd (2 * n) (Nat.gcd a b) = 1)
    (φ : quarticCirculant (2 * n) a b ≃g accordionGraph n k) :
    Nat.gcd (2 * n) a = Nat.gcd n k ∧ NonbipTwistCongr n k a b := by
  by_cases hk_two : k = 2
  · subst hk_two
    exact nonbip_iso_k_eq_two hn ha1 ha2 hb1 hb2 ha_odd hb_even
      (by by_contra hnot; exact absurd (hpar (Nat.not_odd_iff_even.mp hnot)) (by decide)) hgcd_ab φ
  · have : NeZero (2 * n) := ⟨by omega⟩
    have hab : a ≠ b := fun h ↦ Nat.not_even_iff_odd.mpr ha_odd (h ▸ hb_even)
    by_cases h2k : 2 * k = n
    · have h2b_ne : 2 * b ≠ n := fun hb_eq ↦
        Nat.not_even_iff_odd.mpr (hpar ⟨k, by omega⟩) ((show b = k by omega) ▸ hb_even)
      have hc4_10 : c4AtVert (quarticCirculant (2 * n) a b) 0 = 10 :=
        (c4AtVert_map φ 0).symm.trans (c4AtVert_accordionGraph_half (by omega) h2k (φ 0))
      rw [c4AtVert_quarticCirculant ha1 hb1 hab (by omega) (by omega) 0,
        c4OnEdge_quarticCirculant_odd_even_a ha1 ha2 hb1 hb2 ha_odd hb_even,
        c4OnEdge_quarticCirculant_odd_even_b ha1 ha2 hb1 hb2 ha_odd hb_even] at hc4_10
      simp only [h2b_ne, ↓reduceIte] at hc4_10
      have h2a_eq : 2 * a = n ∧ a + b ≠ n := by split_ifs at hc4_10 <;> omega
      have hca : c4OnEdge (quarticCirculant (2 * n) a b) 0 (a : ZMod (2 * n)) = 3 := by
        rw [c4OnEdge_quarticCirculant_odd_even_a ha1 ha2 hb1 hb2 ha_odd hb_even]
        simp [h2a_eq.1, h2a_eq.2]
      have hcb : c4OnEdge (quarticCirculant (2 * n) a b) 0 (b : ZMod (2 * n)) = 2 := by
        rw [c4OnEdge_quarticCirculant_odd_even_b ha1 ha2 hb1 hb2 ha_odd hb_even]
        simp [h2b_ne, h2a_eq.2]
      obtain ⟨hcyc, hspk⟩ := iso_maps_factors_of_distinct_c4 (isEdgeFactorDecomp_accordionGraph n k)
        (isEdgeFactorDecomp_quarticCirculant ha1 hb1 hab (by omega) (by omega)).symm (by omega)
        (fun _ _ huv ↦ c4OnEdge_accordionGraph_half_cycle (by omega) h2k huv)
        (fun _ _ huv ↦ c4OnEdge_accordionGraph_half_spoke (by omega) h2k huv)
        (fun _ _ huv ↦ (c4OnEdge_quarticCirculant_of_singleJump_b huv).trans hcb)
        (fun _ _ huv ↦ (c4OnEdge_quarticCirculant_of_singleJump_a huv).trans hca) φ.symm
      exact nonbip_congr_of_cycle_spoke_factors hn hk1 hk2 φ.symm hcyc hspk
    · have hc4_acc {u v} (huv : (accordionGraph n k).Adj u v) :=
        c4OnEdge_accordionGraph_eq_two hn hk1 (by omega) hk_two huv
      have hc4_circ {u v} (huv : (quarticCirculant (2 * n) a b).Adj u v) :=
        (c4OnEdge_map φ u v).symm.trans (hc4_acc (φ.map_rel_iff.mpr huv))
      rcases iso_maps_factors_of_alternating_squares (connected_accordionGraph (by omega))
        (hasAlternatingSquares_accordionGraph (by omega) hk1 hk2)
        (hasAlternatingSquares_quarticCirculant ha1 hb1 hab (by omega) (by omega))
        (fun _ _ ↦ hc4_acc) (fun _ _ ↦ hc4_circ) φ.symm with ⟨hbad, _⟩ | ⟨hcyc, hspk⟩
      · exfalso
        have hc := Nat.card_congr (restrictIsoOfAdjIff φ.symm.toEquiv hbad).connectedComponentEquiv
        rw [card_connectedComponent_accordionCycleSubgraph (by omega),
          card_connectedComponent_singleJumpCirculant (by omega)] at hc
        have hodd_a := odd_of_dvd_odd (Nat.gcd_dvd_right (2 * n) a) ha_odd
        rw [← hc] at hodd_a; exact absurd hodd_a (by decide)
      · exact nonbip_congr_of_cycle_spoke_factors hn hk1 hk2 φ.symm hcyc hspk

/-- Non-bipartite isomorphism characterization, fixed-$k$ form (``
with connectedness restored): for `3 ≤ n`, `1 ≤ k ≤ n / 2`, odd `1 ≤ a < n`, and even
`1 ≤ b < n`, `quarticCirculant (2 * n) a b` is isomorphic to `accordionGraph n k` if and only if
`Nat.gcd (2 * n) (Nat.gcd a b) = 1`, `Even n → Odd k`, `Nat.gcd (2 * n) a = Nat.gcd n k`, and
`b * Nat.gcd n k ≡ ± 2 * leastCongrPos n k * a (mod 2 * n)`. -/
theorem quarticCirculant_iso_accordionGraph_of_odd_even_iff {n k a b : ℕ}
    (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2)
    (ha1 : 1 ≤ a) (ha2 : a < n) (hb1 : 1 ≤ b) (hb2 : b < n)
    (ha_odd : Odd a) (hb_even : Even b) :
    Nonempty (quarticCirculant (2 * n) a b ≃g accordionGraph n k) ↔
      Nat.gcd (2 * n) (Nat.gcd a b) = 1 ∧ (Even n → Odd k) ∧ Nat.gcd (2 * n) a = Nat.gcd n k ∧
      (((b * Nat.gcd n k : ℕ) : ZMod (2 * n)) =
          ((2 * leastCongrPos n k * a : ℕ) : ZMod (2 * n)) ∨
        ((b * Nat.gcd n k : ℕ) : ZMod (2 * n)) =
          -((2 * leastCongrPos n k * a : ℕ) : ZMod (2 * n))) := by
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨hgcd_ab, _, hgcd_a, hcongr⟩ ↦ ?_⟩
  · have hgcd_ab := (connected_quarticCirculant_two_mul_iff hn ha1 ha2).mp
      (φ.connected_iff.mpr (connected_accordionGraph (by omega)))
    have hpar : Even n → Odd k := fun hn_even ↦ by
      by_contra hnot
      exact not_isBipartite_quarticCirculant_of_odd_even hn ha1 ha2 hb1 hb2 ha_odd hb_even
        ((SimpleGraph.colorable_congr φ).mpr ((isBipartite_accordionGraph_iff hn hk1 hk2).mpr
          ⟨hn_even, Nat.not_odd_iff_even.mp hnot⟩))
    refine ⟨hgcd_ab, hpar, ?_⟩
    by_cases hn3 : n = 3
    · subst hn3; obtain ⟨s, rfl⟩ := ha_odd; obtain ⟨t, rfl⟩ := even_iff_two_dvd.mp hb_even
      obtain ⟨rfl, rfl, rfl⟩ : k = 1 ∧ s = 0 ∧ t = 1 := ⟨by omega, by omega, by omega⟩
      have hlam : leastCongrPos 3 1 = 1 :=
        le_antisymm (leastCongrPos_le (by omega) le_rfl (by decide)) (leastCongrPos_pos (by omega))
      exact ⟨by decide, Or.inl (by rw [hlam]; decide)⟩
    · by_cases hn4 : n = 4
      · subst hn4; obtain ⟨r, hr⟩ := hpar ⟨2, rfl⟩; obtain ⟨t, rfl⟩ := even_iff_two_dvd.mp hb_even
        obtain ⟨rfl, rfl⟩ : k = 1 ∧ t = 1 := ⟨by omega, by omega⟩
        have hlam : leastCongrPos 4 1 = 1 := le_antisymm
          (leastCongrPos_le (by omega) le_rfl (by decide)) (leastCongrPos_pos (by omega))
        obtain ⟨s, rfl⟩ := ha_odd
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
          [exact ⟨by decide, Or.inl (by rw [hlam]; decide)⟩;
           exact ⟨by decide, Or.inr (by rw [hlam]; decide)⟩]
      · exact nonbip_iso_five_le (by omega) hk1 hk2 ha1 ha2 hb1 hb2 ha_odd hb_even hpar hgcd_ab φ
  · have : NeZero (2 * n) := ⟨by omega⟩
    have hab : a ≠ b := fun h ↦ Nat.not_even_iff_odd.mpr ha_odd (h ▸ hb_even)
    have hreg_tw := isRegularOfDegree_of_iso (boxProdTwistedGraphIsoAccordion hn hk1 hk2)
      (isRegularOfDegree_accordionGraph hn hk1 hk2)
    have hreg_circ :=
      isRegularOfDegree_quarticCirculant ha1 hb1 hab (by omega : 2 * a < 2 * n) (by omega)
    have hmk (α : ZMod (2 * n)) (hα_pm : α = (a : ZMod (2 * n)) ∨ α = -(a : ZMod (2 * n)))
        (hα_tw : ((b * Nat.gcd n k : ℕ) : ZMod (2 * n)) =
          ((2 * leastCongrPos n k : ℕ) : ZMod (2 * n)) * α) :
        Nonempty (quarticCirculant (2 * n) a b ≃g accordionGraph n k) :=
      ⟨(isoOfBijectiveAdjOfRegular hreg_tw hreg_circ
        (twistedToQuarticEquiv hn hgcd_ab hgcd_a α hα_pm)
        (twistedToQuartic_adj hn hk1 hk2 ha1 ha2 hb1 hb2 hgcd_ab hgcd_a α hα_pm hα_tw)).symm.trans
        (boxProdTwistedGraphIsoAccordion hn hk1 hk2)⟩
    exact hcongr.elim (fun hp ↦ hmk (a : ZMod (2 * n)) (Or.inl rfl) (by rw [hp, Nat.cast_mul]))
      fun hn' ↦ hmk (-(a : ZMod (2 * n))) (Or.inr rfl) (by rw [hn', mul_neg, Nat.cast_mul])

/-- Existential-$k$ form of the non-bipartite isomorphism characterization (`` with
connectedness restored): for `3 ≤ n`, odd `1 ≤ a < n`, and even `1 ≤ b < n`,
`quarticCirculant (2 * n) a b` is isomorphic to `accordionGraph n k` for some `1 ≤ k ≤ n / 2` iff
`Nat.gcd (2 * n) (Nat.gcd a b) = 1` and there exists `1 ≤ k ≤ n / 2` satisfying conditions
(i)–(iii). -/
theorem exists_accordionGraph_iso_quarticCirculant_of_odd_even_iff {n a b : ℕ}
    (hn : 3 ≤ n) (ha1 : 1 ≤ a) (ha2 : a < n) (hb1 : 1 ≤ b) (hb2 : b < n)
    (ha_odd : Odd a) (hb_even : Even b) :
    (∃ k, 1 ≤ k ∧ k ≤ n / 2 ∧
      Nonempty (accordionGraph n k ≃g quarticCirculant (2 * n) a b)) ↔
      Nat.gcd (2 * n) (Nat.gcd a b) = 1 ∧
      ∃ k, 1 ≤ k ∧ k ≤ n / 2 ∧ (Even n → Odd k) ∧ Nat.gcd (2 * n) a = Nat.gcd n k ∧
        (((b * Nat.gcd n k : ℕ) : ZMod (2 * n)) =
            ((2 * leastCongrPos n k * a : ℕ) : ZMod (2 * n)) ∨
          ((b * Nat.gcd n k : ℕ) : ZMod (2 * n)) =
            -((2 * leastCongrPos n k * a : ℕ) : ZMod (2 * n))) := by
  refine ⟨fun ⟨k, hk1, hk2, ⟨e⟩⟩ ↦ ?_, fun ⟨hgcd_ab, k, hk1, hk2, hpar, hgcd_a, hcongr⟩ ↦ ?_⟩
  · obtain ⟨hgcd_ab, hpar, hgcd_a, hcongr⟩ :=
      (quarticCirculant_iso_accordionGraph_of_odd_even_iff
        hn hk1 hk2 ha1 ha2 hb1 hb2 ha_odd hb_even).mp ⟨e.symm⟩
    exact ⟨hgcd_ab, k, hk1, hk2, hpar, hgcd_a, hcongr⟩
  · obtain ⟨e⟩ := (quarticCirculant_iso_accordionGraph_of_odd_even_iff
      hn hk1 hk2 ha1 ha2 hb1 hb2 ha_odd hb_even).mpr ⟨hgcd_ab, hpar, hgcd_a, hcongr⟩
    exact ⟨k, hk1, hk2, ⟨e.symm⟩⟩

/-- Connected-circulant specialization of ``: when
`quarticCirculant (2 * n) a b` is connected (`3 ≤ n`, `1 ≤ k ≤ n / 2`, odd `1 ≤ a < n`, even
`1 ≤ b < n`), it is isomorphic to `accordionGraph n k` if and only if conditions (i)–(iii) hold. -/
theorem quarticCirculant_iso_accordionGraph_of_odd_even_connected_iff {n k a b : ℕ}
    (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2)
    (ha1 : 1 ≤ a) (ha2 : a < n) (hb1 : 1 ≤ b) (hb2 : b < n)
    (ha_odd : Odd a) (hb_even : Even b)
    (hconn : (quarticCirculant (2 * n) a b).Connected) :
    Nonempty (quarticCirculant (2 * n) a b ≃g accordionGraph n k) ↔
      (Even n → Odd k) ∧ Nat.gcd (2 * n) a = Nat.gcd n k ∧
      (((b * Nat.gcd n k : ℕ) : ZMod (2 * n)) =
          ((2 * leastCongrPos n k * a : ℕ) : ZMod (2 * n)) ∨
        ((b * Nat.gcd n k : ℕ) : ZMod (2 * n)) =
          -((2 * leastCongrPos n k * a : ℕ) : ZMod (2 * n))) := by
  rw [quarticCirculant_iso_accordionGraph_of_odd_even_iff
    hn hk1 hk2 ha1 ha2 hb1 hb2 ha_odd hb_even]
  exact and_iff_right ((connected_quarticCirculant_two_mul_iff hn ha1 ha2).mp hconn)

/-! ### Characterization of circulant accordion graphs (``) -/

private lemma split_prime_pow {p : ℕ} (hp : p.Prime) :
    ∀ q : ℕ, 1 ≤ q → ∃ r m : ℕ, q = p ^ r * m ∧ ¬ p ∣ m := by
  intro q; induction q using Nat.strongRecOn with
  | ind q ih =>
    intro hq1; by_cases hdvd : p ∣ q
    · obtain ⟨q', rfl⟩ := hdvd; have hp2 := hp.two_le
      have hq'1 : 1 ≤ q' := by by_contra h0; simp [show q' = 0 by omega] at hq1
      obtain ⟨r, m, hq'_eq, hpm⟩ := ih q'
        (by simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (by omega : 1 < p) hq'1) hq'1
      exact ⟨r + 1, m, by rw [hq'_eq, pow_succ']; ring, hpm⟩
    · exact ⟨0, q, by simp, hdvd⟩
private lemma coprime_of_modEq {m x y : ℕ} (h : Nat.ModEq m x y) (hcop : Nat.Coprime m y) :
    Nat.Coprime m x := by
  rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
  have hmod : x % m = y % m := h; rw [Nat.gcd_rec m x, hmod, ← Nat.gcd_rec m y, hcop]
private lemma exists_coprime_add_mul :
    ∀ q : ℕ, 1 ≤ q → ∀ u v : ℕ, Nat.Coprime q (Nat.gcd u v) →
      ∃ t : ℕ, Nat.Coprime q (u + v * t) := by
  intro q; induction q using Nat.strongRecOn with
  | ind q ih =>
    intro hq1 u v hcop; by_cases hq_eq1 : q = 1
    · subst hq_eq1; exact ⟨0, Nat.coprime_one_left _⟩
    · set p := q.minFac; have hp : p.Prime := Nat.minFac_prime hq_eq1
      have hp_dvd_q : p ∣ q := Nat.minFac_dvd q
      obtain ⟨r, m, hq_eq, hpm⟩ := split_prime_pow hp q hq1
      have hr1 : 1 ≤ r := by
        by_contra hr0; rw [show r = 0 by omega, pow_zero, one_mul] at hq_eq
        exact hpm (hq_eq ▸ hp_dvd_q)
      have hm1 : 1 ≤ m := by by_contra hm0; rw [show m = 0 by omega, mul_zero] at hq_eq; omega
      have hp_not_uv : ¬ p ∣ Nat.gcd u v := fun hp_uv ↦
        absurd (Nat.le_of_dvd zero_lt_one
          ((Nat.coprime_iff_gcd_eq_one.mp hcop) ▸ Nat.dvd_gcd hp_dvd_q hp_uv))
          (by have := hp.two_le; omega)
      have hex_p : ∃ t₁ : ℕ, Nat.Coprime (p ^ r) (u + v * t₁) := by
        by_cases hpu : p ∣ u
        · refine ⟨1, (hp.coprime_iff_not_dvd.mpr fun hp_sum ↦ ?_).pow_left r⟩
          rw [mul_one] at hp_sum
          exact hp_not_uv (Nat.dvd_gcd hpu ((Nat.dvd_add_right hpu).mp hp_sum))
        · exact ⟨0, (hp.coprime_iff_not_dvd.mpr (by simpa using hpu)).pow_left r⟩
      obtain ⟨t₁, ht₁⟩ := hex_p
      by_cases hm_eq1 : m = 1
      · rw [hq_eq, hm_eq1, mul_one]; exact ⟨t₁, ht₁⟩
      · have hpr2 : 2 ≤ p ^ r := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
        have hm_lt_q : m < q := by
          rw [hq_eq]
          simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right (by omega : 1 < p ^ r) hm1
        obtain ⟨t₂, ht₂⟩ := ih m hm_lt_q hm1 u v
          (hcop.coprime_dvd_left ⟨p ^ r, by rw [hq_eq, mul_comm]⟩)
        let crt := Nat.chineseRemainder ((hp.coprime_iff_not_dvd.mpr hpm).pow_left r) t₁ t₂
        refine ⟨crt.val, ?_⟩; rw [hq_eq]
        exact (coprime_of_modEq ((crt.property.1.mul_left v).add_left u) ht₁).mul_left
          (coprime_of_modEq ((crt.property.2.mul_left v).add_left u) ht₂)
private lemma exists_even_jump_for_accordion {n k : ℕ}
    (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) (hq_odd : Odd (Nat.gcd n k)) :
    ∃ b : ℕ, 1 ≤ b ∧ b < n ∧ Even b ∧ Nat.Coprime (Nat.gcd n k) b ∧
      NonbipTwistCongr n k (Nat.gcd n k) b := by
  let q := Nat.gcd n k; let m₀ := n / q; let γ := leastCongrPos n k
  have hq_pos : 1 ≤ q := Nat.gcd_pos_of_pos_left k (by omega)
  have hq_le : q ≤ k := Nat.gcd_le_right n (by omega)
  have hqm₀ : q * m₀ = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hm₀_ge : 2 ≤ m₀ := (Nat.le_div_iff_mul_le hq_pos).mpr (by omega)
  have hγ_pos : 1 ≤ γ := leastCongrPos_pos (by omega)
  have hγ_cop : Nat.Coprime γ m₀ := leastCongrPos_coprime_div_gcd (by omega)
  have hγ_lt : γ < m₀ := lt_of_le_of_ne (leastCongrPos_le_div_gcd (by omega)) fun heq ↦ by
    have hm1 : m₀ = 1 := by simpa [heq] using Nat.coprime_iff_gcd_eq_one.mp hγ_cop
    omega
  by_cases hm₀2 : m₀ = 2
  · have hγ1 : γ = 1 := by omega
    have hn_eq : n = 2 * q := by rw [← hqm₀, hm₀2, mul_comm]
    have hq3 : 3 ≤ q := by obtain ⟨r, hr⟩ := hq_odd; omega
    refine ⟨2, by omega, by omega, ⟨1, rfl⟩, coprime_two_of_odd hq_odd, Or.inl ?_⟩
    change (((2 * q : ℕ) : ZMod (2 * n)) = ((2 * γ * q : ℕ) : ZMod (2 * n))); rw [hγ1, mul_one]
  · have hm₀3 : 3 ≤ m₀ := by omega
    have hcop_uv : Nat.Coprime q (Nat.gcd (2 * γ) (2 * m₀)) := by
      rw [Nat.coprime_iff_gcd_eq_one]; set g := Nat.gcd q (Nat.gcd (2 * γ) (2 * m₀))
      have hg_cop2 : Nat.Coprime g 2 :=
        coprime_two_of_odd (odd_of_dvd_odd (Nat.gcd_dvd_left q _) hq_odd)
      have hg_uv : g ∣ Nat.gcd (2 * γ) (2 * m₀) := Nat.gcd_dvd_right q _
      exact Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hγ_cop) ▸ Nat.dvd_gcd
        (hg_cop2.dvd_of_dvd_mul_left (dvd_trans hg_uv (Nat.gcd_dvd_left _ _)))
        (hg_cop2.dvd_of_dvd_mul_left (dvd_trans hg_uv (Nat.gcd_dvd_right _ _))))
    obtain ⟨t₀, ht₀⟩ := exists_coprime_add_mul q hq_pos (2 * γ) (2 * m₀) hcop_uv
    let t := t₀ % q; have ht_lt : t < q := Nat.mod_lt t₀ hq_pos
    let B₀ := 2 * γ + 2 * m₀ * t
    have hB₀_cop : Nat.Coprime q B₀ :=
      coprime_of_modEq (((Nat.mod_modEq t₀ q).mul_left (2 * m₀)).add_left (2 * γ)) ht₀
    have hB₀_even : Even B₀ := ⟨γ + m₀ * t, by dsimp only [B₀]; ring⟩
    have hB₀_pos : 2 ≤ B₀ := by dsimp only [B₀]; omega
    have hB₀_lt2n : B₀ < 2 * n := by
      have h1 : 2 * m₀ * t ≤ 2 * m₀ * (q - 1) := Nat.mul_le_mul_left _ (by omega)
      have h2 : 2 * m₀ * (q - 1) + 2 * m₀ = 2 * n := by
        rw [show 2 * m₀ * (q - 1) + 2 * m₀ = 2 * m₀ * ((q - 1) + 1) by ring,
          show (q - 1) + 1 = q by omega, show 2 * m₀ * q = 2 * (q * m₀) by ring, hqm₀]
      dsimp only [B₀]; omega
    have hB₀_ne_n : B₀ ≠ n := fun heq ↦ by
      have h2t_lt : 2 * t < q := (Nat.mul_lt_mul_left (by omega : 0 < m₀)).mp
        (by simpa only [mul_assoc, mul_comm 2 m₀] using
          (show 2 * m₀ * t < m₀ * q by rw [mul_comm m₀ q, hqm₀, ← heq]; dsimp only [B₀]; omega))
      have hdvd_2γ : m₀ ∣ 2 * γ := ⟨q - 2 * t, by
        have hsub : m₀ * (q - 2 * t) + 2 * m₀ * t = n := by
          rw [show m₀ * (q - 2 * t) + 2 * m₀ * t = m₀ * ((q - 2 * t) + 2 * t) by ring,
            show (q - 2 * t) + 2 * t = q by omega, mul_comm, hqm₀]
        dsimp only [B₀] at heq; omega⟩
      exact absurd (Nat.le_of_dvd zero_lt_two (hγ_cop.symm.dvd_of_dvd_mul_right hdvd_2γ)) (by omega)
    have hB₀_zmod : ((B₀ * q : ℕ) : ZMod (2 * n)) = ((2 * γ * q : ℕ) : ZMod (2 * n)) := by
      rw [show B₀ * q = 2 * γ * q + (2 * n) * t by
        dsimp only [B₀]
        rw [show (2 * γ + 2 * m₀ * t) * q = 2 * γ * q + 2 * (q * m₀) * t by ring, hqm₀],
        Nat.cast_add, Nat.cast_mul (2 * n) t, ZMod.natCast_self, zero_mul, add_zero]
    by_cases hB₀_lt_n : B₀ < n
    · exact ⟨B₀, by omega, hB₀_lt_n, hB₀_even, hB₀_cop, Or.inl hB₀_zmod⟩
    · let b := 2 * n - B₀
      have hb_even : Even b := by
        obtain ⟨r, hr⟩ := hB₀_even; exact ⟨n - r, by dsimp only [b]; omega⟩
      have hb_cop : Nat.Coprime q b := by
        rw [Nat.coprime_iff_gcd_eq_one]; set g := Nat.gcd q b
        have hg_q : g ∣ q := Nat.gcd_dvd_left q b
        have hg_B₀ : g ∣ B₀ := (Nat.dvd_add_left (Nat.gcd_dvd_right q b)).mp
          ((show B₀ + b = 2 * n by dsimp only [b]; omega) ▸
            dvd_trans hg_q (dvd_mul_of_dvd_right (Nat.gcd_dvd_left n k) 2))
        exact Nat.dvd_one.mp ((Nat.coprime_iff_gcd_eq_one.mp hB₀_cop) ▸ Nat.dvd_gcd hg_q hg_B₀)
      have hb_zmod : ((b * q : ℕ) : ZMod (2 * n)) = -((2 * γ * q : ℕ) : ZMod (2 * n)) := by
        have hsum_z : ((b * q : ℕ) : ZMod (2 * n)) + ((B₀ * q : ℕ) : ZMod (2 * n)) = 0 := by
          rw [← Nat.cast_add, show b * q + B₀ * q = (2 * n) * q by
            rw [← add_mul, show b + B₀ = 2 * n by dsimp only [b]; omega],
            Nat.cast_mul, ZMod.natCast_self, zero_mul]
        rw [hB₀_zmod] at hsum_z; linear_combination hsum_z
      exact ⟨b, by dsimp only [b]; omega, by dsimp only [b]; omega, hb_even, hb_cop, Or.inr hb_zmod⟩

/-- Characterization of circulant accordion graphs (``): for
`3 ≤ n` and `1 ≤ k ≤ n / 2`, `accordionGraph n k` is circulant if and only if one (and in fact
exactly one, as the three clauses are mutually exclusive) of the following holds: `Odd k`,
`Even k ∧ Odd n`, or `k = 2 ∧ Even n`. -/
theorem isCirculantQuartic_accordionGraph_iff {n k : ℕ}
    (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) :
    IsCirculantQuartic (accordionGraph n k) ↔
      Odd k ∨ (Even k ∧ Odd n) ∨ (k = 2 ∧ Even n) := by
  refine ⟨fun hcirc ↦ ?_, fun h ↦ ?_⟩
  · rcases Nat.even_or_odd k with hk_even | hk_odd
    · rcases Nat.even_or_odd n with hn_even | hn_odd
      · by_cases hk2_eq : k = 2
        · exact Or.inr (Or.inr ⟨hk2_eq, hn_even⟩)
        · exfalso
          obtain ⟨m, a, b, ha1, hb1, hab, ham, hbm, ⟨e⟩⟩ := isCirculantQuartic_iff.mp hcirc
          have : NeZero m := ⟨by omega⟩
          have hm : m = 2 * n := by
            simpa only [Fintype.card_sum, Fintype.card_fin, ZMod.card, two_mul] using
              (Fintype.card_congr e.toEquiv).symm
          subst hm
          have hconn_circ := e.connected_iff.mp (connected_accordionGraph (by omega))
          have hbip_circ := (SimpleGraph.colorable_congr e).mp
            ((isBipartite_accordionGraph_iff hn hk1 hk2).mpr ⟨hn_even, hk_even⟩)
          obtain ⟨ha_odd, hb_odd⟩ := (isBipartite_quarticCirculant_iff_of_connected
            hn ha1 (by omega) hb1 (by omega) hconn_circ).mp hbip_circ
          exact hk2_eq ((quarticCirculant_iso_accordionGraph_of_odd_odd_iff
            hn hk1 hk2 ha1 (by omega) hb1 (by omega) hab ha_odd hb_odd).mp ⟨e.symm⟩).1.2
      · exact Or.inr (Or.inl ⟨hk_even, hn_odd⟩)
    · exact Or.inl hk_odd
  · have hex_nonbip (hpar : Even n → Odd k) (hq_odd : Odd (Nat.gcd n k)) :
        IsCirculantQuartic (accordionGraph n k) := by
      obtain ⟨b, hb1, hb2, hb_even, hcop_qb, hcongr⟩ :=
        exists_even_jump_for_accordion hn hk1 hk2 hq_odd
      have ha1 : 1 ≤ Nat.gcd n k := Nat.gcd_pos_of_pos_left k (by omega)
      have ha2 : Nat.gcd n k < n := lt_of_le_of_lt (Nat.gcd_le_right n (by omega)) (by omega)
      have hab : Nat.gcd n k ≠ b := fun heq ↦ Nat.not_even_iff_odd.mpr hq_odd (heq ▸ hb_even)
      have hgcd_a : Nat.gcd (2 * n) (Nat.gcd n k) = Nat.gcd n k :=
        Nat.gcd_eq_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_left n k) 2)
      have hgcd_ab : Nat.gcd (2 * n) (Nat.gcd (Nat.gcd n k) b) = 1 := by
        rw [Nat.coprime_iff_gcd_eq_one.mp hcop_qb, Nat.gcd_one_right]
      obtain ⟨e⟩ := (quarticCirculant_iso_accordionGraph_of_odd_even_iff
        hn hk1 hk2 ha1 ha2 hb1 hb2 hq_odd hb_even).mpr ⟨hgcd_ab, hpar, hgcd_a, hcongr⟩
      exact isCirculantQuartic_iff.mpr
        ⟨2 * n, Nat.gcd n k, b, ha1, hb1, hab, by omega, by omega, ⟨e.symm⟩⟩
    rcases h with hk_odd | ⟨_, hn_odd⟩ | ⟨hk_eq, hn_even⟩
    · exact hex_nonbip (fun _ ↦ hk_odd) (odd_of_dvd_odd (Nat.gcd_dvd_right n k) hk_odd)
    · exact hex_nonbip (fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr hn_odd))
        (odd_of_dvd_odd (Nat.gcd_dvd_left n k) hn_odd)
    · subst hk_eq; obtain ⟨m, hm⟩ := even_iff_two_dvd.mp hn_even
      exact isCirculantQuartic_iff.mpr
        ⟨2 * n, 1, n - 1, by omega, by omega, by omega, by omega, by omega,
          ⟨accordionGraphTwoIsoQuarticCirculant (by omega)⟩⟩

/-- Bipartite-circulant corollary: for `3 ≤ n` and `1 ≤ k ≤ n / 2`, a bipartite accordion graph
`accordionGraph n k` is circulant if and only if `k = 2`. -/
theorem isCirculantQuartic_accordionGraph_of_isBipartite_iff {n k : ℕ}
    (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2)
    (hbip : (accordionGraph n k).IsBipartite) :
    IsCirculantQuartic (accordionGraph n k) ↔ k = 2 := by
  obtain ⟨hn_even, hk_even⟩ := (isBipartite_accordionGraph_iff hn hk1 hk2).mp hbip
  rw [isCirculantQuartic_accordionGraph_iff hn hk1 hk2]
  simp [show ¬ Odd k from fun ho ↦ Nat.not_even_iff_odd.mpr ho hk_even,
    show ¬ Odd n from fun ho ↦ Nat.not_even_iff_odd.mpr ho hn_even, hn_even]

/-! ### Concrete intended-domain non-vacuity witnesses -/

/-- Non-vacuity witness in the bipartite regime (``):
$\mathrm{Ci}[12, \{1, 5\}] \simeq A[6, 2]$. -/
theorem quarticCirculant_twelve_one_five_iso_accordion_six_two :
    Nonempty (quarticCirculant 12 1 5 ≃g accordionGraph 6 2) :=
  (quarticCirculant_iso_accordionGraph_of_odd_odd_iff (n := 6) (k := 2) (a := 1) (b := 5)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ⟨0, rfl⟩ ⟨2, rfl⟩).mpr ⟨⟨⟨3, rfl⟩, rfl⟩, ⟨by decide, by decide⟩, rfl⟩

/-- Non-vacuity witness in the non-bipartite regime with nontrivial common divisor
$\gcd(18, 3) = \gcd(9, 3) = 3 > 1$ (``):
$\mathrm{Ci}[18, \{3, 2\}] \simeq A[9, 3]$. -/
theorem quarticCirculant_eighteen_three_two_iso_accordion_nine_three :
    Nonempty (quarticCirculant 18 3 2 ≃g accordionGraph 9 3) := by
  have hlam : leastCongrPos 9 3 = 1 :=
    le_antisymm (leastCongrPos_le (by omega) le_rfl (by decide)) (leastCongrPos_pos (by omega))
  exact (quarticCirculant_iso_accordionGraph_of_odd_even_iff (n := 9) (k := 3) (a := 3) (b := 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ⟨1, rfl⟩ ⟨1, rfl⟩).mpr ⟨by decide, fun _ ↦ ⟨1, rfl⟩, by decide, Or.inl (by rw [hlam]; decide)⟩

end Papers.arxiv_2111_05725
