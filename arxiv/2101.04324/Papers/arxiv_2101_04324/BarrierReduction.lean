/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuke Zhang, Huiqiu Lin, "Perfect matching
   and distance spectral radius in graphs and bipartite graphs", arXiv:2101.04324,
   https://arxiv.org/abs/2101.04324. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04324.Defs
public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import Mathlib.Combinatorics.SimpleGraph.Tutte

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tutte Barrier Completion and Clique-Coalescence Reductions (`arXiv:2101.04324v1`)

This module formalizes Tutte's 1-factor criterion, the odd-component barrier supergraph reduction,
and the first two distance-spectral-radius reduction steps for connected even-order graphs without
a perfect matching in Zhang and Lin (`arXiv:2101.04324v1`):

1. **Tutte's criterion** (`lemma_tutte` and `lemma_tutte_finset`): a finite simple graph admits a
   perfect matching if and only if no vertex subset `S` violates Tutte's condition
   (`o(G - S) ≤ |S|`), bridging Mathlib's `SimpleGraph.tutte` / `IsTutteViolator` with
   `SimpleGraph.oddComponentCount`.
2. **Barrier completion** (`exists_joinCliqueUnion_supergraph_of_not_hasPerfectMatching`):
   every connected finite graph `G` of even order `n` without a perfect matching embeds as a
   spanning subgraph into a copy `H ≃g SimpleGraph.joinCliqueUnion s m` of
   $G' \cong K_s \vee (K_{m_0} \cup \dots \cup K_{m_{q-1}})$ with $1 \le s$, $s + 2 \le q$,
   $q - s$ even, each $m_i$ odd, and $\sum_i m_i = n - s$, strictly decreasing the distance
   spectral radius unless `G = H`.
3. **Clique coalescence to a single nontrivial odd clique** (`claim_pm_one`):
   $\lambda_1(D(G'')) \le \lambda_1(D(G'))$ for
   $G'' \cong K_s \vee (K_{n - s - (q - 1)} \cup (q - 1)K_1)$, with equality if and only if
   $G' \cong G''$.
4. **Isolated-clique count reduction** (`claim_pm_two`):
   $\lambda_1(D(\widetilde{G})) \le \lambda_1(D(G''))$ for
   $\widetilde{G} \cong K_s \vee (K_{n - 2s - 1} \cup (s + 1)K_1)$, with equality if and only if
   $G'' \cong \widetilde{G}$.

## Main declarations

- `Papers.arxiv_2101_04324.lemma_tutte`
- `Papers.arxiv_2101_04324.lemma_tutte_finset`
- `Papers.arxiv_2101_04324.exists_joinCliqueUnion_supergraph_of_not_hasPerfectMatching`
- `Papers.arxiv_2101_04324.claim_pm_one`
- `Papers.arxiv_2101_04324.claim_pm_two`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.04324v1`):
- Lemma 2.1 (``, lines 263–266): `lemma_tutte`, `lemma_tutte_finset`.
- Proof of Theorem 1.1 (``), barrier completion step (lines 275–276):
  `exists_joinCliqueUnion_supergraph_of_not_hasPerfectMatching`.
- Proof of Theorem 1.1, Claim 1 (lines 278–320): `claim_pm_one`.
- Proof of Theorem 1.1, Claim 2 (lines 323–345): `claim_pm_two`.

## Formalization notes

None.
-/

public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2101_04324

/-! ### 1. Tutte's 1-Factor Theorem and Barrier Supergraph Completion -/

/-- **Lemma 2.1 (Tutte's 1-factor theorem)** (`main.tex`, lines 263–266) on Mathlib's canonical
odd-component carrier: a finite simple graph `G` admits a perfect matching if and only if
`o(G - S) ≤ |S|` for every vertex subset `S : Set V`. -/
theorem lemma_tutte {V : Type*} [Finite V] (G : SimpleGraph V) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔
      ∀ S : Set V, ((⊤ : G.Subgraph).deleteVerts S).coe.oddComponents.ncard ≤ S.ncard := by
  rw [SimpleGraph.tutte]
  refine ⟨fun h S ↦ ?_, fun h S hviol ↦ ?_⟩
  · have hnot := h S
    rwa [IsTutteViolator, not_lt] at hnot
  · exact not_le.mpr hviol (h S)

/-- Tutte's 1-factor theorem in `Finset` / `SimpleGraph.oddComponentCount` form: a finite simple
graph `G` admits a perfect matching if and only if `G.oddComponentCount S ≤ S.card` for every
`S : Finset V`. -/
theorem lemma_tutte_finset {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔
      ∀ S : Finset V, G.oddComponentCount S ≤ S.card :=
  SimpleGraph.exists_isPerfectMatching_iff_forall G

/-- Every connected finite graph `G` of even order `n` without a perfect matching admits a
spanning supergraph `H` isomorphic to `SimpleGraph.joinCliqueUnion s m` with `1 ≤ s`,
`s + 2 ≤ q`, `Even (q - s)`, all `m i` odd, and `∑ i, m i = n - s`, satisfying
`(joinCliqueUnion s m).distanceSpecRadius ≤ G.distanceSpecRadius` with equality if and
only if `G = H`. -/
theorem exists_joinCliqueUnion_supergraph_of_not_hasPerfectMatching {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) {n : ℕ} (hcard : Fintype.card V = n)
    (heven : Even n) (hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) :
    ∃ (s q : ℕ) (m : Fin q → ℕ) (H : SimpleGraph V),
      Nonempty (H ≃g joinCliqueUnion s m) ∧
      1 ≤ s ∧ s + 2 ≤ q ∧ Even (q - s) ∧ (∀ i, Odd (m i)) ∧ (∑ i, m i = n - s) ∧
      G ≤ H ∧ (joinCliqueUnion s m).distanceSpecRadius ≤ G.distanceSpecRadius ∧
      ((joinCliqueUnion s m).distanceSpecRadius = G.distanceSpecRadius ↔ G = H) := by
  classical
  have hevenV : Even (Fintype.card V) := hcard ▸ heven
  obtain ⟨S, hall_odd, _, hdiff2, hposS⟩ :=
    SimpleGraph.exists_all_oddComponents_of_not_exists_isPerfectMatching hno
  let U := Finset.univ \ S
  let comps := G.vertexCompsOn U
  obtain ⟨hbasic, hclosed, hdisj, hbiU⟩ := G.vertexCompsOn_props U
  have hodd_eq : G.oddComponentCount S = comps.card := by
    rw [G.oddComponentCount_def S, Finset.filter_true_of_mem hall_odd]
  let s := S.card; let q := comps.card
  have hs : 1 ≤ s := hposS hevenV hconn
  have hq : s + 2 ≤ q := by have := hdiff2 hevenV; omega
  let eS : Fin s ≃ ↥S := (finCongr (Fintype.card_coe S).symm).trans (Fintype.equivFin ↥S).symm
  let eQ : Fin q ≃ ↥comps :=
    (finCongr (Fintype.card_coe comps).symm).trans (Fintype.equivFin ↥comps).symm
  let m : Fin q → ℕ := fun i ↦ (eQ i).1.card
  have hm_odd : ∀ i : Fin q, Odd (m i) := fun i ↦ hall_odd (eQ i).1 (eQ i).2
  let eK : ∀ i : Fin q, Fin (m i) ≃ ↥(eQ i).1 := fun i ↦
    (finCongr (Fintype.card_coe (eQ i).1).symm).trans (Fintype.equivFin ↥(eQ i).1).symm
  let f : (Fin s ⊕ Σ i : Fin q, Fin (m i)) → V := fun w ↦ match w with
    | .inl a => (eS a).1
    | .inr ⟨i, x⟩ => (eK i x).1
  have hf_inj : Function.Injective f := by
    intro w₁ w₂ hfw
    rcases w₁ with a | ⟨i, x⟩ <;> rcases w₂ with b | ⟨j, y⟩
    · exact congrArg Sum.inl (eS.injective (Subtype.ext hfw))
    · have haS : (eS a).1 ∈ S := (eS a).2
      change (eS a).1 = (eK j y).1 at hfw; rw [hfw] at haS
      exact absurd haS (Finset.mem_sdiff.mp ((hbasic (eQ j).1 (eQ j).2).2.1 (eK j y).2)).2
    · have hbS : (eS b).1 ∈ S := (eS b).2
      change (eK i x).1 = (eS b).1 at hfw; rw [← hfw] at hbS
      exact absurd hbS (Finset.mem_sdiff.mp ((hbasic (eQ i).1 (eQ i).2).2.1 (eK i x).2)).2
    · have hij : i = j := by
        by_contra hne
        have hK_ne : (eQ i).1 ≠ (eQ j).1 := fun hK ↦ hne (eQ.injective (Subtype.ext hK))
        have hxK : (eK i x).1 ∈ (eQ i).1 := (eK i x).2
        have hyK : (eK j y).1 ∈ (eQ j).1 := (eK j y).2
        change (eK i x).1 = (eK j y).1 at hfw
        rw [← hfw] at hyK
        exact Finset.disjoint_left.mp (hdisj (eQ i).2 (eQ j).2 hK_ne) hxK hyK
      subst hij
      have hxy : x = y := (eK i).injective (Subtype.ext hfw)
      subst hxy; rfl
  have hf_surj : Function.Surjective f := fun v ↦ by
    by_cases hvS : v ∈ S
    · exact ⟨.inl (eS.symm ⟨v, hvS⟩), by simp [f]⟩
    · have hvU : v ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvS⟩
      rw [← hbiU, Finset.mem_biUnion] at hvU
      obtain ⟨K, hK, hvK⟩ := hvU
      let i := eQ.symm ⟨K, hK⟩
      have hiK : (eQ i).1 = K := congrArg Subtype.val (eQ.apply_symm_apply ⟨K, hK⟩)
      exact ⟨.inr ⟨i, (eK i).symm ⟨v, hiK ▸ hvK⟩⟩, by simp [f]⟩
  let ψ : (Fin s ⊕ Σ i : Fin q, Fin (m i)) ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hcard_sum : s + ∑ i : Fin q, m i = n := by
    have hψ := Fintype.card_congr ψ
    simpa only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, hcard] using hψ
  have hsum : ∑ i : Fin q, m i = n - s := by omega
  have heven_qs : Even (q - s) := by
    have htwo : (∑ i : Fin q, m i) + q = 2 * ∑ i : Fin q, ((m i + 1) / 2) := by
      have hcongr : ∀ i : Fin q, m i + 1 = 2 * ((m i + 1) / 2) := fun i ↦ by
        obtain ⟨r, hr⟩ := hm_odd i; omega
      calc (∑ i : Fin q, m i) + q
          = ∑ i : Fin q, (m i + 1) := by rw [Finset.sum_add_distrib]; simp
        _ = ∑ i : Fin q, 2 * ((m i + 1) / 2) := Finset.sum_congr rfl fun i _ ↦ hcongr i
        _ = 2 * ∑ i : Fin q, ((m i + 1) / 2) := (Finset.mul_sum _ _ _).symm
    obtain ⟨a, ha⟩ := heven
    exact ⟨(∑ i : Fin q, ((m i + 1) / 2)) - a, by omega⟩
  let H : SimpleGraph V := {
    Adj u v := (joinCliqueUnion s m).Adj (ψ.symm u) (ψ.symm v)
    symm := ⟨fun _ _ h ↦ h.symm⟩
    loopless := ⟨fun u h ↦ (joinCliqueUnion s m).loopless.irrefl (ψ.symm u) h⟩
  }
  let φ : H ≃g joinCliqueUnion s m := { toEquiv := ψ.symm, map_rel_iff' := Iff.rfl }
  have hGH : G ≤ H := fun u v huv ↦ by
    change (joinCliqueUnion s m).Adj (ψ.symm u) (ψ.symm v)
    have hne : ψ.symm u ≠ ψ.symm v := fun h ↦ huv.ne (ψ.symm.injective h)
    have hu : f (ψ.symm u) = u := ψ.apply_symm_apply u
    have hv : f (ψ.symm v) = v := ψ.apply_symm_apply v
    rcases hx : ψ.symm u with a | ⟨i, x⟩ <;> rcases hy : ψ.symm v with b | ⟨j, y⟩
    · rw [hx, hy] at hne
      exact (joinCliqueUnion_adj_inl (s := s) (ns := m)).mpr fun hab ↦ hne (congrArg Sum.inl hab)
    · exact joinCliqueUnion_adj_inl_inr a ⟨j, y⟩
    · exact joinCliqueUnion_adj_inr_inl ⟨i, x⟩ b
    · rw [hx] at hu; rw [hy] at hv; rw [hx, hy] at hne
      have hvU : v ∈ U := (hbasic (eQ j).1 (eQ j).2).2.1 (hv ▸ (eK j y).2)
      have hvK_i : v ∈ (eQ i).1 := hclosed (eQ i).1 (eQ i).2 u (hu ▸ (eK i x).2) v hvU huv
      have hij : i = j := by
        by_contra hne_ij
        have hK_ne : (eQ i).1 ≠ (eQ j).1 := fun hK ↦ hne_ij (eQ.injective (Subtype.ext hK))
        exact Finset.disjoint_left.mp (hdisj (eQ i).2 (eQ j).2 hK_ne) hvK_i (hv ▸ (eK j y).2)
      exact joinCliqueUnion_adj_inr.mpr ⟨fun hp ↦ hne (congrArg Sum.inr hp), hij⟩
  have hrad_H := φ.distanceSpecRadius_eq
  have hrad_le : (joinCliqueUnion s m).distanceSpecRadius ≤ G.distanceSpecRadius := by
    rw [← hrad_H]
    by_cases hEq : G = H
    · rw [hEq]
    · exact (hconn.distanceSpecRadius_lt_of_lt hGH hEq).le
  exact ⟨s, q, m, H, ⟨φ⟩, hs, hq, heven_qs, hm_odd, hsum, hGH, hrad_le,
    by rw [← hrad_H]; exact hconn.distanceSpecRadius_eq_iff_eq_of_le hGH⟩

/-! ### 2. Distance, Automorphism, and Rayleigh Helpers for Three-Block Join Graphs -/

private lemma ite_true_of {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_false_of {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma dist_eq_ite_of_join_center {V : Type*} [DecidableEq V] {s : ℕ}
    {G : SimpleGraph (Fin s ⊕ V)} [DecidableRel G.Adj] (hconn : G.Connected) (hs : 1 ≤ s)
    (hadj_c : ∀ x : V, G.Adj (.inl ⟨0, by omega⟩) (.inr x)) (u v : Fin s ⊕ V)
    (h1_inl : ∀ i j : Fin s, i ≠ j → G.Adj (.inl i) (.inl j))
    (h1_mix : ∀ (i : Fin s) (x : V), G.Adj (.inl i) (.inr x)) :
    G.dist u v = if u = v then 0 else if G.Adj u v then 1 else 2 := by
  split_ifs with heq hadj
  · subst heq; exact SimpleGraph.dist_self
  · exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  · have hpos : 0 < G.dist u v := hconn.pos_dist_of_ne heq
    have hne1 : G.dist u v ≠ 1 := fun h1 ↦ hadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
    rcases u with i | x <;> rcases v with j | y
    · exact absurd (h1_inl i j fun hij ↦ heq (congrArg Sum.inl hij)) hadj
    · exact absurd (h1_mix i y) hadj
    · exact absurd (h1_mix j x).symm hadj
    · have hle : G.dist (.inr x) (.inr y) ≤ 2 := by
        simpa using SimpleGraph.dist_le (Walk.cons (hadj_c x).symm (Walk.cons (hadj_c y) Walk.nil))
      omega

private lemma splitCliqueSumGraph_dist_eq {s a b : ℕ}
    [DecidableRel (splitCliqueSumGraph s a b).Adj] (hs : 1 ≤ s) (u v : Fin s ⊕ (Fin a ⊕ Fin b)) :
    (splitCliqueSumGraph s a b).dist u v =
      if u = v then 0 else if (splitCliqueSumGraph s a b).Adj u v then 1 else 2 :=
  dist_eq_ite_of_join_center (connected_splitCliqueSumGraph hs) hs
    (fun _ ↦ splitCliqueSumGraph_adj_inl_inr _ _) u v
    (fun i j hij ↦ (splitCliqueSumGraph_adj_inl_inl i j).mpr hij)
    (fun i x ↦ splitCliqueSumGraph_adj_inl_inr i x)

private lemma joinCliqueUnion_dist_eq {q s : ℕ} {m : Fin q → ℕ}
    [DecidableRel (joinCliqueUnion s m).Adj] (hs : 1 ≤ s)
    (u v : Fin s ⊕ Σ i : Fin q, Fin (m i)) :
    (joinCliqueUnion s m).dist u v =
      if u = v then 0 else if (joinCliqueUnion s m).Adj u v then 1 else 2 :=
  dist_eq_ite_of_join_center (connected_joinCliqueUnion hs m) hs
    (fun _ ↦ joinCliqueUnion_adj_inl_inr _ _) u v
    (fun _ _ hij ↦ joinCliqueUnion_adj_inl.mpr hij)
    (fun i x ↦ joinCliqueUnion_adj_inl_inr i x)

private def splitCliqueSumGraphAut {s a b : ℕ} (e₁ : Fin s ≃ Fin s) (e₂ : Fin a ≃ Fin a)
    (e₃ : Fin b ≃ Fin b) : splitCliqueSumGraph s a b ≃g splitCliqueSumGraph s a b where
  toEquiv := Equiv.sumCongr e₁ (Equiv.sumCongr e₂ e₃)
  map_rel_iff' := by
    intro u v
    rcases u with i | (x | x) <;> rcases v with j | (y | y) <;>
      simp [Equiv.sumCongr_apply, e₁.injective.eq_iff, e₂.injective.eq_iff]

private lemma splitCliqueSumGraph_perron_inl {s a b : ℕ} (hs : 1 ≤ s) (i j : Fin s) :
    (connected_splitCliqueSumGraph (a := a) (b := b) hs).distancePerronVec (.inl i) =
      (connected_splitCliqueSumGraph (a := a) (b := b) hs).distancePerronVec (.inl j) := by
  have h := (connected_splitCliqueSumGraph (a := a) (b := b) hs).distancePerronVec_comp_aut
    (splitCliqueSumGraphAut (Equiv.swap i j) (Equiv.refl _) (Equiv.refl _)) (.inl i)
  simpa [splitCliqueSumGraphAut] using h.symm

private lemma splitCliqueSumGraph_perron_mid {s a b : ℕ} (hs : 1 ≤ s) (i j : Fin a) :
    (connected_splitCliqueSumGraph (a := a) (b := b) hs).distancePerronVec (.inr (.inl i)) =
      (connected_splitCliqueSumGraph (a := a) (b := b) hs).distancePerronVec
        (.inr (.inl j)) := by
  have h := (connected_splitCliqueSumGraph (a := a) (b := b) hs).distancePerronVec_comp_aut
    (splitCliqueSumGraphAut (Equiv.refl _) (Equiv.swap i j) (Equiv.refl _)) (.inr (.inl i))
  simpa [splitCliqueSumGraphAut] using h.symm

private lemma splitCliqueSumGraph_perron_right {s a b : ℕ} (hs : 1 ≤ s) (i j : Fin b) :
    (connected_splitCliqueSumGraph (a := a) (b := b) hs).distancePerronVec (.inr (.inr i)) =
      (connected_splitCliqueSumGraph (a := a) (b := b) hs).distancePerronVec
        (.inr (.inr j)) := by
  have h := (connected_splitCliqueSumGraph (a := a) (b := b) hs).distancePerronVec_comp_aut
    (splitCliqueSumGraphAut (Equiv.refl _) (Equiv.refl _) (Equiv.swap i j)) (.inr (.inr i))
  simpa [splitCliqueSumGraphAut] using h.symm

private lemma splitCliqueSumGraph_perron_right_lt_two_mul_mid {s a b : ℕ}
    (hs : 1 ≤ s) (ha : 1 ≤ a) (hb : 2 ≤ b) :
    (connected_splitCliqueSumGraph (a := a) (b := b) hs).distancePerronVec
        (.inr (.inr ⟨0, by omega⟩)) <
      2 * (connected_splitCliqueSumGraph (a := a) (b := b) hs).distancePerronVec
        (.inr (.inl ⟨0, by omega⟩)) := by
  classical
  let G := splitCliqueSumGraph s a b
  let hG := connected_splitCliqueSumGraph (a := a) (b := b) hs
  have : Nonempty (Fin s ⊕ (Fin a ⊕ Fin b)) := hG.nonempty
  let i₀ : Fin s := ⟨0, by omega⟩; let j₀ : Fin a := ⟨0, by omega⟩
  let k₀ : Fin b := ⟨0, by omega⟩; let k₁ : Fin b := ⟨1, by omega⟩
  let c := hG.distancePerronVec (.inl i₀)
  let xMid := hG.distancePerronVec (.inr (.inl j₀))
  let xRight := hG.distancePerronVec (.inr (.inr k₀))
  have hxMid_pos : 0 < xMid := hG.distancePerronVec_pos (.inr (.inl j₀))
  have hrowR := hG.distanceSpecRadius_mul_distancePerronVec (.inr (.inr k₀))
  have hrowM := hG.distanceSpecRadius_mul_distancePerronVec (.inr (.inl j₀))
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hrowR hrowM
  have hR1 : (∑ i : Fin s,
      (G.dist (.inr (.inr k₀)) (.inl i) : ℝ) * hG.distancePerronVec (.inl i)) = (s : ℝ) * c := by
    have ht : ∀ i : Fin s,
        (G.dist (.inr (.inr k₀)) (.inl i) : ℝ) * hG.distancePerronVec (.inl i) = c := fun i ↦ by
      rw [splitCliqueSumGraph_dist_eq hs, splitCliqueSumGraph_perron_inl hs i i₀]; simp [c]
    simp [ht]
  have hR2 : (∑ j : Fin a, (G.dist (.inr (.inr k₀)) (.inr (.inl j)) : ℝ) *
      hG.distancePerronVec (.inr (.inl j))) = 2 * (a : ℝ) * xMid := by
    have ht : ∀ j : Fin a, (G.dist (.inr (.inr k₀)) (.inr (.inl j)) : ℝ) *
        hG.distancePerronVec (.inr (.inl j)) = 2 * xMid := fun j ↦ by
      rw [splitCliqueSumGraph_dist_eq hs, splitCliqueSumGraph_perron_mid hs j j₀]; simp [xMid]
    simp [ht, mul_assoc, mul_left_comm]
  have hR3 : (∑ k : Fin b, (G.dist (.inr (.inr k₀)) (.inr (.inr k)) : ℝ) *
      hG.distancePerronVec (.inr (.inr k))) = 2 * ((b : ℝ) - 1) * xRight := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
    have hrest : ∀ k ∈ Finset.univ.erase k₀, (G.dist (.inr (.inr k₀)) (.inr (.inr k)) : ℝ) *
        hG.distancePerronVec (.inr (.inr k)) = 2 * xRight := fun k hk ↦ by
      rw [splitCliqueSumGraph_dist_eq hs, splitCliqueSumGraph_perron_right hs k k₀]
      simp [xRight, (Finset.ne_of_mem_erase hk).symm]
    rw [SimpleGraph.dist_self, Nat.cast_zero, zero_mul, zero_add, Finset.sum_congr rfl hrest,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega)]
    ring
  have hM1 : (∑ i : Fin s,
      (G.dist (.inr (.inl j₀)) (.inl i) : ℝ) * hG.distancePerronVec (.inl i)) = (s : ℝ) * c := by
    have ht : ∀ i : Fin s,
        (G.dist (.inr (.inl j₀)) (.inl i) : ℝ) * hG.distancePerronVec (.inl i) = c := fun i ↦ by
      rw [splitCliqueSumGraph_dist_eq hs, splitCliqueSumGraph_perron_inl hs i i₀]; simp [c]
    simp [ht]
  have hM2 : (∑ j : Fin a, (G.dist (.inr (.inl j₀)) (.inr (.inl j)) : ℝ) *
      hG.distancePerronVec (.inr (.inl j))) = ((a : ℝ) - 1) * xMid := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hrest : ∀ j ∈ Finset.univ.erase j₀, (G.dist (.inr (.inl j₀)) (.inr (.inl j)) : ℝ) *
        hG.distancePerronVec (.inr (.inl j)) = xMid := fun j hj ↦ by
      rw [splitCliqueSumGraph_dist_eq hs, splitCliqueSumGraph_perron_mid hs j j₀]
      simp [xMid, (Finset.ne_of_mem_erase hj).symm]
    rw [SimpleGraph.dist_self, Nat.cast_zero, zero_mul, zero_add, Finset.sum_congr rfl hrest,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub ha]
    ring
  have hM3 : (∑ k : Fin b, (G.dist (.inr (.inl j₀)) (.inr (.inr k)) : ℝ) *
      hG.distancePerronVec (.inr (.inr k))) = 2 * (b : ℝ) * xRight := by
    have ht : ∀ k : Fin b, (G.dist (.inr (.inl j₀)) (.inr (.inr k)) : ℝ) *
        hG.distancePerronVec (.inr (.inr k)) = 2 * xRight := fun k ↦ by
      rw [splitCliqueSumGraph_dist_eq hs, splitCliqueSumGraph_perron_right hs k k₀]; simp [xRight]
    simp [ht, mul_assoc, mul_left_comm]
  change G.distanceSpecRadius * xRight = _ at hrowR
  change G.distanceSpecRadius * xMid = _ at hrowM
  rw [hR1, hR2, hR3] at hrowR; rw [hM1, hM2, hM3] at hrowM
  have hrel : (G.distanceSpecRadius + 2) * xRight =
      (G.distanceSpecRadius + 1 + (a : ℝ)) * xMid := by linarith
  have hne_top : G ≠ ⊤ := fun htop ↦ by
    have hadj : (⊤ : SimpleGraph (Fin s ⊕ (Fin a ⊕ Fin b))).Adj
        (.inr (.inr k₀)) (.inr (.inr k₁)) := by simp [k₀, k₁]
    exact not_splitCliqueSumGraph_adj_inr_inr_inr_inr k₀ k₁ (htop ▸ hadj)
  have hgt_top : ((Fintype.card (Fin s ⊕ (Fin a ⊕ Fin b)) : ℝ) - 1) <
      G.distanceSpecRadius := by
    rw [← SimpleGraph.distanceSpecRadius_top]
    exact hG.distanceSpecRadius_lt_of_lt le_top hne_top
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add] at hgt_top
  have hs_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hb_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hcoef_lt : G.distanceSpecRadius + 1 + (a : ℝ) <
      2 * (G.distanceSpecRadius + 2) := by linarith
  have hmul_lt : (G.distanceSpecRadius + 2) * xRight <
      (G.distanceSpecRadius + 2) * (2 * xMid) :=
    calc (G.distanceSpecRadius + 2) * xRight
        = (G.distanceSpecRadius + 1 + (a : ℝ)) * xMid := hrel
      _ < (2 * (G.distanceSpecRadius + 2)) * xMid :=
          mul_lt_mul_of_pos_right hcoef_lt hxMid_pos
      _ = (G.distanceSpecRadius + 2) * (2 * xMid) := by ring
  exact lt_of_mul_lt_mul_left hmul_lt (by linarith [G.distanceSpecRadius_nonneg])

private lemma distanceSpecRadius_lt_of_pullback_sum_pos {V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (hG₂ : G₂.Connected) (ψ : V₁ ≃ V₂)
    (hpos : 0 < ∑ u : V₁, ∑ v : V₁,
      hG₂.distancePerronVec (ψ u) *
        ((G₁.dist u v : ℝ) - (G₂.dist (ψ u) (ψ v) : ℝ)) *
        hG₂.distancePerronVec (ψ v)) :
    G₂.distanceSpecRadius < G₁.distanceSpecRadius := by
  have hne₂ : Nonempty V₂ := hG₂.nonempty
  have hne₁ : Nonempty V₁ := hne₂.map ψ.symm
  let X := hG₂.distancePerronVec
  let X' : V₁ → ℝ := fun u ↦ X (ψ u)
  have hX'_norm : X' ⬝ᵥ X' = 1 :=
    (Fintype.sum_equiv ψ (fun u ↦ X (ψ u) * X (ψ u)) (fun w ↦ X w * X w)
      fun _ ↦ rfl).trans hG₂.distancePerronVec_dotProduct_self
  have hray₁ : X' ⬝ᵥ (G₁.distanceMatrix ℝ *ᵥ X') ≤ G₁.distanceSpecRadius :=
    G₁.le_distanceSpecRadius_of_dotProduct_mulVec hX'_norm
  have hray₂ : X ⬝ᵥ (G₂.distanceMatrix ℝ *ᵥ X) = G₂.distanceSpecRadius := by
    rw [hG₂.distanceMatrix_mulVec_distancePerronVec, dotProduct_smul,
      hG₂.distancePerronVec_dotProduct_self, smul_eq_mul, mul_one]
  have hrew₂ : X ⬝ᵥ (G₂.distanceMatrix ℝ *ᵥ X) =
      ∑ u : V₁, ∑ v : V₁, X (ψ u) * (G₂.dist (ψ u) (ψ v) : ℝ) * X (ψ v) := by
    dsimp only [dotProduct, Matrix.mulVec]; simp only [distanceMatrix_apply]
    refine (Fintype.sum_equiv ψ _ _ fun u ↦ ?_).symm
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv ψ _ _ fun _ ↦ by ring
  have hrew₁ : X' ⬝ᵥ (G₁.distanceMatrix ℝ *ᵥ X') =
      ∑ u : V₁, ∑ v : V₁, X (ψ u) * (G₁.dist u v : ℝ) * X (ψ v) := by
    dsimp only [dotProduct, Matrix.mulVec, X']; simp only [distanceMatrix_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiff : X' ⬝ᵥ (G₁.distanceMatrix ℝ *ᵥ X') - X ⬝ᵥ (G₂.distanceMatrix ℝ *ᵥ X) =
      ∑ u : V₁, ∑ v : V₁,
        X (ψ u) * ((G₁.dist u v : ℝ) - (G₂.dist (ψ u) (ψ v) : ℝ)) * X (ψ v) := by
    rw [hrew₁, hrew₂, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  exact lt_of_lt_of_le (by rw [← hray₂]; exact sub_pos.mp (hdiff.symm ▸ hpos)) hray₁

/-! ### 3. Clique Coalescence to a Single Nontrivial Odd Clique -/

private noncomputable def isoDoubleJoinOfAtMostOneGtOne {n s q : ℕ} {m : Fin q → ℕ}
    (hq : s + 2 ≤ q) (hodd : ∀ i, Odd (m i)) (hsum : ∑ i, m i = n - s)
    (huniq : ∀ i j : Fin q, 1 < m i → 1 < m j → i = j) :
    joinCliqueUnion s m ≃g doubleJoinGraph n s q := by
  classical
  let i₀ : Fin q := if hex : ∃ i : Fin q, 1 < m i then hex.choose else ⟨0, by omega⟩
  have hm_other : ∀ j : Fin q, j ≠ i₀ → m j = 1 := fun j hj ↦ by
    have hpos : 1 ≤ m j := (hodd j).pos
    by_contra hne1
    have hex : ∃ i : Fin q, 1 < m i := ⟨j, by omega⟩
    exact hj (huniq j i₀ (by omega) ((by simp [i₀, hex] : i₀ = hex.choose) ▸ hex.choose_spec))
  have hm_i₀ : m i₀ = n - s - (q - 1) := by
    have hsplit := Finset.add_sum_erase Finset.univ m (Finset.mem_univ i₀)
    have herase : ∑ j ∈ Finset.univ.erase i₀, m j = q - 1 := by
      rw [Finset.sum_congr rfl fun j hj ↦ hm_other j (Finset.ne_of_mem_erase hj),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  have hcard_other : Fintype.card {j : Fin q // j ≠ i₀} = q - 1 := by
    rw [Fintype.card_subtype]
    simp [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i₀)]
  let eOther : {j : Fin q // j ≠ i₀} ≃ Fin (q - 1) :=
    (Fintype.equivFin {j : Fin q // j ≠ i₀}).trans (finCongr hcard_other)
  let toRight : (Σ j : Fin q, Fin (m j)) → Fin (n - s - (q - 1)) ⊕ Fin (q - 1) := fun ⟨j, x⟩ ↦
    if hj : j = i₀ then .inl (finCongr (hj ▸ hm_i₀) x) else .inr (eOther ⟨j, hj⟩)
  have hto_eq : ∀ x : Fin (m i₀), toRight ⟨i₀, x⟩ = .inl (finCongr hm_i₀ x) := fun x ↦ by
    simp [toRight]
  have hto_ne : ∀ {j : Fin q} (hj : j ≠ i₀) (x : Fin (m j)),
      toRight ⟨j, x⟩ = .inr (eOther ⟨j, hj⟩) := fun hj x ↦ by simp [toRight, hj]
  let eRight : (Σ j : Fin q, Fin (m j)) ≃ Fin (n - s - (q - 1)) ⊕ Fin (q - 1) := {
    toFun := toRight
    invFun := fun y ↦ match y with
      | .inl z => ⟨i₀, finCongr hm_i₀.symm z⟩
      | .inr w => ⟨(eOther.symm w).1, ⟨0, (hodd (eOther.symm w).1).pos⟩⟩
    left_inv := fun ⟨j, x⟩ ↦ by
      by_cases hj : j = i₀
      · subst hj; simp [hto_eq]
      · simp only [hto_ne hj x]; rw [eOther.symm_apply_apply ⟨j, hj⟩]
        have hm1 : m j = 1 := hm_other j hj
        have hx0 : x.1 = 0 := by have := x.2; omega
        exact congrArg (Sigma.mk j) (Fin.ext hx0.symm)
    right_inv := fun y ↦ by rcases y with z | w <;> simp [hto_eq, hto_ne (eOther.symm _).2]
  }
  refine { toEquiv := Equiv.sumCongr (Equiv.refl (Fin s)) eRight, map_rel_iff' := ?_ }
  intro u v
  rcases u with a | ⟨j₁, x₁⟩ <;> rcases v with b | ⟨j₂, x₂⟩ <;>
    try (simp [Equiv.sumCongr_apply]; done)
  simp only [Equiv.sumCongr_apply, Sum.map_inr]
  change (doubleJoinGraph n s q).Adj (.inr (toRight ⟨j₁, x₁⟩)) (.inr (toRight ⟨j₂, x₂⟩)) ↔ _
  by_cases hj₁ : j₁ = i₀ <;> by_cases hj₂ : j₂ = i₀
  · subst hj₁; cases hj₂; rw [hto_eq, hto_eq]; simp [Sigma.ext_iff, Fin.ext_iff]
  · subst hj₁; rw [hto_eq, hto_ne hj₂]; simp [Ne.symm hj₂]
  · subst hj₂; rw [hto_ne hj₁, hto_eq]; simp [hj₁]
  · rw [hto_ne hj₁, hto_ne hj₂]
    simp only [doubleJoinGraph_adj, not_splitCliqueSumGraph_adj_inr_inr_inr_inr,
      joinCliqueUnion_adj_inr, false_iff, not_and]
    intro hne hjeq; subst hjeq
    have hm1 : m j₁ = 1 := hm_other j₁ hj₁
    exact hne (congrArg (Sigma.mk j₁) (Fin.ext (by have := x₁.2; have := x₂.2; omega)))

/-- For $1 \le s$, $s + 2 \le q$, odd positive integers $m_0, \dots, m_{q-1}$ summing to $n - s$,
the distance spectral radius of $G'' \cong K_s \vee (K_{n - s - (q - 1)} \cup (q - 1)K_1)$ is at
most that of $G' \cong K_s \vee (K_{m_0} \cup \dots \cup K_{m_{q-1}})$, with equality if and only
if $G' \cong G''$. -/
theorem claim_pm_one {n s q : ℕ} {m : Fin q → ℕ} (hs : 1 ≤ s) (hq : s + 2 ≤ q)
    (hodd : ∀ i, Odd (m i)) (hsum : ∑ i, m i = n - s) :
    (doubleJoinGraph n s q).distanceSpecRadius ≤
        (joinCliqueUnion s m).distanceSpecRadius ∧
      ((joinCliqueUnion s m).distanceSpecRadius =
          (doubleJoinGraph n s q).distanceSpecRadius ↔
        Nonempty (joinCliqueUnion s m ≃g doubleJoinGraph n s q)) := by
  classical
  by_cases huniq : ∀ i j : Fin q, 1 < m i → 1 < m j → i = j
  · let φ := isoDoubleJoinOfAtMostOneGtOne hq hodd hsum huniq
    exact ⟨φ.distanceSpecRadius_eq.symm.le,
      ⟨fun _ ↦ ⟨φ⟩, fun _ ↦ φ.distanceSpecRadius_eq⟩⟩
  · push Not at huniq
    obtain ⟨i₁, i₂, hgt₁, hgt₂, hi₁₂⟩ := huniq
    have hm₁_ge : 3 ≤ m i₁ := by obtain ⟨r, hr⟩ := hodd i₁; omega
    have hm₂_ge : 3 ≤ m i₂ := by obtain ⟨r, hr⟩ := hodd i₂; omega
    have hm_pos : ∀ i : Fin q, 1 ≤ m i := fun i ↦ (hodd i).pos
    have hns_ge : q + 4 ≤ n - s := by
      have h1 := Finset.add_sum_erase Finset.univ m (Finset.mem_univ i₁)
      have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ :=
        Finset.mem_erase.mpr ⟨hi₁₂.symm, Finset.mem_univ i₂⟩
      have h2 := Finset.add_sum_erase (Finset.univ.erase i₁) m hi₂_mem
      have h3 : ((Finset.univ.erase i₁).erase i₂).card ≤
          ∑ k ∈ (Finset.univ.erase i₁).erase i₂, m k := by
        simpa using Finset.sum_le_sum (fun k _ ↦ hm_pos k)
      have hcard_er : ((Finset.univ.erase i₁).erase i₂).card = q - 2 := by
        rw [Finset.card_erase_of_mem hi₂_mem, Finset.card_erase_of_mem (Finset.mem_univ i₁),
          Finset.card_univ, Fintype.card_fin]; omega
      omega
    let N := n - s - (q - 1)
    let P : (Σ k : Fin q, Fin (m k)) → Prop := fun x ↦ x.1 ≠ i₁ ∧ x.2.1 = 0
    let splitT : (Σ k : Fin q, Fin (m k)) ≃
        {x : Σ k : Fin q, Fin (m k) // ¬ P x} ⊕ {x : Σ k : Fin q, Fin (m k) // P x} := {
      toFun := fun x ↦ if hp : P x then .inr ⟨x, hp⟩ else .inl ⟨x, hp⟩
      invFun := fun y ↦ match y with | .inl x => x.1 | .inr x => x.1
      left_inv := fun x ↦ by dsimp; split_ifs <;> rfl
      right_inv := fun y ↦ by rcases y with ⟨x, hx⟩ | ⟨x, hx⟩ <;> simp [hx]
    }
    let eRepSub : {x : Σ k : Fin q, Fin (m k) // P x} ≃ {k : Fin q // k ≠ i₁} := {
      toFun := fun ⟨x, hx⟩ ↦ ⟨x.1, hx.1⟩
      invFun := fun ⟨k, hk⟩ ↦ ⟨⟨k, ⟨0, hm_pos k⟩⟩, hk, rfl⟩
      left_inv := fun ⟨⟨k, _⟩, _, hx₀⟩ ↦ Subtype.ext (congrArg (Sigma.mk k) (Fin.ext hx₀.symm))
      right_inv := fun ⟨_, _⟩ ↦ rfl
    }
    have hcard_rep : Fintype.card {x : Σ k : Fin q, Fin (m k) // P x} = q - 1 := by
      rw [Fintype.card_congr eRepSub, Fintype.card_subtype]
      simp [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i₁)]
    have hcard_cliq : Fintype.card {x : Σ k : Fin q, Fin (m k) // ¬ P x} = N := by
      have htot := Fintype.card_congr splitT
      simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, hsum, hcard_rep] at htot
      omega
    let eRep := (Fintype.equivFin _).trans (finCongr hcard_rep)
    let eCliq := (Fintype.equivFin _).trans (finCongr hcard_cliq)
    let ψ : (Fin s ⊕ Σ k : Fin q, Fin (m k)) ≃ (Fin s ⊕ (Fin N ⊕ Fin (q - 1))) :=
      Equiv.sumCongr (Equiv.refl (Fin s)) (splitT.trans (Equiv.sumCongr eCliq eRep))
    let G' := joinCliqueUnion s m; let G'' := splitCliqueSumGraph s N (q - 1)
    let hG'' := connected_splitCliqueSumGraph (a := N) (b := q - 1) hs
    let X := hG''.distancePerronVec
    let xMid := X (.inr (.inl ⟨0, by omega⟩)); let xRight := X (.inr (.inr ⟨0, by omega⟩))
    have hxMid_pos : 0 < xMid := hG''.distancePerronVec_pos _
    have hxRight_lt : xRight < 2 * xMid :=
      splitCliqueSumGraph_perron_right_lt_two_mul_mid hs (by omega) (by omega)
    have hψ_inl : ∀ a : Fin s, ψ (.inl a) = .inl a := fun a ↦ by simp [ψ, Equiv.sumCongr_apply]
    have hψ_inr : ∀ x, ψ (.inr x) = .inr ((splitT.trans (Equiv.sumCongr eCliq eRep)) x) :=
      fun x ↦ by simp [ψ, Equiv.sumCongr_apply]
    have hψ_inr_P : ∀ x (hx : P x), ψ (.inr x) = .inr (.inr (eRep ⟨x, hx⟩)) := fun x hx ↦ by
      simp [ψ, splitT, hx, Equiv.sumCongr_apply]
    have hψ_inr_notP : ∀ x (hx : ¬ P x), ψ (.inr x) = .inr (.inl (eCliq ⟨x, hx⟩)) :=
      fun x hx ↦ by simp [ψ, splitT, hx, Equiv.sumCongr_apply]
    have hlt_split : G''.distanceSpecRadius < G'.distanceSpecRadius := by
      refine distanceSpecRadius_lt_of_pullback_sum_pos hG'' ψ ?_
      rw [Fintype.sum_sum_type]
      have hinl_zero : ∑ a : Fin s, ∑ v : Fin s ⊕ Σ k : Fin q, Fin (m k),
          X (ψ (.inl a)) * ((G'.dist (.inl a) v : ℝ) - (G''.dist (ψ (.inl a)) (ψ v) : ℝ)) *
            X (ψ v) = 0 := Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun v _ ↦ by
        rw [joinCliqueUnion_dist_eq hs, splitCliqueSumGraph_dist_eq hs, hψ_inl a]
        rcases v with b | y
        · rw [hψ_inl b]; by_cases hab : a = b <;> simp [hab]
        · rw [hψ_inr y]; simp
      have hinr_reduce : ∀ x : Σ k : Fin q, Fin (m k),
          ∑ v : Fin s ⊕ Σ k : Fin q, Fin (m k),
            X (ψ (.inr x)) * ((G'.dist (.inr x) v : ℝ) - (G''.dist (ψ (.inr x)) (ψ v) : ℝ)) *
              X (ψ v) =
          ∑ y : Σ k : Fin q, Fin (m k), X (ψ (.inr x)) *
            ((G'.dist (.inr x) (.inr y) : ℝ) - (G''.dist (ψ (.inr x)) (ψ (.inr y)) : ℝ)) *
            X (ψ (.inr y)) := fun x ↦ by
        rw [Fintype.sum_sum_type]
        have hleft : ∑ b : Fin s, X (ψ (.inr x)) *
            ((G'.dist (.inr x) (.inl b) : ℝ) - (G''.dist (ψ (.inr x)) (ψ (.inl b)) : ℝ)) *
            X (ψ (.inl b)) = 0 := Finset.sum_eq_zero fun b _ ↦ by
          rw [joinCliqueUnion_dist_eq hs, splitCliqueSumGraph_dist_eq hs, hψ_inr x, hψ_inl b]
          simp
        rw [hleft, zero_add]
      rw [hinl_zero, zero_add, Finset.sum_congr rfl fun x _ ↦ hinr_reduce x]
      let term : (Σ k : Fin q, Fin (m k)) → (Σ k : Fin q, Fin (m k)) → ℝ := fun x y ↦
        X (ψ (.inr x)) *
          ((G'.dist (.inr x) (.inr y) : ℝ) - (G''.dist (ψ (.inr x)) (ψ (.inr y)) : ℝ)) *
          X (ψ (.inr y))
      have hX_P : ∀ x, P x → X (ψ (.inr x)) = xRight := fun x hx ↦ by
        rw [hψ_inr_P x hx]; exact splitCliqueSumGraph_perron_right hs (eRep ⟨x, hx⟩) ⟨0, by omega⟩
      have hX_notP : ∀ x, ¬ P x → X (ψ (.inr x)) = xMid := fun x hx ↦ by
        rw [hψ_inr_notP x hx]; exact splitCliqueSumGraph_perron_mid hs (eCliq ⟨x, hx⟩) ⟨0, by omega⟩
      have hG''_nadj : ∀ x y, P x ∨ P y → ¬ G''.Adj (ψ (.inr x)) (ψ (.inr y)) := fun x y hxy ↦ by
        rcases hxy with hpx | hpy
        · rw [hψ_inr_P x hpx, hψ_inr y]
          cases (splitT.trans (Equiv.sumCongr eCliq eRep)) y <;> simp [G'']
        · rw [hψ_inr x, hψ_inr_P y hpy]
          cases (splitT.trans (Equiv.sumCongr eCliq eRep)) x <;> simp [G'']
      have hterm_same : ∀ x y : Σ k : Fin q, Fin (m k), x.1 = y.1 →
          term x y = if (P x ∧ ¬ P y) ∨ (¬ P x ∧ P y) then -(xRight * xMid) else 0 := by
        intro x y hjk
        by_cases hxy : x = y
        · subst hxy; rw [ite_false_of (by tauto)]; simp [term]
        · have hψ_ne : ψ (.inr x) ≠ ψ (.inr y) := fun h ↦ hxy (Sum.inr_injective (ψ.injective h))
          have hG'_d : G'.dist (.inr x) (.inr y) = 1 := by
            rw [joinCliqueUnion_dist_eq hs]; simp [hxy, hjk]
          by_cases hpx : P x <;> by_cases hpy : P y
          · exfalso; rcases x with ⟨j, _⟩; rcases y with ⟨k, _⟩; dsimp at hjk; subst hjk
            exact hxy (congrArg (Sigma.mk j) (Fin.ext (hpx.2.trans hpy.2.symm)))
          · rw [ite_true_of (Or.inl ⟨hpx, hpy⟩)]
            have hG''_d : G''.dist (ψ (.inr x)) (ψ (.inr y)) = 2 := by
              rw [splitCliqueSumGraph_dist_eq hs, ite_false_of hψ_ne,
                ite_false_of (hG''_nadj x y (Or.inl hpx))]
            dsimp only [term]; rw [hX_P x hpx, hX_notP y hpy, hG'_d, hG''_d]; norm_num
          · rw [ite_true_of (Or.inr ⟨hpx, hpy⟩)]
            have hG''_d : G''.dist (ψ (.inr x)) (ψ (.inr y)) = 2 := by
              rw [splitCliqueSumGraph_dist_eq hs, ite_false_of hψ_ne,
                ite_false_of (hG''_nadj x y (Or.inr hpy))]
            dsimp only [term]; rw [hX_notP x hpx, hX_P y hpy, hG'_d, hG''_d]; norm_num; ring
          · rw [ite_false_of (by tauto)]
            have hcl_ne : eCliq ⟨x, hpx⟩ ≠ eCliq ⟨y, hpy⟩ :=
              fun h ↦ hxy (congrArg Subtype.val (eCliq.injective h))
            have hG''_d : G''.dist (ψ (.inr x)) (ψ (.inr y)) = 1 := by
              rw [splitCliqueSumGraph_dist_eq hs, ite_false_of hψ_ne,
                hψ_inr_notP x hpx, hψ_inr_notP y hpy]; simp [hcl_ne]
            dsimp only [term]; rw [hG'_d, hG''_d]; norm_num
      have hterm_diff : ∀ x y : Σ k : Fin q, Fin (m k), x.1 ≠ y.1 →
          term x y = if ¬ P x ∧ ¬ P y then xMid ^ 2 else 0 := by
        intro x y hjk
        have hxy : x ≠ y := fun h ↦ hjk (congrArg Sigma.fst h)
        have hψ_ne : ψ (.inr x) ≠ ψ (.inr y) := fun h ↦ hxy (Sum.inr_injective (ψ.injective h))
        have hG'_d : G'.dist (.inr x) (.inr y) = 2 := by
          rw [joinCliqueUnion_dist_eq hs]; simp [hxy, hjk]
        by_cases hboth : ¬ P x ∧ ¬ P y
        · obtain ⟨hpx, hpy⟩ := hboth; rw [ite_true_of ⟨hpx, hpy⟩]
          have hcl_ne : eCliq ⟨x, hpx⟩ ≠ eCliq ⟨y, hpy⟩ :=
            fun h ↦ hxy (congrArg Subtype.val (eCliq.injective h))
          have hG''_d : G''.dist (ψ (.inr x)) (ψ (.inr y)) = 1 := by
            rw [splitCliqueSumGraph_dist_eq hs, ite_false_of hψ_ne,
              hψ_inr_notP x hpx, hψ_inr_notP y hpy]; simp [hcl_ne]
          dsimp only [term]; rw [hX_notP x hpx, hX_notP y hpy, hG'_d, hG''_d]; norm_num; ring
        · rw [ite_false_of hboth]
          have hor : P x ∨ P y := by by_cases hpx : P x <;> [exact Or.inl hpx; tauto]
          have hG''_d : G''.dist (ψ (.inr x)) (ψ (.inr y)) = 2 := by
            rw [splitCliqueSumGraph_dist_eq hs, ite_false_of hψ_ne,
              ite_false_of (hG''_nadj x y hor)]
          dsimp only [term]; rw [hG'_d, hG''_d]; norm_num
      change 0 < ∑ x : Σ k : Fin q, Fin (m k), ∑ y : Σ k : Fin q, Fin (m k), term x y
      simp only [Fintype.sum_sigma]
      have hcard_P : ∀ k : Fin q, k ≠ i₁ →
          (Finset.univ.filter (fun x₀ : Fin (m k) ↦ P ⟨k, x₀⟩)).card = 1 := fun k hk ↦ by
        have heq_set : Finset.univ.filter (fun x₀ : Fin (m k) ↦ P ⟨k, x₀⟩) =
            {⟨0, hm_pos k⟩} := by
          ext x₀; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun ⟨_, h0⟩ ↦ Fin.ext h0, fun h0 ↦ ⟨hk, congrArg Fin.val h0⟩⟩
        rw [heq_set, Finset.card_singleton]
      have hcard_notP : ∀ k : Fin q, k ≠ i₁ →
          (Finset.univ.filter (fun x₀ : Fin (m k) ↦ ¬ P ⟨k, x₀⟩)).card = m k - 1 := fun k hk ↦ by
        have htot := Finset.card_filter_add_card_filter_not (fun x₀ : Fin (m k) ↦ P ⟨k, x₀⟩)
          (s := Finset.univ)
        rw [hcard_P k hk, Finset.card_univ, Fintype.card_fin] at htot; omega
      have hdiag_i₁ : ∑ x₀ : Fin (m i₁), ∑ y₀ : Fin (m i₁), term ⟨i₁, x₀⟩ ⟨i₁, y₀⟩ = 0 :=
        Finset.sum_eq_zero fun x₀ _ ↦ Finset.sum_eq_zero fun y₀ _ ↦ by
          rw [hterm_same ⟨i₁, x₀⟩ ⟨i₁, y₀⟩ rfl]; simp [P]
      have hdiag_other : ∀ k : Fin q, k ≠ i₁ →
          ∑ x₀ : Fin (m k), ∑ y₀ : Fin (m k), term ⟨k, x₀⟩ ⟨k, y₀⟩ =
            -2 * ((m k - 1 : ℕ) : ℝ) * xRight * xMid := fun k hk ↦ by
        have hrow : ∀ x₀ : Fin (m k), ∑ y₀ : Fin (m k), term ⟨k, x₀⟩ ⟨k, y₀⟩ =
            if P ⟨k, x₀⟩ then -(((m k - 1 : ℕ) : ℝ) * xRight * xMid)
            else -(xRight * xMid) := fun x₀ ↦ by
          by_cases hpx : P ⟨k, x₀⟩
          · rw [ite_true_of hpx]
            have h1 : ∀ y₀ : Fin (m k), term ⟨k, x₀⟩ ⟨k, y₀⟩ =
                if ¬ P ⟨k, y₀⟩ then -(xRight * xMid) else 0 := fun y₀ ↦ by
              rw [hterm_same ⟨k, x₀⟩ ⟨k, y₀⟩ rfl]; by_cases hpy : P ⟨k, y₀⟩ <;> simp [hpx, hpy]
            simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              hcard_notP k hk, nsmul_eq_mul]; ring
          · rw [ite_false_of hpx]
            have h1 : ∀ y₀ : Fin (m k), term ⟨k, x₀⟩ ⟨k, y₀⟩ =
                if P ⟨k, y₀⟩ then -(xRight * xMid) else 0 := fun y₀ ↦ by
              rw [hterm_same ⟨k, x₀⟩ ⟨k, y₀⟩ rfl]; by_cases hpy : P ⟨k, y₀⟩ <;> simp [hpx, hpy]
            simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              hcard_P k hk]; ring
        simp_rw [hrow, Finset.sum_ite, Finset.sum_const, hcard_P k hk, hcard_notP k hk,
          nsmul_eq_mul]; ring
      have hoff_i₁_right : ∀ k : Fin q, k ≠ i₁ →
          ∑ x₀ : Fin (m i₁), ∑ y₀ : Fin (m k), term ⟨i₁, x₀⟩ ⟨k, y₀⟩ =
            (m i₁ : ℝ) * ((m k - 1 : ℕ) : ℝ) * xMid ^ 2 := fun k hk ↦ by
        have h1 : ∀ (x₀ : Fin (m i₁)) (y₀ : Fin (m k)), term ⟨i₁, x₀⟩ ⟨k, y₀⟩ =
            if ¬ P ⟨k, y₀⟩ then xMid ^ 2 else 0 := fun x₀ y₀ ↦ by
          rw [hterm_diff ⟨i₁, x₀⟩ ⟨k, y₀⟩ hk.symm]; simp [P]
        simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          hcard_notP k hk, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hoff_i₁_left : ∀ j : Fin q, j ≠ i₁ →
          ∑ x₀ : Fin (m j), ∑ y₀ : Fin (m i₁), term ⟨j, x₀⟩ ⟨i₁, y₀⟩ =
            ((m j - 1 : ℕ) : ℝ) * (m i₁ : ℝ) * xMid ^ 2 := fun j hj ↦ by
        have h1 : ∀ (x₀ : Fin (m j)) (y₀ : Fin (m i₁)), term ⟨j, x₀⟩ ⟨i₁, y₀⟩ =
            if ¬ P ⟨j, x₀⟩ then xMid ^ 2 else 0 := fun x₀ y₀ ↦ by
          rw [hterm_diff ⟨j, x₀⟩ ⟨i₁, y₀⟩ hj]; simp [P]
        have hrow : ∀ x₀ : Fin (m j), ∑ _y₀ : Fin (m i₁),
            (if ¬ P ⟨j, x₀⟩ then xMid ^ 2 else 0) =
            if ¬ P ⟨j, x₀⟩ then (m i₁ : ℝ) * xMid ^ 2 else 0 := fun x₀ ↦ by
          by_cases hp : P ⟨j, x₀⟩ <;> simp [hp]
        simp_rw [h1, hrow, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          hcard_notP j hj, nsmul_eq_mul]; ring
      have hoff_nonneg : ∀ j k : Fin q, j ≠ k →
          0 ≤ ∑ x₀ : Fin (m j), ∑ y₀ : Fin (m k), term ⟨j, x₀⟩ ⟨k, y₀⟩ := fun j k hjk ↦
        Finset.sum_nonneg fun x₀ _ ↦ Finset.sum_nonneg fun y₀ _ ↦ by
          rw [hterm_diff ⟨j, x₀⟩ ⟨k, y₀⟩ hjk]; split_ifs <;> positivity
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
      have hsplit_i₁ : (∑ x₀ : Fin (m i₁), ∑ k : Fin q, ∑ y₀ : Fin (m k),
          term ⟨i₁, x₀⟩ ⟨k, y₀⟩) =
          ∑ k ∈ Finset.univ.erase i₁, (m i₁ : ℝ) * ((m k - 1 : ℕ) : ℝ) * xMid ^ 2 := by
        rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), hdiag_i₁, zero_add]
        exact Finset.sum_congr rfl fun k hk ↦ hoff_i₁_right k (Finset.ne_of_mem_erase hk)
      have hge_other : ∀ j ∈ Finset.univ.erase i₁,
          ((m j - 1 : ℕ) : ℝ) * (m i₁ : ℝ) * xMid ^ 2 -
              2 * ((m j - 1 : ℕ) : ℝ) * xRight * xMid ≤
            ∑ x₀ : Fin (m j), ∑ k : Fin q, ∑ y₀ : Fin (m k), term ⟨j, x₀⟩ ⟨k, y₀⟩ := fun j hj ↦ by
        have hj_ne := Finset.ne_of_mem_erase hj
        rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
          ← Finset.add_sum_erase _ _ hj, hoff_i₁_left j hj_ne, hdiag_other j hj_ne]
        have h3 : 0 ≤ ∑ k ∈ (Finset.univ.erase i₁).erase j,
            ∑ x₀ : Fin (m j), ∑ y₀ : Fin (m k), term ⟨j, x₀⟩ ⟨k, y₀⟩ :=
          Finset.sum_nonneg fun k hk ↦ hoff_nonneg j k (Finset.ne_of_mem_erase hk).symm
        linarith
      have hsub := Finset.sum_le_sum hge_other
      have hident : ∑ j ∈ Finset.univ.erase i₁,
          ((m j - 1 : ℕ) : ℝ) * (2 * (m i₁ : ℝ) * xMid ^ 2 - 2 * xRight * xMid) =
          (∑ j ∈ Finset.univ.erase i₁, (m i₁ : ℝ) * ((m j - 1 : ℕ) : ℝ) * xMid ^ 2) +
            ∑ j ∈ Finset.univ.erase i₁,
              (((m j - 1 : ℕ) : ℝ) * (m i₁ : ℝ) * xMid ^ 2 -
                2 * ((m j - 1 : ℕ) : ℝ) * xRight * xMid) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hfac_pos : 0 < 2 * (m i₁ : ℝ) * xMid ^ 2 - 2 * xRight * xMid := by
        have hm₁_real : (3 : ℝ) ≤ (m i₁ : ℝ) := by exact_mod_cast hm₁_ge
        have hmul_ab : 2 * xRight * xMid < 4 * xMid ^ 2 := by
          have := mul_lt_mul_of_pos_right hxRight_lt (by positivity : 0 < 2 * xMid); linarith
        nlinarith [sq_pos_of_pos hxMid_pos]
      have hpos_lower : 0 < ∑ j ∈ Finset.univ.erase i₁,
          ((m j - 1 : ℕ) : ℝ) * (2 * (m i₁ : ℝ) * xMid ^ 2 - 2 * xRight * xMid) :=
        Finset.sum_pos' (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) hfac_pos.le)
          ⟨i₂, Finset.mem_erase.mpr ⟨hi₁₂.symm, Finset.mem_univ i₂⟩,
            mul_pos (by exact_mod_cast (show 0 < m i₂ - 1 by omega)) hfac_pos⟩
      linarith
    have hlt : (doubleJoinGraph n s q).distanceSpecRadius <
        (joinCliqueUnion s m).distanceSpecRadius := by
      rw [doubleJoinGraph_def]; exact hlt_split
    exact ⟨hlt.le,
      ⟨fun heq ↦ absurd heq hlt.ne', fun ⟨φ⟩ ↦ absurd φ.distanceSpecRadius_eq hlt.ne'⟩⟩

/-! ### 4. Reduction of the Number of Isolated Cliques -/

/-- For $1 \le s$, $s + 2 \le q$, and $s + q \le n$, the distance spectral radius of
$\widetilde{G} \cong K_s \vee (K_{n - 2s - 1} \cup (s + 1)K_1)$ is at most that of
$G'' \cong K_s \vee (K_{n - s - (q - 1)} \cup (q - 1)K_1)$, with equality if and only if
$G'' \cong \widetilde{G}$. -/
theorem claim_pm_two {n s q : ℕ} (hs : 1 ≤ s) (hq : s + 2 ≤ q) (hsn : s + q ≤ n) :
    (tildeGraph n s).distanceSpecRadius ≤
        (doubleJoinGraph n s q).distanceSpecRadius ∧
      ((doubleJoinGraph n s q).distanceSpecRadius =
          (tildeGraph n s).distanceSpecRadius ↔
        Nonempty (doubleJoinGraph n s q ≃g tildeGraph n s)) := by
  by_cases hq_eq : q = s + 2
  · subst hq_eq; obtain ⟨φ⟩ := doubleJoinGraph_iso_tildeGraph n s
    exact ⟨φ.distanceSpecRadius_eq.symm.le, ⟨fun _ ↦ ⟨φ⟩, fun _ ↦ φ.distanceSpecRadius_eq⟩⟩
  · have hq3 : s + 3 ≤ q := by omega
    let n₁' := n - s - (q - 1); let d := q - s - 2
    let eSplit : Fin d ⊕ Fin (s + 1) ≃ Fin (q - 1) := finSumFinEquiv.trans (finCongr (by omega))
    let eMerge : Fin n₁' ⊕ Fin d ≃ Fin (n - 2 * s - 1) := finSumFinEquiv.trans (finCongr (by omega))
    let eMid := (Equiv.sumCongr (Equiv.refl (Fin n₁')) eSplit.symm).trans
      ((Equiv.sumAssoc (Fin n₁') (Fin d) (Fin (s + 1))).symm.trans
        (Equiv.sumCongr eMerge (Equiv.refl (Fin (s + 1)))))
    let ψ := Equiv.sumCongr (Equiv.refl (Fin s)) eMid
    let H : SimpleGraph (Fin s ⊕ (Fin n₁' ⊕ Fin (q - 1))) := {
      Adj u v := (tildeGraph n s).Adj (ψ u) (ψ v)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u h ↦ (tildeGraph n s).loopless.irrefl (ψ u) h⟩
    }
    let φ : H ≃g tildeGraph n s := { toEquiv := ψ, map_rel_iff' := Iff.rfl }
    have hle : doubleJoinGraph n s q ≤ H := fun u v huv ↦ by
      change (tildeGraph n s).Adj (ψ u) (ψ v)
      rcases u with i | (a | b) <;> rcases v with j | (c | r)
      · simp only [doubleJoinGraph_adj, splitCliqueSumGraph_adj_inl_inl] at huv
        simp [ψ, Equiv.sumCongr_apply, huv]
      · simp [ψ, Equiv.sumCongr_apply]
      · simp [ψ, Equiv.sumCongr_apply]
      · simp [ψ, Equiv.sumCongr_apply]
      · simp only [doubleJoinGraph_adj, splitCliqueSumGraph_adj_inr_inl_inr_inl] at huv
        have hm_ne : eMerge (.inl a) ≠ eMerge (.inl c) :=
          fun h ↦ huv (Sum.inl_injective (eMerge.injective h))
        simp [ψ, eMid, Equiv.sumCongr_apply, Equiv.sumAssoc, hm_ne]
      · simp at huv
      · simp [ψ, Equiv.sumCongr_apply]
      · simp at huv
      · simp at huv
    have hne : doubleJoinGraph n s q ≠ H := fun heq ↦ by
      let u₀ : Fin s ⊕ (Fin n₁' ⊕ Fin (q - 1)) := .inr (.inl ⟨0, by omega⟩)
      let v₀ : Fin s ⊕ (Fin n₁' ⊕ Fin (q - 1)) := .inr (.inr (eSplit (.inl ⟨0, by omega⟩)))
      have hadj_H : H.Adj u₀ v₀ := by
        change (tildeGraph n s).Adj (ψ u₀) (ψ v₀)
        have hm_ne : eMerge (.inl ⟨0, by omega⟩) ≠ eMerge (.inr ⟨0, by omega⟩) :=
          fun h ↦ Sum.inl_ne_inr (eMerge.injective h)
        simp [u₀, v₀, ψ, eMid, Equiv.sumCongr_apply, Equiv.sumAssoc, hm_ne]
      rw [← heq] at hadj_H
      exact not_splitCliqueSumGraph_adj_inr_inl_inr_inr _ _ ((doubleJoinGraph_adj u₀ v₀).mp hadj_H)
    have hlt : (tildeGraph n s).distanceSpecRadius <
        (doubleJoinGraph n s q).distanceSpecRadius := by
      rw [← φ.distanceSpecRadius_eq]
      exact (connected_doubleJoinGraph hs).distanceSpecRadius_lt_of_lt hle hne
    exact ⟨hlt.le,
      ⟨fun heq ↦ absurd heq hlt.ne', fun ⟨e⟩ ↦ absurd e.distanceSpecRadius_eq hlt.ne'⟩⟩

end Papers.arxiv_2101_04324
