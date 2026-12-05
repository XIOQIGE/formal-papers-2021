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

public import Papers.arxiv_2111_07643.MomentHierarchy

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Literal Neighborhood Union Overcounting Counterexample (`\eqref{eq:nbhdef}`)

Formalization of the compiled-source discrepancy witness for `\eqref{eq:nbhdef}` (lines 644–647
and 2070–2073) in Bert Wuyts and Jan Sieber (`arXiv:2111.07643`): taking the union over all
deletion indices `ℓ ∈ {1, ..., m + 1}` in `motifExtSetLiteral` rather than fixing the newly appended
position (`motifExtSet`) double-counts extensions whenever the target node is not invariant under
deleting an existing node, breaking both `\eqref{eq:split}` and `\eqref{eq:dinvfull1}` on
`(pathGraph 3, ![0, 0, 1], ⟨⊤, ![0, 0]⟩, p = 1, c = 1)`.

## Main declarations

* `Papers.arxiv_2111_07643.motif_finite`
* `Papers.arxiv_2111_07643.motifExtSetLiteral`, `mem_motifExtSetLiteral_iff`,
  `motifExtSet_subset_motifExtSetLiteral`
* `Papers.arxiv_2111_07643.counterexample_nbhdef_path3_split_and_dinv`

## Source correspondence

- `article2col.tex` (`arXiv:2111.07643`):
  - Section `\ref{sec:diff:inv}` (lines 644–647), Appendix `\ref{sec:Differential-and}`
    (`\eqref{eq:nbhdef}`, `\eqref{eq:split}`, `\eqref{eq:dinvfull1}`): `motifExtSetLiteral` and
    `counterexample_nbhdef_path3_split_and_dinv`.

## Formalization Notes

- Compiled `\eqref{eq:nbhdef}` defines `{\cal N}_p^c(x^a)` as a union over all `ℓ ∈ {1,...,m+1}`
  with `y_ℓ = c`, `y^b_{ℓ ↦ ∅} = x^a`, and `(ℓ, p) ∈ b`, which strictly overcounts whenever an
  earlier index `ℓ ≤ m` also deletes to `x^a`; fixing the appended index `ℓ = m + 1` (`motifExtSet`
  in `MomentIndicators.lean`) restores exactness of `\eqref{eq:split}` and `\eqref{eq:dinvfull1}`.
-/

@[expose] public section

namespace Papers.arxiv_2111_07643

section NeighborhoodErratum

private lemma simpleGraph_ext_adj' {α : Type*} {G₁ G₂ : SimpleGraph α}
    (h : ∀ u v, G₁.Adj u v ↔ G₂.Adj u v) : G₁ = G₂ :=
  SimpleGraph.ext_iff.mpr (funext fun u ↦ funext fun v ↦ propext (h u v))

/-- Finiteness of `Motif m n` for fixed order `m` and species count `n`. -/
theorem motif_finite (m n : ℕ) : Finite (Motif m n) :=
  Finite.of_injective (fun M : Motif m n ↦ (M.a, M.x)) fun _ _ h ↦
    Motif.ext (simpleGraph_ext_adj' fun u v ↦ by
      rw [congrArg (fun p : SimpleGraph (Fin m) × (Fin m → Fin n) ↦ p.1.Adj u v) h])
      (funext fun u ↦ congrArg (fun p : SimpleGraph (Fin m) × (Fin m → Fin n) ↦ p.2 u) h)

/-- Literal neighborhood extension set from `\eqref{eq:nbhdef}` taking the union over all
deletion positions `ℓ : Fin (m + 1)` rather than fixing `ℓ = Fin.last m`. -/
noncomputable def motifExtSetLiteral {m n : ℕ} (M : Motif m n) (p : Fin m) (c : Fin n) :
    Finset (Motif (m + 1) n) :=
  let _ : Finite (Motif (m + 1) n) := motif_finite (m + 1) n
  (Set.toFinite {M' : Motif (m + 1) n |
    ∃ ℓ : Fin (m + 1), M'.x ℓ = c ∧ M'.deleteNode ℓ = M ∧ M'.a.Adj ℓ p.castSucc}).toFinset

@[simp]
theorem mem_motifExtSetLiteral_iff {m n : ℕ} {M : Motif m n} {p : Fin m} {c : Fin n}
    {M' : Motif (m + 1) n} :
    M' ∈ motifExtSetLiteral M p c ↔
      ∃ ℓ : Fin (m + 1), M'.x ℓ = c ∧ M'.deleteNode ℓ = M ∧ M'.a.Adj ℓ p.castSucc := by
  unfold motifExtSetLiteral; exact Set.Finite.mem_toFinset _

/-- Every sharp extension lies in `motifExtSetLiteral`. -/
theorem motifExtSet_subset_motifExtSetLiteral {m n : ℕ} (M : Motif m n) (p : Fin m) (c : Fin n) :
    motifExtSet M p c ⊆ motifExtSetLiteral M p c := fun _ hM' ↦
  mem_motifExtSetLiteral_iff.mpr ⟨Fin.last m, mem_motifExtSet_iff.mp hM'⟩

private def path3AdjBool (u v : Fin 3) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) || (u == 1 && v == 2) || (u == 2 && v == 1)

private lemma path3_adj_iff_bool (u v : Fin 3) :
    (SimpleGraph.pathGraph 3).Adj u v ↔ path3AdjBool u v = true := by
  rw [SimpleGraph.pathGraph_adj]; fin_cases u <;> fin_cases v <;> decide

private lemma path3_no_triangle (u v w : Fin 3) :
    ¬ ((SimpleGraph.pathGraph 3).Adj u v ∧ (SimpleGraph.pathGraph 3).Adj v w ∧
      (SimpleGraph.pathGraph 3).Adj u w) := by
  simp only [path3_adj_iff_bool]; revert u v w; decide

private lemma path3_motifCount_top3_eq_zero (X : Fin 3 → Fin 2) (A : Motif 3 2)
    (hAa : A.a = ⊤) : motifCount (SimpleGraph.pathGraph 3) X A = 0 := by
  classical
  rw [motifCount_eq_sum]
  refine Finset.sum_eq_zero fun ι _ ↦ ite_eq_right_iff.mpr fun hocc ↦ False.elim <| by
    have ha := ((motifOccursAt_iff _ _ _ _).mp hocc).1; rw [hAa] at ha
    exact path3_no_triangle (ι 0) (ι 1) (ι 2)
      ⟨(ha 0 1).mpr (by decide), (ha 1 2).mpr (by decide), (ha 0 2).mpr (by decide)⟩

private lemma path3_motifCount_eval2 (X : Fin 3 → Fin 2) (A : Motif 2 2)
    (hAa : A.a = ⊤) (x0 x1 : Fin 2) (hx0 : A.x 0 = x0) (hx1 : A.x 1 = x1) :
    motifCount (SimpleGraph.pathGraph 3) X A = ∑ u : Fin 3, ∑ v : Fin 3,
      if (u != v && path3AdjBool u v && (X u == x0) && (X v == x1)) = true then 1 else 0 := by
  classical
  rw [motifCount_eq_sum]
  trans ∑ ι : Fin 2 ↪ Fin 3,
      if (path3AdjBool (ι 0) (ι 1) && (X (ι 0) == x0) && (X (ι 1) == x1)) = true then 1 else 0
  · refine Finset.sum_congr rfl fun ι _ ↦ if_congr ?_ rfl rfl
    rw [motifOccursAt_iff, hAa]
    simp only [Bool.and_eq_true, beq_iff_eq, ← path3_adj_iff_bool, ← hx0, ← hx1]
    refine ⟨fun ⟨ha, hx⟩ ↦ ⟨⟨(ha 0 1).mpr (by decide), hx 0⟩, hx 1⟩,
      fun ⟨⟨h01, hx0'⟩, hx1'⟩ ↦ ⟨fun a b ↦ ?_, fun a ↦ ?_⟩⟩
    · fin_cases a <;> fin_cases b <;> simp [h01, h01.symm]
    · fin_cases a <;> simp [hx0', hx1']
  · have himg : (∑ t ∈ Finset.univ.filter (fun t : Fin 3 × Fin 3 ↦ t.1 ≠ t.2),
        if (path3AdjBool t.1 t.2 && (X t.1 == x0) && (X t.2 == x1)) = true then 1 else 0) =
        ∑ u : Fin 3, ∑ v : Fin 3,
          if (u != v && path3AdjBool u v && (X u == x0) && (X v == x1)) = true
          then 1 else 0 := by
      rw [← Finset.sum_product', Finset.sum_filter]
      exact Finset.sum_congr rfl fun t _ ↦ by
        by_cases hne : t.1 = t.2 <;> simp [hne, Bool.and_assoc]
    rw [← himg]
    refine Finset.sum_bij (fun ι _ ↦ (ι 0, ι 1))
      (fun ι _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ι.injective.ne (by decide)⟩)
      (fun _ _ _ _ heq ↦ by
        ext q; fin_cases q
        · exact congrArg Fin.val (congrArg Prod.fst heq)
        · exact congrArg Fin.val (congrArg Prod.snd heq))
      (fun ⟨u, v⟩ ht ↦ have hne : u ≠ v := (Finset.mem_filter.mp ht).2
        ⟨⟨(fun | 0 => u | 1 => v), fun a b h ↦ by
          fin_cases a <;> fin_cases b <;> dsimp only at h <;>
            first | rfl | exact absurd h hne | exact absurd h hne.symm⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)

private lemma path3_motifCount_eval3 (X : Fin 3 → Fin 2) (A : Motif 3 2) (b01 b12 b02 : Bool)
    (h01 : A.a.Adj 0 1 ↔ b01 = true) (h12 : A.a.Adj 1 2 ↔ b12 = true)
    (h02 : A.a.Adj 0 2 ↔ b02 = true) :
    motifCount (SimpleGraph.pathGraph 3) X A = ∑ u : Fin 3, ∑ v : Fin 3, ∑ w : Fin 3,
      if (u != v && u != w && v != w && (path3AdjBool u v == b01) && (path3AdjBool v w == b12) &&
        (path3AdjBool u w == b02) && (X u == A.x 0) && (X v == A.x 1) && (X w == A.x 2)) = true
      then 1 else 0 := by
  classical
  let G := SimpleGraph.pathGraph 3
  have heqBool : ∀ b₁ b₂ : Bool, (b₁ == b₂) = true ↔ (b₁ = true ↔ b₂ = true) := by decide
  rw [motifCount_eq_sum]
  trans ∑ ι : Fin 3 ↪ Fin 3, if ((path3AdjBool (ι 0) (ι 1) == b01) &&
      (path3AdjBool (ι 1) (ι 2) == b12) && (path3AdjBool (ι 0) (ι 2) == b02) &&
      (X (ι 0) == A.x 0) && (X (ι 1) == A.x 1) && (X (ι 2) == A.x 2)) = true then 1 else 0
  · refine Finset.sum_congr rfl fun ι _ ↦ if_congr ?_ rfl rfl
    rw [motifOccursAt_iff]
    simp only [Bool.and_eq_true, heqBool, beq_iff_eq, ← path3_adj_iff_bool, ← h01, ← h12, ← h02]
    refine ⟨fun ⟨ha, hx⟩ ↦ ⟨⟨⟨⟨⟨ha 0 1, ha 1 2⟩, ha 0 2⟩, hx 0⟩, hx 1⟩, hx 2⟩,
      fun ⟨⟨⟨⟨⟨k01, k12⟩, k02⟩, hx0⟩, hx1⟩, hx2⟩ ↦ ⟨fun a b ↦ ?_, fun a ↦ ?_⟩⟩
    · fin_cases a <;> fin_cases b
      · simp
      · exact k01
      · exact k02
      · exact (G.adj_comm _ _).trans (k01.trans (A.a.adj_comm _ _))
      · simp
      · exact k12
      · exact (G.adj_comm _ _).trans (k02.trans (A.a.adj_comm _ _))
      · exact (G.adj_comm _ _).trans (k12.trans (A.a.adj_comm _ _))
      · simp
    · fin_cases a <;> simp [hx0, hx1, hx2]
  · have himg : (∑ t ∈ Finset.univ.filter (fun t : Fin 3 × Fin 3 × Fin 3 ↦
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2),
        if ((path3AdjBool t.1 t.2.1 == b01) && (path3AdjBool t.2.1 t.2.2 == b12) &&
          (path3AdjBool t.1 t.2.2 == b02) && (X t.1 == A.x 0) && (X t.2.1 == A.x 1) &&
          (X t.2.2 == A.x 2)) = true then 1 else 0) =
        ∑ u : Fin 3, ∑ v : Fin 3, ∑ w : Fin 3,
          if (u != v && u != w && v != w && (path3AdjBool u v == b01) &&
            (path3AdjBool v w == b12) && (path3AdjBool u w == b02) && (X u == A.x 0) &&
            (X v == A.x 1) && (X w == A.x 2)) = true then 1 else 0 := by
      simp_rw [← Finset.sum_product']; rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun t _ ↦ by
        by_cases h01' : t.1 = t.2.1 <;> by_cases h02' : t.1 = t.2.2 <;>
          by_cases h12' : t.2.1 = t.2.2 <;> simp [h01', h02', h12', Bool.and_assoc]
    rw [← himg]
    refine Finset.sum_bij (fun ι _ ↦ (ι 0, ι 1, ι 2))
      (fun ι _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ι.injective.ne (by decide), ι.injective.ne (by decide), ι.injective.ne (by decide)⟩)
      (fun _ _ _ _ heq ↦ by
        ext q; fin_cases q
        · exact congrArg Fin.val (congrArg Prod.fst heq)
        · exact congrArg Fin.val (congrArg (fun t : Fin 3 × Fin 3 × Fin 3 ↦ t.2.1) heq)
        · exact congrArg Fin.val (congrArg (fun t : Fin 3 × Fin 3 × Fin 3 ↦ t.2.2) heq))
      (fun ⟨u, v, w⟩ ht ↦ by
        rcases (Finset.mem_filter.mp ht).2 with ⟨h01', h02', h12'⟩
        exact ⟨⟨(fun | 0 => u | 1 => v | 2 => w), fun a b h ↦ by
          fin_cases a <;> fin_cases b <;> dsimp only at h <;>
            first | rfl | exact absurd h h01' | exact absurd h h02' | exact absurd h h01'.symm |
              exact absurd h h12' | exact absurd h h02'.symm | exact absurd h h12'.symm⟩,
          Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)

/-- **Counterexample to literal `\eqref{eq:nbhdef}`**: on `G = pathGraph 3`, `X = ![0, 0, 1]`,
`M = ⟨⊤, ![0, 0]⟩`, `p = 1`, `c = 1`, `motifExtSetLiteral` strictly overcounts (`4` extensions vs
`2`; `2` occurring vs `1`), violating both `\eqref{eq:split}` (`1 ≠ 2`) and `\eqref{eq:dinvfull1}`
for `sisRates 1 1` at `P₀ = δ_X`. -/
theorem counterexample_nbhdef_path3_split_and_dinv :
    let G := SimpleGraph.pathGraph 3
    let X : Fin 3 → Fin 2 := ![0, 0, 1]
    let M : Motif 2 2 := ⟨⊤, ![0, 0]⟩
    let p : Fin 2 := 1
    let c : Fin 2 := 1
    let r := sisRates (1 : ℝ) 1
    let P₀ : (Fin 3 → Fin 2) → ℝ := fun Y ↦ if Y = X then 1 else 0
    (motifExtSetLiteral M p c).card = 4 ∧
      (motifExtSet M p c).card = 2 ∧
      (∑ M' ∈ motifExtSetLiteral M p c, motifCount G X M') = 2 ∧
      (∑ M' ∈ motifExtSet M p c, motifCount G X M') = 1 ∧
      (∑ ι : Fin 2 ↪ Fin 3, motifIndic G X M ι *
        (∑ j : Fin 3, if G.Adj (ι p) j ∧ X j = c then (1 : ℝ) else 0)) = 1 ∧
      (∑ ι : Fin 2 ↪ Fin 3, ((M.cDegree p c : ℝ) * motifIndic G X M ι +
        ∑ M' ∈ motifExtSetLiteral M p c, ∑ j : Fin 3,
          if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0)) = 2 ∧
      HasDerivAt (fun t ↦ expectedMotifCount G r P₀ t M) 0 0 ∧
      ¬ HasDerivAt (fun t ↦ expectedMotifCount G r P₀ t M)
        (∑ q : Fin 2, ∑ k : Fin 2, ∑ c' : Fin 2,
          ((r.R0 k (M.x q) / (2 : ℝ) + (M.cDegree q c' : ℝ) * r.R1 k (M.x q) c') *
              expectedMotifCount G r P₀ 0 (M.replaceLabel q k) -
            (r.R0 (M.x q) k / (2 : ℝ) + (M.cDegree q c' : ℝ) * r.R1 (M.x q) k c') *
              expectedMotifCount G r P₀ 0 M +
            (∑ M' ∈ motifExtSetLiteral (M.replaceLabel q k) q c',
              r.R1 k (M.x q) c' * expectedMotifCount G r P₀ 0 M') -
            (∑ M' ∈ motifExtSetLiteral M q c',
              r.R1 (M.x q) k c' * expectedMotifCount G r P₀ 0 M'))) 0 := by
  let G := SimpleGraph.pathGraph 3
  let X : Fin 3 → Fin 2 := ![0, 0, 1]
  let M : Motif 2 2 := ⟨⊤, ![0, 0]⟩
  let r := sisRates (1 : ℝ) 1
  let P₀ : (Fin 3 → Fin 2) → ℝ := fun Y ↦ if Y = X then 1 else 0
  let M2_p : Motif 3 2 := ⟨G, ![0, 0, 1]⟩
  let M2_t : Motif 3 2 := ⟨⊤, ![0, 0, 1]⟩
  let M0_p : Motif 3 2 := ⟨G, ![1, 0, 0]⟩
  let M0_t : Motif 3 2 := ⟨⊤, ![1, 0, 0]⟩
  let M01_p : Motif 3 2 := ⟨extendGraphLast ⊤ {0}, ![0, 0, 1]⟩
  have h2_ne_t : M2_p ≠ M2_t := fun h ↦ by
    have ha := congrArg (fun N : Motif 3 2 ↦ N.a.Adj 0 2) h
    rw [show M2_p.a = SimpleGraph.pathGraph 3 from rfl, path3_adj_iff_bool] at ha
    revert ha; decide
  have h0_ne_t : M0_p ≠ M0_t := fun h ↦ by
    have ha := congrArg (fun N : Motif 3 2 ↦ N.a.Adj 0 2) h
    rw [show M0_p.a = SimpleGraph.pathGraph 3 from rfl, path3_adj_iff_bool] at ha
    revert ha; decide
  have h01_ne_t : M01_p ≠ M2_t := fun h ↦ by
    have ha := congrArg (fun N : Motif 3 2 ↦ N.a.Adj (1 : Fin 2).castSucc (Fin.last 2)) h
    change (extendGraphLast ⊤ {0}).Adj (1 : Fin 2).castSucc (Fin.last 2) =
      (⊤ : SimpleGraph (Fin 3)).Adj 1 2 at ha
    simp only [extendGraphLast_adj_castSucc_last, Finset.mem_singleton] at ha
    revert ha; decide
  have h20_ne : ∀ A : Motif 3 2, (A = M2_p ∨ A = M2_t) →
      ∀ B : Motif 3 2, (B = M0_p ∨ B = M0_t) → A ≠ B := fun A hA B hB h ↦ by
    have hx := congrArg (fun N : Motif 3 2 ↦ N.x 0) h
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> simp_all [M2_p, M2_t, M0_p, M0_t]
  have h1_ext : extendMotifLast M 1 {1} = M2_p :=
    Motif.ext (simpleGraph_ext_adj' fun u v ↦ by
      change (extendGraphLast ⊤ {1}).Adj u v ↔ (SimpleGraph.pathGraph 3).Adj u v
      rw [path3_adj_iff_bool]
      induction u using Fin.lastCases <;> induction v using Fin.lastCases <;>
        simp only [extendGraphLast_adj_last_last, extendGraphLast_adj_last_castSucc,
          extendGraphLast_adj_castSucc_last, extendGraphLast_adj_castSucc, path3AdjBool]
      · decide
      · next j => fin_cases j <;> decide
      · next i => fin_cases i <;> decide
      · next i j => fin_cases i <;> fin_cases j <;> simp)
      (funext fun u ↦ by fin_cases u <;> rfl)
  have h01_ext : extendMotifLast M 1 {0, 1} = M2_t :=
    Motif.ext (simpleGraph_ext_adj' fun u v ↦ by
      change (extendGraphLast ⊤ {0, 1}).Adj u v ↔ (⊤ : SimpleGraph (Fin 3)).Adj u v
      induction u using Fin.lastCases <;> induction v using Fin.lastCases <;>
        simp only [extendGraphLast_adj_last_last, extendGraphLast_adj_last_castSucc,
          extendGraphLast_adj_castSucc_last, extendGraphLast_adj_castSucc]
      · simp
      · next j => fin_cases j <;> decide
      · next i => fin_cases i <;> decide
      · next i j => fin_cases i <;> fin_cases j <;> simp)
      (funext fun u ↦ by fin_cases u <;> rfl)
  have hfilt1 : (Finset.univ.filter fun S : Finset (Fin 2) ↦ (1 : Fin 2) ∈ S) = {{1}, {0, 1}} := by
    decide
  have hfilt0 : (Finset.univ.filter fun S : Finset (Fin 2) ↦ (0 : Fin 2) ∈ S) = {{0}, {0, 1}} := by
    decide
  have hext_eq : motifExtSet M 1 1 = Finset.cons M2_p {M2_t} (by simp [h2_ne_t]) := by
    classical
    rw [Finset.cons_eq_insert, motifExtSet_def, hfilt1, Finset.image_insert,
      Finset.image_singleton, h1_ext, h01_ext]
  have hext0_eq : motifExtSet M 0 1 = Finset.cons M01_p {M2_t} (by simp [h01_ne_t]) := by
    classical
    rw [Finset.cons_eq_insert, motifExtSet_def, hfilt0, Finset.image_insert, Finset.image_singleton,
      show extendMotifLast M 1 {0} = M01_p from
        Motif.ext rfl (funext fun u ↦ by fin_cases u <;> rfl), h01_ext]
  have hlit_eq : motifExtSetLiteral M 1 1 =
      Finset.cons M2_p (Finset.cons M2_t (Finset.cons M0_p {M0_t} (by simp [h0_ne_t]))
        (by simp [h20_ne])) (by simp [h2_ne_t, h20_ne]) := by
    classical
    ext N; simp only [mem_motifExtSetLiteral_iff, Finset.mem_cons, Finset.mem_singleton]
    constructor
    · rintro ⟨ℓ, hx, hdel, hadj⟩
      fin_cases ℓ
      · change N.x 0 = 1 at hx; change N.a.Adj 0 1 at hadj
        have h12 : N.a.Adj 1 2 := by
          simpa [M] using congrArg (fun Z : Motif 2 2 ↦ Z.a.Adj 0 1) hdel
        have hx_eq : N.x = ![1, 0, 0] := funext fun i ↦ by
          fin_cases i
          · exact hx
          · simpa [M] using congrArg (fun Z : Motif 2 2 ↦ Z.x 0) hdel
          · simpa [M] using congrArg (fun Z : Motif 2 2 ↦ Z.x 1) hdel
        by_cases h02 : N.a.Adj 0 2
        · right; right; right; refine Motif.ext (simpleGraph_ext_adj' fun u v ↦ ?_) hx_eq
          fin_cases u <;> fin_cases v <;>
            simp [M0_t, hadj, hadj.symm, h12, h12.symm, h02, h02.symm]
        · right; right; left; refine Motif.ext (simpleGraph_ext_adj' fun u v ↦ ?_) hx_eq
          have h20 : ¬ N.a.Adj 2 0 := fun h ↦ h02 h.symm
          change N.a.Adj u v ↔ (SimpleGraph.pathGraph 3).Adj u v
          fin_cases u <;> fin_cases v <;>
            simp [SimpleGraph.pathGraph_adj, hadj, hadj.symm, h12, h12.symm, h02, h20]
      · exact absurd hadj (N.a.loopless.irrefl _)
      · have hmem : N ∈ motifExtSet M 1 1 := mem_motifExtSet_iff.mpr ⟨hx, hdel, hadj⟩
        rw [hext_eq, Finset.mem_cons, Finset.mem_singleton] at hmem; tauto
    · rintro (rfl | rfl | rfl | rfl)
      · exact mem_motifExtSetLiteral_iff.mp (motifExtSet_subset_motifExtSetLiteral M 1 1
          (by rw [hext_eq]; simp))
      · exact mem_motifExtSetLiteral_iff.mp (motifExtSet_subset_motifExtSetLiteral M 1 1
          (by rw [hext_eq]; simp))
      · exact ⟨0, rfl, Motif.ext (simpleGraph_ext_adj' fun u v ↦ by
            change (SimpleGraph.pathGraph 3).Adj (Fin.succAbove (0 : Fin 3) u)
              (Fin.succAbove (0 : Fin 3) v) ↔ (⊤ : SimpleGraph (Fin 2)).Adj u v
            rw [path3_adj_iff_bool]; fin_cases u <;> fin_cases v <;> decide)
          (funext fun u ↦ by fin_cases u <;> rfl), by
            change (SimpleGraph.pathGraph 3).Adj 0 1; rw [path3_adj_iff_bool]; decide⟩
      · exact ⟨0, rfl, Motif.ext (simpleGraph_ext_adj' fun u v ↦ by
            change (⊤ : SimpleGraph (Fin 3)).Adj (Fin.succAbove (0 : Fin 3) u)
              (Fin.succAbove (0 : Fin 3) v) ↔ (⊤ : SimpleGraph (Fin 2)).Adj u v
            fin_cases u <;> fin_cases v <;> decide)
          (funext fun u ↦ by fin_cases u <;> rfl),
          by change (⊤ : SimpleGraph (Fin 3)).Adj 0 1; decide⟩
  have hc_m2p : motifCount G X M2_p = 1 := by
    rw [path3_motifCount_eval3 X M2_p true true false (by rw [path3_adj_iff_bool]; decide)
      (by rw [path3_adj_iff_bool]; decide) (by rw [path3_adj_iff_bool]; decide)]; decide
  have hc_m0p : motifCount G X M0_p = 1 := by
    rw [path3_motifCount_eval3 X M0_p true true false (by rw [path3_adj_iff_bool]; decide)
      (by rw [path3_adj_iff_bool]; decide) (by rw [path3_adj_iff_bool]; decide)]; decide
  have hc_m01p : motifCount G X M01_p = 1 := by
    have h01 : M01_p.a.Adj 0 1 ↔ true = true := by
      change (extendGraphLast ⊤ {0}).Adj (0 : Fin 2).castSucc (1 : Fin 2).castSucc ↔ _
      simp only [extendGraphLast_adj_castSucc]; decide
    have h12 : M01_p.a.Adj 1 2 ↔ false = true := by
      change (extendGraphLast ⊤ {0}).Adj (1 : Fin 2).castSucc (Fin.last 2) ↔ _
      simp only [extendGraphLast_adj_castSucc_last, Finset.mem_singleton]; decide
    have h02 : M01_p.a.Adj 0 2 ↔ true = true := by
      change (extendGraphLast ⊤ {0}).Adj (0 : Fin 2).castSucc (Fin.last 2) ↔ _
      simp only [extendGraphLast_adj_castSucc_last, Finset.mem_singleton]
    rw [path3_motifCount_eval3 X M01_p true false true h01 h12 h02]; decide
  have hcard_ext : (motifExtSet M 1 1).card = 2 := by rw [hext_eq]; simp
  have hcard_lit : (motifExtSetLiteral M 1 1).card = 4 := by rw [hlit_eq]; simp
  have hsum_ext : (∑ M' ∈ motifExtSet M 1 1, motifCount G X M') = 1 := by
    rw [hext_eq, Finset.sum_cons, Finset.sum_singleton, hc_m2p,
      path3_motifCount_top3_eq_zero X M2_t rfl]
  have hsum_ext0_nat : (∑ M' ∈ motifExtSet M 0 1, motifCount G X M') = 1 := by
    rw [hext0_eq, Finset.sum_cons, Finset.sum_singleton, hc_m01p,
      path3_motifCount_top3_eq_zero X M2_t rfl]
  have hsum_lit : (∑ M' ∈ motifExtSetLiteral M 1 1, motifCount G X M') = 2 := by
    rw [hlit_eq, Finset.sum_cons, Finset.sum_cons, Finset.sum_cons, Finset.sum_singleton,
      hc_m2p, path3_motifCount_top3_eq_zero X M2_t rfl, hc_m0p,
      path3_motifCount_top3_eq_zero X M0_t rfl]
    norm_num
  have hcdeg_q : ∀ q c' : Fin 2, M.cDegree q c' = if c' = 0 then 1 else 0 := fun q c' ↦ by
    classical rw [Motif.cDegree_def, Fin.sum_univ_two]; fin_cases q <;> fin_cases c' <;> simp [M]
  have hexp0 : ∀ {m'} (A : Motif m' 2),
      expectedMotifCount G r P₀ 0 A = (motifCount G X A : ℝ) := fun A ↦ by
    classical
    rw [expectedMotifCount_def, expectedObs_def, Finset.sum_eq_single X
      (fun Z _ hZX ↦ by simp [P₀, hZX]) (by simp)]; simp [P₀]
  have hsum_indic_ext : ∀ M' : Motif 3 2,
      (∑ ι : Fin 2 ↪ Fin 3, ∑ j : Fin 3,
        if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0) =
      (motifCount G X M' : ℝ) := fun M' ↦ by
    classical
    rw [← sum_motifIndic_eq_motifCount]; symm
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin 3 ↪ Fin 3))
      (fun ι' ↦ Fin.castSuccEmb.trans ι')]
    refine Finset.sum_congr rfl fun ι _ ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∉ Set.range ι)))
      fun j _ hj ↦ dite_eq_right fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)]
    refine Finset.sum_bij (fun ι' _ ↦ ι' (Fin.last 2))
      (fun ι' hι' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ⟨q, hq⟩ ↦
        (Fin.castSucc_lt_last q).ne (ι'.injective
          ((DFunLike.congr_fun (Finset.mem_filter.mp hι').2 q).trans hq))⟩)
      (fun ι₁ h₁ ι₂ h₂ heq ↦ by
        have hp1 := (Finset.mem_filter.mp h₁).2; have hp2 := (Finset.mem_filter.mp h₂).2
        refine Function.Embedding.ext fun u ↦ ?_
        induction u using Fin.lastCases with
        | last => exact heq
        | cast q => exact (DFunLike.congr_fun hp1 q).trans (DFunLike.congr_fun hp2 q).symm)
      (fun j hj ↦ ⟨extendEmbLast ι j (Finset.mem_filter.mp hj).2, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, castSuccEmb_trans_extendEmbLast ι j _⟩, extendEmbLast_last ι j _⟩)
      fun ι' hι' ↦ ?_
    have hproj : Fin.castSuccEmb.trans ι' = ι := (Finset.mem_filter.mp hι').2
    have hj' : ι' (Fin.last 2) ∉ Set.range ι := fun ⟨q, hq⟩ ↦
      (Fin.castSucc_lt_last q).ne (ι'.injective ((DFunLike.congr_fun hproj q).trans hq))
    rw [dite_eq_left hj']; congr 1
    refine Function.Embedding.ext fun u ↦ ?_
    induction u using Fin.lastCases with
    | last => exact (extendEmbLast_last ι (ι' (Fin.last 2)) hj').symm
    | cast q =>
      exact (DFunLike.congr_fun hproj q).trans
        (extendEmbLast_castSucc ι (ι' (Fin.last 2)) hj' q).symm
  have hsum_split_lhs :
      (∑ ι : Fin 2 ↪ Fin 3, motifIndic G X M ι *
        (∑ j : Fin 3, if G.Adj (ι 1) j ∧ X j = 1 then (1 : ℝ) else 0)) = 1 := by
    classical
    have hsplit : ∀ ι : Fin 2 ↪ Fin 3,
        motifIndic G X M ι * (∑ j : Fin 3, if G.Adj (ι 1) j ∧ X j = 1 then (1 : ℝ) else 0) =
        ∑ M' ∈ motifExtSet M 1 1, ∑ j : Fin 3,
          if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0 :=
      fun ι ↦ by
        have hs := motifIndic_mul_sum_adj_eq G X M ι 1 1; rw [hcdeg_q 1 1] at hs; simpa using hs
    simp_rw [hsplit]; rw [Finset.sum_comm]; simp_rw [hsum_indic_ext]; exact_mod_cast hsum_ext
  have hsum_split_lit :
      (∑ ι : Fin 2 ↪ Fin 3, ((M.cDegree 1 1 : ℝ) * motifIndic G X M ι +
        ∑ M' ∈ motifExtSetLiteral M 1 1, ∑ j : Fin 3,
          if hj : j ∉ Set.range ι then motifIndic G X M' (extendEmbLast ι j hj) else 0)) = 2 := by
    classical
    have hdeg0 : (M.cDegree 1 1 : ℝ) = 0 := by simp [hcdeg_q 1 1]
    simp_rw [hdeg0, zero_mul, zero_add]; rw [Finset.sum_comm]; simp_rw [hsum_indic_ext]
    exact_mod_cast hsum_lit
  have hmc_01 : motifCount G X (M.replaceLabel 1 1) = 1 := by
    rw [path3_motifCount_eval2 X _ rfl 0 1 (by simp [M]) (by simp [M])]; decide
  have hmc_10 : motifCount G X (M.replaceLabel 0 1) = 1 := by
    rw [path3_motifCount_eval2 X _ rfl 1 0 (by simp [M]) (by simp [M])]; decide
  have hMx : ∀ q : Fin 2, M.x q = 0 := fun q ↦ by fin_cases q <;> rfl
  have hr0_1 : ∀ k : Fin 2, r.R0 k 0 = if k = 1 then 1 else 0 := fun k ↦ by
    fin_cases k <;> simp [r]
  have hr0_2 : ∀ k : Fin 2, r.R0 0 k = 0 := fun k ↦ by fin_cases k <;> simp [r]
  have hr1_1 : ∀ k c' : Fin 2, r.R1 k 0 c' = 0 := fun k c' ↦ by
    fin_cases k <;> fin_cases c' <;> simp [r]
  have hr1_2 : ∀ k c' : Fin 2, r.R1 0 k c' = if k = 1 ∧ c' = 1 then 1 else 0 := fun k c' ↦ by
    fin_cases k <;> fin_cases c' <;> simp [r]
  have h01_fin : (0 : Fin 2) ≠ 1 := by decide
  have h10_fin : (1 : Fin 2) ≠ 0 := by decide
  have hrhs_eval (E : Motif 2 2 → Fin 2 → Fin 2 → Finset (Motif 3 2)) :
      (∑ q : Fin 2, ∑ k : Fin 2, ∑ c' : Fin 2,
        ((r.R0 k (M.x q) / (2 : ℝ) + (M.cDegree q c' : ℝ) * r.R1 k (M.x q) c') *
            expectedMotifCount G r P₀ 0 (M.replaceLabel q k) -
          (r.R0 (M.x q) k / (2 : ℝ) + (M.cDegree q c' : ℝ) * r.R1 (M.x q) k c') *
            expectedMotifCount G r P₀ 0 M +
          (∑ M' ∈ E (M.replaceLabel q k) q c',
            r.R1 k (M.x q) c' * expectedMotifCount G r P₀ 0 M') -
          (∑ M' ∈ E M q c',
            r.R1 (M.x q) k c' * expectedMotifCount G r P₀ 0 M'))) =
      2 - (∑ M' ∈ E M 0 1, (motifCount G X M' : ℝ)) -
        (∑ M' ∈ E M 1 1, (motifCount G X M' : ℝ)) := by
    classical
    simp_rw [hexp0, hcdeg_q, hMx, hr0_1, hr0_2, hr1_1, hr1_2]
    rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Fin.isValue, h01_fin, h10_fin, true_and, false_and, ↓reduceIte,
      zero_div, mul_zero, add_zero, zero_mul, one_mul, Finset.sum_const_zero, zero_add, hmc_10,
      hmc_01, Nat.cast_one]
    ring
  have hderiv0 : HasDerivAt (fun t ↦ expectedMotifCount G r P₀ t M) 0 0 := by
    refine (hasDerivAt_expectedMotifCount_div (by decide : 0 < 2) G r P₀ 0 M).congr_deriv ?_
    norm_num only
    rw [hrhs_eval motifExtSet,
      show (∑ M' ∈ motifExtSet M 0 1, (motifCount G X M' : ℝ)) = 1 by exact_mod_cast hsum_ext0_nat,
      show (∑ M' ∈ motifExtSet M 1 1, (motifCount G X M' : ℝ)) = 1 by exact_mod_cast hsum_ext]
    norm_num
  have hlit_neg :
      (∑ q : Fin 2, ∑ k : Fin 2, ∑ c' : Fin 2,
        ((r.R0 k (M.x q) / (2 : ℝ) + (M.cDegree q c' : ℝ) * r.R1 k (M.x q) c') *
            expectedMotifCount G r P₀ 0 (M.replaceLabel q k) -
          (r.R0 (M.x q) k / (2 : ℝ) + (M.cDegree q c' : ℝ) * r.R1 (M.x q) k c') *
            expectedMotifCount G r P₀ 0 M +
          (∑ M' ∈ motifExtSetLiteral (M.replaceLabel q k) q c',
            r.R1 k (M.x q) c' * expectedMotifCount G r P₀ 0 M') -
          (∑ M' ∈ motifExtSetLiteral M q c',
            r.R1 (M.x q) k c' * expectedMotifCount G r P₀ 0 M'))) ≤ -1 := by
    rw [hrhs_eval motifExtSetLiteral,
      show (∑ M' ∈ motifExtSetLiteral M 1 1, (motifCount G X M' : ℝ)) = 2 by
        exact_mod_cast hsum_lit]
    have h0_ge : (1 : ℝ) ≤ ∑ M' ∈ motifExtSetLiteral M 0 1, (motifCount G X M' : ℝ) := by
      rw [← show (∑ M' ∈ motifExtSet M 0 1, (motifCount G X M' : ℝ)) = 1 by
        exact_mod_cast hsum_ext0_nat]
      exact Finset.sum_le_sum_of_subset_of_nonneg (motifExtSet_subset_motifExtSetLiteral M 0 1)
        (fun _ _ _ ↦ Nat.cast_nonneg _)
    linarith
  refine ⟨hcard_lit, hcard_ext, hsum_lit, hsum_ext, hsum_split_lhs, hsum_split_lit, hderiv0, ?_⟩
  intro hbad; have heq := hbad.unique hderiv0; linarith

end NeighborhoodErratum

end Papers.arxiv_2111_07643
