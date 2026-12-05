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

public import Papers.arxiv_2103_07705.ConvexHelpers
public import Papers.arxiv_2103_07705.MaxDegreeGraphs

/-!
# Source Discrepancy Counterexamples for `arXiv:2103.07705`

Compiling counterexamples on genuine unicyclic graphs satisfying all standing and local
assumptions of Martínez-Pérez and Rodríguez, *Upper and lower bounds for topological indices on
unicyclic graphs* (`arXiv:2103.07705v1`), documented in `README.md#formalization-notes`:

1. **Equality characterizations for non-strictly convex/concave weight functions (Section 4,
   Theorems 4.3–4.10, `t:Ifuni_minD`–`t:IIf2uni_D_min`, lines 796–916)**:
   - For `f(t) = t` (both convex and concave on `[1, ∞)`) and `g(t) = 1` (`log ∘ g = 0`, both
     convex and concave on `[1, ∞)`), the unicyclic graph `graphK 6 3` (`n = 6`, `Δ = 3`) attains
     the lower/upper bounds associated with `\mathcal{H}_6^3` despite `¬ InClassH (graphK 6 3) 3`
     (`erratum_non_strict_convex_attains_outside_classH`), while the unicyclic graph
     `cycleWithAttachedPaths 4 (fun _ : Fin 1 ↦ 2)` (`n = 6`, `Δ = 3`) attains the two-case
     bounds associated with `\mathcal{K}_6^3` despite not belonging to `\mathcal{K}_6^3`
     (`erratum_non_strict_convex_attains_outside_classK`).
2. **Non-negative vs. positive attached path vertex counts in `\mathcal{H}_n^\Delta` (Section 4,
   lines 778–780)**:
   - Allowing `m_1, ..., m_{\Delta - 2} ≥ 0` with `k + ∑ m_j = n` admits `k = 3`, `m = ![2, 0]`
     for `n = 5`, `Δ = 4`, producing a unicyclic graph on `5` vertices whose maximum degree is
     `3 ≠ 4` (`erratum_zero_path_length_maxDegree_ne`).

## Main declarations

* `Papers.arxiv_2103_07705.erratum_non_strict_convex_attains_outside_classH`
* `Papers.arxiv_2103_07705.erratum_non_strict_convex_attains_outside_classK`
* `Papers.arxiv_2103_07705.erratum_zero_path_length_maxDegree_ne`

## Source correspondence

Corresponds to `README.md#formalization-notes` and Section 4 (`arXiv:2103.07705v1`,
lines 778–916).

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2103_07705

/-- Counterexample showing that for non-strictly convex/concave functions `f(t) = t` and
`g(t) = 1` on `[1, ∞)`, a unicyclic graph with `n = 6 ≥ 4` vertices and maximum degree `Δ = 3 ≥ 3`
attains both the additive bound `f(Δ) + (n - Δ + 1) f(2) + (Δ - 2) f(1)` and the multiplicative
bound `g(Δ) g(2)^{n - Δ + 1} g(1)^{Δ - 2}` without belonging to `\mathcal{H}_6^3`. -/
theorem erratum_non_strict_convex_attains_outside_classH :
    ConvexOn ℝ (Set.Ici (1 : ℝ)) id ∧
    ConcaveOn ℝ (Set.Ici (1 : ℝ)) id ∧
    (∀ t ∈ Set.Ici (1 : ℝ), 0 < (fun _ : ℝ ↦ (1 : ℝ)) t) ∧
    ConvexOn ℝ (Set.Ici (1 : ℝ)) (Real.log ∘ fun _ : ℝ ↦ (1 : ℝ)) ∧
    ConcaveOn ℝ (Set.Ici (1 : ℝ)) (Real.log ∘ fun _ : ℝ ↦ (1 : ℝ)) ∧
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsUnicyclic ∧ Fintype.card V = 6 ∧ G.maxDegree = 3 ∧
      addVertexIndex G id = (3 : ℝ) + ((6 : ℝ) - 3 + 1) * (2 : ℝ) + (3 - 2) * (1 : ℝ) ∧
      mulVertexIndex G (fun _ ↦ 1) = (1 : ℝ) * (1 : ℝ) ^ (6 - 3 + 1) * (1 : ℝ) ^ (3 - 2) ∧
      ¬InClassH G 3 := by
  have hlog0 : (Real.log ∘ fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by ext; simp
  have hU63 : (graphK 6 3).IsUnicyclic :=
    graphK_isUnicyclic (n := 6) (Δ := 3) (by omega) (by omega) (by omega)
  have hc63 : Fintype.card (GraphKVertex 6 3) = 6 :=
    card_graphK (n := 6) (Δ := 3) (by omega) (by omega) (by omega)
  have hm63 : (graphK 6 3).maxDegree = 3 :=
    graphK_maxDegree (n := 6) (Δ := 3) (by omega) (by omega) (by omega)
  refine ⟨convexOn_id (convex_Ici 1), concaveOn_id (convex_Ici 1), fun _ _ ↦ one_pos,
    by rw [hlog0]; exact convexOn_const 0 (convex_Ici 1),
    by rw [hlog0]; exact concaveOn_const 0 (convex_Ici 1),
    GraphKVertex 6 3, inferInstance, graphK 6 3, inferInstance, hU63, hc63, hm63, ?_, ?_, ?_⟩
  · rw [addVertexIndex_eq_sum]
    have hsum := IsUnicyclic.sum_degree_eq hU63
    rw [hc63] at hsum
    have hsumR : ∑ u : GraphKVertex 6 3, ((graphK 6 3).degree u : ℝ) = 12 := by
      exact_mod_cast hsum
    dsimp only [id_eq]
    linarith
  · rw [mulVertexIndex_def]
    simp
  · intro hH
    have hseq1 := hH.sortedDegSeq_eq (by rw [hc63]; omega) (by omega)
    have hseq2 := sortedDegSeq_graphK (n := 6) (Δ := 3) (by omega) (by omega) (by omega)
    rw [hseq2] at hseq1
    have h1 := congrFun hseq1 ⟨1, by rw [hc63]; omega⟩
    dsimp only [Function.comp_apply, Fin.cast] at h1
    rw [ySeq_def, ySeqNat_def, zSeq_def, zSeqNat_def] at h1
    have h1Nat := Nat.cast_injective h1
    dsimp only at h1Nat
    simp [hc63] at h1Nat

/-- Counterexample showing that for non-strictly convex/concave functions `f(t) = t` and
`g(t) = 1` on `[1, ∞)`, a unicyclic graph with `n = 6 ≥ 4` vertices and maximum degree `Δ = 3 ≥ 3`
(`q = ⌊6 / 2⌋ = 3 > 1`, `6 ≠ 2·3 - 2`) attains both two-case bounds associated with
`\mathcal{K}_6^3` without belonging to `\mathcal{K}_6^3`. -/
theorem erratum_non_strict_convex_attains_outside_classK :
    ConvexOn ℝ (Set.Ici (1 : ℝ)) id ∧
    ConcaveOn ℝ (Set.Ici (1 : ℝ)) id ∧
    (∀ t ∈ Set.Ici (1 : ℝ), 0 < (fun _ : ℝ ↦ (1 : ℝ)) t) ∧
    ConvexOn ℝ (Set.Ici (1 : ℝ)) (Real.log ∘ fun _ : ℝ ↦ (1 : ℝ)) ∧
    ConcaveOn ℝ (Set.Ici (1 : ℝ)) (Real.log ∘ fun _ : ℝ ↦ (1 : ℝ)) ∧
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.IsUnicyclic ∧ Fintype.card V = 6 ∧ G.maxDegree = 3 ∧
      1 < Fintype.card V / (G.maxDegree - 1) ∧ Fintype.card V ≠ 2 * G.maxDegree - 2 ∧
      addVertexIndex G id =
        (3 : ℝ) * (3 : ℝ) + ((6 : ℝ) - 3 * (3 - 1) + 1) + ((6 : ℝ) - 3 - 1) * (1 : ℝ) ∧
      mulVertexIndex G (fun _ ↦ 1) =
        (1 : ℝ) ^ 3 * (1 : ℝ) * (1 : ℝ) ^ (6 - 3 - 1) ∧
      ¬InClassK G 3 := by
  have hlog0 : (Real.log ∘ fun _ : ℝ ↦ (1 : ℝ)) = fun _ ↦ 0 := by ext; simp
  let m : Fin (3 - 2) → ℕ := fun _ ↦ 2
  have hm : ∀ j, 1 ≤ m j := fun _ ↦ by dsimp [m]; omega
  have hcard : Fintype.card (CycleAttachedPathVertex 4 (3 - 2) m) = 6 := by
    rw [card_cycleAttachedPathVertex]
    simp [m]
  have hU : (cycleWithAttachedPaths 4 m).IsUnicyclic :=
    cycleWithAttachedPaths_isUnicyclic (by omega) hm
  have hH : InClassH (cycleWithAttachedPaths 4 m) 3 :=
    ⟨4, m, by omega, by omega, hm, by simp [m], ⟨SimpleGraph.Iso.refl⟩⟩
  have hmax : (cycleWithAttachedPaths 4 m).maxDegree = 3 := hH.maxDegree_eq (by omega) (by omega)
  refine ⟨convexOn_id (convex_Ici 1), concaveOn_id (convex_Ici 1), fun _ _ ↦ one_pos,
    by rw [hlog0]; exact convexOn_const 0 (convex_Ici 1),
    by rw [hlog0]; exact concaveOn_const 0 (convex_Ici 1),
    CycleAttachedPathVertex 4 (3 - 2) m, inferInstance, cycleWithAttachedPaths 4 m,
    inferInstance, hU, hcard, hmax, by rw [hcard, hmax]; omega, by rw [hcard, hmax]; omega,
    ?_, ?_, ?_⟩
  · rw [addVertexIndex_eq_sum]
    have hsum := IsUnicyclic.sum_degree_eq hU
    rw [hcard] at hsum
    have hsumR : ∑ u : CycleAttachedPathVertex 4 (3 - 2) m,
        ((cycleWithAttachedPaths 4 m).degree u : ℝ) = 12 := by
      exact_mod_cast hsum
    dsimp only [id_eq]
    linarith
  · rw [mulVertexIndex_def]
    simp
  · intro hK
    have hseq1 := hH.sortedDegSeq_eq (by rw [hcard]; omega) (by omega)
    have hseq2 := hK.2
    rw [hseq2] at hseq1
    have h1 := congrFun hseq1 ⟨1, by rw [hcard]; omega⟩
    rw [ySeq_def, ySeqNat_def, zSeq_def, zSeqNat_def] at h1
    have h1Nat := Nat.cast_injective h1
    dsimp only at h1Nat
    simp [hcard] at h1Nat

/-- Counterexample showing that for `n = 5` and `Δ = 4` (`Δ - 2 = 2`), choosing cycle length
`k = 3` (`3 ≤ k ≤ n - Δ + 2`) and nonnegative attached path vertex counts `m = ![2, 0]` (`m_j ≥ 0`,
`k + m_0 + m_1 = 5`) produces a unicyclic graph on `5` vertices whose maximum degree is `3 ≠ 4`. -/
theorem erratum_zero_path_length_maxDegree_ne :
    let m : Fin 2 → ℕ := ![2, 0]
    let G := cycleWithAttachedPaths 3 m
    Fintype.card (CycleAttachedPathVertex 3 2 m) = 5 ∧
    3 ≤ 5 - 4 + 2 ∧
    (∀ j, 0 ≤ m j) ∧
    3 + ∑ j, m j = 5 ∧
    G.IsUnicyclic ∧
    G.maxDegree = 3 ∧
    G.maxDegree ≠ 4 := by
  dsimp only
  have hcard : Fintype.card (CycleAttachedPathVertex 3 2 ![2, 0]) = 5 := by
    rw [card_cycleAttachedPathVertex, Fin.sum_univ_two]; norm_num
  have hsum : 3 + ∑ j : Fin 2, (![2, 0] : Fin 2 → ℕ) j = 5 := by
    rw [Fin.sum_univ_two]; norm_num
  have hdeg : ∀ v : CycleAttachedPathVertex 3 2 ![2, 0],
      (cycleWithAttachedPaths 3 ![2, 0]).degree v ≤ 3 := by
    rintro (u | ⟨j, t⟩)
    · fin_cases u <;> decide
    · fin_cases j
      · fin_cases t <;> decide
      · exact Fin.elim0 t
  have hmax_le : (cycleWithAttachedPaths 3 ![2, 0]).maxDegree ≤ 3 :=
    (cycleWithAttachedPaths 3 ![2, 0]).maxDegree_le_of_forall_degree_le 3 hdeg
  have hdeg0 : (cycleWithAttachedPaths 3 ![2, 0]).degree (Sum.inl ⟨0, by omega⟩) = 3 := by decide
  have hmax_ge : 3 ≤ (cycleWithAttachedPaths 3 ![2, 0]).maxDegree := by
    have h := (cycleWithAttachedPaths 3 ![2, 0]).degree_le_maxDegree (Sum.inl ⟨0, by omega⟩)
    rw [hdeg0] at h; exact h
  have hU : (cycleWithAttachedPaths 3 ![2, 0]).IsUnicyclic := by
    have hm1 : ∀ j : Fin 1, 1 ≤ (fun _ : Fin 1 ↦ 2) j := fun _ ↦ by norm_num
    have hiso : cycleWithAttachedPaths 3 ![2, 0] ≃g
        cycleWithAttachedPaths 3 (fun _ : Fin 1 ↦ 2) :=
      { toEquiv :=
          { toFun
              | Sum.inl u => Sum.inl u
              | Sum.inr ⟨j, t⟩ =>
                match j with
                | ⟨0, _⟩ => Sum.inr ⟨0, Fin.cast rfl t⟩
                | ⟨1, _⟩ => Fin.elim0 t
            invFun
              | Sum.inl u => Sum.inl u
              | Sum.inr ⟨_, t⟩ => Sum.inr ⟨0, Fin.cast rfl t⟩
            left_inv := by
              rintro (u | ⟨j, t⟩)
              · rfl
              · fin_cases j
                · rfl
                · exact Fin.elim0 t
            right_inv := by
              rintro (u | ⟨j, t⟩)
              · rfl
              · fin_cases j; rfl }
        map_rel_iff' := by
          rintro (u₁ | ⟨j₁, t₁⟩) (u₂ | ⟨j₂, t₂⟩)
          · rfl
          · fin_cases j₂
            · rfl
            · exact Fin.elim0 t₂
          · fin_cases j₁
            · rfl
            · exact Fin.elim0 t₁
          · fin_cases j₁ <;> fin_cases j₂
            · fin_cases t₁ <;> fin_cases t₂ <;> decide
            · exact Fin.elim0 t₂
            · exact Fin.elim0 t₁
            · exact Fin.elim0 t₁ }
    exact (SimpleGraph.Iso.isUnicyclic_iff hiso).mpr
      (cycleWithAttachedPaths_isUnicyclic (by omega) hm1)
  exact ⟨hcard, by omega, fun _ ↦ Nat.zero_le _, hsum, hU, by omega, by omega⟩

end Papers.arxiv_2103_07705
