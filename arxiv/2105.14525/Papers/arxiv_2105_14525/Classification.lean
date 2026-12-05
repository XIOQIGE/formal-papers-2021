module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Braun, Dean Crnković, Maarten De
   Boeck, Vedrana Mikulić Crnković, Andrea Švob, "q-analogs of strongly regular graphs",
   arXiv:2105.14525, https://arxiv.org/abs/2105.14525, DOI:
   https://doi.org/10.1016/j.laa.2023.11.001. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14525.ExamplesAndDesigns
public import Papers.arxiv_2105_14525.NonexistenceFive
public import Papers.arxiv_2105_14525.ParameterClassification

/-!
# Classification of Strongly Regular $q$-ary Graphs (`arXiv:2105.14525`, Section 4)

This module proves the main classification theorem (``) of Braun, Crnković,
De Boeck, Mikulić Crnković, and Švob, *q-analogs of strongly regular graphs* (`arXiv:2105.14525`),
completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Combining the three-family parameter analysis (`srg_numbers`, ``), the
symplectic polarity characterization (`eq_ofSymplecticForm_of_isSRGWith`, ``),
and the nonexistence of `SRG(5, 2, q - 1, 1; q)` (`not_isSRGWith_five_two`, ``),
every strongly regular $q$-ary graph `E` on a nonzero finite-dimensional vector space `W` over `F`
is either:
1. the disjoint union of `(q ^ v - 1) / (q ^ (k + 1) - 1)` complete $q$-ary graphs on the
   elements of a `k`-spread of `ℙ F W` (a `(k + 1)`-subspace spread of `W`), or
2. the $q$-ary graph of totally isotropic vector planes of a nondegenerate alternating bilinear
   form on `W` (with `v = dim W` even and `4 ≤ v`).

## Main declarations

- `classification_qSRG`: main classification theorem (``).
- `exists_both_classification_families_fin4_zmod2`: joint non-redundancy witness on
  `Fin 4 → ZMod 2` realizing both branches of the classification theorem.
-/

public section

namespace Papers.arxiv_2105_14525

section MainClassification

variable {F W : Type*} [Field F] [Fintype F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]

/-- **Main Classification Theorem (``)**: every strongly regular `q`-ary
graph `E ∈ SRG(v, k, l, μ; q)` on a nonzero finite-dimensional vector space `W` (`0 < v`) is
either the disjoint union of `(q ^ v - 1) / (q ^ (k + 1) - 1)` complete `q`-ary graphs on the
elements of a `k`-spread of `ℙ F W` (`(k + 1)`-subspace spread of `W`), or the `q`-ary graph of
totally isotropic planes of a nondegenerate alternating bilinear form on `W` (`v` even, `4 ≤ v`). -/
theorem classification_qSRG {E : QGraph F W} {v k l μ : ℕ}
    (h : E.IsSRGWith v k l μ) (hv : 0 < v) :
    (∃ S : Set (Submodule F W),
      Projectivization.IsSpread (k + 1) S ∧
      S.ncard * (Fintype.card F ^ (k + 1) - 1) = Fintype.card F ^ v - 1 ∧
      E = QGraph.ofSpread S) ∨
    (Even v ∧ 4 ≤ v ∧ k = v - 2 ∧
      l + 2 = μ ∧ μ = qBinom (Fintype.card F) (v - 2) 1 ∧
      ∃ B : LinearMap.BilinForm F W, B.IsAlt ∧ B.Nondegenerate ∧
        E = QGraph.ofSymplecticForm B) := by
  rcases srg_numbers h hv with hSpread | ⟨hv_sub, hk2, hlμ, hμ_div⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact Or.inl hSpread
  · have hv_eq : v = k + 2 := by omega
    have hl_eq : l = μ - 2 := by omega
    have hμ2 : 2 ≤ μ := by omega
    have h' : E.IsSRGWith (k + 2) k (μ - 2) μ := by
      simpa only [hv_eq, hl_eq] using h
    obtain ⟨heven, hk4, B, hAlt, hNd, hE⟩ :=
      eq_ofSymplecticForm_of_isSRGWith h' hμ2 hμ_div
    have hμ_qb : μ = qBinom (Fintype.card F) (v - 2) 1 := by
      rw [hv_sub, hμ_div, ← qBinom_card_one_right_eq_div]
    exact Or.inr ⟨hv_eq ▸ heven, hv_eq ▸ hk4, hv_sub.symm, hlμ, hμ_qb, B, hAlt, hNd, hE⟩
  · exact (not_isSRGWith_five_two E h).elim

/-- **Non-redundancy witness for ``**: on `Fin 4 → ZMod 2`, both families in
`classification_qSRG` genuinely occur—a `1`-spread (`2`-subspace spread) yielding
`SRG(4, 1, 1, 0; 2)` and a nondegenerate alternating form yielding `SRG(4, 2, 1, 3; 2)`. -/
theorem exists_both_classification_families_fin4_zmod2 :
    (∃ E₁ : QGraph (ZMod 2) (Fin 4 → ZMod 2),
      E₁.IsSRGWith 4 1 1 0 ∧
      ∃ S : Set (Submodule (ZMod 2) (Fin 4 → ZMod 2)),
        Projectivization.IsSpread 2 S ∧
        S.ncard * (Fintype.card (ZMod 2) ^ 2 - 1) = Fintype.card (ZMod 2) ^ 4 - 1 ∧
        E₁ = QGraph.ofSpread S) ∧
    (∃ E₂ : QGraph (ZMod 2) (Fin 4 → ZMod 2),
      E₂.IsSRGWith 4 2 1 3 ∧
      ∃ B : LinearMap.BilinForm (ZMod 2) (Fin 4 → ZMod 2),
        B.IsAlt ∧ B.Nondegenerate ∧ E₂ = QGraph.ofSymplecticForm B) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨S, hS, hcard, -, hSRG⟩ := exists_spread_isSRGWith_fin4_zmod2
    refine ⟨QGraph.ofSpread S, hSRG, S, hS, ?_, rfl⟩
    rw [hcard, ZMod.card 2]; decide
  · obtain ⟨hsrg, -, -, -, -⟩ := symplectic_fin4_zmod2_isSRGWith_and_design
    refine ⟨QGraph.ofSymplecticForm (LinearMap.BilinForm.symplecticFinFour (ZMod 2)),
      hsrg, LinearMap.BilinForm.symplecticFinFour (ZMod 2),
      LinearMap.BilinForm.isAlt_symplecticFinFour (ZMod 2),
      LinearMap.BilinForm.nondegenerate_symplecticFinFour (ZMod 2), rfl⟩

end MainClassification

end Papers.arxiv_2105_14525
