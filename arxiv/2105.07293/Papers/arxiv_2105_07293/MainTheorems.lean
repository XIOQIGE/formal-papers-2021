module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dujella, Gökhan Soydan, "On elliptic
   curves induced by rational Diophantine quadruples", arXiv:2105.07293 (v1),
   https://arxiv.org/abs/2105.07293, DOI: https://doi.org/10.3792/pjaa.98.001. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07293.Quadruple
public import Papers.arxiv_2105_07293.TorsionZ2Z2
public import Papers.arxiv_2105_07293.TorsionZ2Z4
public import Papers.arxiv_2105_07293.TorsionZ2Z6
public import Papers.arxiv_2105_07293.TorsionZ2Z8

/-!
# Main Torsion Theorems for Induced Elliptic Curves (`arXiv:2105.07293v1`)

This module packages the two main torsion theorems of Andrej Dujella and Gökhan Soydan,
*"On elliptic curves induced by rational Diophantine quadruples"* (`arXiv:2105.07293v1`,
Abstract and Section 1): the complete Mazur torsion classification and the infinite existence of
rational Diophantine quadruples realizing each admissible torsion group.

## Main results

* `Papers.arxiv_2105_07293.main_theorem_torsion_classification`: for every rational Diophantine
  quadruple `(a, b, c, d)`, the rational torsion subgroup of `inducedCurve a b c d` is isomorphic
  to `ℤ/2ℤ × ℤ/kℤ` for some `k ∈ {2, 4, 6, 8}`.
* `Papers.arxiv_2105_07293.main_theorem_infinite_quadruples_torsion`: for each
  `k ∈ {2, 4, 6, 8}`, there exist infinitely many rational Diophantine quadruples
  `{a, b, c, d} : Finset ℚ` whose induced elliptic curve has rational torsion subgroup isomorphic
  to `ℤ/2ℤ × ℤ/kℤ`.

## References

* Andrej Dujella and Gökhan Soydan, *"On elliptic curves induced by rational Diophantine
  quadruples"*, *Proc. Japan Acad. Ser. A Math. Sci.* **98** (2022), no. 1, 1–6,
  DOI `10.3792/pjaa.98.001`, `arXiv:2105.07293v1`.
-/

public section

namespace Papers.arxiv_2105_07293

/-- **Torsion classification for induced elliptic curves**: for every rational Diophantine
quadruple `(a, b, c, d)`, the torsion subgroup of `inducedCurve a b c d` over `ℚ` is isomorphic
to `ℤ/2ℤ × ℤ/kℤ` for some `k ∈ {2, 4, 6, 8}` (`arXiv:2105.07293v1`, Section 1). -/
theorem main_theorem_torsion_classification {a b c d : ℚ}
    (h : IsRationalDiophantineQuadruple a b c d) :
    ∃ k ∈ ({2, 4, 6, 8} : Finset ℕ),
      Nonempty (AddCommGroup.torsion (inducedCurve a b c d).toAffine.Point ≃+ ZMod 2 × ZMod k) := by
  rw [isRationalDiophantineQuadruple_def] at h
  obtain ⟨_, _, _, _, hab, hac, had, hbc, hbd, hcd, _⟩ := h
  exact exists_k_mem_two_four_six_eight_torsion_addEquiv hab hac had hbc hbd hcd

/-- **Main theorem of `arXiv:2105.07293v1`**: for each `k ∈ {2, 4, 6, 8}`, there exist infinitely
many rational Diophantine quadruples `{a, b, c, d} : Finset ℚ` whose induced elliptic curve
`E : y^2 = x(x + (b - a)(d - c))(x + (c - a)(d - b))` has rational torsion subgroup isomorphic to
`ℤ/2ℤ × ℤ/kℤ`. -/
theorem main_theorem_infinite_quadruples_torsion :
    ∀ k ∈ ({2, 4, 6, 8} : Finset ℕ),
      Set.Infinite {S : Finset ℚ | ∃ a b c d : ℚ,
        S = quadrupleFinset a b c d ∧ IsRationalDiophantineQuadruple a b c d ∧
        Nonempty (AddCommGroup.torsion
          (inducedCurve a b c d).toAffine.Point ≃+ ZMod 2 × ZMod k)} := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact infinite_quadrupleFinset_torsion_z2_prod_z2
  · exact infinite_quadrupleFinset_torsion_z2_prod_z4
  · exact infinite_quadrupleFinset_torsion_z2_prod_z6
  · exact infinite_quadrupleFinset_torsion_z2_prod_z8

end Papers.arxiv_2105_07293

end
