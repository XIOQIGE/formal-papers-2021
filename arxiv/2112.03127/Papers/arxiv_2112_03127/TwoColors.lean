module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Balaji, Andrew Lott, Alex Rice,
   "Schur's theorem in integer lattices", arXiv:2112.03127, https://arxiv.org/abs/2112.03127,
   DOI: https://doi.org/10.2140/involve.2022.15.857. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_03127.MainTheorem
public import Papers.arxiv_2112_03127.SatEncoding

/-!
# Planar CNF Benchmarks and Two-Color Exact Evaluation `S^*_2(2, 3) = 7`

This module formalizes concrete planar CNF satisfiability and unsatisfiability witnesses and the
exact two-color planar modified Schur number `S^*_2(2, 3) = 7` from Section 4 of Vishal Balaji,
Andrew Lott, and Alex Rice, *Schur's Theorem in Integer Lattices*
(`SchurLatticeREVISED2.tex`):

1. **Planar `[2]^2` and `[3]^2` CNF witnesses**: `nondegenSchurFinset_two_two_three_two_eq_empty`
   and `eval_schurLatticeCNF_two_two_two_three_two` verify that `[2]^2` contains no
   `2`-nondegenerate Schur triples, `forall_eval_schurLatticeCNF_two_two_one_three_three` exhibits
   unsatisfiability on `[3]^2` with `1` color, and
   `exists_eval_schurLatticeCNF_two_two_three_three_three` exhibits joint non-vacuity on `[3]^2`
   with `3` colors.
2. **Two-color lower bound `S^*_2(2, 3) ≥ 7` via Figure 1 on `[6]^2`**: `fig1Coloring` colors
   `(x, y) ∈ [6]^2` by `0` when `5 ≤ x + y ≤ 9` and `1` otherwise. Linear coordinate-sum bounds
   and collinearity of extremal corner pairs prove that `[6]^2` admits no monochromatic
   `2`-nondegenerate Schur triple under `fig1Coloring`.
3. **Two-color upper bound `S^*_2(2, 3) ≤ 7` and exact evaluation `S^*_2(2, 3) = 7`**: palette
   symmetry reduces an arbitrary `2`-coloring of `[7]^2` to `Δ(1, 1) = 0`, from which a three-branch
   forced-color case split of 21 nondegenerate Schur steps refutes the absence of monochromatic
   `2`-nondegenerate Schur triples, yielding `maxModifiedSchurNumber_two_two_three`.

## Main declarations

- `nondegenSchurFinset_two_two_three_two_eq_empty`,
  `eval_schurLatticeCNF_two_two_two_three_two`,
  `nondegenSchurFinset_two_two_three_three_nonempty`,
  `forall_eval_schurLatticeCNF_two_two_one_three_three`,
  `exists_eval_schurLatticeCNF_two_two_three_three_three`: concrete planar `[2]^2` and `[3]^2`
  satisfiable and unsatisfiable CNF benchmark witnesses.
- `fig1Coloring`, `fig1Coloring_def`, `fig1Coloring_apply`,
  `not_hasMonoNondegenSchur_fig1Coloring`, `not_isLatticeSchurRamsey_two_two_two_three_six`,
  `seven_le_maxModifiedSchurNumber_two_two_three`: algebraic `2`-coloring of `[6]^2` free of
  nondegenerate Schur triples and lower bound `7 ≤ S^*_2(2, 3)`.
- `hasMonoNondegenSchur_two_three_seven`, `isLatticeSchurRamsey_two_two_two_three_seven`,
  `maxModifiedSchurNumber_two_two_three_le_seven`, `maxModifiedSchurNumber_two_two_three`:
  monochromatic forcing on `[7]^2` and exact value `S^*_2(2, 3) = 7`.

## Source correspondence

Corresponds to `SchurLatticeREVISED2.tex`:
- Section 4, CNF encoding `\eqref{iffexp}` benchmarks (lines 181–183):
  `eval_schurLatticeCNF_two_two_two_three_two`,
  `forall_eval_schurLatticeCNF_two_two_one_three_three`,
  `exists_eval_schurLatticeCNF_two_two_three_three_three`.
- Section 4, computational evaluation `S^*_2(2, 3) = 7` (line 202) and Figure 1
  (`6by6counterexample.png`, lines 210–214): `fig1Coloring`,
  `not_hasMonoNondegenSchur_fig1Coloring`, `not_isLatticeSchurRamsey_two_two_two_three_six`,
  `seven_le_maxModifiedSchurNumber_two_two_three`, `hasMonoNondegenSchur_two_three_seven`,
  `isLatticeSchurRamsey_two_two_two_three_seven`, `maxModifiedSchurNumber_two_two_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_03127

/-! ### 1. Concrete Planar Intended-Domain CNF Benchmark Witnesses -/

section PlanarBenchmarks

/-- The `[2]^2` box contains zero `2`-nondegenerate Schur triples (`x + y = z` in `{1, 2}^2` forces
`x = y = (1, 1)` and `z = (2, 2)`, which is linearly dependent). -/
theorem nondegenSchurFinset_two_two_three_two_eq_empty :
    nondegenSchurFinset 2 2 3 2 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_nondegenSchurFinset_iff, isNondegenSchur_two_two_three_iff] at hp
  obtain ⟨hsum, hdet⟩ := hp
  have h00 := mem_latticeBox_iff.mp (p 0).2 0
  have h01 := mem_latticeBox_iff.mp (p 0).2 1
  have h10 := mem_latticeBox_iff.mp (p 1).2 0
  have h11 := mem_latticeBox_iff.mp (p 1).2 1
  have h20 := mem_latticeBox_iff.mp (p 2).2 0
  have h21 := mem_latticeBox_iff.mp (p 2).2 1
  have hs0 : (p 0).1 0 + (p 1).1 0 = (p 2).1 0 := congrFun hsum 0
  have hs1 : (p 0).1 1 + (p 1).1 1 = (p 2).1 1 := congrFun hsum 1
  have hx0 : (p 0).1 0 = 1 := by omega
  have hy0 : (p 1).1 0 = 1 := by omega
  have hx1 : (p 0).1 1 = 1 := by omega
  have hy1 : (p 1).1 1 = 1 := by omega
  exact hdet (by rw [hx0, hy1, hx1, hy0])

/-- **Positive satisfiable planar witness on `[2]^2`**: for every `2`-coloring
`Δ : latticeBox 2 2 → Fin 2`, `(schurLatticeCNF 2 2 2 3 2).eval` maps `schurColoringValuation Δ` to
`true`. -/
theorem eval_schurLatticeCNF_two_two_two_three_two (Δ : latticeBox 2 2 → Fin 2) :
    (schurLatticeCNF 2 2 2 3 2).eval (schurColoringValuation Δ) = true := by
  rw [eval_schurLatticeCNF_schurColoringValuation_iff (by decide) Δ,
    hasMonoNondegenSchur_iff_exists_mem_nondegenSchurFinset,
    nondegenSchurFinset_two_two_three_two_eq_empty]
  simp

/-- The `[3]^2` box admits a genuine `2`-nondegenerate Schur triple `(1, 2) + (2, 1) = (3, 3)`. -/
theorem nondegenSchurFinset_two_two_three_three_nonempty :
    (nondegenSchurFinset 2 2 3 3).Nonempty := by
  let p₀ : latticeBox 2 3 := ⟨![1, 2], mem_latticeBox_iff.mpr fun m ↦ by fin_cases m <;> decide⟩
  let p₁ : latticeBox 2 3 := ⟨![2, 1], mem_latticeBox_iff.mpr fun m ↦ by fin_cases m <;> decide⟩
  let p₂ : latticeBox 2 3 := ⟨![3, 3], mem_latticeBox_iff.mpr fun m ↦ by fin_cases m <;> decide⟩
  refine ⟨![p₀, p₁, p₂], mem_nondegenSchurFinset_iff.mpr ?_⟩
  rw [isNondegenSchur_two_two_three_iff]
  refine ⟨funext fun m ↦ ?_, ?_⟩
  · fin_cases m <;> decide
  · decide

/-- **Negative unsatisfiable planar witness on `[3]^2` with `1` color**: every Boolean assignment
evaluates `schurLatticeCNF 2 2 1 3 3` to `false` because `(1, 2) + (2, 1) = (3, 3)` is forced to be
monochromatic. -/
theorem forall_eval_schurLatticeCNF_two_two_one_three_three :
    ∀ φ : latticeBox 2 3 × Fin (1 - 1) → Bool,
      (schurLatticeCNF 2 2 1 3 3).eval φ = false := by
  rw [forall_eval_schurLatticeCNF_eq_false_iff (by decide) (by decide), isLatticeSchurRamsey_iff]
  refine ⟨by decide, fun Δ ↦ ?_⟩
  rw [hasMonoNondegenSchur_iff_exists_mem_nondegenSchurFinset]
  obtain ⟨p, hp⟩ := nondegenSchurFinset_two_two_three_three_nonempty
  exact ⟨p, hp, 0, fun l ↦ Subsingleton.elim (Δ (p l)) 0⟩

/-- **Joint non-vacuity planar witness on `[3]^2` with `3` colors**: at `d = 2, j = 2, r = 3,
k = 3, N = 3`, both `atMostOneColorCNF 2 3 3` and `nondegenSchurFinset 2 2 3 3` are nonempty, yet
the coordinate-sum `3`-coloring `p ↦ 0` if `p_0 + p_1 ≤ 3` else `1` satisfies
`schurLatticeCNF 2 2 3 3 3`. -/
theorem exists_eval_schurLatticeCNF_two_two_three_three_three :
    (∃ c, c ∈ atMostOneColorCNF 2 3 3) ∧
      (nondegenSchurFinset 2 2 3 3).Nonempty ∧
      ∃ Δ : latticeBox 2 3 → Fin 3,
        (schurLatticeCNF 2 2 3 3 3).eval (schurColoringValuation Δ) = true := by
  have hatMost : ∃ c, c ∈ atMostOneColorCNF 2 3 3 := by
    obtain ⟨p₀, hp₀⟩ := latticeBox_nonempty_of_pos (d := 2) (N := 3) (by decide)
    exact ⟨Std.Sat.CNF.Clause.ofLiterals [((⟨p₀, hp₀⟩, 0), false), ((⟨p₀, hp₀⟩, 1), false)],
      mem_atMostOneColorCNF_iff.mpr ⟨⟨p₀, hp₀⟩, 0, 1, by decide, rfl⟩⟩
  let Δ : latticeBox 2 3 → Fin 3 := fun p ↦ if p.1 0 + p.1 1 ≤ 3 then 0 else 1
  refine ⟨hatMost, nondegenSchurFinset_two_two_three_three_nonempty, Δ, ?_⟩
  rw [eval_schurLatticeCNF_schurColoringValuation_iff (by decide) Δ,
    hasMonoNondegenSchur_iff_exists_mem_nondegenSchurFinset]
  rintro ⟨p, hp, c, hc⟩
  rw [mem_nondegenSchurFinset_iff, isNondegenSchur_two_two_three_iff] at hp
  obtain ⟨hsum, -⟩ := hp
  have h00 := mem_latticeBox_iff.mp (p 0).2 0
  have h01 := mem_latticeBox_iff.mp (p 0).2 1
  have h10 := mem_latticeBox_iff.mp (p 1).2 0
  have h11 := mem_latticeBox_iff.mp (p 1).2 1
  have h20 := mem_latticeBox_iff.mp (p 2).2 0
  have h21 := mem_latticeBox_iff.mp (p 2).2 1
  have hs0 : (p 0).1 0 + (p 1).1 0 = (p 2).1 0 := congrFun hsum 0
  have hs1 : (p 0).1 1 + (p 1).1 1 = (p 2).1 1 := congrFun hsum 1
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  dsimp only [Δ] at hc0 hc1 hc2
  split_ifs at hc0 hc1 hc2 <;> omega

end PlanarBenchmarks

/-! ### 2. Exact Evaluation `S^*_2(2, 3) = 7` (`[6]^2` Counterexample and `[7]^2` Forcing) -/

section TwoColors

/-- Explicit `2`-coloring of `[6]^2` assigning color `0` to lattice points `(x, y)` with coordinate
sum `5 ≤ x + y ≤ 9` and color `1` otherwise. -/
def fig1Coloring (p : latticeBox 2 6) : Fin 2 :=
  if 5 ≤ p.1 0 + p.1 1 ∧ p.1 0 + p.1 1 ≤ 9 then 0 else 1

/-- Definitional unfolding of `fig1Coloring`. -/
lemma fig1Coloring_def :
    fig1Coloring = fun p : latticeBox 2 6 ↦
      if 5 ≤ p.1 0 + p.1 1 ∧ p.1 0 + p.1 1 ≤ 9 then 0 else 1 := by rfl

@[simp, grind =]
lemma fig1Coloring_apply (p : latticeBox 2 6) :
    fig1Coloring p = if 5 ≤ p.1 0 + p.1 1 ∧ p.1 0 + p.1 1 ≤ 9 then 0 else 1 := by rfl

/-- The `2`-coloring `fig1Coloring` on `[6]^2` admits no monochromatic `2`-nondegenerate Schur
triple. -/
theorem not_hasMonoNondegenSchur_fig1Coloring :
    ¬ HasMonoNondegenSchur 2 3 fig1Coloring := by
  rw [hasMonoNondegenSchur_iff]
  rintro ⟨x, hx, hnd, c, hc⟩
  rw [isNondegenSchur_two_two_three_iff] at hnd
  obtain ⟨hsum, hdet⟩ := hnd
  have hsum0 : x 0 0 + x 1 0 = x 2 0 := congrFun hsum 0
  have hsum1 : x 0 1 + x 1 1 = x 2 1 := congrFun hsum 1
  have ha0 := mem_latticeBox_iff.mp (hx 0) 0
  have ha1 := mem_latticeBox_iff.mp (hx 0) 1
  have hb0 := mem_latticeBox_iff.mp (hx 1) 0
  have hb1 := mem_latticeBox_iff.mp (hx 1) 1
  have hs0 := mem_latticeBox_iff.mp (hx 2) 0
  have hs1 := mem_latticeBox_iff.mp (hx 2) 1
  have hc0 := hc 0
  have hc1 := hc 1
  have hc2 := hc 2
  simp only [fig1Coloring_apply] at hc0 hc1 hc2
  fin_cases c
  · split_ifs at hc0 with h0
    swap; · exact absurd hc0 (by decide)
    split_ifs at hc1 with h1
    swap; · exact absurd hc1 (by decide)
    split_ifs at hc2 with h2
    swap; · exact absurd hc2 (by decide)
    omega
  · split_ifs at hc0 with h0
    · exact absurd hc0 (by decide)
    split_ifs at hc1 with h1
    · exact absurd hc1 (by decide)
    split_ifs at hc2 with h2
    · exact absurd hc2 (by decide)
    have hdiag :
        (x 0 0 = 5 ∧ x 0 1 = 5 ∧ x 1 0 = 1 ∧ x 1 1 = 1) ∨
        (x 0 0 = 1 ∧ x 0 1 = 1 ∧ x 1 0 = 5 ∧ x 1 1 = 5) ∨
        (x 0 0 = 1 ∧ x 0 1 = 1 ∧ x 1 0 = 1 ∧ x 1 1 = 1) := by omega
    rcases hdiag with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ <;>
      exact hdet (by rw [e1, e2, e3, e4])

/-- The planar box `[6]^2` does not force a monochromatic `2`-nondegenerate Schur triple under
`2`-colorings. -/
theorem not_isLatticeSchurRamsey_two_two_two_three_six :
    ¬ IsLatticeSchurRamsey 2 2 2 3 6 := by
  rw [isLatticeSchurRamsey_iff]
  rintro ⟨_, h⟩
  exact not_hasMonoNondegenSchur_fig1Coloring (h fig1Coloring)

/-- Sharp two-color planar lower bound `7 ≤ S^*_2(2, 3)`. -/
theorem seven_le_maxModifiedSchurNumber_two_two_three :
    7 ≤ maxModifiedSchurNumber 2 2 3 :=
  Nat.succ_le_of_lt
    ((lt_maxModifiedSchurNumber_iff (by decide) (by decide)).mpr
      not_isLatticeSchurRamsey_two_two_two_three_six)

private abbrev IsInBox7 (x y : ℤ) : Prop :=
  1 ≤ x ∧ x ≤ 7 ∧ 1 ≤ y ∧ y ≤ 7

private def boxPt7 (x y : ℤ) (h : IsInBox7 x y := by decide) : latticeBox 2 7 :=
  ⟨![x, y], mem_latticeBox_iff.mpr fun m ↦ by
    fin_cases m <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2]⟩

private lemma not_mono_triple7 {Δ : latticeBox 2 7 → Fin 2}
    (hno : ¬ HasMonoNondegenSchur 2 3 Δ)
    {a1 a2 b1 b2 s1 s2 : ℤ} {c : Fin 2}
    {ha : IsInBox7 a1 a2} {hb : IsInBox7 b1 b2} {hs : IsInBox7 s1 s2}
    (hp : Δ (boxPt7 a1 a2 ha) = c)
    (hq : Δ (boxPt7 b1 b2 hb) = c)
    (hr : Δ (boxPt7 s1 s2 hs) = c)
    (htri : a1 + b1 = s1 ∧ a2 + b2 = s2 ∧ a1 * b2 ≠ a2 * b1 := by decide) : False := by
  apply hno
  rw [hasMonoNondegenSchur_iff]
  let p := boxPt7 a1 a2 ha
  let q := boxPt7 b1 b2 hb
  let r := boxPt7 s1 s2 hs
  let x : Fin 3 → Fin 2 → ℤ := ![p.1, q.1, r.1]
  have hx : ∀ i : Fin 3, x i ∈ latticeBox 2 7 := by
    intro i; fin_cases i <;> dsimp [x]
    exacts [p.2, q.2, r.2]
  refine ⟨x, hx, ?_, c, fun i ↦ ?_⟩
  · rw [isNondegenSchur_two_two_three_iff]
    refine ⟨?_, ?_⟩
    · ext m; fin_cases m <;> simp [x, p, q, r, boxPt7, htri.1, htri.2.1]
    · simpa [x, p, q, r, boxPt7] using htri.2.2
  · fin_cases i <;> dsimp [x]
    exacts [hp, hq, hr]

private lemma fin2_eq_of_ne_ne {x c d : Fin 2} (hxc : x ≠ c) (hdc : d ≠ c) : x = d := by
  omega

private lemma forced_sum {Δ : latticeBox 2 7 → Fin 2}
    (hno : ¬ HasMonoNondegenSchur 2 3 Δ)
    {a1 a2 b1 b2 : ℤ} {c : Fin 2} (s1 s2 : ℤ) (d : Fin 2)
    {ha : IsInBox7 a1 a2} {hb : IsInBox7 b1 b2}
    (hp : Δ (boxPt7 a1 a2 ha) = c) (hq : Δ (boxPt7 b1 b2 hb) = c)
    (hs : IsInBox7 s1 s2 := by decide)
    (htri : a1 + b1 = s1 ∧ a2 + b2 = s2 ∧ a1 * b2 ≠ a2 * b1 := by decide)
    (hd : d ≠ c := by decide) :
    Δ (boxPt7 s1 s2 hs) = d :=
  fin2_eq_of_ne_ne (fun hr ↦ not_mono_triple7 hno hp hq hr htri) hd

private lemma forced_right {Δ : latticeBox 2 7 → Fin 2}
    (hno : ¬ HasMonoNondegenSchur 2 3 Δ)
    {a1 a2 s1 s2 : ℤ} {c : Fin 2} (b1 b2 : ℤ) (d : Fin 2)
    {ha : IsInBox7 a1 a2} {hs : IsInBox7 s1 s2}
    (hp : Δ (boxPt7 a1 a2 ha) = c) (hr : Δ (boxPt7 s1 s2 hs) = c)
    (hb : IsInBox7 b1 b2 := by decide)
    (htri : a1 + b1 = s1 ∧ a2 + b2 = s2 ∧ a1 * b2 ≠ a2 * b1 := by decide)
    (hd : d ≠ c := by decide) :
    Δ (boxPt7 b1 b2 hb) = d :=
  fin2_eq_of_ne_ne (fun hq ↦ not_mono_triple7 hno hp hq hr htri) hd

private lemma forced_left {Δ : latticeBox 2 7 → Fin 2}
    (hno : ¬ HasMonoNondegenSchur 2 3 Δ)
    {b1 b2 s1 s2 : ℤ} {c : Fin 2} (a1 a2 : ℤ) (d : Fin 2)
    {hb : IsInBox7 b1 b2} {hs : IsInBox7 s1 s2}
    (hq : Δ (boxPt7 b1 b2 hb) = c) (hr : Δ (boxPt7 s1 s2 hs) = c)
    (ha : IsInBox7 a1 a2 := by decide)
    (htri : a1 + b1 = s1 ∧ a2 + b2 = s2 ∧ a1 * b2 ≠ a2 * b1 := by decide)
    (hd : d ≠ c := by decide) :
    Δ (boxPt7 a1 a2 ha) = d :=
  fin2_eq_of_ne_ne (fun hp ↦ not_mono_triple7 hno hp hq hr htri) hd

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

private lemma hasMonoNondegenSchur_two_three_seven_of_zero
    {Δ : latticeBox 2 7 → Fin 2} (h11 : Δ (boxPt7 1 1) = 0) :
    HasMonoNondegenSchur 2 3 Δ := by
  by_contra hno
  rcases fin2_eq_zero_or_one (Δ (boxPt7 2 3)) with h23 | h23
  · have h12 := forced_right hno 1 2 1 h11 h23
    have h34 := forced_sum hno 3 4 1 h11 h23
    have h46 := forced_sum hno 4 6 0 h12 h34
    have h57 := forced_sum hno 5 7 1 h11 h46
    have h45 := forced_right hno 4 5 0 h12 h57
    have h56 := forced_sum hno 5 6 1 h11 h45
    have h44 := forced_right hno 4 4 0 h12 h56
    have h21 := forced_left hno 2 1 1 h23 h44
    have h33 := forced_sum hno 3 3 0 h12 h21
    have h13 := forced_left hno 1 3 0 h21 h34
    exact not_mono_triple7 hno h13 h33 h46
  · rcases fin2_eq_zero_or_one (Δ (boxPt7 5 4)) with h54 | h54
    · have h43 := forced_right hno 4 3 1 h11 h54
      have h65 := forced_sum hno 6 5 1 h11 h54
      have h42 := forced_right hno 4 2 0 h23 h65
      have h31 := forced_right hno 3 1 1 h11 h42
      have h12 := forced_left hno 1 2 0 h31 h43
      exact not_mono_triple7 hno h12 h42 h54
    · have h31 := forced_right hno 3 1 0 h23 h54
      have h42 := forced_sum hno 4 2 1 h11 h31
      have h12 := forced_left hno 1 2 0 h42 h54
      have h65 := forced_sum hno 6 5 0 h23 h42
      have h76 := forced_sum hno 7 6 1 h11 h65
      have h53 := forced_right hno 5 3 1 h12 h65
      exact not_mono_triple7 hno h23 h53 h76

/-- Every `2`-coloring of `[7]^2` admits a monochromatic `2`-nondegenerate Schur triple. -/
theorem hasMonoNondegenSchur_two_three_seven (Δ : latticeBox 2 7 → Fin 2) :
    HasMonoNondegenSchur 2 3 Δ := by
  rcases fin2_eq_zero_or_one (Δ (boxPt7 1 1)) with h11 | h11
  · exact hasMonoNondegenSchur_two_three_seven_of_zero h11
  · rw [← hasMonoNondegenSchur_comp_equiv_iff (Equiv.swap (0 : Fin 2) 1)]
    apply hasMonoNondegenSchur_two_three_seven_of_zero
    simp [Function.comp_apply, h11]

/-- The planar box `[7]^2` forces a monochromatic `2`-nondegenerate Schur triple under every
`2`-coloring. -/
theorem isLatticeSchurRamsey_two_two_two_three_seven :
    IsLatticeSchurRamsey 2 2 2 3 7 :=
  isLatticeSchurRamsey_iff.mpr ⟨by decide, hasMonoNondegenSchur_two_three_seven⟩

/-- Sharp two-color planar upper bound `S^*_2(2, 3) ≤ 7`. -/
theorem maxModifiedSchurNumber_two_two_three_le_seven :
    maxModifiedSchurNumber 2 2 3 ≤ 7 :=
  (maxModifiedSchurNumber_le_iff (by decide) (by decide)).mpr
    isLatticeSchurRamsey_two_two_two_three_seven

/-- **Exact two-color planar modified Schur number**: `S^*_2(2, 3) = 7`. -/
theorem maxModifiedSchurNumber_two_two_three :
    maxModifiedSchurNumber 2 2 3 = 7 :=
  le_antisymm maxModifiedSchurNumber_two_two_three_le_seven
    seven_le_maxModifiedSchurNumber_two_two_three

end TwoColors

end Papers.arxiv_2112_03127
