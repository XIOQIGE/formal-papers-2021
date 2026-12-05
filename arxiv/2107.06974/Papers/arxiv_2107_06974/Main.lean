module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Dudek, Jaroslaw Grytczuk, Andrzej
   Rucinski, "Multiple twins in permutations", arXiv:2107.06974,
   https://arxiv.org/abs/2107.06974. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2107_06974.BukhZhou
public import Papers.arxiv_2107_06974.LowerBound
public import Papers.arxiv_2107_06974.RandomLower
public import Papers.arxiv_2107_06974.RandomUpper

/-!
# Multiple Twins in Permutations — Main Theorems and Concluding Conjectures

Top-level theorem integration and concluding conjectures for Dudek, Grytczuk, and Ruciński,
*Multiple twins in permutations* (`arXiv:2107.06974`):

1. **Theorem 1.1 (`thm_ulbounds`, ``)**: for every `r ≥ 2`, with
   `R = Nat.choose (2 * r - 1) r`, $t^{(r)}(n) = \Omega(n^{R / (2R - 1)})$ and
   $t^{(r)}(n) = O(n^{r / (2r - 1)})$.
2. **Theorem 1.2 (`thm_rg1`, ``)**: for every `r ≥ 2`, a uniformly random permutation
   $\Pi_n$ of $[n]$ asymptotically almost surely satisfies $t^{(r)}(\Pi_n) = \Theta(n^{r/(2r-1)})$.
3. **Concluding conjectures (Section 4)**:
   - `TwinLengthOrderConjecture`: for every `r ≥ 2`, $t^{(r)}(n) = \Theta(n^{r / (2r - 1)})$,
     together with its equivalence to the lower-bound half (`twinLengthOrderConjecture_iff_lower`).
   - `FullSquareConjecture`: $n - (s(n))^2 = o(n)$ as $n \to \infty$, together with the
     consequent limit $s(n)^2 / n \to 1$.
4. **Non-vacuity checks**: exact evaluations on small sizes (`minSquareNumber 1 = 1` and a
   non-`2`-square witness on `Fin 4` showing `minSquareNumber 4 = 1`; see
   `minTwinLength_self_eq_one` in `LowerBound.lean` for `minTwinLength r r = 1`).

## Main declarations

- `Papers.arxiv_2107_06974.thm_ulbounds`: combines `minTwinLength_lower_bound` and
  `minTwinLength_upper_bound`.
- `Papers.arxiv_2107_06974.thm_rg1`: combines `aas_twinLength_lower` and
  `aas_twinLength_upper`.
- `Papers.arxiv_2107_06974.TwinLengthOrderConjecture`,
  `Papers.arxiv_2107_06974.twinLengthOrderConjecture_iff_lower`,
  `Papers.arxiv_2107_06974.FullSquareConjecture`,
  `Papers.arxiv_2107_06974.tendsto_minSquareNumber_sq_div_of_fullSquareConjecture`.
- `Papers.arxiv_2107_06974.minSquareNumber_one_eq_one`,
  `Papers.arxiv_2107_06974.minSquareNumber_four_eq_one`.

## Source correspondence

Source file: `main.tex` (Sections 1, 3, and 4):
- `thm_ulbounds`: Theorem 1.1 (``).
- `thm_rg1`: Theorem 1.2 (``).
- `TwinLengthOrderConjecture`: Conjecture 4.1 (Section 4, generalizing Gawron 2014).
- `FullSquareConjecture`: Conjecture 4.2 (Section 4).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory

namespace Papers.arxiv_2107_06974

section MainTheorems

/-- Deterministic upper and lower bounds on `minTwinLength r n`: for every `r ≥ 2`, with
`R = choose (2 * r - 1) r`, $t^{(r)}(n) = \Omega(n^{R / (2R - 1)})$ and
$t^{(r)}(n) = O(n^{r / (2r - 1)})$. -/
theorem thm_ulbounds {r : ℕ} (hr : 2 ≤ r) :
    let R := Nat.choose (2 * r - 1) r
    ((fun n : ℕ ↦ (n : ℝ) ^ ((R : ℝ) / (2 * (R : ℝ) - 1))) =O[Filter.atTop]
      (fun n : ℕ ↦ (minTwinLength r n : ℝ))) ∧
    ((fun n : ℕ ↦ (minTwinLength r n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)))) :=
  ⟨minTwinLength_lower_bound r hr, minTwinLength_upper_bound hr⟩

private lemma measurableSpace_eq_top_of_singleton {α : Type*} [Finite α]
    (m : MeasurableSpace α) (hs : @MeasurableSingletonClass α m) : m = ⊤ := by
  ext s
  exact ⟨fun _ ↦ trivial, fun _ ↦ @Set.Finite.measurableSet α m hs s (Set.toFinite s)⟩

/-- Asymptotically almost sure order of `twinLength σ r` for a uniformly random permutation `σ`
of `Fin n`: for every `r ≥ 2`, there exist constants `0 < c` and `0 < C` such that the probability
that `c * n ^ (r / (2 * r - 1)) ≤ twinLength σ r ≤ C * n ^ (r / (2 * r - 1))` tends to `1`. -/
theorem thm_rg1 {r : ℕ} (hr : 2 ≤ r) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ (mPerm : ∀ n : ℕ, MeasurableSpace (Equiv.Perm (Fin n)))
        (_ : ∀ n : ℕ, @MeasurableSingletonClass (Equiv.Perm (Fin n)) (mPerm n)),
        Filter.Tendsto
          (fun n : ℕ ↦ @MeasureTheory.Measure.real (Equiv.Perm (Fin n)) (mPerm n)
            (@Equiv.Perm.uniformMeasure (Fin n) (mPerm n))
            {σ : Equiv.Perm (Fin n) |
              c * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) ≤ (twinLength σ r : ℝ) ∧
              (twinLength σ r : ℝ) ≤ C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))})
          Filter.atTop (nhds 1) := by
  let mTop : ∀ n : ℕ, MeasurableSpace (Equiv.Perm (Fin n)) := fun _ ↦ ⊤
  let hsingTop : ∀ n : ℕ, @MeasurableSingletonClass (Equiv.Perm (Fin n)) (mTop n) :=
    fun _ ↦ ⟨fun _ ↦ trivial⟩
  obtain ⟨c, hc_pos, hc_tend⟩ := aas_twinLength_lower mTop hsingTop hr
  obtain ⟨C, hC_pos, hC_tend⟩ := aas_twinLength_upper hr
  refine ⟨c, hc_pos, C, hC_pos, fun mPerm hsing ↦ ?_⟩
  have hm_eq : mPerm = mTop :=
    funext fun n ↦ measurableSpace_eq_top_of_singleton (mPerm n) (hsing n)
  subst hm_eq
  have hsing_eq : hsing = hsingTop := Subsingleton.elim _ _
  subst hsing_eq
  have hC_tend' := hC_tend mTop hsingTop
  have hzero : Filter.Tendsto
      (fun n : ℕ ↦
        @MeasureTheory.Measure.real (Equiv.Perm (Fin n)) (mTop n)
            (@Equiv.Perm.uniformMeasure (Fin n) (mTop n))
            {σ : Equiv.Perm (Fin n) |
              (twinLength σ r : ℝ) < c * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))} +
          @MeasureTheory.Measure.real (Equiv.Perm (Fin n)) (mTop n)
            (@Equiv.Perm.uniformMeasure (Fin n) (mTop n))
            {σ : Equiv.Perm (Fin n) |
              C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) < (twinLength σ r : ℝ)})
      Filter.atTop (nhds 0) := by
    simpa using hc_tend.add hC_tend'
  have hlow : Filter.Tendsto
      (fun n : ℕ ↦ 1 -
        (@MeasureTheory.Measure.real (Equiv.Perm (Fin n)) (mTop n)
            (@Equiv.Perm.uniformMeasure (Fin n) (mTop n))
            {σ : Equiv.Perm (Fin n) |
              (twinLength σ r : ℝ) < c * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))} +
          @MeasureTheory.Measure.real (Equiv.Perm (Fin n)) (mTop n)
            (@Equiv.Perm.uniformMeasure (Fin n) (mTop n))
            {σ : Equiv.Perm (Fin n) |
              C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) < (twinLength σ r : ℝ)}))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    let _ := mTop n
    have hsing_n := hsingTop n
    let A : Set (Equiv.Perm (Fin n)) :=
      {σ : Equiv.Perm (Fin n) |
        (twinLength σ r : ℝ) < c * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))}
    let B : Set (Equiv.Perm (Fin n)) :=
      {σ : Equiv.Perm (Fin n) |
        C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) < (twinLength σ r : ℝ)}
    let S : Set (Equiv.Perm (Fin n)) :=
      {σ : Equiv.Perm (Fin n) |
        c * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)) ≤ (twinLength σ r : ℝ) ∧
        (twinLength σ r : ℝ) ≤ C * (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))}
    have hcompl : Sᶜ ⊆ A ∪ B := by
      intro σ hσ
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le, S] at hσ
      exact hσ
    have hS_eq : (Equiv.Perm.uniformMeasure (Fin n)).real S =
        1 - (Equiv.Perm.uniformMeasure (Fin n)).real Sᶜ := by
      have hc := MeasureTheory.measureReal_compl (μ := Equiv.Perm.uniformMeasure (Fin n))
        (Set.toFinite S).measurableSet
      rw [MeasureTheory.probReal_univ] at hc
      linarith
    have hSc_le : (Equiv.Perm.uniformMeasure (Fin n)).real Sᶜ ≤
        (Equiv.Perm.uniformMeasure (Fin n)).real A +
          (Equiv.Perm.uniformMeasure (Fin n)).real B :=
      (MeasureTheory.measureReal_mono hcompl).trans (MeasureTheory.measureReal_union_le A B)
    linarith
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    let _ := mTop n
    exact (MeasureTheory.measureReal_mono (Set.subset_univ _)).trans_eq
      (MeasureTheory.probReal_univ (μ := Equiv.Perm.uniformMeasure (Fin n)))

end MainTheorems

section Conjectures

/-- Order-of-magnitude conjecture for `minTwinLength r n`:
for every `r ≥ 2`, `t^{(r)}(n) = \Theta(n^{r / (2r - 1)})`. -/
def TwinLengthOrderConjecture : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    ((fun n : ℕ ↦ (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))) =O[Filter.atTop]
      (fun n : ℕ ↦ (minTwinLength r n : ℝ))) ∧
    ((fun n : ℕ ↦ (minTwinLength r n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))))

theorem twinLengthOrderConjecture_def :
    TwinLengthOrderConjecture ↔
      ∀ r : ℕ, 2 ≤ r →
        ((fun n : ℕ ↦ (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))) =O[Filter.atTop]
          (fun n : ℕ ↦ (minTwinLength r n : ℝ))) ∧
        ((fun n : ℕ ↦ (minTwinLength r n : ℝ)) =O[Filter.atTop]
          (fun n : ℕ ↦ (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1)))) :=
  Iff.rfl

/-- Since `minTwinLength_upper_bound` already establishes the upper bound for every `r ≥ 2`,
`TwinLengthOrderConjecture` is equivalent to the lower-bound half alone. -/
theorem twinLengthOrderConjecture_iff_lower :
    TwinLengthOrderConjecture ↔
      ∀ r : ℕ, 2 ≤ r →
        ((fun n : ℕ ↦ (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))) =O[Filter.atTop]
          (fun n : ℕ ↦ (minTwinLength r n : ℝ))) := by
  rw [twinLengthOrderConjecture_def]
  exact ⟨fun h r hr ↦ (h r hr).1, fun h r hr ↦ ⟨h r hr, minTwinLength_upper_bound hr⟩⟩

/-- Conditional lower bound assuming `TwinLengthOrderConjecture`. -/
theorem minTwinLength_lower_of_twinLengthOrderConjecture (hConj : TwinLengthOrderConjecture)
    {r : ℕ} (hr : 2 ≤ r) :
    (fun n : ℕ ↦ (n : ℝ) ^ ((r : ℝ) / (2 * (r : ℝ) - 1))) =O[Filter.atTop]
      (fun n : ℕ ↦ (minTwinLength r n : ℝ)) :=
  (twinLengthOrderConjecture_iff_lower.mp hConj) r hr

/-- Full-square conjecture for `minSquareNumber n`: `n - (s(n))^2 = o(n)` as `n → ∞`,
meaning every `n`-permutation is asymptotically almost completely filled by an `$s(n)$-square`. -/
def FullSquareConjecture : Prop :=
  (fun n : ℕ ↦ (n : ℝ) - ((minSquareNumber n : ℝ) ^ 2)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ))

theorem fullSquareConjecture_def :
    FullSquareConjecture ↔
      (fun n : ℕ ↦ (n : ℝ) - ((minSquareNumber n : ℝ) ^ 2)) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ)) :=
  Iff.rfl

/-- Conditional consequence of `FullSquareConjecture`: `s(n)^2 / n → 1` as `n → ∞`. -/
theorem tendsto_minSquareNumber_sq_div_of_fullSquareConjecture (hConj : FullSquareConjecture) :
    Filter.Tendsto (fun n : ℕ ↦ (minSquareNumber n : ℝ) ^ 2 / (n : ℝ)) Filter.atTop (nhds 1) := by
  rw [fullSquareConjecture_def] at hConj
  have h0 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) - (minSquareNumber n : ℝ) ^ 2) / (n : ℝ))
      Filter.atTop (nhds 0) := by
    simpa [Real.norm_eq_abs] using hConj.tendsto_div_nhds_zero
  have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) - (minSquareNumber n : ℝ) ^ 2) / (n : ℝ))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub h0
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp [hn_ne]
  ring

end Conjectures

section NonVacuity

private def perm2341 : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 3, 0]
  invFun := ![3, 0, 1, 2]
  left_inv := by decide
  right_inv := by decide

/-- Exact value `s(1) = 1` for `minSquareNumber`. -/
theorem minSquareNumber_one_eq_one : minSquareNumber 1 = 1 := by
  apply le_antisymm
  · have hsq := minSquareNumber_sq_le 1
    nlinarith
  · rw [le_minSquareNumber_iff]
    intro σ
    let e : Fin 1 → (Fin 1 ↪o Fin 1) :=
      fun _ ↦ OrderEmbedding.ofStrictMono id fun _ _ h ↦ h
    refine ⟨e, fun j₁ j₂ hne ↦ absurd (Subsingleton.elim j₁ j₂) hne, fun _ _ a b ↦ ?_⟩
    rw [Subsingleton.elim a b]

/-- Exact value `s(4) = 1`: `![2, 3, 4, 1]` contains no `2`-square, separating `s(4)` from `2`. -/
theorem minSquareNumber_four_eq_one : minSquareNumber 4 = 1 := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hsq : IsRSquare perm2341 2 := (le_minSquareNumber_iff.mp hgt) perm2341
    obtain ⟨e, hdisj, hord⟩ := hsq
    have hfin : ∃ e₀ e₁ : Fin 2 ↪o Fin 4,
        Disjoint (Set.range e₀) (Set.range e₁) ∧
          IsOrderIsomorphic (fun i ↦ perm2341 (e₀ i)) (fun i ↦ perm2341 (e₁ i)) :=
      ⟨e 0, e 1, hdisj (by decide), hord 0 1⟩
    rcases hfin with ⟨e₀, e₁, hd, ho⟩
    have h0 : e₀ 0 < e₀ 1 := e₀.strictMono (by decide)
    have h1 : e₁ 0 < e₁ 1 := e₁.strictMono (by decide)
    have hr0 : e₀ 0 ≠ e₁ 0 ∧ e₀ 0 ≠ e₁ 1 ∧ e₀ 1 ≠ e₁ 0 ∧ e₀ 1 ≠ e₁ 1 := by
      rw [Set.disjoint_left] at hd
      refine ⟨fun h ↦ hd ⟨0, rfl⟩ ⟨0, h.symm⟩, fun h ↦ hd ⟨0, rfl⟩ ⟨1, h.symm⟩,
        fun h ↦ hd ⟨1, rfl⟩ ⟨0, h.symm⟩, fun h ↦ hd ⟨1, rfl⟩ ⟨1, h.symm⟩⟩
    have hcmp : (perm2341 (e₀ 0) < perm2341 (e₀ 1) ↔
        perm2341 (e₁ 0) < perm2341 (e₁ 1)) := ho 0 1
    have hdec : ∀ a₀ a₁ b₀ b₁ : Fin 4, a₀ < a₁ → b₀ < b₁ →
        (a₀ ≠ b₀ ∧ a₀ ≠ b₁ ∧ a₁ ≠ b₀ ∧ a₁ ≠ b₁) →
        (perm2341 a₀ < perm2341 a₁ ↔ perm2341 b₀ < perm2341 b₁) → False := by
      decide
    exact hdec (e₀ 0) (e₀ 1) (e₁ 0) (e₁ 1) h0 h1 hr0 hcmp
  · rw [le_minSquareNumber_iff]
    intro σ
    let e : Fin 1 → (Fin 1 ↪o Fin 4) := fun _ ↦
      ⟨⟨fun _ ↦ 0, fun a b _ ↦ Subsingleton.elim a b⟩,
        fun {a b} ↦ by rw [Subsingleton.elim a b]; simp⟩
    refine ⟨e, fun j₁ j₂ hne ↦ absurd (Subsingleton.elim j₁ j₂) hne, fun _ _ a b ↦ ?_⟩
    rw [Subsingleton.elim a b]

end NonVacuity

end Papers.arxiv_2107_06974
