module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Ting Keshia Yap, David Wehlau, Imed
   Zaguia, "Permutations Avoiding Certain Partially-ordered Patterns", arXiv:2101.12061 (v1),
   https://arxiv.org/abs/2101.12061, DOI: https://doi.org/10.37236/10206.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.Inflation
public import PaperLib.Combinatorics.PermutationPattern.PartiallyOrderedPattern
public import PaperLib.Combinatorics.PermutationPattern.Simple
public import Mathlib.Data.Matrix.Basic

/-!
# Preliminaries, Permutation Matrices, and Lattice Matrices

Formalization of Section 1 (`\label{chap:prelim}` through Definition 1.10) of Yap, Wehlau, and
Zaguia, *Permutations Avoiding Certain Partially-ordered Patterns* (`arXiv:2101.12061v1`),
developed under standard Lean axioms on canonical `PaperLib.Combinatorics.PermutationPattern`
and `Mathlib.Data.Matrix` carriers:

- **Subsections 1.1–1.4**: factors, contiguous intervals, simple permutations, inflations,
  separable permutations, partially ordered patterns (POPs), Hasse covering relations,
  Examples 1.1–1.6 (`\label{eg:POP-example}`), Proposition 1.1 (disproof of literal
  uniqueness at `perm1` + sharp repairs for quotient and block uniqueness), Theorem 1.1
  (`\label{thm:separable}`, disproof of `3412` + sharp `{2413, 3142}` characterization),
  Proposition `\label{thm:12,21}`, Corollary `\label{cor:separable}`, and the short-length
  POP/pattern-set factorial observation.
- **Subsection 1.5**: permutation matrices `permMatrix` ($M(\pi)_{n-i+1, j} = 1 \iff \pi_j = i$),
  pattern matrices `patternMatrix`, matrix weight `matrixWeight`, `IsVoidMatrix`,
  `IsTrivialMatrix`, `IsNontrivialMatrix`, and row/column/total weight properties.
- **Subsection 1.6**: lattice matrices $L_p(\pi)$ (`embedCol`, `embedVal`, `valPoint`,
  `blockCols`, `blockVals`, `blockRows`, `latticeBlock`, `latticeBlockWeight`), Proposition 1.2
  (Parts 2–3, plus disproofs and sharp repairs for Parts 1 and 4), and Definition 1.10
  (`IsAdjacentPointBlock`, cardinal directions, `BlockIsToLeftOf`/`BlockIsToRightOf`,
  `BlockIsSuperiorTo`/`BlockIsInferiorTo`, and `IsLeftmostBlock`..`IsBottommostBlock`).
-/

public section

namespace Papers.arxiv_2101_12061

open PatternPerm
open scoped Matrix

/-! ### Subsections 1.1–1.4: Factors, Simple & Separable Permutations, POPs, and Errata -/

section SectionOnePreliminaries

/-- The contiguous factor finset `π_{[a, b]}` of positions `Icc a b` in `Fin π.size`. -/
def factorFinset (π : PatternPerm) (a b : Fin π.size) : Finset (Fin π.size) := Finset.Icc a b
theorem factorFinset_def (π : PatternPerm) (a b : Fin π.size) :
    factorFinset π a b = Finset.Icc a b := by rfl
@[simp, grind =] theorem mem_factorFinset_iff {π : PatternPerm} {a b x : Fin π.size} :
    x ∈ factorFinset π a b ↔ a ≤ x ∧ x ≤ b := by rw [factorFinset_def, Finset.mem_Icc]
/-- The factor-order relation `π_{[a₁, b₁]} < π_{[a₂, b₂]}` on nonempty factors. -/
def FactorLT (π : PatternPerm) (a₁ b₁ a₂ b₂ : Fin π.size) : Prop :=
  a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧
    ∀ ℓ₁ ∈ factorFinset π a₁ b₁, ∀ ℓ₂ ∈ factorFinset π a₂ b₂, π.perm ℓ₁ < π.perm ℓ₂
theorem factorLT_def (π : PatternPerm) (a₁ b₁ a₂ b₂ : Fin π.size) :
    FactorLT π a₁ b₁ a₂ b₂ ↔ a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧
      ∀ ℓ₁ ∈ factorFinset π a₁ b₁, ∀ ℓ₂ ∈ factorFinset π a₂ b₂, π.perm ℓ₁ < π.perm ℓ₂ := by rfl
/-- Membership of a value `x : Fin π.size` in a factor `π_{[a, b]}`. -/
def FactorContainsVal (π : PatternPerm) (a b x : Fin π.size) : Prop :=
  ∃ ℓ ∈ factorFinset π a b, π.perm ℓ = x
@[simp, grind =] theorem factorContainsVal_iff {π : PatternPerm} {a b x : Fin π.size} :
    FactorContainsVal π a b x ↔ ∃ ℓ ∈ factorFinset π a b, π.perm ℓ = x := by rfl
/-- A factor interval `[a, b]` is trivial when empty (`b < a`), a point (`a = b`), or all
of `π`. -/
def IsTrivialFactorInterval (π : PatternPerm) (a b : Fin π.size) : Prop :=
  b < a ∨ a = b ∨ (a.val = 0 ∧ b.val + 1 = π.size)
@[simp, grind =] theorem isTrivialFactorInterval_iff (π : PatternPerm) (a b : Fin π.size) :
    IsTrivialFactorInterval π a b ↔ b < a ∨ a = b ∨ (a.val = 0 ∧ b.val + 1 = π.size) := by rfl
/-- Concrete permutation `1435726`. -/
def perm1435726 : PatternPerm := ofList [1, 4, 3, 5, 7, 2, 6] (by decide) (by decide) (by decide)
/-- Concrete permutation `526314`. -/
def perm526314 : PatternPerm := ofList [5, 2, 6, 3, 1, 4] (by decide) (by decide) (by decide)
/-- Concrete permutation `4215763`. -/
def perm4215763 : PatternPerm := ofList [4, 2, 1, 5, 7, 6, 3] (by decide) (by decide) (by decide)
/-- Concrete permutation `587694231`. -/
def perm587694231 : PatternPerm :=
  ofList [5, 8, 7, 6, 9, 4, 2, 3, 1] (by decide) (by decide) (by decide)
/-- Concrete permutation `14325`. -/
def perm14325 : PatternPerm := ofList [1, 4, 3, 2, 5] (by decide) (by decide) (by decide)
/-- Concrete permutation `3472615`. -/
def perm3472615 : PatternPerm := ofList [3, 4, 7, 2, 6, 1, 5] (by decide) (by decide) (by decide)
/-- Concrete permutation `132456`. -/
def perm132456 : PatternPerm := ofList [1, 3, 2, 4, 5, 6] (by decide) (by decide) (by decide)
/-- Interval check (`2413` is an interval while `241` is not), and subsequence, factor, and
interval witnesses on `1435726`. -/
theorem example1_1_and_interval_witnesses :
    perm2413.IsInterval 0 3 ∧ ¬ perm2413.IsInterval 0 2 ∧
      perm1435726.subperm {0, 3, 4, 6} (by decide) = perm1243 ∧
      perm1435726.subperm (factorFinset perm1435726 2 4) (by decide) = perm123 ∧
      perm1435726.subperm (factorFinset perm1435726 5 6) (by decide) = perm12 ∧
      perm1435726.IsInterval 1 3 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
/-- Simplicity of `526314`, non-simplicity of `4215763`, inflation decomposition
`4215763 = 3142[1, 21, 132, 1]`, quotient witness, and interval blocks. -/
theorem example1_2_witnesses :
    perm526314.IsSimplePerm ∧ ¬ perm4215763.IsSimplePerm ∧
      perm4215763 = perm3142.inflate ![perm1, perm21, perm132, perm1] ∧
      perm3142.IsQuotient perm4215763 ∧
      perm4215763.IsInterval 0 0 ∧ perm4215763.IsInterval 1 2 ∧
      perm4215763.IsInterval 3 5 ∧ perm4215763.IsInterval 6 6 := by
  let α : Fin perm3142.size → PatternPerm := ![perm1, perm21, perm132, perm1]
  have h0 : inflatePosOffset perm3142 α 0 = 0 := inflatePosOffset_zero _ _
  have h1 : inflatePosOffset perm3142 α 1 = 1 := by
    rw [show (1 : Fin perm3142.size) = ⟨(0 : Fin perm3142.size).val + 1, by decide⟩ from rfl,
      inflatePosOffset_succ, h0]; decide
  have h2 : inflatePosOffset perm3142 α 2 = 3 := by
    rw [show (2 : Fin perm3142.size) = ⟨(1 : Fin perm3142.size).val + 1, by decide⟩ from rfl,
      inflatePosOffset_succ, h1]; decide
  have h3 : inflatePosOffset perm3142 α 3 = 6 := by
    rw [show (3 : Fin perm3142.size) = ⟨(2 : Fin perm3142.size).val + 1, by decide⟩ from rfl,
      inflatePosOffset_succ, h2]; decide
  have hsz : perm4215763.size = (perm3142.inflate α).size := by
    rw [size_inflate]
    exact (by decide : perm4215763.size = ∑ r : Fin perm3142.size, (α r).size)
  have hv_k : ∀ k : Fin perm4215763.size, (perm4215763.perm k).val =
      if k.val = 0 then 3 else if k.val = 1 then 1 else if k.val = 2 then 0 else
      if k.val = 3 then 4 else if k.val = 4 then 6 else if k.val = 5 then 5 else 2 := by
    intro k; fin_cases k <;> decide
  have hv : ∀ (r : Fin perm3142.size) (i : Fin (α r).size),
      (perm4215763.perm ((inflateBlockEmb perm3142 α r i).cast hsz.symm)).val =
        (if r.val = 0 then 3 else if r.val = 1 then 0 else if r.val = 2 then 4 else 2) +
          ((α r).perm i).val := by
    intro r i; rw [hv_k, Fin.val_cast, val_inflateBlockEmb]
    have hr : r.val < 4 := by simpa [size_perm3142] using r.isLt
    rcases (by omega : r.val = 0 ∨ r.val = 1 ∨ r.val = 2 ∨ r.val = 3) with h | h | h | h
    · have hr' : r = 0 := Fin.ext h; subst hr'
      have hi : i.val < 1 := by simpa [α, size_perm1] using i.isLt
      rw [h0, show i = ⟨0, by decide⟩ from Fin.ext (Nat.lt_one_iff.mp hi)]; decide
    · have hr' : r = 1 := Fin.ext h; subst hr'
      have hi : i.val < 2 := by simpa [α, size_perm21] using i.isLt
      rcases (by omega : i.val = 0 ∨ i.val = 1) with hi0 | hi1
      · rw [h1, show i = ⟨0, by decide⟩ from Fin.ext hi0]; decide
      · rw [h1, show i = ⟨1, by decide⟩ from Fin.ext hi1]; decide
    · have hr' : r = 2 := Fin.ext h; subst hr'
      have hi : i.val < 3 := by simpa [α, size_perm132] using i.isLt
      rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with hi0 | hi1 | hi2
      · rw [h2, show i = ⟨0, by decide⟩ from Fin.ext hi0]; decide
      · rw [h2, show i = ⟨1, by decide⟩ from Fin.ext hi1]; decide
      · rw [h2, show i = ⟨2, by decide⟩ from Fin.ext hi2]; decide
    · have hr' : r = 3 := Fin.ext h; subst hr'
      have hi : i.val < 1 := by simpa [α, size_perm1] using i.isLt
      rw [h3, show i = ⟨0, by decide⟩ from Fin.ext (Nat.lt_one_iff.mp hi)]; decide
  have hord : ∀ r s : Fin perm3142.size, perm3142.perm r < perm3142.perm s →
      (r.val = 1 ∧ s.val ≠ 1) ∨ (r.val = 3 ∧ (s.val = 0 ∨ s.val = 2)) ∨
        (r.val = 0 ∧ s.val = 2) := by decide
  have hszα : ∀ u : Fin perm3142.size,
      (u.val = 0 → (α u).size = 1) ∧ (u.val = 1 → (α u).size = 2) ∧
        (u.val = 3 → (α u).size = 1) := by decide
  have hinf : perm4215763 = perm3142.inflate α := by
    refine eq_inflate_of_block_order hsz (fun r i j ↦ ?_) (fun {r s} hrs i j ↦ ?_)
    · rw [Fin.lt_def, hv, hv, Fin.lt_def]; omega
    · have hr := hszα r; have hs := hszα s
      have hi := ((α r).perm i).isLt; have hj := ((α s).perm j).isLt
      rw [Fin.lt_def, hv, hv]; rcases hord r s hrs with h | h | h <;> split_ifs <;> omega
  exact ⟨by decide, by decide, hinf, (isQuotient_iff _ _).mpr ⟨α, hinf⟩,
    by decide, by decide, by decide, by decide⟩
/-- Non-uniqueness of unrestricted simple quotients: `perm1` is simple and
`perm1.inflate (fun _ ↦ π) = π`, so simple quotients are not unique for permutations of size
at least `2` (witnessed by `perm12`). -/
theorem erratum_prop1_1_perm1_nonunique :
    (¬ ∀ π : PatternPerm, ∃! σ : PatternPerm, σ.IsSimplePerm ∧ σ.IsQuotient π) ∧
      perm1.IsSimplePerm ∧ perm12.IsSimplePerm ∧
      perm1.inflate (fun _ ↦ perm12) = perm12 ∧
      perm12.inflate (fun _ ↦ perm1) = perm12 ∧ perm1 ≠ perm12 := by
  have h1 : perm1.inflate (fun _ ↦ perm12) = perm12 := perm1_inflate (fun _ ↦ perm12)
  have h2 : perm12.inflate (fun _ ↦ perm1) = perm12 := inflate_perm1 perm12
  refine ⟨fun hall ↦ ?_, isSimplePerm_perm1, isSimplePerm_perm12, h1, h2, perm1_ne_perm12⟩
  obtain ⟨σ, _, huniq⟩ := hall perm12
  have hs1 := (huniq perm1 ⟨isSimplePerm_perm1, (isQuotient_iff _ _).mpr ⟨_, h1.symm⟩⟩).symm
  have hs2 := (huniq perm12 ⟨isSimplePerm_perm12, (isQuotient_iff _ _).mpr ⟨_, h2.symm⟩⟩).symm
  exact perm1_ne_perm12 (hs1.symm.trans hs2)
/-- Quotient uniqueness: every permutation of size at least `2` is an inflation of a unique
simple permutation of size at least `2`. -/
theorem prop1_1_unique_simple_quotient {π : PatternPerm} (hπ : 2 ≤ π.size) :
    ∃! σ : PatternPerm, σ.IsSimplePerm ∧ 2 ≤ σ.size ∧ σ.IsQuotient π :=
  existsUnique_simple_quotient_of_two_le hπ
/-- Size-`1` quotient uniqueness: `perm1` is the unique simple quotient of `perm1`. -/
theorem prop1_1_unique_simple_quotient_perm1 :
    ∃! σ : PatternPerm, σ.IsSimplePerm ∧ σ.IsQuotient perm1 := by
  refine ⟨perm1, ⟨isSimplePerm_perm1, isQuotient_refl perm1⟩, fun σ ⟨_, hq⟩ ↦ ?_⟩
  obtain ⟨α, hα⟩ := (isQuotient_iff σ perm1).mp hq
  have hsz := congrArg PatternPerm.size hα; rw [size_perm1, size_inflate] at hsz
  have hle : σ.size ≤ ∑ r : Fin σ.size, (α r).size :=
    (by simp : σ.size = ∑ _r : Fin σ.size, 1).trans_le
      (Finset.sum_le_sum fun r _ ↦ (α r).size_pos)
  exact eq_perm1_of_size_eq_one (Nat.le_antisymm (by omega) σ.size_pos)
/-- Block uniqueness: if `σ` is simple of size at least `4`, the inflation blocks in
`σ.inflate α` are uniquely determined. -/
theorem prop1_1_unique_blocks {σ : PatternPerm} (hσ : σ.IsSimplePerm) (h4 : 4 ≤ σ.size)
    {α β : Fin σ.size → PatternPerm} (heq : σ.inflate α = σ.inflate β) : α = β :=
  inflate_blocks_unique_of_four_le hσ h4 heq
/-- Direct sum equals inflation of `perm12`. -/
theorem directSum_eq_perm12_inflate (π σ : PatternPerm) :
    π.directSum σ = perm12.inflate ![π, σ] :=
  (perm12_inflate (![π, σ] : Fin perm12.size → PatternPerm)).symm
/-- Skew sum equals inflation of `perm21`. -/
theorem skewSumPerm_eq_perm21_inflate (π σ : PatternPerm) :
    π.skewSum σ = perm21.inflate ![π, σ] :=
  (perm21_inflate (![π, σ] : Fin perm21.size → PatternPerm)).symm
/-- Sum decomposability coincides with being an inflation of `12`. -/
theorem isSumDecomposable_iff_perm12_inflate (π : PatternPerm) :
    π.IsSumReducible ↔ ∃ α : Fin perm12.size → PatternPerm, π = perm12.inflate α := by
  rw [isSumReducible_iff_exists_directSum]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨![a, b], h.trans (directSum_eq_perm12_inflate a b)⟩,
    fun ⟨α, h⟩ ↦ ⟨α 0, α 1, h.trans (perm12_inflate α)⟩⟩
/-- Skew-sum decomposability coincides with being an inflation of `21`. -/
theorem isSkewDecomposable_iff_perm21_inflate (π : PatternPerm) :
    π.IsSkewReducible ↔ ∃ α : Fin perm21.size → PatternPerm, π = perm21.inflate α := by
  rw [isSkewReducible_iff_exists_skewSum]
  exact ⟨fun ⟨a, b, h⟩ ↦ ⟨![a, b], h.trans (skewSumPerm_eq_perm21_inflate a b)⟩,
    fun ⟨α, h⟩ ↦ ⟨α 0, α 1, h.trans (perm21_inflate α)⟩⟩
private instance instDecidableInductivelySeparable (π : PatternPerm) :
    Decidable π.InductivelySeparable :=
  decidable_of_iff π.IsSeparablePerm (inductivelySeparable_iff_isSeparablePerm π).symm
/-- Witness that `587694231` is separable, via `14325 ⊖ 4231` and repeated direct/skew sums. -/
theorem example1_3_587694231_separable :
    perm587694231 = perm14325.skewSum perm4231 ∧
      perm14325 = perm1.directSum perm3214 ∧ perm3214 = perm321.directSum perm1 ∧
      perm4231 = perm1.skewSum perm231 ∧ perm231 = perm12.skewSum perm1 ∧
      perm587694231.InductivelySeparable := by
  have h1 : perm587694231 = perm14325.skewSum perm4231 := by decide
  have h2 : perm14325 = perm1.directSum perm3214 := by decide
  have h3 : perm3214 = perm321.directSum perm1 := by decide
  have h4 : perm4231 = perm1.skewSum perm231 := by decide
  have h5 : perm231 = perm12.skewSum perm1 := by decide
  have h12 : perm12.InductivelySeparable :=
    (show perm12 = perm1.directSum perm1 by decide) ▸ .directSum .perm1 .perm1
  have h21 : perm21.InductivelySeparable :=
    (show perm21 = perm1.skewSum perm1 by decide) ▸ .skewSum .perm1 .perm1
  have h321 : perm321.InductivelySeparable :=
    (show perm321 = perm1.skewSum perm21 by decide) ▸ .skewSum .perm1 h21
  refine ⟨h1, h2, h3, h4, h5, ?_⟩; rw [h1, h2, h3, h4, h5]
  exact .skewSum (.directSum .perm1 (.directSum h321 .perm1))
    (.skewSum .perm1 (.skewSum h12 .perm1))
/-- All length-3 permutations are separable, and among length-4 permutations only `2413` and
`3142` are not separable. -/
theorem example1_4_small_separable :
    (∀ π : PatternPerm, π.size = 3 → π.InductivelySeparable) ∧
      (∀ π : PatternPerm, π.size = 4 →
        (¬ π.InductivelySeparable ↔ π = perm2413 ∨ π = perm3142)) := by
  refine ⟨fun π h3 ↦ ?_, fun π h4 ↦ ?_⟩
  · rcases eq_of_size_eq_three h3 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hmem := mem_permsOfSize.mpr h4; rw [permsOfSize_four_eq] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
/-- Disproof showing avoiding `{2413, 3412}` does not characterize separability: `3412` is
separable yet contains `3412`, while `3142` avoids `{2413, 3412}` yet is simple of size `4` and
not separable. -/
theorem erratum_thm_separable_3412 :
    (¬ ∀ π : PatternPerm, π.InductivelySeparable ↔ π.Avoids perm2413 ∧ π.Avoids perm3412) ∧
      perm3412.InductivelySeparable ∧ ¬ perm3412.Avoids perm3412 ∧
      perm3142.Avoids perm2413 ∧ perm3142.Avoids perm3412 ∧ ¬ perm3142.InductivelySeparable :=
  ⟨fun h ↦ absurd ((h perm3412).mp (by decide)).2 (by decide),
    by decide, by decide, by decide, by decide, by decide⟩
/-- Characterization of separable permutations as permutations avoiding `2413` and `3142`. -/
theorem thm_separable (π : PatternPerm) :
    π.InductivelySeparable ↔ π.Avoids perm2413 ∧ π.Avoids perm3142 :=
  (inductivelySeparable_iff_isSeparablePerm π).trans (isSeparablePerm_iff π)
/-- Uniqueness of direct-sum inflation components when the left component is sum
indecomposable. -/
theorem prop_12_21_sum_inj {α₁ α₂ β₁ β₂ : PatternPerm} (h₁ : α₁.IsSumIrreducible)
    (h₂ : α₂.IsSumIrreducible)
    (heq : perm12.inflate ![α₁, β₁] = perm12.inflate ![α₂, β₂]) : α₁ = α₂ ∧ β₁ = β₂ := by
  simp_rw [← directSum_eq_perm12_inflate] at heq
  exact directSum_inj_of_isSumIrreducible_left h₁ h₂ heq
/-- Existence and uniqueness of direct-sum inflation decomposition with sum-indecomposable left
component. -/
theorem prop_12_21_sum {π : PatternPerm} (h : π.IsSumReducible) :
    ∃! p : PatternPerm × PatternPerm, p.1.IsSumIrreducible ∧ π = perm12.inflate ![p.1, p.2] := by
  simp_rw [← directSum_eq_perm12_inflate]; exact existsUnique_directSum_left_irreducible h
/-- Uniqueness of skew-sum inflation components when the left component is skew-sum
indecomposable. -/
theorem prop_12_21_skew_inj {α₁ α₂ β₁ β₂ : PatternPerm} (h₁ : α₁.IsSkewIrreducible)
    (h₂ : α₂.IsSkewIrreducible)
    (heq : perm21.inflate ![α₁, β₁] = perm21.inflate ![α₂, β₂]) : α₁ = α₂ ∧ β₁ = β₂ := by
  simp_rw [← skewSumPerm_eq_perm21_inflate] at heq
  exact skewSum_inj_of_isSkewIrreducible_left h₁ h₂ heq
/-- Existence and uniqueness of skew-sum inflation decomposition with skew-sum indecomposable
left component. -/
theorem prop_12_21_skew {π : PatternPerm} (h : π.IsSkewReducible) :
    ∃! p : PatternPerm × PatternPerm,
      p.1.IsSkewIrreducible ∧ π = perm21.inflate ![p.1, p.2] := by
  simp_rw [← skewSumPerm_eq_perm21_inflate]; exact existsUnique_skewSum_left_irreducible h
/-- Every simple permutation of length at least `4` contains `132`, `213`, `231`, and `312`. -/
theorem cor_separable {π : PatternPerm} (h4 : 4 ≤ π.size) (h : π.IsSimplePerm) :
    perm132 ≤ π ∧ perm213 ≤ π ∧ perm231 ≤ π ∧ perm312 ≤ π := h.length_three_patterns_le h4
/-- Hasse covering relation of a partially ordered pattern `P`: `i ≺ j` iff `P.lt i j` with no
strictly intermediate element. -/
def hasseCovers (P : PartiallyOrderedPattern) (i j : Fin P.size) : Prop :=
  P.lt i j ∧ ¬ ∃ k : Fin P.size, P.lt i k ∧ P.lt k j
@[simp, grind =] theorem hasseCovers_iff (P : PartiallyOrderedPattern) (i j : Fin P.size) :
    hasseCovers P i j ↔ P.lt i j ∧ ¬ ∃ k : Fin P.size, P.lt i k ∧ P.lt k j := by rfl
/-- Hasse edges satisfy antisymmetry, transitive reduction, and inclusion in `P.lt`. -/
theorem hasseCovers_properties (P : PartiallyOrderedPattern) :
    (∀ i j, hasseCovers P i j → ¬ hasseCovers P j i) ∧
      (∀ i j k, hasseCovers P i j → hasseCovers P j k → ¬ hasseCovers P i k) ∧
      (∀ i j, hasseCovers P i j → P.lt i j) :=
  ⟨fun _ _ hij hji ↦ P.lt_irrefl _ (P.lt_trans hij.1 hji.1),
    fun _ j _ hij hjk hik ↦ hik.2 ⟨j, hij.1, hjk.1⟩, fun _ _ h ↦ h.1⟩
/-- Every strict order relation `P.lt i j` lies in the transitive closure of `hasseCovers P`. -/
theorem relation_transGen_hasseCovers_iff (P : PartiallyOrderedPattern) (i j : Fin P.size) :
    Relation.TransGen (hasseCovers P) i j ↔ P.lt i j := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | single hij => exact hij.1
    | tail _ hjk ih => exact P.lt_trans ih hjk.1
  · let gap : Fin P.size → Fin P.size → ℕ := fun a b ↦
      (Finset.univ.filter fun k : Fin P.size ↦ P.lt a k ∧ P.lt k b).card
    have hrec : ∀ d a b, P.lt a b → gap a b = d → Relation.TransGen (hasseCovers P) a b := by
      intro d; induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro a b hab hd
        by_cases hcov : ∃ k : Fin P.size, P.lt a k ∧ P.lt k b
        · rcases hcov with ⟨k, hak, hkb⟩
          have hk0 : k ∈ Finset.univ.filter (fun x ↦ P.lt a x ∧ P.lt x b) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hak, hkb⟩
          have hlt₁ : gap a k < gap a b := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun x hx ↦ let ⟨_, hax, hxk⟩ := Finset.mem_filter.mp hx
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hax, P.lt_trans hxk hkb⟩,
            fun heq ↦ P.lt_irrefl k (Finset.mem_filter.mp (heq ▸ hk0)).2.2⟩)
          have hlt₂ : gap k b < gap a b := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun x hx ↦ let ⟨_, hkx, hxb⟩ := Finset.mem_filter.mp hx
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.lt_trans hak hkx, hxb⟩,
            fun heq ↦ P.lt_irrefl k (Finset.mem_filter.mp (heq ▸ hk0)).2.1⟩)
          exact (ih (gap a k) (hd ▸ hlt₁) a k hak rfl).trans
            (ih (gap k b) (hd ▸ hlt₂) k b hkb rfl)
        · exact Relation.TransGen.single ⟨hab, hcov⟩
    exact hrec (gap i j) i j h rfl
/-- Two POPs of the same size with identical Hasse covering edges are equal. -/
theorem eq_of_hasseCovers_eq {P₁ P₂ : PartiallyOrderedPattern} (hsz : P₁.size = P₂.size)
    (he : ∀ i j : Fin P₁.size,
      hasseCovers P₁ i j ↔ hasseCovers P₂ (i.cast hsz) (j.cast hsz)) : P₁ = P₂ := by
  refine PartiallyOrderedPattern.ext hsz fun i j ↦ ?_
  rw [← relation_transGen_hasseCovers_iff P₁, ← relation_transGen_hasseCovers_iff P₂]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · induction h with
    | single hij => exact .single ((he _ _).mp hij)
    | tail _ hjk ih => exact ih.tail ((he _ _).mp hjk)
  · have hb : ∀ a' b' : Fin P₂.size, Relation.TransGen (hasseCovers P₂) a' b' →
        Relation.TransGen (hasseCovers P₁) (a'.cast hsz.symm) (b'.cast hsz.symm) := by
      intro a' b' hab; induction hab with
      | single hij => exact .single ((he _ _).mpr (by simpa using hij))
      | tail _ hjk ih => exact ih.tail ((he _ _).mpr (by simpa using hjk))
    simpa using hb (i.cast hsz) (j.cast hsz) h
/-- Representation of `3241` as the chain POP `4 < 2 < 1 < 3` (0-indexed `3 < 1 < 0 < 2`) with
inverse `4213`. -/
theorem example1_5_3241_pop :
    perm3241.inv = perm4213 ∧
      perm3241.toPOP.lt (Fin.cast (by simp) (3 : Fin 4)) (Fin.cast (by simp) (1 : Fin 4)) ∧
      perm3241.toPOP.lt (Fin.cast (by simp) (1 : Fin 4)) (Fin.cast (by simp) (0 : Fin 4)) ∧
      perm3241.toPOP.lt (Fin.cast (by simp) (0 : Fin 4)) (Fin.cast (by simp) (2 : Fin 4)) ∧
      (∀ i j : Fin 4, perm3241.toPOP.lt (i.cast (by simp)) (j.cast (by simp)) ↔
        ([2, 1, 3, 0] : List ℕ)[i.val] < ([2, 1, 3, 0] : List ℕ)[j.val]) := by
  have hlt : ∀ a b : Fin 4, perm3241.toPOP.lt (a.cast (by simp)) (b.cast (by simp)) ↔
      ([2, 1, 3, 0] : List ℕ)[a.val] < ([2, 1, 3, 0] : List ℕ)[b.val] := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> decide
  exact ⟨by decide, (hlt 3 1).mpr (by decide), (hlt 1 0).mpr (by decide),
    (hlt 0 2).mpr (by decide), hlt⟩
/-- The partially ordered pattern `egPOP` of size `4` with `1 > 3` (`0`-indexed `2 < 0`). -/
def egPOP : PartiallyOrderedPattern := popFourFirstGtThird
theorem egPOP_def : egPOP = popFourFirstGtThird := by rfl
/-- The twelve 4-permutations represented by `egPOP`. -/
def egPOPLinearExtList : Finset PatternPerm :=
  {perm2314, perm2413, perm3124, perm3421, perm3214, perm3412,
   perm4213, perm4312, perm4123, perm4321, perm4132, perm4231}
/-- The set of `4`-element index subsets of `Fin π.size` forming an occurrence of `egPOP`. -/
def egPOPOccurrences (π : PatternPerm) : Finset (Finset (Fin π.size)) :=
  (Finset.powersetCard 4 Finset.univ).filter fun S ↦
    if h : S.card = 4 then
      π.perm (enumFinset S ⟨2, by omega⟩) < π.perm (enumFinset S ⟨0, by omega⟩)
    else False
private lemma eq_enumFinset_of_map_eq {n k : ℕ} {S : Finset (Fin n)}
    (g : Fin k ↪o Fin n) (hcard : k = S.card) (hmap : Finset.univ.map g.toEmbedding = S) :
    g = (Fin.castOrderIso hcard).toOrderEmbedding.trans (enumFinset S) := by
  refine RelEmbedding.ext fun i ↦ ?_
  have hf : ∀ x : Fin k, g x ∈ S := fun x ↦ hmap ▸ Finset.mem_map_of_mem _ (Finset.mem_univ x)
  exact (congrFun (Finset.orderEmbOfFin_unique hcard.symm hf g.strictMono) i).trans
    (congrArg (fun f : Fin S.card ↪o Fin n ↦ f (i.cast hcard))
      (enumFinset_eq_orderEmbOfFin S)).symm
private lemma finset_card_four_eq {n : ℕ} {S : Finset (Fin n)} (h4 : S.card = 4) :
    S = {enumFinset S ⟨0, by omega⟩, enumFinset S ⟨1, by omega⟩,
      enumFinset S ⟨2, by omega⟩, enumFinset S ⟨3, by omega⟩} := by
  nth_rw 1 [← map_univ_enumFinset S]; ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
  · subst hi; rcases i with ⟨k, hk⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
/-- Linear extensions of `egPOP`, its `21` occurrences in `3472615`, and its avoidance by
`132456`. -/
theorem example1_6_egPOP :
    egPOP.linearExtensions = egPOPLinearExtList ∧ egPOP.linearExtensions.card = 12 ∧
      perm3472615.ContainsPOP egPOP ∧ (egPOPOccurrences perm3472615).card = 21 ∧
      perm132456.AvoidsPOP egPOP := by
  have hext : egPOP.linearExtensions = egPOPLinearExtList := (Finset.eq_of_subset_of_card_le
    (by rw [egPOP_def]; decide)
    (by rw [egPOP_def, card_linearExtensions_popFourFirstGtThird]; decide)).symm
  have hocc : (egPOPOccurrences perm3472615).card = 21 := by
    let π := perm3472615
    let Sset : Finset (Fin π.size × Fin π.size × Fin π.size × Fin π.size) :=
      Finset.univ.filter fun q ↦
        q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 ∧ π.perm q.2.2.1 < π.perm q.1
    have hbij : (egPOPOccurrences π).card = Sset.card := by
      refine Finset.card_bij (fun S hS ↦
        let h4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
        (enumFinset S ⟨0, by omega⟩, enumFinset S ⟨1, by omega⟩,
         enumFinset S ⟨2, by omega⟩, enumFinset S ⟨3, by omega⟩))
        (fun S hS ↦ ?_) (fun S₁ h₁ S₂ h₂ heq ↦ ?_) (fun q hq ↦ ?_)
      · have h4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
        have hlt := (Finset.mem_filter.mp hS).2; simp only [h4, ↓reduceDIte] at hlt
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (enumFinset S).strictMono (by simp [Fin.lt_def]),
          (enumFinset S).strictMono (by simp [Fin.lt_def]),
          (enumFinset S).strictMono (by simp [Fin.lt_def]), hlt⟩
      · have h4₁ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h₁).1).2
        have h4₂ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h₂).1).2
        simp only [Prod.mk.injEq] at heq
        rw [finset_card_four_eq h4₁, finset_card_four_eq h4₂, heq.1, heq.2.1, heq.2.2.1, heq.2.2.2]
      · rcases (Finset.mem_filter.mp hq).2 with ⟨h12, h23, h34, hperm⟩
        let f : Fin 4 → Fin π.size := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
        have hf : StrictMono f := fun i j hij ↦ by
          simp only [Fin.lt_def] at h12 h23 h34
          fin_cases i <;> fin_cases j <;>
            first | exact absurd hij (by decide) | (dsimp [f]; simp only [Fin.lt_def]; omega)
        let emb := OrderEmbedding.ofStrictMono f hf
        let S : Finset (Fin π.size) := Finset.univ.map emb.toEmbedding
        have hS4 : S.card = 4 := by simp [S]
        have e_at : ∀ i : Fin 4, enumFinset S (i.cast hS4.symm) = f i := fun i ↦ by
          simpa [emb] using (congrArg (fun g : Fin 4 ↪o Fin π.size ↦ g i)
            (eq_enumFinset_of_map_eq emb hS4.symm rfl)).symm
        refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS4⟩,
          ?_⟩, Prod.ext (e_at 0) (Prod.ext (e_at 1) (Prod.ext (e_at 2) (e_at 3)))⟩
        simp only [hS4, ↓reduceDIte]
        rw [show (⟨2, by omega⟩ : Fin S.card) = (2 : Fin 4).cast hS4.symm from rfl, e_at 2,
          show (⟨0, by omega⟩ : Fin S.card) = (0 : Fin 4).cast hS4.symm from rfl, e_at 0]
        exact hperm
    have hsum_d : ∀ a b c : Fin π.size,
        (∑ d : Fin π.size, if a < b ∧ b < c ∧ c < d ∧ π.perm c < π.perm a then 1 else 0) =
          if a < b ∧ b < c ∧ π.perm c < π.perm a then (Finset.Ioi c).card else 0 := by
      intro a b c; rw [← Finset.card_filter]; split_ifs with h
      · congr 1; ext d; simp [h]
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun d _ hd ↦ h ⟨hd.1, hd.2.1, hd.2.2.2⟩
    exact hbij.trans (by
      rw [show Sset.card = ∑ a : Fin π.size, ∑ b : Fin π.size, ∑ c : Fin π.size,
        if a < b ∧ b < c ∧ π.perm c < π.perm a then (Finset.Ioi c).card else 0 by
          simp only [Sset, Finset.card_filter, Fintype.sum_prod_type, hsum_d]]; decide)
  exact ⟨hext, by rw [hext]; decide,
    by rw [egPOP_def]; exact containsPOP_popFourFirstGtThird_ofList_3472615,
    hocc, by rw [egPOP_def]; decide⟩
/-- Permutation classes are downward closed under pattern containment, and short-length
avoidance sets have factorial cardinality. -/
theorem avoidance_class_and_short_length {n : ℕ} (hn : 1 ≤ n)
    {P : PartiallyOrderedPattern} (hP : n < P.size)
    {B : Finset PatternPerm} (hB : ∀ σ ∈ B, n < σ.size) :
    (∀ {τ π : PatternPerm}, τ ≤ π → π.AvoidsPOP P → τ.AvoidsPOP P) ∧
      (avoidsPOPOfSize n P).card = n.factorial ∧
      (avoidsFinsetOfSize n B).card = n.factorial :=
  ⟨fun hle h ↦ h.anti_left hle, card_avoidsPOPOfSize_of_lt hn hP,
    card_avoidsFinsetOfSize_of_lt hn hB⟩

end SectionOnePreliminaries

/-! ### Subsection 1.5: Permutation Matrices, Pattern Matrices, and Matrix Weight -/

section MatricesAndWeight

/-- The `n × n` binary permutation matrix `M(π)` with `(M(π))_{n - i + 1, j} = 1 ↔ π_j = i`
(in 0-indexed coordinates, `r = (π.perm c).rev`). -/
def permMatrix (π : PatternPerm) : Matrix (Fin π.size) (Fin π.size) ℕ :=
  Matrix.of fun r c ↦ if r = (π.perm c).rev then 1 else 0
theorem permMatrix_def (π : PatternPerm) :
    permMatrix π = Matrix.of fun r c ↦ if r = (π.perm c).rev then 1 else 0 := by rfl
@[simp, grind =] theorem permMatrix_apply (π : PatternPerm) (r c : Fin π.size) :
    permMatrix π r c = if r = (π.perm c).rev then 1 else 0 := by rfl
theorem permMatrix_apply_eq_one_iff {π : PatternPerm} {r c : Fin π.size} :
    permMatrix π r c = 1 ↔ π.perm c = r.rev := by
  rw [permMatrix_apply]; split_ifs with h
  · simp [h]
  · simp [Fin.ext_iff, Fin.val_rev] at h ⊢; omega
theorem permMatrix_apply_ne_zero_iff {π : PatternPerm} {r c : Fin π.size} :
    permMatrix π r c ≠ 0 ↔ π.perm c = r.rev := by
  rw [permMatrix_apply]; split_ifs with h
  · simp [h]
  · simp [Fin.ext_iff, Fin.val_rev] at h ⊢; omega
/-- The `n × n` pattern matrix `M'(π)` replacing each `1` in `M(π)` by its 1-indexed value
`i = (π.perm c).val + 1`. -/
def patternMatrix (π : PatternPerm) : Matrix (Fin π.size) (Fin π.size) ℕ :=
  Matrix.of fun r c ↦ if r = (π.perm c).rev then (π.perm c).val + 1 else 0
theorem patternMatrix_def (π : PatternPerm) : patternMatrix π =
    Matrix.of fun r c ↦ if r = (π.perm c).rev then (π.perm c).val + 1 else 0 := by rfl
@[simp, grind =] theorem patternMatrix_apply (π : PatternPerm) (r c : Fin π.size) :
    patternMatrix π r c = if r = (π.perm c).rev then (π.perm c).val + 1 else 0 := by rfl
/-- Explicit matrix evaluation for `permMatrix perm312` and `patternMatrix perm312`. -/
theorem example_permMatrix_and_patternMatrix_312 :
    permMatrix perm312 = Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]] ∧
      patternMatrix perm312 = Matrix.of ![![3, 0, 0], ![0, 0, 2], ![0, 1, 0]] := by
  constructor <;> ext r c <;> fin_cases r <;> fin_cases c <;> decide
/-- The weight `|A|` of a finite matrix `A`, defined as its number of nonzero entries. -/
def matrixWeight {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq R] [Zero R]
    (A : Matrix ι κ R) : ℕ :=
  (Finset.univ.filter fun p : ι × κ ↦ A p.1 p.2 ≠ 0).card
theorem matrixWeight_def {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq R] [Zero R]
    (A : Matrix ι κ R) :
    matrixWeight A = (Finset.univ.filter fun p : ι × κ ↦ A p.1 p.2 ≠ 0).card := by rfl
/-- A matrix of dimensions `m × n` is void if it has no rows (`m = 0`) or no columns (`n = 0`). -/
def IsVoidMatrix (m n : ℕ) : Prop := m = 0 ∨ n = 0
@[simp, grind =] theorem isVoidMatrix_iff (m n : ℕ) : IsVoidMatrix m n ↔ m = 0 ∨ n = 0 := by rfl
/-- A matrix is trivial if its weight is `0`. -/
def IsTrivialMatrix {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq R] [Zero R]
    (A : Matrix ι κ R) : Prop := matrixWeight A = 0
@[simp, grind =] theorem isTrivialMatrix_iff {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq R] [Zero R] (A : Matrix ι κ R) :
    IsTrivialMatrix A ↔ matrixWeight A = 0 := by rfl
/-- A matrix is nontrivial if its weight is strictly positive. -/
def IsNontrivialMatrix {ι κ R : Type*} [Fintype ι] [Fintype κ] [DecidableEq R] [Zero R]
    (A : Matrix ι κ R) : Prop := 0 < matrixWeight A
@[simp, grind =] theorem isNontrivialMatrix_iff {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq R] [Zero R] (A : Matrix ι κ R) :
    IsNontrivialMatrix A ↔ 0 < matrixWeight A := by rfl
theorem isNontrivialMatrix_iff_not_isTrivialMatrix {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq R] [Zero R] (A : Matrix ι κ R) :
    IsNontrivialMatrix A ↔ ¬ IsTrivialMatrix A := by
  rw [isNontrivialMatrix_iff, isTrivialMatrix_iff, Nat.pos_iff_ne_zero]
/-- A matrix is trivial if and only if all of its entries are `0`. -/
theorem isTrivialMatrix_iff_forall_eq_zero {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq R] [Zero R] (A : Matrix ι κ R) :
    IsTrivialMatrix A ↔ ∀ i j, A i j = 0 := by
  rw [isTrivialMatrix_iff, matrixWeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact ⟨fun h i j ↦ not_ne_iff.mp (h (Finset.mem_univ (i, j))),
    fun h ⟨i, j⟩ _ ↦ not_not.mpr (h i j)⟩
/-- Every void matrix is trivial. -/
theorem isTrivialMatrix_of_isVoidMatrix {m n : ℕ} {R : Type*} [DecidableEq R] [Zero R]
    (h : IsVoidMatrix m n) (A : Matrix (Fin m) (Fin n) R) : IsTrivialMatrix A := by
  rw [isTrivialMatrix_iff_forall_eq_zero]
  intro i j; rcases h with rfl | rfl <;> [exact Fin.elim0 i; exact Fin.elim0 j]

/-- The weight of `permMatrix π` equals `π.size`, and every row and column has weight `1`. -/
theorem permMatrix_weights (π : PatternPerm) :
    matrixWeight (permMatrix π) = π.size ∧
      (∀ r : Fin π.size,
        (Finset.univ.filter fun c : Fin π.size ↦ permMatrix π r c ≠ 0).card = 1) ∧
      (∀ c : Fin π.size,
        (Finset.univ.filter fun r : Fin π.size ↦ permMatrix π r c ≠ 0).card = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [matrixWeight_def]
    refine (Finset.card_bij (fun p _ ↦ p.2) (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ hcol ↦ ?_) (fun c _ ↦ ⟨((π.perm c).rev, c), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, permMatrix_apply_ne_zero_iff.mpr (by simp)⟩, rfl⟩)).trans
      (by rw [Finset.card_univ, Fintype.card_fin])
    have h1 := permMatrix_apply_ne_zero_iff.mp (Finset.mem_filter.mp hp₁).2
    have h2 := permMatrix_apply_ne_zero_iff.mp (Finset.mem_filter.mp hp₂).2
    exact Prod.ext (Fin.rev_injective (h1.symm.trans (congrArg π.perm hcol ▸ h2))) hcol
  · intro r
    have hf : Finset.univ.filter (fun c : Fin π.size ↦ permMatrix π r c ≠ 0) =
        {π.perm.symm r.rev} := by
      ext c; rw [Finset.mem_filter, Finset.mem_singleton, permMatrix_apply_ne_zero_iff]
      simp only [Finset.mem_univ, true_and]; rw [eq_comm, Equiv.eq_symm_apply, eq_comm]
    rw [hf, Finset.card_singleton]
  · intro c
    have hf : Finset.univ.filter (fun r : Fin π.size ↦ permMatrix π r c ≠ 0) =
        {(π.perm c).rev} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, permMatrix_apply_ne_zero_iff,
        Finset.mem_singleton, eq_comm, Fin.rev_eq_iff]
    rw [hf, Finset.card_singleton]

end MatricesAndWeight

/-! ### Subsection 1.6: Lattice Matrices, Proposition 1.2, and Definition 1.10 -/

section LatticeMatrices

private def sentinelMap {m n : ℕ} (g : Fin m → Fin n) (k : Fin (m + 2)) : ℤ :=
  if h0 : k.val = 0 then -1
  else if _ : k.val ≤ m then ((g ⟨k.val - 1, by omega⟩).val : ℤ)
  else (n : ℤ)

private lemma sentinelMap_strictMono {m n : ℕ} {g : Fin m → Fin n} (hg : StrictMono g) :
    StrictMono (sentinelMap g) := by
  intro a b hab; have ha := a.isLt; have hb := b.isLt; have hlt : a.val < b.val := hab
  dsimp only [sentinelMap]; split_ifs
  all_goals try omega
  exact Int.ofNat_lt.mpr (hg (Fin.lt_def.mpr (by dsimp only; omega)))

private lemma sentinelMap_bounds {m n : ℕ} (g : Fin m → Fin n) (k : Fin (m + 2)) :
    -1 ≤ sentinelMap g k ∧ sentinelMap g k ≤ n := by
  dsimp only [sentinelMap]; split_ifs
  · exact ⟨le_refl _, by omega⟩
  · have := (g ⟨k.val - 1, by omega⟩).isLt; omega
  · exact ⟨by omega, le_refl _⟩

private lemma exists_sentinel_gap {m n : ℕ} {g : Fin m → Fin n} (hg : StrictMono g)
    (_hn : 0 < n) (x : Fin n) :
    (∃ k : Fin m, g k = x) ∨
      ∃! t : Fin (m + 1), sentinelMap g t.castSucc < (x.val : ℤ) ∧
        (x.val : ℤ) < sentinelMap g t.succ := by
  by_cases hx : ∃ k : Fin m, g k = x
  · exact Or.inl hx
  · right
    have hnot : ∀ k : Fin m, (g k).val ≠ x.val := fun k h ↦ hx ⟨k, Fin.ext h⟩
    let S : Finset (Fin (m + 2)) := Finset.univ.filter fun k ↦ (x.val : ℤ) < sentinelMap g k
    have hlast : Fin.last (m + 1) ∈ S := by simp [S, sentinelMap, x.isLt]
    let k₀ : Fin (m + 2) := S.min' ⟨Fin.last (m + 1), hlast⟩
    have hk₀_mem : (x.val : ℤ) < sentinelMap g k₀ :=
      (Finset.mem_filter.mp (S.min'_mem ⟨Fin.last (m + 1), hlast⟩)).2
    have hk₀_pos : 0 < k₀.val := by
      by_contra h0
      have hk0 : k₀ = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      rw [hk0, show sentinelMap g 0 = -1 from rfl] at hk₀_mem; omega
    let t : Fin (m + 1) := ⟨k₀.val - 1, by have := k₀.isLt; omega⟩
    have hlt_hi : (x.val : ℤ) < sentinelMap g t.succ :=
      (Fin.ext (by dsimp [t]; omega) : t.succ = k₀) ▸ hk₀_mem
    have hlt_lo : sentinelMap g t.castSucc < (x.val : ℤ) := by
      have hmin : ¬ (x.val : ℤ) < sentinelMap g t.castSucc := fun hlt ↦
        absurd (show t.castSucc.val < k₀.val by dsimp [t]; omega)
          (not_lt_of_ge (Fin.le_def.mp (S.min'_le t.castSucc
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))))
      have hne : sentinelMap g t.castSucc ≠ (x.val : ℤ) := by
        dsimp only [sentinelMap]; split_ifs with h1 h2
        · omega
        · intro heq; exact hnot ⟨t.castSucc.val - 1, by omega⟩ (Int.ofNat.inj heq)
        · have := t.isLt; simp [Fin.val_castSucc] at h2; omega
      omega
    refine ⟨t, ⟨hlt_lo, hlt_hi⟩, fun t' ht' ↦ by_contra fun hne ↦ ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := (sentinelMap_strictMono hg).monotone (show t'.succ ≤ t.castSucc from
        Fin.le_def.mpr (by rw [Fin.lt_def] at hlt; simp; omega)); omega
    · have := (sentinelMap_strictMono hg).monotone (show t.succ ≤ t'.castSucc from
        Fin.le_def.mpr (by rw [Fin.lt_def] at hlt; simp; omega)); omega

/-- The sorted values `{π(e(r)) | r : Fin p.size}` of an embedding `e : PatternEmbedding p π`,
indexed from smallest (`k = 0`) to largest (`k = p.size - 1`). -/
def valPoint {p π : PatternPerm} (e : PatternEmbedding p π) (k : Fin p.size) : Fin π.size :=
  π.perm (e (p.perm.symm k))
theorem valPoint_def {p π : PatternPerm} (e : PatternEmbedding p π) (k : Fin p.size) :
    valPoint e k = π.perm (e (p.perm.symm k)) := by rfl
theorem valPoint_strictMono {p π : PatternPerm} (e : PatternEmbedding p π) :
    StrictMono (valPoint e) := fun _ _ hab ↦ by
  rw [valPoint_def, valPoint_def, e.perm_apply_lt_iff]; simpa using hab
@[simp, grind =] theorem valPoint_perm {p π : PatternPerm} (e : PatternEmbedding p π)
    (r : Fin p.size) : valPoint e (p.perm r) = π.perm (e r) := by simp [valPoint_def]

/-- Sentinel-extended column positions `embedCol e : Fin (p.size + 2) → ℤ`:
`0 ↦ -1`, `t + 1 ↦ (e t).val`, `p.size + 1 ↦ π.size`. -/
def embedCol {p π : PatternPerm} (e : PatternEmbedding p π) : Fin (p.size + 2) → ℤ := sentinelMap e
@[simp, grind =] theorem embedCol_zero {p π : PatternPerm} (e : PatternEmbedding p π) :
    embedCol e 0 = -1 := by rfl
@[simp, grind =] theorem embedCol_last {p π : PatternPerm} (e : PatternEmbedding p π) :
    embedCol e (Fin.last (p.size + 1)) = π.size := by simp [embedCol, sentinelMap]
@[simp, grind =] theorem embedCol_inner {p π : PatternPerm} (e : PatternEmbedding p π)
    (t : Fin p.size) : embedCol e ⟨t.val + 1, by omega⟩ = (e t).val := by
  have ht := t.isLt; simp [embedCol, sentinelMap, show t.val + 1 ≤ p.size by omega]
theorem embedCol_strictMono {p π : PatternPerm} (e : PatternEmbedding p π) :
    StrictMono (embedCol e) := sentinelMap_strictMono e.strictMono
theorem embedCol_ge_neg_one {p π : PatternPerm} (e : PatternEmbedding p π)
    (k : Fin (p.size + 2)) : -1 ≤ embedCol e k := (sentinelMap_bounds e k).1
theorem embedCol_le_size {p π : PatternPerm} (e : PatternEmbedding p π)
    (k : Fin (p.size + 2)) : embedCol e k ≤ π.size := (sentinelMap_bounds e k).2

/-- Sentinel-extended sorted value positions `embedVal e : Fin (p.size + 2) → ℤ`:
`0 ↦ -1`, `k + 1 ↦ (valPoint e k).val`, `p.size + 1 ↦ π.size`. -/
def embedVal {p π : PatternPerm} (e : PatternEmbedding p π) : Fin (p.size + 2) → ℤ :=
  sentinelMap (valPoint e)
@[simp, grind =] theorem embedVal_zero {p π : PatternPerm} (e : PatternEmbedding p π) :
    embedVal e 0 = -1 := by rfl
@[simp, grind =] theorem embedVal_last {p π : PatternPerm} (e : PatternEmbedding p π) :
    embedVal e (Fin.last (p.size + 1)) = π.size := by simp [embedVal, sentinelMap]
@[simp, grind =] theorem embedVal_inner {p π : PatternPerm} (e : PatternEmbedding p π)
    (k : Fin p.size) : embedVal e ⟨k.val + 1, by omega⟩ = (valPoint e k).val := by
  have hk := k.isLt; simp [embedVal, sentinelMap, show k.val + 1 ≤ p.size by omega]
theorem embedVal_strictMono {p π : PatternPerm} (e : PatternEmbedding p π) :
    StrictMono (embedVal e) := sentinelMap_strictMono (valPoint_strictMono e)
theorem embedVal_ge_neg_one {p π : PatternPerm} (e : PatternEmbedding p π)
    (k : Fin (p.size + 2)) : -1 ≤ embedVal e k := (sentinelMap_bounds (valPoint e) k).1
theorem embedVal_le_size {p π : PatternPerm} (e : PatternEmbedding p π)
    (k : Fin (p.size + 2)) : embedVal e k ≤ π.size := (sentinelMap_bounds (valPoint e) k).2

/-- Columns of `M(π)` belonging to block column `t : Fin (p.size + 1)` (left to right). -/
def blockCols {p π : PatternPerm} (e : PatternEmbedding p π)
    (t : Fin (p.size + 1)) : Finset (Fin π.size) :=
  Finset.univ.filter fun c ↦ embedCol e t.castSucc < (c.val : ℤ) ∧ (c.val : ℤ) < embedCol e t.succ
theorem blockCols_def {p π : PatternPerm} (e : PatternEmbedding p π) (t : Fin (p.size + 1)) :
    blockCols e t = Finset.univ.filter fun c ↦
      embedCol e t.castSucc < (c.val : ℤ) ∧ (c.val : ℤ) < embedCol e t.succ := by rfl
@[simp, grind =] theorem mem_blockCols_iff {p π : PatternPerm} (e : PatternEmbedding p π)
    (t : Fin (p.size + 1)) (c : Fin π.size) : c ∈ blockCols e t ↔
      embedCol e t.castSucc < (c.val : ℤ) ∧ (c.val : ℤ) < embedCol e t.succ := by
  simp [blockCols_def]

theorem mem_blockCols_zero_iff {p π : PatternPerm} (e : PatternEmbedding p π) (c : Fin π.size) :
    c ∈ blockCols e 0 ↔ c < e ⟨0, p.size_pos⟩ := by
  rw [mem_blockCols_iff, show (0 : Fin (p.size + 1)).castSucc = 0 from rfl,
    show (0 : Fin (p.size + 1)).succ = ⟨1, by omega⟩ from rfl, embedCol_zero,
    embedCol_inner e ⟨0, p.size_pos⟩, Fin.lt_def]; omega

theorem mem_blockCols_last_iff {p π : PatternPerm} (e : PatternEmbedding p π) (c : Fin π.size) :
    c ∈ blockCols e (Fin.last p.size) ↔
      e ⟨p.size - 1, Nat.sub_lt p.size_pos Nat.one_pos⟩ < c := by
  rw [mem_blockCols_iff, show (Fin.last p.size : Fin (p.size + 1)).castSucc =
    ⟨(p.size - 1) + 1, by omega⟩ from Fin.ext (by have := p.size_pos; simp; omega),
    Fin.succ_last, embedCol_last, embedCol_inner e ⟨p.size - 1, Nat.sub_lt p.size_pos Nat.one_pos⟩,
    Fin.lt_def]; have := c.isLt; omega

theorem mem_blockCols_mid_iff {p π : PatternPerm} (e : PatternEmbedding p π)
    {t : ℕ} (ht0 : 0 < t) (ht : t < p.size) (c : Fin π.size) :
    c ∈ blockCols e ⟨t, by omega⟩ ↔ e ⟨t - 1, by omega⟩ < c ∧ c < e ⟨t, ht⟩ := by
  rw [mem_blockCols_iff, show (⟨t, by omega⟩ : Fin (p.size + 1)).castSucc =
    ⟨(t - 1) + 1, by omega⟩ from Fin.ext (by simp; omega),
    show (⟨t, by omega⟩ : Fin (p.size + 1)).succ = ⟨t + 1, by omega⟩ from rfl,
    embedCol_inner e ⟨t - 1, by omega⟩, embedCol_inner e ⟨t, ht⟩, Fin.lt_def, Fin.lt_def]; omega

/-- Permutation values belonging to top-to-bottom block row `s : Fin (p.size + 1)`. -/
def blockVals {p π : PatternPerm} (e : PatternEmbedding p π)
    (s : Fin (p.size + 1)) : Finset (Fin π.size) :=
  Finset.univ.filter fun v ↦
    embedVal e s.rev.castSucc < (v.val : ℤ) ∧ (v.val : ℤ) < embedVal e s.rev.succ
theorem blockVals_def {p π : PatternPerm} (e : PatternEmbedding p π) (s : Fin (p.size + 1)) :
    blockVals e s = Finset.univ.filter fun v ↦
      embedVal e s.rev.castSucc < (v.val : ℤ) ∧ (v.val : ℤ) < embedVal e s.rev.succ := by rfl
@[simp, grind =] theorem mem_blockVals_iff {p π : PatternPerm} (e : PatternEmbedding p π)
    (s : Fin (p.size + 1)) (v : Fin π.size) : v ∈ blockVals e s ↔
      embedVal e s.rev.castSucc < (v.val : ℤ) ∧ (v.val : ℤ) < embedVal e s.rev.succ := by
  simp [blockVals_def]

theorem mem_blockVals_zero_iff {p π : PatternPerm} (e : PatternEmbedding p π) (v : Fin π.size) :
    v ∈ blockVals e 0 ↔ valPoint e ⟨p.size - 1, Nat.sub_lt p.size_pos Nat.one_pos⟩ < v := by
  rw [mem_blockVals_iff, show (0 : Fin (p.size + 1)).rev.castSucc =
    ⟨(p.size - 1) + 1, by omega⟩ from Fin.ext (by have := p.size_pos; simp; omega),
    show (0 : Fin (p.size + 1)).rev.succ = Fin.last (p.size + 1) from Fin.ext (by simp),
    embedVal_last, embedVal_inner e ⟨p.size - 1, Nat.sub_lt p.size_pos Nat.one_pos⟩,
    Fin.lt_def]; have := v.isLt; omega

theorem mem_blockVals_last_iff {p π : PatternPerm} (e : PatternEmbedding p π) (v : Fin π.size) :
    v ∈ blockVals e (Fin.last p.size) ↔ v < valPoint e ⟨0, p.size_pos⟩ := by
  rw [mem_blockVals_iff, Fin.rev_last, show (0 : Fin (p.size + 1)).castSucc = 0 from rfl,
    show (0 : Fin (p.size + 1)).succ = ⟨1, by omega⟩ from rfl, embedVal_zero,
    embedVal_inner e ⟨0, p.size_pos⟩, Fin.lt_def]; omega

theorem mem_blockVals_mid_iff {p π : PatternPerm} (e : PatternEmbedding p π)
    {s : ℕ} (hs0 : 0 < s) (hs : s < p.size) (v : Fin π.size) :
    v ∈ blockVals e ⟨s, by omega⟩ ↔
      valPoint e ⟨p.size - s - 1, by omega⟩ < v ∧ v < valPoint e ⟨p.size - s, by omega⟩ := by
  rw [mem_blockVals_iff, show (⟨s, by omega⟩ : Fin (p.size + 1)).rev.castSucc =
    ⟨(p.size - s - 1) + 1, by omega⟩ from
      Fin.ext (by rw [Fin.val_castSucc, Fin.val_rev]; dsimp only; omega),
    show (⟨s, by omega⟩ : Fin (p.size + 1)).rev.succ = ⟨(p.size - s) + 1, by omega⟩ from
      Fin.ext (by rw [Fin.val_succ, Fin.val_rev]; dsimp only; omega),
    embedVal_inner e ⟨p.size - s - 1, by omega⟩, embedVal_inner e ⟨p.size - s, by omega⟩,
    Fin.lt_def, Fin.lt_def]; omega

/-- Rows of `M(π)` belonging to top-to-bottom block row `s : Fin (p.size + 1)`. -/
def blockRows {p π : PatternPerm} (e : PatternEmbedding p π)
    (s : Fin (p.size + 1)) : Finset (Fin π.size) :=
  Finset.univ.filter fun r ↦ r.rev ∈ blockVals e s
theorem blockRows_def {p π : PatternPerm} (e : PatternEmbedding p π) (s : Fin (p.size + 1)) :
    blockRows e s = Finset.univ.filter fun r ↦ r.rev ∈ blockVals e s := by rfl
@[simp, grind =] theorem mem_blockRows_iff {p π : PatternPerm} (e : PatternEmbedding p π)
    (s : Fin (p.size + 1)) (r : Fin π.size) :
    r ∈ blockRows e s ↔ r.rev ∈ blockVals e s := by simp [blockRows_def]

/-- Number of rows in block row `s` of `L_p(π)`. -/
@[expose] def blockRowHeight {p π : PatternPerm} (e : PatternEmbedding p π)
    (s : Fin (p.size + 1)) : ℕ := (blockRows e s).card
theorem blockRowHeight_def {p π : PatternPerm} (e : PatternEmbedding p π)
    (s : Fin (p.size + 1)) : blockRowHeight e s = (blockRows e s).card := by rfl

/-- Number of columns in block column `t` of `L_p(π)`. -/
@[expose] def blockColWidth {p π : PatternPerm} (e : PatternEmbedding p π)
    (t : Fin (p.size + 1)) : ℕ := (blockCols e t).card
theorem blockColWidth_def {p π : PatternPerm} (e : PatternEmbedding p π)
    (t : Fin (p.size + 1)) : blockColWidth e t = (blockCols e t).card := by rfl

/-- The `(s, t)` lattice block `α_{s+1, t+1}` of `L_p(π)` (top-to-bottom row `s`, left-to-right
column `t`), defined as the contiguous submatrix of `M(π)` on `blockRows e s × blockCols e t`. -/
def latticeBlock {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t : Fin (p.size + 1)) : Matrix (Fin (blockRowHeight e s)) (Fin (blockColWidth e t)) ℕ :=
  (permMatrix π).submatrix (enumFinset (blockRows e s)) (enumFinset (blockCols e t))
theorem latticeBlock_def {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t : Fin (p.size + 1)) : latticeBlock e s t =
      (permMatrix π).submatrix (enumFinset (blockRows e s)) (enumFinset (blockCols e t)) := by rfl
@[simp, grind =] theorem latticeBlock_apply {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t : Fin (p.size + 1)) (a : Fin (blockRowHeight e s)) (b : Fin (blockColWidth e t)) :
    latticeBlock e s t a b =
      permMatrix π (enumFinset (blockRows e s) a) (enumFinset (blockCols e t) b) := by rfl

/-- The weight `|α_{s+1, t+1}|` of the `(s, t)` block of `L_p(π)`. -/
def latticeBlockWeight {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t : Fin (p.size + 1)) : ℕ := matrixWeight (latticeBlock e s t)
theorem latticeBlockWeight_def {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t : Fin (p.size + 1)) :
    latticeBlockWeight e s t = matrixWeight (latticeBlock e s t) := by rfl

/-- Membership predicate for a column `c : Fin π.size` whose point `(π(c), c)` lies in block
`(s, t)` of `L_p(π)`. -/
def BlockPointMem {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t : Fin (p.size + 1)) (c : Fin π.size) : Prop :=
  c ∈ blockCols e t ∧ π.perm c ∈ blockVals e s
@[simp, grind =] theorem blockPointMem_iff {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t : Fin (p.size + 1)) (c : Fin π.size) :
    BlockPointMem e s t c ↔ c ∈ blockCols e t ∧ π.perm c ∈ blockVals e s := by rfl
instance instDecidableBlockPointMem {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t : Fin (p.size + 1)) (c : Fin π.size) : Decidable (BlockPointMem e s t c) :=
  decidable_of_iff _ (blockPointMem_iff e s t c).symm

theorem blockCols_lt_of_lt {p π : PatternPerm} (e : PatternEmbedding p π)
    {t₁ t₂ : Fin (p.size + 1)} (hlt : t₁ < t₂) {c₁ c₂ : Fin π.size}
    (hc₁ : c₁ ∈ blockCols e t₁) (hc₂ : c₂ ∈ blockCols e t₂) : c₁ < c₂ := by
  rw [mem_blockCols_iff] at hc₁ hc₂; rw [Fin.lt_def] at hlt
  have hm := (embedCol_strictMono e).monotone (show t₁.succ ≤ t₂.castSucc from
    Fin.le_def.mpr (by simp [Fin.val_succ, Fin.val_castSucc]; omega))
  exact Fin.lt_def.mpr (by omega)

theorem blockVals_lt_of_lt {p π : PatternPerm} (e : PatternEmbedding p π)
    {s₁ s₂ : Fin (p.size + 1)} (hlt : s₁ < s₂) {v₁ v₂ : Fin π.size}
    (hv₁ : v₁ ∈ blockVals e s₁) (hv₂ : v₂ ∈ blockVals e s₂) : v₂ < v₁ := by
  rw [mem_blockVals_iff] at hv₁ hv₂; rw [Fin.lt_def] at hlt
  have hm := (embedVal_strictMono e).monotone (show s₂.rev.succ ≤ s₁.rev.castSucc from
    Fin.le_def.mpr (by simp [Fin.val_succ, Fin.val_castSucc, Fin.val_rev]; omega))
  exact Fin.lt_def.mpr (by omega)

theorem blockCols_pairwise_disjoint {p π : PatternPerm} (e : PatternEmbedding p π) :
    Pairwise fun t₁ t₂ : Fin (p.size + 1) ↦ Disjoint (blockCols e t₁) (blockCols e t₂) :=
  fun _ _ hne ↦ Finset.disjoint_left.mpr fun _ hc₁ hc₂ ↦ (lt_or_gt_of_ne hne).elim
    (fun h ↦ (blockCols_lt_of_lt e h hc₁ hc₂).ne rfl)
    (fun h ↦ (blockCols_lt_of_lt e h hc₂ hc₁).ne rfl)

theorem blockVals_pairwise_disjoint {p π : PatternPerm} (e : PatternEmbedding p π) :
    Pairwise fun s₁ s₂ : Fin (p.size + 1) ↦ Disjoint (blockVals e s₁) (blockVals e s₂) :=
  fun _ _ hne ↦ Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ (lt_or_gt_of_ne hne).elim
    (fun h ↦ (blockVals_lt_of_lt e h hv₁ hv₂).ne rfl)
    (fun h ↦ (blockVals_lt_of_lt e h hv₂ hv₁).ne rfl)

/-- Every column `c : Fin π.size` is either a pattern column `e k` or belongs to a unique
block column `t`. -/
theorem exists_mem_img_or_blockCols {p π : PatternPerm} (e : PatternEmbedding p π)
    (c : Fin π.size) :
    c ∈ e.img ∨ ∃! t : Fin (p.size + 1), c ∈ blockCols e t := by
  rcases exists_sentinel_gap e.strictMono π.size_pos c with ⟨k, hk⟩ | ⟨t, ht, huniq⟩
  · exact Or.inl (PatternEmbedding.mem_img.mpr ⟨k, hk⟩)
  · exact Or.inr ⟨t, (mem_blockCols_iff e t c).mpr ht,
      fun t' ht' ↦ huniq t' ((mem_blockCols_iff e t' c).mp ht')⟩

/-- Every value `v : Fin π.size` is either a pattern value `valPoint e k` or belongs to a
unique block row value set `blockVals e s`. -/
theorem exists_valPoint_or_blockVals {p π : PatternPerm} (e : PatternEmbedding p π)
    (v : Fin π.size) :
    (∃ k : Fin p.size, valPoint e k = v) ∨ ∃! s : Fin (p.size + 1), v ∈ blockVals e s := by
  rcases exists_sentinel_gap (valPoint_strictMono e) π.size_pos v with ⟨k, hk⟩ | ⟨r, hr, huniq⟩
  · exact Or.inl ⟨k, hk⟩
  · refine Or.inr ⟨r.rev, (mem_blockVals_iff e r.rev v).mpr (by simpa [embedVal] using hr),
      fun s' hs' ↦ ?_⟩
    exact Fin.rev_injective
      (by simpa [embedVal] using huniq s'.rev ((mem_blockVals_iff e s' v).mp hs'))

/-- Weight of `latticeBlock e s t` equals the number of columns `c` whose point lies in
block `(s, t)`. -/
theorem latticeBlockWeight_eq_card_points {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t : Fin (p.size + 1)) : latticeBlockWeight e s t =
      (Finset.univ.filter fun c : Fin π.size ↦ BlockPointMem e s t c).card := by
  rw [latticeBlockWeight_def, matrixWeight_def]
  refine Finset.card_bij (fun q _ ↦ enumFinset (blockCols e t) q.2)
    (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_) (fun c hc ↦ ?_)
  · have hnz := permMatrix_apply_ne_zero_iff.mp (by
      simpa [latticeBlock_apply] using (Finset.mem_filter.mp hq).2)
    have hrow := enumFinset_mem (blockRows e s) q.1; rw [mem_blockRows_iff, ← hnz] at hrow
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (blockPointMem_iff e s t _).mpr ⟨enumFinset_mem (blockCols e t) q.2, hrow⟩⟩
  · have h1 := permMatrix_apply_ne_zero_iff.mp (by
      simpa [latticeBlock_apply] using (Finset.mem_filter.mp hq₁).2)
    have h2 := permMatrix_apply_ne_zero_iff.mp (by
      simpa [latticeBlock_apply] using (Finset.mem_filter.mp hq₂).2)
    exact Prod.ext ((enumFinset (blockRows e s)).injective
      (Fin.rev_injective (h1.symm.trans (congrArg π.perm heq ▸ h2))))
      ((enumFinset (blockCols e t)).injective heq)
  · have hpt := (blockPointMem_iff e s t c).mp (Finset.mem_filter.mp hc).2
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp (by
      simpa [map_univ_enumFinset] using hpt.1 :
        c ∈ Finset.univ.map (enumFinset (blockCols e t)).toEmbedding)
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp (by
      rw [map_univ_enumFinset, mem_blockRows_iff, Fin.rev_rev]; exact hpt.2 :
        (π.perm c).rev ∈ Finset.univ.map (enumFinset (blockRows e s)).toEmbedding)
    have ha' : enumFinset (blockRows e s) a = (π.perm c).rev := ha
    have hb' : enumFinset (blockCols e t) b = c := hb
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [latticeBlock_apply, permMatrix_apply_ne_zero_iff, ha', hb', Fin.rev_rev]⟩, hb⟩

@[simp, grind =] theorem latticeBlockWeight_pos_iff {p π : PatternPerm}
    (e : PatternEmbedding p π) (s t : Fin (p.size + 1)) :
    0 < latticeBlockWeight e s t ↔ ∃ c : Fin π.size, BlockPointMem e s t c := by
  rw [latticeBlockWeight_eq_card_points, Finset.card_pos, Finset.Nonempty]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem isNontrivialMatrix_latticeBlock_iff {p π : PatternPerm}
    (e : PatternEmbedding p π) (s t : Fin (p.size + 1)) :
    IsNontrivialMatrix (latticeBlock e s t) ↔ ∃ c : Fin π.size, BlockPointMem e s t c := by
  rw [isNontrivialMatrix_iff, ← latticeBlockWeight_def, latticeBlockWeight_pos_iff]

@[simp, grind =] theorem latticeBlockWeight_eq_zero_iff {p π : PatternPerm}
    (e : PatternEmbedding p π) (s t : Fin (p.size + 1)) :
    latticeBlockWeight e s t = 0 ↔ ∀ c : Fin π.size, ¬ BlockPointMem e s t c := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, latticeBlockWeight_pos_iff]
  push Not; rfl

theorem isTrivialMatrix_latticeBlock_iff {p π : PatternPerm}
    (e : PatternEmbedding p π) (s t : Fin (p.size + 1)) :
    IsTrivialMatrix (latticeBlock e s t) ↔ ∀ c : Fin π.size, ¬ BlockPointMem e s t c := by
  rw [isTrivialMatrix_iff, ← latticeBlockWeight_def, latticeBlockWeight_eq_zero_iff]

/-- If `latticeBlockWeight e s t ≥ 2`, the block contains at least two distinct columns
`c₁ < c₂`. -/
theorem exists_lt_of_two_le_latticeBlockWeight {p π : PatternPerm} (e : PatternEmbedding p π)
    {s t : Fin (p.size + 1)} (h : 2 ≤ latticeBlockWeight e s t) :
    ∃ c₁ c₂ : Fin π.size, c₁ < c₂ ∧ BlockPointMem e s t c₁ ∧ BlockPointMem e s t c₂ := by
  have h1 : 1 < (Finset.univ.filter fun c : Fin π.size ↦ BlockPointMem e s t c).card := by
    rw [← latticeBlockWeight_eq_card_points]; omega
  rcases Finset.one_lt_card.mp h1 with ⟨c₁, hc₁, c₂, hc₂, hne⟩
  have hm₁ := (Finset.mem_filter.mp hc₁).2; have hm₂ := (Finset.mem_filter.mp hc₂).2
  rcases lt_or_gt_of_ne hne with hlt | hlt
  exacts [⟨c₁, c₂, hlt, hm₁, hm₂⟩, ⟨c₂, c₁, hlt, hm₂, hm₁⟩]

private lemma emb_notMem_blockCols {p π : PatternPerm} (e : PatternEmbedding p π)
    (t : Fin (p.size + 1)) (k : Fin p.size) : e k ∉ blockCols e t := by
  intro hm; rw [mem_blockCols_iff, ← embedCol_inner e k] at hm
  have h1 := (embedCol_strictMono e).lt_iff_lt.mp hm.1
  have h2 := (embedCol_strictMono e).lt_iff_lt.mp hm.2
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2; omega

private lemma valPoint_notMem_blockVals {p π : PatternPerm} (e : PatternEmbedding p π)
    (s : Fin (p.size + 1)) (k : Fin p.size) : valPoint e k ∉ blockVals e s := by
  intro hm; rw [mem_blockVals_iff, ← embedVal_inner e k] at hm
  have h1 := (embedVal_strictMono e).lt_iff_lt.mp hm.1
  have h2 := (embedVal_strictMono e).lt_iff_lt.mp hm.2
  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h2; omega

/-- Total weight across all `(p.size + 1) × (p.size + 1)` lattice blocks equals
`π.size - p.size`. -/
theorem sum_latticeBlockWeight_eq {p π : PatternPerm} (e : PatternEmbedding p π) :
    ∑ s : Fin (p.size + 1), ∑ t : Fin (p.size + 1), latticeBlockWeight e s t =
      π.size - p.size := by
  have hoff : (Finset.univ \ e.img).card = π.size - p.size := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      e.card_img]
  rw [← hoff]; simp_rw [latticeBlockWeight_eq_card_points, ← Finset.sum_product']
  rw [Finset.univ_product_univ, ← Finset.card_biUnion]
  · congr 1; ext c
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
      blockPointMem_iff, Prod.exists, Finset.mem_sdiff]
    refine ⟨fun ⟨s, t, hc, _⟩ himg ↦ ?_, fun hnot ↦ ?_⟩
    · rcases PatternEmbedding.mem_img.mp himg with ⟨k, rfl⟩
      exact emb_notMem_blockCols e t k hc
    · rcases exists_mem_img_or_blockCols e c with hcimg | ⟨t, ht, _⟩
      · exact absurd hcimg hnot
      · rcases exists_valPoint_or_blockVals e (π.perm c) with ⟨k, hk⟩ | ⟨s, hs, _⟩
        · rw [valPoint_def] at hk
          exact absurd (PatternEmbedding.mem_img.mpr ⟨p.perm.symm k, π.perm.injective hk⟩) hnot
        · exact ⟨s, t, ht, hs⟩
  · intro ⟨s₁, t₁⟩ _ ⟨s₂, t₂⟩ _ hne; refine Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ hne ?_
    have h1 := (Finset.mem_filter.mp hc₁).2; have h2 := (Finset.mem_filter.mp hc₂).2
    exact Prod.ext (by_contra fun hsne ↦ Finset.disjoint_left.mp
      (blockVals_pairwise_disjoint e hsne) h1.2 h2.2) (by_contra fun htne ↦
      Finset.disjoint_left.mp (blockCols_pairwise_disjoint e htne) h1.1 h2.1)

/-- Vertical bar submatrix in pattern column `e k` and block row `s`. -/
def verticalBar {p π : PatternPerm} (e : PatternEmbedding p π)
    (k : Fin p.size) (s : Fin (p.size + 1)) : Matrix (Fin (blockRowHeight e s)) (Fin 1) ℕ :=
  (permMatrix π).submatrix (enumFinset (blockRows e s)) (fun _ ↦ e k)
theorem verticalBar_def {p π : PatternPerm} (e : PatternEmbedding p π)
    (k : Fin p.size) (s : Fin (p.size + 1)) : verticalBar e k s =
      (permMatrix π).submatrix (enumFinset (blockRows e s)) (fun _ ↦ e k) := by rfl
@[simp, grind =] theorem verticalBar_apply {p π : PatternPerm} (e : PatternEmbedding p π)
    (k : Fin p.size) (s : Fin (p.size + 1)) (a : Fin (blockRowHeight e s)) (j : Fin 1) :
    verticalBar e k s a j = permMatrix π (enumFinset (blockRows e s) a) (e k) := by rfl

/-- Horizontal bar submatrix in pattern row `(π.perm (e k)).rev` and block column `t`. -/
def horizontalBar {p π : PatternPerm} (e : PatternEmbedding p π)
    (k : Fin p.size) (t : Fin (p.size + 1)) : Matrix (Fin 1) (Fin (blockColWidth e t)) ℕ :=
  (permMatrix π).submatrix (fun _ ↦ (π.perm (e k)).rev) (enumFinset (blockCols e t))
theorem horizontalBar_def {p π : PatternPerm} (e : PatternEmbedding p π)
    (k : Fin p.size) (t : Fin (p.size + 1)) : horizontalBar e k t =
      (permMatrix π).submatrix (fun _ ↦ (π.perm (e k)).rev) (enumFinset (blockCols e t)) := by rfl
@[simp, grind =] theorem horizontalBar_apply {p π : PatternPerm} (e : PatternEmbedding p π)
    (k : Fin p.size) (t : Fin (p.size + 1)) (i : Fin 1) (b : Fin (blockColWidth e t)) :
    horizontalBar e k t i b = permMatrix π (π.perm (e k)).rev (enumFinset (blockCols e t) b) := by
  rfl

private lemma filter_int_Ico {n : ℕ} {lo hi : ℤ} (hlo : -1 ≤ lo) (hle : lo < hi)
    (hhi : hi ≤ n) :
    (Finset.univ.filter fun x : Fin n ↦ lo < (x.val : ℤ) ∧ (x.val : ℤ) < hi) =
      Finset.univ.filter (fun x : Fin n ↦ (lo + 1).toNat ≤ x.val ∧ x.val < hi.toNat) ∧
    (Finset.univ.filter fun x : Fin n ↦ lo < (x.val : ℤ) ∧ (x.val : ℤ) < hi).card =
      hi.toNat - (lo + 1).toNat := by
  refine ⟨by ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, ?_⟩
  rw [← Nat.card_Ico]
  exact Finset.card_bij (fun x _ ↦ x.val)
    (fun _ hx ↦ Finset.mem_Ico.mpr (by have := (Finset.mem_filter.mp hx).2; omega))
    (fun _ _ _ _ h ↦ Fin.ext h) (fun y hy ↦ by
      rw [Finset.mem_Ico] at hy
      exact ⟨⟨y, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, rfl⟩)

private lemma blockCols_eq_interval {p π : PatternPerm} (e : PatternEmbedding p π)
    (t : Fin (p.size + 1)) :
    let lo := (embedCol e t.castSucc + 1).toNat; let hi := (embedCol e t.succ).toNat
    lo ≤ hi ∧ hi ≤ π.size ∧
      blockCols e t = Finset.univ.filter (fun c : Fin π.size ↦ lo ≤ c.val ∧ c.val < hi) ∧
      blockColWidth e t = hi - lo := by
  have hlt := embedCol_strictMono e (Fin.castSucc_lt_succ (i := t))
  have hge := embedCol_ge_neg_one e t.castSucc; have hle := embedCol_le_size e t.succ
  have hf := filter_int_Ico hge hlt hle
  rw [blockColWidth_def, blockCols_def]; exact ⟨by omega, by omega, hf.1, hf.2⟩

private lemma blockVals_eq_interval {p π : PatternPerm} (e : PatternEmbedding p π)
    (s : Fin (p.size + 1)) :
    let lo := (embedVal e s.rev.castSucc + 1).toNat; let hi := (embedVal e s.rev.succ).toNat
    lo ≤ hi ∧ hi ≤ π.size ∧
      blockVals e s = Finset.univ.filter (fun v : Fin π.size ↦ lo ≤ v.val ∧ v.val < hi) ∧
      blockRowHeight e s = hi - lo := by
  have hlt := embedVal_strictMono e (Fin.castSucc_lt_succ (i := s.rev))
  have hge := embedVal_ge_neg_one e s.rev.castSucc; have hle := embedVal_le_size e s.rev.succ
  have hcard : blockRowHeight e s = (blockVals e s).card :=
    (blockRowHeight_def e s).trans (Finset.card_bij (fun r _ ↦ r.rev)
      (fun r hr ↦ (mem_blockRows_iff e s r).mp hr) (fun _ _ _ _ h ↦ Fin.rev_injective h)
      (fun v hv ↦ ⟨v.rev, (mem_blockRows_iff e s _).mpr (by simpa using hv), by simp⟩))
  have hf := filter_int_Ico hge hlt hle
  rw [hcard, blockVals_def]; exact ⟨by omega, by omega, hf.1, hf.2⟩

private lemma blockRows_eq_interval {p π : PatternPerm} (e : PatternEmbedding p π)
    (s : Fin (p.size + 1)) :
    let lo := π.size - (embedVal e s.rev.succ).toNat
    let hi := π.size - (embedVal e s.rev.castSucc + 1).toNat
    lo ≤ hi ∧ hi ≤ π.size ∧
      blockRows e s = Finset.univ.filter (fun r : Fin π.size ↦ lo ≤ r.val ∧ r.val < hi) ∧
      blockRowHeight e s = hi - lo := by
  have hv := blockVals_eq_interval e s
  have hlt := embedVal_strictMono e (Fin.castSucc_lt_succ (i := s.rev))
  have hge := embedVal_ge_neg_one e s.rev.castSucc; have hle := embedVal_le_size e s.rev.succ
  refine ⟨by omega, by omega, ?_, by omega⟩
  ext r; simp only [mem_blockRows_iff, mem_blockVals_iff, Finset.mem_filter, Finset.mem_univ,
    true_and]; have hr := Fin.val_rev r; have := r.isLt; omega

/-- The `1`-indexed column boundary sequence `i₀ = 0, i_t = e(t-1)+1, i_{m+1} = n+1`. -/
def colBound1 {p π : PatternPerm} (e : PatternEmbedding p π) (t : Fin (p.size + 2)) : ℕ :=
  (embedCol e t + 1).toNat
theorem colBound1_def {p π : PatternPerm} (e : PatternEmbedding p π) (t : Fin (p.size + 2)) :
    colBound1 e t = (embedCol e t + 1).toNat := by rfl

/-- The `1`-indexed value boundary sequence `j₀ = 0, j_s = valPoint(s-1)+1, j_{m+1} = n+1`. -/
def valBound1 {p π : PatternPerm} (e : PatternEmbedding p π) (s : Fin (p.size + 2)) : ℕ :=
  (embedVal e s + 1).toNat
theorem valBound1_def {p π : PatternPerm} (e : PatternEmbedding p π) (s : Fin (p.size + 2)) :
    valBound1 e s = (embedVal e s + 1).toNat := by rfl

private def emb312To3124 : PatternEmbedding perm312 perm3124 where
  toOrderEmbedding := OrderEmbedding.ofStrictMono
    (fun i ↦ ⟨i.val, lt_trans (lt_of_lt_of_eq i.isLt size_perm312)
      (by rw [size_perm3124]; decide)⟩)
    (fun _ _ h ↦ h)
  orderIso_values i j := by
    obtain ⟨a, rfl⟩ : ∃ a : Fin 3, i = a.cast size_perm312.symm := ⟨i.cast size_perm312, rfl⟩
    obtain ⟨b, rfl⟩ : ∃ b : Fin 3, j = b.cast size_perm312.symm := ⟨j.cast size_perm312, rfl⟩
    fin_cases a <;> fin_cases b <;> decide

private lemma emb312To3124_blockRows_zero : blockRows emb312To3124 0 = {0} := by
  ext r
  obtain ⟨u, rfl⟩ : ∃ u : Fin 4, r = u.cast size_perm3124.symm := ⟨r.cast size_perm3124, rfl⟩
  have hv : (valPoint emb312To3124 ⟨perm312.size - 1,
      Nat.sub_lt perm312.size_pos Nat.one_pos⟩).val = 2 := by decide
  rw [mem_blockRows_iff, mem_blockVals_zero_iff, Fin.lt_def, hv, Fin.val_rev,
    Finset.mem_singleton, Fin.ext_iff, Fin.val_cast, Fin.val_zero, size_perm3124]
  fin_cases u <;> decide

/-- Disproof of the unreversed 1-indexed row-interval formula: for `π = 3124` and `p = 312`,
`[j_{s-1}+1, j_s-1]` gives `j_1 - j_0 - 1 = 0` rows at `(s, t) = (0, 3)` (`α_{1, 4}`), whereas
top-to-bottom block `α_{1, 4}` has height `1`, entry `1`, and weight `1`. -/
theorem erratum_prop1_2_part1 :
    (¬ ∀ (p π : PatternPerm) (e : PatternEmbedding p π) (s : Fin (p.size + 1)),
      blockRowHeight e s = valBound1 e s.succ - valBound1 e s.castSucc - 1) ∧
      ∃ e : PatternEmbedding perm312 perm3124,
        valBound1 e ⟨1, by decide⟩ - valBound1 e 0 - 1 = 0 ∧
        blockRowHeight e 0 = 1 ∧ blockColWidth e ⟨3, by decide⟩ = 1 ∧
        latticeBlockWeight e 0 ⟨3, by decide⟩ = 1 ∧
        ∃ (hr : 0 < blockRowHeight e 0) (hc : 0 < blockColWidth e ⟨3, by decide⟩),
          latticeBlock e 0 ⟨3, by decide⟩ ⟨0, hr⟩ ⟨0, hc⟩ = 1 := by
  let e := emb312To3124; let t3 : Fin (perm312.size + 1) := ⟨3, by decide⟩
  have hvb : valBound1 e ⟨1, by decide⟩ - valBound1 e 0 - 1 = 0 := by
    rw [valBound1_def, valBound1_def, embedVal_zero,
      show (⟨1, by decide⟩ : Fin (perm312.size + 2)) = ⟨(0 : Fin perm312.size).val + 1, by omega⟩
        from rfl, embedVal_inner e 0, valPoint_def]
    rw [show (perm3124.perm (e (perm312.perm.symm 0))).val = 0 from by decide]; decide
  have hc_set : blockCols e t3 = {⟨3, by decide⟩} := by
    ext c
    obtain ⟨u, rfl⟩ : ∃ u : Fin 4, c = u.cast size_perm3124.symm := ⟨c.cast size_perm3124, rfl⟩
    have he2 : (e ⟨perm312.size - 1, Nat.sub_lt perm312.size_pos Nat.one_pos⟩).val = 2 := by decide
    rw [show t3 = Fin.last perm312.size from Fin.ext (by simp [t3, size_perm312]),
      mem_blockCols_last_iff, Fin.lt_def, he2, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast]
    fin_cases u <;> decide
  have hh : blockRowHeight e 0 = 1 := by
    rw [blockRowHeight_def, emb312To3124_blockRows_zero, Finset.card_singleton]
  have hw : blockColWidth e t3 = 1 := by rw [blockColWidth_def, hc_set, Finset.card_singleton]
  have hwt : latticeBlockWeight e 0 t3 = 1 := by
    rw [latticeBlockWeight_eq_card_points, show Finset.univ.filter (fun c ↦
        BlockPointMem e 0 t3 c) = {⟨3, by decide⟩} from by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockPointMem_iff, hc_set,
        Finset.mem_singleton]
      exact ⟨And.left, fun hc ↦ ⟨hc, by rw [← Fin.rev_rev (perm3124.perm c), ← mem_blockRows_iff,
        emb312To3124_blockRows_zero, Finset.mem_singleton, hc]; decide⟩⟩, Finset.card_singleton]
  have hent : ∃ (hr : 0 < blockRowHeight e 0) (hc : 0 < blockColWidth e t3),
      latticeBlock e 0 t3 ⟨0, hr⟩ ⟨0, hc⟩ = 1 := by
    have hr0 : 0 < blockRowHeight e 0 := by omega
    have hc0 : 0 < blockColWidth e t3 := by omega
    have hrow : enumFinset (blockRows e 0) ⟨0, hr0⟩ = 0 := Finset.mem_singleton.mp
      (emb312To3124_blockRows_zero ▸ enumFinset_mem (blockRows e 0) ⟨0, hr0⟩)
    have hcol : enumFinset (blockCols e t3) ⟨0, hc0⟩ = ⟨3, by decide⟩ := Finset.mem_singleton.mp
      (hc_set ▸ enumFinset_mem (blockCols e t3) ⟨0, hc0⟩)
    exact ⟨hr0, hc0, permMatrix_apply_eq_one_iff.mpr (((congrArg perm3124.perm hcol).trans
      (by decide : perm3124.perm ⟨3, by decide⟩ = (0 : Fin perm3124.size).rev)).trans
        (congrArg Fin.rev hrow.symm))⟩
  refine ⟨fun hall ↦ ?_, e, hvb, hh, hw, hwt, hent⟩
  have h0 := hall perm312 perm3124 e 0
  rw [hh, show (0 : Fin (perm312.size + 1)).succ = ⟨1, by decide⟩ from rfl,
    show (0 : Fin (perm312.size + 1)).castSucc = 0 from rfl, hvb] at h0
  omega

/-- Entry `(a, b)` of `latticeBlock e s t` equals `M(π)_{r₀ + a, c₀ + b}` using the reversed
top-to-bottom value interval `r₀ = π.size - (embedVal e s.rev.succ).toNat` and column start
`c₀ = (embedCol e t.castSucc + 1).toNat`. -/
theorem prop1_2_part1_repaired {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t : Fin (p.size + 1)) (a : Fin (blockRowHeight e s)) (b : Fin (blockColWidth e t)) :
    let r₀ := π.size - (embedVal e s.rev.succ).toNat
    let c₀ := (embedCol e t.castSucc + 1).toNat
    ∃ (hr : r₀ + a.val < π.size) (hc : c₀ + b.val < π.size),
      latticeBlock e s t a b = permMatrix π ⟨r₀ + a.val, hr⟩ ⟨c₀ + b.val, hc⟩ := by
  have hr_info := blockRows_eq_interval e s; have hc_info := blockCols_eq_interval e t
  dsimp only at hr_info hc_info
  let r₀ := π.size - (embedVal e s.rev.succ).toNat
  let c₀ := (embedCol e t.castSucc + 1).toNat
  have hr_card : (blockRows e s).card = π.size - (embedVal e s.rev.castSucc + 1).toNat - r₀ :=
    (blockRowHeight_def e s).symm.trans hr_info.2.2.2
  have hc_card : (blockCols e t).card = (embedCol e t.succ).toNat - c₀ :=
    (blockColWidth_def e t).symm.trans hc_info.2.2.2
  let fr : Fin (blockRows e s).card → Fin π.size := fun x ↦ ⟨r₀ + x.val, by have := x.isLt; omega⟩
  let fc : Fin (blockCols e t).card → Fin π.size := fun y ↦ ⟨c₀ + y.val, by have := y.isLt; omega⟩
  have hfr : fr = enumFinset (blockRows e s) := by
    rw [enumFinset_eq_orderEmbOfFin]
    exact Finset.orderEmbOfFin_unique rfl (fun x ↦ by
      rw [hr_info.2.2.1, Finset.mem_filter]; have hx := x.isLt
      exact ⟨Finset.mem_univ _, Nat.le_add_right _ _, by dsimp only [fr]; omega⟩)
      (fun _ _ hxy ↦ Fin.lt_def.mpr (Nat.add_lt_add_left hxy _))
  have hfc : fc = enumFinset (blockCols e t) := by
    rw [enumFinset_eq_orderEmbOfFin]
    exact Finset.orderEmbOfFin_unique rfl (fun y ↦ by
      rw [hc_info.2.2.1, Finset.mem_filter]; have hy := y.isLt
      exact ⟨Finset.mem_univ _, Nat.le_add_right _ _, by dsimp only [fc]; omega⟩)
      (fun _ _ hxy ↦ Fin.lt_def.mpr (Nat.add_lt_add_left hxy _))
  refine ⟨by have := a.isLt; omega, by have := b.isLt; omega, ?_⟩
  rw [latticeBlock_apply, ← congrFun hfr a, ← congrFun hfc b]

/-- Every vertical and horizontal bar in `L_p(π)` is trivial (either void or all zeroes). -/
theorem prop1_2_part2_bars {p π : PatternPerm} (e : PatternEmbedding p π) (k : Fin p.size)
    (s t : Fin (p.size + 1)) :
    IsTrivialMatrix (verticalBar e k s) ∧ IsTrivialMatrix (horizontalBar e k t) := by
  rw [isTrivialMatrix_iff_forall_eq_zero, isTrivialMatrix_iff_forall_eq_zero]
  refine ⟨fun a _ ↦ ?_, fun _ b ↦ ?_⟩
  · rw [verticalBar_apply, permMatrix_apply]; split_ifs with h
    · have hm := enumFinset_mem (blockRows e s) a
      rw [mem_blockRows_iff, h, Fin.rev_rev, ← valPoint_perm] at hm
      exact absurd hm (valPoint_notMem_blockVals e s (p.perm k))
    · rfl
  · rw [horizontalBar_apply, permMatrix_apply]; split_ifs with h
    · have heq : enumFinset (blockCols e t) b = e k := π.perm.injective (Fin.rev_injective h.symm)
      exact absurd (heq ▸ enumFinset_mem (blockCols e t) b) (emb_notMem_blockCols e t k)
    · rfl

/-- Number of rows of a finite matrix. -/
def matrixRows {ι κ R : Type*} [Fintype ι] (_ : Matrix ι κ R) : ℕ := Fintype.card ι
/-- Number of columns of a finite matrix. -/
def matrixCols {ι κ R : Type*} [Fintype κ] (_ : Matrix ι κ R) : ℕ := Fintype.card κ

/-- All blocks in the same row `s` have the same number of rows and all blocks in the same column
`t` have the same number of columns. -/
theorem prop1_2_part3_uniform {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t₁ t₂ s₁ s₂ t : Fin (p.size + 1)) :
    matrixRows (latticeBlock e s t₁) = matrixRows (latticeBlock e s t₂) ∧
      matrixCols (latticeBlock e s₁ t) = matrixCols (latticeBlock e s₂ t) := by
  simp [matrixRows, matrixCols]

/-- Counterexample showing a square block submatrix need not have equal row and column sums: on
`π = 3124` and `p = 312`, `{0} × {0}` (`α_{1, 1}`) has `1` row and `0` columns (`1 ≠ 0`). -/
theorem erratum_prop1_2_part4 :
    (¬ ∀ (p π : PatternPerm) (e : PatternEmbedding p π) (S T : Finset (Fin (p.size + 1))),
      S.card = T.card → ∑ s ∈ S, blockRowHeight e s = ∑ t ∈ T, blockColWidth e t) ∧
      ∃ e : PatternEmbedding perm312 perm3124,
        ({0} : Finset (Fin (perm312.size + 1))).card =
          ({0} : Finset (Fin (perm312.size + 1))).card ∧
        ∑ s ∈ ({0} : Finset (Fin (perm312.size + 1))), blockRowHeight e s = 1 ∧
        ∑ t ∈ ({0} : Finset (Fin (perm312.size + 1))), blockColWidth e t = 0 := by
  let e := emb312To3124
  have hc0 : blockCols e 0 = ∅ := by
    ext c
    obtain ⟨u, rfl⟩ : ∃ u : Fin 4, c = u.cast size_perm3124.symm := ⟨c.cast size_perm3124, rfl⟩
    rw [mem_blockCols_zero_iff, show e ⟨0, perm312.size_pos⟩ = 0 from Fin.ext rfl,
      Fin.lt_def, Fin.val_cast, Fin.val_zero]; simp only [Finset.notMem_empty, iff_false]
    fin_cases u <;> decide
  have hr : ∑ s ∈ ({0} : Finset (Fin (perm312.size + 1))), blockRowHeight e s = 1 := by
    rw [Finset.sum_singleton, blockRowHeight_def, emb312To3124_blockRows_zero,
      Finset.card_singleton]
  have hc : ∑ t ∈ ({0} : Finset (Fin (perm312.size + 1))), blockColWidth e t = 0 := by
    rw [Finset.sum_singleton, blockColWidth_def, hc0, Finset.card_empty]
  refine ⟨fun hall ↦ ?_, e, rfl, hr, hc⟩
  have heq := hall perm312 perm3124 e {0} {0} rfl; omega

private lemma sum_fin_succ_sub {m n : ℕ} (hle : m ≤ n) (f : Fin (m + 2) → ℤ)
    (h0 : f 0 = -1) (hl : f (Fin.last (m + 1)) = n) :
    ∑ t : Fin (m + 1), (f t.succ - f t.castSucc - 1) = ((n - m : ℕ) : ℤ) := by
  have htel : ∀ k : ℕ, ∀ g : Fin (k + 1) → ℤ,
      ∑ t : Fin k, (g t.succ - g t.castSucc) = g (Fin.last k) - g 0 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro g; rw [Fin.sum_univ_castSucc]; simp only [Fin.succ_castSucc]
      rw [ih (fun i ↦ g i.castSucc), Fin.castSucc_zero, Fin.succ_last]; ring
  rw [Finset.sum_sub_distrib, htel (m + 1) f, h0, hl, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Int.ofNat_sub hle]
  push_cast; ring

/-- Over the entire `(p.size + 1) × (p.size + 1)` lattice block matrix, total block rows and
total block columns both equal `π.size - p.size`. -/
theorem prop1_2_part4_repaired {p π : PatternPerm} (e : PatternEmbedding p π) :
    ∑ s : Fin (p.size + 1), blockRowHeight e s = π.size - p.size ∧
      ∑ t : Fin (p.size + 1), blockColWidth e t = π.size - p.size := by
  have hle : p.size ≤ π.size :=
    e.card_img ▸ (Finset.card_le_univ e.img).trans_eq (Fintype.card_fin π.size)
  have hcol : ∀ t : Fin (p.size + 1),
      (blockColWidth e t : ℤ) = embedCol e t.succ - embedCol e t.castSucc - 1 := fun t ↦ by
    have := (blockCols_eq_interval e t).2.2.2; have := embedCol_ge_neg_one e t.castSucc
    have := embedCol_strictMono e (Fin.castSucc_lt_succ (i := t)); omega
  have hrow : ∀ s : Fin (p.size + 1),
      (blockRowHeight e s : ℤ) = embedVal e s.rev.succ - embedVal e s.rev.castSucc - 1 :=
    fun s ↦ by
      have := (blockVals_eq_interval e s).2.2.2; have := embedVal_ge_neg_one e s.rev.castSucc
      have := embedVal_strictMono e (Fin.castSucc_lt_succ (i := s.rev)); omega
  refine ⟨Int.natCast_inj.mp ?_, Int.natCast_inj.mp ?_⟩
  · rw [Nat.cast_sum]; simp_rw [hrow]
    rw [Fintype.sum_equiv Fin.revPerm
      (fun s : Fin (p.size + 1) ↦ embedVal e s.rev.succ - embedVal e s.rev.castSucc - 1)
      (fun r ↦ embedVal e r.succ - embedVal e r.castSucc - 1) (fun _ ↦ rfl)]
    exact sum_fin_succ_sub hle (embedVal e) (embedVal_zero e) (embedVal_last e)
  · rw [Nat.cast_sum]; simp_rw [hcol]
    exact sum_fin_succ_sub hle (embedCol e) (embedCol_zero e) (embedCol_last e)

/-! ### Definition 1.10: Adjacency, Cardinal Directions, and Extremal Row/Column Predicates -/

/-- Adjacency of pattern point `k : Fin p.size` to lattice block `(s, t)`. -/
def IsAdjacentPointBlock {p π : PatternPerm} (_e : PatternEmbedding p π)
    (k : Fin p.size) (s t : Fin (p.size + 1)) : Prop :=
  (s = (p.perm k).rev.castSucc ∨ s = (p.perm k).rev.succ) ∧ (t = k.castSucc ∨ t = k.succ)
@[simp, grind =] theorem isAdjacentPointBlock_iff {p π : PatternPerm} (e : PatternEmbedding p π)
    (k : Fin p.size) (s t : Fin (p.size + 1)) : IsAdjacentPointBlock e k s t ↔
      (s = (p.perm k).rev.castSucc ∨ s = (p.perm k).rev.succ) ∧ (t = k.castSucc ∨ t = k.succ) := by
  rfl
instance instDecidableIsAdjacentPointBlock {p π : PatternPerm} (e : PatternEmbedding p π)
    (k : Fin p.size) (s t : Fin (p.size + 1)) : Decidable (IsAdjacentPointBlock e k s t) :=
  decidable_of_iff _ (isAdjacentPointBlock_iff e k s t).symm

/-- Every pattern point `k : Fin p.size` is adjacent to exactly four lattice blocks. -/
theorem card_adjacentPointBlock_eq_four {p π : PatternPerm} (e : PatternEmbedding p π)
    (k : Fin p.size) :
    (Finset.univ.filter fun st : Fin (p.size + 1) × Fin (p.size + 1) ↦
      IsAdjacentPointBlock e k st.1 st.2).card = 4 := by
  have heq : Finset.univ.filter (fun st : Fin (p.size + 1) × Fin (p.size + 1) ↦
      IsAdjacentPointBlock e k st.1 st.2) =
      ({(p.perm k).rev.castSucc, (p.perm k).rev.succ} : Finset _) ×ˢ {k.castSucc, k.succ} := by
    ext ⟨s, t⟩; simp
  rw [heq, Finset.card_product, Finset.card_pair (Fin.castSucc_lt_succ (n := p.size)).ne,
    Finset.card_pair (Fin.castSucc_lt_succ (n := p.size)).ne]

/-- Explicit adjacency check on `L_{312}(π)`: point `1` (`k = 1`) is adjacent to
`α_{32}, α_{33}, α_{42}, α_{43}` (`(2,1), (2,2), (3,1), (3,2)`) and point `2` (`k = 2`) is
adjacent to `α_{23}, α_{24}, α_{33}, α_{34}` (`(1,2), (1,3), (2,2), (2,3)`). -/
theorem example_adjacent_312 {π : PatternPerm} (e : PatternEmbedding perm312 π) :
    IsAdjacentPointBlock e 1 2 1 ∧ IsAdjacentPointBlock e 1 2 2 ∧
      IsAdjacentPointBlock e 1 3 1 ∧ IsAdjacentPointBlock e 1 3 2 ∧
      IsAdjacentPointBlock e 2 1 2 ∧ IsAdjacentPointBlock e 2 1 3 ∧
      IsAdjacentPointBlock e 2 2 2 ∧ IsAdjacentPointBlock e 2 2 3 := by
  have hp1 : (perm312.perm 1).rev = 2 := Fin.ext (by decide)
  have hp2 : (perm312.perm 2).rev = 1 := Fin.ext (by decide)
  simp only [isAdjacentPointBlock_iff, hp1, hp2]; decide

/-- Point `c₁` is north of `c₂` iff its row index in `M(π)` is smaller. -/
def PointIsNorthOf (π : PatternPerm) (c₁ c₂ : Fin π.size) : Prop :=
  (π.perm c₁).rev < (π.perm c₂).rev
@[simp, grind =] theorem pointIsNorthOf_iff {π : PatternPerm} {c₁ c₂ : Fin π.size} :
    PointIsNorthOf π c₁ c₂ ↔ π.perm c₂ < π.perm c₁ := by rw [PointIsNorthOf, Fin.rev_lt_rev]

/-- Point `c₁` is south of `c₂` iff its row index in `M(π)` is larger. -/
def PointIsSouthOf (π : PatternPerm) (c₁ c₂ : Fin π.size) : Prop :=
  (π.perm c₂).rev < (π.perm c₁).rev
@[simp, grind =] theorem pointIsSouthOf_iff {π : PatternPerm} {c₁ c₂ : Fin π.size} :
    PointIsSouthOf π c₁ c₂ ↔ π.perm c₁ < π.perm c₂ := by rw [PointIsSouthOf, Fin.rev_lt_rev]

/-- Point `c₁` is west of `c₂` iff its column index is smaller (`c₁ < c₂`). -/
def PointIsWestOf (π : PatternPerm) (c₁ c₂ : Fin π.size) : Prop := c₁ < c₂
@[simp, grind =] theorem pointIsWestOf_iff {π : PatternPerm} {c₁ c₂ : Fin π.size} :
    PointIsWestOf π c₁ c₂ ↔ c₁ < c₂ := by rfl

/-- Point `c₁` is east of `c₂` iff its column index is larger (`c₂ < c₁`). -/
def PointIsEastOf (π : PatternPerm) (c₁ c₂ : Fin π.size) : Prop := c₂ < c₁
@[simp, grind =] theorem pointIsEastOf_iff {π : PatternPerm} {c₁ c₂ : Fin π.size} :
    PointIsEastOf π c₁ c₂ ↔ c₂ < c₁ := by rfl

/-- Block `α_{s₁, t}` is to the left of `α_{s₂, t}` iff all points in `α_{s₁, t}` are west of
all points in `α_{s₂, t}`. -/
def BlockIsToLeftOf {p π : PatternPerm} (e : PatternEmbedding p π)
    (s₁ s₂ t : Fin (p.size + 1)) : Prop :=
  ∀ c₁ c₂ : Fin π.size, BlockPointMem e s₁ t c₁ → BlockPointMem e s₂ t c₂ →
    PointIsWestOf π c₁ c₂
@[simp, grind =] theorem blockIsToLeftOf_iff {p π : PatternPerm} (e : PatternEmbedding p π)
    (s₁ s₂ t : Fin (p.size + 1)) : BlockIsToLeftOf e s₁ s₂ t ↔
      ∀ c₁ c₂ : Fin π.size, BlockPointMem e s₁ t c₁ → BlockPointMem e s₂ t c₂ → c₁ < c₂ := by rfl

/-- Block `α_{s₁, t}` is to the right of `α_{s₂, t}` iff all points in `α_{s₁, t}` are east of
all points in `α_{s₂, t}`. -/
def BlockIsToRightOf {p π : PatternPerm} (e : PatternEmbedding p π)
    (s₁ s₂ t : Fin (p.size + 1)) : Prop :=
  ∀ c₁ c₂ : Fin π.size, BlockPointMem e s₁ t c₁ → BlockPointMem e s₂ t c₂ →
    PointIsEastOf π c₁ c₂
@[simp, grind =] theorem blockIsToRightOf_iff {p π : PatternPerm} (e : PatternEmbedding p π)
    (s₁ s₂ t : Fin (p.size + 1)) : BlockIsToRightOf e s₁ s₂ t ↔
      ∀ c₁ c₂ : Fin π.size, BlockPointMem e s₁ t c₁ → BlockPointMem e s₂ t c₂ → c₂ < c₁ := by rfl

/-- Block `α_{s, t₁}` is superior to `α_{s, t₂}` iff all points (equivalently nontrivial
columns) of `α_{s, t₁}` are north of all points of `α_{s, t₂}`. -/
def BlockIsSuperiorTo {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t₁ t₂ : Fin (p.size + 1)) : Prop :=
  ∀ c₁ c₂ : Fin π.size, BlockPointMem e s t₁ c₁ → BlockPointMem e s t₂ c₂ →
    PointIsNorthOf π c₁ c₂
@[simp, grind =] theorem blockIsSuperiorTo_iff {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t₁ t₂ : Fin (p.size + 1)) : BlockIsSuperiorTo e s t₁ t₂ ↔
      ∀ c₁ c₂ : Fin π.size, BlockPointMem e s t₁ c₁ → BlockPointMem e s t₂ c₂ →
        π.perm c₂ < π.perm c₁ := by simp [BlockIsSuperiorTo]

/-- Block `α_{s, t₁}` is inferior to `α_{s, t₂}` iff all points of `α_{s, t₁}` are south of
all points of `α_{s, t₂}`. -/
def BlockIsInferiorTo {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t₁ t₂ : Fin (p.size + 1)) : Prop :=
  ∀ c₁ c₂ : Fin π.size, BlockPointMem e s t₁ c₁ → BlockPointMem e s t₂ c₂ →
    PointIsSouthOf π c₁ c₂
@[simp, grind =] theorem blockIsInferiorTo_iff {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t₁ t₂ : Fin (p.size + 1)) : BlockIsInferiorTo e s t₁ t₂ ↔
      ∀ c₁ c₂ : Fin π.size, BlockPointMem e s t₁ c₁ → BlockPointMem e s t₂ c₂ →
        π.perm c₁ < π.perm c₂ := by simp [BlockIsInferiorTo]

/-- Block `α_{s, t}` is leftmost iff its first column is nontrivial. -/
def IsLeftmostBlock {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t : Fin (p.size + 1)) : Prop :=
  ∃ (h : 0 < blockColWidth e t) (a : Fin (blockRowHeight e s)), latticeBlock e s t a ⟨0, h⟩ ≠ 0

/-- Block `α_{s, t}` is rightmost iff its last column is nontrivial. -/
def IsRightmostBlock {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t : Fin (p.size + 1)) : Prop :=
  ∃ (h : 0 < blockColWidth e t) (a : Fin (blockRowHeight e s)),
    latticeBlock e s t a ⟨blockColWidth e t - 1, Nat.sub_lt h Nat.one_pos⟩ ≠ 0

/-- Block `α_{s, t}` is topmost iff its first row is nontrivial. -/
def IsTopmostBlock {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t : Fin (p.size + 1)) : Prop :=
  ∃ (h : 0 < blockRowHeight e s) (b : Fin (blockColWidth e t)), latticeBlock e s t ⟨0, h⟩ b ≠ 0

/-- Block `α_{s, t}` is bottommost iff its last row is nontrivial. -/
def IsBottommostBlock {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t : Fin (p.size + 1)) : Prop :=
  ∃ (h : 0 < blockRowHeight e s) (b : Fin (blockColWidth e t)),
    latticeBlock e s t ⟨blockRowHeight e s - 1, Nat.sub_lt h Nat.one_pos⟩ b ≠ 0

private lemma col_nonzero_iff_val_mem {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t : Fin (p.size + 1)) (b : Fin (blockColWidth e t)) :
    (∃ a : Fin (blockRowHeight e s), latticeBlock e s t a b ≠ 0) ↔
      π.perm (enumFinset (blockCols e t) b) ∈ blockVals e s := by
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hv ↦ ?_⟩
  · rw [latticeBlock_apply, permMatrix_apply_ne_zero_iff] at ha
    have hm := enumFinset_mem (blockRows e s) a; rwa [mem_blockRows_iff, ← ha] at hm
  · obtain ⟨a, _, ha⟩ := Finset.mem_map.mp (by
      rw [map_univ_enumFinset, mem_blockRows_iff, Fin.rev_rev]; exact hv :
        (π.perm (enumFinset (blockCols e t) b)).rev ∈
          Finset.univ.map (enumFinset (blockRows e s)).toEmbedding)
    exact ⟨a, permMatrix_apply_ne_zero_iff.mpr ((congrArg Fin.rev ha).trans (Fin.rev_rev _)).symm⟩

private lemma row_nonzero_iff_col_mem {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t : Fin (p.size + 1)) (a : Fin (blockRowHeight e s)) :
    (∃ b : Fin (blockColWidth e t), latticeBlock e s t a b ≠ 0) ↔
      π.perm.symm (enumFinset (blockRows e s) a).rev ∈ blockCols e t := by
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun hc ↦ ?_⟩
  · rw [latticeBlock_apply, permMatrix_apply_ne_zero_iff] at hb
    exact (show π.perm.symm (enumFinset (blockRows e s) a).rev = enumFinset (blockCols e t) b by
      simpa using congrArg π.perm.symm hb.symm) ▸ enumFinset_mem (blockCols e t) b
  · obtain ⟨b, _, hb⟩ := Finset.mem_map.mp (by rwa [map_univ_enumFinset] :
        π.perm.symm (enumFinset (blockRows e s) a).rev ∈
          Finset.univ.map (enumFinset (blockCols e t)).toEmbedding)
    exact ⟨b, permMatrix_apply_ne_zero_iff.mpr
      ((congrArg π.perm hb).trans (Equiv.apply_symm_apply π.perm _))⟩

theorem isLeftmostBlock_iff {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t : Fin (p.size + 1)) : IsLeftmostBlock e s t ↔
      ∃ h : 0 < blockColWidth e t, π.perm (enumFinset (blockCols e t) ⟨0, h⟩) ∈ blockVals e s :=
  exists_congr fun h ↦ col_nonzero_iff_val_mem e s t ⟨0, h⟩

theorem isRightmostBlock_iff {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t : Fin (p.size + 1)) : IsRightmostBlock e s t ↔
      ∃ h : 0 < blockColWidth e t,
        π.perm (enumFinset (blockCols e t) ⟨blockColWidth e t - 1, Nat.sub_lt h Nat.one_pos⟩) ∈
          blockVals e s :=
  exists_congr fun _h ↦ col_nonzero_iff_val_mem e s t _

theorem isTopmostBlock_iff {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t : Fin (p.size + 1)) : IsTopmostBlock e s t ↔
      ∃ h : 0 < blockRowHeight e s,
        π.perm.symm (enumFinset (blockRows e s) ⟨0, h⟩).rev ∈ blockCols e t :=
  exists_congr fun h ↦ row_nonzero_iff_col_mem e s t ⟨0, h⟩

theorem isBottommostBlock_iff {p π : PatternPerm} (e : PatternEmbedding p π)
    (s t : Fin (p.size + 1)) : IsBottommostBlock e s t ↔
      ∃ h : 0 < blockRowHeight e s,
        π.perm.symm (enumFinset (blockRows e s)
          ⟨blockRowHeight e s - 1, Nat.sub_lt h Nat.one_pos⟩).rev ∈ blockCols e t :=
  exists_congr fun _h ↦ row_nonzero_iff_col_mem e s t _

end LatticeMatrices

end Papers.arxiv_2101_12061
