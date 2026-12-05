module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A. Brualdi, Geir Dahl,
   "Sign-restricted matrices of 0's, 1's, and −1's", arXiv:2101.04150 (arXiv:2101.04150v1),
   https://arxiv.org/abs/2101.04150, DOI: https://doi.org/10.1016/j.laa.2021.01.001. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Birkhoff
public import Mathlib.Order.Completion
public import Papers.arxiv_2101_04150.CornerSum

/-!
# Distributive Bruhat Lattice, Dedekind--MacNeille Completion, and Sum-Matrix Characterization

Order-theoretic structure of the Bruhat posets $(\mathcal{S}^+_{m,n}, \le_B)$ and
$(\mathcal{S}_{m,n}, \le_B)$ of nonnegative and general sign-restricted matrices for Section 4 of
Brualdi and Dahl (2021):

1. **Non-lattice behavior of $(\mathcal{S}^+_{2,2}, \le_B)$ and completion in
   $(\mathcal{S}_{2,2}, \le_B)$**: explicit matrices `(a)`--`(i)` in
   `NonnegSignRestrictedMatrix 2 2` and `(p)` in `SignRestrictedMatrix 2 2`, showing
   that `{b, g}` has no least upper bound and `{c, d}` has no greatest lower bound in
   $\mathcal{S}^+_{2,2}$, whereas `(p)` is both the least upper bound of `{b, g}` and the greatest
   lower bound of `{c, d}` in $\mathcal{S}_{2,2}$, and is the unique element of
   $\mathcal{S}_{2,2} \setminus \mathcal{S}^+_{2,2}$.
2. **Distributive and complete distributive lattice on $(\mathcal{S}_{m,n}, \le_B)$**: closure of
   $\Sigma(\mathcal{S}_{m,n})$ under entrywise `max` and `min`, explicit `{-1, 0, 1}` entry formula
   for the meet, computable `Lattice` and `DistribLattice` instances on
   `SignRestrictedMatrix m n`, and `CompleteDistribLattice` structure.
3. **Meet-density, join-density, `6 × 6` row-jump decomposition, and Dedekind--MacNeille
   completion**: single-row jump matrices `rowJumpNonnegSRM` decomposing every
   $A \in \mathcal{S}_{m,n}$ as a meet of $m$ matrices in $\mathcal{S}^+_{m,n}$ (verified on the
   $6 \times 6$ benchmark `exFengA`), two-row lower bounds `twoRowUpperNonnegSRM`
   decomposing every $A \in \mathcal{S}_{m,n}$ as a join of $m$ matrices in $\mathcal{S}^+_{m,n}$,
   surjectivity of `DedekindCut.factorEmbedding`, and
   `SignRestrictedMatrix.equivDedekindCut`.
4. **Meet-irreducibles, errata repair, and Birkhoff representations**: explicit $1 \times 3$
   counterexample disproving the literal single-nonzero-row claim at line 964, the sharp contiguous
   single-row characterization `InfIrred A ↔ A.IsContiguousSingleRow`, equivalence with having one
   nonzero row in $\mathcal{S}^+_{m,n}$ when $n \le 2$, Birkhoff order isomorphisms with lower sets
   of join-irreducibles and upper sets of meet-irreducibles (ordered by reverse inclusion), and
   verification of the $2 \times 2$ irreducible sets and repaired fibers.
5. **Sum-matrix characterization for $\mathcal{S}^+_{m,n}$**: necessary and sufficient 2D
   supermodularity and bottom-row unit-step inequalities characterizing corner-sum matrices of
   $\mathcal{S}^+_{m,n}$.

## Main declarations

* `2 × 2` Bruhat benchmark (``): `exBruhatA`--`exBruhatI`,
  `exBruhatP`, `exists_toSignRestricted_eq_iff_ne_exBruhatP`,
  `not_exists_isLUB_exBruhatB_exBruhatG`, `not_exists_isGLB_exBruhatC_exBruhatD`,
  `isLUB_exBruhatB_exBruhatG_exBruhatP`, `isGLB_exBruhatC_exBruhatD_exBruhatP`.
* Distributive lattice structure (``):
  `IsSignRestricted.cornerSumInv_sup`, `IsSignRestricted.cornerSumInv_inf`,
  `cornerSumInv_sup_apply_eq`, `SignRestrictedMatrix.instLattice`,
  `SignRestrictedMatrix.instDistribLattice`,
  `SignRestrictedMatrix.instCompleteDistribLattice`,
  `SignRestrictedMatrix.cornerSum_inf`, `SignRestrictedMatrix.cornerSum_sup`.
* Density, `6 × 6` benchmark (``), and Dedekind--MacNeille completion:
  `rowJumpNonnegSRM`, `cornerSum_rowJumpNonnegSRM`, `inf_rowJumpNonnegSRM_eq`,
  `exFengA`, `inf_rowJumpNonnegSRM_exFengA`, `twoRowUpperNonnegSRM`,
  `cornerSum_twoRowUpperNonnegSRM`, `sup_twoRowUpperNonnegSRM_eq`,
  `SignRestrictedMatrix.surjective_factorEmbedding_toSignRestricted`,
  `SignRestrictedMatrix.equivDedekindCut`,
  `SignRestrictedMatrix.equivDedekindCut_toSignRestricted`.
* Meet-irreducibles, Birkhoff representations, and `2 × 2` fibers (``):
  `exSingleRowGap`, `not_infIrred_exSingleRowGap`,
  `SignRestrictedMatrix.IsContiguousSingleRow`,
  `SignRestrictedMatrix.infIrred_iff_isContiguousSingleRow`,
  `SignRestrictedMatrix.isContiguousSingleRow_iff_of_cols_le_two`,
  `SignRestrictedMatrix.birkhoffSupIrredIso`,
  `SignRestrictedMatrix.birkhoffInfIrredIso`,
  `SignRestrictedMatrix.birkhoffInfIrredSetEmbedding`,
  `supIrred_signRestrictedMatrix_two_iff`, `infIrred_signRestrictedMatrix_two_iff`,
  `mem_birkhoffSupIrredIso_exBruhatP_iff`, `mem_birkhoffInfIrredIso_exBruhatE_iff`.
* Sum-matrix characterization (``):
  `exists_isNonnegSignRestricted_cornerSum_eq_iff`,
  `cornerSum_nonneg_of_supermodular`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.04150v1`), Section 4
(``,
lines 660--1035):
* Example 4.1 (``, lines 661--751): `exBruhatA`--`exBruhatI`,
  `exBruhatP`, `exists_toSignRestricted_eq_iff_ne_exBruhatP`,
  `not_exists_isLUB_exBruhatB_exBruhatG`, `not_exists_isGLB_exBruhatC_exBruhatD`,
  `isLUB_exBruhatB_exBruhatG_exBruhatP`, `isGLB_exBruhatC_exBruhatD_exBruhatP`.
* Theorem 4.2 (``, Eqs. ``, ``,
  lines 802--900): `IsSignRestricted.cornerSumInv_sup`,
  `IsSignRestricted.cornerSumInv_inf`, `cornerSumInv_sup_apply_eq`,
  `SignRestrictedMatrix.instLattice`, `SignRestrictedMatrix.instDistribLattice`,
  `rowJumpNonnegSRM`, `inf_rowJumpNonnegSRM_eq`, `twoRowUpperNonnegSRM`,
  `sup_twoRowUpperNonnegSRM_eq`, `SignRestrictedMatrix.equivDedekindCut`.
* Example 4.3 (``, lines 905--960): `exFengA`, `cornerSum_exFengA`,
  `rowJumpNonnegSRM_exFengA_row`, `cornerSum_rowJumpNonnegSRM_exFengA_two`,
  `inf_rowJumpNonnegSRM_exFengA`.
* Lines 962--971 & Example 4.4 (``, lines 972--1003): `exSingleRowGap`,
  `not_infIrred_exSingleRowGap`, `SignRestrictedMatrix.IsContiguousSingleRow`,
  `SignRestrictedMatrix.infIrred_iff_isContiguousSingleRow`,
  `SignRestrictedMatrix.isContiguousSingleRow_iff_of_cols_le_two`,
  `SignRestrictedMatrix.birkhoffSupIrredIso`,
  `SignRestrictedMatrix.birkhoffInfIrredIso`, `supIrred_signRestrictedMatrix_two_iff`,
  `infIrred_signRestrictedMatrix_two_iff`, `mem_birkhoffSupIrredIso_exBruhatP_iff`,
  `mem_birkhoffInfIrredIso_exBruhatE_iff`.
* Lemma 4.5 (``, Eq. ``, lines 1007--1034):
  `exists_isNonnegSignRestricted_cornerSum_eq_iff`,
  `cornerSum_nonneg_of_supermodular`.

## Formalization Notes

* **Line 964 (meet-irreducibles of $(\mathcal{S}_{m,n}, \le_B)$)**: Line 964 claims the
  meet-irreducibles of $\mathcal{S}_{m,n}$ are the matrices in $\mathcal{S}^+_{m,n}$ with one
  nonzero row. For $n \ge 3$ this fails: $A = [1, 0, 1] \in \mathcal{S}^+_{1,3}$
  (`exSingleRowGap`) has one nonzero row, yet $[1, 0, 1] = [0, 1, 1] \sqcap [1, 0, 0]$
  (`not_infIrred_exSingleRowGap`). Whenever $a < k < b$ has $A_{i_0,a} = A_{i_0,b} = 1$ and
  $A_{i_0,k} = 0$, shifting $1$ from $a$ to $k$ and deleting $1$ at $b$ yields a proper meet. The
  sharp condition is `InfIrred A ↔ A.IsContiguousSingleRow`
  (`SignRestrictedMatrix.infIrred_iff_isContiguousSingleRow`), which reduces to one nonzero
  row in $\mathcal{S}^+_{m,n}$ when $n \le 2$
  (`SignRestrictedMatrix.isContiguousSingleRow_iff_of_cols_le_two`).
* **Lines 890--900 (Dedekind--MacNeille completion)**: Theorem 4.2 proves meet-density explicitly
  and leaves join-density implicit; we supply `twoRowUpperNonnegSRM`
  (`sup_twoRowUpperNonnegSRM_eq`) to prove surjectivity of `DedekindCut.factorEmbedding`.
* **Example 4.4 (``, lines 985 and 994)**: Row `(p)` of $(\mathcal{J}_{2,2},
  \subseteq)$ at line 985 prints `{b, c, f}` instead of `{b, f, g}` (`(p) = (b) ⊔ (g) <_B (c)`,
  `mem_birkhoffSupIrredIso_exBruhatP_iff`); row `(e)` of $(\mathcal{M}_{2,2}, \supseteq)$ at
  line 994 prints `{b}` instead of `{e}` (`mem_birkhoffInfIrredIso_exBruhatE_iff`).
* **Lemma 4.5 (``, line 1009)**: $S \ge 0$ follows from 2D
  supermodularity (`cornerSum_nonneg_of_supermodular`), so
  `exists_isNonnegSignRestricted_cornerSum_eq_iff` holds for all integer matrices $S$.
-/

public section

namespace Papers.arxiv_2101_04150

open Finset Matrix

/-! ### 1. Non-lattice behavior of `(𝒮⁺_{2,2}, ≤_B)` and completion in `(𝒮_{2,2}, ≤_B)` -/

section ExampleFourOne

/-- Matrix `(a) = ![![0, 0], ![0, 0]]` in `NonnegSignRestrictedMatrix 2 2`. -/
def exBruhatA : NonnegSignRestrictedMatrix 2 2 := ⟨0, isNonnegSignRestricted_zero⟩
/-- Matrix `(b) = ![![1, 0], ![0, 0]]` in `NonnegSignRestrictedMatrix 2 2`. -/
def exBruhatB : NonnegSignRestrictedMatrix 2 2 := ⟨Matrix.of ![![1, 0], ![0, 0]], by decide⟩
/-- Matrix `(c) = ![![0, 1], ![0, 0]]` in `NonnegSignRestrictedMatrix 2 2`. -/
def exBruhatC : NonnegSignRestrictedMatrix 2 2 := ⟨Matrix.of ![![0, 1], ![0, 0]], by decide⟩
/-- Matrix `(d) = ![![0, 0], ![1, 0]]` in `NonnegSignRestrictedMatrix 2 2`. -/
def exBruhatD : NonnegSignRestrictedMatrix 2 2 := ⟨Matrix.of ![![0, 0], ![1, 0]], by decide⟩
/-- Matrix `(e) = ![![0, 0], ![0, 1]]` in `NonnegSignRestrictedMatrix 2 2`. -/
def exBruhatE : NonnegSignRestrictedMatrix 2 2 := ⟨Matrix.of ![![0, 0], ![0, 1]], by decide⟩
/-- Matrix `(f) = ![![1, 0], ![0, 1]]` in `NonnegSignRestrictedMatrix 2 2`. -/
def exBruhatF : NonnegSignRestrictedMatrix 2 2 := ⟨Matrix.of ![![1, 0], ![0, 1]], by decide⟩
/-- Matrix `(g) = ![![0, 1], ![1, 0]]` in `NonnegSignRestrictedMatrix 2 2`. -/
def exBruhatG : NonnegSignRestrictedMatrix 2 2 := ⟨Matrix.of ![![0, 1], ![1, 0]], by decide⟩
/-- Matrix `(h) = ![![1, 1], ![0, 0]]` in `NonnegSignRestrictedMatrix 2 2`. -/
def exBruhatH : NonnegSignRestrictedMatrix 2 2 := ⟨Matrix.of ![![1, 1], ![0, 0]], by decide⟩
/-- Matrix `(i) = ![![0, 0], ![1, 1]]` in `NonnegSignRestrictedMatrix 2 2`. -/
def exBruhatI : NonnegSignRestrictedMatrix 2 2 := ⟨Matrix.of ![![0, 0], ![1, 1]], by decide⟩
/-- Matrix `(p) = ![![0, 1], ![1, -1]]` in `SignRestrictedMatrix 2 2`, the unique `2 × 2`
sign-restricted matrix with a negative entry. -/
def exBruhatP : SignRestrictedMatrix 2 2 := ⟨Matrix.of ![![0, 1], ![1, -1]], by decide⟩

/-- Every `2 × 2` sign-restricted matrix other than `exBruhatP` comes from
`NonnegSignRestrictedMatrix 2 2`. -/
theorem exists_toSignRestricted_eq_iff_ne_exBruhatP (A : SignRestrictedMatrix 2 2) :
    (∃ X : NonnegSignRestrictedMatrix 2 2, X.toSignRestricted = A) ↔ A ≠ exBruhatP := by
  revert A; decide

private lemma eq_exBruhatP_of_bounds (x : NonnegSignRestrictedMatrix 2 2)
    (hbx : exBruhatB ≤ x) (hgx : exBruhatG ≤ x)
    (hxc : x ≤ exBruhatC) (hxd : x ≤ exBruhatD) : False := by
  have hne : x.toSignRestricted ≠ exBruhatP :=
    (exists_toSignRestricted_eq_iff_ne_exBruhatP x.toSignRestricted).mp ⟨x, rfl⟩
  revert hne hxd hxc hgx hbx x; decide

/-- In `(NonnegSignRestrictedMatrix 2 2, ≤_B)`, `{exBruhatB, exBruhatG}` has no least upper
bound. -/
theorem not_exists_isLUB_exBruhatB_exBruhatG :
    ¬ ∃ u : NonnegSignRestrictedMatrix 2 2, IsLUB {exBruhatB, exBruhatG} u := by
  rintro ⟨u, hu_ub, hu_le⟩
  have hbc : exBruhatB ≤ exBruhatC := by decide
  have hgc : exBruhatG ≤ exBruhatC := by decide
  have hbd : exBruhatB ≤ exBruhatD := by decide
  have hgd : exBruhatG ≤ exBruhatD := by decide
  exact eq_exBruhatP_of_bounds u (hu_ub (by simp)) (hu_ub (by simp))
    (hu_le (by simp [upperBounds, hbc, hgc])) (hu_le (by simp [upperBounds, hbd, hgd]))

/-- In `(NonnegSignRestrictedMatrix 2 2, ≤_B)`, `{exBruhatC, exBruhatD}` has no greatest lower
bound. -/
theorem not_exists_isGLB_exBruhatC_exBruhatD :
    ¬ ∃ l : NonnegSignRestrictedMatrix 2 2, IsGLB {exBruhatC, exBruhatD} l := by
  rintro ⟨l, hl_lb, hl_ge⟩
  have hbc : exBruhatB ≤ exBruhatC := by decide
  have hbd : exBruhatB ≤ exBruhatD := by decide
  have hgc : exBruhatG ≤ exBruhatC := by decide
  have hgd : exBruhatG ≤ exBruhatD := by decide
  exact eq_exBruhatP_of_bounds l (hl_ge (by simp [lowerBounds, hbc, hbd]))
    (hl_ge (by simp [lowerBounds, hgc, hgd])) (hl_lb (by simp)) (hl_lb (by simp))

end ExampleFourOne

/-! ### 2. Distributive and complete distributive lattice on `(𝒮_{m,n}, ≤_B)` -/

section BruhatLattice

/-- Entrywise supremum (`⊔` / `max`) on matrices. -/
scoped instance instMax {α β R : Type*} [Max R] : Max (Matrix α β R) :=
  inferInstanceAs <| Max (α → β → R)

/-- Entrywise infimum (`⊓` / `min`) on matrices. -/
scoped instance instMin {α β R : Type*} [Min R] : Min (Matrix α β R) :=
  inferInstanceAs <| Min (α → β → R)

@[scoped simp, local grind =]
private theorem matrix_sup_apply {α β R : Type*} [Max R] (A B : Matrix α β R) (i : α) (j : β) :
    (A ⊔ B) i j = A i j ⊔ B i j := rfl

@[scoped simp, local grind =]
private theorem matrix_inf_apply {α β R : Type*} [Min R] (A B : Matrix α β R) (i : α) (j : β) :
    (A ⊓ B) i j = A i j ⊓ B i j := rfl

@[scoped simp, local grind =]
theorem of_sup_of {α β R : Type*} [Max R] (f g : α → β → R) :
    Matrix.of f ⊔ Matrix.of g = Matrix.of (f ⊔ g) := rfl

@[scoped simp, local grind =]
theorem of_inf_of {α β R : Type*} [Min R] (f g : α → β → R) :
    Matrix.of f ⊓ Matrix.of g = Matrix.of (f ⊓ g) := rfl

/-- For sign-restricted matrices `A` and `B`, `(A.cornerSum ⊔ B.cornerSum).cornerSumInv` is
sign-restricted (giving the Bruhat meet `A ⊓ B`). -/
theorem IsSignRestricted.cornerSumInv_sup {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hA : (IsSignRestricted A)) (hB : (IsSignRestricted B)) :
    (IsSignRestricted (cornerSumInv ((cornerSum A) ⊔ (cornerSum B)))) := by
  have hA' := (isSignRestricted_cornerSumInv_iff (cornerSum A)).mp
    (by simpa only [cornerSumInv_cornerSum] using hA)
  have hB' := (isSignRestricted_cornerSumInv_iff (cornerSum B)).mp
    (by simpa only [cornerSumInv_cornerSum] using hB)
  rw [isSignRestricted_cornerSumInv_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have ha := hA'.1 i j; have hb := hB'.1 i j
    simp only [matrix_sup_apply]; split_ifs at ha hb ⊢ <;> omega
  · have ha := hA'.2 i j; have hb := hB'.2 i j
    simp only [matrix_sup_apply]; split_ifs at ha hb ⊢ <;> omega

/-- For sign-restricted matrices `A` and `B`, `(A.cornerSum ⊓ B.cornerSum).cornerSumInv` is
sign-restricted (giving the Bruhat join `A ⊔ B`). -/
theorem IsSignRestricted.cornerSumInv_inf {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hA : (IsSignRestricted A)) (hB : (IsSignRestricted B)) :
    (IsSignRestricted (cornerSumInv ((cornerSum A) ⊓ (cornerSum B)))) := by
  have hA' := (isSignRestricted_cornerSumInv_iff (cornerSum A)).mp
    (by simpa only [cornerSumInv_cornerSum] using hA)
  have hB' := (isSignRestricted_cornerSumInv_iff (cornerSum B)).mp
    (by simpa only [cornerSumInv_cornerSum] using hB)
  rw [isSignRestricted_cornerSumInv_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · have ha := hA'.1 i j; have hb := hB'.1 i j
    simp only [matrix_inf_apply]; split_ifs at ha hb ⊢ <;> omega
  · have ha := hA'.2 i j; have hb := hB'.2 i j
    simp only [matrix_inf_apply]; split_ifs at ha hb ⊢ <;> omega

/-- Three-branch `{-1, 0, 1}` entry formula for `(A.cornerSum ⊔ B.cornerSum).cornerSumInv` in terms
of horizontal unit jumps of `T = A.cornerSum ⊔ B.cornerSum`. -/
theorem cornerSumInv_sup_apply_eq {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℤ}
    (hA : (IsSignRestricted A)) (hB : (IsSignRestricted B)) (i : Fin m) (j : Fin n) :
    let T := (cornerSum A) ⊔ (cornerSum B)
    let tLeft := if hj : 0 < j.1 then T i ⟨j.1 - 1, lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩ else 0
    let tUp := if hi : 0 < i.1 then T ⟨i.1 - 1, lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩ j else 0
    let tDiag :=
      if h : 0 < i.1 ∧ 0 < j.1 then
        T ⟨i.1 - 1, lt_trans (Nat.sub_lt h.1 zero_lt_one) i.2⟩
          ⟨j.1 - 1, lt_trans (Nat.sub_lt h.2 zero_lt_one) j.2⟩
      else 0
    (cornerSumInv T) i j =
      if T i j = tLeft + 1 ∧ tUp = tDiag then 1
      else if T i j = tLeft ∧ tUp = tDiag + 1 then -1
      else 0 := by
  have hT := (isSignRestricted_cornerSumInv_iff ((cornerSum A) ⊔ (cornerSum B))).mp
    (hA.cornerSumInv_sup hB)
  dsimp only
  rw [cornerSumInv_apply]
  have hcur := hT.1 i j
  by_cases hi : 0 < i.1
  · have hprev := hT.1 ⟨i.1 - 1, lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩ j
    by_cases hj : 0 < j.1 <;>
      simp only [hi, hj, and_self, and_false, ↓reduceDIte] at hcur hprev ⊢ <;>
      split_ifs <;> omega
  · by_cases hj : 0 < j.1 <;>
      simp only [hi, hj, ↓reduceDIte, and_true,
        show ¬ ((0 : ℤ) = 0 + 1) by decide, and_false, ↓reduceIte] at hcur ⊢ <;>
      split_ifs <;> omega

namespace SignRestrictedMatrix
variable {m n : ℕ}

/-- Computable Bruhat lattice structure on `SignRestrictedMatrix m n`, with join `A ⊔ B` given by
`(A.toMatrix.cornerSum ⊓ B.toMatrix.cornerSum).cornerSumInv` and meet `A ⊓ B` given by
`(A.toMatrix.cornerSum ⊔ B.toMatrix.cornerSum).cornerSumInv`. -/
instance instLattice : Lattice (SignRestrictedMatrix m n) where
  sup A B := ⟨(cornerSumInv ((cornerSum A.toMatrix) ⊓ (cornerSum B.toMatrix))),
    A.isSignRestricted.cornerSumInv_inf B.isSignRestricted⟩
  inf A B := ⟨(cornerSumInv ((cornerSum A.toMatrix) ⊔ (cornerSum B.toMatrix))),
    A.isSignRestricted.cornerSumInv_sup B.isSignRestricted⟩
  le_sup_left A B i j := by
    change (cornerSum (cornerSumInv ((cornerSum A.1) ⊓ (cornerSum B.1)))) i j ≤ (cornerSum A.1) i j
    rw [cornerSum_cornerSumInv, matrix_inf_apply]; exact inf_le_left
  le_sup_right A B i j := by
    change (cornerSum (cornerSumInv ((cornerSum A.1) ⊓ (cornerSum B.1)))) i j ≤ (cornerSum B.1) i j
    rw [cornerSum_cornerSumInv, matrix_inf_apply]; exact inf_le_right
  sup_le A B C hAC hBC i j := by
    change (cornerSum C.1) i j ≤ (cornerSum (cornerSumInv ((cornerSum A.1) ⊓ (cornerSum B.1)))) i j
    rw [cornerSum_cornerSumInv, matrix_inf_apply]; exact le_inf (hAC i j) (hBC i j)
  inf_le_left A B i j := by
    change (cornerSum A.1) i j ≤ (cornerSum (cornerSumInv ((cornerSum A.1) ⊔ (cornerSum B.1)))) i j
    rw [cornerSum_cornerSumInv, matrix_sup_apply]; exact le_sup_left
  inf_le_right A B i j := by
    change (cornerSum B.1) i j ≤ (cornerSum (cornerSumInv ((cornerSum A.1) ⊔ (cornerSum B.1)))) i j
    rw [cornerSum_cornerSumInv, matrix_sup_apply]; exact le_sup_right
  le_inf A B C hAB hAC i j := by
    change (cornerSum (cornerSumInv ((cornerSum B.1) ⊔ (cornerSum C.1)))) i j ≤ (cornerSum A.1) i j
    rw [cornerSum_cornerSumInv, matrix_sup_apply]; exact sup_le (hAB i j) (hAC i j)

theorem sup_toMatrix (A B : SignRestrictedMatrix m n) :
    (A ⊔ B).toMatrix = (cornerSumInv ((cornerSum A.toMatrix) ⊓ (cornerSum B.toMatrix))) := rfl

theorem inf_toMatrix (A B : SignRestrictedMatrix m n) :
    (A ⊓ B).toMatrix = (cornerSumInv ((cornerSum A.toMatrix) ⊔ (cornerSum B.toMatrix))) := rfl

@[simp, grind =]
theorem cornerSum_sup (A B : SignRestrictedMatrix m n) :
    (cornerSum (A ⊔ B).toMatrix) = (cornerSum A.toMatrix) ⊓ (cornerSum B.toMatrix) :=
  cornerSum_cornerSumInv _

@[simp, grind =]
theorem cornerSum_inf (A B : SignRestrictedMatrix m n) :
    (cornerSum (A ⊓ B).toMatrix) = (cornerSum A.toMatrix) ⊔ (cornerSum B.toMatrix) :=
  cornerSum_cornerSumInv _

/-- Computable distributive lattice structure on `(SignRestrictedMatrix m n, ≤_B)`. -/
instance instDistribLattice : DistribLattice (SignRestrictedMatrix m n) where
  le_sup_inf A B C i j := by
    change (cornerSum (A ⊔ B ⊓ C).toMatrix) i j ≤ (cornerSum ((A ⊔ B) ⊓ (A ⊔ C)).toMatrix) i j
    simp only [cornerSum_sup, cornerSum_inf, matrix_sup_apply, matrix_inf_apply]
    omega

/-- Complete distributive lattice structure on the finite bounded distributive lattice
`(SignRestrictedMatrix m n, ≤_B)`. -/
noncomputable instance instCompleteDistribLattice :
    CompleteDistribLattice (SignRestrictedMatrix m n) :=
  Fintype.toCompleteDistribLattice (SignRestrictedMatrix m n)

end SignRestrictedMatrix

/-- In `(SignRestrictedMatrix 2 2, ≤_B)`, `exBruhatP` is the least upper bound of
`{exBruhatB.toSignRestricted, exBruhatG.toSignRestricted}`. -/
theorem isLUB_exBruhatB_exBruhatG_exBruhatP :
    IsLUB {exBruhatB.toSignRestricted, exBruhatG.toSignRestricted} exBruhatP := by
  have heq : exBruhatB.toSignRestricted ⊔ exBruhatG.toSignRestricted = exBruhatP := by decide
  exact heq ▸ isLUB_pair

/-- In `(SignRestrictedMatrix 2 2, ≤_B)`, `exBruhatP` is the greatest lower bound of
`{exBruhatC.toSignRestricted, exBruhatD.toSignRestricted}`. -/
theorem isGLB_exBruhatC_exBruhatD_exBruhatP :
    IsGLB {exBruhatC.toSignRestricted, exBruhatD.toSignRestricted} exBruhatP := by
  have heq : exBruhatC.toSignRestricted ⊓ exBruhatD.toSignRestricted = exBruhatP := by decide
  exact heq ▸ isGLB_pair

end BruhatLattice

/-! ### 3. Meet-density, `6 × 6` benchmark, join-density, and Dedekind--MacNeille completion -/

section DedekindMacNeille

private lemma isNonnegSRM_singleRow {m n : ℕ} (i₀ : Fin m) (v : Fin n → ℤ)
    (hv : ∀ j, v j = 0 ∨ v j = 1) :
    (IsNonnegSignRestricted (Matrix.of fun i j ↦ if i = i₀ then v j else 0)) := by
  rw [isNonnegSignRestricted_iff_isZeroOneValued_colSum_le_one, isZeroOneValued_iff]
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · simp only [of_apply]; split_ifs with h
    · exact hv j
    · exact Or.inl rfl
  · rw [colSum_apply, sum_eq_single i₀]
    · simp only [of_apply, ↓reduceIte]; rcases hv j with h | h <;> omega
    · intro i _ hne; simp [hne]
    · simp

private lemma cornerSum_singleRow {m n : ℕ} (i₀ : Fin m) (v : Fin n → ℤ) (p : Fin m) (j : Fin n) :
    (cornerSum (Matrix.of fun i q ↦ if i = i₀ then v q else 0)) p j =
      if i₀ ≤ p then ∑ q : Fin n with q ≤ j, v q else 0 := by
  rw [cornerSum_eq_sum_partialRowSum]
  have hrow : ∀ r : Fin m,
      (partialRowSum (Matrix.of fun i q ↦ if i = i₀ then v q else 0)) r j =
        if r = i₀ then ∑ q : Fin n with q ≤ j, v q else 0 := fun r ↦ by
    rw [partialRowSum_apply]; by_cases hr : r = i₀ <;> simp [hr]
  simp_rw [hrow]
  split_ifs with hip
  · rw [sum_eq_single i₀]
    · simp
    · intro r _ hne; simp [hne]
    · intro hnot; exact absurd (mem_filter.mpr ⟨mem_univ i₀, hip⟩) hnot
  · exact sum_eq_zero fun r hr ↦ by
      have hne : r ≠ i₀ := fun h ↦ hip (h ▸ (mem_filter.mp hr).2); simp [hne]

/-- Single-row nonnegative sign-restricted matrix `A^{(i)}` associated with `A ∈ 𝒮_{m,n}` and row
`i : Fin m`, placing `1` at `(i, j)` whenever `A.toMatrix.partialColSum i j = 1` and `0`
elsewhere. -/
def rowJumpNonnegSRM {m n : ℕ} (A : SignRestrictedMatrix m n) (i : Fin m) :
    NonnegSignRestrictedMatrix m n :=
  ⟨Matrix.of fun p j ↦ if p = i ∧ (partialColSum A.toMatrix) i j = 1 then 1 else 0, by
    have heq : (Matrix.of fun p j ↦
        if p = i ∧ (partialColSum A.toMatrix) i j = 1 then (1 : ℤ) else 0) =
        Matrix.of fun p j ↦ if p = i then (if (partialColSum A.toMatrix) i j = 1 then 1 else 0)
          else 0 := by ext p j; simp [ite_and]
    rw [heq]
    exact isNonnegSRM_singleRow i _ fun j ↦ by split_ifs <;> simp⟩

theorem rowJumpNonnegSRM_def {m n : ℕ} (A : SignRestrictedMatrix m n) (i : Fin m) :
    (rowJumpNonnegSRM A i).toMatrix =
      Matrix.of fun p j ↦ if p = i ∧ (partialColSum A.toMatrix) i j = 1 then 1 else 0 := by rfl

@[simp, grind =]
theorem rowJumpNonnegSRM_apply {m n : ℕ} (A : SignRestrictedMatrix m n) (i p : Fin m)
    (j : Fin n) :
    rowJumpNonnegSRM A i p j = if p = i ∧ (partialColSum A.toMatrix) i j = 1 then 1 else 0 := by rfl

/-- Entry `(p, j)` of `rowJumpNonnegSRM A i` equals `1` if and only if `p = i` and row `i` of
`A.toMatrix.cornerSum` strictly increases at column `j` (with zero left boundary). -/
theorem rowJumpNonnegSRM_eq_one_iff_cornerSum_lt {m n : ℕ} (A : SignRestrictedMatrix m n)
    (i p : Fin m) (j : Fin n) :
    rowJumpNonnegSRM A i p j = 1 ↔
      p = i ∧
        (if hj : 0 < j.1 then
          (cornerSum A.toMatrix) i ⟨j.1 - 1, lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩
        else 0) < (cornerSum A.toMatrix) i j := by
  rw [rowJumpNonnegSRM_apply]
  have hcol := A.isSignRestricted.partialColSum_eq_zero_or_one i j
  rw [partialColSum_eq_cornerSum_sub] at hcol ⊢
  by_cases hp : p = i
  · simp only [hp, true_and]
    rcases hcol with h | h <;> split_ifs at h ⊢ <;> omega
  · simp [hp]

@[simp, grind =]
theorem cornerSum_rowJumpNonnegSRM {m n : ℕ} (A : SignRestrictedMatrix m n) (i p : Fin m)
    (j : Fin n) :
    (cornerSum (rowJumpNonnegSRM A i).toMatrix) p j =
      if i ≤ p then (cornerSum A.toMatrix) i j else 0 := by
  have heq : (rowJumpNonnegSRM A i).toMatrix =
      Matrix.of fun r q ↦ if r = i then (partialColSum A.toMatrix) i q else 0 := by
    ext r q
    rw [rowJumpNonnegSRM_def, of_apply, of_apply]
    rcases A.isSignRestricted.partialColSum_eq_zero_or_one i q with h | h <;>
      by_cases hr : r = i <;> simp [hr, h]
  rw [heq, cornerSum_singleRow, ← cornerSum_eq_sum_partialColSum]

/-- Every `rowJumpNonnegSRM A i` is a Bruhat upper bound of `A`. -/
theorem le_rowJumpNonnegSRM {m n : ℕ} (A : SignRestrictedMatrix m n) (i : Fin m) :
    A ≤ (rowJumpNonnegSRM A i).toSignRestricted := fun p j ↦ by
  rw [NonnegSignRestrictedMatrix.toSignRestricted_toMatrix, cornerSum_rowJumpNonnegSRM]
  split_ifs with hip
  · exact A.isSignRestricted.monotone_cornerSum_col j hip
  · exact A.isSignRestricted.cornerSum_nonneg p j

/-- **Meet-density of `𝒮⁺_{m,n}` in `𝒮_{m,n}`**: every `A : SignRestrictedMatrix m n` is the Bruhat
meet of the `m` single-row nonnegative sign-restricted matrices `rowJumpNonnegSRM A i`. -/
theorem inf_rowJumpNonnegSRM_eq {m n : ℕ} (A : SignRestrictedMatrix m n) :
    (univ.inf fun i : Fin m ↦ (rowJumpNonnegSRM A i).toSignRestricted) = A := by
  refine le_antisymm (fun p j ↦ ?_) (Finset.le_inf fun i _ ↦ le_rowJumpNonnegSRM A i)
  have hp : univ.inf (fun i : Fin m ↦ (rowJumpNonnegSRM A i).toSignRestricted) ≤
      (rowJumpNonnegSRM A p).toSignRestricted := Finset.inf_le (mem_univ p)
  simpa only [NonnegSignRestrictedMatrix.toSignRestricted_toMatrix, cornerSum_rowJumpNonnegSRM,
    le_refl, ↓reduceIte] using hp p j

/-- Concrete `6 × 6` sign-restricted matrix illustrating the single-row meet decomposition. -/
def exFengA : SignRestrictedMatrix 6 6 :=
  ⟨Matrix.of ![![0, 1, 0, 1, 1, 0], ![0, 0, 1, -1, 0, 1], ![1, 0, -1, 1, 0, -1],
      ![0, 0, 1, 0, -1, 1], ![0, 0, 0, 0, 1, -1], ![0, 0, 0, 0, 0, 1]], by
    rw [isSignRestricted_iff_partialSums]
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
      fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩⟩

/-- Sum-matrix `Σ(exFengA)` of the `6 × 6` benchmark matrix `exFengA`. -/
theorem cornerSum_exFengA :
    (cornerSum exFengA.toMatrix) =
      Matrix.of ![![0, 1, 1, 2, 3, 3], ![0, 1, 2, 2, 3, 4], ![1, 2, 2, 3, 4, 4],
        ![1, 2, 3, 4, 4, 5], ![1, 2, 3, 4, 5, 5], ![1, 2, 3, 4, 5, 6]] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- Explicit nonzero rows of the six `rowJumpNonnegSRM exFengA i` factors (`i = 0, ..., 5`). -/
theorem rowJumpNonnegSRM_exFengA_row :
    (rowJumpNonnegSRM exFengA 0).toMatrix.row 0 = ![0, 1, 0, 1, 1, 0] ∧
    (rowJumpNonnegSRM exFengA 1).toMatrix.row 1 = ![0, 1, 1, 0, 1, 1] ∧
    (rowJumpNonnegSRM exFengA 2).toMatrix.row 2 = ![1, 1, 0, 1, 1, 0] ∧
    (rowJumpNonnegSRM exFengA 3).toMatrix.row 3 = ![1, 1, 1, 1, 0, 1] ∧
    (rowJumpNonnegSRM exFengA 4).toMatrix.row 4 = ![1, 1, 1, 1, 1, 0] ∧
    (rowJumpNonnegSRM exFengA 5).toMatrix.row 5 = ![1, 1, 1, 1, 1, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext j; fin_cases j <;> decide)

/-- Corner-sum matrix of `rowJumpNonnegSRM exFengA 2`, the row-`2` jump factor of `exFengA`. -/
theorem cornerSum_rowJumpNonnegSRM_exFengA_two :
    (cornerSum (rowJumpNonnegSRM exFengA 2).toMatrix) =
      Matrix.of ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![1, 2, 2, 3, 4, 4],
        ![1, 2, 2, 3, 4, 4], ![1, 2, 2, 3, 4, 4], ![1, 2, 2, 3, 4, 4]] := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `exFengA` equals the Bruhat meet of its six single-row factors in `𝒮⁺_{6,6}`. -/
theorem inf_rowJumpNonnegSRM_exFengA :
    (univ.inf fun i : Fin 6 ↦ (rowJumpNonnegSRM exFengA i).toSignRestricted) = exFengA :=
  inf_rowJumpNonnegSRM_eq exFengA

/-- Two-row nonnegative sign-restricted matrix associated with `A ∈ 𝒮_{m,n}` and `i₀ : Fin m`,
placing `1`s in row `0` where `A.toMatrix.partialColSum i₀ j = 1`, `1`s in row `i₀ + 1` (when
`i₀.1 + 1 < m`) where `A.toMatrix.partialColSum i₀ j = 0`, and `0` elsewhere. -/
def twoRowUpperNonnegSRM {m n : ℕ} (A : SignRestrictedMatrix m n) (i₀ : Fin m) :
    NonnegSignRestrictedMatrix m n :=
  ⟨Matrix.of fun p j ↦
      if p.1 = 0 then if (partialColSum A.toMatrix) i₀ j = 1 then 1 else 0
      else if p.1 = i₀.1 + 1 then if (partialColSum A.toMatrix) i₀ j = 0 then 1 else 0 else 0, by
    have hm : 0 < m := Nat.zero_lt_of_lt i₀.2
    rw [isNonnegSignRestricted_iff_isZeroOneValued_colSum_le_one, isZeroOneValued_iff]
    refine ⟨fun p j ↦ by simp only [of_apply]; split_ifs <;> simp, fun j ↦ ?_⟩
    rw [colSum_apply]
    rcases A.isSignRestricted.partialColSum_eq_zero_or_one i₀ j with h | h
    · by_cases hlt : i₀.1 + 1 < m
      · rw [sum_eq_single ⟨i₀.1 + 1, hlt⟩]
        · simp [h]
        · intro p _ hne; have hpne : p.1 ≠ i₀.1 + 1 := fun hv ↦ hne (Fin.ext hv)
          simp [of_apply, hpne, h]
        · simp
      · have hzero : ∀ p : Fin m,
            (if p.1 = 0 then if (partialColSum A.toMatrix) i₀ j = 1 then (1 : ℤ) else 0
              else if p.1 = i₀.1 + 1 then if (partialColSum A.toMatrix) i₀ j = 0 then 1 else 0
              else 0) = 0 := fun p ↦ by
          have hpne : p.1 ≠ i₀.1 + 1 := by omega
          simp [hpne, h]
        simp [of_apply, hzero]
    · rw [sum_eq_single ⟨0, hm⟩]
      · simp [h]
      · intro p _ hne; have hpne : p.1 ≠ 0 := fun hv ↦ hne (Fin.ext hv); simp [of_apply, hpne, h]
      · simp⟩

theorem twoRowUpperNonnegSRM_def {m n : ℕ} (A : SignRestrictedMatrix m n) (i₀ : Fin m) :
    (twoRowUpperNonnegSRM A i₀).toMatrix = Matrix.of fun p j ↦
      if p.1 = 0 then if (partialColSum A.toMatrix) i₀ j = 1 then 1 else 0
      else if p.1 = i₀.1 + 1 then if (partialColSum A.toMatrix) i₀ j = 0 then 1 else 0
      else 0 := by rfl

@[simp, grind =]
theorem twoRowUpperNonnegSRM_apply {m n : ℕ} (A : SignRestrictedMatrix m n) (i₀ p : Fin m)
    (j : Fin n) :
    twoRowUpperNonnegSRM A i₀ p j =
      if p.1 = 0 then if (partialColSum A.toMatrix) i₀ j = 1 then 1 else 0
      else if p.1 = i₀.1 + 1 then if (partialColSum A.toMatrix) i₀ j = 0 then 1 else 0
      else 0 := by rfl

private lemma partialColSum_twoRowUpperNonnegSRM {m n : ℕ} (A : SignRestrictedMatrix m n)
    (i₀ p : Fin m) (j : Fin n) :
    (partialColSum (twoRowUpperNonnegSRM A i₀).toMatrix) p j =
      if p ≤ i₀ then (partialColSum A.toMatrix) i₀ j else 1 := by
  have hm : 0 < m := Nat.zero_lt_of_lt i₀.2
  let r₀ : Fin m := ⟨0, hm⟩
  rw [partialColSum_apply]
  split_ifs with hpi
  · rw [sum_eq_single r₀]
    · rcases A.isSignRestricted.partialColSum_eq_zero_or_one i₀ j with h | h <;> simp [r₀, h]
    · intro r hr hne
      have hr0 : r.1 ≠ 0 := fun hv ↦ hne (Fin.ext hv)
      have hrle : r.1 ≤ p.1 := (mem_filter.mp hr).2
      have hle' : p.1 ≤ i₀.1 := hpi
      have hr1 : r.1 ≠ i₀.1 + 1 := by omega
      simp [hr0, hr1]
    · intro hnot
      exact False.elim (hnot (mem_filter.mpr ⟨mem_univ r₀, Fin.le_def.mpr (Nat.zero_le p.1)⟩))
  · have hlt : i₀.1 + 1 ≤ p.1 := by rw [Fin.le_def] at hpi; omega
    let r₁ : Fin m := ⟨i₀.1 + 1, lt_of_le_of_lt hlt p.2⟩
    have hne01 : r₀ ≠ r₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [r₀, r₁] at this; omega
    have hsub : ({r₀, r₁} : Finset (Fin m)) ⊆ univ.filter (fun r : Fin m ↦ r ≤ p) := by
      intro r hr
      rcases mem_insert.mp hr with rfl | hr'
      · exact mem_filter.mpr ⟨mem_univ _, Fin.le_def.mpr (Nat.zero_le p.1)⟩
      · rw [mem_singleton.mp hr']; exact mem_filter.mpr ⟨mem_univ _, Fin.le_def.mpr hlt⟩
    rw [← sum_subset hsub]
    · rw [sum_pair hne01]
      rcases A.isSignRestricted.partialColSum_eq_zero_or_one i₀ j with h | h <;> simp [r₀, r₁, h]
    · intro r _ hnot
      have hr0 : r.1 ≠ 0 := fun hv ↦ hnot (mem_insert.mpr (Or.inl (Fin.ext hv)))
      have hr1 : r.1 ≠ i₀.1 + 1 := fun hv ↦
        hnot (mem_insert.mpr (Or.inr (mem_singleton.mpr (Fin.ext hv))))
      simp [hr0, hr1]

@[simp, grind =]
theorem cornerSum_twoRowUpperNonnegSRM {m n : ℕ} (A : SignRestrictedMatrix m n) (i₀ p : Fin m)
    (j : Fin n) :
    (cornerSum (twoRowUpperNonnegSRM A i₀).toMatrix) p j =
      if p ≤ i₀ then (cornerSum A.toMatrix) i₀ j else (j.1 : ℤ) + 1 := by
  rw [cornerSum_eq_sum_partialColSum]
  simp_rw [partialColSum_twoRowUpperNonnegSRM]
  split_ifs with hpi
  · exact (cornerSum_eq_sum_partialColSum A.toMatrix i₀ j).symm
  · have hm : 0 < m := Nat.zero_lt_of_lt i₀.2
    have hups := cornerSum_upsilonMatrix_of_pos hm p j
    rw [cornerSum_eq_sum_partialColSum] at hups
    have hpcs : ∀ q : Fin n, (partialColSum (upsilonMatrix m n)) p q = 1 := fun q ↦ by
      let r₀ : Fin m := ⟨0, hm⟩
      rw [partialColSum_apply, sum_eq_single r₀]
      · simp [r₀]
      · intro r _ hne; have hr : r.1 ≠ 0 := fun hv ↦ hne (Fin.ext hv); simp [hr]
      · intro hnot
        exact False.elim (hnot (mem_filter.mpr ⟨mem_univ r₀, Fin.le_def.mpr (Nat.zero_le p.1)⟩))
    simpa only [hpcs] using hups

/-- Every `(twoRowUpperNonnegSRM A i₀).toSignRestricted` is a Bruhat lower bound of `A`. -/
theorem twoRowUpperNonnegSRM_le {m n : ℕ} (A : SignRestrictedMatrix m n) (i₀ : Fin m) :
    (twoRowUpperNonnegSRM A i₀).toSignRestricted ≤ A := fun p j ↦ by
  rw [NonnegSignRestrictedMatrix.toSignRestricted_toMatrix, cornerSum_twoRowUpperNonnegSRM]
  split_ifs with hpi
  · exact A.isSignRestricted.monotone_cornerSum_col j hpi
  · exact A.isSignRestricted.cornerSum_le p j

/-- **Join-density of `𝒮⁺_{m,n}` in `𝒮_{m,n}`**: every `A : SignRestrictedMatrix m n` is the Bruhat
join of `(twoRowUpperNonnegSRM A i₀).toSignRestricted` over `i₀ : Fin m`. -/
theorem sup_twoRowUpperNonnegSRM_eq {m n : ℕ} (A : SignRestrictedMatrix m n) :
    (univ.sup fun i₀ : Fin m ↦ (twoRowUpperNonnegSRM A i₀).toSignRestricted) = A := by
  refine le_antisymm (Finset.sup_le fun i₀ _ ↦ twoRowUpperNonnegSRM_le A i₀) (fun p j ↦ ?_)
  have hp := Finset.le_sup (f := fun i₀ : Fin m ↦ (twoRowUpperNonnegSRM A i₀).toSignRestricted)
    (mem_univ p)
  simpa only [NonnegSignRestrictedMatrix.toSignRestricted_toMatrix, cornerSum_twoRowUpperNonnegSRM,
    le_refl, ↓reduceIte] using hp p j

namespace SignRestrictedMatrix
variable {m n : ℕ}

/-- Dedekind cut on `NonnegSignRestrictedMatrix m n` induced by `A : SignRestrictedMatrix m n`,
with extent `{X | X.toSignRestricted ≤ A}` and intent `{Y | A ≤ Y.toSignRestricted}`. -/
def toDedekindCut (A : SignRestrictedMatrix m n) :
    DedekindCut (NonnegSignRestrictedMatrix m n) where
  extent := {X | X.toSignRestricted ≤ A}
  intent := {Y | A ≤ Y.toSignRestricted}
  upperPolar_extent := by
    ext Y
    simp only [mem_upperPolar_iff, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun hAY X hXA ↦
      NonnegSignRestrictedMatrix.toSignRestrictedOrderEmbedding.map_rel_iff.mp (hXA.trans hAY)⟩
    rw [← sup_twoRowUpperNonnegSRM_eq A]
    exact Finset.sup_le fun i₀ _ ↦
      NonnegSignRestrictedMatrix.toSignRestrictedOrderEmbedding.map_rel_iff.mpr
        (h (twoRowUpperNonnegSRM_le A i₀))
  lowerPolar_intent := by
    ext X
    simp only [mem_lowerPolar_iff, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun hXA Y hAY ↦
      NonnegSignRestrictedMatrix.toSignRestrictedOrderEmbedding.map_rel_iff.mp (hXA.trans hAY)⟩
    rw [← inf_rowJumpNonnegSRM_eq A]
    exact Finset.le_inf fun i _ ↦
      NonnegSignRestrictedMatrix.toSignRestrictedOrderEmbedding.map_rel_iff.mpr
        (h (le_rowJumpNonnegSRM A i))

@[simp, grind =]
theorem left_toDedekindCut (A : SignRestrictedMatrix m n) :
    A.toDedekindCut.left = {X | X.toSignRestricted ≤ A} := by rfl

@[simp, grind =]
theorem right_toDedekindCut (A : SignRestrictedMatrix m n) :
    A.toDedekindCut.right = {Y | A ≤ Y.toSignRestricted} := by rfl

private lemma factorEmbedding_toDedekindCut (A : SignRestrictedMatrix m n) :
    DedekindCut.factorEmbedding NonnegSignRestrictedMatrix.toSignRestrictedOrderEmbedding
        A.toDedekindCut = A := by
  rw [DedekindCut.factorEmbedding_apply]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro _ ⟨X, hX, rfl⟩
    exact hX
  · conv_lhs => rw [← sup_twoRowUpperNonnegSRM_eq A]
    exact Finset.sup_le fun i₀ _ ↦
      le_sSup ⟨twoRowUpperNonnegSRM A i₀, twoRowUpperNonnegSRM_le A i₀, rfl⟩

/-- `DedekindCut.factorEmbedding` along `NonnegSignRestrictedMatrix.toSignRestrictedOrderEmbedding`
is surjective onto `SignRestrictedMatrix m n`. -/
theorem surjective_factorEmbedding_toSignRestricted :
    Function.Surjective
      (DedekindCut.factorEmbedding
        (NonnegSignRestrictedMatrix.toSignRestrictedOrderEmbedding (m := m) (n := n))) :=
  fun A ↦ ⟨A.toDedekindCut, factorEmbedding_toDedekindCut A⟩

/-- **Dedekind--MacNeille completion isomorphism**: `(SignRestrictedMatrix m n, ≤_B)` is
canonically order-isomorphic to `DedekindCut (NonnegSignRestrictedMatrix m n)`. -/
noncomputable def equivDedekindCut (m n : ℕ) :
    SignRestrictedMatrix m n ≃o DedekindCut (NonnegSignRestrictedMatrix m n) where
  toFun := toDedekindCut
  invFun := DedekindCut.factorEmbedding NonnegSignRestrictedMatrix.toSignRestrictedOrderEmbedding
  left_inv := factorEmbedding_toDedekindCut
  right_inv C :=
    (DedekindCut.factorEmbedding
      NonnegSignRestrictedMatrix.toSignRestrictedOrderEmbedding).injective
      (factorEmbedding_toDedekindCut _)
  map_rel_iff' {A B} := by
    change A.toDedekindCut ≤ B.toDedekindCut ↔ A ≤ B
    rw [← (DedekindCut.factorEmbedding
      NonnegSignRestrictedMatrix.toSignRestrictedOrderEmbedding).map_rel_iff,
      factorEmbedding_toDedekindCut, factorEmbedding_toDedekindCut]

@[simp, grind =]
theorem left_equivDedekindCut (A : SignRestrictedMatrix m n) :
    (equivDedekindCut m n A).left = {X | X.toSignRestricted ≤ A} := by rfl

@[simp, grind =]
theorem right_equivDedekindCut (A : SignRestrictedMatrix m n) :
    (equivDedekindCut m n A).right = {Y | A ≤ Y.toSignRestricted} := by rfl

@[simp, grind =]
theorem equivDedekindCut_symm_apply (C : DedekindCut (NonnegSignRestrictedMatrix m n)) :
    (equivDedekindCut m n).symm C =
      DedekindCut.factorEmbedding NonnegSignRestrictedMatrix.toSignRestrictedOrderEmbedding C := by
  rfl

@[simp, grind =]
theorem equivDedekindCut_toSignRestricted (X : NonnegSignRestrictedMatrix m n) :
    equivDedekindCut m n X.toSignRestricted = DedekindCut.principal X := by
  ext Y; rfl

end SignRestrictedMatrix

end DedekindMacNeille

/-! ### 4. Meet-irreducibles, Birkhoff representations, and `2 × 2` fibers -/

section MeetIrreduciblesAndBirkhoff

/-- `1 × 3` single-row nonnegative sign-restricted matrix `![![1, 0, 1]]` with a zero gap at
column `1` between two `1`-entries. -/
def exSingleRowGap : NonnegSignRestrictedMatrix 1 3 := ⟨Matrix.of ![![1, 0, 1]], by decide⟩

/-- First single-row factor `![![0, 1, 1]]` in the meet decomposition of `exSingleRowGap`. -/
def exSingleRowGapFactor1 : NonnegSignRestrictedMatrix 1 3 := ⟨Matrix.of ![![0, 1, 1]], by decide⟩

/-- Second single-row factor `![![1, 0, 0]]` in the meet decomposition of `exSingleRowGap`. -/
def exSingleRowGapFactor2 : NonnegSignRestrictedMatrix 1 3 := ⟨Matrix.of ![![1, 0, 0]], by decide⟩

/-- `exSingleRowGap` lies in `NonnegSignRestrictedMatrix 1 3` and has exactly one nonzero row,
yet decomposes properly as `![![0, 1, 1]] ⊓ ![![1, 0, 0]]` and is therefore not meet-irreducible
in `SignRestrictedMatrix 1 3`. -/
theorem not_infIrred_exSingleRowGap :
    (univ.filter fun i : Fin 1 ↦ exSingleRowGap.toMatrix.row i ≠ 0).card = 1 ∧
      exSingleRowGapFactor1.toSignRestricted ⊓ exSingleRowGapFactor2.toSignRestricted =
        exSingleRowGap.toSignRestricted ∧
      exSingleRowGapFactor1.toSignRestricted ≠ exSingleRowGap.toSignRestricted ∧
      exSingleRowGapFactor2.toSignRestricted ≠ exSingleRowGap.toSignRestricted ∧
      ¬ InfIrred exSingleRowGap.toSignRestricted := by
  have hcard : (univ.filter fun i : Fin 1 ↦ exSingleRowGap.toMatrix.row i ≠ 0).card = 1 := by
    have hne : exSingleRowGap.toMatrix.row 0 ≠ 0 := fun h ↦ by
      have h0 := congr_fun h 0; simp [exSingleRowGap] at h0
    have hf : (univ.filter fun i : Fin 1 ↦ exSingleRowGap.toMatrix.row i ≠ 0) = {0} := by
      ext i; fin_cases i; simp [hne]
    rw [hf, card_singleton]
  have hinf : exSingleRowGapFactor1.toSignRestricted ⊓ exSingleRowGapFactor2.toSignRestricted =
      exSingleRowGap.toSignRestricted := by decide
  have hne1 : exSingleRowGapFactor1.toSignRestricted ≠ exSingleRowGap.toSignRestricted := by decide
  have hne2 : exSingleRowGapFactor2.toSignRestricted ≠ exSingleRowGap.toSignRestricted := by decide
  exact ⟨hcard, hinf, hne1, hne2, fun hirr ↦ (hirr.2 hinf).elim hne1 hne2⟩

namespace SignRestrictedMatrix
variable {m n : ℕ}

/-- A sign-restricted matrix `A` is a **contiguous single-row matrix** (`IsContiguousSingleRow`) if
there exist a row `i₀ : Fin m` and column endpoints `a ≤ b` in `Fin n` such that `A` equals `1` on
`{i₀} × [a, b]` and `0` everywhere else. -/
def IsContiguousSingleRow (A : SignRestrictedMatrix m n) : Prop :=
  ∃ (i₀ : Fin m) (a b : Fin n), a ≤ b ∧
    ∀ i j, A i j = if i = i₀ ∧ a ≤ j ∧ j ≤ b then 1 else 0

theorem isContiguousSingleRow_def (A : SignRestrictedMatrix m n) :
    A.IsContiguousSingleRow ↔
      ∃ (i₀ : Fin m) (a b : Fin n), a ≤ b ∧
        ∀ i j, A i j = if i = i₀ ∧ a ≤ j ∧ j ≤ b then 1 else 0 := Iff.rfl

@[simp, grind =]
theorem isContiguousSingleRow_iff {A : SignRestrictedMatrix m n} :
    A.IsContiguousSingleRow ↔
      ∃ (i₀ : Fin m) (a b : Fin n), a ≤ b ∧
        ∀ i j, A i j = if i = i₀ ∧ a ≤ j ∧ j ≤ b then 1 else 0 := Iff.rfl

private lemma sum_ite_eq_le {n : ℕ} (c j : Fin n) :
    (∑ q : Fin n with q ≤ j, if q = c then (1 : ℤ) else 0) = if c ≤ j then 1 else 0 := by
  split_ifs with hcj
  · rw [sum_eq_single c]
    · simp
    · intro q _ hne; simp [hne]
    · intro hnot; exact absurd (mem_filter.mpr ⟨mem_univ c, hcj⟩) hnot
  · exact sum_eq_zero fun q hq ↦ by
      have hne : q ≠ c := fun h ↦ hcj (h ▸ (mem_filter.mp hq).2); simp [hne]

private lemma card_filter_gt_le_fin {n : ℕ} {j b : Fin n} (hjb : j ≤ b) :
    (univ.filter fun q : Fin n ↦ j < q ∧ q ≤ b).card = b.1 - j.1 := by
  have hunion : (univ.filter fun q : Fin n ↦ q ≤ b) =
      (univ.filter fun q : Fin n ↦ q ≤ j) ∪ (univ.filter fun q : Fin n ↦ j < q ∧ q ≤ b) := by
    ext q; simp only [mem_filter, mem_univ, true_and, mem_union, Fin.le_def, Fin.lt_def]; omega
  have hdisj : Disjoint (univ.filter fun q : Fin n ↦ q ≤ j)
      (univ.filter fun q : Fin n ↦ j < q ∧ q ≤ b) := by
    rw [disjoint_filter]; intro q _ h1 h2; exact not_lt_of_ge h1 h2.1
  have hc_le : ∀ x : Fin n, (univ.filter fun q : Fin n ↦ q ≤ x).card = x.1 + 1 := fun x ↦ by
    have hbij : (univ.filter fun q : Fin n ↦ q ≤ x) =
        univ.map (Fin.castLEEmb (Nat.succ_le_of_lt x.2)) := by
      ext q; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply, Fin.le_def]
      exact ⟨fun hq ↦ ⟨⟨q.1, Nat.lt_succ_of_le hq⟩, rfl⟩,
        fun ⟨r, hr⟩ ↦ hr ▸ Nat.le_of_lt_succ r.2⟩
    rw [hbij, card_map, card_fin]
  have hcard := congrArg Finset.card hunion
  rw [card_union_of_disjoint hdisj, hc_le b, hc_le j] at hcard; omega

private lemma cornerSum_of_contiguousSingleRow {A : SignRestrictedMatrix m n}
    {i₀ : Fin m} {a b : Fin n} (hab : a ≤ b)
    (hA : ∀ i j, A i j = if i = i₀ ∧ a ≤ j ∧ j ≤ b then 1 else 0)
    (p : Fin m) (j : Fin n) :
    (cornerSum A.toMatrix) p j =
      if i₀ ≤ p ∧ a ≤ j then min (j.1 : ℤ) (b.1 : ℤ) - (a.1 : ℤ) + 1 else 0 := by
  have heq : A.toMatrix = Matrix.of fun i q ↦
      if i = i₀ then (if a ≤ q ∧ q ≤ b then (1 : ℤ) else 0) else 0 := by
    ext i q; simpa [ite_and] using hA i q
  rw [heq, cornerSum_singleRow]
  by_cases hip : i₀ ≤ p
  · simp only [hip, true_and, ↓reduceIte]
    by_cases haj : a ≤ j
    · simp only [haj, ↓reduceIte, sum_boole, filter_filter]
      by_cases hjb : j ≤ b
      · have hfilt : (univ.filter fun q : Fin n ↦ q ≤ j ∧ (a ≤ q ∧ q ≤ b)) =
            insert a (univ.filter fun q : Fin n ↦ a < q ∧ q ≤ j) := by
          ext q; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.lt_def,
            Fin.ext_iff]
          have h1 : j.1 ≤ b.1 := hjb; have h2 : a.1 ≤ j.1 := haj; omega
        have hmin : min (j.1 : ℤ) (b.1 : ℤ) = (j.1 : ℤ) := min_eq_left (by exact_mod_cast hjb)
        rw [hfilt, card_insert_of_notMem (by simp), card_filter_gt_le_fin haj, hmin]
        have h1 : a.1 ≤ j.1 := haj; omega
      · have hfilt : (univ.filter fun q : Fin n ↦ q ≤ j ∧ (a ≤ q ∧ q ≤ b)) =
            insert a (univ.filter fun q : Fin n ↦ a < q ∧ q ≤ b) := by
          ext q; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.lt_def,
            Fin.ext_iff]
          have h1 : b.1 < j.1 := lt_of_not_ge hjb; have h2 : a.1 ≤ b.1 := hab; omega
        have hbj : b ≤ j := le_of_not_ge hjb
        have hmin : min (j.1 : ℤ) (b.1 : ℤ) = (b.1 : ℤ) := min_eq_right (by exact_mod_cast hbj)
        rw [hfilt, card_insert_of_notMem (by simp), card_filter_gt_le_fin hab, hmin]
        have h1 : a.1 ≤ b.1 := hab; omega
    · simp only [haj, ↓reduceIte]
      exact sum_eq_zero fun q hq ↦ by
        have hna : ¬ (a ≤ q) := fun haq ↦ haj (le_trans haq (mem_filter.mp hq).2)
        simp [hna]
  · simp [hip]

private lemma eq_of_cornerSum_le_and_eq_at_endpoint {A D : SignRestrictedMatrix m n}
    {i₀ : Fin m} {a b : Fin n} (hab : a ≤ b)
    (hA : ∀ i j, A i j = if i = i₀ ∧ a ≤ j ∧ j ≤ b then 1 else 0)
    (hle : ∀ p j, (cornerSum D.toMatrix) p j ≤ (cornerSum A.toMatrix) p j)
    (heq_b : (cornerSum D.toMatrix) i₀ b = (b.1 : ℤ) - (a.1 : ℤ) + 1) : D = A := by
  apply SignRestrictedMatrix.ext
  rw [← cornerSumInv_cornerSum D.toMatrix, ← cornerSumInv_cornerSum A.toMatrix]
  congr 1
  ext p j
  refine le_antisymm (hle p j) ?_
  rw [cornerSum_of_contiguousSingleRow hab hA]
  by_cases hcond : i₀ ≤ p ∧ a ≤ j
  · obtain ⟨hip, haj⟩ := hcond
    simp only [hip, haj, and_self, ↓reduceIte]
    have hcol : (cornerSum D.toMatrix) i₀ j ≤ (cornerSum D.toMatrix) p j :=
      D.isSignRestricted.monotone_cornerSum_col j hip
    by_cases hjb : j ≤ b
    · have hsplit : (univ.filter fun q : Fin n ↦ q ≤ b) =
          (univ.filter fun q : Fin n ↦ q ≤ j) ∪ (univ.filter fun q : Fin n ↦ j < q ∧ q ≤ b) := by
        ext q; simp only [mem_filter, mem_univ, true_and, mem_union, Fin.le_def, Fin.lt_def]; omega
      have hdisj : Disjoint (univ.filter fun q : Fin n ↦ q ≤ j)
          (univ.filter fun q : Fin n ↦ j < q ∧ q ≤ b) := by
        rw [disjoint_filter]; intro q _ h1 h2; exact not_lt_of_ge h1 h2.1
      have hstep : (cornerSum D.toMatrix) i₀ b ≤
          (cornerSum D.toMatrix) i₀ j + ((b.1 : ℤ) - (j.1 : ℤ)) := by
        rw [cornerSum_eq_sum_partialColSum D.toMatrix i₀ b,
          cornerSum_eq_sum_partialColSum D.toMatrix i₀ j, hsplit, sum_union hdisj]
        refine add_le_add le_rfl ?_
        calc (∑ q ∈ univ.filter (fun q : Fin n ↦ j < q ∧ q ≤ b), (partialColSum D.toMatrix) i₀ q)
            ≤ ∑ _q ∈ univ.filter (fun q : Fin n ↦ j < q ∧ q ≤ b), (1 : ℤ) :=
              sum_le_sum fun q _ ↦ D.isSignRestricted.partialColSum_le_one i₀ q
          _ = (b.1 : ℤ) - (j.1 : ℤ) := by
              simp [card_filter_gt_le_fin hjb, Nat.cast_sub (Fin.le_def.mp hjb)]
      have hmin : min (j.1 : ℤ) (b.1 : ℤ) = (j.1 : ℤ) := min_eq_left (by exact_mod_cast hjb)
      rw [hmin]; omega
    · have hbj : b ≤ j := le_of_not_ge hjb
      have hrow : (cornerSum D.toMatrix) i₀ b ≤ (cornerSum D.toMatrix) i₀ j :=
        D.isSignRestricted.monotone_cornerSum_row i₀ hbj
      have hmin : min (j.1 : ℤ) (b.1 : ℤ) = (b.1 : ℤ) := min_eq_right (by exact_mod_cast hbj)
      rw [hmin]; omega
  · simp only [hcond, ↓reduceIte]
    exact D.isSignRestricted.cornerSum_nonneg p j

private lemma infIrred_of_isContiguousSingleRow {A : SignRestrictedMatrix m n}
    (h : A.IsContiguousSingleRow) : InfIrred A := by
  obtain ⟨i₀, a, b, hab, hA⟩ := h
  refine ⟨fun hmax ↦ ?_, fun B C hBC ↦ ?_⟩
  · have htop : A = ⊤ := eq_top_iff.mpr (hmax le_top)
    have h1 := hA i₀ a; simp only [le_refl, hab, and_self, ↓reduceIte] at h1
    have h0 : A i₀ a = 0 := by rw [htop]; rfl
    omega
  · have hmax_eq : max ((cornerSum B.toMatrix) i₀ b) ((cornerSum C.toMatrix) i₀ b) =
        (b.1 : ℤ) - (a.1 : ℤ) + 1 := by
      have h1 := congr_fun₂ (congrArg (cornerSum ∘ SignRestrictedMatrix.toMatrix) hBC) i₀ b
      dsimp only [Function.comp_apply] at h1
      rw [cornerSum_inf, matrix_sup_apply, cornerSum_of_contiguousSingleRow hab hA i₀ b] at h1
      simpa [hab] using h1
    have hBle : ∀ p j, (cornerSum B.toMatrix) p j ≤ (cornerSum A.toMatrix) p j := fun p j ↦
      (hBC ▸ (inf_le_left : B ⊓ C ≤ B)) p j
    have hCle : ∀ p j, (cornerSum C.toMatrix) p j ≤ (cornerSum A.toMatrix) p j := fun p j ↦
      (hBC ▸ (inf_le_right : B ⊓ C ≤ C)) p j
    rcases max_choice ((cornerSum B.toMatrix) i₀ b) ((cornerSum C.toMatrix) i₀ b) with hmB | hmC
    · exact Or.inl (eq_of_cornerSum_le_and_eq_at_endpoint hab hA hBle (hmB ▸ hmax_eq))
    · exact Or.inr (eq_of_cornerSum_le_and_eq_at_endpoint hab hA hCle (hmC ▸ hmax_eq))

private lemma isContiguousSingleRow_of_infIrred {A : SignRestrictedMatrix m n} (hA : InfIrred A) :
    A.IsContiguousSingleRow := by
  obtain ⟨i₀, _, hi₀⟩ := hA.finset_inf_eq (inf_rowJumpNonnegSRM_eq A)
  let v : Fin n → ℤ := fun j ↦ if (partialColSum A.toMatrix) i₀ j = 1 then 1 else 0
  have hv01 : ∀ j, v j = 0 ∨ v j = 1 := fun j ↦ by dsimp [v]; split_ifs <;> simp
  have hA_eq : ∀ i j, A i j = if i = i₀ then v j else 0 := fun i j ↦ by
    have h1 := congr_fun₂ (congrArg SignRestrictedMatrix.toMatrix hi₀.symm) i j
    simpa only [NonnegSignRestrictedMatrix.toSignRestricted_toMatrix, rowJumpNonnegSRM_apply,
      ite_and] using h1
  have hJne : (univ.filter fun j : Fin n ↦ v j = 1).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    apply hA.ne_top; ext i j
    have hv0 : v j = 0 := (hv01 j).resolve_right fun h1 ↦
      notMem_empty j (hemp ▸ mem_filter.mpr ⟨mem_univ j, h1⟩)
    change A i j = 0; rw [hA_eq i j]; simp [hv0]
  set J := univ.filter fun j : Fin n ↦ v j = 1
  let a := J.min' hJne
  let b := J.max' hJne
  have hab : a ≤ b := J.min'_le b (J.max'_mem hJne)
  have hva : v a = 1 := (mem_filter.mp (J.min'_mem hJne)).2
  have hvb : v b = 1 := (mem_filter.mp (J.max'_mem hJne)).2
  have hv_in : ∀ k, a ≤ k → k ≤ b → v k = 1 := fun k hak hkb ↦ by
    rcases hv01 k with hvk0 | hvk1
    · exfalso
      have hak_lt : a < k := lt_of_le_of_ne hak (fun h ↦ by subst h; omega)
      have hkb_lt : k < b := lt_of_le_of_ne hkb (fun h ↦ by subst h; omega)
      let vB : Fin n → ℤ := fun q ↦ if q = a then 0 else if q = k then 1 else v q
      let vC : Fin n → ℤ := fun q ↦ if q = b then 0 else v q
      let B : SignRestrictedMatrix m n := ⟨_, (isNonnegSRM_singleRow i₀ vB fun q ↦ by
        dsimp [vB]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl; exact hv01 q]).1⟩
      let C : SignRestrictedMatrix m n := ⟨_, (isNonnegSRM_singleRow i₀ vC fun q ↦ by
        dsimp [vC]; split_ifs <;> [exact Or.inl rfl; exact hv01 q]).1⟩
      have hsumB : ∀ j : Fin n, (∑ q : Fin n with q ≤ j, vB q) =
          (∑ q : Fin n with q ≤ j, v q) + (if k ≤ j then 1 else 0) -
            (if a ≤ j then 1 else 0) := fun j ↦ by
        have hdiff : ∀ q : Fin n, vB q - v q =
            (if q = k then 1 else 0) - (if q = a then 1 else 0) := fun q ↦ by
          dsimp [vB]
          rcases eq_or_ne q a with rfl | hqa
          · simp [ne_of_lt hak_lt, hva]
          · rcases eq_or_ne q k with rfl | hqk
            · simp [hqa, hvk0]
            · simp [hqa, hqk]
        have h1 : (∑ q : Fin n with q ≤ j, vB q) - (∑ q : Fin n with q ≤ j, v q) =
            (if k ≤ j then 1 else 0) - (if a ≤ j then 1 else 0) := by
          rw [← sum_sub_distrib]; simp_rw [hdiff, sum_sub_distrib, sum_ite_eq_le]
        omega
      have hsumC : ∀ j : Fin n, (∑ q : Fin n with q ≤ j, vC q) =
          (∑ q : Fin n with q ≤ j, v q) - (if b ≤ j then 1 else 0) := fun j ↦ by
        have hdiff : ∀ q : Fin n, vC q - v q = -(if q = b then 1 else 0) := fun q ↦ by
          dsimp [vC]
          rcases eq_or_ne q b with rfl | hqb
          · simp [hvb]
          · simp [hqb]
        have h1 : (∑ q : Fin n with q ≤ j, vC q) - (∑ q : Fin n with q ≤ j, v q) =
            -(if b ≤ j then 1 else 0) := by
          rw [← sum_sub_distrib]; simp_rw [hdiff, sum_neg_distrib, sum_ite_eq_le]
        omega
      have hBC : B ⊓ C = A := by
        apply SignRestrictedMatrix.ext
        rw [← cornerSumInv_cornerSum (B ⊓ C).toMatrix, ← cornerSumInv_cornerSum A.toMatrix]
        congr 1; ext p j
        have hAsr : A.toMatrix = Matrix.of fun i q ↦ if i = i₀ then v q else 0 :=
          Matrix.ext hA_eq
        rw [cornerSum_inf, matrix_sup_apply, hAsr, cornerSum_singleRow i₀ vB,
          cornerSum_singleRow i₀ vC, cornerSum_singleRow i₀ v, hsumB j, hsumC j]
        by_cases hip : i₀ ≤ p
        · simp only [hip, ↓reduceIte]
          by_cases hbj : b ≤ j
          · have hkj : k ≤ j := le_trans (le_of_lt hkb_lt) hbj
            have haj : a ≤ j := le_trans hab hbj
            simp only [hbj, hkj, haj, ↓reduceIte]; omega
          · simp only [hbj, ↓reduceIte]; split_ifs <;> omega
        · simp [hip]
      have hBne : B ≠ A := fun h ↦ by
        have h1 := congr_fun₂ (congrArg SignRestrictedMatrix.toMatrix h) i₀ a
        have h2 : A i₀ a = 1 := by rw [hA_eq i₀ a]; simp [hva]
        simp [B, vB, h2] at h1
      have hCne : C ≠ A := fun h ↦ by
        have h1 := congr_fun₂ (congrArg SignRestrictedMatrix.toMatrix h) i₀ b
        have h2 : A i₀ b = 1 := by rw [hA_eq i₀ b]; simp [hvb]
        simp [C, vC, h2] at h1
      exact (hA.2 hBC).elim hBne hCne
    · exact hvk1
  refine ⟨i₀, a, b, hab, fun i j ↦ ?_⟩
  rw [hA_eq i j]
  by_cases hi : i = i₀
  · subst hi
    by_cases hj : a ≤ j ∧ j ≤ b
    · simp [hj, hv_in j hj.1 hj.2]
    · simp only [↓reduceIte, true_and, hj]
      refine (hv01 j).resolve_right fun h1 ↦ hj ?_
      have hjJ : j ∈ J := mem_filter.mpr ⟨mem_univ j, h1⟩
      exact ⟨J.min'_le j hjJ, J.le_max' j hjJ⟩
  · simp [hi]

/-- **Sharp characterization of meet-irreducible sign-restricted matrices**:
`A : SignRestrictedMatrix m n` is meet-irreducible in `(SignRestrictedMatrix m n, ≤_B)` if and only
if it has a single nonzero row whose `1`-entries form a nonempty contiguous interval `[a, b]`. -/
theorem infIrred_iff_isContiguousSingleRow (A : SignRestrictedMatrix m n) :
    InfIrred A ↔ A.IsContiguousSingleRow :=
  ⟨isContiguousSingleRow_of_infIrred, infIrred_of_isContiguousSingleRow⟩

/-- When `n ≤ 2`, `A.IsContiguousSingleRow` holds if and only if `A` is a nonnegative
sign-restricted matrix with exactly one nonzero row. -/
theorem isContiguousSingleRow_iff_of_cols_le_two (hn : n ≤ 2) (A : SignRestrictedMatrix m n) :
    A.IsContiguousSingleRow ↔
      (IsNonnegSignRestricted A.toMatrix) ∧
        (univ.filter fun i : Fin m ↦ A.toMatrix.row i ≠ 0).card = 1 := by
  refine ⟨?_, fun ⟨hnn, hcard⟩ ↦ ?_⟩
  · rintro ⟨i₀, a, b, hab, hA⟩
    have hnn : (IsNonnegSignRestricted A.toMatrix) := by
      rw [isNonnegSignRestricted_iff_isZeroOneValued_colSum_le_one, isZeroOneValued_iff]
      refine ⟨fun i j ↦ ?_, A.isSignRestricted.colSum_le_one⟩
      change A i j = 0 ∨ A i j = 1; rw [hA i j]; split_ifs <;> simp
    have hrow_iff : ∀ i : Fin m, A.toMatrix.row i ≠ 0 ↔ i = i₀ := fun i ↦ by
      refine ⟨fun hne ↦ ?_, fun hi ↦ ?_⟩
      · by_contra hi; apply hne; ext j; change A i j = 0; simp [hA i j, hi]
      · subst hi; intro h0; have ha : A i a = 0 := congr_fun h0 a; simp [hA i a, hab] at ha
    have hfilt : (univ.filter fun i : Fin m ↦ A.toMatrix.row i ≠ 0) = {i₀} := by
      ext i; simp [hrow_iff i]
    exact ⟨hnn, by rw [hfilt, card_singleton]⟩
  · obtain ⟨i₀, hi₀⟩ := card_eq_one.mp hcard
    have hi₀_mem : i₀ ∈ univ.filter (fun i : Fin m ↦ A.toMatrix.row i ≠ 0) := by
      rw [hi₀]; exact mem_singleton_self i₀
    have hi₀_ne : A.toMatrix.row i₀ ≠ 0 := (mem_filter.mp hi₀_mem).2
    have hother : ∀ i : Fin m, i ≠ i₀ → ∀ j : Fin n, A i j = 0 := fun i hne j ↦ by
      have hnot : i ∉ univ.filter (fun r : Fin m ↦ A.toMatrix.row r ≠ 0) := by
        rw [hi₀]; simp [hne]
      simp only [mem_filter, mem_univ, true_and, not_not] at hnot
      exact congr_fun hnot j
    have h01 := isZeroOneValued_iff.mp hnn.isZeroOneValued
    have hJne : (univ.filter fun j : Fin n ↦ A i₀ j = 1).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      apply hi₀_ne; ext j
      exact (h01 i₀ j).resolve_right fun h1 ↦
        notMem_empty j (hemp ▸ mem_filter.mpr ⟨mem_univ j, h1⟩)
    set J := univ.filter fun j : Fin n ↦ A i₀ j = 1
    let a := J.min' hJne
    let b := J.max' hJne
    refine ⟨i₀, a, b, J.min'_le b (J.max'_mem hJne), fun i j ↦ ?_⟩
    by_cases hi : i = i₀
    · subst hi
      by_cases hj : a ≤ j ∧ j ≤ b
      · simp only [true_and, hj, ↓reduceIte]
        have ha1 : A i a = 1 := (mem_filter.mp (J.min'_mem hJne)).2
        have hb1 : A i b = 1 := (mem_filter.mp (J.max'_mem hJne)).2
        have hja : j = a ∨ j = b := by
          have h1 : a.1 ≤ j.1 := hj.1; have h2 : j.1 ≤ b.1 := hj.2; have h3 := b.2
          rcases Nat.eq_or_lt_of_le h1 with heq | hlt
          · exact Or.inl (Fin.ext heq.symm)
          · exact Or.inr (Fin.ext (by omega))
        rcases hja with rfl | rfl <;> assumption
      · simp only [true_and, hj, ↓reduceIte]
        refine (h01 i j).resolve_right fun h1 ↦ hj ?_
        have hjJ : j ∈ J := mem_filter.mpr ⟨mem_univ j, h1⟩
        exact ⟨J.min'_le j hjJ, J.le_max' j hjJ⟩
    · simp [hi, hother i hi j]

/-- Computable decidability of `SupIrred` on `SignRestrictedMatrix m n`. -/
instance instDecidableSupIrred (A : SignRestrictedMatrix m n) : Decidable (SupIrred A) :=
  decidable_of_iff (A ≠ ⊥ ∧ ∀ B C : SignRestrictedMatrix m n, B ⊔ C = A → B = A ∨ C = A)
    (by rw [SupIrred, isMin_iff_eq_bot])

/-- Computable decidability of `InfIrred` on `SignRestrictedMatrix m n`. -/
instance instDecidableInfIrred (A : SignRestrictedMatrix m n) : Decidable (InfIrred A) :=
  decidable_of_iff (A ≠ ⊤ ∧ ∀ B C : SignRestrictedMatrix m n, B ⊓ C = A → B = A ∨ C = A)
    (by rw [InfIrred, isMax_iff_eq_top])

/-- **Birkhoff representation of `(SignRestrictedMatrix m n, ≤_B)` by join-irreducibles**:
canonical order isomorphism onto the lattice of lower sets of join-irreducible elements, ordered by
set inclusion `⊆`. -/
noncomputable def birkhoffSupIrredIso :
    SignRestrictedMatrix m n ≃o LowerSet {u : SignRestrictedMatrix m n // SupIrred u} :=
  OrderIso.lowerSetSupIrred

@[simp, grind =]
theorem mem_birkhoffSupIrredIso {A : SignRestrictedMatrix m n}
    {u : {u : SignRestrictedMatrix m n // SupIrred u}} :
    u ∈ birkhoffSupIrredIso A ↔ u.1 ≤ A := by rfl

@[simp, grind =]
theorem birkhoffSupIrredIso_symm_apply
    (s : LowerSet {u : SignRestrictedMatrix m n // SupIrred u}) :
    (birkhoffSupIrredIso (m := m) (n := n)).symm s =
      sSup (Subtype.val '' (s : Set {u : SignRestrictedMatrix m n // SupIrred u})) := by
  refine le_antisymm ?_ (sSup_le ?_)
  · rw [← birkhoffSupIrredIso.map_rel_iff, birkhoffSupIrredIso.apply_symm_apply]
    exact fun u hu ↦ mem_birkhoffSupIrredIso.mpr (le_sSup ⟨u, hu, rfl⟩)
  · rintro _ ⟨u, hu, rfl⟩
    exact mem_birkhoffSupIrredIso.mp ((birkhoffSupIrredIso.apply_symm_apply s).symm ▸ hu)

/-- Computable Birkhoff order embedding of `(SignRestrictedMatrix m n, ≤_B)` into upper sets of
meet-irreducible elements, ordered by reverse set inclusion `⊇`. -/
def birkhoffInfIrredEmbedding :
    SignRestrictedMatrix m n ↪o UpperSet {u : SignRestrictedMatrix m n // InfIrred u} :=
  OrderEmbedding.ofMapLEIff
    (fun A ↦ ⟨{u | A ≤ u.1}, fun _ _ h₁₂ hA₁ ↦ le_trans hA₁ (Subtype.coe_le_coe.mpr h₁₂)⟩)
    fun {A B} ↦ by
      change ({u : {u : SignRestrictedMatrix m n // InfIrred u} | B ≤ u.1} : Set _) ⊆
        {u | A ≤ u.1} ↔ A ≤ B
      refine ⟨fun h ↦ ?_, fun hAB u hu ↦ le_trans hAB hu⟩
      obtain ⟨s, rfl, hs⟩ := exists_infIrred_decomposition B
      exact Finset.le_inf fun u hu ↦ h (a := ⟨u, hs hu⟩) (Finset.inf_le (f := id) hu)

@[simp, grind =]
theorem mem_birkhoffInfIrredEmbedding {A : SignRestrictedMatrix m n}
    {u : {u : SignRestrictedMatrix m n // InfIrred u}} :
    u ∈ birkhoffInfIrredEmbedding A ↔ A ≤ u.1 := by rfl

private lemma surjective_birkhoffInfIrredEmbedding :
    Function.Surjective (birkhoffInfIrredEmbedding (m := m) (n := n)) := by
  classical
  intro s
  let A : SignRestrictedMatrix m n := (s : Set {u // InfIrred u}).toFinset.inf Subtype.val
  refine ⟨A, ?_⟩
  ext u
  change A ≤ u.1 ↔ u ∈ s
  refine ⟨fun hAu ↦ ?_, fun hu ↦ Finset.inf_le (f := Subtype.val) (Set.mem_toFinset.mpr hu)⟩
  obtain ⟨v, hv, hvu⟩ := u.2.infPrime.finset_inf_le.mp hAu
  exact s.upper hvu (Set.mem_toFinset.mp hv)

/-- **Birkhoff representation of `(SignRestrictedMatrix m n, ≤_B)` by meet-irreducibles**:
canonical order isomorphism onto `UpperSet {u : SignRestrictedMatrix m n // InfIrred u}`, sending
`A` to `{u | A ≤ u.1}` ordered by reverse set inclusion (`s ≤ t ↔ (t : Set _) ⊆ (s : Set _)`). -/
noncomputable def birkhoffInfIrredIso :
    SignRestrictedMatrix m n ≃o UpperSet {u : SignRestrictedMatrix m n // InfIrred u} :=
  RelIso.ofSurjective birkhoffInfIrredEmbedding surjective_birkhoffInfIrredEmbedding

@[simp, grind =]
theorem mem_birkhoffInfIrredIso {A : SignRestrictedMatrix m n}
    {u : {u : SignRestrictedMatrix m n // InfIrred u}} :
    u ∈ birkhoffInfIrredIso A ↔ A ≤ u.1 := by rfl

@[simp, grind =]
theorem birkhoffInfIrredIso_symm_apply
    (s : UpperSet {u : SignRestrictedMatrix m n // InfIrred u}) :
    (birkhoffInfIrredIso (m := m) (n := n)).symm s =
      sInf (Subtype.val '' (s : Set {u : SignRestrictedMatrix m n // InfIrred u})) := by
  refine le_antisymm (le_sInf ?_) ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact mem_birkhoffInfIrredIso.mp ((birkhoffInfIrredIso.apply_symm_apply s).symm ▸ hu)
  · rw [← birkhoffInfIrredIso.map_rel_iff, birkhoffInfIrredIso.apply_symm_apply]
    exact fun u hu ↦ mem_birkhoffInfIrredIso.mpr (sInf_le ⟨u, hu, rfl⟩)

/-- Reverse-containment order characterization of `birkhoffInfIrredIso`:
`A ≤ B` if and only if `(birkhoffInfIrredIso B : Set _) ⊆ (birkhoffInfIrredIso A : Set _)`. -/
theorem birkhoffInfIrredIso_le_iff_superset (A B : SignRestrictedMatrix m n) :
    (birkhoffInfIrredIso B : Set {u : SignRestrictedMatrix m n // InfIrred u}) ⊆
        birkhoffInfIrredIso A ↔ A ≤ B :=
  birkhoffInfIrredIso.map_rel_iff

/-- Explicit powerset order embedding of `(SignRestrictedMatrix m n, ≤_B)` into
`(Set {u : SignRestrictedMatrix m n // InfIrred u})ᵒᵈ` under reverse set inclusion `⊇`. -/
def birkhoffInfIrredSetEmbedding :
    SignRestrictedMatrix m n ↪o (Set {u : SignRestrictedMatrix m n // InfIrred u})ᵒᵈ :=
  birkhoffInfIrredEmbedding.trans ⟨⟨OrderDual.toDual ∘ SetLike.coe,
    OrderDual.toDual.injective.comp SetLike.coe_injective⟩, Iff.rfl⟩

@[simp, grind =]
theorem birkhoffInfIrredSetEmbedding_apply (A : SignRestrictedMatrix m n) :
    birkhoffInfIrredSetEmbedding A = OrderDual.toDual {u | A ≤ u.1} := by rfl

end SignRestrictedMatrix

/-- Exact set of join-irreducible elements `𝒥_{2,2}` of `SignRestrictedMatrix 2 2`:
`{(a), (b), (c), (f), (g), (i)}`. -/
theorem supIrred_signRestrictedMatrix_two_iff (A : SignRestrictedMatrix 2 2) :
    SupIrred A ↔
      A = exBruhatA.toSignRestricted ∨ A = exBruhatB.toSignRestricted ∨
        A = exBruhatC.toSignRestricted ∨ A = exBruhatF.toSignRestricted ∨
        A = exBruhatG.toSignRestricted ∨ A = exBruhatI.toSignRestricted := by
  revert A; decide

/-- Exact set of meet-irreducible elements `ℳ_{2,2}` of `SignRestrictedMatrix 2 2`:
`{(b), (c), (d), (e), (h), (i)}`. -/
theorem infIrred_signRestrictedMatrix_two_iff (A : SignRestrictedMatrix 2 2) :
    InfIrred A ↔
      A = exBruhatB.toSignRestricted ∨ A = exBruhatC.toSignRestricted ∨
        A = exBruhatD.toSignRestricted ∨ A = exBruhatE.toSignRestricted ∨
        A = exBruhatH.toSignRestricted ∨ A = exBruhatI.toSignRestricted := by
  revert A; decide

/-- Join-irreducible fiber below `exBruhatP` in `SignRestrictedMatrix 2 2`:
`{u ∈ 𝒥_{2,2} | u ≤ exBruhatP} = {(b), (f), (g)}`. -/
theorem mem_birkhoffSupIrredIso_exBruhatP_iff
    (u : {u : SignRestrictedMatrix 2 2 // SupIrred u}) :
    u ∈ SignRestrictedMatrix.birkhoffSupIrredIso exBruhatP ↔
      u.1 = exBruhatB.toSignRestricted ∨ u.1 = exBruhatF.toSignRestricted ∨
        u.1 = exBruhatG.toSignRestricted := by
  rcases u with ⟨u, hu⟩
  rw [SignRestrictedMatrix.mem_birkhoffSupIrredIso]
  revert hu u; decide

/-- Meet-irreducible fiber above `exBruhatE` in `SignRestrictedMatrix 2 2`:
`{u ∈ ℳ_{2,2} | exBruhatE ≤ u} = {(e)}`. -/
theorem mem_birkhoffInfIrredIso_exBruhatE_iff
    (u : {u : SignRestrictedMatrix 2 2 // InfIrred u}) :
    u ∈ SignRestrictedMatrix.birkhoffInfIrredIso exBruhatE.toSignRestricted ↔
      u.1 = exBruhatE.toSignRestricted := by
  rcases u with ⟨u, hu⟩
  rw [SignRestrictedMatrix.mem_birkhoffInfIrredIso]
  revert hu u; decide

end MeetIrreduciblesAndBirkhoff

/-! ### 5. Characterization of sum-matrices of `𝒮⁺_{m,n}` -/

section NonnegSumMatrixChar

/-- Every integer matrix `S` satisfying 2D supermodularity with zero top/left boundary has
nonnegative entries everywhere. -/
theorem cornerSum_nonneg_of_supermodular {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℤ}
    (hsup : ∀ i : Fin m, ∀ j : Fin n,
      (if hj : 0 < j.1 then S i ⟨j.1 - 1, lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩ else 0) +
        (if hi : 0 < i.1 then S ⟨i.1 - 1, lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩ j else 0) -
        (if h : 0 < i.1 ∧ 0 < j.1 then
          S ⟨i.1 - 1, lt_trans (Nat.sub_lt h.1 zero_lt_one) i.2⟩
            ⟨j.1 - 1, lt_trans (Nat.sub_lt h.2 zero_lt_one) j.2⟩
        else 0) ≤ S i j)
    (i : Fin m) (j : Fin n) : 0 ≤ S i j := by
  rw [← cornerSum_cornerSumInv S, cornerSum_apply]
  refine sum_nonneg fun p _ ↦ sum_nonneg fun q _ ↦ ?_
  have hpq := hsup p q; rw [cornerSumInv_apply]; omega

/-- **Characterization of corner-sum matrices of `𝒮⁺_{m,n}`**: an `m × n` integer matrix `S` is the
corner-sum matrix of a nonnegative sign-restricted matrix `A` if and only if `S` satisfies 2D
supermodularity `s_{i,j-1} + s_{i-1,j} - s_{i-1,j-1} ≤ s_{i,j}` everywhere and unit horizontal step
`s_{m-1,j} ≤ s_{m-1,j-1} + 1` along the bottom row (with zero boundary values). -/
theorem exists_isNonnegSignRestricted_cornerSum_eq_iff {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℤ) :
    (∃ A : Matrix (Fin m) (Fin n) ℤ, (IsNonnegSignRestricted A) ∧ (cornerSum A) = S) ↔
      (∀ i : Fin m, ∀ j : Fin n,
        (if hj : 0 < j.1 then S i ⟨j.1 - 1, lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩ else 0) +
          (if hi : 0 < i.1 then S ⟨i.1 - 1, lt_trans (Nat.sub_lt hi zero_lt_one) i.2⟩ j else 0) -
          (if h : 0 < i.1 ∧ 0 < j.1 then
            S ⟨i.1 - 1, lt_trans (Nat.sub_lt h.1 zero_lt_one) i.2⟩
              ⟨j.1 - 1, lt_trans (Nat.sub_lt h.2 zero_lt_one) j.2⟩
          else 0) ≤ S i j) ∧
      (∀ hm : 0 < m, ∀ j : Fin n,
        S ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ j ≤
          (if hj : 0 < j.1 then
            S ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
              ⟨j.1 - 1, lt_trans (Nat.sub_lt hj zero_lt_one) j.2⟩
          else 0) + 1) := by
  refine ⟨?_, fun ⟨hsup, hbot⟩ ↦ ?_⟩
  · rintro ⟨A, hA, rfl⟩
    refine ⟨fun i j ↦ ?_, fun hm j ↦ ?_⟩
    · have h01 := isZeroOneValued_iff.mp hA.isZeroOneValued i j
      have hinv := cornerSumInv_apply (cornerSum A) i j; rw [cornerSumInv_cornerSum] at hinv
      rcases h01 with h | h <;> omega
    · have hpcs := partialColSum_eq_cornerSum_sub A ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ j
      have hlast : (partialColSum A) ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ j = A.colSum j :=
        partialColSum_eq_colSum_of_forall_le A
          (fun p ↦ Fin.le_def.mpr (Nat.le_sub_one_of_lt p.2)) j
      have hle1 := hA.isSignRestricted.colSum_le_one j; omega
  · refine ⟨(cornerSumInv S), ?_, cornerSum_cornerSumInv S⟩
    rw [isNonnegSignRestricted_iff_isZeroOneValued_colSum_le_one, isZeroOneValued_iff]
    have hnn : ∀ i j, 0 ≤ (cornerSumInv S) i j := fun i j ↦ by
      have hij := hsup i j; rw [cornerSumInv_apply]; omega
    have hcol : ∀ j : Fin n, (cornerSumInv S).colSum j ≤ 1 := fun j ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [colSum_apply]
      · have hlast : (partialColSum (cornerSumInv S)) ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ j =
            (cornerSumInv S).colSum j :=
          partialColSum_eq_colSum_of_forall_le (cornerSumInv S)
            (fun p ↦ Fin.le_def.mpr (Nat.le_sub_one_of_lt p.2)) j
        rw [← hlast, partialColSum_cornerSumInv]; have hb := hbot hm j; omega
    refine ⟨fun i j ↦ ?_, hcol⟩
    have hle_sum : (cornerSumInv S) i j ≤ (cornerSumInv S).colSum j := by
      rw [colSum_apply]; exact single_le_sum (fun p _ ↦ hnn p j) (mem_univ i)
    have h0 := hnn i j; have h1 := hcol j; omega

end NonnegSumMatrixChar

end Papers.arxiv_2101_04150
