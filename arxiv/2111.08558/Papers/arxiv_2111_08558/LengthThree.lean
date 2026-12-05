module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Przemysław Koprowski, "Solving sums of
   squares in global fields", arXiv:2111.08558 (v1), https://arxiv.org/abs/2111.08558.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QuadraticForm.GlobalSquareSum.LeepWadsworth
public import PaperLib.NumberTheory.QuadraticForm.GlobalSquareSum.LevelPythagoras
public import PaperLib.NumberTheory.QuadraticForm.GlobalSquareSum.SingularSquareClass
public import Papers.arxiv_2111_08558.LengthTwoAndLevelTwo

import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.LocalField.QuadraticForm.Isotropy
import TauCeti.NumberTheory.QuadraticForm.Global.FiniteHasse
import TauCeti.NumberTheory.QuadraticForm.Global.ProductFormula
import TauCeti.NumberTheory.QuadraticForm.Global.RealHasse

/-!
# Sums of Three Squares in Number Fields of Level $> 2$ (Algorithm 3)

Formalization under standard Lean axioms of Algorithm 3, its local-global proof of correctness,
and deterministic prime-search termination (Remark 1) from Section 2 of Przemysław Koprowski,
*"Solving sums of squares in global fields"* (`arXiv:2111.08558v1`).

## Main declarations

* `Papers.arxiv_2111_08558.IsLen3ValidPrimeSet`,
  `Papers.arxiv_2111_08558.len3VecU`, `Papers.arxiv_2111_08558.len3VecV`,
  `Papers.arxiv_2111_08558.len3VecW`, `Papers.arxiv_2111_08558.len3MatrixA`,
  `Papers.arxiv_2111_08558.len3MatrixB`, `Papers.arxiv_2111_08558.len3MatrixC`,
  `Papers.arxiv_2111_08558.IsLen3SystemSolution`,
  `Papers.arxiv_2111_08558.len3CandidateOfCoords`,
  `Papers.arxiv_2111_08558.algThreeSquaresOfNormSols`.
* `Papers.arxiv_2111_08558.isLen3SystemSolution_iff_not_anisotropic_len3Forms`:
  equivalence between solving the $\mathbb{F}_2$-linear system `(\clubsuit)` and global isotropy
  of the ternary forms $\langle 1, 1, b \rangle$ and $\langle 1, -a, -b \rangle$.
* `Papers.arxiv_2111_08558.exists_positiveDensity_prime_insert_solvable_len3System`,
  `Papers.arxiv_2111_08558.exists_rationalPrime_ge_three_above_solvable_len3System`:
  positive-Dirichlet-density solvability and deterministic finite-time prime search termination.
* `Papers.arxiv_2111_08558.algThreeSquaresOfNormSols_correct`,
  `Papers.arxiv_2111_08558.algThreeSquares_numberField`:
  soundness and complete execution of Algorithm 3 over any number field $K$ with $s(K) > 2$.
* `Papers.arxiv_2111_08558.algThreeSquares_three_rat`:
  explicit execution of Algorithm 3 on $a = 3 \in \mathbb{Q}^\times$.

## Source correspondence

* `SolveSOS.tex`, Section 2:
  * Algorithm 3 (Steps 1–8, system $(\clubsuit)$, lines 142–217):
    `Papers.arxiv_2111_08558.IsLen3ValidPrimeSet`,
    `Papers.arxiv_2111_08558.IsLen3SystemSolution`,
    `Papers.arxiv_2111_08558.len3CandidateOfCoords`,
    `Papers.arxiv_2111_08558.algThreeSquaresOfNormSols`,
    `Papers.arxiv_2111_08558.algThreeSquares_numberField`.
  * Proof of correctness (conditions $\mathrm{C}_1$–$\mathrm{C}_3$, lines 220–322):
    `Papers.arxiv_2111_08558.isLen3SystemSolution_iff_not_anisotropic_len3Forms`,
    `Papers.arxiv_2111_08558.exists_positiveDensity_prime_insert_solvable_len3System`,
    `Papers.arxiv_2111_08558.algThreeSquaresOfNormSols_correct`.
  * Remark 1 (lines 458–460):
    `Papers.arxiv_2111_08558.exists_rationalPrime_ge_three_above_solvable_len3System`.
-/

@[expose] public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField
  NumberField.InfinitePlace PaperLib QuadraticMap TauCeti
open scoped BigOperators NumberField

namespace Papers.arxiv_2111_08558

/-! ### 1. Valid prime sets, the $\mathbb{F}_2$-linear system `(\clubsuit)`, and Algorithm 3 data -/

section AlgorithmThreeDefs

/-- Right-hand side vector `u = (1, ..., 1)` indexed by the real places of `K`. -/
def len3VecU (K : Type*) [Field K] :
    {w : InfinitePlace K // w.IsReal} → ZMod 2 :=
  fun _ ↦ 1

variable {K : Type*} [Field K] [NumberField K]

/-- A finite set `S` of finite primes of `K` is valid for Algorithm 3 on `a : Kˣ` if `S` contains
all dyadic primes of `K` and all finite primes at which `a` has odd valuation. -/
def IsLen3ValidPrimeSet (a : Kˣ) (S : Finset (HeightOneSpectrum (𝓞 K))) : Prop :=
  NumberField.dyadicPrimeFinset K ⊆ S ∧ NumberField.oddValuationPrimeFinset a ⊆ S

/-- Definitional expansion of `IsLen3ValidPrimeSet`. -/
theorem isLen3ValidPrimeSet_def (a : Kˣ) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    IsLen3ValidPrimeSet a S =
      (NumberField.dyadicPrimeFinset K ⊆ S ∧ NumberField.oddValuationPrimeFinset a ⊆ S) := rfl

@[simp, grind =] theorem isLen3ValidPrimeSet_iff {a : Kˣ}
    {S : Finset (HeightOneSpectrum (𝓞 K))} :
    IsLen3ValidPrimeSet a S ↔
      NumberField.dyadicPrimeFinset K ⊆ S ∧ NumberField.oddValuationPrimeFinset a ⊆ S := Iff.rfl

theorem IsLen3ValidPrimeSet.mono {a : Kˣ} {S T : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : IsLen3ValidPrimeSet a S) (hST : S ⊆ T) : IsLen3ValidPrimeSet a T :=
  ⟨hS.1.trans hST, hS.2.trans hST⟩

theorem IsLen3ValidPrimeSet.not_mem_two {a : Kˣ} {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : IsLen3ValidPrimeSet a S) {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    (2 : 𝓞 K) ∉ v.asIdeal := by
  intro h2
  apply hv (hS.1 ?_)
  rw [← Finset.mem_coe, NumberField.dyadicPrimeFinset_def]
  exact h2

theorem IsLen3ValidPrimeSet.even_ordAt {a : Kˣ} {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : IsLen3ValidPrimeSet a S) {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    Even (NumberField.ordAt v a) :=
  NumberField.even_ordAt_of_not_mem_oddValuationPrimeFinset fun hmem ↦ hv (hS.2 hmem)

/-- Right-hand side vector `v` indexed by `p ∈ S`, with `v_p = 1` iff `(-1, -1)_p = -1`. -/
noncomputable def len3VecV (S : Finset (HeightOneSpectrum (𝓞 K))) : S → ZMod 2 :=
  fun p ↦ if TauCeti.hilbertSymbol (-1 : (p.1.adicCompletion K)ˣ) (-1) = -1 then 1 else 0

/-- Right-hand side vector `w = (0, ..., 0)` indexed by `p ∈ S`. -/
def len3VecW (S : Finset (HeightOneSpectrum (𝓞 K))) : S → ZMod 2 :=
  fun _ ↦ 0

/-- Matrix `A` with rows indexed by real places `w` and columns by `κ_j`, with `A_{w, j} = 1` iff
`sgn_w(κ_j) = -1`. -/
noncomputable def len3MatrixA {k : ℕ} (κ : Fin k → Kˣ) :
    Matrix {w : InfinitePlace K // w.IsReal} (Fin k) (ZMod 2) :=
  fun w j ↦ if Real.sign (embedding_of_isReal w.2 (κ j : K)) = -1 then 1 else 0

/-- Matrix `B` with rows indexed by `p ∈ S` and columns by `κ_j`, with `B_{p, j} = 1` iff
`(-1, κ_j)_p = -1`. -/
noncomputable def len3MatrixB (S : Finset (HeightOneSpectrum (𝓞 K))) {k : ℕ} (κ : Fin k → Kˣ) :
    Matrix S (Fin k) (ZMod 2) :=
  fun p j ↦ if TauCeti.hilbertSymbol (-1 : (p.1.adicCompletion K)ˣ)
    (p.1.unitAtFinitePlace (κ j)) = -1 then 1 else 0

/-- Matrix `C` with rows indexed by `p ∈ S` and columns by `κ_j`, with `C_{p, j} = 1` iff
`(a, κ_j)_p = -1`. -/
noncomputable def len3MatrixC (a : Kˣ) (S : Finset (HeightOneSpectrum (𝓞 K))) {k : ℕ}
    (κ : Fin k → Kˣ) : Matrix S (Fin k) (ZMod 2) :=
  fun p j ↦ if TauCeti.hilbertSymbol (p.1.unitAtFinitePlace a)
    (p.1.unitAtFinitePlace (κ j)) = -1 then 1 else 0

/-- The $\mathbb{F}_2$-linear system $(\clubsuit)$ of Algorithm 3. -/
def IsLen3SystemSolution (a : Kˣ) (S : Finset (HeightOneSpectrum (𝓞 K))) {k : ℕ}
    (κ : Fin k → Kˣ) (ξ : Fin k → ZMod 2) : Prop :=
  len3MatrixA κ *ᵥ ξ = len3VecU K ∧
    len3MatrixB S κ *ᵥ ξ = len3VecV S ∧
    len3MatrixC a S κ *ᵥ ξ = len3VecW S

/-- Definitional expansion of `IsLen3SystemSolution`. -/
theorem isLen3SystemSolution_def (a : Kˣ) (S : Finset (HeightOneSpectrum (𝓞 K))) {k : ℕ}
    (κ : Fin k → Kˣ) (ξ : Fin k → ZMod 2) :
    IsLen3SystemSolution a S κ ξ =
      (len3MatrixA κ *ᵥ ξ = len3VecU K ∧
        len3MatrixB S κ *ᵥ ξ = len3VecV S ∧
        len3MatrixC a S κ *ᵥ ξ = len3VecW S) := rfl

@[simp, grind =] theorem isLen3SystemSolution_iff {a : Kˣ}
    {S : Finset (HeightOneSpectrum (𝓞 K))} {k : ℕ} {κ : Fin k → Kˣ} {ξ : Fin k → ZMod 2} :
    IsLen3SystemSolution a S κ ξ ↔
      len3MatrixA κ *ᵥ ξ = len3VecU K ∧
        len3MatrixB S κ *ᵥ ξ = len3VecV S ∧
        len3MatrixC a S κ *ᵥ ξ = len3VecW S := Iff.rfl

omit [Field K] [NumberField K] in
/-- Candidate element `b = ∏ j, κ j ^ (ξ j).val` reconstructed in Step 5 of Algorithm 3. -/
def len3CandidateOfCoords {G : Type*} [CommMonoid G] {k : ℕ} (κ : Fin k → G)
    (ξ : Fin k → ZMod 2) : G :=
  ∏ j : Fin k, κ j ^ (ξ j).val

omit [Field K] [NumberField K] in
/-- Definitional expansion of `len3CandidateOfCoords`. -/
theorem len3CandidateOfCoords_def {G : Type*} [CommMonoid G] {k : ℕ} (κ : Fin k → G)
    (ξ : Fin k → ZMod 2) :
    len3CandidateOfCoords κ ξ = ∏ j : Fin k, κ j ^ (ξ j).val := rfl

omit [Field K] [NumberField K] in
/-- Step 8 of Algorithm 3: form `(d₁ / d₄, d₂ / d₄, d₃ / d₄)` from norm solutions
`d₁ + d₂ √(-1)` and `d₃ + d₄ √a`. -/
def algThreeSquaresOfNormSols {F : Type*} [Field F] (d₁ d₂ d₃ d₄ : F) : F × F × F :=
  (d₁ / d₄, d₂ / d₄, d₃ / d₄)

omit [Field K] [NumberField K] in
/-- Definitional expansion of `algThreeSquaresOfNormSols`. -/
theorem algThreeSquaresOfNormSols_def {F : Type*} [Field F] (d₁ d₂ d₃ d₄ : F) :
    algThreeSquaresOfNormSols d₁ d₂ d₃ d₄ = (d₁ / d₄, d₂ / d₄, d₃ / d₄) := rfl

omit [Field K] [NumberField K] in
@[simp, grind =] theorem algThreeSquaresOfNormSols_fst {F : Type*} [Field F] (d₁ d₂ d₃ d₄ : F) :
    (algThreeSquaresOfNormSols d₁ d₂ d₃ d₄).1 = d₁ / d₄ := rfl

omit [Field K] [NumberField K] in
@[simp, grind =] theorem algThreeSquaresOfNormSols_snd_fst {F : Type*} [Field F]
    (d₁ d₂ d₃ d₄ : F) : (algThreeSquaresOfNormSols d₁ d₂ d₃ d₄).2.1 = d₂ / d₄ := rfl

omit [Field K] [NumberField K] in
@[simp, grind =] theorem algThreeSquaresOfNormSols_snd_snd {F : Type*} [Field F]
    (d₁ d₂ d₃ d₄ : F) : (algThreeSquaresOfNormSols d₁ d₂ d₃ d₄).2.2 = d₃ / d₄ := rfl

end AlgorithmThreeDefs

/-! ### 2. Sign, Hilbert-symbol, and local-isotropy characterization of `(\clubsuit)` -/

section SystemLocalEquivalence

variable {K : Type*} [Field K] [NumberField K]

private lemma zmod_two_eq_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

private lemma hilbertSign_ite_eq_neg_one (s : ℤˣ) :
    TauCeti.hilbertSign (if s = -1 then (1 : ZMod 2) else 0) = s := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

private lemma hilbertSign_add (x y : ZMod 2) :
    TauCeti.hilbertSign (x + y) = TauCeti.hilbertSign x * TauCeti.hilbertSign y := by
  rcases zmod_two_eq_cases x with rfl | rfl <;> rcases zmod_two_eq_cases y with rfl | rfl
  · simp [TauCeti.hilbertSign_zero]
  · simp [TauCeti.hilbertSign_zero, TauCeti.hilbertSign_one]
  · simp [TauCeti.hilbertSign_zero, TauCeti.hilbertSign_one]
  · have h : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h, TauCeti.hilbertSign_zero, TauCeti.hilbertSign_one]; simp

private lemma hilbertSign_sum {k : ℕ} (f : Fin k → ZMod 2) (s : Finset (Fin k)) :
    TauCeti.hilbertSign (∑ i ∈ s, f i) = ∏ i ∈ s, TauCeti.hilbertSign (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [TauCeti.hilbertSign_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, hilbertSign_add, ih]

private lemma units_val_prod (M : Type*) [CommMonoid M] {k : ℕ} (f : Fin k → Mˣ)
    (s : Finset (Fin k)) :
    ((∏ i ∈ s, f i : Mˣ) : M) = ∏ i ∈ s, (f i : M) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.prod_insert ha, ih]

private lemma units_real_prod {k : ℕ} (f : Fin k → ℤˣ) (s : Finset (Fin k)) :
    (((∏ i ∈ s, f i : ℤˣ) : ℤ) : ℝ) = ∏ i ∈ s, ((f i : ℤ) : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.prod_insert ha]

private lemma ringHom_prod {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {k : ℕ} (f : Fin k → R) (s : Finset (Fin k)) :
    φ (∏ i ∈ s, f i) = ∏ i ∈ s, φ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.prod_insert ha, ih]

private lemma real_sign_mul (x y : ℝ) :
    Real.sign (x * y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [Real.sign_of_neg hx, Real.sign_of_neg hy, Real.sign_of_pos (mul_pos_of_neg_of_neg hx hy)]
    ring
  · simp
  · rw [Real.sign_of_neg hx, Real.sign_of_pos hy, Real.sign_of_neg (mul_neg_of_neg_of_pos hx hy)]
    ring
  · simp
  · simp
  · simp
  · rw [Real.sign_of_pos hx, Real.sign_of_neg hy, Real.sign_of_neg (mul_neg_of_pos_of_neg hx hy)]
    ring
  · simp
  · rw [Real.sign_of_pos hx, Real.sign_of_pos hy, Real.sign_of_pos (mul_pos hx hy)]
    ring

private lemma real_sign_prod {k : ℕ} (f : Fin k → ℝ) (s : Finset (Fin k)) :
    Real.sign (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sign (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Real.sign_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, real_sign_mul, ih]

private lemma hilbertSymbol_finset_prod_right {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Invertible (2 : L)]
    (u : Lˣ) {k : ℕ} (f : Fin k → Lˣ) (s : Finset (Fin k)) :
    TauCeti.hilbertSymbol u (∏ j ∈ s, f j) = ∏ j ∈ s, TauCeti.hilbertSymbol u (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [TauCeti.hilbertSymbol_one_right]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      TauCeti.hilbertSymbol_mul_right (Invertible.ne_zero 2), ih]

omit [NumberField K] in
/-- In `SquareClassGroup K`, `len3CandidateOfCoords κ ξ` represents the `𝔽₂`-linear combination
`∑ j, ξ j • squareClass (κ j)`. -/
theorem squareClass_len3CandidateOfCoords {k : ℕ} (κ : Fin k → Kˣ) (ξ : Fin k → ZMod 2) :
    TauCeti.squareClass (len3CandidateOfCoords κ ξ) =
      ∑ j : Fin k, ξ j • TauCeti.squareClass (κ j) := by
  have hprod : ∀ s : Finset (Fin k),
      TauCeti.squareClass (∏ j ∈ s, κ j ^ (ξ j).val) =
        ∑ j ∈ s, TauCeti.squareClass (κ j ^ (ξ j).val) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [TauCeti.squareClass_one]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, TauCeti.squareClass_mul, ih]
  rw [len3CandidateOfCoords_def, hprod]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases zmod_two_eq_cases (ξ j) with h0 | h1
  · simp [h0, TauCeti.squareClass_one]
  · simp [h1, ZMod.val_one]

/-- If `κ` represents an `𝔽₂`-basis of `singularSquareClasses S`, then `len3CandidateOfCoords κ ξ`
lies in `singularSquareClasses S`. -/
theorem squareClass_len3CandidateOfCoords_mem_singularSquareClasses
    {S : Finset (HeightOneSpectrum (𝓞 K))} {k : ℕ} {κ : Fin k → Kˣ}
    (B : Module.Basis (Fin k) (ZMod 2) (NumberField.singularSquareClasses S))
    (hB : ∀ j, (B j : TauCeti.SquareClassGroup K) = TauCeti.squareClass (κ j))
    (ξ : Fin k → ZMod 2) :
    TauCeti.squareClass (len3CandidateOfCoords κ ξ) ∈ NumberField.singularSquareClasses S := by
  rw [squareClass_len3CandidateOfCoords]
  exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (hB j ▸ (B j).2)

/-- Every `b : Kˣ` with `squareClass b ∈ singularSquareClasses S` is square-class equivalent to
`len3CandidateOfCoords κ ξ` for `ξ = B.repr ⟨squareClass b, hb⟩`. -/
theorem exists_coords_squareClass_eq {S : Finset (HeightOneSpectrum (𝓞 K))} {k : ℕ}
    {κ : Fin k → Kˣ}
    (B : Module.Basis (Fin k) (ZMod 2) (NumberField.singularSquareClasses S))
    (hB : ∀ j, (B j : TauCeti.SquareClassGroup K) = TauCeti.squareClass (κ j))
    {b : Kˣ} (hb : TauCeti.squareClass b ∈ NumberField.singularSquareClasses S) :
    ∃ ξ : Fin k → ZMod 2,
      TauCeti.squareClass (len3CandidateOfCoords κ ξ) = TauCeti.squareClass b := by
  refine ⟨fun j ↦ B.repr ⟨TauCeti.squareClass b, hb⟩ j, ?_⟩
  rw [squareClass_len3CandidateOfCoords]
  have hsum := congrArg Subtype.val (B.sum_repr ⟨TauCeti.squareClass b, hb⟩)
  push_cast at hsum
  simpa [hB] using hsum

/-- Row `w` of `A *ᵥ ξ = u` holds iff `b = len3CandidateOfCoords κ ξ` is negative at `w`. -/
theorem len3MatrixA_mulVec_eq_one_iff {k : ℕ} (κ : Fin k → Kˣ) (ξ : Fin k → ZMod 2)
    (w : {w : InfinitePlace K // w.IsReal}) :
    (len3MatrixA κ *ᵥ ξ) w = 1 ↔
      embedding_of_isReal w.2 ((len3CandidateOfCoords κ ξ : Kˣ) : K) < 0 := by
  have hsign : TauCeti.hilbertSign ((len3MatrixA κ *ᵥ ξ) w) =
      Real.sign (embedding_of_isReal w.2 ((len3CandidateOfCoords κ ξ : Kˣ) : K)) := by
    dsimp [Matrix.mulVec, dotProduct, len3MatrixA]
    rw [hilbertSign_sum, len3CandidateOfCoords_def,
      units_val_prod K (fun j ↦ κ j ^ (ξ j).val) Finset.univ,
      ringHom_prod (embedding_of_isReal w.2), real_sign_prod, units_real_prod]
    refine Finset.prod_congr (M := ℝ) rfl fun j _ ↦ ?_
    rcases zmod_two_eq_cases (ξ j) with h0 | h1
    · simp [h0]
    · by_cases hs : Real.sign (embedding_of_isReal w.2 (κ j : K)) = -1
      · simp [h1, ZMod.val_one, hs, TauCeti.hilbertSign_one]
      · simp only [h1, mul_one, ZMod.val_one, pow_one, hs, ↓reduceIte,
          TauCeti.hilbertSign_zero, Units.val_one, Int.cast_one]
        rcases lt_trichotomy (embedding_of_isReal w.2 (κ j : K)) 0 with hlt | heq | hgt
        · exact absurd (Real.sign_of_neg hlt) hs
        · exact absurd heq ((map_ne_zero _).mpr (κ j).ne_zero)
        · rw [Real.sign_of_pos hgt]
  constructor
  · intro h1
    rw [h1, TauCeti.hilbertSign_one] at hsign
    rcases lt_trichotomy (embedding_of_isReal w.2 ((len3CandidateOfCoords κ ξ : Kˣ) : K)) 0 with
      hlt | heq | hgt
    · exact hlt
    · rw [heq, Real.sign_zero] at hsign; exact absurd hsign (by norm_num)
    · rw [Real.sign_of_pos hgt] at hsign; exact absurd hsign (by norm_num)
  · intro hneg
    rcases zmod_two_eq_cases ((len3MatrixA κ *ᵥ ξ) w) with h0 | h1
    · rw [h0, TauCeti.hilbertSign_zero, Real.sign_of_neg hneg] at hsign
      exact absurd hsign (by norm_num)
    · exact h1

/-- Row `p` of `B *ᵥ ξ = v` holds iff `(-1, b)_p = (-1, -1)_p`, equivalently `(-1, -b)_p = 1`. -/
theorem len3MatrixB_mulVec_eq_iff (S : Finset (HeightOneSpectrum (𝓞 K))) {k : ℕ}
    (κ : Fin k → Kˣ) (ξ : Fin k → ZMod 2) (p : S) :
    (len3MatrixB S κ *ᵥ ξ) p = len3VecV S p ↔
      TauCeti.hilbertSymbol (-1 : (p.1.adicCompletion K)ˣ)
        (-(p.1.unitAtFinitePlace (len3CandidateOfCoords κ ξ))) = 1 := by
  let _ : Invertible (2 : p.1.adicCompletion K) := invertibleOfNonzero two_ne_zero
  have hsign : TauCeti.hilbertSign ((len3MatrixB S κ *ᵥ ξ) p) =
      TauCeti.hilbertSymbol (-1 : (p.1.adicCompletion K)ˣ)
        (p.1.unitAtFinitePlace (len3CandidateOfCoords κ ξ)) := by
    dsimp [Matrix.mulVec, dotProduct, len3MatrixB]
    rw [hilbertSign_sum, len3CandidateOfCoords_def,
      map_prod p.1.unitAtFinitePlace, hilbertSymbol_finset_prod_right]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rcases zmod_two_eq_cases (ξ j) with h0 | h1
    · simp [h0]
    · simp [h1, ZMod.val_one, hilbertSign_ite_eq_neg_one]
  have hv_sign : TauCeti.hilbertSign (len3VecV S p) =
      TauCeti.hilbertSymbol (-1 : (p.1.adicCompletion K)ˣ) (-1) :=
    hilbertSign_ite_eq_neg_one _
  have hneg : TauCeti.hilbertSymbol (-1 : (p.1.adicCompletion K)ˣ)
      (-(p.1.unitAtFinitePlace (len3CandidateOfCoords κ ξ))) =
      TauCeti.hilbertSymbol (-1 : (p.1.adicCompletion K)ˣ) (-1) *
        TauCeti.hilbertSymbol (-1 : (p.1.adicCompletion K)ˣ)
          (p.1.unitAtFinitePlace (len3CandidateOfCoords κ ξ)) := by
    rw [neg_eq_neg_one_mul (p.1.unitAtFinitePlace (len3CandidateOfCoords κ ξ)),
      TauCeti.hilbertSymbol_mul_right two_ne_zero]
  rw [hneg]
  rcases zmod_two_eq_cases ((len3MatrixB S κ *ᵥ ξ) p) with h0 | h1 <;>
    rcases zmod_two_eq_cases (len3VecV S p) with h0' | h1'
  · rw [h0] at hsign ⊢; rw [h0'] at hv_sign ⊢
    rw [← hsign, ← hv_sign]; simp [TauCeti.hilbertSign_zero]
  · rw [h0] at hsign ⊢; rw [h1'] at hv_sign ⊢
    rw [← hsign, ← hv_sign]; simp [TauCeti.hilbertSign_zero, TauCeti.hilbertSign_one]
  · rw [h1] at hsign ⊢; rw [h0'] at hv_sign ⊢
    rw [← hsign, ← hv_sign]; simp [TauCeti.hilbertSign_zero, TauCeti.hilbertSign_one]
  · rw [h1] at hsign ⊢; rw [h1'] at hv_sign ⊢
    rw [← hsign, ← hv_sign]; simp [TauCeti.hilbertSign_one]

/-- Row `p` of `C *ᵥ ξ = w` holds iff `(a, b)_p = 1`. -/
theorem len3MatrixC_mulVec_eq_zero_iff (a : Kˣ) (S : Finset (HeightOneSpectrum (𝓞 K))) {k : ℕ}
    (κ : Fin k → Kˣ) (ξ : Fin k → ZMod 2) (p : S) :
    (len3MatrixC a S κ *ᵥ ξ) p = 0 ↔
      TauCeti.hilbertSymbol (p.1.unitAtFinitePlace a)
        (p.1.unitAtFinitePlace (len3CandidateOfCoords κ ξ)) = 1 := by
  let _ : Invertible (2 : p.1.adicCompletion K) := invertibleOfNonzero two_ne_zero
  have hsign : TauCeti.hilbertSign ((len3MatrixC a S κ *ᵥ ξ) p) =
      TauCeti.hilbertSymbol (p.1.unitAtFinitePlace a)
        (p.1.unitAtFinitePlace (len3CandidateOfCoords κ ξ)) := by
    dsimp [Matrix.mulVec, dotProduct, len3MatrixC]
    rw [hilbertSign_sum, len3CandidateOfCoords_def,
      map_prod p.1.unitAtFinitePlace, hilbertSymbol_finset_prod_right]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rcases zmod_two_eq_cases (ξ j) with h0 | h1
    · simp [h0]
    · simp [h1, ZMod.val_one, hilbertSign_ite_eq_neg_one]
  rw [← hsign]
  rcases zmod_two_eq_cases ((len3MatrixC a S κ *ᵥ ξ) p) with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma not_anisotropic_ternary_one_one_unit_iff {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Invertible (2 : L)] (u : Lˣ) :
    ¬ (QuadraticMap.weightedSumSquares L ![1, 1, (u : L)]).Anisotropic ↔
      TauCeti.hilbertSymbol (-1 : Lˣ) (-u) = 1 := by
  have hp : TauCeti.presentedForm ⟨3, ![1, 1, u]⟩ =
      QuadraticMap.weightedSumSquares L ![1, 1, (u : L)] := by
    rw [TauCeti.presentedForm_eq_weightedSumSquares_coe]
    congr 1; ext i; fin_cases i <;> simp
  rw [← hp, TauCeti.not_anisotropic_presentedForm_three_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, TauCeti.hilbertSymbol_one_left, one_mul]
  exact eq_comm

private lemma not_anisotropic_ternary_one_neg_neg_unit_iff {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Invertible (2 : L)] (u v : Lˣ) :
    ¬ (QuadraticMap.weightedSumSquares L ![1, -(u : L), -(v : L)]).Anisotropic ↔
      TauCeti.hilbertSymbol u v = 1 := by
  have h2 : (2 : L) ≠ 0 := Invertible.ne_zero 2
  have hp : TauCeti.presentedForm ⟨3, ![1, -u, -v]⟩ =
      QuadraticMap.weightedSumSquares L ![1, -(u : L), -(v : L)] := by
    rw [TauCeti.presentedForm_eq_weightedSumSquares_coe]
    congr 1; ext i; fin_cases i <;> simp
  rw [← hp, TauCeti.not_anisotropic_presentedForm_three_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons,
    TauCeti.hilbertSymbol_one_left, one_mul, mul_neg, neg_mul, neg_neg]
  have hsym : TauCeti.hilbertSymbol (-u) (-v) =
      TauCeti.hilbertSymbol (-1 : Lˣ) (-(u * v)) * TauCeti.hilbertSymbol u v := by
    rw [neg_eq_neg_one_mul u, neg_eq_neg_one_mul v, neg_eq_neg_one_mul (u * v),
      TauCeti.hilbertSymbol_mul_left h2, TauCeti.hilbertSymbol_mul_right h2,
      TauCeti.hilbertSymbol_mul_right h2, TauCeti.hilbertSymbol_mul_right h2,
      TauCeti.hilbertSymbol_mul_right h2, TauCeti.hilbertSymbol_comm u (-1)]
    rcases Int.units_eq_one_or (TauCeti.hilbertSymbol (-1 : Lˣ) (-1)) with h1 | h1 <;>
      rcases Int.units_eq_one_or (TauCeti.hilbertSymbol (-1 : Lˣ) u) with h2' | h2' <;>
      rcases Int.units_eq_one_or (TauCeti.hilbertSymbol (-1 : Lˣ) v) with h3 | h3 <;>
      rcases Int.units_eq_one_or (TauCeti.hilbertSymbol u v) with h4 | h4 <;>
      simp [h1, h2', h3, h4]
  rw [hsym, neg_eq_neg_one_mul (u * v), TauCeti.hilbertSymbol_mul_right h2]
  rcases Int.units_eq_one_or (TauCeti.hilbertSymbol (-1 : Lˣ) (-1)) with h1 | h1 <;>
    rcases Int.units_eq_one_or (TauCeti.hilbertSymbol u v) with h2' | h2' <;>
    rcases Int.units_eq_one_or (TauCeti.hilbertSymbol (-1 : Lˣ) (u * v)) with h3' | h3' <;>
    simp [h1, h2', h3']

private lemma not_anisotropic_atFinitePlace_three_iff
    (v : HeightOneSpectrum (𝓞 K)) (c₀ c₁ c₂ : K) :
    ¬ (QuadraticForm.atFinitePlace
          (QuadraticMap.weightedSumSquares K ![c₀, c₁, c₂] :
            _root_.QuadraticForm K (Fin 3 → K)) v).Anisotropic ↔
      ¬ (QuadraticMap.weightedSumSquares (v.adicCompletion K)
        ![algebraMap K (v.adicCompletion K) c₀,
          algebraMap K (v.adicCompletion K) c₁,
          algebraMap K (v.adicCompletion K) c₂]).Anisotropic :=
  not_congr (Equivalent.anisotropic_iff
    ⟨QuadraticForm.atFinitePlaceWeightedSumSquares v ![c₀, c₁, c₂]⟩)

omit [NumberField K] in
private lemma not_anisotropic_atRealPlace_three_iff
    (w : {w : InfinitePlace K // w.IsReal}) (c₀ c₁ c₂ : K) :
    ¬ (QuadraticForm.atRealPlace
          (QuadraticMap.weightedSumSquares K ![c₀, c₁, c₂] :
            _root_.QuadraticForm K (Fin 3 → K)) w).Anisotropic ↔
      ¬ (QuadraticMap.weightedSumSquares ℝ
        ![embedding_of_isReal w.2 c₀, embedding_of_isReal w.2 c₁,
          embedding_of_isReal w.2 c₂]).Anisotropic :=
  not_congr (Equivalent.anisotropic_iff
    ⟨QuadraticForm.atRealPlaceWeightedSumSquares w ![c₀, c₁, c₂]⟩)

/-- At any finite place `v ∉ S`, when `IsLen3ValidPrimeSet a S` and `b` is `S`-singular, both
`⟨1, 1, b⟩` and `⟨1, -a, -b⟩` are locally isotropic over `K_v`. -/
theorem not_anisotropic_len3Forms_atFinitePlace_of_not_mem {a b : Kˣ}
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : IsLen3ValidPrimeSet a S)
    (hb : TauCeti.squareClass b ∈ NumberField.singularSquareClasses S)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    ¬ (QuadraticForm.atFinitePlace
          (QuadraticMap.weightedSumSquares K ![1, 1, (b : K)] :
            _root_.QuadraticForm K (Fin 3 → K)) v).Anisotropic ∧
      ¬ (QuadraticForm.atFinitePlace
          (QuadraticMap.weightedSumSquares K ![1, -(a : K), -(b : K)] :
            _root_.QuadraticForm K (Fin 3 → K)) v).Anisotropic := by
  let _ : Invertible (2 : v.adicCompletion K) := invertibleOfNonzero two_ne_zero
  have hv2 : (2 : 𝓞 K) ∉ v.asIdeal := hS.not_mem_two hv
  have ha_ev : Even (NumberField.ordAt v a) := hS.even_ordAt hv
  have hb_ev : Even (NumberField.ordAt v b) :=
    (NumberField.squareClass_mem_singularSquareClasses_iff.mp hb) v hv
  have h1 : TauCeti.hilbertSymbol (-1 : (v.adicCompletion K)ˣ) (-(v.unitAtFinitePlace b)) = 1 := by
    have hmap : -(v.unitAtFinitePlace b) = v.unitAtFinitePlace (-b) := Units.ext (by simp)
    have hneg1 : (-1 : (v.adicCompletion K)ˣ) = v.unitAtFinitePlace (-1 : Kˣ) :=
      Units.ext (by simp)
    rw [hmap, hneg1]
    exact NumberField.hilbertSymbol_unitAtFinitePlace_eq_one_of_not_mem_two_of_even_ordAt hv2
      (by simp) (by simpa using hb_ev)
  have h2 : TauCeti.hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) = 1 :=
    NumberField.hilbertSymbol_unitAtFinitePlace_eq_one_of_not_mem_two_of_even_ordAt hv2 ha_ev hb_ev
  rw [not_anisotropic_atFinitePlace_three_iff, not_anisotropic_atFinitePlace_three_iff,
    map_one, map_neg, map_neg, ← v.unitAtFinitePlace_apply a, ← v.unitAtFinitePlace_apply b]
  exact ⟨(not_anisotropic_ternary_one_one_unit_iff (v.unitAtFinitePlace b)).mpr h1,
    (not_anisotropic_ternary_one_neg_neg_unit_iff (v.unitAtFinitePlace a)
      (v.unitAtFinitePlace b)).mpr h2⟩

/-- **Main Hasse-invariant / local-global equivalence for Algorithm 3** (`lines 244–305` of
`SolveSOS.tex`): for any valid prime set `S` and any basis `κ` of `singularSquareClasses S`,
a vector `ξ` solves `(\clubsuit)` if and only if the forms `⟨1, 1, b⟩` and `⟨1, -a, -b⟩`
(`b = len3CandidateOfCoords κ ξ`) are isotropic over `K`. -/
theorem isLen3SystemSolution_iff_not_anisotropic_len3Forms {a : Kˣ}
    (ha_pos : ∀ w : {w : InfinitePlace K // w.IsReal}, 0 < embedding_of_isReal w.2 (a : K))
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : IsLen3ValidPrimeSet a S)
    {k : ℕ} {κ : Fin k → Kˣ}
    (B : Module.Basis (Fin k) (ZMod 2) (NumberField.singularSquareClasses S))
    (hB : ∀ j, (B j : TauCeti.SquareClassGroup K) = TauCeti.squareClass (κ j))
    (ξ : Fin k → ZMod 2) :
    IsLen3SystemSolution a S κ ξ ↔
      ¬ (QuadraticMap.weightedSumSquares K
          ![1, 1, ((len3CandidateOfCoords κ ξ : Kˣ) : K)] :
          _root_.QuadraticForm K (Fin 3 → K)).Anisotropic ∧
        ¬ (QuadraticMap.weightedSumSquares K
          ![1, -(a : K), -((len3CandidateOfCoords κ ξ : Kˣ) : K)] :
          _root_.QuadraticForm K (Fin 3 → K)).Anisotropic := by
  set b := len3CandidateOfCoords κ ξ
  have hbS : TauCeti.squareClass b ∈ NumberField.singularSquareClasses S :=
    squareClass_len3CandidateOfCoords_mem_singularSquareClasses B hB ξ
  have hfr : Module.finrank K (Fin 3 → K) = 3 := Module.finrank_fin_fun K
  rw [← QuadraticForm.isLocallyIsotropic_iff_not_anisotropic_univ _ (by omega),
    ← QuadraticForm.isLocallyIsotropic_iff_not_anisotropic_univ _ (by omega),
    QuadraticForm.isLocallyIsotropic_iff, QuadraticForm.isLocallyIsotropic_iff]
  constructor
  · rintro ⟨hA, hB', hC⟩
    refine ⟨⟨fun v ↦ ?_, fun w ↦ ?_⟩, ⟨fun v ↦ ?_, fun w ↦ ?_⟩⟩
    · by_cases hv : v ∈ S
      · let _ : Invertible (2 : v.adicCompletion K) := invertibleOfNonzero two_ne_zero
        rw [not_anisotropic_atFinitePlace_three_iff, map_one, ← v.unitAtFinitePlace_apply b,
          not_anisotropic_ternary_one_one_unit_iff]
        exact (len3MatrixB_mulVec_eq_iff S κ ξ ⟨v, hv⟩).mp (congrFun hB' ⟨v, hv⟩)
      · exact (not_anisotropic_len3Forms_atFinitePlace_of_not_mem hS hbS hv).1
    · have hb_neg : embedding_of_isReal w.2 (b : K) < 0 :=
        (len3MatrixA_mulVec_eq_one_iff κ ξ w).mp (congrFun hA w)
      rw [not_anisotropic_atRealPlace_three_iff, QuadraticMap.not_anisotropic_iff_exists]
      refine ⟨![Real.sqrt (-embedding_of_isReal w.2 (b : K)), 0, 1], fun h0 ↦ ?_, ?_⟩
      · have h2 := congrFun h0 2; simp at h2
      · rw [weightedSumSquares_apply, Fin.sum_univ_three]
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, map_one, Fin.isValue,
          Matrix.cons_val_zero, smul_eq_mul, one_mul, Matrix.cons_val_one, mul_zero,
          add_zero, Matrix.cons_val, mul_one]
        rw [Real.mul_self_sqrt (neg_nonneg.mpr hb_neg.le)]
        ring
    · by_cases hv : v ∈ S
      · let _ : Invertible (2 : v.adicCompletion K) := invertibleOfNonzero two_ne_zero
        rw [not_anisotropic_atFinitePlace_three_iff, map_one, map_neg, map_neg,
          ← v.unitAtFinitePlace_apply a, ← v.unitAtFinitePlace_apply b,
          not_anisotropic_ternary_one_neg_neg_unit_iff]
        exact (len3MatrixC_mulVec_eq_zero_iff a S κ ξ ⟨v, hv⟩).mp (congrFun hC ⟨v, hv⟩)
      · exact (not_anisotropic_len3Forms_atFinitePlace_of_not_mem hS hbS hv).2
    · have hb_neg : embedding_of_isReal w.2 (b : K) < 0 :=
        (len3MatrixA_mulVec_eq_one_iff κ ξ w).mp (congrFun hA w)
      have ha_pos' := ha_pos w
      rw [not_anisotropic_atRealPlace_three_iff, QuadraticMap.not_anisotropic_iff_exists]
      refine ⟨![0, Real.sqrt (-embedding_of_isReal w.2 (b : K) / embedding_of_isReal w.2 (a : K)),
          1], fun h0 ↦ ?_, ?_⟩
      · have h2 := congrFun h0 2; simp at h2
      · rw [weightedSumSquares_apply, Fin.sum_univ_three]
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, map_one, map_neg, Fin.isValue,
          Matrix.cons_val_zero, mul_zero, smul_eq_mul, Matrix.cons_val_one, neg_mul,
          zero_add, Matrix.cons_val, mul_one]
        have ha0 : embedding_of_isReal w.2 (a : K) ≠ 0 := ha_pos'.ne'
        rw [← _root_.sq, Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hb_neg.le) ha_pos'.le)]
        field_simp [ha0]; ring
  · rintro ⟨⟨hfin1, hreal1⟩, ⟨hfin2, hreal2⟩⟩
    refine ⟨funext fun w ↦ ?_, funext fun p ↦ ?_, funext fun p ↦ ?_⟩
    · rw [len3VecU, len3MatrixA_mulVec_eq_one_iff]
      have hw := hreal1 w
      rw [not_anisotropic_atRealPlace_three_iff, QuadraticMap.not_anisotropic_iff_exists] at hw
      obtain ⟨x, hx0, hxq⟩ := hw
      rw [weightedSumSquares_apply, Fin.sum_univ_three] at hxq
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, map_one, Fin.isValue,
        Matrix.cons_val_zero, smul_eq_mul, one_mul, Matrix.cons_val_one, Matrix.cons_val] at hxq
      by_contra hnonneg
      push Not at hnonneg
      have hb_pos : 0 < embedding_of_isReal w.2 (b : K) :=
        (((map_ne_zero (embedding_of_isReal w.2)).mpr b.ne_zero).lt_or_gt.resolve_left
          (not_lt.mpr hnonneg))
      have hx2 : x 2 = 0 := by
        by_contra hx20
        have hpos : 0 < embedding_of_isReal w.2 (b : K) * (x 2 * x 2) :=
          mul_pos hb_pos (mul_self_pos.mpr hx20)
        nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
      have hx0' : x 0 = 0 := by
        rw [hx2] at hxq; nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
      have hx1' : x 1 = 0 := by
        rw [hx2] at hxq; nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
      exact hx0 (funext fun i ↦ by fin_cases i <;> assumption)
    · let _ : Invertible (2 : p.1.adicCompletion K) := invertibleOfNonzero two_ne_zero
      rw [len3MatrixB_mulVec_eq_iff]
      have hp := hfin1 p.1
      rw [not_anisotropic_atFinitePlace_three_iff, map_one, ← p.1.unitAtFinitePlace_apply b,
        not_anisotropic_ternary_one_one_unit_iff] at hp
      exact hp
    · let _ : Invertible (2 : p.1.adicCompletion K) := invertibleOfNonzero two_ne_zero
      rw [len3VecW, len3MatrixC_mulVec_eq_zero_iff]
      have hp := hfin2 p.1
      rw [not_anisotropic_atFinitePlace_three_iff, map_one, map_neg, map_neg,
        ← p.1.unitAtFinitePlace_apply a, ← p.1.unitAtFinitePlace_apply b,
        not_anisotropic_ternary_one_neg_neg_unit_iff] at hp
      exact hp

end SystemLocalEquivalence

/-! ### 3. Solvability via Leep–Wadsworth and deterministic prime-search termination -/

section SolvabilityAndTermination

variable {K : Type*} [Field K] [NumberField K]

/-- From `Ring.sumSqLength (a : K) = 3` and `2 < Ring.stufe K`, there exists `c : Kˣ` such that
both `⟨1, 1, c⟩` and `⟨1, -a, -c⟩` are isotropic over `K` (`lines 221–222` of `SolveSOS.tex`). -/
theorem exists_witness_c_of_sumSqLength_eq_three {a : Kˣ}
    (hla : Ring.sumSqLength (a : K) = 3) :
    ∃ c : Kˣ,
      ¬ (QuadraticMap.weightedSumSquares K ![1, 1, (c : K)] :
          _root_.QuadraticForm K (Fin 3 → K)).Anisotropic ∧
      ¬ (QuadraticMap.weightedSumSquares K ![1, -(a : K), -(c : K)] :
          _root_.QuadraticForm K (Fin 3 → K)).Anisotropic := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨f, hf⟩ := ((Ring.sumSqLength_eq_nat_iff (n := 3) (by omega)).mp hla).1
  rw [Fin.sum_univ_three] at hf
  have hnsq_neg1 : ¬ IsSquare (-1 : K) :=
    not_isSquare_neg_one_of_exists_sumSqLength_eq_three ⟨a, hla⟩
  have hc_ne : f 0 ^ 2 + f 1 ^ 2 ≠ 0 := by
    intro h0
    have hf1 : f 1 = 0 := by
      by_contra hf1'
      exact hnsq_neg1 ⟨f 0 / f 1, by field_simp [hf1']; linear_combination -h0⟩
    rw [hf1] at h0
    have hf0 : f 0 = 0 := sq_eq_zero_iff.mp (by linear_combination h0)
    have h1 := Ring.sumSqLength_eq_one_iff.mpr
      (⟨f 2, by rw [hf, hf0, hf1]; ring⟩ : IsSquare (a : K))
    rw [h1] at hla; norm_num at hla
  let c : Kˣ := Units.mk0 (-(f 0 ^ 2 + f 1 ^ 2)) (neg_ne_zero.mpr hc_ne)
  refine ⟨c, ?_, ?_⟩
  · rw [QuadraticMap.not_anisotropic_iff_exists]
    refine ⟨![f 0, f 1, 1], fun h0 ↦ by have h2 := congrFun h0 2; simp at h2, ?_⟩
    rw [weightedSumSquares_apply, Fin.sum_univ_three]
    simp [c]; ring
  · rw [QuadraticMap.not_anisotropic_iff_exists]
    refine ⟨![f 2, 1, 1], fun h0 ↦ by have h2 := congrFun h0 2; simp at h2, ?_⟩
    rw [weightedSumSquares_apply, Fin.sum_univ_three]
    simp [c]; linear_combination -hf

/-- **Positive-Dirichlet-density solvability of `(\clubsuit)` after appending one prime `q ∉ S`**
(`lines 223–308` of `SolveSOS.tex`). -/
theorem exists_positiveDensity_prime_insert_solvable_len3System
    {_ : DecidableEq (HeightOneSpectrum (𝓞 K))} {a : Kˣ}
    (hla : Ring.sumSqLength (a : K) = 3) {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : IsLen3ValidPrimeSet a S) :
    ∃ (P : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ),
      0 < δ ∧ NumberField.Set.HasDirichletDensity P δ ∧
      ∀ q ∈ P, q ∉ S ∧ ∀ {k : ℕ} {κ : Fin k → Kˣ}
        (B : Module.Basis (Fin k) (ZMod 2) (NumberField.singularSquareClasses (insert q S))),
        (∀ j, (B j : TauCeti.SquareClassGroup K) = TauCeti.squareClass (κ j)) →
        ∃ ξ : Fin k → ZMod 2, IsLen3SystemSolution a (insert q S) κ ξ := by
  classical
  have ha_pos : ∀ w : {w : InfinitePlace K // w.IsReal}, 0 < embedding_of_isReal w.2 (a : K) :=
    (NumberField.mem_sumSqBounded_four_iff_forall_realPlace_pos a).mp
      (Ring.sumSqBounded_mono (by omega : 3 ≤ 4)
        (((Ring.sumSqLength_eq_nat_iff (n := 3) (by omega)).mp hla).1))
  obtain ⟨c, hc1, hc2⟩ := exists_witness_c_of_sumSqLength_eq_three hla
  obtain ⟨P, δ, hδ, hdens, hP⟩ := NumberField.exists_positiveDensity_leepWadsworth_single S c
  refine ⟨P, δ, hδ, hdens, fun q hqP ↦ ?_⟩
  obtain ⟨b, hb_wit⟩ := hP q hqP
  refine ⟨hb_wit.notMem, fun {k} {κ} B hB ↦ ?_⟩
  have hb_sing : TauCeti.squareClass b ∈ NumberField.singularSquareClasses (insert q S) := by
    rw [NumberField.squareClass_mem_singularSquareClasses_iff]
    intro v hv
    have hvq : v ≠ q := fun h ↦ hv (h ▸ Finset.mem_insert_self q S)
    have hvS : v ∉ S := fun h ↦ hv (Finset.mem_insert_of_mem h)
    rw [NumberField.ordAt_def]
    exact hb_wit.even_toAdd_normalizedValuation hvq hvS
  obtain ⟨ξ, hξ_eq⟩ := exists_coords_squareClass_eq B hB hb_sing
  set b' := len3CandidateOfCoords κ ξ
  have hbb' : IsSquare (b' * b) := (TauCeti.squareClass_eq_iff_isSquare_mul b' b).mp hξ_eq
  have hsq_b'b : IsSquare ((b' : K) * (b : K)) := by
    obtain ⟨u, hu⟩ := hbb'
    exact ⟨(u : K), by simpa [Units.val_mul] using congrArg Units.val hu⟩
  refine ⟨ξ, (isLen3SystemSolution_iff_not_anisotropic_len3Forms ha_pos
    (hS.mono (Finset.subset_insert q S)) B hB ξ).mpr ⟨?_, ?_⟩⟩
  · -- Local isotropy of `⟨1, 1, b'⟩` everywhere, hence global isotropy by Hasse–Minkowski.
    have hfr : Module.finrank K (Fin 3 → K) = 3 := Module.finrank_fin_fun K
    refine QuadraticForm.not_anisotropic_of_isLocallyIsotropic_ternary_univ _ hfr
      ((QuadraticForm.isLocallyIsotropic_iff _).mpr ⟨fun v ↦ ?_, fun w ↦ ?_⟩)
    · let _ : Invertible (2 : v.adicCompletion K) := invertibleOfNonzero two_ne_zero
      rw [not_anisotropic_atFinitePlace_three_iff, map_one, ← v.unitAtFinitePlace_apply b',
        not_anisotropic_ternary_one_one_unit_iff]
      by_cases hvS : v ∈ S
      · have hbc : IsSquare (v.unitAtFinitePlace b / v.unitAtFinitePlace c) :=
          hb_wit.isSquare_unitAtFinitePlace_div v hvS
        have hloc_c := (QuadraticForm.isLocallyIsotropic_iff _).mp
          ((QuadraticForm.isLocallyIsotropic_iff_not_anisotropic_univ _ (by omega)).mpr hc1)
        have hvc := hloc_c.1 v
        rw [not_anisotropic_atFinitePlace_three_iff, map_one, ← v.unitAtFinitePlace_apply c,
          not_anisotropic_ternary_one_one_unit_iff] at hvc
        rw [← hvc]
        refine TauCeti.hilbertSymbol_congr_sq _ _ _ _ (IsSquare.mul_self _) ?_
        rw [neg_mul_neg]
        obtain ⟨u₁, hu₁⟩ := hbb'
        obtain ⟨u₂, hu₂⟩ := hbc
        refine ⟨v.unitAtFinitePlace u₁ * u₂⁻¹, ?_⟩
        apply Units.ext
        have hu₁' : (v.unitAtFinitePlace b' : v.adicCompletion K) * v.unitAtFinitePlace b =
            v.unitAtFinitePlace u₁ * v.unitAtFinitePlace u₁ := by
          have := congrArg (fun x : Kˣ ↦ (v.unitAtFinitePlace x : v.adicCompletion K)) hu₁
          simpa [map_mul] using this
        have hu₂' : (v.unitAtFinitePlace b : v.adicCompletion K) =
            (u₂ : v.adicCompletion K) ^ 2 * v.unitAtFinitePlace c := by
          have := congrArg Units.val hu₂
          push_cast at this
          rw [div_eq_iff (Units.ne_zero _)] at this
          linear_combination this
        push_cast
        have hu₂0 : (u₂ : v.adicCompletion K) ≠ 0 := Units.ne_zero _
        rw [← _root_.sq, mul_pow, inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero 2 hu₂0)]
        linear_combination -((v.unitAtFinitePlace b' : v.adicCompletion K) * hu₂' - hu₁')
      · by_cases hvq : v = q
        · subst hvq
          have hprod := TauCeti.hilbertSymbol_productFormula (-1 : Kˣ) (-b')
          have hfin_other : ∀ p : HeightOneSpectrum (𝓞 K), p ≠ v →
              TauCeti.hilbertSymbol (p.unitAtFinitePlace (-1 : Kˣ))
                (p.unitAtFinitePlace (-b')) = 1 := by
            intro p hpv
            have hneg1 : p.unitAtFinitePlace (-1 : Kˣ) = -1 := Units.ext (by simp)
            have hnegb' : p.unitAtFinitePlace (-b') = -(p.unitAtFinitePlace b') :=
              Units.ext (by simp)
            rw [hneg1, hnegb']
            by_cases hpS : p ∈ S
            · let _ : Invertible (2 : p.adicCompletion K) := invertibleOfNonzero two_ne_zero
              have hbc := hb_wit.isSquare_unitAtFinitePlace_div p hpS
              have hloc_c := (QuadraticForm.isLocallyIsotropic_iff _).mp
                ((QuadraticForm.isLocallyIsotropic_iff_not_anisotropic_univ _ (by omega)).mpr hc1)
              have hpc := hloc_c.1 p
              rw [not_anisotropic_atFinitePlace_three_iff, map_one, ← p.unitAtFinitePlace_apply c,
                not_anisotropic_ternary_one_one_unit_iff] at hpc
              rw [← hpc]
              refine TauCeti.hilbertSymbol_congr_sq _ _ _ _ (IsSquare.mul_self _) ?_
              rw [neg_mul_neg]
              obtain ⟨u₁, hu₁⟩ := hbb'
              obtain ⟨u₂, hu₂⟩ := hbc
              refine ⟨p.unitAtFinitePlace u₁ * u₂⁻¹, ?_⟩
              apply Units.ext
              have hu₁' : (p.unitAtFinitePlace b' : p.adicCompletion K) * p.unitAtFinitePlace b =
                  p.unitAtFinitePlace u₁ * p.unitAtFinitePlace u₁ := by
                have := congrArg (fun x : Kˣ ↦ (p.unitAtFinitePlace x : p.adicCompletion K)) hu₁
                simpa [map_mul] using this
              have hu₂' : (p.unitAtFinitePlace b : p.adicCompletion K) =
                  (u₂ : p.adicCompletion K) ^ 2 * p.unitAtFinitePlace c := by
                have := congrArg Units.val hu₂
                push_cast at this
                rw [div_eq_iff (Units.ne_zero _)] at this
                linear_combination this
              push_cast
              have hu₂0 : (u₂ : p.adicCompletion K) ≠ 0 := Units.ne_zero _
              rw [← _root_.sq, mul_pow, inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero 2 hu₂0)]
              linear_combination -((p.unitAtFinitePlace b' : p.adicCompletion K) * hu₂' - hu₁')
            · have hp_not' : p ∉ insert v (S : Set (HeightOneSpectrum (𝓞 K))) := by
                simp [hpv, hpS]
              have hbv : Even (NumberField.ordAt p b) := by
                rw [NumberField.ordAt_def]
                exact hb_wit.even_toAdd_normalizedValuation_of_notMem hp_not'
              have hb'v : Even (NumberField.ordAt p b') := by
                have hsq := NumberField.even_ordAt_of_isSquare hbb' p
                rw [NumberField.ordAt_mul] at hsq
                exact (Int.even_add.mp hsq).mpr hbv
              have hneg1_ev : Even (NumberField.ordAt p (-1 : Kˣ)) := by
                rw [NumberField.ordAt_def, hneg1]
                simp [Even.zero]
              have hnegb'_ev : Even (NumberField.ordAt p (-b')) := by rwa [NumberField.ordAt_neg]
              rw [← hneg1, ← hnegb']
              exact NumberField.hilbertSymbol_unitAtFinitePlace_eq_one_of_not_mem_two_of_even_ordAt
                (hS.not_mem_two hpS) hneg1_ev hnegb'_ev
          have hreal_all : ∀ w : {w : InfinitePlace K // w.IsReal},
              TauCeti.hilbertSymbol (TauCeti.unitAtRealPlace w (-1 : Kˣ))
                (TauCeti.unitAtRealPlace w (-b')) = 1 := by
            intro w
            rw [TauCeti.hilbertSymbol_real_eq_one_iff]
            right
            have hloc_c := (QuadraticForm.isLocallyIsotropic_iff _).mp
              ((QuadraticForm.isLocallyIsotropic_iff_not_anisotropic_univ _ (by omega)).mpr hc1)
            have hwc := hloc_c.2 w
            rw [not_anisotropic_atRealPlace_three_iff,
              QuadraticMap.not_anisotropic_iff_exists] at hwc
            obtain ⟨x, hx0, hxq⟩ := hwc
            rw [weightedSumSquares_apply, Fin.sum_univ_three] at hxq
            simp only [Fin.isValue, Matrix.cons_val_zero, map_one, smul_eq_mul, one_mul,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hxq
            have hc_neg : embedding_of_isReal w.2 (c : K) < 0 := by
              by_contra hnonneg; push Not at hnonneg
              have hc_pos : 0 < embedding_of_isReal w.2 (c : K) :=
                (((map_ne_zero (embedding_of_isReal w.2)).mpr c.ne_zero).lt_or_gt.resolve_left
                  (not_lt.mpr hnonneg))
              have hx2 : x 2 = 0 := by
                by_contra hx20
                have hpos : 0 < embedding_of_isReal w.2 (c : K) * (x 2 * x 2) :=
                  mul_pos hc_pos (mul_self_pos.mpr hx20)
                nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
              rw [hx2] at hxq
              have hx0' : x 0 = 0 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
              have hx1' : x 1 = 0 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
              exact hx0 (funext fun i ↦ by fin_cases i <;> assumption)
            have hb_pos_prod := hb_wit.mul_embedding_pos w
            have hb_neg : embedding_of_isReal w.2 (b : K) < 0 := by
              by_contra h'; push Not at h'; nlinarith
            obtain ⟨r, hr⟩ := hsq_b'b
            have hr_emb : embedding_of_isReal w.2 (b' : K) * embedding_of_isReal w.2 (b : K) =
                (embedding_of_isReal w.2 r) ^ 2 := by rw [← map_mul, hr, map_mul, _root_.sq]
            have hr0 : embedding_of_isReal w.2 r ≠ 0 := by
              intro h0; rw [h0, _root_.sq, zero_mul, mul_eq_zero] at hr_emb
              rcases hr_emb with h | h
              · exact (map_ne_zero (embedding_of_isReal w.2)).mpr b'.ne_zero h
              · exact (map_ne_zero (embedding_of_isReal w.2)).mpr b.ne_zero h
            have hb'_neg : embedding_of_isReal w.2 (b' : K) < 0 := by
              have hsq_pos : 0 < (embedding_of_isReal w.2 r) ^ 2 := sq_pos_of_ne_zero hr0
              by_contra h'; push Not at h'; nlinarith
            simpa [TauCeti.unitAtRealPlace_apply] using neg_pos.mpr hb'_neg
          rw [finprod_eq_single _ v hfin_other,
            Finset.prod_eq_one (fun w _ ↦ hreal_all w), mul_one] at hprod
          have hneg1 : v.unitAtFinitePlace (-1 : Kˣ) = -1 := Units.ext (by simp)
          have hnegb' : v.unitAtFinitePlace (-b') = -(v.unitAtFinitePlace b') :=
            Units.ext (by simp)
          rwa [hneg1, hnegb'] at hprod
        · have hbv : Even (NumberField.ordAt v b) := by
            rw [NumberField.ordAt_def]
            exact hb_wit.even_toAdd_normalizedValuation hvq hvS
          have hb'v : Even (NumberField.ordAt v b') := by
            have hsq := NumberField.even_ordAt_of_isSquare hbb' v
            rw [NumberField.ordAt_mul] at hsq
            exact (Int.even_add.mp hsq).mpr hbv
          have hneg1 : v.unitAtFinitePlace (-1 : Kˣ) = -1 := Units.ext (by simp)
          have hnegb' : v.unitAtFinitePlace (-b') = -(v.unitAtFinitePlace b') :=
            Units.ext (by simp)
          have hneg1_ev : Even (NumberField.ordAt v (-1 : Kˣ)) := by
            rw [NumberField.ordAt_def, hneg1]
            simp [Even.zero]
          have hnegb'_ev : Even (NumberField.ordAt v (-b')) := by rwa [NumberField.ordAt_neg]
          rw [← hneg1, ← hnegb']
          exact NumberField.hilbertSymbol_unitAtFinitePlace_eq_one_of_not_mem_two_of_even_ordAt
            (hS.not_mem_two hvS) hneg1_ev hnegb'_ev
    · have hloc_c := (QuadraticForm.isLocallyIsotropic_iff _).mp
        ((QuadraticForm.isLocallyIsotropic_iff_not_anisotropic_univ _ (by omega)).mpr hc1)
      have hwc := hloc_c.2 w
      rw [not_anisotropic_atRealPlace_three_iff, QuadraticMap.not_anisotropic_iff_exists] at hwc
      obtain ⟨x, hx0, hxq⟩ := hwc
      rw [weightedSumSquares_apply, Fin.sum_univ_three] at hxq
      simp only [Fin.isValue, Matrix.cons_val_zero, map_one, smul_eq_mul, one_mul,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hxq
      have hc_neg : embedding_of_isReal w.2 (c : K) < 0 := by
        by_contra hnonneg; push Not at hnonneg
        have hc_pos : 0 < embedding_of_isReal w.2 (c : K) :=
          (((map_ne_zero (embedding_of_isReal w.2)).mpr c.ne_zero).lt_or_gt.resolve_left
            (not_lt.mpr hnonneg))
        have hx2 : x 2 = 0 := by
          by_contra hx20
          have hpos : 0 < embedding_of_isReal w.2 (c : K) * (x 2 * x 2) :=
            mul_pos hc_pos (mul_self_pos.mpr hx20)
          nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
        rw [hx2] at hxq
        have hx0' : x 0 = 0 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
        have hx1' : x 1 = 0 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
        exact hx0 (funext fun i ↦ by fin_cases i <;> assumption)
      have hb_pos_prod := hb_wit.mul_embedding_pos w
      have hb_neg : embedding_of_isReal w.2 (b : K) < 0 := by
        by_contra h'; push Not at h'; nlinarith
      obtain ⟨r, hr⟩ := hsq_b'b
      have hr_emb : embedding_of_isReal w.2 (b' : K) * embedding_of_isReal w.2 (b : K) =
          (embedding_of_isReal w.2 r) ^ 2 := by rw [← map_mul, hr, map_mul, _root_.sq]
      have hr0 : embedding_of_isReal w.2 r ≠ 0 := by
        intro h0; rw [h0, _root_.sq, zero_mul, mul_eq_zero] at hr_emb
        rcases hr_emb with h | h
        · exact (map_ne_zero (embedding_of_isReal w.2)).mpr b'.ne_zero h
        · exact (map_ne_zero (embedding_of_isReal w.2)).mpr b.ne_zero h
      have hb'_neg : embedding_of_isReal w.2 (b' : K) < 0 := by
        have hsq_pos : 0 < (embedding_of_isReal w.2 r) ^ 2 := sq_pos_of_ne_zero hr0
        by_contra h'; push Not at h'; nlinarith
      rw [not_anisotropic_atRealPlace_three_iff, QuadraticMap.not_anisotropic_iff_exists]
      refine ⟨![Real.sqrt (-embedding_of_isReal w.2 (b' : K)), 0, 1], fun h0 ↦ ?_, ?_⟩
      · have h2 := congrFun h0 2; simp at h2
      · rw [weightedSumSquares_apply, Fin.sum_univ_three]
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, map_one, Fin.isValue, Matrix.cons_val_zero,
          smul_eq_mul, one_mul, Matrix.cons_val_one, mul_zero, add_zero, Matrix.cons_val, mul_one]
        rw [Real.mul_self_sqrt (neg_nonneg.mpr hb'_neg.le)]
        dsimp only [b']; ring
  · -- Local isotropy of `⟨1, -a, -b'⟩` everywhere, hence global isotropy by Hasse–Minkowski.
    have hfr : Module.finrank K (Fin 3 → K) = 3 := Module.finrank_fin_fun K
    refine QuadraticForm.not_anisotropic_of_isLocallyIsotropic_ternary_univ _ hfr
      ((QuadraticForm.isLocallyIsotropic_iff _).mpr ⟨fun v ↦ ?_, fun w ↦ ?_⟩)
    · let _ : Invertible (2 : v.adicCompletion K) := invertibleOfNonzero two_ne_zero
      rw [not_anisotropic_atFinitePlace_three_iff, map_one, map_neg, map_neg,
        ← v.unitAtFinitePlace_apply a, ← v.unitAtFinitePlace_apply b',
        not_anisotropic_ternary_one_neg_neg_unit_iff]
      by_cases hvS : v ∈ S
      · have hbc := hb_wit.isSquare_unitAtFinitePlace_div v hvS
        have hloc_c := (QuadraticForm.isLocallyIsotropic_iff _).mp
          ((QuadraticForm.isLocallyIsotropic_iff_not_anisotropic_univ _ (by omega)).mpr hc2)
        have hvc := hloc_c.1 v
        rw [not_anisotropic_atFinitePlace_three_iff, map_one, map_neg, map_neg,
          ← v.unitAtFinitePlace_apply a, ← v.unitAtFinitePlace_apply c,
          not_anisotropic_ternary_one_neg_neg_unit_iff] at hvc
        rw [← hvc]
        refine TauCeti.hilbertSymbol_congr_sq _ _ _ _ (IsSquare.mul_self _) ?_
        obtain ⟨u₁, hu₁⟩ := hbb'
        obtain ⟨u₂, hu₂⟩ := hbc
        refine ⟨v.unitAtFinitePlace u₁ * u₂⁻¹, ?_⟩
        apply Units.ext
        have hu₁' : (v.unitAtFinitePlace b' : v.adicCompletion K) * v.unitAtFinitePlace b =
            v.unitAtFinitePlace u₁ * v.unitAtFinitePlace u₁ := by
          have := congrArg (fun x : Kˣ ↦ (v.unitAtFinitePlace x : v.adicCompletion K)) hu₁
          simpa [map_mul] using this
        have hu₂' : (v.unitAtFinitePlace b : v.adicCompletion K) =
            (u₂ : v.adicCompletion K) ^ 2 * v.unitAtFinitePlace c := by
          have := congrArg Units.val hu₂
          push_cast at this
          rw [div_eq_iff (Units.ne_zero _)] at this
          linear_combination this
        push_cast
        have hu₂0 : (u₂ : v.adicCompletion K) ≠ 0 := Units.ne_zero _
        rw [← _root_.sq, mul_pow, inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero 2 hu₂0)]
        linear_combination -((v.unitAtFinitePlace b' : v.adicCompletion K) * hu₂' - hu₁')
      · by_cases hvq : v = q
        · subst hvq
          have hprod := TauCeti.hilbertSymbol_productFormula a b'
          have hfin_other : ∀ p : HeightOneSpectrum (𝓞 K), p ≠ v →
              TauCeti.hilbertSymbol (p.unitAtFinitePlace a) (p.unitAtFinitePlace b') = 1 := by
            intro p hpv
            by_cases hpS : p ∈ S
            · let _ : Invertible (2 : p.adicCompletion K) := invertibleOfNonzero two_ne_zero
              have hbc := hb_wit.isSquare_unitAtFinitePlace_div p hpS
              have hloc_c := (QuadraticForm.isLocallyIsotropic_iff _).mp
                ((QuadraticForm.isLocallyIsotropic_iff_not_anisotropic_univ _ (by omega)).mpr hc2)
              have hpc := hloc_c.1 p
              rw [not_anisotropic_atFinitePlace_three_iff, map_one, map_neg, map_neg,
                ← p.unitAtFinitePlace_apply a, ← p.unitAtFinitePlace_apply c,
                not_anisotropic_ternary_one_neg_neg_unit_iff] at hpc
              rw [← hpc]
              refine TauCeti.hilbertSymbol_congr_sq _ _ _ _ (IsSquare.mul_self _) ?_
              obtain ⟨u₁, hu₁⟩ := hbb'
              obtain ⟨u₂, hu₂⟩ := hbc
              refine ⟨p.unitAtFinitePlace u₁ * u₂⁻¹, ?_⟩
              apply Units.ext
              have hu₁' : (p.unitAtFinitePlace b' : p.adicCompletion K) * p.unitAtFinitePlace b =
                  p.unitAtFinitePlace u₁ * p.unitAtFinitePlace u₁ := by
                have := congrArg (fun x : Kˣ ↦ (p.unitAtFinitePlace x : p.adicCompletion K)) hu₁
                simpa [map_mul] using this
              have hu₂' : (p.unitAtFinitePlace b : p.adicCompletion K) =
                  (u₂ : p.adicCompletion K) ^ 2 * p.unitAtFinitePlace c := by
                have := congrArg Units.val hu₂
                push_cast at this
                rw [div_eq_iff (Units.ne_zero _)] at this
                linear_combination this
              push_cast
              have hu₂0 : (u₂ : p.adicCompletion K) ≠ 0 := Units.ne_zero _
              rw [← _root_.sq, mul_pow, inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero 2 hu₂0)]
              linear_combination -((p.unitAtFinitePlace b' : p.adicCompletion K) * hu₂' - hu₁')
            · have hp_not' : p ∉ insert v (S : Set (HeightOneSpectrum (𝓞 K))) := by
                simp [hpv, hpS]
              have hbv : Even (NumberField.ordAt p b) := by
                rw [NumberField.ordAt_def]
                exact hb_wit.even_toAdd_normalizedValuation_of_notMem hp_not'
              have hb'v : Even (NumberField.ordAt p b') := by
                have hsq := NumberField.even_ordAt_of_isSquare hbb' p
                rw [NumberField.ordAt_mul] at hsq
                exact (Int.even_add.mp hsq).mpr hbv
              exact NumberField.hilbertSymbol_unitAtFinitePlace_eq_one_of_not_mem_two_of_even_ordAt
                (hS.not_mem_two hpS) (hS.even_ordAt hpS) hb'v
          have hreal_all : ∀ w : {w : InfinitePlace K // w.IsReal},
              TauCeti.hilbertSymbol (TauCeti.unitAtRealPlace w a)
                (TauCeti.unitAtRealPlace w b') = 1 := by
            intro w
            rw [TauCeti.hilbertSymbol_real_eq_one_iff]
            left
            simpa [TauCeti.unitAtRealPlace_apply] using ha_pos w
          rw [finprod_eq_single _ v hfin_other,
            Finset.prod_eq_one (fun w _ ↦ hreal_all w), mul_one] at hprod
          exact hprod
        · have hbv : Even (NumberField.ordAt v b) := by
            rw [NumberField.ordAt_def]
            exact hb_wit.even_toAdd_normalizedValuation hvq hvS
          have hb'v : Even (NumberField.ordAt v b') := by
            have hsq := NumberField.even_ordAt_of_isSquare hbb' v
            rw [NumberField.ordAt_mul] at hsq
            exact (Int.even_add.mp hsq).mpr hbv
          exact NumberField.hilbertSymbol_unitAtFinitePlace_eq_one_of_not_mem_two_of_even_ordAt
            (hS.not_mem_two hvS) (hS.even_ordAt hvS) hb'v
    · have ha_pos' := ha_pos w
      have hloc_c := (QuadraticForm.isLocallyIsotropic_iff _).mp
        ((QuadraticForm.isLocallyIsotropic_iff_not_anisotropic_univ _ (by omega)).mpr hc1)
      have hwc := hloc_c.2 w
      rw [not_anisotropic_atRealPlace_three_iff, QuadraticMap.not_anisotropic_iff_exists] at hwc
      obtain ⟨x, hx0, hxq⟩ := hwc
      rw [weightedSumSquares_apply, Fin.sum_univ_three] at hxq
      simp only [Fin.isValue, Matrix.cons_val_zero, map_one, smul_eq_mul, one_mul,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hxq
      have hc_neg : embedding_of_isReal w.2 (c : K) < 0 := by
        by_contra hnonneg; push Not at hnonneg
        have hc_pos : 0 < embedding_of_isReal w.2 (c : K) :=
          (((map_ne_zero (embedding_of_isReal w.2)).mpr c.ne_zero).lt_or_gt.resolve_left
            (not_lt.mpr hnonneg))
        have hx2 : x 2 = 0 := by
          by_contra hx20
          have hpos : 0 < embedding_of_isReal w.2 (c : K) * (x 2 * x 2) :=
            mul_pos hc_pos (mul_self_pos.mpr hx20)
          nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
        rw [hx2] at hxq
        have hx0' : x 0 = 0 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
        have hx1' : x 1 = 0 := by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]
        exact hx0 (funext fun i ↦ by fin_cases i <;> assumption)
      have hb_pos_prod := hb_wit.mul_embedding_pos w
      have hb_neg : embedding_of_isReal w.2 (b : K) < 0 := by
        by_contra h'; push Not at h'; nlinarith
      obtain ⟨r, hr⟩ := hsq_b'b
      have hr_emb : embedding_of_isReal w.2 (b' : K) * embedding_of_isReal w.2 (b : K) =
          (embedding_of_isReal w.2 r) ^ 2 := by rw [← map_mul, hr, map_mul, _root_.sq]
      have hr0 : embedding_of_isReal w.2 r ≠ 0 := by
        intro h0; rw [h0, _root_.sq, zero_mul, mul_eq_zero] at hr_emb
        rcases hr_emb with h | h
        · exact (map_ne_zero (embedding_of_isReal w.2)).mpr b'.ne_zero h
        · exact (map_ne_zero (embedding_of_isReal w.2)).mpr b.ne_zero h
      have hb'_neg : embedding_of_isReal w.2 (b' : K) < 0 := by
        have hsq_pos : 0 < (embedding_of_isReal w.2 r) ^ 2 := sq_pos_of_ne_zero hr0
        by_contra h'; push Not at h'; nlinarith
      rw [not_anisotropic_atRealPlace_three_iff, QuadraticMap.not_anisotropic_iff_exists]
      refine ⟨![0, Real.sqrt (-embedding_of_isReal w.2 (b' : K) / embedding_of_isReal w.2 (a : K)),
          1], fun h0 ↦ ?_, ?_⟩
      · have h2 := congrFun h0 2; simp at h2
      · rw [weightedSumSquares_apply, Fin.sum_univ_three]
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, map_one, map_neg, Fin.isValue,
          Matrix.cons_val_zero, mul_zero, smul_eq_mul, Matrix.cons_val_one, neg_mul, zero_add,
          Matrix.cons_val, mul_one]
        have ha0 : embedding_of_isReal w.2 (a : K) ≠ 0 := ha_pos'.ne'
        rw [← _root_.sq, Real.sq_sqrt (div_nonneg (neg_nonneg.mpr hb'_neg.le) ha_pos'.le)]
        dsimp only [b']; field_simp [ha0]; ring

/-- **Deterministic prime-search termination (Remark 1)**:
an exhaustive search over rational primes `p ≥ 3` and primes `q` of `𝓞 K` lying over `(p : ℤ)`
terminates in finitely many steps with a prime `q ∉ S` making `(\clubsuit)` solvable on
`insert q S`. -/
theorem exists_rationalPrime_ge_three_above_solvable_len3System
    {_ : DecidableEq (HeightOneSpectrum (𝓞 K))} {a : Kˣ}
    (hla : Ring.sumSqLength (a : K) = 3) {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : IsLen3ValidPrimeSet a S) :
    ∃ (p : ℕ) (q : HeightOneSpectrum (𝓞 K)),
      Nat.Prime p ∧ 3 ≤ p ∧ Ideal.LiesOver q.asIdeal (Ideal.span {(p : ℤ)}) ∧
      q ∉ S ∧ ∀ {k : ℕ} {κ : Fin k → Kˣ}
        (B : Module.Basis (Fin k) (ZMod 2) (NumberField.singularSquareClasses (insert q S))),
        (∀ j, (B j : TauCeti.SquareClassGroup K) = TauCeti.squareClass (κ j)) →
        ∃ ξ : Fin k → ZMod 2, IsLen3SystemSolution a (insert q S) κ ξ := by
  classical
  obtain ⟨P, δ, hδ, hdens, hP⟩ := exists_positiveDensity_prime_insert_solvable_len3System hla hS
  have hP_inf : P.Infinite := hdens.infinite hδ.ne'
  let S2 : Set (HeightOneSpectrum (𝓞 K)) :=
    (NumberField.dyadicPrimeFinset K : Set (HeightOneSpectrum (𝓞 K)))
  have hdiff_inf : (P \ S2).Infinite := hP_inf.sdiff (NumberField.dyadicPrimeFinset K).finite_toSet
  obtain ⟨q, hqP, hqS2⟩ := hdiff_inf.nonempty
  have hq_not_two : (2 : 𝓞 K) ∉ q.asIdeal := by
    intro h2
    apply hqS2
    change q ∈ NumberField.dyadicPrimeFinset K
    rw [← Finset.mem_coe, NumberField.dyadicPrimeFinset_def]
    exact h2
  have hchar : ringChar (𝓞 K ⧸ q.asIdeal) ≠ 2 := by
    intro hc2
    have h0 : ((2 : ℕ) : 𝓞 K ⧸ q.asIdeal) = 0 := by rw [← hc2, CharP.cast_eq_zero]
    change Ideal.Quotient.mk q.asIdeal (2 : 𝓞 K) = 0 at h0
    rw [Ideal.Quotient.eq_zero_iff_mem] at h0
    exact hq_not_two h0
  let p := ringChar (𝓞 K ⧸ q.asIdeal)
  have hp_prime : Nat.Prime p := CharP.prime_ringChar (𝓞 K ⧸ q.asIdeal)
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have hlies : Ideal.LiesOver q.asIdeal (Ideal.span {(p : ℤ)}) := by
    refine ⟨Ideal.ext fun z ↦ ?_⟩
    rw [Ideal.mem_span_singleton, Ideal.mem_comap]
    have hiff : algebraMap ℤ (𝓞 K) z ∈ q.asIdeal ↔ (p : ℤ) ∣ z := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← RingHom.comp_apply]
      have hcomp : (Ideal.Quotient.mk q.asIdeal).comp (algebraMap ℤ (𝓞 K)) =
          Int.castRingHom (𝓞 K ⧸ q.asIdeal) := Subsingleton.elim _ _
      rw [hcomp, eq_intCast, CharP.intCast_eq_zero_iff (𝓞 K ⧸ q.asIdeal) p]
    exact hiff.symm
  exact ⟨p, q, hp_prime, hp3, hlies, (hP q hqP).1, (hP q hqP).2⟩

end SolvabilityAndTermination

/-! ### 4. Soundness of `(\clubsuit)` and complete Algorithm 3 correctness -/

section AlgorithmThreeCorrectness

variable {K : Type*} [Field K] [NumberField K]

/-- From any solution `ξ` to `(\clubsuit)`, the candidate `b = len3CandidateOfCoords κ ξ` admits
norm solutions `d₁ + d₂ √(-1) ∈ K(√(-1))` (`norm = -b`) and `d₃ + d₄ √a ∈ K(√a)`
(`norm = b`, `d₄ ≠ 0`) (`lines 310–317` of `SolveSOS.tex`). -/
theorem exists_normSols_of_isLen3SystemSolution (hs : 2 < Ring.stufe K) {a : Kˣ}
    (hla : Ring.sumSqLength (a : K) = 3) {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : IsLen3ValidPrimeSet a S) {k : ℕ} {κ : Fin k → Kˣ}
    (B : Module.Basis (Fin k) (ZMod 2) (NumberField.singularSquareClasses S))
    (hB : ∀ j, (B j : TauCeti.SquareClassGroup K) = TauCeti.squareClass (κ j))
    {ξ : Fin k → ZMod 2} (hξ : IsLen3SystemSolution a S κ ξ) :
    let b := len3CandidateOfCoords κ ξ
    ∃ (z₁ : QuadraticAlgebra K (-1 : K) 0) (z₂ : QuadraticAlgebra K (a : K) 0),
      z₁.norm = -(b : K) ∧ z₂.norm = (b : K) ∧ z₂.im ≠ 0 := by
  intro b
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have ha_pos : ∀ w : {w : InfinitePlace K // w.IsReal}, 0 < embedding_of_isReal w.2 (a : K) :=
    (NumberField.mem_sumSqBounded_four_iff_forall_realPlace_pos a).mp
      (Ring.sumSqBounded_mono (by omega : 3 ≤ 4)
        (((Ring.sumSqLength_eq_nat_iff (n := 3) (by omega)).mp hla).1))
  obtain ⟨hq1, hq2⟩ := (isLen3SystemSolution_iff_not_anisotropic_len3Forms ha_pos hS B hB ξ).mp hξ
  have hnsq_neg1 : ¬ IsSquare (-1 : K) :=
    not_isSquare_neg_one_of_exists_sumSqLength_eq_three ⟨a, hla⟩
  have hnsq_a : ¬ IsSquare (a : K) := by
    intro hsq
    have h1 := Ring.sumSqLength_eq_one_iff.mpr hsq
    rw [h1] at hla; norm_num at hla
  -- Extract `d₁, d₂` from isotropy of `⟨1, 1, b⟩`.
  rw [QuadraticMap.not_anisotropic_iff_exists] at hq1
  obtain ⟨x, hx0, hxq1⟩ := hq1
  rw [weightedSumSquares_apply, Fin.sum_univ_three] at hxq1
  simp only [Fin.isValue, Matrix.cons_val_zero, smul_eq_mul, one_mul,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hxq1
  have hx2 : x 2 ≠ 0 := by
    intro h0; rw [h0] at hxq1
    have hx1 : x 1 ≠ 0 := fun h1 ↦ hx0 (funext fun i ↦ by
      fin_cases i
      · exact sq_eq_zero_iff.mp (by simpa [h0, h1] using hxq1)
      · exact h1
      · exact h0)
    exact hnsq_neg1 ⟨x 0 / x 1, by
      rw [← _root_.sq, div_pow, eq_div_iff (pow_ne_zero 2 hx1)]
      linear_combination -hxq1⟩
  let z₁ : QuadraticAlgebra K (-1 : K) 0 := ⟨x 0 / x 2, x 1 / x 2⟩
  have hz₁ : z₁.norm = -(b : K) := by
    rw [norm_quadraticAlgebra_neg_one]
    simp only [z₁]
    field_simp [hx2]
    dsimp only [b]
    linear_combination hxq1
  -- Extract `d₃, d₄` from isotropy of `⟨1, -a, -b⟩`.
  rw [QuadraticMap.not_anisotropic_iff_exists] at hq2
  obtain ⟨y, hy0, hyq2⟩ := hq2
  rw [weightedSumSquares_apply, Fin.sum_univ_three] at hyq2
  simp only [Fin.isValue, Matrix.cons_val_zero, smul_eq_mul, one_mul,
    Matrix.cons_val_one, neg_mul, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hyq2
  have hy2 : y 2 ≠ 0 := by
    intro h0; rw [h0] at hyq2
    have hy1 : y 1 ≠ 0 := fun h1 ↦ hy0 (funext fun i ↦ by
      fin_cases i
      · exact sq_eq_zero_iff.mp (by simpa [h0, h1] using hyq2)
      · exact h1
      · exact h0)
    exact hnsq_a ⟨y 0 / y 1, by field_simp [hy1]; linear_combination -hyq2⟩
  let z₂ : QuadraticAlgebra K (a : K) 0 := ⟨y 0 / y 2, y 1 / y 2⟩
  have hz₂ : z₂.norm = (b : K) := by
    rw [QuadraticAlgebra.norm_def]
    simp only [z₂, zero_mul, add_zero]
    field_simp [hy2]
    dsimp only [b]
    linear_combination hyq2
  have hz₂_im : z₂.im ≠ 0 := by
    intro him0
    have hb_sq : (b : K) = z₂.re ^ 2 := by rw [← hz₂, QuadraticAlgebra.norm_def, him0]; ring
    have hneg_sq : z₁.re ^ 2 + z₁.im ^ 2 = -(z₂.re ^ 2) := by
      rw [← norm_quadraticAlgebra_neg_one, hz₁, hb_sq]
    have hz₂_re0 : z₂.re ≠ 0 := fun h0 ↦ b.ne_zero (by rw [hb_sq, h0]; ring)
    have hst2 : Ring.stufe K ≤ 2 := by
      rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Ring.stufe_le_nat_iff (by omega),
        Ring.mem_sumSqBounded_two_iff]
      refine ⟨z₁.re / z₂.re, z₁.im / z₂.re, ?_⟩
      rw [div_pow z₁.re z₂.re 2, div_pow z₁.im z₂.re 2, ← add_div, eq_comm,
        div_eq_iff (pow_ne_zero 2 hz₂_re0)]
      linear_combination hneg_sq
    exact not_le_of_gt hs hst2
  exact ⟨z₁, z₂, hz₁, hz₂, hz₂_im⟩

omit [NumberField K] in
/-- **Correctness of Step 8 of Algorithm 3** (`lines 318–321` of `SolveSOS.tex`): if `ℓ(a) = 3`,
`z₁.norm = -b`, `z₂.norm = b`, and `z₂.im ≠ 0`, then `c₁ = z₁.re / z₂.im`,
`c₂ = z₁.im / z₂.im`, and `c₃ = z₂.re / z₂.im` are all nonzero and satisfy
`a = c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2`. -/
theorem algThreeSquaresOfNormSols_correct (a : Kˣ)
    (hla : Ring.sumSqLength (a : K) = 3) {b : K}
    {z₁ : QuadraticAlgebra K (-1 : K) 0} {z₂ : QuadraticAlgebra K (a : K) 0}
    (hz₁ : z₁.norm = -b) (hz₂ : z₂.norm = b) (hd₄ : z₂.im ≠ 0) :
    (algThreeSquaresOfNormSols z₁.re z₁.im z₂.re z₂.im).1 ≠ 0 ∧
      (algThreeSquaresOfNormSols z₁.re z₁.im z₂.re z₂.im).2.1 ≠ 0 ∧
      (algThreeSquaresOfNormSols z₁.re z₁.im z₂.re z₂.im).2.2 ≠ 0 ∧
      (a : K) =
        (algThreeSquaresOfNormSols z₁.re z₁.im z₂.re z₂.im).1 ^ 2 +
        (algThreeSquaresOfNormSols z₁.re z₁.im z₂.re z₂.im).2.1 ^ 2 +
        (algThreeSquaresOfNormSols z₁.re z₁.im z₂.re z₂.im).2.2 ^ 2 := by
  have hz₁' : z₁.re ^ 2 + z₁.im ^ 2 = -b := by rwa [norm_quadraticAlgebra_neg_one] at hz₁
  have hz₂' : z₂.re ^ 2 - (a : K) * z₂.im ^ 2 = b := by
    rw [QuadraticAlgebra.norm_def] at hz₂; linear_combination hz₂
  have hsum : (a : K) =
      (z₁.re / z₂.im) ^ 2 + (z₁.im / z₂.im) ^ 2 + (z₂.re / z₂.im) ^ 2 := by
    field_simp [hd₄]
    linear_combination -(hz₁' + hz₂')
  have hnot_two (x y : K) (hxy : (a : K) = x ^ 2 + y ^ 2) : False := by
    have hle : Ring.sumSqLength (a : K) ≤ 2 := by
      rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Ring.sumSqLength_le_nat_iff (by omega),
        Ring.mem_sumSqBounded_two_iff]
      exact ⟨x, y, hxy⟩
    rw [hla] at hle; norm_num at hle
  refine ⟨fun h1 ↦ hnot_two (z₁.im / z₂.im) (z₂.re / z₂.im) ?_,
    fun h2 ↦ hnot_two (z₁.re / z₂.im) (z₂.re / z₂.im) ?_,
    fun h3 ↦ hnot_two (z₁.re / z₂.im) (z₁.im / z₂.im) ?_, by
    simpa [algThreeSquaresOfNormSols_def] using hsum⟩
  · simp only [algThreeSquaresOfNormSols_fst] at h1
    calc (a : K) = (z₁.re / z₂.im) ^ 2 + (z₁.im / z₂.im) ^ 2 + (z₂.re / z₂.im) ^ 2 := hsum
      _ = (z₁.im / z₂.im) ^ 2 + (z₂.re / z₂.im) ^ 2 := by rw [h1]; ring
  · simp only [algThreeSquaresOfNormSols_snd_fst] at h2
    calc (a : K) = (z₁.re / z₂.im) ^ 2 + (z₁.im / z₂.im) ^ 2 + (z₂.re / z₂.im) ^ 2 := hsum
      _ = (z₁.re / z₂.im) ^ 2 + (z₂.re / z₂.im) ^ 2 := by rw [h2]; ring
  · simp only [algThreeSquaresOfNormSols_snd_snd] at h3
    calc (a : K) = (z₁.re / z₂.im) ^ 2 + (z₁.im / z₂.im) ^ 2 + (z₂.re / z₂.im) ^ 2 := hsum
      _ = (z₁.re / z₂.im) ^ 2 + (z₁.im / z₂.im) ^ 2 := by rw [h3]; ring

/-- **Complete unconditional execution of Algorithm 3** over any number field
`K` with `2 < Ring.stufe K`: starting from any valid prime set `S₀`, deterministic prime search
terminates at a prime `q ∉ S₀` such that for any basis `κ` of `singularSquareClasses (insert q S₀)`,
the linear system `(\clubsuit)` has a solution `ξ`, the quadratic norm equations over `K(√-1)`
and `K(√a)` have solutions, and `algThreeSquaresOfNormSols` outputs three nonzero units
`c₁, c₂, c₃ : Kˣ` with `a = c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2`. -/
theorem algThreeSquares_numberField
    {_ : DecidableEq (HeightOneSpectrum (𝓞 K))} (hs : 2 < Ring.stufe K) (a : Kˣ)
    (hla : Ring.sumSqLength (a : K) = 3) {S₀ : Finset (HeightOneSpectrum (𝓞 K))}
    (hS₀ : IsLen3ValidPrimeSet a S₀) :
    ∃ (p : ℕ) (q : HeightOneSpectrum (𝓞 K)),
      Nat.Prime p ∧ 3 ≤ p ∧ Ideal.LiesOver q.asIdeal (Ideal.span {(p : ℤ)}) ∧ q ∉ S₀ ∧
      ∀ {k : ℕ} {κ : Fin k → Kˣ}
        (B : Module.Basis (Fin k) (ZMod 2) (NumberField.singularSquareClasses (insert q S₀))),
        (∀ j, (B j : TauCeti.SquareClassGroup K) = TauCeti.squareClass (κ j)) →
        ∃ (ξ : Fin k → ZMod 2) (z₁ : QuadraticAlgebra K (-1 : K) 0)
          (z₂ : QuadraticAlgebra K (a : K) 0) (c₁ c₂ c₃ : Kˣ),
          IsLen3SystemSolution a (insert q S₀) κ ξ ∧
          z₁.norm = -((len3CandidateOfCoords κ ξ : Kˣ) : K) ∧
          z₂.norm = ((len3CandidateOfCoords κ ξ : Kˣ) : K) ∧
          ((c₁ : K), (c₂ : K), (c₃ : K)) =
            algThreeSquaresOfNormSols z₁.re z₁.im z₂.re z₂.im ∧
          (a : K) = (c₁ : K) ^ 2 + (c₂ : K) ^ 2 + (c₃ : K) ^ 2 := by
  classical
  obtain ⟨p, q, hp, hp3, hlies, hqS₀, hq_solv⟩ :=
    exists_rationalPrime_ge_three_above_solvable_len3System hla hS₀
  refine ⟨p, q, hp, hp3, hlies, hqS₀, fun {k} {κ} B hB ↦ ?_⟩
  obtain ⟨ξ, hξ⟩ := hq_solv B hB
  obtain ⟨z₁, z₂, hz₁, hz₂, hd₄⟩ :=
    exists_normSols_of_isLen3SystemSolution hs hla (hS₀.mono (Finset.subset_insert q S₀)) B hB hξ
  obtain ⟨hc₁, hc₂, hc₃, hsum⟩ := algThreeSquaresOfNormSols_correct a hla hz₁ hz₂ hd₄
  exact ⟨ξ, z₁, z₂, Units.mk0 _ hc₁, Units.mk0 _ hc₂, Units.mk0 _ hc₃,
    hξ, hz₁, hz₂, rfl, hsum⟩

end AlgorithmThreeCorrectness

/-! ### 5. Concrete execution of Algorithm 3 on $a = 3 \in \mathbb{Q}^\times$ -/

section ConcreteBenchmark

/-- Explicit execution of Algorithm 3 on `3 : ℚˣ` (`Ring.sumSqLength (3 : ℚ) = 3`): with basis
`κ = ![-1, 2, 3]` and coordinates `ξ = ![1, 1, 0]`, the candidate is `b = -2`, the quadratic norm
solutions are `z₁ = 1 + √(-1) ∈ ℚ(√-1)` (`norm = 2`) and `z₂ = 1 + √3 ∈ ℚ(√3)` (`norm = -2`),
and `algThreeSquaresOfNormSols 1 1 1 1 = (1, 1, 1)` gives `3 = 1 ^ 2 + 1 ^ 2 + 1 ^ 2`. -/
theorem algThreeSquares_three_rat :
    let u3 : ℚˣ := Units.mk0 3 (by norm_num)
    let κ : Fin 3 → ℚˣ := ![-1, Units.mk0 2 (by norm_num), u3]
    let ξ : Fin 3 → ZMod 2 := ![1, 1, 0]
    let z₁ : QuadraticAlgebra ℚ (-1 : ℚ) 0 := ⟨1, 1⟩
    let z₂ : QuadraticAlgebra ℚ (u3 : ℚ) 0 := ⟨1, 1⟩
    len3CandidateOfCoords κ ξ = Units.mk0 (-2) (by norm_num) ∧
      z₁.norm = -((len3CandidateOfCoords κ ξ : ℚˣ) : ℚ) ∧
      z₂.norm = ((len3CandidateOfCoords κ ξ : ℚˣ) : ℚ) ∧
      algThreeSquaresOfNormSols z₁.re z₁.im z₂.re z₂.im = (1, 1, 1) ∧
      (u3 : ℚ) = (1 : ℚ) ^ 2 + (1 : ℚ) ^ 2 + (1 : ℚ) ^ 2 := by
  intro u3 κ ξ z₁ z₂
  have hb : len3CandidateOfCoords κ ξ = Units.mk0 (-2) (by norm_num) := by
    ext
    simp [len3CandidateOfCoords_def, Fin.prod_univ_three, κ, ξ, u3, ZMod.val_one]
  have hz₁ : z₁.norm = -((len3CandidateOfCoords κ ξ : ℚˣ) : ℚ) := by
    rw [hb, norm_quadraticAlgebra_neg_one]; simp [z₁]; norm_num
  have hz₂ : z₂.norm = ((len3CandidateOfCoords κ ξ : ℚˣ) : ℚ) := by
    rw [hb, QuadraticAlgebra.norm_def]; simp [z₂, u3]; norm_num
  refine ⟨hb, hz₁, hz₂, ?_, by norm_num [u3]⟩
  simp [algThreeSquaresOfNormSols_def, z₁, z₂]

end ConcreteBenchmark

end Papers.arxiv_2111_08558
end
