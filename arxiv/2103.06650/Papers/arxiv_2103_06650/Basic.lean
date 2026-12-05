module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laigang Guo, Chun-Ming Yuan, Xiao-Shan Gao,
   "A Generalization of the Concavity of R\'{e}nyi Entropy Power", arXiv:2103.06650 (v1),
   https://arxiv.org/abs/2103.06650, DOI: https://doi.org/10.3390/e23121593. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Barenblatt
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import TauCeti.Analysis.Calculus.CoordinateDeriv

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Tactic

/-!
# Core Definitions, Jet Algebra, Generalized Entropy Power, and Parameters

Core definitions and algebraic identities for the parametric concavity of R\'enyi entropy power
along solutions of the $p$-nonlinear heat equation on $\mathbb{R}^n$:
- Iterated coordinate derivatives `jetDeriv`, 15-variable jet evaluation `evalJet`, and coordinate
  swap equivalence `swapJet` with Schwarz symmetry `evalJet_swapJet`.
- Generalized $p$-R\'enyi entropy power `genRenyiEntropyPower` bridged to
  `InformationTheory.renyiEntropyPower` and `InformationTheory.shannonEntropyPower`.
- Algebraic threshold constants `n1Param`, `n2Param`, `n3Param`, parameters `theta1`--`theta16`,
  `mu1Param`--`mu13Param`, `eta1Param`--`eta3Param`, quadratic coefficients
  `quadCoeffA1`--`quadCoeffA3`, discriminant factors `s1Param`--`s3Param`, `problemIII`, Table 1
  entries `tableEntry`, and the quantifier-free condition `phiFormula`.

## Main declarations

- `Papers.arxiv_2103_06650.jetDeriv`, `Papers.arxiv_2103_06650.evalJet`,
  `Papers.arxiv_2103_06650.swapJet`, `Papers.arxiv_2103_06650.evalJet_swapJet`.
- `Papers.arxiv_2103_06650.genRenyiEntropyPower`,
  `Papers.arxiv_2103_06650.genRenyiEntropyPower_barenblattMu`,
  `Papers.arxiv_2103_06650.genRenyiEntropyPower_shannon`.
- `Papers.arxiv_2103_06650.n1Param`, `Papers.arxiv_2103_06650.n2Param`,
  `Papers.arxiv_2103_06650.n3Param`, `Papers.arxiv_2103_06650.quadCoeffA1`,
  `Papers.arxiv_2103_06650.quadCoeffA2`, `Papers.arxiv_2103_06650.quadCoeffA3`,
  `Papers.arxiv_2103_06650.s1Param`, `Papers.arxiv_2103_06650.s2Param`,
  `Papers.arxiv_2103_06650.s3Param`, `Papers.arxiv_2103_06650.quadDiscriminant_eq`.
- `Papers.arxiv_2103_06650.problemIII`, `Papers.arxiv_2103_06650.tableEntry`,
  `Papers.arxiv_2103_06650.phiFormula`.

## Source correspondence

- `arXiv:2103.06650v1`, Section 1, `\eqref{I1}`--`\eqref{I3}`: `genRenyiEntropyPower`.
- `arXiv:2103.06650v1`, Section 2.1 & 2.4: `jetDeriv`, `evalJet`, `swapJet`.
- `arXiv:2103.06650v1`, Section 3.3, `\eqref{eq-A1}`, `\eqref{set}`, `\eqref{eq-phi0}`, Table 1,
  and `\eqref{eq-mu1}`: parameters, `problemIII`, `tableEntry`, `phiFormula`.

## Formalization notes

None in this module (see `Papers/arxiv_2103_06650/README.md` under `## Formalization Notes` for
the sign condition on $\mu$ in the integral reduction).
-/

@[expose] public section

noncomputable section

open Real MeasureTheory InformationTheory
open scoped ContDiff

namespace Papers.arxiv_2103_06650

section CoordinateJets

private lemma coordinateDeriv_eq_of_perm {n : ℕ} {w₁ w₂ : List (Fin n)}
    (hp : w₁.Perm w₂) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ (w₁.length : ℕ) f) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.coordinateDeriv w₁ f x = TauCeti.coordinateDeriv w₂ f x := by
  induction hp generalizing x with
  | nil => rfl
  | @cons a l₁ l₂ hperm ih =>
    have hf' : ContDiff ℝ (l₁.length : ℕ) f :=
      hf.of_le (by exact_mod_cast Nat.le_succ _)
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_cons]
    congr 2
    funext y
    exact ih hf' y
  | @swap a b l =>
    have hle : (2 : WithTop ℕ∞) + (l.length : ℕ) ≤ ((b :: a :: l).length : ℕ) := by
      simp only [List.length_cons]
      exact_mod_cast (by omega : 2 + l.length ≤ l.length + 1 + 1)
    have hfl : ContDiff ℝ 2 (TauCeti.coordinateDeriv l f) :=
      hf.coordinateDeriv_of_le l hle
    change TauCeti.coordinateDeriv ([b] ++ [a] ++ l) f x =
      TauCeti.coordinateDeriv ([a] ++ [b] ++ l) f x
    rw [TauCeti.coordinateDeriv_append, TauCeti.coordinateDeriv_append,
      TauCeti.coordinateDeriv_append, TauCeti.coordinateDeriv_append,
      ← TauCeti.coordinateDeriv_append [b] [a], ← TauCeti.coordinateDeriv_append [a] [b]]
    exact TauCeti.coordinateDeriv_pair_comm hfl b a x
  | @trans l₁ l₂ l₃ hp₁ hp₂ ih₁ ih₂ =>
    have hf₂ : ContDiff ℝ (l₂.length : ℕ) f := hp₁.length_eq ▸ hf
    exact (ih₁ hf x).trans (ih₂ hf₂ x)

/-- Iterated partial derivative `u_{i,j} = ∂^{i+j} f / (∂x_a^i ∂x_b^j)` at `x`. -/
def jetDeriv {n : ℕ} (a b : Fin n) (i j : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  TauCeti.coordinateDeriv (List.replicate i a ++ List.replicate j b) f

theorem jetDeriv_def {n : ℕ} (a b : Fin n) (i j : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    jetDeriv a b i j f =
      TauCeti.coordinateDeriv (List.replicate i a ++ List.replicate j b) f := rfl

@[simp, grind =] theorem jetDeriv_zero_zero {n : ℕ} (a b : Fin n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    jetDeriv a b 0 0 f x = f x := by
  simp [jetDeriv_def]

/-- Differentiating `jetDeriv a b i j f` in coordinate `a` increments `i` by `1`. -/
theorem jetDeriv_succ_left {n : ℕ} (a b : Fin n) (i j : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.coordinateDeriv [a] (jetDeriv a b i j f) x =
      jetDeriv a b (i + 1) j f x := by
  rw [jetDeriv_def, jetDeriv_def, List.replicate_succ, List.cons_append,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

/-- Differentiating `jetDeriv a b i j f` in coordinate `b` increments `j` by `1` for `C^{i+j+1}`
functions by Schwarz symmetry of mixed partial derivatives. -/
theorem jetDeriv_succ_right {n : ℕ} (a b : Fin n) (i j : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ ((i + j + 1 : ℕ) : WithTop ℕ∞) f)
    (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.coordinateDeriv [b] (jetDeriv a b i j f) x =
      jetDeriv a b i (j + 1) f x := by
  rw [jetDeriv_def, jetDeriv_def, ← List.singleton_append, ← TauCeti.coordinateDeriv_append]
  refine coordinateDeriv_eq_of_perm ?_ ?_ x
  · simp only [List.singleton_append, List.replicate_succ]
    exact List.perm_middle.symm
  · refine hf.of_le ?_
    simp only [List.length_append, List.length_singleton, List.length_replicate]
    exact_mod_cast (by omega : 1 + (i + j) ≤ i + j + 1)

/-- Swapping `a` and `b` transposes `(i, j)` to `(j, i)` for `C^{i+j}` functions. -/
theorem jetDeriv_swap {n : ℕ} (a b : Fin n) (i j : ℕ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ ((i + j : ℕ) : WithTop ℕ∞) f)
    (x : EuclideanSpace ℝ (Fin n)) :
    jetDeriv b a j i f x = jetDeriv a b i j f x := by
  rw [jetDeriv_def, jetDeriv_def]
  refine coordinateDeriv_eq_of_perm List.perm_append_comm ?_ x
  simpa [Nat.add_comm] using hf

/-- Assignment of the 15 jet coordinates `(u, u_{1,0}, ..., u_{0,4})` at `(a, b, f, x)`. -/
def jetVar {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin 15 → ℝ
  | ⟨0, _⟩ => jetDeriv a b 0 0 f x
  | ⟨1, _⟩ => jetDeriv a b 1 0 f x
  | ⟨2, _⟩ => jetDeriv a b 0 1 f x
  | ⟨3, _⟩ => jetDeriv a b 2 0 f x
  | ⟨4, _⟩ => jetDeriv a b 1 1 f x
  | ⟨5, _⟩ => jetDeriv a b 0 2 f x
  | ⟨6, _⟩ => jetDeriv a b 3 0 f x
  | ⟨7, _⟩ => jetDeriv a b 2 1 f x
  | ⟨8, _⟩ => jetDeriv a b 1 2 f x
  | ⟨9, _⟩ => jetDeriv a b 0 3 f x
  | ⟨10, _⟩ => jetDeriv a b 4 0 f x
  | ⟨11, _⟩ => jetDeriv a b 3 1 f x
  | ⟨12, _⟩ => jetDeriv a b 2 2 f x
  | ⟨13, _⟩ => jetDeriv a b 1 3 f x
  | ⟨14, _⟩ => jetDeriv a b 0 4 f x

theorem jetVar_def {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin 15) :
    jetVar a b f x k = match k with
      | ⟨0, _⟩ => jetDeriv a b 0 0 f x
      | ⟨1, _⟩ => jetDeriv a b 1 0 f x
      | ⟨2, _⟩ => jetDeriv a b 0 1 f x
      | ⟨3, _⟩ => jetDeriv a b 2 0 f x
      | ⟨4, _⟩ => jetDeriv a b 1 1 f x
      | ⟨5, _⟩ => jetDeriv a b 0 2 f x
      | ⟨6, _⟩ => jetDeriv a b 3 0 f x
      | ⟨7, _⟩ => jetDeriv a b 2 1 f x
      | ⟨8, _⟩ => jetDeriv a b 1 2 f x
      | ⟨9, _⟩ => jetDeriv a b 0 3 f x
      | ⟨10, _⟩ => jetDeriv a b 4 0 f x
      | ⟨11, _⟩ => jetDeriv a b 3 1 f x
      | ⟨12, _⟩ => jetDeriv a b 2 2 f x
      | ⟨13, _⟩ => jetDeriv a b 1 3 f x
      | ⟨14, _⟩ => jetDeriv a b 0 4 f x := rfl

@[simp] theorem jetVar_0 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : jetVar a b f x 0 = f x := by
  simp [jetVar_def]

@[simp] theorem jetVar_1 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : jetVar a b f x 1 = jetDeriv a b 1 0 f x := rfl

@[simp] theorem jetVar_2 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : jetVar a b f x 2 = jetDeriv a b 0 1 f x := rfl

@[simp] theorem jetVar_3 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : jetVar a b f x 3 = jetDeriv a b 2 0 f x := rfl

@[simp] theorem jetVar_4 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : jetVar a b f x 4 = jetDeriv a b 1 1 f x := rfl

@[simp] theorem jetVar_5 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : jetVar a b f x 5 = jetDeriv a b 0 2 f x := rfl

@[simp] theorem jetVar_6 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : jetVar a b f x 6 = jetDeriv a b 3 0 f x := rfl

@[simp] theorem jetVar_7 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : jetVar a b f x 7 = jetDeriv a b 2 1 f x := rfl

@[simp] theorem jetVar_8 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : jetVar a b f x 8 = jetDeriv a b 1 2 f x := rfl

@[simp] theorem jetVar_9 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : jetVar a b f x 9 = jetDeriv a b 0 3 f x := rfl

@[simp] theorem jetVar_10 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : jetVar a b f x 10 = jetDeriv a b 4 0 f x := rfl

@[simp] theorem jetVar_11 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : jetVar a b f x 11 = jetDeriv a b 3 1 f x := rfl

@[simp] theorem jetVar_12 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : jetVar a b f x 12 = jetDeriv a b 2 2 f x := rfl

@[simp] theorem jetVar_13 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : jetVar a b f x 13 = jetDeriv a b 1 3 f x := rfl

@[simp] theorem jetVar_14 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : jetVar a b f x 14 = jetDeriv a b 0 4 f x := rfl

/-- Evaluation of a 15-variable jet polynomial at `(a, b, f, x)`. -/
def evalJet {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : MvPolynomial (Fin 15) ℝ) : ℝ :=
  MvPolynomial.eval (jetVar a b f x) P

theorem evalJet_def {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : MvPolynomial (Fin 15) ℝ) :
    evalJet a b f x P = MvPolynomial.eval (jetVar a b f x) P := rfl

@[simp] theorem evalJet_add {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P Q : MvPolynomial (Fin 15) ℝ) :
    evalJet a b f x (P + Q) = evalJet a b f x P + evalJet a b f x Q := by
  simp [evalJet_def]

@[simp] theorem evalJet_sub {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P Q : MvPolynomial (Fin 15) ℝ) :
    evalJet a b f x (P - Q) = evalJet a b f x P - evalJet a b f x Q := by
  simp [evalJet_def]

@[simp] theorem evalJet_mul {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P Q : MvPolynomial (Fin 15) ℝ) :
    evalJet a b f x (P * Q) = evalJet a b f x P * evalJet a b f x Q := by
  simp [evalJet_def]

@[simp] theorem evalJet_neg {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : MvPolynomial (Fin 15) ℝ) :
    evalJet a b f x (-P) = -evalJet a b f x P := by
  simp [evalJet_def]

@[simp] theorem evalJet_pow {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (P : MvPolynomial (Fin 15) ℝ) (k : ℕ) :
    evalJet a b f x (P ^ k) = (evalJet a b f x P) ^ k := by
  simp [evalJet_def]

@[simp] theorem evalJet_C {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    evalJet a b f x (MvPolynomial.C c) = c := by
  simp [evalJet_def]

@[simp] theorem evalJet_X {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin 15) :
    evalJet a b f x (MvPolynomial.X k) = jetVar a b f x k := by
  simp [evalJet_def]

@[simp] theorem evalJet_smul {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) (P : MvPolynomial (Fin 15) ℝ) :
    evalJet a b f x (c • P) = c * evalJet a b f x P := by
  simp [evalJet_def]

@[simp] theorem evalJet_natCast {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    evalJet a b f x (k : MvPolynomial (Fin 15) ℝ) = (k : ℝ) := by
  simp [evalJet_def]

@[simp] theorem evalJet_ofNat {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : ℕ) [k.AtLeastTwo] :
    evalJet a b f x (OfNat.ofNat k : MvPolynomial (Fin 15) ℝ) =
      (OfNat.ofNat k : ℝ) := by
  simp [evalJet_def]

/-- Permutation of the 15 jet coordinates induced by exchanging `a` and `b`. -/
def swapJetIdx : Equiv.Perm (Fin 15) :=
  let fn : Fin 15 → Fin 15
    | ⟨0, h⟩ => ⟨0, h⟩
    | ⟨1, _⟩ => ⟨2, by omega⟩
    | ⟨2, _⟩ => ⟨1, by omega⟩
    | ⟨3, _⟩ => ⟨5, by omega⟩
    | ⟨4, h⟩ => ⟨4, h⟩
    | ⟨5, _⟩ => ⟨3, by omega⟩
    | ⟨6, _⟩ => ⟨9, by omega⟩
    | ⟨7, _⟩ => ⟨8, by omega⟩
    | ⟨8, _⟩ => ⟨7, by omega⟩
    | ⟨9, _⟩ => ⟨6, by omega⟩
    | ⟨10, _⟩ => ⟨14, by omega⟩
    | ⟨11, _⟩ => ⟨13, by omega⟩
    | ⟨12, h⟩ => ⟨12, h⟩
    | ⟨13, _⟩ => ⟨11, by omega⟩
    | ⟨14, _⟩ => ⟨10, by omega⟩
  { toFun := fn
    invFun := fn
    left_inv := by decide
    right_inv := by decide }

/-- Algebra automorphism of `MvPolynomial (Fin 15) ℝ` induced by exchanging coordinates
`a` and `b`. -/
def swapJet : MvPolynomial (Fin 15) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 15) ℝ :=
  MvPolynomial.renameEquiv ℝ swapJetIdx

theorem swapJet_def (P : MvPolynomial (Fin 15) ℝ) :
    swapJet P = MvPolynomial.rename swapJetIdx P := rfl

/-- Evaluating `swapJet P` at `(a, b)` equals evaluating `P` at `(b, a)` for `C^4` functions. -/
theorem evalJet_swapJet {n : ℕ} (a b : Fin n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 4 f)
    (x : EuclideanSpace ℝ (Fin n)) (P : MvPolynomial (Fin 15) ℝ) :
    evalJet a b f x (swapJet P) = evalJet b a f x P := by
  rw [evalJet_def, swapJet_def, MvPolynomial.eval_rename, evalJet_def]
  refine congr_arg (fun v ↦ MvPolynomial.eval v P) (funext fun k ↦ ?_)
  fin_cases k <;> dsimp only [swapJetIdx]
  · rfl
  · exact jetDeriv_swap b a 1 0 (hf.of_le (by norm_num)) x
  · exact jetDeriv_swap b a 0 1 (hf.of_le (by norm_num)) x
  · exact jetDeriv_swap b a 2 0 (hf.of_le (by norm_num)) x
  · exact jetDeriv_swap b a 1 1 (hf.of_le (by norm_num)) x
  · exact jetDeriv_swap b a 0 2 (hf.of_le (by norm_num)) x
  · exact jetDeriv_swap b a 3 0 (hf.of_le (by norm_num)) x
  · exact jetDeriv_swap b a 2 1 (hf.of_le (by norm_num)) x
  · exact jetDeriv_swap b a 1 2 (hf.of_le (by norm_num)) x
  · exact jetDeriv_swap b a 0 3 (hf.of_le (by norm_num)) x
  · exact jetDeriv_swap b a 4 0 (hf.of_le (by norm_num)) x
  · exact jetDeriv_swap b a 3 1 (hf.of_le (by norm_num)) x
  · exact jetDeriv_swap b a 2 2 (hf.of_le (by norm_num)) x
  · exact jetDeriv_swap b a 1 3 (hf.of_le (by norm_num)) x
  · exact jetDeriv_swap b a 0 4 (hf.of_le (by norm_num)) x

/-- Jet variable `u = u_{0,0}`. -/
def ju : MvPolynomial (Fin 15) ℝ := MvPolynomial.X 0
/-- Jet variable `u_{1,0}`. -/
def ju10 : MvPolynomial (Fin 15) ℝ := MvPolynomial.X 1
/-- Jet variable `u_{0,1}`. -/
def ju01 : MvPolynomial (Fin 15) ℝ := MvPolynomial.X 2
/-- Jet variable `u_{2,0}`. -/
def ju20 : MvPolynomial (Fin 15) ℝ := MvPolynomial.X 3
/-- Jet variable `u_{1,1}`. -/
def ju11 : MvPolynomial (Fin 15) ℝ := MvPolynomial.X 4
/-- Jet variable `u_{0,2}`. -/
def ju02 : MvPolynomial (Fin 15) ℝ := MvPolynomial.X 5
/-- Jet variable `u_{3,0}`. -/
def ju30 : MvPolynomial (Fin 15) ℝ := MvPolynomial.X 6
/-- Jet variable `u_{2,1}`. -/
def ju21 : MvPolynomial (Fin 15) ℝ := MvPolynomial.X 7
/-- Jet variable `u_{1,2}`. -/
def ju12 : MvPolynomial (Fin 15) ℝ := MvPolynomial.X 8
/-- Jet variable `u_{0,3}`. -/
def ju03 : MvPolynomial (Fin 15) ℝ := MvPolynomial.X 9
/-- Jet variable `u_{4,0}`. -/
def ju40 : MvPolynomial (Fin 15) ℝ := MvPolynomial.X 10
/-- Jet variable `u_{3,1}`. -/
def ju31 : MvPolynomial (Fin 15) ℝ := MvPolynomial.X 11
/-- Jet variable `u_{2,2}`. -/
def ju22 : MvPolynomial (Fin 15) ℝ := MvPolynomial.X 12
/-- Jet variable `u_{1,3}`. -/
def ju13 : MvPolynomial (Fin 15) ℝ := MvPolynomial.X 13
/-- Jet variable `u_{0,4}`. -/
def ju04 : MvPolynomial (Fin 15) ℝ := MvPolynomial.X 14

/-- Quadratic jet monomial `m_1 = u * u_{0,2}`. -/
def jm1 : MvPolynomial (Fin 15) ℝ := ju * ju02
/-- Quadratic jet monomial `m_2 = u * u_{1,1}`. -/
def jm2 : MvPolynomial (Fin 15) ℝ := ju * ju11
/-- Quadratic jet monomial `m_3 = u * u_{2,0}`. -/
def jm3 : MvPolynomial (Fin 15) ℝ := ju * ju20
/-- Quadratic jet monomial `m_4 = u_{0,1}^2`. -/
def jm4 : MvPolynomial (Fin 15) ℝ := ju01 ^ 2
/-- Quadratic jet monomial `m_5 = u_{1,0} * u_{0,1}`. -/
def jm5 : MvPolynomial (Fin 15) ℝ := ju10 * ju01
/-- Quadratic jet monomial `m_6 = u_{1,0}^2`. -/
def jm6 : MvPolynomial (Fin 15) ℝ := ju10 ^ 2

theorem ju_def : ju = MvPolynomial.X 0 := rfl
theorem ju10_def : ju10 = MvPolynomial.X 1 := rfl
theorem ju01_def : ju01 = MvPolynomial.X 2 := rfl
theorem ju20_def : ju20 = MvPolynomial.X 3 := rfl
theorem ju11_def : ju11 = MvPolynomial.X 4 := rfl
theorem ju02_def : ju02 = MvPolynomial.X 5 := rfl
theorem ju30_def : ju30 = MvPolynomial.X 6 := rfl
theorem ju21_def : ju21 = MvPolynomial.X 7 := rfl
theorem ju12_def : ju12 = MvPolynomial.X 8 := rfl
theorem ju03_def : ju03 = MvPolynomial.X 9 := rfl
theorem ju40_def : ju40 = MvPolynomial.X 10 := rfl
theorem ju31_def : ju31 = MvPolynomial.X 11 := rfl
theorem ju22_def : ju22 = MvPolynomial.X 12 := rfl
theorem ju13_def : ju13 = MvPolynomial.X 13 := rfl
theorem ju04_def : ju04 = MvPolynomial.X 14 := rfl
theorem jm1_def : jm1 = ju * ju02 := rfl
theorem jm2_def : jm2 = ju * ju11 := rfl
theorem jm3_def : jm3 = ju * ju20 := rfl
theorem jm4_def : jm4 = ju01 ^ 2 := rfl
theorem jm5_def : jm5 = ju10 * ju01 := rfl
theorem jm6_def : jm6 = ju10 ^ 2 := rfl

@[simp] theorem evalJet_ju {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : evalJet a b f x ju = f x := by
  simp [ju_def]

@[simp] theorem evalJet_ju10 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : evalJet a b f x ju10 = jetDeriv a b 1 0 f x := by
  simp [ju10_def]

@[simp] theorem evalJet_ju01 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : evalJet a b f x ju01 = jetDeriv a b 0 1 f x := by
  simp [ju01_def]

@[simp] theorem evalJet_ju20 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : evalJet a b f x ju20 = jetDeriv a b 2 0 f x := by
  simp [ju20_def]

@[simp] theorem evalJet_ju11 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : evalJet a b f x ju11 = jetDeriv a b 1 1 f x := by
  simp [ju11_def]

@[simp] theorem evalJet_ju02 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : evalJet a b f x ju02 = jetDeriv a b 0 2 f x := by
  simp [ju02_def]

@[simp] theorem evalJet_ju30 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : evalJet a b f x ju30 = jetDeriv a b 3 0 f x := by
  simp [ju30_def]

@[simp] theorem evalJet_ju21 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : evalJet a b f x ju21 = jetDeriv a b 2 1 f x := by
  simp [ju21_def]

@[simp] theorem evalJet_ju12 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : evalJet a b f x ju12 = jetDeriv a b 1 2 f x := by
  simp [ju12_def]

@[simp] theorem evalJet_ju03 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : evalJet a b f x ju03 = jetDeriv a b 0 3 f x := by
  simp [ju03_def]

@[simp] theorem evalJet_ju40 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : evalJet a b f x ju40 = jetDeriv a b 4 0 f x := by
  simp [ju40_def]

@[simp] theorem evalJet_ju31 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : evalJet a b f x ju31 = jetDeriv a b 3 1 f x := by
  simp [ju31_def]

@[simp] theorem evalJet_ju22 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : evalJet a b f x ju22 = jetDeriv a b 2 2 f x := by
  simp [ju22_def]

@[simp] theorem evalJet_ju13 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : evalJet a b f x ju13 = jetDeriv a b 1 3 f x := by
  simp [ju13_def]

@[simp] theorem evalJet_ju04 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : evalJet a b f x ju04 = jetDeriv a b 0 4 f x := by
  simp [ju04_def]

@[simp] theorem evalJet_jm1 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalJet a b f x jm1 = f x * jetDeriv a b 0 2 f x := by
  simp [jm1_def]

@[simp] theorem evalJet_jm2 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalJet a b f x jm2 = f x * jetDeriv a b 1 1 f x := by
  simp [jm2_def]

@[simp] theorem evalJet_jm3 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalJet a b f x jm3 = f x * jetDeriv a b 2 0 f x := by
  simp [jm3_def]

@[simp] theorem evalJet_jm4 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalJet a b f x jm4 = (jetDeriv a b 0 1 f x) ^ 2 := by
  simp [jm4_def]

@[simp] theorem evalJet_jm5 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalJet a b f x jm5 = jetDeriv a b 1 0 f x * jetDeriv a b 0 1 f x := by
  simp [jm5_def]

@[simp] theorem evalJet_jm6 {n : ℕ} (a b : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    evalJet a b f x jm6 = (jetDeriv a b 1 0 f x) ^ 2 := by
  simp [jm6_def]

end CoordinateJets

section GeneralizedEntropyPower

/-- Generalized $p$-th R\'enyi entropy power `N_p(f) = exp ((μ / n) * H_p(f))` for `n ≠ 0`
(guarded to `0` at `n = 0`), extending `InformationTheory.renyiEntropyPower` beyond the
Barenblatt scaling `μ = 2 + n * (p - 1)`. -/
def genRenyiEntropyPower {n : ℕ} (μ p : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  if n = 0 then 0 else Real.exp ((μ / (n : ℝ)) * renyiDiffEntropy p f)

theorem genRenyiEntropyPower_def {n : ℕ} (μ p : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    genRenyiEntropyPower μ p f =
      if n = 0 then 0 else Real.exp ((μ / (n : ℝ)) * renyiDiffEntropy p f) := rfl

theorem genRenyiEntropyPower_of_pos {n : ℕ} (hn : 0 < n) (μ p : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    genRenyiEntropyPower μ p f = Real.exp ((μ / (n : ℝ)) * renyiDiffEntropy p f) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne'

theorem genRenyiEntropyPower_pos {n : ℕ} (hn : 0 < n) (μ p : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 < genRenyiEntropyPower μ p f :=
  genRenyiEntropyPower_of_pos hn μ p f ▸ Real.exp_pos _

/-- Specialization of `genRenyiEntropyPower` to `μ = barenblattMu n p = 2 + n * (p - 1)`, which
recovers `InformationTheory.renyiEntropyPower p f`. -/
theorem genRenyiEntropyPower_barenblattMu {n : ℕ} (p : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    genRenyiEntropyPower (barenblattMu n p) p f = renyiEntropyPower p f := by
  rw [genRenyiEntropyPower_def, renyiEntropyPower_def]
  simp only [finrank_euclideanSpace_fin]
  split_ifs with hn
  · rfl
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    congr 2
    rw [barenblattMu_def]
    field_simp [hn0]
    ring

/-- At `p = 1` and `μ = 2`, `genRenyiEntropyPower` coincides with `shannonEntropyPower`. -/
theorem genRenyiEntropyPower_shannon {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    genRenyiEntropyPower 2 1 f = shannonEntropyPower f := by
  have hmu : barenblattMu n 1 = 2 := barenblattMu_one n
  rw [← hmu, genRenyiEntropyPower_barenblattMu, renyiEntropyPower_one]

end GeneralizedEntropyPower

section ParametersAndTable

/-- Lower root `n_1 = (9 - √17) / 8` of `4p^2 - 9p + 4 = 0`. -/
def n1Param : ℝ := (9 - Real.sqrt 17) / 8
/-- Upper root `n_2 = (9 + √17) / 8` of `4p^2 - 9p + 4 = 0`. -/
def n2Param : ℝ := (9 + Real.sqrt 17) / 8
/-- Dimension threshold `n_3 = (√17 + 1) / 2`. -/
def n3Param : ℝ := (Real.sqrt 17 + 1) / 2

theorem n1Param_def : n1Param = (9 - Real.sqrt 17) / 8 := rfl
theorem n2Param_def : n2Param = (9 + Real.sqrt 17) / 8 := rfl
theorem n3Param_def : n3Param = (Real.sqrt 17 + 1) / 2 := rfl

private lemma sqrt_17_bounds : (4 : ℝ) < Real.sqrt 17 ∧ Real.sqrt 17 < (9 / 2 : ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem four_ninths_lt_n1Param : (4 / 9 : ℝ) < n1Param := by
  rw [n1Param_def]
  linarith [sqrt_17_bounds.2]

theorem n1Param_pos : (0 : ℝ) < n1Param := by
  linarith [four_ninths_lt_n1Param]

theorem n1Param_lt_one : n1Param < 1 := by
  rw [n1Param_def]
  linarith [sqrt_17_bounds.1]

theorem thirteen_ninths_lt_n2Param : (13 / 9 : ℝ) < n2Param := by
  rw [n2Param_def]
  linarith [sqrt_17_bounds.1]

theorem two_lt_n3Param : (2 : ℝ) < n3Param := by
  rw [n3Param_def]
  linarith [sqrt_17_bounds.1]

theorem n3Param_lt_three : n3Param < 3 := by
  rw [n3Param_def]
  linarith [sqrt_17_bounds.2]

theorem n1Param_sq_eq : 4 * n1Param ^ 2 - 9 * n1Param + 4 = 0 := by
  rw [n1Param_def]
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [h17]
  norm_num

theorem n2Param_sq_eq : 4 * n2Param ^ 2 - 9 * n2Param + 4 = 0 := by
  rw [n2Param_def]
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  ring_nf
  rw [h17]
  norm_num

/-- Threshold `θ_1 = -2n / (p - 1)^2`. -/
def theta1 (n : ℕ) (p : ℝ) : ℝ := -2 * (n : ℝ) / (p - 1) ^ 2
/-- Threshold `θ_2 = 2 n^2 p (9p - 13) / ((p - 1)^2 (4n + 9p - 4))`. -/
def theta2 (n : ℕ) (p : ℝ) : ℝ :=
  2 * (n : ℝ) ^ 2 * p * (9 * p - 13) / ((p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4))
/-- Threshold `θ_3 = (√17 - 9) n`. -/
def theta3 (n : ℕ) : ℝ := (Real.sqrt 17 - 9) * (n : ℝ)
/-- Threshold `θ_4 = (n^2 p - n^2 - n μ) / (p - 1)^2`. -/
def theta4 (n : ℕ) (p μ : ℝ) : ℝ :=
  ((n : ℝ) ^ 2 * p - (n : ℝ) ^ 2 - (n : ℝ) * μ) / (p - 1) ^ 2
/-- Threshold `θ_5 = (n^2 (9p^2 - 13p - 4) - n (9p - 4) μ) / ((p - 1)^2 (4n + 9p - 4))`. -/
def theta5 (n : ℕ) (p μ : ℝ) : ℝ :=
  ((n : ℝ) ^ 2 * (9 * p ^ 2 - 13 * p - 4) - (n : ℝ) * (9 * p - 4) * μ) /
    ((p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4))
/-- Threshold `θ_6 = (-4n (√17 - 1) μ + 8n^2) / (√17 + 1)`. -/
def theta6 (n : ℕ) (μ : ℝ) : ℝ :=
  (-4 * (n : ℝ) * (Real.sqrt 17 - 1) * μ + 8 * (n : ℝ) ^ 2) / (Real.sqrt 17 + 1)
/-- Threshold `θ_7 = n (1 - p)`. -/
def theta7 (n : ℕ) (p : ℝ) : ℝ := (n : ℝ) * (1 - p)
/-- Threshold `θ_8 = 5n / 9`. -/
def theta8 (n : ℕ) : ℝ := 5 * (n : ℝ) / 9
/-- Threshold `θ_9 = -162n / 25`. -/
def theta9 (n : ℕ) : ℝ := -162 * (n : ℝ) / 25
/-- Threshold `θ_{10} = 64n / (√17 - 9)`. -/
def theta10 (n : ℕ) : ℝ := 64 * (n : ℝ) / (Real.sqrt 17 - 9)
/-- Threshold `θ_{11} = 8 (9√17 + 23) n^2 / (-32n - 49 + 9√17)`. -/
def theta11 (n : ℕ) : ℝ :=
  8 * (9 * Real.sqrt 17 + 23) * (n : ℝ) ^ 2 / (-32 * (n : ℝ) - 49 + 9 * Real.sqrt 17)
/-- Threshold `θ_{12}` at `p = n_2`. -/
def theta12 (n : ℕ) (μ : ℝ) : ℝ :=
  -(16 * (11 * Real.sqrt 17 + 47) * (n : ℝ) * μ + 152 * (n : ℝ) ^ 2) /
    (26 * Real.sqrt 17 * (n : ℝ) + 73 * Real.sqrt 17 + 118 * (n : ℝ) + 305)
/-- Threshold `θ_{13} = -4n (μ √17 + 2n + μ) / (√17 - 1)`. -/
def theta13 (n : ℕ) (μ : ℝ) : ℝ :=
  -4 * (n : ℝ) * (μ * Real.sqrt 17 + 2 * (n : ℝ) + μ) / (Real.sqrt 17 - 1)
/-- Threshold `θ_{14}` at `p = n_1`. -/
def theta14 (n : ℕ) (μ : ℝ) : ℝ :=
  -8 * (n : ℝ) * (22 * μ * Real.sqrt 17 - 19 * (n : ℝ) - 94 * μ) /
    (26 * Real.sqrt 17 * (n : ℝ) + 73 * Real.sqrt 17 - 118 * (n : ℝ) - 305)
/-- Threshold `θ_{15} = -(9/5) n^2 - (81/25) μ n`. -/
def theta15 (n : ℕ) (μ : ℝ) : ℝ :=
  -(9 / 5 : ℝ) * (n : ℝ) ^ 2 - (81 / 25 : ℝ) * μ * (n : ℝ)
/-- Threshold `θ_{16} = (√17 - 1) n / 8`. -/
def theta16 (n : ℕ) : ℝ := (Real.sqrt 17 - 1) * (n : ℝ) / 8

/-- Condition `φ_1 := (p ≥ 1 - 1 / n)`. -/
def phi1Cond (n : ℕ) (p : ℝ) : Prop := p ≥ 1 - 1 / (n : ℝ)
/-- Condition `φ_2 := (μ = 2 + n (p - 1))`. -/
def phi2Cond (n : ℕ) (p μ : ℝ) : Prop := μ = 2 + (n : ℝ) * (p - 1)
/-- Condition `φ_3 := (p > 1 - 1 / n)`. -/
def phi3Cond (n : ℕ) (p : ℝ) : Prop := p > 1 - 1 / (n : ℝ)

theorem theta1_def (n : ℕ) (p : ℝ) : theta1 n p = -2 * (n : ℝ) / (p - 1) ^ 2 := rfl
theorem theta2_def (n : ℕ) (p : ℝ) :
    theta2 n p =
      2 * (n : ℝ) ^ 2 * p * (9 * p - 13) / ((p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4)) := rfl
theorem theta3_def (n : ℕ) : theta3 n = (Real.sqrt 17 - 9) * (n : ℝ) := rfl
theorem theta4_def (n : ℕ) (p μ : ℝ) :
    theta4 n p μ = ((n : ℝ) ^ 2 * p - (n : ℝ) ^ 2 - (n : ℝ) * μ) / (p - 1) ^ 2 := rfl
theorem theta5_def (n : ℕ) (p μ : ℝ) :
    theta5 n p μ =
      ((n : ℝ) ^ 2 * (9 * p ^ 2 - 13 * p - 4) - (n : ℝ) * (9 * p - 4) * μ) /
        ((p - 1) ^ 2 * (4 * (n : ℝ) + 9 * p - 4)) := rfl
theorem theta6_def (n : ℕ) (μ : ℝ) :
    theta6 n μ =
      (-4 * (n : ℝ) * (Real.sqrt 17 - 1) * μ + 8 * (n : ℝ) ^ 2) / (Real.sqrt 17 + 1) := rfl
theorem theta7_def (n : ℕ) (p : ℝ) : theta7 n p = (n : ℝ) * (1 - p) := rfl
theorem theta8_def (n : ℕ) : theta8 n = 5 * (n : ℝ) / 9 := rfl
theorem theta9_def (n : ℕ) : theta9 n = -162 * (n : ℝ) / 25 := rfl
theorem theta10_def (n : ℕ) : theta10 n = 64 * (n : ℝ) / (Real.sqrt 17 - 9) := rfl
theorem theta11_def (n : ℕ) :
    theta11 n =
      8 * (9 * Real.sqrt 17 + 23) * (n : ℝ) ^ 2 / (-32 * (n : ℝ) - 49 + 9 * Real.sqrt 17) := rfl
theorem theta12_def (n : ℕ) (μ : ℝ) :
    theta12 n μ =
      -(16 * (11 * Real.sqrt 17 + 47) * (n : ℝ) * μ + 152 * (n : ℝ) ^ 2) /
        (26 * Real.sqrt 17 * (n : ℝ) + 73 * Real.sqrt 17 + 118 * (n : ℝ) + 305) := rfl
theorem theta13_def (n : ℕ) (μ : ℝ) :
    theta13 n μ =
      -4 * (n : ℝ) * (μ * Real.sqrt 17 + 2 * (n : ℝ) + μ) / (Real.sqrt 17 - 1) := rfl
theorem theta14_def (n : ℕ) (μ : ℝ) :
    theta14 n μ =
      -8 * (n : ℝ) * (22 * μ * Real.sqrt 17 - 19 * (n : ℝ) - 94 * μ) /
        (26 * Real.sqrt 17 * (n : ℝ) + 73 * Real.sqrt 17 - 118 * (n : ℝ) - 305) := rfl
theorem theta15_def (n : ℕ) (μ : ℝ) :
    theta15 n μ = -(9 / 5 : ℝ) * (n : ℝ) ^ 2 - (81 / 25 : ℝ) * μ * (n : ℝ) := rfl
theorem theta16_def (n : ℕ) : theta16 n = (Real.sqrt 17 - 1) * (n : ℝ) / 8 := rfl
theorem phi1Cond_def (n : ℕ) (p : ℝ) : phi1Cond n p ↔ p ≥ 1 - 1 / (n : ℝ) := Iff.rfl
theorem phi2Cond_def (n : ℕ) (p μ : ℝ) : phi2Cond n p μ ↔ μ = 2 + (n : ℝ) * (p - 1) := Iff.rfl
theorem phi3Cond_def (n : ℕ) (p : ℝ) : phi3Cond n p ↔ p > 1 - 1 / (n : ℝ) := Iff.rfl

/-- Root `μ_1` of `s_1 = 0`. -/
def mu1Param (n : ℕ) (p c1 : ℝ) : ℝ :=
  ((p - 1) ^ 2 * ((n : ℝ) - 1) * c1 + (n : ℝ) ^ 2 * (p + 1)) / (n : ℝ)
/-- Root `μ_2` of `s_2 = 0`. -/
def mu2Param (n : ℕ) (p c1 : ℝ) : ℝ :=
  ((p - 1) ^ 2 * ((n : ℝ) * (p - 2) ^ 2 - 4 * p ^ 2 + 9 * p - 4) * c1 +
    (n : ℝ) ^ 2 * (4 * p ^ 3 - 11 * p ^ 2 + 5 * p + 4)) /
    ((n : ℝ) * (4 * p ^ 2 - 9 * p + 4))
/-- First root `μ_3` of `s_3 = 0`. -/
def mu3Param (n : ℕ) (p c1 : ℝ) : ℝ :=
  ((n : ℝ) ^ 2 * p - p ^ 2 * c1 - (n : ℝ) ^ 2 + 2 * p * c1 - c1) / (n : ℝ)
/-- Second root `μ_4` of `s_3 = 0` (for `p ≠ 4 / 9`). -/
def mu4Param (n : ℕ) (p c1 : ℝ) : ℝ :=
  (9 * (n : ℝ) ^ 2 * p ^ 2 - 4 * (n : ℝ) * p ^ 2 * c1 - 9 * p ^ 3 * c1 -
    13 * (n : ℝ) ^ 2 * p + 8 * (n : ℝ) * p * c1 + 22 * p ^ 2 * c1 - 4 * (n : ℝ) ^ 2 -
    4 * (n : ℝ) * c1 - 17 * p * c1 + 4 * c1) / ((n : ℝ) * (9 * p - 4))
/-- Root `μ_5` at `p = n_1`. -/
def mu5Param (n : ℕ) (c1 : ℝ) : ℝ :=
  -((n : ℝ) * c1 * Real.sqrt 17 - c1 * Real.sqrt 17 + 136 * (n : ℝ) ^ 2 +
    17 * (n : ℝ) * c1 - 17 * c1) / (4 * (n : ℝ) * (Real.sqrt 17 - 17))
/-- Root `μ_6` at `p = n_2`. -/
def mu6Param (n : ℕ) (c1 : ℝ) : ℝ :=
  -(c1 * Real.sqrt 17 - 8 * (n : ℝ) ^ 2 + c1) / (4 * (n : ℝ) * (Real.sqrt 17 - 1))
/-- Root `μ_7` at `p = n_2`. -/
def mu7Param (n : ℕ) (c1 : ℝ) : ℝ :=
  -(26 * (n : ℝ) * c1 * Real.sqrt 17 + 73 * c1 * Real.sqrt 17 + 152 * (n : ℝ) ^ 2 +
    118 * (n : ℝ) * c1 + 305 * c1) / (16 * (n : ℝ) * (11 * Real.sqrt 17 + 47))
/-- Root `μ_8` at `p = n_1`. -/
def mu8Param (n : ℕ) (c1 : ℝ) : ℝ :=
  -((n : ℝ) * c1 * Real.sqrt 17 - c1 * Real.sqrt 17 - 136 * (n : ℝ) ^ 2 -
    17 * (n : ℝ) * c1 + 17 * c1) / (4 * (n : ℝ) * (Real.sqrt 17 + 17))
/-- Root `μ_9` at `p = n_1`. -/
def mu9Param (n : ℕ) (c1 : ℝ) : ℝ :=
  -(c1 * Real.sqrt 17 + 8 * (n : ℝ) ^ 2 - c1) / (4 * (n : ℝ) * (Real.sqrt 17 + 1))
/-- Root `μ_{10}` at `p = n_1`. -/
def mu10Param (n : ℕ) (c1 : ℝ) : ℝ :=
  -(26 * (n : ℝ) * c1 * Real.sqrt 17 + 73 * c1 * Real.sqrt 17 - 152 * (n : ℝ) ^ 2 -
    118 * (n : ℝ) * c1 - 305 * c1) / (16 * (n : ℝ) * (11 * Real.sqrt 17 - 47))
/-- Root `μ_{11}` at `p = 4 / 9`. -/
def mu11Param (n : ℕ) (c1 : ℝ) : ℝ :=
  (117 * (n : ℝ) ^ 2 + 25 * (n : ℝ) * c1 - 25 * c1) / (81 * (n : ℝ))
/-- Root `μ_{12}` at `p = 4 / 9`. -/
def mu12Param (n : ℕ) (c1 : ℝ) : ℝ :=
  (7218 * (n : ℝ) ^ 2 + 1225 * (n : ℝ) * c1 - 400 * c1) / (1296 * (n : ℝ))
/-- Root `μ_{13}` at `p = 4 / 9`. -/
def mu13Param (n : ℕ) (c1 : ℝ) : ℝ :=
  -(5 * (9 * (n : ℝ) ^ 2 + 5 * c1)) / (81 * (n : ℝ))
/-- Auxiliary threshold `η_1 = 2n^2 / (p - 1)`. -/
def eta1Param (n : ℕ) (p : ℝ) : ℝ := 2 * (n : ℝ) ^ 2 / (p - 1)
/-- Auxiliary threshold `η_2 = -16n^2 / (√17 - 1)`. -/
def eta2Param (n : ℕ) : ℝ := -16 * (n : ℝ) ^ 2 / (Real.sqrt 17 - 1)
/-- Auxiliary threshold `η_3 = -(18/5) n^2`. -/
def eta3Param (n : ℕ) : ℝ := -(18 / 5 : ℝ) * (n : ℝ) ^ 2

theorem mu1Param_def (n : ℕ) (p c1 : ℝ) :
    mu1Param n p c1 =
      ((p - 1) ^ 2 * ((n : ℝ) - 1) * c1 + (n : ℝ) ^ 2 * (p + 1)) / (n : ℝ) := rfl
theorem mu2Param_def (n : ℕ) (p c1 : ℝ) :
    mu2Param n p c1 =
      ((p - 1) ^ 2 * ((n : ℝ) * (p - 2) ^ 2 - 4 * p ^ 2 + 9 * p - 4) * c1 +
        (n : ℝ) ^ 2 * (4 * p ^ 3 - 11 * p ^ 2 + 5 * p + 4)) /
        ((n : ℝ) * (4 * p ^ 2 - 9 * p + 4)) := rfl
theorem mu3Param_def (n : ℕ) (p c1 : ℝ) :
    mu3Param n p c1 =
      ((n : ℝ) ^ 2 * p - p ^ 2 * c1 - (n : ℝ) ^ 2 + 2 * p * c1 - c1) / (n : ℝ) := rfl
theorem mu4Param_def (n : ℕ) (p c1 : ℝ) :
    mu4Param n p c1 =
      (9 * (n : ℝ) ^ 2 * p ^ 2 - 4 * (n : ℝ) * p ^ 2 * c1 - 9 * p ^ 3 * c1 -
        13 * (n : ℝ) ^ 2 * p + 8 * (n : ℝ) * p * c1 + 22 * p ^ 2 * c1 - 4 * (n : ℝ) ^ 2 -
        4 * (n : ℝ) * c1 - 17 * p * c1 + 4 * c1) / ((n : ℝ) * (9 * p - 4)) := rfl
theorem mu6Param_def (n : ℕ) (c1 : ℝ) :
    mu6Param n c1 =
      -(c1 * Real.sqrt 17 - 8 * (n : ℝ) ^ 2 + c1) / (4 * (n : ℝ) * (Real.sqrt 17 - 1)) := rfl
theorem mu7Param_def (n : ℕ) (c1 : ℝ) :
    mu7Param n c1 =
      -(26 * (n : ℝ) * c1 * Real.sqrt 17 + 73 * c1 * Real.sqrt 17 + 152 * (n : ℝ) ^ 2 +
        118 * (n : ℝ) * c1 + 305 * c1) / (16 * (n : ℝ) * (11 * Real.sqrt 17 + 47)) := rfl
theorem mu9Param_def (n : ℕ) (c1 : ℝ) :
    mu9Param n c1 =
      -(c1 * Real.sqrt 17 + 8 * (n : ℝ) ^ 2 - c1) / (4 * (n : ℝ) * (Real.sqrt 17 + 1)) := rfl
theorem mu10Param_def (n : ℕ) (c1 : ℝ) :
    mu10Param n c1 =
      -(26 * (n : ℝ) * c1 * Real.sqrt 17 + 73 * c1 * Real.sqrt 17 - 152 * (n : ℝ) ^ 2 -
        118 * (n : ℝ) * c1 - 305 * c1) / (16 * (n : ℝ) * (11 * Real.sqrt 17 - 47)) := rfl
theorem mu12Param_def (n : ℕ) (c1 : ℝ) :
    mu12Param n c1 =
      (7218 * (n : ℝ) ^ 2 + 1225 * (n : ℝ) * c1 - 400 * c1) / (1296 * (n : ℝ)) := rfl
theorem mu13Param_def (n : ℕ) (c1 : ℝ) :
    mu13Param n c1 = -(5 * (9 * (n : ℝ) ^ 2 + 5 * c1)) / (81 * (n : ℝ)) := rfl
theorem eta1Param_def (n : ℕ) (p : ℝ) : eta1Param n p = 2 * (n : ℝ) ^ 2 / (p - 1) := rfl
theorem eta2Param_def (n : ℕ) : eta2Param n = -16 * (n : ℝ) ^ 2 / (Real.sqrt 17 - 1) := rfl
theorem eta3Param_def (n : ℕ) : eta3Param n = -(18 / 5 : ℝ) * (n : ℝ) ^ 2 := rfl

/-- Coefficient `A_1` of `m_2^2` in the reduced quadratic form. -/
def quadCoeffA1 (n : ℕ) (p μ c1 : ℝ) : ℝ :=
  -2 * c1 * p ^ 2 / (n : ℝ) + 4 * c1 * p / (n : ℝ) + 2 * (n : ℝ) * p + 2 * c1 +
    2 * c1 * p ^ 2 - 4 * c1 * p - 2 * c1 / (n : ℝ) - 2 * μ + 2 * (n : ℝ)

/-- Coefficient `A_2` of `m_2 m_5` in the reduced quadratic form. -/
def quadCoeffA2 (n : ℕ) (p μ c1 : ℝ) : ℝ :=
  4 * c1 * p ^ 3 - 16 * c1 * p ^ 2 - 10 * c1 * p ^ 3 / (n : ℝ) - 10 * p * μ +
    20 * c1 * p + 28 * c1 * p ^ 2 / (n : ℝ) - 26 * c1 * p / (n : ℝ) + 10 * (n : ℝ) * p ^ 2 -
    10 * (n : ℝ) * p + 8 * μ - 8 * c1 + 8 * c1 / (n : ℝ) - 8 * (n : ℝ)

/-- Coefficient `A_3` of `m_5^2` in the reduced quadratic form. -/
def quadCoeffA3 (n : ℕ) (p μ c1 : ℝ) : ℝ :=
  -8 * μ + 8 * (n : ℝ) + 26 * c1 * p ^ 2 - 24 * c1 * p - 8 * c1 / (n : ℝ) -
    12 * c1 * p ^ 3 + 2 * c1 * p ^ 4 + 8 * c1 - 52 * c1 * p ^ 2 / (n : ℝ) +
    34 * c1 * p / (n : ℝ) + 34 * c1 * p ^ 3 / (n : ℝ) - 8 * c1 * p ^ 4 / (n : ℝ) +
    18 * p * μ + 8 * (n : ℝ) * p ^ 3 - 22 * (n : ℝ) * p ^ 2 - 8 * p ^ 2 * μ +
    10 * (n : ℝ) * p

/-- First minor factor `s_1 = (n / 2) A_1`. -/
def s1Param (n : ℕ) (p μ c1 : ℝ) : ℝ :=
  (p - 1) ^ 2 * ((n : ℝ) - 1) * c1 + (n : ℝ) ^ 2 * (p + 1) - (n : ℝ) * μ

/-- Second minor factor `s_2 = (n / 2) A_3`. -/
def s2Param (n : ℕ) (p μ c1 : ℝ) : ℝ :=
  (p - 1) ^ 2 * ((n : ℝ) * (p - 2) ^ 2 - 4 * p ^ 2 + 9 * p - 4) * c1 +
    (n : ℝ) ^ 2 * (4 * p ^ 3 - 11 * p ^ 2 + 5 * p + 4) -
    (4 * p ^ 2 - 9 * p + 4) * (n : ℝ) * μ

/-- Discriminant factor `s_3 = (n^2 / p) (A_1 A_3 - A_2^2 / 4)`. -/
def s3Param (n : ℕ) (p μ c1 : ℝ) : ℝ :=
  -(p - 1) ^ 4 * (4 * (n : ℝ) + 9 * p - 4) * c1 ^ 2 +
    2 * (n : ℝ) * (p - 1) ^ 2 *
      (2 * (n : ℝ) ^ 2 * p + 9 * (n : ℝ) * p ^ 2 - 2 * (n : ℝ) ^ 2 - 13 * (n : ℝ) * p -
        2 * (n : ℝ) * μ - 9 * p * μ + 4 * μ) * c1 -
    (n : ℝ) ^ 2 * (9 * (n : ℝ) * p ^ 2 - 13 * (n : ℝ) * p - 9 * p * μ - 4 * (n : ℝ) + 4 * μ) *
      ((n : ℝ) * p - (n : ℝ) - μ)

theorem quadCoeffA1_def (n : ℕ) (p μ c1 : ℝ) :
    quadCoeffA1 n p μ c1 =
      -2 * c1 * p ^ 2 / (n : ℝ) + 4 * c1 * p / (n : ℝ) + 2 * (n : ℝ) * p + 2 * c1 +
        2 * c1 * p ^ 2 - 4 * c1 * p - 2 * c1 / (n : ℝ) - 2 * μ + 2 * (n : ℝ) := rfl

theorem quadCoeffA2_def (n : ℕ) (p μ c1 : ℝ) :
    quadCoeffA2 n p μ c1 =
      4 * c1 * p ^ 3 - 16 * c1 * p ^ 2 - 10 * c1 * p ^ 3 / (n : ℝ) - 10 * p * μ +
        20 * c1 * p + 28 * c1 * p ^ 2 / (n : ℝ) - 26 * c1 * p / (n : ℝ) + 10 * (n : ℝ) * p ^ 2 -
        10 * (n : ℝ) * p + 8 * μ - 8 * c1 + 8 * c1 / (n : ℝ) - 8 * (n : ℝ) := rfl

theorem quadCoeffA3_def (n : ℕ) (p μ c1 : ℝ) :
    quadCoeffA3 n p μ c1 =
      -8 * μ + 8 * (n : ℝ) + 26 * c1 * p ^ 2 - 24 * c1 * p - 8 * c1 / (n : ℝ) -
        12 * c1 * p ^ 3 + 2 * c1 * p ^ 4 + 8 * c1 - 52 * c1 * p ^ 2 / (n : ℝ) +
        34 * c1 * p / (n : ℝ) + 34 * c1 * p ^ 3 / (n : ℝ) - 8 * c1 * p ^ 4 / (n : ℝ) +
        18 * p * μ + 8 * (n : ℝ) * p ^ 3 - 22 * (n : ℝ) * p ^ 2 - 8 * p ^ 2 * μ +
        10 * (n : ℝ) * p := rfl

theorem s1Param_def (n : ℕ) (p μ c1 : ℝ) :
    s1Param n p μ c1 =
      (p - 1) ^ 2 * ((n : ℝ) - 1) * c1 + (n : ℝ) ^ 2 * (p + 1) - (n : ℝ) * μ := rfl

theorem s2Param_def (n : ℕ) (p μ c1 : ℝ) :
    s2Param n p μ c1 =
      (p - 1) ^ 2 * ((n : ℝ) * (p - 2) ^ 2 - 4 * p ^ 2 + 9 * p - 4) * c1 +
        (n : ℝ) ^ 2 * (4 * p ^ 3 - 11 * p ^ 2 + 5 * p + 4) -
        (4 * p ^ 2 - 9 * p + 4) * (n : ℝ) * μ := rfl

theorem s3Param_def (n : ℕ) (p μ c1 : ℝ) :
    s3Param n p μ c1 =
      -(p - 1) ^ 4 * (4 * (n : ℝ) + 9 * p - 4) * c1 ^ 2 +
        2 * (n : ℝ) * (p - 1) ^ 2 *
          (2 * (n : ℝ) ^ 2 * p + 9 * (n : ℝ) * p ^ 2 - 2 * (n : ℝ) ^ 2 - 13 * (n : ℝ) * p -
            2 * (n : ℝ) * μ - 9 * p * μ + 4 * μ) * c1 -
        (n : ℝ) ^ 2 *
          (9 * (n : ℝ) * p ^ 2 - 13 * (n : ℝ) * p - 9 * p * μ - 4 * (n : ℝ) + 4 * μ) *
          ((n : ℝ) * p - (n : ℝ) - μ) := rfl

theorem quadCoeffA1_eq {n : ℕ} (hn : n ≠ 0) (p μ c1 : ℝ) :
    quadCoeffA1 n p μ c1 = 2 / (n : ℝ) * s1Param n p μ c1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [quadCoeffA1_def, s1Param_def]
  field_simp [hn0]
  ring

theorem quadCoeffA3_eq {n : ℕ} (hn : n ≠ 0) (p μ c1 : ℝ) :
    quadCoeffA3 n p μ c1 = 2 / (n : ℝ) * s2Param n p μ c1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [quadCoeffA3_def, s2Param_def]
  field_simp [hn0]
  ring

theorem quadDiscriminant_eq {n : ℕ} (hn : n ≠ 0) (p μ c1 : ℝ) :
    quadCoeffA1 n p μ c1 * quadCoeffA3 n p μ c1 - (1 / 4 : ℝ) * quadCoeffA2 n p μ c1 ^ 2 =
      p / (n : ℝ) ^ 2 * s3Param n p μ c1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [quadCoeffA1_def, quadCoeffA2_def, quadCoeffA3_def, s3Param_def]
  field_simp [hn0]
  ring

theorem s3Param_eq_factored {n : ℕ} (hn : n ≠ 0) {p : ℝ} (hp : 9 * p - 4 ≠ 0) (μ c1 : ℝ) :
    s3Param n p μ c1 =
      (4 - 9 * p) * (n : ℝ) ^ 2 * (μ - mu3Param n p c1) * (μ - mu4Param n p c1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hp' : p * 9 - 4 ≠ 0 := fun h ↦ hp (by linear_combination h)
  rw [s3Param_def, mu3Param_def, mu4Param_def]
  field_simp [hn0, hp']
  ring

theorem s3Param_at_four_ninths (n : ℕ) (μ c1 : ℝ) :
    s3Param n (4 / 9) μ c1 =
      -(4 : ℝ) * (n : ℝ) / 6561 * (162 * (n : ℝ) + 25 * c1) *
        (45 * (n : ℝ) ^ 2 + 81 * (n : ℝ) * μ + 25 * c1) := by
  rw [s3Param_def]
  ring

theorem s1_at_theta1 (n : ℕ) {p : ℝ} (hp : p ≠ 1) (μ : ℝ) :
    s1Param n p μ (theta1 n p) =
      (n : ℝ) * ((n : ℝ) * p - (n : ℝ) - μ + 2) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  rw [s1Param_def, theta1_def]
  field_simp [hp1]
  ring

theorem s2_at_theta1 (n : ℕ) {p : ℝ} (hp : p ≠ 1) (μ : ℝ) :
    s2Param n p μ (theta1 n p) =
      (n : ℝ) * (4 * p ^ 2 - 9 * p + 4) * ((n : ℝ) * p - (n : ℝ) - μ + 2) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  rw [s2Param_def, theta1_def]
  field_simp [hp1]
  ring

theorem s3_at_theta1 (n : ℕ) {p : ℝ} (hp : p ≠ 1) (μ : ℝ) :
    s3Param n p μ (theta1 n p) =
      -(n : ℝ) ^ 2 * (9 * p - 4) * ((n : ℝ) * p - (n : ℝ) - μ + 2) ^ 2 := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  rw [s3Param_def, theta1_def]
  field_simp [hp1]
  ring

/-- Existence of a nonpositive multiplier `c_1 ≤ 0` solving the parametric quadratic form
inequality and `p ≥ 1 - μ / n`. -/
def problemIII (n : ℕ) (p μ : ℝ) : Prop :=
  ∃ c1 : ℝ, c1 ≤ 0 ∧
    (∀ m2 m5 : ℝ,
      0 ≤ quadCoeffA1 n p μ c1 * m2 ^ 2 +
        quadCoeffA2 n p μ c1 * m2 * m5 +
        quadCoeffA3 n p μ c1 * m5 ^ 2) ∧
    p ≥ 1 - μ / (n : ℝ)

theorem problemIII_def (n : ℕ) (p μ : ℝ) :
    problemIII n p μ ↔
      ∃ c1 : ℝ, c1 ≤ 0 ∧
        (∀ m2 m5 : ℝ,
          0 ≤ quadCoeffA1 n p μ c1 * m2 ^ 2 +
            quadCoeffA2 n p μ c1 * m2 * m5 +
            quadCoeffA3 n p μ c1 * m5 ^ 2) ∧
        p ≥ 1 - μ / (n : ℝ) := Iff.rfl

/-- Row condition `T(i, 1)` for `1 ≤ i ≤ 8` in Table 1. -/
def tableRowCond (i : ℕ) (p : ℝ) : Prop :=
  match i with
  | 1 => p > n2Param
  | 2 => p = n2Param
  | 3 => (13 / 9 : ℝ) < p ∧ p < n2Param
  | 4 => n1Param < p ∧ p ≤ (13 / 9 : ℝ) ∧ p ≠ 1
  | 5 => p = n1Param
  | 6 => (4 / 9 : ℝ) < p ∧ p < n1Param
  | 7 => p = (4 / 9 : ℝ)
  | 8 => 0 < p ∧ p < (4 / 9 : ℝ)
  | _ => False

theorem tableRowCond_def (i : ℕ) (p : ℝ) :
    tableRowCond i p = match i with
      | 1 => p > n2Param
      | 2 => p = n2Param
      | 3 => (13 / 9 : ℝ) < p ∧ p < n2Param
      | 4 => n1Param < p ∧ p ≤ (13 / 9 : ℝ) ∧ p ≠ 1
      | 5 => p = n1Param
      | 6 => (4 / 9 : ℝ) < p ∧ p < n1Param
      | 7 => p = (4 / 9 : ℝ)
      | 8 => 0 < p ∧ p < (4 / 9 : ℝ)
      | _ => False := rfl

/-- Column condition `T(i, j)` for `1 ≤ i ≤ 8` and `2 ≤ j ≤ 4` in Table 1 (`False` for `*`). -/
def tableColCond (i j : ℕ) (n : ℕ) (p μ : ℝ) : Prop :=
  match i, j with
  | 1, 2 => theta4 n p μ > theta1 n p ∧ theta5 n p μ ≤ 0
  | 1, 4 => phi1Cond n p ∧ phi2Cond n p μ
  | 2, 2 => theta6 n μ > theta3 n ∧ theta12 n μ ≤ 0
  | 2, 4 => phi1Cond n p ∧ phi2Cond n p μ
  | 3, 2 => theta4 n p μ > theta1 n p ∧ theta5 n p μ ≤ 0
  | 3, 4 => phi1Cond n p ∧ phi2Cond n p μ
  | 4, 2 => phi3Cond n p ∧ theta4 n p μ > theta1 n p ∧ theta5 n p μ ≤ theta2 n p
  | 4, 3 => phi3Cond n p ∧ theta7 n p ≤ μ ∧ theta4 n p μ > theta2 n p
  | 4, 4 => phi1Cond n p ∧ phi2Cond n p μ
  | 5, 2 => (n : ℝ) < n3Param ∧ theta13 n μ > theta10 n ∧ theta14 n μ ≤ theta11 n
  | 5, 3 => (n : ℝ) < n3Param ∧ theta13 n μ > theta11 n ∧ μ ≥ theta16 n
  | 5, 4 => phi1Cond n p ∧ phi2Cond n p μ
  | 6, 2 => phi3Cond n p ∧ theta4 n p μ > theta1 n p ∧ theta5 n p μ ≤ theta2 n p
  | 6, 3 => phi3Cond n p ∧ theta7 n p ≤ μ ∧ theta4 n p μ > theta2 n p
  | 6, 4 => phi1Cond n p ∧ phi2Cond n p μ
  | 7, 2 => n = 1 ∧ theta15 n μ > theta9 n ∧ μ ≥ theta8 n
  | 7, 4 => n = 1 ∧ -p ≤ μ - 1 ∧ μ - 1 ≤ p
  | 8, 2 => n = 1 ∧ theta7 n p ≤ μ ∧ theta4 n p μ > theta1 n p
  | 8, 3 => n = 1 ∧ theta5 n p μ < theta1 n p ∧ μ ≥ theta7 n p
  | 8, 4 => n = 1 ∧ -p ≤ μ - 1 ∧ μ - 1 ≤ p
  | _, _ => False

theorem tableColCond_def (i j : ℕ) (n : ℕ) (p μ : ℝ) :
    tableColCond i j n p μ = match i, j with
      | 1, 2 => theta4 n p μ > theta1 n p ∧ theta5 n p μ ≤ 0
      | 1, 4 => phi1Cond n p ∧ phi2Cond n p μ
      | 2, 2 => theta6 n μ > theta3 n ∧ theta12 n μ ≤ 0
      | 2, 4 => phi1Cond n p ∧ phi2Cond n p μ
      | 3, 2 => theta4 n p μ > theta1 n p ∧ theta5 n p μ ≤ 0
      | 3, 4 => phi1Cond n p ∧ phi2Cond n p μ
      | 4, 2 => phi3Cond n p ∧ theta4 n p μ > theta1 n p ∧ theta5 n p μ ≤ theta2 n p
      | 4, 3 => phi3Cond n p ∧ theta7 n p ≤ μ ∧ theta4 n p μ > theta2 n p
      | 4, 4 => phi1Cond n p ∧ phi2Cond n p μ
      | 5, 2 => (n : ℝ) < n3Param ∧ theta13 n μ > theta10 n ∧ theta14 n μ ≤ theta11 n
      | 5, 3 => (n : ℝ) < n3Param ∧ theta13 n μ > theta11 n ∧ μ ≥ theta16 n
      | 5, 4 => phi1Cond n p ∧ phi2Cond n p μ
      | 6, 2 => phi3Cond n p ∧ theta4 n p μ > theta1 n p ∧ theta5 n p μ ≤ theta2 n p
      | 6, 3 => phi3Cond n p ∧ theta7 n p ≤ μ ∧ theta4 n p μ > theta2 n p
      | 6, 4 => phi1Cond n p ∧ phi2Cond n p μ
      | 7, 2 => n = 1 ∧ theta15 n μ > theta9 n ∧ μ ≥ theta8 n
      | 7, 4 => n = 1 ∧ -p ≤ μ - 1 ∧ μ - 1 ≤ p
      | 8, 2 => n = 1 ∧ theta7 n p ≤ μ ∧ theta4 n p μ > theta1 n p
      | 8, 3 => n = 1 ∧ theta5 n p μ < theta1 n p ∧ μ ≥ theta7 n p
      | 8, 4 => n = 1 ∧ -p ≤ μ - 1 ∧ μ - 1 ≤ p
      | _, _ => False := rfl

/-- Table 1 cell `𝕋(i, j) := T(i, 1) ∧ T(i, j)`. -/
def tableEntry (i j : ℕ) (n : ℕ) (p μ : ℝ) : Prop :=
  tableRowCond i p ∧ tableColCond i j n p μ

theorem tableEntry_def (i j : ℕ) (n : ℕ) (p μ : ℝ) :
    tableEntry i j n p μ ↔ tableRowCond i p ∧ tableColCond i j n p μ := Iff.rfl

/-- Quantifier-free formula `Φ(n, p, μ) = ⋁_{i=1}^8 ⋁_{j=2}^4 𝕋(i, j)` characterizing
`problemIII n p μ`. -/
def phiFormula (n : ℕ) (p μ : ℝ) : Prop :=
  ∃ i ∈ Finset.Icc 1 8, ∃ j ∈ Finset.Icc 2 4, tableEntry i j n p μ

theorem phiFormula_def (n : ℕ) (p μ : ℝ) :
    phiFormula n p μ ↔
      ∃ i ∈ Finset.Icc 1 8, ∃ j ∈ Finset.Icc 2 4, tableEntry i j n p μ := Iff.rfl

/-- Explicit expansion of `phiFormula n p μ` across the 20 nonempty Table 1 cells. -/
theorem phiFormula_iff_disjunction (n : ℕ) (p μ : ℝ) :
    phiFormula n p μ ↔
      tableEntry 1 2 n p μ ∨ tableEntry 1 4 n p μ ∨
      tableEntry 2 2 n p μ ∨ tableEntry 2 4 n p μ ∨
      tableEntry 3 2 n p μ ∨ tableEntry 3 4 n p μ ∨
      tableEntry 4 2 n p μ ∨ tableEntry 4 3 n p μ ∨ tableEntry 4 4 n p μ ∨
      tableEntry 5 2 n p μ ∨ tableEntry 5 3 n p μ ∨ tableEntry 5 4 n p μ ∨
      tableEntry 6 2 n p μ ∨ tableEntry 6 3 n p μ ∨ tableEntry 6 4 n p μ ∨
      tableEntry 7 2 n p μ ∨ tableEntry 7 4 n p μ ∨
      tableEntry 8 2 n p μ ∨ tableEntry 8 3 n p μ ∨ tableEntry 8 4 n p μ := by
  rw [phiFormula_def]
  constructor
  · rintro ⟨i, hi, j, hj, hT⟩
    rw [Finset.mem_Icc] at hi hj
    rcases hi with ⟨hi1, hi8⟩
    rcases hj with ⟨hj2, hj4⟩
    interval_cases i <;> interval_cases j <;>
      first
      | exact False.elim hT.2
      | repeat (first | exact Or.inl hT | apply Or.inr | exact hT)
  · intro h
    rcases h with h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h | h | h | h | h
    · exact ⟨1, by simp, 2, by simp, h⟩
    · exact ⟨1, by simp, 4, by simp, h⟩
    · exact ⟨2, by simp, 2, by simp, h⟩
    · exact ⟨2, by simp, 4, by simp, h⟩
    · exact ⟨3, by simp, 2, by simp, h⟩
    · exact ⟨3, by simp, 4, by simp, h⟩
    · exact ⟨4, by simp, 2, by simp, h⟩
    · exact ⟨4, by simp, 3, by simp, h⟩
    · exact ⟨4, by simp, 4, by simp, h⟩
    · exact ⟨5, by simp, 2, by simp, h⟩
    · exact ⟨5, by simp, 3, by simp, h⟩
    · exact ⟨5, by simp, 4, by simp, h⟩
    · exact ⟨6, by simp, 2, by simp, h⟩
    · exact ⟨6, by simp, 3, by simp, h⟩
    · exact ⟨6, by simp, 4, by simp, h⟩
    · exact ⟨7, by simp, 2, by simp, h⟩
    · exact ⟨7, by simp, 4, by simp, h⟩
    · exact ⟨8, by simp, 2, by simp, h⟩
    · exact ⟨8, by simp, 3, by simp, h⟩
    · exact ⟨8, by simp, 4, by simp, h⟩

end ParametersAndTable

end Papers.arxiv_2103_06650
