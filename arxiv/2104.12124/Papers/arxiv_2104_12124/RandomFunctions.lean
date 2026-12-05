module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Antonelli, Ugo Dal Lago, Paolo
   Pistone, "On Measure Quantifiers in First-Order Arithmetic (Long Version)", arXiv:2104.12124
   (v1), https://arxiv.org/abs/2104.12124. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12124.Semantics
public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Computability.PartrecBasis

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Pseudo-Distributions, Kleisli Extensions, and Probabilistic Recursive Functions

This module formalizes the first part of Section 4 (`Arit.tex`, lines 60–312) of Antonelli,
Dal Lago, and Pistone, *On Measure Quantifiers in First-Order Arithmetic (Long Version)*
(`arXiv:2104.12124v1`), under standard Lean axioms:

- **Pseudo-distributions and random functions**: `PseudoDist` ($\mathcal{D}(\mathbb{N})$) on
  `ProbabilityTheory.IsSubProbWeightSeq`, its `ℝ≥0∞` mass bridge (`PseudoDist.ennreal`,
  `PseudoDist.ofENNReal`), point-mass and zero distributions (`PseudoDist.dirac`,
  `PseudoDist.zero`), $k$-ary random functions `RandomFunction`, and arithmetical random functions
  (`RepresentsRandomFunction`, `IsArithmeticalRandomFunction`).
- **Kleisli extensions**: simple (`kleisliSimple`), polymorphic coordinate (`kleisliAt`),
  vector-coordinate insertion (`kleisliCoord`, `kleisliLast`, `kleisliIth`), and total $k$-ary
  (`kleisliTotal`) Kleisli extensions on $\mathcal{D}(\mathbb{N})$.
- **Probabilistic recursive functions ($\mathcal{PR}$)**: basic random functions (`prZero`,
  `prSucc`, `prProj`, `prFairCoin`), monadic closure operators (`prComp`, `prPrec`, `prMin`),
  and the inductive predicate `InPR`.
- **Bridge theorems**: embeddings of deterministic primitive recursive (`inPR_of_natPrimrec'`)
  and partial recursive (`inPR_of_natPartrec'`) functions into `InPR`, geometric distributions
  (`prGeom0`, `prGeom`, `prGeom1`), primitive-recursive rational Bernoulli trials
  (`prBernoulliRational`), and the primitive-recursive dyadic tree sampler
  (`inPR_of_primrec_dyadic_tree`).

## Main declarations

- `Papers.arxiv_2104_12124.PseudoDist`, `Papers.arxiv_2104_12124.RandomFunction`,
  `Papers.arxiv_2104_12124.RepresentsRandomFunction`,
  `Papers.arxiv_2104_12124.IsArithmeticalRandomFunction`: pseudo-distributions, random functions,
  and arithmetical representability in `MQPA`.
- `Papers.arxiv_2104_12124.kleisliSimple`, `Papers.arxiv_2104_12124.kleisliAt`,
  `Papers.arxiv_2104_12124.kleisliCoord`, `Papers.arxiv_2104_12124.kleisliLast`,
  `Papers.arxiv_2104_12124.kleisliIth`, `Papers.arxiv_2104_12124.kleisliTotal`: Kleisli
  extensions for $\mathcal{D}(\mathbb{N})$.
- `Papers.arxiv_2104_12124.prZero`, `Papers.arxiv_2104_12124.prSucc`,
  `Papers.arxiv_2104_12124.prProj`, `Papers.arxiv_2104_12124.prFairCoin`,
  `Papers.arxiv_2104_12124.prComp`, `Papers.arxiv_2104_12124.prPrec`,
  `Papers.arxiv_2104_12124.prMin`, `Papers.arxiv_2104_12124.InPR`: basic random functions,
  operators, and the class $\mathcal{PR}$.
- `Papers.arxiv_2104_12124.detToRandom`, `Papers.arxiv_2104_12124.partToRandom`,
  `Papers.arxiv_2104_12124.inPR_of_natPrimrec'`, `Papers.arxiv_2104_12124.inPR_of_natPartrec'`,
  `Papers.arxiv_2104_12124.prGeom0`, `Papers.arxiv_2104_12124.prGeom1`,
  `Papers.arxiv_2104_12124.prBernoulliRational`,
  `Papers.arxiv_2104_12124.inPR_of_primrec_dyadic_tree`: computability and dyadic sampling
  bridges for $\mathcal{PR}$.

## Source correspondence

Corresponds to `Arit.tex`, lines 60–312 (`arXiv:2104.12124v1`):

- Pseudo-distributions $\mathcal{D}(\mathbb{N})$ and random functions (`Arit.tex`, lines 60–74):
  `PseudoDist`, `RandomFunction`.
- Definition 5 (`Arithmetical Random Function`, ``, `Arit.tex`, lines
  135–144): `RepresentsRandomFunction`, `IsArithmeticalRandomFunction`.
- Definition 6 (`Kleisli Extension`, `Arit.tex`, lines 221–249): `kleisliSimple`, `kleisliAt`,
  `kleisliCoord`, `kleisliLast`, `kleisliIth`, `kleisliTotal`.
- Definition 7 (`The Class PR`, `Arit.tex`, lines 257–311): `prZero`, `prSucc`, `prProj`,
  `prFairCoin`, `prComp`, `prPrec`, `prMin`, `InPR`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2104_12124

open Filter
open scoped ENNReal Topology

section VectorHelpers

/-- Append a single element `x` at the end of a length-`k` vector. -/
def vecSnoc {α : Type*} {k : ℕ} (v : List.Vector α k) (x : α) : List.Vector α (k + 1) :=
  List.Vector.ofFn (Fin.snoc v.get x)

/-- Drop the last element of a length-`(k + 1)` vector. -/
def vecInit {α : Type*} {k : ℕ} (v : List.Vector α (k + 1)) : List.Vector α k :=
  List.Vector.ofFn fun i : Fin k ↦ v.get i.castSucc

@[simp] lemma get_vecSnoc_castSucc {α : Type*} {k : ℕ} (v : List.Vector α k) (x : α)
    (i : Fin k) : (vecSnoc v x).get i.castSucc = v.get i := by
  simp [vecSnoc]

@[simp] lemma get_vecSnoc_last {α : Type*} {k : ℕ} (v : List.Vector α k) (x : α) :
    (vecSnoc v x).get (Fin.last k) = x := by
  simp [vecSnoc]

@[simp] lemma vecSnoc_nil {α : Type*} (x : α) :
    vecSnoc List.Vector.nil x = x ::ᵥ List.Vector.nil := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ j.elim0) i
  exact (get_vecSnoc_last List.Vector.nil x).trans
    (List.Vector.get_cons_zero x List.Vector.nil).symm

@[simp] lemma vecSnoc_cons {α : Type*} {k : ℕ} (a : α) (v : List.Vector α k) (x : α) :
    vecSnoc (a ::ᵥ v) x = a ::ᵥ vecSnoc v x := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [get_vecSnoc_last]
    have hlast : (Fin.last (k + 1)) = (Fin.last k).succ := rfl
    rw [hlast, List.Vector.get_cons_succ, get_vecSnoc_last]
  · refine Fin.cases ?_ (fun m ↦ ?_) j
    · rw [Fin.castSucc_zero, List.Vector.get_cons_zero]
      exact (get_vecSnoc_castSucc (a ::ᵥ v) x 0).trans (List.Vector.get_cons_zero a v)
    · rw [get_vecSnoc_castSucc, List.Vector.get_cons_succ,
        Fin.castSucc_succ, List.Vector.get_cons_succ, get_vecSnoc_castSucc]

@[simp] lemma toList_vecSnoc {α : Type*} {k : ℕ} (v : List.Vector α k) (x : α) :
    (vecSnoc v x).toList = v.toList ++ [x] := by
  induction v using List.Vector.inductionOn with
  | nil => simp
  | cons ih => simp [ih]

@[simp] lemma last_vecSnoc {α : Type*} {k : ℕ} (v : List.Vector α k) (x : α) :
    (vecSnoc v x).last = x := by
  rw [List.Vector.last_def, get_vecSnoc_last]

@[simp] lemma get_vecInit {α : Type*} {k : ℕ} (v : List.Vector α (k + 1)) (i : Fin k) :
    (vecInit v).get i = v.get i.castSucc := by
  simp [vecInit]

@[simp] lemma vecInit_vecSnoc {α : Type*} {k : ℕ} (v : List.Vector α k) (x : α) :
    vecInit (vecSnoc v x) = v := by
  ext i
  simp

@[simp] lemma vecSnoc_vecInit_last {α : Type*} {k : ℕ} (w : List.Vector α (k + 1)) :
    vecSnoc (vecInit w) w.last = w := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [List.Vector.last_def]
  · simp

@[simp] lemma head_vecSnoc_nil {α : Type*} (v : List.Vector α 0) (x : α) :
    (vecSnoc v x).head = x := by
  rw [v.eq_nil]
  simp

lemma insertIdx_last_eq_vecSnoc {α : Type*} {k : ℕ} (v : List.Vector α k) (x : α) :
    v.insertIdx x (Fin.last k) = vecSnoc v x := by
  apply List.Vector.eq
  rw [toList_vecSnoc]
  have h : v.toList.insertIdx v.toList.length x = v.toList ++ [x] := List.insertIdx_length_self
  rwa [v.toList_length] at h

/-- Equivalence splitting `List.Vector α (k + 1)` into `(vecInit w, w.last)`. -/
def vecSnocEquiv (α : Type*) (k : ℕ) : (List.Vector α k × α) ≃ List.Vector α (k + 1) where
  toFun p := vecSnoc p.1 p.2
  invFun w := (vecInit w, w.last)
  left_inv p := by simp
  right_inv w := by simp

end VectorHelpers

section PseudoDist

/-- A pseudo-distribution on `ℕ` ($\mathcal{D}(\mathbb{N})$): a nonnegative summable mass
assignment `ℕ → ℝ` of total mass at most `1`. -/
structure PseudoDist where
  /-- Probability mass assignment `ℕ → ℝ`. -/
  toFun : ℕ → ℝ
  /-- Nonnegativity, summability, and total mass at most `1`. -/
  isSubProb : ProbabilityTheory.IsSubProbWeightSeq toFun

/-- Coercion from `PseudoDist` to its underlying probability mass function `ℕ → ℝ`. -/
instance instCoeFunPseudoDist : CoeFun PseudoDist (fun _ ↦ ℕ → ℝ) :=
  ⟨PseudoDist.toFun⟩

@[simp] lemma PseudoDist.coe_mk (f : ℕ → ℝ) (hf : ProbabilityTheory.IsSubProbWeightSeq f) :
    ((⟨f, hf⟩ : PseudoDist) : ℕ → ℝ) = f := by rfl

/-- Two pseudo-distributions are equal iff they assign the same mass to every natural number. -/
@[ext] theorem PseudoDist.ext {d₁ d₂ : PseudoDist} (h : ∀ n, d₁ n = d₂ n) : d₁ = d₂ := by
  cases d₁
  cases d₂
  congr
  exact funext h

/-- Every point mass of a pseudo-distribution is nonnegative. -/
lemma PseudoDist.nonneg (d : PseudoDist) (n : ℕ) : 0 ≤ d n :=
  d.isSubProb.nonneg n

/-- Every point mass of a pseudo-distribution is at most `1`. -/
lemma PseudoDist.le_one (d : PseudoDist) (n : ℕ) : d n ≤ 1 :=
  d.isSubProb.le_one n

/-- Every pseudo-distribution is summable over `ℕ`. -/
lemma PseudoDist.summable (d : PseudoDist) : Summable d :=
  d.isSubProb.summable

/-- The total mass of a pseudo-distribution over `ℕ` is at most `1`. -/
lemma PseudoDist.tsum_le_one (d : PseudoDist) : ∑' n, d n ≤ 1 :=
  d.isSubProb.tsum_le_one

/-- The total mass of a pseudo-distribution over `ℕ` is nonnegative. -/
lemma PseudoDist.tsum_nonneg (d : PseudoDist) : 0 ≤ ∑' n, d n :=
  d.isSubProb.tsum_nonneg

/-- `ℝ≥0∞`-valued mass assignment associated with `d : PseudoDist`. -/
noncomputable def PseudoDist.ennreal (d : PseudoDist) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (d n)

lemma PseudoDist.ennreal_def (d : PseudoDist) :
    d.ennreal = fun n ↦ ENNReal.ofReal (d n) := by rfl

@[simp] lemma PseudoDist.ennreal_apply (d : PseudoDist) (n : ℕ) :
    d.ennreal n = ENNReal.ofReal (d n) := by rfl

lemma PseudoDist.toReal_ennreal (d : PseudoDist) (n : ℕ) :
    (d.ennreal n).toReal = d n :=
  ENNReal.toReal_ofReal (d.nonneg n)

lemma PseudoDist.ennreal_ne_top (d : PseudoDist) (n : ℕ) : d.ennreal n ≠ ⊤ :=
  ENNReal.ofReal_ne_top

lemma PseudoDist.tsum_ennreal_eq (d : PseudoDist) :
    ∑' n, d.ennreal n = ENNReal.ofReal (∑' n, d n) :=
  (ENNReal.ofReal_tsum_of_nonneg d.nonneg d.summable).symm

lemma PseudoDist.tsum_ennreal_le_one (d : PseudoDist) : ∑' n, d.ennreal n ≤ 1 := by
  rw [d.tsum_ennreal_eq]
  exact ENNReal.ofReal_le_one.mpr d.tsum_le_one

/-- Construct a `PseudoDist` from an `ℝ≥0∞`-valued weight sequence of total mass at most `1`. -/
noncomputable def PseudoDist.ofENNReal (w : ℕ → ℝ≥0∞) (hw : ∑' n, w n ≤ 1) : PseudoDist where
  toFun n := (w n).toReal
  isSubProb := by
    have htop : (∑' n, w n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hw
    have hw_ne_top : ∀ n, w n ≠ ⊤ := fun n ↦ ne_top_of_le_ne_top htop (le_tsum w n)
    refine ⟨fun n ↦ ENNReal.toReal_nonneg, ENNReal.summable_toReal htop, ?_⟩
    rw [← ENNReal.tsum_toReal_eq hw_ne_top]
    exact ENNReal.toReal_mono ENNReal.one_ne_top hw

@[simp] lemma PseudoDist.ofENNReal_apply (w : ℕ → ℝ≥0∞) (hw : ∑' n, w n ≤ 1) (n : ℕ) :
    PseudoDist.ofENNReal w hw n = (w n).toReal := by rfl

lemma PseudoDist.ennreal_ofENNReal (w : ℕ → ℝ≥0∞) (hw : ∑' n, w n ≤ 1) (n : ℕ) :
    (PseudoDist.ofENNReal w hw).ennreal n = w n := by
  have htop : (∑' m, w m) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hw
  simp [ENNReal.ofReal_toReal (ne_top_of_le_ne_top htop (le_tsum w n))]

/-- Point-mass Dirac pseudo-distribution supported at `m : ℕ`. -/
noncomputable def PseudoDist.dirac (m : ℕ) : PseudoDist where
  toFun n := if n = m then 1 else 0
  isSubProb := by
    refine ⟨fun n ↦ by dsimp only; split_ifs <;> norm_num, ?_, by simp⟩
    exact summable_of_ne_finset_zero (s := {m}) fun n hn ↦ by
      simp [Finset.mem_singleton.not.mp hn]

@[simp] lemma PseudoDist.dirac_apply (m n : ℕ) :
    PseudoDist.dirac m n = if n = m then 1 else 0 := by rfl

lemma PseudoDist.tsum_dirac (m : ℕ) : ∑' n, PseudoDist.dirac m n = 1 := by simp

/-- Identically zero pseudo-distribution assigning mass `0` to every natural number. -/
def PseudoDist.zero : PseudoDist where
  toFun _ := 0
  isSubProb := ⟨fun _ ↦ le_rfl, summable_zero, by simp⟩

@[simp] lemma PseudoDist.zero_apply (n : ℕ) : PseudoDist.zero n = 0 := by rfl

lemma PseudoDist.ennreal_zero (n : ℕ) : PseudoDist.zero.ennreal n = 0 := by simp

/-- Decomposition of the total mass of `d : PseudoDist` into `d 0` and the positive-index tail
`∑' m, d (m + 1)`. -/
lemma PseudoDist.add_tsum_succ (d : PseudoDist) :
    d 0 + ∑' m : ℕ, d (m + 1) = ∑' n : ℕ, d n :=
  (d.summable.sum_add_tsum_nat_add 1).symm ▸ by simp

/-- A $k$-ary random function $\mathbb{N}^k \to \mathcal{D}(\mathbb{N})$. -/
abbrev RandomFunction (k : ℕ) : Type := List.Vector ℕ k → PseudoDist

/-- Formula `F` of `MQPA` with free variables in `{0, …, m}` represents the $m$-ary random
function `f` when substituting numerals for inputs `0, …, m - 1` and output `m` yields an event of
fair-coin measure `f ns l`. -/
def RepresentsRandomFunction {m : ℕ} (F : Formula) (f : RandomFunction m) : Prop :=
  freeVars F ⊆ Finset.range (m + 1) ∧
    ∀ (ns : List.Vector ℕ m) (l : ℕ) (ξ : Env),
      Computability.fairCoinMeasure.real
        (evalFormula ξ (substNumerals (vecSnoc ns l).get F)) = f ns l

lemma representsRandomFunction_def {m : ℕ} (F : Formula) (f : RandomFunction m) :
    RepresentsRandomFunction F f ↔
      freeVars F ⊆ Finset.range (m + 1) ∧
        ∀ (ns : List.Vector ℕ m) (l : ℕ) (ξ : Env),
          Computability.fairCoinMeasure.real
            (evalFormula ξ (substNumerals (vecSnoc ns l).get F)) = f ns l := Iff.rfl

/-- An $m$-ary random function `f` is arithmetical iff it is represented by some formula of
`MQPA`. -/
def IsArithmeticalRandomFunction {m : ℕ} (f : RandomFunction m) : Prop :=
  ∃ F : Formula, RepresentsRandomFunction F f

lemma isArithmeticalRandomFunction_def {m : ℕ} (f : RandomFunction m) :
    IsArithmeticalRandomFunction f ↔ ∃ F : Formula, RepresentsRandomFunction F f := Iff.rfl

end PseudoDist

section Kleisli

private lemma tsum_kleisliSimple_ennreal_le_one (f : ℕ → PseudoDist) (d : PseudoDist) :
    (∑' n : ℕ, ∑' i : ℕ, d.ennreal i * (f i).ennreal n) ≤ 1 := by
  rw [tsum_comm]
  calc (∑' i : ℕ, ∑' n : ℕ, d.ennreal i * (f i).ennreal n)
      = ∑' i : ℕ, d.ennreal i * ∑' n : ℕ, (f i).ennreal n := by
        congr 1; ext i; exact ENNReal.tsum_mul_left
    _ ≤ ∑' i : ℕ, d.ennreal i * 1 :=
        tsum_le_tsum (fun i ↦ mul_le_mul_right (f i).tsum_ennreal_le_one _)
    _ = ∑' i : ℕ, d.ennreal i := by simp
    _ ≤ 1 := d.tsum_ennreal_le_one

/-- Simple Kleisli extension $f^{\mathbf{K}} : \mathcal{D}(\mathbb{N}) \to \mathcal{D}(\mathbb{N})$
of a function $f : \mathbb{N} \to \mathcal{D}(\mathbb{N})$. -/
noncomputable def kleisliSimple (f : ℕ → PseudoDist) (d : PseudoDist) : PseudoDist :=
  PseudoDist.ofENNReal (fun n ↦ ∑' i : ℕ, d.ennreal i * (f i).ennreal n)
    (tsum_kleisliSimple_ennreal_le_one f d)

@[simp] theorem kleisliSimple_apply (f : ℕ → PseudoDist) (d : PseudoDist) (n : ℕ) :
    kleisliSimple f d n = ∑' i : ℕ, d i * f i n := by
  simp only [kleisliSimple, PseudoDist.ofENNReal_apply]
  rw [ENNReal.tsum_toReal_eq (fun i ↦ ENNReal.mul_ne_top (d.ennreal_ne_top i)
    ((f i).ennreal_ne_top n))]
  congr 1
  ext i
  rw [ENNReal.toReal_mul, d.toReal_ennreal, (f i).toReal_ennreal]

@[simp] lemma kleisliSimple_dirac (f : ℕ → PseudoDist) (m : ℕ) :
    kleisliSimple f (PseudoDist.dirac m) = f m := by
  ext n
  simp

@[simp] lemma kleisliSimple_zero (f : ℕ → PseudoDist) :
    kleisliSimple f PseudoDist.zero = PseudoDist.zero := by
  ext n
  simp

/-- Polymorphic coordinate Kleisli extension of $f : \alpha \to \mathbb{N} \to \beta \to
\mathcal{D}(\mathbb{N})$ along the middle coordinate. -/
noncomputable def kleisliAt {α β : Type*} (f : α → ℕ → β → PseudoDist)
    (a : α) (d : PseudoDist) (b : β) : PseudoDist :=
  kleisliSimple (fun j ↦ f a j b) d

@[simp] theorem kleisliAt_apply {α β : Type*} (f : α → ℕ → β → PseudoDist)
    (a : α) (d : PseudoDist) (b : β) (n : ℕ) :
    kleisliAt f a d b n = ∑' j : ℕ, d j * f a j b n :=
  kleisliSimple_apply _ d n

/-- $i$-th Kleisli extension $f^{\mathbf{K}}_i$ of a $(k + 1)$-ary random function `f`, inserting
samples from `d : PseudoDist` at coordinate `i : Fin (k + 1)` of `xs : List.Vector ℕ k`. -/
noncomputable def kleisliCoord {k : ℕ} (i : Fin (k + 1)) (f : RandomFunction (k + 1))
    (xs : List.Vector ℕ k) (d : PseudoDist) : PseudoDist :=
  kleisliSimple (fun j ↦ f (xs.insertIdx j i)) d

@[simp] theorem kleisliCoord_apply {k : ℕ} (i : Fin (k + 1)) (f : RandomFunction (k + 1))
    (xs : List.Vector ℕ k) (d : PseudoDist) (n : ℕ) :
    kleisliCoord i f xs d n = ∑' j : ℕ, d j * f (xs.insertIdx j i) n :=
  kleisliSimple_apply _ d n

/-- Kleisli extension along the last coordinate of a $(k + 1)$-ary random function `g`. -/
noncomputable def kleisliLast {k : ℕ} (g : RandomFunction (k + 1))
    (xs : List.Vector ℕ k) (d : PseudoDist) : PseudoDist :=
  kleisliCoord (Fin.last k) g xs d

lemma kleisliLast_def {k : ℕ} (g : RandomFunction (k + 1))
    (xs : List.Vector ℕ k) (d : PseudoDist) :
    kleisliLast g xs d = kleisliCoord (Fin.last k) g xs d := by rfl

@[simp] theorem kleisliLast_apply {k : ℕ} (g : RandomFunction (k + 1))
    (xs : List.Vector ℕ k) (d : PseudoDist) (n : ℕ) :
    kleisliLast g xs d n = ∑' j : ℕ, d j * g (vecSnoc xs j) n := by
  simp [kleisliLast, insertIdx_last_eq_vecSnoc]

/-- Coordinate-replacement $i$-th Kleisli extension replacing entry `i : Fin k` of `xs` by samples
from `d : PseudoDist`. -/
noncomputable def kleisliIth {k : ℕ} (i : Fin k) (f : RandomFunction k)
    (xs : List.Vector ℕ k) (d : PseudoDist) : PseudoDist :=
  kleisliSimple (fun j ↦ f (xs.set i j)) d

@[simp] theorem kleisliIth_apply {k : ℕ} (i : Fin k) (f : RandomFunction k)
    (xs : List.Vector ℕ k) (d : PseudoDist) (n : ℕ) :
    kleisliIth i f xs d n = ∑' j : ℕ, d j * f (xs.set i j) n :=
  kleisliSimple_apply _ d n

private def vectorConsEquiv (α : Type*) (k : ℕ) :
    (α × List.Vector α k) ≃ List.Vector α (k + 1) where
  toFun p := p.1 ::ᵥ p.2
  invFun v := (v.head, v.tail)
  left_inv p := by simp
  right_inv v := List.Vector.cons_head_tail v

private lemma tsum_vector_prod_ennreal :
    ∀ {k : ℕ} (ds : List.Vector PseudoDist k),
      (∑' is : List.Vector ℕ k, ∏ j : Fin k, (ds.get j).ennreal (is.get j)) =
        ∏ j : Fin k, ∑' m : ℕ, (ds.get j).ennreal m
  | 0, ds => by
    rw [tsum_eq_single List.Vector.nil (fun v hv ↦ False.elim (hv (Subsingleton.elim v _)))]
    simp
  | k + 1, ds => by
    let tl : List.Vector PseudoDist k := List.Vector.ofFn fun j ↦ ds.get j.succ
    have htl : ∀ j : Fin k, ds.get j.succ = tl.get j := fun j ↦
      (List.Vector.get_ofFn (fun i : Fin k ↦ ds.get i.succ) j).symm
    rw [← (vectorConsEquiv ℕ k).tsum_eq]
    simp only [vectorConsEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
      List.Vector.get_cons_succ, List.Vector.get_zero, List.Vector.head_cons]
    simp_rw [htl]
    rw [tsum_prod']
    calc (∑' (m : ℕ) (tail : List.Vector ℕ k),
            ds.head.ennreal m * ∏ x : Fin k, (tl.get x).ennreal (tail.get x))
        = ∑' m : ℕ, ds.head.ennreal m *
            ∑' tail : List.Vector ℕ k, ∏ x : Fin k, (tl.get x).ennreal (tail.get x) := by
          congr 1; ext m; exact ENNReal.tsum_mul_left
      _ = ∑' m : ℕ, ds.head.ennreal m * ∏ x : Fin k, ∑' n : ℕ, (tl.get x).ennreal n := by
          congr 1; ext m; rw [tsum_vector_prod_ennreal tl]
      _ = (∑' m : ℕ, ds.head.ennreal m) * ∏ x : Fin k, ∑' n : ℕ, (tl.get x).ennreal n :=
          ENNReal.tsum_mul_right

private lemma tsum_kleisliTotal_ennreal_le_one {k : ℕ} (f : RandomFunction k)
    (ds : List.Vector PseudoDist k) :
    (∑' n : ℕ, ∑' is : List.Vector ℕ k,
      (f is).ennreal n * ∏ j : Fin k, (ds.get j).ennreal (is.get j)) ≤ 1 := by
  rw [tsum_comm]
  calc (∑' is : List.Vector ℕ k, ∑' n : ℕ,
        (f is).ennreal n * ∏ j : Fin k, (ds.get j).ennreal (is.get j))
      = ∑' is : List.Vector ℕ k,
          (∑' n : ℕ, (f is).ennreal n) * ∏ j : Fin k, (ds.get j).ennreal (is.get j) := by
        congr 1; ext is; exact ENNReal.tsum_mul_right
    _ ≤ ∑' is : List.Vector ℕ k, 1 * ∏ j : Fin k, (ds.get j).ennreal (is.get j) :=
        tsum_le_tsum (fun is ↦ mul_le_mul_left (f is).tsum_ennreal_le_one _)
    _ = ∏ j : Fin k, ∑' m : ℕ, (ds.get j).ennreal m := by
        simp_rw [one_mul]
        exact tsum_vector_prod_ennreal ds
    _ ≤ 1 := Finset.prod_le_one fun j _ ↦ (ds.get j).tsum_ennreal_le_one

/-- Total $k$-ary Kleisli extension
$f^{\mathbf{K}} : \mathcal{D}(\mathbb{N})^k \to \mathcal{D}(\mathbb{N})$ of `f`. -/
noncomputable def kleisliTotal {k : ℕ} (f : RandomFunction k)
    (ds : List.Vector PseudoDist k) : PseudoDist :=
  PseudoDist.ofENNReal
    (fun n ↦ ∑' is : List.Vector ℕ k,
      (f is).ennreal n * ∏ j : Fin k, (ds.get j).ennreal (is.get j))
    (tsum_kleisliTotal_ennreal_le_one f ds)

@[simp] theorem kleisliTotal_apply {k : ℕ} (f : RandomFunction k)
    (ds : List.Vector PseudoDist k) (n : ℕ) :
    kleisliTotal f ds n = ∑' is : List.Vector ℕ k, f is n * ∏ j : Fin k, (ds.get j) (is.get j) := by
  simp only [kleisliTotal, PseudoDist.ofENNReal_apply]
  have hne : ∀ is : List.Vector ℕ k,
      (f is).ennreal n * (∏ j : Fin k, (ds.get j).ennreal (is.get j)) ≠ ⊤ := fun is ↦
    ENNReal.mul_ne_top ((f is).ennreal_ne_top n)
      (ENNReal.prod_ne_top fun j _ ↦ (ds.get j).ennreal_ne_top (is.get j))
  rw [ENNReal.tsum_toReal_eq hne]
  congr 1
  ext is
  rw [ENNReal.toReal_mul, (f is).toReal_ennreal, ENNReal.toReal_prod]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ (ds.get j).toReal_ennreal (is.get j)

@[simp] lemma kleisliTotal_nil (f : RandomFunction 0) (ds : List.Vector PseudoDist 0) :
    kleisliTotal f ds = f List.Vector.nil := by
  ext n
  rw [kleisliTotal_apply,
    tsum_eq_single List.Vector.nil (fun v hv ↦ False.elim (hv (Subsingleton.elim v _)))]
  simp

private lemma prod_dirac_eq_ite {k : ℕ} (vs is : List.Vector ℕ k) :
    (∏ j : Fin k, PseudoDist.dirac (vs.get j) (is.get j)) = if is = vs then 1 else 0 := by
  by_cases h : is = vs
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ j : Fin k, is.get j ≠ vs.get j := by
      by_contra hall
      push Not at hall
      exact h (List.Vector.ext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

@[simp] lemma kleisliTotal_map_dirac {k : ℕ} (f : RandomFunction k) (vs : List.Vector ℕ k) :
    kleisliTotal f (vs.map PseudoDist.dirac) = f vs := by
  ext n
  rw [kleisliTotal_apply]
  simp_rw [List.Vector.get_map, prod_dirac_eq_ite vs, mul_ite, mul_one, mul_zero, tsum_ite_eq]

end Kleisli

section ClassPR

/-- Probabilistic zero function $z : \mathbb{N} \to \mathcal{D}(\mathbb{N})$ assigning mass `1` to
`0`. -/
noncomputable def prZero : RandomFunction 1 := fun _ ↦ PseudoDist.dirac 0

lemma prZero_def : prZero = fun _ ↦ PseudoDist.dirac 0 := by rfl

@[simp] theorem prZero_apply (xs : List.Vector ℕ 1) (y : ℕ) :
    prZero xs y = if y = 0 then 1 else 0 := by rfl

/-- Probabilistic successor function $s : \mathbb{N} \to \mathcal{D}(\mathbb{N})$ assigning mass `1`
to `xs.head + 1`. -/
noncomputable def prSucc : RandomFunction 1 := fun xs ↦ PseudoDist.dirac (xs.head + 1)

lemma prSucc_def : prSucc = fun xs ↦ PseudoDist.dirac (xs.head + 1) := by rfl

@[simp] theorem prSucc_apply (xs : List.Vector ℕ 1) (y : ℕ) :
    prSucc xs y = if y = xs.head + 1 then 1 else 0 := by rfl

/-- Probabilistic projection $\pi_i^n : \mathbb{N}^n \to \mathcal{D}(\mathbb{N})$ assigning mass
`1` to coordinate `xs.get i`. -/
noncomputable def prProj {n : ℕ} (i : Fin n) : RandomFunction n :=
  fun xs ↦ PseudoDist.dirac (xs.get i)

lemma prProj_def {n : ℕ} (i : Fin n) : prProj i = fun xs ↦ PseudoDist.dirac (xs.get i) := by rfl

@[simp] theorem prProj_apply {n : ℕ} (i : Fin n) (xs : List.Vector ℕ n) (y : ℕ) :
    prProj i xs y = if y = xs.get i then 1 else 0 := by rfl

/-- Fair-coin basic random function $r : \mathbb{N} \to \mathcal{D}(\mathbb{N})$ assigning mass
`1 / 2` to `xs.head` and mass `1 / 2` to `xs.head + 1`. -/
noncomputable def prFairCoin : RandomFunction 1 :=
  fun xs ↦
    { toFun := fun y ↦
        (if y = xs.head then (1 / 2 : ℝ) else 0) + (if y = xs.head + 1 then (1 / 2 : ℝ) else 0)
      isSubProb := by
        have hs₁ : Summable (fun y : ℕ ↦ if y = xs.head then (1 / 2 : ℝ) else 0) :=
          summable_of_ne_finset_zero (s := {xs.head}) fun y hy ↦ by
            simp [Finset.mem_singleton.not.mp hy]
        have hs₂ : Summable (fun y : ℕ ↦ if y = xs.head + 1 then (1 / 2 : ℝ) else 0) :=
          summable_of_ne_finset_zero (s := {xs.head + 1}) fun y hy ↦ by
            simp [Finset.mem_singleton.not.mp hy]
        refine ⟨fun y ↦ by dsimp only; split_ifs <;> norm_num, hs₁.add hs₂, ?_⟩
        rw [hs₁.tsum_add hs₂, tsum_ite_eq, tsum_ite_eq]; norm_num }

@[simp] theorem prFairCoin_apply (xs : List.Vector ℕ 1) (y : ℕ) :
    prFairCoin xs y =
      (if y = xs.head then (1 / 2 : ℝ) else 0) +
        (if y = xs.head + 1 then (1 / 2 : ℝ) else 0) := by rfl

lemma prFairCoin_eq_ite (xs : List.Vector ℕ 1) (y : ℕ) :
    prFairCoin xs y =
      if y = xs.head then (1 / 2 : ℝ) else if y = xs.head + 1 then (1 / 2 : ℝ) else 0 := by
  rw [prFairCoin_apply]; split_ifs with h₁ h₂ <;> [omega; ring; ring; ring]

/-- Monadic composition $f \odot (g_1, \dots, g_n)$ of an $n$-ary random function `f` with $k$-ary
random functions `gs : Fin n → RandomFunction k`. -/
noncomputable def prComp {n k : ℕ} (f : RandomFunction n)
    (gs : Fin n → RandomFunction k) : RandomFunction k :=
  fun xs ↦ kleisliTotal f (List.Vector.ofFn fun j ↦ gs j xs)

lemma prComp_def {n k : ℕ} (f : RandomFunction n) (gs : Fin n → RandomFunction k) :
    prComp f gs = fun xs ↦ kleisliTotal f (List.Vector.ofFn fun j ↦ gs j xs) := by rfl

@[simp] theorem prComp_apply {n k : ℕ} (f : RandomFunction n)
    (gs : Fin n → RandomFunction k) (xs : List.Vector ℕ k) (y : ℕ) :
    prComp f gs xs y =
      ∑' is : List.Vector ℕ n, f is y * ∏ j : Fin n, gs j xs (is.get j) := by
  simp [prComp]

private noncomputable def prPrecAux {k : ℕ} (f : RandomFunction k)
    (g : RandomFunction (k + 2)) (xs : List.Vector ℕ k) : ℕ → PseudoDist
  | 0 => f xs
  | y + 1 => kleisliCoord (Fin.last (k + 1)) g (vecSnoc xs y) (prPrecAux f g xs y)

/-- Probabilistic primitive recursion producing a $(k + 1)$-ary random function from base
`f : RandomFunction k` and step `g : RandomFunction (k + 2)` on the last argument. -/
noncomputable def prPrec {k : ℕ} (f : RandomFunction k)
    (g : RandomFunction (k + 2)) : RandomFunction (k + 1) :=
  fun v ↦ prPrecAux f g (vecInit v) v.last

@[simp] theorem prPrec_vecSnoc_zero {k : ℕ} (f : RandomFunction k)
    (g : RandomFunction (k + 2)) (xs : List.Vector ℕ k) :
    prPrec f g (vecSnoc xs 0) = f xs := by simp [prPrec, prPrecAux]

theorem prPrec_vecSnoc_succ_eq {k : ℕ} (f : RandomFunction k)
    (g : RandomFunction (k + 2)) (xs : List.Vector ℕ k) (y : ℕ) :
    prPrec f g (vecSnoc xs (y + 1)) =
      kleisliCoord (Fin.last (k + 1)) g (vecSnoc xs y) (prPrec f g (vecSnoc xs y)) := by
  simp [prPrec, prPrecAux]

@[simp] theorem prPrec_vecSnoc_succ {k : ℕ} (f : RandomFunction k)
    (g : RandomFunction (k + 2)) (xs : List.Vector ℕ k) (y n : ℕ) :
    prPrec f g (vecSnoc xs (y + 1)) n =
      ∑' j : ℕ, prPrec f g (vecSnoc xs y) j * g (vecSnoc (vecSnoc xs y) j) n := by
  rw [prPrec_vecSnoc_succ_eq]; simp [insertIdx_last_eq_vecSnoc]

private lemma isSubProbWeightSeq_prMin {k : ℕ} (f : RandomFunction (k + 1))
    (xs : List.Vector ℕ k) :
    ProbabilityTheory.IsSubProbWeightSeq
      (fun y ↦ f (vecSnoc xs y) 0 * ∏ z ∈ Finset.range y, ∑' m : ℕ, f (vecSnoc xs z) (m + 1)) := by
  let a : ℕ → ℝ := fun z ↦ f (vecSnoc xs z) 0
  let b : ℕ → ℝ := fun z ↦ ∑' m : ℕ, f (vecSnoc xs z) (m + 1)
  have ha : ∀ z, 0 ≤ a z := fun z ↦ (f (vecSnoc xs z)).nonneg 0
  have hb : ∀ z, 0 ≤ b z := fun z ↦ tsum_nonneg fun m ↦ (f (vecSnoc xs z)).nonneg (m + 1)
  have hab : ∀ z, a z + b z ≤ 1 := fun z ↦ by
    dsimp only [a, b]; rw [(f (vecSnoc xs z)).add_tsum_succ]; exact (f (vecSnoc xs z)).tsum_le_one
  have hc_nonneg : ∀ y, 0 ≤ a y * ∏ z ∈ Finset.range y, b z := fun y ↦
    mul_nonneg (ha y) (Finset.prod_nonneg fun z _ ↦ hb z)
  have htele : ∀ N : ℕ,
      (∑ y ∈ Finset.range N, a y * ∏ z ∈ Finset.range y, b z) ≤
        1 - ∏ z ∈ Finset.range N, b z := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hprod_nn : 0 ≤ ∏ z ∈ Finset.range N, b z := Finset.prod_nonneg fun z _ ↦ hb z
      have ha_le : a N * ∏ z ∈ Finset.range N, b z ≤
          (1 - b N) * ∏ z ∈ Finset.range N, b z :=
        mul_le_mul_of_nonneg_right (by linarith [hab N]) hprod_nn
      nlinarith
  have hsum_le : ∀ N : ℕ, (∑ y ∈ Finset.range N, a y * ∏ z ∈ Finset.range y, b z) ≤ 1 := fun N ↦
    (htele N).trans (sub_le_self 1 (Finset.prod_nonneg fun z _ ↦ hb z))
  have hsumm : Summable (fun y ↦ a y * ∏ z ∈ Finset.range y, b z) :=
    summable_of_sum_range_le hc_nonneg hsum_le
  exact ⟨hc_nonneg, hsumm, le_of_tendsto' hsumm.hasSum.tendsto_sum_nat hsum_le⟩

/-- Probabilistic minimization $\mu f : \mathbb{N}^k \to \mathcal{D}(\mathbb{N})$ of a $(k + 1)$-ary
random function `f`. -/
noncomputable def prMin {k : ℕ} (f : RandomFunction (k + 1)) : RandomFunction k :=
  fun xs ↦
    { toFun := fun y ↦
        f (vecSnoc xs y) 0 * ∏ z ∈ Finset.range y, ∑' m : ℕ, f (vecSnoc xs z) (m + 1)
      isSubProb := isSubProbWeightSeq_prMin f xs }

@[simp] theorem prMin_apply {k : ℕ} (f : RandomFunction (k + 1))
    (xs : List.Vector ℕ k) (y : ℕ) :
    prMin f xs y =
      f (vecSnoc xs y) 0 * ∏ z ∈ Finset.range y, ∑' m : ℕ, f (vecSnoc xs z) (m + 1) := by rfl

/-- Inductive predicate characterizing the class $\mathcal{PR}$ of probabilistic recursive
functions. -/
inductive InPR : ∀ {k : ℕ}, RandomFunction k → Prop
  | zero : InPR prZero
  | succ : InPR prSucc
  | proj {n : ℕ} (i : Fin n) : InPR (prProj i)
  | fairCoin : InPR prFairCoin
  | comp {n k : ℕ} {f : RandomFunction n} {gs : Fin n → RandomFunction k} :
      InPR f → (∀ j, InPR (gs j)) → InPR (prComp f gs)
  | prec {k : ℕ} {f : RandomFunction k} {g : RandomFunction (k + 2)} :
      InPR f → InPR g → InPR (prPrec f g)
  | min {k : ℕ} {f : RandomFunction (k + 1)} :
      InPR f → InPR (prMin f)

/-- Extensional invariance of membership in `InPR`. -/
lemma InPR.of_eq {k : ℕ} {f g : RandomFunction k} (hf : InPR f)
    (h : ∀ xs y, f xs y = g xs y) : InPR g := by
  have hfg : f = g := funext fun xs ↦ PseudoDist.ext (h xs)
  exact hfg ▸ hf

/-- Composing a $(k + 1)$-ary random function `F` with `(prProj 0, …, prProj (k - 1), G)`
marginalizes `z` against `G xs z`. -/
theorem prComp_snoc_proj_apply {k : ℕ} (F : RandomFunction (k + 1)) (G : RandomFunction k)
    (xs : List.Vector ℕ k) (y : ℕ) :
    prComp F (Fin.snoc (α := fun _ ↦ RandomFunction k) (fun j : Fin k ↦ prProj j) G) xs y =
      ∑' z : ℕ, G xs z * F (vecSnoc xs z) y := by
  rw [prComp_apply, ← (vecSnocEquiv ℕ k).tsum_eq]
  have hterm : ∀ p : List.Vector ℕ k × ℕ,
      F (vecSnoc p.1 p.2) y *
          (∏ j : Fin (k + 1),
            Fin.snoc (α := fun _ ↦ RandomFunction k) (fun j : Fin k ↦ prProj j) G j xs
              ((vecSnoc p.1 p.2).get j)) =
        if p.1 = xs then G xs p.2 * F (vecSnoc xs p.2) y else 0 := by
    rintro ⟨ws, z⟩
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, get_vecSnoc_castSucc, get_vecSnoc_last]
    have hdirac : (∏ j : Fin k, prProj j xs (ws.get j)) = if ws = xs then 1 else 0 :=
      prod_dirac_eq_ite xs ws
    rw [hdirac]
    split_ifs with hwx <;> [subst hwx; skip] <;> ring
  simp_rw [vecSnocEquiv, Equiv.coe_fn_mk, hterm]
  have hsumm_z : Summable (fun z : ℕ ↦ G xs z * F (vecSnoc xs z) y) := by
    refine Summable.of_nonneg_of_le (fun z ↦ mul_nonneg ((G xs).nonneg z)
      ((F (vecSnoc xs z)).nonneg y)) (fun z ↦ ?_) (G xs).summable
    exact mul_le_of_le_one_right ((G xs).nonneg z) ((F (vecSnoc xs z)).le_one y)
  have hhasSum : HasSum (fun p : List.Vector ℕ k × ℕ ↦
      if p.1 = xs then G xs p.2 * F (vecSnoc xs p.2) y else 0)
      (∑' z : ℕ, G xs z * F (vecSnoc xs z) y) := by
    have hemb : Function.Injective (fun z : ℕ ↦ (xs, z)) := fun _ _ h ↦ (Prod.mk.inj h).2
    refine (Function.Injective.hasSum_iff hemb ?_).mp
      (hsumm_z.hasSum.congr_fun fun z ↦ by simp)
    rintro ⟨ws, z⟩ hnot
    have hne : ws ≠ xs := fun h ↦ hnot ⟨z, Prod.ext h.symm rfl⟩
    simp [hne]
  exact hhasSum.tsum_eq

/-- Closure of `InPR` under `prComp` with `(prProj 0, …, prProj (k - 1), G)`. -/
lemma InPR.comp_snoc_proj {k : ℕ} {F : RandomFunction (k + 1)} {G : RandomFunction k}
    (hF : InPR F) (hG : InPR G) :
    InPR (prComp F (Fin.snoc (α := fun _ ↦ RandomFunction k) (fun j : Fin k ↦ prProj j) G)) :=
  .comp hF fun j ↦ Fin.lastCases (by simpa using hG) (fun i ↦ by simpa using InPR.proj i) j

end ClassPR

section DeterministicAndGeometric

/-- Embed a total deterministic function `f : List.Vector ℕ k → ℕ` as a point-mass random
function. -/
noncomputable def detToRandom {k : ℕ} (f : List.Vector ℕ k → ℕ) : RandomFunction k :=
  fun xs ↦ PseudoDist.dirac (f xs)

lemma detToRandom_def {k : ℕ} (f : List.Vector ℕ k → ℕ) :
    detToRandom f = fun xs ↦ PseudoDist.dirac (f xs) := by rfl

@[simp] theorem detToRandom_apply {k : ℕ} (f : List.Vector ℕ k → ℕ)
    (xs : List.Vector ℕ k) (y : ℕ) :
    detToRandom f xs y = if y = f xs then 1 else 0 := by rfl

lemma prComp_detToRandom_right {n k : ℕ} (f : RandomFunction n)
    (gs : Fin n → List.Vector ℕ k → ℕ) (xs : List.Vector ℕ k) :
    prComp f (fun j ↦ detToRandom (gs j)) xs = f (List.Vector.ofFn fun j ↦ gs j xs) := by
  have hmap : (List.Vector.ofFn fun j ↦ detToRandom (gs j) xs) =
      (List.Vector.ofFn fun j ↦ gs j xs).map PseudoDist.dirac := by ext j; simp [detToRandom]
  rw [prComp, hmap, kleisliTotal_map_dirac]

lemma InPR.reindex {n k : ℕ} {f : RandomFunction n} (hf : InPR f) (σ : Fin n → Fin k) :
    InPR (fun xs ↦ f (List.Vector.ofFn fun j ↦ xs.get (σ j))) := by
  refine (InPR.comp hf (fun j ↦ InPR.proj (σ j))).of_eq fun xs y ↦ ?_
  have hproj : (fun j ↦ prProj (σ j)) =
      (fun j ↦ detToRandom fun v : List.Vector ℕ k ↦ v.get (σ j)) := rfl
  rw [hproj, prComp_detToRandom_right]

/-- Every total primitive recursive function (`Nat.Primrec'`) embeds into `InPR` via
`detToRandom`. -/
theorem inPR_of_natPrimrec' {k : ℕ} {f : List.Vector ℕ k → ℕ} (hf : Nat.Primrec' f) :
    InPR (detToRandom f) := by
  induction hf with
  | zero =>
    refine (InPR.min InPR.zero).of_eq fun xs y ↦ ?_
    rcases y with _ | y
    · simp
    · rw [prMin_apply]
      have hprod : (∏ z ∈ Finset.range (y + 1), ∑' m : ℕ, prZero (vecSnoc xs z) (m + 1)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.zero_lt_succ y)) (by simp)
      rw [hprod, mul_zero]; simp
  | succ => exact InPR.succ.of_eq fun _ _ ↦ rfl
  | get i => exact (InPR.proj i).of_eq fun _ _ ↦ rfl
  | comp gs _ _ ihf ihgs =>
    exact (InPR.comp ihf ihgs).of_eq fun xs _ ↦ by rw [prComp_detToRandom_right]; rfl
  | @prec n f0 g0 _ _ ihf ihg =>
    let σg : Fin (n + 2) → Fin (n + 2) :=
      Fin.cases (Fin.last n).castSucc
        (Fin.cases (Fin.last (n + 1)) (fun i : Fin n ↦ i.castSucc.castSucc))
    let gRearr : List.Vector ℕ (n + 2) → ℕ :=
      fun w ↦ g0 (List.Vector.ofFn fun j ↦ w.get (σg j))
    have ihgRearr : InPR (detToRandom gRearr) := ihg.reindex σg
    have hrec_eq : ∀ (xs : List.Vector ℕ n) (z : ℕ),
        prPrec (detToRandom f0) (detToRandom gRearr) (vecSnoc xs z) =
          PseudoDist.dirac (z.rec (f0 xs) fun y IH ↦ g0 (y ::ᵥ IH ::ᵥ xs)) := by
      intro xs z
      induction z with
      | zero => simp [detToRandom]
      | succ z ih =>
        rw [prPrec_vecSnoc_succ_eq, ih, kleisliCoord, kleisliSimple_dirac,
          insertIdx_last_eq_vecSnoc]
        simp only [detToRandom, gRearr]; congr 1; congr 1; ext j
        refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun i ↦ ?_) j') j
        · simp [σg]
        · rw [List.Vector.get_ofFn]; dsimp only [σg]
          rw [Fin.cases_succ, Fin.cases_zero, get_vecSnoc_last, List.Vector.get_cons_succ,
            List.Vector.get_cons_zero]
        · simp [σg]
    let σv : Fin (n + 1) → Fin (n + 1) := Fin.lastCases 0 (fun i : Fin n ↦ i.succ)
    refine ((InPR.prec ihf ihgRearr).reindex σv).of_eq fun v y ↦ ?_
    have hv : (List.Vector.ofFn fun j ↦ v.get (σv j)) = vecSnoc v.tail v.head := by
      ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp [σv, List.Vector.get_zero]
      · simp [σv, List.Vector.get_tail_succ]
    rw [hv, hrec_eq]; rfl

/-- Embed a partial function `f : List.Vector ℕ k →. ℕ` as a random function assigning mass `1` to
the unique output when defined and `0` everywhere when undefined. -/
noncomputable def partToRandom {k : ℕ} (f : List.Vector ℕ k →. ℕ) : RandomFunction k :=
  fun xs ↦ by
    classical exact if h : (f xs).Dom then PseudoDist.dirac ((f xs).get h) else PseudoDist.zero

theorem partToRandom_eq_dirac_of_dom {k : ℕ} (f : List.Vector ℕ k →. ℕ)
    {xs : List.Vector ℕ k} (h : (f xs).Dom) :
    partToRandom f xs = PseudoDist.dirac ((f xs).get h) := by classical simp [partToRandom, h]

theorem partToRandom_eq_zero_of_not_dom {k : ℕ} (f : List.Vector ℕ k →. ℕ)
    {xs : List.Vector ℕ k} (h : ¬ (f xs).Dom) :
    partToRandom f xs = PseudoDist.zero := by classical simp [partToRandom, h]

theorem partToRandom_apply_of_mem {k : ℕ} {f : List.Vector ℕ k →. ℕ}
    {xs : List.Vector ℕ k} {y : ℕ} (hy : y ∈ f xs) :
    partToRandom f xs y = 1 := by
  have hdom : (f xs).Dom := Part.dom_iff_mem.mpr ⟨y, hy⟩
  rw [partToRandom_eq_dirac_of_dom f hdom, PseudoDist.dirac_apply]
  simp [(Part.get_eq_iff_mem hdom).mpr hy]

theorem partToRandom_apply_of_not_mem {k : ℕ} {f : List.Vector ℕ k →. ℕ}
    {xs : List.Vector ℕ k} {y : ℕ} (hy : y ∉ f xs) :
    partToRandom f xs y = 0 := by
  by_cases hdom : (f xs).Dom
  · have hne : y ≠ (f xs).get hdom := fun heq ↦ hy (heq ▸ Part.get_mem hdom)
    rw [partToRandom_eq_dirac_of_dom f hdom, PseudoDist.dirac_apply]; simp [hne]
  · rw [partToRandom_eq_zero_of_not_dom f hdom, PseudoDist.zero_apply]

/-- Pointwise evaluation formula for `partToRandom` (`1` if `y ∈ f xs`, else `0`). -/
theorem partToRandom_apply {k : ℕ} (f : List.Vector ℕ k →. ℕ)
    (xs : List.Vector ℕ k) (y : ℕ) :
    partToRandom f xs y = by classical exact if y ∈ f xs then 1 else 0 := by
  classical
  by_cases hy : y ∈ f xs
  · simp [hy, partToRandom_apply_of_mem hy]
  · simp [hy, partToRandom_apply_of_not_mem hy]

@[simp] lemma partToRandom_coe {k : ℕ} (f : List.Vector ℕ k → ℕ) :
    partToRandom (f : List.Vector ℕ k →. ℕ) = detToRandom f := by
  ext xs y
  by_cases hy : y = f xs
  · subst hy
    exact partToRandom_apply_of_mem (by simp) |>.trans (by simp)
  · exact partToRandom_apply_of_not_mem (by simp [hy]) |>.trans (by simp [hy])

private lemma mem_vector_mOfFn_iff :
    ∀ {n : ℕ} (g : Fin n → Part ℕ) (is : List.Vector ℕ n),
      is ∈ List.Vector.mOfFn g ↔ ∀ j : Fin n, is.get j ∈ g j
  | 0, g, is => by
    rw [is.eq_nil]
    simp [List.Vector.mOfFn, pure]
  | n + 1, g, is => by
    simp only [List.Vector.mOfFn, pure, Bind.bind, Part.mem_bind_iff,
      Part.mem_some_iff, mem_vector_mOfFn_iff (fun j : Fin n ↦ g j.succ), Fin.forall_fin_succ]
    refine ⟨fun ⟨a, ha, tl, htl, his⟩ ↦ ?_, fun ⟨h0, htl⟩ ↦ ?_⟩
    · subst his
      simp [ha, htl]
    · refine ⟨is.head, ?_, is.tail, fun j ↦ ?_, (List.Vector.cons_head_tail is).symm⟩
      · simpa [List.Vector.get_zero] using h0
      · simpa [List.Vector.get_tail_succ] using htl j

/-- Every deterministic partial recursive function (`Nat.Partrec'`) embeds into `InPR` via
`partToRandom`. -/
theorem inPR_of_natPartrec' {k : ℕ} {f : List.Vector ℕ k →. ℕ} (hf : Nat.Partrec' f) :
    InPR (partToRandom f) := by
  induction hf with
  | prim hp =>
    rw [partToRandom_coe]
    exact inPR_of_natPrimrec' hp
  | @comp m n f0 gs _ _ ihf ihgs =>
    let compFun : List.Vector ℕ m →. ℕ :=
      fun v ↦ (List.Vector.mOfFn fun j ↦ gs j v) >>= f0
    refine (InPR.comp ihf ihgs).of_eq fun xs y ↦ ?_
    let o : Part (List.Vector ℕ n) := List.Vector.mOfFn fun j ↦ (gs j : List.Vector ℕ m → Part ℕ) xs
    let f0' : List.Vector ℕ n → Part ℕ := f0
    by_cases hdom : ∀ j : Fin n, (gs j xs).Dom
    · let is₀ : List.Vector ℕ n := List.Vector.ofFn fun j ↦ (gs j xs).get (hdom j)
      have hvec : (List.Vector.ofFn fun j ↦ partToRandom (gs j) xs) =
          is₀.map PseudoDist.dirac := by
        ext j
        simp [is₀, partToRandom_eq_dirac_of_dom (gs j) (hdom j)]
      have hm : is₀ ∈ o := by
        rw [mem_vector_mOfFn_iff]
        intro j
        simp [is₀]
      have hbind : (compFun xs : Part ℕ) = f0' is₀ := by
        refine Part.ext fun z ↦ ?_
        change z ∈ Part.bind o f0' ↔ z ∈ f0' is₀
        rw [Part.mem_bind_iff]
        refine ⟨fun ⟨w, hw, hz⟩ ↦ ?_, fun hz ↦ ⟨is₀, hm, hz⟩⟩
        have hweq : w = is₀ := Part.mem_unique hw hm
        exact hweq ▸ hz
      rw [prComp, hvec, kleisliTotal_map_dirac]
      by_cases hy : y ∈ f0 is₀
      · rw [partToRandom_apply_of_mem hy]
        have hy' : y ∈ compFun xs := hbind.symm ▸ hy
        exact (partToRandom_apply_of_mem (f := compFun) (xs := xs) hy').symm
      · rw [partToRandom_apply_of_not_mem hy]
        have hy' : y ∉ compFun xs := hbind.symm ▸ hy
        exact (partToRandom_apply_of_not_mem (f := compFun) (xs := xs) hy').symm
    · push Not at hdom
      obtain ⟨j₀, hj₀⟩ := hdom
      have hnotmem : y ∉ compFun xs := by
        change y ∉ Part.bind o f0'
        rw [Part.mem_bind_iff]
        rintro ⟨is, his, _⟩
        rw [mem_vector_mOfFn_iff] at his
        exact hj₀ (Part.dom_iff_mem.mpr ⟨is.get j₀, his j₀⟩)
      rw [prComp_apply, partToRandom_apply_of_not_mem (f := compFun) (xs := xs) hnotmem]
      have hzero : ∀ is : List.Vector ℕ n,
          partToRandom f0 is y * (∏ j : Fin n, partToRandom (gs j) xs (is.get j)) = 0 := by
        intro is
        have hz : partToRandom (gs j₀) xs (is.get j₀) = 0 := by
          rw [partToRandom_eq_zero_of_not_dom (gs j₀) hj₀, PseudoDist.zero_apply]
        rw [Finset.prod_eq_zero (Finset.mem_univ j₀) hz, mul_zero]
      simp_rw [hzero, tsum_zero]
  | @rfind n f0 _ ih =>
    rw [partToRandom_coe] at ih
    let σ : Fin (n + 1) → Fin (n + 1) :=
      Fin.cases (Fin.last n) (fun i : Fin n ↦ i.castSucc)
    let F : RandomFunction (n + 1) :=
      fun w ↦ detToRandom f0 (List.Vector.ofFn fun j ↦ w.get (σ j))
    have hF_inPR : InPR F := ih.reindex σ
    have hF_snoc : ∀ (xs : List.Vector ℕ n) (z : ℕ),
        F (vecSnoc xs z) = PseudoDist.dirac (f0 (z ::ᵥ xs)) := by
      intro xs z
      dsimp only [F, detToRandom]
      congr 1
      congr 1
      ext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp [σ]
      · simp [σ]
    let rfindFun : List.Vector ℕ n →. ℕ :=
      fun v ↦ Nat.rfind fun z ↦ Part.some (decide (f0 (z ::ᵥ v) = 0))
    refine (InPR.min hF_inPR).of_eq fun xs y ↦ ?_
    rw [prMin_apply, hF_snoc]
    have htail : ∀ z : ℕ,
        (∑' m : ℕ, F (vecSnoc xs z) (m + 1)) = if f0 (z ::ᵥ xs) = 0 then 0 else 1 := by
      intro z
      rw [hF_snoc]
      rcases hfz : f0 (z ::ᵥ xs) with _ | k
      · simp
      · simp
    simp_rw [htail]
    let pred : ℕ →. Bool := fun z ↦ Part.some (decide (f0 (z ::ᵥ xs) = 0))
    by_cases hhit : f0 (y ::ᵥ xs) = 0 ∧ ∀ z < y, f0 (z ::ᵥ xs) ≠ 0
    · rcases hhit with ⟨hy0, hlt⟩
      have hmem : y ∈ Nat.rfind pred := by
        rw [Nat.mem_rfind]
        exact ⟨by simp [pred, hy0], fun {z} hz ↦ by simp [pred, hlt z hz]⟩
      rw [partToRandom_apply_of_mem (f := rfindFun) (xs := xs) hmem]
      have hprod : (∏ z ∈ Finset.range y, if f0 (z ::ᵥ xs) = 0 then (0 : ℝ) else 1) = 1 :=
        Finset.prod_eq_one fun z hz ↦ by simp [hlt z (Finset.mem_range.mp hz)]
      simp [hy0, hprod]
    · have hnotmem : y ∉ Nat.rfind pred := by
        rw [Nat.mem_rfind]
        rintro ⟨hy0, hlt⟩
        refine hhit ⟨by simpa [pred] using hy0, fun z hz ↦ ?_⟩
        simpa [pred] using hlt hz
      rw [partToRandom_apply_of_not_mem (f := rfindFun) (xs := xs) hnotmem]
      by_cases hy0 : f0 (y ::ᵥ xs) = 0
      · have hex : ∃ z < y, f0 (z ::ᵥ xs) = 0 := by
          by_contra hall
          push Not at hall
          exact hhit ⟨hy0, hall⟩
        obtain ⟨z, hzy, hz0⟩ := hex
        have hprod : (∏ w ∈ Finset.range y, if f0 (w ::ᵥ xs) = 0 then (0 : ℝ) else 1) = 0 :=
          Finset.prod_eq_zero (Finset.mem_range.mpr hzy) (by simp [hz0])
        simp [hprod]
      · simp [Ne.symm hy0]

/-- `0`-ary geometric random function assigning mass `(1 / 2) ^ (y + 1)` to `y : ℕ`, constructed
via `prMin` applied to `r(0)`. -/
noncomputable def prGeom0 : RandomFunction 0 :=
  prMin (prComp prFairCoin fun _ ↦ prZero)

@[simp] theorem prGeom0_apply (xs : List.Vector ℕ 0) (y : ℕ) :
    prGeom0 xs y = (1 / 2 : ℝ) ^ (y + 1) := by
  have hcoin : ∀ w : List.Vector ℕ 1,
      prComp prFairCoin (fun _ ↦ prZero) w = prFairCoin (0 ::ᵥ List.Vector.nil) := by
    intro w
    have hz : (fun _ : Fin 1 ↦ prZero) =
        (fun _ : Fin 1 ↦ detToRandom (fun _ : List.Vector ℕ 1 ↦ 0)) := rfl
    rw [hz, prComp_detToRandom_right]
    rfl
  rw [prGeom0, prMin_apply]
  simp_rw [hcoin]
  have h0 : prFairCoin (0 ::ᵥ List.Vector.nil) 0 = 1 / 2 := by
    simp
  have htail : (∑' m : ℕ, prFairCoin (0 ::ᵥ List.Vector.nil) (m + 1)) = 1 / 2 := by
    have heq : (fun m : ℕ ↦ prFairCoin (0 ::ᵥ List.Vector.nil) (m + 1)) =
        fun m : ℕ ↦ if m = 0 then (1 / 2 : ℝ) else 0 := by
      ext m
      rcases m with _ | m <;> simp
    rw [heq, tsum_ite_eq]
  rw [h0, htail, Finset.prod_const, Finset.card_range, pow_succ, mul_comm]

/-- `0`-ary geometric distribution `prGeom0` belongs to `InPR`. -/
theorem inPR_prGeom0 : InPR prGeom0 :=
  .min (.comp .fairCoin fun _ ↦ .zero)

/-- $k$-ary geometric random function ignoring its input and assigning mass `(1 / 2) ^ (y + 1)` to
`y : ℕ`. -/
noncomputable def prGeom {k : ℕ} : RandomFunction k :=
  prComp prGeom0 Fin.elim0

@[simp] theorem prGeom_apply {k : ℕ} (xs : List.Vector ℕ k) (y : ℕ) :
    prGeom xs y = (1 / 2 : ℝ) ^ (y + 1) := by
  rw [prGeom, prComp, kleisliTotal_nil, prGeom0_apply]

/-- Every $k$-ary geometric distribution `prGeom` belongs to `InPR`. -/
theorem inPR_prGeom {k : ℕ} : InPR (prGeom (k := k)) :=
  .comp inPR_prGeom0 fun j ↦ j.elim0

/-- Unary geometric random function assigning mass `(1 / 2) ^ (y + 1)` to `y : ℕ`. -/
noncomputable def prGeom1 : RandomFunction 1 :=
  prGeom

@[simp] theorem prGeom1_apply (xs : List.Vector ℕ 1) (y : ℕ) :
    prGeom1 xs y = (1 / 2 : ℝ) ^ (y + 1) :=
  prGeom_apply xs y

/-- Unary geometric distribution `prGeom1` belongs to `InPR`. -/
theorem inPR_prGeom1 : InPR prGeom1 :=
  inPR_prGeom

end DeterministicAndGeometric

section BernoulliAndDyadicTree

private def divRem (u v : ℕ) : ℕ → ℕ
  | 0 => u
  | i + 1 => (2 * divRem u v i) % v

private def divBit (u v i : ℕ) : ℕ := (2 * divRem u v i) / v

private lemma divRem_lt {u v : ℕ} (hu : u < v) : ∀ i : ℕ, divRem u v i < v
  | 0 => hu
  | _ + 1 => Nat.mod_lt _ (Nat.zero_lt_of_lt hu)

private lemma divBit_le_one {u v : ℕ} (hu : u < v) (i : ℕ) : divBit u v i ≤ 1 := by
  have hlt : 2 * divRem u v i < 2 * v := by linarith [divRem_lt hu i]
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt hu)).mpr hlt)

private lemma divBit_eq_zero_or_one {u v : ℕ} (hu : u < v) (i : ℕ) :
    divBit u v i = 0 ∨ divBit u v i = 1 := by
  have hle := divBit_le_one hu i; omega

private lemma sum_divBit_two_pow {u v : ℕ} (hv : 0 < v) (N : ℕ) :
    (∑ i ∈ Finset.range N, (divBit u v i : ℝ) * (1 / 2 : ℝ) ^ (i + 1)) =
      (u : ℝ) / (v : ℝ) - (divRem u v N : ℝ) / ((v : ℝ) * (2 : ℝ) ^ N) := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hv)
  induction N with
  | zero => simp [divRem]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep : (v : ℝ) * (divBit u v N : ℝ) + (divRem u v (N + 1) : ℝ) =
        2 * (divRem u v N : ℝ) := by
      exact_mod_cast Nat.div_add_mod (2 * divRem u v N) v
    have hpow_ne : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    rw [one_div_pow, pow_succ']
    field_simp [hv_ne, hpow_ne]
    linarith

private lemma hasSum_divBit_two_pow {u v : ℕ} (hu : u < v) :
    HasSum (fun i : ℕ ↦ (divBit u v i : ℝ) * (1 / 2 : ℝ) ^ (i + 1)) ((u : ℝ) / (v : ℝ)) := by
  have hv : 0 < v := Nat.zero_lt_of_lt hu
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i ↦ by positivity)]
  simp_rw [sum_divBit_two_pow hv]
  have hrem_zero : Tendsto (fun N : ℕ ↦ (divRem u v N : ℝ) / ((v : ℝ) * (2 : ℝ) ^ N))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun N ↦ by positivity) (fun N ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    have hle : (divRem u v N : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt (divRem_lt hu N))
    calc (divRem u v N : ℝ) / ((v : ℝ) * (2 : ℝ) ^ N)
        ≤ (v : ℝ) / ((v : ℝ) * (2 : ℝ) ^ N) := div_le_div_of_nonneg_right hle (by positivity)
      _ = (1 / 2 : ℝ) ^ N := by rw [one_div_pow]; field_simp [hv_pos.ne']
  simpa using tendsto_const_nhds.sub hrem_zero

private lemma tsum_geometric_half_succ : ∑' i : ℕ, (1 / 2 : ℝ) ^ (i + 1) = 1 := by
  have heq : (fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 1)) = fun i : ℕ ↦ (1 : ℝ) / 2 / 2 ^ i := by
    ext i; rw [one_div_pow, pow_succ']; ring
  rw [heq]; exact tsum_geometric_two' 1

private def bernoulliBit {k : ℕ} (num den : List.Vector ℕ k → ℕ)
    (w : List.Vector ℕ (k + 1)) : ℕ :=
  let u := num (vecInit w)
  let v := den (vecInit w)
  if u = 0 ∨ v = 0 then 1 else if v ≤ u then 0 else 1 - divBit u v w.last

private lemma primrec_pow2 : Primrec (fun n : ℕ ↦ 2 ^ n) := by
  refine (Primrec.nat_rec₁ 1 (Primrec.to₂ (Primrec.nat_mul.comp (.const 2) .snd))).of_eq fun n ↦ ?_
  induction n with
  | zero => simp
  | succ n ih => dsimp only at ih ⊢; rw [ih, pow_succ']

private lemma primrec_vecInit {k : ℕ} : Primrec (vecInit (α := ℕ) (k := k)) :=
  Primrec.vector_ofFn fun i ↦ Primrec.vector_get.comp .id (.const i.castSucc)

private lemma primrec_last {k : ℕ} : Primrec (List.Vector.last (α := ℕ) (n := k)) :=
  (Primrec.vector_get.comp .id (.const (Fin.last k))).of_eq fun v ↦ v.last_def.symm

private lemma primrec_vecSnoc {k : ℕ} : Primrec₂ (vecSnoc (α := ℕ) (k := k)) := by
  have hp : Primrec (fun p : List.Vector ℕ k × ℕ ↦ vecSnoc p.1 p.2) := by
    refine (Primrec.vector_ofFn (f := fun (i : Fin (k + 1)) (p : List.Vector ℕ k × ℕ) ↦
      (vecSnoc p.1 p.2).get i) fun i ↦ ?_).of_eq fun p ↦ List.Vector.ofFn_get _
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using Primrec.snd
    · simpa using Primrec.vector_get.comp .fst (.const j)
  exact hp.to₂

private lemma primrec_divBit : Primrec (fun p : (ℕ × ℕ) × ℕ ↦ divBit p.1.1 p.1.2 p.2) := by
  have hrem : Primrec (fun p : (ℕ × ℕ) × ℕ ↦ divRem p.1.1 p.1.2 p.2) := by
    refine (Primrec.nat_rec' .snd (Primrec.fst.comp .fst)
      ((Primrec.nat_mod.comp (Primrec.nat_mul.comp (.const 2) (Primrec.snd.comp .snd))
        (Primrec.snd.comp (Primrec.fst.comp .fst))).to₂)).of_eq ?_
    rintro ⟨⟨u, v⟩, i⟩
    induction i with
    | zero => rfl
    | succ i ih => dsimp only [divRem] at ih ⊢; rw [ih]
  exact Primrec.nat_div.comp (Primrec.nat_mul.comp (.const 2) hrem) (Primrec.snd.comp .fst)

private lemma natPrimrec'_bernoulliBit {k : ℕ} {num den : List.Vector ℕ k → ℕ}
    (hNum : Nat.Primrec' num) (hDen : Nat.Primrec' den) :
    Nat.Primrec' (bernoulliBit num den) := by
  apply Nat.Primrec'.of_prim
  have hu : Primrec (fun w : List.Vector ℕ (k + 1) ↦ num (vecInit w)) :=
    hNum.to_prim.comp primrec_vecInit
  have hv : Primrec (fun w : List.Vector ℕ (k + 1) ↦ den (vecInit w)) :=
    hDen.to_prim.comp primrec_vecInit
  have hbit : Primrec (fun w : List.Vector ℕ (k + 1) ↦
      divBit (num (vecInit w)) (den (vecInit w)) w.last) :=
    primrec_divBit.comp ((hu.pair hv).pair primrec_last)
  have hzero_cond : PrimrecPred (fun w : List.Vector ℕ (k + 1) ↦
      num (vecInit w) = 0 ∨ den (vecInit w) = 0) :=
    (Primrec.eq.comp hu (.const 0)).or (Primrec.eq.comp hv (.const 0))
  exact Primrec.ite hzero_cond (.const 1)
    (Primrec.ite (Primrec.nat_le.comp hv hu) (.const 0) (Primrec.nat_sub.comp (.const 1) hbit))

/-- Rational Bernoulli trial returning `0` with probability `min 1 (num xs / den xs)` (when
`den xs > 0`, and `0` when `den xs = 0`) and `1` with complementary probability `1 - …`. -/
noncomputable def prBernoulliRational {k : ℕ} (num den : List.Vector ℕ k → ℕ) :
    RandomFunction k :=
  prComp (detToRandom (bernoulliBit num den))
    (Fin.snoc (α := fun _ ↦ RandomFunction k) (fun j : Fin k ↦ prProj j) prGeom)

/-- When `num` and `den` are primitive recursive (`Nat.Primrec'`), `prBernoulliRational num den`
belongs to `InPR`. -/
theorem inPR_prBernoulliRational {k : ℕ} {num den : List.Vector ℕ k → ℕ}
    (hNum : Nat.Primrec' num) (hDen : Nat.Primrec' den) :
    InPR (prBernoulliRational num den) :=
  (inPR_of_natPrimrec' (natPrimrec'_bernoulliBit hNum hDen)).comp_snoc_proj inPR_prGeom

/-- Probability of outcome `0` under `prBernoulliRational num den`. -/
theorem prBernoulliRational_apply_zero {k : ℕ} (num den : List.Vector ℕ k → ℕ)
    (xs : List.Vector ℕ k) :
    prBernoulliRational num den xs 0 =
      if den xs = 0 then 0 else min 1 ((num xs : ℝ) / (den xs : ℝ)) := by
  rw [prBernoulliRational, prComp_snoc_proj_apply]
  simp_rw [prGeom_apply, detToRandom_apply]
  by_cases h0 : num xs = 0 ∨ den xs = 0
  · have hb : ∀ z : ℕ, bernoulliBit num den (vecSnoc xs z) = 1 := fun z ↦ by
      simp [bernoulliBit, h0]
    simp_rw [hb]
    rcases h0 with hu | hv <;> simp [*]
  · push Not at h0
    rcases h0 with ⟨hu_ne, hv_ne⟩
    have hv_pos : (0 : ℝ) < (den xs : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv_ne)
    by_cases hle : den xs ≤ num xs
    · have hb : ∀ z : ℕ, bernoulliBit num den (vecSnoc xs z) = 0 := fun z ↦ by
        simp [bernoulliBit, hu_ne, hv_ne, hle]
      have hge1 : (1 : ℝ) ≤ (num xs : ℝ) / (den xs : ℝ) :=
        (one_le_div hv_pos).mpr (Nat.cast_le.mpr hle)
      simp_rw [hb, ite_true, mul_one, tsum_geometric_half_succ]
      simp [hv_ne, min_eq_left hge1]
    · have hlt : num xs < den xs := Nat.lt_of_not_ge hle
      have hle1 : (num xs : ℝ) / (den xs : ℝ) ≤ 1 :=
        (div_le_one hv_pos).mpr (Nat.cast_le.mpr (Nat.le_of_lt hlt))
      have hterm : ∀ z : ℕ,
          (1 / 2 : ℝ) ^ (z + 1) * (if 0 = bernoulliBit num den (vecSnoc xs z) then 1 else 0) =
            (divBit (num xs) (den xs) z : ℝ) * (1 / 2 : ℝ) ^ (z + 1) := by
        intro z
        have hb : bernoulliBit num den (vecSnoc xs z) = 1 - divBit (num xs) (den xs) z := by
          simp [bernoulliBit, hu_ne, hv_ne, hle]
        rw [hb]
        rcases divBit_eq_zero_or_one hlt z with hz0 | hz1 <;> simp [*]
      simp_rw [hterm, (hasSum_divBit_two_pow hlt).tsum_eq]
      simp [hv_ne, min_eq_right hle1]

/-- Complementary tail mass `∑' m, prBernoulliRational num den xs (m + 1)` equals
`1 - prBernoulliRational num den xs 0`. -/
theorem tsum_succ_prBernoulliRational {k : ℕ} (num den : List.Vector ℕ k → ℕ)
    (xs : List.Vector ℕ k) :
    (∑' m : ℕ, prBernoulliRational num den xs (m + 1)) =
      1 - prBernoulliRational num den xs 0 := by
  have hb_le : ∀ z : ℕ, bernoulliBit num den (vecSnoc xs z) ≤ 1 := fun z ↦ by
    dsimp only [bernoulliBit]; rw [vecInit_vecSnoc, last_vecSnoc]; split_ifs <;> omega
  have htot : ∑' y : ℕ, prBernoulliRational num den xs y = 1 := by
    have hgt1 : ∀ m : ℕ, prBernoulliRational num den xs (m + 2) = 0 := fun m ↦ by
      rw [prBernoulliRational, prComp_snoc_proj_apply]
      have hz : ∀ z : ℕ,
          prGeom xs z * detToRandom (bernoulliBit num den) (vecSnoc xs z) (m + 2) = 0 := by
        intro z
        have hne : m + 2 ≠ bernoulliBit num den (vecSnoc xs z) := by have := hb_le z; omega
        simp [detToRandom_apply, hne]
      simp_rw [hz, tsum_zero]
    rw [← (prBernoulliRational num den xs).add_tsum_succ]
    have h1 : (∑' m : ℕ, prBernoulliRational num den xs (m + 1)) =
        prBernoulliRational num den xs 1 :=
      tsum_eq_single 0 fun m hm ↦ by
        rcases m with _ | m
        · exact False.elim (hm rfl)
        · exact hgt1 m
    rw [h1, prBernoulliRational, prComp_snoc_proj_apply, prComp_snoc_proj_apply]
    have hs0 : Summable (fun z : ℕ ↦
        prGeom xs z * detToRandom (bernoulliBit num den) (vecSnoc xs z) 0) :=
      Summable.of_nonneg_of_le
        (fun z ↦ mul_nonneg ((prGeom xs).nonneg z) ((detToRandom _ _).nonneg 0))
        (fun z ↦ mul_le_of_le_one_right ((prGeom xs).nonneg z) ((detToRandom _ _).le_one 0))
        (prGeom xs).summable
    have hs1 : Summable (fun z : ℕ ↦
        prGeom xs z * detToRandom (bernoulliBit num den) (vecSnoc xs z) 1) :=
      Summable.of_nonneg_of_le
        (fun z ↦ mul_nonneg ((prGeom xs).nonneg z) ((detToRandom _ _).nonneg 1))
        (fun z ↦ mul_le_of_le_one_right ((prGeom xs).nonneg z) ((detToRandom _ _).le_one 1))
        (prGeom xs).summable
    rw [← hs0.tsum_add hs1]
    have hsum1 : ∀ z : ℕ,
        prGeom xs z * detToRandom (bernoulliBit num den) (vecSnoc xs z) 0 +
          prGeom xs z * detToRandom (bernoulliBit num den) (vecSnoc xs z) 1 =
          (1 / 2 : ℝ) ^ (z + 1) := by
      intro z
      rw [prGeom_apply, detToRandom_apply, detToRandom_apply]
      have hb := hb_le z
      rcases eq_or_ne (bernoulliBit num den (vecSnoc xs z)) 0 with h0 | hne0
      · simp [h0]
      · have h1' : bernoulliBit num den (vecSnoc xs z) = 1 := by omega
        simp [h1']
    simp_rw [hsum1, tsum_geometric_half_succ]
  linarith [(prBernoulliRational num den xs).add_tsum_succ]

private lemma primrec_sum_range {α : Type*} [Primcodable α] {F : α → ℕ → ℕ} (hF : Primrec₂ F) :
    Primrec₂ (fun (a : α) (z : ℕ) ↦ ∑ j ∈ Finset.range z, F a j) := by
  have hp : Primrec (fun p : α × ℕ ↦ ∑ j ∈ Finset.range p.2, F p.1 j) := by
    refine (Primrec.nat_rec' .snd (.const 0)
      ((Primrec.nat_add.comp (Primrec.snd.comp .snd)
        (hF.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))).to₂)).of_eq ?_
    rintro ⟨a, z⟩
    induction z with
    | zero => simp
    | succ z ih => dsimp only at ih ⊢; rw [Finset.sum_range_succ, ih]
  exact hp.to₂

private lemma primrec_sup_range {α : Type*} [Primcodable α] {F : α → ℕ → ℕ} (hF : Primrec₂ F) :
    Primrec₂ (fun (a : α) (z : ℕ) ↦ (Finset.range z).sup (F a)) := by
  have hmax_pair : Primrec (fun p : ℕ × ℕ ↦ max p.1 p.2) :=
    (Primrec.ite Primrec.nat_le .snd .fst).of_eq fun ⟨x, y⟩ ↦ (max_def x y).symm
  have hp : Primrec (fun p : α × ℕ ↦ (Finset.range p.2).sup (F p.1)) := by
    refine (Primrec.nat_rec' .snd (.const 0)
      ((hmax_pair.to₂.comp (Primrec.snd.comp .snd)
        (hF.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))).to₂)).of_eq ?_
    rintro ⟨a, z⟩
    induction z with
    | zero => simp
    | succ z ih => dsimp only at ih ⊢; rw [Finset.range_add_one, Finset.sup_insert, max_comm, ih]
  exact hp.to₂

/-- Primitive-recursive dyadic tree sampler: given a primitive recursive active-node predicate
`active`, depth function `bitLen`, and leaf output function `out` whose active dyadic weights sum
to at most `1` on every input `xs`, there is a random function `f` in `InPR` whose output mass at
`y` equals the sum of `(1 / 2) ^ bitLen (vecSnoc xs z)` over active nodes `z` with output `y`. -/
theorem inPR_of_primrec_dyadic_tree {k : ℕ}
    (active : List.Vector ℕ (k + 1) → Bool)
    (bitLen out : List.Vector ℕ (k + 1) → ℕ)
    (hActive : Nat.Primrec' (fun v ↦ if active v then 1 else 0))
    (hLen : Nat.Primrec' bitLen)
    (hOut : Nat.Primrec' out)
    (hSum : ∀ xs : List.Vector ℕ k,
      (∑' z : ℕ, if active (vecSnoc xs z) then ((2 : ℝ≥0∞)⁻¹) ^ bitLen (vecSnoc xs z) else 0) ≤
        1) :
    ∃ f : RandomFunction k, InPR f ∧ ∀ (xs : List.Vector ℕ k) (y : ℕ),
      f xs y = ∑' z : ℕ,
        if active (vecSnoc xs z) ∧ out (vecSnoc xs z) = y then
          ((1 / 2 : ℝ) ^ bitLen (vecSnoc xs z))
        else 0 := by
  let maxL : List.Vector ℕ (k + 1) → ℕ :=
    fun w ↦ (Finset.range (w.last + 1)).sup (fun j ↦ bitLen (vecSnoc (vecInit w) j))
  let num : List.Vector ℕ (k + 1) → ℕ :=
    fun w ↦ if active w then 2 ^ (maxL w - bitLen w) else 0
  let sumPrev : List.Vector ℕ (k + 1) → ℕ :=
    fun w ↦ ∑ j ∈ Finset.range w.last,
      if active (vecSnoc (vecInit w) j) then 2 ^ (maxL w - bitLen (vecSnoc (vecInit w) j)) else 0
  let den : List.Vector ℕ (k + 1) → ℕ := fun w ↦ 2 ^ maxL w - sumPrev w
  have hActPred : PrimrecPred (fun w : List.Vector ℕ (k + 1) ↦ active w = true) :=
    (Primrec.eq.comp hActive.to_prim (.const 1)).of_eq fun w ↦ by cases active w <;> simp
  have hMaxL_prim : Primrec maxL := by
    have hF : Primrec₂ (fun (w : List.Vector ℕ (k + 1)) (j : ℕ) ↦
        bitLen (vecSnoc (vecInit w) j)) :=
      Primrec.to₂ (hLen.to_prim.comp (primrec_vecSnoc.comp (primrec_vecInit.comp .fst) .snd))
    exact (primrec_sup_range hF).comp .id (Primrec.succ.comp primrec_last)
  have hNum_prim : Nat.Primrec' num :=
    Nat.Primrec'.of_prim <| Primrec.ite hActPred
      (primrec_pow2.comp (Primrec.nat_sub.comp hMaxL_prim hLen.to_prim)) (.const 0)
  have hDen_prim : Nat.Primrec' den := by
    apply Nat.Primrec'.of_prim
    have hsnoc : Primrec (fun p : List.Vector ℕ (k + 1) × ℕ ↦ vecSnoc (vecInit p.1) p.2) :=
      primrec_vecSnoc.comp (primrec_vecInit.comp .fst) .snd
    have hTerm : Primrec₂ (fun (w : List.Vector ℕ (k + 1)) (j : ℕ) ↦
        if active (vecSnoc (vecInit w) j) = true then
          2 ^ (maxL w - bitLen (vecSnoc (vecInit w) j))
        else 0) :=
      Primrec.to₂ (Primrec.ite (hActPred.comp hsnoc)
        (primrec_pow2.comp (Primrec.nat_sub.comp (hMaxL_prim.comp .fst)
          (hLen.to_prim.comp hsnoc))) (.const 0))
    exact Primrec.nat_sub.comp (primrec_pow2.comp hMaxL_prim)
      ((primrec_sum_range hTerm).comp .id primrec_last)
  let g : RandomFunction (k + 1) := prBernoulliRational num den
  let f : RandomFunction k :=
    prComp (detToRandom out)
      (Fin.snoc (α := fun _ ↦ RandomFunction k) (fun j : Fin k ↦ prProj j) (prMin g))
  refine ⟨f, (inPR_of_natPrimrec' hOut).comp_snoc_proj
    (.min (inPR_prBernoulliRational hNum_prim hDen_prim)), fun xs y ↦ ?_⟩
  let p : ℕ → ℝ := fun j ↦
    if active (vecSnoc xs j) then (1 / 2 : ℝ) ^ bitLen (vecSnoc xs j) else 0
  let S : ℕ → ℝ := fun z ↦ ∑ j ∈ Finset.range z, p j
  have hS_le_one : ∀ N : ℕ, S N ≤ 1 := by
    intro N
    let pE : ℕ → ℝ≥0∞ := fun j ↦
      if active (vecSnoc xs j) then ((2 : ℝ≥0∞)⁻¹) ^ bitLen (vecSnoc xs j) else 0
    have hfin_le : (∑ j ∈ Finset.range N, pE j) ≤ 1 :=
      (sum_le_tsum (Finset.range N)).trans (hSum xs)
    have htoReal : (∑ j ∈ Finset.range N, pE j).toReal ≤ 1 :=
      ENNReal.toReal_mono ENNReal.one_ne_top hfin_le
    have hne : ∀ j ∈ Finset.range N, pE j ≠ ⊤ := fun j _ ↦ by
      dsimp only [pE]; split_ifs; · exact ENNReal.pow_ne_top (by simp)
      · simp
    rw [ENNReal.toReal_sum hne] at htoReal
    refine (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)).trans htoReal
    dsimp only [p, pE]; split_ifs
    · rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
    · simp
  have hscale : ∀ {L M : ℕ}, L ≤ M →
      ((2 ^ (M - L) : ℕ) : ℝ) = (1 / 2 : ℝ) ^ L * (2 : ℝ) ^ M := by
    intro L M hLM
    have hpow : (2 : ℝ) ^ (M - L) * (2 : ℝ) ^ L = (2 : ℝ) ^ M := by
      rw [← pow_add, Nat.sub_add_cancel hLM]
    have hL_ne : (2 : ℝ) ^ L ≠ 0 := pow_ne_zero L (by norm_num)
    push_cast; rw [one_div_pow]; field_simp [hL_ne]; linarith
  let q : ℕ → ℝ := fun z ↦ g (vecSnoc xs z) 0
  have hq_rel : ∀ z : ℕ, (1 - S z) * q z = p z ∧ (1 - S z) * (1 - q z) = 1 - S (z + 1) := by
    intro z
    let M : ℕ := maxL (vecSnoc xs z)
    have hM_ge : ∀ j ≤ z, bitLen (vecSnoc xs j) ≤ M := fun j hj ↦ by
      dsimp only [M, maxL]; rw [last_vecSnoc, vecInit_vecSnoc]
      exact Finset.le_sup (f := fun i ↦ bitLen (vecSnoc xs i)) (Finset.mem_range.mpr (by omega))
    have hNum_real : (num (vecSnoc xs z) : ℝ) = p z * (2 : ℝ) ^ M := by
      dsimp only [num, M, p]; split_ifs with ha; · exact hscale (hM_ge z le_rfl)
      · simp
    have hSumPrev_real : (sumPrev (vecSnoc xs z) : ℝ) = S z * (2 : ℝ) ^ M := by
      dsimp only [sumPrev, M, S, p]
      rw [last_vecSnoc, vecInit_vecSnoc, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      split_ifs; · exact hscale (hM_ge j (Nat.le_of_lt (Finset.mem_range.mp hj)))
      · simp
    have hS_succ : S (z + 1) = S z + p z := Finset.sum_range_succ p z
    have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    have hsum_nat : sumPrev (vecSnoc xs z) + num (vecSnoc xs z) ≤ 2 ^ maxL (vecSnoc xs z) := by
      have hreal : (sumPrev (vecSnoc xs z) : ℝ) + (num (vecSnoc xs z) : ℝ) ≤
          ((2 ^ M : ℕ) : ℝ) := by
        rw [hSumPrev_real, hNum_real, Nat.cast_pow, Nat.cast_ofNat]
        nlinarith [hS_le_one (z + 1), hS_succ]
      exact_mod_cast hreal
    have hDen_real : (den (vecSnoc xs z) : ℝ) = (1 - S z) * (2 : ℝ) ^ M := by
      dsimp only [den, M]
      rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, hSumPrev_real]; ring
    have hNum_le_Den : num (vecSnoc xs z) ≤ den (vecSnoc xs z) := by dsimp only [den]; omega
    have hq_def : q z = if den (vecSnoc xs z) = 0 then 0
        else min 1 ((num (vecSnoc xs z) : ℝ) / (den (vecSnoc xs z) : ℝ)) :=
      prBernoulliRational_apply_zero num den (vecSnoc xs z)
    by_cases hd0 : den (vecSnoc xs z) = 0
    · have h1Sz : 1 - S z = 0 := by
        have h0 : (den (vecSnoc xs z) : ℝ) = 0 := by simp [hd0]
        exact (mul_eq_zero.mp (hDen_real ▸ h0)).resolve_right h2M_pos.ne'
      have hp0 : p z = 0 := by
        have hn0 : num (vecSnoc xs z) = 0 := by omega
        have h0 : (num (vecSnoc xs z) : ℝ) = 0 := by simp [hn0]
        exact (mul_eq_zero.mp (hNum_real ▸ h0)).resolve_right h2M_pos.ne'
      have hqz : q z = 0 := by simp [hq_def, hd0]
      exact ⟨by rw [h1Sz, hqz, hp0]; ring, by rw [hS_succ, hp0, add_zero, h1Sz, hqz]; ring⟩
    · have hd_pos : (0 : ℝ) < (den (vecSnoc xs z) : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      have hdiv_le : (num (vecSnoc xs z) : ℝ) / (den (vecSnoc xs z) : ℝ) ≤ 1 :=
        (div_le_one hd_pos).mpr (Nat.cast_le.mpr hNum_le_Den)
      have hqz : q z = (num (vecSnoc xs z) : ℝ) / (den (vecSnoc xs z) : ℝ) := by
        simp only [hq_def, hd0, ↓reduceIte, min_eq_right hdiv_le]
      have h1Sz_ne : 1 - S z ≠ 0 := fun h0 ↦ hd_pos.ne' (by rw [hDen_real, h0, zero_mul])
      have hprod1 : (1 - S z) * q z = p z := by
        rw [hqz, hNum_real, hDen_real]; field_simp [h1Sz_ne, h2M_pos.ne']
      exact ⟨hprod1, by rw [hS_succ]; linarith⟩
  have hprod_S : ∀ z : ℕ, (∏ j ∈ Finset.range z, (1 - q j)) = 1 - S z := fun z ↦ by
    induction z with
    | zero => simp [S]
    | succ z ih => rw [Finset.prod_range_succ, ih]; exact (hq_rel z).2
  have hmin_eq : ∀ z : ℕ, prMin g xs z = p z := fun z ↦ by
    rw [prMin_apply]
    have hprod_eq : (∏ j ∈ Finset.range z, ∑' m : ℕ, g (vecSnoc xs j) (m + 1)) =
        ∏ j ∈ Finset.range z, (1 - q j) :=
      Finset.prod_congr rfl fun j _ ↦ tsum_succ_prBernoulliRational num den (vecSnoc xs j)
    rw [hprod_eq, hprod_S z, mul_comm]
    exact (hq_rel z).1
  rw [prComp_snoc_proj_apply]
  congr 1; ext z
  rw [hmin_eq z, detToRandom_apply]
  dsimp only [p]
  by_cases ha : active (vecSnoc xs z) = true
  · by_cases ho : out (vecSnoc xs z) = y
    · simp [ha, ho]
    · simp [ha, ho, Ne.symm ho]
  · simp [ha]

end BernoulliAndDyadicTree

section ArithmeticalExamples

/-- The probabilistic zero function `prZero` is arithmetical, represented by `x₁ = 0`. -/
theorem isArithmeticalRandomFunction_prZero : IsArithmeticalRandomFunction prZero := by
  refine ⟨.eq (.var 1) .zero, ?_, fun ns l ξ ↦ ?_⟩
  · intro v hv
    simp only [freeVars_eq, freeVarsTerm_var, freeVarsTerm_zero, Finset.union_empty,
      Finset.mem_singleton] at hv
    subst hv
    simp
  · rw [evalFormula_substNumerals]
    simp only [evalFormula_eq, evalTerm_var, evalTerm_zero]
    have hval : (if hv : 1 < 1 + 1 then (vecSnoc ns l).get ⟨1, hv⟩ else ξ 1) = l :=
      get_vecSnoc_last ns l
    rw [hval]
    by_cases hl : l = 0
    · subst hl
      simp [MeasureTheory.measureReal_def]
    · simp [hl]

/-- Non-tautology witness for `RepresentsRandomFunction`: `Formula.bot` does not represent
`prZero`. -/
theorem not_representsRandomFunction_bot_prZero :
    ¬ RepresentsRandomFunction Formula.bot prZero := by
  intro ⟨_, hrep⟩
  have h0 := hrep (0 ::ᵥ List.Vector.nil) 0 (fun _ ↦ 0)
  rw [evalFormula_substNumerals, evalFormula_bot, prZero_apply] at h0
  simp at h0

end ArithmeticalExamples

end Papers.arxiv_2104_12124
