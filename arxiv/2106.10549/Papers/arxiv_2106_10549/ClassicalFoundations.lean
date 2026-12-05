module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobey Mathis and Kiko Kawamura,
   "Revolving sequences and Terdragon", arXiv:2106.10549 (v1),
   https://arxiv.org/abs/2106.10549. Original paper copyright (c) 2021 Tobey Mathis and
   Kiko Kawamura, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import PaperLib.Dynamics.IteratedFunctionSystem.FixedPointClosure
public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.NumberTheory.Zsqrtd.GaussianRevolving
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Classical Foundations for Revolving Sequences and Dragon Iterated Function Systems

This module recalls the canonical `PaperLib` foundations underlying *Revolving sequences and
Terdragon* (`arXiv:2106.10549v1`, `6-19-Revolving_Terdragon.tex`)
into `namespace Papers.arxiv_2106_10549` under standard Lean axioms:

1. **Hutchinson's Attractor Theorem (1981)** (`existsUnique_attractor_of_isContractingSimilarity`,
   recalling `Dynamics.existsUnique_fixedPoint_hutchinsonOp`).
2. **Williams's Fixed-Point Closure Theorem (1971)** (`ifsWordComp`, `ifsWordFixedPoint`,
   `closure_iUnion_ifsWordFixedPoint_eq_attractor`,
   `closure_iUnion_ifsWordFixedPoint_fin_eq_attractor`, recalling
   `PaperLib.Dynamics.IteratedFunctionSystem.FixedPointClosure`).
3. **Davis–Knuth Revolving Representations of Gaussian Integers (1970)**
   (`gaussianRevolvingDigits`, `IsGaussianRevolvingSeq`, `exists_gaussianRevolvingSeq_repr`,
   `exists_gaussianInt_revolving_repr`, recalling
   `PaperLib.NumberTheory.Zsqrtd.GaussianRevolving`).
4. **Complex Affine Similarities and Scaling Conjugacy** (`lipschitzWith_mul_add_complex`,
   `lipschitzWith_mul_conj_add_complex`, `isContractingSimilarity_mul_add_complex`,
   `isContractingSimilarity_mul_conj_add_complex`, `attractor_eq_div_image_of_mul_conj`).

## Source correspondence

- Introduction (pp. 1–2, Hutchinson 1981 existence and uniqueness of self-similar attractors):
  `existsUnique_attractor_of_isContractingSimilarity`.
- Introduction (pp. 1–2, Williams 1971 fixed-point closure formula): `ifsWordComp`,
  `ifsWordFixedPoint`, `ifsWordFixedPoint_mem_attractor`,
  `closure_iUnion_ifsWordFixedPoint_eq_attractor`,
  `closure_iUnion_ifsWordFixedPoint_fin_eq_attractor`.
- Introduction (p. 2, Davis–Knuth 1970 revolving representations of Gaussian integers):
  `gaussianRevolvingDigits`, `IsGaussianRevolvingSeq`,
  `exists_gaussianRevolvingSeq_repr`, `exists_gaussianInt_revolving_repr`.
- Sections 1–3 (`\eqref{eq:IFS1}`, `\eqref{eq:IFS2}`, `\eqref{eq:second case}`, `\eqref{eq:H2}`,
  `\eqref{eq:IFS3}`, and the scaling proofs of Propositions 1.2 and 2.3):
  `lipschitzWith_mul_add_complex`, `lipschitzWith_mul_conj_add_complex`,
  `isContractingSimilarity_mul_add_complex`,
  `isContractingSimilarity_mul_conj_add_complex`,
  `attractor_eq_div_image_of_mul_conj`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_10549

open Dynamics

section HutchinsonAndWilliams

open Set Filter TopologicalSpace Metric
open scoped NNReal Topology

/-- **Hutchinson's Attractor Theorem (1981)**: for any finite nonempty family of contracting
similarities $\psi : \mathrm{Fin}\,m \to X \to X$ ($m > 0$) on a nonempty complete metric space $X$,
there exists a unique nonempty compact set $G \in \mathcal{K}(X)$ satisfying
$G = \bigcup_{i=0}^{m-1} \psi_i(G)$. -/
theorem existsUnique_attractor_of_isContractingSimilarity
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {m : ℕ} (hm : 0 < m) {r : Fin m → ℝ} {ψ : Fin m → X → X}
    (hψ : ∀ i : Fin m, IsContractingSimilarity (r i) (ψ i)) :
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    ∃! G : NonemptyCompacts X,
      hutchinsonOp ψ (isHyperbolicIFS_of_isContractingSimilarity hψ).continuous G = G := by
  extract_lets
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact existsUnique_fixedPoint_hutchinsonOp (isHyperbolicIFS_of_isContractingSimilarity hψ)

/-- Composition $w_{i_1} \circ w_{i_2} \circ \cdots \circ w_{i_n}$ of branches of an indexed
iterated function system $w : \iota \to X \to X$ along a finite word $u : \mathrm{List}\,\iota$,
sending the empty word to $\mathrm{id}$. -/
abbrev ifsWordComp {ι X : Type*} (w : ι → X → X) (u : List ι) : X → X :=
  Dynamics.ifsWordComp w u

/-- Definitional equality for `ifsWordComp`. -/
lemma ifsWordComp_def {ι X : Type*} (w : ι → X → X) (u : List ι) :
    ifsWordComp w u = u.foldr (fun i f ↦ w i ∘ f) id :=
  rfl

@[simp, grind =]
lemma ifsWordComp_nil {ι X : Type*} (w : ι → X → X) :
    ifsWordComp w [] = id :=
  rfl

@[simp, grind =]
lemma ifsWordComp_cons {ι X : Type*} (w : ι → X → X) (i : ι) (u : List ι) :
    ifsWordComp w (i :: u) = w i ∘ ifsWordComp w u :=
  rfl

lemma ifsWordComp_append {ι X : Type*} (w : ι → X → X) (u v : List ι) :
    ifsWordComp w (u ++ v) = ifsWordComp w u ∘ ifsWordComp w v :=
  Dynamics.ifsWordComp_append w u v

/-- If $w : \iota \to X \to X$ is hyperbolic with contraction factor $r < 1$, then for every finite
word $u : \mathrm{List}\,\iota$, the map `ifsWordComp w u` is $r^{|u|}$-Lipschitz. -/
theorem lipschitzWith_ifsWordComp {ι X : Type*} [PseudoEMetricSpace X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w) (u : List ι) :
    LipschitzWith (r ^ u.length) (ifsWordComp w u) :=
  Dynamics.lipschitzWith_ifsWordComp hr u

/-- If $w : \iota \to X \to X$ is hyperbolic with contraction factor $r < 1$ on an extended metric
space $X$, then for every nonempty word $u \neq []$, `ifsWordComp w u` is a strict contraction
with factor $r^{|u|} < 1$. -/
theorem contractingWith_ifsWordComp {ι X : Type*} [EMetricSpace X]
    {r : ℝ≥0} {w : ι → X → X} (hr : IsHyperbolicIFSWith r w)
    {u : List ι} (hu : u ≠ []) :
    ContractingWith (r ^ u.length) (ifsWordComp w u) :=
  Dynamics.contractingWith_ifsWordComp hr hu

/-- The unique Banach fixed point $\mathrm{Fix}(w_{i_1} \circ \cdots \circ w_{i_n})$ of the
composition `ifsWordComp w u` of a hyperbolic IFS $w$ along a nonempty word $u \neq []$ on a
nonempty complete metric space $X$. -/
noncomputable abbrev ifsWordFixedPoint {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {w : ι → X → X} (hw : IsHyperbolicIFS w) {u : List ι} (hu : u ≠ []) : X :=
  Dynamics.ifsWordFixedPoint hw hu

/-- Definitional equality for `ifsWordFixedPoint`. -/
lemma ifsWordFixedPoint_def {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {w : ι → X → X} (hw : IsHyperbolicIFS w) {u : List ι} (hu : u ≠ []) :
    ifsWordFixedPoint hw hu =
      ContractingWith.fixedPoint (ifsWordComp w u)
        (contractingWith_ifsWordComp hw.choose_spec hu) :=
  rfl

/-- The point `ifsWordFixedPoint hw hu` is a fixed point of `ifsWordComp w u`. -/
theorem isFixedPt_ifsWordFixedPoint {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {w : ι → X → X} (hw : IsHyperbolicIFS w) {u : List ι} (hu : u ≠ []) :
    Function.IsFixedPt (ifsWordComp w u) (ifsWordFixedPoint hw hu) :=
  Dynamics.isFixedPt_ifsWordFixedPoint hw hu

@[grind =]
lemma ifsWordComp_ifsWordFixedPoint {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {w : ι → X → X} (hw : IsHyperbolicIFS w) {u : List ι} (hu : u ≠ []) :
    ifsWordComp w u (ifsWordFixedPoint hw hu) = ifsWordFixedPoint hw hu :=
  Dynamics.ifsWordComp_ifsWordFixedPoint hw hu

/-- Any fixed point of `ifsWordComp w u` for a nonempty word $u \neq []$ coincides with
`ifsWordFixedPoint hw hu`. -/
theorem eq_ifsWordFixedPoint_of_isFixedPt {ι X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {w : ι → X → X} (hw : IsHyperbolicIFS w) {u : List ι} (hu : u ≠ [])
    {x : X} (hx : Function.IsFixedPt (ifsWordComp w u) x) :
    x = ifsWordFixedPoint hw hu :=
  Dynamics.eq_ifsWordFixedPoint_of_isFixedPt hw hu hx

/-- Every nonempty-word fixed point `ifsWordFixedPoint hw hu` belongs to the self-similar
attractor `hw.attractor`. -/
theorem ifsWordFixedPoint_mem_attractor {ι X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] [Finite ι] [Nonempty ι] {w : ι → X → X} (hw : IsHyperbolicIFS w)
    {u : List ι} (hu : u ≠ []) :
    ifsWordFixedPoint hw hu ∈ (hw.attractor : Set X) :=
  Dynamics.ifsWordFixedPoint_mem_attractor hw hu

/-- **Williams's Fixed-Point Closure Theorem (1971)**: for a finite nonempty hyperbolic IFS
$w : \iota \to X \to X$ on a nonempty complete metric space $X$, the closure of the union of fixed
points of all nonempty finite-word compositions equals the unique nonempty compact self-similar
attractor `hw.attractor`. -/
theorem closure_iUnion_ifsWordFixedPoint_eq_attractor
    {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    [Finite ι] [Nonempty ι] {w : ι → X → X} (hw : IsHyperbolicIFS w) :
    closure (⋃ u : {u : List ι // u ≠ []}, ({ifsWordFixedPoint hw u.2} : Set X)) =
      (hw.attractor : Set X) :=
  Dynamics.closure_iUnion_ifsWordFixedPoint_eq_attractor hw

/-- Specialization of Williams's fixed-point closure theorem to an $m$-branch hyperbolic IFS
$\psi : \mathrm{Fin}\,m \to X \to X$ ($m > 0$):
$\overline{\bigcup_{n \ge 1} \bigcup_{i_1, \dots, i_n} \{\mathrm{Fix}(\psi_{i_1} \circ \cdots \circ
\psi_{i_n})\}} = A_\psi$. -/
theorem closure_iUnion_ifsWordFixedPoint_fin_eq_attractor
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {m : ℕ} (hm : 0 < m) {ψ : Fin m → X → X} (hψ : IsHyperbolicIFS ψ) :
    have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    closure
        (⋃ (n : ℕ) (i : Fin (n + 1) → Fin m),
          ({ifsWordFixedPoint hψ
              (mt (List.ofFn_eq_nil_iff (f := i)).mp (Nat.succ_ne_zero n))} : Set X)) =
      (hψ.attractor : Set X) :=
  Dynamics.closure_iUnion_ifsWordFixedPoint_fin_eq_attractor hm hψ

end HutchinsonAndWilliams

section DavisKnuthGaussianRevolving

/-- The five-digit alphabet $\{0, 1, -1, i, -i\} \subset \mathbb{C}$ of Davis–Knuth revolving
representations of Gaussian integers. -/
abbrev gaussianRevolvingDigits : Set ℂ :=
  GaussianInt.revolvingDigits

/-- Definitional equality for `gaussianRevolvingDigits`. -/
lemma gaussianRevolvingDigits_def :
    gaussianRevolvingDigits = ({0, 1, -1, Complex.I, -Complex.I} : Set ℂ) :=
  rfl

@[grind =]
lemma mem_gaussianRevolvingDigits_iff {z : ℂ} :
    z ∈ gaussianRevolvingDigits ↔
      z = 0 ∨ z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I :=
  GaussianInt.mem_revolvingDigits_iff

lemma zero_mem_gaussianRevolvingDigits : (0 : ℂ) ∈ gaussianRevolvingDigits :=
  GaussianInt.zero_mem_revolvingDigits

lemma one_mem_gaussianRevolvingDigits : (1 : ℂ) ∈ gaussianRevolvingDigits :=
  GaussianInt.one_mem_revolvingDigits

lemma neg_one_mem_gaussianRevolvingDigits : (-1 : ℂ) ∈ gaussianRevolvingDigits :=
  GaussianInt.neg_one_mem_revolvingDigits

lemma I_mem_gaussianRevolvingDigits : Complex.I ∈ gaussianRevolvingDigits :=
  GaussianInt.I_mem_revolvingDigits

lemma neg_I_mem_gaussianRevolvingDigits : -Complex.I ∈ gaussianRevolvingDigits :=
  GaussianInt.neg_I_mem_revolvingDigits

/-- A finite sequence $\delta : \mathrm{Fin}\,m \to \mathbb{C}$ is a *Gaussian revolving sequence*
(Davis–Knuth, 1970) if every entry lies in $\{0, 1, -1, i, -i\}$ and any two consecutive nonzero
entries (from left to right, i.e., $i < j$ with $\delta_k = 0$ for $i < k < j$) satisfy
$\delta_j = (-i)\,\delta_i$, following the cyclic order
$\cdots \to 1 \to (-i) \to (-1) \to i \to 1 \to \cdots$. -/
abbrev IsGaussianRevolvingSeq {m : ℕ} (δ : Fin m → ℂ) : Prop :=
  GaussianInt.IsRevolvingSeq δ

/-- Definitional equality for `IsGaussianRevolvingSeq`. -/
lemma isGaussianRevolvingSeq_def {m : ℕ} (δ : Fin m → ℂ) :
    IsGaussianRevolvingSeq δ =
      ((∀ k : Fin m, δ k ∈ gaussianRevolvingDigits) ∧
        ∀ i j : Fin m, i < j → δ i ≠ 0 → δ j ≠ 0 →
          (∀ k : Fin m, i < k → k < j → δ k = 0) → δ j = (-Complex.I) * δ i) :=
  rfl

@[grind =]
lemma isGaussianRevolvingSeq_iff {m : ℕ} {δ : Fin m → ℂ} :
    IsGaussianRevolvingSeq δ ↔
      (∀ k : Fin m, δ k ∈ gaussianRevolvingDigits) ∧
        ∀ i j : Fin m, i < j → δ i ≠ 0 → δ j ≠ 0 →
          (∀ k : Fin m, i < k → k < j → δ k = 0) → δ j = (-Complex.I) * δ i :=
  GaussianInt.isRevolvingSeq_iff

/-- **Davis–Knuth Revolving Representation Theorem (1970)**: for every pair of integers
$x, y \in \mathbb{Z}$, there exists a finite Gaussian revolving sequence
$\delta : \mathrm{Fin}(n + 1) \to \mathbb{C}$ such that
$x + y i = \sum_{k=0}^n \delta_{n - k} (1 + i)^k$. -/
theorem exists_gaussianRevolvingSeq_repr (x y : ℤ) :
    ∃ (n : ℕ) (δ : Fin (n + 1) → ℂ),
      IsGaussianRevolvingSeq δ ∧
        (x : ℂ) + (y : ℂ) * Complex.I =
          ∑ k : Fin (n + 1), δ (Fin.rev k) * (1 + Complex.I) ^ (k : ℕ) :=
  GaussianInt.exists_revolvingSeq_repr x y

/-- Gaussian integer formulation of the **Davis–Knuth Revolving Representation Theorem (1970)**:
every $z \in \mathbb{Z}[i]$ has a base-$(1 + i)$ expansion
$(z : \mathbb{C}) = \sum_{k=0}^n \delta_{n - k} (1 + i)^k$ with $\delta$ satisfying
`IsGaussianRevolvingSeq`. -/
theorem exists_gaussianInt_revolving_repr (z : GaussianInt) :
    ∃ (n : ℕ) (δ : Fin (n + 1) → ℂ),
      IsGaussianRevolvingSeq δ ∧
        (z : ℂ) = ∑ k : Fin (n + 1), δ (Fin.rev k) * (1 + Complex.I) ^ (k : ℕ) :=
  GaussianInt.exists_revolving_repr z

end DavisKnuthGaussianRevolving

section ComplexAffineSimilaritiesAndConjugacy

/-- Every complex affine map $z \mapsto a z + b$ on $\mathbb{C}$ is $\|a\|$-Lipschitz. -/
theorem lipschitzWith_mul_add_complex (a b : ℂ) :
    LipschitzWith (Real.toNNReal ‖a‖) (fun z : ℂ ↦ a * z + b) :=
  Dynamics.lipschitzWith_mul_add_complex a b

/-- Every anti-holomorphic complex affine map $z \mapsto a \overline{z} + b$ on $\mathbb{C}$ is
$\|a\|$-Lipschitz. -/
theorem lipschitzWith_mul_conj_add_complex (a b : ℂ) :
    LipschitzWith (Real.toNNReal ‖a‖) (fun z : ℂ ↦ a * starRingEnd ℂ z + b) :=
  Dynamics.lipschitzWith_mul_conj_add_complex a b

/-- For $a, b \in \mathbb{C}$ with $a \neq 0$ and $\|a\| < 1$, the holomorphic affine map
$z \mapsto a z + b$ is a contracting similarity on $\mathbb{C}$ with ratio $\|a\|$. -/
theorem isContractingSimilarity_mul_add_complex {a : ℂ} (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1) (b : ℂ) :
    IsContractingSimilarity ‖a‖ (fun z : ℂ ↦ a * z + b) :=
  Dynamics.isContractingSimilarity_mul_add_complex ha0 ha1 b

/-- For $a, b \in \mathbb{C}$ with $a \neq 0$ and $\|a\| < 1$, the anti-holomorphic affine map
$z \mapsto a \overline{z} + b$ is a contracting similarity on $\mathbb{C}$ with ratio $\|a\|$. -/
theorem isContractingSimilarity_mul_conj_add_complex {a : ℂ} (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1)
    (b : ℂ) :
    IsContractingSimilarity ‖a‖ (fun z : ℂ ↦ a * starRingEnd ℂ z + b) :=
  Dynamics.isContractingSimilarity_mul_conj_add_complex ha0 ha1 b

/-- Complex scaling conjugacy of self-similar attractors: if $\psi, \varphi : \iota \to \mathbb{C}
\to \mathbb{C}$ are finite nonempty hyperbolic iterated function systems related by
$\psi_i(z) = c\,\varphi_i(z / c)$ for a nonzero complex factor $c \neq 0$, then the attractor of
$\varphi$ equals $(z \mapsto z / c)(A_\psi)$. -/
theorem attractor_eq_div_image_of_mul_conj {ι : Type*} [Finite ι] [Nonempty ι]
    {ψ φ : ι → ℂ → ℂ} (hψ : IsHyperbolicIFS ψ) (hφ : IsHyperbolicIFS φ)
    {c : ℂ} (hc : c ≠ 0) (hconj : ∀ i z, ψ i z = c * φ i (z / c)) :
    (hφ.attractor : Set ℂ) = (· / c) '' (hψ.attractor : Set ℂ) :=
  Dynamics.attractor_eq_div_image_of_mul_conjugacy hψ hφ hc hconj

end ComplexAffineSimilaritiesAndConjugacy

end Papers.arxiv_2106_10549
