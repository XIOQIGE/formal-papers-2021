module

/- Source paper attribution (adapted work):
   Authors: Mohamed Amouch, Otmane Benchiheb.
   Title: "Codiskcyclic sets of operators on complex topological vector spaces",
   arXiv:2102.12174 (v1), https://arxiv.org/abs/2102.12174.
   Copyright © 2021 Mohamed Amouch, Otmane Benchiheb, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (see Section 5 disclaimer of warranties).
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import PaperLib.Dynamics.LinearDynamics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.GDelta.Basic

/-!
# Codiskcyclic Sets of Operators on Complex Topological Vector Spaces

This module formalizes the foundational definitions, examples, and structural properties of
codiskcyclic sets of continuous linear operators on complex topological vector spaces from
Sections 1 and 2 of Mohamed Amouch and Otmane Benchiheb, *Codiskcyclic sets of operators on
complex topological vector spaces* (`arXiv:2102.12174v1`).

## Main declarations

- `codisk`, `closedUnitDisk`, `puncturedClosedUnitDisk`: the complex exterior unit disk
  $\mathbb{U} = \{\alpha \in \mathbb{C} \mid 1 \le \|\alpha\|\}$, the closed unit disk
  $\mathbb{D} = \{\alpha \in \mathbb{C} \mid \|\alpha\| \le 1\}$, and the punctured closed unit
  disk $\mathbb{D} \setminus \{0\}$, together with inversion and compactness APIs.
- `codiskOrbit`, `IsCodiskcyclicVector`, `codiskcyclicVectors`, `IsCodiskcyclicSet`: codisk
  orbits $\mathbb{U}\mathrm{Orb}(\Gamma, x)$, codiskcyclic vectors $\mathbb{U}C(\Gamma)$, and
  codiskcyclic sets of continuous linear operators.
- `IsCodiskcyclicVectorCLM`, `IsCodiskcyclicCLM`, `powersSet`,
  `isCodiskcyclicVectorCLM_iff_powersSet`, `isCodiskcyclicCLM_iff_isCodiskcyclicSet_powersSet`,
  `IsHypercyclicVector.isCodiskcyclicVectorCLM`, `IsHypercyclic.isCodiskcyclicCLM`:
  single-operator codiskcyclicity, its characterization via the power set
  $\{T^n \mid n \in \mathbb{N}\}$, and bridges from `Dynamics.IsHypercyclic`.
- `rankOneCLM`, `rankOneSet`, `codiskSMulSet`, `codiskOrbit_rankOneSet_eq`,
  `codiskOrbit_rankOneSet_eq_codiskSMulSet_of_norm_eq_one`, `isCodiskcyclicVector_rankOneSet`,
  `isCodiskcyclicSet_rankOneSet`: rank-one operator sets $\{T_x \mid x \in D\}$ associated with a
  nonzero continuous linear functional.
- `not_bddAbove_norm_codiskOrbit_of_isCodiskcyclicVector`, `iSup_enorm_codiskOrbit_eq_top`: norm
  unboundedness of codisk orbits of codiskcyclic vectors on nontrivial complex normed spaces.
- `commutantSet`, `mem_codiskcyclicVectors_apply_of_mem_commutantSet`: invariance of
  $\mathbb{U}C(\Gamma)$ under dense-range operators in the commutant $\{\Gamma\}'$.
- `IntertwinesSet`, `AreQuasiSimilar`, `AreSimilar`,
  `image_codiskcyclicVectors_subset_of_intertwinesSet`, `AreQuasiSimilar.isCodiskcyclicSet`,
  `AreSimilar.isCodiskcyclicSet_iff`: preservation of codiskcyclic vectors and codiskcyclicity
  under quasi-similarity and similarity.
- `realScaleSet`, `ofReal_smul_eq_real_smul`, `codiskOrbit_scaleSet_subset_of_le`,
  `isCodiskcyclicSet_scaleSet_of_le`: monotonicity of codiskcyclicity under positive real operator
  rescalings $0 < k_T \le c_T$.
- `piOperatorSet`, `areQuasiSimilar_piOperatorSet_proj`,
  `eval_mem_codiskcyclicVectors_of_mem_piOperatorSet`, `isCodiskcyclicSet_of_piOperatorSet`: finite
  direct sums $\bigoplus_{i=1}^n \Gamma_i$ on product spaces $\prod_{i=1}^n X_i$ and coordinate
  quasi-similarity projections.
- `codiskcyclicVectors_eq_iInter_puncturedClosedUnitDisk`, `isGδ_codiskcyclicVectors`,
  `dyadicScaleIdSet`, `codiskcyclicVectors_dyadicScaleIdSet_ne_iInter_closedUnitDisk`:
  countable-basis representation of $\mathbb{U}C(\Gamma)$ over $\mathbb{D} \setminus \{0\}$,
  $G_\delta$ regularity on second-countable spaces, and the concrete counterexample on $\mathbb{C}$
  showing why $0$ must be excluded from $\mathbb{D}$.

## Source correspondence

Corresponds to Sections 1 and 2 of `main.tex`
(`arXiv:2102.12174v1`, lines 66–335):

- Section 1 (`main.tex`, lines 90–96): `codisk`, `IsCodiskcyclicVectorCLM`, `IsCodiskcyclicCLM`,
  `IsHypercyclicVector.isCodiskcyclicVectorCLM`, `IsHypercyclic.isCodiskcyclicCLM`.
- Section 2, Definition 2.1 (`main.tex`, lines 164–170): `codiskOrbit`, `IsCodiskcyclicVector`,
  `codiskcyclicVectors`, `IsCodiskcyclicSet`, `IsCodiskcyclicSet.nonempty`,
  `zero_notMem_codiskcyclicVectors`.
- Section 2, Remark 2.2 (`main.tex`, lines 172–176): `powersSet`,
  `isCodiskcyclicVectorCLM_iff_powersSet`, `isCodiskcyclicCLM_iff_isCodiskcyclicSet_powersSet`.
- Section 2, Example 2.3 (`main.tex`, lines 178–189): `rankOneCLM`, `rankOneSet`,
  `codiskSMulSet`, `codiskOrbit_rankOneSet_eq`,
  `codiskOrbit_rankOneSet_eq_codiskSMulSet_of_norm_eq_one`, `isCodiskcyclicVector_rankOneSet`,
  `isCodiskcyclicSet_rankOneSet`.
- Section 2, Proposition 2.4 (`main.tex`, lines 205–209):
  `not_bddAbove_norm_codiskOrbit_of_isCodiskcyclicVector`, `iSup_enorm_codiskOrbit_eq_top`.
- Section 2, Proposition 2.5 (`main.tex`, lines 221–234): `commutantSet`,
  `mem_codiskcyclicVectors_apply_of_mem_commutantSet`.
- Section 2, Proposition 2.6 (`main.tex`, lines 247–263): `IntertwinesSet`,
  `AreQuasiSimilar`, `AreSimilar`, `AreSimilar.symm`, `AreSimilar.areQuasiSimilar`,
  `image_codiskcyclicVectors_subset_of_intertwinesSet`, `AreQuasiSimilar.isCodiskcyclicSet`,
  `AreSimilar.isCodiskcyclicSet_iff`.
- Section 2, Proposition 2.7 (`main.tex`, lines 274–286): `realScaleSet`,
  `ofReal_smul_eq_real_smul`, `realScaleSet_eq_smul_image`, `codiskOrbit_scaleSet_subset_of_le`,
  `isCodiskcyclicSet_scaleSet_of_le`, `codiskOrbit_realScaleSet_subset_of_le`,
  `isCodiskcyclicSet_realScaleSet_of_le`.
- Section 2, Proposition 2.8 (`main.tex`, lines 300–312): `piOperatorSet`,
  `areQuasiSimilar_piOperatorSet_proj`, `eval_mem_codiskcyclicVectors_of_mem_piOperatorSet`,
  `isCodiskcyclicSet_of_piOperatorSet`.
- Section 2, Proposition 2.9 (`main.tex`, lines 318–334): `closedUnitDisk`,
  `puncturedClosedUnitDisk`, `codiskcyclicVectors_eq_iInter_puncturedClosedUnitDisk`,
  `isGδ_codiskcyclicVectors`, `dyadicScaleIdSet`, `isCodiskcyclicSet_dyadicScaleIdSet`,
  `zero_mem_iInter_closedUnitDisk_dyadicScaleIdSet`,
  `codiskcyclicVectors_dyadicScaleIdSet_ne_iInter_closedUnitDisk`,
  `iInter_closedUnitDisk_dyadicScaleIdSet_eq`,
  `exists_countableBasis_codiskcyclicVectors_ne_iInter_closedUnitDisk`.

## Formalization notes

- **Proposition 2.9 (`arXiv:2102.12174v1`, lines 323–334) — statement discrepancy in
  the scalar index set**: The printed display indexes the union over the full closed unit disk
  $\beta \in \mathbb{D} = \{\alpha \in \mathbb{C} \mid |\alpha| \le 1\}$. However, inverting
  $\lambda \in \mathbb{U} = \{\alpha \in \mathbb{C} \mid |\alpha| \ge 1\}$ yields
  $\beta = \lambda^{-1} \in \mathbb{D} \setminus \{0\}$ (`puncturedClosedUnitDisk`). At
  $\beta = 0 \in \mathbb{D}$, every nonempty basis open set $U_n$ satisfies $0 \cdot U_n = \{0\}$,
  so $0 \in T^{-1}(0 \cdot U_n)$ for every $T \in \Gamma$, placing $0$ in the unpunctured
  intersection (`zero_mem_iInter_closedUnitDisk_dyadicScaleIdSet`) whereas
  $0 \notin \mathbb{U}C(\Gamma)$ on any nontrivial $T_1$ space (`zero_notMem_codiskcyclicVectors`,
  `codiskcyclicVectors_dyadicScaleIdSet_ne_iInter_closedUnitDisk`). Restricting $\beta$ to
  $\mathbb{D} \setminus \{0\}$ yields both the exact countable-basis identity
  (`codiskcyclicVectors_eq_iInter_puncturedClosedUnitDisk`) and the $G_\delta$ regularity of
  $\mathbb{U}C(\Gamma)$ (`isGδ_codiskcyclicVectors`).
- **Example 2.3 (`arXiv:2102.12174v1`, lines 185–188) — formalization note**: For
  $y \in X$ with $f(y) \ne 0$, the codisk orbit is $\mathbb{U}\mathrm{Orb}(\Gamma_f, y) =
  f(y) \cdot (\mathbb{U}D)$ (`codiskOrbit_rankOneSet_eq`), which equals $\mathbb{U}D$ as a set
  when $\|f(y)\| = 1$ (`codiskOrbit_rankOneSet_eq_codiskSMulSet_of_norm_eq_one`) and is dense in
  $X$ for every $y$ with $f(y) \ne 0$ because nonzero scalar multiplication is a homeomorphism
  (`isCodiskcyclicVector_rankOneSet`).
-/

@[expose] public section

namespace Papers.arxiv_2102_12174

open Dynamics
open scoped ENNReal NNReal Pointwise

noncomputable section

/-! ### Complex Codisk and Unit-Disk Sets -/

section CodiskAndUnitDisk

/-- The complex codisk $\mathbb{U} = \{\alpha \in \mathbb{C} \mid 1 \le \|\alpha\|\}$ consisting of
complex scalars of modulus at least $1$. -/
def codisk : Set ℂ :=
  {α : ℂ | 1 ≤ ‖α‖}

/-- Definitional equality for `codisk`. -/
lemma codisk_def : codisk = {α : ℂ | 1 ≤ ‖α‖} :=
  rfl

/-- Membership in `codisk` holds if and only if $1 \le \|\alpha\|$. -/
@[simp, grind =]
lemma mem_codisk_iff {α : ℂ} : α ∈ codisk ↔ 1 ≤ ‖α‖ :=
  Iff.rfl

/-- The complex closed unit disk $\mathbb{D} = \{\alpha \in \mathbb{C} \mid \|\alpha\| \le 1\}$. -/
def closedUnitDisk : Set ℂ :=
  {α : ℂ | ‖α‖ ≤ 1}

/-- Definitional equality for `closedUnitDisk`. -/
lemma closedUnitDisk_def : closedUnitDisk = {α : ℂ | ‖α‖ ≤ 1} :=
  rfl

/-- Membership in `closedUnitDisk` holds if and only if $\|\alpha\| \le 1$. -/
@[simp, grind =]
lemma mem_closedUnitDisk_iff {α : ℂ} : α ∈ closedUnitDisk ↔ ‖α‖ ≤ 1 :=
  Iff.rfl

/-- The punctured closed unit disk
$\mathbb{D} \setminus \{0\} = \{\beta \in \mathbb{C} \mid 0 < \|\beta\| \land \|\beta\| \le 1\}$. -/
def puncturedClosedUnitDisk : Set ℂ :=
  {β : ℂ | 0 < ‖β‖ ∧ ‖β‖ ≤ 1}

/-- Definitional equality for `puncturedClosedUnitDisk`. -/
lemma puncturedClosedUnitDisk_def :
    puncturedClosedUnitDisk = {β : ℂ | 0 < ‖β‖ ∧ ‖β‖ ≤ 1} :=
  rfl

/-- Membership in `puncturedClosedUnitDisk` holds if and only if
$0 < \|\beta\|$ and $\|\beta\| \le 1$. -/
@[simp, grind =]
lemma mem_puncturedClosedUnitDisk_iff {β : ℂ} :
    β ∈ puncturedClosedUnitDisk ↔ 0 < ‖β‖ ∧ ‖β‖ ≤ 1 :=
  Iff.rfl

/-- The multiplicative identity $1 \in \mathbb{C}$ belongs to `codisk`. -/
lemma one_mem_codisk : (1 : ℂ) ∈ codisk := by
  simp

/-- Every element of `codisk` is nonzero. -/
lemma ne_zero_of_mem_codisk {α : ℂ} (hα : α ∈ codisk) : α ≠ 0 := by
  rintro rfl
  have h1 : (1 : ℝ) ≤ 0 := by simpa using hα
  linarith

/-- `codisk` is closed under multiplication. -/
lemma mul_mem_codisk {α β : ℂ} (hα : α ∈ codisk) (hβ : β ∈ codisk) : α * β ∈ codisk := by
  rw [mem_codisk_iff, norm_mul]
  exact one_le_mul_of_one_le_of_one_le hα hβ

/-- Every element of `puncturedClosedUnitDisk` is nonzero. -/
lemma ne_zero_of_mem_puncturedClosedUnitDisk {β : ℂ} (hβ : β ∈ puncturedClosedUnitDisk) :
    β ≠ 0 :=
  norm_pos_iff.mp hβ.1

/-- Inversion maps $\alpha \in \mathbb{C}$ into `puncturedClosedUnitDisk` if and only if
$\alpha \in \mathrm{codisk}$. -/
lemma inv_mem_puncturedClosedUnitDisk_iff {α : ℂ} :
    α⁻¹ ∈ puncturedClosedUnitDisk ↔ α ∈ codisk := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · rw [mem_puncturedClosedUnitDisk_iff, mem_codisk_iff, norm_inv]
    have hpos : 0 < ‖α‖ := norm_pos_iff.mpr hα
    exact ⟨fun h ↦ (inv_le_one₀ hpos).mp h.2,
      fun h ↦ ⟨inv_pos.mpr hpos, (inv_le_one₀ hpos).mpr h⟩⟩

/-- If $\beta$ belongs to `puncturedClosedUnitDisk`, then $\beta^{-1}$ belongs to `codisk`. -/
lemma inv_mem_codisk_of_mem_puncturedClosedUnitDisk {β : ℂ} (hβ : β ∈ puncturedClosedUnitDisk) :
    β⁻¹ ∈ codisk := by
  rw [← inv_mem_puncturedClosedUnitDisk_iff, inv_inv]
  exact hβ

/-- Zero belongs to the unpunctured closed unit disk `closedUnitDisk`. -/
lemma zero_mem_closedUnitDisk : (0 : ℂ) ∈ closedUnitDisk := by
  simp

/-- `puncturedClosedUnitDisk` is `closedUnitDisk` minus $\{0\}$. -/
lemma puncturedClosedUnitDisk_eq_diff :
    puncturedClosedUnitDisk = closedUnitDisk \ {0} := by
  ext β
  simp [norm_pos_iff, and_comm]

/-- `codisk` is a closed subset of $\mathbb{C}$. -/
lemma isClosed_codisk : IsClosed codisk :=
  isClosed_le continuous_const continuous_norm

/-- `closedUnitDisk` is a compact subset of $\mathbb{C}$. -/
lemma isCompact_closedUnitDisk : IsCompact closedUnitDisk := by
  have heq : closedUnitDisk = Metric.closedBall (0 : ℂ) 1 := by
    ext α
    simp
  rw [heq]
  exact isCompact_closedBall (0 : ℂ) 1

end CodiskAndUnitDisk

/-! ### Codisk Orbits, Codiskcyclic Vectors, and Single-Operator Specialization -/

section Basic

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]

/-- The codisk orbit $\mathbb{U}\mathrm{Orb}(\Gamma, x) =
\{\alpha \cdot T x \mid \alpha \in \mathbb{U},\, T \in \Gamma\}$ of a vector $x \in X$ under a set
of continuous linear operators $\Gamma \subseteq X \to_L[\mathbb{C}] X$. -/
def codiskOrbit (Γ : Set (X →L[ℂ] X)) (x : X) : Set X :=
  {y : X | ∃ α ∈ codisk, ∃ T ∈ Γ, α • T x = y}

/-- Definitional equality for `codiskOrbit`. -/
lemma codiskOrbit_def (Γ : Set (X →L[ℂ] X)) (x : X) :
    codiskOrbit Γ x = {y : X | ∃ α ∈ codisk, ∃ T ∈ Γ, α • T x = y} :=
  rfl

/-- Membership characterization for `codiskOrbit`. -/
@[simp, grind =]
lemma mem_codiskOrbit_iff {Γ : Set (X →L[ℂ] X)} {x y : X} :
    y ∈ codiskOrbit Γ x ↔ ∃ α ∈ codisk, ∃ T ∈ Γ, α • T x = y :=
  Iff.rfl

/-- If $\alpha \in \mathbb{U}$ and $T \in \Gamma$, then $\alpha \cdot T x$ belongs to
`codiskOrbit Γ x`. -/
lemma smul_apply_mem_codiskOrbit {Γ : Set (X →L[ℂ] X)} {x : X} {α : ℂ} {T : X →L[ℂ] X}
    (hα : α ∈ codisk) (hT : T ∈ Γ) :
    α • T x ∈ codiskOrbit Γ x :=
  ⟨α, hα, T, hT, rfl⟩

/-- Monotonicity of `codiskOrbit` in the operator set $\Gamma$. -/
lemma codiskOrbit_mono {Γ₁ Γ₂ : Set (X →L[ℂ] X)} (h : Γ₁ ⊆ Γ₂) (x : X) :
    codiskOrbit Γ₁ x ⊆ codiskOrbit Γ₂ x := by
  rintro _ ⟨α, hα, T, hT, rfl⟩
  exact ⟨α, hα, T, h hT, rfl⟩

/-- The codisk orbit of $0 \in X$ under any nonempty operator set $\Gamma$ is $\{0\}$. -/
lemma codiskOrbit_zero {Γ : Set (X →L[ℂ] X)} (hΓ : Γ.Nonempty) :
    codiskOrbit Γ 0 = {0} := by
  ext y
  rw [mem_codiskOrbit_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨α, _, T, _, rfl⟩
    simp
  · rintro rfl
    obtain ⟨T, hT⟩ := hΓ
    exact ⟨1, one_mem_codisk, T, hT, by simp⟩

/-- Because $1 \in \mathbb{U}$, the unscaled orbit $\{T x \mid T \in \Gamma\}$ is contained in
`codiskOrbit Γ x`. -/
lemma subset_codiskOrbit_of_one_mem (Γ : Set (X →L[ℂ] X)) (x : X) :
    {T x | T ∈ Γ} ⊆ codiskOrbit Γ x := by
  rintro _ ⟨T, hT, rfl⟩
  exact ⟨1, one_mem_codisk, T, hT, one_smul ℂ (T x)⟩

/-- A vector $x \in X$ is codiskcyclic for a set of operators $\Gamma$ if `codiskOrbit Γ x` is
dense in $X$. -/
def IsCodiskcyclicVector (Γ : Set (X →L[ℂ] X)) (x : X) : Prop :=
  Dense (codiskOrbit Γ x)

/-- Definitional equality for `IsCodiskcyclicVector`. -/
lemma isCodiskcyclicVector_def (Γ : Set (X →L[ℂ] X)) (x : X) :
    IsCodiskcyclicVector Γ x = Dense (codiskOrbit Γ x) :=
  rfl

/-- Equivalence characterizing `IsCodiskcyclicVector`. -/
@[simp, grind =]
lemma isCodiskcyclicVector_iff {Γ : Set (X →L[ℂ] X)} {x : X} :
    IsCodiskcyclicVector Γ x ↔ Dense (codiskOrbit Γ x) :=
  Iff.rfl

/-- The set $\mathbb{U}C(\Gamma)$ of all codiskcyclic vectors for $\Gamma$ in $X$. -/
def codiskcyclicVectors (Γ : Set (X →L[ℂ] X)) : Set X :=
  {x : X | IsCodiskcyclicVector Γ x}

/-- Definitional equality for `codiskcyclicVectors`. -/
lemma codiskcyclicVectors_def (Γ : Set (X →L[ℂ] X)) :
    codiskcyclicVectors Γ = {x : X | IsCodiskcyclicVector Γ x} :=
  rfl

/-- Membership characterization for `codiskcyclicVectors`. -/
@[simp, grind =]
lemma mem_codiskcyclicVectors_iff {Γ : Set (X →L[ℂ] X)} {x : X} :
    x ∈ codiskcyclicVectors Γ ↔ IsCodiskcyclicVector Γ x :=
  Iff.rfl

/-- A set of continuous linear operators $\Gamma \subseteq X \to_L[\mathbb{C}] X$ is codiskcyclic
if its set of codiskcyclic vectors `codiskcyclicVectors Γ` is nonempty. -/
def IsCodiskcyclicSet (Γ : Set (X →L[ℂ] X)) : Prop :=
  (codiskcyclicVectors Γ).Nonempty

/-- Definitional equality for `IsCodiskcyclicSet`. -/
lemma isCodiskcyclicSet_def (Γ : Set (X →L[ℂ] X)) :
    IsCodiskcyclicSet Γ = (codiskcyclicVectors Γ).Nonempty :=
  rfl

/-- Equivalence characterizing `IsCodiskcyclicSet`. -/
@[simp, grind =]
lemma isCodiskcyclicSet_iff {Γ : Set (X →L[ℂ] X)} :
    IsCodiskcyclicSet Γ ↔ ∃ x : X, IsCodiskcyclicVector Γ x :=
  Iff.rfl

/-- Every codiskcyclic set of operators on a complex topological module is nonempty. -/
lemma IsCodiskcyclicSet.nonempty {Γ : Set (X →L[ℂ] X)} (hΓ : IsCodiskcyclicSet Γ) :
    Γ.Nonempty := by
  obtain ⟨x, hx⟩ := isCodiskcyclicSet_iff.mp hΓ
  have hX : Nonempty X := ⟨0⟩
  obtain ⟨_, _, α, _, T, hT, rfl⟩ :=
    (isCodiskcyclicVector_iff.mp hx).inter_open_nonempty Set.univ isOpen_univ Set.univ_nonempty
  exact ⟨T, hT⟩

/-- On a nontrivial $T_1$ complex topological module $X$, the zero vector is never codiskcyclic for
any set of operators $\Gamma$. -/
lemma zero_notMem_codiskcyclicVectors [Nontrivial X] [T1Space X] (Γ : Set (X →L[ℂ] X)) :
    (0 : X) ∉ codiskcyclicVectors Γ := by
  intro h0
  rw [mem_codiskcyclicVectors_iff, isCodiskcyclicVector_iff] at h0
  have hsub : codiskOrbit Γ 0 ⊆ ({0} : Set X) := by
    rintro _ ⟨α, _, T, _, rfl⟩
    simp
  have hdense : Dense ({0} : Set X) := h0.mono hsub
  have huniv : ({0} : Set X) = Set.univ := by
    simpa [closure_singleton] using hdense.closure_eq
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact hx (Set.mem_singleton_iff.mp (huniv.symm ▸ Set.mem_univ x))

/-- A vector $x \in X$ is codiskcyclic for a single continuous linear operator
$T : X \to_L[\mathbb{C}] X$ if $\{\alpha \cdot (T^n)(x) \mid \alpha \in \mathbb{U},\,
n \in \mathbb{N}\}$ is dense in $X$. -/
def IsCodiskcyclicVectorCLM (T : X →L[ℂ] X) (x : X) : Prop :=
  Dense {y : X | ∃ α ∈ codisk, ∃ n : ℕ, α • (T ^ n) x = y}

/-- Definitional equality for `IsCodiskcyclicVectorCLM`. -/
lemma isCodiskcyclicVectorCLM_def (T : X →L[ℂ] X) (x : X) :
    IsCodiskcyclicVectorCLM T x =
      Dense {y : X | ∃ α ∈ codisk, ∃ n : ℕ, α • (T ^ n) x = y} :=
  rfl

/-- Equivalence characterizing `IsCodiskcyclicVectorCLM`. -/
@[simp, grind =]
lemma isCodiskcyclicVectorCLM_iff {T : X →L[ℂ] X} {x : X} :
    IsCodiskcyclicVectorCLM T x ↔
      Dense {y : X | ∃ α ∈ codisk, ∃ n : ℕ, α • (T ^ n) x = y} :=
  Iff.rfl

/-- A continuous linear operator $T : X \to_L[\mathbb{C}] X$ is codiskcyclic if it admits at least
one codiskcyclic vector in $X$. -/
def IsCodiskcyclicCLM (T : X →L[ℂ] X) : Prop :=
  ∃ x : X, IsCodiskcyclicVectorCLM T x

/-- Definitional equality for `IsCodiskcyclicCLM`. -/
lemma isCodiskcyclicCLM_def (T : X →L[ℂ] X) :
    IsCodiskcyclicCLM T = (∃ x : X, IsCodiskcyclicVectorCLM T x) :=
  rfl

/-- Equivalence characterizing `IsCodiskcyclicCLM`. -/
@[simp, grind =]
lemma isCodiskcyclicCLM_iff {T : X →L[ℂ] X} :
    IsCodiskcyclicCLM T ↔ ∃ x : X, IsCodiskcyclicVectorCLM T x :=
  Iff.rfl

/-- The set $\{T^n \mid n \in \mathbb{N}\}$ of nonnegative integer powers of a continuous linear
operator $T : X \to_L[\mathbb{C}] X$. -/
def powersSet (T : X →L[ℂ] X) : Set (X →L[ℂ] X) :=
  Set.range fun n : ℕ ↦ T ^ n

/-- Definitional equality for `powersSet`. -/
lemma powersSet_def (T : X →L[ℂ] X) :
    powersSet T = Set.range fun n : ℕ ↦ T ^ n :=
  rfl

/-- Membership characterization for `powersSet`. -/
@[simp, grind =]
lemma mem_powersSet_iff {T S : X →L[ℂ] X} :
    S ∈ powersSet T ↔ ∃ n : ℕ, T ^ n = S :=
  Iff.rfl

/-- A vector $x \in X$ is codiskcyclic for a single operator $T$ if and only if $x$ is a
codiskcyclic vector for `powersSet T`. -/
theorem isCodiskcyclicVectorCLM_iff_powersSet (T : X →L[ℂ] X) (x : X) :
    IsCodiskcyclicVectorCLM T x ↔ IsCodiskcyclicVector (powersSet T) x := by
  rw [isCodiskcyclicVectorCLM_iff, isCodiskcyclicVector_iff]
  suffices h : {y : X | ∃ α ∈ codisk, ∃ n : ℕ, α • (T ^ n) x = y} =
      codiskOrbit (powersSet T) x by rw [h]
  ext y
  rw [Set.mem_ofPred_eq, mem_codiskOrbit_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨α, hα, n, rfl⟩
    exact ⟨α, hα, T ^ n, ⟨n, rfl⟩, rfl⟩
  · rintro ⟨α, hα, _, ⟨n, rfl⟩, rfl⟩
    exact ⟨α, hα, n, rfl⟩

/-- A continuous linear operator $T : X \to_L[\mathbb{C}] X$ is codiskcyclic if and only if its
power set $\{T^n \mid n \in \mathbb{N}\}$ is a codiskcyclic set of operators. -/
theorem isCodiskcyclicCLM_iff_isCodiskcyclicSet_powersSet (T : X →L[ℂ] X) :
    IsCodiskcyclicCLM T ↔ IsCodiskcyclicSet (powersSet T) := by
  simp only [isCodiskcyclicCLM_iff, isCodiskcyclicSet_iff, isCodiskcyclicVectorCLM_iff_powersSet]

/-- Every hypercyclic vector $x$ of $T : X \to_L[\mathbb{C}] X$ is a codiskcyclic vector of $T$. -/
theorem IsHypercyclicVector.isCodiskcyclicVectorCLM {T : X →L[ℂ] X} {x : X}
    (hx : IsHypercyclicVector T x) :
    IsCodiskcyclicVectorCLM T x := by
  rw [isHypercyclicVector_iff] at hx
  rw [isCodiskcyclicVectorCLM_iff]
  refine hx.mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨1, one_mem_codisk, n, one_smul ℂ ((T ^ n) x)⟩

/-- Every hypercyclic continuous linear operator $T : X \to_L[\mathbb{C}] X$ is codiskcyclic. -/
theorem IsHypercyclic.isCodiskcyclicCLM {T : X →L[ℂ] X} (hT : IsHypercyclic T) :
    IsCodiskcyclicCLM T := by
  obtain ⟨x, hx⟩ := isHypercyclic_iff.mp hT
  exact isCodiskcyclicCLM_iff.mpr ⟨x, IsHypercyclicVector.isCodiskcyclicVectorCLM hx⟩

end Basic

/-! ### Rank-One Operator Set Construction -/

section CodiskSMulSet

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- The codisk-scaled subset $\mathbb{U}D = \{\alpha \cdot x \mid \alpha \in \mathbb{U},\,
x \in D\}$ associated with a subset $D \subseteq X$. -/
def codiskSMulSet (D : Set X) : Set X :=
  {z : X | ∃ α ∈ codisk, ∃ x ∈ D, α • x = z}

/-- Definitional equality for `codiskSMulSet`. -/
lemma codiskSMulSet_def (D : Set X) :
    codiskSMulSet D = {z : X | ∃ α ∈ codisk, ∃ x ∈ D, α • x = z} :=
  rfl

/-- Membership characterization for `codiskSMulSet`. -/
@[simp, grind =]
lemma mem_codiskSMulSet_iff {D : Set X} {z : X} :
    z ∈ codiskSMulSet D ↔ ∃ α ∈ codisk, ∃ x ∈ D, α • x = z :=
  Iff.rfl

end CodiskSMulSet

section RankOneExample

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [ContinuousSMul ℂ X]

/-- The rank-one continuous linear operator $T_x : y \mapsto f(y) \cdot x$ defined by a continuous
linear functional $f : X \to_L[\mathbb{C}] \mathbb{C}$ and a vector $x \in X$. -/
def rankOneCLM (f : X →L[ℂ] ℂ) (x : X) : X →L[ℂ] X :=
  f.smulRight x

/-- Definitional equality for `rankOneCLM`. -/
lemma rankOneCLM_def (f : X →L[ℂ] ℂ) (x : X) :
    rankOneCLM f x = f.smulRight x :=
  rfl

/-- Pointwise evaluation of `rankOneCLM`: `rankOneCLM f x y = f y • x`. -/
@[simp, grind =]
lemma rankOneCLM_apply (f : X →L[ℂ] ℂ) (x y : X) :
    rankOneCLM f x y = f y • x :=
  rfl

/-- The set $\{T_x \mid x \in D\}$ of rank-one operators $T_x(y) = f(y) \cdot x$ indexed by a
subset $D \subseteq X$. -/
def rankOneSet (f : X →L[ℂ] ℂ) (D : Set X) : Set (X →L[ℂ] X) :=
  rankOneCLM f '' D

/-- Definitional equality for `rankOneSet`. -/
lemma rankOneSet_def (f : X →L[ℂ] ℂ) (D : Set X) :
    rankOneSet f D = rankOneCLM f '' D :=
  rfl

/-- Membership characterization for `rankOneSet`. -/
@[simp, grind =]
lemma mem_rankOneSet_iff {f : X →L[ℂ] ℂ} {D : Set X} {T : X →L[ℂ] X} :
    T ∈ rankOneSet f D ↔ ∃ x ∈ D, rankOneCLM f x = T :=
  Iff.rfl

/-- For every $y \in X$, the codisk orbit of $y$ under `rankOneSet f D` equals the scalar multiple
$f(y) \cdot (\mathbb{U}D)$. -/
theorem codiskOrbit_rankOneSet_eq (f : X →L[ℂ] ℂ) (D : Set X) (y : X) :
    codiskOrbit (rankOneSet f D) y = f y • codiskSMulSet D := by
  ext z
  rw [mem_codiskOrbit_iff, Set.mem_smul_set]
  refine ⟨?_, ?_⟩
  · rintro ⟨α, hα, _, ⟨x, hxD, rfl⟩, rfl⟩
    refine ⟨α • x, ⟨α, hα, x, hxD, rfl⟩, ?_⟩
    rw [rankOneCLM_apply, smul_comm]
  · rintro ⟨_, ⟨α, hα, x, hxD, rfl⟩, rfl⟩
    refine ⟨α, hα, rankOneCLM f x, ⟨x, hxD, rfl⟩, ?_⟩
    rw [rankOneCLM_apply, smul_comm]

/-- Whenever $\|f(y)\| = 1$, the codisk orbit of $y$ under `rankOneSet f D` coincides with
`codiskSMulSet D`. -/
theorem codiskOrbit_rankOneSet_eq_codiskSMulSet_of_norm_eq_one
    {f : X →L[ℂ] ℂ} (D : Set X) {y : X} (hy : ‖f y‖ = 1) :
    codiskOrbit (rankOneSet f D) y = codiskSMulSet D := by
  ext z
  rw [codiskOrbit_rankOneSet_eq, Set.mem_smul_set, mem_codiskSMulSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨α, hα, x, hxD, rfl⟩, rfl⟩
    refine ⟨f y * α, ?_, x, hxD, mul_smul (f y) α x⟩
    rw [mem_codisk_iff, norm_mul, hy, one_mul]
    exact hα
  · rintro ⟨β, hβ, x, hxD, rfl⟩
    have hfy_ne : f y ≠ 0 := norm_ne_zero_iff.mp (hy ▸ one_ne_zero)
    refine ⟨((f y)⁻¹ * β) • x, ⟨(f y)⁻¹ * β, ?_, x, hxD, rfl⟩, ?_⟩
    · rw [mem_codisk_iff, norm_mul, norm_inv, hy, inv_one, one_mul]
      exact hβ
    · rw [← mul_smul, mul_inv_cancel_left₀ hfy_ne]

/-- If $\mathbb{U}D$ is dense in $X$ and $f(y) \ne 0$, then $y$ is a codiskcyclic vector for
`rankOneSet f D`. -/
theorem isCodiskcyclicVector_rankOneSet {f : X →L[ℂ] ℂ} {D : Set X} {y : X}
    (hD : Dense (codiskSMulSet D)) (hy : f y ≠ 0) :
    IsCodiskcyclicVector (rankOneSet f D) y := by
  rw [isCodiskcyclicVector_iff, codiskOrbit_rankOneSet_eq, dense_iff_closure_eq,
    closure_smul₀' hy, hD.closure_eq]
  ext z
  simp only [Set.mem_smul_set, Set.mem_univ, true_and, iff_true]
  exact ⟨(f y)⁻¹ • z, smul_inv_smul₀ hy z⟩

/-- If $f : X \to_L[\mathbb{C}] \mathbb{C}$ is a nonzero continuous linear functional and
$\mathbb{U}D$ is dense in $X$, then `rankOneSet f D` is a codiskcyclic set of operators on $X$. -/
theorem isCodiskcyclicSet_rankOneSet {f : X →L[ℂ] ℂ} {D : Set X}
    (hf : f ≠ 0) (hD : Dense (codiskSMulSet D)) :
    IsCodiskcyclicSet (rankOneSet f D) := by
  have hy : ∃ y : X, f y ≠ 0 := by
    by_contra! hall
    exact hf (ContinuousLinearMap.ext hall)
  obtain ⟨y, hfy⟩ := hy
  exact isCodiskcyclicSet_iff.mpr ⟨y, isCodiskcyclicVector_rankOneSet hD hfy⟩

end RankOneExample

/-! ### Norm Unboundedness of Codisk Orbits -/

section NormedSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X]

/-- On a nontrivial complex normed space $X$, if $x$ is a codiskcyclic vector for $\Gamma$, then the
family of norms $\{\|\alpha \cdot T x\| \mid (\alpha, T) \in \mathbb{U} \times \Gamma\}$ is not
bounded above in $\mathbb{R}$. -/
theorem not_bddAbove_norm_codiskOrbit_of_isCodiskcyclicVector {Γ : Set (X →L[ℂ] X)} {x : X}
    (hx : IsCodiskcyclicVector Γ x) :
    ¬ BddAbove ((fun p : ℂ × (X →L[ℂ] X) ↦ ‖p.1 • p.2 x‖) '' (codisk ×ˢ Γ)) := by
  rintro ⟨M, hM⟩
  let R : ℝ := max M 0 + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let z : X := ((R / ‖v‖ : ℝ) : ℂ) • v
  have hz_norm : ‖z‖ = R := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (div_pos hR_pos hv_pos).le,
      div_mul_cancel₀ R hv_pos.ne']
  have hsub : codiskOrbit Γ x ⊆ Metric.closedBall (0 : X) (max M 0) := by
    rintro _ ⟨α, hα, T, hT, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hM ⟨(α, T), ⟨hα, hT⟩, rfl⟩).trans (le_max_left M 0)
  have hcl : closure (codiskOrbit Γ x) ⊆ Metric.closedBall (0 : X) (max M 0) :=
    closure_minimal hsub Metric.isClosed_closedBall
  have hz_ball : z ∈ Metric.closedBall (0 : X) (max M 0) :=
    hcl ((isCodiskcyclicVector_iff.mp hx) z)
  rw [Metric.mem_closedBall, dist_zero_right, hz_norm] at hz_ball
  linarith

/-- On a nontrivial complex normed space $X$, if $x$ is a codiskcyclic vector for $\Gamma$, then
$\sup_{\alpha \in \mathbb{U}} \sup_{T \in \Gamma} \|\alpha \cdot T x\| = \infty$ in
$\mathbb{R}_{\ge 0}^\infty$. -/
theorem iSup_enorm_codiskOrbit_eq_top {Γ : Set (X →L[ℂ] X)} {x : X}
    (hx : IsCodiskcyclicVector Γ x) :
    (⨆ α ∈ codisk, ⨆ T ∈ Γ, (‖α • T x‖₊ : ℝ≥0∞)) = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  lift c to ℝ≥0 using hc.ne_top
  by_contra! hle
  refine not_bddAbove_norm_codiskOrbit_of_isCodiskcyclicVector hx ⟨(c : ℝ), ?_⟩
  rintro _ ⟨⟨α, T⟩, ⟨hα, hT⟩, rfl⟩
  have hterm : (‖α • T x‖₊ : ℝ≥0∞) ≤ (c : ℝ≥0∞) := by
    refine le_trans ?_ hle
    exact le_iSup₂_of_le α hα (le_iSup₂_of_le T hT le_rfl)
  exact_mod_cast ENNReal.coe_le_coe.mp hterm

end NormedSpace

/-! ### Commutant, Intertwining Operators, Quasi-Similarity, and Similarity -/

section Commutant

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]

/-- The commutant $\{\Gamma\}' = \{T \in X \to_L[\mathbb{C}] X \mid \forall S \in \Gamma,\,
S \circ T = T \circ S\}$ of a set of operators $\Gamma$. -/
def commutantSet (Γ : Set (X →L[ℂ] X)) : Set (X →L[ℂ] X) :=
  {T : X →L[ℂ] X | ∀ S ∈ Γ, S.comp T = T.comp S}

/-- Definitional equality for `commutantSet`. -/
lemma commutantSet_def (Γ : Set (X →L[ℂ] X)) :
    commutantSet Γ = {T : X →L[ℂ] X | ∀ S ∈ Γ, S.comp T = T.comp S} :=
  rfl

/-- Membership characterization for `commutantSet`. -/
@[simp, grind =]
lemma mem_commutantSet_iff {Γ : Set (X →L[ℂ] X)} {T : X →L[ℂ] X} :
    T ∈ commutantSet Γ ↔ ∀ S ∈ Γ, S.comp T = T.comp S :=
  Iff.rfl

/-- If $T : X \to_L[\mathbb{C}] X$ has dense range and commutes with every operator in $\Gamma$,
then $T$ maps every codiskcyclic vector of $\Gamma$ to a codiskcyclic vector of $\Gamma$. -/
theorem mem_codiskcyclicVectors_apply_of_mem_commutantSet {Γ : Set (X →L[ℂ] X)} {T : X →L[ℂ] X}
    {x : X} (hd : Dense (Set.range T)) (hT : T ∈ commutantSet Γ)
    (hx : x ∈ codiskcyclicVectors Γ) :
    T x ∈ codiskcyclicVectors Γ := by
  rw [mem_codiskcyclicVectors_iff, isCodiskcyclicVector_iff, dense_iff_inter_open]
  intro O hO hOne
  obtain ⟨_, ⟨hTO, y, rfl⟩⟩ := hd.inter_open_nonempty O hO hOne
  have hpre_open : IsOpen (T ⁻¹' O) := hO.preimage T.continuous
  have hpre_ne : (T ⁻¹' O).Nonempty := ⟨y, hTO⟩
  obtain ⟨_, hwO, α, hα, S, hS, rfl⟩ :=
    (isCodiskcyclicVector_iff.mp (mem_codiskcyclicVectors_iff.mp hx)).inter_open_nonempty
      (T ⁻¹' O) hpre_open hpre_ne
  have hcomm : S (T x) = T (S x) :=
    DFunLike.congr_fun (mem_commutantSet_iff.mp hT S hS) x
  refine ⟨α • S (T x), ?_, ⟨α, hα, S, hS, rfl⟩⟩
  rw [hcomm, ← map_smul]
  exact hwO

end Commutant

section QuasiSimilarity

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]

/-- A continuous linear operator $\varphi : X \to_L[\mathbb{C}] Y$ intertwines operator sets
$\Gamma \subseteq X \to_L[\mathbb{C}] X$ and $\Gamma_1 \subseteq Y \to_L[\mathbb{C}] Y$ if for every
$T \in \Gamma$ there exists $S \in \Gamma_1$ such that $S \circ \varphi = \varphi \circ T$. -/
def IntertwinesSet (φ : X →L[ℂ] Y) (Γ : Set (X →L[ℂ] X)) (Γ₁ : Set (Y →L[ℂ] Y)) : Prop :=
  ∀ T ∈ Γ, ∃ S ∈ Γ₁, S.comp φ = φ.comp T

/-- Definitional equality for `IntertwinesSet`. -/
lemma intertwinesSet_def (φ : X →L[ℂ] Y) (Γ : Set (X →L[ℂ] X)) (Γ₁ : Set (Y →L[ℂ] Y)) :
    IntertwinesSet φ Γ Γ₁ = (∀ T ∈ Γ, ∃ S ∈ Γ₁, S.comp φ = φ.comp T) :=
  rfl

/-- Equivalence characterizing `IntertwinesSet`. -/
@[simp, grind =]
lemma intertwinesSet_iff {φ : X →L[ℂ] Y} {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)} :
    IntertwinesSet φ Γ Γ₁ ↔ ∀ T ∈ Γ, ∃ S ∈ Γ₁, S.comp φ = φ.comp T :=
  Iff.rfl

/-- Two operator sets $\Gamma$ on $X$ and $\Gamma_1$ on $Y$ are quasi-similar if there exists a
continuous linear operator $\varphi : X \to_L[\mathbb{C}] Y$ with dense range intertwining $\Gamma$
into $\Gamma_1$. -/
def AreQuasiSimilar (Γ : Set (X →L[ℂ] X)) (Γ₁ : Set (Y →L[ℂ] Y)) : Prop :=
  ∃ φ : X →L[ℂ] Y, Dense (Set.range φ) ∧ IntertwinesSet φ Γ Γ₁

/-- Definitional equality for `AreQuasiSimilar`. -/
lemma areQuasiSimilar_def (Γ : Set (X →L[ℂ] X)) (Γ₁ : Set (Y →L[ℂ] Y)) :
    AreQuasiSimilar Γ Γ₁ = (∃ φ : X →L[ℂ] Y, Dense (Set.range φ) ∧ IntertwinesSet φ Γ Γ₁) :=
  rfl

/-- Equivalence characterizing `AreQuasiSimilar`. -/
@[simp, grind =]
lemma areQuasiSimilar_iff {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)} :
    AreQuasiSimilar Γ Γ₁ ↔ ∃ φ : X →L[ℂ] Y, Dense (Set.range φ) ∧ IntertwinesSet φ Γ Γ₁ :=
  Iff.rfl

/-- Two operator sets $\Gamma$ on $X$ and $\Gamma_1$ on $Y$ are similar if there exists a continuous
linear equivalence $\varphi : X \simeq_L[\mathbb{C}] Y$ intertwining $\Gamma$ with $\Gamma_1$ in
both directions. -/
def AreSimilar (Γ : Set (X →L[ℂ] X)) (Γ₁ : Set (Y →L[ℂ] Y)) : Prop :=
  ∃ φ : X ≃L[ℂ] Y, IntertwinesSet (φ : X →L[ℂ] Y) Γ Γ₁ ∧
    IntertwinesSet (φ.symm : Y →L[ℂ] X) Γ₁ Γ

/-- Definitional equality for `AreSimilar`. -/
lemma areSimilar_def (Γ : Set (X →L[ℂ] X)) (Γ₁ : Set (Y →L[ℂ] Y)) :
    AreSimilar Γ Γ₁ = (∃ φ : X ≃L[ℂ] Y, IntertwinesSet (φ : X →L[ℂ] Y) Γ Γ₁ ∧
      IntertwinesSet (φ.symm : Y →L[ℂ] X) Γ₁ Γ) :=
  rfl

/-- Equivalence characterizing `AreSimilar`. -/
@[simp, grind =]
lemma areSimilar_iff {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)} :
    AreSimilar Γ Γ₁ ↔ ∃ φ : X ≃L[ℂ] Y, IntertwinesSet (φ : X →L[ℂ] Y) Γ Γ₁ ∧
      IntertwinesSet (φ.symm : Y →L[ℂ] X) Γ₁ Γ :=
  Iff.rfl

/-- Similarity of operator sets is symmetric. -/
theorem AreSimilar.symm {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)}
    (h : AreSimilar Γ Γ₁) : AreSimilar Γ₁ Γ := by
  obtain ⟨φ, h₁, h₂⟩ := areSimilar_iff.mp h
  exact areSimilar_iff.mpr ⟨φ.symm, h₂, h₁⟩

/-- Similar operator sets are quasi-similar. -/
theorem AreSimilar.areQuasiSimilar {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)}
    (h : AreSimilar Γ Γ₁) : AreQuasiSimilar Γ Γ₁ := by
  obtain ⟨φ, h₁, _⟩ := areSimilar_iff.mp h
  exact areQuasiSimilar_iff.mpr ⟨(φ : X →L[ℂ] Y), φ.surjective.denseRange, h₁⟩

/-- If $\varphi : X \to_L[\mathbb{C}] Y$ has dense range and intertwines $\Gamma$ into $\Gamma_1$,
then $\varphi(\mathbb{U}C(\Gamma)) \subseteq \mathbb{U}C(\Gamma_1)$. -/
theorem image_codiskcyclicVectors_subset_of_intertwinesSet {φ : X →L[ℂ] Y}
    {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)}
    (hd : Dense (Set.range φ)) (hφ : IntertwinesSet φ Γ Γ₁) :
    φ '' codiskcyclicVectors Γ ⊆ codiskcyclicVectors Γ₁ := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_codiskcyclicVectors_iff, isCodiskcyclicVector_iff, dense_iff_inter_open]
  intro O hO hOne
  obtain ⟨_, ⟨hφO, z, rfl⟩⟩ := hd.inter_open_nonempty O hO hOne
  obtain ⟨_, hwO, α, hα, T, hT, rfl⟩ :=
    (isCodiskcyclicVector_iff.mp (mem_codiskcyclicVectors_iff.mp hx)).inter_open_nonempty
      (φ ⁻¹' O) (hO.preimage φ.continuous) ⟨z, hφO⟩
  obtain ⟨S, hS, hcomp⟩ := intertwinesSet_iff.mp hφ T hT
  have heq : S (φ x) = φ (T x) := DFunLike.congr_fun hcomp x
  refine ⟨α • S (φ x), ?_, ⟨α, hα, S, hS, rfl⟩⟩
  rw [heq, ← map_smul]
  exact hwO

/-- Codiskcyclicity of operator sets is preserved forward under quasi-similarity. -/
theorem AreQuasiSimilar.isCodiskcyclicSet {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)}
    (h : AreQuasiSimilar Γ Γ₁) (hΓ : IsCodiskcyclicSet Γ) :
    IsCodiskcyclicSet Γ₁ := by
  obtain ⟨φ, hd, hφ⟩ := areQuasiSimilar_iff.mp h
  obtain ⟨x, hx⟩ := isCodiskcyclicSet_iff.mp hΓ
  refine isCodiskcyclicSet_iff.mpr ⟨φ x, ?_⟩
  exact mem_codiskcyclicVectors_iff.mp
    (image_codiskcyclicVectors_subset_of_intertwinesSet hd hφ ⟨x, hx, rfl⟩)

/-- Similar operator sets are simultaneously codiskcyclic or non-codiskcyclic. -/
theorem AreSimilar.isCodiskcyclicSet_iff {Γ : Set (X →L[ℂ] X)} {Γ₁ : Set (Y →L[ℂ] Y)}
    (h : AreSimilar Γ Γ₁) :
    IsCodiskcyclicSet Γ ↔ IsCodiskcyclicSet Γ₁ :=
  ⟨h.areQuasiSimilar.isCodiskcyclicSet, h.symm.areQuasiSimilar.isCodiskcyclicSet⟩

end QuasiSimilarity

/-! ### Positive Real Rescaling of Operator Sets -/

section RealScaling

/-- On any complex module $X$ whose $\mathbb{R}$-module structure forms a scalar tower through
$\mathbb{C}$, scalar multiplication by $(r : \mathbb{C})$ agrees with real scalar multiplication by
$r$. -/
lemma ofReal_smul_eq_real_smul {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X]
    [IsScalarTower ℝ ℂ X] (r : ℝ) (x : X) :
    (r : ℂ) • x = r • x := by
  calc
    (r : ℂ) • x = (r • (1 : ℂ)) • x := by rw [Complex.real_smul, mul_one]
    _ = r • (1 : ℂ) • x := smul_assoc r (1 : ℂ) x
    _ = r • x := by rw [one_smul]

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [ContinuousConstSMul ℂ X]

/-- Rescaling each operator $T \in \Gamma$ by a real weight $c(T)$ (acting via the canonical
embedding $\mathbb{R} \hookrightarrow \mathbb{C}$), forming $\{(c(T) : \mathbb{C}) \cdot T \mid
T \in \Gamma\}$. -/
def realScaleSet (c : (X →L[ℂ] X) → ℝ) (Γ : Set (X →L[ℂ] X)) : Set (X →L[ℂ] X) :=
  (fun T ↦ (c T : ℂ) • T) '' Γ

/-- Definitional equality for `realScaleSet`. -/
lemma realScaleSet_def (c : (X →L[ℂ] X) → ℝ) (Γ : Set (X →L[ℂ] X)) :
    realScaleSet c Γ = (fun T ↦ (c T : ℂ) • T) '' Γ :=
  rfl

/-- Membership characterization for `realScaleSet`. -/
@[simp, grind =]
lemma mem_realScaleSet_iff {c : (X →L[ℂ] X) → ℝ} {Γ : Set (X →L[ℂ] X)} {S : X →L[ℂ] X} :
    S ∈ realScaleSet c Γ ↔ ∃ T ∈ Γ, (c T : ℂ) • T = S :=
  Iff.rfl

/-- When $X$ carries an $\mathbb{R}$-action compatible with $\mathbb{C}$, `realScaleSet c Γ` agrees
with the direct $\mathbb{R}$-scalar image `(fun T ↦ c T • T) '' Γ`. -/
lemma realScaleSet_eq_smul_image [Module ℝ X] [IsScalarTower ℝ ℂ X] [SMulCommClass ℂ ℝ X]
    [ContinuousConstSMul ℝ X] (c : (X →L[ℂ] X) → ℝ) (Γ : Set (X →L[ℂ] X)) :
    realScaleSet c Γ = (fun T ↦ c T • T) '' Γ := by
  ext S
  simp only [mem_realScaleSet_iff, Set.mem_image]
  refine ⟨?_, ?_⟩ <;> rintro ⟨T, hT, rfl⟩ <;> refine ⟨T, hT, ?_⟩ <;> ext x
  · exact (ofReal_smul_eq_real_smul (c T) (T x)).symm
  · exact ofReal_smul_eq_real_smul (c T) (T x)

/-- If $0 < k(T) \le c(T)$ for every $T \in \Gamma$, then the codisk orbit of any vector $x$ under
$\{c_T T \mid T \in \Gamma\}$ is contained in the codisk orbit of $x$ under
$\{k_T T \mid T \in \Gamma\}$. -/
theorem codiskOrbit_scaleSet_subset_of_le {c k : (X →L[ℂ] X) → ℝ} {Γ : Set (X →L[ℂ] X)}
    (hkc : ∀ T ∈ Γ, 0 < k T ∧ k T ≤ c T) (x : X) :
    codiskOrbit ((fun T ↦ (c T : ℂ) • T) '' Γ) x ⊆
      codiskOrbit ((fun T ↦ (k T : ℂ) • T) '' Γ) x := by
  rintro _ ⟨α, hα, _, ⟨T, hT, rfl⟩, rfl⟩
  obtain ⟨hk_pos, hle⟩ := hkc T hT
  have hdiv_ge_one : 1 ≤ c T / k T := (one_le_div hk_pos).mpr hle
  let β : ℂ := α * ((c T / k T : ℝ) : ℂ)
  have hβ : β ∈ codisk := by
    rw [mem_codisk_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans hdiv_ge_one)]
    exact one_le_mul_of_one_le_of_one_le hα hdiv_ge_one
  refine ⟨β, hβ, (k T : ℂ) • T, ⟨T, hT, rfl⟩, ?_⟩
  have hk_ne : (k T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
  simp only [β, _root_.smul_apply, ← mul_smul]
  congr 1
  rw [Complex.ofReal_div, mul_assoc, div_mul_cancel₀ _ hk_ne]

/-- `codiskOrbit_scaleSet_subset_of_le` phrased via `realScaleSet`. -/
theorem codiskOrbit_realScaleSet_subset_of_le {c k : (X →L[ℂ] X) → ℝ} {Γ : Set (X →L[ℂ] X)}
    (hkc : ∀ T ∈ Γ, 0 < k T ∧ k T ≤ c T) (x : X) :
    codiskOrbit (realScaleSet c Γ) x ⊆ codiskOrbit (realScaleSet k Γ) x :=
  codiskOrbit_scaleSet_subset_of_le hkc x

/-- If $\{c_T T \mid T \in \Gamma\}$ is codiskcyclic and $0 < k(T) \le c(T)$ for all $T \in \Gamma$,
then $\{k_T T \mid T \in \Gamma\}$ is also codiskcyclic. -/
theorem isCodiskcyclicSet_scaleSet_of_le {c k : (X →L[ℂ] X) → ℝ} {Γ : Set (X →L[ℂ] X)}
    (hkc : ∀ T ∈ Γ, 0 < k T ∧ k T ≤ c T)
    (hΓ : IsCodiskcyclicSet ((fun T ↦ (c T : ℂ) • T) '' Γ)) :
    IsCodiskcyclicSet ((fun T ↦ (k T : ℂ) • T) '' Γ) := by
  obtain ⟨x, hx⟩ := isCodiskcyclicSet_iff.mp hΓ
  exact isCodiskcyclicSet_iff.mpr
    ⟨x, isCodiskcyclicVector_iff.mpr
      ((isCodiskcyclicVector_iff.mp hx).mono (codiskOrbit_scaleSet_subset_of_le hkc x))⟩

/-- `isCodiskcyclicSet_scaleSet_of_le` phrased via `realScaleSet`. -/
theorem isCodiskcyclicSet_realScaleSet_of_le {c k : (X →L[ℂ] X) → ℝ} {Γ : Set (X →L[ℂ] X)}
    (hkc : ∀ T ∈ Γ, 0 < k T ∧ k T ≤ c T) (hΓ : IsCodiskcyclicSet (realScaleSet c Γ)) :
    IsCodiskcyclicSet (realScaleSet k Γ) :=
  isCodiskcyclicSet_scaleSet_of_le hkc hΓ

end RealScaling

/-! ### Finite Direct Sums of Operator Sets -/

section FiniteProduct

variable {n : ℕ} {X : Fin n → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
  [∀ i, TopologicalSpace (X i)]

/-- The finite direct sum $\bigoplus_{i=1}^n \Gamma_i$ of operator sets $\Gamma_i \subseteq
X_i \to_L[\mathbb{C}] X_i$, acting coordinatewise on the product topological vector space
$\prod_{i : \mathrm{Fin}\,n} X_i$. -/
def piOperatorSet (Γ : ∀ i : Fin n, Set (X i →L[ℂ] X i)) :
    Set ((∀ i : Fin n, X i) →L[ℂ] (∀ i : Fin n, X i)) :=
  {T | ∃ S : ∀ i : Fin n, X i →L[ℂ] X i,
    (∀ i : Fin n, S i ∈ Γ i) ∧
      T = ContinuousLinearMap.pi fun i : Fin n ↦ (S i).comp (ContinuousLinearMap.proj i)}

/-- Definitional equality for `piOperatorSet`. -/
lemma piOperatorSet_def (Γ : ∀ i : Fin n, Set (X i →L[ℂ] X i)) :
    piOperatorSet Γ =
      {T | ∃ S : ∀ i : Fin n, X i →L[ℂ] X i,
        (∀ i : Fin n, S i ∈ Γ i) ∧
          T = ContinuousLinearMap.pi fun i : Fin n ↦ (S i).comp (ContinuousLinearMap.proj i)} :=
  rfl

/-- Membership characterization for `piOperatorSet`. -/
@[simp, grind =]
lemma mem_piOperatorSet_iff {Γ : ∀ i : Fin n, Set (X i →L[ℂ] X i)}
    {T : (∀ i : Fin n, X i) →L[ℂ] (∀ i : Fin n, X i)} :
    T ∈ piOperatorSet Γ ↔
      ∃ S : ∀ i : Fin n, X i →L[ℂ] X i,
        (∀ i : Fin n, S i ∈ Γ i) ∧
          T = ContinuousLinearMap.pi fun i : Fin n ↦ (S i).comp (ContinuousLinearMap.proj i) :=
  Iff.rfl

private lemma surjective_proj (j : Fin n) :
    Function.Surjective (ContinuousLinearMap.proj (R := ℂ) (φ := X) j) := fun y ↦
  ⟨Function.update 0 j y, by simp⟩

/-- For every coordinate $j \in \mathrm{Fin}\,n$, `piOperatorSet Γ` is quasi-similar to $\Gamma_j$
via the canonical coordinate projection `ContinuousLinearMap.proj j`. -/
theorem areQuasiSimilar_piOperatorSet_proj (Γ : ∀ i : Fin n, Set (X i →L[ℂ] X i)) (j : Fin n) :
    AreQuasiSimilar (piOperatorSet Γ) (Γ j) := by
  refine areQuasiSimilar_iff.mpr
    ⟨ContinuousLinearMap.proj (R := ℂ) (φ := X) j, (surjective_proj j).denseRange, ?_⟩
  rw [intertwinesSet_iff]
  rintro _ ⟨S, hS, rfl⟩
  exact ⟨S j, hS j, rfl⟩

/-- Every coordinate $x_j$ of a codiskcyclic vector $x \in \mathbb{U}C(\bigoplus_{i=1}^n \Gamma_i)$
is a codiskcyclic vector of $\Gamma_j$. -/
theorem eval_mem_codiskcyclicVectors_of_mem_piOperatorSet
    {Γ : ∀ i : Fin n, Set (X i →L[ℂ] X i)} {x : ∀ i : Fin n, X i}
    (hx : x ∈ codiskcyclicVectors (piOperatorSet Γ)) (j : Fin n) :
    x j ∈ codiskcyclicVectors (Γ j) := by
  let φ : (∀ i : Fin n, X i) →L[ℂ] X j := ContinuousLinearMap.proj (R := ℂ) (φ := X) j
  have hφ : IntertwinesSet φ (piOperatorSet Γ) (Γ j) := by
    rw [intertwinesSet_iff]
    rintro _ ⟨S, hS, rfl⟩
    exact ⟨S j, hS j, rfl⟩
  exact image_codiskcyclicVectors_subset_of_intertwinesSet (φ := φ)
    (surjective_proj j).denseRange hφ ⟨x, hx, rfl⟩

/-- If the finite direct sum `piOperatorSet Γ` is codiskcyclic on $\prod_{i=1}^n X_i$, then each
factor $\Gamma_j$ is codiskcyclic on $X_j$. -/
theorem isCodiskcyclicSet_of_piOperatorSet {Γ : ∀ i : Fin n, Set (X i →L[ℂ] X i)}
    (hΓ : IsCodiskcyclicSet (piOperatorSet Γ)) (j : Fin n) :
    IsCodiskcyclicSet (Γ j) :=
  (areQuasiSimilar_piOperatorSet_proj Γ j).isCodiskcyclicSet hΓ

end FiniteProduct

/-! ### Countable-Basis Representation, $G_\delta$ Regularity, and Punctured-Disk Sharpness -/

section CountableBasisAndGDelta

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]

private lemma codiskOrbit_inter_nonempty_iff {Γ : Set (X →L[ℂ] X)} {x : X} {V : Set X} :
    (V ∩ codiskOrbit Γ x).Nonempty ↔
      x ∈ ⋃ β ∈ puncturedClosedUnitDisk, ⋃ T ∈ Γ, T ⁻¹' (β • V) := by
  simp only [Set.Nonempty, Set.mem_inter_iff, mem_codiskOrbit_iff, Set.mem_iUnion,
    Set.mem_preimage, Set.mem_smul_set]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hyV, α, hα, T, hT, rfl⟩
    refine ⟨α⁻¹, inv_mem_puncturedClosedUnitDisk_iff.mpr hα, T, hT, α • T x, hyV, ?_⟩
    exact inv_smul_smul₀ (ne_zero_of_mem_codisk hα) (T x)
  · rintro ⟨β, hβ, T, hT, y, hyV, hy⟩
    refine ⟨y, hyV, β⁻¹, inv_mem_codisk_of_mem_puncturedClosedUnitDisk hβ, T, hT, ?_⟩
    rw [← hy, inv_smul_smul₀ (ne_zero_of_mem_puncturedClosedUnitDisk hβ)]

/-- For any countable topological basis $(U_n)_{n \in \mathbb{N}}$ of nonempty open subsets of $X$,
the set of codiskcyclic vectors $\mathbb{U}C(\Gamma)$ equals
$\bigcap_{n \in \mathbb{N}} \bigcup_{\beta \in \mathbb{D} \setminus \{0\}} \bigcup_{T \in \Gamma}
T^{-1}(\beta \cdot U_n)$. -/
theorem codiskcyclicVectors_eq_iInter_puncturedClosedUnitDisk (Γ : Set (X →L[ℂ] X))
    {U : ℕ → Set X} (hb : TopologicalSpace.IsTopologicalBasis (Set.range U))
    (hne : ∀ n : ℕ, (U n).Nonempty) :
    codiskcyclicVectors Γ =
      ⋂ n : ℕ, ⋃ β ∈ puncturedClosedUnitDisk, ⋃ T ∈ Γ, T ⁻¹' (β • U n) := by
  ext x
  rw [mem_codiskcyclicVectors_iff, isCodiskcyclicVector_iff, hb.dense_iff, Set.mem_iInter]
  refine ⟨fun hx n ↦ ?_, fun hx V hV hVne ↦ ?_⟩
  · rw [← codiskOrbit_inter_nonempty_iff]
    exact hx (U n) ⟨n, rfl⟩ (hne n)
  · obtain ⟨n, rfl⟩ := hV
    rw [codiskOrbit_inter_nonempty_iff]
    exact hx n

/-- On any second-countable complex topological module $X$ with continuous scalar multiplication,
the set of codiskcyclic vectors $\mathbb{U}C(\Gamma)$ is a $G_\delta$ subset of $X$. -/
theorem isGδ_codiskcyclicVectors [SecondCountableTopology X] [ContinuousSMul ℂ X]
    (Γ : Set (X →L[ℂ] X)) :
    IsGδ (codiskcyclicVectors Γ) := by
  let B : Set (Set X) := {V : Set X | V ∈ TopologicalSpace.countableBasis X ∧ V.Nonempty}
  have hB_cnt : B.Countable := (TopologicalSpace.countable_countableBasis X).mono fun _ h ↦ h.1
  have : Countable B := hB_cnt.to_subtype
  have heq : codiskcyclicVectors Γ =
      ⋂ b : B, ⋃ β ∈ puncturedClosedUnitDisk, ⋃ T ∈ Γ, T ⁻¹' (β • b.1) := by
    ext x
    rw [mem_codiskcyclicVectors_iff, isCodiskcyclicVector_iff,
      (TopologicalSpace.isBasis_countableBasis X).dense_iff, Set.mem_iInter]
    refine ⟨fun hx ⟨V, hV, hVne⟩ ↦ ?_, fun hx V hV hVne ↦ ?_⟩
    · change x ∈ ⋃ β ∈ puncturedClosedUnitDisk, ⋃ T ∈ Γ, T ⁻¹' (β • V)
      rw [← codiskOrbit_inter_nonempty_iff]
      exact hx V hV hVne
    · rw [codiskOrbit_inter_nonempty_iff]
      exact hx ⟨V, hV, hVne⟩
  rw [heq]
  refine IsGδ.iInter_of_isOpen fun b ↦ isOpen_biUnion fun β hβ ↦ isOpen_biUnion fun T _ ↦ ?_
  have hopen_b : IsOpen b.1 := (TopologicalSpace.isBasis_countableBasis X).isOpen b.2.1
  exact (hopen_b.smul₀ (ne_zero_of_mem_puncturedClosedUnitDisk hβ)).preimage T.continuous

end CountableBasisAndGDelta

section UnpuncturedDiskCounterexample

/-- Concrete countable set of dyadic contractions $\{(2^{-1})^n \cdot \mathrm{id}_{\mathbb{C}} \mid
n \in \mathbb{N}\}$ on the one-dimensional complex Banach space $\mathbb{C}$. -/
def dyadicScaleIdSet : Set (ℂ →L[ℂ] ℂ) :=
  Set.range fun n : ℕ ↦ ((2⁻¹ : ℂ) ^ n) • ContinuousLinearMap.id ℂ ℂ

/-- Definitional equality for `dyadicScaleIdSet`. -/
lemma dyadicScaleIdSet_def :
    dyadicScaleIdSet = Set.range fun n : ℕ ↦ ((2⁻¹ : ℂ) ^ n) • ContinuousLinearMap.id ℂ ℂ :=
  rfl

/-- Membership characterization for `dyadicScaleIdSet`. -/
@[simp, grind =]
lemma mem_dyadicScaleIdSet_iff {T : ℂ →L[ℂ] ℂ} :
    T ∈ dyadicScaleIdSet ↔ ∃ n : ℕ, ((2⁻¹ : ℂ) ^ n) • ContinuousLinearMap.id ℂ ℂ = T :=
  Iff.rfl

private lemma mem_codiskOrbit_dyadicScaleIdSet_of_ne_zero {w z : ℂ} (hw : w ≠ 0) (hz : z ≠ 0) :
    z ∈ codiskOrbit dyadicScaleIdSet w := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let n : ℕ := ⌈(‖z‖ * ‖w‖⁻¹)⁻¹⌉₊
  have hn_ge : (‖z‖ * ‖w‖⁻¹)⁻¹ ≤ (n : ℝ) := Nat.le_ceil _
  have hpow_ge : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_pow_self (a := 2) (by decide)).le
  let α : ℂ := (2 : ℂ) ^ n * z * w⁻¹
  have hα : α ∈ codisk := by
    rw [mem_codisk_iff]
    have hnorm : ‖α‖ = (2 : ℝ) ^ n * (‖z‖ * ‖w‖⁻¹) := by
      simp [α, mul_assoc]
    rw [hnorm]
    have hprod_pos : 0 < ‖z‖ * ‖w‖⁻¹ := mul_pos hz_pos (inv_pos.mpr hw_pos)
    calc
      (1 : ℝ) = (‖z‖ * ‖w‖⁻¹)⁻¹ * (‖z‖ * ‖w‖⁻¹) := (inv_mul_cancel₀ hprod_pos.ne').symm
      _ ≤ (2 : ℝ) ^ n * (‖z‖ * ‖w‖⁻¹) :=
        mul_le_mul_of_nonneg_right (hn_ge.trans hpow_ge) hprod_pos.le
  refine ⟨α, hα, ((2⁻¹ : ℂ) ^ n) • ContinuousLinearMap.id ℂ ℂ, ⟨n, rfl⟩, ?_⟩
  simp only [α, _root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  calc
    (2 : ℂ) ^ n * z * w⁻¹ * ((2⁻¹ : ℂ) ^ n * w)
      = ((2 : ℂ) * 2⁻¹) ^ n * (z * (w⁻¹ * w)) := by rw [mul_pow]; ring
    _ = z := by simp [hw]

/-- Every nonzero complex number $w \in \mathbb{C}$ is a codiskcyclic vector for
`dyadicScaleIdSet`. -/
theorem isCodiskcyclicVector_dyadicScaleIdSet_of_ne_zero {w : ℂ} (hw : w ≠ 0) :
    IsCodiskcyclicVector dyadicScaleIdSet w := by
  rw [isCodiskcyclicVector_iff, Metric.dense_iff]
  intro z ε hε
  by_cases hz : z = 0
  · subst hz
    have hhalf_ne : ((ε / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    refine ⟨((ε / 2 : ℝ) : ℂ), ?_, mem_codiskOrbit_dyadicScaleIdSet_of_ne_zero hw hhalf_ne⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    linarith
  · exact ⟨z, Metric.mem_ball_self hε, mem_codiskOrbit_dyadicScaleIdSet_of_ne_zero hw hz⟩

/-- The unit scalar $1 \in \mathbb{C}$ is a codiskcyclic vector for `dyadicScaleIdSet`. -/
theorem isCodiskcyclicVector_dyadicScaleIdSet_one :
    IsCodiskcyclicVector dyadicScaleIdSet (1 : ℂ) :=
  isCodiskcyclicVector_dyadicScaleIdSet_of_ne_zero one_ne_zero

/-- `dyadicScaleIdSet` is a codiskcyclic set of continuous linear operators on $\mathbb{C}$. -/
theorem isCodiskcyclicSet_dyadicScaleIdSet :
    IsCodiskcyclicSet dyadicScaleIdSet :=
  isCodiskcyclicSet_iff.mpr ⟨1, isCodiskcyclicVector_dyadicScaleIdSet_one⟩

/-- For any family $(U_n)_{n \in \mathbb{N}}$ of nonempty subsets of $\mathbb{C}$, the origin
$0 \in \mathbb{C}$ belongs to the unpunctured intersection
$\bigcap_{n \in \mathbb{N}} \bigcup_{\beta \in \mathbb{D}} \bigcup_{T \in \Gamma_0}
T^{-1}(\beta \cdot U_n)$ via $\beta = 0 \in \mathbb{D}$. -/
theorem zero_mem_iInter_closedUnitDisk_dyadicScaleIdSet {U : ℕ → Set ℂ}
    (hne : ∀ n : ℕ, (U n).Nonempty) :
    (0 : ℂ) ∈
      ⋂ n : ℕ, ⋃ β ∈ closedUnitDisk, ⋃ T ∈ dyadicScaleIdSet, T ⁻¹' (β • U n) := by
  rw [Set.mem_iInter]
  intro n
  obtain ⟨u, hu⟩ := hne n
  refine Set.mem_biUnion zero_mem_closedUnitDisk ?_
  refine Set.mem_biUnion ⟨0, rfl⟩ ?_
  rw [Set.mem_preimage, map_zero]
  exact ⟨u, hu, zero_smul ℂ u⟩

/-- For any family $(U_n)_{n \in \mathbb{N}}$ of nonempty subsets of $\mathbb{C}$ (in particular,
every countable basis of nonempty open sets), `codiskcyclicVectors dyadicScaleIdSet` is strictly
smaller than the unpunctured intersection over `closedUnitDisk`. -/
theorem codiskcyclicVectors_dyadicScaleIdSet_ne_iInter_closedUnitDisk {U : ℕ → Set ℂ}
    (hne : ∀ n : ℕ, (U n).Nonempty) :
    codiskcyclicVectors dyadicScaleIdSet ≠
      ⋂ n : ℕ, ⋃ β ∈ closedUnitDisk, ⋃ T ∈ dyadicScaleIdSet, T ⁻¹' (β • U n) := by
  intro heq
  have h0_not : (0 : ℂ) ∉ codiskcyclicVectors dyadicScaleIdSet :=
    zero_notMem_codiskcyclicVectors dyadicScaleIdSet
  rw [heq] at h0_not
  exact h0_not (zero_mem_iInter_closedUnitDisk_dyadicScaleIdSet hne)

/-- For any countable topological basis $(U_n)_{n \in \mathbb{N}}$ of nonempty open sets in
$\mathbb{C}$, the unpunctured closed-unit-disk intersection for `dyadicScaleIdSet` adjoins the
non-codiskcyclic vector $0$ to `codiskcyclicVectors dyadicScaleIdSet`. -/
theorem iInter_closedUnitDisk_dyadicScaleIdSet_eq {U : ℕ → Set ℂ}
    (hb : TopologicalSpace.IsTopologicalBasis (Set.range U))
    (hne : ∀ n : ℕ, (U n).Nonempty) :
    (⋂ n : ℕ, ⋃ β ∈ closedUnitDisk, ⋃ T ∈ dyadicScaleIdSet, T ⁻¹' (β • U n)) =
      insert (0 : ℂ) (codiskcyclicVectors dyadicScaleIdSet) := by
  ext z
  rcases eq_or_ne z 0 with rfl | hz
  · exact iff_of_true (zero_mem_iInter_closedUnitDisk_dyadicScaleIdSet hne)
      (Set.mem_insert (0 : ℂ) _)
  · rw [Set.mem_insert_iff, or_iff_right hz,
      codiskcyclicVectors_eq_iInter_puncturedClosedUnitDisk dyadicScaleIdSet hb hne]
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_preimage]
    refine forall_congr' fun n ↦ ⟨?_, ?_⟩
    · rintro ⟨β, hβ, T, ⟨k, rfl⟩, hmem⟩
      have hβ_ne : β ≠ 0 := by
        rintro rfl
        obtain ⟨u, _, hu0⟩ := hmem
        have h0 : ((2⁻¹ : ℂ) ^ k) * z = 0 := by
          simpa [_root_.smul_apply, smul_eq_mul] using hu0.symm
        exact mul_ne_zero (pow_ne_zero k (inv_ne_zero two_ne_zero)) hz h0
      exact ⟨β, ⟨norm_pos_iff.mpr hβ_ne, hβ⟩,
        ((2⁻¹ : ℂ) ^ k) • ContinuousLinearMap.id ℂ ℂ, ⟨k, rfl⟩, hmem⟩
    · rintro ⟨β, hβ, T, hT, hmem⟩
      exact ⟨β, hβ.2, T, hT, hmem⟩

/-- Concrete existence of a codiskcyclic operator set $\Gamma_0$ on the second-countable complex
topological vector space $\mathbb{C}$ and a countable topological basis $(U_n)_{n \in \mathbb{N}}$
of nonempty open sets for which the unpunctured closed-unit-disk intersection differs from
$\mathbb{U}C(\Gamma_0)$. -/
theorem exists_countableBasis_codiskcyclicVectors_ne_iInter_closedUnitDisk :
    ∃ (Γ₀ : Set (ℂ →L[ℂ] ℂ)) (U : ℕ → Set ℂ),
      IsCodiskcyclicSet Γ₀ ∧
        TopologicalSpace.IsTopologicalBasis (Set.range U) ∧
        (∀ n : ℕ, (U n).Nonempty) ∧
        codiskcyclicVectors Γ₀ ≠
          ⋂ n : ℕ, ⋃ β ∈ closedUnitDisk, ⋃ T ∈ Γ₀, T ⁻¹' (β • U n) := by
  let B : Set (Set ℂ) := TopologicalSpace.countableBasis ℂ \ {∅}
  have hB_cnt : B.Countable := (TopologicalSpace.countable_countableBasis ℂ).mono Set.sdiff_subset
  have hB_ne : B.Nonempty := by
    obtain ⟨V, hVB, h0V, _⟩ :=
      (TopologicalSpace.isBasis_countableBasis ℂ).exists_subset_of_mem_open
        (Set.mem_univ (0 : ℂ)) isOpen_univ
    exact ⟨V, hVB, Set.nonempty_iff_ne_empty.mp ⟨0, h0V⟩⟩
  obtain ⟨U, hU⟩ := hB_cnt.exists_eq_range hB_ne
  have hne : ∀ n : ℕ, (U n).Nonempty := fun n ↦ by
    have hn : U n ∈ B := hU ▸ Set.mem_range_self n
    exact Set.nonempty_iff_ne_empty.mpr hn.2
  have hb : TopologicalSpace.IsTopologicalBasis (Set.range U) := by
    rw [← hU]
    exact (TopologicalSpace.isBasis_countableBasis ℂ).sdiff_empty
  exact ⟨dyadicScaleIdSet, U, isCodiskcyclicSet_dyadicScaleIdSet, hb, hne,
    codiskcyclicVectors_dyadicScaleIdSet_ne_iInter_closedUnitDisk hne⟩

end UnpuncturedDiskCounterexample

end

end Papers.arxiv_2102_12174
