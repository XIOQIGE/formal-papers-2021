module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziling Heng, Dexiang Li, Jiao Du, Fuling
   Chen, "A family of projective two-weight linear codes", arXiv:2103.13633 (v1),
   https://arxiv.org/abs/2103.13633. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.InformationTheory.Coding.ResidualGriesmer
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Defining Set, Trace Linear Code, and Generator Matrix Setup

Formalizes the foundational constructions of Heng, Li, Du, and Chen (`arXiv:2103.13633v1`,
Sections 1 and 3):

1. **Quadratic extension tower `E / F_s / K` (`intermediateSubfield`)**:
   for a finite field `K` of order `q = Nat.card K` and an extension `E / K` of even degree
   `m = 2 * s` (`s > 0`), `intermediateSubfield K E s = IntermediateField.frobeniusPow K E s` is the
   unique intermediate subfield of degree `s` over `K` and cardinality `q ^ s`, with `[E : F_s] = 2`
   and explicit relative trace `x + x ^ (q ^ s)` and norm `x ^ (q ^ s + 1)`.
2. **Defining set `definingSet` and trace linear code `traceCode` (`\mathcal{C}_D`)**:
   for `c : K`, `definingSet K E s c` consists of `x ∈ Eˣ` satisfying
   `Tr_{F_s / K}(N_{E / F_s}(x)) + c = 0`, and `traceCode K E s c` is the image of
   `b ↦ (d ↦ Tr_{E / K}(b * d))` as a `TauCeti.LinearCode K (DefiningCoord K E s c)`.
3. **Generator matrix `traceCodeGenMatrix` and Hamming weight counting**:
   constructs a `(2 * s) × |D|` generator matrix for `traceCode K E s c` and expresses the Hamming
   weight of `traceCodeMap K E s c b` via the zero-trace fiber cardinality in `definingSet K E s c`.

## Main declarations

* `Papers.arxiv_2103_13633.intermediateSubfield`,
  `Papers.arxiv_2103_13633.finrank_intermediateSubfield`,
  `Papers.arxiv_2103_13633.finrank_over_intermediateSubfield`,
  `Papers.arxiv_2103_13633.natCard_intermediateSubfield`,
  `Papers.arxiv_2103_13633.algebraMap_trace_intermediateSubfield`,
  `Papers.arxiv_2103_13633.algebraMap_norm_intermediateSubfield`.
* `Papers.arxiv_2103_13633.definingSet`, `Papers.arxiv_2103_13633.DefiningCoord`,
  `Papers.arxiv_2103_13633.traceCodeMap`, `Papers.arxiv_2103_13633.traceCode`,
  `Papers.arxiv_2103_13633.traceCodeGenMatrix`,
  `Papers.arxiv_2103_13633.isGeneratorMatrix_traceCodeGenMatrix`,
  `Papers.arxiv_2103_13633.linearIndependent_row_traceCodeGenMatrix_of_injective`,
  `Papers.arxiv_2103_13633.hammingNorm_traceCodeMap`.

## Source correspondence

* `main.tex` (`arXiv:2103.13633v1`):
  * Equation `(\ref{defn-code})` and Section 1/3 defining set $D$:
    `definingSet`, `DefiningCoord`, `traceCodeMap`, `traceCode`, `traceCodeGenMatrix`.
  * Equation `(\ref{eqn-1})` first step (`\wt(\bc(b)) = n - \sharp\{...\}`):
    `hammingNorm_traceCodeMap`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_13633

open Finset TauCeti

/-! ### 1. Intermediate Subfield `F_{q^s}` and Relative Trace/Norm Identities -/

section SubfieldTower

variable (K E : Type*) [Field K] [Finite K] [Field E] [Algebra K E]

/-- The intermediate subfield `F_{q^s} = {x ∈ E | x ^ (|K| ^ s) = x}` inside `E / K`. -/
noncomputable def intermediateSubfield (s : ℕ) : IntermediateField K E :=
  IntermediateField.frobeniusPow K E s

/-- Definitional expansion of `intermediateSubfield`. -/
theorem intermediateSubfield_def (s : ℕ) :
    intermediateSubfield K E s = IntermediateField.frobeniusPow K E s := rfl

variable {K E}

/-- Membership in `intermediateSubfield K E s` holds iff `x ^ (Nat.card K ^ s) = x`. -/
@[simp, grind =]
theorem mem_intermediateSubfield_iff {s : ℕ} {x : E} :
    x ∈ intermediateSubfield K E s ↔ x ^ Nat.card K ^ s = x :=
  IntermediateField.mem_frobeniusPow

section EvenDegree

variable [Finite E] {s : ℕ}

/-- When `[E : K] = 2 * s`, `intermediateSubfield K E s` has `K`-dimension `s`. -/
theorem finrank_intermediateSubfield (hm : Module.finrank K E = 2 * s) :
    Module.finrank K (intermediateSubfield K E s) = s := by
  rw [intermediateSubfield_def,
    IntermediateField.finrank_frobeniusPow_of_dvd ⟨2, hm.trans (mul_comm 2 s)⟩]

/-- When `[E : K] = 2 * s` and `0 < s`, `E` has degree `2` over `intermediateSubfield K E s`. -/
theorem finrank_over_intermediateSubfield (hm : Module.finrank K E = 2 * s) (hs : 0 < s) :
    Module.finrank (intermediateSubfield K E s) E = 2 := by
  have hmul := Module.finrank_mul_finrank K (intermediateSubfield K E s) E
  rw [finrank_intermediateSubfield hm, hm] at hmul
  exact Nat.eq_of_mul_eq_mul_left hs (by linarith)

/-- Cardinality of `intermediateSubfield K E s` is `Nat.card K ^ s`. -/
theorem natCard_intermediateSubfield (hm : Module.finrank K E = 2 * s) :
    Nat.card (intermediateSubfield K E s) = Nat.card K ^ s := by
  rw [Module.natCard_eq_pow_finrank (K := K), finrank_intermediateSubfield hm]

omit [Finite K] in
/-- Cardinality of `E` is `Nat.card K ^ (2 * s)`. -/
private lemma natCard_ext (hm : Module.finrank K E = 2 * s) :
    Nat.card E = Nat.card K ^ (2 * s) := by
  rw [Module.natCard_eq_pow_finrank (K := K), hm]

omit [Finite K] in
/-- On `E` with `[E : K] = 2 * s`, the `(q^s)`-power map is involutive: `(x ^ q^s) ^ q^s = x`. -/
theorem pow_natCard_pow_twice (hm : Module.finrank K E = 2 * s) (x : E) :
    (x ^ Nat.card K ^ s) ^ Nat.card K ^ s = x := by
  let _ : Fintype E := Fintype.ofFinite E
  rw [← pow_mul, ← pow_add, ← two_mul, ← hm, ← Module.natCard_eq_pow_finrank (K := K) (V := E),
    Nat.card_eq_fintype_card, FiniteField.pow_card]

/-- When `0 < s` and `[E : K] = 2 * s`, the `(q^s)`-power map on `E` is not the identity. -/
theorem exists_pow_natCard_pow_ne (hm : Module.finrank K E = 2 * s) (hs : 0 < s) :
    ∃ x : E, x ^ Nat.card K ^ s ≠ x := by
  by_contra hall
  push Not at hall
  have htop : intermediateSubfield K E s = ⊤ := by
    ext x
    simp [mem_intermediateSubfield_iff, hall x]
  have hfr := finrank_intermediateSubfield hm
  have htop_fr : Module.finrank K (⊤ : IntermediateField K E) = Module.finrank K E :=
    LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
  rw [htop, htop_fr, hm] at hfr
  omega

/-- Inside `E`, the relative trace `Tr_{F_{q^s} / F_{q^{2s}}}(x)` equals `x + x ^ (q^s)`. -/
theorem algebraMap_trace_intermediateSubfield (hm : Module.finrank K E = 2 * s) (hs : 0 < s)
    (x : E) :
    algebraMap (intermediateSubfield K E s) E
        (Algebra.trace (intermediateSubfield K E s) E x) =
      x + x ^ Nat.card K ^ s := by
  have h2 := finrank_over_intermediateSubfield hm hs
  rw [FiniteField.algebraMap_trace_eq_sum_pow (intermediateSubfield K E s) E x, h2,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    natCard_intermediateSubfield hm, pow_one]

/-- Inside `E`, the relative norm `N_{F_{q^s} / F_{q^{2s}}}(x)` equals `x ^ (q^s + 1)`. -/
theorem algebraMap_norm_intermediateSubfield (hm : Module.finrank K E = 2 * s) (hs : 0 < s)
    (x : E) :
    algebraMap (intermediateSubfield K E s) E (Algebra.norm (intermediateSubfield K E s) x) =
      x ^ (Nat.card K ^ s + 1) := by
  rw [FiniteField.algebraMap_norm_eq_pow]
  congr 1
  rw [natCard_ext hm, natCard_intermediateSubfield hm]
  have hq1 : 1 < Nat.card K := Finite.one_lt_card
  have hqs : 1 < Nat.card K ^ s := Nat.one_lt_pow hs.ne' hq1
  refine Nat.div_eq_of_eq_mul_left (by omega) ?_
  zify [Nat.one_le_pow (2 * s) (Nat.card K) Finite.card_pos,
    Nat.one_le_pow s (Nat.card K) Finite.card_pos]
  rw [mul_comm 2 s, pow_mul]
  ring

/-- Transitivity of field trace across `E / intermediateSubfield K E s / K`. -/
theorem trace_eq_trace_intermediateSubfield (x : E) :
    Algebra.trace K E x =
      Algebra.trace K (intermediateSubfield K E s)
        (Algebra.trace (intermediateSubfield K E s) E x) :=
  (Algebra.trace_trace (R := K) (S := intermediateSubfield K E s) (T := E) x).symm

end EvenDegree

end SubfieldTower

/-! ### 2. Defining Set `D`, Trace Linear Code `\mathcal{C}_D`, and Generator Matrix -/

section CodeDefs

variable (K E : Type*) [Field K] [Finite K] [Field E] [Algebra K E]

/-- The defining set `D = {x ∈ Eˣ | Tr_{F_{q^s} / F_q}(N_{F_{q^{2s}} / F_{q^s}}(x)) + c = 0}`
for `c : K`. -/
def definingSet (s : ℕ) (c : K) : Set E :=
  {x : E | x ≠ 0 ∧
    Algebra.trace K (intermediateSubfield K E s)
      (Algebra.norm (intermediateSubfield K E s) x) + c = 0}

/-- Definitional expansion of `definingSet`. -/
theorem definingSet_def (s : ℕ) (c : K) :
    definingSet K E s c =
      {x : E | x ≠ 0 ∧
        Algebra.trace K (intermediateSubfield K E s)
          (Algebra.norm (intermediateSubfield K E s) x) + c = 0} := rfl

variable {K E}

/-- Membership characterization for `definingSet`. -/
@[simp, grind =]
theorem mem_definingSet_iff {s : ℕ} {c : K} {x : E} :
    x ∈ definingSet K E s c ↔
      x ≠ 0 ∧
        Algebra.trace K (intermediateSubfield K E s)
          (Algebra.norm (intermediateSubfield K E s) x) + c = 0 := Iff.rfl

/-- `0` never belongs to `definingSet K E s c`. -/
theorem zero_notMem_definingSet (s : ℕ) (c : K) :
    (0 : E) ∉ definingSet K E s c := by
  simp [definingSet]

variable (K E)

/-- The coordinate index type `{x : E // x ∈ definingSet K E s c}` of the defining set `D`. -/
abbrev DefiningCoord (s : ℕ) (c : K) :=
  {x : E // x ∈ definingSet K E s c}

/-- The `K`-linear encoding map `b ↦ (d ↦ Tr_{E / K}(b * d))` from `E` to
`DefiningCoord K E s c → K`. -/
noncomputable def traceCodeMap (s : ℕ) (c : K) :
    E →ₗ[K] (DefiningCoord K E s c → K) where
  toFun b d := Algebra.trace K E (b * d.1)
  map_add' b₁ b₂ := by ext d; simp [add_mul, map_add]
  map_smul' a b := by
    ext d
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Algebra.smul_mul_assoc,
      LinearMap.map_smul]

/-- Definitional expansion of `traceCodeMap`. -/
theorem traceCodeMap_def (s : ℕ) (c : K) :
    (traceCodeMap K E s c : E → (DefiningCoord K E s c → K)) =
      fun b d ↦ Algebra.trace K E (b * d.1) := rfl

/-- Evaluation of `traceCodeMap` at `b : E` and `d : DefiningCoord K E s c`. -/
@[simp, grind =]
theorem traceCodeMap_apply {s : ℕ} {c : K} (b : E) (d : DefiningCoord K E s c) :
    traceCodeMap K E s c b d = Algebra.trace K E (b * d.1) := rfl

/-- The `q`-ary linear code `\mathcal{C}_D` with defining set `definingSet K E s c`. -/
noncomputable def traceCode (s : ℕ) (c : K) :
    TauCeti.LinearCode K (DefiningCoord K E s c) :=
  LinearMap.range (traceCodeMap K E s c)

/-- Definitional expansion of `traceCode`. -/
theorem traceCode_def (s : ℕ) (c : K) :
    traceCode K E s c = LinearMap.range (traceCodeMap K E s c) := rfl

/-- Membership in `traceCode K E s c` means being `traceCodeMap K E s c b` for some `b : E`. -/
@[simp, grind =]
theorem mem_traceCode_iff {s : ℕ} {c : K} {w : DefiningCoord K E s c → K} :
    w ∈ traceCode K E s c ↔ ∃ b : E, traceCodeMap K E s c b = w :=
  LinearMap.mem_range

/-- Canonical `(2 * s) × |D|` generator matrix of `traceCode K E s c` formed by evaluating
`traceCodeMap K E s c` on the canonical `K`-basis of `E` of length `2 * s`. -/
noncomputable def traceCodeGenMatrix [FiniteDimensional K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (c : K) :
    Matrix (Fin (2 * s)) (DefiningCoord K E s c) K :=
  Matrix.of fun i d ↦ traceCodeMap K E s c (Module.finBasisOfFinrankEq K E hm i) d

/-- Entrywise evaluation of `traceCodeGenMatrix`. -/
@[simp, grind =]
theorem traceCodeGenMatrix_apply [FiniteDimensional K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (c : K) (i : Fin (2 * s)) (d : DefiningCoord K E s c) :
    traceCodeGenMatrix K E hm c i d =
      traceCodeMap K E s c (Module.finBasisOfFinrankEq K E hm i) d := rfl

variable {K E}

/-- `traceCodeGenMatrix K E hm c` is a generator matrix for `traceCode K E s c`. -/
theorem isGeneratorMatrix_traceCodeGenMatrix [FiniteDimensional K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) (c : K) :
    (traceCode K E s c).IsGeneratorMatrix (traceCodeGenMatrix K E hm c) := by
  rw [LinearCode.isGeneratorMatrix_iff_forall]
  let b := Module.finBasisOfFinrankEq K E hm
  constructor
  · intro w hw
    rw [mem_traceCode_iff] at hw
    obtain ⟨x, rfl⟩ := hw
    refine ⟨fun i ↦ b.repr x i, ?_⟩
    ext d
    change ∑ i : Fin (2 * s), b.repr x i * traceCodeMap K E s c (b i) d =
      traceCodeMap K E s c x d
    have hsum : ∑ i : Fin (2 * s), b.repr x i • b i = x := b.sum_repr x
    conv_rhs => rw [← hsum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [smul_eq_mul, b]
  · intro a
    rw [mem_traceCode_iff]
    refine ⟨∑ i : Fin (2 * s), a i • b i, ?_⟩
    ext d
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [smul_eq_mul, b]

/-- When `traceCodeMap K E s c` is injective, the rows of `traceCodeGenMatrix K E hm c` are
linearly independent over `K`. -/
theorem linearIndependent_row_traceCodeGenMatrix_of_injective [FiniteDimensional K E] {s : ℕ}
    (hm : Module.finrank K E = 2 * s) {c : K}
    (hinj : Function.Injective (traceCodeMap K E s c)) :
    LinearIndependent K (traceCodeGenMatrix K E hm c).row := by
  let b := Module.finBasisOfFinrankEq K E hm
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hmap : traceCodeMap K E s c (∑ i : Fin (2 * s), a i • b i) = traceCodeMap K E s c 0 := by
    rw [map_zero]
    ext d
    have hd := congrFun ha d
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, traceCodeGenMatrix_apply,
      smul_eq_mul, Pi.zero_apply] at hd
    rw [map_sum, Finset.sum_apply]
    simpa [smul_eq_mul] using hd
  have hzero : ∑ i : Fin (2 * s), a i • b i = 0 := hinj hmap
  exact Fintype.linearIndependent_iff.mp b.linearIndependent a hzero

/-- When `traceCodeMap K E s c` is injective, `traceCode K E s c` has dimension
`Module.finrank K E`. -/
theorem finrank_traceCode_of_injective {s : ℕ} {c : K}
    (hinj : Function.Injective (traceCodeMap K E s c)) :
    Module.finrank K (traceCode K E s c) = Module.finrank K E := by
  rw [traceCode_def, LinearMap.finrank_range_of_inj hinj]

/-- **Hamming weight counting identity**: for any `b : E`, the Hamming weight of
`traceCodeMap K E s c b` equals `|D| - |{x ∈ D | Tr_{E / K}(b * x) = 0}|`. -/
theorem hammingNorm_traceCodeMap [DecidableEq K] {s : ℕ} {c : K}
    (instFinD : Fintype (DefiningCoord K E s c)) (b : E) :
    hammingNorm (traceCodeMap K E s c b) =
      Fintype.card (DefiningCoord K E s c) -
        {x : E | x ∈ definingSet K E s c ∧ Algebra.trace K E (b * x) = 0}.ncard := by
  classical
  have hcomp : hammingNorm (traceCodeMap K E s c b) +
      (Finset.univ.filter fun d : DefiningCoord K E s c ↦ traceCodeMap K E s c b d = 0).card =
      Fintype.card (DefiningCoord K E s c) := by
    have hff := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (DefiningCoord K E s c)))
      (p := fun d ↦ traceCodeMap K E s c b d ≠ 0)
    simp only [hammingNorm, not_not] at hff ⊢
    exact hff
  have hncard : {x : E | x ∈ definingSet K E s c ∧ Algebra.trace K E (b * x) = 0}.ncard =
      (Finset.univ.filter fun d : DefiningCoord K E s c ↦ traceCodeMap K E s c b d = 0).card := by
    rw [← Set.ncard_coe_finset]
    refine (@Set.ncard_congr (DefiningCoord K E s c) E
      (↑(Finset.univ.filter fun d : DefiningCoord K E s c ↦ traceCodeMap K E s c b d = 0))
      {x : E | x ∈ definingSet K E s c ∧ Algebra.trace K E (b * x) = 0}
      (fun d _ ↦ d.1)
      (fun d hd ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, hx.1⟩, ?_, rfl⟩)).symm
    · rw [Finset.mem_coe, Finset.mem_filter, traceCodeMap_apply] at hd
      exact ⟨d.2, hd.2⟩
    · rw [Finset.mem_coe, Finset.mem_filter, traceCodeMap_apply]
      exact ⟨Finset.mem_univ _, hx.2⟩
  omega

end CodeDefs

end Papers.arxiv_2103_13633
