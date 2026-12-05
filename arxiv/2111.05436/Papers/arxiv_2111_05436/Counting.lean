module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luca Notarnicola, Gabor Wiese, "The Hidden Lattice Problem", arXiv:2111.05436 (v1),
https://arxiv.org/abs/2111.05436. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2111_05436.ModularCounting

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Sample Space and Solvability Theorems for the Hidden Lattice Problem

Section 5.1–5.3 of Notarnicola and Wiese, *The Hidden Lattice Problem* (`arXiv:2111.05436v1`):
the parameter sample space `\Omega(n, m, \mu)` and modular HLP sample space `\calH(\fB)`,
Algorithm I and II solvability sets `\calH_{\delta,\mathrm{I}}(\fB)` and
`\calH_{\delta,\mathrm{II}}(\fB)`, Step-2 and Step-3 bounds, `main_theorem_I` /
`main_theorem_I_logb` (Theorem 14), `card_norm_lt_ellEps_ge`
(Lemma 19), `main_theorem_II` / `main_theorem_II_logb`
(Theorem 15), threshold modulus existence (Corollary 16), and explicit
non-degenerate domain inhabitation witnesses under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_05436.IsInOmega`, `Papers.arxiv_2111_05436.isInOmega_of_two_le`,
  `Papers.arxiv_2111_05436.hiddenLatticeOfTuple`,
  `Papers.arxiv_2111_05436.hiddenBasisOfTuple`, `Papers.arxiv_2111_05436.sampleMap`,
  `Papers.arxiv_2111_05436.card_sampleSpace`,
  `Papers.arxiv_2111_05436.sampleCongruenceLattice`,
  `Papers.arxiv_2111_05436.sampleOrthoLattice`,
  `Papers.arxiv_2111_05436.sampleRepLattice`,
  `Papers.arxiv_2111_05436.solvableSampleAlgoI`,
  `Papers.arxiv_2111_05436.solvableSampleAlgoII`.
* `Papers.arxiv_2111_05436.norm_algoI_basis_le`,
  `Papers.arxiv_2111_05436.main_theorem_I`, `Papers.arxiv_2111_05436.main_theorem_I_logb`.
* `Papers.arxiv_2111_05436.sublatticeSuccessiveMin_Q_le`,
  `Papers.arxiv_2111_05436.card_norm_lt_ellEps_ge`,
  `Papers.arxiv_2111_05436.algoII_rhs_lower_bound`,
  `Papers.arxiv_2111_05436.main_theorem_II`, `Papers.arxiv_2111_05436.main_theorem_II_logb`,
  `Papers.arxiv_2111_05436.exists_threshold_modulus_solvable`,
  `Papers.arxiv_2111_05436.exists_threshold_modulus_solvable_logb`.
* `Papers.arxiv_2111_05436.intended_domain_witness_main_theorems`.

## Source correspondence

Source file: `hidden_lattice.tex` (`arXiv:2111.05436v1`):
Section 5, Theorem 14, Theorem 15, Corollary 16, and Lemma 19.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_05436

open Finset Function MeasureTheory Module Set Submodule
open scoped Matrix Pointwise RealInnerProductSpace Topology

/-! ### Sample space `\Omega(n, m, \mu)` and `\calH(\fB)` -/

/-- Sample-space predicate `\fB \in \Omega(n, m, \mu)` for an `n`-tuple of vectors
`B : Fin n → Fin m → ℤ`: `1 ≤ μ`, `B` is `ℤ`-linearly independent, `π_N ∘ B` is
`ZMod N`-linearly independent, and `σ(B) ≤ μ`. -/
def IsInOmega {m n : ℕ} (μ : ℝ) (N : ℕ) (B : Fin n → Fin m → ℤ) : Prop :=
  1 ≤ μ ∧ LinearIndependent ℤ B ∧ LinearIndependent (ZMod N) (fun i ↦ intPiMod N m (B i)) ∧
    basisSize (fun i ↦ intToEuclid (B i)) ≤ μ

lemma isInOmega_def {m n : ℕ} (μ : ℝ) (N : ℕ) (B : Fin n → Fin m → ℤ) :
    IsInOmega μ N B =
      (1 ≤ μ ∧ LinearIndependent ℤ B ∧ LinearIndependent (ZMod N) (fun i ↦ intPiMod N m (B i)) ∧
        basisSize (fun i ↦ intToEuclid (B i)) ≤ μ) := by rfl

@[simp, grind =]
lemma isInOmega_iff {m n : ℕ} {μ : ℝ} {N : ℕ} {B : Fin n → Fin m → ℤ} :
    IsInOmega μ N B ↔
      1 ≤ μ ∧ LinearIndependent ℤ B ∧ LinearIndependent (ZMod N) (fun i ↦ intPiMod N m (B i)) ∧
        basisSize (fun i ↦ intToEuclid (B i)) ≤ μ := by rfl

/-- When `2 ≤ N`, `ZMod N`-linear independence of `π_N ∘ B` automatically implies `ℤ`-linear
independence, hence membership in `\Omega(n, m, \mu)`. -/
theorem isInOmega_of_two_le {m n : ℕ} {μ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {B : Fin n → Fin m → ℤ} (hμ : 1 ≤ μ)
    (hli : LinearIndependent (ZMod N) (fun i ↦ intPiMod N m (B i)))
    (hsz : basisSize (fun i ↦ intToEuclid (B i)) ≤ μ) :
    IsInOmega μ N B :=
  isInOmega_iff.mpr ⟨hμ, (isModNClean_of_linearIndependent_zmod hN hli).1, hli, hsz⟩

/-- Hidden lattice `\calL(\fB) = \mathrm{span}_ℤ \{intToEuclid (B_i)\}_{i < n}` associated to
`B : Fin n → Fin m → ℤ`. -/
noncomputable def hiddenLatticeOfTuple {m n : ℕ} (B : Fin n → Fin m → ℤ) :
    Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
  Submodule.span ℤ (Set.range (intToEuclid ∘ B))

lemma hiddenLatticeOfTuple_def {m n : ℕ} (B : Fin n → Fin m → ℤ) :
    hiddenLatticeOfTuple B = Submodule.span ℤ (Set.range (intToEuclid ∘ B)) := by rfl

lemma hiddenLatticeOfTuple_le_stdEuclideanLattice {m n : ℕ} (B : Fin n → Fin m → ℤ) :
    hiddenLatticeOfTuple B ≤ ZLattice.stdEuclideanLattice m := by
  rw [hiddenLatticeOfTuple_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact intToEuclid_mem_stdEuclideanLattice (B i)

lemma linearIndependent_euclid_of_linearIndependent {m n : ℕ} {B : Fin n → Fin m → ℤ}
    (hB : LinearIndependent ℤ B) : LinearIndependent ℤ (intToEuclid ∘ B) := by
  let ιE : (Fin m → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin m) :=
    (ZLattice.stdEuclideanLattice m).subtype.comp (intToEuclidLinearEquiv m).toLinearMap
  have heq : intToEuclid ∘ B = ιE ∘ B := by ext i j; simp [ιE]
  rw [heq]
  exact hB.map' ιE (LinearMap.ker_eq_bot.mpr
    (Subtype.val_injective.comp (intToEuclidLinearEquiv m).injective))

/-- Canonical `ℤ`-basis of `hiddenLatticeOfTuple B` when `LinearIndependent ℤ B`. -/
noncomputable def hiddenBasisOfTuple {m n : ℕ} {B : Fin n → Fin m → ℤ}
    (hB : LinearIndependent ℤ B) : Module.Basis (Fin n) ℤ (hiddenLatticeOfTuple B) :=
  (Module.Basis.span (linearIndependent_euclid_of_linearIndependent hB)).map
    (LinearEquiv.ofEq _ _ (hiddenLatticeOfTuple_def B).symm)

@[simp, grind =]
lemma coe_hiddenBasisOfTuple_apply {m n : ℕ} {B : Fin n → Fin m → ℤ}
    (hB : LinearIndependent ℤ B) (i : Fin n) :
    (hiddenBasisOfTuple hB i : EuclideanSpace ℝ (Fin m)) = intToEuclid (B i) := by
  change ((Module.Basis.span (linearIndependent_euclid_of_linearIndependent hB) i :
    Submodule.span ℤ (Set.range (intToEuclid ∘ B))) : EuclideanSpace ℝ (Fin m)) =
      intToEuclid (B i)
  rw [Module.Basis.span_apply]; rfl

theorem basisSizeOfBasis_hiddenBasisOfTuple {m n : ℕ} {B : Fin n → Fin m → ℤ}
    (hB : LinearIndependent ℤ B) :
    basisSizeOfBasis (hiddenBasisOfTuple hB) = basisSize (fun i ↦ intToEuclid (B i)) := by
  rw [basisSizeOfBasis_def]; simp

theorem finrank_hiddenLatticeOfTuple {m n : ℕ} {B : Fin n → Fin m → ℤ}
    (hB : LinearIndependent ℤ B) : Module.finrank ℤ (hiddenLatticeOfTuple B) = n := by
  rw [Module.finrank_eq_card_basis (hiddenBasisOfTuple hB), Fintype.card_fin]

theorem isMuSmall_hiddenLatticeOfTuple {m n : ℕ} {μ : ℝ} {B : Fin n → Fin m → ℤ}
    (hn : 0 < n) (hμ : 1 ≤ μ) (hB : LinearIndependent ℤ B)
    (hsz : basisSize (fun i ↦ intToEuclid (B i)) ≤ μ) :
    IsMuSmall μ (hiddenLatticeOfTuple B) := by
  refine isMuSmall_iff.mpr ⟨hμ, hiddenLatticeOfTuple_le_stdEuclideanLattice B, n,
    hiddenBasisOfTuple hB, hn, ?_⟩
  simpa using hsz

theorem isModNClean_hiddenLatticeOfTuple {m n N : ℕ} (hN : 2 ≤ N)
    {B : Fin n → Fin m → ℤ} (hli : LinearIndependent (ZMod N) (fun i ↦ intPiMod N m (B i))) :
    IsModNClean (N : ℤ) (hiddenLatticeOfTuple B) :=
  (isModNClean_of_linearIndependent_zmod hN hli).2.2

/-- Homomorphism `F_{\fB} : (\ZZ/N\ZZ)^n \to (\ZZ/N\ZZ)^m`,
`F_{\fB}(a) = \sum_{i} a_i \pi_N(B_i)`. -/
def sampleMap {m n : ℕ} (N : ℕ) (B : Fin n → Fin m → ℤ) :
    (Fin n → ZMod N) →ₗ[ℤ] (Fin m → ZMod N) where
  toFun a := ∑ i : Fin n, a i • intPiMod N m (B i)
  map_add' a b := by
    ext j
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib]
  map_smul' c a := by
    ext j
    simp only [RingHom.id_apply, Pi.smul_apply, zsmul_eq_mul, Finset.sum_apply, smul_eq_mul,
      Finset.mul_sum, mul_assoc]

lemma sampleMap_def {m n : ℕ} (N : ℕ) (B : Fin n → Fin m → ℤ) (a : Fin n → ZMod N) :
    sampleMap N B a = ∑ i : Fin n, a i • intPiMod N m (B i) := by rfl

@[simp, grind =]
lemma sampleMap_apply {m n : ℕ} (N : ℕ) (B : Fin n → Fin m → ℤ) (a : Fin n → ZMod N) (j : Fin m) :
    sampleMap N B a j = ∑ i : Fin n, a i * (B i j : ZMod N) := by
  simp [sampleMap_def, intPiMod_apply]

theorem sampleMap_injective {m n : ℕ} {N : ℕ} {B : Fin n → Fin m → ℤ}
    (hli : LinearIndependent (ZMod N) (fun i ↦ intPiMod N m (B i))) :
    Function.Injective (sampleMap N B) := by
  intro a₁ a₂ h
  have hdiff : ∑ i : Fin n, (a₁ i - a₂ i) • intPiMod N m (B i) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    exact h
  have hzero := (Fintype.linearIndependent_iff.mp hli) (fun i ↦ a₁ i - a₂ i) hdiff
  ext i
  exact sub_eq_zero.mp (hzero i)

/-- Sample space `\calH(\fB) = \{F_\fB(a) \mid a \in (\ZZ/N\ZZ)^n\}` inside `Fin m → ZMod N`. -/
def sampleSpace {m n : ℕ} (N : ℕ) [NeZero N] (B : Fin n → Fin m → ℤ) :
    Finset (Fin m → ZMod N) :=
  Finset.univ.image (sampleMap N B)

lemma sampleSpace_def {m n : ℕ} (N : ℕ) [NeZero N] (B : Fin n → Fin m → ℤ) :
    sampleSpace N B = Finset.univ.image (sampleMap N B) := by rfl

@[simp, grind =]
lemma mem_sampleSpace_iff {m n : ℕ} {N : ℕ} [NeZero N] {B : Fin n → Fin m → ℤ}
    {y : Fin m → ZMod N} :
    y ∈ sampleSpace N B ↔ ∃ a : Fin n → ZMod N, sampleMap N B a = y := by
  simp [sampleSpace_def]

theorem card_sampleSpace {m n : ℕ} (N : ℕ) [NeZero N] {B : Fin n → Fin m → ℤ}
    (hli : LinearIndependent (ZMod N) (fun i ↦ intPiMod N m (B i))) :
    (sampleSpace N B).card = N ^ n := by
  rw [sampleSpace_def, Finset.card_image_of_injective Finset.univ (sampleMap_injective hli),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card N]

/-- Congruence lattice `\cM(y)_N = (\ZZ y)_N \subseteq \ZZ^m` for `y \in (\ZZ/N\ZZ)^m`. -/
noncomputable def sampleCongruenceLattice {m : ℕ} (N : ℕ) (y : Fin m → ZMod N) :
    Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
  modSubgroupCongruenceLattice N (Submodule.span ℤ {y})

lemma sampleCongruenceLattice_def {m : ℕ} (N : ℕ) (y : Fin m → ZMod N) :
    sampleCongruenceLattice N y = modSubgroupCongruenceLattice N (Submodule.span ℤ {y}) := by rfl

/-- `N`-orthogonal lattice `\cM(y)^{\perp_N} \subseteq \ZZ^m` for `y \in (\ZZ/N\ZZ)^m`. -/
noncomputable def sampleOrthoLattice {m : ℕ} (N : ℕ) (y : Fin m → ZMod N) :
    Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
  modSubgroupOrthoLattice N (Submodule.span ℤ {y})

lemma sampleOrthoLattice_def {m : ℕ} (N : ℕ) (y : Fin m → ZMod N) :
    sampleOrthoLattice N y = modSubgroupOrthoLattice N (Submodule.span ℤ {y}) := by rfl

private lemma sampleCongruenceLattice_le_stdEuclideanLattice {m : ℕ} (N : ℕ)
    (y : Fin m → ZMod N) :
    sampleCongruenceLattice N y ≤ ZLattice.stdEuclideanLattice m := by
  rw [sampleCongruenceLattice_def]; exact modSubgroupCongruenceLattice_le_stdEuclideanLattice _ _

private lemma sampleOrthoLattice_le_stdEuclideanLattice {m : ℕ} (N : ℕ) (y : Fin m → ZMod N) :
    sampleOrthoLattice N y ≤ ZLattice.stdEuclideanLattice m := by
  rw [sampleOrthoLattice_def]; exact modSubgroupOrthoLattice_le_stdEuclideanLattice _

private lemma finrank_sampleCongruenceLattice {m N : ℕ} [NeZero N] (y : Fin m → ZMod N) :
    Module.finrank ℤ (sampleCongruenceLattice N y) = m := by
  rw [sampleCongruenceLattice_def, finrank_modSubgroupCongruenceLattice (NeZero.ne N)]

private lemma finrank_sampleOrthoLattice {m N : ℕ} [NeZero N] (y : Fin m → ZMod N) :
    Module.finrank ℤ (sampleOrthoLattice N y) = m := by
  rw [sampleOrthoLattice_def, finrank_modSubgroupOrthoLattice (NeZero.ne N)]

/-- Canonical integer representative lattice `\cM_y \le \ZZ^m` generated by the `[0, N)^m`
lift `(fun i ↦ (y i).val : ℤ)` of `y : Fin m → ZMod N`. -/
noncomputable def sampleRepLattice {m : ℕ} (N : ℕ) (y : Fin m → ZMod N) :
    Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
  Submodule.span ℤ {intToEuclid fun i ↦ ((y i).val : ℤ)}

lemma sampleRepLattice_def {m : ℕ} (N : ℕ) (y : Fin m → ZMod N) :
    sampleRepLattice N y = Submodule.span ℤ {intToEuclid fun i ↦ ((y i).val : ℤ)} := by rfl

lemma sampleRepLattice_le_stdEuclideanLattice {m : ℕ} (N : ℕ) (y : Fin m → ZMod N) :
    sampleRepLattice N y ≤ ZLattice.stdEuclideanLattice m :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (intToEuclid_mem_stdEuclideanLattice _))

@[simp]
theorem congruenceLattice_sampleRepLattice {m : ℕ} (N : ℕ) [NeZero N] (y : Fin m → ZMod N) :
    congruenceLattice (N : ℤ) (sampleRepLattice N y) = sampleCongruenceLattice N y := by
  let gen : Fin m → ℤ := fun i ↦ ((y i).val : ℤ)
  have hpi : piMod (N : ℤ).natAbs m ⟨intToEuclid gen, intToEuclid_mem_stdEuclideanLattice gen⟩ =
      y := by
    rw [piMod_intToEuclid]
    ext i
    simp [intPiMod_apply, gen]
  have hy_eq :
      ((sampleRepLattice N y).submoduleOf (ZLattice.stdEuclideanLattice m)).map
        (piMod (N : ℤ).natAbs m) = Submodule.span ℤ {y} := by
    ext z; rw [Submodule.mem_map, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨⟨v, hvZ⟩, hvM, rfl⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hvM
      refine ⟨c, ?_⟩
      have hv_eq : (⟨v, hvZ⟩ : ZLattice.stdEuclideanLattice m) =
          c • ⟨intToEuclid gen, intToEuclid_mem_stdEuclideanLattice gen⟩ := Subtype.ext hc.symm
      rw [hv_eq, map_smul, hpi]
    · rintro ⟨c, rfl⟩
      refine ⟨c • ⟨intToEuclid gen, intToEuclid_mem_stdEuclideanLattice gen⟩, ?_, ?_⟩
      · exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _))
      · rw [map_smul, hpi]
  rw [← modSubgroupCongruenceLattice_image_eq (N : ℤ)
      (sampleRepLattice_le_stdEuclideanLattice N y),
    hy_eq, sampleCongruenceLattice_def]
  rfl

@[simp]
theorem orthoLatticeModN_sampleRepLattice {m : ℕ} (N : ℕ) [NeZero N] (y : Fin m → ZMod N) :
    orthoLatticeModN (N : ℤ) (sampleRepLattice N y) = sampleOrthoLattice N y := by
  rw [← orthoLatticeModN_congruenceLattice (N : ℤ) (sampleRepLattice N y),
    congruenceLattice_sampleRepLattice, sampleCongruenceLattice_def,
    ← modSubgroupOrthoLattice_def, sampleOrthoLattice_def]

private lemma sampleGen_sub_mem {m n : ℕ} (N : ℕ) [NeZero N] (B : Fin n → Fin m → ℤ)
    (a : Fin n → ZMod N) :
    intToEuclid (fun j ↦ ((sampleMap N B a j).val : ℤ)) -
        (∑ i : Fin n, ((a i).val : ℤ) • intToEuclid (B i)) ∈
      ((N : ℤ) : ℝ) • ZLattice.stdEuclideanLattice m := by
  let w : EuclideanSpace ℝ (Fin m) := ∑ i : Fin n, ((a i).val : ℤ) • intToEuclid (B i)
  refine mem_intCast_smul_stdEuclideanLattice_iff.mpr fun j ↦ ?_
  have hw_eq : w j = ((∑ i : Fin n, ((a i).val : ℤ) * B i j : ℤ) : ℝ) := by
    have hw' : w = intToEuclid (∑ i : Fin n, ((a i).val : ℤ) • B i) := by
      rw [intToEuclid_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (intToEuclid_zsmul _ _).symm
    rw [hw', intToEuclid_apply, Finset.sum_apply]
    simp
  have hmod : (((((sampleMap N B a j).val : ℤ) -
      ∑ i : Fin n, ((a i).val : ℤ) * B i j : ℤ) : ℤ) : ZMod N) = 0 := by
    rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_sum, sampleMap_apply]
    have hsum : (∑ i : Fin n, (((a i).val : ℤ) * B i j : ℤ) : ZMod N) =
        ∑ i : Fin n, a i * (B i j : ZMod N) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hsum, sub_self]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hmod
  refine ⟨q, ?_⟩
  rw [PiLp.sub_apply, intToEuclid_apply, hw_eq]
  exact_mod_cast hq

private lemma piMod_sampleGen {m n : ℕ} (N : ℕ) [NeZero N] (B : Fin n → Fin m → ℤ)
    (a : Fin n → ZMod N) :
    intToEuclid (fun j ↦ ((sampleMap N B a j).val : ℤ)) ∈
      congruenceLattice (N : ℤ) (hiddenLatticeOfTuple B) := by
  let w : EuclideanSpace ℝ (Fin m) := ∑ i : Fin n, ((a i).val : ℤ) • intToEuclid (B i)
  have hwL : w ∈ hiddenLatticeOfTuple B := Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact mem_congruenceLattice_iff.mpr ⟨intToEuclid_mem_stdEuclideanLattice _,
    memModN_iff.mpr ⟨w, hwL, sampleGen_sub_mem N B a⟩⟩

theorem sublatticeModN_sampleRepLattice {m n : ℕ} (N : ℕ) [NeZero N] (B : Fin n → Fin m → ℤ)
    (a : Fin n → ZMod N) :
    SublatticeModN (N : ℤ) (sampleRepLattice N (sampleMap N B a)) (hiddenLatticeOfTuple B) := by
  rw [sublatticeModN_iff_le_congruenceLattice (sampleRepLattice_le_stdEuclideanLattice N _),
    sampleRepLattice_def, Submodule.span_le, Set.singleton_subset_iff]
  exact piMod_sampleGen N B a

theorem isHLPInstance_sampleRepLattice {m n : ℕ} {μ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hnm : n ≤ m) (hn : 1 ≤ n) (hμ : 1 ≤ μ) {B : Fin n → Fin m → ℤ}
    (hli : LinearIndependent (ZMod N) (fun i ↦ intPiMod N m (B i)))
    (hsz : basisSize (fun i ↦ intToEuclid (B i)) ≤ μ) {a : Fin n → ZMod N} (ha : a ≠ 0) :
    IsHLPInstance μ 1 n (N : ℤ) (hiddenLatticeOfTuple B)
      (sampleRepLattice N (sampleMap N B a)) := by
  have : NeZero N := ⟨by omega⟩
  have hB : LinearIndependent ℤ B := (isModNClean_of_linearIndependent_zmod hN hli).1
  have hgen_ne : intToEuclid (fun j ↦ ((sampleMap N B a j).val : ℤ)) ≠ 0 := by
    intro h0
    have hval0 : ∀ j : Fin m, ((sampleMap N B a j).val : ℤ) = 0 := fun j ↦
      Int.cast_injective (α := ℝ) <| by
        simpa [intToEuclid_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v j) h0
    have hmap0 : sampleMap N B a = 0 := by
      ext j
      have hj := congrArg (Int.cast : ℤ → ZMod N) (hval0 j)
      simpa using hj
    exact ha (sampleMap_injective hli (hmap0.trans (map_zero (sampleMap N B)).symm))
  have hgen_li : LinearIndependent ℤ
      (fun _ : Fin 1 ↦ intToEuclid (fun j ↦ ((sampleMap N B a j).val : ℤ))) :=
    Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      fin_cases i
      have hsm : g 0 • intToEuclid (fun j ↦ ((sampleMap N B a j).val : ℤ)) = 0 := by
        simpa [Fin.sum_univ_one] using hg
      have hsmR : (g 0 : ℝ) • intToEuclid (fun j ↦ ((sampleMap N B a j).val : ℤ)) = 0 := by
        rwa [Int.cast_smul_eq_zsmul]
      have hg0 : (g 0 : ℝ) = 0 := (smul_eq_zero.mp hsmR).resolve_right hgen_ne
      exact Int.cast_injective (α := ℝ) (by simpa using hg0)
  have hrankM : Module.finrank ℤ (sampleRepLattice N (sampleMap N B a)) = 1 := by
    rw [sampleRepLattice_def,
      show ({intToEuclid fun j ↦ ((sampleMap N B a j).val : ℤ)} :
        Set (EuclideanSpace ℝ (Fin m))) =
        Set.range (fun _ : Fin 1 ↦ intToEuclid (fun j ↦ ((sampleMap N B a j).val : ℤ))) by
        ext; simp,
      Module.finrank_eq_card_basis (Module.Basis.span hgen_li), Fintype.card_fin]
  exact isHLPInstance_iff.mpr ⟨hμ, le_rfl, hn, hnm,
    isMuSmall_hiddenLatticeOfTuple hn hμ hB hsz, finrank_hiddenLatticeOfTuple hB,
    sampleRepLattice_le_stdEuclideanLattice N _, hrankM, sublatticeModN_sampleRepLattice N B a⟩

theorem modImage_sampleRepLattice {m n : ℕ} {N : ℕ} (hN : 2 ≤ N)
    {B : Fin n → Fin m → ℤ} (hli : LinearIndependent (ZMod N) (fun i ↦ intPiMod N m (B i)))
    (a : Fin n → ZMod N) :
    modImage (isModNClean_hiddenLatticeOfTuple hN hli)
        (sampleRepLattice_le_stdEuclideanLattice N (sampleMap N B a))
        (@sublatticeModN_sampleRepLattice m n N ⟨by omega⟩ B a)
        (hiddenBasisOfTuple (isModNClean_of_linearIndependent_zmod hN hli).1) =
      Submodule.span ℤ {a} := by
  have : NeZero N := ⟨by omega⟩
  have hB := (isModNClean_of_linearIndependent_zmod hN hli).1
  have hclean := isModNClean_hiddenLatticeOfTuple hN hli
  have hM := sampleRepLattice_le_stdEuclideanLattice N (sampleMap N B a)
  have hML := sublatticeModN_sampleRepLattice N B a
  let gen : EuclideanSpace ℝ (Fin m) := intToEuclid fun j ↦ ((sampleMap N B a j).val : ℤ)
  let w : EuclideanSpace ℝ (Fin m) := ∑ i : Fin n, ((a i).val : ℤ) • intToEuclid (B i)
  have hwL : w ∈ hiddenLatticeOfTuple B := Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hw_equiv : (hiddenBasisOfTuple hB).equivFun ⟨w, hwL⟩ = fun i ↦ ((a i).val : ℤ) := by
    apply (hiddenBasisOfTuple hB).equivFun.symm.injective
    rw [LinearEquiv.symm_apply_apply]
    apply Subtype.ext
    rw [Module.Basis.equivFun_symm_apply]
    simp only [Submodule.coe_sum, SetLike.val_smul, coe_hiddenBasisOfTuple_apply]; rfl
  have hcoord : coordModN hclean (hiddenBasisOfTuple hB)
      ⟨gen, (sublatticeModN_iff_le_congruenceLattice hM).mp hML
        (Submodule.subset_span rfl)⟩ = a := by
    rw [coordModN_eq_of_sub_mem hclean _ _ hwL (sampleGen_sub_mem N B a)]
    ext i; rw [piMod_apply, intToEuclidLinearEquiv_symm_coordEquiv, hw_equiv]; simp
  ext z; rw [mem_modImage_iff, Submodule.mem_span_singleton]
  have hsmul (c : ℤ) : (⟨c • gen, (sublatticeModN_iff_le_congruenceLattice hM).mp hML
      (Submodule.smul_mem _ c (Submodule.subset_span rfl))⟩ :
      congruenceLattice (N : ℤ) (hiddenLatticeOfTuple B)) =
      c • ⟨gen, (sublatticeModN_iff_le_congruenceLattice hM).mp hML
        (Submodule.subset_span rfl)⟩ := rfl
  constructor
  · rintro ⟨x, hxM, rfl⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxM
    exact ⟨c, by rw [hsmul, map_smul, hcoord]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c • gen, Submodule.smul_mem _ c (Submodule.subset_span rfl),
      by rw [hsmul, map_smul, hcoord]⟩

/-- Classical subset filter for `Finset α` without requiring a decidable instance in public
signatures. -/
noncomputable def classicalFilter {α : Type*} (s : Finset α) (p : α → Prop) : Finset α :=
  @Finset.filter α p (Classical.decPred p) s

lemma classicalFilter_def {α : Type*} (s : Finset α) (p : α → Prop) :
    classicalFilter s p = @Finset.filter α p (Classical.decPred p) s := by
  ext x; simp [classicalFilter]

@[simp, grind =]
lemma mem_classicalFilter {α : Type*} {s : Finset α} {p : α → Prop} {x : α} :
    x ∈ classicalFilter s p ↔ x ∈ s ∧ p x := by
  simp [classicalFilter]

/-- Solvable sample subset `\calH_{\delta,\mathrm{I}}(\fB) \subseteq \calH(\fB)` for Algorithm I:
elements `y ∈ \calH(\fB)` such that `y^{\perp_N}` admits a norm-sorted `δ`-Lovász-reduced basis
and every norm-sorted permutation `σ` of every `δ`-Lovász-reduced basis `u` of
`sampleOrthoLattice N y` recovers `completion (hiddenLatticeOfTuple B)` via Algorithm I. -/
noncomputable def solvableSampleAlgoI {m n : ℕ} (δ : ℝ) (N : ℕ) [NeZero N]
    (B : Fin n → Fin m → ℤ) : Finset (Fin m → ZMod N) :=
  classicalFilter (sampleSpace N B) fun y ↦
    (∃ (u : Module.Basis (Fin m) ℤ (sampleOrthoLattice N y)) (σ : Equiv.Perm (Fin m)),
      ZLattice.IsLovaszReduced δ (fun k ↦ (u k : EuclideanSpace ℝ (Fin m))) ∧
      Monotone (fun k ↦ ‖(u (σ k) : EuclideanSpace ℝ (Fin m))‖)) ∧
    ∀ (u : Module.Basis (Fin m) ℤ (sampleOrthoLattice N y)) (σ : Equiv.Perm (Fin m)),
      ZLattice.IsLovaszReduced δ (fun k ↦ (u k : EuclideanSpace ℝ (Fin m))) →
      Monotone (fun k ↦ ‖(u (σ k) : EuclideanSpace ℝ (Fin m))‖) →
      orthoLattice (algoISublattice n (fun k ↦ (u (σ k) : EuclideanSpace ℝ (Fin m)))) =
        completion (hiddenLatticeOfTuple B)

lemma solvableSampleAlgoI_def {m n : ℕ} (δ : ℝ) (N : ℕ) [NeZero N] (B : Fin n → Fin m → ℤ) :
    solvableSampleAlgoI δ N B =
      classicalFilter (sampleSpace N B) fun y ↦
        (∃ (u : Module.Basis (Fin m) ℤ (sampleOrthoLattice N y)) (σ : Equiv.Perm (Fin m)),
          ZLattice.IsLovaszReduced δ (fun k ↦ (u k : EuclideanSpace ℝ (Fin m))) ∧
          Monotone (fun k ↦ ‖(u (σ k) : EuclideanSpace ℝ (Fin m))‖)) ∧
        ∀ (u : Module.Basis (Fin m) ℤ (sampleOrthoLattice N y)) (σ : Equiv.Perm (Fin m)),
          ZLattice.IsLovaszReduced δ (fun k ↦ (u k : EuclideanSpace ℝ (Fin m))) →
          Monotone (fun k ↦ ‖(u (σ k) : EuclideanSpace ℝ (Fin m))‖) →
          orthoLattice (algoISublattice n (fun k ↦ (u (σ k) : EuclideanSpace ℝ (Fin m)))) =
            completion (hiddenLatticeOfTuple B) := by
  ext y; simp [solvableSampleAlgoI, mem_classicalFilter]

@[simp, grind =]
lemma mem_solvableSampleAlgoI_iff {m n : ℕ} {δ : ℝ} {N : ℕ} [NeZero N]
    {B : Fin n → Fin m → ℤ} {y : Fin m → ZMod N} :
    y ∈ solvableSampleAlgoI δ N B ↔ y ∈ sampleSpace N B ∧
      (∃ (u : Module.Basis (Fin m) ℤ (sampleOrthoLattice N y)) (σ : Equiv.Perm (Fin m)),
        ZLattice.IsLovaszReduced δ (fun k ↦ (u k : EuclideanSpace ℝ (Fin m))) ∧
        Monotone (fun k ↦ ‖(u (σ k) : EuclideanSpace ℝ (Fin m))‖)) ∧
      ∀ (u : Module.Basis (Fin m) ℤ (sampleOrthoLattice N y)) (σ : Equiv.Perm (Fin m)),
        ZLattice.IsLovaszReduced δ (fun k ↦ (u k : EuclideanSpace ℝ (Fin m))) →
        Monotone (fun k ↦ ‖(u (σ k) : EuclideanSpace ℝ (Fin m))‖) →
        orthoLattice (algoISublattice n (fun k ↦ (u (σ k) : EuclideanSpace ℝ (Fin m)))) =
          completion (hiddenLatticeOfTuple B) :=
  mem_classicalFilter

/-- Solvable sample subset `\calH_{\delta,\mathrm{II}}(\fB) \subseteq \calH(\fB)` for Algorithm
II: elements `y ∈ \calH(\fB)` such that `y_N` admits a norm-sorted `δ`-Lovász-reduced basis and
every norm-sorted permutation `σ` of every `δ`-Lovász-reduced basis `u` of
`sampleCongruenceLattice N y` recovers `completion (hiddenLatticeOfTuple B)` via Algorithm II. -/
noncomputable def solvableSampleAlgoII {m n : ℕ} (δ : ℝ) (N : ℕ) [NeZero N]
    (B : Fin n → Fin m → ℤ) : Finset (Fin m → ZMod N) :=
  classicalFilter (sampleSpace N B) fun y ↦
    (∃ (u : Module.Basis (Fin m) ℤ (sampleCongruenceLattice N y)) (σ : Equiv.Perm (Fin m)),
      ZLattice.IsLovaszReduced δ (fun k ↦ (u k : EuclideanSpace ℝ (Fin m))) ∧
      Monotone (fun k ↦ ‖(u (σ k) : EuclideanSpace ℝ (Fin m))‖)) ∧
    ∀ (u : Module.Basis (Fin m) ℤ (sampleCongruenceLattice N y)) (σ : Equiv.Perm (Fin m)),
      ZLattice.IsLovaszReduced δ (fun k ↦ (u k : EuclideanSpace ℝ (Fin m))) →
      Monotone (fun k ↦ ‖(u (σ k) : EuclideanSpace ℝ (Fin m))‖) →
      completion (algoIISublattice n (fun k ↦ (u (σ k) : EuclideanSpace ℝ (Fin m)))) =
        completion (hiddenLatticeOfTuple B)

lemma solvableSampleAlgoII_def {m n : ℕ} (δ : ℝ) (N : ℕ) [NeZero N] (B : Fin n → Fin m → ℤ) :
    solvableSampleAlgoII δ N B =
      classicalFilter (sampleSpace N B) fun y ↦
        (∃ (u : Module.Basis (Fin m) ℤ (sampleCongruenceLattice N y)) (σ : Equiv.Perm (Fin m)),
          ZLattice.IsLovaszReduced δ (fun k ↦ (u k : EuclideanSpace ℝ (Fin m))) ∧
          Monotone (fun k ↦ ‖(u (σ k) : EuclideanSpace ℝ (Fin m))‖)) ∧
        ∀ (u : Module.Basis (Fin m) ℤ (sampleCongruenceLattice N y)) (σ : Equiv.Perm (Fin m)),
          ZLattice.IsLovaszReduced δ (fun k ↦ (u k : EuclideanSpace ℝ (Fin m))) →
          Monotone (fun k ↦ ‖(u (σ k) : EuclideanSpace ℝ (Fin m))‖) →
          completion (algoIISublattice n (fun k ↦ (u (σ k) : EuclideanSpace ℝ (Fin m)))) =
            completion (hiddenLatticeOfTuple B) := by
  ext y; simp [solvableSampleAlgoII, mem_classicalFilter]

@[simp, grind =]
lemma mem_solvableSampleAlgoII_iff {m n : ℕ} {δ : ℝ} {N : ℕ} [NeZero N]
    {B : Fin n → Fin m → ℤ} {y : Fin m → ZMod N} :
    y ∈ solvableSampleAlgoII δ N B ↔ y ∈ sampleSpace N B ∧
      (∃ (u : Module.Basis (Fin m) ℤ (sampleCongruenceLattice N y)) (σ : Equiv.Perm (Fin m)),
        ZLattice.IsLovaszReduced δ (fun k ↦ (u k : EuclideanSpace ℝ (Fin m))) ∧
        Monotone (fun k ↦ ‖(u (σ k) : EuclideanSpace ℝ (Fin m))‖)) ∧
      ∀ (u : Module.Basis (Fin m) ℤ (sampleCongruenceLattice N y)) (σ : Equiv.Perm (Fin m)),
        ZLattice.IsLovaszReduced δ (fun k ↦ (u k : EuclideanSpace ℝ (Fin m))) →
        Monotone (fun k ↦ ‖(u (σ k) : EuclideanSpace ℝ (Fin m))‖) →
        completion (algoIISublattice n (fun k ↦ (u (σ k) : EuclideanSpace ℝ (Fin m)))) =
          completion (hiddenLatticeOfTuple B) :=
  mem_classicalFilter

/-! ### Step 2 & Step 3 for Theorem 14 -/

private lemma norm_comp_le_rpow_mul_sublatticeSuccessiveMin {m : ℕ} {δ : ℝ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) [DiscreteTopology Λ]
    (b : Module.Basis (Fin m) ℤ Λ)
    (hred : ZLattice.IsLovaszReduced δ (fun k ↦ (b k : EuclideanSpace ℝ (Fin m))))
    (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1) {σ : Equiv.Perm (Fin m)}
    (hmono : Monotone fun k ↦ ‖(b (σ k) : EuclideanSpace ℝ (Fin m))‖)
    {j i : Fin m} (hji : j ≤ i) (idx : Fin (Module.finrank ℤ Λ)) (hidx : idx.1 = i.1) :
    ‖(b (σ j) : EuclideanSpace ℝ (Fin m))‖ ≤
      ((δ - 1 / 4)⁻¹) ^ (((m - 1 : ℕ) : ℝ) / 2) * ZLattice.sublatticeSuccessiveMin Λ idx := by
  let S : Finset (Fin m) := Finset.Ici i
  have hS_card : S.card = m - i.1 := Fin.card_Ici i
  have hex : ∃ k ∈ S, σ k ≤ i := by
    by_contra! hall
    have himg : S.image σ ⊆ Finset.Ioi i := fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩; exact Finset.mem_Ioi.mpr (hall k hk)
    have hcard := (Finset.card_image_of_injective S σ.injective).symm.trans_le
      ((Finset.card_le_card himg).trans_eq (Fin.card_Ioi i))
    omega
  obtain ⟨k, hkS, hki⟩ := hex
  have hbound := norm_le_rpow_mul_sublatticeSuccessiveMin_of_isLovaszReduced Λ b hred hδ hδ1 hki
  have hidx_eq : (⟨i.1, by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]; exact i.2⟩ :
      Fin (Module.finrank ℤ Λ)) = idx := Fin.ext hidx.symm
  rw [hidx_eq] at hbound
  exact (hmono (hji.trans (Finset.mem_Ici.mp hkS))).trans hbound

/-- Deterministic Step-2 LLL upper bound on the `(m - n)`-th norm-sorted basis vector of
`sampleOrthoLattice N (sampleMap N B a)`:
- for `2 ≤ m - n`, `‖u(σ(m-n-1))‖ ≤ c^((m-1)/2) * ((2/3)(m-n))^((m-n)/2) * μ^n`,
- for `m - n = 1`, `‖u(σ 0)‖ ≤ c^((m-1)/2) * μ^n`. -/
theorem norm_algoI_basis_le {m n : ℕ} {μ δ : ℝ} {N : ℕ} [NeZero N]
    (hnm : n < m) (hδ : 1 / 4 < δ) (hδ1 : δ < 1)
    {B : Fin n → Fin m → ℤ} (hB : LinearIndependent ℤ B)
    (hsz : basisSize (fun i ↦ intToEuclid (B i)) ≤ μ) (a : Fin n → ZMod N)
    (u : Module.Basis (Fin m) ℤ (sampleOrthoLattice N (sampleMap N B a)))
    (hred : ZLattice.IsLovaszReduced δ (fun k ↦ (u k : EuclideanSpace ℝ (Fin m))))
    {σ : Equiv.Perm (Fin m)} (hmono : Monotone fun k ↦ ‖(u (σ k) : EuclideanSpace ℝ (Fin m))‖) :
    (2 ≤ m - n →
      ‖(u (σ ⟨m - n - 1, by omega⟩) : EuclideanSpace ℝ (Fin m))‖ ≤
        ((δ - 1 / 4)⁻¹) ^ (((m - 1 : ℕ) : ℝ) / 2) *
          ((2 / 3 : ℝ) * (m - n : ℕ)) ^ (((m - n : ℕ) : ℝ) / 2) * μ ^ n) ∧
    (m - n = 1 →
      ‖(u (σ ⟨0, by omega⟩) : EuclideanSpace ℝ (Fin m))‖ ≤
        ((δ - 1 / 4)⁻¹) ^ (((m - 1 : ℕ) : ℝ) / 2) * μ ^ n) := by
  let L := hiddenLatticeOfTuple B; let y := sampleMap N B a; let Λ := sampleOrthoLattice N y
  have hL_std := hiddenLatticeOfTuple_le_stdEuclideanLattice B
  have hrankL := finrank_hiddenLatticeOfTuple hB
  have hrankOrtho : Module.finrank ℤ (orthoLattice L) = m - n := by
    rw [finrank_orthoLattice hL_std, hrankL]
  have hL_ortho_le : orthoLattice L ≤ Λ := by
    rw [show Λ = orthoLatticeModN (N : ℤ) (sampleRepLattice N y) from
      (orthoLatticeModN_sampleRepLattice N y).symm]
    exact orthoLattice_le_orthoLatticeModN_of_sublatticeModN
      (sampleRepLattice_le_stdEuclideanLattice N y) (sublatticeModN_sampleRepLattice N B a)
  have hΛ_disc := discreteTopology_of_le_stdEuclideanLattice
    (sampleOrthoLattice_le_stdEuclideanLattice N y)
  have hrankΛ : Module.finrank ℤ Λ = m := finrank_sampleOrthoLattice y
  let idxΛ : Fin (Module.finrank ℤ Λ) := ⟨m - n - 1, by rw [hrankΛ]; omega⟩
  let idxO : Fin (Module.finrank ℤ (orthoLattice L)) := ⟨m - n - 1, by rw [hrankOrtho]; omega⟩
  have hmin_le : ZLattice.sublatticeSuccessiveMin Λ idxΛ ≤
      ZLattice.sublatticeSuccessiveMin (orthoLattice L) idxO :=
    ZLattice.sublatticeSuccessiveMin_le_of_le hL_ortho_le idxO (by rw [hrankΛ]; omega)
  have hvol_ortho : ZLattice.sublatticeCovolume (orthoLattice L) ≤ μ ^ n := by
    have h1 := sublatticeVolume_le_basisSize_pow hL_std (hiddenBasisOfTuple hB)
    rw [basisSizeOfBasis_hiddenBasisOfTuple hB] at h1
    exact (sublatticeVolume_orthoLattice_le hL_std).trans
      (h1.trans (pow_le_pow_left₀ (basisSize_nonneg _) hsz n))
  have hc_nonneg : 0 ≤ ((δ - 1 / 4)⁻¹) ^ (((m - 1 : ℕ) : ℝ) / 2) := by positivity
  have hlll : ‖(u (σ ⟨m - n - 1, by omega⟩) : EuclideanSpace ℝ (Fin m))‖ ≤
      ((δ - 1 / 4)⁻¹) ^ (((m - 1 : ℕ) : ℝ) / 2) *
        ZLattice.sublatticeSuccessiveMin (orthoLattice L) idxO :=
    (@norm_comp_le_rpow_mul_sublatticeSuccessiveMin m δ Λ hΛ_disc u hred hδ hδ1.le
      σ hmono ⟨m - n - 1, by omega⟩ ⟨m - n - 1, by omega⟩ le_rfl idxΛ rfl).trans
      (mul_le_mul_of_nonneg_left hmin_le hc_nonneg)
  refine ⟨fun hge2 ↦ ?_, fun heq1 ↦ ?_⟩
  · have hmink := sublatticeSuccessiveMin_le_two_thirds_rpow_mul_volume
      (orthoLattice_le_stdEuclideanLattice L) (by rw [hrankOrtho]; exact hge2) idxO
    rw [hrankOrtho] at hmink
    have hstep := hmink.trans (mul_le_mul_of_nonneg_left hvol_ortho (by positivity))
    exact (hlll.trans (mul_le_mul_of_nonneg_left hstep hc_nonneg)).trans_eq (mul_assoc _ _ _).symm
  · have hidx : (⟨m - n - 1, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hidx] at hlll
    have hrank1 : Module.finrank ℤ (orthoLattice L) = 1 := by rw [hrankOrtho, heq1]
    have hmin_vol : ZLattice.sublatticeSuccessiveMin (orthoLattice L) idxO ≤
        ZLattice.sublatticeCovolume (orthoLattice L) := by
      have hprod_ge : ZLattice.sublatticeSuccessiveMin (orthoLattice L)
          ⟨0, by rw [hrank1]; decide⟩ =
          ∏ i : Fin (Module.finrank ℤ (orthoLattice L)),
            ZLattice.sublatticeSuccessiveMin (orthoLattice L) i := by
        have he : Fin (Module.finrank ℤ (orthoLattice L)) ≃ Fin 1 := finCongr hrank1
        rw [← Equiv.prod_comp he.symm, Fin.prod_univ_one]
        congr 1; exact Fin.ext (Nat.lt_one_iff.mp ((he.symm 0).isLt.trans_eq hrank1)).symm
      rw [show idxO = ⟨0, by rw [hrank1]; decide⟩ from Fin.ext (by dsimp [idxO]; omega), hprod_ge]
      have hmink1 := ZLattice.prod_sublatticeSuccessiveMin_le_hermiteConstant (orthoLattice L)
      have hhc1 : ZLattice.hermiteConstant (Module.finrank ℤ (orthoLattice L)) ^
          (((Module.finrank ℤ (orthoLattice L) : ℕ) : ℝ) / 2) = 1 := by
        rw [hrank1, ZLattice.hermiteConstant_one, Real.one_rpow]
      rwa [hhc1, one_mul] at hmink1
    exact hlll.trans (mul_le_mul_of_nonneg_left (hmin_vol.trans hvol_ortho) hc_nonneg)

private lemma exists_lll_perm {m : ℕ} (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m)))
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) (hrank : Module.finrank ℤ Λ = m)
    {δ : ℝ} (hδ : 1 / 4 < δ) (hδ1 : δ < 1) :
    ∃ (u : Module.Basis (Fin m) ℤ Λ) (σ : Equiv.Perm (Fin m)),
      ZLattice.IsLovaszReduced δ (fun k ↦ (u k : EuclideanSpace ℝ (Fin m))) ∧
      Monotone (fun k ↦ ‖(u (σ k) : EuclideanSpace ℝ (Fin m))‖) := by
  have := discreteTopology_of_le_stdEuclideanLattice hΛ
  have := module_free_of_le_stdEuclideanLattice hΛ
  have := module_finite_of_le_stdEuclideanLattice hΛ
  let b₀ : Module.Basis (Fin m) ℤ Λ := (Module.Free.chooseBasis ℤ Λ).reindex
    (Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, hrank, Fintype.card_fin]))
  obtain ⟨u, hred, -⟩ := exists_basis_isLovaszReduced_sublatticeSuccessiveMin hΛ b₀ hδ hδ1
  let σ : Equiv.Perm (Fin m) :=
    Tuple.sort fun k : Fin m ↦ ‖(u k : EuclideanSpace ℝ (Fin m))‖
  have hmono : Monotone fun k ↦ ‖(u (σ k) : EuclideanSpace ℝ (Fin m))‖ :=
    Tuple.monotone_sort fun k : Fin m ↦ ‖(u k : EuclideanSpace ℝ (Fin m))‖
  exact ⟨u, σ, hred, hmono⟩

private lemma sublatticeSuccessiveMin_congr_mod {m : ℕ}
    {L₁ L₂ : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hL : L₁ = L₂)
    (k : ℕ) (h₁ : k < Module.finrank ℤ L₁) (h₂ : k < Module.finrank ℤ L₂) :
    ZLattice.sublatticeSuccessiveMin L₁ ⟨k, h₁⟩ =
      ZLattice.sublatticeSuccessiveMin L₂ ⟨k, h₂⟩ := by subst hL; rfl

private theorem main_theorem_I_of_bounds {m n N : ℕ} [NeZero N] {μ δ ε : ℝ}
    (hμ : 1 ≤ μ) (hn : 3 ≤ n) (hnm : n < m) (hδ : 1 / 4 < δ) (hδ1 : δ < 1)
    (hε : 0 < ε) (hε1 : ε < 1) (hN2 : 2 ≤ N)
    (hge2 : 2 ≤ m - n →
      ((δ - 1 / 4)⁻¹) ^ (((m - 1 : ℕ) : ℝ) / 2) *
          ((2 / 3 : ℝ) * (m - n : ℕ)) ^ (((m - n : ℕ) : ℝ) / 2) * μ ^ n <
        kEps n N ε / (Real.sqrt n * μ))
    (heq1 : m - n = 1 →
      ((δ - 1 / 4)⁻¹) ^ (((m - 1 : ℕ) : ℝ) / 2) * μ ^ n <
        kEpsSharp n N ε / (Real.sqrt n * μ))
    (B : Fin n → Fin m → ℤ)
    (hli : LinearIndependent (ZMod N) (fun i ↦ intPiMod N m (B i)))
    (hsz : basisSize (fun i ↦ intToEuclid (B i)) ≤ μ) :
    1 - ε ≤ ((solvableSampleAlgoI δ N B).card : ℝ) / ((sampleSpace N B).card : ℝ) := by
  have hB : LinearIndependent ℤ B := (isModNClean_of_linearIndependent_zmod hN2 hli).1
  have hclean := isModNClean_hiddenLatticeOfTuple hN2 hli
  let good : Finset (Fin n → ZMod N) :=
    if h1 : m - n = 1 then Finset.univ.filter fun a : Fin n → ZMod N ↦
      kEpsSharp n N ε < ZLattice.sublatticeSuccessiveMin
        (modSubgroupOrthoLattice N (Submodule.span ℤ {a}))
        ⟨0, by rw [finrank_modSubgroupOrthoLattice (NeZero.ne N)]; omega⟩
    else Finset.univ.filter fun a : Fin n → ZMod N ↦
      kEps n N ε < ZLattice.sublatticeSuccessiveMin
        (modSubgroupOrthoLattice N (Submodule.span ℤ {a}))
        ⟨0, by rw [finrank_modSubgroupOrthoLattice (NeZero.ne N)]; omega⟩
  have hgood_prob : 1 - ε ≤ (1 / (N : ℝ) ^ n) * (good.card : ℝ) := by
    by_cases h1 : m - n = 1
    · simpa [good, h1] using card_lambda1_gt_kEpsSharp_ge (N := N) hn hε hε1
    · simpa [good, h1] using card_lambda1_gt_kEps_ge (N := N) hn hε hε1
  have himg_sub : good.image (sampleMap N B) ⊆ solvableSampleAlgoI δ N B := by
    intro y hy; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    rw [mem_solvableSampleAlgoI_iff]
    refine ⟨mem_sampleSpace_iff.mpr ⟨a, rfl⟩,
      exists_lll_perm _ (sampleOrthoLattice_le_stdEuclideanLattice N _)
        (finrank_sampleOrthoLattice _) hδ hδ1,
      fun u σ hred hmono ↦ ?_⟩
    let uσ : Module.Basis (Fin m) ℤ (orthoLatticeModN (N : ℤ)
        (sampleRepLattice N (sampleMap N B a))) :=
      (u.reindex σ.symm).map (LinearEquiv.ofEq _ _ (orthoLatticeModN_sampleRepLattice N _).symm)
    have huσ_apply (k : Fin m) :
        (uσ k : EuclideanSpace ℝ (Fin m)) = (u (σ k) : EuclideanSpace ℝ (Fin m)) := by simp [uσ]
    have hbound := norm_algoI_basis_le hnm hδ hδ1 hB hsz a u hred hmono
    have hS : modSubgroupOrthoLattice (N : ℤ).natAbs
        (modImage hclean (sampleRepLattice_le_stdEuclideanLattice N _)
          (sublatticeModN_sampleRepLattice N B a) (hiddenBasisOfTuple hB)) =
        modSubgroupOrthoLattice N (Submodule.span ℤ {a}) := by
      change modSubgroupOrthoLattice N _ = _; rw [modImage_sampleRepLattice hN2 hli a]
    have hrank_eq : 0 < Module.finrank ℤ (modSubgroupOrthoLattice (N : ℤ).natAbs
        (modImage hclean (sampleRepLattice_le_stdEuclideanLattice N _)
          (sublatticeModN_sampleRepLattice N B a) (hiddenBasisOfTuple hB))) := by
      rw [hS, finrank_modSubgroupOrthoLattice (NeZero.ne N)]; omega
    have hshort : ‖(uσ ⟨m - n - 1, by omega⟩ : EuclideanSpace ℝ (Fin m))‖ <
        ZLattice.sublatticeSuccessiveMin
          (modSubgroupOrthoLattice (N : ℤ).natAbs
            (modImage hclean (sampleRepLattice_le_stdEuclideanLattice N _)
              (sublatticeModN_sampleRepLattice N B a) (hiddenBasisOfTuple hB)))
          ⟨0, hrank_eq⟩ / (Real.sqrt n * μ) := by
      rw [huσ_apply, sublatticeSuccessiveMin_congr_mod hS 0 hrank_eq
        (by rw [finrank_modSubgroupOrthoLattice (NeZero.ne N)]; omega)]
      have hdenom : 0 < Real.sqrt n * μ := by positivity
      by_cases h1 : m - n = 1
      · have hga : kEpsSharp n N ε < ZLattice.sublatticeSuccessiveMin
            (modSubgroupOrthoLattice N (Submodule.span ℤ {a}))
            ⟨0, by rw [finrank_modSubgroupOrthoLattice (NeZero.ne N)]; omega⟩ := by
          simpa [good, h1] using ha
        rw [show (⟨m - n - 1, by omega⟩ : Fin m) = ⟨0, by omega⟩ from
          Fin.ext (by dsimp only; omega)]
        exact (hbound.2 h1).trans_lt ((heq1 h1).trans (div_lt_div_of_pos_right hga hdenom))
      · have hge : 2 ≤ m - n := by omega
        have hga : kEps n N ε < ZLattice.sublatticeSuccessiveMin
            (modSubgroupOrthoLattice N (Submodule.span ℤ {a}))
            ⟨0, by rw [finrank_modSubgroupOrthoLattice (NeZero.ne N)]; omega⟩ := by
          simpa [good, h1] using ha
        exact (hbound.1 hge).trans_lt ((hge2 hge).trans (div_lt_div_of_pos_right hga hdenom))
    have hrec := orthoLattice_algoISublattice_eq_completion (by omega : 0 < n) hnm
      (Nat.cast_ne_zero.mpr (NeZero.ne N)) hclean
      (sampleRepLattice_le_stdEuclideanLattice N _) (sublatticeModN_sampleRepLattice N B a)
      (hiddenBasisOfTuple hB) (by rw [basisSizeOfBasis_hiddenBasisOfTuple]; exact hsz)
      (by omega : m - n ≤ m) uσ (by simpa [huσ_apply] using hmono) hshort
    have hspan_eq : algoISublattice n (fun k ↦ (uσ k : EuclideanSpace ℝ (Fin m))) =
        algoISublattice n (fun k ↦ (u (σ k) : EuclideanSpace ℝ (Fin m))) := by
      rw [algoISublattice_eq_span_range n (by omega), algoISublattice_eq_span_range n (by omega)]
      simp only [huσ_apply]
    rwa [← hspan_eq]
  have hcard_le : good.card ≤ (solvableSampleAlgoI δ N B).card :=
    (Finset.card_image_of_injective good (sampleMap_injective hli)).symm.trans_le
      (Finset.card_le_card himg_sub)
  rw [card_sampleSpace N hli, div_eq_mul_inv, mul_comm, ← one_div, Nat.cast_pow]
  exact hgood_prob.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard_le) (by positivity))

/-- **Theorem 14 (natural logarithm)**: for `1 ≤ μ`, `3 ≤ n < m`,
`0 < N` (`[NeZero N]`), `δ ∈ (1/4, 1)`, `ε ∈ (0, 1)` satisfying the Algorithm I main condition,
every `B ∈ \Omega(n, m, \mu)` satisfies
`#\calH_{\delta,\mathrm{I}}(\fB) / #\calH(\fB) ≥ 1 - ε`. -/
theorem main_theorem_I {m n N : ℕ} [NeZero N] {μ δ ε : ℝ}
    (hμ : 1 ≤ μ) (hn : 3 ≤ n) (hnm : n < m) (hδ : 1 / 4 < δ) (hδ1 : δ < 1)
    (hε : 0 < ε) (hε1 : ε < 1)
    (hcond :
      (m : ℝ) * (n : ℝ) / 2 * Real.log ((δ - 1 / 4)⁻¹) +
          (n : ℝ) * ((n : ℝ) + 1) * Real.log μ +
          (n : ℝ) * ((m : ℝ) - (n : ℝ)) / 2 * Real.log ((2 / 3 : ℝ) * ((m : ℝ) - (n : ℝ))) +
          (n : ℝ) * Real.log (3 * Real.sqrt n) + 1 <
        Real.log ((N : ℝ) * ε))
    (B : Fin n → Fin m → ℤ)
    (hli : LinearIndependent (ZMod N) (fun i ↦ intPiMod N m (B i)))
    (hsz : basisSize (fun i ↦ intToEuclid (B i)) ≤ μ) :
    1 - ε ≤ ((solvableSampleAlgoI δ N B).card : ℝ) / ((sampleSpace N B).card : ℝ) := by
  obtain ⟨hN2, hge2, heq1⟩ :=
    step3_algoI_bound_of_log hμ hn hnm (NeZero.pos N) hδ hδ1 hε hε1 hcond
  exact main_theorem_I_of_bounds hμ hn hnm hδ hδ1 hε hε1 hN2 hge2 heq1 B hli hsz

/-- **Theorem 14 (base-`2` logarithm)**: for `1 ≤ μ`, `3 ≤ n < m`,
`0 < N` (`[NeZero N]`), `δ ∈ (1/4, 1)`, `ε ∈ (0, 1)` satisfying the base-`2` logarithm form of
the Algorithm I main condition, every `B ∈ \Omega(n, m, \mu)` satisfies
`#\calH_{\delta,\mathrm{I}}(\fB) / #\calH(\fB) ≥ 1 - ε`. -/
theorem main_theorem_I_logb {m n N : ℕ} [NeZero N] {μ δ ε : ℝ}
    (hμ : 1 ≤ μ) (hn : 3 ≤ n) (hnm : n < m) (hδ : 1 / 4 < δ) (hδ1 : δ < 1)
    (hε : 0 < ε) (hε1 : ε < 1)
    (hcond :
      (m : ℝ) * (n : ℝ) / 2 * Real.logb 2 ((δ - 1 / 4)⁻¹) +
          (n : ℝ) * ((n : ℝ) + 1) * Real.logb 2 μ +
          (n : ℝ) * ((m : ℝ) - (n : ℝ)) / 2 *
            Real.logb 2 ((2 / 3 : ℝ) * ((m : ℝ) - (n : ℝ))) +
          (n : ℝ) * Real.logb 2 (3 * Real.sqrt n) + 1 <
        Real.logb 2 ((N : ℝ) * ε))
    (B : Fin n → Fin m → ℤ)
    (hli : LinearIndependent (ZMod N) (fun i ↦ intPiMod N m (B i)))
    (hsz : basisSize (fun i ↦ intToEuclid (B i)) ≤ μ) :
    1 - ε ≤ ((solvableSampleAlgoI δ N B).card : ℝ) / ((sampleSpace N B).card : ℝ) := by
  obtain ⟨hN2, hge2, heq1⟩ :=
    step3_algoI_bound_of_logb hμ hn hnm (NeZero.pos N) hδ hδ1 hε hε1 hcond
  exact main_theorem_I_of_bounds hμ hn hnm hδ hδ1 hε hε1 hN2 hge2 heq1 B hli hsz

/-! ### Lemma 19, Step 2 & Theorem 15 -/

private lemma norm_sum_smul_le_of_basisSize {m n : ℕ} {μ : ℝ} (hn : 0 < n) (hμ : 1 ≤ μ)
    {x : EuclideanSpace ℝ (Fin n)} {v : Fin n → EuclideanSpace ℝ (Fin m)}
    (hv : basisSize v ≤ μ) :
    ‖∑ i : Fin n, x i • v i‖ ≤ ‖x‖ * (n : ℝ) * μ ^ 2 := by
  have hnorm_sum : ‖∑ i : Fin n, x i • v i‖ ≤ ∑ i : Fin n, |x i| * ‖v i‖ :=
    (norm_sum_le Finset.univ fun i ↦ x i • v i).trans_eq <|
      Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs]
  have hcoord : ∀ i : Fin n, |x i| ≤ ‖x‖ := fun i ↦ by
    have hsq : |x i| ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [sq_abs, EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs, sq_abs] using
        Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ i)
    nlinarith [abs_nonneg (x i), norm_nonneg x]
  have hcs : ∑ i : Fin n, ‖v i‖ ≤ Real.sqrt n * Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ ‖v i‖)
  have hsum_norm : ∑ i : Fin n, ‖v i‖ ≤ (n : ℝ) * μ := by
    have hsq_le : ∑ i : Fin n, ‖v i‖ ^ 2 ≤ (n : ℝ) * μ ^ 2 := by
      rw [← mul_basisSize_sq hn]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (basisSize_nonneg v) hv 2)
        (Nat.cast_nonneg n)
    have hsqrt_le : Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) ≤ Real.sqrt n * μ := by
      have h1 := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by linarith)] at h1
    calc ∑ i : Fin n, ‖v i‖
        ≤ Real.sqrt n * Real.sqrt (∑ i : Fin n, ‖v i‖ ^ 2) := hcs
      _ ≤ Real.sqrt n * (Real.sqrt n * μ) :=
          mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg n)
      _ = (n : ℝ) * μ := by rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have h1 : ∑ i : Fin n, |x i| * ‖v i‖ ≤ ‖x‖ * ∑ i : Fin n, ‖v i‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcoord i) (norm_nonneg _)
  have hμ1_sq : (n : ℝ) * μ ≤ (n : ℝ) * μ ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg n)
  exact hnorm_sum.trans (h1.trans ((mul_le_mul_of_nonneg_left hsum_norm (norm_nonneg x)).trans
    ((mul_le_mul_of_nonneg_left hμ1_sq (norm_nonneg x)).trans_eq (mul_assoc _ _ _).symm)))

/-- Successive-minima bound on `Q(a)`: `λ_n(Q(a)) ≤ λ_n((ℤ a)_N) * n * μ^2`. -/
theorem sublatticeSuccessiveMin_Q_le {m n : ℕ} {μ : ℝ} {N : ℕ} [NeZero N]
    (hn : 0 < n) (hN : 2 ≤ N) (hμ : 1 ≤ μ) {B : Fin n → Fin m → ℤ}
    (hli : LinearIndependent (ZMod N) (fun i ↦ intPiMod N m (B i)))
    (hsz : basisSize (fun i ↦ intToEuclid (B i)) ≤ μ) (a : Fin n → ZMod N) :
    ZLattice.sublatticeSuccessiveMin
        (sublatticeQ (isModNClean_hiddenLatticeOfTuple hN hli)
          (sampleRepLattice_le_stdEuclideanLattice N (sampleMap N B a))
          (sublatticeModN_sampleRepLattice N B a)
          (hiddenBasisOfTuple (isModNClean_of_linearIndependent_zmod hN hli).1))
        ⟨n - 1, by
          have hB := (isModNClean_of_linearIndependent_zmod hN hli).1
          have hS : modSubgroupCongruenceLattice (N : ℤ).natAbs
              (modImage (isModNClean_hiddenLatticeOfTuple hN hli)
                (sampleRepLattice_le_stdEuclideanLattice N (sampleMap N B a))
                (sublatticeModN_sampleRepLattice N B a) (hiddenBasisOfTuple hB)) =
              modSubgroupCongruenceLattice N (Submodule.span ℤ {a}) := by
            change modSubgroupCongruenceLattice N _ = _; rw [modImage_sampleRepLattice hN hli a]
          rw [LinearEquiv.finrank_eq (sublatticeQEquiv _ _ _ _), hS,
            finrank_modSubgroupCongruenceLattice (NeZero.ne N)]; omega⟩ ≤
      ZLattice.sublatticeSuccessiveMin
        (modSubgroupCongruenceLattice N (Submodule.span ℤ {a}))
        ⟨n - 1, by rw [finrank_modSubgroupCongruenceLattice (NeZero.ne N)]; omega⟩ *
        (n : ℝ) * μ ^ 2 := by
  have hB := (isModNClean_of_linearIndependent_zmod hN hli).1
  have hclean := isModNClean_hiddenLatticeOfTuple hN hli
  have hL_std := hiddenLatticeOfTuple_le_stdEuclideanLattice B
  have := discreteTopology_of_le_stdEuclideanLattice hL_std
  have hM := sampleRepLattice_le_stdEuclideanLattice N (sampleMap N B a)
  have hML := sublatticeModN_sampleRepLattice N B a
  set Q := sublatticeQ hclean hM hML (hiddenBasisOfTuple hB)
  set S := modSubgroupCongruenceLattice N (Submodule.span ℤ {a})
  have hQ_disc : DiscreteTopology Q := discreteTopology_of_le_stdEuclideanLattice
    ((sublatticeQ_le hclean hM hML (hiddenBasisOfTuple hB)).trans hL_std)
  have hS : modSubgroupCongruenceLattice (N : ℤ).natAbs
      (modImage hclean hM hML (hiddenBasisOfTuple hB)) = S := by
    change modSubgroupCongruenceLattice N _ = S; rw [modImage_sampleRepLattice hN hli a]
  have hrankQ : Module.finrank ℤ Q = n := by
    rw [LinearEquiv.finrank_eq (sublatticeQEquiv hclean hM hML (hiddenBasisOfTuple hB)), hS,
      finrank_modSubgroupCongruenceLattice (NeZero.ne N)]
  have hrankS : Module.finrank ℤ S = n := finrank_modSubgroupCongruenceLattice (NeZero.ne N) _
  obtain ⟨x, hx_li, hx⟩ := ZLattice.exists_linearIndependent_norm_eq_sublatticeSuccessiveMin S
  let x' : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ x ⟨j.1, by rw [hrankS]; exact j.2⟩
  have hx'_li : LinearIndependent ℝ x' := hx_li.comp
    (fun j : Fin n ↦ ⟨j.1, by rw [hrankS]; exact j.2⟩)
    (fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h))
  have hx'_mem : ∀ j : Fin n, x' j ∈ modSubgroupCongruenceLattice (N : ℤ).natAbs
      (modImage hclean hM hML (hiddenBasisOfTuple hB)) := fun j ↦ by rw [hS]; exact (hx _).1
  let v_fn : Fin n → ZLattice.stdEuclideanLattice n := fun j ↦
    ⟨x' j, modSubgroupCongruenceLattice_le_stdEuclideanLattice _ _ (hx'_mem j)⟩
  let q' : Fin n → EuclideanSpace ℝ (Fin m) := fun j ↦
    ((coordEquiv (hiddenBasisOfTuple hB)).symm (v_fn j)).1
  have hq'_mem : ∀ j : Fin n, q' j ∈ Q := fun j ↦
    (mem_sublatticeQ_iff hclean hM hML (hiddenBasisOfTuple hB)).mpr
      ⟨((coordEquiv (hiddenBasisOfTuple hB)).symm (v_fn j)).2,
        by rw [LinearEquiv.apply_symm_apply]; exact hx'_mem j⟩
  have hq'_eq : ∀ j : Fin n, q' j = ∑ i : Fin n, (x' j i) • intToEuclid (B i) := fun j ↦ by
    have hv_coord : (coordEquiv (hiddenBasisOfTuple hB)).symm (v_fn j) =
        ∑ i : Fin n, ((intToEuclidLinearEquiv n).symm (v_fn j) i) •
          hiddenBasisOfTuple hB i := by
      rw [coordEquiv_symm_apply]; set b := hiddenBasisOfTuple hB; simp [Basis.equivFun_symm_apply]
    rw [show q' j = ((coordEquiv (hiddenBasisOfTuple hB)).symm (v_fn j)).1 from rfl,
      hv_coord, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SetLike.val_smul, coe_hiddenBasisOfTuple_apply, ← Int.cast_smul_eq_zsmul ℝ]
    congr 1
    have hv_i := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w i)
      (intToEuclid_intToEuclidLinearEquiv_symm (v_fn j))
    simp only [intToEuclid_apply] at hv_i; exact_mod_cast hv_i
  let fB : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun z ↦ ∑ i : Fin n, z i • intToEuclid (B i)
      map_add' := fun z₁ z₂ ↦ by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c z ↦ by
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, smul_smul, Finset.smul_sum] }
  have hfB_inj : LinearMap.ker fB = ⊥ := LinearMap.ker_eq_bot'.mpr fun z hz ↦ by
    have hB_real : LinearIndependent ℝ (fun i ↦ intToEuclid (B i)) := by
      simpa [coe_hiddenBasisOfTuple_apply] using
        linearIndependent_real_of_basis (hiddenBasisOfTuple hB)
    ext i; exact (Fintype.linearIndependent_iff.mp hB_real) z hz i
  have hq'_li : LinearIndependent ℝ q' := by
    rw [show q' = fB ∘ x' by ext j k; rw [Function.comp_apply, hq'_eq j]; rfl]
    exact hx'_li.map' fB hfB_inj
  have hq'_norm : ∀ j : Fin n, ‖q' j‖ ≤
      ZLattice.sublatticeSuccessiveMin S ⟨n - 1, by rw [hrankS]; omega⟩ * (n : ℝ) * μ ^ 2 :=
    fun j ↦ by
      rw [hq'_eq j]
      have hx_le : ‖x' j‖ ≤
          ZLattice.sublatticeSuccessiveMin S ⟨n - 1, by rw [hrankS]; omega⟩ := by
        change ‖x ⟨j.1, by rw [hrankS]; exact j.2⟩‖ ≤ _
        rw [(hx _).2]
        exact ZLattice.monotone_sublatticeSuccessiveMin S (Fin.mk_le_mk.mpr (by omega))
      exact (norm_sum_smul_le_of_basisSize hn hμ hsz).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hx_le (Nat.cast_nonneg n)) (sq_nonneg μ))
  let idxLast : Fin (Module.finrank ℤ Q) := ⟨n - 1, by rw [hrankQ]; omega⟩
  exact ZLattice.sublatticeSuccessiveMin_le_of_linearIndependent Q idxLast
    (v := fun j : Fin (idxLast.1 + 1) ↦ q' ⟨j.1, by dsimp [idxLast] at j; omega⟩)
    (hq'_li.comp (fun j : Fin (idxLast.1 + 1) ↦ ⟨j.1, by dsimp [idxLast] at j; omega⟩)
      (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)))
    (fun j ↦ hq'_mem _) (fun j ↦ hq'_norm _)

/-- **Lemma 19**: for `3 ≤ n < m`, `0 < N`, `δ ∈ (1/4, 1)`,
`ε ∈ (0, 1)`, and `B ∈ \Omega`, at least a `(1 - ε)`-fraction of vectors `a ∈ (\ZZ/N\ZZ)^n`
satisfy that for every `δ`-Lovász-reduced basis `u` of `\cM(F_\fB(a))_N` and every norm-sorting
permutation `σ`, `‖u(σ(n - 1))‖ < c^((m-1)/2) * n * μ^2 * ℓ_ε(n, N)`. -/
theorem card_norm_lt_ellEps_ge {m n N : ℕ} [NeZero N] {μ δ ε : ℝ}
    (hn : 3 ≤ n) (hnm : n < m) (hδ : 1 / 4 < δ) (hδ1 : δ < 1) (hε : 0 < ε) (hε1 : ε < 1)
    {B : Fin n → Fin m → ℤ} (hΩ : IsInOmega μ N B) :
    1 - ε ≤
      (1 / (N : ℝ) ^ n) *
        ((classicalFilter Finset.univ fun a : Fin n → ZMod N ↦
          ∀ (u : Module.Basis (Fin m) ℤ (sampleCongruenceLattice N (sampleMap N B a)))
            (σ : Equiv.Perm (Fin m)),
            ZLattice.IsLovaszReduced δ (fun k ↦ (u k : EuclideanSpace ℝ (Fin m))) →
            Monotone (fun k ↦ ‖(u (σ k) : EuclideanSpace ℝ (Fin m))‖) →
            ‖(u (σ ⟨n - 1, by omega⟩) : EuclideanSpace ℝ (Fin m))‖ <
              ((δ - 1 / 4)⁻¹) ^ (((m - 1 : ℕ) : ℝ) / 2) * (n : ℝ) * μ ^ 2 *
                ellEps n N ε).card : ℝ) := by
  classical
  obtain ⟨hμ, hB, hli, hsz⟩ := isInOmega_iff.mp hΩ
  have hc_pos : 0 < ((δ - 1 / 4)⁻¹) ^ (((m - 1 : ℕ) : ℝ) / 2) := by positivity
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos N)) with hN1 | hN2
  · obtain rfl : N = 1 := hN1.symm
    have hcard_univ : (classicalFilter Finset.univ fun a : Fin n → ZMod 1 ↦
        ∀ (u : Module.Basis (Fin m) ℤ (sampleCongruenceLattice 1 (sampleMap 1 B a)))
          (σ : Equiv.Perm (Fin m)),
          ZLattice.IsLovaszReduced δ (fun k ↦ (u k : EuclideanSpace ℝ (Fin m))) →
          Monotone (fun k ↦ ‖(u (σ k) : EuclideanSpace ℝ (Fin m))‖) →
          ‖(u (σ ⟨n - 1, by omega⟩) : EuclideanSpace ℝ (Fin m))‖ <
            ((δ - 1 / 4)⁻¹) ^ (((m - 1 : ℕ) : ℝ) / 2) * (n : ℝ) * μ ^ 2 *
              ellEps n 1 ε).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨0, Finset.eq_singleton_iff_unique_mem.mpr ⟨mem_classicalFilter.mpr
        ⟨Finset.mem_univ 0, fun u σ hred hmono ↦ ?_⟩, fun x _ ↦ Subsingleton.elim x 0⟩⟩
      let Λ := sampleCongruenceLattice 1 (sampleMap 1 B 0)
      have hΛ_disc := discreteTopology_of_le_stdEuclideanLattice
        (sampleCongruenceLattice_le_stdEuclideanLattice 1 (sampleMap 1 B 0))
      have hrank : Module.finrank ℤ Λ = m := finrank_sampleCongruenceLattice _
      have hmin_le : ZLattice.sublatticeSuccessiveMin Λ ⟨n - 1, by rw [hrank]; omega⟩ ≤ 1 := by
        have htop : ZLattice.stdEuclideanLattice m ≤ Λ := by
          change ZLattice.stdEuclideanLattice m ≤ sampleCongruenceLattice 1 (sampleMap 1 B 0)
          rw [← congruenceLattice_sampleRepLattice 1 (sampleMap 1 B 0)]
          simpa using smul_stdEuclideanLattice_le_congruenceLattice (1 : ℤ) (sampleRepLattice 1 _)
        have hstd_rank : Module.finrank ℤ (ZLattice.stdEuclideanLattice m) = m :=
          finrank_stdEuclideanLattice m
        have hle := ZLattice.sublatticeSuccessiveMin_le_of_le htop
          ⟨n - 1, by rw [hstd_rank]; omega⟩ (by rw [hrank]; omega)
        have hstd1 : ZLattice.sublatticeSuccessiveMin (ZLattice.stdEuclideanLattice m)
            ⟨n - 1, by rw [finrank_stdEuclideanLattice]; omega⟩ = 1 := by
          rw [ZLattice.sublatticeSuccessiveMin_eq_successiveMin (ZLattice.stdEuclideanLattice m) _
            (j := ⟨n - 1, by rw [finrank_euclideanSpace_fin]; omega⟩) rfl,
            ZLattice.successiveMin_stdEuclideanLattice_euclideanUnitBall]
        exact hle.trans hstd1.le
      have hnorm_le : ‖(u (σ ⟨n - 1, by omega⟩) : EuclideanSpace ℝ (Fin m))‖ ≤
          ((δ - 1 / 4)⁻¹) ^ (((m - 1 : ℕ) : ℝ) / 2) * 1 :=
        (@norm_comp_le_rpow_mul_sublatticeSuccessiveMin m δ Λ hΛ_disc u hred hδ hδ1.le
          σ hmono ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ le_rfl
          ⟨n - 1, by rw [hrank]; omega⟩ rfl).trans (mul_le_mul_of_nonneg_left hmin_le hc_pos.le)
      have hell_gt1 : 1 < (n : ℝ) * μ ^ 2 * ellEps n 1 ε := by
        rw [ellEps_def, Nat.cast_one, Real.one_rpow, mul_one]
        have hrpow_gt1 : 1 < (Real.pi ^ 2 / (6 * ε)) ^ ((1 : ℝ) / n) := Real.one_lt_rpow
          (by rw [one_lt_div (by positivity)]; nlinarith [Real.pi_gt_three]) (by positivity)
        have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
        have hprod1 : 1 < 3 * (n : ℝ) * (Real.pi ^ 2 / (6 * ε)) ^ ((1 : ℝ) / n) := by
          nlinarith [mul_lt_mul_of_pos_left hrpow_gt1 (by positivity : (0 : ℝ) < 3 * n)]
        exact hprod1.trans_le (le_mul_of_one_le_left (by positivity) (by nlinarith))
      nlinarith [mul_lt_mul_of_pos_left hell_gt1 hc_pos]
    rw [hcard_univ]; simp; linarith
  · refine (card_lambdan_congruence_lt_ellEps_ge (N := N) hn hε hε1).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card fun a ha ↦ ?_))
        (by positivity))
    simp only [Finset.mem_filter, mem_classicalFilter, Finset.mem_univ, true_and] at ha ⊢
    intro u σ hred hmono
    have hclean := isModNClean_hiddenLatticeOfTuple hN2 hli
    have hL_std := hiddenLatticeOfTuple_le_stdEuclideanLattice B
    have := discreteTopology_of_le_stdEuclideanLattice hL_std
    have hM := sampleRepLattice_le_stdEuclideanLattice N (sampleMap N B a)
    have hML := sublatticeModN_sampleRepLattice N B a
    let Q := sublatticeQ hclean hM hML (hiddenBasisOfTuple hB)
    let Λ := sampleCongruenceLattice N (sampleMap N B a)
    have hQ_le_Λ : Q ≤ Λ := by
      change sublatticeQ hclean hM hML (hiddenBasisOfTuple hB) ≤
        sampleCongruenceLattice N (sampleMap N B a)
      rw [← congruenceLattice_sampleRepLattice N (sampleMap N B a), sublatticeQ_eq_inf]
      exact inf_le_left
    have hΛ_disc : DiscreteTopology Λ := discreteTopology_of_le_stdEuclideanLattice
      (sampleCongruenceLattice_le_stdEuclideanLattice N (sampleMap N B a))
    have hQ_disc : DiscreteTopology Q := discreteTopology_of_le_stdEuclideanLattice
      ((sublatticeQ_le hclean hM hML (hiddenBasisOfTuple hB)).trans hL_std)
    have hS : modSubgroupCongruenceLattice (N : ℤ).natAbs
        (modImage hclean hM hML (hiddenBasisOfTuple hB)) =
        modSubgroupCongruenceLattice N (Submodule.span ℤ {a}) := by
      change modSubgroupCongruenceLattice N _ = _; rw [modImage_sampleRepLattice hN2 hli a]
    have hrankQ : Module.finrank ℤ Q = n := by
      rw [LinearEquiv.finrank_eq (sublatticeQEquiv hclean hM hML (hiddenBasisOfTuple hB)), hS,
        finrank_modSubgroupCongruenceLattice (NeZero.ne N)]
    have hrankΛ : Module.finrank ℤ Λ = m := finrank_sampleCongruenceLattice _
    have hlll := @norm_comp_le_rpow_mul_sublatticeSuccessiveMin m δ Λ hΛ_disc u hred hδ hδ1.le σ
      hmono ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ le_rfl ⟨n - 1, by rw [hrankΛ]; omega⟩ rfl
    have hmin_le := ZLattice.sublatticeSuccessiveMin_le_of_le hQ_le_Λ
      ⟨n - 1, by rw [hrankQ]; omega⟩ (by rw [hrankΛ]; omega)
    have hQ_eq := sublatticeSuccessiveMin_Q_le (N := N) (by omega : 0 < n) hN2 hμ hli hsz a
    have hlt := mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right ha (by positivity : (0 : ℝ) < n)) (by positivity : (0 : ℝ) < μ ^ 2)
    refine (hlll.trans (mul_le_mul_of_nonneg_left (hmin_le.trans hQ_eq) hc_pos.le)).trans_lt
      ((mul_lt_mul_of_pos_left hlt hc_pos).trans_eq ?_)
    rw [mul_comm (ellEps n N ε), mul_assoc, mul_comm (ellEps n N ε), mul_assoc, mul_assoc]

/-- Step-2 lower bound for Algorithm II:
`(N : ℝ) / μ^n ≤ (1 / μ^n) * (Vol(\calL(\fB)_N) / ∏_{j < m - (n + 1)} λ_{n+1+j}(\cM(y)_N))`.
-/
theorem algoII_rhs_lower_bound {m n N : ℕ} [NeZero N] {μ : ℝ}
    (hnm : n < m) (hμ : 1 ≤ μ) {B : Fin n → Fin m → ℤ} (hB : LinearIndependent ℤ B)
    (y : Fin m → ZMod N) :
    (N : ℝ) / μ ^ n ≤
      (1 / μ ^ n) * (ZLattice.sublatticeCovolume
          (congruenceLattice (N : ℤ) (hiddenLatticeOfTuple B)) /
        ∏ j : Fin (m - (n + 1)), ZLattice.sublatticeSuccessiveMin (sampleCongruenceLattice N y)
          ⟨n + 1 + j.1, by rw [finrank_sampleCongruenceLattice]; omega⟩) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hμ_pos : 0 < μ := by linarith
  have hL_std := hiddenLatticeOfTuple_le_stdEuclideanLattice B
  have := discreteTopology_of_le_stdEuclideanLattice hL_std
  have hLN_disc := instDiscreteTopologyCongruenceLattice (N : ℤ) (hiddenLatticeOfTuple B)
  have hLN_lat := isZLattice_congruenceLattice hN0 (hiddenLatticeOfTuple B)
  obtain ⟨c, ⟨q, hq⟩, hc_vol⟩ := exists_dvd_covolume_congruenceLattice hL_std
    (hiddenBasisOfTuple hB) hN0
  have hc_pos : 0 < c := by
    have : (0 : ℝ) < (c : ℝ) := hc_vol ▸ ZLattice.covolume_pos _ volume
    exact_mod_cast this
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by rw [hq0, mul_zero] at hq; omega
  have hvol_ge : (N : ℝ) ^ (m - n) ≤
      ZLattice.sublatticeCovolume (congruenceLattice (N : ℤ) (hiddenLatticeOfTuple B)) := by
    rw [ZLattice.sublatticeCovolume_eq_covolume, hc_vol, hq, Int.natAbs_natCast, Nat.cast_mul,
      Nat.cast_pow]
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hq_pos)
  set Λ := sampleCongruenceLattice N y
  have hΛ_disc := discreteTopology_of_le_stdEuclideanLattice
    (sampleCongruenceLattice_le_stdEuclideanLattice N y)
  have hrankΛ : Module.finrank ℤ Λ = m := finrank_sampleCongruenceLattice y
  have hNR_ne : ((N : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
  set Nstd := ((N : ℤ) : ℝ) • ZLattice.stdEuclideanLattice m
  have hN_disc := ZLattice.discreteTopology_pointwise_smul (ZLattice.stdEuclideanLattice m) hNR_ne
  have hN_lat := ZLattice.isZLattice_pointwise_smul (ZLattice.stdEuclideanLattice m) hNR_ne
  have hrankN : Module.finrank ℤ Nstd = m := by
    rw [ZLattice.rank ℝ Nstd, finrank_euclideanSpace_fin]
  have hN_le_Λ : Nstd ≤ Λ := by
    change Nstd ≤ sampleCongruenceLattice N y; rw [← congruenceLattice_sampleRepLattice N y]
    exact smul_stdEuclideanLattice_le_congruenceLattice (N : ℤ) (sampleRepLattice N y)
  have hmin_le : ∀ j : Fin (m - (n + 1)),
      ZLattice.sublatticeSuccessiveMin Λ ⟨n + 1 + j.1, by rw [hrankΛ]; omega⟩ ≤ N := fun j ↦ by
    have hsub := ZLattice.sublatticeSuccessiveMin_le_of_le hN_le_Λ
      ⟨n + 1 + j.1, by rw [hrankN]; omega⟩ (by rw [hrankΛ]; omega)
    have hsm :
        ZLattice.sublatticeSuccessiveMin Nstd ⟨n + 1 + j.1, by rw [hrankN]; omega⟩ = N := by
      rw [ZLattice.sublatticeSuccessiveMin_eq_successiveMin _ _
        (j := ⟨n + 1 + j.1, by rw [finrank_euclideanSpace_fin]; omega⟩) rfl,
        ZLattice.successiveMin_smul_lattice _ _ (by exact_mod_cast hN_pos),
        ZLattice.successiveMin_stdEuclideanLattice_euclideanUnitBall, mul_one, Int.cast_natCast]
    exact hsub.trans_eq hsm
  have hprod_le : (∏ j : Fin (m - (n + 1)), ZLattice.sublatticeSuccessiveMin Λ
      ⟨n + 1 + j.1, by rw [hrankΛ]; omega⟩) ≤ (N : ℝ) ^ (m - n - 1) := by
    calc (∏ j : Fin (m - (n + 1)), ZLattice.sublatticeSuccessiveMin Λ
          ⟨n + 1 + j.1, by rw [hrankΛ]; omega⟩)
        ≤ ∏ _j : Fin (m - (n + 1)), (N : ℝ) :=
          Finset.prod_le_prod₀ (fun j _ ↦ (ZLattice.sublatticeSuccessiveMin_pos Λ _).le)
            fun j _ ↦ hmin_le j
      _ = (N : ℝ) ^ (m - n - 1) := by simp [Nat.sub_sub]
  have hprod_pos : 0 < ∏ j : Fin (m - (n + 1)), ZLattice.sublatticeSuccessiveMin Λ
      ⟨n + 1 + j.1, by rw [hrankΛ]; omega⟩ :=
    Finset.prod_pos fun j _ ↦ ZLattice.sublatticeSuccessiveMin_pos Λ _
  have hdiv_ge : (N : ℝ) ≤
      ZLattice.sublatticeCovolume (congruenceLattice (N : ℤ) (hiddenLatticeOfTuple B)) /
        ∏ j : Fin (m - (n + 1)), ZLattice.sublatticeSuccessiveMin Λ
          ⟨n + 1 + j.1, by rw [hrankΛ]; omega⟩ := by
    rw [le_div_iff₀ hprod_pos]
    calc (N : ℝ) * ∏ j : Fin (m - (n + 1)), ZLattice.sublatticeSuccessiveMin Λ
          ⟨n + 1 + j.1, by rw [hrankΛ]; omega⟩
        ≤ (N : ℝ) * (N : ℝ) ^ (m - n - 1) := mul_le_mul_of_nonneg_left hprod_le hN_pos.le
      _ = (N : ℝ) ^ (m - n) := by
          conv_rhs =>
            rw [← Nat.add_sub_of_le (show 1 ≤ m - n by omega), pow_add, pow_one, mul_comm]
          ring
      _ ≤ ZLattice.sublatticeCovolume (congruenceLattice (N : ℤ) (hiddenLatticeOfTuple B)) :=
          hvol_ge
  rw [one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right hdiv_ge (by positivity)

private theorem main_theorem_II_of_bounds {m n N : ℕ} [NeZero N] {μ δ ε : ℝ}
    (hμ : 1 ≤ μ) (hn : 3 ≤ n) (hnm : n < m) (hδ : 1 / 4 < δ) (hδ1 : δ < 1)
    (hε : 0 < ε) (hε1 : ε < 1) (hN2 : 2 ≤ N)
    (hbound :
      ((δ - 1 / 4)⁻¹) ^ (((m - 1 : ℕ) : ℝ) / 2) * (n : ℝ) * μ ^ 2 * ellEps n N ε <
        (N : ℝ) / μ ^ n)
    (B : Fin n → Fin m → ℤ)
    (hli : LinearIndependent (ZMod N) (fun i ↦ intPiMod N m (B i)))
    (hsz : basisSize (fun i ↦ intToEuclid (B i)) ≤ μ) :
    1 - ε ≤ ((solvableSampleAlgoII δ N B).card : ℝ) / ((sampleSpace N B).card : ℝ) := by
  have hB : LinearIndependent ℤ B := (isModNClean_of_linearIndependent_zmod hN2 hli).1
  let good : Finset (Fin n → ZMod N) :=
    classicalFilter Finset.univ fun a : Fin n → ZMod N ↦
      ∀ (u : Module.Basis (Fin m) ℤ (sampleCongruenceLattice N (sampleMap N B a)))
        (σ : Equiv.Perm (Fin m)),
        ZLattice.IsLovaszReduced δ (fun k ↦ (u k : EuclideanSpace ℝ (Fin m))) →
        Monotone (fun k ↦ ‖(u (σ k) : EuclideanSpace ℝ (Fin m))‖) →
        ‖(u (σ ⟨n - 1, by omega⟩) : EuclideanSpace ℝ (Fin m))‖ <
          ((δ - 1 / 4)⁻¹) ^ (((m - 1 : ℕ) : ℝ) / 2) * (n : ℝ) * μ ^ 2 * ellEps n N ε
  have hgood_prob : 1 - ε ≤ (1 / (N : ℝ) ^ n) * (good.card : ℝ) :=
    card_norm_lt_ellEps_ge hn hnm hδ hδ1 hε hε1 (isInOmega_of_two_le hN2 hμ hli hsz)
  have himg_sub : good.image (sampleMap N B) ⊆ solvableSampleAlgoII δ N B := by
    intro y hy; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    have hlt_norm := (mem_classicalFilter.mp ha).2
    have ha_ne : a ≠ 0 := by
      rintro rfl
      obtain ⟨u₀, σ₀, hred₀, hmono₀⟩ := exists_lll_perm _
        (sampleCongruenceLattice_le_stdEuclideanLattice N _)
        (finrank_sampleCongruenceLattice _) hδ hδ1
      have hu₀ := hlt_norm u₀ σ₀ hred₀ hmono₀
      have h0 : sampleMap N B 0 = 0 := map_zero (sampleMap N B)
      have hN_le : (N : ℝ) ≤ ‖(u₀ (σ₀ ⟨n - 1, by omega⟩) : EuclideanSpace ℝ (Fin m))‖ := by
        let Λ₀ := sampleCongruenceLattice N (sampleMap N B 0)
        have hΛ₀_eq : Λ₀ = ((N : ℤ) : ℝ) • ZLattice.stdEuclideanLattice m := by
          change sampleCongruenceLattice N (sampleMap N B 0) = _
          rw [← congruenceLattice_sampleRepLattice N (sampleMap N B 0)]
          refine le_antisymm (fun x hx ↦ ?_) (smul_stdEuclideanLattice_le_congruenceLattice _ _)
          obtain ⟨-, hmem⟩ := mem_congruenceLattice_iff.mp hx
          obtain ⟨w, hw, hsub⟩ := memModN_iff.mp hmem
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
          have hvec : (fun j : Fin m ↦ ((sampleMap N B 0 j).val : ℤ)) = 0 := by
            ext j; rw [h0]; simp
          have hc0 : c • intToEuclid (fun j : Fin m ↦ ((sampleMap N B 0 j).val : ℤ)) = 0 := by
            rw [hvec, intToEuclid_zero, smul_zero]
          rwa [hc0, sub_zero] at hsub
        have hmem_n : (u₀ (σ₀ ⟨n - 1, by omega⟩) : EuclideanSpace ℝ (Fin m)) ∈ Λ₀ := (u₀ _).2
        have hne0 : (u₀ (σ₀ ⟨n - 1, by omega⟩) : EuclideanSpace ℝ (Fin m)) ≠ 0 :=
          Subtype.coe_ne_coe.mpr (u₀.ne_zero _)
        rw [hΛ₀_eq, mem_intCast_smul_stdEuclideanLattice_iff] at hmem_n
        have hnorm_ge : ∃ j : Fin m, (N : ℝ) ≤
            |(u₀ (σ₀ ⟨n - 1, by omega⟩) : EuclideanSpace ℝ (Fin m)) j| := by
          by_contra! hall
          apply hne0; ext j
          obtain ⟨k, hk⟩ := hmem_n j
          have hk0 : k = 0 := by
            by_contra hk0
            have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
            have hNk : (N : ℝ) ≤ |(u₀ (σ₀ ⟨n - 1, by omega⟩) : EuclideanSpace ℝ (Fin m)) j| := by
              rw [hk, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
              exact le_mul_of_one_le_right (Nat.cast_nonneg N) hk1
            linarith [hall j]
          simpa [hk0] using hk
        obtain ⟨j, hj⟩ := hnorm_ge
        exact hj.trans
          (PiLp.norm_apply_le (u₀ (σ₀ ⟨n - 1, by omega⟩) : EuclideanSpace ℝ (Fin m)) j)
      have hNμ : (N : ℝ) / μ ^ n ≤ (N : ℝ) := div_le_self (Nat.cast_nonneg N) (one_le_pow₀ hμ)
      linarith
    have hI := isHLPInstance_sampleRepLattice hN2 hnm.le (by omega) hμ hli hsz ha_ne
    rw [mem_solvableSampleAlgoII_iff]
    refine ⟨mem_sampleSpace_iff.mpr ⟨a, rfl⟩,
      exists_lll_perm _ (sampleCongruenceLattice_le_stdEuclideanLattice N _)
        (finrank_sampleCongruenceLattice _) hδ hδ1,
      fun u σ hred hmono ↦ ?_⟩
    let uσ : Module.Basis (Fin m) ℤ (congruenceLattice (N : ℤ)
        (sampleRepLattice N (sampleMap N B a))) :=
      (u.reindex σ.symm).map (LinearEquiv.ofEq _ _ (congruenceLattice_sampleRepLattice N _).symm)
    have huσ_apply (k : Fin m) :
        (uσ k : EuclideanSpace ℝ (Fin m)) = (u (σ k) : EuclideanSpace ℝ (Fin m)) := by simp [uσ]
    have hprod_eq :
        (∏ j : Fin (m - (n + 1)), ZLattice.sublatticeSuccessiveMin
          (congruenceLattice (N : ℤ) (sampleRepLattice N (sampleMap N B a)))
          ⟨n + 1 + j.1, by
            rw [finrank_congruenceLattice (Nat.cast_ne_zero.mpr (NeZero.ne N))]; omega⟩) =
        (∏ j : Fin (m - (n + 1)), ZLattice.sublatticeSuccessiveMin
          (sampleCongruenceLattice N (sampleMap N B a))
          ⟨n + 1 + j.1, by rw [finrank_sampleCongruenceLattice]; omega⟩) :=
      Finset.prod_congr rfl fun j _ ↦ sublatticeSuccessiveMin_congr_mod
        (congruenceLattice_sampleRepLattice N _) _ _ _
    have hshort : ‖(uσ ⟨n - 1, by omega⟩ : EuclideanSpace ℝ (Fin m))‖ <
        (1 / μ ^ n) * (ZLattice.sublatticeCovolume
          (congruenceLattice (N : ℤ) (hiddenLatticeOfTuple B)) /
          ∏ j : Fin (m - (n + 1)), ZLattice.sublatticeSuccessiveMin
            (congruenceLattice (N : ℤ) (sampleRepLattice N (sampleMap N B a)))
            ⟨n + 1 + j.1, by
              rw [finrank_congruenceLattice (Nat.cast_ne_zero.mpr (NeZero.ne N))]; omega⟩) := by
      rw [huσ_apply, hprod_eq]
      exact (hlt_norm u σ hred hmono).trans
        (hbound.trans_le (algoII_rhs_lower_bound hnm hμ hB (sampleMap N B a)))
    have hrec := completion_algoIISublattice_eq_completion hI hnm
      (Nat.cast_ne_zero.mpr (NeZero.ne N)) hnm.le uσ (by simpa [huσ_apply] using hmono) hshort
    have hspan_eq : algoIISublattice n (fun k ↦ (uσ k : EuclideanSpace ℝ (Fin m))) =
        algoIISublattice n (fun k ↦ (u (σ k) : EuclideanSpace ℝ (Fin m))) := by
      rw [algoIISublattice_eq_span_range n hnm.le, algoIISublattice_eq_span_range n hnm.le]
      simp only [huσ_apply]
    rwa [← hspan_eq]
  have hcard_le : good.card ≤ (solvableSampleAlgoII δ N B).card :=
    (Finset.card_image_of_injective good (sampleMap_injective hli)).symm.trans_le
      (Finset.card_le_card himg_sub)
  rw [card_sampleSpace N hli, div_eq_mul_inv, mul_comm, ← one_div, Nat.cast_pow]
  exact hgood_prob.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard_le) (by positivity))

/-- **Theorem 15 (natural logarithm)**: for `1 ≤ μ`, `3 ≤ n < m`,
`0 < N` (`[NeZero N]`), `δ ∈ (1/4, 1)`, `ε ∈ (0, 1)` satisfying
the Algorithm II main condition, every `B ∈ \Omega(n, m, \mu)` satisfies
`#\calH_{\delta,\mathrm{II}}(\fB) / #\calH(\fB) ≥ 1 - ε`. -/
theorem main_theorem_II {m n N : ℕ} [NeZero N] {μ δ ε : ℝ}
    (hμ : 1 ≤ μ) (hn : 3 ≤ n) (hnm : n < m) (hδ : 1 / 4 < δ) (hδ1 : δ < 1)
    (hε : 0 < ε) (hε1 : ε < 1)
    (hcond :
      (m : ℝ) * (n : ℝ) / 2 * Real.log ((δ - 1 / 4)⁻¹) +
          (n : ℝ) * ((n : ℝ) + 2) * Real.log μ +
          (n : ℝ) * Real.log (3 * (n : ℝ) ^ 2) + 1 <
        Real.log ((N : ℝ) * ε))
    (B : Fin n → Fin m → ℤ)
    (hli : LinearIndependent (ZMod N) (fun i ↦ intPiMod N m (B i)))
    (hsz : basisSize (fun i ↦ intToEuclid (B i)) ≤ μ) :
    1 - ε ≤ ((solvableSampleAlgoII δ N B).card : ℝ) / ((sampleSpace N B).card : ℝ) := by
  obtain ⟨hN2, hbound⟩ :=
    step3_algoII_bound_of_log hμ hn hnm (NeZero.pos N) hδ hδ1 hε hε1 hcond
  exact main_theorem_II_of_bounds hμ hn hnm hδ hδ1 hε hε1 hN2 hbound B hli hsz

/-- **Theorem 15 (base-`2` logarithm)**: for `1 ≤ μ`, `3 ≤ n < m`,
`0 < N` (`[NeZero N]`), `δ ∈ (1/4, 1)`, `ε ∈ (0, 1)` satisfying the base-`2` logarithm form of
the Algorithm II main condition, every `B ∈ \Omega(n, m, \mu)` satisfies
`#\calH_{\delta,\mathrm{II}}(\fB) / #\calH(\fB) ≥ 1 - ε`. -/
theorem main_theorem_II_logb {m n N : ℕ} [NeZero N] {μ δ ε : ℝ}
    (hμ : 1 ≤ μ) (hn : 3 ≤ n) (hnm : n < m) (hδ : 1 / 4 < δ) (hδ1 : δ < 1)
    (hε : 0 < ε) (hε1 : ε < 1)
    (hcond :
      (m : ℝ) * (n : ℝ) / 2 * Real.logb 2 ((δ - 1 / 4)⁻¹) +
          (n : ℝ) * ((n : ℝ) + 2) * Real.logb 2 μ +
          (n : ℝ) * Real.logb 2 (3 * (n : ℝ) ^ 2) + 1 <
        Real.logb 2 ((N : ℝ) * ε))
    (B : Fin n → Fin m → ℤ)
    (hli : LinearIndependent (ZMod N) (fun i ↦ intPiMod N m (B i)))
    (hsz : basisSize (fun i ↦ intToEuclid (B i)) ≤ μ) :
    1 - ε ≤ ((solvableSampleAlgoII δ N B).card : ℝ) / ((sampleSpace N B).card : ℝ) := by
  obtain ⟨hN2, hbound⟩ :=
    step3_algoII_bound_of_logb hμ hn hnm (NeZero.pos N) hδ hδ1 hε hε1 hcond
  exact main_theorem_II_of_bounds hμ hn hnm hδ hδ1 hε hε1 hN2 hbound B hli hsz

/-! ### Corollary 16 and joint domain witness -/

/-- **Corollary 16 (natural logarithm)**: for `3 ≤ n < m`, `1 ≤ μ`,
`δ ∈ (1/4, 1)`, and `ε ∈ (0, 1)`, there exist positive reals `N_I^†, N_II^†` such that for every
integer `N > min N_I^† N_II^†` and every `B ∈ \Omega(n, m, \mu)`, at least a `(1 - ε)`-fraction
of HLPs in `\calH(\fB)` are solved by Algorithm I if `min N_I^† N_II^† = N_I^†` and by
Algorithm II otherwise. -/
theorem exists_threshold_modulus_solvable {m n : ℕ} {μ δ ε : ℝ}
    (hn : 3 ≤ n) (hnm : n < m) (hμ : 1 ≤ μ) (hδ : 1 / 4 < δ) (hδ1 : δ < 1)
    (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ N_I_dag : ℝ, ∃ hNI_pos : 0 < N_I_dag, ∃ N_II_dag : ℝ, ∃ hNII_pos : 0 < N_II_dag,
      ∀ (N : ℕ) (hN : min N_I_dag N_II_dag < (N : ℝ)),
        let _ : NeZero N := ⟨(Nat.cast_pos (α := ℝ).mp
          ((lt_min hNI_pos hNII_pos).trans hN)).ne'⟩
        ∀ (B : Fin n → Fin m → ℤ),
          LinearIndependent (ZMod N) (fun i ↦ intPiMod N m (B i)) →
          basisSize (fun i ↦ intToEuclid (B i)) ≤ μ →
          if min N_I_dag N_II_dag = N_I_dag then
            1 - ε ≤ ((solvableSampleAlgoI δ N B).card : ℝ) / ((sampleSpace N B).card : ℝ)
          else
            1 - ε ≤ ((solvableSampleAlgoII δ N B).card : ℝ) / ((sampleSpace N B).card : ℝ) := by
  let rhsI : ℝ :=
    (m : ℝ) * (n : ℝ) / 2 * Real.log ((δ - 1 / 4)⁻¹) +
      (n : ℝ) * ((n : ℝ) + 1) * Real.log μ +
      (n : ℝ) * ((m : ℝ) - (n : ℝ)) / 2 * Real.log ((2 / 3 : ℝ) * ((m : ℝ) - (n : ℝ))) +
      (n : ℝ) * Real.log (3 * Real.sqrt n) + 1
  let rhsII : ℝ :=
    (m : ℝ) * (n : ℝ) / 2 * Real.log ((δ - 1 / 4)⁻¹) +
      (n : ℝ) * ((n : ℝ) + 2) * Real.log μ +
      (n : ℝ) * Real.log (3 * (n : ℝ) ^ 2) + 1
  refine ⟨Real.exp rhsI / ε, div_pos (Real.exp_pos _) hε,
    Real.exp rhsII / ε, div_pos (Real.exp_pos _) hε, fun N hN B hli hsz ↦ ?_⟩
  let _ : NeZero N := ⟨(Nat.cast_pos (α := ℝ).mp
    ((lt_min (div_pos (Real.exp_pos rhsI) hε) (div_pos (Real.exp_pos rhsII) hε)).trans hN)).ne'⟩
  split_ifs with hmin
  · exact main_theorem_I hμ hn hnm hδ hδ1 hε hε1 ((Real.lt_log_iff_exp_lt
      (mul_pos (Nat.cast_pos.mpr (NeZero.pos N)) hε)).mpr ((div_lt_iff₀ hε).mp (hmin ▸ hN)))
      B hli hsz
  · have hNII := ((min_choice (Real.exp rhsI / ε) (Real.exp rhsII / ε)).resolve_left hmin) ▸ hN
    exact main_theorem_II hμ hn hnm hδ hδ1 hε hε1 ((Real.lt_log_iff_exp_lt
      (mul_pos (Nat.cast_pos.mpr (NeZero.pos N)) hε)).mpr ((div_lt_iff₀ hε).mp hNII)) B hli hsz

/-- **Corollary 16 (base-`2` logarithm)**: base-`2` logarithm variant of
`exists_threshold_modulus_solvable`. -/
theorem exists_threshold_modulus_solvable_logb {m n : ℕ} {μ δ ε : ℝ}
    (hn : 3 ≤ n) (hnm : n < m) (hμ : 1 ≤ μ) (hδ : 1 / 4 < δ) (hδ1 : δ < 1)
    (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ N_I_dag : ℝ, ∃ hNI_pos : 0 < N_I_dag, ∃ N_II_dag : ℝ, ∃ hNII_pos : 0 < N_II_dag,
      ∀ (N : ℕ) (hN : min N_I_dag N_II_dag < (N : ℝ)),
        let _ : NeZero N := ⟨(Nat.cast_pos (α := ℝ).mp
          ((lt_min hNI_pos hNII_pos).trans hN)).ne'⟩
        ∀ (B : Fin n → Fin m → ℤ),
          LinearIndependent (ZMod N) (fun i ↦ intPiMod N m (B i)) →
          basisSize (fun i ↦ intToEuclid (B i)) ≤ μ →
          if min N_I_dag N_II_dag = N_I_dag then
            1 - ε ≤ ((solvableSampleAlgoI δ N B).card : ℝ) / ((sampleSpace N B).card : ℝ)
          else
            1 - ε ≤ ((solvableSampleAlgoII δ N B).card : ℝ) / ((sampleSpace N B).card : ℝ) := by
  let rhsI : ℝ :=
    (m : ℝ) * (n : ℝ) / 2 * Real.logb 2 ((δ - 1 / 4)⁻¹) +
      (n : ℝ) * ((n : ℝ) + 1) * Real.logb 2 μ +
      (n : ℝ) * ((m : ℝ) - (n : ℝ)) / 2 * Real.logb 2 ((2 / 3 : ℝ) * ((m : ℝ) - (n : ℝ))) +
      (n : ℝ) * Real.logb 2 (3 * Real.sqrt n) + 1
  let rhsII : ℝ :=
    (m : ℝ) * (n : ℝ) / 2 * Real.logb 2 ((δ - 1 / 4)⁻¹) +
      (n : ℝ) * ((n : ℝ) + 2) * Real.logb 2 μ +
      (n : ℝ) * Real.logb 2 (3 * (n : ℝ) ^ 2) + 1
  refine ⟨(2 : ℝ) ^ rhsI / ε, div_pos (Real.rpow_pos_of_pos two_pos _) hε,
    (2 : ℝ) ^ rhsII / ε, div_pos (Real.rpow_pos_of_pos two_pos _) hε,
    fun N hN B hli hsz ↦ ?_⟩
  let _ : NeZero N := ⟨(Nat.cast_pos (α := ℝ).mp
    ((lt_min (div_pos (Real.rpow_pos_of_pos two_pos rhsI) hε)
      (div_pos (Real.rpow_pos_of_pos two_pos rhsII) hε)).trans hN)).ne'⟩
  have hrpow_logb (x : ℝ) : x = Real.logb 2 ((2 : ℝ) ^ x) := by
    rw [Real.logb, Real.log_rpow two_pos, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  split_ifs with hmin
  · exact main_theorem_I_logb hμ hn hnm hδ hδ1 hε hε1
      (lt_of_eq_of_lt (hrpow_logb rhsI) (Real.logb_lt_logb one_lt_two
        (Real.rpow_pos_of_pos two_pos _) ((div_lt_iff₀ hε).mp (hmin ▸ hN)))) B hli hsz
  · have hNII := ((min_choice ((2 : ℝ) ^ rhsI / ε) ((2 : ℝ) ^ rhsII / ε)).resolve_left hmin) ▸ hN
    exact main_theorem_II_logb hμ hn hnm hδ hδ1 hε hε1
      (lt_of_eq_of_lt (hrpow_logb rhsII) (Real.logb_lt_logb one_lt_two
        (Real.rpow_pos_of_pos two_pos _) ((div_lt_iff₀ hε).mp hNII))) B hli hsz

private lemma basisSize_upper_tri {m : ℕ} (B : Fin 3 → Fin m → ℤ)
    (hnorm : ∀ i : Fin 3, ‖intToEuclid (B i)‖ ^ 2 = 2) :
    basisSize (fun i ↦ intToEuclid (B i)) ≤ 2 := by
  have hsq : basisSize (fun i ↦ intToEuclid (B i)) ^ 2 = 2 := by
    have hmul := mul_basisSize_sq (show (0 : ℕ) < 3 by decide) (v := fun i ↦ intToEuclid (B i))
    have hsum : ∑ i : Fin 3, ‖intToEuclid (B i)‖ ^ 2 = 6 := by
      rw [Fin.sum_univ_three, hnorm 0, hnorm 1, hnorm 2]; norm_num
    rw [show ((3 : ℕ) : ℝ) = 3 by norm_num, hsum] at hmul; linarith
  nlinarith [basisSize_nonneg (fun i ↦ intToEuclid (B i))]

private lemma linearIndependent_upper_tri {m N : ℕ} (hm : 3 ≤ m) (B : Fin 3 → Fin m → ℤ)
    (hdiag0 : B 0 ⟨0, by omega⟩ = 1) (hdiag10 : B 1 ⟨0, by omega⟩ = 0)
    (hdiag11 : B 1 ⟨1, by omega⟩ = 1) (hdiag20 : B 2 ⟨0, by omega⟩ = 0)
    (hdiag21 : B 2 ⟨1, by omega⟩ = 0) (hdiag22 : B 2 ⟨2, by omega⟩ = 1) :
    LinearIndependent (ZMod N) (fun i ↦ intPiMod N m (B i)) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
  have h0 : g 0 = 0 := by
    simpa [Fin.sum_univ_three, intPiMod_apply, hdiag0, hdiag10, hdiag20] using
      congrFun hg ⟨0, by omega⟩
  have h1 : g 1 = 0 := by
    simpa [Fin.sum_univ_three, intPiMod_apply, h0, hdiag11, hdiag21] using
      congrFun hg ⟨1, by omega⟩
  have h2 : g 2 = 0 := by
    simpa [Fin.sum_univ_three, intPiMod_apply, h0, h1, hdiag22] using
      congrFun hg ⟨2, by omega⟩
  fin_cases i <;> assumption

private lemma log_bound_witness {m : ℕ} (hm4 : m = 4 ∨ m = 5) :
    let N : ℕ := 2 ^ 45
    let μ : ℝ := 2
    let δ : ℝ := 3 / 4
    let ε : ℝ := 1 / 2
    ((m : ℝ) * (3 : ℝ) / 2 * Real.log ((δ - 1 / 4)⁻¹) +
        (3 : ℝ) * ((3 : ℝ) + 1) * Real.log μ +
        (3 : ℝ) * ((m : ℝ) - (3 : ℝ)) / 2 * Real.log ((2 / 3 : ℝ) * ((m : ℝ) - (3 : ℝ))) +
        (3 : ℝ) * Real.log (3 * Real.sqrt 3) + 1 < Real.log ((N : ℝ) * ε)) ∧
      ((m : ℝ) * (3 : ℝ) / 2 * Real.logb 2 ((δ - 1 / 4)⁻¹) +
        (3 : ℝ) * ((3 : ℝ) + 1) * Real.logb 2 μ +
        (3 : ℝ) * ((m : ℝ) - (3 : ℝ)) / 2 * Real.logb 2 ((2 / 3 : ℝ) * ((m : ℝ) - (3 : ℝ))) +
        (3 : ℝ) * Real.logb 2 (3 * Real.sqrt 3) + 1 < Real.logb 2 ((N : ℝ) * ε)) ∧
      ((m : ℝ) * (3 : ℝ) / 2 * Real.log ((δ - 1 / 4)⁻¹) +
        (3 : ℝ) * ((3 : ℝ) + 2) * Real.log μ +
        (3 : ℝ) * Real.log (3 * (3 : ℝ) ^ 2) + 1 < Real.log ((N : ℝ) * ε)) ∧
      ((m : ℝ) * (3 : ℝ) / 2 * Real.logb 2 ((δ - 1 / 4)⁻¹) +
        (3 : ℝ) * ((3 : ℝ) + 2) * Real.logb 2 μ +
        (3 : ℝ) * Real.logb 2 (3 * (3 : ℝ) ^ 2) + 1 < Real.logb 2 ((N : ℝ) * ε)) := by
  intro N μ δ ε
  have hinv : (δ - 1 / 4)⁻¹ = 2 := by dsimp [δ]; norm_num
  have hNε : (N : ℝ) * ε = (2 : ℝ) ^ (44 : ℕ) := by dsimp [N, ε]; norm_num
  have hm5 : (m : ℝ) ≤ 5 := by rcases hm4 with rfl | rfl <;> norm_num
  have hm_ge4 : (4 : ℝ) ≤ m := by rcases hm4 with rfl | rfl <;> norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have hadd := Real.add_one_lt_exp (show -(1 / 2 : ℝ) ≠ 0 by norm_num)
    rw [Real.exp_neg, ← one_div] at hadd
    have h1' : (1 / 2 : ℝ) < 1 / Real.exp (1 / 2 : ℝ) := by linarith
    exact (Real.lt_log_iff_exp_lt two_pos).mpr
      (by linarith [(lt_div_iff₀ (Real.exp_pos (1 / 2 : ℝ))).mp h1'])
  have hlog_Nε : 44 * Real.log 2 = Real.log ((N : ℝ) * ε) := by rw [hNε, Real.log_pow]; norm_num
  have hlogb_Nε : Real.logb 2 ((N : ℝ) * ε) = 44 := by
    rw [hNε, Real.logb, Real.log_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ hlog2_pos.ne']
  have hlog27_lt : Real.log (27 : ℝ) < 5 * Real.log 2 := by
    simpa [Real.log_pow] using
      Real.log_lt_log (by norm_num : (0 : ℝ) < 27) (by norm_num : (27 : ℝ) < (2 : ℝ) ^ 5)
  have hlog3s3_lt : Real.log (3 * Real.sqrt 3) < 3 * Real.log 2 := by
    have hs3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
    simpa [Real.log_pow] using Real.log_lt_log (by positivity : (0 : ℝ) < 3 * Real.sqrt 3)
      (by nlinarith : 3 * Real.sqrt 3 < (2 : ℝ) ^ 3)
  have hlog_diff_lt : Real.log ((2 / 3 : ℝ) * ((m : ℝ) - 3)) < Real.log 2 :=
    Real.log_lt_log (by linarith) (by linarith)
  have hlogb_27 : Real.logb 2 27 < 5 := by rw [Real.logb, div_lt_iff₀ hlog2_pos]; exact hlog27_lt
  have hlogb_3s3 : Real.logb 2 (3 * Real.sqrt 3) < 3 := by
    rw [Real.logb, div_lt_iff₀ hlog2_pos]; exact hlog3s3_lt
  have hlogb_diff : Real.logb 2 ((2 / 3 : ℝ) * ((m : ℝ) - 3)) < 1 := by
    rw [Real.logb, div_lt_one hlog2_pos]; exact hlog_diff_lt
  have hlogb_2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
  have h27 : 3 * (3 : ℝ) ^ 2 = 27 := by norm_num
  have ht1 : (m : ℝ) * 3 / 2 * Real.log 2 ≤ 15 / 2 * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hlog2_pos.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hinv, ← hlog_Nε]; dsimp [μ]
    have ht3 : 3 * ((m : ℝ) - 3) / 2 * Real.log ((2 / 3 : ℝ) * ((m : ℝ) - 3)) <
        3 * Real.log 2 := by
      rcases hm4 with rfl | rfl
      · have hneg := Real.log_neg (by norm_num : (0 : ℝ) < 2 / 3 * ((4 : ℕ) - 3)) (by norm_num)
        nlinarith
      · rw [show 3 * ((5 : ℕ) - 3 : ℝ) / 2 = 3 by norm_num]; linarith
    nlinarith
  · rw [hinv, hlogb_Nε]; dsimp [μ]; rw [hlogb_2]
    have ht3 : 3 * ((m : ℝ) - 3) / 2 * Real.logb 2 ((2 / 3 : ℝ) * ((m : ℝ) - 3)) < 3 := by
      rcases hm4 with rfl | rfl
      · have hneg : Real.logb 2 ((2 / 3 : ℝ) * ((4 : ℕ) - 3)) < 0 := by
          rw [Real.logb]
          exact div_neg_of_neg_of_pos (Real.log_neg (by norm_num) (by norm_num)) hlog2_pos
        nlinarith
      · rw [show 3 * ((5 : ℕ) - 3 : ℝ) / 2 = 3 by norm_num]; linarith
    nlinarith
  · rw [hinv, h27, ← hlog_Nε]; dsimp [μ]; nlinarith
  · rw [hinv, h27, hlogb_Nε]; dsimp [μ]; rw [hlogb_2]; nlinarith

/-- Joint intended-domain non-vacuity witnesses for `main_theorem_I`, `main_theorem_I_logb`,
`main_theorem_II`, `main_theorem_II_logb`, and `IsInOmega` in both boundary case `m - n = 1`
(`n = 3, m = 4`) and general case `m - n ≥ 2` (`n = 3, m = 5`), with `μ = 2`, `δ = 3/4`,
`ε = 1/2`, and `N = 2^45`. -/
theorem intended_domain_witness_main_theorems :
    let N : ℕ := 2 ^ 45
    let μ : ℝ := 2
    let δ : ℝ := 3 / 4
    let ε : ℝ := 1 / 2
    let B4 : Fin 3 → Fin 4 → ℤ := ![![1, 1, 0, 0], ![0, 1, 1, 0], ![0, 0, 1, 1]]
    let B5 : Fin 3 → Fin 5 → ℤ := ![![1, 1, 0, 0, 0], ![0, 1, 1, 0, 0], ![0, 0, 1, 1, 0]]
    let _ : NeZero N := ⟨by decide⟩
    IsInOmega μ N B4 ∧ IsInOmega μ N B5 ∧
      (1 - ε ≤ ((solvableSampleAlgoI δ N B4).card : ℝ) / ((sampleSpace N B4).card : ℝ)) ∧
      (1 - ε ≤ ((solvableSampleAlgoII δ N B4).card : ℝ) / ((sampleSpace N B4).card : ℝ)) ∧
      (1 - ε ≤ ((solvableSampleAlgoI δ N B5).card : ℝ) / ((sampleSpace N B5).card : ℝ)) ∧
      (1 - ε ≤ ((solvableSampleAlgoII δ N B5).card : ℝ) / ((sampleSpace N B5).card : ℝ)) := by
  intro N μ δ ε B4 B5
  let _ : NeZero N := ⟨by decide⟩
  have hN2 : 2 ≤ N := by dsimp [N]; norm_num
  have hμ : (1 : ℝ) ≤ μ := by dsimp [μ]; norm_num
  have hδ : 1 / 4 < δ := by dsimp [δ]; norm_num
  have hδ1 : δ < 1 := by dsimp [δ]; norm_num
  have hε : 0 < ε := by dsimp [ε]; norm_num
  have hε1 : ε < 1 := by dsimp [ε]; norm_num
  have hli4 := linearIndependent_upper_tri (N := N) (by decide) B4 rfl rfl rfl rfl rfl rfl
  have hli5 := linearIndependent_upper_tri (N := N) (by decide) B5 rfl rfl rfl rfl rfl rfl
  have hsz4 : basisSize (fun i ↦ intToEuclid (B4 i)) ≤ μ :=
    basisSize_upper_tri B4 fun i ↦ by
      fin_cases i <;> · rw [norm_sq_intToEuclid, Fin.sum_univ_four]; norm_num [B4]
  have hsz5 : basisSize (fun i ↦ intToEuclid (B5 i)) ≤ μ :=
    basisSize_upper_tri B5 fun i ↦ by
      fin_cases i <;> · rw [norm_sq_intToEuclid, Fin.sum_univ_five]; norm_num [B5]
  obtain ⟨hc4I, -, hc4II, -⟩ := log_bound_witness (Or.inl rfl)
  obtain ⟨hc5I, -, hc5II, -⟩ := log_bound_witness (Or.inr rfl)
  refine ⟨isInOmega_of_two_le hN2 hμ hli4 hsz4, isInOmega_of_two_le hN2 hμ hli5 hsz5,
    main_theorem_I hμ (by decide) (by decide) hδ hδ1 hε hε1 hc4I B4 hli4 hsz4,
    main_theorem_II hμ (by decide) (by decide) hδ hδ1 hε hε1 hc4II B4 hli4 hsz4,
    main_theorem_I hμ (by decide) (by decide) hδ hδ1 hε hε1 hc5I B5 hli5 hsz5,
    main_theorem_II hμ (by decide) (by decide) hδ hδ1 hε hε1 hc5II B5 hli5 hsz5⟩

end Papers.arxiv_2111_05436
