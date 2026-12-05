module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luca Notarnicola, Gabor Wiese, "The Hidden Lattice Problem", arXiv:2111.05436 (v1),
https://arxiv.org/abs/2111.05436. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Papers.arxiv_2111_05436.OrthogonalCompletion

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Variations of the Hidden Lattice Problem and Cryptographic Reductions

This module formalizes variations of the Hidden Lattice Problem and cryptographic reductions from
Notarnicola and Wiese (`arXiv:2111.05436v1`), proved under standard Lean axioms:
* **Noisy HLP**: `IsNHLPInstance`, `IsNHLPSolution`, `basisSize_sumElim_le`,
  `isHLPInstance_directSum_of_nhlp`, `isHLPInstance_nhlpEmbed`, kernel-completion identities,
  `alg3_exists_leftKernel_matrix`, and `alg3_soundness`.
* **Decisional HLP and gap ratios**: `IsDHLPYesInstance`, `minima_gap_ratio_ge`,
  `orthoLatticeModN_minima_gap_ratio_ge`, `basisGapRatio`, `basisGapRatio_antitone_succ`, and
  `basisGapRatio_lll_ge_of_isHLPInstance`.
* **Cryptographic reductions**: CRT-ACD (`IsEtaBitPrime`, `IsCRTACDInstance`, `IsCRTACDSolution`,
  `crt_exists_coeffs_modEq`, `crt_memModN`, `crt_isHLPInstance`), HSSP (`IsBinaryIntVec`,
  `IsHSSPInstance`, `IsHSSPSolution`, `hssp_isHLPInstance`, `coordProj`,
  `sublatticeModN_map_coordProj`), CLT13 (`clt13_memModN`), and RSA fault signatures
  (`rsa_fault_memModN`, `rsa_fault_isHLPInstance`).

## Main declarations

* `IsNHLPInstance`, `IsNHLPSolution`, `basisSize_sumElim_le`, `isHLPInstance_directSum_of_nhlp`,
  `embedLeft`, `embedRight`, `projLeft`, `projRight`, `nhlpEmbedHidden`, `nhlpEmbedVec`,
  `nhlpEmbedPublic`, `nhlpEmbedNoise`, `isHLPInstance_nhlpEmbed`,
  `embedLeft_mem_completion_nhlpEmbed_iff`, `completion_nhlpEmbed_inter_ker_projRight`,
  `alg3_exists_leftKernel_matrix`, `alg3_soundness`.
* `IsDHLPYesInstance`, `minima_gap_ratio_ge`, `orthoLatticeModN_minima_gap_ratio_ge`,
  `orthoLatticeModN_minima_gap_ratio_ge_of_covolume`, `basisGapRatio`,
  `basisGapRatio_antitone_succ`, `basisGapRatio_lll_ge_of_isHLPInstance`.
* `IsEtaBitPrime`, `IsCRTACDInstance`, `IsCRTACDSolution`, `crtPublicVec`, `crtHiddenBasisVec`,
  `crt_exists_coeffs_modEq`, `crt_memModN`, `linearIndependent_crtHiddenBasisVec`,
  `basisSize_crtHiddenBasisVec_le`, `crt_isHLPInstance`, `IsBinaryIntVec`, `IsHSSPInstance`,
  `IsHSSPSolution`, `hssp_isHLPInstance`, `coordProj`, `sublatticeModN_map_coordProj`,
  `clt13_memModN`, `rsa_fault_memModN`, `rsa_fault_isHLPInstance`.

## Source correspondence

Source file: `hidden_lattice.tex` (`arXiv:2111.05436v1`):
* Section 6.1, Definition 20, Algorithm 3: `IsNHLPInstance`,
  `IsNHLPSolution`, `basisSize_sumElim_le`, `isHLPInstance_directSum_of_nhlp`,
  `isHLPInstance_nhlpEmbed`, `embedLeft_mem_completion_nhlpEmbed_iff`,
  `completion_nhlpEmbed_inter_ker_projRight`, `alg3_exists_leftKernel_matrix`, `alg3_soundness`.
* Section 6.2, Definition 21, Lemma 22, Corollary 23: `IsDHLPYesInstance`, `minima_gap_ratio_ge`,
  `orthoLatticeModN_minima_gap_ratio_ge`, `orthoLatticeModN_minima_gap_ratio_ge_of_covolume`,
  `basisGapRatio`, `basisGapRatio_antitone_succ`, `basisGapRatio_lll_ge_of_isHLPInstance`.
* Section 7, Definitions 24–25: `IsEtaBitPrime`, `IsCRTACDInstance`, `IsCRTACDSolution`,
  `crt_isHLPInstance`, `IsBinaryIntVec`, `IsHSSPInstance`, `IsHSSPSolution`, `hssp_isHLPInstance`,
  `sublatticeModN_map_coordProj`, `clt13_memModN`, `rsa_fault_isHLPInstance`.

## Formalization notes

* **Definition 21 (`IsDHLPYesInstance`)**: Inherited verbatim from `1 ≤ n ≤ m` in Definition 21 of
  `arXiv:2111.05436v1`, allowing `n = m` lets `L = ZLattice.stdEuclideanLattice m` (which is
  `1`-small) trivially witness every rank-`r` lattice `M ≤ ℤ^m`. The non-trivial decisional regime
  is `n < m`; no theorem in this module depends on `IsDHLPYesInstance`.
-/

public section

namespace Papers.arxiv_2111_05436

open Finset Function MeasureTheory Module Set Submodule
open scoped Matrix Pointwise RealInnerProductSpace Topology

private lemma finrank_span_range_of_li {m k : ℕ} {v : Fin k → EuclideanSpace ℝ (Fin m)}
    (hli : LinearIndependent ℤ v) : Module.finrank ℤ (Submodule.span ℤ (Set.range v)) = k := by
  rw [Module.finrank_eq_card_basis (Module.Basis.span hli), Fintype.card_fin]

private lemma span_singleton_eq_range {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    Submodule.span ℤ ({v} : Set (EuclideanSpace ℝ (Fin m))) =
      Submodule.span ℤ (Set.range (fun _ : Fin 1 ↦ v)) := by
  rw [show ({v} : Set (EuclideanSpace ℝ (Fin m))) = Set.range (fun _ : Fin 1 ↦ v) by ext; simp]

private lemma span_range_le_std {m k : ℕ} {v : Fin k → EuclideanSpace ℝ (Fin m)}
    (hv : ∀ j, v j ∈ ZLattice.stdEuclideanLattice m) :
    Submodule.span ℤ (Set.range v) ≤ ZLattice.stdEuclideanLattice m :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr hv)

private lemma memModN_span_of_forall {m k : ℕ} {N : ℤ} {v : Fin k → EuclideanSpace ℝ (Fin m)}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hv : ∀ j, MemModN N (v j) L) :
    SublatticeModN N (Submodule.span ℤ (Set.range v)) L := by
  rw [sublatticeModN_iff]; intro u hu
  refine Submodule.span_induction (p := fun u _ ↦ MemModN N u L)
    (fun _ hx ↦ by rcases hx with ⟨j, rfl⟩; exact hv j) (MemModN.of_mem (Submodule.zero_mem L))
    (fun _ _ _ _ hx hy ↦ by
      obtain ⟨wx, hwx, hxN⟩ := memModN_iff.mp hx; obtain ⟨wy, hwy, hyN⟩ := memModN_iff.mp hy
      exact memModN_iff.mpr ⟨wx + wy, L.add_mem hwx hwy, by
        simpa [add_sub_add_comm] using Submodule.add_mem _ hxN hyN⟩)
    (fun c _ _ hx ↦ by
      obtain ⟨wx, hwx, hxN⟩ := memModN_iff.mp hx
      exact memModN_iff.mpr ⟨c • wx, L.smul_mem c hwx, by
        rw [← smul_sub]; exact Submodule.smul_mem _ c hxN⟩) hu

private lemma memModN_intToEuclid_of_modEq {m : ℕ} {N : ℤ} {a b : Fin m → ℤ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hb : intToEuclid b ∈ L)
    (hmod : ∀ i : Fin m, a i ≡ b i [ZMOD N]) : MemModN N (intToEuclid a) L := by
  refine memModN_iff.mpr ⟨intToEuclid b, hb, mem_intCast_smul_stdEuclideanLattice_iff.mpr fun i ↦
    let ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (hmod i).symm
    ⟨k, by simp only [PiLp.sub_apply, intToEuclid_apply]; exact_mod_cast hk⟩⟩

private lemma intToEuclid_sum_zsmul_mem_span {m k : ℕ} (c : Fin k → ℤ) (v : Fin k → Fin m → ℤ) :
    intToEuclid (∑ i : Fin k, c i • v i) ∈
      Submodule.span ℤ (Set.range (fun i : Fin k ↦ intToEuclid (v i))) := by
  rw [intToEuclid_sum]; exact Submodule.sum_mem _ fun i _ ↦ by
    rw [intToEuclid_zsmul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma basisSize_le_of_norm_le {m k : ℕ} {v : Fin k → EuclideanSpace ℝ (Fin m)}
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hv : ∀ i, ‖v i‖ ≤ ρ) : basisSize v ≤ ρ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [basisSize_def]; simpa using hρ
  · have hsq : basisSize v ^ 2 ≤ ρ ^ 2 := by
      rw [basisSize_sq hk]
      have hsum : ∑ i : Fin k, ‖v i‖ ^ 2 ≤ (k : ℝ) * ρ ^ 2 :=
        (Finset.sum_le_sum fun i _ ↦ sq_le_sq' (by linarith [norm_nonneg (v i)]) (hv i)).trans_eq
          (by simp)
      have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      exact ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hkR.ne']))
    exact (sq_le_sq₀ (basisSize_nonneg v) hρ).mp hsq

private lemma linearIndependent_int_of_real {m : ℕ} {ι : Type*} [Finite ι]
    {v : ι → EuclideanSpace ℝ (Fin m)} (hli : LinearIndependent ℝ v) : LinearIndependent ℤ v := by
  have := Fintype.ofFinite ι; rw [Fintype.linearIndependent_iff] at hli ⊢; intro g hg i
  have hgR : ∑ j : ι, (g j : ℝ) • v j = 0 := by simpa [Int.cast_smul_eq_zsmul] using hg
  exact Int.cast_injective (α := ℝ) (by simpa using hli (fun j ↦ (g j : ℝ)) hgR i)

private lemma span_real_span_int {m : ℕ} (s : Set (EuclideanSpace ℝ (Fin m))) :
    Submodule.span ℝ ((Submodule.span ℤ s : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
      Set (EuclideanSpace ℝ (Fin m))) = Submodule.span ℝ s := by
  refine le_antisymm (Submodule.span_le.mpr fun y hy ↦ ?_)
    (Submodule.span_mono Submodule.subset_span)
  refine Submodule.span_induction (p := fun y _ ↦ y ∈ Submodule.span ℝ s)
    (fun _ h ↦ Submodule.subset_span h) (Submodule.zero_mem _)
    (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
    (fun c _ _ ha ↦ by rw [← Int.cast_smul_eq_zsmul ℝ]; exact Submodule.smul_mem _ _ ha) hy

private lemma basis_span_coe {m k : ℕ} {v : Fin k → EuclideanSpace ℝ (Fin m)}
    (hli : LinearIndependent ℤ v) (j : Fin k) :
    ((Module.Basis.span hli j : Submodule.span ℤ (Set.range v)) : EuclideanSpace ℝ (Fin m)) =
      v j := by rw [Module.Basis.span_apply]

private lemma span_range_coe_basis {M : Type*} [AddCommGroup M] {k : ℕ}
    (S : Submodule ℤ M) (b : Module.Basis (Fin k) ℤ S) :
    Submodule.span ℤ (Set.range (fun i : Fin k ↦ (b i : M))) = S := by
  rw [show Set.range (fun i : Fin k ↦ (b i : M)) = S.subtype '' Set.range b by ext x; simp,
    ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]

private lemma isHLPInstance_rank_one_of_small {m n : ℕ} {μ : ℝ} {N : ℤ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))} {v : Fin m → ℤ}
    (hn : 1 ≤ n) (hnm : n ≤ m) (hsmall : IsMuSmall μ L) (hrankL : Module.finrank ℤ L = n)
    (hv0 : intToEuclid v ≠ 0) (hmem : MemModN N (intToEuclid v) L) :
    IsHLPInstance μ 1 n N L (Submodule.span ℤ {intToEuclid v}) := by
  have hM := span_singleton_eq_range (intToEuclid v)
  have hli : LinearIndependent ℤ (fun _ : Fin 1 ↦ intToEuclid v) := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h0 : (g 0 : ℝ) • intToEuclid v = 0 := by simpa [Int.cast_smul_eq_zsmul] using hg
    simpa [Fin.eq_zero i] using
      Int.cast_injective (α := ℝ) (by simpa using (smul_eq_zero.mp h0).resolve_right hv0)
  exact isHLPInstance_iff.mpr ⟨hsmall.one_le, le_rfl, hn, hnm, hsmall, hrankL,
    hM ▸ span_range_le_std fun _ ↦ intToEuclid_mem_stdEuclideanLattice v,
    hM.symm ▸ finrank_span_range_of_li hli, hM ▸ memModN_span_of_forall fun _ ↦ hmem⟩

private lemma linearIndependent_sumElim_disjoint {m n r : ℕ}
    {L X : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hL : L ≤ ZLattice.stdEuclideanLattice m) (hX : X ≤ ZLattice.stdEuclideanLattice m)
    (bL : Module.Basis (Fin n) ℤ L) (bX : Module.Basis (Fin r) ℤ X)
    (hdisj : Disjoint (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin m))))
      (Submodule.span ℝ (X : Set (EuclideanSpace ℝ (Fin m))))) :
    LinearIndependent ℤ (Sum.elim (fun i : Fin n ↦ (bL i : EuclideanSpace ℝ (Fin m)))
      (fun j : Fin r ↦ (bX j : EuclideanSpace ℝ (Fin m)))) := by
  have := discreteTopology_of_le_stdEuclideanLattice hL
  have := discreteTopology_of_le_stdEuclideanLattice hX
  apply linearIndependent_int_of_real; rw [Fintype.linearIndependent_iff]; intro g hg
  rw [Fintype.sum_sum_type] at hg; simp only [Sum.elim_inl, Sum.elim_inr] at hg
  set uL := ∑ i : Fin n, g (Sum.inl i) • (bL i : EuclideanSpace ℝ (Fin m))
  set uX := ∑ j : Fin r, g (Sum.inr j) • (bX j : EuclideanSpace ℝ (Fin m))
  have huL : uL ∈ Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin m))) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (bL i).2)
  have huX : uX ∈ Submodule.span ℝ (X : Set (EuclideanSpace ℝ (Fin m))) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (bX j).2)
  have huL0 : uL = 0 := Submodule.disjoint_def.mp hdisj uL huL
    (eq_neg_of_add_eq_zero_left hg ▸ Submodule.neg_mem _ huX)
  have huX0 : uX = 0 := by rwa [huL0, zero_add] at hg
  rintro (i | j)
  · exact (Fintype.linearIndependent_iff.mp (linearIndependent_real_of_basis bL)) _ huL0 i
  · exact (Fintype.linearIndependent_iff.mp (linearIndependent_real_of_basis bX)) _ huX0 j

/-! ### Noisy Hidden Lattice Problem (NHLP) and Dimension-Extended Recovery -/

/-- Valid Noisy Hidden Lattice Problem (NHLP) instance: `0 < μ`, `0 < ρ`, `1 ≤ r ≤ n ≤ m`, a
`μ`-small rank-`n` integer lattice `L ⊆ ℤ^m`, and `ℤ`-linearly independent `w : Fin r → ℤ^m`
admitting `ℤ`-linearly independent `x : Fin r → ℤ^m` with `w j - x j ∈ L (mod N)` and `‖x j‖ ≤ ρ`.
-/
def IsNHLPInstance {m r : ℕ} (μ ρ : ℝ) (n : ℕ) (N : ℤ)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) (w : Fin r → EuclideanSpace ℝ (Fin m)) : Prop :=
  0 < μ ∧ 0 < ρ ∧ 1 ≤ r ∧ r ≤ n ∧ n ≤ m ∧ IsMuSmall μ L ∧ Module.finrank ℤ L = n ∧
    (∀ j, w j ∈ ZLattice.stdEuclideanLattice m) ∧ LinearIndependent ℤ w ∧
    ∃ x : Fin r → EuclideanSpace ℝ (Fin m),
      (∀ j, x j ∈ ZLattice.stdEuclideanLattice m) ∧ LinearIndependent ℤ x ∧
      (∀ j, MemModN N (w j - x j) L) ∧ ∀ j, ‖x j‖ ≤ ρ

lemma isNHLPInstance_def {m r : ℕ} (μ ρ : ℝ) (n : ℕ) (N : ℤ)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) (w : Fin r → EuclideanSpace ℝ (Fin m)) :
    IsNHLPInstance μ ρ n N L w = (0 < μ ∧ 0 < ρ ∧ 1 ≤ r ∧ r ≤ n ∧ n ≤ m ∧ IsMuSmall μ L ∧
      Module.finrank ℤ L = n ∧ (∀ j, w j ∈ ZLattice.stdEuclideanLattice m) ∧
      LinearIndependent ℤ w ∧ ∃ x : Fin r → EuclideanSpace ℝ (Fin m),
        (∀ j, x j ∈ ZLattice.stdEuclideanLattice m) ∧ LinearIndependent ℤ x ∧
        (∀ j, MemModN N (w j - x j) L) ∧ ∀ j, ‖x j‖ ≤ ρ) := by rfl

@[simp, grind =] lemma isNHLPInstance_iff {m r : ℕ} {μ ρ : ℝ} {n : ℕ} {N : ℤ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))} {w : Fin r → EuclideanSpace ℝ (Fin m)} :
    IsNHLPInstance μ ρ n N L w ↔ 0 < μ ∧ 0 < ρ ∧ 1 ≤ r ∧ r ≤ n ∧ n ≤ m ∧ IsMuSmall μ L ∧
      Module.finrank ℤ L = n ∧ (∀ j, w j ∈ ZLattice.stdEuclideanLattice m) ∧
      LinearIndependent ℤ w ∧ ∃ x : Fin r → EuclideanSpace ℝ (Fin m),
        (∀ j, x j ∈ ZLattice.stdEuclideanLattice m) ∧ LinearIndependent ℤ x ∧
        (∀ j, MemModN N (w j - x j) L) ∧ ∀ j, ‖x j‖ ≤ ρ := by rfl

/-- An `n`-tuple `b : Fin n → ℝ^m` solves the NHLP with witness lattice `Λ` for `(μ, ρ, n, N, w)`
if `IsNHLPInstance μ ρ n N Λ w` holds and `b` is a `ℤ`-basis of `completion Λ`. -/
def IsNHLPSolution {m r n : ℕ} (μ ρ : ℝ) (N : ℤ) (w : Fin r → EuclideanSpace ℝ (Fin m))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) (b : Fin n → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsNHLPInstance μ ρ n N Λ w ∧ LinearIndependent ℤ b ∧
    Submodule.span ℤ (Set.range b) = completion Λ

lemma isNHLPSolution_def {m r n : ℕ} (μ ρ : ℝ) (N : ℤ) (w : Fin r → EuclideanSpace ℝ (Fin m))
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))) (b : Fin n → EuclideanSpace ℝ (Fin m)) :
    IsNHLPSolution μ ρ N w Λ b = (IsNHLPInstance μ ρ n N Λ w ∧ LinearIndependent ℤ b ∧
      Submodule.span ℤ (Set.range b) = completion Λ) := by rfl

@[simp, grind =] lemma isNHLPSolution_iff {m r n : ℕ} {μ ρ : ℝ} {N : ℤ}
    {w : Fin r → EuclideanSpace ℝ (Fin m)} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    {b : Fin n → EuclideanSpace ℝ (Fin m)} :
    IsNHLPSolution μ ρ N w Λ b ↔ IsNHLPInstance μ ρ n N Λ w ∧ LinearIndependent ℤ b ∧
      Submodule.span ℤ (Set.range b) = completion Λ := by rfl

/-- Combined root-mean-square basis-size inequality: concatenating two families `B` and `X` yields
`basisSize (Sum.elim B X ∘ finSumFinEquiv.symm) ≤ basisSize B + basisSize X`. -/
theorem basisSize_sumElim_le {m n r : ℕ} (B : Fin n → EuclideanSpace ℝ (Fin m))
    (X : Fin r → EuclideanSpace ℝ (Fin m)) :
    basisSize (Sum.elim B X ∘ finSumFinEquiv.symm) ≤ basisSize B + basisSize X := by
  have hnn : 0 ≤ basisSize B + basisSize X := add_nonneg (basisSize_nonneg B) (basisSize_nonneg X)
  rcases Nat.eq_zero_or_pos (n + r) with hnr0 | hnr
  · obtain ⟨rfl, rfl⟩ : n = 0 ∧ r = 0 := ⟨by omega, by omega⟩
    rw [basisSize_def]; simpa using hnn
  · have hsum_eq : ∑ k : Fin (n + r), ‖(Sum.elim B X ∘ finSumFinEquiv.symm) k‖ ^ 2 =
        (∑ i : Fin n, ‖B i‖ ^ 2) + ∑ j : Fin r, ‖X j‖ ^ 2 := by
      have h1 := Equiv.sum_comp finSumFinEquiv.symm (fun s ↦ ‖Sum.elim B X s‖ ^ 2)
      rw [Fintype.sum_sum_type] at h1; simpa using h1
    have hsq : basisSize (Sum.elim B X ∘ finSumFinEquiv.symm) ^ 2 ≤
        (basisSize B + basisSize X) ^ 2 := by
      rw [basisSize_sq hnr, hsum_eq]
      have hB : ∑ i : Fin n, ‖B i‖ ^ 2 = (n : ℝ) * basisSize B ^ 2 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · exact (mul_basisSize_sq hn).symm
      have hX : ∑ j : Fin r, ‖X j‖ ^ 2 = (r : ℝ) * basisSize X ^ 2 := by
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · simp
        · exact (mul_basisSize_sq hr).symm
      have hnrR : (0 : ℝ) < (n + r : ℕ) := Nat.cast_pos.mpr hnr
      have hn_le : (n : ℝ) / ((n + r : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hnrR, Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) r]
      have hr_le : (r : ℝ) / ((n + r : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hnrR, Nat.cast_add]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have := basisSize_nonneg B; have := basisSize_nonneg X; rw [hB, hX]
      calc (1 / ((n + r : ℕ) : ℝ)) * ((n : ℝ) * basisSize B ^ 2 + (r : ℝ) * basisSize X ^ 2)
          = ((n : ℝ) / ((n + r : ℕ) : ℝ)) * basisSize B ^ 2 +
              ((r : ℝ) / ((n + r : ℕ) : ℝ)) * basisSize X ^ 2 := by ring
        _ ≤ 1 * basisSize B ^ 2 + 1 * basisSize X ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right hn_le (sq_nonneg _))
              (mul_le_mul_of_nonneg_right hr_le (sq_nonneg _))
        _ ≤ (basisSize B + basisSize X) ^ 2 := by nlinarith
    exact (sq_le_sq₀ (basisSize_nonneg _) hnn).mp hsq

private lemma isHLPInstance_of_disjoint_sup {m n r : ℕ} {μ ρ : ℝ} {N : ℤ}
    {L M : Submodule ℤ (EuclideanSpace ℝ (Fin m))} {x : Fin r → EuclideanSpace ℝ (Fin m)}
    (h1μ : 1 ≤ μ) (hρ : 0 ≤ ρ) (hr1 : 1 ≤ r) (hsmall : IsMuSmall μ L)
    (hrankL : Module.finrank ℤ L = n) (hMZ : M ≤ ZLattice.stdEuclideanLattice m)
    (hrankM : Module.finrank ℤ M = r)
    (hxZ : ∀ j, x j ∈ ZLattice.stdEuclideanLattice m) (hx_li : LinearIndependent ℤ x)
    (hx_norm : ∀ j, ‖x j‖ ≤ ρ)
    (hdisj : Disjoint (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin m))))
      (Submodule.span ℝ ((Submodule.span ℤ (Set.range x) :
        Submodule ℤ (EuclideanSpace ℝ (Fin m))) : Set (EuclideanSpace ℝ (Fin m)))))
    (hsub : SublatticeModN N M (L ⊔ Submodule.span ℤ (Set.range x))) :
    IsHLPInstance (μ + ρ) r (n + r) N (L ⊔ Submodule.span ℤ (Set.range x)) M := by
  set X : Submodule ℤ (EuclideanSpace ℝ (Fin m)) := Submodule.span ℤ (Set.range x)
  have hLZ := hsmall.le_stdEuclideanLattice
  have hXZ : X ≤ ZLattice.stdEuclideanLattice m := span_range_le_std hxZ
  obtain ⟨-, -, -, bL, hbL_size⟩ := (isMuSmall_iff_of_finrank_eq hrankL).mp hsmall
  let bX : Module.Basis (Fin r) ℤ X := Module.Basis.span hx_li
  let vSum : Fin (n + r) → EuclideanSpace ℝ (Fin m) :=
    Sum.elim (fun i : Fin n ↦ (bL i : EuclideanSpace ℝ (Fin m)))
      (fun j : Fin r ↦ (bX j : EuclideanSpace ℝ (Fin m))) ∘ finSumFinEquiv.symm
  have hvSum_li : LinearIndependent ℤ vSum :=
    (linearIndependent_sumElim_disjoint hLZ hXZ bL bX hdisj).comp
      finSumFinEquiv.symm finSumFinEquiv.symm.injective
  have hvSum_span : Submodule.span ℤ (Set.range vSum) = L ⊔ X := by
    have hr : Set.range vSum = Set.range (fun i : Fin n ↦ (bL i : EuclideanSpace ℝ (Fin m))) ∪
        Set.range (fun j : Fin r ↦ (bX j : EuclideanSpace ℝ (Fin m))) := by ext u; simp [vSum]
    rw [hr, Submodule.span_union, span_range_coe_basis L bL, span_range_coe_basis X bX]
  let bLX : Module.Basis (Fin (n + r)) ℤ (L ⊔ X : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :=
    (Module.Basis.span hvSum_li).map (LinearEquiv.ofEq _ _ hvSum_span)
  have hrankLX : Module.finrank ℤ (L ⊔ X : Submodule ℤ (EuclideanSpace ℝ (Fin m))) = n + r := by
    rw [Module.finrank_eq_card_basis bLX, Fintype.card_fin]
  have hLXZ : L ⊔ X ≤ ZLattice.stdEuclideanLattice m := sup_le hLZ hXZ
  have hLX_small : IsMuSmall (μ + ρ) (L ⊔ X) := by
    refine isMuSmall_iff.mpr ⟨by linarith, hLXZ, n + r, bLX, by omega, ?_⟩
    rw [show (fun k : Fin (n + r) ↦ (bLX k : EuclideanSpace ℝ (Fin m))) = vSum from
      funext fun k ↦ basis_span_coe hvSum_li k]
    have hX_le : basisSize (fun j : Fin r ↦ (bX j : EuclideanSpace ℝ (Fin m))) ≤ ρ :=
      basisSize_le_of_norm_le hρ fun j ↦ by rw [basis_span_coe hx_li j]; exact hx_norm j
    exact (basisSize_sumElim_le _ _).trans (add_le_add hbL_size hX_le)
  exact isHLPInstance_iff.mpr ⟨by linarith, hr1, by omega,
    hrankLX ▸ finrank_le_of_le_stdEuclideanLattice hLXZ, hLX_small, hrankLX, hMZ, hrankM, hsub⟩

/-- Direct-sum HLP reduction for NHLP in `ℤ^m`: when `L` and `span_ℤ(x)` have disjoint real spans,
`L ⊔ span_ℤ(x)` is `(μ + ρ)`-small of rank `n + r` and contains `span_ℤ(w)` modulo `N`. -/
theorem isHLPInstance_directSum_of_nhlp {m r n : ℕ} {μ ρ : ℝ} {N : ℤ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))} {w x : Fin r → EuclideanSpace ℝ (Fin m)}
    (hρ : 0 < ρ) (hr1 : 1 ≤ r) (hsmall : IsMuSmall μ L) (hrankL : Module.finrank ℤ L = n)
    (hwZ : ∀ j, w j ∈ ZLattice.stdEuclideanLattice m) (hw_li : LinearIndependent ℤ w)
    (hxZ : ∀ j, x j ∈ ZLattice.stdEuclideanLattice m) (hx_li : LinearIndependent ℤ x)
    (hmod : ∀ j, MemModN N (w j - x j) L) (hx_norm : ∀ j, ‖x j‖ ≤ ρ)
    (hdisj : Disjoint (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin m))))
      (Submodule.span ℝ (Set.range x))) :
    IsHLPInstance (μ + ρ) r (n + r) N
      (L ⊔ Submodule.span ℤ (Set.range x)) (Submodule.span ℤ (Set.range w)) := by
  refine isHLPInstance_of_disjoint_sup hsmall.one_le hρ.le hr1 hsmall hrankL
    (span_range_le_std hwZ) (finrank_span_range_of_li hw_li) hxZ hx_li hx_norm
    (by simpa only [span_real_span_int] using hdisj) (memModN_span_of_forall fun j ↦ ?_)
  obtain ⟨u, huL, huN⟩ := memModN_iff.mp (hmod j)
  refine memModN_iff.mpr ⟨u + x j, Submodule.add_mem_sup huL (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
  rwa [show w j - (u + x j) = w j - x j - u by abel]

/-! #### Dimension-extended NHLP embedding in `ℤ^{m+r}` and linear-system recovery -/

/-- Left coordinate embedding `(v, 0) : ℝ^m →ₗ[ℤ] ℝ^{m+r}`. -/
noncomputable def embedLeft (m r : ℕ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℤ] EuclideanSpace ℝ (Fin (m + r)) where
  toFun v := WithLp.toLp 2 (Fin.addCases (fun i ↦ v i) (fun _ ↦ (0 : ℝ)))
  map_add' _ _ := by ext k; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k
  map_smul' _ _ := by ext k; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k

lemma embedLeft_def (m r : ℕ) :
    (embedLeft m r : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + r))) =
      fun v ↦ WithLp.toLp 2 (Fin.addCases (fun i ↦ v i) (fun _ ↦ (0 : ℝ))) := by rfl

@[simp, grind =] lemma embedLeft_castAdd {m r : ℕ} (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    embedLeft m r v (Fin.castAdd r i) = v i := by
  change Fin.addCases (motive := fun _ ↦ ℝ) (fun i ↦ v i) (fun _ ↦ 0) (Fin.castAdd r i) = v i
  simp

@[simp, grind =] lemma embedLeft_natAdd {m r : ℕ} (v : EuclideanSpace ℝ (Fin m)) (j : Fin r) :
    embedLeft m r v (Fin.natAdd m j) = 0 := by
  change Fin.addCases (motive := fun _ ↦ ℝ) (fun i ↦ v i) (fun _ ↦ 0) (Fin.natAdd m j) = 0; simp

/-- Right coordinate embedding `(0, u) : ℝ^r →ₗ[ℤ] ℝ^{m+r}`. -/
noncomputable def embedRight (m r : ℕ) :
    EuclideanSpace ℝ (Fin r) →ₗ[ℤ] EuclideanSpace ℝ (Fin (m + r)) where
  toFun u := WithLp.toLp 2 (Fin.addCases (fun _ ↦ (0 : ℝ)) (fun j ↦ u j))
  map_add' _ _ := by ext k; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k
  map_smul' _ _ := by ext k; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k

lemma embedRight_def (m r : ℕ) :
    (embedRight m r : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin (m + r))) =
      fun u ↦ WithLp.toLp 2 (Fin.addCases (fun _ ↦ (0 : ℝ)) (fun j ↦ u j)) := by rfl

@[simp, grind =] lemma embedRight_castAdd {m r : ℕ} (u : EuclideanSpace ℝ (Fin r)) (i : Fin m) :
    embedRight m r u (Fin.castAdd r i) = 0 := by
  change Fin.addCases (motive := fun _ ↦ ℝ) (fun _ ↦ 0) (fun j ↦ u j) (Fin.castAdd r i) = 0; simp

@[simp, grind =] lemma embedRight_natAdd {m r : ℕ} (u : EuclideanSpace ℝ (Fin r)) (j : Fin r) :
    embedRight m r u (Fin.natAdd m j) = u j := by
  change Fin.addCases (motive := fun _ ↦ ℝ) (fun _ ↦ 0) (fun j ↦ u j) (Fin.natAdd m j) = u j; simp

/-- Left coordinate projection `ℝ^{m+r} →ₗ[ℤ] ℝ^m` onto the first `m` coordinates. -/
noncomputable def projLeft (m r : ℕ) :
    EuclideanSpace ℝ (Fin (m + r)) →ₗ[ℤ] EuclideanSpace ℝ (Fin m) where
  toFun v := WithLp.toLp 2 (fun i : Fin m ↦ v (Fin.castAdd r i))
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

lemma projLeft_def (m r : ℕ) :
    (projLeft m r : EuclideanSpace ℝ (Fin (m + r)) → EuclideanSpace ℝ (Fin m)) =
      fun v ↦ WithLp.toLp 2 (fun i : Fin m ↦ v (Fin.castAdd r i)) := by rfl

@[simp, grind =] lemma projLeft_apply {m r : ℕ} (v : EuclideanSpace ℝ (Fin (m + r))) (i : Fin m) :
    projLeft m r v i = v (Fin.castAdd r i) := by rfl

/-- Right coordinate projection `ℝ^{m+r} →ₗ[ℤ] ℝ^r` onto the last `r` coordinates. -/
noncomputable def projRight (m r : ℕ) :
    EuclideanSpace ℝ (Fin (m + r)) →ₗ[ℤ] EuclideanSpace ℝ (Fin r) where
  toFun v := WithLp.toLp 2 (fun j : Fin r ↦ v (Fin.natAdd m j))
  map_add' _ _ := by ext j; simp
  map_smul' _ _ := by ext j; simp

lemma projRight_def (m r : ℕ) :
    (projRight m r : EuclideanSpace ℝ (Fin (m + r)) → EuclideanSpace ℝ (Fin r)) =
      fun v ↦ WithLp.toLp 2 (fun j : Fin r ↦ v (Fin.natAdd m j)) := by rfl

@[simp, grind =] lemma projRight_apply {m r : ℕ} (v : EuclideanSpace ℝ (Fin (m + r)))
    (j : Fin r) : projRight m r v j = v (Fin.natAdd m j) := by rfl

@[simp] lemma projLeft_embedLeft {m r : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    projLeft m r (embedLeft m r v) = v := by ext i; simp
@[simp] lemma projRight_embedLeft {m r : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    projRight m r (embedLeft m r v) = 0 := by ext j; simp
@[simp] lemma projLeft_embedRight {m r : ℕ} (u : EuclideanSpace ℝ (Fin r)) :
    projLeft m r (embedRight m r u) = 0 := by ext i; simp
@[simp] lemma projRight_embedRight {m r : ℕ} (u : EuclideanSpace ℝ (Fin r)) :
    projRight m r (embedRight m r u) = u := by ext j; simp

lemma embedLeft_injective (m r : ℕ) : Function.Injective (embedLeft m r) :=
  Function.LeftInverse.injective (projLeft_embedLeft (m := m) (r := r))

private lemma embedLeft_add_embedRight_proj {m r : ℕ} (v : EuclideanSpace ℝ (Fin (m + r))) :
    embedLeft m r (projLeft m r v) + embedRight m r (projRight m r v) = v := by
  ext k; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k

private lemma norm_embedLeft {m r : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ‖embedLeft m r v‖ = ‖v‖ := by
  have hsq : ‖embedLeft m r v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_add]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma embedLeft_mem_std_iff {m r : ℕ} {v : EuclideanSpace ℝ (Fin m)} :
    embedLeft m r v ∈ ZLattice.stdEuclideanLattice (m + r) ↔
      v ∈ ZLattice.stdEuclideanLattice m := by
  rw [ZLattice.mem_stdEuclideanLattice_iff, ZLattice.mem_stdEuclideanLattice_iff]
  exact ⟨fun hv i ↦ by simpa using hv (Fin.castAdd r i),
    fun hv k ↦ Fin.addCases (fun i ↦ by simpa using hv i) (fun _ ↦ ⟨0, by simp⟩) k⟩

/-- Embedded hidden lattice `L' = (L, 0) ⊆ ℤ^{m+r}` for dimension-extended NHLP recovery. -/
noncomputable def nhlpEmbedHidden {m : ℕ} (r : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin (m + r))) := L.map (embedLeft m r)

lemma nhlpEmbedHidden_def {m : ℕ} (r : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    nhlpEmbedHidden r L = L.map (embedLeft m r) := by rfl

@[simp, grind =] lemma mem_nhlpEmbedHidden_iff {m r : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))} {v : EuclideanSpace ℝ (Fin (m + r))} :
    v ∈ nhlpEmbedHidden r L ↔ ∃ u ∈ L, embedLeft m r u = v := by
  rw [nhlpEmbedHidden_def, Submodule.mem_map]

private lemma nhlpEmbedHidden_le_std {m r : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hL : L ≤ ZLattice.stdEuclideanLattice m) :
    nhlpEmbedHidden r L ≤ ZLattice.stdEuclideanLattice (m + r) := fun _ hv ↦ by
  obtain ⟨u, hu, rfl⟩ := mem_nhlpEmbedHidden_iff.mp hv; exact embedLeft_mem_std_iff.mpr (hL hu)

/-- Embedded vector family `v'_j = (v_j, e_j) ∈ ℝ^{m+r}` for `v : Fin r → ℝ^m`. -/
noncomputable def nhlpEmbedVec {m r : ℕ} (v : Fin r → EuclideanSpace ℝ (Fin m)) (j : Fin r) :
    EuclideanSpace ℝ (Fin (m + r)) :=
  embedLeft m r (v j) + embedRight m r (WithLp.toLp 2 (Pi.single j (1 : ℝ)))

lemma nhlpEmbedVec_def {m r : ℕ} (v : Fin r → EuclideanSpace ℝ (Fin m)) :
    nhlpEmbedVec v = fun j ↦
      embedLeft m r (v j) + embedRight m r (WithLp.toLp 2 (Pi.single j (1 : ℝ))) := by rfl

@[simp, grind =] lemma nhlpEmbedVec_castAdd {m r : ℕ} (v : Fin r → EuclideanSpace ℝ (Fin m))
    (j : Fin r) (i : Fin m) : nhlpEmbedVec v j (Fin.castAdd r i) = v j i := by
  rw [nhlpEmbedVec_def]; simp

@[simp, grind =] lemma nhlpEmbedVec_natAdd {m r : ℕ} (v : Fin r → EuclideanSpace ℝ (Fin m))
    (j k : Fin r) : nhlpEmbedVec v j (Fin.natAdd m k) = if k = j then 1 else 0 := by
  rw [nhlpEmbedVec_def]; simp

/-- Embedded public lattice `M' = span_ℤ {w'_j} ⊆ ℤ^{m+r}`. -/
noncomputable def nhlpEmbedPublic {m r : ℕ} (w : Fin r → EuclideanSpace ℝ (Fin m)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin (m + r))) := Submodule.span ℤ (Set.range (nhlpEmbedVec w))

lemma nhlpEmbedPublic_def {m r : ℕ} (w : Fin r → EuclideanSpace ℝ (Fin m)) :
    nhlpEmbedPublic w = Submodule.span ℤ (Set.range (nhlpEmbedVec w)) := by rfl

/-- Embedded noise lattice `X' = span_ℤ {x'_j} ⊆ ℤ^{m+r}`. -/
noncomputable def nhlpEmbedNoise {m r : ℕ} (x : Fin r → EuclideanSpace ℝ (Fin m)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin (m + r))) := Submodule.span ℤ (Set.range (nhlpEmbedVec x))

lemma nhlpEmbedNoise_def {m r : ℕ} (x : Fin r → EuclideanSpace ℝ (Fin m)) :
    nhlpEmbedNoise x = Submodule.span ℤ (Set.range (nhlpEmbedVec x)) := by rfl

private lemma norm_nhlpEmbedVec {m r : ℕ} (v : Fin r → EuclideanSpace ℝ (Fin m)) (j : Fin r) :
    ‖nhlpEmbedVec v j‖ = Real.sqrt (‖v j‖ ^ 2 + 1) := by
  have hsq : ‖nhlpEmbedVec v j‖ ^ 2 = ‖v j‖ ^ 2 + 1 := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Fin.sum_univ_add]
    have h1 : ∑ i : Fin m, ‖nhlpEmbedVec v j (Fin.castAdd r i)‖ ^ 2 =
        ∑ i : Fin m, ‖v j i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by simp
    have h2 : ∑ k : Fin r, ‖nhlpEmbedVec v j (Fin.natAdd m k)‖ ^ 2 = 1 := by
      calc ∑ k : Fin r, ‖nhlpEmbedVec v j (Fin.natAdd m k)‖ ^ 2
          = ∑ k : Fin r, (if k = j then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun k _ ↦ by rw [nhlpEmbedVec_natAdd]; split_ifs <;> simp
        _ = 1 := by simp
    rw [h1, h2]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma nhlpEmbedVec_mem_std {m r : ℕ} {v : Fin r → EuclideanSpace ℝ (Fin m)}
    (hv : ∀ j, v j ∈ ZLattice.stdEuclideanLattice m) (j : Fin r) :
    nhlpEmbedVec v j ∈ ZLattice.stdEuclideanLattice (m + r) := by
  rw [ZLattice.mem_stdEuclideanLattice_iff]; intro k
  refine Fin.addCases
    (fun i ↦ by rw [nhlpEmbedVec_castAdd]; exact ZLattice.mem_stdEuclideanLattice_iff.mp (hv j) i)
    (fun _ ↦ by
      rw [nhlpEmbedVec_natAdd]; split_ifs <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]) k

private lemma sum_smul_nhlpEmbedVec_natAdd {m r : ℕ} (v : Fin r → EuclideanSpace ℝ (Fin m))
    (g : Fin r → ℝ) (j : Fin r) :
    (∑ i : Fin r, g i • nhlpEmbedVec v i) (Fin.natAdd m j) = g j := by
  have hsum : ∀ s : Finset (Fin r),
      (∑ i ∈ s, g i • nhlpEmbedVec v i) (Fin.natAdd m j) =
        ∑ i ∈ s, (g i • nhlpEmbedVec v i) (Fin.natAdd m j) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
  rw [hsum]; simp [nhlpEmbedVec_natAdd]

private lemma sum_zsmul_nhlpEmbedVec_natAdd {m r : ℕ} (v : Fin r → EuclideanSpace ℝ (Fin m))
    (g : Fin r → ℤ) (j : Fin r) :
    (∑ i : Fin r, g i • nhlpEmbedVec v i) (Fin.natAdd m j) = (g j : ℝ) := by
  have h := sum_smul_nhlpEmbedVec_natAdd v (fun i ↦ (g i : ℝ)) j
  simp only [Int.cast_smul_eq_zsmul] at h; exact h

/-- The embedded vectors `v'_j = (v_j, e_j)` are unconditionally `ℝ`-linearly independent. -/
theorem linearIndependent_real_nhlpEmbedVec {m r : ℕ} (v : Fin r → EuclideanSpace ℝ (Fin m)) :
    LinearIndependent ℝ (nhlpEmbedVec v) := by
  rw [Fintype.linearIndependent_iff]; intro g hg j
  rw [← sum_smul_nhlpEmbedVec_natAdd v g j, hg]; simp

/-- The embedded vectors `v'_j = (v_j, e_j)` are unconditionally `ℤ`-linearly independent. -/
theorem linearIndependent_nhlpEmbedVec {m r : ℕ} (v : Fin r → EuclideanSpace ℝ (Fin m)) :
    LinearIndependent ℤ (nhlpEmbedVec v) :=
  linearIndependent_int_of_real (linearIndependent_real_nhlpEmbedVec v)

/-- Unconditional real-span disjointness between `L' = (L, 0)` and `X' = span_ℤ {(x_j, e_j)}`. -/
theorem disjoint_realSpan_nhlpEmbedHidden_nhlpEmbedNoise {m r : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))) (x : Fin r → EuclideanSpace ℝ (Fin m)) :
    Disjoint (Submodule.span ℝ (nhlpEmbedHidden r L : Set (EuclideanSpace ℝ (Fin (m + r)))))
      (Submodule.span ℝ (nhlpEmbedNoise x : Set (EuclideanSpace ℝ (Fin (m + r))))) := by
  rw [Submodule.disjoint_def]; intro u huL huX
  have huR0 : projRight m r u = 0 := by
    refine Submodule.span_induction (p := fun y _ ↦ projRight m r y = 0)
      (fun _ hy ↦ by
        obtain ⟨v, -, rfl⟩ := mem_nhlpEmbedHidden_iff.mp hy; exact projRight_embedLeft v)
      (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun c y _ ha ↦ by ext j; simp [projRight_apply, show y (Fin.natAdd m j) = 0 from
        congrArg (fun z : EuclideanSpace ℝ (Fin r) ↦ z j) ha]) huL
  rw [nhlpEmbedNoise_def, span_real_span_int, Submodule.mem_span_range_iff_exists_fun] at huX
  obtain ⟨c, rfl⟩ := huX
  have hc0 : ∀ j : Fin r, c j = 0 := fun j ↦ by
    simpa [projRight_apply, sum_smul_nhlpEmbedVec_natAdd] using
      congrArg (fun v : EuclideanSpace ℝ (Fin r) ↦ v j) huR0
  simp [hc0]

/-- Unconditional dimension-extended NHLP-to-HLP reduction in `ℤ^{m+r}`: `(nhlpEmbedHidden r L ⊔
nhlpEmbedNoise x, nhlpEmbedPublic w)` is a valid HLP instance of rank `n + r` in dimension `m + r`
with size bound `μ + √(ρ^2 + 1)`. -/
theorem isHLPInstance_nhlpEmbed {m r n : ℕ} {μ ρ : ℝ} {N : ℤ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))} {w x : Fin r → EuclideanSpace ℝ (Fin m)}
    (hr1 : 1 ≤ r) (hsmall : IsMuSmall μ L) (hrankL : Module.finrank ℤ L = n)
    (hwZ : ∀ j, w j ∈ ZLattice.stdEuclideanLattice m)
    (hxZ : ∀ j, x j ∈ ZLattice.stdEuclideanLattice m)
    (hmod : ∀ j, MemModN N (w j - x j) L) (hx_norm : ∀ j, ‖x j‖ ≤ ρ) :
    IsHLPInstance (μ + Real.sqrt (ρ ^ 2 + 1)) r (n + r) N
      (nhlpEmbedHidden r L ⊔ nhlpEmbedNoise x) (nhlpEmbedPublic w) := by
  let eL : L ≃ₗ[ℤ] nhlpEmbedHidden r L :=
    Submodule.equivMapOfInjective (embedLeft m r) (embedLeft_injective m r) L
  obtain ⟨h1μ, hLZ, hn_pos, bL, hbL_size⟩ := (isMuSmall_iff_of_finrank_eq hrankL).mp hsmall
  let bL' : Module.Basis (Fin n) ℤ (nhlpEmbedHidden r L) := bL.map eL
  have hL'_small : IsMuSmall μ (nhlpEmbedHidden r L) := by
    refine isMuSmall_iff.mpr ⟨h1μ, nhlpEmbedHidden_le_std hLZ, n, bL', hn_pos, ?_⟩
    have heq : basisSize (fun i : Fin n ↦ (bL' i : EuclideanSpace ℝ (Fin (m + r)))) =
        basisSize (fun i : Fin n ↦ (bL i : EuclideanSpace ℝ (Fin m))) := by
      rw [basisSize_def, basisSize_def]; congr 2
      exact Finset.sum_congr rfl fun i _ ↦ by
        change ‖embedLeft m r (bL i : EuclideanSpace ℝ (Fin m))‖ ^ 2 = _; rw [norm_embedLeft]
    rwa [heq]
  have hrankL' : Module.finrank ℤ (nhlpEmbedHidden r L) = n := by
    rw [Module.finrank_eq_card_basis bL', Fintype.card_fin]
  refine isHLPInstance_of_disjoint_sup h1μ (Real.sqrt_nonneg _) hr1 hL'_small hrankL'
    (span_range_le_std (nhlpEmbedVec_mem_std hwZ))
    (finrank_span_range_of_li (linearIndependent_nhlpEmbedVec w))
    (nhlpEmbedVec_mem_std hxZ) (linearIndependent_nhlpEmbedVec x)
    (fun j ↦ by
      rw [norm_nhlpEmbedVec]
      exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (x j), hx_norm j]))
    (disjoint_realSpan_nhlpEmbedHidden_nhlpEmbedNoise L x) ?_
  rw [nhlpEmbedPublic_def]; refine memModN_span_of_forall fun j ↦ ?_
  obtain ⟨u, huL, huN⟩ := memModN_iff.mp (hmod j)
  refine memModN_iff.mpr ⟨embedLeft m r u + nhlpEmbedVec x j,
    Submodule.add_mem_sup (mem_nhlpEmbedHidden_iff.mpr ⟨u, huL, rfl⟩)
      (Submodule.subset_span ⟨j, rfl⟩),
    mem_intCast_smul_stdEuclideanLattice_iff.mpr fun k ↦ ?_⟩
  refine Fin.addCases (fun i ↦ ?_) (fun _ ↦ ?_) k
  · obtain ⟨q, hq⟩ := mem_intCast_smul_stdEuclideanLattice_iff.mp huN i
    refine ⟨q, ?_⟩
    simp only [PiLp.sub_apply, PiLp.add_apply, nhlpEmbedVec_castAdd, embedLeft_castAdd]
    simpa [sub_add_eq_sub_sub, sub_right_comm] using hq
  · exact ⟨0, by simp only [PiLp.sub_apply, PiLp.add_apply, nhlpEmbedVec_natAdd, embedLeft_natAdd]
                 ring_nf; simp⟩

/-- Exact kernel-completion characterization: `(z, 0) ∈ completion (L' ⊔ X')` if and only if
`z ∈ completion L`. -/
theorem embedLeft_mem_completion_nhlpEmbed_iff {m r : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hL : L ≤ ZLattice.stdEuclideanLattice m)
    {x : Fin r → EuclideanSpace ℝ (Fin m)} (hxZ : ∀ j, x j ∈ ZLattice.stdEuclideanLattice m)
    (z : EuclideanSpace ℝ (Fin m)) :
    embedLeft m r z ∈ completion (nhlpEmbedHidden r L ⊔ nhlpEmbedNoise x) ↔ z ∈ completion L := by
  have hTotZ : nhlpEmbedHidden r L ⊔ nhlpEmbedNoise x ≤ ZLattice.stdEuclideanLattice (m + r) :=
    sup_le (nhlpEmbedHidden_le_std hL) (span_range_le_std (nhlpEmbedVec_mem_std hxZ))
  rw [mem_completion_iff_exists_zsmul hTotZ, mem_completion_iff_exists_zsmul hL,
    embedLeft_mem_std_iff]
  refine and_congr_right fun _ ↦ exists_congr fun d ↦ and_congr_right fun _ ↦ ⟨fun hd ↦ ?_, ?_⟩
  · obtain ⟨vL, hvL, vX, hvX, hvEq⟩ := Submodule.mem_sup.mp hd
    obtain ⟨u, huL, rfl⟩ := mem_nhlpEmbedHidden_iff.mp hvL
    have hvX0 : projRight m r vX = 0 := by
      have hpr := congrArg (projRight m r) hvEq
      simp only [map_add, map_zsmul, projRight_embedLeft, zero_add, smul_zero] at hpr; exact hpr
    have hvX_eq : vX = 0 := by
      rw [nhlpEmbedNoise_def, Submodule.mem_span_range_iff_exists_fun] at hvX
      obtain ⟨c, rfl⟩ := hvX
      have hc0 : ∀ j : Fin r, c j = 0 := fun j ↦ by
        have hj := congrArg (fun v : EuclideanSpace ℝ (Fin r) ↦ v j) hvX0
        rw [projRight_apply, sum_zsmul_nhlpEmbedVec_natAdd, PiLp.zero_apply] at hj
        exact Int.cast_injective (α := ℝ) (by simpa using hj)
      simp [hc0]
    rw [hvX_eq, add_zero, ← map_zsmul] at hvEq; rwa [← embedLeft_injective m r hvEq]
  · intro hdz
    have hmem : embedLeft m r (d • z) ∈ nhlpEmbedHidden r L :=
      mem_nhlpEmbedHidden_iff.mpr ⟨d • z, hdz, rfl⟩
    rw [map_zsmul] at hmem; exact Submodule.mem_sup_left hmem

/-- Kernel projection identity: `{v ∈ completion (L' ⊔ X') | projRight v = 0} = embedLeft ''
(completion L)`. -/
theorem completion_nhlpEmbed_inter_ker_projRight {m r : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hL : L ≤ ZLattice.stdEuclideanLattice m)
    {x : Fin r → EuclideanSpace ℝ (Fin m)} (hxZ : ∀ j, x j ∈ ZLattice.stdEuclideanLattice m) :
    {v : EuclideanSpace ℝ (Fin (m + r)) |
        v ∈ completion (nhlpEmbedHidden r L ⊔ nhlpEmbedNoise x) ∧ projRight m r v = 0} =
      embedLeft m r '' (completion L : Set (EuclideanSpace ℝ (Fin m))) := by
  ext v; simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
  refine ⟨fun ⟨hv, hpr⟩ ↦ ?_, fun ⟨z, hz, hzv⟩ ↦ hzv ▸
    ⟨(embedLeft_mem_completion_nhlpEmbed_iff hL hxZ z).mpr hz, projRight_embedLeft z⟩⟩
  have hv_eq : embedLeft m r (projLeft m r v) = v := by
    simpa [hpr] using embedLeft_add_embedRight_proj v
  exact ⟨projLeft m r v,
    (embedLeft_mem_completion_nhlpEmbed_iff hL hxZ _).mp (hv_eq.symm ▸ hv), hv_eq⟩

private def vecMulRightLinear {n r : ℕ} (U : Matrix (Fin (n + r)) (Fin r) ℤ) :
    (Fin (n + r) → ℤ) →ₗ[ℤ] (Fin r → ℤ) where
  toFun k := Matrix.vecMul k U
  map_add' k₁ k₂ := by ext j; simp [Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]
  map_smul' c k := by ext j; simp [Matrix.vecMul, dotProduct, mul_assoc, Finset.mul_sum]

private lemma sum_zsmul_block_basis {m r n : ℕ}
    (V : Matrix (Fin (n + r)) (Fin m) ℤ) (U : Matrix (Fin (n + r)) (Fin r) ℤ)
    (k : Fin (n + r) → ℤ) :
    ∑ i : Fin (n + r),
      k i • (embedLeft m r (intToEuclid (V i)) + embedRight m r (intToEuclid (U i))) =
      embedLeft m r (intToEuclid (Matrix.vecMul k V)) +
      embedRight m r (intToEuclid (Matrix.vecMul k U)) := by
  have hsplit : ∑ i : Fin (n + r),
      k i • (embedLeft m r (intToEuclid (V i)) + embedRight m r (intToEuclid (U i))) =
      embedLeft m r (intToEuclid (∑ i : Fin (n + r), k i • V i)) +
      embedRight m r (intToEuclid (∑ i : Fin (n + r), k i • U i)) := by
    simp only [smul_add, Finset.sum_add_distrib, intToEuclid_sum, map_sum,
      intToEuclid_zsmul, map_zsmul]
  rw [hsplit]; congr 2 <;> (ext a; simp [Matrix.vecMul, dotProduct])

/-- Existence of the left-kernel matrix `K ∈ ℤ^{n × (n+r)}` for dimension-extended NHLP recovery:
given any spanning block matrix `B = [V | U]` of `completion (L' ⊔ X')`, the map `k ↦ k U` onto
`ℤ^r` is surjective and its kernel admits a `ℤ`-basis matrix `K` with `K * U = 0`. -/
theorem alg3_exists_leftKernel_matrix {m r n : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hL : L ≤ ZLattice.stdEuclideanLattice m)
    {x : Fin r → EuclideanSpace ℝ (Fin m)} (hxZ : ∀ j, x j ∈ ZLattice.stdEuclideanLattice m)
    (V : Matrix (Fin (n + r)) (Fin m) ℤ) (U : Matrix (Fin (n + r)) (Fin r) ℤ)
    (hB_span : Submodule.span ℤ (Set.range (fun i : Fin (n + r) ↦
      embedLeft m r (intToEuclid (V i)) + embedRight m r (intToEuclid (U i)))) =
      completion (nhlpEmbedHidden r L ⊔ nhlpEmbedNoise x)) :
    Function.Surjective (fun k : Fin (n + r) → ℤ ↦ Matrix.vecMul k U) ∧
      ∃ K : Matrix (Fin n) (Fin (n + r)) ℤ,
        K * U = 0 ∧ LinearIndependent ℤ (fun i : Fin n ↦ K i) ∧
        (Submodule.span ℤ (Set.range (fun i : Fin n ↦ K i)) : Set (Fin (n + r) → ℤ)) =
          {k : Fin (n + r) → ℤ | Matrix.vecMul k U = 0} := by
  classical
  have hTotZ : nhlpEmbedHidden r L ⊔ nhlpEmbedNoise x ≤ ZLattice.stdEuclideanLattice (m + r) :=
    sup_le (nhlpEmbedHidden_le_std hL) (span_range_le_std (nhlpEmbedVec_mem_std hxZ))
  have hsurj : Function.Surjective (vecMulRightLinear U) := fun y ↦ by
    have hy_mem : ∑ j : Fin r, y j • nhlpEmbedVec x j ∈
        completion (nhlpEmbedHidden r L ⊔ nhlpEmbedNoise x) := by
      refine le_completion hTotZ (Submodule.mem_sup_right ?_); rw [nhlpEmbedNoise_def]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [← hB_span, Submodule.mem_span_range_iff_exists_fun] at hy_mem
    obtain ⟨k, hk⟩ := hy_mem; refine ⟨k, ?_⟩
    have hpr := congrArg (projRight m r) hk; rw [sum_zsmul_block_basis] at hpr; ext j
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin r) ↦ v j) hpr
    simp only [map_add, projRight_embedLeft, zero_add, projRight_embedRight, intToEuclid_apply,
      projRight_apply, sum_zsmul_nhlpEmbedVec_natAdd] at hj
    exact Int.cast_injective (α := ℝ) hj
  obtain ⟨g, hg⟩ := (vecMulRightLinear U).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsurj)
  have hg_apply (y : Fin r → ℤ) : vecMulRightLinear U (g y) = y := DFunLike.congr_fun hg y
  set kerU := LinearMap.ker (vecMulRightLinear U)
  let eSplit : (kerU × (Fin r → ℤ)) ≃ₗ[ℤ] (Fin (n + r) → ℤ) :=
    { toFun := fun p ↦ p.1.1 + g p.2
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; abel
      map_smul' := fun c p ↦ by
        change c • p.1.1 + g (c • p.2) = c • (p.1.1 + g p.2); rw [map_smul, smul_add]
      invFun := fun k ↦ (⟨k - g (vecMulRightLinear U k), by
        rw [LinearMap.mem_ker, map_sub, hg_apply, sub_self]⟩, vecMulRightLinear U k)
      left_inv := fun ⟨s, y⟩ ↦ by
        have hy : vecMulRightLinear U (s.1 + g y) = y := by
          rw [map_add, hg_apply, LinearMap.mem_ker.mp s.2, zero_add]
        exact Prod.ext (Subtype.ext (by simp [hy])) hy
      right_inv := fun _ ↦ by simp }
  have hrank_ker : Module.finrank ℤ kerU = n := by
    have hsum : Module.finrank ℤ kerU + Module.finrank ℤ (Fin r → ℤ) = n + r := by
      rw [← Module.finrank_prod, eSplit.finrank_eq, Module.finrank_fin_fun]
    rw [Module.finrank_fin_fun] at hsum; omega
  let bKer : Module.Basis (Fin n) ℤ kerU :=
    (Module.Free.chooseBasis ℤ kerU).reindex (Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, hrank_ker, Fintype.card_fin]))
  let K : Matrix (Fin n) (Fin (n + r)) ℤ := Matrix.of fun i l ↦ (bKer i).1 l
  refine ⟨hsurj, K, ?_, bKer.linearIndependent.map' kerU.subtype kerU.ker_subtype, ?_⟩
  · ext i j
    have hi : Matrix.vecMul (K i) U = 0 := LinearMap.mem_ker.mp (bKer i).2
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun hi j
  · rw [show (fun i : Fin n ↦ K i) = fun i : Fin n ↦ (bKer i : Fin (n + r) → ℤ) from rfl,
      span_range_coe_basis kerU bKer]; rfl

/-- Exact soundness of dimension-extended linear-system recovery: given any `ℤ`-basis matrix
`B = [V | U]` of `completion (L' ⊔ X')` and any `K ∈ ℤ^{n × (n+r)}` whose rows form a `ℤ`-basis
of `{k | k U = 0}`, we have `K * U = 0` and the rows of `K * V` form an exact `ℤ`-basis of
`completion L`. -/
theorem alg3_soundness {m r n : ℕ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hL : L ≤ ZLattice.stdEuclideanLattice m)
    {x : Fin r → EuclideanSpace ℝ (Fin m)} (hxZ : ∀ j, x j ∈ ZLattice.stdEuclideanLattice m)
    (V : Matrix (Fin (n + r)) (Fin m) ℤ) (U : Matrix (Fin (n + r)) (Fin r) ℤ)
    (hB_li : LinearIndependent ℤ (fun i : Fin (n + r) ↦
      embedLeft m r (intToEuclid (V i)) + embedRight m r (intToEuclid (U i))))
    (hB_span : Submodule.span ℤ (Set.range (fun i : Fin (n + r) ↦
      embedLeft m r (intToEuclid (V i)) + embedRight m r (intToEuclid (U i)))) =
      completion (nhlpEmbedHidden r L ⊔ nhlpEmbedNoise x))
    (K : Matrix (Fin n) (Fin (n + r)) ℤ) (hK_li : LinearIndependent ℤ (fun i : Fin n ↦ K i))
    (hK_span : (Submodule.span ℤ (Set.range (fun i : Fin n ↦ K i)) : Set (Fin (n + r) → ℤ)) =
      {k : Fin (n + r) → ℤ | Matrix.vecMul k U = 0}) :
    K * U = 0 ∧ LinearIndependent ℤ (fun i : Fin n ↦ intToEuclid ((K * V) i)) ∧
      Submodule.span ℤ (Set.range (fun i : Fin n ↦ intToEuclid ((K * V) i))) = completion L := by
  set bVec : Fin (n + r) → EuclideanSpace ℝ (Fin (m + r)) :=
    fun i ↦ embedLeft m r (intToEuclid (V i)) + embedRight m r (intToEuclid (U i))
  have hK_ker (i : Fin n) : Matrix.vecMul (K i) U = 0 := by
    have hmem : K i ∈ (Submodule.span ℤ (Set.range (fun j : Fin n ↦ K j)) :
        Set (Fin (n + r) → ℤ)) := Submodule.subset_span ⟨i, rfl⟩
    rwa [hK_span] at hmem
  have hKU : K * U = 0 := by
    ext i j; simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using congrFun (hK_ker i) j
  have hKV_row (i : Fin n) : (K * V) i = Matrix.vecMul (K i) V := by
    ext a; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
  have hKV_embed (i : Fin n) :
      embedLeft m r (intToEuclid ((K * V) i)) = ∑ l : Fin (n + r), K i l • bVec l := by
    rw [sum_zsmul_block_basis V U (K i), hK_ker i, hKV_row i]; simp
  refine ⟨hKU, ?_, le_antisymm ?_ ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum : ∑ l : Fin (n + r), (∑ i : Fin n, c i * K i l) • bVec l = 0 := by
      calc ∑ l : Fin (n + r), (∑ i : Fin n, c i * K i l) • bVec l
          = ∑ i : Fin n, c i • ∑ l : Fin (n + r), K i l • bVec l := by
            simp_rw [Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm
        _ = ∑ i : Fin n, c i • embedLeft m r (intToEuclid ((K * V) i)) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [← hKV_embed i]
        _ = 0 := by simpa [map_sum, map_zsmul] using congrArg (embedLeft m r) hc
    have hcoeff := Fintype.linearIndependent_iff.mp hB_li _ hsum
    exact Fintype.linearIndependent_iff.mp hK_li c (by
      ext l; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcoeff l)
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← embedLeft_mem_completion_nhlpEmbed_iff hL hxZ, hKV_embed i, ← hB_span]
    exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · intro z hz
    have hz' := (embedLeft_mem_completion_nhlpEmbed_iff hL hxZ z).mpr hz
    rw [← hB_span, Submodule.mem_span_range_iff_exists_fun] at hz'
    obtain ⟨k, hk⟩ := hz'; rw [sum_zsmul_block_basis] at hk
    have hkU : Matrix.vecMul k U = 0 := intToEuclid_eq_zero.mp (by
      simpa [map_add, projRight_embedLeft, zero_add, projRight_embedRight] using
        congrArg (projRight m r) hk)
    have hk_mem : k ∈ Submodule.span ℤ (Set.range (fun i : Fin n ↦ K i)) := by
      rw [← SetLike.mem_coe, hK_span]; exact hkU
    rw [Submodule.mem_span_range_iff_exists_fun] at hk_mem; obtain ⟨c, rfl⟩ := hk_mem
    have hz_eq : z = intToEuclid (Matrix.vecMul (∑ i : Fin n, c i • K i) V) := by
      simpa [map_add, projLeft_embedLeft, projLeft_embedRight, add_zero] using
        (congrArg (projLeft m r) hk).symm
    have hvec : Matrix.vecMul (∑ i : Fin n, c i • K i) V = ∑ i : Fin n, c i • ((K * V) i) := by
      ext a; simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        hKV_row, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hz_eq, hvec]; exact intToEuclid_sum_zsmul_mem_span c (fun i ↦ (K * V) i)

/-! ### Decisional HLP, Successive-Minima Gaps, and LLL Gap Ratios -/

/-- Valid YES-instance of the Decisional Hidden Lattice Problem (DHLP): `1 ≤ μ`, `1 ≤ r ≤ m`, a
rank-`r` lattice `M ⊆ ℤ^m`, and existence of a `μ`-small integer lattice `L ⊆ ℤ^m` of rank
`1 ≤ n ≤ m` satisfying `M ⊆ L (mod N)`. Note: as in Definition 21 of the source preprint,
allowing `n = m` makes this predicate hold trivially via `L = ZLattice.stdEuclideanLattice m`
for every valid `(μ, r, N, M)`; the non-trivial regime is `n < m`. -/
def IsDHLPYesInstance {m : ℕ} (μ : ℝ) (r : ℕ) (N : ℤ)
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin m))) : Prop :=
  1 ≤ μ ∧ 1 ≤ r ∧ r ≤ m ∧ M ≤ ZLattice.stdEuclideanLattice m ∧ Module.finrank ℤ M = r ∧
    ∃ (n : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))),
      1 ≤ n ∧ n ≤ m ∧ IsMuSmall μ L ∧ Module.finrank ℤ L = n ∧ SublatticeModN N M L

lemma isDHLPYesInstance_def {m : ℕ} (μ : ℝ) (r : ℕ) (N : ℤ)
    (M : Submodule ℤ (EuclideanSpace ℝ (Fin m))) :
    IsDHLPYesInstance μ r N M = (1 ≤ μ ∧ 1 ≤ r ∧ r ≤ m ∧ M ≤ ZLattice.stdEuclideanLattice m ∧
      Module.finrank ℤ M = r ∧ ∃ (n : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))),
        1 ≤ n ∧ n ≤ m ∧ IsMuSmall μ L ∧ Module.finrank ℤ L = n ∧ SublatticeModN N M L) := by rfl

@[simp, grind =]
lemma isDHLPYesInstance_iff {m : ℕ} {μ : ℝ} {r : ℕ} {N : ℤ}
    {M : Submodule ℤ (EuclideanSpace ℝ (Fin m))} :
    IsDHLPYesInstance μ r N M ↔ 1 ≤ μ ∧ 1 ≤ r ∧ r ≤ m ∧ M ≤ ZLattice.stdEuclideanLattice m ∧
      Module.finrank ℤ M = r ∧ ∃ (n : ℕ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin m))),
        1 ≤ n ∧ n ≤ m ∧ IsMuSmall μ L ∧ Module.finrank ℤ L = n ∧ SublatticeModN N M L := by rfl

private lemma prod_tail_div_head_eq {m s : ℕ} (hs : s ≤ m) (f : Fin m → ℝ)
    (hpos : ∀ i : Fin m, 0 < f i) :
    (∏ k : Fin (m - s), f ⟨s + k.1, by omega⟩) / (∏ k : Fin s, f ⟨k.1, by omega⟩) =
      (∏ k : Fin m, f k) / (∏ k : Fin s, f ⟨k.1, by omega⟩) ^ 2 := by
  have hfull : ∏ k : Fin m, f k =
      (∏ k : Fin s, f ⟨k.1, by omega⟩) * (∏ k : Fin (m - s), f ⟨s + k.1, by omega⟩) := by
    let e : Fin (s + (m - s)) ≃ Fin m := finCongr (Nat.add_sub_of_le hs)
    rw [← Equiv.prod_comp e f, Fin.prod_univ_add]; rfl
  have hhead_pos : 0 < ∏ k : Fin s, f ⟨k.1, by omega⟩ := Finset.prod_pos fun k _ ↦ hpos _
  rw [hfull, sq, div_mul_eq_div_div, mul_div_cancel_left₀ _ hhead_pos.ne']

private lemma prod_minima_le_hermite {m k : ℕ} {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    [DiscreteTopology Λ] (hrank : Module.finrank ℤ Λ = k) :
    ∏ i : Fin (Module.finrank ℤ Λ), ZLattice.sublatticeSuccessiveMin Λ i ≤
      (ZLattice.hermiteConstant k) ^ ((k : ℝ) / 2) * ZLattice.sublatticeCovolume Λ :=
  (ZLattice.prod_sublatticeSuccessiveMin_le_hermiteConstant Λ).trans_eq (by rw [hrank])

private lemma sublatticeVolume_orthoLattice_le_pow {m n : ℕ} {μ : ℝ}
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (hsmall : IsMuSmall μ L)
    (hrank : Module.finrank ℤ L = n) :
    ZLattice.sublatticeCovolume (orthoLattice L) ≤ μ ^ n := by
  obtain ⟨-, hLZ, -, bL, hbL_size⟩ := (isMuSmall_iff_of_finrank_eq hrank).mp hsmall
  exact (sublatticeVolume_orthoLattice_le hLZ).trans
    ((sublatticeVolume_le_basisSize_pow hLZ bL).trans
      (pow_le_pow_left₀ (basisSizeOfBasis_nonneg bL)
        (by simpa [basisSizeOfBasis_def] using hbL_size) n))

/-- Successive-minima gap lemma: for any full-rank integer lattice `Λ ⊆ ℤ^m` and any sublattice
`Λ' ≤ Λ` of rank `m' < m`,
`(∏_{k = m'}^{m-1} λ_k(Λ)) / (∏_{k = 0}^{m'-1} λ_k(Λ)) ≥ γ_{m'}^{-m'} · Vol(Λ) / Vol(Λ')^2`. -/
theorem minima_gap_ratio_ge {m m' : ℕ} {Λ Λ' : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hΛ : Λ ≤ ZLattice.stdEuclideanLattice m) (hrankΛ : Module.finrank ℤ Λ = m)
    (hle : Λ' ≤ Λ) (hrankΛ' : Module.finrank ℤ Λ' = m') (hm'm : m' < m) :
    (ZLattice.hermiteConstant m') ^ (-(m' : ℝ)) *
        (ZLattice.sublatticeCovolume Λ / ZLattice.sublatticeCovolume Λ' ^ 2) ≤
      (∏ k : Fin (m - m'), ZLattice.sublatticeSuccessiveMin Λ ⟨m' + k.1, by omega⟩) /
        (∏ k : Fin m', ZLattice.sublatticeSuccessiveMin Λ ⟨k.1, by omega⟩) := by
  have := discreteTopology_of_le_stdEuclideanLattice hΛ
  have := discreteTopology_of_le_stdEuclideanLattice (hle.trans hΛ)
  set f : Fin m → ℝ := fun i ↦ ZLattice.sublatticeSuccessiveMin Λ ⟨i.1, by omega⟩
  have hf_pos (i : Fin m) : 0 < f i := ZLattice.sublatticeSuccessiveMin_pos Λ _
  have hnum : ZLattice.sublatticeCovolume Λ ≤ ∏ k : Fin m, f k := by
    have h := ZLattice.sublatticeCovolume_le_prod_sublatticeSuccessiveMin Λ
    rwa [← Equiv.prod_comp (finCongr hrankΛ.symm) (ZLattice.sublatticeSuccessiveMin Λ)] at h
  have hden_le_Λ' : ∏ k : Fin m', f ⟨k.1, by omega⟩ ≤
      ∏ i : Fin (Module.finrank ℤ Λ'), ZLattice.sublatticeSuccessiveMin Λ' i := by
    let e' : Fin m' ≃ Fin (Module.finrank ℤ Λ') := finCongr hrankΛ'.symm
    rw [← Equiv.prod_comp e' (ZLattice.sublatticeSuccessiveMin Λ')]
    exact Finset.prod_le_prod₀ (fun k _ ↦ (hf_pos _).le) fun k _ ↦
      ZLattice.sublatticeSuccessiveMin_le_of_le hle (e' k) (by omega)
  have hden_pos : 0 < ∏ k : Fin m', f ⟨k.1, by omega⟩ := Finset.prod_pos fun k _ ↦ hf_pos _
  have hherm_pos : 0 < ZLattice.hermiteConstant m' := ZLattice.hermiteConstant_pos m'
  have hden_sq : (∏ k : Fin m', f ⟨k.1, by omega⟩) ^ 2 ≤
      (ZLattice.hermiteConstant m') ^ (m' : ℝ) * ZLattice.sublatticeCovolume Λ' ^ 2 := by
    have hsq := pow_le_pow_left₀ hden_pos.le (hden_le_Λ'.trans (prod_minima_le_hermite hrankΛ')) 2
    rw [mul_pow, ← Real.rpow_natCast ((ZLattice.hermiteConstant m') ^ ((m' : ℝ) / 2)) 2,
      ← Real.rpow_mul hherm_pos.le] at hsq
    simpa [div_mul_cancel₀] using hsq
  change _ ≤ (∏ k : Fin (m - m'), f ⟨m' + k.1, by omega⟩) / (∏ k : Fin m', f ⟨k.1, by omega⟩)
  rw [prod_tail_div_head_eq hm'm.le f hf_pos, Real.rpow_neg hherm_pos.le,
    show (ZLattice.hermiteConstant m' ^ (m' : ℝ))⁻¹ *
      (ZLattice.sublatticeCovolume Λ / ZLattice.sublatticeCovolume Λ' ^ 2) =
      ZLattice.sublatticeCovolume Λ /
        (ZLattice.hermiteConstant m' ^ (m' : ℝ) * ZLattice.sublatticeCovolume Λ' ^ 2) by ring]
  exact (div_le_div_of_nonneg_left (ZLattice.sublatticeCovolume_pos Λ).le (sq_pos_of_pos hden_pos)
    hden_sq).trans (div_le_div_of_nonneg_right hnum (sq_nonneg _))

/-- Successive-minima gap lower bound for `orthoLatticeModN N M`: if `Vol(M^{⊥_N}) = N^r`
(`N > 0`) and `M ⊆ L (mod N)` for a `μ`-small rank-`n` integer lattice `L ⊆ ℤ^m`, then the
successive-minima gap ratio of `M^{⊥_N}` at index `m - n` is at least
`γ_{m-n}^{-(m-n)} · N^r / μ^{2n}` (valid for all `n ≤ m`, including `n = m`). -/
theorem orthoLatticeModN_minima_gap_ratio_ge {m r n : ℕ} {μ : ℝ} {N : ℤ}
    {M L : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hMZ : M ≤ ZLattice.stdEuclideanLattice m) (hN : 0 < N)
    (hvol : ZLattice.sublatticeCovolume (orthoLatticeModN N M) = (N : ℝ) ^ r)
    (hsmall : IsMuSmall μ L) (hrankL : Module.finrank ℤ L = n) (hsub : SublatticeModN N M L) :
    (ZLattice.hermiteConstant (m - n)) ^ (-((m - n : ℕ) : ℝ)) * ((N : ℝ) ^ r / μ ^ (2 * n)) ≤
      (∏ k : Fin (m - (m - n)), ZLattice.sublatticeSuccessiveMin (orthoLatticeModN N M)
          ⟨(m - n) + k.1, by
            have := hrankL ▸ finrank_le_of_le_stdEuclideanLattice hsmall.le_stdEuclideanLattice
            rw [finrank_orthoLatticeModN hN.ne' M]; omega⟩) /
        (∏ k : Fin (m - n), ZLattice.sublatticeSuccessiveMin (orthoLatticeModN N M)
          ⟨k.1, by
            have := hrankL ▸ finrank_le_of_le_stdEuclideanLattice hsmall.le_stdEuclideanLattice
            rw [finrank_orthoLatticeModN hN.ne' M]; omega⟩) := by
  have hLZ := hsmall.le_stdEuclideanLattice
  have hnm : n ≤ m := hrankL ▸ finrank_le_of_le_stdEuclideanLattice hLZ
  have hrankM : Module.finrank ℤ (orthoLatticeModN N M) = m := finrank_orthoLatticeModN hN.ne' M
  have hn_pos : 0 < n := hrankL ▸ hsmall.finrank_pos
  have hNr_nn : 0 ≤ (N : ℝ) ^ r := pow_nonneg (by positivity) r
  rcases eq_or_lt_of_le hnm with rfl | hlt
  · have hvol_le :=
      ZLattice.sublatticeCovolume_le_prod_sublatticeSuccessiveMin (orthoLatticeModN N M)
    have hsub0 : n - n = 0 := Nat.sub_self n
    have hnum_eq :
        ∏ k : Fin (n - (n - n)), ZLattice.sublatticeSuccessiveMin (orthoLatticeModN N M)
            ⟨(n - n) + k.1, by rw [hrankM]; omega⟩ =
          ∏ i : Fin (Module.finrank ℤ (orthoLatticeModN N M)),
            ZLattice.sublatticeSuccessiveMin (orthoLatticeModN N M) i := by
      let e : Fin (n - (n - n)) ≃ Fin (Module.finrank ℤ (orthoLatticeModN N M)) :=
        finCongr (by rw [hrankM]; omega)
      rw [← Equiv.prod_comp e (ZLattice.sublatticeSuccessiveMin (orthoLatticeModN N M))]
      exact Finset.prod_congr rfl fun k _ ↦ by congr 1; ext; simp [e]
    have hden_eq : ∏ k : Fin (n - n), ZLattice.sublatticeSuccessiveMin (orthoLatticeModN N M)
        ⟨k.1, by rw [hrankM]; omega⟩ = 1 := by
      have : IsEmpty (Fin (n - n)) := by rw [hsub0]; infer_instance
      exact Fintype.prod_empty _
    rw [hnum_eq, hden_eq, div_one, hsub0, Nat.cast_zero, neg_zero, Real.rpow_zero, one_mul]
    exact (div_le_self hNr_nn (one_le_pow₀ hsmall.one_le)).trans (hvol ▸ hvol_le)
  · have hgap := minima_gap_ratio_ge (orthoLatticeModN_le_stdEuclideanLattice N M) hrankM
      (orthoLattice_le_orthoLatticeModN_of_sublatticeModN hMZ hsub)
      (by rw [finrank_orthoLattice hLZ, hrankL]) (by omega)
    have hvol_sq : ZLattice.sublatticeCovolume (orthoLattice L) ^ 2 ≤ μ ^ (2 * n) := by
      have hsq := pow_le_pow_left₀ (ZLattice.sublatticeCovolume_pos (orthoLattice L)).le
        (sublatticeVolume_orthoLattice_le_pow hsmall hrankL) 2
      rwa [← pow_mul, mul_comm n 2] at hsq
    have hdiv_le : (N : ℝ) ^ r / μ ^ (2 * n) ≤
        ZLattice.sublatticeCovolume (orthoLatticeModN N M) /
          ZLattice.sublatticeCovolume (orthoLattice L) ^ 2 := by
      rw [hvol]; exact div_le_div_of_nonneg_left hNr_nn
        (sq_pos_of_pos (ZLattice.sublatticeCovolume_pos (orthoLattice L))) hvol_sq
    exact (mul_le_mul_of_nonneg_left hdiv_le
      (Real.rpow_nonneg (ZLattice.hermiteConstant_nonneg _) _)).trans hgap

/-- Equivalent formulation of the successive-minima gap lower bound phrased in terms of ambient
`ZLattice.covolume (orthoLatticeModN N M) volume = (N : ℝ) ^ r`. -/
theorem orthoLatticeModN_minima_gap_ratio_ge_of_covolume {m r n : ℕ} {μ : ℝ} {N : ℤ}
    {M L : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hMZ : M ≤ ZLattice.stdEuclideanLattice m) (hN : 0 < N)
    (hvol : ZLattice.covolume (orthoLatticeModN N M) volume = (N : ℝ) ^ r)
    (hsmall : IsMuSmall μ L) (hrankL : Module.finrank ℤ L = n) (hsub : SublatticeModN N M L) :
    (ZLattice.hermiteConstant (m - n)) ^ (-((m - n : ℕ) : ℝ)) * ((N : ℝ) ^ r / μ ^ (2 * n)) ≤
      (∏ k : Fin (m - (m - n)), ZLattice.sublatticeSuccessiveMin (orthoLatticeModN N M)
          ⟨(m - n) + k.1, by
            have := hrankL ▸ finrank_le_of_le_stdEuclideanLattice hsmall.le_stdEuclideanLattice
            rw [finrank_orthoLatticeModN hN.ne' M]; omega⟩) /
        (∏ k : Fin (m - n), ZLattice.sublatticeSuccessiveMin (orthoLatticeModN N M)
          ⟨k.1, by
            have := hrankL ▸ finrank_le_of_le_stdEuclideanLattice hsmall.le_stdEuclideanLattice
            rw [finrank_orthoLatticeModN hN.ne' M]; omega⟩) := by
  have := isZLattice_orthoLatticeModN hN.ne' M
  rw [← ZLattice.sublatticeCovolume_eq_covolume] at hvol
  exact orthoLatticeModN_minima_gap_ratio_ge hMZ hN hvol hsmall hrankL hsub

/-- Basis norm gap ratio `g_s(u) = (∏_{k = s}^{m-1} ‖u_k‖) / (∏_{k = 0}^{s-1} ‖u_k‖)`. -/
noncomputable def basisGapRatio {m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin m))
    (s : ℕ) (hs : s ≤ m) : ℝ :=
  (∏ k : Fin (m - s), ‖u ⟨s + k.1, by omega⟩‖) / (∏ k : Fin s, ‖u ⟨k.1, by omega⟩‖)

lemma basisGapRatio_def {m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin m)) (s : ℕ) (hs : s ≤ m) :
    basisGapRatio u s hs =
      (∏ k : Fin (m - s), ‖u ⟨s + k.1, by omega⟩‖) / (∏ k : Fin s, ‖u ⟨k.1, by omega⟩‖) := by rfl

/-- Anti-monotonicity of basis gap ratios: for any nonzero integer vectors `u k ∈ ℤ^m \ {0}`,
`basisGapRatio u (s + 1) hs ≤ basisGapRatio u s (Nat.le_of_succ_le hs)`. -/
theorem basisGapRatio_antitone_succ {m : ℕ} (u : Fin m → EuclideanSpace ℝ (Fin m))
    (huZ : ∀ k, u k ∈ ZLattice.stdEuclideanLattice m) (hu0 : ∀ k, u k ≠ 0)
    (s : ℕ) (hs : s + 1 ≤ m) :
    basisGapRatio u (s + 1) hs ≤ basisGapRatio u s (Nat.le_of_succ_le hs) := by
  have hnorm1 (k : Fin m) : (1 : ℝ) ≤ ‖u k‖ :=
    one_le_norm_of_mem_stdEuclideanLattice (huZ k) (hu0 k)
  have hpos (k : Fin m) : 0 < ‖u k‖ := lt_of_lt_of_le zero_lt_one (hnorm1 k)
  rw [basisGapRatio_def, basisGapRatio_def, prod_tail_div_head_eq hs (fun k ↦ ‖u k‖) hpos,
    prod_tail_div_head_eq (Nat.le_of_succ_le hs) (fun k ↦ ‖u k‖) hpos]
  have hhead_pos : 0 < ∏ k : Fin s, ‖u ⟨k.1, by omega⟩‖ := Finset.prod_pos fun k _ ↦ hpos _
  have hhead_le : ∏ k : Fin s, ‖u ⟨k.1, by omega⟩‖ ≤ ∏ k : Fin (s + 1), ‖u ⟨k.1, by omega⟩‖ := by
    rw [Fin.prod_univ_castSucc]; exact le_mul_of_one_le_right hhead_pos.le (hnorm1 ⟨s, hs⟩)
  exact div_le_div_of_nonneg_left (Finset.prod_nonneg fun k _ ↦ (hpos k).le)
    (sq_pos_of_pos hhead_pos) (pow_le_pow_left₀ hhead_pos.le hhead_le 2)

/-- LLL-approximated DHLP necessary condition: for any `δ`-Lovász-reduced basis `u` of `M^{⊥_N}`
(`1/4 < δ ≤ 1`, `c = (δ - 1/4)⁻¹`) with `N > 0`, `Vol(M^{⊥_N}) = N^r`, and
`IsHLPInstance μ r n N L M` (`n < m`),
`g_{m-n}(u) ≥ c^{-(m-1)(m-n)} · γ_{m-n}^{-(m-n)} · N^r / μ^{2n}`. -/
theorem basisGapRatio_lll_ge_of_isHLPInstance {m r n : ℕ} {μ δ : ℝ} {N : ℤ}
    {L M : Submodule ℤ (EuclideanSpace ℝ (Fin m))}
    (hI : IsHLPInstance μ r n N L M) (hnm : n < m) (hN : 0 < N)
    (hvol : ZLattice.sublatticeCovolume (orthoLatticeModN N M) = (N : ℝ) ^ r)
    (u : Module.Basis (Fin m) ℤ (orthoLatticeModN N M))
    (hred : ZLattice.IsLovaszReduced δ (fun k ↦ (u k : EuclideanSpace ℝ (Fin m))))
    (hδ : 1 / 4 < δ) (hδ1 : δ ≤ 1) :
    ((δ - 1 / 4)⁻¹) ^ (-(((m - 1) * (m - n) : ℕ) : ℝ)) *
        (ZLattice.hermiteConstant (m - n)) ^ (-((m - n : ℕ) : ℝ)) *
        ((N : ℝ) ^ r / μ ^ (2 * n)) ≤
      basisGapRatio (fun k ↦ (u k : EuclideanSpace ℝ (Fin m))) (m - n) (Nat.sub_le m n) := by
  obtain ⟨-, -, -, -, hsmall, hrankL, hMZ, -, hsub⟩ := isHLPInstance_iff.mp hI
  set c : ℝ := (δ - 1 / 4)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by linarith)
  set f : Fin m → ℝ := fun k ↦ ‖(u k : EuclideanSpace ℝ (Fin m))‖
  have hf_pos (k : Fin m) : 0 < f k := norm_pos_iff.mpr fun h0 ↦ u.ne_zero k (Subtype.ext h0)
  rw [basisGapRatio_def, prod_tail_div_head_eq (Nat.sub_le m n) f hf_pos]
  have hnum : (N : ℝ) ^ r ≤ ∏ k : Fin m, f k :=
    hvol ▸ ZLattice.sublatticeCovolume_le_prod_norm (orthoLatticeModN N M) u
  have hle_orth := orthoLattice_le_orthoLatticeModN_of_sublatticeModN hMZ hsub
  have hrank_orth : Module.finrank ℤ (orthoLattice L) = m - n := by
    rw [finrank_orthoLattice hsmall.le_stdEuclideanLattice, hrankL]
  have hrankM : Module.finrank ℤ (orthoLatticeModN N M) = m := finrank_orthoLatticeModN hN.ne' M
  have hhead_le : ∏ k : Fin (m - n), f ⟨k.1, by omega⟩ ≤
      c ^ (((m - 1 : ℕ) : ℝ) / 2 * (m - n : ℕ)) *
        ∏ k : Fin (m - n), ZLattice.sublatticeSuccessiveMin (orthoLattice L)
          ⟨k.1, by rw [hrank_orth]; exact k.2⟩ := by
    calc ∏ k : Fin (m - n), f ⟨k.1, by omega⟩
        ≤ ∏ k : Fin (m - n), (c ^ (((m - 1 : ℕ) : ℝ) / 2) *
            ZLattice.sublatticeSuccessiveMin (orthoLattice L)
              ⟨k.1, by rw [hrank_orth]; exact k.2⟩) :=
          Finset.prod_le_prod₀ (fun k _ ↦ (hf_pos _).le) fun k _ ↦
            (norm_le_rpow_mul_sublatticeSuccessiveMin_of_isLovaszReduced
              (orthoLatticeModN N M) u hred hδ hδ1 (le_refl (⟨k.1, by omega⟩ : Fin m))).trans
              (mul_le_mul_of_nonneg_left
                (ZLattice.sublatticeSuccessiveMin_le_of_le hle_orth
                  ⟨k.1, by rw [hrank_orth]; exact k.2⟩ (by rw [hrankM]; omega))
                (Real.rpow_nonneg hc_pos.le _))
      _ = c ^ (((m - 1 : ℕ) : ℝ) / 2 * (m - n : ℕ)) *
            ∏ k : Fin (m - n), ZLattice.sublatticeSuccessiveMin (orthoLattice L)
              ⟨k.1, by rw [hrank_orth]; exact k.2⟩ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← Real.rpow_natCast (c ^ (((m - 1 : ℕ) : ℝ) / 2)) (m - n), ← Real.rpow_mul hc_pos.le]
  have hmink : ∏ k : Fin (m - n), ZLattice.sublatticeSuccessiveMin (orthoLattice L)
      ⟨k.1, by rw [hrank_orth]; exact k.2⟩ ≤
      (ZLattice.hermiteConstant (m - n)) ^ (((m - n : ℕ) : ℝ) / 2) * μ ^ n := by
    have hpeq : ∏ k : Fin (m - n), ZLattice.sublatticeSuccessiveMin (orthoLattice L)
          ⟨k.1, by rw [hrank_orth]; exact k.2⟩ =
        ∏ i : Fin (Module.finrank ℤ (orthoLattice L)),
          ZLattice.sublatticeSuccessiveMin (orthoLattice L) i :=
      Equiv.prod_comp (finCongr hrank_orth.symm)
        (ZLattice.sublatticeSuccessiveMin (orthoLattice L))
    rw [hpeq]
    exact (prod_minima_le_hermite hrank_orth).trans
      (mul_le_mul_of_nonneg_left (sublatticeVolume_orthoLattice_le_pow hsmall hrankL)
        (Real.rpow_nonneg (ZLattice.hermiteConstant_nonneg _) _))
  have hhead_pos : 0 < ∏ k : Fin (m - n), f ⟨k.1, by omega⟩ := Finset.prod_pos fun k _ ↦ hf_pos _
  have hherm_pos : 0 < ZLattice.hermiteConstant (m - n) := ZLattice.hermiteConstant_pos (m - n)
  have hhead_sq : (∏ k : Fin (m - n), f ⟨k.1, by omega⟩) ^ 2 ≤
      c ^ (((m - 1) * (m - n) : ℕ) : ℝ) *
        (ZLattice.hermiteConstant (m - n)) ^ ((m - n : ℕ) : ℝ) * μ ^ (2 * n) := by
    have hsq := pow_le_pow_left₀ hhead_pos.le
      (hhead_le.trans (mul_le_mul_of_nonneg_left hmink (Real.rpow_nonneg hc_pos.le _))) 2
    have hc_sq : (c ^ (((m - 1 : ℕ) : ℝ) / 2 * (m - n : ℕ))) ^ 2 =
        c ^ (((m - 1) * (m - n) : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast (c ^ _) 2, ← Real.rpow_mul hc_pos.le, Nat.cast_mul]; congr 1; ring
    have hg_sq : ((ZLattice.hermiteConstant (m - n)) ^ (((m - n : ℕ) : ℝ) / 2)) ^ 2 =
        (ZLattice.hermiteConstant (m - n)) ^ ((m - n : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast ((ZLattice.hermiteConstant (m - n)) ^ _) 2,
        ← Real.rpow_mul hherm_pos.le]; congr 1; ring
    calc (∏ k : Fin (m - n), f ⟨k.1, by omega⟩) ^ 2
        ≤ (c ^ (((m - 1 : ℕ) : ℝ) / 2 * (m - n : ℕ))) ^ 2 *
            (((ZLattice.hermiteConstant (m - n)) ^ (((m - n : ℕ) : ℝ) / 2)) ^ 2 *
              (μ ^ n) ^ 2) := by simpa only [mul_pow] using hsq
      _ = _ := by rw [hc_sq, hg_sq, ← pow_mul, mul_comm n 2]; ring
  rw [Real.rpow_neg hc_pos.le, Real.rpow_neg hherm_pos.le,
    show (c ^ (((m - 1) * (m - n) : ℕ) : ℝ))⁻¹ *
      (ZLattice.hermiteConstant (m - n) ^ ((m - n : ℕ) : ℝ))⁻¹ * ((N : ℝ) ^ r / μ ^ (2 * n)) =
      (N : ℝ) ^ r / (c ^ (((m - 1) * (m - n) : ℕ) : ℝ) *
        ZLattice.hermiteConstant (m - n) ^ ((m - n : ℕ) : ℝ) * μ ^ (2 * n)) by ring]
  exact (div_le_div_of_nonneg_left (pow_nonneg (by positivity) r)
    (sq_pos_of_pos hhead_pos) hhead_sq).trans (div_le_div_of_nonneg_right hnum (sq_nonneg _))

/-! ### CRT-Approximate Common Divisor Problem and HLP Reduction -/

/-- A natural number `p` is an `η`-bit prime if `Nat.Prime p` and `2 ^ (η - 1) ≤ p < 2 ^ η`. -/
def IsEtaBitPrime (η p : ℕ) : Prop := Nat.Prime p ∧ 2 ^ (η - 1) ≤ p ∧ p < 2 ^ η

lemma isEtaBitPrime_def (η p : ℕ) :
    IsEtaBitPrime η p = (Nat.Prime p ∧ 2 ^ (η - 1) ≤ p ∧ p < 2 ^ η) := by rfl

@[simp, grind =] lemma isEtaBitPrime_iff {η p : ℕ} :
    IsEtaBitPrime η p ↔ Nat.Prime p ∧ 2 ^ (η - 1) ≤ p ∧ p < 2 ^ η := by rfl

/-- Valid CRT-Approximate Common Divisor (CRT-ACD) instance: `1 ≤ n, η, ρ`, `n` distinct `η`-bit
primes `p` with product `N`, and a nonempty finite sample set `S ⊆ [0, N)` whose residues modulo
each `p i` have absolute value at most `2 ^ ρ`. -/
def IsCRTACDInstance (n η ρ N : ℕ) (p : Fin n → ℕ) (S : Finset ℤ) : Prop :=
  1 ≤ n ∧ 1 ≤ η ∧ 1 ≤ ρ ∧ Function.Injective p ∧ (∀ i, IsEtaBitPrime η (p i)) ∧
    N = (∏ i : Fin n, p i) ∧ S.Nonempty ∧ (∀ x ∈ S, 0 ≤ x ∧ x < (N : ℤ)) ∧
    ∀ x ∈ S, ∀ i : Fin n, ∃ r_i : ℤ, x ≡ r_i [ZMOD (p i : ℤ)] ∧ |r_i| ≤ (2 : ℤ) ^ ρ

lemma isCRTACDInstance_def (n η ρ N : ℕ) (p : Fin n → ℕ) (S : Finset ℤ) :
    IsCRTACDInstance n η ρ N p S =
      (1 ≤ n ∧ 1 ≤ η ∧ 1 ≤ ρ ∧ Function.Injective p ∧ (∀ i, IsEtaBitPrime η (p i)) ∧
        N = (∏ i : Fin n, p i) ∧ S.Nonempty ∧ (∀ x ∈ S, 0 ≤ x ∧ x < (N : ℤ)) ∧
        ∀ x ∈ S, ∀ i : Fin n, ∃ r_i : ℤ, x ≡ r_i [ZMOD (p i : ℤ)] ∧ |r_i| ≤ (2 : ℤ) ^ ρ) := by rfl

@[simp, grind =] lemma isCRTACDInstance_iff {n η ρ N : ℕ} {p : Fin n → ℕ} {S : Finset ℤ} :
    IsCRTACDInstance n η ρ N p S ↔
      1 ≤ n ∧ 1 ≤ η ∧ 1 ≤ ρ ∧ Function.Injective p ∧ (∀ i, IsEtaBitPrime η (p i)) ∧
        N = (∏ i : Fin n, p i) ∧ S.Nonempty ∧ (∀ x ∈ S, 0 ≤ x ∧ x < (N : ℤ)) ∧
        ∀ x ∈ S, ∀ i : Fin n, ∃ r_i : ℤ, x ≡ r_i [ZMOD (p i : ℤ)] ∧ |r_i| ≤ (2 : ℤ) ^ ρ := by rfl

/-- A finite set `P : Finset ℕ` solves a CRT-ACD instance `(N, p)` if `P` is the exact set of
prime factors `{p 0, ..., p (n - 1)}` whose product equals `N`. -/
def IsCRTACDSolution {n : ℕ} (N : ℕ) (p : Fin n → ℕ) (P : Finset ℕ) : Prop :=
  (∀ q ∈ P, Nat.Prime q) ∧ (∏ q ∈ P, q) = N ∧ P = Finset.univ.image p

lemma isCRTACDSolution_def {n : ℕ} (N : ℕ) (p : Fin n → ℕ) (P : Finset ℕ) :
    IsCRTACDSolution N p P =
      ((∀ q ∈ P, Nat.Prime q) ∧ (∏ q ∈ P, q) = N ∧ P = Finset.univ.image p) := by rfl

@[simp, grind =] lemma isCRTACDSolution_iff {n : ℕ} {N : ℕ} {p : Fin n → ℕ} {P : Finset ℕ} :
    IsCRTACDSolution N p P ↔
      (∀ q ∈ P, Nat.Prime q) ∧ (∏ q ∈ P, q) = N ∧ P = Finset.univ.image p := by rfl

/-- Public CRT-ACD vector `b = (x, y • x) ∈ ℤ^{2n}`. -/
def crtPublicVec {n : ℕ} (x : Fin n → ℤ) (y : ℤ) : Fin (2 * n) → ℤ :=
  fun k ↦ Fin.addCases x (fun j ↦ y * x j) (Fin.cast (two_mul n) k)

lemma crtPublicVec_def {n : ℕ} (x : Fin n → ℤ) (y : ℤ) :
    crtPublicVec x y = fun k ↦ Fin.addCases x (fun j ↦ y * x j) (Fin.cast (two_mul n) k) := by rfl

@[simp, grind =] lemma crtPublicVec_left {n : ℕ} (x : Fin n → ℤ) (y : ℤ) (j : Fin n) :
    crtPublicVec x y (Fin.cast (two_mul n).symm (Fin.castAdd n j)) = x j := by
  rw [crtPublicVec_def]; dsimp only
  rw [show Fin.cast (two_mul n) (Fin.cast (two_mul n).symm (Fin.castAdd n j)) =
    Fin.castAdd n j from Fin.ext rfl, Fin.addCases_left]

@[simp, grind =] lemma crtPublicVec_right {n : ℕ} (x : Fin n → ℤ) (y : ℤ) (j : Fin n) :
    crtPublicVec x y (Fin.cast (two_mul n).symm (j.addNat n)) = y * x j := by
  rw [crtPublicVec_def]; dsimp only
  rw [show Fin.cast (two_mul n) (Fin.cast (two_mul n).symm (j.addNat n)) =
    Fin.natAdd n j from Fin.ext (Nat.add_comm j.1 n), Fin.addCases_right]

/-- Secret CRT-ACD hidden lattice basis vector `(x^{(i)}, y^{(i)} • x^{(i)}) ∈ ℤ^{2n}`. -/
def crtHiddenBasisVec {n : ℕ} (xRes : Fin n → Fin n → ℤ) (yRes : Fin n → ℤ) (i : Fin n) :
    Fin (2 * n) → ℤ := crtPublicVec (xRes i) (yRes i)

lemma crtHiddenBasisVec_def {n : ℕ} (xRes : Fin n → Fin n → ℤ) (yRes : Fin n → ℤ) (i : Fin n) :
    crtHiddenBasisVec xRes yRes i = crtPublicVec (xRes i) (yRes i) := by rfl

@[simp, grind =] lemma crtHiddenBasisVec_left {n : ℕ} (xRes : Fin n → Fin n → ℤ)
    (yRes : Fin n → ℤ) (i j : Fin n) :
    crtHiddenBasisVec xRes yRes i (Fin.cast (two_mul n).symm (Fin.castAdd n j)) = xRes i j := by
  rw [crtHiddenBasisVec_def, crtPublicVec_left]

@[simp, grind =] lemma crtHiddenBasisVec_right {n : ℕ} (xRes : Fin n → Fin n → ℤ)
    (yRes : Fin n → ℤ) (i j : Fin n) :
    crtHiddenBasisVec xRes yRes i (Fin.cast (two_mul n).symm (j.addNat n)) =
      yRes i * xRes i j := by rw [crtHiddenBasisVec_def, crtPublicVec_right]

private theorem exists_crt_idempotents {n : ℕ} (p : Fin n → ℕ)
    (hcop : Pairwise fun i j ↦ Nat.Coprime (p i) (p j)) :
    ∃ c : Fin n → ℤ, ∀ i j : Fin n, c i ≡ (if i = j then 1 else 0) [ZMOD (p j : ℤ)] := by
  let M : Fin n → ℕ := fun i ↦ ∏ j ∈ Finset.univ.erase i, p j
  have hcopM (i : Fin n) : Nat.Coprime (p i) (M i) :=
    Nat.coprime_prod_right_iff.mpr fun j hj ↦ hcop (Finset.ne_of_mem_erase hj).symm
  let c : Fin n → ℤ := fun i ↦ (M i : ℤ) * (Nat.gcdB (p i) (M i))
  refine ⟨c, fun i j ↦ ?_⟩
  split_ifs with hij
  · subst hij; rw [Int.modEq_iff_dvd]
    have hbez := Nat.gcd_eq_gcd_ab (p i) (M i)
    rw [(hcopM i).gcd_eq_one, Nat.cast_one] at hbez
    exact ⟨Nat.gcdA (p i) (M i), by dsimp only [c]; linarith⟩
  · rw [Int.modEq_iff_dvd, zero_sub]
    obtain ⟨q, hq⟩ : p j ∣ M i :=
      Finset.dvd_prod_of_mem p (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
    exact ⟨-(q * Nat.gcdB (p i) (M i)), by dsimp only [c]; rw [hq, Nat.cast_mul]; ring⟩

private lemma modEq_sum_finset {ι : Type*} (s : Finset ι) {N : ℤ} (f g : ι → ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD N]) : (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD N] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- CRT-ACD modular linear combination: for pairwise coprime moduli `p : Fin n → ℕ`,
`b = (x, y • x)` is congruent modulo `∏ p i` to a `ℤ`-linear combination `∑ c i * b^{(i)}`. -/
theorem crt_exists_coeffs_modEq {n : ℕ} (p : Fin n → ℕ)
    (hcop : Pairwise fun i j ↦ Nat.Coprime (p i) (p j))
    (x : Fin n → ℤ) (y : ℤ) (xRes : Fin n → Fin n → ℤ) (yRes : Fin n → ℤ)
    (hx : ∀ i j, x j ≡ xRes i j [ZMOD (p i : ℤ)]) (hy : ∀ i, y ≡ yRes i [ZMOD (p i : ℤ)]) :
    ∃ c : Fin n → ℤ, ∀ k : Fin (2 * n),
      crtPublicVec x y k ≡
        (∑ i : Fin n, c i * crtHiddenBasisVec xRes yRes i k) [ZMOD (∏ i : Fin n, (p i : ℤ))] := by
  obtain ⟨c, hc⟩ := exists_crt_idempotents p hcop
  refine ⟨c, fun k ↦ ?_⟩; rw [Int.modEq_iff_dvd]
  have hcopZ : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
      (IsCoprime on fun i : Fin n ↦ (p i : ℤ)) := fun i _ j _ hij ↦ (hcop hij).isCoprime
  refine Finset.prod_dvd_of_coprime hcopZ fun j _ ↦ ?_; rw [← Int.modEq_iff_dvd]
  have hb_mod : crtPublicVec x y k ≡ crtHiddenBasisVec xRes yRes j k [ZMOD (p j : ℤ)] := by
    rw [show k = Fin.cast (two_mul n).symm (Fin.cast (two_mul n) k) from Fin.ext rfl]
    refine Fin.addCases (fun a ↦ by simp [hx j a]) (fun a ↦ by simpa using (hy j).mul (hx j a))
      (Fin.cast (two_mul n) k)
  have hsum_mod : (∑ i : Fin n, c i * crtHiddenBasisVec xRes yRes i k) ≡
      crtHiddenBasisVec xRes yRes j k [ZMOD (p j : ℤ)] := by
    have hterm (i : Fin n) : c i * crtHiddenBasisVec xRes yRes i k ≡
        (if i = j then crtHiddenBasisVec xRes yRes j k else 0) [ZMOD (p j : ℤ)] := by
      by_cases hij : i = j
      · subst hij; simpa using (hc i i).mul_right (crtHiddenBasisVec xRes yRes i k)
      · simpa [hij] using (hc i j).mul_right (crtHiddenBasisVec xRes yRes i k)
    simpa [Finset.sum_ite_eq'] using modEq_sum_finset Finset.univ _ _ fun i _ ↦ hterm i
  exact hb_mod.trans hsum_mod.symm

/-- CRT-ACD modular lattice membership: `intToEuclid (crtPublicVec x y)` lies modulo `∏ p i` in
`span_ℤ {intToEuclid (crtHiddenBasisVec xRes yRes i)}`. -/
theorem crt_memModN {n : ℕ} (p : Fin n → ℕ)
    (hcop : Pairwise fun i j ↦ Nat.Coprime (p i) (p j))
    (x : Fin n → ℤ) (y : ℤ) (xRes : Fin n → Fin n → ℤ) (yRes : Fin n → ℤ)
    (hx : ∀ i j, x j ≡ xRes i j [ZMOD (p i : ℤ)]) (hy : ∀ i, y ≡ yRes i [ZMOD (p i : ℤ)]) :
    MemModN (∏ i : Fin n, (p i : ℤ)) (intToEuclid (crtPublicVec x y))
      (Submodule.span ℤ
        (Set.range (fun i : Fin n ↦ intToEuclid (crtHiddenBasisVec xRes yRes i)))) := by
  obtain ⟨c, hc⟩ := crt_exists_coeffs_modEq p hcop x y xRes yRes hx hy
  exact memModN_intToEuclid_of_modEq (intToEuclid_sum_zsmul_mem_span c _) fun k ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc k

/-- Linear independence of the CRT hidden basis vectors `b^{(i)}` follows from linear
independence of the residue vectors `x^{(i)}`. -/
theorem linearIndependent_crtHiddenBasisVec {n : ℕ} (xRes : Fin n → Fin n → ℤ) (yRes : Fin n → ℤ)
    (hli : LinearIndependent ℝ (fun i : Fin n ↦ intToEuclid (xRes i))) :
    LinearIndependent ℝ (fun i : Fin n ↦ intToEuclid (crtHiddenBasisVec xRes yRes i)) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢; intro g hg; refine hli g ?_; ext j
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin (2 * n)) ↦
    v (Fin.cast (two_mul n).symm (Fin.castAdd n j))) hg
  simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, intToEuclid_apply,
    crtHiddenBasisVec_left] using hj

/-- Basis-size bound for the CRT-ACD hidden lattice: when `|xRes i j| ≤ 2^ρ` and `|yRes i| ≤ 2^ρ`,
`basisSize (fun i ↦ intToEuclid (crtHiddenBasisVec xRes yRes i)) ≤ √(2n) · 2^{2ρ}`. -/
theorem basisSize_crtHiddenBasisVec_le {n ρ : ℕ} (xRes : Fin n → Fin n → ℤ) (yRes : Fin n → ℤ)
    (hx_bd : ∀ i j, |xRes i j| ≤ (2 : ℤ) ^ ρ) (hy_bd : ∀ i, |yRes i| ≤ (2 : ℤ) ^ ρ) :
    basisSize (fun i : Fin n ↦ intToEuclid (crtHiddenBasisVec xRes yRes i)) ≤
      Real.sqrt (2 * n) * (2 : ℝ) ^ (2 * ρ) := by
  refine basisSize_le_of_norm_le (by positivity) fun i ↦ ?_
  have hsq : ‖intToEuclid (crtHiddenBasisVec xRes yRes i)‖ ^ 2 ≤
      (2 * (n : ℝ)) * ((2 : ℝ) ^ (2 * ρ)) ^ 2 := by
    rw [norm_sq_intToEuclid]
    let e : Fin (n + n) ≃ Fin (2 * n) := finCongr (two_mul n).symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    have hleft_pt (j : Fin n) :
        (crtHiddenBasisVec xRes yRes i (e (Fin.castAdd n j)) : ℝ) ^ 2 ≤
          ((2 : ℝ) ^ (2 * ρ)) ^ 2 := by
      rw [show crtHiddenBasisVec xRes yRes i (e (Fin.castAdd n j)) = xRes i j from
        crtHiddenBasisVec_left xRes yRes i j, ← sq_abs]
      have h1 : |(xRes i j : ℝ)| ≤ (2 : ℝ) ^ ρ := by exact_mod_cast hx_bd i j
      exact pow_le_pow_left₀ (abs_nonneg _)
        (h1.trans (pow_le_pow_right₀ (by norm_num) (by omega))) 2
    have hright_pt (j : Fin n) :
        (crtHiddenBasisVec xRes yRes i (e (Fin.natAdd n j)) : ℝ) ^ 2 ≤
          ((2 : ℝ) ^ (2 * ρ)) ^ 2 := by
      rw [show crtHiddenBasisVec xRes yRes i (e (Fin.natAdd n j)) = yRes i * xRes i j by simp [e],
        Int.cast_mul, ← sq_abs]
      have h1 : |(xRes i j : ℝ)| ≤ (2 : ℝ) ^ ρ := by exact_mod_cast hx_bd i j
      have h2 : |(yRes i : ℝ)| ≤ (2 : ℝ) ^ ρ := by exact_mod_cast hy_bd i
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        rw [abs_mul, two_mul, pow_add]; exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)) 2
    have hleft : ∑ j : Fin n, (crtHiddenBasisVec xRes yRes i (e (Fin.castAdd n j)) : ℝ) ^ 2 ≤
        (n : ℝ) * ((2 : ℝ) ^ (2 * ρ)) ^ 2 :=
      (Finset.sum_le_sum fun j _ ↦ hleft_pt j).trans_eq (by simp)
    have hright : ∑ j : Fin n, (crtHiddenBasisVec xRes yRes i (e (Fin.natAdd n j)) : ℝ) ^ 2 ≤
        (n : ℝ) * ((2 : ℝ) ^ (2 * ρ)) ^ 2 :=
      (Finset.sum_le_sum fun j _ ↦ hright_pt j).trans_eq (by simp)
    linarith
  have hrhs_sq : (Real.sqrt (2 * n) * (2 : ℝ) ^ (2 * ρ)) ^ 2 =
      (2 * (n : ℝ)) * ((2 : ℝ) ^ (2 * ρ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [← hrhs_sq] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- CRT-ACD to HLP reduction: pairwise coprime moduli `p : Fin n → ℕ` (`1 ≤ n`), bounded residues
`xRes, yRes` with `ℝ`-linearly independent `xRes`, and nonzero `crtPublicVec x y` yield a rank-`1`
HLP instance with hidden rank-`n` lattice of size at most `√(2n) · 2^{2ρ}`. -/
theorem crt_isHLPInstance {n ρ : ℕ} (hn : 1 ≤ n) (p : Fin n → ℕ)
    (hcop : Pairwise fun i j ↦ Nat.Coprime (p i) (p j))
    (x : Fin n → ℤ) (y : ℤ) (xRes : Fin n → Fin n → ℤ) (yRes : Fin n → ℤ)
    (hx : ∀ i j, x j ≡ xRes i j [ZMOD (p i : ℤ)]) (hy : ∀ i, y ≡ yRes i [ZMOD (p i : ℤ)])
    (hx_bd : ∀ i j, |xRes i j| ≤ (2 : ℤ) ^ ρ) (hy_bd : ∀ i, |yRes i| ≤ (2 : ℤ) ^ ρ)
    (hli : LinearIndependent ℝ (fun i : Fin n ↦ intToEuclid (xRes i)))
    (hb0 : intToEuclid (crtPublicVec x y) ≠ 0) :
    IsHLPInstance (Real.sqrt (2 * n) * (2 : ℝ) ^ (2 * ρ)) 1 n (∏ i : Fin n, (p i : ℤ))
      (Submodule.span ℤ (Set.range (fun i : Fin n ↦ intToEuclid (crtHiddenBasisVec xRes yRes i))))
      (Submodule.span ℤ {intToEuclid (crtPublicVec x y)}) := by
  set L := Submodule.span ℤ
    (Set.range (fun i : Fin n ↦ intToEuclid (crtHiddenBasisVec xRes yRes i)))
  have hliZ : LinearIndependent ℤ (fun i : Fin n ↦ intToEuclid (crtHiddenBasisVec xRes yRes i)) :=
    linearIndependent_int_of_real (linearIndependent_crtHiddenBasisVec xRes yRes hli)
  let bL : Module.Basis (Fin n) ℤ L := Module.Basis.span hliZ
  have h1μ : (1 : ℝ) ≤ Real.sqrt (2 * n) * (2 : ℝ) ^ (2 * ρ) :=
    one_le_mul_of_one_le_of_one_le
      (Real.one_le_sqrt.mpr (by have := Nat.one_le_cast (α := ℝ).mpr hn; linarith))
      (one_le_pow₀ (by norm_num))
  have hL_small : IsMuSmall (Real.sqrt (2 * n) * (2 : ℝ) ^ (2 * ρ)) L := by
    refine isMuSmall_iff.mpr ⟨h1μ,
      span_range_le_std fun _ ↦ intToEuclid_mem_stdEuclideanLattice _, n, bL, hn, ?_⟩
    rw [show (fun i : Fin n ↦ (bL i : EuclideanSpace ℝ (Fin (2 * n)))) =
        fun i : Fin n ↦ intToEuclid (crtHiddenBasisVec xRes yRes i) from
      funext fun i ↦ basis_span_coe hliZ i]
    exact basisSize_crtHiddenBasisVec_le xRes yRes hx_bd hy_bd
  exact isHLPInstance_rank_one_of_small hn (by omega) hL_small (finrank_span_range_of_li hliZ) hb0
    (crt_memModN p hcop x y xRes yRes hx hy)

/-! ### Hidden Subset Sum Problem (HSSP) and Coordinate Projections -/

/-- A vector `x : Fin m → ℤ` is binary if every coordinate lies in `{0, 1}`. -/
def IsBinaryIntVec {m : ℕ} (x : Fin m → ℤ) : Prop := ∀ j : Fin m, x j = 0 ∨ x j = 1

lemma isBinaryIntVec_def {m : ℕ} (x : Fin m → ℤ) :
    IsBinaryIntVec x = (∀ j : Fin m, x j = 0 ∨ x j = 1) := by rfl

@[simp, grind =] lemma isBinaryIntVec_iff {m : ℕ} {x : Fin m → ℤ} :
    IsBinaryIntVec x ↔ ∀ j : Fin m, x j = 0 ∨ x j = 1 := by rfl

/-- Valid Hidden Subset Sum Problem (HSSP) instance: `1 ≤ n ≤ m`, `2 ≤ N`, and `v : Fin m → ℤ`
congruent modulo `N` to a `ℤ`-linear combination of `n` binary vectors in `{0, 1}^m`. -/
def IsHSSPInstance {m n : ℕ} (N : ℤ) (v : Fin m → ℤ) : Prop :=
  1 ≤ n ∧ n ≤ m ∧ 2 ≤ N ∧ ∃ (x : Fin n → Fin m → ℤ) (α : Fin n → ℤ),
    (∀ i, IsBinaryIntVec (x i)) ∧ ∀ j : Fin m, v j ≡ (∑ i : Fin n, α i * x i j) [ZMOD N]

lemma isHSSPInstance_def {m n : ℕ} (N : ℤ) (v : Fin m → ℤ) :
    IsHSSPInstance (n := n) N v = (1 ≤ n ∧ n ≤ m ∧ 2 ≤ N ∧
      ∃ (x : Fin n → Fin m → ℤ) (α : Fin n → ℤ),
        (∀ i, IsBinaryIntVec (x i)) ∧
          ∀ j : Fin m, v j ≡ (∑ i : Fin n, α i * x i j) [ZMOD N]) := by rfl

@[simp, grind =] lemma isHSSPInstance_iff {m n : ℕ} {N : ℤ} {v : Fin m → ℤ} :
    IsHSSPInstance (n := n) N v ↔ 1 ≤ n ∧ n ≤ m ∧ 2 ≤ N ∧
      ∃ (x : Fin n → Fin m → ℤ) (α : Fin n → ℤ),
        (∀ i, IsBinaryIntVec (x i)) ∧
          ∀ j : Fin m, v j ≡ (∑ i : Fin n, α i * x i j) [ZMOD N] := by rfl

/-- A pair `(x, α)` solves an HSSP instance `(N, v)` if each `x i` is binary and
`v j ≡ ∑ i, α i * x i j [ZMOD N]` for all `j`. -/
def IsHSSPSolution {m n : ℕ} (N : ℤ) (v : Fin m → ℤ)
    (x : Fin n → Fin m → ℤ) (α : Fin n → ℤ) : Prop :=
  (∀ i, IsBinaryIntVec (x i)) ∧ ∀ j : Fin m, v j ≡ (∑ i : Fin n, α i * x i j) [ZMOD N]

lemma isHSSPSolution_def {m n : ℕ} (N : ℤ) (v : Fin m → ℤ)
    (x : Fin n → Fin m → ℤ) (α : Fin n → ℤ) :
    IsHSSPSolution N v x α = ((∀ i, IsBinaryIntVec (x i)) ∧
      ∀ j : Fin m, v j ≡ (∑ i : Fin n, α i * x i j) [ZMOD N]) := by rfl

@[simp, grind =] lemma isHSSPSolution_iff {m n : ℕ} {N : ℤ} {v : Fin m → ℤ}
    {x : Fin n → Fin m → ℤ} {α : Fin n → ℤ} :
    IsHSSPSolution N v x α ↔ (∀ i, IsBinaryIntVec (x i)) ∧
      ∀ j : Fin m, v j ≡ (∑ i : Fin n, α i * x i j) [ZMOD N] := by rfl

/-- Nguyen–Stern HSSP-to-HLP reduction: `ℤ`-linearly independent binary vectors `x : Fin n → ℤ^m`
(`1 ≤ n ≤ m`) and nonzero `v ≡ ∑ α_i x_i (mod N)` form a rank-`1` HLP instance with `√m`-small
hidden lattice `span_ℤ {intToEuclid (x i)}`. -/
theorem hssp_isHLPInstance {m n : ℕ} {N : ℤ} {v : Fin m → ℤ}
    {x : Fin n → Fin m → ℤ} {α : Fin n → ℤ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (hbin : ∀ i, IsBinaryIntVec (x i))
    (hx_li : LinearIndependent ℤ (fun i : Fin n ↦ intToEuclid (x i)))
    (hmod : ∀ j : Fin m, v j ≡ (∑ i : Fin n, α i * x i j) [ZMOD N]) (hv0 : v ≠ 0) :
    IsHLPInstance (Real.sqrt m) 1 n N
      (Submodule.span ℤ (Set.range (fun i : Fin n ↦ intToEuclid (x i))))
      (Submodule.span ℤ {intToEuclid v}) := by
  set L := Submodule.span ℤ (Set.range (fun i : Fin n ↦ intToEuclid (x i)))
  have h1μ : (1 : ℝ) ≤ Real.sqrt m := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (hn.trans hnm))
  let bL : Module.Basis (Fin n) ℤ L := Module.Basis.span hx_li
  have hL_small : IsMuSmall (Real.sqrt m) L := by
    refine isMuSmall_iff.mpr
      ⟨h1μ, span_range_le_std fun _ ↦ intToEuclid_mem_stdEuclideanLattice _,
        n, bL, hn, basisSize_le_of_norm_le (Real.sqrt_nonneg m) fun i ↦ ?_⟩
    rw [basis_span_coe hx_li i]
    have hsq : ‖intToEuclid (x i)‖ ^ 2 ≤ (Real.sqrt m) ^ 2 := by
      rw [norm_sq_intToEuclid, Real.sq_sqrt (Nat.cast_nonneg m)]
      have hterm (j : Fin m) : (x i j : ℝ) ^ 2 ≤ 1 := by
        rcases isBinaryIntVec_iff.mp (hbin i) j with h | h <;> simp [h]
      exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by simp)
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg m)).mp hsq
  exact isHLPInstance_rank_one_of_small hn hnm hL_small (finrank_span_range_of_li hx_li)
    (fun h ↦ hv0 (intToEuclid_eq_zero.mp h))
    (memModN_intToEuclid_of_modEq (intToEuclid_sum_zsmul_mem_span α x) fun j ↦ by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hmod j)

/-- Coordinate projection `π_f : ℝ^m →ₗ[ℤ] ℝ^{m'}` induced by `f : Fin m' → Fin m`. -/
noncomputable def coordProj {m m' : ℕ} (f : Fin m' → Fin m) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℤ] EuclideanSpace ℝ (Fin m') where
  toFun v := WithLp.toLp 2 (fun i : Fin m' ↦ v (f i))
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

lemma coordProj_def {m m' : ℕ} (f : Fin m' → Fin m) :
    (coordProj f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m')) =
      fun v ↦ WithLp.toLp 2 (fun i : Fin m' ↦ v (f i)) := by rfl

@[simp, grind =]
lemma coordProj_apply {m m' : ℕ} (f : Fin m' → Fin m) (v : EuclideanSpace ℝ (Fin m))
    (i : Fin m') : coordProj f v i = v (f i) := by rfl

/-- Coordinate-projection preservation of modular sublattice inclusion: `M ⊆ L (mod N)` implies
`M.map (coordProj f) ⊆ L.map (coordProj f) (mod N)` for every `f : Fin m' → Fin m`. -/
theorem sublatticeModN_map_coordProj {m m' : ℕ} {N : ℤ}
    {M L : Submodule ℤ (EuclideanSpace ℝ (Fin m))} (f : Fin m' → Fin m)
    (hsub : SublatticeModN N M L) :
    SublatticeModN N (M.map (coordProj f)) (L.map (coordProj f)) := by
  rw [sublatticeModN_iff] at hsub ⊢; rintro _ ⟨v, hvM, rfl⟩
  obtain ⟨w, hwL, hvw⟩ := memModN_iff.mp (hsub v hvM)
  refine memModN_iff.mpr ⟨coordProj f w, Submodule.mem_map_of_mem hwL,
    mem_intCast_smul_stdEuclideanLattice_iff.mpr fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := mem_intCast_smul_stdEuclideanLattice_iff.mp hvw (f i)
  exact ⟨k, by simpa using hk⟩

/-! ### CLT13 Multilinear Maps and RSA Fault Signature Reductions -/

/-- CLT13 independent-slots NHLP congruence: if `w k ≡ (∑ i, α i k * mVec i) + R k (mod x₀)`
coordinatewise, then `w k - R k ∈ span_ℤ {mVec i} (mod x₀)`. -/
theorem clt13_memModN {ℓ θ d : ℕ} {x₀ : ℤ} (w R : Fin d → Fin ℓ → ℤ)
    (mVec : Fin θ → Fin ℓ → ℤ) (α : Fin θ → Fin d → ℤ)
    (hcong : ∀ k j, w k j ≡ (∑ i : Fin θ, α i k * mVec i j) + R k j [ZMOD x₀]) (k : Fin d) :
    MemModN x₀ (intToEuclid (w k) - intToEuclid (R k))
      (Submodule.span ℤ (Set.range (fun i : Fin θ ↦ intToEuclid (mVec i)))) := by
  rw [← intToEuclid_sub]
  exact memModN_intToEuclid_of_modEq (intToEuclid_sum_zsmul_mem_span (fun i ↦ α i k) mVec)
    fun j ↦ by simpa [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      add_sub_cancel_right] using (hcong k j).sub_right (R k j)

/-- RSA fault-signature congruence: if `a j + x j + c * y j ≡ 0 [ZMOD p]` for all `j : Fin ℓ`,
then `intToEuclid a ∈ span_ℤ {intToEuclid x, intToEuclid y} (mod p)`. -/
theorem rsa_fault_memModN {ℓ : ℕ} {p c : ℤ} (a x y : Fin ℓ → ℤ)
    (hcong : ∀ j : Fin ℓ, a j + x j + c * y j ≡ 0 [ZMOD p]) :
    MemModN p (intToEuclid a) (Submodule.span ℤ {intToEuclid x, intToEuclid y}) := by
  refine memModN_intToEuclid_of_modEq (b := (-1 : ℤ) • x + (-c) • y) ?_ fun j ↦ ?_
  · rw [intToEuclid_add, intToEuclid_zsmul, intToEuclid_zsmul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · have hj := (hcong j).sub_right (x j + c * y j)
    rwa [show a j + x j + c * y j - (x j + c * y j) = a j by ring,
      show 0 - (x j + c * y j) = ((-1 : ℤ) • x + (-c) • y) j by simp [Pi.add_apply]; ring] at hj

/-- RSA fault-signature rank-`2` HLP reduction: `a j + x j + c * y j ≡ 0 [ZMOD p]` with `2 ≤ ℓ`,
`ℤ`-linearly independent `x, y` of basis size at most `μ` (`1 ≤ μ`), and `a ≠ 0` yield a
rank-`1` HLP instance with hidden rank-`2` lattice `span_ℤ {intToEuclid x, intToEuclid y}`. -/
theorem rsa_fault_isHLPInstance {ℓ : ℕ} {p c : ℤ} {μ : ℝ} (hℓ : 2 ≤ ℓ) (h1μ : 1 ≤ μ)
    (a x y : Fin ℓ → ℤ) (hcong : ∀ j : Fin ℓ, a j + x j + c * y j ≡ 0 [ZMOD p])
    (hxy_li : LinearIndependent ℤ ![intToEuclid x, intToEuclid y])
    (hsize : basisSize ![intToEuclid x, intToEuclid y] ≤ μ) (ha0 : a ≠ 0) :
    IsHLPInstance μ 1 2 p (Submodule.span ℤ {intToEuclid x, intToEuclid y})
      (Submodule.span ℤ {intToEuclid a}) := by
  set L := Submodule.span ℤ ({intToEuclid x, intToEuclid y} : Set (EuclideanSpace ℝ (Fin ℓ)))
  have hL_eq : L = Submodule.span ℤ (Set.range ![intToEuclid x, intToEuclid y]) := by
    have hset : ({intToEuclid x, intToEuclid y} : Set (EuclideanSpace ℝ (Fin ℓ))) =
        Set.range ![intToEuclid x, intToEuclid y] := by ext v; simp [or_comm]
    rw [← hset]
  let bL : Module.Basis (Fin 2) ℤ L :=
    (Module.Basis.span hxy_li).map (LinearEquiv.ofEq _ _ hL_eq.symm)
  have hLZ : L ≤ ZLattice.stdEuclideanLattice ℓ := hL_eq ▸ span_range_le_std fun i ↦ by
    fin_cases i <;> exact intToEuclid_mem_stdEuclideanLattice _
  have hL_small : IsMuSmall μ L := by
    refine isMuSmall_iff.mpr ⟨h1μ, hLZ, 2, bL, by norm_num, ?_⟩
    rwa [show (fun i : Fin 2 ↦ (bL i : EuclideanSpace ℝ (Fin ℓ))) =
      ![intToEuclid x, intToEuclid y] from funext fun i ↦ basis_span_coe hxy_li i]
  exact isHLPInstance_rank_one_of_small (by norm_num) hℓ hL_small
    (hL_eq ▸ finrank_span_range_of_li hxy_li)
    (fun h ↦ ha0 (intToEuclid_eq_zero.mp h)) (rsa_fault_memModN a x y hcong)

end Papers.arxiv_2111_05436
