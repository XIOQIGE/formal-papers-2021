module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaik Basheeruddin Shah, Vijay Kumar
   Chakka, Arikatla Satyanarayana Reddy, "Orthogonal and Non-Orthogonal Signal Representations
   Using New Transformation Matrices Having NPM Structure", arXiv:2107.06173 (v1),
   https://arxiv.org/abs/2107.06173, DOI: https://doi.org/10.1109/TSP.2020.2971936. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06173.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Nested Periodic Matrices, DFT Rearrangement, Circulant Rank, and RPT Structure

Formalizes Sections II and III of Shah–Chakka–Reddy (`arXiv:2107.06173v1`): Nested Periodic
Matrix (NPM) bases and divisor-subspace decompositions, the divisor-ordered DFT matrix and
circulant rank formula, the Ramanujan Period Transform (RPT) matrix, and the Complex Conjugate
Subspace (CCS) splitting of divisor subspaces.

## Main declarations

* `Papers.arxiv_2107_06173.periodicSubspace`, `finrank_periodicSubspace`: $d$-periodic signal
  subspace of $\mathbb{C}^N$ and its dimension $d$ for $d \mid N$.
* `Papers.arxiv_2107_06173.IsNestedPeriodicMatrix.isUnit`, `IsNestedPeriodicMatrix.colBasis`,
  `IsNestedPeriodicMatrix.eq_mulVec_iff`, `IsNestedPeriodicMatrix.iSupIndep_divisorSubspace`,
  `IsNestedPeriodicMatrix.periodicSubspace_eq_biSup`,
  `IsNestedPeriodicMatrix.signalMinimalPeriod_eq_of_mem_divisorSubspace`,
  `signalMinimalPeriod_sum_dvd_lcm`, `IsNestedPeriodicMatrix.signalMinimalPeriod_sum_eq_lcm`:
  Nested Periodic Basis, direct-sum characterization, and NPM Properties 1–2.
* `Papers.arxiv_2107_06173.signalMinimalPeriod_dftVec`, `card_dftCols_with_minimalPeriod`,
  `dftPeriodBlock`, `dftNPMPerm`, `dftNPMMatrix_eq_submatrix_dftSynthMatrix`,
  `isNestedPeriodicMatrix_dftNPMMatrix`, `rank_circulant_sum_dftAtom`: DFT column periods, block
  repetition, permutation equivalence, NPM structure, and circulant rank $M$.
* `Papers.arxiv_2107_06173.sum_dftNPMBlock_row_eq_ramanujanSeq`, `rank_circulant_ramanujanSeq`,
  `isNestedPeriodicMatrix_rptMatrix`, `finrank_ccsSubspace`,
  `divisorSubspace_dftNPMBlock_eq_biSup_ccsSubspace`: RPT NPM structure and CCS splitting.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2107.06173v1`): Section II ``
  and Properties 1–2 (lines 288–315), Section III-A ``, ``, ``
  (lines 325–386), and Section III-B ``, Remark 1 `` (lines 387–413).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_06173

open Finset
open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-! ### Section II: Periodic subspaces and Nested Periodic Matrix properties -/

/-- `(d : ℤ)` is a period of `extendPeriodic x` iff `signalMinimalPeriod x ∣ d`. -/
theorem extendPeriodic_periodic_iff_signalMinimalPeriod_dvd {N : ℕ} [NeZero N] {α : Type*}
    (x : Fin N → α) (d : ℕ) :
    Function.Periodic (extendPeriodic x) (d : ℤ) ↔ signalMinimalPeriod x ∣ d := by
  have hiter : ∀ (k : ℕ) (f : ℤ → α) (n : ℤ),
      ((fun g : ℤ → α ↦ fun m ↦ g (m + 1))^[k] f) n = f (n + (k : ℤ)) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => intro f n; rw [Function.iterate_succ_apply, ih]; push_cast; ring_nf
  rw [signalMinimalPeriod_def, ← Function.isPeriodicPt_iff_minimalPeriod_dvd]
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, funext_iff, hiter, Function.Periodic]

/-- The periodic extension of `x` is periodic with period `signalMinimalPeriod x`. -/
theorem signalMinimalPeriod_periodic {N : ℕ} [NeZero N] {α : Type*} (x : Fin N → α) :
    Function.Periodic (extendPeriodic x) (signalMinimalPeriod x : ℤ) :=
  (extendPeriodic_periodic_iff_signalMinimalPeriod_dvd x _).mpr dvd_rfl

/-- For every length-`N` signal `x`, `signalMinimalPeriod x` divides `N`. -/
theorem signalMinimalPeriod_dvd {N : ℕ} [NeZero N] {α : Type*} (x : Fin N → α) :
    signalMinimalPeriod x ∣ N :=
  (extendPeriodic_periodic_iff_signalMinimalPeriod_dvd x N).mp (extendPeriodic_periodic x)

/-- The minimal period `signalMinimalPeriod x` of any length-`N` signal (`N ≥ 1`) is positive. -/
theorem signalMinimalPeriod_pos {N : ℕ} [NeZero N] {α : Type*} (x : Fin N → α) :
    0 < signalMinimalPeriod x :=
  Nat.pos_of_dvd_of_pos (signalMinimalPeriod_dvd x) (NeZero.pos N)

private lemma signalMinimalPeriod_zero (N : ℕ) [NeZero N] :
    signalMinimalPeriod (0 : Fin N → ℂ) = 1 :=
  Nat.dvd_antisymm ((extendPeriodic_periodic_iff_signalMinimalPeriod_dvd (0 : Fin N → ℂ) 1).mp
    fun _ ↦ by simp [extendPeriodic_def]) (one_dvd _)

private lemma toNat_emod_cast_zmod {N p : ℕ} [NeZero N] (hp : p ∣ N) (z : ℤ) :
    (((z % (N : ℤ)).toNat : ℤ) : ZMod p) = (z : ZMod p) := by
  rw [Int.toNat_of_nonneg (Int.emod_nonneg z (Nat.cast_pos.mpr (NeZero.pos N)).ne'), Int.emod_def]
  obtain ⟨q, rfl⟩ := hp; simp [Nat.cast_mul]

private lemma exists_divisorOrderEmb_eq {N p : ℕ} (hp : p ∈ N.divisors) :
    ∃ i : Fin N.divisors.card, divisorOrderEmb N i = p := by
  have hm : p ∈ Set.range (divisorOrderEmb N) := by
    rw [divisorOrderEmb_def, Finset.range_orderEmbOfFin]; exact hp
  exact hm

/-- The subspace of length-`N` complex signals whose periodic extension is `d`-periodic. -/
def periodicSubspace (N : ℕ) [NeZero N] (d : ℕ) : Submodule ℂ (Fin N → ℂ) where
  carrier := {x | Function.Periodic (extendPeriodic x) (d : ℤ)}
  zero_mem' _ := by simp [extendPeriodic_def]
  add_mem' {_ _} hx hy n := by simpa [extendPeriodic_def] using congrArg₂ (· + ·) (hx n) (hy n)
  smul_mem' c {_} hx n := by simpa [extendPeriodic_def] using congrArg (c * ·) (hx n)

theorem periodicSubspace_def (N : ℕ) [NeZero N] (d : ℕ) :
    (periodicSubspace N d : Set (Fin N → ℂ)) =
      {x | Function.Periodic (extendPeriodic x) (d : ℤ)} := by rfl

@[simp]
theorem mem_periodicSubspace_iff {N : ℕ} [NeZero N] {d : ℕ} {x : Fin N → ℂ} :
    x ∈ periodicSubspace N d ↔ Function.Periodic (extendPeriodic x) (d : ℤ) := by rfl

/-- For every divisor `d ∣ N` (`N ≥ 1`), `periodicSubspace N d` has dimension `d`. -/
theorem finrank_periodicSubspace {N d : ℕ} [NeZero N] (hd : d ∣ N) :
    Module.finrank ℂ (periodicSubspace N d) = d := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos N)
  have hd_le : d ≤ N := Nat.le_of_dvd (NeZero.pos N) hd
  let toFinD : periodicSubspace N d ≃ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun x r ↦ x.1 ⟨r.1, lt_of_lt_of_le r.2 hd_le⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨fun n ↦ y ⟨n.1 % d, Nat.mod_lt _ hd_pos⟩, fun m ↦ by
        have hN0 : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (NeZero.pos N)
        have hmod : ∀ z : ℤ, (z % (N : ℤ)).toNat % d = (z % (d : ℤ)).toNat := fun z ↦
          Int.ofNat.inj (by rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.natCast_mod,
            Int.toNat_of_nonneg (Int.emod_nonneg z hN0.ne'),
            Int.toNat_of_nonneg (Int.emod_nonneg z (Nat.cast_pos.mpr hd_pos).ne'),
            Int.emod_emod_of_dvd z (Int.ofNat_dvd.mpr hd)])
        simp only [extendPeriodic_def, hmod, Int.add_emod_right]⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        ext n; have hlt : n.1 % d < N := lt_of_lt_of_le (Nat.mod_lt _ hd_pos) hd_le
        have hdiv : (n.1 : ℤ) = ((n.1 % d : ℕ) : ℤ) + (n.1 / d : ℕ) * (d : ℤ) := by
          conv_lhs => rw [← Nat.div_add_mod n.1 d]
          push_cast; ring
        have hper : extendPeriodic x (n : ℤ) = extendPeriodic x (⟨n.1 % d, hlt⟩ : Fin N) := by
          change extendPeriodic x (n.1 : ℤ) = extendPeriodic x ((n.1 % d : ℕ) : ℤ)
          rw [hdiv]; exact (hx.nat_mul (n.1 / d)) _
        rw [extendPeriodic_coe, extendPeriodic_coe] at hper; exact hper.symm
      right_inv := fun y ↦ by ext r; dsimp only; congr 1; ext; exact Nat.mod_eq_of_lt r.2 }
  rw [toFinD.finrank_eq, Module.finrank_fin_fun]

section NPM

variable {N : ℕ} [NeZero N]
  {blocks : ∀ i : Fin N.divisors.card, Matrix (Fin N) (Fin (divisorOrderEmb N i).totient) ℂ}
  {M : Matrix (Fin N) (Fin N) ℂ}

/-- An NPM `M` of order `N` is an invertible (`IsUnit`) matrix. -/
theorem IsNestedPeriodicMatrix.isUnit (hM : IsNestedPeriodicMatrix N blocks M) : IsUnit M := by
  have hcard : M.rank = Fintype.card (Fin N) := by simpa using hM.rank_full
  let e : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) := LinearEquiv.ofBijective M.mulVecLin
    ⟨(Matrix.rank_eq_card_iff_mulVec_injective M).mp hcard,
      M.mulVec_surjective_iff_rank_eq_card.mpr hcard⟩
  let Minv : Matrix (Fin N) (Fin N) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have h1 : M * Minv = 1 := by
    rw [← LinearMap.toMatrix'_toLin' M, Matrix.toLin'_apply', ← LinearMap.toMatrix'_comp,
      show M.mulVecLin.comp e.symm.toLinearMap = .id from LinearMap.ext e.apply_symm_apply,
      LinearMap.toMatrix'_id]
  have h2 : Minv * M = 1 := by
    rw [← LinearMap.toMatrix'_toLin' M, Matrix.toLin'_apply', ← LinearMap.toMatrix'_comp,
      show e.symm.toLinearMap.comp M.mulVecLin = .id from LinearMap.ext e.symm_apply_apply,
      LinearMap.toMatrix'_id]
  exact ⟨⟨M, Minv, h1, h2⟩, rfl⟩

/-- The determinant of an NPM `M` is nonzero. -/
theorem IsNestedPeriodicMatrix.det_ne_zero (hM : IsNestedPeriodicMatrix N blocks M) : M.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit).ne_zero

/-- The columns of an NPM `M` are linearly independent over `ℂ`. -/
theorem IsNestedPeriodicMatrix.linearIndependent_cols (hM : IsNestedPeriodicMatrix N blocks M) :
    LinearIndependent ℂ M.col :=
  Matrix.linearIndependent_cols_of_isUnit hM.isUnit

/-- The columns of an NPM `M` span `ℂ^N`. -/
theorem IsNestedPeriodicMatrix.span_cols_eq_top (hM : IsNestedPeriodicMatrix N blocks M) :
    Submodule.span ℂ (Set.range M.col) = ⊤ := by
  rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
  exact M.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hM.rank_full)

/-- The Nested Periodic Basis (`NPB`) of `ℂ^N` formed by the columns of an NPM `M`. -/
noncomputable def IsNestedPeriodicMatrix.colBasis (hM : IsNestedPeriodicMatrix N blocks M) :
    Module.Basis (Fin N) ℂ (Fin N → ℂ) :=
  Module.Basis.mk hM.linearIndependent_cols (by rw [hM.span_cols_eq_top])

@[simp]
theorem IsNestedPeriodicMatrix.colBasis_apply (hM : IsNestedPeriodicMatrix N blocks M)
    (J : Fin N) : hM.colBasis J = M.col J := by rw [colBasis, Module.Basis.mk_apply]

/-- Unique signal representation via an NPM `M`: `x = M *ᵥ β` holds iff `β = M⁻¹ *ᵥ x`. -/
theorem IsNestedPeriodicMatrix.eq_mulVec_iff (hM : IsNestedPeriodicMatrix N blocks M)
    (x β : Fin N → ℂ) : x = M *ᵥ β ↔ β = M⁻¹ *ᵥ x := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  exact ⟨by rintro rfl; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec],
    by rintro rfl; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]⟩

/-- Each divisor subspace `divisorSubspace N blocks i` of an NPM has dimension `φ(p_i)`. -/
theorem IsNestedPeriodicMatrix.finrank_divisorSubspace (hM : IsNestedPeriodicMatrix N blocks M)
    (i : Fin N.divisors.card) :
    Module.finrank ℂ (divisorSubspace N blocks i) = (divisorOrderEmb N i).totient := by
  rw [show divisorSubspace N blocks i = Submodule.span ℂ (Set.range (blocks i).col) by
    rw [divisorSubspace_def]; rfl, ← Matrix.rank_eq_finrank_span_cols, hM.rank_block i]

/-- The divisor subspaces `s_{p_1}, …, s_{p_m}` of an NPM are mutually independent (`iSupIndep`). -/
theorem IsNestedPeriodicMatrix.iSupIndep_divisorSubspace (hM : IsNestedPeriodicMatrix N blocks M) :
    iSupIndep (divisorSubspace N blocks) := by
  have hv := hM.linearIndependent_cols.comp _ (divisorIndexEquiv N).injective
  rw [iSupIndep_def]; intro i
  have hsub : ∀ k, (Set.range fun j ↦ fun n ↦ blocks k n j) ⊆
      (M.col ∘ divisorIndexEquiv N) '' {p | p.1 = k} := by
    rintro k _ ⟨j, rfl⟩
    exact ⟨⟨k, j⟩, rfl, funext fun n ↦ by simp [hM.eq_assemble, Matrix.col_apply]⟩
  refine (hv.disjoint_span_image (s := {p | p.1 = i}) (t := {p | p.1 ≠ i})
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2 h1)).mono ?_ (iSup₂_le fun k hk ↦ ?_)
  · rw [divisorSubspace_def]; exact Submodule.span_mono (hsub i)
  · rw [divisorSubspace_def]
    refine Submodule.span_mono ((hsub k).trans (Set.image_mono fun x hp ↦ ?_))
    change x.1 = k at hp
    change x.1 ≠ i
    exact hp.trans_ne hk

/-- Direct-sum characterization: for `d ∣ N`, `periodicSubspace N d` is `⨆_{p_i ∣ d} s_{p_i}`. -/
theorem IsNestedPeriodicMatrix.periodicSubspace_eq_biSup (hM : IsNestedPeriodicMatrix N blocks M)
    {d : ℕ} (hd : d ∣ N) :
    periodicSubspace N d =
      ⨆ (i : Fin N.divisors.card) (_ : divisorOrderEmb N i ∣ d), divisorSubspace N blocks i := by
  classical
  symm
  refine Submodule.eq_of_le_of_finrank_eq (iSup₂_le fun i hid ↦ ?_) ?_
  · rw [divisorSubspace_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩; obtain ⟨q, rfl⟩ := hid
    simpa [mul_comm] using (hM.col_periodic i j).nat_mul q
  · have hind : iSupIndep (fun s : {i // divisorOrderEmb N i ∣ d} ↦ divisorSubspace N blocks s.1) :=
      hM.iSupIndep_divisorSubspace.comp Subtype.val_injective
    rw [iSup_subtype', TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hind,
      finrank_periodicSubspace hd]
    have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd (NeZero.pos N)).ne'
    rw [show (∑ s : {i // divisorOrderEmb N i ∣ d},
        Module.finrank ℂ (divisorSubspace N blocks s.1)) = ∑ p ∈ d.divisors, p.totient from
      Finset.sum_bij (fun s _ ↦ divisorOrderEmb N s.1)
        (fun s _ ↦ Nat.mem_divisors.mpr ⟨s.2, hd0⟩)
        (fun _ _ _ _ h ↦ Subtype.ext ((divisorOrderEmb N).injective h))
        (fun p hp ↦ by
          rcases exists_divisorOrderEmb_eq
            (Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hp).trans hd, NeZero.ne N⟩) with
            ⟨i, rfl⟩
          exact ⟨⟨i, Nat.dvd_of_mem_divisors hp⟩, Finset.mem_univ _, rfl⟩)
        (fun s _ ↦ hM.finrank_divisorSubspace s.1), Nat.sum_totient]

/-- **NPM Property 1**: every nonzero `x ∈ divisorSubspace N blocks i` has minimal period `p_i`. -/
theorem IsNestedPeriodicMatrix.signalMinimalPeriod_eq_of_mem_divisorSubspace
    (hM : IsNestedPeriodicMatrix N blocks M) {i : Fin N.divisors.card} {x : Fin N → ℂ}
    (hx : x ∈ divisorSubspace N blocks i) (hx0 : x ≠ 0) :
    signalMinimalPeriod x = divisorOrderEmb N i := by
  have hx_per : x ∈ periodicSubspace N (divisorOrderEmb N i) := by
    rw [hM.periodicSubspace_eq_biSup (divisorOrderEmb_dvd i)]
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem dvd_rfl hx)
  refine Nat.dvd_antisymm ((extendPeriodic_periodic_iff_signalMinimalPeriod_dvd x _).mp hx_per) ?_
  by_contra hndvd
  have hxq : x ∈ periodicSubspace N (signalMinimalPeriod x) := signalMinimalPeriod_periodic x
  rw [hM.periodicSubspace_eq_biSup (signalMinimalPeriod_dvd x)] at hxq
  have hle : (⨆ (k : Fin N.divisors.card) (_ : divisorOrderEmb N k ∣ signalMinimalPeriod x),
      divisorSubspace N blocks k) ≤
      ⨆ (k : Fin N.divisors.card) (_ : k ≠ i), divisorSubspace N blocks k :=
    iSup₂_le fun k hk ↦ le_iSup₂_of_le k (by rintro rfl; exact hndvd hk) le_rfl
  exact hx0 (Submodule.disjoint_def.mp ((iSupIndep_def.mp hM.iSupIndep_divisorSubspace) i)
    x hx (hle hxq))

/-- **NPM Property 1** (divisibility): for `x ∈ s_{p_i}`, `x ≠ 0`, `(d : ℤ)` is a period iff
`p_i ∣ d`. -/
theorem IsNestedPeriodicMatrix.periodic_iff_divisorOrderEmb_dvd
    (hM : IsNestedPeriodicMatrix N blocks M) {i : Fin N.divisors.card} {x : Fin N → ℂ}
    (hx : x ∈ divisorSubspace N blocks i) (hx0 : x ≠ 0) (d : ℕ) :
    Function.Periodic (extendPeriodic x) (d : ℤ) ↔ divisorOrderEmb N i ∣ d := by
  rw [extendPeriodic_periodic_iff_signalMinimalPeriod_dvd,
    hM.signalMinimalPeriod_eq_of_mem_divisorSubspace hx hx0]

/-- **NPM Property 2(a)**: if `y r` (`r ∈ S`) is `(l r : ℤ)`-periodic (`0 < l r`), `∑ r ∈ S, y r`
is `(S.lcm l : ℤ)`-periodic and its minimal period divides `S.lcm l`. -/
theorem signalMinimalPeriod_sum_dvd_lcm {ι : Type*} (S : Finset ι)
    (y : ι → Fin N → ℂ) (l : ι → ℕ) (hl_pos : ∀ r ∈ S, 0 < l r)
    (hl_per : ∀ r ∈ S, Function.Periodic (extendPeriodic (y r)) (l r : ℤ)) :
    0 < S.lcm l ∧ Function.Periodic (extendPeriodic (∑ r ∈ S, y r)) ((S.lcm l : ℕ) : ℤ) ∧
      signalMinimalPeriod (∑ r ∈ S, y r) ∣ S.lcm l := by
  have hlcm_pos := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun r hr ↦ (hl_pos r hr).ne')
  have hper : Function.Periodic (extendPeriodic (∑ r ∈ S, y r)) ((S.lcm l : ℕ) : ℤ) := fun n ↦ by
    simp only [extendPeriodic_def, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨q, hq⟩ : l r ∣ S.lcm l := Finset.dvd_lcm hr
    simpa only [extendPeriodic_def, hq, Nat.cast_mul, mul_comm] using (hl_per r hr).nat_mul q n
  exact ⟨hlcm_pos, hper, (extendPeriodic_periodic_iff_signalMinimalPeriod_dvd _ _).mp hper⟩

/-- **NPM Property 2(b)**: if `y i hi ∈ s_{p_i}` has minimal period `p_i` for `i ∈ S`, then
`∑ i ∈ S.attach, y i.1 i.2` has exact minimal period `S.lcm (divisorOrderEmb N)`. -/
theorem IsNestedPeriodicMatrix.signalMinimalPeriod_sum_eq_lcm
    (hM : IsNestedPeriodicMatrix N blocks M) (S : Finset (Fin N.divisors.card))
    (y : ∀ i ∈ S, Fin N → ℂ)
    (hy_mem : ∀ i (hi : i ∈ S), y i hi ∈ divisorSubspace N blocks i)
    (hy_per : ∀ i (hi : i ∈ S), signalMinimalPeriod (y i hi) = divisorOrderEmb N i) :
    signalMinimalPeriod (∑ i ∈ S.attach, y i.1 i.2) = S.lcm (divisorOrderEmb N) := by
  classical
  set x : Fin N → ℂ := ∑ i ∈ S.attach, y i.1 i.2
  have hdvd_lcm : signalMinimalPeriod x ∣ S.lcm (divisorOrderEmb N) :=
    ((signalMinimalPeriod_sum_dvd_lcm S.attach (fun i ↦ y i.1 i.2) (fun i ↦ divisorOrderEmb N i.1)
      (fun i _ ↦ divisorOrderEmb_pos i.1)
      (fun i _ ↦ hy_per i.1 i.2 ▸ signalMinimalPeriod_periodic (y i.1 i.2))).2.2).trans
      (Finset.lcm_dvd fun i _ ↦ Finset.dvd_lcm i.2)
  refine Nat.dvd_antisymm hdvd_lcm (Finset.lcm_dvd fun i hi ↦ ?_)
  rcases eq_or_ne (divisorOrderEmb N i) 1 with hp1 | hp_ne1
  · exact hp1 ▸ one_dvd _
  · have hy0 : y i hi ≠ 0 := fun h0 ↦ hp_ne1 (by rw [← hy_per i hi, h0, signalMinimalPeriod_zero])
    by_contra hndvd
    have hxq : x ∈ periodicSubspace N (signalMinimalPeriod x) := signalMinimalPeriod_periodic x
    rw [hM.periodicSubspace_eq_biSup (signalMinimalPeriod_dvd x)] at hxq
    let W := ⨆ (k : Fin N.divisors.card) (_ : k ≠ i), divisorSubspace N blocks k
    have hle : (⨆ (k : Fin N.divisors.card) (_ : divisorOrderEmb N k ∣ signalMinimalPeriod x),
        divisorSubspace N blocks k) ≤ W :=
      iSup₂_le fun k hk ↦ le_iSup₂_of_le k (by rintro rfl; exact hndvd hk) le_rfl
    have hrest : (∑ j ∈ S.attach.erase ⟨i, hi⟩, y j.1 j.2) ∈ W :=
      Submodule.sum_mem W fun j hj ↦ Submodule.mem_iSup_of_mem j.1
        (Submodule.mem_iSup_of_mem (fun heq ↦ Finset.ne_of_mem_erase hj (Subtype.ext heq))
          (hy_mem j.1 j.2))
    have hsub : y i hi = x - ∑ j ∈ S.attach.erase ⟨i, hi⟩, y j.1 j.2 :=
      eq_sub_iff_add_eq.mpr
        (Finset.add_sum_erase S.attach (fun j ↦ y j.1 j.2) (Finset.mem_attach S ⟨i, hi⟩))
    exact hy0 (Submodule.disjoint_def.mp ((iSupIndep_def.mp hM.iSupIndep_divisorSubspace) i)
      (y i hi) (hy_mem i hi) (hsub ▸ W.sub_mem (hle hxq) hrest))

end NPM

/-- Criterion for `assembleNPM N blocks` to be an NPM when blocks have rank `φ(p_i)`,
`p_i`-periodic columns, and mutual inter-block orthogonality. -/
theorem isNestedPeriodicMatrix_of_block_orthogonal {N : ℕ} [NeZero N]
    (blocks : ∀ i : Fin N.divisors.card, Matrix (Fin N) (Fin (divisorOrderEmb N i).totient) ℂ)
    (hrank : ∀ i, (blocks i).rank = (divisorOrderEmb N i).totient)
    (horth : ∀ {i₁ i₂}, i₁ ≠ i₂ → (blocks i₁)ᴴ * blocks i₂ = 0)
    (hper : ∀ i j, Function.Periodic (extendPeriodic fun n ↦ blocks i n j)
      (divisorOrderEmb N i : ℤ)) :
    IsNestedPeriodicMatrix N blocks (assembleNPM N blocks) := by
  refine ⟨rfl, hrank, ?_, hper⟩
  have hinj : Function.Injective (assembleNPM N blocks).mulVec := by
    rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro β hβ; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hβ
    have hdecomp : assembleNPM N blocks *ᵥ β =
        ∑ i : Fin N.divisors.card, blocks i *ᵥ fun j ↦ β (divisorIndexEquiv N ⟨i, j⟩) := by
      ext n; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply,
        ← (divisorIndexEquiv N).sum_comp, Fintype.sum_sigma, assembleNPM_apply_equiv]
    rw [hdecomp] at hβ; ext J; obtain ⟨⟨i₀, j₀⟩, rfl⟩ := (divisorIndexEquiv N).surjective J
    have h0 := congrArg ((blocks i₀)ᴴ.mulVecLin) hβ
    rw [map_zero, map_sum] at h0; simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec] at h0
    rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ by rw [horth hne.symm, Matrix.zero_mulVec])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)] at h0
    have hker0 : (fun j ↦ β (divisorIndexEquiv N ⟨i₀, j⟩)) ∈ LinearMap.ker (blocks i₀).mulVecLin :=
      by rwa [← Matrix.ker_mulVecLin_conjTranspose_mul_self, LinearMap.mem_ker,
        Matrix.mulVecLin_apply]
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_zero (blocks i₀)] at hker0
    exact congrFun (((Matrix.rank_eq_card_iff_mulVec_injective (blocks i₀)).mp
      (by simpa using hrank i₀)) hker0) j₀
  simpa using (Matrix.rank_eq_card_iff_mulVec_injective (assembleNPM N blocks)).mpr hinj

/-! ### Section III-A: DFT matrix, NPM rearrangement, and Theorem 1 -/

/-- Expresses `dftAtom L k n` via the canonical additive character `ZMod.stdAddChar` on `ZMod L`. -/
theorem dftAtom_eq_stdAddChar (L : ℕ) [NeZero L] (k n : ℤ) :
    dftAtom L k n = ZMod.stdAddChar ((k : ZMod L) * (n : ZMod L)) := by
  rw [dftAtom_def, ← Int.cast_mul, ZMod.stdAddChar_coe]; congr 1; push_cast; ring

private lemma injective_stdAddChar_val (L : ℕ) [NeZero L] :
    Function.Injective (ZMod.stdAddChar : ZMod L → ℂ) := fun _ _ hxy ↦
  ZMod.injective_toCircle (Subtype.ext (by simpa only [ZMod.stdAddChar_apply] using hxy))

private lemma star_stdAddChar_apply {L : ℕ} [NeZero L] (x : ZMod L) :
    star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [← starRingEnd_apply, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
    AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

/-- `dftAtom L k` is periodic with period `L`. -/
theorem dftAtom_periodic (L : ℕ) [NeZero L] (k : ℤ) :
    Function.Periodic (dftAtom L k) (L : ℤ) := fun n ↦ by simp [dftAtom_eq_stdAddChar]

private lemma dftAtom_div_mul {N p : ℕ} [NeZero N] [NeZero p] (hp : p ∣ N) (k n : ℤ) :
    dftAtom N (((N / p : ℕ) : ℤ) * k) n = dftAtom p k n := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hqC : ((N / p : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hp) (NeZero.pos p)).ne'
  have hmul : (N : ℂ) = ((N / p : ℕ) : ℂ) * (p : ℂ) := by
    exact_mod_cast (Nat.div_mul_cancel hp).symm
  rw [dftAtom_def, dftAtom_def, hmul, Int.cast_mul, Int.cast_natCast]; congr 1; field_simp

private def coprimeModFin (p : ℕ) [NeZero p] : Fin p.totient ↪ Fin p where
  toFun j := ⟨(coprimeOrderEmb p (NeZero.pos p) j) % p, Nat.mod_lt _ (NeZero.pos p)⟩
  inj' j₁ j₂ heq := by
    have hp1 : 1 ≤ p := NeZero.pos p
    have hmod : (coprimeOrderEmb p hp1 j₁) % p = (coprimeOrderEmb p hp1 j₂) % p :=
      Fin.ext_iff.mp heq
    rcases eq_or_lt_of_le hp1 with rfl | hp2
    · have : Nat.totient 1 = 1 := rfl; exact Fin.ext (by omega)
    · have hlt : ∀ j, coprimeOrderEmb p hp1 j < p := fun j ↦ by
        have hm := mem_coprimeSet_iff.mp (coprimeOrderEmb_mem hp1 j)
        exact lt_of_le_of_ne hm.1.2 (by intro h; rw [h, Nat.coprime_self] at hm; omega)
      rw [Nat.mod_eq_of_lt (hlt j₁), Nat.mod_eq_of_lt (hlt j₂)] at hmod
      exact (coprimeOrderEmb p hp1).injective hmod

private lemma coprimeModFin_cast_zmod (p : ℕ) [NeZero p] (j : Fin p.totient) :
    (((coprimeModFin p j).1 : ℕ) : ZMod p) = (coprimeOrderEmb p (NeZero.pos p) j : ZMod p) :=
  ZMod.natCast_mod _ _

private lemma coprimeModFin_coprime (p : ℕ) [NeZero p] (j : Fin p.totient) :
    Nat.Coprime (coprimeModFin p j).1 p := by
  change Nat.gcd ((coprimeOrderEmb p (NeZero.pos p) j) % p) p = 1
  rw [← Nat.gcd_rec p]
  exact (mem_coprimeSet_iff.mp (coprimeOrderEmb_mem (NeZero.pos p) j)).2.symm.gcd_eq_one

/-- Minimal period of the `k`-th DFT column `S_{N, k}` equals `N / gcd(k, N)` (`bare_jrnl.tex`). -/
theorem signalMinimalPeriod_dftVec (N : ℕ) [NeZero N] (k : Fin N) :
    signalMinimalPeriod (dftVec N N (k : ℤ)) = N / Nat.gcd k.1 N := by
  have hiff : ∀ d : ℕ, Function.Periodic (extendPeriodic (dftVec N N (k : ℤ))) (d : ℤ) ↔
      N / Nat.gcd k.1 N ∣ d := fun d ↦ by
    rw [show extendPeriodic (dftVec N N (k : ℤ)) = dftAtom N (k : ℤ) from funext fun n ↦ by
      rw [extendPeriodic_def, dftVec_apply, dftAtom_eq_stdAddChar, dftAtom_eq_stdAddChar,
        toNat_emod_cast_zmod dvd_rfl]]
    have hchar : Function.Periodic (dftAtom N (k : ℤ)) (d : ℤ) ↔ N ∣ k.1 * d := by
      refine ⟨fun hper ↦ ?_, fun hdvd n ↦ ?_⟩
      · have h0 := hper 0
        simp only [dftAtom_eq_stdAddChar, zero_add, Int.cast_zero, mul_zero,
          Int.cast_natCast, ← Nat.cast_mul] at h0
        exact (ZMod.natCast_eq_zero_iff _ _).mp (injective_stdAddChar_val N h0)
      · rw [dftAtom_eq_stdAddChar, dftAtom_eq_stdAddChar, Int.cast_add, mul_add,
          AddChar.map_add_eq_mul]
        have hz : ((k.1 : ZMod N) * (d : ZMod N)) = 0 := by
          rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
        simp [Int.cast_natCast, hz]
    rw [hchar]; set g := Nat.gcd k.1 N
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k.1 (NeZero.pos N)
    have hk_eq : k.1 = g * (k.1 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k.1 N)).symm
    have hN_eq : N = g * (N / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right k.1 N)).symm
    have hcop : Nat.Coprime (k.1 / g) (N / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    refine ⟨fun hd ↦ hcop.symm.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg_pos).mp ?_),
      fun hd ↦ ?_⟩
    · simpa only [← mul_assoc, ← hk_eq, ← hN_eq] using hd
    · simpa only [← mul_assoc, ← hk_eq, ← hN_eq] using
        Nat.mul_dvd_mul_left g (dvd_mul_of_dvd_right hd (k.1 / g))
  exact Nat.dvd_antisymm
    ((extendPeriodic_periodic_iff_signalMinimalPeriod_dvd _ _).mp ((hiff _).mpr dvd_rfl))
    ((hiff _).mp (signalMinimalPeriod_periodic _))

private def dftNPMColIdx (N : ℕ) [NeZero N]
    (s : Σ i : Fin N.divisors.card, Fin (divisorOrderEmb N i).totient) : Fin N :=
  let p := divisorOrderEmb N s.1
  have : NeZero p := ⟨(divisorOrderEmb_pos s.1).ne'⟩
  ⟨(coprimeModFin p s.2).1 * (N / p), by
    have hp_dvd := divisorOrderEmb_dvd s.1
    have hq_pos := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hp_dvd) (divisorOrderEmb_pos s.1)
    exact (Nat.mul_lt_mul_of_pos_right (coprimeModFin p s.2).2 hq_pos).trans_eq
      (Nat.mul_div_cancel' hp_dvd)⟩

private lemma signalMinimalPeriod_dftNPMColIdx (N : ℕ) [NeZero N] (i : Fin N.divisors.card)
    (j : Fin (divisorOrderEmb N i).totient) :
    signalMinimalPeriod (dftVec N N (dftNPMColIdx N ⟨i, j⟩ : ℤ)) = divisorOrderEmb N i := by
  let p := divisorOrderEmb N i
  have : NeZero p := ⟨(divisorOrderEmb_pos i).ne'⟩
  have hp_dvd := divisorOrderEmb_dvd i
  have hgcd : Nat.gcd ((coprimeModFin p j).1 * (N / p)) N = N / p := by
    obtain ⟨q, hNq⟩ := hp_dvd
    rw [show N / p = q by rw [hNq, Nat.mul_div_cancel_left q (divisorOrderEmb_pos i)],
      hNq, Nat.gcd_mul_right, (coprimeModFin_coprime p j).gcd_eq_one, one_mul]
  rw [signalMinimalPeriod_dftVec]
  dsimp only [dftNPMColIdx]; rw [hgcd, Nat.div_div_self hp_dvd (NeZero.ne N)]

private lemma injective_dftNPMColIdx (N : ℕ) [NeZero N] : Function.Injective (dftNPMColIdx N) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  have hi : i₁ = i₂ := (divisorOrderEmb N).injective (by
    rw [← signalMinimalPeriod_dftNPMColIdx N i₁ j₁,
      ← signalMinimalPeriod_dftNPMColIdx N i₂ j₂, heq])
  subst hi; congr 1
  let p := divisorOrderEmb N i₁
  have : NeZero p := ⟨(divisorOrderEmb_pos i₁).ne'⟩
  have hq_pos := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) (divisorOrderEmb_dvd i₁))
    (divisorOrderEmb_pos i₁)
  exact (coprimeModFin p).injective (Fin.ext (Nat.eq_of_mul_eq_mul_right hq_pos
    (Fin.ext_iff.mp heq)))

/-- Column permutation mapping divisor-totient indices of `dftNPMMatrix N` to `dftSynthMatrix N`. -/
noncomputable def dftNPMPerm (N : ℕ) [NeZero N] : Fin N ≃ Fin N :=
  Equiv.ofBijective (dftNPMColIdx N ∘ (divisorIndexEquiv N).symm)
    (Finite.injective_iff_bijective.mp
      ((injective_dftNPMColIdx N).comp (divisorIndexEquiv N).symm.injective))

/-- For `p ∈ N.divisors`, `#{k : Fin N | signalMinimalPeriod S_{N,k} = p} = φ(p)`. -/
theorem card_dftCols_with_minimalPeriod {N p : ℕ} [NeZero N] (hp : p ∈ N.divisors) :
    #{k : Fin N | signalMinimalPeriod (dftVec N N (k : ℤ)) = p} = p.totient := by
  rcases exists_divisorOrderEmb_eq hp with ⟨i₀, rfl⟩
  have hcard : (Finset.univ : Finset (Fin (divisorOrderEmb N i₀).totient)).card =
      (divisorOrderEmb N i₀).totient := by simp
  rw [← hcard]; symm
  have hap : ∀ i j, dftNPMPerm N (divisorIndexEquiv N ⟨i, j⟩) = dftNPMColIdx N ⟨i, j⟩ :=
    fun i j ↦ by rw [dftNPMPerm, Equiv.ofBijective_apply, Function.comp_apply,
      Equiv.symm_apply_apply]
  refine Finset.card_bij (fun j _ ↦ dftNPMPerm N (divisorIndexEquiv N ⟨i₀, j⟩))
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hap, signalMinimalPeriod_dftNPMColIdx]⟩)
    (fun _ _ _ _ h ↦ (Sigma.mk.inj_iff.mp ((divisorIndexEquiv N).injective
      ((dftNPMPerm N).injective h))).2.eq) fun k hk ↦ ?_
  obtain ⟨⟨i, j⟩, hJ⟩ := (divisorIndexEquiv N).surjective ((dftNPMPerm N).symm k)
  have hk_eq : dftNPMPerm N (divisorIndexEquiv N ⟨i, j⟩) = k := by rw [hJ, Equiv.apply_symm_apply]
  have hi : i = i₀ := (divisorOrderEmb N).injective (by
    rw [← signalMinimalPeriod_dftNPMColIdx N i j, ← hap, hk_eq, (Finset.mem_filter.mp hk).2])
  subst hi; exact ⟨j, Finset.mem_univ _, hk_eq⟩

/-- The single-period `p_i × φ(p_i)` DFT generator block `\hat{A}_{p_i}` (``). -/
noncomputable def dftPeriodBlock (N : ℕ) (i : Fin N.divisors.card) :
    Matrix (Fin (divisorOrderEmb N i)) (Fin (divisorOrderEmb N i).totient) ℂ :=
  let p := divisorOrderEmb N i
  Matrix.of fun r j ↦ dftAtom p (coprimeOrderEmb p (divisorOrderEmb_pos i) j : ℤ) (r : ℤ)

theorem dftPeriodBlock_def (N : ℕ) (i : Fin N.divisors.card) :
    dftPeriodBlock N i =
      Matrix.of fun (r : Fin (divisorOrderEmb N i)) (j : Fin (divisorOrderEmb N i).totient) ↦
        dftAtom (divisorOrderEmb N i)
          (coprimeOrderEmb (divisorOrderEmb N i) (divisorOrderEmb_pos i) j : ℤ) (r : ℤ) := by rfl

@[simp]
theorem dftPeriodBlock_apply (N : ℕ) (i : Fin N.divisors.card)
    (r : Fin (divisorOrderEmb N i)) (j : Fin (divisorOrderEmb N i).totient) :
    dftPeriodBlock N i r j =
      dftAtom (divisorOrderEmb N i)
        (coprimeOrderEmb (divisorOrderEmb N i) (divisorOrderEmb_pos i) j : ℤ) (r : ℤ) := by rfl

/-- Periodic repetition (``): `dftNPMBlock N i` repeats `dftPeriodBlock N i` mod `p_i`.
-/
theorem dftNPMBlock_apply_eq_dftPeriodBlock_mod (N : ℕ) (i : Fin N.divisors.card)
    (n : Fin N) (j : Fin (divisorOrderEmb N i).totient) :
    dftNPMBlock N i n j =
      dftPeriodBlock N i ⟨n.1 % divisorOrderEmb N i, Nat.mod_lt _ (divisorOrderEmb_pos i)⟩ j := by
  have : NeZero (divisorOrderEmb N i) := ⟨(divisorOrderEmb_pos i).ne'⟩
  rw [dftNPMBlock_apply, dftPeriodBlock_apply, dftAtom_eq_stdAddChar, dftAtom_eq_stdAddChar]; simp

/-- `dftNPMMatrix N` equals `(dftSynthMatrix N).submatrix id (dftNPMPerm N)` (`bare_jrnl.tex`). -/
theorem dftNPMMatrix_eq_submatrix_dftSynthMatrix (N : ℕ) [NeZero N] :
    dftNPMMatrix N = (dftSynthMatrix N).submatrix id (dftNPMPerm N) := by
  ext n J; obtain ⟨⟨i, j⟩, rfl⟩ := (divisorIndexEquiv N).surjective J
  let p := divisorOrderEmb N i
  have : NeZero p := ⟨(divisorOrderEmb_pos i).ne'⟩
  rw [dftNPMMatrix_def, assembleNPM_apply_equiv, Matrix.submatrix_apply, id_eq,
    dftSynthMatrix_apply, dftNPMPerm, Equiv.ofBijective_apply, Function.comp_apply,
    Equiv.symm_apply_apply, dftNPMBlock_apply]
  dsimp only [dftNPMColIdx]
  have hmul : (((coprimeModFin p j).1 * (N / p) : ℕ) : ℤ) =
      ((N / p : ℕ) : ℤ) * ((coprimeModFin p j).1 : ℤ) := by push_cast; ring
  rw [hmul, dftAtom_div_mul (divisorOrderEmb_dvd i), dftAtom_eq_stdAddChar, dftAtom_eq_stdAddChar]
  simp only [Int.cast_natCast, coprimeModFin_cast_zmod]
  rfl

/-- The `N × M` DFT submatrix `B` with columns `S_{N, k_1}, …, S_{N, k_M}` (``). -/
noncomputable def dftSubmatrix (N : ℕ) {M : ℕ} (k : Fin M → Fin N) : Matrix (Fin N) (Fin M) ℂ :=
  Matrix.of fun n i ↦ dftAtom N (k i : ℤ) (n : ℤ)

theorem dftSubmatrix_def (N : ℕ) {M : ℕ} (k : Fin M → Fin N) :
    dftSubmatrix N k = Matrix.of fun (n : Fin N) (i : Fin M) ↦ dftAtom N (k i : ℤ) (n : ℤ) := by
  rfl

@[simp]
theorem dftSubmatrix_apply (N : ℕ) {M : ℕ} (k : Fin M → Fin N) (n : Fin N) (i : Fin M) :
    dftSubmatrix N k n i = dftAtom N (k i : ℤ) (n : ℤ) := by rfl

/-- Mutual orthogonality of distinct DFT columns: for injective `k`, `Bᴴ * B = N • I_M`. -/
theorem conjTranspose_dftSubmatrix_mul_self (N : ℕ) [NeZero N] {M : ℕ} {k : Fin M → Fin N}
    (hk : Function.Injective k) :
    (dftSubmatrix N k)ᴴ * dftSubmatrix N k = (N : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dftSubmatrix_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hsum : (∑ n : Fin N, star (dftAtom N (k i₁ : ℤ) (n : ℤ)) * dftAtom N (k i₂ : ℤ) (n : ℤ)) =
      ∑ x : ZMod N, ZMod.stdAddChar (x * ((k i₂ : ZMod N) - (k i₁ : ZMod N))) := by
    rw [← (ZMod.finEquiv N).toEquiv.sum_comp]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [dftAtom_eq_stdAddChar, dftAtom_eq_stdAddChar, star_stdAddChar_apply,
      ← AddChar.map_add_eq_mul, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ZMod.finEquiv_apply]
    congr 1; simp only [Int.cast_natCast]; ring
  rw [hsum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  by_cases h : i₁ = i₂
  · subst h; simp
  · have hne : (k i₂ : ZMod N) - (k i₁ : ZMod N) ≠ 0 := by
      rw [sub_ne_zero]; intro heq; have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt (k i₂).2, ZMod.val_natCast_of_lt (k i₁).2] at hv
      exact h (hk (Fin.ext hv.symm))
    simp [h, hne]

/-- Orthogonality of the full DFT synthesis matrix: `Aᴴ * A = N • I_N`. -/
theorem conjTranspose_dftSynthMatrix_mul_self (N : ℕ) [NeZero N] :
    (dftSynthMatrix N)ᴴ * dftSynthMatrix N = (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [show dftSynthMatrix N = dftSubmatrix N id by ext; simp]
  exact conjTranspose_dftSubmatrix_mul_self N Function.injective_id

/-- Orthogonality of the divisor-ordered DFT matrix: `A_NPMᴴ * A_NPM = N • I_N`. -/
theorem conjTranspose_dftNPMMatrix_mul_self (N : ℕ) [NeZero N] :
    (dftNPMMatrix N)ᴴ * dftNPMMatrix N = (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  rw [show dftNPMMatrix N = dftSubmatrix N (dftNPMPerm N) by
    rw [dftNPMMatrix_eq_submatrix_dftSynthMatrix]; ext; simp]
  exact conjTranspose_dftSubmatrix_mul_self N (dftNPMPerm N).injective

/-- For injective `k : Fin M → Fin N` (`N ≥ 1`), `dftSubmatrix N k` has full column rank `M`. -/
theorem rank_dftSubmatrix (N : ℕ) [NeZero N] {M : ℕ} {k : Fin M → Fin N}
    (hk : Function.Injective k) : (dftSubmatrix N k).rank = M := by
  have hN := mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero (R := ℂ).mpr (NeZero.ne N))
  rw [← Matrix.rank_conjTranspose_mul_self, conjTranspose_dftSubmatrix_mul_self N hk,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ hN, Matrix.rank_one, Fintype.card_fin]

/-- Factorization `G_N^M = B * Bᴴ` of the circulant matrix of a sum of DFT atoms (``). -/
theorem circulant_sum_dftAtom_eq_mul_conjTranspose (N : ℕ) [NeZero N] {M : ℕ}
    (k : Fin M → Fin N) :
    Matrix.circulant (fun n : Fin N ↦ ∑ i : Fin M, dftAtom N (k i : ℤ) (n : ℤ)) =
      dftSubmatrix N k * (dftSubmatrix N k)ᴴ := by
  ext r c
  simp only [Matrix.circulant_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    dftSubmatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dftAtom_eq_stdAddChar, dftAtom_eq_stdAddChar, dftAtom_eq_stdAddChar,
    star_stdAddChar_apply, ← AddChar.map_add_eq_mul]; congr 1
  have hsub : (((r - c : Fin N) : ℤ) : ZMod N) = (r.1 : ZMod N) - (c.1 : ZMod N) := by
    rw [Int.cast_natCast, Fin.sub_def, ZMod.natCast_mod, Nat.cast_add,
      Nat.cast_sub (le_of_lt c.2), ZMod.natCast_self, zero_sub, neg_add_eq_sub]
  rw [hsub]; simp only [Int.cast_natCast]; ring

/-- **Theorem 1** (``): for `N ≥ 1` and injective `k : Fin M → Fin N`, the circulant
matrix of `x(n) = ∑_{i=1}^M S_{N, k_i}(n)` has rank `M`. -/
theorem rank_circulant_sum_dftAtom (N : ℕ) [NeZero N] {M : ℕ} {k : Fin M → Fin N}
    (hk : Function.Injective k) :
    (Matrix.circulant (fun n : Fin N ↦ ∑ i : Fin M, dftAtom N (k i : ℤ) (n : ℤ))).rank = M := by
  rw [circulant_sum_dftAtom_eq_mul_conjTranspose N k, Matrix.rank_self_mul_conjTranspose,
    rank_dftSubmatrix N hk]

/-- Columns within a single DFT divisor block satisfy `A_{p_i}ᴴ * A_{p_i} = N • I_{φ(p_i)}`. -/
theorem conjTranspose_dftNPMBlock_mul_self (N : ℕ) [NeZero N] (i : Fin N.divisors.card) :
    (dftNPMBlock N i)ᴴ * dftNPMBlock N i =
      (N : ℂ) • (1 : Matrix (Fin (divisorOrderEmb N i).totient)
        (Fin (divisorOrderEmb N i).totient) ℂ) := by
  ext j₁ j₂
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, dftNPMMatrix_def,
    assembleNPM_apply_equiv, Matrix.smul_apply, Matrix.one_apply,
    (divisorIndexEquiv N).injective.eq_iff, Sigma.mk.inj_iff, true_and, heq_eq_eq] using
    congrArg (fun A ↦ A (divisorIndexEquiv N ⟨i, j₁⟩) (divisorIndexEquiv N ⟨i, j₂⟩))
      (conjTranspose_dftNPMMatrix_mul_self N)

/-- Columns from distinct DFT divisor blocks are orthogonal (`A_{p_{i₁}}ᴴ * A_{p_{i₂}} = 0`). -/
theorem conjTranspose_dftNPMBlock_mul_eq_zero (N : ℕ) [NeZero N]
    {i₁ i₂ : Fin N.divisors.card} (hne : i₁ ≠ i₂) :
    (dftNPMBlock N i₁)ᴴ * dftNPMBlock N i₂ = 0 := by
  ext j₁ j₂
  have hsig : (⟨i₁, j₁⟩ : Σ i, Fin (divisorOrderEmb N i).totient) ≠ ⟨i₂, j₂⟩ :=
    fun heq ↦ hne (congrArg Sigma.fst heq)
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, dftNPMMatrix_def,
    assembleNPM_apply_equiv, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    (divisorIndexEquiv N).injective.eq_iff, ite_eq_right hsig, mul_zero, Matrix.zero_apply] using
    congrArg (fun A ↦ A (divisorIndexEquiv N ⟨i₁, j₁⟩) (divisorIndexEquiv N ⟨i₂, j₂⟩))
      (conjTranspose_dftNPMMatrix_mul_self N)

/-- The divisor-reordered DFT matrix `dftNPMMatrix N` is a Nested Periodic Matrix (``).
-/
theorem isNestedPeriodicMatrix_dftNPMMatrix (N : ℕ) [NeZero N] :
    IsNestedPeriodicMatrix N (dftNPMBlock N) (dftNPMMatrix N) := by
  rw [dftNPMMatrix_def]
  refine isNestedPeriodicMatrix_of_block_orthogonal (dftNPMBlock N) ?_
    (fun hne ↦ conjTranspose_dftNPMBlock_mul_eq_zero N hne) fun i j ↦ ?_
  · intro i
    have hN := mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero (R := ℂ).mpr (NeZero.ne N))
    rw [← Matrix.rank_conjTranspose_mul_self, conjTranspose_dftNPMBlock_mul_self N i,
      Matrix.rank_smul_of_mem_nonZeroDivisors _ hN, Matrix.rank_one, Fintype.card_fin]
  · let p := divisorOrderEmb N i
    have : NeZero p := ⟨(divisorOrderEmb_pos i).ne'⟩
    rw [show (extendPeriodic fun n : Fin N ↦ dftNPMBlock N i n j) =
        dftAtom p (coprimeOrderEmb p (divisorOrderEmb_pos i) j : ℤ) from funext fun m ↦ by
      rw [extendPeriodic_def, dftNPMBlock_apply, dftAtom_eq_stdAddChar, dftAtom_eq_stdAddChar,
        toNat_emod_cast_zmod (divisorOrderEmb_dvd i)]]
    exact dftAtom_periodic p _

/-! ### Section III-B: Ramanujan Period Transform (RPT) matrix and Remark 1 -/

/-- Summing `S_{p, k}(n)` over `k ∈ coprimeSet p` gives `ramanujanSeq p n` (`bare_jrnl.tex`). -/
theorem sum_coprimeSet_dftAtom_eq_ramanujanSeq (p : ℕ) [NeZero p] (n : ℤ) :
    (∑ k ∈ coprimeSet p, dftAtom p (k : ℤ) n) = ramanujanSeq p n := by
  have hp1 : 1 ≤ p := NeZero.pos p
  rcases eq_or_lt_of_le hp1 with rfl | hp2
  · rw [show coprimeSet 1 = {1} by ext k; simp [mem_coprimeSet_iff]; omega,
      Finset.sum_singleton, dftAtom_eq_stdAddChar, ramanujanSeq_def, ZMod.ramanujanSum_modOne]
    exact (congrArg ZMod.stdAddChar (Subsingleton.elim _ (0 : ZMod 1))).trans
      (AddChar.map_zero_eq_one _)
  · rw [ramanujanSeq_def, ZMod.ramanujanSum_eq_sum_coprime, coprimeSet_def,
      show (Finset.Icc 1 p).filter (Nat.Coprime · p) = (Finset.range p).filter (Nat.Coprime · p) by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
        exact ⟨fun ⟨⟨_, hkp⟩, hc⟩ ↦
            ⟨lt_of_le_of_ne hkp (by rintro rfl; rw [Nat.coprime_self] at hc; omega), hc⟩,
          fun ⟨hkp, hc⟩ ↦
            ⟨⟨Nat.pos_of_ne_zero (by rintro rfl; rw [Nat.coprime_zero_left] at hc; omega),
              le_of_lt hkp⟩, hc⟩⟩]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [dftAtom_eq_stdAddChar, Int.cast_natCast, mul_comm]

private lemma sum_totient_coprimeOrderEmb {p : ℕ} (hp : 1 ≤ p) {α : Type*} [AddCommMonoid α]
    (g : ℕ → α) : (∑ j : Fin p.totient, g (coprimeOrderEmb p hp j)) = ∑ m ∈ coprimeSet p, g m :=
  Finset.sum_bij (fun j _ ↦ coprimeOrderEmb p hp j) (fun j _ ↦ coprimeOrderEmb_mem hp j)
    (fun _ _ _ _ h ↦ (coprimeOrderEmb p hp).injective h)
    (fun m hm ↦ by
      have hr : m ∈ Set.range (coprimeOrderEmb p hp) := by
        rw [coprimeOrderEmb_def, Finset.range_orderEmbOfFin]; exact hm
      rcases hr with ⟨j, rfl⟩; exact ⟨j, Finset.mem_univ j, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Adding all `φ(p_i)` columns of `dftNPMBlock N i` yields `ramanujanSeq p_i` (`bare_jrnl.tex`). -/
theorem sum_dftNPMBlock_row_eq_ramanujanSeq (N : ℕ) (i : Fin N.divisors.card) (n : Fin N) :
    (∑ j : Fin (divisorOrderEmb N i).totient, dftNPMBlock N i n j) =
      @ramanujanSeq (divisorOrderEmb N i) ⟨(divisorOrderEmb_pos i).ne'⟩ (n : ℤ) := by
  let p := divisorOrderEmb N i
  have : NeZero p := ⟨(divisorOrderEmb_pos i).ne'⟩
  simp only [dftNPMBlock_apply]
  rw [sum_totient_coprimeOrderEmb (divisorOrderEmb_pos i) (fun m ↦ dftAtom p (m : ℤ) (n : ℤ)),
    sum_coprimeSet_dftAtom_eq_ramanujanSeq]

/-- `ramanujanSeq p` takes integer values given by `ZMod.intRamanujanSum p n`. -/
theorem ramanujanSeq_eq_intCast (p : ℕ) [NeZero p] (n : ℤ) :
    ramanujanSeq p n = (ZMod.intRamanujanSum p n : ℂ) := by
  rw [ramanujanSeq_def, ZMod.ramanujanSum_intCast_eq_intRamanujanSum]

/-- `ramanujanSeq p` is periodic with period `p`. -/
theorem ramanujanSeq_periodic (p : ℕ) [NeZero p] :
    Function.Periodic (ramanujanSeq p) (p : ℤ) := fun n ↦ by simp [ramanujanSeq_def]

/-- The `p × p` circulant matrix of `ramanujanSeq p` has rank `φ(p)` (`bare_jrnl.tex`, line 391). -/
theorem rank_circulant_ramanujanSeq (p : ℕ) [NeZero p] :
    (Matrix.circulant (fun n : Fin p ↦ ramanujanSeq p (n : ℤ))).rank = p.totient := by
  rw [show (fun n : Fin p ↦ ramanujanSeq p (n : ℤ)) =
      fun n : Fin p ↦ ∑ j : Fin p.totient, dftAtom p (coprimeModFin p j : ℤ) (n : ℤ) by
    ext n; rw [← sum_coprimeSet_dftAtom_eq_ramanujanSeq p (n : ℤ),
      ← sum_totient_coprimeOrderEmb (NeZero.pos p) (fun m ↦ dftAtom p (m : ℤ) (n : ℤ))]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [dftAtom_eq_stdAddChar, Int.cast_natCast, coprimeModFin_cast_zmod]]
  exact rank_circulant_sum_dftAtom p (coprimeModFin p).injective

private noncomputable def rptRootVec (N : ℕ) (i : Fin N.divisors.card) :
    Fin (divisorOrderEmb N i).totient → ℂ :=
  let p := divisorOrderEmb N i
  have : NeZero p := ⟨(divisorOrderEmb_pos i).ne'⟩
  fun r ↦ ZMod.stdAddChar (-(coprimeOrderEmb p (divisorOrderEmb_pos i) r : ZMod p))

private lemma injective_rptRootVec (N : ℕ) (i : Fin N.divisors.card) :
    Function.Injective (rptRootVec N i) := by
  let p := divisorOrderEmb N i
  have : NeZero p := ⟨(divisorOrderEmb_pos i).ne'⟩
  intro r₁ r₂ heq
  have hcast : (((coprimeModFin p r₁).1 : ℕ) : ZMod p) = ((coprimeModFin p r₂).1 : ZMod p) := by
    rw [coprimeModFin_cast_zmod, coprimeModFin_cast_zmod]
    exact neg_inj.mp (injective_stdAddChar_val p heq)
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (coprimeModFin p r₁).2,
    ZMod.val_natCast_of_lt (coprimeModFin p r₂).2] at hval
  exact (coprimeModFin p).injective (Fin.ext hval)

private lemma rptBlock_eq_dftNPMBlock_mul_vandermonde (N : ℕ) (i : Fin N.divisors.card) :
    rptBlock N i = dftNPMBlock N i * Matrix.vandermonde (rptRootVec N i) := by
  let p := divisorOrderEmb N i
  have : NeZero p := ⟨(divisorOrderEmb_pos i).ne'⟩
  ext n j
  rw [rptBlock_apply, Matrix.mul_apply, ← sum_coprimeSet_dftAtom_eq_ramanujanSeq p ((n : ℤ) - j),
    ← sum_totient_coprimeOrderEmb (divisorOrderEmb_pos i)
      (fun m ↦ dftAtom p (m : ℤ) ((n : ℤ) - j))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [dftNPMBlock_apply, Matrix.vandermonde_apply, dftAtom_eq_stdAddChar, dftAtom_eq_stdAddChar]
  dsimp only [rptRootVec]; rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]
  congr 1; simp only [Int.cast_sub, Int.cast_natCast, nsmul_eq_mul]; ring

/-- Each RPT block `rptBlock N i` has rank `φ(p_i)` (`bare_jrnl.tex`, ``). -/
theorem rank_rptBlock (N : ℕ) [NeZero N] (i : Fin N.divisors.card) :
    (rptBlock N i).rank = (divisorOrderEmb N i).totient := by
  have hdet := Matrix.det_vandermonde_ne_zero_iff.mpr (injective_rptRootVec N i)
  rw [rptBlock_eq_dftNPMBlock_mul_vandermonde, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ hdet]
  exact (isNestedPeriodicMatrix_dftNPMMatrix N).rank_block i

/-- Distinct RPT divisor blocks are mutually orthogonal (`B_{p_{i₁}}ᴴ * B_{p_{i₂}} = 0`). -/
theorem conjTranspose_rptBlock_mul_eq_zero (N : ℕ) [NeZero N]
    {i₁ i₂ : Fin N.divisors.card} (hne : i₁ ≠ i₂) :
    (rptBlock N i₁)ᴴ * rptBlock N i₂ = 0 := by
  rw [rptBlock_eq_dftNPMBlock_mul_vandermonde N i₁, rptBlock_eq_dftNPMBlock_mul_vandermonde N i₂,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (dftNPMBlock N i₁)ᴴ,
    conjTranspose_dftNPMBlock_mul_eq_zero N hne, Matrix.zero_mul, Matrix.mul_zero]

/-- RPT and DFT divisor blocks span the exact same divisor subspace `s_{p_i}`. -/
theorem divisorSubspace_rptBlock_eq_dftNPMBlock (N : ℕ) (i : Fin N.divisors.card) :
    divisorSubspace N (rptBlock N) i = divisorSubspace N (dftNPMBlock N) i := by
  obtain ⟨u, hu⟩ : IsUnit (Matrix.vandermonde (rptRootVec N i)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      ((Matrix.det_vandermonde_ne_zero_iff.mpr (injective_rptRootVec N i)).isUnit)
  have hsp : ∀ A : Matrix (Fin N) (Fin (divisorOrderEmb N i).totient) ℂ,
      Submodule.span ℂ (Set.range fun j n ↦ A n j) = LinearMap.range A.mulVecLin :=
    fun A ↦ (Matrix.range_mulVecLin A).symm
  rw [divisorSubspace_def, divisorSubspace_def, hsp, hsp, rptBlock_eq_dftNPMBlock_mul_vandermonde]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    exact ⟨Matrix.vandermonde (rptRootVec N i) *ᵥ v, by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨(↑u⁻¹ : Matrix _ _ ℂ) *ᵥ v, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← hu]
    rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- The Ramanujan Period Transform (RPT) matrix `rptMatrix N` is a Nested Periodic Matrix. -/
theorem isNestedPeriodicMatrix_rptMatrix (N : ℕ) [NeZero N] :
    IsNestedPeriodicMatrix N (rptBlock N) (rptMatrix N) := by
  rw [rptMatrix_def]
  refine isNestedPeriodicMatrix_of_block_orthogonal (rptBlock N) (rank_rptBlock N)
    (fun hne ↦ conjTranspose_rptBlock_mul_eq_zero N hne) fun i j m ↦ ?_
  let p := divisorOrderEmb N i
  have : NeZero p := ⟨(divisorOrderEmb_pos i).ne'⟩
  have hext : ∀ z : ℤ, extendPeriodic (fun n : Fin N ↦ rptBlock N i n j) z =
      ramanujanSeq p (z - (j : ℤ)) := fun z ↦ by
    rw [extendPeriodic_def, rptBlock_apply, ramanujanSeq_def, ramanujanSeq_def]
    congr 1; rw [Int.cast_sub, Int.cast_sub, toNat_emod_cast_zmod (divisorOrderEmb_dvd i)]
  rw [hext, hext, add_sub_right_comm]; exact ramanujanSeq_periodic p (m - j)

/-- **Remark 1** (``): for `p ∣ N` and `k ∈ \hat{U}_p`, `dim(ccsSubspace N p k) = 2`. -/
theorem finrank_ccsSubspace {N p k : ℕ} [NeZero N] (hp : p ∣ N)
    (hk : k ∈ strictCoprimeHalfSet p) :
    Module.finrank ℂ (ccsSubspace N p k) = 2 := by
  rcases mem_strictCoprimeHalfSet_iff.mp hk with ⟨hp2, ⟨hk1, hk_half⟩, hcop⟩
  have hp_pos : 0 < p := by omega
  have : NeZero p := ⟨hp_pos.ne'⟩
  have h2k_lt : 2 * k < p := lt_of_le_of_ne (by omega) fun heq ↦ by
    have := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl ⟨2, by omega⟩; omega
  have hq_pos : 0 < N / p := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hp) hp_pos
  let c₁ : Fin N := ⟨(N / p) * k, (Nat.mul_lt_mul_of_pos_left (by omega) hq_pos).trans_eq
    (Nat.div_mul_cancel hp)⟩
  let c₂ : Fin N := ⟨(N / p) * (p - k), (Nat.mul_lt_mul_of_pos_left (by omega) hq_pos).trans_eq
    (Nat.div_mul_cancel hp)⟩
  have hc_ne : c₁ ≠ c₂ := fun heq ↦ by
    have := Nat.eq_of_mul_eq_mul_left hq_pos (Fin.ext_iff.mp heq); omega
  let idx : Fin 2 → Fin N := ![c₁, c₂]
  have hidx_inj : Function.Injective idx := by
    intro a b hab; fin_cases a <;> fin_cases b <;>
      first | rfl | exact absurd hab hc_ne | exact absurd hab.symm hc_ne
  have hspan_eq : ccsSubspace N p k = Submodule.span ℂ (Set.range (dftSubmatrix N idx).col) := by
    rw [ccsSubspace_def]; congr 1; ext v
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two]
    have h0 : (dftSubmatrix N idx).col 0 = dftVec N p (k : ℤ) := funext fun n ↦ by
      simpa [Matrix.col_apply, idx, c₁, Nat.cast_mul] using dftAtom_div_mul hp (k : ℤ) (n : ℤ)
    have h1 : (dftSubmatrix N idx).col 1 = dftVec N p ((p : ℤ) - (k : ℤ)) := funext fun n ↦ by
      have hm : (((N / p) * (p - k) : ℕ) : ℤ) = ((N / p : ℕ) : ℤ) * ((p : ℤ) - (k : ℤ)) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      simpa [Matrix.col_apply, idx, c₂, hm] using dftAtom_div_mul hp ((p : ℤ) - (k : ℤ)) (n : ℤ)
    rw [h0, h1]; tauto
  rw [hspan_eq, ← Matrix.rank_eq_finrank_span_cols, rank_dftSubmatrix N hidx_inj]

/-- **Remark 1** (``): for `p_i ≥ 3`, `s_{p_i} = ⨆_{k ∈ \hat{U}_{p_i}} v_{p_i, k}`. -/
theorem divisorSubspace_dftNPMBlock_eq_biSup_ccsSubspace {N : ℕ} (i : Fin N.divisors.card)
    (hp3 : 3 ≤ divisorOrderEmb N i) :
    divisorSubspace N (dftNPMBlock N) i =
      ⨆ k ∈ strictCoprimeHalfSet (divisorOrderEmb N i),
        ccsSubspace N (divisorOrderEmb N i) k := by
  set p := divisorOrderEmb N i
  have hp_pos := divisorOrderEmb_pos i
  refine le_antisymm ?_ (iSup₂_le fun k hk ↦ ?_)
  · rw [divisorSubspace_def, Submodule.span_le]
    rintro v ⟨j, rfl⟩; set m := coprimeOrderEmb p hp_pos j
    have hm_cop := coprimeOrderEmb_mem hp_pos j
    change (fun n : Fin N ↦ dftNPMBlock N i n j) ∈
      (⨆ k ∈ strictCoprimeHalfSet p, ccsSubspace N p k : Submodule ℂ (Fin N → ℂ))
    rw [show (fun n : Fin N ↦ dftNPMBlock N i n j) = dftVec N p (m : ℤ) by ext n; simp [m, p]]
    by_cases hm_half : m ∈ strictCoprimeHalfSet p
    · refine Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm_half ?_)
      rw [ccsSubspace_def]; exact Submodule.subset_span (Set.mem_insert _ _)
    · rcases mem_coprimeSet_iff.mp hm_cop with ⟨⟨hm1, hmp⟩, hcop⟩
      have hc : m.Coprime p := hcop
      have hm_lt : m < p := lt_of_le_of_ne hmp fun h ↦ by rw [h, Nat.coprime_self] at hc; omega
      have hm_gt : p / 2 < m := by
        by_contra hle
        exact hm_half (mem_strictCoprimeHalfSet_iff.mpr ⟨by omega, ⟨hm1, by omega⟩, hcop⟩)
      have hcop' : Nat.Coprime (p - m) p := (Nat.coprime_self_sub_left (le_of_lt hm_lt)).mpr hcop
      have hk_half : p - m ∈ strictCoprimeHalfSet p := by
        rw [mem_strictCoprimeHalfSet_iff]; refine ⟨by omega, ⟨by omega, ?_⟩, hcop'⟩
        by_cases hmid : p = 2 * (p - m)
        · have := Nat.eq_one_of_dvd_coprimes hcop' dvd_rfl ⟨2, by omega⟩; omega
        · omega
      refine Submodule.mem_iSup_of_mem (p - m) (Submodule.mem_iSup_of_mem hk_half ?_)
      rw [ccsSubspace_def, show (p : ℤ) - ((p - m : ℕ) : ℤ) = (m : ℤ) by omega]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  · rcases mem_strictCoprimeHalfSet_iff.mp hk with ⟨_, ⟨hk1, hk_half⟩, hcop⟩
    rw [ccsSubspace_def, Submodule.span_le]
    have hmem : ∀ m ∈ coprimeSet p, dftVec N p (m : ℤ) ∈ divisorSubspace N (dftNPMBlock N) i :=
      fun m hm ↦ by
        have hr : m ∈ Set.range (coprimeOrderEmb p hp_pos) := by
          rw [coprimeOrderEmb_def, Finset.range_orderEmbOfFin]; exact hm
        rcases hr with ⟨j, rfl⟩; rw [divisorSubspace_def]
        exact Submodule.subset_span ⟨j, by ext n; simp [p]⟩
    rintro v (rfl | rfl)
    · exact hmem k (mem_coprimeSet_iff.mpr ⟨⟨hk1, by omega⟩, hcop⟩)
    · rw [show (p : ℤ) - (k : ℤ) = ((p - k : ℕ) : ℤ) from (Nat.cast_sub (by omega)).symm]
      exact hmem (p - k) (mem_coprimeSet_iff.mpr
        ⟨⟨by omega, by omega⟩, (Nat.coprime_self_sub_left (by omega)).mpr hcop⟩)

end Papers.arxiv_2107_06173
