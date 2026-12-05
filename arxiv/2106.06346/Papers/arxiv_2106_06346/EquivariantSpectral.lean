module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihong Xia, Tingjie Zhou, "Symmetry in
   n-body problem via group representations", arXiv:2106.06346,
   https://arxiv.org/abs/2106.06346. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06346.GroupRepresentations
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.Irreducible

/-!
# Equivariant Spectral Decomposition and Trace Equations

This module formalizes Section 3.1 (`The Technique from the Representation Theory`) of Zhihong Xia
and Tingjie Zhou, *Symmetry in $n$-body problem via group representations* (`arXiv:2106.06346`),
under standard Lean axioms.

## Main declarations

* `eigenspace_invariant_of_commute`: if a matrix `H` commutes with every matrix `D A` of a group
  representation `D`, then each eigenspace of `H` is `D`-invariant.
* `exists_real_eigenbasis_invariant_of_commute`: a real symmetric matrix `H` commuting with a real
  representation `D` admits an orthonormal eigenbasis with `D`-invariant eigenspaces.
* `charpoly_conj_eq`, `det_conj_eq`, `trace_conj_eq`, `trace_mul_and_charpoly_of_conj_diagonal`:
  conjugation invariance of `charpoly`, `det`, and `trace`, together with exact block-trace and
  characteristic-polynomial identities for matrices simultaneously conjugate to a diagonal matrix
  and block-diagonal representation.
* `exists_irrep_eigenbasis_and_trace_formula`: if a real symmetric matrix `H` commutes with a real
  representation `D` of a finite group `G`, there exists an invertible complex change-of-basis
  matrix `P` simultaneously diagonalizing `H` and block-diagonalizing `D.toComplex` into
  irreducible blocks with eigenvalues $\mu_k$ of `H`, yielding
  $\mathrm{Tr}(H \mathscr{D}(A)) = \sum_k \mu_k \chi_{k}(A)$ for every $A \in G$.

## Source correspondence

* Section 3.1 (`main_rev.tex`, lines 472–577):
  `eigenspace_invariant_of_commute`, `exists_real_eigenbasis_invariant_of_commute`,
  `exists_irrep_eigenbasis_and_trace_formula`, `trace_mul_and_charpoly_of_conj_diagonal`.
-/

@[expose] public section

namespace Papers.arxiv_2106_06346

open scoped BigOperators Matrix Polynomial

/-! ### Section 3.1: Equivariant Eigenspaces and Simultaneous Irreducible Reduction -/

/-- If a matrix `H` commutes with `D A` for all `A ∈ G`, then the `μ`-eigenspace of `H`
(acting on `Fin n → K`) is invariant under every `D A`. -/
theorem eigenspace_invariant_of_commute {G K : Type*} [Group G] [Field K] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) K) (D : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (hcomm : ∀ A : G, H * (D A).1 = (D A).1 * H) (μ : K) (A : G)
    {φ : Fin n → K} (hφ : φ ∈ Module.End.eigenspace (Matrix.mulVecLin H) μ) :
    (D A).1 *ᵥ φ ∈ Module.End.eigenspace (Matrix.mulVecLin H) μ := by
  rw [Module.End.mem_eigenspace_iff] at hφ ⊢
  change H *ᵥ ((D A).1 *ᵥ φ) = μ • ((D A).1 *ᵥ φ)
  have hHφ : H *ᵥ φ = μ • φ := hφ
  rw [Matrix.mulVec_mulVec, hcomm A, ← Matrix.mulVec_mulVec, hHφ, Matrix.mulVec_smul]

/-- Complexification preserves matrix commutation: if `H * D A = D A * H` over `ℝ`, then the
same holds for the complexified matrix `H.map Complex.ofRealHom` and `D.toComplex A`. -/
theorem map_commute_toComplex {G : Type*} [Group G] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (D : RealMatRep G n)
    (hcomm : ∀ A : G, H * (D A).1 = (D A).1 * H) (A : G) :
    H.map Complex.ofRealHom * (D.toComplex A).1 =
      (D.toComplex A).1 * H.map Complex.ofRealHom := by
  rw [RealMatRep.toComplex_apply_val]
  ext i j
  have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => (M i j : ℂ)) (hcomm A)
  simpa [Matrix.mul_apply] using hij

/-- A real symmetric matrix `H` commuting with a real representation `D` admits an orthonormal
eigenbasis over `ℝ` grouped by eigenspaces, each eigenspace carrying a `D`-invariant
subrepresentation. -/
theorem exists_real_eigenbasis_invariant_of_commute {G : Type*} [Group G] {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (D : RealMatRep G n)
    (hcomm : ∀ A : G, H * (D A).1 = (D A).1 * H) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
      (lam : Fin n → ℝ),
      (∀ i, H *ᵥ (b i : Fin n → ℝ) = lam i • (b i : Fin n → ℝ)) ∧
      (∀ μ : ℝ, ∀ A : G, ∀ φ ∈ Module.End.eigenspace (Matrix.mulVecLin H) μ,
        (D A).1 *ᵥ φ ∈ Module.End.eigenspace (Matrix.mulVecLin H) μ) := by
  have hHerm : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH
  refine ⟨hHerm.eigenvectorBasis, hHerm.eigenvalues, fun i => ?_,
    fun μ A φ hφ => eigenspace_invariant_of_commute H D hcomm μ A hφ⟩
  simpa using hHerm.mulVec_eigenvectorBasis i

/-- Conjugation by an invertible matrix `P` preserves `charpoly`, `det`, and `trace`. -/
theorem charpoly_conj_eq {K : Type*} [Field K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) (M : Matrix (Fin n) (Fin n) K) :
    (P.1 * M * (P⁻¹).1).charpoly = M.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

theorem det_conj_eq {K : Type*} [Field K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) (M : Matrix (Fin n) (Fin n) K) :
    (P.1 * M * (P⁻¹).1).det = M.det := by
  rw [Matrix.det_mul, Matrix.det_mul]
  have hinv : P.1.det * (P⁻¹).1.det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv P, Matrix.det_one]
  calc
    P.1.det * M.det * (P⁻¹).1.det = M.det * (P.1.det * (P⁻¹).1.det) := by ring
    _ = M.det := by rw [hinv, mul_one]

theorem trace_conj_eq {K : Type*} [Field K] {n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin n) K) (M : Matrix (Fin n) (Fin n) K) :
    Matrix.trace (P.1 * M * (P⁻¹).1) = Matrix.trace M := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- For a matrix `H` conjugate via `P` to a diagonal matrix `diagonal d`, and a representation `D`
conjugate via `P` to a block-diagonal sum `blk`, if `d` is constant on each block with value `μ i`,
then `Tr(H * D(A)) = ∑ i, μ i * Tr(blk i A)` and `H.charpoly` factors over the blocks. -/
theorem trace_mul_and_charpoly_of_conj_diagonal {G K : Type*} [Group G] [Field K] {n : ℕ}
    (H : Matrix (Fin n) (Fin n) K) (D : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (P : Matrix.GeneralLinearGroup (Fin n) K)
    (d : Fin n → K)
    (hH_diag : P.1 * H * (P⁻¹).1 = Matrix.diagonal d)
    {k : ℕ} {deg : Fin k → ℕ} (hsum : ∑ i, deg i = n)
    (blk : ∀ i : Fin k, G →* Matrix.GeneralLinearGroup (Fin (deg i)) K)
    (μ : Fin k → K)
    (hD_blk : ∀ A : G,
      P.1 * (D A).1 * (P⁻¹).1 =
        Matrix.reindex (sigmaFinEquiv deg |>.trans (finCongr hsum))
          (sigmaFinEquiv deg |>.trans (finCongr hsum))
          (Matrix.blockDiagonal' fun i => (blk i A).1))
    (hd_const : ∀ (i : Fin k) (j : Fin (deg i)),
      d ((sigmaFinEquiv deg |>.trans (finCongr hsum)) ⟨i, j⟩) = μ i) :
    (∀ A : G,
      Matrix.trace (H * (D A).1) = ∑ i : Fin k, μ i * Matrix.trace (blk i A).1) ∧
    H.charpoly = ∏ i : Fin k, (Polynomial.X - Polynomial.C (μ i)) ^ deg i := by
  let e : (Σ i : Fin k, Fin (deg i)) ≃ Fin n :=
    (sigmaFinEquiv deg).trans (finCongr hsum)
  constructor
  · intro A
    have hconj : Matrix.trace (H * (D A).1) =
        Matrix.trace ((P.1 * H * (P⁻¹).1) * (P.1 * (D A).1 * (P⁻¹).1)) := by
      have hmul : (P.1 * H * (P⁻¹).1) * (P.1 * (D A).1 * (P⁻¹).1) =
          P.1 * (H * (D A).1) * (P⁻¹).1 := by
        have hinv : (P⁻¹).1 * P.1 = 1 := Units.inv_mul P
        calc
          (P.1 * H * (P⁻¹).1) * (P.1 * (D A).1 * (P⁻¹).1)
              = P.1 * H * ((P⁻¹).1 * P.1) * (D A).1 * (P⁻¹).1 := by
                simp only [Matrix.mul_assoc]
          _ = P.1 * (H * (D A).1) * (P⁻¹).1 := by
                rw [hinv, Matrix.mul_one]
                simp only [Matrix.mul_assoc]
      rw [hmul, trace_conj_eq]
    rw [hconj, hH_diag, hD_blk A]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← ((sigmaFinEquiv deg).trans (finCongr hsum)).sum_comp]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Equiv.symm_apply_apply, Matrix.blockDiagonal'_apply_eq, hd_const i j]
  · have hcp : H.charpoly = (Matrix.diagonal d).charpoly := by
      rw [← hH_diag, charpoly_conj_eq]
    rw [hcp, Matrix.charpoly_diagonal, ← ((sigmaFinEquiv deg).trans (finCongr hsum)).prod_comp]
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hconst : ∀ j : Fin (deg i),
        (Polynomial.X - Polynomial.C (d (((sigmaFinEquiv deg).trans (finCongr hsum)) ⟨i, j⟩))) =
          Polynomial.X - Polynomial.C (μ i) := fun j => by
      rw [hd_const i j]
    simp only [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Any `G`-subrepresentation `S` splits into an internal direct sum of irreducible
subrepresentations (by Maschke's theorem and strong induction on dimension). -/
private theorem exists_irreducible_direct_sum_subrep {G : Type*} [Group G] [Finite G] {n : ℕ}
    (D : RealMatRep G n) :
    ∀ (m : ℕ) (S : Subrepresentation D.toComplex.toRepresentation),
      Module.finrank ℂ S.toSubmodule = m →
      ∃ (k : ℕ) (U : Fin k → Subrepresentation D.toComplex.toRepresentation),
        (∀ i, U i ≤ S) ∧
        (∀ i, (U i).toRepresentation.IsIrreducible) ∧
        iSupIndep (fun i => (U i).toSubmodule) ∧
        (⨆ i, (U i).toSubmodule) = S.toSubmodule := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hm
    by_cases hm0 : m = 0
    · subst hm0
      refine ⟨0, Fin.elim0, ?_, ?_, ?_, ?_⟩
      · intro i; exact i.elim0
      · intro i; exact i.elim0
      · simp [iSupIndep]
      · rw [iSup_of_empty]
        exact ((Submodule.finrank_eq_zero (R := ℂ)).mp hm).symm
    · have hS_nt : Nontrivial S.toSubmodule := by
        rw [← Module.finrank_pos_iff (R := ℂ)]
        exact Nat.pos_of_ne_zero (hm ▸ hm0)
      obtain ⟨U₀, hU₀_ne, hU₀_irr⟩ :=
        Representation.exists_isIrreducible_subrepresentation S.toRepresentation
      obtain ⟨W₀, hU₀W₀⟩ := exists_isCompl U₀
      let incl : Subrepresentation S.toRepresentation →
          Subrepresentation D.toComplex.toRepresentation := fun T =>
        { toSubmodule := T.toSubmodule.map S.toSubmodule.subtype
          apply_mem_toSubmodule := fun A w ⟨u, hu, hwu⟩ => by
            rw [← hwu]
            exact ⟨S.toRepresentation A u, T.apply_mem_toSubmodule A hu, rfl⟩ }
      let U := incl U₀
      let W := incl W₀
      have hU_le : U ≤ S := fun _ ⟨u, _, h⟩ => h ▸ u.2
      have hW_le : W ≤ S := fun _ ⟨u, _, h⟩ => h ▸ u.2
      let eU : U₀.toRepresentation.Equiv U.toRepresentation :=
        { toLinearEquiv :=
            { toFun := fun u => ⟨u.1.1, ⟨u.1, u.2, rfl⟩⟩
              invFun := fun w =>
                ⟨⟨w.1, hU_le w.2⟩, by
                  obtain ⟨u, hu, hwu⟩ := Submodule.mem_map.mp w.2
                  have hu_eq : u = ⟨w.1, hU_le w.2⟩ := Subtype.ext hwu
                  rw [← hu_eq]
                  exact hu⟩
              left_inv := fun _ => by ext; rfl
              right_inv := fun _ => by ext; rfl
              map_add' := fun _ _ => by ext; rfl
              map_smul' := fun _ _ => by ext; rfl }
          isIntertwining' := fun _ => by ext; rfl }
      have hU_irr : U.toRepresentation.IsIrreducible :=
        Representation.isIrreducible_of_linearEquiv eU.toLinearEquiv
          (fun g v => (LinearMap.congr_fun (eU.toIntertwiningMap.isIntertwining' g) v).symm)
          hU₀_irr
      have hUW_disj : Disjoint U.toSubmodule W.toSubmodule := by
        rw [disjoint_iff, Submodule.eq_bot_iff]
        rintro x ⟨⟨u, hu, rfl⟩, ⟨w, hw, hw_eq⟩⟩
        have huw : u = w := Subtype.ext hw_eq.symm
        rw [← huw] at hw
        have hbot : u ∈ (U₀ ⊓ W₀).toSubmodule := ⟨hu, hw⟩
        rw [hU₀W₀.inf_eq_bot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hbot
        simp [hbot]
      have hUW_sup : U.toSubmodule ⊔ W.toSubmodule = S.toSubmodule := by
        apply le_antisymm
        · exact sup_le (Subrepresentation.toSubmodule_le_toSubmodule.mpr hU_le)
            (Subrepresentation.toSubmodule_le_toSubmodule.mpr hW_le)
        · intro x hx
          have htop : (⟨x, hx⟩ : S.toSubmodule) ∈ (U₀ ⊔ W₀).toSubmodule := by
            rw [hU₀W₀.sup_eq_top, Subrepresentation.toSubmodule_top]
            trivial
          rw [Subrepresentation.toSubmodule_sup, Submodule.mem_sup] at htop
          obtain ⟨u, hu, w, hw, huw⟩ := htop
          rw [Submodule.mem_sup]
          exact ⟨u.1, ⟨u, hu, rfl⟩, w.1, ⟨w, hw, rfl⟩, congrArg Subtype.val huw⟩
      have hW_fin : Module.finrank ℂ W.toSubmodule < m := by
        have hdim := Submodule.finrank_sup_add_finrank_inf_eq U.toSubmodule W.toSubmodule
        have hbot0 : Module.finrank ℂ (⊥ : Submodule ℂ (Fin n → ℂ)) = 0 := by simp
        rw [hUW_sup, hUW_disj.eq_bot, hbot0, add_zero, hm] at hdim
        have hU_pos : 0 < Module.finrank ℂ U.toSubmodule := hU_irr.finrank_pos
        omega
      obtain ⟨k', U', hU'_le, hU'_irr, hU'_ind, hU'_sup⟩ :=
        ih (Module.finrank ℂ W.toSubmodule) hW_fin W rfl
      let Ures : Fin (k' + 1) → Subrepresentation D.toComplex.toRepresentation :=
        Fin.cases U U'
      refine ⟨k' + 1, Ures, ?_, ?_, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact hU_le
        | succ j => exact (hU'_le j).trans hW_le
      · intro i
        cases i using Fin.cases with
        | zero => exact hU_irr
        | succ j => exact hU'_irr j
      · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
        intro s x hxs hsum i hi
        have hsum_split : (if (0 : Fin (k' + 1)) ∈ s then x 0 else 0) +
            ∑ j ∈ s.erase 0, x j = 0 := by
          by_cases h0 : (0 : Fin (k' + 1)) ∈ s
          · rw [ite_eq_left h0, Finset.add_sum_erase s x h0]
            exact hsum
          · rw [ite_eq_right h0, zero_add, Finset.erase_eq_of_notMem h0]
            exact hsum
        have h0_mem : (if (0 : Fin (k' + 1)) ∈ s then x 0 else 0) ∈ U.toSubmodule := by
          split_ifs with h0
          · exact hxs 0 h0
          · exact U.toSubmodule.zero_mem
        have htail_mem : (∑ j ∈ s.erase 0, x j) ∈ W.toSubmodule := by
          refine Submodule.sum_mem _ fun j hj => ?_
          have hj_ne : j ≠ 0 := (Finset.mem_erase.mp hj).1
          have hj_s : j ∈ s := (Finset.mem_erase.mp hj).2
          cases j using Fin.cases with
          | zero => exact (hj_ne rfl).elim
          | succ j' => exact hU'_le j' (hxs (Fin.succ j') hj_s)
        have h0_eq : (if (0 : Fin (k' + 1)) ∈ s then x 0 else 0) = 0 := by
          have hmemW : (if (0 : Fin (k' + 1)) ∈ s then x 0 else 0) ∈ W.toSubmodule := by
            have heq : (if (0 : Fin (k' + 1)) ∈ s then x 0 else 0) = - ∑ j ∈ s.erase 0, x j :=
              eq_neg_of_add_eq_zero_left hsum_split
            rw [heq]
            exact W.toSubmodule.neg_mem htail_mem
          exact (Submodule.disjoint_def.mp hUW_disj) _ h0_mem hmemW
        have htail_eq : ∑ j ∈ s.erase 0, x j = 0 := by
          rw [h0_eq, zero_add] at hsum_split
          exact hsum_split
        have htail_zero : ∀ j ∈ s.erase 0, x j = 0 := by
          let s' : Finset (Fin k') :=
            (s.erase 0).preimage Fin.succ (fun a _ b _ h => Fin.succ_inj.mp h)
          have hsum' : ∑ j' ∈ s', x (Fin.succ j') = 0 := by
            rw [Finset.sum_preimage Fin.succ (s.erase 0)
              (fun a _ b _ h => Fin.succ_inj.mp h) x (fun j hj hnr => by
                exfalso
                apply hnr
                cases j using Fin.cases with
                | zero => exact ((Finset.mem_erase.mp hj).1 rfl).elim
                | succ j' => exact ⟨j', rfl⟩)]
            exact htail_eq
          have hind' := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hU'_ind s'
            (fun j' => x (Fin.succ j'))
            (fun j' hj' => hxs (Fin.succ j') (Finset.mem_erase.mp (Finset.mem_preimage.mp hj')).2)
            hsum'
          intro j hj
          cases j using Fin.cases with
          | zero => exact ((Finset.mem_erase.mp hj).1 rfl).elim
          | succ j' => exact hind' j' (Finset.mem_preimage.mpr hj)
        cases i using Fin.cases with
        | zero =>
          simpa [hi] using h0_eq
        | succ i' =>
          exact htail_zero (Fin.succ i') (Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i', hi⟩)
      · have hsup_eq : (⨆ i : Fin (k' + 1), (Ures i).toSubmodule) =
            (Ures 0).toSubmodule ⊔ ⨆ j : Fin k', (Ures (Fin.succ j)).toSubmodule := by
          apply le_antisymm
          · refine iSup_le fun i => ?_
            cases i using Fin.cases with
            | zero => exact le_sup_left
            | succ j =>
              exact (le_iSup (fun j => (Ures (Fin.succ j)).toSubmodule) j).trans le_sup_right
          · refine sup_le (le_iSup (fun i => (Ures i).toSubmodule) 0) ?_
            exact iSup_le fun j => le_iSup (fun i => (Ures i).toSubmodule) (Fin.succ j)
        rw [hsup_eq]
        change U.toSubmodule ⊔ ⨆ j : Fin k', (U' j).toSubmodule = S.toSubmodule
        rw [hU'_sup, hUW_sup]

/-- Complete equivariant spectral decomposition: any real symmetric matrix `H`
commuting with a real representation `D` of a finite group `G` admits an invertible complex matrix
`P` that simultaneously diagonalizes `H` into blocks corresponding to irreducible constituents
`blk i` of `D.toComplex`, yielding the exact trace formula
`Tr(H * D(A)) = ∑ i, μ i * χ(blk i)(A)` for every `A ∈ G`. -/
theorem exists_irrep_eigenbasis_and_trace_formula {G : Type*} [Group G] [Finite G] {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (D : RealMatRep G n)
    (hcomm : ∀ A : G, H * (D A).1 = (D A).1 * H) :
    ∃ (k : ℕ) (deg : Fin k → ℕ) (hsum : ∑ i, deg i = n)
      (blk : ∀ i : Fin k, MatRep G (deg i)) (μ : Fin k → ℝ)
      (P : Matrix.GeneralLinearGroup (Fin n) ℂ),
      (∀ i, IsIrreducibleMatRep (blk i)) ∧
      (∀ i, H.charpoly.IsRoot (μ i)) ∧
      (P.1 * (H.map Complex.ofRealHom) * (P⁻¹).1 =
        Matrix.diagonal (fun idx =>
          ((μ ((sigmaFinEquiv deg |>.trans (finCongr hsum)).symm idx).1 : ℝ) : ℂ))) ∧
      (∀ A : G, P.1 * (D.toComplex A).1 * (P⁻¹).1 =
        Matrix.reindex (sigmaFinEquiv deg |>.trans (finCongr hsum))
          (sigmaFinEquiv deg |>.trans (finCongr hsum))
          (Matrix.blockDiagonal' fun i => (blk i A).1)) ∧
      (∀ A : G, ((Matrix.trace (H * (D A).1) : ℝ) : ℂ) =
        ∑ i : Fin k, (μ i : ℂ) * matCharacter (blk i) A) := by
  have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let HC : Matrix (Fin n) (Fin n) ℂ := H.map Complex.ofRealHom
  have hHerm : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH
  have hcommC : ∀ A : G, HC * (D.toComplex A).1 = (D.toComplex A).1 * HC :=
    map_commute_toComplex H D hcomm
  -- Distinct real eigenvalues of `H`
  let evList : List ℝ := (List.ofFn hHerm.eigenvalues).dedup
  let K : ℕ := evList.length
  let ν : Fin K → ℝ := fun a => evList.get a
  have hν_inj : Function.Injective ν := by
    intro a b hab
    exact (List.Nodup.get_inj_iff (List.nodup_dedup _)).mp hab
  have hν_mem : ∀ j : Fin n, ∃ a : Fin K, ν a = hHerm.eigenvalues j := by
    intro j
    have hmem : hHerm.eigenvalues j ∈ evList :=
      List.mem_dedup.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
    obtain ⟨idx, hget⟩ := List.mem_iff_get.mp hmem
    exact ⟨idx, hget⟩
  have hν_root : ∀ a : Fin K, H.charpoly.IsRoot (ν a) := by
    intro a
    have hmem : ν a ∈ evList := List.get_mem _ _
    rw [List.mem_dedup, List.mem_ofFn] at hmem
    obtain ⟨j, hj⟩ := hmem
    rw [← hj]
    have hcp : H.charpoly = ∏ i, (Polynomial.X - Polynomial.C (hHerm.eigenvalues i)) := by
      simpa using hHerm.charpoly_eq
    rw [hcp, Polynomial.IsRoot.def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  -- Eigenspace subrepresentations indexed by `a : Fin K`
  let E : Fin K → Subrepresentation D.toComplex.toRepresentation := fun a =>
    { toSubmodule := Module.End.eigenspace (Matrix.mulVecLin HC) (ν a : ℂ)
      apply_mem_toSubmodule := fun A v hv =>
        eigenspace_invariant_of_commute HC D.toComplex hcommC (ν a : ℂ) A hv }
  have hE_ind : iSupIndep (fun a => (E a).toSubmodule) :=
    (Module.End.eigenspaces_iSupIndep (Matrix.mulVecLin HC)).comp
      (fun a b hab => hν_inj (Complex.ofReal_injective hab))
  have hE_sup : (⨆ a : Fin K, (E a).toSubmodule) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let bR := hHerm.eigenvectorBasis
    let bC : Fin n → (Fin n → ℂ) := fun j r => (bR j r : ℂ)
    let c : Fin n → ℂ := fun j => ∑ r, (bR j r : ℂ) * v r
    have hv_eq : v = ∑ j : Fin n, c j • bC j := by
      funext r
      let vRe : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun s => (v s).re)
      let vIm : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun s => (v s).im)
      have hRe := bR.sum_repr' vRe
      have hIm := bR.sum_repr' vIm
      have hRe_r := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x r) hRe
      have hIm_r := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x r) hIm
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, vRe,
        vIm] at hRe_r hIm_r
      apply Complex.ext
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.re_sum,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, c, bC]
        simpa [mul_comm] using hRe_r.symm
      · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Complex.im_sum,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, c, bC]
        simpa [mul_comm] using hIm_r.symm
    rw [hv_eq]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    obtain ⟨a, ha⟩ := hν_mem j
    refine Submodule.mem_iSup_of_mem a ?_
    rw [Module.End.mem_eigenspace_iff]
    funext r
    have hmul : H *ᵥ (bR j : Fin n → ℝ) = hHerm.eigenvalues j • (bR j : Fin n → ℝ) := by
      simpa using hHerm.mulVec_eigenvectorBasis j
    have hmul_r := congrArg (fun w : Fin n → ℝ => (w r : ℂ)) hmul
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum,
      Complex.ofReal_mul] at hmul_r
    change (∑ x, (H r x : ℂ) * (bR j x : ℂ)) = (ν a : ℂ) * (bR j r : ℂ)
    simpa [ha] using hmul_r
  -- Decompose each `E a` into irreducibles
  have hdec : ∀ a : Fin K,
      ∃ (k_a : ℕ) (U_a : Fin k_a → Subrepresentation D.toComplex.toRepresentation),
        (∀ i, U_a i ≤ E a) ∧
        (∀ i, (U_a i).toRepresentation.IsIrreducible) ∧
        iSupIndep (fun i => (U_a i).toSubmodule) ∧
        (⨆ i, (U_a i).toSubmodule) = (E a).toSubmodule :=
    fun a => exists_irreducible_direct_sum_subrep D (Module.finrank ℂ (E a).toSubmodule) (E a) rfl
  choose k_a U_a hUa_le hUa_irr hUa_ind hUa_sup using hdec
  -- Flatten `Σ a : Fin K, Fin (k_a a)` via `sigmaFinEquiv`
  let k : ℕ := ∑ a : Fin K, k_a a
  let eIdx : (Σ a : Fin K, Fin (k_a a)) ≃ Fin k := sigmaFinEquiv k_a
  let U : Fin k → Subrepresentation D.toComplex.toRepresentation :=
    fun i => U_a (eIdx.symm i).1 (eIdx.symm i).2
  let μ : Fin k → ℝ := fun i => ν (eIdx.symm i).1
  have hU_irr : ∀ i, (U i).toRepresentation.IsIrreducible := fun i =>
    hUa_irr (eIdx.symm i).1 (eIdx.symm i).2
  have hU_eig : ∀ i, ∀ v ∈ (U i).toSubmodule, HC *ᵥ v = (μ i : ℂ) • v := by
    intro i v hv
    have hvE := hUa_le (eIdx.symm i).1 (eIdx.symm i).2 hv
    exact Module.End.mem_eigenspace_iff.mp hvE
  have hU_root : ∀ i, H.charpoly.IsRoot (μ i) := fun i => hν_root (eIdx.symm i).1
  have hU_ind : iSupIndep (fun i => (U i).toSubmodule) := by
    let U' : (Σ a : Fin K, Fin (k_a a)) → Submodule ℂ (Fin n → ℂ) :=
      fun p => (U_a p.1 p.2).toSubmodule
    have hU'_ind : iSupIndep U' := by
      rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
      intro s x hxs hsum p hp
      let a := p.1
      have hEa_zero : ∑ q ∈ s.filter (fun q => q.1 = a), x q = 0 := by
        have hfib : ∀ b : Fin K, (∑ q ∈ s.filter (fun q => q.1 = b), x q) ∈ (E b).toSubmodule :=
          fun b => Submodule.sum_mem _ fun q hq => by
            obtain ⟨hqs, hqb⟩ := Finset.mem_filter.mp hq
            have : q.1 = b := hqb
            rw [← this]
            exact hUa_le q.1 q.2 (hxs q hqs)
        have htot : ∑ b : Fin K, ∑ q ∈ s.filter (fun q => q.1 = b), x q = 0 := by
          rw [← Finset.sum_fiberwise s Sigma.fst x] at hsum
          exact hsum
        exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hE_ind Finset.univ
          (fun b => ∑ q ∈ s.filter (fun q => q.1 = b), x q) (fun b _ => hfib b) htot a
          (Finset.mem_univ a)
      let f_a : Fin (k_a a) → (Σ b : Fin K, Fin (k_a b)) := fun j => ⟨a, j⟩
      have hf_inj : Function.Injective f_a := fun j₁ j₂ h => by cases h; rfl
      let sa : Finset (Fin (k_a a)) :=
        (s.filter (fun q => q.1 = a)).preimage f_a (fun _ _ _ _ h => hf_inj h)
      let xa : Fin (k_a a) → (Fin n → ℂ) := fun j => x ⟨a, j⟩
      have hxa_mem : ∀ j ∈ sa, xa j ∈ (U_a a j).toSubmodule := fun j hj =>
        hxs ⟨a, j⟩ (Finset.mem_filter.mp (Finset.mem_preimage.mp hj)).1
      have hsum_a : ∑ j ∈ sa, xa j = 0 := by
        rw [← hEa_zero, Finset.sum_preimage f_a (s.filter (fun q => q.1 = a))
          (fun _ _ _ _ h => hf_inj h) x (fun q hq hnr => by
            exfalso
            apply hnr
            rcases q with ⟨b, j⟩
            obtain ⟨_, hqa⟩ := Finset.mem_filter.mp hq
            dsimp only at hqa
            subst hqa
            exact ⟨j, rfl⟩)]
      have ha_all := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp (hUa_ind a) sa xa
        hxa_mem hsum_a
      have hp_mem : p.2 ∈ sa :=
        Finset.mem_preimage.mpr (Finset.mem_filter.mpr ⟨hp, rfl⟩)
      exact ha_all p.2 hp_mem
    have hEq : (fun i => (U i).toSubmodule) = U' ∘ eIdx.symm := rfl
    rw [hEq]
    exact hU'_ind.comp eIdx.symm.injective
  have hU_sup : (⨆ i : Fin k, (U i).toSubmodule) = ⊤ := by
    rw [← hE_sup]
    apply le_antisymm
    · refine iSup_le fun i => ?_
      exact (Subrepresentation.toSubmodule_le_toSubmodule.mpr
        (hUa_le (eIdx.symm i).1 (eIdx.symm i).2)).trans
        (le_iSup (fun a => (E a).toSubmodule) (eIdx.symm i).1)
    · refine iSup_le fun a => ?_
      rw [← hUa_sup a]
      refine iSup_le fun j => ?_
      have hi : eIdx.symm (eIdx ⟨a, j⟩) = ⟨a, j⟩ := eIdx.symm_apply_apply _
      have hmem : (U_a a j).toSubmodule = (U (eIdx ⟨a, j⟩)).toSubmodule := by
        dsimp [U]
        rw [hi]
      rw [hmem]
      exact le_iSup (fun i => (U i).toSubmodule) (eIdx ⟨a, j⟩)
  have hU_int : DirectSum.IsInternal (fun i => (U i).toSubmodule) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hU_ind hU_sup
  -- Construct bases on each `U i` and collect them into a basis `B` of `Fin n → ℂ`
  let deg : Fin k → ℕ := fun i => Module.finrank ℂ (U i).toSubmodule
  let bU : ∀ i : Fin k, Module.Basis (Fin (deg i)) ℂ (U i).toSubmodule :=
    fun i => Module.finBasis ℂ (U i).toSubmodule
  let B : Module.Basis (Σ i : Fin k, Fin (deg i)) ℂ (Fin n → ℂ) :=
    hU_int.collectedBasis bU
  have hsum : ∑ i : Fin k, deg i = n := by
    have hcard : Fintype.card (Σ i : Fin k, Fin (deg i)) = n := by
      have hr := Module.finrank_eq_card_basis B
      simpa [Module.finrank_fin_fun] using hr.symm
    simpa [Fintype.card_sigma, Fintype.card_fin] using hcard
  let eBlock : (Σ i : Fin k, Fin (deg i)) ≃ Fin n :=
    (sigmaFinEquiv deg).trans (finCongr hsum)
  let BFin : Module.Basis (Fin n) ℂ (Fin n → ℂ) := B.reindex eBlock
  let φ : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := BFin.equivFun
  let P : Matrix.GeneralLinearGroup (Fin n) ℂ :=
    Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv φ)
  have hP_mulVec : ∀ v, P.1 *ᵥ v = φ v := fun v => by
    change Matrix.toLin' P.1 v = φ v
    have hlin : Matrix.toLin' P.1 =
        (Matrix.GeneralLinearGroup.toLin P : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) := rfl
    rw [hlin, MulEquiv.apply_symm_apply]
    rfl
  have hPinv_mulVec : ∀ v, (P⁻¹).1 *ᵥ v = φ.symm v := fun v => by
    change Matrix.toLin' (P⁻¹).1 v = φ.symm v
    have hlin : Matrix.toLin' (P⁻¹).1 =
        (Matrix.GeneralLinearGroup.toLin (P⁻¹) : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) := rfl
    rw [hlin, map_inv, MulEquiv.apply_symm_apply]
    rfl
  have hconj_apply : ∀ (M : Matrix (Fin n) (Fin n) ℂ) (idx : Fin n),
      (P.1 * M * (P⁻¹).1) *ᵥ (Pi.single idx 1) = φ (M *ᵥ BFin idx) := by
    intro M idx
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have h1 : (P⁻¹).1 *ᵥ Pi.single idx 1 = BFin idx := by
      rw [hPinv_mulVec]
      simp [φ]
    rw [h1, hP_mulVec]
  -- Define irreducible `MatRep` blocks `blk i` from `U i` via `bU i`
  let blk : ∀ i : Fin k, MatRep G (deg i) := fun i =>
    { toFun A :=
        ⟨LinearMap.toMatrix (bU i) (bU i) ((U i).toRepresentation A),
         LinearMap.toMatrix (bU i) (bU i) ((U i).toRepresentation A⁻¹),
         by
           rw [← LinearMap.toMatrix_comp, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel,
             map_one, Module.End.one_eq_id, LinearMap.toMatrix_id],
         by
           rw [← LinearMap.toMatrix_comp, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel,
             map_one, Module.End.one_eq_id, LinearMap.toMatrix_id]⟩
      map_one' := Units.ext (by simp [Module.End.one_eq_id])
      map_mul' A B := Units.ext (by
        change LinearMap.toMatrix (bU i) (bU i) ((U i).toRepresentation (A * B)) =
          LinearMap.toMatrix (bU i) (bU i) ((U i).toRepresentation A) *
            LinearMap.toMatrix (bU i) (bU i) ((U i).toRepresentation B)
        rw [map_mul, Module.End.mul_eq_comp]
        exact LinearMap.toMatrix_comp (bU i) (bU i) (bU i)
          ((U i).toRepresentation A) ((U i).toRepresentation B)) }
  have hblk_irr : ∀ i, IsIrreducibleMatRep (blk i) := by
    intro i
    rw [isIrreducibleMatRep_iff_isIrreducible (blk i)]
    let e_i : (U i).toRepresentation.Equiv (blk i).toRepresentation :=
      { toLinearEquiv := (bU i).equivFun
        isIntertwining' := fun A => by
          apply LinearMap.ext
          intro v
          exact (LinearMap.toMatrix_mulVec_repr (bU i) (bU i) ((U i).toRepresentation A) v).symm }
    have hirr_u : (U i).toRepresentation.IsIrreducible := hU_irr i
    have hdeg_pos : 0 < deg i := by
      simpa [deg] using hirr_u.finrank_pos
    have : Nonempty (Fin (deg i)) := ⟨⟨0, hdeg_pos⟩⟩
    have : Nontrivial (Fin (deg i) → ℂ) := inferInstance
    refine ⟨fun S => ?_⟩
    let S' : Subrepresentation (U i).toRepresentation :=
      { toSubmodule := S.toSubmodule.comap (bU i).equivFun.toLinearMap
        apply_mem_toSubmodule := fun A v hv => by
          have hint : (bU i).equivFun ((U i).toRepresentation A v) =
              (blk i).toRepresentation A ((bU i).equivFun v) :=
            LinearMap.congr_fun (e_i.toIntertwiningMap.isIntertwining' A) v
          change (bU i).equivFun ((U i).toRepresentation A v) ∈ S.toSubmodule
          rw [hint]
          exact S.apply_mem_toSubmodule A hv }
    rcases hirr_u.eq_bot_or_eq_top S' with hbot | htop
    · left
      apply Subrepresentation.toSubmodule_injective
      rw [Subrepresentation.toSubmodule_bot, eq_bot_iff]
      intro w hw
      have hw' : (bU i).equivFun.symm w ∈ S'.toSubmodule := by
        change (bU i).equivFun ((bU i).equivFun.symm w) ∈ S.toSubmodule
        rwa [(bU i).equivFun.apply_symm_apply]
      rw [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hw'
      rw [← (bU i).equivFun.apply_symm_apply w, hw', map_zero]
      rfl
    · right
      apply Subrepresentation.toSubmodule_injective
      rw [Subrepresentation.toSubmodule_top, eq_top_iff]
      intro w _
      have hw' : (bU i).equivFun.symm w ∈ S'.toSubmodule := by
        rw [htop, Subrepresentation.toSubmodule_top]
        trivial
      change (bU i).equivFun ((bU i).equivFun.symm w) ∈ S.toSubmodule at hw'
      rwa [(bU i).equivFun.apply_symm_apply] at hw'
  have hBFin_apply : ∀ idx : Fin n,
      BFin idx = (bU (eBlock.symm idx).1 (eBlock.symm idx).2 : Fin n → ℂ) := by
    intro idx
    change (B.reindex eBlock) idx = _
    rw [Module.Basis.reindex_apply]
    change (hU_int.collectedBasis bU) (eBlock.symm idx) = _
    rw [hU_int.collectedBasis_coe]
  have hφB : ∀ idx : Fin n, φ (BFin idx) = Pi.single idx (1 : ℂ) := by
    intro idx
    funext s
    change BFin.equivFun (BFin idx) s = (Pi.single idx (1 : ℂ) : Fin n → ℂ) s
    rw [BFin.equivFun_self, Pi.single_apply]
    simp [eq_comm]
  have hH_diag : P.1 * HC * (P⁻¹).1 =
      Matrix.diagonal (fun idx => (μ (eBlock.symm idx).1 : ℂ)) := by
    apply Matrix.toLin'.injective
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro idx
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Pi.basisFun_apply]
    rw [hconj_apply HC idx, Matrix.diagonal_mulVec_single]
    have hB_mem : BFin idx ∈ (U (eBlock.symm idx).1).toSubmodule := by
      rw [hBFin_apply idx]
      exact (bU (eBlock.symm idx).1 (eBlock.symm idx).2).2
    rw [hU_eig (eBlock.symm idx).1 _ hB_mem, map_smul, hφB idx]
    funext s
    simp [Pi.single_apply]
  have hD_blk : ∀ A : G, P.1 * (D.toComplex A).1 * (P⁻¹).1 =
      Matrix.reindex eBlock eBlock (Matrix.blockDiagonal' fun i => (blk i A).1) := by
    intro A
    apply Matrix.toLin'.injective
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro idx
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Pi.basisFun_apply]
    rw [hconj_apply ((D.toComplex A).1) idx]
    set p := eBlock.symm idx
    have hB_eq : BFin idx = (bU p.1 p.2 : Fin n → ℂ) := hBFin_apply idx
    have hDA_mem : (D.toComplex A).1 *ᵥ (bU p.1 p.2 : Fin n → ℂ) =
        (((U p.1).toRepresentation A) (bU p.1 p.2) : Fin n → ℂ) := rfl
    let c : Fin (deg p.1) → ℂ :=
      fun r => (bU p.1).repr (((U p.1).toRepresentation A) (bU p.1 p.2)) r
    have hU_repr : ((U p.1).toRepresentation A) (bU p.1 p.2) =
        ∑ r : Fin (deg p.1), c r • bU p.1 r :=
      ((bU p.1).sum_repr _).symm
    have hB_sum : φ ((D.toComplex A).1 *ᵥ BFin idx) =
        ∑ r : Fin (deg p.1), c r • Pi.single (eBlock ⟨p.1, r⟩) (1 : ℂ) := by
      rw [hB_eq, hDA_mem, hU_repr, Submodule.coe_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Submodule.coe_smul, map_smul]
      have hBr : φ ((bU p.1 r : Fin n → ℂ)) = Pi.single (eBlock ⟨p.1, r⟩) (1 : ℂ) := by
        have h1 : ((bU p.1 r : Fin n → ℂ)) = BFin (eBlock ⟨p.1, r⟩) := by
          rw [hBFin_apply]
          have heq : eBlock.symm (eBlock ⟨p.1, r⟩) = ⟨p.1, r⟩ := eBlock.symm_apply_apply _
          rw [heq]
        rw [h1, hφB]
      rw [hBr]
    rw [hB_sum]
    funext s
    rw [Finset.sum_apply, Matrix.mulVec_single_one]
    simp only [Matrix.col_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    by_cases hs : (eBlock.symm s).1 = p.1
    · rcases hs_eq : eBlock.symm s with ⟨i', j'⟩
      have hi' : i' = p.1 := by simpa [hs_eq] using hs
      have hs_eq' : s = eBlock ⟨p.1, hi' ▸ j'⟩ := by
        have h1 : eBlock.symm s = ⟨p.1, hi' ▸ j'⟩ := by
          rw [hs_eq]
          subst hi'
          rfl
        rw [← h1, eBlock.apply_symm_apply]
      have hblk_diag : Matrix.blockDiagonal' (fun i => (blk i A).1) ⟨i', j'⟩ p =
          (blk p.1 A).1 (hi' ▸ j') p.2 := by
        subst hi'
        rw [Matrix.blockDiagonal'_apply_eq]
      have hblk_entry : (blk p.1 A).1 (hi' ▸ j') p.2 = c (hi' ▸ j') :=
        LinearMap.toMatrix_apply (bU p.1) (bU p.1) ((U p.1).toRepresentation A) (hi' ▸ j') p.2
      change (∑ r : Fin (deg p.1), (c r • Pi.single (eBlock ⟨p.1, r⟩) (1 : ℂ)) s) =
        Matrix.blockDiagonal' (fun i => (blk i A).1) ⟨i', j'⟩ p
      rw [hblk_diag, hblk_entry, hs_eq', Finset.sum_eq_single (hi' ▸ j')]
      · simp
      · intro r _ hr
        have hne : eBlock ⟨p.1, hi' ▸ j'⟩ ≠ eBlock ⟨p.1, r⟩ :=
          fun h => hr (by cases eBlock.injective h; rfl)
        simp [hne]
      · intro hj; exact absurd (Finset.mem_univ (hi' ▸ j')) hj
    · change (∑ r : Fin (deg p.1),
          (c r • Pi.single (eBlock ⟨p.1, r⟩) (1 : ℂ)) s) =
        Matrix.blockDiagonal' (fun i => (blk i A).1) (eBlock.symm s) p
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hs, Finset.sum_eq_zero]
      intro r _
      have hne : s ≠ eBlock ⟨p.1, r⟩ := by
        rintro rfl
        apply hs
        simp
      simp [hne]
  refine ⟨k, deg, hsum, blk, μ, P, hblk_irr, hU_root, hH_diag, hD_blk, ?_⟩
  intro A
  have hconj := (trace_mul_and_charpoly_of_conj_diagonal HC D.toComplex P
    (fun idx => (μ (eBlock.symm idx).1 : ℂ)) hH_diag hsum blk (fun i => (μ i : ℂ)) hD_blk
    (fun i j => by simp [eBlock])).1 A
  have htr : Matrix.trace (HC * (D.toComplex A).1) =
      ((Matrix.trace (H * (D A).1) : ℝ) : ℂ) := by
    simp only [HC, RealMatRep.toComplex_apply_val, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.map_apply]
    push_cast
    rfl
  rw [← htr, hconj]
  rfl

end Papers.arxiv_2106_06346
