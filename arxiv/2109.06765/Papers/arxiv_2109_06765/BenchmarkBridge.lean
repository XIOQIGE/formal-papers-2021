module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Heiland and Benjamin Unger,
   "Identification of linear time-invariant systems with Dynamic Mode Decomposition",
   arXiv:2109.06765 (HeiU21-ArXiv.tex), https://arxiv.org/abs/2109.06765.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2109_06765.BlockTriangularSystem
public import Papers.arxiv_2109_06765.ContinuousDmd

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Section 4 Structured Benchmark: Exact-Sampling Span and General DMD Bridge

Formalization of the continuous-to-discrete DMD bridge for the structured $2N$-dimensional
block upper-triangular system `sec4Matrix N` from Section 4 (`lines 767–837`) of Jan Heiland and
Benjamin Unger, *Identification of linear time-invariant systems with Dynamic Mode Decomposition*
(`arXiv:2109.06765`, `HeiU21-ArXiv.tex`).

## Main declarations

- `Papers.arxiv_2109_06765.span_exp_sec4Matrix_eq_sec4ControllabilitySubspace`: Vandermonde
  proof that for $N \ge 1$, $h \ne 0$, $m \ge N$, and full controllability rank $N$, the first $m$
  exact exponential snapshots span $\mathcal{C}(F, x_0)$.
- `Papers.arxiv_2109_06765.sec4Equiv`, `Papers.arxiv_2109_06765.sec4Equiv_def`,
  `Papers.arxiv_2109_06765.sec4MatrixFin`, `Papers.arxiv_2109_06765.sec4MatrixFin_def`,
  `Papers.arxiv_2109_06765.linearFlow_sec4MatrixFin_eq`: reindexing between
  `Fin N ⊕ Fin N` and `Fin (2 * N)`.
- `Papers.arxiv_2109_06765.sec4_rk_controllability_dim_le`: Runge–Kutta controllability
  dimension bound $\dim \mathcal{C}(A_h, x_0) \le N$ for `sec4MatrixFin N`.
- `Papers.arxiv_2109_06765.sec4_exact_sampling_range_eq_controllability`,
  `Papers.arxiv_2109_06765.sec4_exact_sampling_rank_eq`,
  `Papers.arxiv_2109_06765.sec4_exact_sampling_dmd_behavior`: exact column-space, rank-$N$, and
  image/complement/transformation behavior of exact-sampling DMD for arbitrary $N \ge 1$.

## Source correspondence

- `HeiU21-ArXiv.tex`, Section 4 (`lines 767–837`):
  `span_exp_sec4Matrix_eq_sec4ControllabilitySubspace`, `sec4_rk_controllability_dim_le`,
  `sec4_exact_sampling_range_eq_controllability`, `sec4_exact_sampling_rank_eq`,
  `sec4_exact_sampling_dmd_behavior`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_06765

open scoped Matrix

/-! ### 1. Exact-Sampling Span Theorem -/

section ExactSamplingSpan

/-- If `N ≥ 1`, `h ≠ 0`, `m ≥ N`, and `x₀` satisfies the full-controllability condition
(`dim C(sec4Matrix N, x₀) = N`), then the first `m` exact flow snapshots
`i ↦ NormedSpace.exp ((i : ℝ) * h • sec4Matrix N) *ᵥ x₀` span `sec4ControllabilitySubspace N x₀`.
-/
theorem span_exp_sec4Matrix_eq_sec4ControllabilitySubspace {N m : ℕ} (hN : 0 < N) {h : ℝ}
    (hh : h ≠ 0) (hm : N ≤ m) (x₀ : Fin N ⊕ Fin N → ℝ)
    (hdim : Module.finrank ℝ (sec4ControllabilitySubspace N x₀) = N) :
    Submodule.span ℝ
        (Set.range fun j : Fin m ↦
          NormedSpace.exp ((((j : ℕ) : ℝ) * h) • sec4Matrix N) *ᵥ x₀) =
      sec4ControllabilitySubspace N x₀ := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  obtain ⟨h1, _⟩ := (finrank_sec4ControllabilitySubspace_eq_iff (Nat.succ_pos M) x₀).mp hdim
  have hflow_mem (t : ℝ) :
      NormedSpace.exp (t • sec4Matrix (M + 1)) *ᵥ x₀ - x₀ ∈ sec4InvariantImage (M + 1) := by
    have hdiag :
        (-(t / 2)) • sec4Delta (M + 1) =
          Matrix.diagonal fun i : Fin (M + 1) ↦ -(t / 2) * (i : ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hexp :
        NormedSpace.exp ((-(t / 2)) • sec4Delta (M + 1)) =
          Matrix.diagonal fun i : Fin (M + 1) ↦ Real.exp (-(t / 2) * (i : ℝ)) := by
      rw [hdiag, Matrix.exp_diagonal]
      congr 1; ext i; rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
    have happly_inl (i : Fin (M + 1)) :
        (NormedSpace.exp (t • sec4Matrix (M + 1)) *ᵥ x₀) (Sum.inl i) =
          x₀ (Sum.inl i) + 4 * (1 - Real.exp (-(t / 2) * (i : ℝ))) * x₀ (Sum.inr i) := by
      rw [exp_sec4Matrix, Matrix.fromBlocks_mulVec, Sum.elim_inl, Pi.add_apply, Matrix.one_mulVec,
        Matrix.smul_mulVec, Pi.smul_apply, Matrix.sub_mulVec, Matrix.one_mulVec, hexp,
        Pi.sub_apply, Matrix.mulVec_diagonal, nsmul_eq_mul, Nat.cast_ofNat]
      change x₀ (Sum.inl i) + 4 * (x₀ (Sum.inr i) -
          Real.exp (-(t / 2) * (i : ℝ)) * x₀ (Sum.inr i)) = _
      ring
    have happly_inr (i : Fin (M + 1)) :
        (NormedSpace.exp (t • sec4Matrix (M + 1)) *ᵥ x₀) (Sum.inr i) =
          Real.exp (-(t / 2) * (i : ℝ)) * x₀ (Sum.inr i) := by
      rw [exp_sec4Matrix, Matrix.fromBlocks_mulVec, Sum.elim_inr, Pi.add_apply, Matrix.zero_mulVec,
        Pi.zero_apply, zero_add, hexp, Matrix.mulVec_diagonal]
      rfl
    refine ⟨fun j hj ↦ ?_, fun j ↦ ?_⟩
    · rw [Pi.sub_apply, happly_inr, hj]
      simp
    · rw [Pi.sub_apply, Pi.sub_apply, happly_inl, happly_inr]
      ring
  have hS_le :
      Submodule.span ℝ
          (Set.range fun j : Fin m ↦
            NormedSpace.exp ((((j : ℕ) : ℝ) * h) • sec4Matrix (M + 1)) *ᵥ x₀) ≤
        Submodule.span ℝ {x₀} ⊔ sec4InvariantImage (M + 1) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    dsimp only
    have hsplit :
        NormedSpace.exp ((((j : ℕ) : ℝ) * h) • sec4Matrix (M + 1)) *ᵥ x₀ =
          x₀ + (NormedSpace.exp ((((j : ℕ) : ℝ) * h) • sec4Matrix (M + 1)) *ᵥ x₀ - x₀) := by
      abel
    rw [hsplit]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x₀))
      (Submodule.mem_sup_right (hflow_mem (((j : ℕ) : ℝ) * h)))
  have hC_le :
      sec4ControllabilitySubspace (M + 1) x₀ ≤
        Submodule.span ℝ {x₀} ⊔ sec4InvariantImage (M + 1) := by
    rw [sec4ControllabilitySubspace_eq_span, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    dsimp only
    rcases eq_or_ne (k : ℕ) 0 with hk | hk
    · rw [hk, pow_zero, Matrix.one_mulVec]
      exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self x₀)
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [hr]
      exact Submodule.mem_sup_right (sec4Matrix_pow_succ_mulVec_mem (M + 1) r x₀)
  have hfin_sup :
      Module.finrank ℝ ↥(Submodule.span ℝ {x₀} ⊔ sec4InvariantImage (M + 1) :
          Submodule ℝ (Fin (M + 1) ⊕ Fin (M + 1) → ℝ)) ≤ M + 1 := by
    have h1' : Module.finrank ℝ ↥(Submodule.span ℝ {x₀}) ≤ 1 := by
      simpa using finrank_span_le_card ({x₀} : Set (Fin (M + 1) ⊕ Fin (M + 1) → ℝ))
    have h2' : Module.finrank ℝ ↥(sec4InvariantImage (M + 1)) = M := finrank_sec4InvariantImage M
    have hle := Submodule.finrank_add_le_finrank_add_finrank
      (Submodule.span ℝ {x₀}) (sec4InvariantImage (M + 1))
    linarith
  have hC_eq_sup :
      sec4ControllabilitySubspace (M + 1) x₀ =
        Submodule.span ℝ {x₀} ⊔ sec4InvariantImage (M + 1) := by
    have hle_fin :
        Module.finrank ℝ ↥(Submodule.span ℝ {x₀} ⊔ sec4InvariantImage (M + 1) :
            Submodule ℝ (Fin (M + 1) ⊕ Fin (M + 1) → ℝ)) ≤
          Module.finrank ℝ ↥(sec4ControllabilitySubspace (M + 1) x₀) := by
      rw [hdim]
      exact hfin_sup
    exact Submodule.eq_of_le_of_finrank_eq hC_le
      (le_antisymm (Submodule.finrank_mono hC_le) hle_fin)
  rw [hC_eq_sup]
  refine le_antisymm hS_le (sup_le ?_ ?_)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine Submodule.subset_span ⟨⟨0, by omega⟩, ?_⟩
    simp [Matrix.one_mulVec]
  · set S :=
      Submodule.span ℝ
        (Set.range fun j : Fin m ↦
          NormedSpace.exp ((((j : ℕ) : ℝ) * h) • sec4Matrix (M + 1)) *ᵥ x₀)
    have hx₀_S : x₀ ∈ S := Submodule.subset_span ⟨⟨0, by omega⟩, by simp [Matrix.one_mulVec]⟩
    intro w hw
    let a : Fin (M + 1) → ℝ := fun j ↦ Real.exp (-(h / 2) * (j : ℝ))
    let c : Fin M → ℝ := fun j ↦ x₀ (Sum.inr j.succ)
    let V : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := (Matrix.vandermonde a)ᵀ
    have ha_inj : Function.Injective a := by
      intro i j hij
      have harg := Real.exp_injective hij
      have hne : -(h / 2) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hh two_ne_zero)
      exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ hne harg))
    have hV_det : V.det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact Matrix.det_vandermonde_ne_zero_iff.mpr ha_inj
    let B : Matrix (Fin M) (Fin M) ℝ :=
      Matrix.of fun k j ↦ (a j.succ ^ ((k : ℕ) + 1) - 1) * c j
    have hB_det : B.det ≠ 0 := by
      let B0 : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun k j ↦ a j.succ ^ ((k : ℕ) + 1) - 1
      have hB_eq : B = B0 * Matrix.diagonal c := by
        ext k j; simp [B, B0, Matrix.mul_diagonal]
      have hc_prod : (Matrix.diagonal c).det ≠ 0 := by
        rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
        intro j _
        exact h1 j.succ (Nat.succ_ne_zero j.1)
      let V1 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
        Matrix.of fun k j ↦ if j = 0 then V k 0 else V k j - V k 0
      have hV1_det : V1.det = V.det := by
        let E : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
          Matrix.of fun r s ↦ if r = s then 1 else if r = 0 then -1 else 0
        have hV1_eq : V1 = V * E := by
          ext k j
          rw [Matrix.mul_apply]
          by_cases hj : j = 0
          · subst hj
            rw [Finset.sum_eq_single 0]
            · simp [V1, E]
            · intro r _ hr; simp [E, hr]
            · intro h0; exact (h0 (Finset.mem_univ 0)).elim
          · have h0j : (0 : Fin (M + 1)) ≠ j := fun h0 ↦ hj h0.symm
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (M + 1))),
              ← Finset.add_sum_erase (Finset.univ.erase 0) _
                (Finset.mem_erase.mpr ⟨h0j.symm, Finset.mem_univ j⟩)]
            have hrest :
                ∑ r ∈ (Finset.univ.erase (0 : Fin (M + 1))).erase j, V k r * E r j = 0 := by
              refine Finset.sum_eq_zero fun r hr ↦ ?_
              have hrj : r ≠ j := (Finset.mem_erase.mp hr).1
              have hr0 : r ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
              simp [E, hrj, hr0]
            rw [hrest, add_zero]
            have hE0j : E 0 j = -1 := by simp [E, h0j]
            have hEjj : E j j = 1 := by simp [E]
            rw [hE0j, hEjj]
            simp only [V1, Matrix.of_apply, hj, ite_false]
            ring
        have hE_ut : E.IsUpperTriangular := by
          intro r s hrs
          have hlt : (s : ℕ) < (r : ℕ) := hrs
          have hrs' : r ≠ s := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
          have hr0 : r ≠ 0 := fun h ↦ by
            have : (r : ℕ) = 0 := congrArg Fin.val h
            omega
          simp [E, hrs', hr0]
        have hE_det : E.det = 1 := by
          rw [Matrix.det_of_isUpperTriangular hE_ut]
          simp [E]
        rw [hV1_eq, Matrix.det_mul, hE_det, mul_one]
      have hV1_succ :
          V1.det = (Matrix.of fun k j : Fin M ↦ V1 k.succ j.succ).det := by
        rw [Matrix.det_succ_row_zero]
        have hsum_single :
            ∑ j : Fin (M + 1), (-1 : ℝ) ^ (j : ℕ) * V1 0 j *
                (V1.submatrix Fin.succ j.succAbove).det =
              (-1 : ℝ) ^ 0 * V1 0 0 *
                (V1.submatrix Fin.succ (0 : Fin (M + 1)).succAbove).det := by
          refine Finset.sum_eq_single 0 (fun j _ hj ↦ ?_)
            (fun h0 ↦ (h0 (Finset.mem_univ 0)).elim)
          have h0j : V1 0 j = 0 := by simp [V1, V, Matrix.vandermonde_apply, hj]
          simp [h0j]
        rw [hsum_single]
        have hV100 : V1 0 0 = 1 := by simp [V1, V, Matrix.vandermonde_apply]
        rw [pow_zero, one_mul, hV100, one_mul]
        exact congr_arg Matrix.det (by ext; simp [Fin.succAbove_zero])
      have hB0_eq : (Matrix.of fun k j : Fin M ↦ V1 k.succ j.succ) = B0 := by
        ext k j
        simp [V1, V, B0, Matrix.vandermonde_apply, a]
      rw [hB_eq, Matrix.det_mul]
      refine mul_ne_zero ?_ hc_prod
      rw [← hB0_eq]
      intro h0
      rw [h0, hV1_det] at hV1_succ
      exact hV_det hV1_succ
    let u : Fin M → ℝ := Bᵀ⁻¹ *ᵥ (sec4InvariantEquiv M ⟨w, hw⟩)
    have hu_eq : Bᵀ *ᵥ u = sec4InvariantEquiv M ⟨w, hw⟩ := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Bᵀ (Ne.isUnit (by simpa using hB_det)),
        Matrix.one_mulVec]
    let d (k : Fin M) : Fin (M + 1) ⊕ Fin (M + 1) → ℝ :=
      NormedSpace.exp ((((k.1 + 1 : ℕ) : ℝ) * h) • sec4Matrix (M + 1)) *ᵥ x₀ - x₀
    have hd_mem (k : Fin M) : d k ∈ S :=
      Submodule.sub_mem S
        (Submodule.subset_span ⟨⟨k.1 + 1, by omega⟩, rfl⟩) hx₀_S
    have hd_inv (k : Fin M) : d k ∈ sec4InvariantImage (M + 1) := hflow_mem _
    have hw_sum : (⟨w, hw⟩ : sec4InvariantImage (M + 1)) =
        ∑ k : Fin M, u k • (⟨d k, hd_inv k⟩ : sec4InvariantImage (M + 1)) := by
      apply (sec4InvariantEquiv M).injective
      rw [map_sum]
      ext j
      have hj := congrFun hu_eq j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul]
      have hd_apply (k : Fin M) :
          sec4InvariantEquiv M ⟨d k, hd_inv k⟩ j = (a j.succ ^ (k.1 + 1) - 1) * c j := by
        change d k (Sum.inr j.succ) = _
        dsimp only [d]
        have hdiag :
            (-((((k.1 + 1 : ℕ) : ℝ) * h) / 2)) • sec4Delta (M + 1) =
              Matrix.diagonal fun r : Fin (M + 1) ↦
                -((((k.1 + 1 : ℕ) : ℝ) * h) / 2) * (r : ℝ) := by
          ext r s; by_cases hrs : r = s <;> simp [hrs]
        have hexp :
            NormedSpace.exp ((-((((k.1 + 1 : ℕ) : ℝ) * h) / 2)) • sec4Delta (M + 1)) =
              Matrix.diagonal fun r : Fin (M + 1) ↦
                Real.exp (-((((k.1 + 1 : ℕ) : ℝ) * h) / 2) * (r : ℝ)) := by
          rw [hdiag, Matrix.exp_diagonal]
          congr 1; ext r; rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
        rw [Pi.sub_apply, exp_sec4Matrix, Matrix.fromBlocks_mulVec, Sum.elim_inr, Pi.add_apply,
          Matrix.zero_mulVec, Pi.zero_apply, zero_add]
        have harg : -(((k.1 + 1 : ℕ) : ℝ) * h / 2) =
            -((((k.1 + 1 : ℕ) : ℝ) * h) / 2) := rfl
        rw [hexp, Matrix.mulVec_diagonal]
        change Real.exp (-((((k.1 + 1 : ℕ) : ℝ) * h) / 2) * ((j.succ : Fin (M + 1)) : ℝ)) *
            x₀ (Sum.inr j.succ) - x₀ (Sum.inr j.succ) = _
        have heq_arg : -((((k.1 + 1 : ℕ) : ℝ) * h) / 2) * ((j.succ : Fin (M + 1)) : ℝ) =
            ((k.1 + 1 : ℕ) : ℝ) * (-(h / 2) * ((j.succ : Fin (M + 1)) : ℝ)) := by ring
        rw [heq_arg, Real.exp_nat_mul]
        simp only [a, c]
        ring
      simp_rw [hd_apply]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, B, Matrix.of_apply] at hj
      rw [← hj]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hw_eq : w = ∑ k : Fin M, u k • d k := by
      have hval := congrArg Subtype.val hw_sum
      simpa using hval
    rw [hw_eq]
    exact Submodule.sum_mem S fun k _ ↦ Submodule.smul_mem S (u k) (hd_mem k)

end ExactSamplingSpan

/-! ### 2. Reindexed Section 4 System and General DMD Bridge -/

section Section4Bridge

/-- Canonical block-sum equivalence `Fin N ⊕ Fin N ≃ Fin (2 * N)`. -/
def sec4Equiv (N : ℕ) : Fin N ⊕ Fin N ≃ Fin (2 * N) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Definitional unfolding of `sec4Equiv`. -/
theorem sec4Equiv_def (N : ℕ) : sec4Equiv N = finSumFinEquiv.trans (finCongr (by omega)) := rfl

/-- The `2N × 2N` block upper-triangular generator `sec4Matrix N` reindexed to `Fin (2 * N)`. -/
noncomputable def sec4MatrixFin (N : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  (sec4Matrix N).submatrix (sec4Equiv N).symm (sec4Equiv N).symm

/-- Definitional unfolding of `sec4MatrixFin`. -/
theorem sec4MatrixFin_def (N : ℕ) :
    sec4MatrixFin N = (sec4Matrix N).submatrix (sec4Equiv N).symm (sec4Equiv N).symm := rfl

private lemma sec4MatrixFin_pow_mulVec (N k : ℕ) (x₀ : Fin (2 * N) → ℝ) :
    sec4MatrixFin N ^ k *ᵥ x₀ =
      (sec4Matrix N ^ k *ᵥ (x₀ ∘ sec4Equiv N)) ∘ (sec4Equiv N).symm := by
  have hpow : sec4MatrixFin N ^ k =
      (sec4Matrix N ^ k).submatrix (sec4Equiv N).symm (sec4Equiv N).symm := by
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.submatrix_one_equiv]
    | succ k ih => rw [pow_succ, pow_succ, ih, sec4MatrixFin_def, Matrix.submatrix_mul_equiv]
  rw [hpow]
  ext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  simpa only [Equiv.apply_symm_apply] using Equiv.sum_comp (sec4Equiv N).symm
    (fun j ↦ (sec4Matrix N ^ k) ((sec4Equiv N).symm i) j * x₀ (sec4Equiv N j))

/-- For any Runge–Kutta tableau `T` at a suitable step size `h`, the controllability subspace of
`rkStepMatrix T (sec4MatrixFin N) h` has dimension at most `N`. -/
theorem sec4_rk_controllability_dim_le {s : ℕ} (N : ℕ) (T : ButcherTableau s) (h : ℝ)
    (hs : IsSuitableStepsize T (sec4MatrixFin N) h) (x₀ : Fin (2 * N) → ℝ) :
    Module.finrank ℝ (LinearMap.range
      (Matrix.controllabilityVectorMatrix (rkStepMatrix T (sec4MatrixFin N) h) x₀).mulVecLin) ≤
      N := by
  obtain ⟨q, _, hq⟩ := exists_poly_rkStepMatrix_eq T (sec4MatrixFin N) h hs
  have hle_rk :
      LinearMap.range
          (Matrix.controllabilityVectorMatrix (rkStepMatrix T (sec4MatrixFin N) h) x₀).mulVecLin ≤
        LinearMap.range (Matrix.controllabilityVectorMatrix (sec4MatrixFin N) x₀).mulVecLin := by
    rw [hq]; exact controllabilitySubspace_aeval_le (sec4MatrixFin N) q x₀
  let L : (Fin N ⊕ Fin N → ℝ) ≃ₗ[ℝ] (Fin (2 * N) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (sec4Equiv N).symm
  let y₀ : Fin N ⊕ Fin N → ℝ := x₀ ∘ sec4Equiv N
  have hle_sec4 :
      LinearMap.range (Matrix.controllabilityVectorMatrix (sec4MatrixFin N) x₀).mulVecLin ≤
        Submodule.map (L : (Fin N ⊕ Fin N → ℝ) →ₗ[ℝ] (Fin (2 * N) → ℝ))
          (sec4ControllabilitySubspace N y₀) := by
    rintro _ ⟨u, rfl⟩
    have hsum :
        Matrix.controllabilityVectorMatrix (sec4MatrixFin N) x₀ *ᵥ u =
          ∑ t : Fin (Fintype.card (Fin (2 * N))), u t • (sec4MatrixFin N ^ (t : ℕ) *ᵥ x₀) := by
      ext i; simp [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply]
    rw [Matrix.mulVecLin_apply, hsum]
    refine Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ (u t) ?_
    have ht_lt : (t : ℕ) < Fintype.card (Fin N ⊕ Fin N) := by
      have ht2 := t.isLt; simp only [Fintype.card_sum, Fintype.card_fin] at ht2 ⊢; omega
    have hmem : sec4Matrix N ^ (t : ℕ) *ᵥ y₀ ∈ sec4ControllabilitySubspace N y₀ := by
      rw [sec4ControllabilitySubspace_eq_span]; exact Submodule.subset_span ⟨⟨t.1, ht_lt⟩, rfl⟩
    exact ⟨sec4Matrix N ^ (t : ℕ) *ᵥ y₀, hmem, (sec4MatrixFin_pow_mulVec N (t : ℕ) x₀).symm⟩
  calc
    Module.finrank ℝ (LinearMap.range
        (Matrix.controllabilityVectorMatrix (rkStepMatrix T (sec4MatrixFin N) h) x₀).mulVecLin)
      ≤ Module.finrank ℝ
          (LinearMap.range (Matrix.controllabilityVectorMatrix (sec4MatrixFin N) x₀).mulVecLin) :=
        Submodule.finrank_mono hle_rk
    _ ≤ Module.finrank ℝ
          (Submodule.map (L : (Fin N ⊕ Fin N → ℝ) →ₗ[ℝ] (Fin (2 * N) → ℝ))
            (sec4ControllabilitySubspace N y₀)) := Submodule.finrank_mono hle_sec4
    _ = Module.finrank ℝ (sec4ControllabilitySubspace N y₀) :=
        L.finrank_map_eq (sec4ControllabilitySubspace N y₀)
    _ ≤ N := finrank_sec4ControllabilitySubspace_le N y₀

/-- Reindexing formula relating `linearFlow (sec4MatrixFin N) t x₀` and `sec4Matrix N`. -/
theorem linearFlow_sec4MatrixFin_eq (N : ℕ) (t : ℝ) (x₀ : Fin (2 * N) → ℝ) :
    linearFlow (sec4MatrixFin N) t x₀ =
      (NormedSpace.exp (t • sec4Matrix N) *ᵥ (x₀ ∘ sec4Equiv N)) ∘ (sec4Equiv N).symm := by
  have hexp :
      NormedSpace.exp (t • sec4MatrixFin N) =
        (NormedSpace.exp (t • sec4Matrix N)).submatrix (sec4Equiv N).symm (sec4Equiv N).symm := by
    let e : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ ≃ₐ[ℝ]
        Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
      Matrix.reindexAlgEquiv ℝ ℝ (sec4Equiv N)
    have he_apply (A : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :
        e A = A.submatrix (sec4Equiv N).symm (sec4Equiv N).symm := by
      simp only [e, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
    have hcont : Continuous fun A : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ ↦ e A :=
      continuous_matrix fun i j ↦ by
        simp only [he_apply, Matrix.submatrix_apply]
        fun_prop
    have hsub :
        NormedSpace.exp (e (t • sec4Matrix N)) = e (NormedSpace.exp (t • sec4Matrix N)) := by
      have hsum :
          Summable fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • (t • sec4Matrix N) ^ k :=
        open scoped Matrix.Norms.Operator in NormedSpace.expSeries_summable' (t • sec4Matrix N)
      have hmap := hsum.hasSum.map e hcont
      have hexp1 : NormedSpace.exp (t • sec4Matrix N) =
          ∑' k : ℕ, ((k.factorial : ℝ)⁻¹) • (t • sec4Matrix N) ^ k :=
        congrFun (NormedSpace.exp_eq_tsum ℝ) (t • sec4Matrix N)
      rw [← hexp1] at hmap
      have hmap2 : HasSum (fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹) • e (t • sec4Matrix N) ^ k)
          (e (NormedSpace.exp (t • sec4Matrix N))) := by
        refine hmap.congr_fun fun k ↦ ?_
        dsimp only [Function.comp_apply]
        rw [← map_pow, ← map_smul]
      exact (congrFun (NormedSpace.exp_eq_tsum ℝ) (e (t • sec4Matrix N))).trans hmap2.tsum_eq
    have he_eq : e (t • sec4Matrix N) = t • sec4MatrixFin N := by
      rw [map_smul, he_apply, sec4MatrixFin_def]
    rw [← he_eq, hsub, he_apply]
  rw [linearFlow_def, hexp]
  ext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  simpa only [Equiv.apply_symm_apply] using Equiv.sum_comp (sec4Equiv N).symm
    (fun j ↦ (NormedSpace.exp (t • sec4Matrix N)) ((sec4Equiv N).symm i) j * x₀ (sec4Equiv N j))

/-- For `N ≥ 1`, `h ≠ 0`, `m ≥ 2 * N`, and `x₀` satisfying the controllability condition on
`sec4Matrix N`, the column space of the exact-sampling snapshot matrix `snapshotMatrixX x` equals
the reindexed Kalman controllability subspace `sec4ControllabilitySubspace N (x₀ ∘ sec4Equiv N)`.
-/
theorem sec4_exact_sampling_range_eq_controllability {N m : ℕ} (hN : 0 < N) {h : ℝ}
    (hh : h ≠ 0) (hm : 2 * N ≤ m) (x₀ : Fin (2 * N) → ℝ)
    (hdim : Module.finrank ℝ (sec4ControllabilitySubspace N (x₀ ∘ sec4Equiv N)) = N) :
    let x : Fin (m + 1) → Fin (2 * N) → ℝ :=
      fun i ↦ linearFlow (sec4MatrixFin N) ((i : ℕ) * h) x₀
    let L : (Fin N ⊕ Fin N → ℝ) ≃ₗ[ℝ] (Fin (2 * N) → ℝ) :=
      LinearEquiv.funCongrLeft ℝ ℝ (sec4Equiv N).symm
    LinearMap.range (snapshotMatrixX x).mulVecLin =
      Submodule.map (L : (Fin N ⊕ Fin N → ℝ) →ₗ[ℝ] (Fin (2 * N) → ℝ))
        (sec4ControllabilitySubspace N (x₀ ∘ sec4Equiv N)) := by
  intro x L
  let y₀ : Fin N ⊕ Fin N → ℝ := x₀ ∘ sec4Equiv N
  have hspan_x :
      LinearMap.range (snapshotMatrixX x).mulVecLin =
        Submodule.span ℝ (Set.range fun j : Fin m ↦ x j.castSucc) :=
    range_snapshotMatrixX_eq_span x
  have hmap_span :
      Submodule.span ℝ (Set.range fun j : Fin m ↦ x j.castSucc) =
        Submodule.map (L : (Fin N ⊕ Fin N → ℝ) →ₗ[ℝ] (Fin (2 * N) → ℝ))
          (Submodule.span ℝ (Set.range fun j : Fin m ↦
            NormedSpace.exp ((((j : ℕ) : ℝ) * h) • sec4Matrix N) *ᵥ y₀)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 2
    funext j
    exact linearFlow_sec4MatrixFin_eq N (((j : ℕ) : ℝ) * h) x₀
  rw [hspan_x, hmap_span,
    span_exp_sec4Matrix_eq_sec4ControllabilitySubspace hN hh (by omega) y₀ hdim]

/-- Under `N ≥ 1`, `h ≠ 0`, `2 * N ≤ m`, and full controllability rank `N` on `sec4Matrix N`,
the exact-sampling snapshot matrix `snapshotMatrixX x` has exact rank `N`. -/
theorem sec4_exact_sampling_rank_eq {N m : ℕ} (hN : 0 < N) {h : ℝ} (hh : h ≠ 0) (hm : 2 * N ≤ m)
    (x₀ : Fin (2 * N) → ℝ)
    (hdim : Module.finrank ℝ (sec4ControllabilitySubspace N (x₀ ∘ sec4Equiv N)) = N) :
    let x : Fin (m + 1) → Fin (2 * N) → ℝ :=
      fun i ↦ linearFlow (sec4MatrixFin N) ((i : ℕ) * h) x₀
    (snapshotMatrixX x).rank = N := by
  intro x
  let L : (Fin N ⊕ Fin N → ℝ) ≃ₗ[ℝ] (Fin (2 * N) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (sec4Equiv N).symm
  rw [Matrix.rank, sec4_exact_sampling_range_eq_controllability hN hh hm x₀ hdim, L.finrank_map_eq,
    hdim]

/-- Exact-sampling DMD behavior for the `2N`-dimensional generator `sec4MatrixFin N` (`N ≥ 1`,
`2 * N ≤ m`, any step size `h : ℝ`): DMD reproduces trajectories starting in `span(x)`, annihilates
the orthogonal complement in one step, and commutes with the non-unitary invertible matrix
`sec4Transform (2 * N)` on the snapshot image. -/
theorem sec4_exact_sampling_dmd_behavior {N m : ℕ} (hN : 1 ≤ N) (h : ℝ) (hm : 2 * N ≤ m)
    (x₀ : Fin (2 * N) → ℝ) :
    let x : Fin (m + 1) → Fin (2 * N) → ℝ :=
      fun i ↦ linearFlow (sec4MatrixFin N) ((i : ℕ) * h) x₀
    let T : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ := sec4Transform (2 * N)
    (∀ y₀ ∈ Submodule.span ℝ (Set.range x),
      ∀ i : ℕ, dmdMatrix x ^ i *ᵥ y₀ = linearFlow (sec4MatrixFin N) ((i : ℕ) * h) y₀) ∧
      (∀ w₀ : Fin (2 * N) → ℝ,
        (∀ v ∈ Submodule.span ℝ (Set.range x), dotProduct v w₀ = 0) →
          ∀ i : ℕ, dmdMatrix x ^ (i + 1) *ᵥ w₀ = 0) ∧
      (dmdMatrix x * snapshotMatrixX x =
        T⁻¹ * dmdMatrix (transformedSnapshots T x) * T * snapshotMatrixX x) ∧
      T ∉ Matrix.unitaryGroup (Fin (2 * N)) ℝ := by
  intro x T
  have hrange : LinearMap.range (snapshotMatrixX x).mulVecLin = Submodule.span ℝ (Set.range x) :=
    range_snapshotMatrixX_linearFlow_eq_span (sec4MatrixFin N) h x₀ hm
  refine ⟨fun y₀ hy₀ i ↦ ?_, fun w₀ hw₀ i ↦ ?_, ?_, ?_⟩
  · exact ((exactDMD_flow_iff_forall (sec4MatrixFin N) h x₀ hm y₀).mpr hy₀ i).symm
  · exact dmdMatrix_pow_succ_mulVec_eq_zero_of_orthogonal x (fun v hv ↦ hw₀ v (hrange ▸ hv)) i
  · exact (dmdMatrix_invariance_on_image x (isUnit_sec4Transform (2 * N))).1
  · exact not_mem_unitaryGroup_sec4Transform (by omega : 2 ≤ 2 * N)

end Section4Bridge

end Papers.arxiv_2109_06765
