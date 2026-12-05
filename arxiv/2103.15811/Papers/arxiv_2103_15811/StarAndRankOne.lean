module

/- Source paper attribution (adapted work):
   Adapted from: Khazhgali Kozhasov, "On eigenvalues of symmetric matrices with PSD
   principal submatrices", arXiv:2103.15811 (v1, 2021-03-29), https://arxiv.org/abs/2103.15811.
   Copyright (c) 2021 Khazhgali Kozhasov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (see
   Section 5 of the license). Modifications: formalized in Lean 4 with additional
   constructive proofs; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2103_15811.HyperbolicityEmbedding
public import Mathlib.Analysis.Convex.Star

import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn

/-!
# Star-Shapedness with Respect to `ℝ^n_{≥ 0}` and the `k = 1` Characterization

Formalizes star-shapedness of `λ(S^{n,k})` with respect to the nonnegative orthant `ℝ^n_{≥ 0}`,
the Schur–Horn theorem for real symmetric matrices with antitone diagonals and eigenvalues, and the
complete descriptions of `λ(S^{n,1})` and `λ_≤(S^{n,1})`.

## Main declarations

- `Papers.arxiv_2103_15811.add_nonneg_mem_permutedEigenvalueSet`,
  `Papers.arxiv_2103_15811.starConvex_permutedEigenvalueSet_of_nonneg`: translation by
  nonnegative vectors and star-convexity of `λ(S^{n,k})` at every point of `ℝ^n_{≥ 0}`.
- `Papers.arxiv_2103_15811.schurHorn_antitone_iff`: Schur–Horn theorem for antitone diagonal and
  eigenvalue tuples.
- `Papers.arxiv_2103_15811.orderedEigenvalueSet_one_eq`,
  `Papers.arxiv_2103_15811.convex_orderedEigenvalueSet_one`: polyhedral cone description and
  convexity of `λ_≤(S^{n,1})`.
- `Papers.arxiv_2103_15811.permutedEigenvalueSet_one_eq`,
  `Papers.arxiv_2103_15811.permutedEigenvalueSet_one_eq_esymmHyperbolicityCone`: closed
  half-space characterization `λ(S^{n,1}) = {lam | 0 ≤ ∑ j, lam j} = H(e^n_1)`.

## Source correspondence

Corresponds to `locally_symmetric_matrices.tex` (`arXiv:2103.15811v1`):
- Section 1 (``, lines 75–79): `add_nonneg_mem_permutedEigenvalueSet`,
  `starConvex_permutedEigenvalueSet_of_nonneg`.
- Section 1 (``, lines 91–98): `permutedEigenvalueSet_one_eq`,
  `permutedEigenvalueSet_one_eq_esymmHyperbolicityCone`.
- Section 2 (`\lambda_{\leq}(\cS^{n,1})`, lines 124–127): `orderedEigenvalueSet_one_eq`,
  `convex_orderedEigenvalueSet_one`.
- Section 4 (``, lines 446–452; proofs of `prop:star` and `thm:k=1`, lines 417–480):
  `schurHorn_antitone_iff`, `add_nonneg_mem_permutedEigenvalueSet`,
  `orderedEigenvalueSet_one_eq`, `permutedEigenvalueSet_one_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_15811

open Finset Matrix Polynomial TauCeti

section StarShapedness

/-- Star-shapedness (``): for any `lam ∈ λ(S^{n,k})` and nonnegative vector
`lamPlus`, the sum `lam + lamPlus` lies in `λ(S^{n,k})`. -/
theorem add_nonneg_mem_permutedEigenvalueSet {n k : ℕ} {lam lamPlus : Fin n → ℝ}
    (hlam : lam ∈ permutedEigenvalueSet n k) (hplus : ∀ i, 0 ≤ lamPlus i) :
    lam + lamPlus ∈ permutedEigenvalueSet n k := by
  rw [mem_permutedEigenvalueSet_iff] at hlam
  obtain ⟨X, hX, σ, rfl⟩ := hlam
  have hXh : X.IsHermitian := hX.isHermitian
  let π : Equiv.Perm (Fin n) := Tuple.sortDesc hXh.eigenvalues * σ
  let U : Matrix (Fin n) (Fin n) ℝ := (hXh.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let DPlus : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ lamPlus (π.symm i))
  let XPlus : Matrix (Fin n) (Fin n) ℝ := U * DPlus * star U
  have hDPlus_psd : DPlus.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ hplus (π.symm i)
  have hXPlus_herm : XPlus.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
    simp only [XPlus, star_mul, star_star]
    rw [Matrix.star_eq_conjTranspose, hDPlus_psd.1.eq, mul_assoc]
  have hXPlus_psd : XPlus.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hXPlus_herm, fun v ↦ ?_⟩
    have hq : star v ⬝ᵥ XPlus *ᵥ v = star (star U *ᵥ v) ⬝ᵥ DPlus *ᵥ (star U *ᵥ v) := by
      have hstarU : star U = Uᵀ := by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      simp only [XPlus, star_trivial, hstarU, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]
    rw [hq]
    exact hDPlus_psd.dotProduct_mulVec_nonneg (star U *ᵥ v)
  have hX_spec : X = U * Matrix.diagonal hXh.eigenvalues * star U := by
    conv_lhs => rw [hXh.spectral_theorem, Unitary.conjStarAlgAut_apply]
    simp [U]
  have hsum_loc : IsLocallyPosSemidef k (X + XPlus) :=
    hX.add (isLocallyPosSemidef_of_posSemidef hXPlus_psd)
  have hsum_eq :
      X + XPlus = U * Matrix.diagonal (hXh.eigenvalues + fun i ↦ lamPlus (π.symm i)) * star U := by
    calc X + XPlus
        = U * Matrix.diagonal hXh.eigenvalues * star U + U * DPlus * star U := by
            conv_lhs => rw [hX_spec]
      _ = U * (Matrix.diagonal hXh.eigenvalues + DPlus) * star U := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = U * Matrix.diagonal (hXh.eigenvalues + fun i ↦ lamPlus (π.symm i)) * star U := by
            dsimp only [DPlus]
            rw [Matrix.diagonal_add]
            rfl
  rw [mem_permutedEigenvalueSet_iff_exists_charpoly_eq]
  refine ⟨X + XPlus, hsum_loc, ?_⟩
  rw [hsum_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self,
    one_mul, Matrix.charpoly_diagonal]
  refine (Fintype.prod_equiv π _ _ fun i ↦ ?_).symm
  simp only [Pi.add_apply, Function.comp_apply, Equiv.symm_apply_apply]
  rw [orderedEigenvalues_def]
  simp only [Function.comp_apply, π, Equiv.Perm.mul_apply]

/-- Star-shapedness of `λ(S^{n,k})` with respect to the nonnegative orthant `ℝ^n_{≥ 0}`: for any
vector `x` with nonnegative entries, `λ(S^{n,k})` is star-convex at `x`. -/
theorem starConvex_permutedEigenvalueSet_of_nonneg {n k : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) : StarConvex ℝ x (permutedEigenvalueSet n k) := by
  intro y hy a b ha hb _
  rw [add_comm]
  exact add_nonneg_mem_permutedEigenvalueSet (smul_mem_permutedEigenvalueSet hb hy)
    fun i ↦ mul_nonneg ha (hx i)

end StarShapedness

section SchurHornAndRankOne

private lemma sum_le_iff_prefixSum_le_of_sum_eq {n : ℕ} {x lam : Fin n → ℝ}
    (hsum : ∑ j : Fin n, x j = ∑ j : Fin n, lam j) :
    (∀ k : ℕ, prefixSum k x ≤ prefixSum k lam) ↔
      ∀ k : ℕ, k < n → ∑ j : Fin n with j.1 ≤ k, x j ≤ ∑ j : Fin n with j.1 ≤ k, lam j := by
  constructor
  · intro hpre k _
    simpa [prefixSum_def, Nat.lt_succ_iff] using hpre (k + 1)
  · intro hlt k
    rcases k with _ | k
    · simp
    · by_cases hkn : k < n
      · simpa [prefixSum_def, Nat.lt_succ_iff] using hlt k hkn
      · rw [prefixSum_of_le (by omega), prefixSum_of_le (by omega), hsum]

/-- Schur–Horn theorem (``): for antitone tuples `x, lam : Fin n → ℝ`, there exists
a real symmetric matrix `X` with diagonal `x` and ordered eigenvalues `lam` if and only if
`x` is majorized by `lam`. -/
theorem schurHorn_antitone_iff {n : ℕ} {x lam : Fin n → ℝ}
    (hx : Antitone x) (hlam : Antitone lam) :
    (∃ (X : Matrix (Fin n) (Fin n) ℝ) (hX : X.IsHermitian),
        X.diag = x ∧ orderedEigenvalues X hX = lam) ↔
      (∀ k : ℕ, k < n →
        ∑ j : Fin n with j.1 ≤ k, x j ≤ ∑ j : Fin n with j.1 ≤ k, lam j) ∧
        ∑ j : Fin n, x j = ∑ j : Fin n, lam j := by
  have hrad := TauCeti.mem_convexHull_range_comp_perm_iff_of_antitone hlam hx
  have hiff := sum_le_iff_prefixSum_le_of_sum_eq (x := x) (lam := lam)
  constructor
  · rintro ⟨X, hX, rfl, hord⟩
    have hdiag_mem :
        (fun i ↦ RCLike.re (((1 : Matrix.unitaryGroup (Fin n) ℝ) * X *
            star (1 : Matrix.unitaryGroup (Fin n) ℝ)) i i)) ∈
          convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ hX.eigenvalues ∘ σ) := by
      rw [← hX.range_re_diag_unitary_mul_mul_star]
      exact Set.mem_range_self 1
    have hdiag_eq :
        (fun i ↦ RCLike.re (((1 : Matrix.unitaryGroup (Fin n) ℝ) * X *
            star (1 : Matrix.unitaryGroup (Fin n) ℝ)) i i)) = X.diag := by
      ext i
      simp [Matrix.diag]
    rw [hdiag_eq] at hdiag_mem
    have hrange :
        (Set.range fun σ : Equiv.Perm (Fin n) ↦ hX.eigenvalues ∘ σ) =
          Set.range fun σ : Equiv.Perm (Fin n) ↦ lam ∘ σ := by
      let τ : Equiv.Perm (Fin n) := Tuple.sortDesc hX.eigenvalues
      have hlam_eq : lam = hX.eigenvalues ∘ τ := by
        rw [← hord, orderedEigenvalues_def]
      ext v
      simp only [Set.mem_range]
      constructor
      · rintro ⟨σ, rfl⟩
        refine ⟨τ⁻¹ * σ, ?_⟩
        ext i
        simp [hlam_eq]
      · rintro ⟨σ, rfl⟩
        exact ⟨τ * σ, by simp [hlam_eq, Function.comp_assoc]⟩
    rw [hrange] at hdiag_mem
    obtain ⟨hpre, hsum⟩ := hrad.mp hdiag_mem
    exact ⟨(hiff hsum).mp hpre, hsum⟩
  · rintro ⟨hle, hsum⟩
    have hmem : x ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ lam ∘ σ) :=
      hrad.mpr ⟨(hiff hsum).mpr hle, hsum⟩
    obtain ⟨U, hU, hUdiag⟩ :=
      Matrix.exists_mem_unitaryGroup_re_diag_mul_diagonal_mul_star_eq (𝕜 := ℝ) hmem
    let X : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal lam * star U
    have hXh : X.IsHermitian := by
      rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]
      simp only [X, star_mul, star_star]
      rw [Matrix.star_eq_conjTranspose, (Matrix.isHermitian_diagonal_of_self_adjoint lam
        (by ext i; simp)).eq, mul_assoc]
    refine ⟨X, hXh, ?_, ?_⟩
    · ext i
      simpa [X, Matrix.diag] using hUdiag i
    · rw [orderedEigenvalues_eq_iff_charpoly_eq hXh hlam]
      have hU_mul : star U * U = 1 := hU.1
      rw [show X = U * Matrix.diagonal lam * star U from rfl, Matrix.charpoly_mul_comm,
        ← Matrix.mul_assoc, hU_mul, one_mul, Matrix.charpoly_diagonal]

/-- Ordered eigenvalue characterization for `k = 1`: `λ_≤(S^{n,1})` is the convex polyhedral
cone of antitone tuples whose partial sums from the top are nonnegative. -/
theorem orderedEigenvalueSet_one_eq (n : ℕ) :
    orderedEigenvalueSet n 1 =
      {lam : Fin n → ℝ | Antitone lam ∧ ∀ i : Fin n, 0 ≤ ∑ j : Fin n with j ≤ i, lam j} := by
  ext lam
  rw [mem_orderedEigenvalueSet_iff]
  constructor
  · rintro ⟨X, hX, rfl⟩
    refine ⟨orderedEigenvalues_antitone X hX.isHermitian, fun i ↦ ?_⟩
    let τ : Equiv.Perm (Fin n) := Tuple.sortDesc X.diag
    let x : Fin n → ℝ := X.diag ∘ τ
    have hx_anti : Antitone x := Tuple.antitone_sortDesc X.diag
    let X' : Matrix (Fin n) (Fin n) ℝ := X.submatrix τ τ
    have hX'herm : X'.IsHermitian := hX.isHermitian.submatrix τ
    have hX'diag : X'.diag = x := by
      ext j
      simp [X', x, Matrix.diag]
    have hX'ord : orderedEigenvalues X' hX'herm = orderedEigenvalues X hX.isHermitian := by
      rw [orderedEigenvalues_eq_iff_charpoly_eq hX'herm
        (orderedEigenvalues_antitone X hX.isHermitian)]
      have hcm : X'.charmatrix = X.charmatrix.submatrix τ τ := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp [X']
        · simp [X', hab, τ.injective.ne hab]
      rw [Matrix.charpoly, hcm, Matrix.det_submatrix_equiv_self, ← Matrix.charpoly,
        orderedEigenvalues_charpoly X hX.isHermitian]
    have hsh := (schurHorn_antitone_iff hx_anti
      (orderedEigenvalues_antitone X hX.isHermitian)).mp ⟨X', hX'herm, hX'diag, hX'ord⟩
    have hx_nonneg : ∀ j, 0 ≤ x j :=
      fun j ↦ hX.diag_nonneg le_rfl (by simpa using Nat.succ_le_of_lt (Fin.pos i)) (τ j)
    have hsum_nn : 0 ≤ ∑ j : Fin n with j.1 ≤ i.1, x j :=
      Finset.sum_nonneg fun j _ ↦ hx_nonneg j
    have hle := hsh.1 i.1 i.isLt
    have hfilt : (Finset.univ.filter fun j : Fin n ↦ j ≤ i) =
        Finset.univ.filter fun j : Fin n ↦ j.1 ≤ i.1 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
    rw [hfilt]
    exact hsum_nn.trans hle
  · rintro ⟨hanti, hpre⟩
    by_cases hpos : ∃ i : Fin n, 0 < lam i
    · have hn0 : 0 < n := Fin.pos hpos.choose
      let r : ℕ := (Finset.univ.filter fun i : Fin n ↦ 0 < lam i).card
      have hr_pos : 0 < r := Finset.card_pos.mpr ⟨hpos.choose, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hpos.choose_spec⟩⟩
      have hr_le : r ≤ n := by
        simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ 0 < lam i)
      have hpos_iff : ∀ j : Fin n, 0 < lam j ↔ j.1 < r := fun j ↦ by
        have hlt := Tuple.lt_card_gt_iff_apply_gt_of_antitone hanti (j := j) (a := (0 : ℝ))
        simpa [r] using hlt.symm
      have hnonpos_iff : ∀ j : Fin n, r ≤ j.1 → lam j ≤ 0 := fun j hj ↦ by
        have hnot : ¬ (0 < lam j) := fun h ↦ absurd ((hpos_iff j).mp h) (not_lt.mpr hj)
        exact not_lt.mp hnot
      let last : Fin n := ⟨n - 1, by omega⟩
      have htot_nonneg : 0 ≤ ∑ j : Fin n, lam j := by
        have huniv : Finset.univ = (Finset.univ.filter fun j : Fin n ↦ j ≤ last) := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff, Fin.le_def, last]
          omega
        rw [huniv]
        exact hpre last
      let S_tot : ℝ := ∑ j : Fin n, lam j
      let x : Fin n → ℝ := fun j ↦ if j.1 < r then S_tot / (r : ℝ) else 0
      have hx_nonneg : ∀ j, 0 ≤ x j := fun j ↦ by
        dsimp [x]
        split_ifs
        · exact div_nonneg htot_nonneg (Nat.cast_nonneg r)
        · exact le_rfl
      have hx_anti : Antitone x := fun a b hab ↦ by
        by_cases hb : b.1 < r <;> by_cases ha : a.1 < r <;> simp only [x, hb, ha, ↓reduceIte]
        · exact le_rfl
        · exact absurd ((Fin.le_def.mp hab).trans_lt hb) ha
        · exact div_nonneg htot_nonneg (Nat.cast_nonneg r)
        · exact le_rfl
      have hr_real_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
      have hsum_x : ∑ j : Fin n, x j = S_tot := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
          (fun j ↦ j.1 < r)]
        have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < r), x j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by simp [x, (Finset.mem_filter.mp hj).2]
        have hpos_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r), x j =
            (r : ℝ) * (S_tot / (r : ℝ)) := by
          have hcard : (Finset.univ.filter (fun j : Fin n ↦ j.1 < r)).card = r := by
            have himg : (Finset.univ.filter (fun j : Fin n ↦ j.1 < r)).image Fin.val =
                Finset.range r := by
              ext m
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_range]
              exact ⟨fun ⟨_, hm, heq⟩ ↦ heq ▸ hm, fun hm ↦ ⟨⟨m, hm.trans_le hr_le⟩, hm, rfl⟩⟩
            rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
          calc ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r), x j
              = ∑ _ ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r), (S_tot / (r : ℝ)) :=
                  Finset.sum_congr rfl fun j hj ↦ by simp [x, (Finset.mem_filter.mp hj).2]
            _ = (r : ℝ) * (S_tot / (r : ℝ)) := by rw [Finset.sum_const, hcard, nsmul_eq_mul]
        rw [h0, add_zero, hpos_sum, mul_div_cancel₀ _ hr_real_pos.ne']
      have hpre_le : ∀ k : ℕ, k < n →
          ∑ j : Fin n with j.1 ≤ k, x j ≤ ∑ j : Fin n with j.1 ≤ k, lam j := by
        intro k hk
        by_cases hkr : k + 1 < r
        · have himg_k : (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k)).card = k + 1 := by
            have himg : (Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k)).image Fin.val =
                Finset.range (k + 1) := by
              ext m
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_range]
              refine ⟨fun ⟨_, hm, heq⟩ ↦ heq ▸ Nat.lt_succ_of_le hm, fun hm ↦ ?_⟩
              exact ⟨⟨m, hm.trans (by omega)⟩, Nat.le_of_lt_succ hm, rfl⟩
            rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
          have hsum_xk : ∑ j : Fin n with j.1 ≤ k, x j =
              ((k + 1 : ℝ) / (r : ℝ)) * S_tot := by
            have h1 : ∑ j : Fin n with j.1 ≤ k, x j =
                ∑ _ ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k), (S_tot / (r : ℝ)) :=
              Finset.sum_congr rfl fun j hj ↦ by
                simp [x, (Finset.mem_filter.mp hj).2.trans_lt (by omega : k < r)]
            rw [h1, Finset.sum_const, himg_k, nsmul_eq_mul]
            push_cast
            ring
          let s1 := Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ k)
          let s2 := Finset.univ.filter (fun j : Fin n ↦ k < j.1 ∧ j.1 < r)
          let s3 := Finset.univ.filter (fun j : Fin n ↦ r ≤ j.1)
          have hsplit_r : ∑ j : Fin n with j.1 < r, lam j =
              (∑ j ∈ s1, lam j) + ∑ j ∈ s2, lam j := by
            have hun : Finset.univ.filter (fun j : Fin n ↦ j.1 < r) = s1 ∪ s2 := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, s1, s2]
              omega
            have hdisj : Disjoint s1 s2 :=
              Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ Nat.not_lt.mpr h1 h2.1
            rw [hun, Finset.sum_union hdisj]
          have hStot_le : S_tot ≤ ∑ j : Fin n with j.1 < r, lam j := by
            have hun : (Finset.univ : Finset (Fin n)) =
                (Finset.univ.filter fun j : Fin n ↦ j.1 < r) ∪ s3 := by
              ext j
              simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, s3]
              simpa only [true_iff] using lt_or_ge j.1 r
            have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ j.1 < r) s3 :=
              Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ Nat.not_le.mpr h1 h2
            have hs3_le : ∑ j ∈ s3, lam j ≤ 0 :=
              Finset.sum_nonpos fun j hj ↦ hnonpos_iff j (Finset.mem_filter.mp hj).2
            calc S_tot = (∑ j : Fin n with j.1 < r, lam j) + ∑ j ∈ s3, lam j := by
                    dsimp [S_tot]
                    conv_lhs => rw [hun, Finset.sum_union hdisj]
              _ ≤ ∑ j : Fin n with j.1 < r, lam j := by linarith only [hs3_le]
          let ik : Fin n := ⟨k, hk⟩
          have hs1_lb : ((k + 1 : ℝ) * lam ik) ≤ ∑ j ∈ s1, lam j := by
            calc ((k + 1 : ℝ) * lam ik) = ∑ _ ∈ s1, lam ik := by
                    rw [Finset.sum_const, himg_k, nsmul_eq_mul]; push_cast; rfl
              _ ≤ ∑ j ∈ s1, lam j := Finset.sum_le_sum fun j hj ↦
                    hanti (Fin.le_def.mpr (Finset.mem_filter.mp hj).2)
          have hs2_card : s2.card = r - (k + 1) := by
            have himg : s2.image Fin.val = Finset.Ico (k + 1) r := by
              ext m
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_Ico, s2]
              refine ⟨fun ⟨_, hm, heq⟩ ↦ heq ▸ ⟨Nat.succ_le_of_lt hm.1, hm.2⟩, fun hm ↦ ?_⟩
              exact ⟨⟨m, hm.2.trans_le hr_le⟩, ⟨Nat.lt_of_succ_le hm.1, hm.2⟩, rfl⟩
            rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]
          have hs2_ub : ∑ j ∈ s2, lam j ≤ ((r - (k + 1 : ℝ)) * lam ik) := by
            calc ∑ j ∈ s2, lam j ≤ ∑ _ ∈ s2, lam ik := Finset.sum_le_sum fun j hj ↦
                    hanti (Fin.le_def.mpr (Nat.le_of_lt (Finset.mem_filter.mp hj).2.1))
              _ = (s2.card : ℝ) * lam ik := by rw [Finset.sum_const, nsmul_eq_mul]
              _ = ((r - (k + 1 : ℝ)) * lam ik) := by
                    rw [hs2_card, Nat.cast_sub hkr.le]
                    push_cast
                    ring
          have hrk_nn : (0 : ℝ) ≤ (r : ℝ) - (k + 1 : ℝ) := by
            have : (k + 1 : ℝ) ≤ r := by exact_mod_cast hkr.le
            linarith only [this]
          have hk1_nn : (0 : ℝ) ≤ (k + 1 : ℝ) := by positivity
          calc ∑ j : Fin n with j.1 ≤ k, x j
              = ((k + 1 : ℝ) / (r : ℝ)) * S_tot := hsum_xk
            _ ≤ ((k + 1 : ℝ) / (r : ℝ)) * ((∑ j ∈ s1, lam j) + ∑ j ∈ s2, lam j) := by
                  rw [← hsplit_r]
                  exact mul_le_mul_of_nonneg_left hStot_le (div_nonneg hk1_nn hr_real_pos.le)
            _ = ∑ j ∈ s1, lam j - (((r : ℝ) - (k + 1 : ℝ)) / (r : ℝ)) * ∑ j ∈ s1, lam j +
                  ((k + 1 : ℝ) / (r : ℝ)) * ∑ j ∈ s2, lam j := by
                  field_simp [hr_real_pos.ne']
                  ring
            _ ≤ ∑ j ∈ s1, lam j -
                    (((r : ℝ) - (k + 1 : ℝ)) / (r : ℝ)) * ((k + 1 : ℝ) * lam ik) +
                  ((k + 1 : ℝ) / (r : ℝ)) * (((r : ℝ) - (k + 1 : ℝ)) * lam ik) := by
                  have hterm1 : (((r : ℝ) - (k + 1 : ℝ)) / (r : ℝ)) * ((k + 1 : ℝ) * lam ik) ≤
                      (((r : ℝ) - (k + 1 : ℝ)) / (r : ℝ)) * ∑ j ∈ s1, lam j :=
                    mul_le_mul_of_nonneg_left hs1_lb (div_nonneg hrk_nn hr_real_pos.le)
                  have hterm2 : ((k + 1 : ℝ) / (r : ℝ)) * ∑ j ∈ s2, lam j ≤
                      ((k + 1 : ℝ) / (r : ℝ)) * (((r : ℝ) - (k + 1 : ℝ)) * lam ik) :=
                    mul_le_mul_of_nonneg_left hs2_ub (div_nonneg hk1_nn hr_real_pos.le)
                  linarith only [hterm1, hterm2]
            _ = ∑ j ∈ s1, lam j := by ring
        · have hrk : r ≤ k + 1 := Nat.le_of_not_lt hkr
          have hsub_x : ∑ j : Fin n with j.1 ≤ k, x j = S_tot := by
            have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 ≤ k), x j = 0 := by
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              have hjgt : k < j.1 := not_le.mp (Finset.mem_filter.mp hj).2
              simp [x, show ¬ j.1 < r by omega]
            have hsum_all :=
              (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
                (fun j ↦ j.1 ≤ k) (f := x)).symm
            rw [hsum_x] at hsum_all
            linarith only [h0, hsum_all]
          have htail_le : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 ≤ k), lam j ≤ 0 := by
            refine Finset.sum_nonpos fun j hj ↦ ?_
            have hjgt : k < j.1 := not_le.mp (Finset.mem_filter.mp hj).2
            exact hnonpos_iff j (by omega)
          have hsum_all :=
            (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
              (fun j ↦ j.1 ≤ k) (f := lam)).symm
          change S_tot = _ at hsum_all
          linarith only [hsub_x, htail_le, hsum_all]
      obtain ⟨X, hX, hXdiag, hXord⟩ :=
        (schurHorn_antitone_iff hx_anti hanti).mpr ⟨hpre_le, hsum_x⟩
      refine ⟨X, isLocallyPosSemidef_iff.mpr ⟨hX, fun S hS ↦ ?_⟩, hXord⟩
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hX.submatrix _, fun v ↦ ?_⟩
      let xi : ({i} : Finset (Fin n)) := ⟨i, Finset.mem_singleton_self i⟩
      have huniv : (Finset.univ : Finset ({i} : Finset (Fin n))) = {xi} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subtype.ext (Finset.mem_singleton.mp x.2)
      have hquad :
          (star v ⬝ᵥ (X.submatrix (Subtype.val : ({i} : Finset (Fin n)) → Fin n)
              (Subtype.val : ({i} : Finset (Fin n)) → Fin n)) *ᵥ v) =
            X i i * v xi ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Matrix.submatrix_apply,
          huniv, Finset.sum_singleton, xi]
        ring
      rw [hquad]
      have hXii : 0 ≤ X i i := by
        have hxdiag := congr_fun hXdiag i
        simp only [Matrix.diag] at hxdiag
        rw [hxdiag]
        exact hx_nonneg i
      exact mul_nonneg hXii (sq_nonneg _)
    · push Not at hpos
      have hlam0 : lam = 0 := by
        ext i
        have hi0 : lam i ≤ 0 := hpos i
        have hsum_i := hpre i
        have hrest : ∑ j ∈ (Finset.univ.filter fun j : Fin n ↦ j ≤ i).erase i, lam j ≤ 0 :=
          Finset.sum_nonpos fun j _ ↦ hpos j
        have hi_mem : i ∈ Finset.univ.filter fun j : Fin n ↦ j ≤ i :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩
        rw [← Finset.add_sum_erase _ _ hi_mem] at hsum_i
        simp only [Pi.zero_apply]
        linarith only [hi0, hsum_i, hrest]
      subst hlam0
      refine ⟨0, isLocallyPosSemidef_zero 1, ?_⟩
      rw [show (0 : Fin n → ℝ) = fun _ ↦ 0 from rfl,
        orderedEigenvalues_eq_iff_charpoly_eq (isHermitian_zero :
          (0 : Matrix (Fin n) (Fin n) ℝ).IsHermitian) antitone_const]
      simp only [Matrix.charpoly_zero, Fintype.card_fin, map_zero, sub_zero, Finset.prod_const,
        Finset.card_univ]

/-- The ordered eigenvalue cone `λ_≤(S^{n,1})` is convex. -/
theorem convex_orderedEigenvalueSet_one (n : ℕ) : Convex ℝ (orderedEigenvalueSet n 1) := by
  rw [orderedEigenvalueSet_one_eq]
  refine fun x ⟨hx_anti, hx_pre⟩ y ⟨hy_anti, hy_pre⟩ a b ha hb _ ↦ ⟨?_, ?_⟩
  · intro i j hij
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx_anti hij) ha)
      (mul_le_mul_of_nonneg_left (hy_anti hij) hb)
  · intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_nonneg (mul_nonneg ha (hx_pre i)) (mul_nonneg hb (hy_pre i))

/-- Characterization of `λ(S^{n,1})` (``): a vector belongs to `λ(S^{n,1})` if
and only if the sum of its entries is nonnegative. -/
theorem permutedEigenvalueSet_one_eq (n : ℕ) :
    permutedEigenvalueSet n 1 = {lam : Fin n → ℝ | 0 ≤ ∑ j : Fin n, lam j} := by
  ext lam
  constructor
  · intro hlam
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hH := permutedEigenvalueSet_subset_esymmHyperbolicityCone (by omega : 1 ≤ n) hlam
      have hnn := eval_esymm_nonneg_of_mem_esymmHyperbolicityCone (by omega : 1 ≤ n) hH
      simpa using hnn
  · intro hsum
    let τ : Equiv.Perm (Fin n) := Tuple.sortDesc lam
    let μ : Fin n → ℝ := lam ∘ τ
    have hμ_anti : Antitone μ := Tuple.antitone_sortDesc lam
    have hμ_sum : 0 ≤ ∑ j : Fin n, μ j := by
      simpa [μ, Equiv.sum_comp] using hsum
    have hμ_pre : ∀ i : Fin n, 0 ≤ ∑ j : Fin n with j ≤ i, μ j := by
      intro i
      by_contra hneg
      push Not at hneg
      have hμi_neg : μ i < 0 := by
        by_contra hnn
        push Not at hnn
        have hpos : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ j ≤ i), 0 ≤ μ j := fun j hj ↦
          hnn.trans (hμ_anti (Finset.mem_filter.mp hj).2)
        exact absurd (Finset.sum_nonneg hpos) (not_le.mpr hneg)
      have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j ≤ i), μ j ≤ 0 := by
        refine Finset.sum_nonpos fun j hj ↦ ?_
        have hlt : i < j := not_le.mp (Finset.mem_filter.mp hj).2
        exact (hμ_anti hlt.le).trans hμi_neg.le
      have htot :=
        (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
          (fun j ↦ j ≤ i) (f := μ)).symm
      linarith
    have hμ_ord : μ ∈ orderedEigenvalueSet n 1 := by
      rw [orderedEigenvalueSet_one_eq]
      exact ⟨hμ_anti, hμ_pre⟩
    have hμ_perm : μ ∈ permutedEigenvalueSet n 1 :=
      orderedEigenvalueSet_subset_permutedEigenvalueSet n 1 hμ_ord
    rwa [comp_perm_mem_permutedEigenvalueSet_iff] at hμ_perm

/-- Equality `λ(S^{n,1}) = H(e^n_1)` between the permuted eigenvalue set of `1`-locally PSD
matrices and the hyperbolicity cone of the first elementary symmetric polynomial (`n ≥ 1`). -/
theorem permutedEigenvalueSet_one_eq_esymmHyperbolicityCone {n : ℕ} (hn : 1 ≤ n) :
    permutedEigenvalueSet n 1 = esymmHyperbolicityCone n 1 := by
  rw [permutedEigenvalueSet_one_eq, esymmHyperbolicityCone_def,
    MvPolynomial.hyperbolicityCone_esymm_one (by simpa using hn)]

end SchurHornAndRankOne

end Papers.arxiv_2103_15811

end
