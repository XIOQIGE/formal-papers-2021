module

public import Papers.arxiv_2110_02893.Defs
public import Papers.arxiv_2110_02893.WidthAndLatticeDet

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Henk, Stefan Kuhlmann, Robert
   Weismantel, "On Lattice Width of Lattice-Free Polyhedra and Height of Hilbert Bases",
   arXiv:2110.02893, https://arxiv.org/abs/2110.02893, DOI: https://doi.org/10.1137/21m145416x.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Dimension-Dependent Width Example (Equation (8))

Formalization of Example (8) from Subsection 1.2 of Henk–Kuhlmann–Weismantel
(`arXiv:2110.02893`), constructing the `1`-modular simplex `S ⊆ ℝ^n` with
`interior S ∩ ℤ^n = ∅` and `w(S) = w^F(S) = n`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2110_02893

open scoped Matrix

/-! ### Example (8): Dimension-dependent simplex -/

/-- Constraint matrix of the dimension-dependent simplex in Example (8): `-I_n` stacked above the
all-ones row `1ᵀ`. -/
def dimDependentSimplexMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℤ :=
  Matrix.of (Fin.snoc (α := fun _ ↦ Fin n → ℤ)
    (fun i ↦ (-1 : Matrix (Fin n) (Fin n) ℤ) i) (fun _ ↦ 1))

/-- Definitional unfolding of `dimDependentSimplexMatrix`. -/
lemma dimDependentSimplexMatrix_def (n : ℕ) :
    dimDependentSimplexMatrix n =
      Matrix.of (Fin.snoc (α := fun _ ↦ Fin n → ℤ)
        (fun i ↦ (-1 : Matrix (Fin n) (Fin n) ℤ) i) (fun _ ↦ 1)) := by rfl

/-- Right-hand side of the dimension-dependent simplex in Example (8): `(0, ..., 0, n)`. -/
def dimDependentSimplexRhs (n : ℕ) : Fin (n + 1) → ℤ :=
  Fin.snoc (0 : Fin n → ℤ) (n : ℤ)

/-- Definitional unfolding of `dimDependentSimplexRhs`. -/
lemma dimDependentSimplexRhs_def (n : ℕ) :
    dimDependentSimplexRhs n = Fin.snoc (0 : Fin n → ℤ) (n : ℤ) := by rfl

/-- Row evaluation of `dimDependentSimplexMatrix n` on `Fin.castSucc j`. -/
@[simp]
lemma dimDependentSimplexMatrix_castSucc (n : ℕ) (j : Fin n) :
    dimDependentSimplexMatrix n j.castSucc = -Pi.single j 1 := by
  ext k
  rw [dimDependentSimplexMatrix_def, Matrix.of_apply,
    Fin.snoc_castSucc (α := fun _ ↦ Fin n → ℤ) (fun _ ↦ 1)
      (fun i ↦ (-1 : Matrix (Fin n) (Fin n) ℤ) i) j]
  change (-1 : Matrix (Fin n) (Fin n) ℤ) j k = (-(Pi.single j (1 : ℤ) : Fin n → ℤ)) k
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, Ne.symm hjk]

/-- Row evaluation of `dimDependentSimplexMatrix n` on `Fin.last n`. -/
@[simp]
lemma dimDependentSimplexMatrix_last (n : ℕ) :
    dimDependentSimplexMatrix n (Fin.last n) = fun _ ↦ 1 := by
  ext k
  rw [dimDependentSimplexMatrix_def, Matrix.of_apply,
    Fin.snoc_last (α := fun _ ↦ Fin n → ℤ) (fun _ ↦ 1)
      (fun i ↦ (-1 : Matrix (Fin n) (Fin n) ℤ) i)]

/-- Membership characterization for the simplex in Example (8). -/
lemma mem_dimDependentSimplex_iff (n : ℕ) (x : Fin n → ℝ) :
    x ∈ intPolyhedron (dimDependentSimplexMatrix n) (dimDependentSimplexRhs n) ↔
      (∀ j : Fin n, 0 ≤ x j) ∧ ∑ j : Fin n, x j ≤ (n : ℝ) := by
  rw [mem_intPolyhedron_iff]
  have hrow_cast (j : Fin n) :
      ((dimDependentSimplexMatrix n).map (Int.cast : ℤ → ℝ) *ᵥ x) j.castSucc = -x j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    have hrow : (fun k ↦ ((dimDependentSimplexMatrix n j.castSucc k : ℤ) : ℝ)) =
        fun k ↦ (((-(Pi.single j (1 : ℤ) : Fin n → ℤ)) k : ℤ) : ℝ) := by
      ext k
      have hk := congrFun (dimDependentSimplexMatrix_castSucc n j) k
      simp [hk]
    simp [Pi.single_apply]
  have hrow_last :
      ((dimDependentSimplexMatrix n).map (Int.cast : ℤ → ℝ) *ᵥ x) (Fin.last n) =
        ∑ j : Fin n, x j := by
    simp [Matrix.mulVec, dotProduct]
  have hrhs_cast (j : Fin n) : (dimDependentSimplexRhs n j.castSucc : ℝ) = 0 := by
    rw [dimDependentSimplexRhs_def, Fin.snoc_castSucc]; simp
  have hrhs_last : (dimDependentSimplexRhs n (Fin.last n) : ℝ) = (n : ℝ) := by
    rw [dimDependentSimplexRhs_def, Fin.snoc_last]; simp
  refine ⟨fun h ↦ ⟨fun j ↦ ?_, ?_⟩, fun ⟨hnn, hsum⟩ i ↦ ?_⟩
  · have hj := h j.castSucc
    rw [hrow_cast j, hrhs_cast j] at hj
    linarith
  · have hl := h (Fin.last n)
    rwa [hrow_last, hrhs_last] at hl
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rwa [hrow_last, hrhs_last]
    · rw [hrow_cast j, hrhs_cast j]; linarith [hnn j]

/-- Example (8) interior lattice-freeness: `int(S) ∩ ℤ^n = ∅` for all `n ≥ 1`. -/
theorem dimDependentSimplex_interior_latticeFree {n : ℕ} (hn : 1 ≤ n) :
    Disjoint (interior (intPolyhedron (dimDependentSimplexMatrix n) (dimDependentSimplexRhs n)))
      (intPoints (Fin n)) := by
  rw [Set.disjoint_left]
  intro x hx_int hxZ
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
  have hx_pos : ∀ j : Fin n, 0 < x j := fun j ↦ by
    let y : Fin n → ℝ := x - (ε / 2) • Pi.single j 1
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, show y - x = -((ε / 2) • Pi.single j (1 : ℝ)) by
        dsimp [y]; abel, norm_neg]
      refine ((pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun k ↦ ?_).trans_lt (half_lt_self hε)
      by_cases hkj : k = j <;> simp [hkj, abs_of_pos hε, (half_pos hε).le]
    have hyS := (mem_dimDependentSimplex_iff n y).mp (hball hy_ball)
    have hyj := hyS.1 j
    simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hyj
    linarith
  have hsum_lt : ∑ j : Fin n, x j < (n : ℝ) := by
    let δ : ℝ := ε / 2
    let y : Fin n → ℝ := x + fun _ ↦ δ
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, show y - x = fun _ ↦ δ by ext; simp [y]]
      refine ((pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr fun _ ↦ ?_).trans_lt
        (half_lt_self hε)
      rw [Real.norm_eq_abs, show δ = ε / 2 from rfl, abs_of_pos (half_pos hε)]
    have hyS := (mem_dimDependentSimplex_iff n y).mp (hball hy_ball)
    have hsum_y : ∑ j : Fin n, y j = ∑ j : Fin n, x j + (n : ℝ) * δ := by
      simp [y, Finset.sum_add_distrib]
    rw [hsum_y] at hyS
    have hnδ : (0 : ℝ) < (n : ℝ) * δ := mul_pos (Nat.cast_pos.mpr hn) (half_pos hε)
    linarith [hyS.2]
  choose z hz using mem_intPoints_iff.mp hxZ
  have hz_ge : ∀ j : Fin n, (1 : ℤ) ≤ z j := fun j ↦ by
    have h0 : (0 : ℝ) < (z j : ℝ) := (hz j).symm ▸ hx_pos j
    exact_mod_cast Int.cast_pos.mp h0
  have hsum_ge : (n : ℝ) ≤ ∑ j : Fin n, x j := by
    have hZ : (n : ℤ) ≤ ∑ j : Fin n, z j := by
      calc (n : ℤ) = ∑ _ : Fin n, (1 : ℤ) := by simp
        _ ≤ ∑ j : Fin n, z j := Finset.sum_le_sum fun j _ ↦ hz_ge j
    calc (n : ℝ) ≤ ((∑ j : Fin n, z j : ℤ) : ℝ) := by exact_mod_cast hZ
      _ = ∑ j : Fin n, x j := by simp [hz]
  linarith

/-- Example (8) unimodularity: `Δ(dimDependentSimplexMatrix n) = 1` for all `n`. -/
theorem dimDependentSimplexMatrix_maxFullColMinor (n : ℕ) :
    (dimDependentSimplexMatrix n).maxFullColMinor = 1 := by
  classical
  set A := dimDependentSimplexMatrix n
  have hle : A.maxFullColMinor ≤ 1 := by
    rw [Matrix.maxFullColMinor_def, Finset.fold_max_le]
    refine ⟨zero_le_one, fun e _ ↦ ?_⟩
    by_cases hlast : Fin.last n ∈ Set.range e
    · obtain ⟨i_last, hi_last⟩ := hlast
      let missing_set : Finset (Fin (n + 1)) :=
        Finset.univ.filter fun k : Fin (n + 1) ↦ k ∉ Set.range e
      have hmiss : missing_set = Finset.univ \ Finset.univ.image e := by
        ext k; simp [missing_set]
      have hcard_miss : missing_set.card = 1 := by
        rw [hmiss, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin,
          Fintype.card_fin]
        omega
      obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcard_miss
      have hk₀_not : k₀ ∉ Set.range e := by
        have : k₀ ∈ missing_set := hk₀ ▸ Finset.mem_singleton_self k₀
        exact (Finset.mem_filter.mp this).2
      have hk₀_ne_last : k₀ ≠ Fin.last n := fun h ↦ hk₀_not ⟨i_last, hi_last.trans h.symm⟩
      obtain ⟨j₀, hj₀_eq⟩ := Fin.exists_castSucc_eq.mpr hk₀_ne_last
      set P : Matrix (Fin n) (Fin n) ℤ := A.submatrix e id
      have hP_last : ∀ c : Fin n, P i_last c = 1 := fun c ↦ by
        change A (e i_last) c = 1
        rw [hi_last, show A (Fin.last n) c = (1 : ℤ) from
          congrFun (dimDependentSimplexMatrix_last n) c]
      have hP_ne (i : Fin n) (hi : i ≠ i_last) :
          ∃ j : Fin n, e i = j.castSucc ∧ j ≠ j₀ ∧
            ∀ c : Fin n, P i c = (-(Pi.single j (1 : ℤ) : Fin n → ℤ)) c := by
        have hne_l : e i ≠ Fin.last n := fun h ↦ hi (e.injective (h.trans hi_last.symm))
        obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hne_l
        have hj_ne : j ≠ j₀ := fun heq ↦ hk₀_not ⟨i, hj.symm.trans (by rw [heq, hj₀_eq])⟩
        refine ⟨j, hj.symm, hj_ne, fun c ↦ ?_⟩
        change A (e i) c = (-(Pi.single j (1 : ℤ) : Fin n → ℤ)) c
        rw [← hj]
        exact congrFun (dimDependentSimplexMatrix_castSucc n j) c
      let τ_fun : Fin n → Fin n := fun i ↦
        if hi : i = i_last then j₀ else (hP_ne i hi).choose
      have hτ_inj : Function.Injective τ_fun := fun a b hab ↦ by
        by_cases ha : a = i_last <;> by_cases hb : b = i_last
        · exact ha.trans hb.symm
        · exfalso
          have hchoose := (hP_ne b hb).choose_spec
          have h1 : τ_fun a = j₀ := by simp [τ_fun, ha]
          have h2 : τ_fun b = (hP_ne b hb).choose := by simp [τ_fun, hb]
          rw [h1, h2] at hab
          exact hchoose.2.1 hab.symm
        · exfalso
          have hchoose := (hP_ne a ha).choose_spec
          have h1 : τ_fun a = (hP_ne a ha).choose := by simp [τ_fun, ha]
          have h2 : τ_fun b = j₀ := by simp [τ_fun, hb]
          rw [h1, h2] at hab
          exact hchoose.2.1 hab
        · have ha_sp := (hP_ne a ha).choose_spec
          have hb_sp := (hP_ne b hb).choose_spec
          have h1 : τ_fun a = (hP_ne a ha).choose := by simp [τ_fun, ha]
          have h2 : τ_fun b = (hP_ne b hb).choose := by simp [τ_fun, hb]
          rw [h1, h2] at hab
          exact e.injective (ha_sp.1.trans (by rw [hab, ← hb_sp.1]))
      let τ : Equiv.Perm (Fin n) :=
        Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj)
      let P_row : Fin n → Fin n → ℤ := fun i c ↦ P i c
      have hsum_rows : P i_last + ∑ i ∈ Finset.univ.erase i_last, P i =
          (Pi.single j₀ (1 : ℤ) : Fin n → ℤ) := by
        change P_row i_last + ∑ i ∈ Finset.univ.erase i_last, P_row i =
          (Pi.single j₀ (1 : ℤ) : Fin n → ℤ)
        ext c
        simp only [Pi.add_apply, Finset.sum_apply]
        change P i_last c + ∑ i ∈ Finset.univ.erase i_last, P i c = _
        rw [hP_last c]
        have hP_sum : ∑ i ∈ Finset.univ.erase i_last, P i c =
            ∑ j ∈ Finset.univ.erase j₀, (-(Pi.single j (1 : ℤ) : Fin n → ℤ)) c := by
          refine Finset.sum_bij (fun i _ ↦ τ i)
            (fun i hi ↦ ?_)
            (fun i₁ _ i₂ _ h ↦ τ.injective h)
            (fun j hj ↦ ?_)
            (fun i hi ↦ ?_)
          · have hne : i ≠ i_last := (Finset.mem_erase.mp hi).1
            have hτ_last : τ i_last = j₀ := by simp [τ, τ_fun]
            have hne_j : τ i ≠ j₀ := fun h ↦ hne (τ.injective (h.trans hτ_last.symm))
            exact Finset.mem_erase.mpr ⟨hne_j, Finset.mem_univ _⟩
          · refine ⟨τ.symm j, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩,
              τ.apply_symm_apply j⟩
            have htj : τ (τ.symm j) = j := τ.apply_symm_apply j
            rw [h] at htj
            simp only [τ, Equiv.coe_ofBijective, τ_fun, ↓reduceDIte] at htj
            exact (Finset.mem_erase.mp hj).1 htj.symm
          · have hne : i ≠ i_last := (Finset.mem_erase.mp hi).1
            have hsp := (hP_ne i hne).choose_spec
            have hτi : τ i = (hP_ne i hne).choose := by simp [τ, τ_fun, hne]
            rw [hτi]
            simpa using hsp.2.2 c
        rw [hP_sum]
        by_cases hcj : c = j₀
        · subst hcj
          have h0 : ∑ j ∈ Finset.univ.erase c, (-(Pi.single j (1 : ℤ) : Fin n → ℤ)) c = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              simp [Ne.symm (Finset.mem_erase.mp hj).1]
          rw [h0, add_zero]
          simp
        · have hmem : c ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hcj, Finset.mem_univ c⟩
          rw [Finset.sum_eq_single c
            (fun j _ hjc ↦ by simp [Ne.symm hjc])
            (fun h ↦ (h hmem).elim)]
          simp [hcj]
      set Q : Matrix (Fin n) (Fin n) ℤ := P.updateRow i_last (Pi.single j₀ 1)
      have hdet_eq : Q.det = P.det := by
        have h := Matrix.det_updateRow_sum_aux P (Finset.univ.erase i_last)
          (Finset.notMem_erase i_last Finset.univ) (fun _ ↦ 1) 1
        simp only [one_smul] at h
        rw [hsum_rows] at h
        exact h
      let sgn : Fin n → ℤ := fun i ↦ if i = i_last then 1 else -1
      have hQ_eq : Q = Matrix.diagonal sgn * ((1 : Matrix (Fin n) (Fin n) ℤ).submatrix τ id) := by
        ext i c
        rw [Matrix.mul_apply, Finset.sum_eq_single i
          (fun k _ hki ↦ by simp [Ne.symm hki])
          (fun h ↦ (h (Finset.mem_univ i)).elim)]
        rw [Matrix.diagonal_apply_eq, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
        by_cases hi : i = i_last
        · subst hi
          have hτ_last : τ i = j₀ := by simp [τ, τ_fun]
          have hQi : Q i c = (Pi.single j₀ (1 : ℤ) : Fin n → ℤ) c := by
            change (P.updateRow i (Pi.single j₀ (1 : ℤ))) i c = _
            rw [Matrix.updateRow_self]
          rw [hQi, hτ_last]
          by_cases hc : j₀ = c
          · subst hc; simp [sgn]
          · simp [sgn, hc]
        · have hsp := (hP_ne i hi).choose_spec
          have hτi : τ i = (hP_ne i hi).choose := by simp [τ, τ_fun, hi]
          have hQic : Q i c = P i c := by
            change (P.updateRow i_last (Pi.single j₀ (1 : ℤ))) i c = P i c
            rw [Matrix.updateRow_ne hi]
          rw [hQic, hsp.2.2 c, hτi]
          by_cases hc : (hP_ne i hi).choose = c
          · subst hc; simp [sgn, hi]
          · simp [sgn, hi, hc]
      rw [← hdet_eq, hQ_eq, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permute,
        Matrix.det_one, mul_one, abs_mul]
      have hprod_abs : |∏ i : Fin n, sgn i| = 1 := by
        rw [Finset.abs_prod]
        have h1 : ∀ i ∈ Finset.univ, |sgn i| = 1 := fun i _ ↦ by
          dsimp [sgn]; split_ifs <;> norm_num
        rw [Finset.prod_congr rfl h1, Finset.prod_const_one]
      rw [hprod_abs, one_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    · have hex : ∀ i : Fin n, ∃ j : Fin n, e i = j.castSucc := fun i ↦ by
        obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr fun (h : e i = Fin.last n) ↦ hlast ⟨i, h⟩
        exact ⟨j, hj.symm⟩
      let τ_fun : Fin n → Fin n := fun i ↦ (hex i).choose
      have hτ_inj : Function.Injective τ_fun := fun a b hab ↦ by
        dsimp only [τ_fun] at hab
        exact e.injective ((hex a).choose_spec.trans (by rw [hab, ← (hex b).choose_spec]))
      let τ : Equiv.Perm (Fin n) :=
        Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj)
      have hsub : A.submatrix e id = (-1 : Matrix (Fin n) (Fin n) ℤ).submatrix τ id := by
        ext i c
        simp only [Matrix.submatrix_apply, id_eq]
        have he_i : e i = (τ i).castSucc := (hex i).choose_spec
        rw [he_i]
        have hrow := congrFun (dimDependentSimplexMatrix_castSucc n (τ i)) c
        change A (τ i).castSucc c = _ at hrow
        rw [hrow]
        by_cases htc : τ i = c
        · subst htc; simp
        · simp [htc]
      rw [hsub, Matrix.det_permute, Matrix.det_neg, Matrix.det_one, abs_mul, abs_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  refine le_antisymm hle ?_
  let e0 : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
  have hsub0 : A.submatrix e0 id = (-1 : Matrix (Fin n) (Fin n) ℤ) := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, e0, Function.Embedding.coeFn_mk]
    have hrow := congrFun (dimDependentSimplexMatrix_castSucc n i) j
    change A i.castSucc j = _ at hrow
    rw [hrow]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have h1 : (1 : ℤ) ≤ |(A.submatrix e0 id).det| := by
    rw [hsub0, Matrix.det_neg, Matrix.det_one, mul_one]
    simp
  exact h1.trans (A.abs_det_submatrix_le_maxFullColMinor e0)

/-- Full column rank of `dimDependentSimplexMatrix n`. -/
theorem dimDependentSimplexMatrix_rank (n : ℕ) :
    ((dimDependentSimplexMatrix n).map (Int.cast : ℤ → ℝ)).rank = n := by
  let A_R : Matrix (Fin (n + 1)) (Fin n) ℝ :=
    (dimDependentSimplexMatrix n).map (Int.cast : ℤ → ℝ)
  have hle : A_R.rank ≤ n := by
    rw [Matrix.rank_eq_finrank_span_row]
    calc Module.finrank ℝ (Submodule.span ℝ (Set.range A_R.row))
        ≤ Module.finrank ℝ (Fin n → ℝ) := Submodule.finrank_le _
      _ = n := Module.finrank_fin_fun ℝ
  refine le_antisymm hle ?_
  let e0 : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
  have hsub : A_R.submatrix e0 id = (-1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, e0, Function.Embedding.coeFn_mk,
      Matrix.map_apply, A_R]
    have hrow := congrFun (dimDependentSimplexMatrix_castSucc n i) j
    rw [hrow]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hsurj : (A_R.submatrix e0 id).mulVec.Surjective := fun y ↦
    ⟨-y, by rw [hsub, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]⟩
  exact (Matrix.rank_submatrix_le A_R e0 id).trans' <| by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj, Fintype.card_fin]

/-- Boundedness and nonemptiness of the simplex in Example (8). -/
theorem dimDependentSimplex_isBounded_and_nonempty (n : ℕ) :
    Bornology.IsBounded (intPolyhedron (dimDependentSimplexMatrix n) (dimDependentSimplexRhs n)) ∧
      (intPolyhedron (dimDependentSimplexMatrix n) (dimDependentSimplexRhs n)).Nonempty := by
  refine ⟨?_, ⟨0, (mem_dimDependentSimplex_iff n 0).mpr ⟨fun _ ↦ le_rfl, by simp⟩⟩⟩
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)]
  refine ⟨(n : ℝ), fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)]
  obtain ⟨hnn, hsum⟩ := (mem_dimDependentSimplex_iff n x).mp hx
  intro j
  rw [Real.norm_of_nonneg (hnn j)]
  exact (Finset.single_le_sum (fun k _ ↦ hnn k) (Finset.mem_univ j)).trans hsum

/-- Every row of `dimDependentSimplexMatrix n` defines a facet of the simplex in Example (8)
for `n ≥ 1`. -/
theorem dimDependentSimplex_isFacetRow {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    IsFacetRow (dimDependentSimplexMatrix n) (fun k ↦ (dimDependentSimplexRhs n k : ℝ)) i := by
  rw [isFacetRow_iff]
  let A := dimDependentSimplexMatrix n
  let b : Fin (n + 1) → ℝ := fun k ↦ (dimDependentSimplexRhs n k : ℝ)
  let A_R : Matrix (Fin (n + 1)) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let P := polyhedron A_R b
  have hP_eq : P = intPolyhedron (dimDependentSimplexMatrix n) (dimDependentSimplexRhs n) := by
    rw [intPolyhedron_def]
  have h0_mem : (0 : Fin n → ℝ) ∈ P := by
    rw [hP_eq, mem_dimDependentSimplex_iff]
    exact ⟨fun _ ↦ le_rfl, by simp⟩
  have hv_mem (j : Fin n) : ((n : ℝ) • Pi.single j (1 : ℝ)) ∈ P := by
    rw [hP_eq, mem_dimDependentSimplex_iff]
    refine ⟨fun k ↦ ?_, by simp [Pi.single_apply]⟩
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · let F : Set (Fin n → ℝ) := {x ∈ P | (A_R *ᵥ x) (Fin.last n) = b (Fin.last n)}
    have hrow_last (x : Fin n → ℝ) : (A_R *ᵥ x) (Fin.last n) = ∑ j : Fin n, x j := by
      simp [A_R, A, Matrix.mulVec, dotProduct]
    have hb_last : b (Fin.last n) = (n : ℝ) := by simp [b, dimDependentSimplexRhs_def]
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have h1 := congrFun h0 ⟨0, hn⟩
      rw [dimDependentSimplexMatrix_last] at h1
      simp at h1
    · let j0 : Fin n := ⟨0, hn⟩
      refine ⟨(n : ℝ) • Pi.single j0 (1 : ℝ), hv_mem j0, ?_⟩
      rw [hrow_last]
      simp [dimDependentSimplexRhs_def, Pi.single_apply]
    · let v0 : Fin n → ℝ := (n : ℝ) • Pi.single ⟨0, hn⟩ (1 : ℝ)
      have hv0F : v0 ∈ F := ⟨hv_mem ⟨0, hn⟩, by
        rw [hrow_last, hb_last]; simp [v0, Pi.single_apply]⟩
      let S_dir := (affineSpan ℝ F).direction
      let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦ ∑ j : Fin n, x j
          map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
          map_smul' := fun c x ↦ by simp [Finset.mul_sum] }
      have hdir_le : S_dir ≤ LinearMap.ker φ := by
        dsimp only [S_dir]
        rw [direction_affineSpan]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, hxF, y, hyF, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        change φ (x -ᵥ y) = 0
        rw [vsub_eq_sub, map_sub]
        have hx_sum : ∑ j : Fin n, x j = (n : ℝ) := by
          rw [← hrow_last x, hxF.2, hb_last]
        have hy_sum : ∑ j : Fin n, y j = (n : ℝ) := by
          rw [← hrow_last y, hyF.2, hb_last]
        simp [φ, hx_sum, hy_sum]
      have hker_dim : Module.finrank ℝ (LinearMap.ker φ) + 1 = n := by
        have hsurj : LinearMap.range φ = ⊤ := by
          rw [LinearMap.range_eq_top]
          intro r
          refine ⟨(r / (n : ℝ)) • fun _ ↦ 1, ?_⟩
          have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
          simp [φ, hn0]
        have hrt := LinearMap.finrank_range_add_finrank_ker φ
        rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrt
        omega
      have hle_dim : Module.finrank ℝ S_dir + 1 ≤ n := by
        have := Submodule.finrank_mono hdir_le
        omega
      let J := {j : Fin n // j ≠ ⟨0, hn⟩}
      let w : J → Fin n → ℝ := fun j ↦ (n : ℝ) • Pi.single j.1 (1 : ℝ) - v0
      have hw_mem (j : J) : w j ∈ S_dir := by
        have hmem : (n : ℝ) • Pi.single j.1 (1 : ℝ) ∈ F := ⟨hv_mem j.1, by
          rw [hrow_last, hb_last]; simp [Pi.single_apply]⟩
        dsimp only [S_dir]
        rw [direction_affineSpan]
        exact vsub_mem_vectorSpan ℝ hmem hv0F
      have hw_li : LinearIndependent ℝ w := by
        rw [Fintype.linearIndependent_iff]
        intro c hc j
        have hcj := congrFun hc j.1
        have hj0 : j.1 ≠ ⟨0, hn⟩ := j.2
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
        have hsum0 : c j * (n : ℝ) = 0 := by
          have hcj' : (∑ i : J, c i * ((n : ℝ) * (Pi.single i.1 (1 : ℝ) : Fin n → ℝ) j.1 -
              (n : ℝ) * (Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ) : Fin n → ℝ) j.1)) = 0 := by
            simpa [w, v0, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcj
          rw [Finset.sum_eq_single j
            (fun t _ htj ↦ by
              have h1 : t.1 ≠ j.1 := fun h ↦ htj (Subtype.ext h)
              simp [hj0, h1.symm])
            (fun h ↦ (h (Finset.mem_univ j)).elim)] at hcj'
          simpa [Pi.single_apply, hj0] using hcj'
        exact (mul_eq_zero.mp hsum0).resolve_right hn0
      have hcard_J : Fintype.card J + 1 = n := by
        have hcard_c := Fintype.card_subtype_compl (fun j : Fin n ↦ j = ⟨0, hn⟩)
        rw [Fintype.card_subtype_eq, Fintype.card_fin] at hcard_c
        change Fintype.card J = n - 1 at hcard_c
        omega
      have hge_dim : Fintype.card J ≤ Module.finrank ℝ S_dir := by
        have hspan_le : Submodule.span ℝ (Set.range w) ≤ S_dir :=
          Submodule.span_le.mpr (Set.range_subset_iff.mpr hw_mem)
        have h1 : Fintype.card J = Module.finrank ℝ (Submodule.span ℝ (Set.range w)) :=
          (linearIndependent_iff_card_eq_finrank_span.mp hw_li)
        exact h1 ▸ Submodule.finrank_mono hspan_le
      change Module.finrank ℝ S_dir + 1 = n
      omega
  · let F : Set (Fin n → ℝ) := {x ∈ P | (A_R *ᵥ x) k.castSucc = b k.castSucc}
    have hrow_k (x : Fin n → ℝ) : (A_R *ᵥ x) k.castSucc = -x k := by
      simp only [A_R, A, Matrix.mulVec, dotProduct, Matrix.map_apply]
      have hr : (fun j ↦ ((dimDependentSimplexMatrix n k.castSucc j : ℤ) : ℝ)) =
          fun j ↦ (((-(Pi.single k (1 : ℤ) : Fin n → ℤ)) j : ℤ) : ℝ) := by
        ext j; simp [dimDependentSimplexMatrix_castSucc]
      simp [Pi.single_apply]
    have hb_k : b k.castSucc = 0 := by simp [b, dimDependentSimplexRhs_def]
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      have h1 := congrFun h0 k
      rw [dimDependentSimplexMatrix_castSucc] at h1
      simp at h1
    · refine ⟨0, h0_mem, ?_⟩
      rw [hrow_k]
      simp [dimDependentSimplexRhs_def]
    · have h0F : (0 : Fin n → ℝ) ∈ F := ⟨h0_mem, by
        rw [hrow_k, hb_k, Pi.zero_apply, neg_zero]⟩
      let S_dir := (affineSpan ℝ F).direction
      let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj k
      have hdir_le : S_dir ≤ LinearMap.ker φ := by
        dsimp only [S_dir]
        rw [direction_affineSpan]
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨x, hxF, y, hyF, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        change φ (x -ᵥ y) = 0
        rw [vsub_eq_sub, map_sub]
        have hxk : x k = 0 := by
          have h2 := hxF.2
          rw [hrow_k, hb_k] at h2
          linarith
        have hyk : y k = 0 := by
          have h2 := hyF.2
          rw [hrow_k, hb_k] at h2
          linarith
        simp [φ, hxk, hyk]
      have hker_dim : Module.finrank ℝ (LinearMap.ker φ) + 1 = n := by
        have hsurj : LinearMap.range φ = ⊤ := by
          rw [LinearMap.range_eq_top]
          intro r
          exact ⟨r • Pi.single k 1, by simp [φ]⟩
        have hrt := LinearMap.finrank_range_add_finrank_ker φ
        rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrt
        omega
      have hle_dim : Module.finrank ℝ S_dir + 1 ≤ n := by
        have := Submodule.finrank_mono hdir_le
        omega
      let J := {j : Fin n // j ≠ k}
      let w : J → Fin n → ℝ := fun j ↦ (n : ℝ) • Pi.single j.1 (1 : ℝ)
      have hw_mem (j : J) : w j ∈ S_dir := by
        have hmem : w j ∈ F := ⟨hv_mem j.1, by
          rw [hrow_k, hb_k]
          simp [w, Pi.single_eq_of_ne (Ne.symm j.2)]⟩
        dsimp only [S_dir]
        rw [direction_affineSpan]
        simpa using vsub_mem_vectorSpan ℝ hmem h0F
      have hw_li : LinearIndependent ℝ w := by
        rw [Fintype.linearIndependent_iff]
        intro c hc j
        have hcj := congrFun hc j.1
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hn)
        have hsum0 : c j * (n : ℝ) = 0 := by
          have hcj' : (∑ i : J, c i * ((n : ℝ) * (Pi.single i.1 (1 : ℝ) : Fin n → ℝ) j.1)) = 0 := by
            simpa [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcj
          rw [Finset.sum_eq_single j
            (fun t _ htj ↦ by
              have h1 : t.1 ≠ j.1 := fun h ↦ htj (Subtype.ext h)
              simp [h1.symm])
            (fun h ↦ (h (Finset.mem_univ j)).elim)] at hcj'
          simpa [Pi.single_apply] using hcj'
        exact (mul_eq_zero.mp hsum0).resolve_right hn0
      have hcard_J : Fintype.card J + 1 = n := by
        have hcard_c := Fintype.card_subtype_compl (fun j : Fin n ↦ j = k)
        rw [Fintype.card_subtype_eq, Fintype.card_fin] at hcard_c
        change Fintype.card J = n - 1 at hcard_c
        omega
      have hge_dim : Fintype.card J ≤ Module.finrank ℝ S_dir := by
        have hspan_le : Submodule.span ℝ (Set.range w) ≤ S_dir :=
          Submodule.span_le.mpr (Set.range_subset_iff.mpr hw_mem)
        have h1 : Fintype.card J = Module.finrank ℝ (Submodule.span ℝ (Set.range w)) :=
          (linearIndependent_iff_card_eq_finrank_span.mp hw_li)
        exact h1 ▸ Submodule.finrank_mono hspan_le
      change Module.finrank ℝ S_dir + 1 = n
      omega

/-- Example (8) width formula: `w(S) = w^F(S) = n` for all `n ≥ 1`. -/
theorem dimDependentSimplex_latticeWidth_eq_facetWidth_eq {n : ℕ} (hn : 1 ≤ n) :
    latticeWidth (intPolyhedron (dimDependentSimplexMatrix n) (dimDependentSimplexRhs n)) =
        (n : ℝ) ∧
      facetWidth (dimDependentSimplexMatrix n) (fun k ↦ (dimDependentSimplexRhs n k : ℝ)) =
        (n : ℝ) := by
  let A := dimDependentSimplexMatrix n
  let b : Fin (n + 1) → ℝ := fun k ↦ (dimDependentSimplexRhs n k : ℝ)
  let P := intPolyhedron A (dimDependentSimplexRhs n)
  have hP_eq : P = polyhedron (A.map (Int.cast : ℤ → ℝ)) b := by
    dsimp [P]; rw [intPolyhedron_def]
  obtain ⟨hbdd, hne⟩ := dimDependentSimplex_isBounded_and_nonempty n
  have hmax1 : A.maxFullColMinor = 1 := dimDependentSimplexMatrix_maxFullColMinor n
  have hrank : (A.map (Int.cast : ℤ → ℝ)).rank = n := dimDependentSimplexMatrix_rank n
  have hfac : ∀ i : Fin (n + 1), IsFacetRow A b i := dimDependentSimplex_isFacetRow hn
  have hlat_eq : latticeWidth P = facetWidth A b := by
    rw [hP_eq]
    exact latticeWidth_eq_facetWidth_of_maxFullColMinor_eq_one hmax1 hrank (hP_eq ▸ hbdd)
      (hP_eq ▸ hne) hfac
  have hsingle_row : ∀ i : Fin (n + 1),
      singleWidth (fun j ↦ (A i j : ℝ)) P = (n : ℝ) := fun i ↦ by
    have h0P : (0 : Fin n → ℝ) ∈ P :=
      (mem_dimDependentSimplex_iff n 0).mpr ⟨fun _ ↦ le_rfl, by simp⟩
    have hvP (j : Fin n) : ((n : ℝ) • Pi.single j (1 : ℝ)) ∈ P := by
      rw [mem_dimDependentSimplex_iff]
      refine ⟨fun k ↦ ?_, by simp [Pi.single_apply]⟩
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · have hdot (x : Fin n → ℝ) : (fun j ↦ (A (Fin.last n) j : ℝ)) ⬝ᵥ x = ∑ j : Fin n, x j := by
        simp [A, dotProduct]
      have hsup : sSup ((fun x : Fin n → ℝ ↦ (fun j ↦ (A (Fin.last n) j : ℝ)) ⬝ᵥ x) '' P) =
          (n : ℝ) := by
        refine le_antisymm (csSup_le (hne.image _) ?_) (le_csSup ?_ ?_)
        · rintro _ ⟨x, hx, rfl⟩
          dsimp only
          rw [hdot x]
          exact ((mem_dimDependentSimplex_iff n x).mp hx).2
        · refine ⟨(n : ℝ), ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          dsimp only
          rw [hdot x]
          exact ((mem_dimDependentSimplex_iff n x).mp hx).2
        · refine ⟨(n : ℝ) • Pi.single ⟨0, hn⟩ (1 : ℝ), hvP ⟨0, hn⟩, ?_⟩
          dsimp only
          rw [hdot]
          simp [Pi.single_apply]
      have hinf : sInf ((fun x : Fin n → ℝ ↦ (fun j ↦ (A (Fin.last n) j : ℝ)) ⬝ᵥ x) '' P) =
          0 := by
        refine le_antisymm (csInf_le ?_ ⟨0, h0P, by dsimp only; rw [hdot]; simp⟩)
          (le_csInf (hne.image _) ?_)
        · refine ⟨0, ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          dsimp only
          rw [hdot x]
          exact Finset.sum_nonneg fun j _ ↦ ((mem_dimDependentSimplex_iff n x).mp hx).1 j
        · rintro _ ⟨x, hx, rfl⟩
          dsimp only
          rw [hdot x]
          exact Finset.sum_nonneg fun j _ ↦ ((mem_dimDependentSimplex_iff n x).mp hx).1 j
      rw [singleWidth_apply, hsup, hinf, sub_zero]
    · have hdot (x : Fin n → ℝ) : (fun j ↦ (A k.castSucc j : ℝ)) ⬝ᵥ x = -x k := by
        have hr : (fun j ↦ (A k.castSucc j : ℝ)) =
            fun j ↦ (((-(Pi.single k (1 : ℤ) : Fin n → ℤ)) j : ℤ) : ℝ) := by
          ext j; rw [show A k.castSucc = -Pi.single k (1 : ℤ) from
            dimDependentSimplexMatrix_castSucc n k]
        rw [hr]
        simp [dotProduct, Pi.single_apply]
      have hsup : sSup ((fun x : Fin n → ℝ ↦ (fun j ↦ (A k.castSucc j : ℝ)) ⬝ᵥ x) '' P) =
          0 := by
        refine le_antisymm (csSup_le (hne.image _) ?_)
          (le_csSup ?_ ⟨0, h0P, by dsimp only; rw [hdot]; simp⟩)
        · rintro _ ⟨x, hx, rfl⟩
          dsimp only
          rw [hdot x]
          linarith [((mem_dimDependentSimplex_iff n x).mp hx).1 k]
        · refine ⟨0, ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          dsimp only
          rw [hdot x]
          linarith [((mem_dimDependentSimplex_iff n x).mp hx).1 k]
      have hinf : sInf ((fun x : Fin n → ℝ ↦ (fun j ↦ (A k.castSucc j : ℝ)) ⬝ᵥ x) '' P) =
          -(n : ℝ) := by
        refine le_antisymm (csInf_le ?_ ⟨(n : ℝ) • Pi.single k (1 : ℝ), hvP k, ?_⟩)
          (le_csInf (hne.image _) ?_)
        · refine ⟨-(n : ℝ), ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          dsimp only
          rw [hdot x]
          obtain ⟨hnn, hsum⟩ := (mem_dimDependentSimplex_iff n x).mp hx
          linarith [Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ k)]
        · dsimp only; rw [hdot]; simp
        · rintro _ ⟨x, hx, rfl⟩
          dsimp only
          rw [hdot x]
          obtain ⟨hnn, hsum⟩ := (mem_dimDependentSimplex_iff n x).mp hx
          linarith [Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ k)]
      rw [singleWidth_apply, hsup, hinf, zero_sub, neg_neg]
  have hfacet_eq : facetWidth A b = (n : ℝ) := by
    rw [facetWidth_def, directionalWidth_def]
    have hS_eq : ((fun z : Fin n → ℤ ↦ singleWidth (fun j ↦ (z j : ℝ)) P) ''
        facetNormals A b) = {(n : ℝ)} := by
      ext r
      refine ⟨?_, ?_⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨i, _, rfl⟩ := mem_facetNormals_iff.mp hz
        exact Set.mem_singleton_iff.mpr (hsingle_row i)
      · rintro rfl
        exact ⟨A (Fin.last n), mem_facetNormals_iff.mpr ⟨Fin.last n, hfac (Fin.last n), rfl⟩,
          hsingle_row (Fin.last n)⟩
    rw [hP_eq] at hS_eq
    rw [hS_eq, csInf_singleton]
  exact ⟨hlat_eq.trans hfacet_eq, hfacet_eq⟩

end Papers.arxiv_2110_02893
