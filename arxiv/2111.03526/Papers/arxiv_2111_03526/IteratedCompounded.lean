module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juanjo Rué, Maximilian Wötzel, "Normal
   limiting distributions for systems of linear equations in random sets", arXiv:2111.03526,
   https://arxiv.org/abs/2111.03526, DOI: https://doi.org/10.1016/j.laa.2022.05.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03526.CompoundedMatrix
public import Papers.arxiv_2111_03526.ProperCounting

/-!
# Star-Glued and Iterated Self-Compounded Integer Matrices

Formalizes Section 2.1 (`\label{eq:milkyWayCompMat}` and `\label{lemma:milkyWayCompMat}`) of
`solutions-systems-draft_06.tex`:

1. **Star-glued matrices (`starGluedMat`)**: gluing `k` copies of `A` along shared columns
   `Q`, with exact rank `intRank A + t * intRank (colSubmatrix A Qᶜ)` for `k = t + 1`, positivity
   transfer, and bijective correspondence with `Q`-agreeing disjoint-outside-`Q` tuples of proper
   solutions.
2. **Iterated self-compounded matrices (`iterCompoundedSelf`)**: left-to-right iterated
   self-compounding along `Q` (`\label{eq:milkyWayCompMat}`), row/column permutation equivalence to
   `starGluedMat A Q (t + 2)`, exact rank and positivity (`\label{lemma:milkyWayCompMat}`), and
   proper-solution equivalence.

## Main declarations

* `starGluedMat`, `starGluedProj`, `mulVec_starGluedMat`,
  `intRank_starGluedMat_succ`, `isPositive_starGluedMat`,
  `isPositive_starGluedMat_of_isAbundant_card_eq_one`,
  `starGluedMatProperSolFinsetEquiv`: star-glued matrix API.
* `iterCompRows`, `iterCompCols`, `iterPivot`, `iterGluingEmb`,
  `iterRowEquiv`, `iterColEquiv`, `iterCompoundedSelf`,
  `iterCompoundedSelf_eq_reindex_starGluedMat`, `intRank_iterCompoundedSelf`,
  `isPositive_iterCompoundedSelf`, `milkyWayCompMat`, `iterRepeatVec`,
  `iterCompoundedSelfProperSolFinsetEquiv`: iterated self-compounded matrices matching
  `\label{eq:milkyWayCompMat}` and `\label{lemma:milkyWayCompMat}`.

## Source correspondence

Corresponds to `solutions-systems-draft_06.tex`,
Section `\label{sec:prelimLems}`, Subsection `\label{ssec:compounde-matrices}`:
* `\label{eq:milkyWayCompMat}`: `iterCompoundedSelf`,
  `iterCompoundedSelf_eq_reindex_starGluedMat`.
* `\label{lemma:milkyWayCompMat}`: `milkyWayCompMat`, `intRank_iterCompoundedSelf`,
  `isPositive_iterCompoundedSelf`.

## Source notes

No source divergences.
-/

@[expose] public section

namespace Papers.arxiv_2111_03526

open Matrix
open scoped Matrix Finset

/-! ### 1. Star-glued matrices (`starGluedMat`) -/

section StarGlued

/-- Star-glued matrix of `k` copies of `A` sharing the column set `Q`. -/
def starGluedMat {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m)) (k : ℕ) :
    Matrix (Fin k × Fin r) (↥Q ⊕ (Fin k × ↥Qᶜ)) ℤ :=
  Matrix.of fun ⟨c, i⟩ col ↦
    match col with
    | Sum.inl q => A i q.1
    | Sum.inr ⟨c', j⟩ => if c = c' then A i j.1 else 0

theorem starGluedMat_def {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m)) (k : ℕ) :
    starGluedMat A Q k = Matrix.of fun ⟨c, i⟩ col ↦
      match col with
      | Sum.inl q => A i q.1
      | Sum.inr ⟨c', j⟩ => if c = c' then A i j.1 else 0 := rfl

@[simp, grind =]
theorem starGluedMat_apply_inl {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m))
    (k : ℕ) (c : Fin k) (i : Fin r) (q : ↥Q) :
    starGluedMat A Q k ⟨c, i⟩ (Sum.inl q) = A i q.1 := rfl

@[simp, grind =]
theorem starGluedMat_apply_inr_same {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m))
    (k : ℕ) (c : Fin k) (i : Fin r) (j : ↥Qᶜ) :
    starGluedMat A Q k ⟨c, i⟩ (Sum.inr ⟨c, j⟩) = A i j.1 :=
  ite_eq_left rfl

@[simp, grind =]
theorem starGluedMat_apply_inr_ne {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m))
    (k : ℕ) {c c' : Fin k} (hne : c ≠ c') (i : Fin r) (j : ↥Qᶜ) :
    starGluedMat A Q k ⟨c, i⟩ (Sum.inr ⟨c', j⟩) = 0 :=
  ite_eq_right hne

/-- Column projection of a `starGluedMat A Q k` vector onto the `c`-th copy `Fin m → ℤ`. -/
def starGluedProj {m : ℕ} {Q : Finset (Fin m)} {k : ℕ} (c : Fin k)
    (z : ↥Q ⊕ (Fin k × ↥Qᶜ) → ℤ) : Fin m → ℤ :=
  fun j ↦ if hj : j ∈ Q then z (Sum.inl ⟨j, hj⟩) else z (Sum.inr ⟨c, ⟨j, Finset.mem_compl.mpr hj⟩⟩)

theorem starGluedProj_def {m : ℕ} {Q : Finset (Fin m)} {k : ℕ} (c : Fin k)
    (z : ↥Q ⊕ (Fin k × ↥Qᶜ) → ℤ) :
    starGluedProj c z = fun j ↦
      if hj : j ∈ Q then z (Sum.inl ⟨j, hj⟩)
      else z (Sum.inr ⟨c, ⟨j, Finset.mem_compl.mpr hj⟩⟩) := rfl

@[simp, grind =]
theorem starGluedProj_of_mem {m : ℕ} {Q : Finset (Fin m)} {k : ℕ} (c : Fin k)
    (z : ↥Q ⊕ (Fin k × ↥Qᶜ) → ℤ) {j : Fin m} (hj : j ∈ Q) :
    starGluedProj c z j = z (Sum.inl ⟨j, hj⟩) :=
  dite_eq_left hj

@[simp, grind =]
theorem starGluedProj_of_notMem {m : ℕ} {Q : Finset (Fin m)} {k : ℕ} (c : Fin k)
    (z : ↥Q ⊕ (Fin k × ↥Qᶜ) → ℤ) {j : Fin m} (hj : j ∉ Q) :
    starGluedProj c z j = z (Sum.inr ⟨c, ⟨j, Finset.mem_compl.mpr hj⟩⟩) :=
  dite_eq_right hj

theorem mulVec_starGluedMat {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m))
    (k : ℕ) (z : ↥Q ⊕ (Fin k × ↥Qᶜ) → ℤ) (c : Fin k) (i : Fin r) :
    (starGluedMat A Q k *ᵥ z) ⟨c, i⟩ = (A *ᵥ starGluedProj c z) i := by
  classical
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hQ : (∑ q : ↥Q, starGluedMat A Q k ⟨c, i⟩ (Sum.inl q) * z (Sum.inl q)) =
      ∑ j ∈ Q, A i j * starGluedProj c z j := by
    rw [← Finset.sum_coe_sort Q]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [starGluedMat_apply_inl, starGluedProj_of_mem c z q.2]
  have hQc : (∑ c' : Fin k, ∑ j : ↥Qᶜ,
      starGluedMat A Q k ⟨c, i⟩ (Sum.inr ⟨c', j⟩) * z (Sum.inr ⟨c', j⟩)) =
      ∑ j ∈ Qᶜ, A i j * starGluedProj c z j := by
    rw [Finset.sum_eq_single c]
    · rw [← Finset.sum_coe_sort Qᶜ]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [starGluedMat_apply_inr_same, starGluedProj_of_notMem c z (Finset.mem_compl.mp j.2)]
    · intro c' _ hc'
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [starGluedMat_apply_inr_ne A Q k hc'.symm, zero_mul]
    · intro hc
      exact absurd (Finset.mem_univ c) hc
  rw [hQ, hQc, add_comm]
  exact Finset.sum_compl_add_sum Q (fun j ↦ A i j * starGluedProj c z j)

private def finComplSplitEquiv {m : ℕ} (Q : Finset (Fin m)) : ↥Q ⊕ ↥Qᶜ ≃ Fin m where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun j := by
    classical
    exact if hj : j ∈ Q then Sum.inl ⟨j, hj⟩ else Sum.inr ⟨j, Finset.mem_compl.mpr hj⟩
  left_inv u := by
    classical
    rcases u with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact dite_eq_left hj
    · exact dite_eq_right (Finset.mem_compl.mp hj)
  right_inv j := by
    classical
    dsimp only
    by_cases hj : j ∈ Q
    · rw [dite_eq_left hj]; rfl
    · rw [dite_eq_right hj]; rfl

private lemma le_intRank_starGluedMat_succ {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Q : Finset (Fin m)) (t : ℕ) :
    intRank A + t * intRank (colSubmatrix A Qᶜ) ≤ intRank (starGluedMat A Q (t + 1)) := by
  classical
  let Mℚ : Matrix (Fin (t + 1) × Fin r) (↥Q ⊕ (Fin (t + 1) × ↥Qᶜ)) ℚ :=
    (starGluedMat A Q (t + 1)).map ((↑) : ℤ → ℚ)
  let rGroup : Fin (t + 1) × Fin r → Fin (t + 1) := Prod.fst
  let cGroup : ↥Q ⊕ (Fin (t + 1) × ↥Qᶜ) → Fin (t + 1) := Sum.elim (fun _ ↦ 0) Prod.fst
  have hlt_bt : Mℚ.IsLowerBlockTriangularBy rGroup cGroup := by
    rintro ⟨c, i⟩ col hlt
    rcases col with q | ⟨c', j⟩
    · exact False.elim (Nat.not_lt_zero _ hlt)
    · have hne : c ≠ c' := ne_of_lt hlt
      simp only [Mℚ, map_apply]
      rw [starGluedMat_apply_inr_ne A Q (t + 1) hne, Int.cast_zero]
  have hsum := hlt_bt.sum_rank_diagFiberBlock_le
  have h0 : (Mℚ.diagFiberBlock rGroup cGroup 0).rank = intRank A := by
    let eR : Fin r ≃ {p : Fin (t + 1) × Fin r // rGroup p = 0} :=
      { toFun := fun i ↦ ⟨⟨0, i⟩, rfl⟩
        invFun := fun p ↦ p.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨_, i⟩, hc⟩ ↦ Subtype.ext (Prod.ext hc.symm rfl) }
    let eC : (↥Q ⊕ ↥Qᶜ) ≃ {col : ↥Q ⊕ (Fin (t + 1) × ↥Qᶜ) // cGroup col = 0} :=
      { toFun := Sum.elim (fun q ↦ ⟨Sum.inl q, rfl⟩) (fun j ↦ ⟨Sum.inr ⟨0, j⟩, rfl⟩)
        invFun := fun col ↦ match col with
          | ⟨Sum.inl q, _⟩ => Sum.inl q
          | ⟨Sum.inr ⟨_, j⟩, _⟩ => Sum.inr j
        left_inv := fun u ↦ by cases u <;> rfl
        right_inv := fun ⟨col, hc⟩ ↦ by
          rcases col with q | ⟨c, j⟩
          · rfl
          · exact Subtype.ext (congrArg Sum.inr (Prod.ext hc.symm rfl)) }
    have hre :
        (Mℚ.diagFiberBlock rGroup cGroup 0).submatrix eR ((finComplSplitEquiv Q).symm.trans eC) =
          A.map ((↑) : ℤ → ℚ) := by
      ext i j
      dsimp only [submatrix_apply, diagFiberBlock_apply, Mℚ, map_apply, Equiv.trans_apply]
      by_cases hj : j ∈ Q
      · have hinv : (finComplSplitEquiv Q).symm j = Sum.inl ⟨j, hj⟩ := dite_eq_left hj
        rw [hinv]
        rfl
      · have hinv : (finComplSplitEquiv Q).symm j = Sum.inr ⟨j, Finset.mem_compl.mpr hj⟩ :=
          dite_eq_right hj
        rw [hinv]
        change ((starGluedMat A Q (t + 1) ⟨0, i⟩
          (Sum.inr ⟨0, ⟨j, Finset.mem_compl.mpr hj⟩⟩) : ℤ) : ℚ) = ((A i j : ℤ) : ℚ)
        rw [starGluedMat_apply_inr_same]
    rw [intRank_def, ← hre, rank_submatrix]
  have hc_pos {c : Fin (t + 1)} (hc : c ≠ 0) :
      (Mℚ.diagFiberBlock rGroup cGroup c).rank = intRank (colSubmatrix A Qᶜ) := by
    let eR : Fin r ≃ {p : Fin (t + 1) × Fin r // rGroup p = c} :=
      { toFun := fun i ↦ ⟨⟨c, i⟩, rfl⟩
        invFun := fun p ↦ p.1.2
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨_, i⟩, hc'⟩ ↦ Subtype.ext (Prod.ext hc'.symm rfl) }
    let eC : ↥Qᶜ ≃ {col : ↥Q ⊕ (Fin (t + 1) × ↥Qᶜ) // cGroup col = c} :=
      { toFun := fun j ↦ ⟨Sum.inr ⟨c, j⟩, rfl⟩
        invFun := fun col ↦ match col with
          | ⟨Sum.inl _, hq⟩ => absurd hq.symm hc
          | ⟨Sum.inr ⟨_, j⟩, _⟩ => j
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨col, hcol⟩ ↦ by
          rcases col with q | ⟨c', j⟩
          · exact absurd hcol.symm hc
          · exact Subtype.ext (congrArg Sum.inr (Prod.ext hcol.symm rfl)) }
    have hre : (Mℚ.diagFiberBlock rGroup cGroup c).submatrix eR eC =
        (colSubmatrix A Qᶜ).map ((↑) : ℤ → ℚ) := by
      ext i j
      change ((starGluedMat A Q (t + 1) ⟨c, i⟩ (Sum.inr ⟨c, j⟩) : ℤ) : ℚ) =
        ((A i j.1 : ℤ) : ℚ)
      rw [starGluedMat_apply_inr_same]
    rw [intRank_def, ← hre, rank_submatrix]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (t + 1))), h0] at hsum
  have htail : (∑ c ∈ Finset.univ.erase (0 : Fin (t + 1)),
      (Mℚ.diagFiberBlock rGroup cGroup c).rank) = t * intRank (colSubmatrix A Qᶜ) := by
    calc (∑ c ∈ Finset.univ.erase (0 : Fin (t + 1)),
            (Mℚ.diagFiberBlock rGroup cGroup c).rank)
        = ∑ _c ∈ Finset.univ.erase (0 : Fin (t + 1)), intRank (colSubmatrix A Qᶜ) :=
          Finset.sum_congr rfl fun c hc ↦ hc_pos (Finset.mem_erase.mp hc).1
      _ = t * intRank (colSubmatrix A Qᶜ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin, Nat.add_sub_cancel, smul_eq_mul]
  rw [htail] at hsum
  exact hsum

private lemma intRank_starGluedMat_succ_le {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Q : Finset (Fin m)) (t : ℕ) :
    intRank (starGluedMat A Q (t + 1)) ≤ intRank A + t * intRank (colSubmatrix A Qᶜ) := by
  classical
  let Mℚ : Matrix (Fin (t + 1) × Fin r) (↥Q ⊕ (Fin (t + 1) × ↥Qᶜ)) ℚ :=
    (starGluedMat A Q (t + 1)).map ((↑) : ℤ → ℚ)
  let Aℚ : Matrix (Fin r) (Fin m) ℚ := A.map ((↑) : ℤ → ℚ)
  let Acℚ : Matrix (Fin r) ↥Qᶜ ℚ := (colSubmatrix A Qᶜ).map ((↑) : ℤ → ℚ)
  let L₀ : (Fin m → ℚ) →ₗ[ℚ] ((↥Q ⊕ (Fin (t + 1) × ↥Qᶜ)) → ℚ) :=
    { toFun := fun w col ↦ match col with
        | Sum.inl q => w q.1
        | Sum.inr ⟨c, j⟩ => if c = 0 then w j.1 else 0
      map_add' := fun u v ↦ funext fun col ↦ by
        rcases col with q | ⟨c, j⟩
        · rfl
        · by_cases hc : c = 0 <;> simp [hc]
      map_smul' := fun r u ↦ funext fun col ↦ by
        rcases col with q | ⟨c, j⟩
        · rfl
        · by_cases hc : c = 0 <;> simp [hc] }
  let Lc (c : Fin (t + 1)) : (↥Qᶜ → ℚ) →ₗ[ℚ] ((↥Q ⊕ (Fin (t + 1) × ↥Qᶜ)) → ℚ) :=
    { toFun := fun u col ↦ match col with
        | Sum.inl _ => 0
        | Sum.inr ⟨c', j⟩ => if c' = 0 then -u j else if c' = c then u j else 0
      map_add' := fun u v ↦ funext fun col ↦ by
        rcases col with q | ⟨c', j⟩
        · simp
        · rcases eq_or_ne c' 0 with rfl | h0
          · simp only [Pi.add_apply, ite_true]; ring
          · rcases eq_or_ne c' c with rfl | hc
            · simp [h0]
            · simp [h0, hc]
      map_smul' := fun r u ↦ funext fun col ↦ by
        rcases col with q | ⟨c', j⟩
        · simp
        · rcases eq_or_ne c' 0 with rfl | h0
          · simp [smul_eq_mul]
          · rcases eq_or_ne c' c with rfl | hc
            · simp [h0, smul_eq_mul]
            · simp [h0, hc] }
  let S₀ : Submodule ℚ ((↥Q ⊕ (Fin (t + 1) × ↥Qᶜ)) → ℚ) :=
    Submodule.map L₀ (LinearMap.range Aℚᵀ.mulVecLin)
  let Sc (c : Fin (t + 1)) : Submodule ℚ ((↥Q ⊕ (Fin (t + 1) × ↥Qᶜ)) → ℚ) :=
    Submodule.map (Lc c) (LinearMap.range Acℚᵀ.mulVecLin)
  let sIdx : Finset (Fin (t + 1)) := Finset.univ.erase 0
  have hrange : LinearMap.range Mℚᵀ.mulVecLin ≤ S₀ ⊔ sIdx.sup Sc := by
    rintro _ ⟨v, rfl⟩
    let vc (c : Fin (t + 1)) : Fin r → ℚ := fun i ↦ v ⟨c, i⟩
    have heq : Mℚᵀ.mulVecLin v =
        L₀ (Aℚᵀ.mulVecLin (∑ c : Fin (t + 1), vc c)) +
          ∑ c ∈ sIdx, Lc c (Acℚᵀ.mulVecLin (vc c)) := by
      ext col
      simp only [coe_mulVecLin, mulVec, dotProduct, transpose_apply, Pi.add_apply,
        Finset.sum_apply, Mℚ, map_apply, Fintype.sum_prod_type]
      rcases col with q | ⟨c', j⟩
      · have h0 : (∑ c ∈ sIdx, Lc c (Acℚᵀ *ᵥ vc c) (Sum.inl q)) = 0 :=
          Finset.sum_eq_zero fun _ _ ↦ rfl
        rw [h0, add_zero]
        dsimp only [L₀, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct, transpose_apply, Aℚ,
          map_apply, vc]
        simp only [starGluedMat_apply_inl, Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_comm
      · rcases eq_or_ne c' 0 with rfl | h0
        · have hcol0 : (∑ c : Fin (t + 1), ∑ i : Fin r,
              ((starGluedMat A Q (t + 1) ⟨c, i⟩ (Sum.inr ⟨0, j⟩) : ℤ) : ℚ) * v ⟨c, i⟩) =
              ∑ i : Fin r, (A i j.1 : ℚ) * vc 0 i := by
            rw [Finset.sum_eq_single 0]
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [starGluedMat_apply_inr_same]
            · intro c _ hc
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              rw [starGluedMat_apply_inr_ne A Q (t + 1) hc, Int.cast_zero, zero_mul]
            · intro hz
              exact absurd (Finset.mem_univ 0) hz
          have hL0 : L₀ (Aℚᵀ *ᵥ ∑ c : Fin (t + 1), vc c) (Sum.inr ⟨0, j⟩) =
              ∑ i : Fin r, (A i j.1 : ℚ) * vc 0 i +
                ∑ c ∈ sIdx, ∑ i : Fin r, (A i j.1 : ℚ) * vc c i := by
            dsimp only [L₀, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct, transpose_apply,
              Aℚ, map_apply]
            rw [ite_eq_left rfl]
            calc ∑ i : Fin r, (A i j.1 : ℚ) * (∑ c : Fin (t + 1), vc c) i
                = ∑ c : Fin (t + 1), ∑ i : Fin r, (A i j.1 : ℚ) * vc c i := by
                    simp_rw [Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm
              _ = ∑ i : Fin r, (A i j.1 : ℚ) * vc 0 i +
                    ∑ c ∈ sIdx, ∑ i : Fin r, (A i j.1 : ℚ) * vc c i := by
                    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (t + 1)))]
          have hLc0 : (∑ c ∈ sIdx, Lc c (Acℚᵀ *ᵥ vc c) (Sum.inr ⟨0, j⟩)) =
              -(∑ c ∈ sIdx, ∑ i : Fin r, (A i j.1 : ℚ) * vc c i) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            dsimp only [Lc, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct, transpose_apply,
              Acℚ, map_apply, colSubmatrix_apply]
            rw [ite_eq_left rfl]
          rw [hcol0, hL0, hLc0, add_neg_cancel_right]
        · have hcolc : (∑ c : Fin (t + 1), ∑ i : Fin r,
              ((starGluedMat A Q (t + 1) ⟨c, i⟩ (Sum.inr ⟨c', j⟩) : ℤ) : ℚ) * v ⟨c, i⟩) =
              ∑ i : Fin r, (A i j.1 : ℚ) * vc c' i := by
            rw [Finset.sum_eq_single c']
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [starGluedMat_apply_inr_same]
            · intro c _ hc
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              rw [starGluedMat_apply_inr_ne A Q (t + 1) hc, Int.cast_zero, zero_mul]
            · intro hz
              exact absurd (Finset.mem_univ c') hz
          have hL0 : L₀ (Aℚᵀ *ᵥ ∑ c : Fin (t + 1), vc c) (Sum.inr ⟨c', j⟩) = 0 := by
            dsimp only [L₀, LinearMap.coe_mk, AddHom.coe_mk]
            exact ite_eq_right h0
          have hLcc : (∑ c ∈ sIdx, Lc c (Acℚᵀ *ᵥ vc c) (Sum.inr ⟨c', j⟩)) =
              ∑ i : Fin r, (A i j.1 : ℚ) * vc c' i := by
            rw [Finset.sum_eq_single c']
            · dsimp only [Lc, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct,
                transpose_apply, Acℚ, map_apply, colSubmatrix_apply]
              rw [ite_eq_right h0, ite_eq_left rfl]
            · intro c _ hne
              dsimp only [Lc, LinearMap.coe_mk, AddHom.coe_mk]
              rw [ite_eq_right h0, ite_eq_right hne.symm]
            · intro hc
              exact absurd (Finset.mem_erase.mpr ⟨h0, Finset.mem_univ c'⟩) hc
          rw [hcolc, hL0, zero_add, hLcc]
    rw [heq]
    refine Submodule.add_mem_sup (Submodule.mem_map_of_mem ⟨∑ c : Fin (t + 1), vc c, rfl⟩)
      (Submodule.sum_mem _ fun c hc ↦
        (Finset.le_sup (f := Sc) hc) (Submodule.mem_map_of_mem ⟨vc c, rfl⟩))
  have hsup_le (s : Finset (Fin (t + 1))) :
      Module.finrank ℚ ↥(s.sup Sc) ≤ ∑ c ∈ s, Module.finrank ℚ ↥(Sc c) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty, finrank_bot ℚ _, Finset.sum_empty]
    | @insert c s hcs ih =>
      rw [Finset.sum_insert hcs, Finset.sup_insert]
      exact (Submodule.finrank_add_le_finrank_add_finrank (Sc c) (s.sup Sc)).trans
        (Nat.add_le_add_left ih _)
  calc intRank (starGluedMat A Q (t + 1))
      = Mℚ.rank := rfl
    _ = Mℚᵀ.rank := (rank_transpose Mℚ).symm
    _ = Module.finrank ℚ (LinearMap.range Mℚᵀ.mulVecLin) := rfl
    _ ≤ Module.finrank ℚ ↥(S₀ ⊔ sIdx.sup Sc) := Submodule.finrank_mono hrange
    _ ≤ Module.finrank ℚ ↥S₀ + Module.finrank ℚ ↥(sIdx.sup Sc) :=
        Submodule.finrank_add_le_finrank_add_finrank _ _
    _ ≤ Module.finrank ℚ (LinearMap.range Aℚᵀ.mulVecLin) +
          ∑ _c ∈ sIdx, Module.finrank ℚ (LinearMap.range Acℚᵀ.mulVecLin) := by
        refine add_le_add (Submodule.finrank_map_le L₀ _)
          ((hsup_le sIdx).trans (Finset.sum_le_sum fun c _ ↦ Submodule.finrank_map_le (Lc c) _))
    _ = intRank A + t * intRank (colSubmatrix A Qᶜ) := by
        have h1 : Module.finrank ℚ (LinearMap.range Aℚᵀ.mulVecLin) = intRank A := by
          change Aℚᵀ.rank = intRank A; rw [rank_transpose]; rfl
        have h2 : Module.finrank ℚ (LinearMap.range Acℚᵀ.mulVecLin) =
            intRank (colSubmatrix A Qᶜ) := by
          change Acℚᵀ.rank = intRank (colSubmatrix A Qᶜ); rw [rank_transpose]; rfl
        rw [h1, h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, smul_eq_mul]

theorem intRank_starGluedMat_succ {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m))
    (t : ℕ) :
    intRank (starGluedMat A Q (t + 1)) = intRank A + t * intRank (colSubmatrix A Qᶜ) :=
  le_antisymm (intRank_starGluedMat_succ_le A Q t) (le_intRank_starGluedMat_succ A Q t)

/-- Positivity of `starGluedMat A Q k` when `A` is positive and `A^{\bar Q} y = 0` has an
everywhere-nonzero integer solution. -/
theorem isPositive_starGluedMat {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ} {Q : Finset (Fin m)}
    (k : ℕ) (hA : IsPositive A)
    (hy : ∃ y : ↥Qᶜ → ℤ, colSubmatrix A Qᶜ *ᵥ y = 0 ∧ ∀ j, y j ≠ 0) :
    IsPositive (starGluedMat A Q k) := by
  let liftVec (w : Fin m → ℤ) : ↥Q ⊕ (Fin k × ↥Qᶜ) → ℤ :=
    Sum.elim (fun q ↦ w q.1) (fun p ↦ w p.2.1)
  have hproj (w : Fin m → ℤ) (c : Fin k) : starGluedProj c (liftVec w) = w := funext fun j ↦ by
    by_cases hj : j ∈ Q
    · rw [starGluedProj_of_mem c _ hj]; rfl
    · rw [starGluedProj_of_notMem c _ hj]; rfl
  let colIdx : ↥Q ⊕ (Fin k × ↥Qᶜ) → Fin m := Sum.elim Subtype.val (fun p ↦ p.2.1)
  have hlift (w : Fin m → ℤ) (col) : liftVec w col = w (colIdx col) := by
    rcases col with q | ⟨c, j⟩ <;> rfl
  refine ⟨?_, fun col₁ col₂ hne ↦ ?_⟩
  · obtain ⟨x, hx0, hxpos⟩ := hA.1
    refine ⟨liftVec x, ?_, fun col ↦ by rw [hlift]; exact hxpos _⟩
    ext ⟨c, i⟩
    rw [mulVec_starGluedMat, hproj]
    exact congrFun hx0 i
  · by_cases hdiff : colIdx col₁ ≠ colIdx col₂
    · obtain ⟨w, hw0, hwne⟩ := hA.2 (colIdx col₁) (colIdx col₂) hdiff
      refine ⟨liftVec w, ?_, by simpa only [hlift] using hwne⟩
      ext ⟨c, i⟩
      rw [mulVec_starGluedMat, hproj]
      exact congrFun hw0 i
    · push Not at hdiff
      rcases col₁ with q₁ | ⟨c₁, j₁⟩ <;> rcases col₂ with q₂ | ⟨c₂, j₂⟩
      · exact absurd (congrArg Sum.inl (Subtype.ext hdiff)) hne
      · change q₁.1 = j₂.1 at hdiff
        exact absurd (hdiff ▸ q₁.2) (Finset.mem_compl.mp j₂.2)
      · change j₁.1 = q₂.1 at hdiff
        exact absurd (hdiff.symm ▸ q₂.2) (Finset.mem_compl.mp j₁.2)
      · have hj_eq : j₁ = j₂ := Subtype.ext hdiff
        have hc_ne : c₁ ≠ c₂ := fun hc ↦ hne (by subst hc; subst hj_eq; rfl)
        obtain ⟨y, hy0, hynz⟩ := hy
        let u : ↥Q ⊕ (Fin k × ↥Qᶜ) → ℤ :=
          Sum.elim (fun _ ↦ 0) (fun p ↦ if p.1 = c₁ then y p.2 else 0)
        refine ⟨u, ?_, ?_⟩
        · ext ⟨c, i⟩
          rw [mulVec_starGluedMat]
          rcases eq_or_ne c c₁ with rfl | hc
          · have heq : (A *ᵥ starGluedProj c u) i = (colSubmatrix A Qᶜ *ᵥ y) i := by
              simp only [mulVec, dotProduct, colSubmatrix_apply]
              rw [← Finset.sum_compl_add_sum Q (fun j ↦ A i j * starGluedProj c u j)]
              have h1 : (∑ j ∈ Q, A i j * starGluedProj c u j) = 0 :=
                Finset.sum_eq_zero fun j hj ↦ by
                  rw [starGluedProj_of_mem c u hj]
                  dsimp only [u]
                  rw [Sum.elim_inl, mul_zero]
              have h2 : (∑ j ∈ Qᶜ, A i j * starGluedProj c u j) = ∑ j : ↥Qᶜ, A i j.1 * y j := by
                rw [← Finset.sum_coe_sort Qᶜ]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [starGluedProj_of_notMem c u (Finset.mem_compl.mp j.2)]
                dsimp only [u]
                rw [Sum.elim_inr, ite_eq_left rfl]
              rw [h1, add_zero, h2]
            rw [heq]
            exact congrFun hy0 i
          · have hz : starGluedProj c u = 0 := funext fun j ↦ by
              by_cases hj : j ∈ Q
              · rw [starGluedProj_of_mem c u hj]; rfl
              · rw [starGluedProj_of_notMem c u hj]
                exact ite_eq_right hc
            rw [hz, mulVec_zero]; rfl
        · dsimp only [u]
          rw [Sum.elim_inr, Sum.elim_inr, ite_eq_left rfl, ite_eq_right hc_ne.symm]
          exact hynz j₁

theorem isPositive_starGluedMat_of_isAbundant_card_eq_one {r m : ℕ}
    {A : Matrix (Fin r) (Fin m) ℤ} {Q : Finset (Fin m)} (k : ℕ)
    (hA : IsPositive A) (hAb : IsAbundant A) (hQ : #Q = 1) :
    IsPositive (starGluedMat A Q k) := by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hQ
  have hcompl : ({i} : Finset (Fin m))ᶜ = Finset.univ.erase i := by ext j; simp
  refine isPositive_starGluedMat k hA ?_
  rw [hcompl]
  exact hAb.exists_ne_zero_sol_colSubmatrix_erase i

/-- Proper solutions of `starGluedMat A Q (t + 1)` in `[n]` correspond bijectively to
`(t + 1)`-tuples of proper solutions of `A` in `[n]` agreeing on `Q` and disjoint outside `Q`. -/
noncomputable def starGluedMatProperSolFinsetEquiv {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m)) (b : Fin r → ℤ) (n t : ℕ) :
    ↥(properSolFinset (starGluedMat A Q (t + 1)) (fun p ↦ b p.2) n) ≃
      {x : Fin (t + 1) → Fin m → ℤ |
        (∀ c, x c ∈ properSolFinset A b n) ∧
        ∀ c₁ c₂, c₁ ≠ c₂ → ∀ i j, x c₁ i = x c₂ j ↔ i = j ∧ i ∈ Q} where
  toFun z := ⟨fun c ↦ starGluedProj c z.1, by
    have hz := mem_properSolFinset.mp z.2
    refine ⟨fun c ↦ mem_properSolFinset.mpr ⟨?_, ?_, ?_⟩, fun c₁ c₂ hc i j ↦ ?_⟩
    · ext a
      rw [← mulVec_starGluedMat]
      exact congrFun hz.1 ⟨c, a⟩
    · intro i₁ i₂ heq
      dsimp only at heq
      by_cases h1 : i₁ ∈ Q <;> by_cases h2 : i₂ ∈ Q
      · rw [starGluedProj_of_mem c z.1 h1, starGluedProj_of_mem c z.1 h2] at heq
        exact congrArg Subtype.val (Sum.inl.inj (hz.2.1 heq))
      · rw [starGluedProj_of_mem c z.1 h1, starGluedProj_of_notMem c z.1 h2] at heq
        exact absurd (hz.2.1 heq) (by simp)
      · rw [starGluedProj_of_notMem c z.1 h1, starGluedProj_of_mem c z.1 h2] at heq
        exact absurd (hz.2.1 heq) (by simp)
      · rw [starGluedProj_of_notMem c z.1 h1, starGluedProj_of_notMem c z.1 h2] at heq
        exact congrArg Subtype.val (Prod.ext_iff.mp (Sum.inr.inj (hz.2.1 heq))).2
    · intro i
      dsimp only
      by_cases hi : i ∈ Q
      · rw [starGluedProj_of_mem c z.1 hi]; exact hz.2.2 _
      · rw [starGluedProj_of_notMem c z.1 hi]; exact hz.2.2 _
    · constructor
      · intro heq
        dsimp only at heq
        by_cases hi : i ∈ Q <;> by_cases hj : j ∈ Q
        · rw [starGluedProj_of_mem c₁ z.1 hi, starGluedProj_of_mem c₂ z.1 hj] at heq
          exact ⟨congrArg Subtype.val (Sum.inl.inj (hz.2.1 heq)), hi⟩
        · rw [starGluedProj_of_mem c₁ z.1 hi, starGluedProj_of_notMem c₂ z.1 hj] at heq
          exact absurd (hz.2.1 heq) (by simp)
        · rw [starGluedProj_of_notMem c₁ z.1 hi, starGluedProj_of_mem c₂ z.1 hj] at heq
          exact absurd (hz.2.1 heq) (by simp)
        · rw [starGluedProj_of_notMem c₁ z.1 hi, starGluedProj_of_notMem c₂ z.1 hj] at heq
          exact absurd (Prod.ext_iff.mp (Sum.inr.inj (hz.2.1 heq))).1 hc
      · rintro ⟨rfl, hi⟩
        dsimp only
        rw [starGluedProj_of_mem c₁ z.1 hi, starGluedProj_of_mem c₂ z.1 hi]⟩
  invFun x :=
    ⟨Sum.elim (fun q ↦ x.1 0 q.1) (fun p ↦ x.1 p.1 p.2.1), by
      let y := Sum.elim (fun (q : ↥Q) ↦ x.1 0 q.1) (fun (p : Fin (t + 1) × ↥Qᶜ) ↦ x.1 p.1 p.2.1)
      have hproj (c : Fin (t + 1)) : starGluedProj c y = x.1 c := funext fun j ↦ by
        by_cases hj : j ∈ Q
        · rw [starGluedProj_of_mem _ _ hj]
          rcases eq_or_ne c 0 with rfl | hc0
          · rfl
          · exact (x.2.2 0 c hc0.symm j j).mpr ⟨rfl, hj⟩
        · rw [starGluedProj_of_notMem _ _ hj]; rfl
      refine mem_properSolFinset.mpr ⟨?_, ?_, ?_⟩
      · ext ⟨c, a⟩
        rw [mulVec_starGluedMat, hproj c]
        exact congrFun (mem_properSolFinset.mp (x.2.1 c)).1 a
      · rintro (q₁ | ⟨c₁, j₁⟩) (q₂ | ⟨c₂, j₂⟩) h
        · exact congrArg Sum.inl (Subtype.ext ((mem_properSolFinset.mp (x.2.1 0)).2.1 h))
        · exfalso
          rcases eq_or_ne c₂ 0 with rfl | hc
          · exact Finset.mem_compl.mp j₂.2 ((mem_properSolFinset.mp (x.2.1 0)).2.1 h ▸ q₁.2)
          · exact Finset.mem_compl.mp j₂.2 (((x.2.2 0 c₂ hc.symm q₁.1 j₂.1).mp h).1 ▸ q₁.2)
        · exfalso
          rcases eq_or_ne c₁ 0 with rfl | hc
          · exact Finset.mem_compl.mp j₁.2 ((mem_properSolFinset.mp (x.2.1 0)).2.1 h |>.symm ▸ q₂.2)
          · exact Finset.mem_compl.mp j₁.2 (((x.2.2 c₁ 0 hc j₁.1 q₂.1).mp h).1.symm ▸ q₂.2)
        · rcases eq_or_ne c₁ c₂ with rfl | hc
          · exact congrArg (fun j : ↥Qᶜ ↦ Sum.inr (⟨c₁, j⟩ : Fin (t + 1) × ↥Qᶜ))
              (Subtype.ext ((mem_properSolFinset.mp (x.2.1 c₁)).2.1 h))
          · exact absurd ((x.2.2 c₁ c₂ hc j₁.1 j₂.1).mp h).2 (Finset.mem_compl.mp j₁.2)
      · rintro (q | ⟨c, j⟩)
        · exact (mem_properSolFinset.mp (x.2.1 0)).2.2 q.1
        · exact (mem_properSolFinset.mp (x.2.1 c)).2.2 j.1⟩
  left_inv z := Subtype.ext (funext fun col ↦ by
    rcases col with q | ⟨c, j⟩
    · exact starGluedProj_of_mem 0 z.1 q.2
    · exact starGluedProj_of_notMem c z.1 (Finset.mem_compl.mp j.2))
  right_inv x := Subtype.ext (funext fun c ↦ funext fun j ↦ by
    dsimp only
    by_cases hj : j ∈ Q
    · rw [starGluedProj_of_mem _ _ hj]
      rcases eq_or_ne c 0 with rfl | hc0
      · rfl
      · exact (x.2.2 0 c hc0.symm j j).mpr ⟨rfl, hj⟩
    · rw [starGluedProj_of_notMem _ _ hj]; rfl)

end StarGlued

/-! ### 2. Iterated self-compounded matrices (`\label{eq:milkyWayCompMat}`) -/

section IteratedCompounded

/-- Row dimension for left-to-right iterated compounding with `t + 2` copies of an `r`-row
matrix. -/
def iterCompRows (r : ℕ) : ℕ → ℕ
  | 0 => r + r
  | t + 1 => iterCompRows r t + r

theorem iterCompRows_eq (r t : ℕ) : iterCompRows r t = (t + 2) * r := by
  induction t with
  | zero => simp [iterCompRows]; ring
  | succ t ih => simp [iterCompRows, ih]; ring

/-- Column dimension for left-to-right iterated compounding of `t + 2` copies sharing `q`
columns. -/
def iterCompCols (m q : ℕ) : ℕ → ℕ
  | 0 => m + m - q
  | t + 1 => iterCompCols m q t + m - q

theorem iterCompCols_eq {m q : ℕ} (hq : q ≤ m) (t : ℕ) :
    iterCompCols m q t = (t + 2) * (m - q) + q := by
  induction t with
  | zero => simp [iterCompCols]; omega
  | succ t ih =>
    simp only [iterCompCols]
    rw [ih]
    have hadd : t + 1 + 2 = t + 3 := by omega
    have hmul : (t + 3) * (m - q) = (t + 2) * (m - q) + (m - q) := by ring
    rw [hadd, hmul]
    omega

/-- Pivot columns `[(t + 1) * (m - #Q), (t + 1) * (m - #Q) + #Q)` where the `(t + 2)`-th copy
is glued in left-to-right iterated self-compounding. -/
def iterPivot {m : ℕ} (Q : Finset (Fin m)) (t : ℕ) : Finset (Fin (iterCompCols m #Q t)) :=
  Finset.univ.filter fun k ↦
    (t + 1) * (m - #Q) ≤ k.1 ∧ k.1 < (t + 1) * (m - #Q) + #Q

theorem mem_iterPivot {m : ℕ} (Q : Finset (Fin m)) (t : ℕ) (k : Fin (iterCompCols m #Q t)) :
    k ∈ iterPivot Q t ↔ (t + 1) * (m - #Q) ≤ k.1 ∧ k.1 < (t + 1) * (m - #Q) + #Q := by
  simp [iterPivot]

theorem card_le_cols {m : ℕ} (Q : Finset (Fin m)) : #Q ≤ m :=
  (Finset.card_le_univ Q).trans_eq (Finset.card_fin m)

private noncomputable def iterPivotOrderIso {m : ℕ} (Q : Finset (Fin m)) (t : ℕ) :
    Fin #Q ≃o ↥(iterPivot Q t) where
  toFun a := ⟨⟨(t + 1) * (m - #Q) + a.1, by
    have ha := a.2
    have hm : (t + 2) * (m - #Q) = (t + 1) * (m - #Q) + (m - #Q) := by ring
    rw [iterCompCols_eq (card_le_cols Q), hm]
    omega⟩, (mem_iterPivot Q t _).mpr ⟨Nat.le_add_right _ _, by
      have ha := a.2; dsimp only; omega⟩⟩
  invFun k := ⟨k.1.1 - (t + 1) * (m - #Q), by
    have hk := (mem_iterPivot Q t k.1).mp k.2
    omega⟩
  left_inv a := Fin.ext (by simp)
  right_inv k := Subtype.ext (Fin.ext (by
    have hk := (mem_iterPivot Q t k.1).mp k.2
    change (t + 1) * (m - #Q) + (k.1.1 - (t + 1) * (m - #Q)) = k.1.1
    omega))
  map_rel_iff' := @fun a b ↦ Nat.add_le_add_iff_left

theorem card_iterPivot {m : ℕ} (Q : Finset (Fin m)) (t : ℕ) : #(iterPivot Q t) = #Q := by
  simpa using Fintype.card_congr (iterPivotOrderIso Q t).symm.toEquiv

theorem iterCompCols_succ_eq_card_iterPivot {m : ℕ} (Q : Finset (Fin m)) (t : ℕ) :
    iterCompCols m #Q t + m - #(iterPivot Q t) = iterCompCols m #Q (t + 1) := by
  rw [card_iterPivot Q t]; rfl

/-- Gluing embedding from `iterPivot Q t` onto `Q ⊆ Fin m` preserving increasing column order. -/
noncomputable def iterGluingEmb {m : ℕ} (Q : Finset (Fin m)) (t : ℕ) :
    ↥(iterPivot Q t) ↪ Fin m where
  toFun k := Q.orderEmbOfFin rfl ⟨k.1.1 - (t + 1) * (m - #Q), by
    have hk := (mem_iterPivot Q t k.1).mp k.2
    omega⟩
  inj' k₁ k₂ h := by
    have hval := congrArg Fin.val ((Q.orderEmbOfFin rfl).injective h)
    dsimp only at hval
    have hk₁ := (mem_iterPivot Q t k₁.1).mp k₁.2
    have hk₂ := (mem_iterPivot Q t k₂.1).mp k₂.2
    exact Subtype.ext (Fin.ext (by omega))

private lemma iterPivot_compl_emb {m : ℕ} (Q : Finset (Fin m)) (t : ℕ) :
    ∃ e : Fin ((t + 2) * (m - #Q)) ≃o ↥(iterPivot Q t)ᶜ,
      ∀ a, (e a).1.1 =
        if a.1 < (t + 1) * (m - #Q) then a.1 else a.1 + #Q := by
  have hm : (t + 2) * (m - #Q) = (t + 1) * (m - #Q) + (m - #Q) := by ring
  let f : Fin ((t + 2) * (m - #Q)) → ↥(iterPivot Q t)ᶜ := fun a ↦
    ⟨⟨if a.1 < (t + 1) * (m - #Q) then a.1 else a.1 + #Q, by
      have ha := a.2
      rw [iterCompCols_eq (card_le_cols Q)]
      split_ifs <;> omega⟩, by
      rw [Finset.mem_compl, mem_iterPivot]
      split_ifs <;> dsimp only <;> omega⟩
  have hf_strict : StrictMono f := by
    intro a b hab
    change (f a).1.1 < (f b).1.1
    dsimp only [f]
    split_ifs <;> omega
  have hf_bij : Function.Bijective f := by
    refine ⟨hf_strict.injective, fun ⟨k, hk⟩ ↦ ?_⟩
    rw [Finset.mem_compl, mem_iterPivot] at hk
    have hklt : k.1 < (t + 2) * (m - #Q) + #Q :=
      Nat.lt_of_lt_of_eq k.2 (iterCompCols_eq (card_le_cols Q) t)
    by_cases hk1 : k.1 < (t + 1) * (m - #Q)
    · refine ⟨⟨k.1, by omega⟩, Subtype.ext (Fin.ext ?_)⟩
      simp [f, hk1]
    · have hk2 : (t + 1) * (m - #Q) + #Q ≤ k.1 := by omega
      refine ⟨⟨k.1 - #Q, by omega⟩, Subtype.ext (Fin.ext ?_)⟩
      have hn : ¬ k.1 - #Q < (t + 1) * (m - #Q) := by omega
      simp only [f, hn, ↓reduceIte]
      omega
  exact ⟨{ toEquiv := Equiv.ofBijective f hf_bij, map_rel_iff' := hf_strict.le_iff_le },
    fun _ ↦ rfl⟩

/-- Left-to-right iterated self-compounded matrix `\label{eq:milkyWayCompMat}`:
`t = 0` is `compoundedSelf A Q` (`2` copies of `A`), and `t + 1` glues an additional copy of `A`
onto the shared `Q`-columns `iterPivot Q t`. -/
noncomputable def iterCompoundedSelf {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Q : Finset (Fin m)) : (t : ℕ) → Matrix (Fin (iterCompRows r t)) (Fin (iterCompCols m #Q t)) ℤ
  | 0 => compoundedSelf A Q
  | t + 1 =>
      (compounded (iterCompoundedSelf A Q t) A (iterPivot Q t) (iterGluingEmb Q t)).reindex
        (Equiv.refl _) (finCongr (iterCompCols_succ_eq_card_iterPivot Q t))

theorem iterCompoundedSelf_zero {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m)) :
    iterCompoundedSelf A Q 0 = compoundedSelf A Q := rfl

theorem iterCompoundedSelf_succ {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m))
    (t : ℕ) :
    iterCompoundedSelf A Q (t + 1) =
      (compounded (iterCompoundedSelf A Q t) A (iterPivot Q t) (iterGluingEmb Q t)).reindex
        (Equiv.refl _) (finCongr (iterCompCols_succ_eq_card_iterPivot Q t)) := rfl

/-- Row index bijection identifying `Fin (t + 2) × Fin r` with the rows of
`iterCompoundedSelf A Q t`. -/
def iterRowEquiv (r : ℕ) : (t : ℕ) → (Fin (t + 2) × Fin r) ≃ Fin (iterCompRows r t)
  | 0 =>
    { toFun := fun ⟨c, i⟩ ↦ if c = 0 then Fin.castAdd r i else Fin.natAdd r i
      invFun := fun a ↦
        if ha : a.1 < r then ⟨0, ⟨a.1, ha⟩⟩
        else ⟨1, ⟨a.1 - r, by have ha_lt : a.1 < r + r := a.2; omega⟩⟩
      left_inv := fun ⟨c, i⟩ ↦ by fin_cases c <;> simp
      right_inv := fun a ↦ by
        dsimp only
        by_cases ha : a.1 < r
        · exact Fin.ext (by simp [dite_eq_left ha])
        · have ha_lt : a.1 < r + r := a.2
          simp only [dite_eq_right ha, Fin.isValue, one_ne_zero, ↓reduceIte]
          exact Fin.ext (by dsimp only [Fin.val_natAdd]; omega) }
  | t + 1 =>
    let ih := iterRowEquiv r t
    { toFun := fun ⟨c, i⟩ ↦
        if hc : c.1 < t + 2 then Fin.castAdd r (ih ⟨⟨c.1, hc⟩, i⟩)
        else Fin.natAdd (iterCompRows r t) i
      invFun := fun a ↦
        if ha : a.1 < iterCompRows r t then
          let p := ih.symm ⟨a.1, ha⟩
          ⟨⟨p.1.1, by have hp := p.1.2; omega⟩, p.2⟩
        else ⟨Fin.last (t + 2), ⟨a.1 - iterCompRows r t, by
          have ha_lt : a.1 < iterCompRows r t + r := a.2
          omega⟩⟩
      left_inv := fun ⟨c, i⟩ ↦ by
        dsimp only [iterCompRows]
        by_cases hc : c.1 < t + 2
        · have ha : (ih ⟨⟨c.1, hc⟩, i⟩).1 < iterCompRows r t := (ih ⟨⟨c.1, hc⟩, i⟩).2
          rw [dite_eq_left hc]
          dsimp only [Fin.val_castAdd]
          rw [dite_eq_left ha]
          have heq : (ih.symm ⟨(ih ⟨⟨c.1, hc⟩, i⟩).1, ha⟩) = ⟨⟨c.1, hc⟩, i⟩ := by
            simp only [Fin.eta, Equiv.symm_apply_apply]
          exact Prod.ext (Fin.ext (by dsimp only; rw [heq])) (by dsimp only; rw [heq])
        · have hc2 := c.2
          have hc_eq : c.1 = t + 2 := by omega
          have hlast : c = Fin.last (t + 2) := Fin.ext (by simp [hc_eq])
          subst hlast
          have hnot : ¬ (Fin.natAdd (iterCompRows r t) i).1 < iterCompRows r t := by simp
          rw [dite_eq_right hc, dite_eq_right hnot]
          simp only [Fin.val_natAdd, add_tsub_cancel_left, Fin.eta]
      right_inv := fun a ↦ by
        dsimp only [iterCompRows]
        by_cases ha : a.1 < iterCompRows r t
        · have hlt : (ih.symm ⟨a.1, ha⟩).1.1 < t + 2 := (ih.symm ⟨a.1, ha⟩).1.2
          rw [dite_eq_left ha]
          dsimp only
          rw [dite_eq_left hlt]
          refine Fin.ext ?_
          simp only [Fin.val_castAdd]
          have heq : (⟨(ih.symm ⟨a.1, ha⟩).1.1, hlt⟩ : Fin (t + 2)) = (ih.symm ⟨a.1, ha⟩).1 := rfl
          rw [heq, Equiv.apply_symm_apply]
        · have ha_lt : a.1 < iterCompRows r t + r := a.2
          have hnot : ¬ (Fin.last (t + 2)).1 < t + 2 := by simp
          rw [dite_eq_right ha]
          dsimp only
          rw [dite_eq_right hnot]
          refine Fin.ext ?_
          simp only [Fin.val_natAdd]
          omega }

/-- Column index bijection identifying `↥Q ⊕ (Fin (t + 2) × ↥Qᶜ)` with the columns of
`iterCompoundedSelf A Q t`. -/
noncomputable def iterColEquiv {m : ℕ} (Q : Finset (Fin m)) (t : ℕ) :
    (↥Q ⊕ (Fin (t + 2) × ↥Qᶜ)) ≃ Fin (iterCompCols m #Q t) := by
  classical
  have hm_mul : (t + 1) * (m - #Q) + (m - #Q) = (t + 2) * (m - #Q) := by ring
  let toFun (u : ↥Q ⊕ (Fin (t + 2) × ↥Qᶜ)) : Fin (iterCompCols m #Q t) :=
    match u with
    | Sum.inl q => ⟨(t + 1) * (m - #Q) + ((Q.orderIsoOfFin rfl).symm q).1, by
        rw [iterCompCols_eq (card_le_cols Q), ← hm_mul]
        have hlt := ((Q.orderIsoOfFin rfl).symm q).2
        omega⟩
    | Sum.inr ⟨c, j⟩ =>
        let idx := ((leftComplOrderIso Q).symm j).1
        if hc : c.1 ≤ t then
          ⟨c.1 * (m - #Q) + idx, by
            rw [iterCompCols_eq (card_le_cols Q), ← hm_mul]
            have h1 : c.1 * (m - #Q) ≤ t * (m - #Q) := Nat.mul_le_mul_right _ hc
            have h2 : t * (m - #Q) + (m - #Q) = (t + 1) * (m - #Q) := by ring
            have hlt := ((leftComplOrderIso Q).symm j).2
            omega⟩
        else
          ⟨(t + 1) * (m - #Q) + #Q + idx, by
            rw [iterCompCols_eq (card_le_cols Q), ← hm_mul]
            have hlt := ((leftComplOrderIso Q).symm j).2
            omega⟩
  refine Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨?_, ?_⟩)
  · rintro (q₁ | ⟨c₁, j₁⟩) (q₂ | ⟨c₂, j₂⟩) h
    · have hval := congrArg Fin.val h
      dsimp only [toFun] at hval
      have hidx : (Q.orderIsoOfFin rfl).symm q₁ = (Q.orderIsoOfFin rfl).symm q₂ :=
        Fin.ext (by omega)
      exact congrArg Sum.inl ((Q.orderIsoOfFin rfl).symm.injective hidx)
    · exfalso
      have hval := congrArg Fin.val h
      dsimp only [toFun] at hval
      have h1 := ((Q.orderIsoOfFin rfl).symm q₁).2
      have h2 := ((leftComplOrderIso Q).symm j₂).2
      by_cases hc : c₂.1 ≤ t
      · rw [dite_eq_left hc] at hval
        dsimp only at hval
        have hle : c₂.1 * (m - #Q) ≤ t * (m - #Q) := Nat.mul_le_mul_right _ hc
        have hadd : t * (m - #Q) + (m - #Q) = (t + 1) * (m - #Q) := by ring
        omega
      · rw [dite_eq_right hc] at hval
        dsimp only at hval
        omega
    · exfalso
      have hval := congrArg Fin.val h
      dsimp only [toFun] at hval
      have h1 := ((leftComplOrderIso Q).symm j₁).2
      have h2 := ((Q.orderIsoOfFin rfl).symm q₂).2
      by_cases hc : c₁.1 ≤ t
      · rw [dite_eq_left hc] at hval
        dsimp only at hval
        have hle : c₁.1 * (m - #Q) ≤ t * (m - #Q) := Nat.mul_le_mul_right _ hc
        have hadd : t * (m - #Q) + (m - #Q) = (t + 1) * (m - #Q) := by ring
        omega
      · rw [dite_eq_right hc] at hval
        dsimp only at hval
        omega
    · have hval := congrArg Fin.val h
      dsimp only [toFun] at hval
      have h1 := ((leftComplOrderIso Q).symm j₁).2
      have h2 := ((leftComplOrderIso Q).symm j₂).2
      by_cases hc1 : c₁.1 ≤ t <;> by_cases hc2 : c₂.1 ≤ t
      · rw [dite_eq_left hc1, dite_eq_left hc2] at hval
        dsimp only at hval
        have hc_eq : c₁ = c₂ := Fin.ext (by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · have hle : c₁.1 + 1 ≤ c₂.1 := hlt
            have hmul : (c₁.1 + 1) * (m - #Q) ≤ c₂.1 * (m - #Q) := Nat.mul_le_mul_right _ hle
            have hadd : (c₁.1 + 1) * (m - #Q) = c₁.1 * (m - #Q) + (m - #Q) := by ring
            omega
          · have hle : c₂.1 + 1 ≤ c₁.1 := hlt
            have hmul : (c₂.1 + 1) * (m - #Q) ≤ c₁.1 * (m - #Q) := Nat.mul_le_mul_right _ hle
            have hadd : (c₂.1 + 1) * (m - #Q) = c₂.1 * (m - #Q) + (m - #Q) := by ring
            omega)
        subst hc_eq
        have hidx : (leftComplOrderIso Q).symm j₁ = (leftComplOrderIso Q).symm j₂ :=
          Fin.ext (by omega)
        exact congrArg (fun j : ↥Qᶜ ↦ Sum.inr (⟨c₁, j⟩ : Fin (t + 2) × ↥Qᶜ))
          ((leftComplOrderIso Q).symm.injective hidx)
      · rw [dite_eq_left hc1, dite_eq_right hc2] at hval
        dsimp only at hval
        have hle : c₁.1 * (m - #Q) ≤ t * (m - #Q) := Nat.mul_le_mul_right _ hc1
        have hadd : t * (m - #Q) + (m - #Q) = (t + 1) * (m - #Q) := by ring
        omega
      · rw [dite_eq_right hc1, dite_eq_left hc2] at hval
        dsimp only at hval
        have hle : c₂.1 * (m - #Q) ≤ t * (m - #Q) := Nat.mul_le_mul_right _ hc2
        have hadd : t * (m - #Q) + (m - #Q) = (t + 1) * (m - #Q) := by ring
        omega
      · rw [dite_eq_right hc1, dite_eq_right hc2] at hval
        dsimp only at hval
        have hc_eq : c₁ = c₂ := Fin.ext (by omega)
        have hidx : (leftComplOrderIso Q).symm j₁ = (leftComplOrderIso Q).symm j₂ :=
          Fin.ext (by omega)
        rw [hc_eq, (leftComplOrderIso Q).symm.injective hidx]
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
      Finset.card_compl, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      iterCompCols_eq (card_le_cols Q), add_comm]

private lemma iterColEquiv_apply_inl {m : ℕ} (Q : Finset (Fin m)) (t : ℕ) (q : ↥Q) :
    (iterColEquiv Q t (Sum.inl q)).1 =
      (t + 1) * (m - #Q) + ((Q.orderIsoOfFin rfl).symm q).1 := rfl

private lemma iterColEquiv_apply_inr_le {m : ℕ} (Q : Finset (Fin m)) (t : ℕ)
    {c : Fin (t + 2)} (hc : c.1 ≤ t) (j : ↥Qᶜ) :
    (iterColEquiv Q t (Sum.inr ⟨c, j⟩)).1 =
      c.1 * (m - #Q) + ((leftComplOrderIso Q).symm j).1 :=
  congrArg Fin.val (dite_eq_left hc)

private lemma iterColEquiv_apply_inr_last {m : ℕ} (Q : Finset (Fin m)) (t : ℕ) (j : ↥Qᶜ) :
    (iterColEquiv Q t (Sum.inr ⟨Fin.last (t + 1), j⟩)).1 =
      (t + 1) * (m - #Q) + #Q + ((leftComplOrderIso Q).symm j).1 := by
  have hn : ¬ (Fin.last (t + 1)).1 ≤ t := by simp
  exact congrArg Fin.val (dite_eq_right hn)

@[simp]
theorem compRightImg_iterGluingEmb {m : ℕ} (Q : Finset (Fin m)) (t : ℕ) :
    compRightImg (iterPivot Q t) (iterGluingEmb Q t) = Q := by
  ext j
  rw [mem_compRightImg]
  constructor
  · rintro ⟨_, rfl⟩
    exact Finset.orderEmbOfFin_mem Q rfl _
  · intro hj
    let a := (Q.orderIsoOfFin rfl).symm ⟨j, hj⟩
    refine ⟨iterPivotOrderIso Q t a, ?_⟩
    change Q.orderEmbOfFin rfl ⟨(iterPivotOrderIso Q t a).1.1 - (t + 1) * (m - #Q), _⟩ = j
    have ha : (⟨(iterPivotOrderIso Q t a).1.1 - (t + 1) * (m - #Q), by
        have hk := (mem_iterPivot Q t _).mp (iterPivotOrderIso Q t a).2
        omega⟩ : Fin #Q) = a := by
      dsimp only [iterPivotOrderIso]
      exact Fin.ext (by simp)
    rw [ha, ← Q.coe_orderIsoOfFin_apply rfl a]
    exact congrArg Subtype.val ((Q.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)

private lemma iterPivot_orderIsoOfFin_symm_val {m : ℕ} (Q : Finset (Fin m)) (t : ℕ)
    {k : Fin (iterCompCols m #Q t)} (hk : k ∈ iterPivot Q t) :
    (((iterPivot Q t).orderIsoOfFin rfl).symm ⟨k, hk⟩).1 = k.1 - (t + 1) * (m - #Q) := by
  have hmem := (mem_iterPivot Q t k).mp hk
  have hm : (t + 2) * (m - #Q) = (t + 1) * (m - #Q) + (m - #Q) := by ring
  let f : Fin #Q → Fin (iterCompCols m #Q t) := fun a ↦
    ⟨(t + 1) * (m - #Q) + a.1, by rw [iterCompCols_eq (card_le_cols Q), hm]; omega⟩
  have hf_mem : ∀ a, f a ∈ iterPivot Q t := fun a ↦
    (mem_iterPivot Q t _).mpr ⟨Nat.le_add_right _ _, by dsimp only [f]; omega⟩
  have hf_mono : StrictMono f := fun _ _ hab ↦ Nat.add_lt_add_left hab _
  have heq := Finset.orderEmbOfFin_unique (card_iterPivot Q t) hf_mem hf_mono
  let a : Fin #Q := ⟨k.1 - (t + 1) * (m - #Q), by omega⟩
  have hfa : (iterPivot Q t).orderEmbOfFin (card_iterPivot Q t) a = k := by
    rw [← heq]; exact Fin.ext (by dsimp only [f, a]; omega)
  have hb : (iterPivot Q t).orderEmbOfFin rfl
      (((iterPivot Q t).orderIsoOfFin rfl).symm ⟨k, hk⟩) = k :=
    ((iterPivot Q t).coe_orderIsoOfFin_apply rfl _).symm.trans
      (congrArg Subtype.val (((iterPivot Q t).orderIsoOfFin rfl).apply_symm_apply ⟨k, hk⟩))
  exact (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff (s := iterPivot Q t)
    (h := rfl) (h' := card_iterPivot Q t)).mp (hb.trans hfa.symm)

private lemma leftComplOrderIso_iterPivot_val {m : ℕ} (Q : Finset (Fin m)) (t : ℕ)
    {k : Fin (iterCompCols m #Q t)} (hk : k ∉ iterPivot Q t) :
    ((leftComplOrderIso (iterPivot Q t)).symm ⟨k, Finset.mem_compl.mpr hk⟩).1 =
      if k.1 < (t + 1) * (m - #Q) then k.1 else k.1 - #Q := by
  have hmem_not := hk
  rw [mem_iterPivot] at hmem_not
  obtain ⟨e, he⟩ := iterPivot_compl_emb Q t
  have hc : #(iterPivot Q t)ᶜ = (t + 2) * (m - #Q) := by
    rw [Finset.card_compl, Fintype.card_fin, card_iterPivot, iterCompCols_eq (card_le_cols Q)]
    omega
  have hmem : ∀ a, (e a).1 ∈ (iterPivot Q t)ᶜ := fun a ↦ (e a).2
  have hmono : StrictMono fun a ↦ (e a).1 := fun a b hab ↦ e.strictMono hab
  have hle_mul : (t + 1) * (m - #Q) ≤ (t + 2) * (m - #Q) :=
    Nat.mul_le_mul_right _ (by omega)
  have hklt : k.1 < (t + 2) * (m - #Q) + #Q :=
    Nat.lt_of_lt_of_eq k.2 (iterCompCols_eq (card_le_cols Q) t)
  by_cases hlt : k.1 < (t + 1) * (m - #Q)
  · let a : Fin ((t + 2) * (m - #Q)) := ⟨k.1, by omega⟩
    have hfa : (e a).1 = k := Fin.ext (by simp [he a, a, hlt])
    simpa [hlt] using leftComplOrderIso_symm_val_eq (iterPivot Q t) hc hmem hmono hfa
  · have hk_ge : (t + 1) * (m - #Q) + #Q ≤ k.1 := by omega
    let a : Fin ((t + 2) * (m - #Q)) := ⟨k.1 - #Q, by omega⟩
    have hn : ¬ a.1 < (t + 1) * (m - #Q) := by simp only [a]; omega
    have hfa : (e a).1 = k := Fin.ext (by simp only [he a, hn, ↓reduceIte, a]; omega)
    have hres := leftComplOrderIso_symm_val_eq (iterPivot Q t) hc hmem hmono hfa
    simpa [hlt, a] using hres

private lemma iterRowEquiv_zero_zero {r : ℕ} (i : Fin r) :
    iterRowEquiv r 0 ⟨0, i⟩ = Fin.castAdd r i :=
  Fin.ext (by simp [iterRowEquiv])

private lemma iterRowEquiv_zero_one {r : ℕ} (i : Fin r) :
    iterRowEquiv r 0 ⟨1, i⟩ = Fin.natAdd r i :=
  Fin.ext (by simp [iterRowEquiv])

private lemma iterRowEquiv_succ_lt {r t : ℕ} {c : Fin (t + 3)} (hc : c.1 < t + 2) (i : Fin r) :
    iterRowEquiv r (t + 1) ⟨c, i⟩ = Fin.castAdd r (iterRowEquiv r t ⟨⟨c.1, hc⟩, i⟩) := by
  change (if hc' : c.1 < t + 2 then Fin.castAdd r (iterRowEquiv r t ⟨⟨c.1, hc'⟩, i⟩)
    else Fin.natAdd (iterCompRows r t) i) = _
  rw [dite_eq_left hc]

private lemma iterRowEquiv_succ_last {r t : ℕ} (i : Fin r) :
    iterRowEquiv r (t + 1) ⟨Fin.last (t + 2), i⟩ = Fin.natAdd (iterCompRows r t) i := by
  have hn : ¬ (Fin.last (t + 2)).1 < t + 2 := by simp
  change (if hc' : (Fin.last (t + 2)).1 < t + 2 then
      Fin.castAdd r (iterRowEquiv r t ⟨⟨(Fin.last (t + 2)).1, hc'⟩, i⟩)
    else Fin.natAdd (iterCompRows r t) i) = _
  rw [dite_eq_right hn]

private lemma val_finCongr_symm {a b : ℕ} (h : a = b) (x : Fin b) :
    ((finCongr h).symm x).1 = x.1 := by
  cases h; rfl

private lemma iterCompoundedSelf_apply_reindexed_zero {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Q : Finset (Fin m)) (c : Fin 2) (i : Fin r) (col : ↥Q ⊕ (Fin 2 × ↥Qᶜ)) :
    iterCompoundedSelf A Q 0 (iterRowEquiv r 0 ⟨c, i⟩) (iterColEquiv Q 0 col) =
      starGluedMat A Q 2 ⟨c, i⟩ col := by
  let idQ : ↥Q ↪ Fin m := Function.Embedding.subtype _
  have hL_inl (q : ↥Q) : compLeftEmb Q idQ q.1 = iterColEquiv Q 0 (Sum.inl q) := by
    ext
    rw [compLeftEmb_val_of_mem Q idQ q.2, iterColEquiv_apply_inl]
    simp only [Subtype.coe_eta, Nat.zero_add, one_mul]
  have hR_inl (q : ↥Q) : compRightEmb Q idQ q.1 = iterColEquiv Q 0 (Sum.inl q) :=
    ((compLeftEmb_eq_compRightEmb_iff Q idQ q.1 q.1).mpr ⟨q.2, rfl⟩).symm.trans (hL_inl q)
  have hL_j0 (j : ↥Qᶜ) : compLeftEmb Q idQ j.1 = iterColEquiv Q 0 (Sum.inr ⟨0, j⟩) := by
    ext
    rw [compLeftEmb_val_of_notMem Q idQ (Finset.mem_compl.mp j.2),
      iterColEquiv_apply_inr_le Q 0 (by simp)]
    simp only [Subtype.coe_eta, Fin.val_zero, zero_mul, zero_add]
  have hR_j1 (j : ↥Qᶜ) : compRightEmb Q idQ j.1 = iterColEquiv Q 0 (Sum.inr ⟨1, j⟩) := by
    have hj_nmem : j.1 ∉ compRightImg Q idQ := by
      rw [compRightImg_subtype]; exact Finset.mem_compl.mp j.2
    have heq1 : (1 : Fin 2) = Fin.last 1 := rfl
    ext
    rw [compRightEmb_val_of_notMem Q idQ hj_nmem,
      rightComplOrderIso_symm_val_eq_leftComplOrderIso (compRightImg_subtype Q)
        (Finset.mem_compl.mp j.2),
      heq1, iterColEquiv_apply_inr_last]
    have hQ : #Q ≤ m := card_le_cols Q
    simp only [Subtype.coe_eta, Nat.zero_add, one_mul]
    omega
  fin_cases c
  · change iterCompoundedSelf A Q 0 (iterRowEquiv r 0 ⟨0, i⟩) (iterColEquiv Q 0 col) =
      starGluedMat A Q 2 ⟨0, i⟩ col
    rcases col with q | ⟨c', j⟩
    · rw [iterCompoundedSelf_zero, compoundedSelf_def, iterRowEquiv_zero_zero, ← hL_inl q,
        compounded_top_compLeftEmb, starGluedMat_apply_inl]
    · fin_cases c'
      · change iterCompoundedSelf A Q 0 (iterRowEquiv r 0 ⟨0, i⟩)
            (iterColEquiv Q 0 (Sum.inr ⟨0, j⟩)) =
          starGluedMat A Q 2 ⟨0, i⟩ (Sum.inr ⟨0, j⟩)
        rw [iterCompoundedSelf_zero, compoundedSelf_def, iterRowEquiv_zero_zero, ← hL_j0 j,
          compounded_top_compLeftEmb, starGluedMat_apply_inr_same]
      · change iterCompoundedSelf A Q 0 (iterRowEquiv r 0 ⟨0, i⟩)
            (iterColEquiv Q 0 (Sum.inr ⟨1, j⟩)) =
          starGluedMat A Q 2 ⟨0, i⟩ (Sum.inr ⟨1, j⟩)
        have hm : m ≤ (iterColEquiv Q 0 (Sum.inr ⟨1, j⟩)).1 := by
          rw [← hR_j1 j, compRightEmb_ge_mA_iff, compRightImg_subtype]
          exact Finset.mem_compl.mp j.2
        rw [iterCompoundedSelf_zero, compoundedSelf_def, iterRowEquiv_zero_zero,
          compounded_top_ge _ _ _ _ _ hm, starGluedMat_apply_inr_ne _ _ _ (by decide)]
  · change iterCompoundedSelf A Q 0 (iterRowEquiv r 0 ⟨1, i⟩) (iterColEquiv Q 0 col) =
      starGluedMat A Q 2 ⟨1, i⟩ col
    rcases col with q | ⟨c', j⟩
    · rw [iterCompoundedSelf_zero, compoundedSelf_def, iterRowEquiv_zero_one, ← hR_inl q,
        compounded_bot_compRightEmb, starGluedMat_apply_inl]
    · fin_cases c'
      · change iterCompoundedSelf A Q 0 (iterRowEquiv r 0 ⟨1, i⟩)
            (iterColEquiv Q 0 (Sum.inr ⟨0, j⟩)) =
          starGluedMat A Q 2 ⟨1, i⟩ (Sum.inr ⟨0, j⟩)
        have hlt : (iterColEquiv Q 0 (Sum.inr ⟨0, j⟩)).1 < m - #Q := by
          rw [← hL_j0 j, compLeftEmb_lt_card_sdiff_iff]
          exact Finset.mem_compl.mp j.2
        rw [iterCompoundedSelf_zero, compoundedSelf_def, iterRowEquiv_zero_one,
          compounded_bot_lt _ _ _ _ _ hlt, starGluedMat_apply_inr_ne _ _ _ (by decide)]
      · change iterCompoundedSelf A Q 0 (iterRowEquiv r 0 ⟨1, i⟩)
            (iterColEquiv Q 0 (Sum.inr ⟨1, j⟩)) =
          starGluedMat A Q 2 ⟨1, i⟩ (Sum.inr ⟨1, j⟩)
        rw [iterCompoundedSelf_zero, compoundedSelf_def, iterRowEquiv_zero_one, ← hR_j1 j,
          compounded_bot_compRightEmb, starGluedMat_apply_inr_same]

private lemma iterCompoundedSelf_apply_reindexed_succ {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Q : Finset (Fin m)) (t : ℕ)
    (ih : ∀ (c : Fin (t + 2)) (i : Fin r) (col : ↥Q ⊕ (Fin (t + 2) × ↥Qᶜ)),
      iterCompoundedSelf A Q t (iterRowEquiv r t ⟨c, i⟩) (iterColEquiv Q t col) =
        starGluedMat A Q (t + 2) ⟨c, i⟩ col)
    (c : Fin (t + 3)) (i : Fin r) (col : ↥Q ⊕ (Fin (t + 3) × ↥Qᶜ)) :
    iterCompoundedSelf A Q (t + 1) (iterRowEquiv r (t + 1) ⟨c, i⟩)
        (iterColEquiv Q (t + 1) col) =
      starGluedMat A Q (t + 3) ⟨c, i⟩ col := by
  let P := iterPivot Q t
  let M := iterGluingEmb Q t
  let mA := iterCompCols m #Q t
  let fc := finCongr (iterCompCols_succ_eq_card_iterPivot Q t)
  have hmA : mA = (t + 2) * (m - #Q) + #Q := iterCompCols_eq (card_le_cols Q) t
  have hP_card : #P = #Q := card_iterPivot Q t
  have hmA_sub : iterCompCols m #Q t - #(iterPivot Q t) = (t + 2) * (m - #Q) := by
    have h1 : iterCompCols m #Q t = (t + 2) * (m - #Q) + #Q := hmA
    have h2 : #(iterPivot Q t) = #Q := hP_card
    omega
  have hL_inl (q : ↥Q) :
      compLeftEmb P M (iterColEquiv Q t (Sum.inl q)) =
        fc.symm (iterColEquiv Q (t + 1) (Sum.inl q)) := by
    have hk_mem : iterColEquiv Q t (Sum.inl q) ∈ P := by
      rw [mem_iterPivot, iterColEquiv_apply_inl]
      have hq := ((Q.orderIsoOfFin rfl).symm q).2
      omega
    ext
    rw [val_finCongr_symm, compLeftEmb_val_of_mem P M hk_mem,
      iterPivot_orderIsoOfFin_symm_val Q t hk_mem,
      iterColEquiv_apply_inl, iterColEquiv_apply_inl]
    dsimp only [P]
    rw [hmA_sub, Nat.add_sub_cancel_left]
  have hR_inl (q : ↥Q) :
      compRightEmb P M q.1 = fc.symm (iterColEquiv Q (t + 1) (Sum.inl q)) := by
    have hk_mem : iterColEquiv Q t (Sum.inl q) ∈ P := by
      rw [mem_iterPivot, iterColEquiv_apply_inl]
      have hq := ((Q.orderIsoOfFin rfl).symm q).2
      omega
    have hM : M ⟨iterColEquiv Q t (Sum.inl q), hk_mem⟩ = q.1 := by
      change Q.orderEmbOfFin rfl ⟨(iterColEquiv Q t (Sum.inl q)).1 - (t + 1) * (m - #Q), _⟩ = q.1
      have ha : (⟨(iterColEquiv Q t (Sum.inl q)).1 - (t + 1) * (m - #Q), by
          have hk := (mem_iterPivot Q t _).mp hk_mem; omega⟩ : Fin #Q) =
          (Q.orderIsoOfFin rfl).symm q := Fin.ext (by simp [iterColEquiv_apply_inl])
      rw [ha, ← Q.coe_orderIsoOfFin_apply rfl]
      exact congrArg Subtype.val ((Q.orderIsoOfFin rfl).apply_symm_apply q)
    exact ((compLeftEmb_eq_compRightEmb_iff P M _ q.1).mpr ⟨hk_mem, hM⟩).symm.trans (hL_inl q)
  have hL_inr {c' : Fin (t + 3)} (hc' : c'.1 < t + 2) (j : ↥Qᶜ) :
      compLeftEmb P M (iterColEquiv Q t (Sum.inr ⟨⟨c'.1, hc'⟩, j⟩)) =
        fc.symm (iterColEquiv Q (t + 1) (Sum.inr ⟨c', j⟩)) ∧
      (fc.symm (iterColEquiv Q (t + 1) (Sum.inr ⟨c', j⟩))).1 < mA - #P := by
    let c₀ : Fin (t + 2) := ⟨c'.1, hc'⟩
    have hj_lt := ((leftComplOrderIso Q).symm j).2
    have hk_nmem : iterColEquiv Q t (Sum.inr ⟨c₀, j⟩) ∉ P := by
      rw [mem_iterPivot]
      by_cases hc₀ : c₀.1 ≤ t
      · rw [iterColEquiv_apply_inr_le Q t hc₀]
        have h1 : c₀.1 * (m - #Q) ≤ t * (m - #Q) := Nat.mul_le_mul_right _ hc₀
        have h2 : t * (m - #Q) + (m - #Q) = (t + 1) * (m - #Q) := by ring
        omega
      · have hc₀_eq : c'.1 = t + 1 := by dsimp only [c₀] at hc₀; omega
        have heq : c₀ = Fin.last (t + 1) := Fin.ext (by simp [c₀, hc₀_eq])
        rw [heq, iterColEquiv_apply_inr_last]
        omega
    have hc'_le : c'.1 ≤ t + 1 := by omega
    have hval : (compLeftEmb P M (iterColEquiv Q t (Sum.inr ⟨c₀, j⟩))).1 =
        (fc.symm (iterColEquiv Q (t + 1) (Sum.inr ⟨c', j⟩))).1 := by
      rw [val_finCongr_symm, compLeftEmb_val_of_notMem P M hk_nmem,
        leftComplOrderIso_iterPivot_val Q t hk_nmem,
        iterColEquiv_apply_inr_le Q (t + 1) hc'_le]
      by_cases hc₀ : c₀.1 ≤ t
      · rw [iterColEquiv_apply_inr_le Q t hc₀]
        have h1 : c₀.1 * (m - #Q) ≤ t * (m - #Q) := Nat.mul_le_mul_right _ hc₀
        have h2 : t * (m - #Q) + (m - #Q) = (t + 1) * (m - #Q) := by ring
        have hlt' : c₀.1 * (m - #Q) + ((leftComplOrderIso Q).symm j).1 < (t + 1) * (m - #Q) :=
          by omega
        simp [hlt', c₀]
      · have hc₀_eq : c'.1 = t + 1 := by dsimp only [c₀] at hc₀; omega
        have heq : c₀ = Fin.last (t + 1) := Fin.ext (by simp [c₀, hc₀_eq])
        rw [heq, iterColEquiv_apply_inr_last]
        have hn' : ¬ (t + 1) * (m - #Q) + #Q + ((leftComplOrderIso Q).symm j).1 <
            (t + 1) * (m - #Q) := by omega
        simp only [hn', ↓reduceIte, hc₀_eq]
        omega
    have hlt_sub : (fc.symm (iterColEquiv Q (t + 1) (Sum.inr ⟨c', j⟩))).1 < mA - #P := by
      rw [← hval, compLeftEmb_lt_card_sdiff_iff]; exact hk_nmem
    exact ⟨Fin.ext hval, hlt_sub⟩
  have hR_last (j : ↥Qᶜ) :
      compRightEmb P M j.1 = fc.symm (iterColEquiv Q (t + 1) (Sum.inr ⟨Fin.last (t + 2), j⟩)) ∧
      mA ≤ (fc.symm (iterColEquiv Q (t + 1) (Sum.inr ⟨Fin.last (t + 2), j⟩))).1 := by
    have hj_nmem : j.1 ∉ compRightImg P M := by
      rw [compRightImg_iterGluingEmb]; exact Finset.mem_compl.mp j.2
    have heq : compRightEmb P M j.1 =
        fc.symm (iterColEquiv Q (t + 1) (Sum.inr ⟨Fin.last (t + 2), j⟩)) := by
      ext
      rw [val_finCongr_symm, compRightEmb_val_of_notMem P M hj_nmem,
        rightComplOrderIso_symm_val_eq_leftComplOrderIso (compRightImg_iterGluingEmb Q t)
          (Finset.mem_compl.mp j.2),
        iterColEquiv_apply_inr_last, iterCompCols_eq (card_le_cols Q)]
    refine ⟨heq, ?_⟩
    rw [← heq, compRightEmb_ge_mA_iff P M j.1]
    exact hj_nmem
  rw [iterCompoundedSelf_succ, reindex_apply]
  dsimp only [iterCompRows]
  rw [submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
  change compounded (iterCompoundedSelf A Q t) A P M (iterRowEquiv r (t + 1) ⟨c, i⟩)
      (fc.symm (iterColEquiv Q (t + 1) col)) = starGluedMat A Q (t + 3) ⟨c, i⟩ col
  rcases Nat.lt_or_ge c.1 (t + 2) with hc | hc
  · rw [iterRowEquiv_succ_lt hc]
    rcases col with q | ⟨c', j⟩
    · rw [← hL_inl q, compounded_top_compLeftEmb, ih ⟨c.1, hc⟩ i (Sum.inl q),
        starGluedMat_apply_inl, starGluedMat_apply_inl]
    · rcases Nat.lt_or_ge c'.1 (t + 2) with hc' | hc'
      · obtain ⟨hL, _⟩ := hL_inr hc' j
        rw [← hL, compounded_top_compLeftEmb, ih ⟨c.1, hc⟩ i (Sum.inr ⟨⟨c'.1, hc'⟩, j⟩)]
        rcases eq_or_ne c.1 c'.1 with hcc | hcc
        · have hc1 : (⟨c.1, hc⟩ : Fin (t + 2)) = ⟨c'.1, hc'⟩ := Fin.ext hcc
          have hc2 : c = c' := Fin.ext hcc
          rw [hc1, hc2, starGluedMat_apply_inr_same, starGluedMat_apply_inr_same]
        · have hc1 : (⟨c.1, hc⟩ : Fin (t + 2)) ≠ ⟨c'.1, hc'⟩ :=
            fun h ↦ hcc (congrArg (fun x : Fin (t + 2) ↦ x.1) h)
          have hc2 : c ≠ c' := fun h ↦ hcc (congrArg Fin.val h)
          rw [starGluedMat_apply_inr_ne _ _ _ hc1, starGluedMat_apply_inr_ne _ _ _ hc2]
      · have hc'_last : c' = Fin.last (t + 2) := Fin.ext (by simp; omega)
        subst hc'_last
        obtain ⟨_, hm⟩ := hR_last j
        rw [compounded_top_ge _ _ _ _ _ hm,
          starGluedMat_apply_inr_ne _ _ _ (fun h ↦ by subst h; simp at hc)]
  · have hc_last : c = Fin.last (t + 2) := Fin.ext (by simp; omega)
    subst hc_last
    rw [iterRowEquiv_succ_last]
    rcases col with q | ⟨c', j⟩
    · rw [← hR_inl q, compounded_bot_compRightEmb, starGluedMat_apply_inl]
    · rcases Nat.lt_or_ge c'.1 (t + 2) with hc' | hc'
      · obtain ⟨_, hlt⟩ := hL_inr hc' j
        rw [compounded_bot_lt _ _ _ _ _ hlt,
          starGluedMat_apply_inr_ne _ _ _ (fun h ↦ by subst h; simp at hc')]
      · have hc'_last : c' = Fin.last (t + 2) := Fin.ext (by simp; omega)
        subst hc'_last
        obtain ⟨hR, _⟩ := hR_last j
        rw [← hR, compounded_bot_compRightEmb, starGluedMat_apply_inr_same]

private lemma iterCompoundedSelf_apply_reindexed {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Q : Finset (Fin m)) (t : ℕ) (c : Fin (t + 2)) (i : Fin r)
    (col : ↥Q ⊕ (Fin (t + 2) × ↥Qᶜ)) :
    iterCompoundedSelf A Q t (iterRowEquiv r t ⟨c, i⟩) (iterColEquiv Q t col) =
      starGluedMat A Q (t + 2) ⟨c, i⟩ col := by
  induction t generalizing i with
  | zero => exact iterCompoundedSelf_apply_reindexed_zero A Q c i col
  | succ t ih => exact iterCompoundedSelf_apply_reindexed_succ A Q t ih c i col

/-- Exact reindexing identity showing `iterCompoundedSelf A Q t` is obtained by permuting the rows
and columns of `starGluedMat A Q (t + 2)`. -/
theorem iterCompoundedSelf_eq_reindex_starGluedMat {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Q : Finset (Fin m)) (t : ℕ) :
    iterCompoundedSelf A Q t =
      (starGluedMat A Q (t + 2)).reindex (iterRowEquiv r t) (iterColEquiv Q t) := by
  ext a k
  obtain ⟨⟨c, i⟩, rfl⟩ := (iterRowEquiv r t).surjective a
  obtain ⟨col, rfl⟩ := (iterColEquiv Q t).surjective k
  simp [reindex_apply, iterCompoundedSelf_apply_reindexed]

/-- Exact rank formula for iterated self-compounding:
`rk(iterCompoundedSelf A Q t) = rk(A) + (t + 1) * rk(A^{\bar Q})`. -/
theorem intRank_iterCompoundedSelf {r m : ℕ} (A : Matrix (Fin r) (Fin m) ℤ)
    (Q : Finset (Fin m)) (t : ℕ) :
    intRank (iterCompoundedSelf A Q t) = intRank A + (t + 1) * intRank (colSubmatrix A Qᶜ) := by
  rw [iterCompoundedSelf_eq_reindex_starGluedMat, intRank_reindex, intRank_starGluedMat_succ]

/-- Positivity of `iterCompoundedSelf A Q t` when `A` is positive and `A^{\bar Q} y = 0` has an
everywhere-nonzero integer solution. -/
theorem isPositive_iterCompoundedSelf {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ}
    {Q : Finset (Fin m)} (t : ℕ) (hA : IsPositive A)
    (hy : ∃ y : ↥Qᶜ → ℤ, colSubmatrix A Qᶜ *ᵥ y = 0 ∧ ∀ j, y j ≠ 0) :
    IsPositive (iterCompoundedSelf A Q t) := by
  rw [iterCompoundedSelf_eq_reindex_starGluedMat]
  exact (isPositive_starGluedMat (t + 2) hA hy).reindex _ _

/-- **Iterated star-glued compounded-matrix lemma (`\label{lemma:milkyWayCompMat}`):**
if `A` is positive and abundant and `#Q = 1`, then for every `t : ℕ`,
`iterCompoundedSelf A Q t` is positive and has rank `rk(A) + (t + 1) * rk(A^{\bar Q})`. -/
theorem milkyWayCompMat {r m : ℕ} {A : Matrix (Fin r) (Fin m) ℤ} {Q : Finset (Fin m)}
    (t : ℕ) (hA : IsPositive A) (hAb : IsAbundant A) (hQ : #Q = 1) :
    IsPositive (iterCompoundedSelf A Q t) ∧
      intRank (iterCompoundedSelf A Q t) = intRank A + (t + 1) * intRank (colSubmatrix A Qᶜ) :=
  ⟨by rw [iterCompoundedSelf_eq_reindex_starGluedMat]
      exact (isPositive_starGluedMat_of_isAbundant_card_eq_one (t + 2) hA hAb hQ).reindex _ _,
    intRank_iterCompoundedSelf A Q t⟩

/-- Right-hand side target vector `(b, ..., b)` of length `(t + 2) * r` matching
`iterCompoundedSelf A Q t`. -/
def iterRepeatVec {r : ℕ} (b : Fin r → ℤ) : (t : ℕ) → Fin (iterCompRows r t) → ℤ
  | 0 => Fin.append b b
  | t + 1 => Fin.append (iterRepeatVec b t) b

@[simp]
theorem iterRepeatVec_apply_iterRowEquiv {r : ℕ} (b : Fin r → ℤ) (t : ℕ)
    (c : Fin (t + 2)) (i : Fin r) :
    iterRepeatVec b t (iterRowEquiv r t ⟨c, i⟩) = b i := by
  induction t with
  | zero =>
    fin_cases c
    · change iterRepeatVec b 0 (iterRowEquiv r 0 ⟨0, i⟩) = b i
      rw [iterRowEquiv_zero_zero, iterRepeatVec, Fin.append_left]
    · change iterRepeatVec b 0 (iterRowEquiv r 0 ⟨1, i⟩) = b i
      rw [iterRowEquiv_zero_one, iterRepeatVec, Fin.append_right]
  | succ t ih =>
    rcases Nat.lt_or_ge c.1 (t + 2) with hc | hc
    · rw [iterRowEquiv_succ_lt hc, iterRepeatVec, Fin.append_left, ih]
    · have hlast : c = Fin.last (t + 2) := Fin.ext (by simp; omega)
      subst hlast
      rw [iterRowEquiv_succ_last, iterRepeatVec, Fin.append_right]

/-- Proper solutions of `iterCompoundedSelf A Q t *ᵥ z = iterRepeatVec b t` in `[n]` correspond
bijectively to `(t + 2)`-tuples of proper solutions of `A *ᵥ x = b` in `[n]` agreeing identically
on `Q` and disjoint outside `Q`. -/
noncomputable def iterCompoundedSelfProperSolFinsetEquiv {r m : ℕ}
    (A : Matrix (Fin r) (Fin m) ℤ) (Q : Finset (Fin m)) (b : Fin r → ℤ) (n t : ℕ) :
    ↥(properSolFinset (iterCompoundedSelf A Q t) (iterRepeatVec b t) n) ≃
      {x : Fin (t + 2) → Fin m → ℤ |
        (∀ c, x c ∈ properSolFinset A b n) ∧
        ∀ c₁ c₂, c₁ ≠ c₂ → ∀ i j, x c₁ i = x c₂ j ↔ i = j ∧ i ∈ Q} := by
  let eMat : ↥(properSolFinset (iterCompoundedSelf A Q t) (iterRepeatVec b t) n) ≃
      ↥(properSolFinset (starGluedMat A Q (t + 2)) (fun p ↦ b p.2) n) :=
    { toFun := fun z ↦ ⟨fun col ↦ z.1 (iterColEquiv Q t col), by
        have hz := mem_properSolFinset.mp z.2
        refine mem_properSolFinset.mpr ⟨?_, ?_, fun col ↦ hz.2.2 _⟩
        · ext ⟨c, i⟩
          change (∑ col, starGluedMat A Q (t + 2) ⟨c, i⟩ col * z.1 (iterColEquiv Q t col)) = b i
          have hsum :
              (∑ col, starGluedMat A Q (t + 2) ⟨c, i⟩ col * z.1 (iterColEquiv Q t col)) =
                ∑ k, (iterCompoundedSelf A Q t) (iterRowEquiv r t ⟨c, i⟩) k * z.1 k := by
            rw [← Equiv.sum_comp (iterColEquiv Q t)]
            refine Finset.sum_congr rfl fun col _ ↦ ?_
            rw [iterCompoundedSelf_apply_reindexed]
          rw [hsum]
          calc (iterCompoundedSelf A Q t *ᵥ z.1) (iterRowEquiv r t ⟨c, i⟩)
              = iterRepeatVec b t (iterRowEquiv r t ⟨c, i⟩) := congrFun hz.1 _
            _ = b i := iterRepeatVec_apply_iterRowEquiv b t c i
        · intro c₁ c₂ h
          exact (iterColEquiv Q t).injective (hz.2.1 h)⟩
      invFun := fun y ↦ ⟨fun k ↦ y.1 ((iterColEquiv Q t).symm k), by
        have hy := mem_properSolFinset.mp y.2
        refine mem_properSolFinset.mpr ⟨?_, ?_, fun k ↦ hy.2.2 _⟩
        · ext a
          obtain ⟨⟨c, i⟩, rfl⟩ := (iterRowEquiv r t).surjective a
          change (∑ k, (iterCompoundedSelf A Q t) (iterRowEquiv r t ⟨c, i⟩) k *
              y.1 ((iterColEquiv Q t).symm k)) = iterRepeatVec b t (iterRowEquiv r t ⟨c, i⟩)
          have hsum :
              (∑ k, (iterCompoundedSelf A Q t) (iterRowEquiv r t ⟨c, i⟩) k *
                y.1 ((iterColEquiv Q t).symm k)) =
                ∑ col, starGluedMat A Q (t + 2) ⟨c, i⟩ col * y.1 col := by
            rw [← Equiv.sum_comp (iterColEquiv Q t)]
            refine Finset.sum_congr rfl fun col _ ↦ ?_
            simp only [Equiv.symm_apply_apply, iterCompoundedSelf_apply_reindexed]
          rw [hsum, iterRepeatVec_apply_iterRowEquiv]
          exact congrFun hy.1 ⟨c, i⟩
        · intro k₁ k₂ h
          exact (iterColEquiv Q t).symm.injective (hy.2.1 h)⟩
      left_inv := fun z ↦ Subtype.ext (funext fun k ↦ by simp)
      right_inv := fun y ↦ Subtype.ext (funext fun col ↦ by simp) }
  exact eMat.trans (starGluedMatProperSolFinsetEquiv A Q b n (t + 1))

end IteratedCompounded

end Papers.arxiv_2111_03526
