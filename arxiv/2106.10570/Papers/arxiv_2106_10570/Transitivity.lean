module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael R. Pilla, "A Generalized Cross
   Ratio", arXiv:2106.10570, https://arxiv.org/abs/2106.10570, DOI:
   https://doi.org/10.1090/conm/799/16019. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10570.LinearFractional
public import Papers.arxiv_2106_10570.GeneralizedCrossRatio

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Transitivity and Rigidity of Multidimensional Linear Fractional Maps

Formalization of Section 5 (`main.tex`, L561–649) of
Michael R. Pilla, *A Generalized Cross Ratio* (`arXiv:2106.10570`).

## Main declarations

- `Papers.arxiv_2106_10570.crossRatioMapTwo`: explicit $\mathbb{CP}^2$ cross-ratio LFM.
- `Papers.arxiv_2106_10570.IndepHypVec`, `Papers.arxiv_2106_10570.IndepHypProj`:
  independence hypothesis in $\mathbb{C}^{N+1}$ and $\mathbb{CP}^N$.
- `Papers.arxiv_2106_10570.normalizingLFM`,
  `Papers.arxiv_2106_10570.existsUnique_normalizingLFM`: normalizing LFM and uniqueness up
  to scalar.
- `Papers.arxiv_2106_10570.existsUnique_proj_map_of_indepHypVec`,
  `Papers.arxiv_2106_10570.existsUnique_proj_map_of_indepHypProj`,
  `Papers.arxiv_2106_10570.existsUnique_lfm_of_indepHypVec`: $(N+2)$-transitivity.
- `Papers.arxiv_2106_10570.eq_smul_id_of_fixes_indepHyp`,
  `Papers.arxiv_2106_10570.eq_smul_id_of_fixes_indepHypProj`,
  `Papers.arxiv_2106_10570.not_transitivity_add_three`,
  `Papers.arxiv_2106_10570.transitivity_nonvacuous_finTwo`: rigidity, non-$(N+3)$-transitivity,
  and a two-variable witness.

## Source correspondence (`main.tex`, §5, L561–649)

- Section 5, Equation (4) (L571–586, 596): `crossRatioMapTwo`, `_mulVec`,
  `_eval_eq_crossRatioPair`, `_mk_*`.
- Def 7 (L590–594): `IndepHypVec`, `IndepHypProj`, `.smul`, `.mulVec`,
  `indepHypVec_iff_forall_projBracket_ne_zero`, `indepHypProj_mk_iff`.
- Thm 4 (L598–627): `normalizingLFM`, `existsUnique_normalizingLFM`,
  `_eval_eq_crossRatioTuple`, `_mulVec_*`, `_det_ne_zero`, `_unique`.
- Thm 5 (L632–638): `existsUnique_proj_map_of_indepHyp*`, `existsUnique_lfm_of_indepHypVec`.
- Thm 6 & L648 (L640–648): `eq_smul_id_of_fixes_*`, `not_transitivity_add_three`.

All theorems use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_10570

open scoped LinearAlgebra.Projectivization Matrix

/-! ### Auxiliary projective and determinant linearity lemmas -/

private theorem proj_mk_smul_eq {N : ℕ} {v w : Fin (N + 1) → ℂ} {hv : v ≠ 0} {hw : w ≠ 0}
    {c : ℂ} (hc : c ≠ 0) (heq : v = c • w) :
    Projectivization.mk ℂ v hv = Projectivization.mk ℂ w hw :=
  (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨Units.mk0 c hc, by simp [Units.smul_def, heq]⟩

private theorem fin_val_succAbove {n : ℕ} (p : Fin (n + 1)) (x : Fin n) :
    (p.succAbove x : ℕ) = if (x : ℕ) < (p : ℕ) then (x : ℕ) else (x : ℕ) + 1 := by
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr h), Fin.val_castSucc]
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (not_lt.mp h)), Fin.val_succ]

private theorem fin_succAbove_succ {n : ℕ} (k : Fin (n + 1)) (r : Fin n) :
    k.succ.succAbove r.succ = (k.succAbove r).succ := by
  ext; simp only [fin_val_succAbove, Fin.val_succ]; split_ifs <;> omega

private theorem eval_eq_projEval_assocMatrix_mulVec_affineLift {N : ℕ}
    (φ : LinearFractionalMap N) (z : Fin N → ℂ) :
    φ.eval z = projEval (φ.assocMatrix.mulVec (affineLift z)) := by
  ext i; rw [LinearFractionalMap.eval_apply, projEval_apply,
    LinearFractionalMap.assocMatrix_mulVec_affineLift_castSucc,
    LinearFractionalMap.assocMatrix_mulVec_affineLift_last]

private theorem projBracket_comp_perm {N : ℕ} (v : Fin (N + 1) → Fin (N + 1) → ℂ)
    (σ : Equiv.Perm (Fin (N + 1))) :
    projBracket (v ∘ σ) = (Equiv.Perm.sign σ : ℂ) * projBracket v := by
  rw [projBracket_def, projBracket_def, show (Matrix.of fun i j ↦ (v ∘ σ) j i) =
      (Matrix.of fun i j ↦ v j i).submatrix id σ by ext i j; rfl,
    ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose]

private theorem projBracket_update_zero {N : ℕ} (w : Fin (N + 1) → Fin (N + 1) → ℂ)
    (x : Fin (N + 1) → ℂ) :
    projBracket (Function.update w 0 x) =
      ∑ j : Fin (N + 1), projBracket (Function.update w 0 (Pi.single j 1)) * x j := by
  let M y : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := Matrix.of fun a b ↦ Function.update w 0 y b a
  have hsub y (a : Fin (N + 1)) :
      (M y).submatrix a.succAbove Fin.succ = (M 0).submatrix a.succAbove Fin.succ := by
    ext r c; simp only [Matrix.submatrix_apply, M, Matrix.of_apply]
    rw [Function.update_of_ne (Fin.succ_ne_zero c), Function.update_of_ne (Fin.succ_ne_zero c)]
  have hbasis j : projBracket (Function.update w 0 (Pi.single j 1)) =
      (-1 : ℂ) ^ (j : ℕ) * ((M 0).submatrix j.succAbove Fin.succ).det := by
    rw [projBracket_def]; change (M (Pi.single j 1)).det = _
    rw [Matrix.det_succ_column (M (Pi.single j 1)) 0, Fin.succAbove_zero, Finset.sum_eq_single j]
    · simp [M, hsub]
    · intro a _ ha; simp [M, Pi.single_eq_of_ne ha]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [projBracket_def]; change (M x).det = _
  rw [Matrix.det_succ_column (M x) 0, Fin.succAbove_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hbasis j, hsub x j]; simp [M]; ring

private theorem omitTwo_one_zero {N : ℕ} {j : Fin (N + 3)}
    (hj : (⟨1, by omega⟩ : Fin (N + 3)) < j) : omitTwo ⟨1, by omega⟩ j hj 0 = 0 := by
  ext; rw [omitTwo_val]; simp

private theorem omitTwo_one_succ_ne_zero {N : ℕ} {j : Fin (N + 3)}
    (hj : (⟨1, by omega⟩ : Fin (N + 3)) < j) (r : Fin N) :
    omitTwo ⟨1, by omega⟩ j hj r.succ ≠ 0 := fun h ↦ by
  have hv := congrArg Fin.val h; rw [omitTwo_val] at hv
  have h1 : ((⟨1, by omega⟩ : Fin (N + 3)) : ℕ) = 1 := rfl
  rw [h1, Fin.val_succ, Fin.val_zero] at hv; split_ifs at hv

private theorem omitPairBracket_cons_update {N : ℕ} (u : Fin (N + 2) → Fin (N + 1) → ℂ)
    (y : Fin (N + 1) → ℂ) {j : Fin (N + 3)} (hj : (⟨1, by omega⟩ : Fin (N + 3)) < j) :
    (Fin.cons y u ∘ omitTwo ⟨1, by omega⟩ j hj : Fin (N + 1) → Fin (N + 1) → ℂ) =
      Function.update (Fin.cons 0 u ∘ omitTwo ⟨1, by omega⟩ j hj) 0 y := by
  ext m a; induction m using Fin.cases with
  | zero => rw [Function.comp_apply, omitTwo_one_zero hj, Fin.cons_zero, Function.update_self]
  | succ r =>
    obtain ⟨t, ht⟩ := Fin.exists_succ_eq.mpr (omitTwo_one_succ_ne_zero hj r)
    rw [Function.update_of_ne (Fin.succ_ne_zero r), Function.comp_apply, Function.comp_apply,
      ← ht, Fin.cons_succ, Fin.cons_succ]

private theorem omitPairBracket_cons_linear {N : ℕ} (u : Fin (N + 2) → Fin (N + 1) → ℂ)
    (x : Fin (N + 1) → ℂ) {j : Fin (N + 3)} (hj : (⟨1, by omega⟩ : Fin (N + 3)) < j) :
    omitPairBracket (Fin.cons x u) ⟨1, by omega⟩ j hj = ∑ k : Fin (N + 1),
      omitPairBracket (Fin.cons (Pi.single k 1) u) ⟨1, by omega⟩ j hj * x k := by
  rw [omitPairBracket_def, omitPairBracket_cons_update u x hj, projBracket_update_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [omitPairBracket_def, omitPairBracket_cons_update u (Pi.single k 1) hj]

private theorem omitPairBracket_cons_zero_indep {N : ℕ} (u : Fin (N + 2) → Fin (N + 1) → ℂ)
    (x y : Fin (N + 1) → ℂ) {j : Fin (N + 3)} (hj : (⟨0, by omega⟩ : Fin (N + 3)) < j) :
    omitPairBracket (Fin.cons x u) ⟨0, by omega⟩ j hj =
      omitPairBracket (Fin.cons y u) ⟨0, by omega⟩ j hj := by
  rw [omitPairBracket_def, omitPairBracket_def]; congr 1; ext m a
  obtain ⟨t, ht⟩ := Fin.exists_succ_eq.mpr (omitTwo_ne_left hj m)
  rw [Function.comp_apply, Function.comp_apply, ← ht, Fin.cons_succ, Fin.cons_succ]

private theorem omitPairBracket_congr_right {N : ℕ} (u : Fin (N + 3) → Fin (N + 1) → ℂ)
    {i j : Fin (N + 3)} (j' : Fin (N + 3)) (hij : i < j) (hjj : j = j')
    (hij' : i < j' := hjj ▸ hij) :
    omitPairBracket u i j hij = omitPairBracket u i j' hij' := by subst hjj; rfl

private theorem omitPairBracket_cons_zero_succ {N : ℕ} (u : Fin (N + 2) → Fin (N + 1) → ℂ)
    (x : Fin (N + 1) → ℂ) (k : Fin (N + 1)) :
    omitPairBracket (Fin.cons x u) ⟨0, by omega⟩ k.succ.succ (Fin.lt_def.mpr (by simp)) =
      projBracket (u ∘ k.succ.succAbove) := by
  rw [omitPairBracket_def]; congr 1; ext m a
  have hm : omitTwo ⟨0, by omega⟩ k.succ.succ (Fin.lt_def.mpr (by simp)) m =
      (k.succ.succAbove m).succ := by
    ext; simp only [omitTwo_val, Fin.val_succ, fin_val_succAbove]; split_ifs <;> omega
  rw [Function.comp_apply, hm, Fin.cons_succ]; rfl

private theorem omitPairBracket_cons_u0 {N : ℕ} (u : Fin (N + 2) → Fin (N + 1) → ℂ)
    {j : Fin (N + 3)} (hj : (⟨1, by omega⟩ : Fin (N + 3)) < j) :
    omitPairBracket (Fin.cons (u 0) u) ⟨1, by omega⟩ j hj = omitPairBracket (Fin.cons 0 u)
      ⟨0, by omega⟩ j (lt_trans (Fin.mk_lt_mk.mpr (by omega)) hj) := by
  have hj0 : (⟨0, by omega⟩ : Fin (N + 3)) < j := lt_trans (Fin.mk_lt_mk.mpr (by omega)) hj
  rw [omitPairBracket_def, omitPairBracket_def]; congr 1; ext m a
  induction m using Fin.cases with
  | zero =>
    have h2 : omitTwo ⟨0, by omega⟩ j hj0 0 = Fin.succ 0 := by
      ext; rw [omitTwo_val]; have hlt : 1 < (j : ℕ) := hj; simp [hlt]
    rw [Function.comp_apply, omitTwo_one_zero hj, Fin.cons_zero, Function.comp_apply, h2,
      Fin.cons_succ]
  | succ r =>
    have hidx : omitTwo ⟨1, by omega⟩ j hj r.succ = omitTwo ⟨0, by omega⟩ j hj0 r.succ := by
      ext; simp only [omitTwo_val, Fin.val_succ]; split_ifs <;> omega
    obtain ⟨t, ht⟩ := Fin.exists_succ_eq.mpr (omitTwo_one_succ_ne_zero hj r)
    rw [Function.comp_apply, Function.comp_apply, ← hidx, ← ht, Fin.cons_succ, Fin.cons_succ]

private theorem omitPairBracket_cons_zero_ne_zero {N : ℕ} {u : Fin (N + 2) → Fin (N + 1) → ℂ}
    (hu : ∀ j : Fin (N + 2), projBracket (u ∘ j.succAbove) ≠ 0) (x : Fin (N + 1) → ℂ)
    {k : Fin (N + 3)} (hk : (⟨1, by omega⟩ : Fin (N + 3)) < k)
    (hk0 : (⟨0, by omega⟩ : Fin (N + 3)) < k := lt_trans (Fin.mk_lt_mk.mpr (by omega)) hk) :
    omitPairBracket (Fin.cons x u) ⟨0, by omega⟩ k hk0 ≠ 0 := by
  let t : Fin (N + 1) := ⟨(k : ℕ) - 2, by have : 1 < (k : ℕ) := hk; omega⟩
  rw [omitPairBracket_congr_right _ t.succ.succ hk0
    (Fin.ext (by have : 1 < (k : ℕ) := hk; simp only [Fin.val_succ, t]; omega))
    (Fin.lt_def.mpr (by simp)), omitPairBracket_cons_zero_succ]
  exact hu t.succ

/-! ### Explicit $\mathbb{CP}^2$ cross-ratio linear fractional map -/

/-- Explicit linear fractional map on $\mathbb{C}^2$ realizing the $\mathbb{CP}^2$ cross-ratio
pair on projective representatives. -/
def crossRatioMapTwo (u₂ u₃ u₄ u₅ : Fin 3 → ℂ) : LinearFractionalMap 2 :=
  LinearFractionalMap.ofAssocMatrix <| Matrix.of fun i j ↦
    ![projBracket ![Pi.single j 1, u₃, u₅] * projBracket ![u₂, u₄, u₅] * projBracket ![u₂, u₃, u₄],
      projBracket ![Pi.single j 1, u₃, u₄] * projBracket ![u₂, u₃, u₅] * projBracket ![u₂, u₄, u₅],
      projBracket ![Pi.single j 1, u₄, u₅] * projBracket ![u₂, u₃, u₄] *
        projBracket ![u₂, u₃, u₅]] i

/-- Defining equation for `crossRatioMapTwo`. -/
theorem crossRatioMapTwo_def (u₂ u₃ u₄ u₅ : Fin 3 → ℂ) :
    crossRatioMapTwo u₂ u₃ u₄ u₅ = LinearFractionalMap.ofAssocMatrix (Matrix.of fun i j ↦
      ![projBracket ![Pi.single j 1, u₃, u₅] * projBracket ![u₂, u₄, u₅] *
          projBracket ![u₂, u₃, u₄],
        projBracket ![Pi.single j 1, u₃, u₄] * projBracket ![u₂, u₃, u₅] *
          projBracket ![u₂, u₄, u₅],
        projBracket ![Pi.single j 1, u₄, u₅] * projBracket ![u₂, u₃, u₄] *
          projBracket ![u₂, u₃, u₅]] i) := by rfl

private theorem projBracket_finThree_linear (a b x : Fin 3 → ℂ) :
    projBracket ![x, a, b] = ∑ j : Fin 3, projBracket ![Pi.single j 1, a, b] * x j := by
  have heq y : ![y, a, b] = Function.update ![0, a, b] 0 y := by ext k r; fin_cases k <;> rfl
  rw [heq x]; convert projBracket_update_zero ![0, a, b] x using 2 with j; rw [← heq]

/-- Action of `(crossRatioMapTwo u₂ u₃ u₄ u₅).assocMatrix` on homogeneous coordinates. -/
theorem crossRatioMapTwo_mulVec (u u₂ u₃ u₄ u₅ : Fin 3 → ℂ) :
    (crossRatioMapTwo u₂ u₃ u₄ u₅).assocMatrix.mulVec u =
      ![projBracket ![u, u₃, u₅] * projBracket ![u₂, u₄, u₅] * projBracket ![u₂, u₃, u₄],
        projBracket ![u, u₃, u₄] * projBracket ![u₂, u₃, u₅] * projBracket ![u₂, u₄, u₅],
        projBracket ![u, u₄, u₅] * projBracket ![u₂, u₃, u₄] * projBracket ![u₂, u₃, u₅]] := by
  ext i; rw [crossRatioMapTwo_def, LinearFractionalMap.assocMatrix_ofAssocMatrix]
  have hrow a b c d : (∑ j : Fin 3, (projBracket ![Pi.single j 1, a, b] * c * d) * u j) =
      projBracket ![u, a, b] * c * d := by
    simp only [mul_right_comm _ _ (u _), ← Finset.sum_mul]; rw [← projBracket_finThree_linear]
  fin_cases i
  · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.zero_eta, Fin.isValue,
      Matrix.cons_val_zero]; exact hrow _ _ _ _
  · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.mk_one, Fin.isValue,
      Matrix.cons_val_one, Matrix.cons_val_zero]; exact hrow _ _ _ _
  · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val]; exact hrow _ _ _ _

/-- Evaluation of `crossRatioMapTwo` on $\mathbb{C}^2$ agrees with `crossRatioPair` when the
two canceling reference brackets are nonzero. -/
theorem crossRatioMapTwo_eval_eq_crossRatioPair (z u₂ u₃ u₄ u₅ : Fin 3 → ℂ)
    (w : Fin 2 → ℂ) (hz : z = affineLift w)
    (h₂₃₄ : projBracket ![u₂, u₃, u₄] ≠ 0) (h₂₃₅ : projBracket ![u₂, u₃, u₅] ≠ 0) :
    (crossRatioMapTwo u₂ u₃ u₄ u₅).eval w =
      ![(crossRatioPair z u₂ u₃ u₄ u₅).1, (crossRatioPair z u₂ u₃ u₄ u₅).2] := by
  rw [eval_eq_projEval_assocMatrix_mulVec_affineLift, ← hz, crossRatioMapTwo_mulVec]
  ext i; rw [projEval_apply, crossRatioPair_def]
  fin_cases i
  · change (projBracket ![z, u₃, u₅] * projBracket ![u₂, u₄, u₅] * projBracket ![u₂, u₃, u₄]) /
        (projBracket ![z, u₄, u₅] * projBracket ![u₂, u₃, u₄] * projBracket ![u₂, u₃, u₅]) =
      (projBracket ![z, u₃, u₅] * projBracket ![u₂, u₄, u₅]) /
        (projBracket ![z, u₄, u₅] * projBracket ![u₂, u₃, u₅])
    rw [mul_right_comm _ (projBracket ![u₂, u₃, u₄]), mul_div_mul_right _ _ h₂₃₄]
  · change (projBracket ![z, u₃, u₄] * projBracket ![u₂, u₃, u₅] * projBracket ![u₂, u₄, u₅]) /
        (projBracket ![z, u₄, u₅] * projBracket ![u₂, u₃, u₄] * projBracket ![u₂, u₃, u₅]) =
      (projBracket ![z, u₃, u₄] * projBracket ![u₂, u₄, u₅]) /
        (projBracket ![z, u₄, u₅] * projBracket ![u₂, u₃, u₄])
    rw [mul_right_comm _ (projBracket ![u₂, u₃, u₅]) (projBracket ![u₂, u₄, u₅]),
      mul_div_mul_right _ _ h₂₃₅]

/-- Value of `(crossRatioMapTwo u₂ u₃ u₄ u₅).assocMatrix.mulVec` at $u^2$. -/
theorem crossRatioMapTwo_mulVec_u2 (u₂ u₃ u₄ u₅ : Fin 3 → ℂ) :
    (crossRatioMapTwo u₂ u₃ u₄ u₅).assocMatrix.mulVec u₂ =
      (projBracket ![u₂, u₃, u₅] * projBracket ![u₂, u₄, u₅] * projBracket ![u₂, u₃, u₄]) •
        ![1, 1, 1] := by
  rw [crossRatioMapTwo_mulVec]; ext i; fin_cases i <;> simp <;> ring

/-- Value of `(crossRatioMapTwo u₂ u₃ u₄ u₅).assocMatrix.mulVec` at $u^3$. -/
theorem crossRatioMapTwo_mulVec_u3 (u₂ u₃ u₄ u₅ : Fin 3 → ℂ) :
    (crossRatioMapTwo u₂ u₃ u₄ u₅).assocMatrix.mulVec u₃ =
      (projBracket ![u₃, u₄, u₅] * projBracket ![u₂, u₃, u₄] * projBracket ![u₂, u₃, u₅]) •
        ![0, 0, 1] := by
  rw [crossRatioMapTwo_mulVec,
    projBracket_eq_zero_of_ne (u := ![u₃, u₃, u₅]) (by decide : (0 : Fin 3) ≠ 1) rfl,
    projBracket_eq_zero_of_ne (u := ![u₃, u₃, u₄]) (by decide : (0 : Fin 3) ≠ 1) rfl]
  ext i; fin_cases i <;> simp

/-- Value of `(crossRatioMapTwo u₂ u₃ u₄ u₅).assocMatrix.mulVec` at $u^4$. -/
theorem crossRatioMapTwo_mulVec_u4 (u₂ u₃ u₄ u₅ : Fin 3 → ℂ) :
    (crossRatioMapTwo u₂ u₃ u₄ u₅).assocMatrix.mulVec u₄ =
      (projBracket ![u₄, u₃, u₅] * projBracket ![u₂, u₄, u₅] * projBracket ![u₂, u₃, u₄]) •
        ![1, 0, 0] := by
  rw [crossRatioMapTwo_mulVec,
    projBracket_eq_zero_of_ne (u := ![u₄, u₃, u₄]) (by decide : (0 : Fin 3) ≠ 2) rfl,
    projBracket_eq_zero_of_ne (u := ![u₄, u₄, u₅]) (by decide : (0 : Fin 3) ≠ 1) rfl]
  ext i; fin_cases i <;> simp

/-- Value of `(crossRatioMapTwo u₂ u₃ u₄ u₅).assocMatrix.mulVec` at $u^5$. -/
theorem crossRatioMapTwo_mulVec_u5 (u₂ u₃ u₄ u₅ : Fin 3 → ℂ) :
    (crossRatioMapTwo u₂ u₃ u₄ u₅).assocMatrix.mulVec u₅ =
      (projBracket ![u₅, u₃, u₄] * projBracket ![u₂, u₃, u₅] * projBracket ![u₂, u₄, u₅]) •
        ![0, 1, 0] := by
  rw [crossRatioMapTwo_mulVec,
    projBracket_eq_zero_of_ne (u := ![u₅, u₃, u₅]) (by decide : (0 : Fin 3) ≠ 2) rfl,
    projBracket_eq_zero_of_ne (u := ![u₅, u₄, u₅]) (by decide : (0 : Fin 3) ≠ 2) rfl]
  ext i; fin_cases i <;> simp

/-! ### Independence hypothesis in homogeneous and projective coordinates -/

/-- The independence hypothesis on $N + 2$ vectors in $\mathbb{C}^{N+1}$. -/
def IndepHypVec {N : ℕ} (u : Fin (N + 2) → Fin (N + 1) → ℂ) : Prop :=
  LinearIndependent ℂ (fun k : Fin (N + 1) ↦ u k.succ) ∧
    ∃ c : Fin (N + 1) → ℂ, (∀ k, c k ≠ 0) ∧ u 0 = ∑ k, c k • u k.succ

/-- Defining characterization of `IndepHypVec`. -/
theorem indepHypVec_def {N : ℕ} (u : Fin (N + 2) → Fin (N + 1) → ℂ) :
    IndepHypVec u = (LinearIndependent ℂ (fun k : Fin (N + 1) ↦ u k.succ) ∧
      ∃ c : Fin (N + 1) → ℂ, (∀ k, c k ≠ 0) ∧ u 0 = ∑ k, c k • u k.succ) := by rfl

/-- Equivalent expanded form of `IndepHypVec`. -/
theorem indepHypVec_iff {N : ℕ} (u : Fin (N + 2) → Fin (N + 1) → ℂ) :
    IndepHypVec u ↔ LinearIndependent ℂ (fun k : Fin (N + 1) ↦ u k.succ) ∧
      ∃ c : Fin (N + 1) → ℂ, (∀ k, c k ≠ 0) ∧ u 0 = ∑ k, c k • u k.succ := by
  rw [indepHypVec_def]

/-- `IndepHypVec` is preserved under nonzero scalar rescaling of each vector. -/
theorem IndepHypVec.smul {N : ℕ} {u : Fin (N + 2) → Fin (N + 1) → ℂ} (hu : IndepHypVec u)
    {l : Fin (N + 2) → ℂ} (hl : ∀ i, l i ≠ 0) : IndepHypVec (fun i ↦ l i • u i) := by
  rw [indepHypVec_iff] at hu ⊢; rcases hu with ⟨hli, c, hc, hu0⟩
  refine ⟨?_, fun k ↦ l 0 * c k / l k.succ,
    fun k ↦ div_ne_zero (mul_ne_zero (hl 0) (hc k)) (hl k.succ), ?_⟩
  · convert hli.units_smul fun k ↦ Units.mk0 (l k.succ) (hl k.succ) using 1
    ext k; simp [Units.smul_def]
  · rw [hu0, Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, smul_smul, div_mul_cancel₀ _ (hl k.succ), mul_comm (l 0) (c k)]

/-- `IndepHypVec` is preserved under left multiplication by an invertible matrix. -/
theorem IndepHypVec.mulVec {N : ℕ} {u : Fin (N + 2) → Fin (N + 1) → ℂ} (hu : IndepHypVec u)
    {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ} (hA : A.det ≠ 0) :
    IndepHypVec (fun i ↦ A.mulVec (u i)) := by
  rw [indepHypVec_iff] at hu ⊢; rcases hu with ⟨hli, c, hc, hu0⟩
  refine ⟨hli.map' A.mulVecLin (LinearMap.ker_eq_bot'.mpr fun _ hv ↦
    Matrix.eq_zero_of_mulVec_eq_zero hA hv), c, hc, ?_⟩
  rw [hu0, Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun k _ ↦ Matrix.mulVec_smul _ _ _

/-- An $(N+2)$-tuple satisfies `IndepHypVec` iff every $(N+1)$-subtuple has nonzero bracket. -/
theorem indepHypVec_iff_forall_projBracket_ne_zero {N : ℕ}
    (u : Fin (N + 2) → Fin (N + 1) → ℂ) :
    IndepHypVec u ↔ ∀ j : Fin (N + 2), projBracket (u ∘ j.succAbove) ≠ 0 := by
  constructor
  · intro hu j; rcases (indepHypVec_iff u).mp hu with ⟨hli, c, hc, hu0⟩
    rw [projBracket_ne_zero_iff_linearIndependent]
    induction j using Fin.cases with
    | zero => exact hli
    | succ k₀ =>
      rw [Fintype.linearIndependent_iff]; intro g hg
      have h0 : g 0 • u 0 + ∑ r : Fin N, g r.succ • u (k₀.succAbove r).succ = 0 := by
        simpa [Fin.sum_univ_succ, fin_succAbove_succ] using hg
      rw [hu0, Finset.smul_sum, Fin.sum_univ_succAbove (fun k ↦ g 0 • (c k • u k.succ)) k₀,
        add_assoc] at h0
      let f : Fin (N + 1) → ℂ :=
        k₀.insertNth (g 0 * c k₀) (fun r ↦ g 0 * c (k₀.succAbove r) + g r.succ)
      have hf : ∑ k : Fin (N + 1), f k • u k.succ = 0 := by
        rw [Fin.sum_univ_succAbove (fun k ↦ f k • u k.succ) k₀]; convert h0 using 2
        · simp [f, smul_smul]
        · simp only [f, Fin.insertNth_apply_succAbove, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [add_smul, smul_smul]
      have hf0 := Fintype.linearIndependent_iff.mp hli f hf
      have hg0 : g 0 = 0 := (mul_eq_zero.mp (by simpa [f] using hf0 k₀)).resolve_right (hc k₀)
      intro m; induction m using Fin.cases with
      | zero => exact hg0 | succ r => simpa [f, hg0] using hf0 (k₀.succAbove r)
  · intro hbr
    have hli : LinearIndependent ℂ (fun k : Fin (N + 1) ↦ u k.succ) :=
      (projBracket_ne_zero_iff_linearIndependent _).mp (hbr 0)
    refine (indepHypVec_iff u).mpr ⟨hli, ?_⟩
    let M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := Matrix.of fun i k ↦ u k.succ i
    have hMdet : M.det ≠ 0 := by rw [← projBracket_def]; exact hbr 0
    let c : Fin (N + 1) → ℂ := M⁻¹.mulVec (u 0)
    have hu0 : u 0 = ∑ k : Fin (N + 1), c k • u k.succ := by
      have hmul : M.mulVec c = u 0 := by
        dsimp only [c]; rw [Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hMdet), Matrix.one_mulVec]
      ext i; simpa [Matrix.mulVec, dotProduct, M, Finset.sum_apply, mul_comm] using
        (congrFun hmul i).symm
    refine ⟨c, fun k₀ hk₀ ↦ ?_, hu0⟩
    have hli' := (projBracket_ne_zero_iff_linearIndependent _).mp (hbr k₀.succ)
    let g : Fin (N + 1) → ℂ := Fin.cons 1 (fun r ↦ -c (k₀.succAbove r))
    have hg : ∑ m : Fin (N + 1), g m • (u ∘ k₀.succ.succAbove) m = 0 := by
      rw [Fin.sum_univ_succ]
      have hu0' : u 0 = ∑ r : Fin N, c (k₀.succAbove r) • u (k₀.succAbove r).succ := by
        rw [hu0, Fin.sum_univ_succAbove (fun k ↦ c k • u k.succ) k₀, hk₀, zero_smul, zero_add]
      have h0 : (k₀.succ.succAbove 0) = 0 := by ext; rw [fin_val_succAbove]; simp
      simp only [g, Function.comp_apply, h0, Fin.cons_zero, one_smul, Fin.cons_succ,
        fin_succAbove_succ, neg_smul, Finset.sum_neg_distrib]
      rw [hu0', add_neg_cancel]
    have hg0 := Fintype.linearIndependent_iff.mp hli' g hg 0; simp [g] at hg0

/-- Every vector in an `IndepHypVec` family is nonzero. -/
theorem IndepHypVec.ne_zero {N : ℕ} {u : Fin (N + 2) → Fin (N + 1) → ℂ} (hu : IndepHypVec u)
    (i : Fin (N + 2)) : u i ≠ 0 := by
  have hbr := (indepHypVec_iff_forall_projBracket_ne_zero u).mp hu
  induction i using Fin.cases with
  | zero => exact ((projBracket_ne_zero_iff_linearIndependent _).mp (hbr 1)).ne_zero 0
  | succ k => exact ((projBracket_ne_zero_iff_linearIndependent _).mp (hbr 0)).ne_zero k

private theorem finFour_br {u₂ u₃ u₄ u₅ : Fin 3 → ℂ} (hu : IndepHypVec ![u₂, u₃, u₄, u₅]) :
    projBracket ![u₃, u₄, u₅] ≠ 0 ∧ projBracket ![u₂, u₄, u₅] ≠ 0 ∧
      projBracket ![u₂, u₃, u₅] ≠ 0 ∧ projBracket ![u₂, u₃, u₄] ≠ 0 :=
  let h := (indepHypVec_iff_forall_projBracket_ne_zero _).mp hu
  ⟨by convert h 0; ext k; fin_cases k <;> rfl, by convert h 1; ext k; fin_cases k <;> rfl,
   by convert h 2; ext k; fin_cases k <;> rfl, by convert h 3; ext k; fin_cases k <;> rfl⟩

/-- Projective image of `crossRatioMapTwo` at $u^2$. -/
theorem crossRatioMapTwo_mk_u2 {u₂ u₃ u₄ u₅ : Fin 3 → ℂ} (hu : IndepHypVec ![u₂, u₃, u₄, u₅])
    (hm : (crossRatioMapTwo u₂ u₃ u₄ u₅).assocMatrix.mulVec u₂ ≠ 0) :
    Projectivization.mk ℂ ((crossRatioMapTwo u₂ u₃ u₄ u₅).assocMatrix.mulVec u₂) hm =
      Projectivization.mk ℂ ![1, 1, 1] (fun h ↦ one_ne_zero (congrFun h 0)) :=
  let ⟨_, h1, h2, h3⟩ := finFour_br hu
  proj_mk_smul_eq (mul_ne_zero (mul_ne_zero h2 h1) h3) (crossRatioMapTwo_mulVec_u2 u₂ u₃ u₄ u₅)

/-- Projective image of `crossRatioMapTwo` at $u^3$. -/
theorem crossRatioMapTwo_mk_u3 {u₂ u₃ u₄ u₅ : Fin 3 → ℂ} (hu : IndepHypVec ![u₂, u₃, u₄, u₅])
    (hm : (crossRatioMapTwo u₂ u₃ u₄ u₅).assocMatrix.mulVec u₃ ≠ 0) :
    Projectivization.mk ℂ ((crossRatioMapTwo u₂ u₃ u₄ u₅).assocMatrix.mulVec u₃) hm =
      Projectivization.mk ℂ ![0, 0, 1] (fun h ↦ one_ne_zero (congrFun h 2)) :=
  let ⟨h0, _, h2, h3⟩ := finFour_br hu
  proj_mk_smul_eq (mul_ne_zero (mul_ne_zero h0 h3) h2) (crossRatioMapTwo_mulVec_u3 u₂ u₃ u₄ u₅)

/-- Projective image of `crossRatioMapTwo` at $u^4$. -/
theorem crossRatioMapTwo_mk_u4 {u₂ u₃ u₄ u₅ : Fin 3 → ℂ} (hu : IndepHypVec ![u₂, u₃, u₄, u₅])
    (hm : (crossRatioMapTwo u₂ u₃ u₄ u₅).assocMatrix.mulVec u₄ ≠ 0) :
    Projectivization.mk ℂ ((crossRatioMapTwo u₂ u₃ u₄ u₅).assocMatrix.mulVec u₄) hm =
      Projectivization.mk ℂ ![1, 0, 0] (fun h ↦ one_ne_zero (congrFun h 0)) := by
  obtain ⟨h0, h1, _, h3⟩ := finFour_br hu
  have h435 : projBracket ![u₄, u₃, u₅] ≠ 0 := by
    rw [show ![u₄, u₃, u₅] = ![u₃, u₄, u₅] ∘ Equiv.swap (0 : Fin 3) 1 by
      ext k; fin_cases k <;> rfl, projBracket_comp_swap _ (by decide)]
    exact neg_ne_zero.mpr h0
  exact proj_mk_smul_eq (mul_ne_zero (mul_ne_zero h435 h1) h3)
    (crossRatioMapTwo_mulVec_u4 u₂ u₃ u₄ u₅)

/-- Projective image of `crossRatioMapTwo` at $u^5$. -/
theorem crossRatioMapTwo_mk_u5 {u₂ u₃ u₄ u₅ : Fin 3 → ℂ} (hu : IndepHypVec ![u₂, u₃, u₄, u₅])
    (hm : (crossRatioMapTwo u₂ u₃ u₄ u₅).assocMatrix.mulVec u₅ ≠ 0) :
    Projectivization.mk ℂ ((crossRatioMapTwo u₂ u₃ u₄ u₅).assocMatrix.mulVec u₅) hm =
      Projectivization.mk ℂ ![0, 1, 0] (fun h ↦ one_ne_zero (congrFun h 1)) := by
  obtain ⟨h0, h1, h2, _⟩ := finFour_br hu
  have h534 : projBracket ![u₅, u₃, u₄] ≠ 0 := by
    rw [show ![u₅, u₃, u₄] = ![u₃, u₅, u₄] ∘ Equiv.swap (0 : Fin 3) 1 by
        ext k; fin_cases k <;> rfl, projBracket_comp_swap _ (by decide),
      show ![u₃, u₅, u₄] = ![u₃, u₄, u₅] ∘ Equiv.swap (1 : Fin 3) 2 by
        ext k; fin_cases k <;> rfl, projBracket_comp_swap _ (by decide), neg_neg]
    exact h0
  exact proj_mk_smul_eq (mul_ne_zero (mul_ne_zero h534 h2) h1)
    (crossRatioMapTwo_mulVec_u5 u₂ u₃ u₄ u₅)

/-- The independence hypothesis on $N + 2$ points in $\mathbb{CP}^N$. -/
def IndepHypProj {N : ℕ} (p : Fin (N + 2) → ℙ ℂ (Fin (N + 1) → ℂ)) : Prop :=
  ∃ u : Fin (N + 2) → Fin (N + 1) → ℂ, ∃ hu : ∀ i, u i ≠ 0,
    IndepHypVec u ∧ ∀ i, Projectivization.mk ℂ (u i) (hu i) = p i

/-- Defining equation for `IndepHypProj`. -/
theorem indepHypProj_def {N : ℕ} (p : Fin (N + 2) → ℙ ℂ (Fin (N + 1) → ℂ)) :
    IndepHypProj p = (∃ u : Fin (N + 2) → Fin (N + 1) → ℂ, ∃ hu : ∀ i, u i ≠ 0,
      IndepHypVec u ∧ ∀ i, Projectivization.mk ℂ (u i) (hu i) = p i) := by rfl

/-- Projective tuples represented by `u` satisfy `IndepHypProj` iff `u` satisfies `IndepHypVec`. -/
@[simp]
theorem indepHypProj_mk_iff {N : ℕ} (u : Fin (N + 2) → Fin (N + 1) → ℂ) (hu : ∀ i, u i ≠ 0) :
    IndepHypProj (fun i ↦ Projectivization.mk ℂ (u i) (hu i)) ↔ IndepHypVec u := by
  refine ⟨?_, fun h ↦ ⟨u, hu, h, fun _ ↦ rfl⟩⟩
  rintro ⟨u', hu', h', heq⟩
  have hrep i : ∃ c : ℂˣ, (c : ℂ) • u' i = u i := by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp (heq i).symm
    exact ⟨c, by simpa [Units.smul_def] using hc⟩
  choose c hc using hrep
  rw [show u = fun i ↦ (c i : ℂ) • u' i from funext fun i ↦ (hc i).symm]
  exact h'.smul fun i ↦ (c i).ne_zero

/-! ### Normalizing linear fractional map -/

/-- Canonical linear fractional map normalizing $N + 2$ vectors in $\mathbb{C}^{N+1}$ to the
standard projective frame points. -/
def normalizingLFM {N : ℕ} (u : Fin (N + 2) → Fin (N + 1) → ℂ) : LinearFractionalMap N :=
  LinearFractionalMap.ofAssocMatrix <| Matrix.of fun i j ↦ Fin.lastCases
    (omitPairBracket (Fin.cons (Pi.single j 1) u) ⟨1, by omega⟩ ⟨2, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega)) /
      omitPairBracket (Fin.cons 0 u) ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
    (fun r ↦ omitPairBracket (Fin.cons (Pi.single j 1) u) ⟨1, by omega⟩
        ⟨(r : ℕ) + 3, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) /
      omitPairBracket (Fin.cons 0 u) ⟨0, by omega⟩ ⟨(r : ℕ) + 3, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega))) i

/-- Defining equation for `normalizingLFM`. -/
theorem normalizingLFM_def {N : ℕ} (u : Fin (N + 2) → Fin (N + 1) → ℂ) :
    normalizingLFM u = LinearFractionalMap.ofAssocMatrix (Matrix.of fun i j ↦ Fin.lastCases
      (omitPairBracket (Fin.cons (Pi.single j 1) u) ⟨1, by omega⟩ ⟨2, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega)) /
        omitPairBracket (Fin.cons 0 u) ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
      (fun r ↦ omitPairBracket (Fin.cons (Pi.single j 1) u) ⟨1, by omega⟩
          ⟨(r : ℕ) + 3, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) /
        omitPairBracket (Fin.cons 0 u) ⟨0, by omega⟩ ⟨(r : ℕ) + 3, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega))) i) := by rfl

/-- Homogeneous-coordinate action of `(normalizingLFM u).assocMatrix`. -/
theorem normalizingLFM_assocMatrix_mulVec {N : ℕ} (u : Fin (N + 2) → Fin (N + 1) → ℂ)
    (x : Fin (N + 1) → ℂ) :
    (normalizingLFM u).assocMatrix.mulVec x = Fin.lastCases
      (omitPairBracket (Fin.cons x u) ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) /
        omitPairBracket (Fin.cons 0 u) ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
      (fun r ↦ omitPairBracket (Fin.cons x u) ⟨1, by omega⟩ ⟨(r : ℕ) + 3, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega)) /
        omitPairBracket (Fin.cons 0 u) ⟨0, by omega⟩ ⟨(r : ℕ) + 3, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega))) := by
  ext i; rw [normalizingLFM_def, LinearFractionalMap.assocMatrix_ofAssocMatrix]
  induction i using Fin.lastCases with
  | last =>
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.lastCases_last, div_mul_eq_mul_div,
      ← Finset.sum_div]
    rw [← omitPairBracket_cons_linear u x (Fin.mk_lt_mk.mpr (by omega))]
  | cast r =>
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.lastCases_castSucc,
      div_mul_eq_mul_div, ← Finset.sum_div]
    rw [← omitPairBracket_cons_linear u x (Fin.mk_lt_mk.mpr (by omega))]

/-- Affine evaluation of `normalizingLFM u` coincides with `crossRatioTuple`. -/
theorem normalizingLFM_eval_eq_crossRatioTuple {N : ℕ}
    (u : Fin (N + 2) → Fin (N + 1) → ℂ) (z : Fin N → ℂ) :
    (normalizingLFM u).eval z = crossRatioTuple (Fin.cons (affineLift z) u) := by
  ext r; rw [eval_eq_projEval_assocMatrix_mulVec_affineLift, projEval_apply,
    normalizingLFM_assocMatrix_mulVec]
  dsimp only
  rw [Fin.lastCases_castSucc, Fin.lastCases_last,
    crossRatioTuple_apply, omitPairBracket_cons_zero_indep u 0 (affineLift z),
    omitPairBracket_cons_zero_indep u 0 (affineLift z),
    div_div_eq_mul_div, div_mul_eq_mul_div, div_div, mul_comm]

private theorem omitPairBracket_cons_u_eq_zero {N : ℕ} (u : Fin (N + 2) → Fin (N + 1) → ℂ)
    {m : Fin (N + 2)} (hm : m ≠ 0) {k : Fin (N + 3)} (hk : (⟨1, by omega⟩ : Fin (N + 3)) < k)
    (hmk : m.succ ≠ k) :
    omitPairBracket (Fin.cons (u m) u) ⟨1, by omega⟩ k hk = 0 := by
  refine omitPairBracket_eq_zero_of_eq (k := 0) (m := m.succ) hk (Fin.succ_ne_zero m).symm
    (fun h ↦ by have := congrArg Fin.val h; simp at this)
    (fun h ↦ by subst h; have hv : 1 < (0 : Fin (N + 3)).val := hk; simp at hv)
    (fun h ↦ hm (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))) hmk ?_
  simp

private theorem omitPairBracket_cons_u_succ_eq {N : ℕ} (u : Fin (N + 2) → Fin (N + 1) → ℂ)
    (s : Fin (N + 1)) :
    ∃ c : ℂ, c ≠ 0 ∧ omitPairBracket (Fin.cons (u s.succ) u) ⟨1, by omega⟩ s.succ.succ
      (Fin.lt_def.mpr (by simp)) = c * projBracket (u ∘ Fin.succ) := by
  let f : Fin (N + 1) → Fin (N + 1) := Fin.cons s s.succAbove
  have hf : Function.Injective f := fun a b hab ↦ by
    induction a using Fin.cases with
    | zero => induction b using Fin.cases with
      | zero => rfl | succ r => exact absurd hab.symm (Fin.succAbove_ne s r)
    | succ a' => induction b using Fin.cases with
      | zero => exact absurd hab (Fin.succAbove_ne s a')
      | succ b' => exact congrArg Fin.succ (Fin.succAbove_right_injective hab)
  let σ : Equiv.Perm (Fin (N + 1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  refine ⟨(Equiv.Perm.sign σ : ℂ), Int.cast_ne_zero.mpr (Units.ne_zero _), ?_⟩
  rw [← projBracket_comp_perm (u ∘ Fin.succ) σ, omitPairBracket_def]; congr 1; ext m a
  change _ = (u ∘ Fin.succ) (f m) a
  induction m using Fin.cases with
  | zero =>
    rw [Function.comp_apply, omitTwo_one_zero (Fin.lt_def.mpr (by simp)), Fin.cons_zero]; rfl
  | succ r =>
    have hidx : omitTwo (⟨1, by omega⟩ : Fin (N + 3)) s.succ.succ
        (Fin.lt_def.mpr (by simp)) r.succ = (s.succAbove r).succ.succ := by
      ext; simp only [omitTwo_val, Fin.val_succ, fin_val_succAbove]; split_ifs <;> omega
    rw [Function.comp_apply, hidx, Fin.cons_succ]; rfl

private theorem normalizingLFM_mulVec_succ {N : ℕ} {u : Fin (N + 2) → Fin (N + 1) → ℂ}
    (hu : IndepHypVec u) (s : Fin (N + 1)) :
    ∃ c : ℂ, c ≠ 0 ∧ (normalizingLFM u).assocMatrix.mulVec (u s.succ) =
      c • Pi.single (Fin.cases (Fin.last N) Fin.castSucc s) 1 := by
  have hbr := (indepHypVec_iff_forall_projBracket_ne_zero u).mp hu
  obtain ⟨d, hd0, hd⟩ := omitPairBracket_cons_u_succ_eq u s
  refine ⟨d * projBracket (u ∘ Fin.succ) /
      omitPairBracket (Fin.cons 0 u) ⟨0, by omega⟩ s.succ.succ (Fin.lt_def.mpr (by simp)),
    div_ne_zero (mul_ne_zero hd0 (hbr 0))
      (omitPairBracket_cons_zero_ne_zero hbr 0 (Fin.lt_def.mpr (by simp))), ?_⟩
  ext i; rw [normalizingLFM_assocMatrix_mulVec]; dsimp only
  induction s using Fin.cases with
  | zero =>
    rw [omitPairBracket_congr_right _ ⟨2, by omega⟩
      (Fin.lt_def.mpr (by simp only [Fin.val_succ, Fin.val_zero]; omega)) (Fin.ext (by simp))] at hd
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last, Fin.cases_zero, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
        mul_one, ← hd, omitPairBracket_congr_right (j := (0 : Fin (N + 1)).succ.succ) _
        ⟨2, by omega⟩ (Fin.lt_def.mpr (by simp only [Fin.val_succ, Fin.val_zero]; omega))
        (Fin.ext (by simp))]
    | cast r =>
      rw [Fin.lastCases_castSucc, Fin.cases_zero, omitPairBracket_cons_u_eq_zero u
          (Fin.succ_ne_zero 0) _ (fun h ↦ by
            have hv := congrArg Fin.val h; simp only [Fin.val_succ, Fin.val_zero] at hv; omega),
        zero_div, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Fin.castSucc_ne_last r), mul_zero]
  | succ k =>
    rw [omitPairBracket_congr_right _ ⟨(k : ℕ) + 3, by omega⟩
      (Fin.lt_def.mpr (by simp only [Fin.val_succ]; omega)) (Fin.ext (by simp))] at hd
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last, Fin.cases_succ, omitPairBracket_cons_u_eq_zero u
          (Fin.succ_ne_zero k.succ) _ (fun h ↦ by
            have hv := congrArg Fin.val h; simp only [Fin.val_succ] at hv; omega),
        zero_div, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (Fin.castSucc_ne_last k).symm, mul_zero]
    | cast r =>
      rw [Fin.lastCases_castSucc, Fin.cases_succ]
      by_cases hrk : r = k
      · subst hrk
        rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, ← hd,
          omitPairBracket_congr_right (j := r.succ.succ.succ) _ ⟨(r : ℕ) + 3, by omega⟩
          (Fin.lt_def.mpr (by simp only [Fin.val_succ]; omega)) (Fin.ext (by simp))]
      · rw [omitPairBracket_cons_u_eq_zero u (Fin.succ_ne_zero k.succ) _ (fun h ↦ hrk (Fin.ext (by
            have hv := congrArg Fin.val h; simp only [Fin.val_succ] at hv; omega))),
          zero_div, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Fin.castSucc_inj.ne.mpr hrk),
          mul_zero]

/-- `(normalizingLFM u).assocMatrix` sends $u^0$ to the all-ones vector under `IndepHypVec`. -/
theorem normalizingLFM_mulVec_zero {N : ℕ} {u : Fin (N + 2) → Fin (N + 1) → ℂ}
    (hu : IndepHypVec u) : (normalizingLFM u).assocMatrix.mulVec (u 0) = fun _ ↦ 1 := by
  have hbr := (indepHypVec_iff_forall_projBracket_ne_zero u).mp hu
  ext i; rw [normalizingLFM_assocMatrix_mulVec]; dsimp only
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.lastCases_last, omitPairBracket_cons_u0 u,
      div_self (omitPairBracket_cons_zero_ne_zero hbr 0 (Fin.mk_lt_mk.mpr (by omega)))]
  | cast r =>
    rw [Fin.lastCases_castSucc, omitPairBracket_cons_u0 u,
      div_self (omitPairBracket_cons_zero_ne_zero hbr 0 (Fin.mk_lt_mk.mpr (by omega)))]

/-- `(normalizingLFM u).assocMatrix` sends $u^1$ to a nonzero multiple of $e_N$. -/
theorem normalizingLFM_mulVec_one {N : ℕ} {u : Fin (N + 2) → Fin (N + 1) → ℂ}
    (hu : IndepHypVec u) :
    ∃ c : ℂ, c ≠ 0 ∧
      (normalizingLFM u).assocMatrix.mulVec (u 1) = c • Pi.single (Fin.last N) 1 := by
  simpa [show (0 : Fin (N + 1)).succ = 1 from Fin.ext (by simp)] using
    normalizingLFM_mulVec_succ hu 0

/-- `(normalizingLFM u).assocMatrix` sends $u^{k+2}$ to a nonzero multiple of $e_k$. -/
theorem normalizingLFM_mulVec_add_two {N : ℕ} {u : Fin (N + 2) → Fin (N + 1) → ℂ}
    (hu : IndepHypVec u) (k : Fin N) :
    ∃ c : ℂ, c ≠ 0 ∧
      (normalizingLFM u).assocMatrix.mulVec (u k.succ.succ) = c • Pi.single k.castSucc 1 := by
  simpa using normalizingLFM_mulVec_succ hu k.succ

/-- Invertibility of `(normalizingLFM u).assocMatrix` under the independence hypothesis. -/
theorem normalizingLFM_det_ne_zero {N : ℕ} {u : Fin (N + 2) → Fin (N + 1) → ℂ}
    (hu : IndepHypVec u) : (normalizingLFM u).assocMatrix.det ≠ 0 := by
  choose c hc hvec using fun s : Fin (N + 1) ↦ normalizingLFM_mulVec_succ hu s
  let τ : Fin (N + 1) → Fin (N + 1) := Fin.cases (Fin.last N) Fin.castSucc
  have hτ : Function.Injective τ := fun a b hab ↦ by
    induction a using Fin.cases with
    | zero => induction b using Fin.cases with
      | zero => rfl | succ r => exact absurd hab.symm (Fin.castSucc_ne_last r)
    | succ a' => induction b using Fin.cases with
      | zero => exact absurd hab (Fin.castSucc_ne_last a')
      | succ b' => exact congrArg Fin.succ (Fin.castSucc_inj.mp hab)
  let σ : Equiv.Perm (Fin (N + 1)) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ)
  have hmul : (normalizingLFM u).assocMatrix.det * projBracket (u ∘ Fin.succ) =
      (∏ j : Fin (N + 1), c j) * (Equiv.Perm.sign σ : ℂ) := by
    rw [← projBracket_mulVec, show (fun j : Fin (N + 1) ↦ (normalizingLFM u).assocMatrix.mulVec
        ((u ∘ Fin.succ) j)) = fun j ↦ c j • Pi.single (σ j) 1 from funext hvec,
      projBracket_smul, show (fun j : Fin (N + 1) ↦ Pi.single (σ j) (1 : ℂ)) =
        (fun j : Fin (N + 1) ↦ Pi.single j (1 : ℂ)) ∘ σ from rfl,
      projBracket_comp_perm, projBracket_def, show (Matrix.of fun i j : Fin (N + 1) ↦
        Pi.single j (1 : ℂ) i) = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) by
        ext i j; simp [Matrix.one_apply, Pi.single_apply], Matrix.det_one, mul_one]
  intro hdet; rw [hdet, zero_mul] at hmul
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hc j)
    (Int.cast_ne_zero.mpr (Units.ne_zero _)) hmul.symm

/-- Projective image of $u^0$ under `normalizingLFM u`. -/
theorem normalizingLFM_mk_zero {N : ℕ} {u : Fin (N + 2) → Fin (N + 1) → ℂ} (hu : IndepHypVec u)
    (hm : (normalizingLFM u).assocMatrix.mulVec (u 0) ≠ 0 := by
      rw [normalizingLFM_mulVec_zero hu]; exact fun h ↦ one_ne_zero (congrFun h 0)) :
    Projectivization.mk ℂ ((normalizingLFM u).assocMatrix.mulVec (u 0)) hm =
      Projectivization.mk ℂ (fun _ ↦ 1) (fun h ↦ one_ne_zero (congrFun h 0)) := by
  simp only [normalizingLFM_mulVec_zero hu]

/-- Projective image of $u^1$ under `normalizingLFM u`. -/
theorem normalizingLFM_mk_one {N : ℕ} {u : Fin (N + 2) → Fin (N + 1) → ℂ} (hu : IndepHypVec u)
    (hm : (normalizingLFM u).assocMatrix.mulVec (u 1) ≠ 0 := fun h ↦
      hu.ne_zero 1 (Matrix.eq_zero_of_mulVec_eq_zero (normalizingLFM_det_ne_zero hu) h)) :
    Projectivization.mk ℂ ((normalizingLFM u).assocMatrix.mulVec (u 1)) hm =
      Projectivization.mk ℂ (Pi.single (Fin.last N) 1) (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
        (by have hj := congrFun h (Fin.last N); rwa [Pi.single_eq_same] at hj)) :=
  let ⟨_, hc, hvec⟩ := normalizingLFM_mulVec_one hu; proj_mk_smul_eq hc hvec

/-- Projective image of $u^{k+2}$ under `normalizingLFM u`. -/
theorem normalizingLFM_mk_add_two {N : ℕ} {u : Fin (N + 2) → Fin (N + 1) → ℂ}
    (hu : IndepHypVec u) (k : Fin N)
    (hm : (normalizingLFM u).assocMatrix.mulVec (u k.succ.succ) ≠ 0 := fun h ↦
      hu.ne_zero k.succ.succ (Matrix.eq_zero_of_mulVec_eq_zero (normalizingLFM_det_ne_zero hu) h)) :
    Projectivization.mk ℂ ((normalizingLFM u).assocMatrix.mulVec (u k.succ.succ)) hm =
      Projectivization.mk ℂ (Pi.single k.castSucc 1) (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
        (by have hj := congrFun h k.castSucc; rwa [Pi.single_eq_same] at hj)) :=
  let ⟨_, hc, hvec⟩ := normalizingLFM_mulVec_add_two hu k; proj_mk_smul_eq hc hvec

private theorem matrix_eq_smul_one_of_mulVec_std {N : ℕ}
    {M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (h1 : ∃ c : ℂ, c ≠ 0 ∧ M.mulVec (fun _ ↦ 1) = c • (fun _ ↦ 1))
    (he : ∀ j : Fin (N + 1), ∃ d : ℂ, d ≠ 0 ∧ M.mulVec (Pi.single j 1) = d • Pi.single j 1) :
    ∃ c : ℂ, c ≠ 0 ∧ M = c • 1 := by
  rcases h1 with ⟨c, hc, h1⟩
  have hdiag i j (hij : i ≠ j) : M i j = 0 := by
    obtain ⟨d, _, hd⟩ := he j
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply, hij] using congrFun hd i
  refine ⟨c, hc, ?_⟩; ext i j
  by_cases hij : i = j
  · subst hij; have hi := congrFun h1 i
    have hsum : M.mulVec (fun _ ↦ 1) i = M i i := by
      simp only [Matrix.mulVec, dotProduct, mul_one]
      exact Finset.sum_eq_single i (fun k _ hki ↦ hdiag i k hki.symm)
        (fun hi' ↦ absurd (Finset.mem_univ i) hi')
    rw [hsum, Pi.smul_apply, smul_eq_mul, mul_one] at hi; simp [hi]
  · simp [hij, hdiag i j hij]

/-- Uniqueness of the normalizing linear fractional map up to nonzero scalar multiplication of its
associated matrix, and strict equality of its affine evaluation map. -/
theorem normalizingLFM_unique {N : ℕ} {u : Fin (N + 2) → Fin (N + 1) → ℂ} (hu : IndepHypVec u)
    (ψ : LinearFractionalMap N) (hψ : ∀ i, ψ.assocMatrix.mulVec (u i) ≠ 0)
    (h0 : Projectivization.mk ℂ (ψ.assocMatrix.mulVec (u 0)) (hψ 0) =
      Projectivization.mk ℂ (fun _ ↦ 1) (fun h ↦ one_ne_zero (congrFun h 0)))
    (h1 : Projectivization.mk ℂ (ψ.assocMatrix.mulVec (u 1)) (hψ 1) =
      Projectivization.mk ℂ (Pi.single (Fin.last N) 1) (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
        (by have hj := congrFun h (Fin.last N); rwa [Pi.single_eq_same] at hj)))
    (hk : ∀ k : Fin N,
      Projectivization.mk ℂ (ψ.assocMatrix.mulVec (u k.succ.succ)) (hψ k.succ.succ) =
        Projectivization.mk ℂ (Pi.single k.castSucc 1) (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
          (by have hj := congrFun h k.castSucc; rwa [Pi.single_eq_same] at hj))) :
    (∃ c : ℂ, c ≠ 0 ∧ ψ.assocMatrix = c • (normalizingLFM u).assocMatrix) ∧
      ψ.eval = (normalizingLFM u).eval := by
  let φ := normalizingLFM u; have hφdet := normalizingLFM_det_ne_zero hu
  let M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := ψ.assocMatrix * φ.assocMatrix⁻¹
  have hM_mul x : M.mulVec (φ.assocMatrix.mulVec x) = ψ.assocMatrix.mulVec x := by
    dsimp only [M]; rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hφdet), Matrix.mul_one]
  have hM_ones : ∃ c : ℂ, c ≠ 0 ∧ M.mulVec (fun _ ↦ 1) = c • (fun _ ↦ 1) := by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp h0
    refine ⟨c, c.ne_zero, ?_⟩
    conv_lhs => rw [← normalizingLFM_mulVec_zero hu, hM_mul (u 0)]
    simpa [Units.smul_def] using hc.symm
  have hstep {j : Fin (N + 1)} {v : Fin (N + 1) → ℂ} {hv : ψ.assocMatrix.mulVec v ≠ 0}
      (hφv : ∃ c : ℂ, c ≠ 0 ∧ φ.assocMatrix.mulVec v = c • Pi.single j 1)
      (hψv : Projectivization.mk ℂ (ψ.assocMatrix.mulVec v) hv =
        Projectivization.mk ℂ (Pi.single j (1 : ℂ)) (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
          (by have hj := congrFun h j; rwa [Pi.single_eq_same] at hj))) :
      ∃ d : ℂ, d ≠ 0 ∧ M.mulVec (Pi.single j 1) = d • Pi.single j 1 := by
    obtain ⟨c, hc, hmul⟩ := hφv
    obtain ⟨d, hd⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp hψv
    refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) d.ne_zero, ?_⟩
    calc M.mulVec (Pi.single j 1) = M.mulVec (c⁻¹ • φ.assocMatrix.mulVec v) := by
          rw [hmul, smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = (c⁻¹ * (d : ℂ)) • Pi.single j 1 := by
          rw [Matrix.mulVec_smul, hM_mul, show ψ.assocMatrix.mulVec v = (d : ℂ) • Pi.single j 1
            by simpa [Units.smul_def] using hd.symm, smul_smul]
  have hM_basis j : ∃ d : ℂ, d ≠ 0 ∧ M.mulVec (Pi.single j 1) = d • Pi.single j 1 := by
    induction j using Fin.lastCases with
    | last => exact hstep (normalizingLFM_mulVec_one hu) h1
    | cast r => exact hstep (normalizingLFM_mulVec_add_two hu r) (hk r)
  obtain ⟨c, hc, hM⟩ := matrix_eq_smul_one_of_mulVec_std hM_ones hM_basis
  have hmat : ψ.assocMatrix = c • φ.assocMatrix := by
    calc ψ.assocMatrix = M * φ.assocMatrix := by
          dsimp only [M]; rw [Matrix.mul_assoc,
            Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hφdet), Matrix.mul_one]
      _ = c • φ.assocMatrix := by rw [hM, Matrix.smul_mul, Matrix.one_mul]
  refine ⟨⟨c, hc, hmat⟩, ?_⟩; ext z
  rw [show ψ = LinearFractionalMap.ofAssocMatrix (c • φ.assocMatrix) by
      rw [← hmat, LinearFractionalMap.ofAssocMatrix_assocMatrix],
    LinearFractionalMap.eval_ofAssocMatrix_smul hc, LinearFractionalMap.ofAssocMatrix_assocMatrix]

/-- Existence and projective uniqueness of a linear fractional map sending $N + 2$ vectors
satisfying `IndepHypVec` to the standard projective frame $(1,\dots,1), e_{N+1}, e_1, \dots,
e_N$. -/
theorem existsUnique_normalizingLFM {N : ℕ} {u : Fin (N + 2) → Fin (N + 1) → ℂ}
    (hu : IndepHypVec u) :
    ∃ φ : LinearFractionalMap N, φ.assocMatrix.det ≠ 0 ∧
      (∀ i, φ.assocMatrix.mulVec (u i) ≠ 0) ∧
      (∀ hm : φ.assocMatrix.mulVec (u 0) ≠ 0,
        Projectivization.mk ℂ (φ.assocMatrix.mulVec (u 0)) hm =
          Projectivization.mk ℂ (fun _ ↦ 1) (fun h ↦ one_ne_zero (congrFun h 0))) ∧
      (∀ hm : φ.assocMatrix.mulVec (u 1) ≠ 0,
        Projectivization.mk ℂ (φ.assocMatrix.mulVec (u 1)) hm =
          Projectivization.mk ℂ (Pi.single (Fin.last N) 1) (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
            (by have hj := congrFun h (Fin.last N); rwa [Pi.single_eq_same] at hj))) ∧
      (∀ (k : Fin N) (hm : φ.assocMatrix.mulVec (u k.succ.succ) ≠ 0),
        Projectivization.mk ℂ (φ.assocMatrix.mulVec (u k.succ.succ)) hm =
          Projectivization.mk ℂ (Pi.single k.castSucc 1) (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
            (by have hj := congrFun h k.castSucc; rwa [Pi.single_eq_same] at hj))) ∧
      ∀ ψ : LinearFractionalMap N, (hψ : ∀ i, ψ.assocMatrix.mulVec (u i) ≠ 0) →
        Projectivization.mk ℂ (ψ.assocMatrix.mulVec (u 0)) (hψ 0) =
          Projectivization.mk ℂ (fun _ ↦ 1) (fun h ↦ one_ne_zero (congrFun h 0)) →
        Projectivization.mk ℂ (ψ.assocMatrix.mulVec (u 1)) (hψ 1) =
          Projectivization.mk ℂ (Pi.single (Fin.last N) 1) (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
            (by have hj := congrFun h (Fin.last N); rwa [Pi.single_eq_same] at hj)) →
        (∀ k : Fin N,
          Projectivization.mk ℂ (ψ.assocMatrix.mulVec (u k.succ.succ)) (hψ k.succ.succ) =
            Projectivization.mk ℂ (Pi.single k.castSucc 1) (fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0)
              (by have hj := congrFun h k.castSucc; rwa [Pi.single_eq_same] at hj))) →
        (∃ c : ℂ, c ≠ 0 ∧ ψ.assocMatrix = c • φ.assocMatrix) ∧ ψ.eval = φ.eval := by
  let φ := normalizingLFM u
  have hdet := normalizingLFM_det_ne_zero hu
  refine ⟨φ, hdet, fun i h0 ↦
      hu.ne_zero i (Matrix.eq_zero_of_mulVec_eq_zero hdet h0),
    fun hm ↦ normalizingLFM_mk_zero hu hm,
    fun hm ↦ normalizingLFM_mk_one hu hm,
    fun k hm ↦ normalizingLFM_mk_add_two hu k hm,
    fun ψ hψ h0 h1 hk ↦ normalizingLFM_unique hu ψ hψ h0 h1 hk⟩

/-! ### $(N+2)$-transitivity on $\mathbb{CP}^N$ and $\mathbb{C}^N$ -/

/-- Unique projective linear fractional map sending an `IndepHypVec` tuple `u` to `v`. -/
theorem existsUnique_proj_map_of_indepHypVec {N : ℕ}
    {u v : Fin (N + 2) → Fin (N + 1) → ℂ} (hu : IndepHypVec u) (hv : IndepHypVec v) :
    ∃ χ : LinearFractionalMap N, χ.assocMatrix.det ≠ 0 ∧
      (∀ i, χ.assocMatrix.mulVec (u i) ≠ 0) ∧
      (∀ i (hm : χ.assocMatrix.mulVec (u i) ≠ 0),
        Projectivization.mk ℂ (χ.assocMatrix.mulVec (u i)) hm =
          Projectivization.mk ℂ (v i) (hv.ne_zero i)) ∧
      ∀ σ : LinearFractionalMap N, (hσ : ∀ i, σ.assocMatrix.mulVec (u i) ≠ 0) →
        (∀ i, Projectivization.mk ℂ (σ.assocMatrix.mulVec (u i)) (hσ i) =
          Projectivization.mk ℂ (v i) (hv.ne_zero i)) →
        (∃ c : ℂ, c ≠ 0 ∧ σ.assocMatrix = c • χ.assocMatrix) ∧ σ.eval = χ.eval := by
  let φ := normalizingLFM u; let ψ := normalizingLFM v
  have hφ := normalizingLFM_det_ne_zero hu; have hψ := normalizingLFM_det_ne_zero hv
  let χ := ψ.inv.comp φ
  have hψinv : ψ.assocMatrix⁻¹.det ≠ 0 := fun h ↦ by
    have h1 := congrArg Matrix.det (Matrix.mul_nonsing_inv ψ.assocMatrix
      (isUnit_iff_ne_zero.mpr hψ))
    rw [Matrix.det_mul, Matrix.det_one, h, mul_zero] at h1; exact zero_ne_one h1
  have hχ : χ.assocMatrix.det ≠ 0 := by
    rw [LinearFractionalMap.assocMatrix_comp, LinearFractionalMap.assocMatrix_inv, Matrix.det_mul]
    exact mul_ne_zero hψinv hφ
  have hχ_nz i : χ.assocMatrix.mulVec (u i) ≠ 0 := fun h0 ↦
    hu.ne_zero i (Matrix.eq_zero_of_mulVec_eq_zero hχ h0)
  have hstd_eq i :
      ∃ a : ℂ, a ≠ 0 ∧ φ.assocMatrix.mulVec (u i) = a • ψ.assocMatrix.mulVec (v i) := by
    induction i using Fin.cases with
    | zero => exact ⟨1, one_ne_zero, by
        rw [normalizingLFM_mulVec_zero hu, normalizingLFM_mulVec_zero hv, one_smul]⟩
    | succ s =>
      obtain ⟨a, ha, hfa⟩ := normalizingLFM_mulVec_succ hu s
      obtain ⟨b, hb, hfb⟩ := normalizingLFM_mulVec_succ hv s
      exact ⟨a * b⁻¹, mul_ne_zero ha (inv_ne_zero hb), by
        rw [hfa, hfb, smul_smul, mul_assoc, inv_mul_cancel₀ hb, mul_one]⟩
  have hχ_map i (hm : χ.assocMatrix.mulVec (u i) ≠ 0) :
      Projectivization.mk ℂ (χ.assocMatrix.mulVec (u i)) hm =
        Projectivization.mk ℂ (v i) (hv.ne_zero i) := by
    obtain ⟨a, ha, heq⟩ := hstd_eq i; refine proj_mk_smul_eq ha ?_
    dsimp only [χ]; rw [LinearFractionalMap.assocMatrix_comp, LinearFractionalMap.assocMatrix_inv,
      ← Matrix.mulVec_mulVec, heq, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hψ), Matrix.one_mulVec]
  refine ⟨χ, hχ, hχ_nz, hχ_map, fun σ hσ hσ_map ↦ ?_⟩
  have hψσ_nz i : (ψ.comp σ).assocMatrix.mulVec (u i) ≠ 0 := fun h0 ↦ hσ i
    (Matrix.eq_zero_of_mulVec_eq_zero hψ (by
      simpa [LinearFractionalMap.assocMatrix_comp, Matrix.mulVec_mulVec] using h0))
  have hψ_nz i : ψ.assocMatrix.mulVec (v i) ≠ 0 := fun h0 ↦
    hv.ne_zero i (Matrix.eq_zero_of_mulVec_eq_zero hψ h0)
  have hψσ_mk i : Projectivization.mk ℂ ((ψ.comp σ).assocMatrix.mulVec (u i)) (hψσ_nz i) =
      Projectivization.mk ℂ (ψ.assocMatrix.mulVec (v i)) (hψ_nz i) := by
    obtain ⟨d, hd⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp (hσ_map i)
    rw [Projectivization.mk_eq_mk_iff]; refine ⟨d, ?_⟩
    rw [LinearFractionalMap.assocMatrix_comp, ← Matrix.mulVec_mulVec, Units.smul_def,
      ← Matrix.mulVec_smul]
    exact congrArg ψ.assocMatrix.mulVec (by simpa [Units.smul_def] using hd)
  obtain ⟨⟨c, hc, hmat⟩, _⟩ := normalizingLFM_unique hu (ψ.comp σ) hψσ_nz
    ((hψσ_mk 0).trans (normalizingLFM_mk_zero hv (hψ_nz 0)))
    ((hψσ_mk 1).trans (normalizingLFM_mk_one hv (hψ_nz 1)))
    (fun k ↦ (hψσ_mk k.succ.succ).trans (normalizingLFM_mk_add_two hv k (hψ_nz k.succ.succ)))
  have hσmat : σ.assocMatrix = c • χ.assocMatrix := by
    have hmul : ψ.assocMatrix * σ.assocMatrix = c • φ.assocMatrix := by
      simpa [LinearFractionalMap.assocMatrix_comp] using hmat
    calc σ.assocMatrix = ψ.assocMatrix⁻¹ * (ψ.assocMatrix * σ.assocMatrix) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hψ),
            Matrix.one_mul]
      _ = c • χ.assocMatrix := by rw [hmul]; simp [χ]
  refine ⟨⟨c, hc, hσmat⟩, ?_⟩; ext z
  rw [show σ = LinearFractionalMap.ofAssocMatrix (c • χ.assocMatrix) by
      rw [← hσmat, LinearFractionalMap.ofAssocMatrix_assocMatrix],
    LinearFractionalMap.eval_ofAssocMatrix_smul hc, LinearFractionalMap.ofAssocMatrix_assocMatrix]

/-- Projective $(N+2)$-transitivity on `ℙ ℂ (Fin (N + 1) → ℂ)` for `IndepHypProj` tuples. -/
theorem existsUnique_proj_map_of_indepHypProj {N : ℕ}
    {p q : Fin (N + 2) → ℙ ℂ (Fin (N + 1) → ℂ)} (hp : IndepHypProj p) (hq : IndepHypProj q) :
    ∃ χ : LinearFractionalMap N, ∃ hχ : χ.assocMatrix.det ≠ 0,
      (∀ i, Matrix.GeneralLinearGroup.mkOfDetNeZero χ.assocMatrix hχ • p i = q i) ∧
      ∀ σ : LinearFractionalMap N, (hσdet : σ.assocMatrix.det ≠ 0) →
        (∀ i, Matrix.GeneralLinearGroup.mkOfDetNeZero σ.assocMatrix hσdet • p i = q i) →
        (∃ c : ℂ, c ≠ 0 ∧ σ.assocMatrix = c • χ.assocMatrix) ∧ σ.eval = χ.eval := by
  rcases hp with ⟨u, hu, hiu, hp_eq⟩; rcases hq with ⟨v, hv, hiv, hq_eq⟩
  obtain ⟨χ, hχ, _, hχ_map, huniq⟩ := existsUnique_proj_map_of_indepHypVec hiu hiv
  refine ⟨χ, hχ, fun i ↦ ?_, fun σ hσdet hσ_map ↦ ?_⟩
  · rw [← hp_eq i, ← hq_eq i, LinearFractionalMap.gl_smul_mk_eq_mk_assocMatrix_mulVec hχ (hu i)]
    exact hχ_map i _
  · refine huniq σ (fun i h0 ↦ hu i (Matrix.eq_zero_of_mulVec_eq_zero hσdet h0)) fun i ↦ ?_
    rw [← LinearFractionalMap.gl_smul_mk_eq_mk_assocMatrix_mulVec hσdet (hu i), hp_eq i, hq_eq i]
    exact hσ_map i

/-- Affine $(N+2)$-transitivity on $\mathbb{C}^N$ for points whose affine lifts satisfy
`IndepHypVec`. -/
theorem existsUnique_lfm_of_indepHypVec {N : ℕ} {z w : Fin (N + 2) → Fin N → ℂ}
    (hz : IndepHypVec (fun i ↦ affineLift (z i)))
    (hw : IndepHypVec (fun i ↦ affineLift (w i))) :
    ∃ χ : LinearFractionalMap N, χ.assocMatrix.det ≠ 0 ∧
      (∀ i, χ.denom (z i) ≠ 0 ∧ χ.eval (z i) = w i) ∧
      ∀ σ : LinearFractionalMap N, (∀ i, σ.denom (z i) ≠ 0 ∧ σ.eval (z i) = w i) →
        (∃ c : ℂ, c ≠ 0 ∧ σ.assocMatrix = c • χ.assocMatrix) ∧ σ.eval = χ.eval := by
  obtain ⟨χ, hχ, hχ_nz, hχ_map, huniq⟩ := existsUnique_proj_map_of_indepHypVec hz hw
  refine ⟨χ, hχ, fun i ↦ χ.denom_ne_zero_and_eval_eq_of_mk_assocMatrix_mulVec
      (by rw [embedAffine_def]) (by simpa [embedAffine_def] using hχ_map i (hχ_nz i)),
    fun σ hσ ↦ ?_⟩
  have hσ_nz i : σ.assocMatrix.mulVec (affineLift (z i)) ≠ 0 :=
    σ.assocMatrix_mulVec_affineLift_ne_zero (hσ i).1
  refine huniq σ hσ_nz fun i ↦ ?_
  simpa [embedAffine_def, (hσ i).2] using (σ.embedAffine_eval (hσ i).1 (hσ_nz i)).symm

/-! ### Identity rigidity, non-$(N+3)$-transitivity, and non-vacuity witness -/

/-- Projective identity rigidity for maps fixing $N + 2$ points satisfying `IndepHypVec`. -/
theorem eq_smul_id_of_fixes_indepHyp {N : ℕ} {u : Fin (N + 2) → Fin (N + 1) → ℂ}
    (hu : IndepHypVec u) (φ : LinearFractionalMap N)
    (hφ : ∀ i, φ.assocMatrix.mulVec (u i) ≠ 0)
    (hfix : ∀ i, Projectivization.mk ℂ (φ.assocMatrix.mulVec (u i)) (hφ i) =
      Projectivization.mk ℂ (u i) (hu.ne_zero i)) :
    (∃ c : ℂ, c ≠ 0 ∧ φ.assocMatrix = c • 1) ∧ ∀ z : Fin N → ℂ, φ.eval z = z := by
  obtain ⟨χ, _, _, _, huniq⟩ := existsUnique_proj_map_of_indepHypVec hu hu
  have hid_nz i : (LinearFractionalMap.id N).assocMatrix.mulVec (u i) ≠ 0 := by
    simpa using hu.ne_zero i
  obtain ⟨⟨c₁, hc₁, hm₁⟩, hev₁⟩ := huniq φ hφ hfix
  obtain ⟨⟨c₂, hc₂, hm₂⟩, hev₂⟩ := huniq (LinearFractionalMap.id N) hid_nz (fun i ↦ by simp)
  have hinv : χ.assocMatrix = c₂⁻¹ • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) := by
    have hm2' : (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) = c₂ • χ.assocMatrix := by
      simpa using hm₂
    rw [hm2', smul_smul, inv_mul_cancel₀ hc₂, one_smul]
  refine ⟨⟨c₁ * c₂⁻¹, mul_ne_zero hc₁ (inv_ne_zero hc₂), by rw [hm₁, hinv, smul_smul]⟩, fun z ↦ ?_⟩
  rw [hev₁.trans hev₂.symm, LinearFractionalMap.eval_id]

/-- Affine identity rigidity for maps fixing $N + 2$ points whose lifts satisfy `IndepHypVec`. -/
theorem eq_smul_id_of_fixes_affine_indepHyp {N : ℕ} {z : Fin (N + 2) → Fin N → ℂ}
    (hz : IndepHypVec (fun i ↦ affineLift (z i))) (φ : LinearFractionalMap N)
    (hfix : ∀ i, φ.denom (z i) ≠ 0 ∧ φ.eval (z i) = z i) :
    (∃ c : ℂ, c ≠ 0 ∧ φ.assocMatrix = c • 1) ∧ ∀ x : Fin N → ℂ, φ.eval x = x := by
  have hφ i : φ.assocMatrix.mulVec (affineLift (z i)) ≠ 0 :=
    φ.assocMatrix_mulVec_affineLift_ne_zero (hfix i).1
  refine eq_smul_id_of_fixes_indepHyp hz φ hφ fun i ↦ ?_
  simpa [embedAffine_def, (hfix i).2] using (φ.embedAffine_eval (hfix i).1 (hφ i)).symm

/-- Projective identity rigidity on `ℙ ℂ (Fin (N + 1) → ℂ)` for invertible linear fractional maps
fixing $N + 2$ points satisfying `IndepHypProj`. -/
theorem eq_smul_id_of_fixes_indepHypProj {N : ℕ} {p : Fin (N + 2) → ℙ ℂ (Fin (N + 1) → ℂ)}
    (hp : IndepHypProj p) (φ : LinearFractionalMap N) (hφdet : φ.assocMatrix.det ≠ 0)
    (hfix : ∀ i, Matrix.GeneralLinearGroup.mkOfDetNeZero φ.assocMatrix hφdet • p i = p i) :
    (∃ c : ℂ, c ≠ 0 ∧ φ.assocMatrix = c • 1) ∧ ∀ z : Fin N → ℂ, φ.eval z = z := by
  rcases hp with ⟨u, hu, hiu, hp_eq⟩
  refine eq_smul_id_of_fixes_indepHyp hiu φ
    (fun i h0 ↦ hu i (Matrix.eq_zero_of_mulVec_eq_zero hφdet h0)) fun i ↦ ?_
  rw [← LinearFractionalMap.gl_smul_mk_eq_mk_assocMatrix_mulVec hφdet (hu i), hp_eq i]
  exact hfix i

private def stdAffineFour (N : ℕ) : Fin (N + 2) → Fin N → ℂ := fun i ↦
  Fin.cases (fun _ ↦ 2) (Fin.cases 0 (fun k ↦ Pi.single k 1)) i

private theorem stdAffineFour_indepHypVec (N : ℕ) :
    IndepHypVec (fun i ↦ affineLift (stdAffineFour N i)) := by
  refine (indepHypVec_iff _).mpr ⟨?_, Fin.cons (1 - 2 * (N : ℂ)) (fun _ ↦ 2), ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]; intro g hg
    have hcoord (k : Fin N) : g k.succ = 0 := by
      have hk := congrFun hg k.castSucc
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ,
        stdAffineFour, Fin.cases_succ, Fin.cases_zero, affineLift_castSucc, Pi.zero_apply,
        mul_zero, zero_add] at hk
      rw [Finset.sum_eq_single k (fun r _ hrk ↦ by simp [Pi.single_eq_of_ne hrk.symm])
        (fun hk' ↦ absurd (Finset.mem_univ k) hk')] at hk; simpa using hk
    have hlast := congrFun hg (Fin.last N)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ,
      affineLift_last, mul_one, hcoord, Finset.sum_const_zero, add_zero] at hlast
    intro j; induction j using Fin.cases with | zero => exact hlast | succ k => exact hcoord k
  · intro j; induction j using Fin.cases with
    | zero =>
      intro h; have hre := congrArg Complex.re h
      simp only [Fin.cons_zero, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero,
        Complex.zero_re] at hre
      exact (by exact_mod_cast (by omega : (1 : ℤ) ≠ 2 * N) : (1 : ℝ) ≠ 2 * N) (sub_eq_zero.mp hre)
    | succ k => simp only [Fin.cons_succ]; norm_num
  · ext a; induction a using Fin.lastCases with
    | last => simp [stdAffineFour]; ring
    | cast r =>
      simp only [stdAffineFour, Fin.cases_zero, affineLift_castSucc, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, Fin.cons_zero, Fin.cases_succ,
        Pi.zero_apply, mul_zero, zero_add, Fin.cons_succ]
      rw [Finset.sum_eq_single r (fun k _ hkr ↦ by simp [Pi.single_eq_of_ne hkr.symm])
        (fun hr ↦ absurd (Finset.mem_univ r) hr)]; simp

/-- Failure of $(N+3)$-transitivity for every $N \ge 1$. -/
theorem not_transitivity_add_three {N : ℕ} (hN : 1 ≤ N) :
    ∃ z w : Fin (N + 3) → Fin N → ℂ, Function.Injective z ∧ Function.Injective w ∧
      IndepHypVec (fun i ↦ affineLift (z i.castSucc)) ∧
      IndepHypVec (fun i ↦ affineLift (w i.castSucc)) ∧
      ¬∃ φ : LinearFractionalMap N, ∀ i, φ.denom (z i) ≠ 0 ∧ φ.eval (z i) = w i := by
  let z : Fin (N + 3) → Fin N → ℂ := Fin.snoc (stdAffineFour N) (fun _ ↦ 3)
  let w : Fin (N + 3) → Fin N → ℂ := Fin.snoc (stdAffineFour N) (fun _ ↦ 4)
  let k₀ : Fin N := ⟨0, hN⟩
  have hval {i : Fin (N + 2)} {c : ℂ} (hi : stdAffineFour N i = (fun _ ↦ c)) :
      c = 2 ∨ c = 0 ∨ c = 1 := by
    induction i using Fin.cases with
    | zero => exact Or.inl (congrFun hi k₀).symm
    | succ i' => induction i' using Fin.cases with
      | zero => exact Or.inr (Or.inl (congrFun hi k₀).symm)
      | succ r =>
        have hr := congrFun hi r; simp [stdAffineFour] at hr; exact Or.inr (Or.inr hr.symm)
  have h1 : stdAffineFour N 1 = 0 := by
    dsimp only [stdAffineFour]
    rw [show (1 : Fin (N + 2)) = Fin.succ 0 from Fin.ext (by simp), Fin.cases_succ, Fin.cases_zero]
  have hstd_inj : Function.Injective (stdAffineFour N) := fun a b hab ↦ by
    have hne0 (b' : Fin (N + 1)) (h : stdAffineFour N 0 = stdAffineFour N b'.succ) : False := by
      induction b' using Fin.cases with
      | zero =>
        have h0 : stdAffineFour N 0 = (fun _ ↦ 2) := by simp [stdAffineFour]
        have hz : (2 : ℂ) = 0 := by
          have := congrFun (h0.symm.trans (h.trans (by simpa using h1))) k₀
          simp at this
        norm_num at hz
      | succ r => exact absurd (congrFun h r) (by simp [stdAffineFour])
    have hne1 (r : Fin N) (h : stdAffineFour N 1 = stdAffineFour N r.succ.succ) : False :=
      absurd (congrFun (h1.symm.trans h) r) (by simp [stdAffineFour])
    induction a using Fin.cases with
    | zero => induction b using Fin.cases with
      | zero => rfl | succ b' => exact absurd hab (hne0 b')
    | succ a' => induction b using Fin.cases with
      | zero => exact absurd hab.symm (hne0 a')
      | succ b' =>
        exact congrArg Fin.succ <| by
          induction a' using Fin.cases with
          | zero => induction b' using Fin.cases with
            | zero => rfl | succ r => exact absurd hab (hne1 r)
          | succ r => induction b' using Fin.cases with
            | zero => exact absurd hab.symm (hne1 r)
            | succ s =>
              by_cases hrs : r = s
              · subst hrs; rfl
              · exact absurd (congrFun hab r) (by simp [stdAffineFour, Pi.single_eq_of_ne hrs])
  have hsnoc_inj (c : ℂ) (hc2 : c ≠ 2) (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
      Function.Injective (Fin.snoc (stdAffineFour N) (fun _ ↦ c)) := fun a b hab ↦ by
    have hne i : stdAffineFour N i ≠ fun _ ↦ c := fun hi ↦ by
      rcases hval hi with rfl | rfl | rfl <;> contradiction
    induction a using Fin.lastCases with
    | last => induction b using Fin.lastCases with
      | last => rfl | cast b' => exact absurd (by simpa using hab.symm) (hne b')
    | cast a' => induction b using Fin.lastCases with
      | last => exact absurd (by simpa using hab) (hne a')
      | cast b' => exact congrArg Fin.castSucc (hstd_inj (by simpa using hab))
  have hz_ind : IndepHypVec (fun i ↦ affineLift (z i.castSucc)) := by
    simpa [z] using stdAffineFour_indepHypVec N
  have hw_ind : IndepHypVec (fun i ↦ affineLift (w i.castSucc)) := by
    simpa [w] using stdAffineFour_indepHypVec N
  refine ⟨z, w, hsnoc_inj 3 (by norm_num) (by norm_num) (by norm_num),
    hsnoc_inj 4 (by norm_num) (by norm_num) (by norm_num), hz_ind, hw_ind, ?_⟩
  rintro ⟨φ, hφ⟩
  obtain ⟨_, hid⟩ := eq_smul_id_of_fixes_affine_indepHyp hz_ind φ
    (fun i ↦ ⟨(hφ i.castSucc).1, (hφ i.castSucc).2.trans (by simp [z, w])⟩)
  have hlast := (hφ (Fin.last (N + 2))).2; rw [hid (z (Fin.last (N + 2)))] at hlast
  have hk0 := congrFun hlast k₀; simp only [z, w, Fin.snoc_last] at hk0; norm_num at hk0

/-- Joint non-vacuity witness in $\mathbb{C}^2$ for `IndepHypVec`, `normalizingLFM`,
invertibility, and affine $4$-transitivity. -/
theorem transitivity_nonvacuous_finTwo :
    let z : Fin 4 → Fin 2 → ℂ := ![![2, 2], ![0, 0], ![1, 0], ![0, 1]]
    let w : Fin 4 → Fin 2 → ℂ := fun i ↦ examplePhi.eval (z i)
    IndepHypVec (fun i ↦ affineLift (z i)) ∧ IndepHypVec (fun i ↦ affineLift (w i)) ∧
      (normalizingLFM (fun i ↦ affineLift (z i))).assocMatrix.det ≠ 0 ∧
      (∀ i, examplePhi.denom (z i) ≠ 0 ∧ examplePhi.eval (z i) = w i) := by
  intro z w
  have hz_eq : z = stdAffineFour 2 := by
    ext i j; fin_cases i
    · fin_cases j <;> simp [z, stdAffineFour]
    · change z 1 j = stdAffineFour 2 (0 : Fin 3).succ j
      simp only [stdAffineFour, Fin.cases_succ, Fin.cases_zero]; fin_cases j <;> simp [z]
    · change z 2 j = stdAffineFour 2 (0 : Fin 2).succ.succ j
      simp only [stdAffineFour, Fin.cases_succ]; fin_cases j <;> simp [z]
    · change z 3 j = stdAffineFour 2 (1 : Fin 2).succ.succ j
      simp only [stdAffineFour, Fin.cases_succ]; fin_cases j <;> simp [z]
  have hz : IndepHypVec (fun i ↦ affineLift (z i)) := by
    rw [hz_eq]; exact stdAffineFour_indepHypVec 2
  have hden : ∀ i : Fin 4, examplePhi.denom (z i) ≠ 0 := fun i ↦ by
    fin_cases i <;> simp [z] <;> norm_num
  have hw : IndepHypVec (fun i ↦ affineLift (w i)) := by
    have hsm := (hz.mulVec examplePhi_assocMatrix_det_ne_zero).smul fun i ↦ inv_ne_zero (hden i)
    have heq : (fun i ↦ (examplePhi.denom (z i))⁻¹ • examplePhi.assocMatrix.mulVec
        (affineLift (z i))) = fun i ↦ affineLift (w i) := by
      ext i a
      rw [Pi.smul_apply, smul_eq_mul, examplePhi.assocMatrix_mulVec_affineLift_eq_smul (hden i),
        Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (hden i)]
    rwa [heq] at hsm
  exact ⟨hz, hw, normalizingLFM_det_ne_zero hz, fun i ↦ ⟨hden i, rfl⟩⟩

end Papers.arxiv_2106_10570
