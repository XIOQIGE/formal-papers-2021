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
public import Papers.arxiv_2106_10570.MobiusBackground

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Generalized Cross Ratios in Several Complex Variables

Formalization of the determinant bracket, omitted-pair brackets, generalized cross ratio and
$N$-tuple in $\mathbb{CP}^N$, $\mathbb{CP}^2$ specializations, Klein $V_4$ symmetries, dimension
reduction, representative invariance, and matrix invariance from Section 4 of Michael R. Pilla,
*A Generalized Cross Ratio* (`arXiv:2106.10570`).

## Main declarations

- `Papers.arxiv_2106_10570.projBracket`: $(N+1)\times(N+1)$ bracket and Lemma 1
  (`projBracket_mulVec`).
- `Papers.arxiv_2106_10570.omitTwo`, `Papers.arxiv_2106_10570.omitPairBracket`:
  order-preserving index omission and omitted-pair bracket $[u^i, u^j]_N^c$.
- `Papers.arxiv_2106_10570.crossRatioTwo`, `Papers.arxiv_2106_10570.crossRatioPair`:
  $\mathbb{CP}^2$ cross ratio (Def 3) and pair (Def 4), $\mathbb{CP}^1$ reduction, explicit
  $\mathbb{C}^2$ formula, and Klein $V_4$ symmetries.
- `Papers.arxiv_2106_10570.crossRatio`, `Papers.arxiv_2106_10570.crossRatioTuple`:
  generalized cross ratio (Def 5) and $N$-tuple (Def 6), Theorems 1–3, and
  `errata_thm1_literal_counterexample`.

## Source correspondence (`main.tex`, §4, L242–560)

- L248–253: `projBracket`; Defs 3–6 (L259–400): `crossRatioTwo`, `crossRatioPair`, `crossRatio`,
  `omitTwo`, `omitPairBracket`, `crossRatioTuple`; L266–356: `crossRatioTwo_eq_*_of_infty`,
  `crossRatioTwo_swap_*`, `crossRatioTwo_perm_invariant_iff`, `crossRatioTwo_affineLift`.
- Thm 1 (L406–490): `crossRatio_dim_reduction`, `errata_thm1_literal_counterexample`;
  Thm 2 (L494–509): `crossRatio*_smul`; Lem 1 & Thm 3 (L513–559): `projBracket_mulVec`,
  `crossRatio*_mulVec`, `crossRatio*_assocMatrix_mulVec`.

## Formalization Notes

In `main.tex` (L407, Theorem 1), $z^i_j = u^i_j / u^{N+1}_j$ swaps superscript $i$ and subscript
$N+1$; lines 436–441 show the intended formula is $z^i_j = u^i_j / u^i_{N+1}$.
`crossRatio_dim_reduction` proves the repair and `errata_thm1_literal_counterexample` refutes L407
at $N = 2$.

All theorems use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_10570

open scoped Matrix

/-! ### Multidimensional determinant bracket and Lemma 1 -/

/-- Determinant bracket $[u^1, \dots, u^{N+1}]$ whose $j$-th column is $u^j$. -/
def projBracket {N : ℕ} (u : Fin (N + 1) → Fin (N + 1) → ℂ) : ℂ :=
  (Matrix.of fun i j ↦ u j i).det

/-- Explicit defining formula for `projBracket`. -/
theorem projBracket_def {N : ℕ} (u : Fin (N + 1) → Fin (N + 1) → ℂ) :
    projBracket u = (Matrix.of fun i j ↦ u j i).det := by rfl

/-- When $N = 1$, `projBracket` reduces to `bracket2`. -/
@[simp, grind =]
theorem projBracket_finTwo (u₁ u₂ : Fin 2 → ℂ) : projBracket ![u₁, u₂] = bracket2 u₁ u₂ := by
  rw [projBracket_def, Matrix.det_fin_two, bracket2_def]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Scaling every column $u^j$ by $c_j$ multiplies `projBracket u` by $\prod_j c_j$. -/
theorem projBracket_smul {N : ℕ} (c : Fin (N + 1) → ℂ) (u : Fin (N + 1) → Fin (N + 1) → ℂ) :
    projBracket (fun j ↦ c j • u j) = (∏ j : Fin (N + 1), c j) * projBracket u := by
  rw [projBracket_def, projBracket_def]
  simpa [Pi.smul_apply, smul_eq_mul] using Matrix.det_mul_row c (Matrix.of fun i j ↦ u j i)

/-- Scaling the $k$-th column of `projBracket` by `c` scales the bracket by `c`. -/
theorem projBracket_smul_col {N : ℕ} (u : Fin (N + 1) → Fin (N + 1) → ℂ)
    (k : Fin (N + 1)) (c : ℂ) :
    projBracket (Function.update u k (c • u k)) = c * projBracket u := by
  rw [show Function.update u k (c • u k) = fun j ↦ (if j = k then c else 1) • u j by
    ext j i; by_cases hj : j = k <;> simp [hj], projBracket_smul]; simp

/-- If two distinct indices $k \neq m$ carry the same column vector, `projBracket` vanishes. -/
theorem projBracket_eq_zero_of_ne {N : ℕ} {u : Fin (N + 1) → Fin (N + 1) → ℂ}
    {k m : Fin (N + 1)} (hkm : k ≠ m) (hu : u k = u m) : projBracket u = 0 := by
  rw [projBracket_def]; exact Matrix.det_zero_of_column_eq hkm fun i ↦ congrFun hu i

/-- `projBracket u` is nonzero iff the columns `u` are linearly independent over $\mathbb{C}$. -/
theorem projBracket_ne_zero_iff_linearIndependent {N : ℕ} (u : Fin (N + 1) → Fin (N + 1) → ℂ) :
    projBracket u ≠ 0 ↔ LinearIndependent ℂ u := by
  let M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := Matrix.of fun i j ↦ u j i
  rw [projBracket_def]; change M.det ≠ 0 ↔ LinearIndependent ℂ u
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_col_iff_isUnit, show M.col = u by ext j i; rfl]

/-- Swapping two distinct columns negates `projBracket`. -/
theorem projBracket_comp_swap {N : ℕ} (u : Fin (N + 1) → Fin (N + 1) → ℂ)
    {k m : Fin (N + 1)} (hkm : k ≠ m) : projBracket (u ∘ Equiv.swap k m) = -projBracket u := by
  rw [projBracket_def, projBracket_def, show (Matrix.of fun i j ↦ (u ∘ Equiv.swap k m) j i) =
    (Matrix.of fun i j ↦ u j i).submatrix id (Equiv.swap k m) by ext i j; rfl,
    ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
    Equiv.Perm.sign_swap hkm, Matrix.det_transpose]; simp

/-- Left multiplication of every column by $A$ multiplies `projBracket` by $\det A$. -/
theorem projBracket_mulVec {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (v : Fin (N + 1) → Fin (N + 1) → ℂ) :
    projBracket (fun j ↦ A.mulVec (v j)) = A.det * projBracket v := by
  rw [projBracket_def, projBracket_def]
  let V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := Matrix.of fun i j ↦ v j i
  rw [show (Matrix.of fun i j ↦ A.mulVec (v j) i) = A * V by
    ext i j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, V], Matrix.det_mul]

/-- When $\det A \neq 0$, left multiplication by $A$ preserves nonvanishing of `projBracket`. -/
theorem projBracket_mulVec_ne_zero_iff {N : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hA : A.det ≠ 0) (v : Fin (N + 1) → Fin (N + 1) → ℂ) :
    projBracket (fun j ↦ A.mulVec (v j)) ≠ 0 ↔ projBracket v ≠ 0 := by
  rw [projBracket_mulVec, mul_ne_zero_iff, and_iff_right hA]

/-! ### Index omission `omitTwo` and omitted-pair bracket `[u^i, u^j]_N^c` -/

/-- Order-preserving embedding `Fin M → Fin (M + 2)` omitting two indices `i < j`. -/
def omitTwo {M : ℕ} (i j : Fin (M + 2)) (hij : i < j) : Fin M → Fin (M + 2) :=
  fun m ↦ i.succAbove ((j.pred (Fin.ne_zero_of_lt hij)).succAbove m)

/-- Explicit defining formula for `omitTwo`. -/
theorem omitTwo_def {M : ℕ} (i j : Fin (M + 2)) (hij : i < j) :
    omitTwo i j hij = fun m ↦ i.succAbove ((j.pred (Fin.ne_zero_of_lt hij)).succAbove m) := by rfl

@[simp, grind =]
theorem omitTwo_apply {M : ℕ} (i j : Fin (M + 2)) (hij : i < j) (m : Fin M) :
    omitTwo i j hij m = i.succAbove ((j.pred (Fin.ne_zero_of_lt hij)).succAbove m) := by
  rw [omitTwo_def]

theorem omitTwo_strictMono {M : ℕ} {i j : Fin (M + 2)} (hij : i < j) :
    StrictMono (omitTwo i j hij) := by
  rw [omitTwo_def]; exact (Fin.strictMono_succAbove i).comp (Fin.strictMono_succAbove _)

theorem omitTwo_injective {M : ℕ} {i j : Fin (M + 2)} (hij : i < j) :
    Function.Injective (omitTwo i j hij) := (omitTwo_strictMono hij).injective

theorem omitTwo_ne_left {M : ℕ} {i j : Fin (M + 2)} (hij : i < j) (m : Fin M) :
    omitTwo i j hij m ≠ i := by rw [omitTwo_apply]; exact Fin.succAbove_ne i _

theorem omitTwo_ne_right {M : ℕ} {i j : Fin (M + 2)} (hij : i < j) (m : Fin M) :
    omitTwo i j hij m ≠ j := by
  rw [omitTwo_apply]
  exact fun h ↦ Fin.succAbove_ne _ m
    (Fin.succAbove_right_injective (h.trans (Fin.succAbove_pred_of_lt i j hij).symm))

theorem mem_range_omitTwo_iff {M : ℕ} {i j : Fin (M + 2)} (hij : i < j) (k : Fin (M + 2)) :
    k ∈ Set.range (omitTwo i j hij) ↔ k ≠ i ∧ k ≠ j := by
  refine ⟨fun ⟨m, hm⟩ ↦ hm ▸ ⟨omitTwo_ne_left hij m, omitTwo_ne_right hij m⟩, ?_⟩
  rintro ⟨hki, hkj⟩; obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hki
  obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq (show x ≠ j.pred (Fin.ne_zero_of_lt hij) from
    fun h ↦ hkj (by rw [← hx, h]; exact Fin.succAbove_pred_of_lt i j hij))
  exact ⟨m, by rw [omitTwo_apply, hm, hx]⟩

/-- Exact coordinate value of `omitTwo i j hij m` as a natural number. -/
theorem omitTwo_val {M : ℕ} {i j : Fin (M + 2)} (hij : i < j) (m : Fin M) :
    (omitTwo i j hij m : ℕ) = if (m : ℕ) < (i : ℕ) then (m : ℕ)
      else if (m : ℕ) + 1 < (j : ℕ) then (m : ℕ) + 1 else (m : ℕ) + 2 := by
  have hsa : ∀ {n} (p : Fin (n + 1)) (x : Fin n),
      (p.succAbove x : ℕ) = if (x : ℕ) < (p : ℕ) then (x : ℕ) else (x : ℕ) + 1 := fun p x ↦ by
    split_ifs with h
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr h), Fin.val_castSucc]
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (not_lt.mp h)), Fin.val_succ]
  rw [omitTwo_apply, hsa, hsa]
  have hj' : (j.pred (Fin.ne_zero_of_lt hij) : ℕ) + 1 = j := by simp only [Fin.val_pred]; omega
  have hij' : (i : ℕ) < j := hij
  split_ifs <;> omega

private theorem omitTwo_castSucc_castSucc {K : ℕ} {i' j' : Fin (K + 2)} (hij' : i' < j')
    (m : Fin K) :
    omitTwo i'.castSucc j'.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij') m.castSucc =
      (omitTwo i' j' hij' m).castSucc := by ext; simp only [omitTwo_val, Fin.val_castSucc]

private theorem omitTwo_castSucc_last {K : ℕ} {i' j' : Fin (K + 2)} (hij' : i' < j') :
    omitTwo i'.castSucc j'.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij') (Fin.last K) =
      Fin.last (K + 2) := by
  ext; rw [omitTwo_val]
  have h1 : (i' : ℕ) < (j' : ℕ) := hij'; have h2 : (j' : ℕ) ≤ K + 1 := Nat.le_of_lt_succ j'.isLt
  simp [show ¬(K < (i' : ℕ)) by omega, show ¬(K + 1 < (j' : ℕ)) by omega]

private theorem prod_omitTwo {M : ℕ} (c : Fin (M + 2) → ℂ) {i j : Fin (M + 2)} (hij : i < j) :
    c i * c j * ∏ m : Fin M, c (omitTwo i j hij m) = ∏ r : Fin (M + 2), c r := by
  rw [Fin.prod_univ_succAbove c i, Fin.prod_univ_succAbove (fun x ↦ c (i.succAbove x))
    (j.pred (Fin.ne_zero_of_lt hij)), Fin.succAbove_pred_of_lt i j hij]
  simp only [omitTwo_apply]; ring

private theorem prod_omitTwo_pair_eq {M : ℕ} {c : Fin (M + 2) → ℂ} (hc : ∀ r, c r ≠ 0)
    {i₁ j₁ i₂ j₂ i₃ j₃ i₄ j₄ : Fin (M + 2)} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) (h₃ : i₃ < j₃)
    (h₄ : i₄ < j₄) (heq : c i₁ * c j₁ * (c i₂ * c j₂) = c i₃ * c j₃ * (c i₄ * c j₄)) :
    (∏ m : Fin M, c (omitTwo i₁ j₁ h₁ m)) * (∏ m : Fin M, c (omitTwo i₂ j₂ h₂ m)) =
      (∏ m : Fin M, c (omitTwo i₃ j₃ h₃ m)) * (∏ m : Fin M, c (omitTwo i₄ j₄ h₄ m)) := by
  refine mul_right_cancel₀
    (mul_ne_zero (mul_ne_zero (hc i₁) (hc j₁)) (mul_ne_zero (hc i₂) (hc j₂))) ?_
  calc (∏ m, c (omitTwo i₁ j₁ h₁ m)) * (∏ m, c (omitTwo i₂ j₂ h₂ m)) *
      (c i₁ * c j₁ * (c i₂ * c j₂))
    _ = (c i₁ * c j₁ * ∏ m, c (omitTwo i₁ j₁ h₁ m)) *
        (c i₂ * c j₂ * ∏ m, c (omitTwo i₂ j₂ h₂ m)) := by ring
    _ = (c i₃ * c j₃ * ∏ m, c (omitTwo i₃ j₃ h₃ m)) *
        (c i₄ * c j₄ * ∏ m, c (omitTwo i₄ j₄ h₄ m)) := by
      rw [prod_omitTwo, prod_omitTwo, prod_omitTwo, prod_omitTwo]
    _ = _ := by rw [heq]; ring

private theorem mul_div_mul_factor {d a₁ a₂ b₁ b₂ : ℂ} (hd : d ≠ 0) :
    (d * a₁ * (d * a₂)) / (d * b₁ * (d * b₂)) = (a₁ * a₂) / (b₁ * b₂) := by
  rw [show d * a₁ * (d * a₂) = (d * d) * (a₁ * a₂) by ring,
    show d * b₁ * (d * b₂) = (d * d) * (b₁ * b₂) by ring,
    mul_div_mul_left _ _ (mul_ne_zero hd hd)]

private theorem prod_div_prod_cancel {p₁ p₂ q₁ q₂ a₁ a₂ b₁ b₂ : ℂ}
    (hp : p₁ * p₂ = q₁ * q₂) (hq : q₁ * q₂ ≠ 0) :
    ((p₁ * a₁) * (p₂ * a₂)) / ((q₁ * b₁) * (q₂ * b₂)) = (a₁ * a₂) / (b₁ * b₂) := by
  rw [show (p₁ * a₁) * (p₂ * a₂) = (p₁ * p₂) * (a₁ * a₂) by ring,
    show (q₁ * b₁) * (q₂ * b₂) = (q₁ * q₂) * (b₁ * b₂) by ring, hp, mul_div_mul_left _ _ hq]

/-- Omitted-pair determinant bracket $[u^i, u^j]_N^c$ omitting columns $i$ and $j$. -/
def omitPairBracket {N : ℕ} (u : Fin (N + 3) → Fin (N + 1) → ℂ)
    (i j : Fin (N + 3)) (hij : i < j) : ℂ := projBracket (u ∘ omitTwo i j hij)

/-- Explicit defining formula for `omitPairBracket`. -/
theorem omitPairBracket_def {N : ℕ} (u : Fin (N + 3) → Fin (N + 1) → ℂ)
    (i j : Fin (N + 3)) (hij : i < j) :
    omitPairBracket u i j hij = projBracket (u ∘ omitTwo i j hij) := by rfl

/-- Rescaling each vector $u^k$ by $c_k$ scales `omitPairBracket u i j` by $\prod_m c_m$. -/
theorem omitPairBracket_smul {N : ℕ} (c : Fin (N + 3) → ℂ)
    (u : Fin (N + 3) → Fin (N + 1) → ℂ) (i j : Fin (N + 3)) (hij : i < j) :
    omitPairBracket (fun k ↦ c k • u k) i j hij =
      (∏ m : Fin (N + 1), c (omitTwo i j hij m)) * omitPairBracket u i j hij := by
  rw [omitPairBracket_def, omitPairBracket_def]
  exact projBracket_smul (c ∘ omitTwo i j hij) (u ∘ omitTwo i j hij)

/-- Left multiplication by $A$ scales `omitPairBracket` by $\det A$. -/
theorem omitPairBracket_mulVec {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (u : Fin (N + 3) → Fin (N + 1) → ℂ) (i j : Fin (N + 3)) (hij : i < j) :
    omitPairBracket (fun k ↦ A.mulVec (u k)) i j hij = A.det * omitPairBracket u i j hij := by
  rw [omitPairBracket_def, omitPairBracket_def]; exact projBracket_mulVec A (u ∘ omitTwo i j hij)

/-- If two distinct vectors outside $\{i, j\}$ coincide, `omitPairBracket u i j` vanishes. -/
theorem omitPairBracket_eq_zero_of_eq {N : ℕ} {u : Fin (N + 3) → Fin (N + 1) → ℂ}
    {i j k m : Fin (N + 3)} (hij : i < j) (hkm : k ≠ m) (hki : k ≠ i) (hkj : k ≠ j)
    (hmi : m ≠ i) (hmj : m ≠ j) (hukm : u k = u m) : omitPairBracket u i j hij = 0 := by
  rw [omitPairBracket_def]
  obtain ⟨k', hk'⟩ := (mem_range_omitTwo_iff hij k).mpr ⟨hki, hkj⟩
  obtain ⟨m', hm'⟩ := (mem_range_omitTwo_iff hij m).mpr ⟨hmi, hmj⟩
  refine projBracket_eq_zero_of_ne (fun h ↦ hkm (hk'.symm.trans (congrArg _ h |>.trans hm'))) ?_
  rw [Function.comp_apply, Function.comp_apply, hk', hm', hukm]

/-! ### Generalized cross ratios, pairs, and $N$-tuples -/

/-- The generalized cross ratio of five points in $\mathbb{CP}^2$. -/
def crossRatioTwo (u₁ u₂ u₃ u₄ u₅ : Fin 3 → ℂ) : ℂ :=
  (projBracket ![u₁, u₃, u₅] * projBracket ![u₂, u₄, u₅]) /
    (projBracket ![u₁, u₄, u₅] * projBracket ![u₂, u₃, u₅])

/-- Explicit defining formula for `crossRatioTwo`. -/
theorem crossRatioTwo_def (u₁ u₂ u₃ u₄ u₅ : Fin 3 → ℂ) :
    crossRatioTwo u₁ u₂ u₃ u₄ u₅ =
      (projBracket ![u₁, u₃, u₅] * projBracket ![u₂, u₄, u₅]) /
        (projBracket ![u₁, u₄, u₅] * projBracket ![u₂, u₃, u₅]) := by rfl

/-- The cross-ratio pair of five points in $\mathbb{CP}^2$. -/
def crossRatioPair (u₁ u₂ u₃ u₄ u₅ : Fin 3 → ℂ) : ℂ × ℂ :=
  ((projBracket ![u₁, u₃, u₅] * projBracket ![u₂, u₄, u₅]) /
      (projBracket ![u₁, u₄, u₅] * projBracket ![u₂, u₃, u₅]),
    (projBracket ![u₁, u₃, u₄] * projBracket ![u₂, u₄, u₅]) /
      (projBracket ![u₁, u₄, u₅] * projBracket ![u₂, u₃, u₄]))

/-- Explicit defining formula for `crossRatioPair`. -/
theorem crossRatioPair_def (u₁ u₂ u₃ u₄ u₅ : Fin 3 → ℂ) :
    crossRatioPair u₁ u₂ u₃ u₄ u₅ =
      ((projBracket ![u₁, u₃, u₅] * projBracket ![u₂, u₄, u₅]) /
          (projBracket ![u₁, u₄, u₅] * projBracket ![u₂, u₃, u₅]),
        (projBracket ![u₁, u₃, u₄] * projBracket ![u₂, u₄, u₅]) /
          (projBracket ![u₁, u₄, u₅] * projBracket ![u₂, u₃, u₄])) := by rfl

@[simp, grind =]
theorem crossRatioPair_fst (u₁ u₂ u₃ u₄ u₅ : Fin 3 → ℂ) :
    (crossRatioPair u₁ u₂ u₃ u₄ u₅).1 = crossRatioTwo u₁ u₂ u₃ u₄ u₅ := by
  rw [crossRatioPair_def, crossRatioTwo_def]

/-- The generalized cross ratio of $N + 3$ points in $\mathbb{CP}^N$. -/
def crossRatio {N : ℕ} (hN : 1 ≤ N) (u : Fin (N + 3) → Fin (N + 1) → ℂ) : ℂ :=
  (omitPairBracket u ⟨1, by omega⟩ ⟨3, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
      omitPairBracket u ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) /
    (omitPairBracket u ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
      omitPairBracket u ⟨0, by omega⟩ ⟨3, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))

/-- Explicit defining formula for `crossRatio`. -/
theorem crossRatio_def {N : ℕ} (hN : 1 ≤ N) (u : Fin (N + 3) → Fin (N + 1) → ℂ) :
    crossRatio hN u =
      (omitPairBracket u ⟨1, by omega⟩ ⟨3, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
          omitPairBracket u ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) /
        (omitPairBracket u ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
          omitPairBracket u ⟨0, by omega⟩ ⟨3, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) := by rfl

/-- The cross-ratio $N$-tuple of $N + 3$ points in $\mathbb{CP}^N$. -/
def crossRatioTuple {N : ℕ} (u : Fin (N + 3) → Fin (N + 1) → ℂ) : Fin N → ℂ := fun k ↦
  (omitPairBracket u ⟨1, by omega⟩ ⟨(k : ℕ) + 3, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
      omitPairBracket u ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) /
    (omitPairBracket u ⟨0, by omega⟩ ⟨(k : ℕ) + 3, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
      omitPairBracket u ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))

/-- Explicit defining formula for `crossRatioTuple`. -/
theorem crossRatioTuple_def {N : ℕ} (u : Fin (N + 3) → Fin (N + 1) → ℂ) :
    crossRatioTuple u = fun k : Fin N ↦
      (omitPairBracket u ⟨1, by omega⟩ ⟨(k : ℕ) + 3, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
          omitPairBracket u ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) /
        (omitPairBracket u ⟨0, by omega⟩ ⟨(k : ℕ) + 3, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
          omitPairBracket u ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) := by rfl

@[simp, grind =]
theorem crossRatioTuple_apply {N : ℕ} (u : Fin (N + 3) → Fin (N + 1) → ℂ) (k : Fin N) :
    crossRatioTuple u k =
      (omitPairBracket u ⟨1, by omega⟩ ⟨(k : ℕ) + 3, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
          omitPairBracket u ⟨0, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) /
        (omitPairBracket u ⟨0, by omega⟩ ⟨(k : ℕ) + 3, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)) *
          omitPairBracket u ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))) := by
  rw [crossRatioTuple_def]

/-- The $0$-th entry of `crossRatioTuple` equals `crossRatio`. -/
theorem crossRatioTuple_zero {N : ℕ} (hN : 1 ≤ N) (u : Fin (N + 3) → Fin (N + 1) → ℂ) :
    crossRatioTuple u ⟨0, hN⟩ = crossRatio hN u := by
  rw [crossRatioTuple_apply, crossRatio_def]; simp only [zero_add]
  rw [mul_comm (omitPairBracket u ⟨0, _⟩ ⟨3, _⟩ _)]

private theorem omitPairBracket_finFive_eq (u : Fin 5 → Fin 3 → ℂ)
    {i j : Fin 5} (a b c : Fin 5) (hij : i < j := by decide)
    (h0 : omitTwo i j hij 0 = a := by decide) (h1 : omitTwo i j hij 1 = b := by decide)
    (h2 : omitTwo i j hij 2 = c := by decide) :
    omitPairBracket u i j hij = projBracket ![u a, u b, u c] := by
  rw [omitPairBracket_def]; congr 1; ext k x
  fin_cases k <;> [exact congrFun (congrArg u h0) x; exact congrFun (congrArg u h1) x;
    exact congrFun (congrArg u h2) x]

private theorem omitPairBracket_finFour_eq (u : Fin 4 → Fin 2 → ℂ)
    {i j : Fin 4} (a b : Fin 4) (hij : i < j := by decide)
    (h0 : omitTwo i j hij 0 = a := by decide) (h1 : omitTwo i j hij 1 = b := by decide) :
    omitPairBracket u i j hij = bracket2 (u a) (u b) := by
  rw [omitPairBracket_def, ← projBracket_finTwo]; congr 1; ext k x
  fin_cases k <;> [exact congrFun (congrArg u h0) x; exact congrFun (congrArg u h1) x]

/-- For $N = 2$, `crossRatioTwo` coincides with `crossRatio`. -/
theorem crossRatioTwo_eq_crossRatio (u₁ u₂ u₃ u₄ u₅ : Fin 3 → ℂ) :
    crossRatioTwo u₁ u₂ u₃ u₄ u₅ = crossRatio (by decide : 1 ≤ 2) ![u₁, u₂, u₃, u₄, u₅] := by
  let u := ![u₁, u₂, u₃, u₄, u₅]; rw [crossRatioTwo_def, crossRatio_def]
  change _ = (omitPairBracket u 1 3 _ * omitPairBracket u 0 2 _) /
    (omitPairBracket u 1 2 _ * omitPairBracket u 0 3 _)
  rw [omitPairBracket_finFive_eq u 0 2 4 (i := 1) (j := 3), omitPairBracket_finFive_eq u 1 3 4
    (i := 0) (j := 2), omitPairBracket_finFive_eq u 0 3 4 (i := 1) (j := 2),
    omitPairBracket_finFive_eq u 1 2 4 (i := 0) (j := 3)]; rfl

/-- For $N = 2$, `crossRatioPair` coincides with the two entries of `crossRatioTuple`. -/
theorem crossRatioPair_eq_crossRatioTuple (u₁ u₂ u₃ u₄ u₅ : Fin 3 → ℂ) :
    crossRatioPair u₁ u₂ u₃ u₄ u₅ =
      (crossRatioTuple ![u₁, u₂, u₃, u₄, u₅] 0, crossRatioTuple ![u₁, u₂, u₃, u₄, u₅] 1) := by
  let u := ![u₁, u₂, u₃, u₄, u₅]; ext
  · rw [crossRatioPair_fst, crossRatioTwo_eq_crossRatio, ← crossRatioTuple_zero]; rfl
  · rw [crossRatioPair_def, crossRatioTuple_apply]
    change _ = (omitPairBracket u 1 4 _ * omitPairBracket u 0 2 _) /
      (omitPairBracket u 0 4 _ * omitPairBracket u 1 2 _)
    rw [omitPairBracket_finFive_eq u 0 2 3 (i := 1) (j := 4), omitPairBracket_finFive_eq u 1 3 4
      (i := 0) (j := 2), omitPairBracket_finFive_eq u 1 2 3 (i := 0) (j := 4),
      omitPairBracket_finFive_eq u 0 3 4 (i := 1) (j := 2)]
    dsimp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_comm (projBracket ![u₁, u₄, u₅])]

/-- For $N = 1$, `crossRatio` coincides with `crossRatioProj1D`. -/
theorem crossRatio_one_eq_crossRatioProj1D (u : Fin 4 → Fin 2 → ℂ) :
    crossRatio (le_refl 1) u = crossRatioProj1D (u 0) (u 1) (u 2) (u 3) := by
  rw [crossRatio_def, crossRatioProj1D_def]
  change (omitPairBracket u 1 3 _ * omitPairBracket u 0 2 _) /
    (omitPairBracket u 1 2 _ * omitPairBracket u 0 3 _) = _
  rw [omitPairBracket_finFour_eq u 0 2 (i := 1) (j := 3), omitPairBracket_finFour_eq u 1 3
    (i := 0) (j := 2), omitPairBracket_finFour_eq u 0 3 (i := 1) (j := 2),
    omitPairBracket_finFour_eq u 1 2 (i := 0) (j := 3)]

/-! ### $\mathbb{CP}^2$ reduction, Klein $V_4$ symmetries, and explicit $\mathbb{C}^2$ formula -/

private theorem affineLift_finTwo_val (a : Fin 2 → ℂ) :
    affineLift a 0 = a 0 ∧ affineLift a 1 = a 1 ∧ affineLift a 2 = 1 :=
  ⟨affineLift_castSucc a 0, affineLift_castSucc a 1, affineLift_last a⟩

private theorem projBracket_affineLift_infty (a b : Fin 2 → ℂ) :
    projBracket ![affineLift a, affineLift b, ![0, 1, 0]] = -(a 0 - b 0) := by
  rw [projBracket_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    (affineLift_finTwo_val a).1, (affineLift_finTwo_val a).2.1, (affineLift_finTwo_val a).2.2,
    (affineLift_finTwo_val b).1, (affineLift_finTwo_val b).2.1, (affineLift_finTwo_val b).2.2]
  ring

/-- When $u^5 = (0, 1, 0)$ and $u^1, \dots, u^4$ are affine lifts `affineLift zᵢ`, `crossRatioTwo`
reduces to the 1D affine cross-ratio formula. -/
theorem crossRatioTwo_eq_affine_of_infty (z₁ z₂ z₃ z₄ : Fin 2 → ℂ) :
    crossRatioTwo (affineLift z₁) (affineLift z₂) (affineLift z₃) (affineLift z₄) ![0, 1, 0] =
      ((z₁ 0 - z₃ 0) * (z₂ 0 - z₄ 0)) / ((z₁ 0 - z₄ 0) * (z₂ 0 - z₃ 0)) := by
  rw [crossRatioTwo_def, projBracket_affineLift_infty, projBracket_affineLift_infty,
    projBracket_affineLift_infty, projBracket_affineLift_infty]; ring

/-- Coercion of $\mathbb{CP}^2$ reduction at $(0, 1, 0)$ to `OnePoint ℂ` is `crossRatio1D`. -/
theorem crossRatioTwo_eq_crossRatio1D_of_infty {z₁ z₂ z₃ z₄ : Fin 2 → ℂ} (h₂₃ : z₂ 0 ≠ z₃ 0)
    (h₃₄ : z₃ 0 ≠ z₄ 0) (h₂₄ : z₂ 0 ≠ z₄ 0) (h₁₄ : z₁ 0 ≠ z₄ 0) :
    (crossRatioTwo (affineLift z₁) (affineLift z₂) (affineLift z₃) (affineLift z₄)
        ![0, 1, 0] : OnePoint ℂ) = crossRatio1D (z₁ 0 : OnePoint ℂ) (z₂ 0) (z₃ 0) (z₄ 0) := by
  rw [crossRatioTwo_eq_affine_of_infty, crossRatio1D_coe h₂₃ h₃₄ h₂₄ h₁₄]

/-- Klein $V_4$ symmetry $(u^1, u^2, u^3, u^4, u^5) \mapsto (u^2, u^1, u^4, u^3, u^5)$. -/
theorem crossRatioTwo_swap_12_34 (u₁ u₂ u₃ u₄ u₅ : Fin 3 → ℂ) :
    crossRatioTwo u₂ u₁ u₄ u₃ u₅ = crossRatioTwo u₁ u₂ u₃ u₄ u₅ := by
  rw [crossRatioTwo_def, crossRatioTwo_def,
    mul_comm (projBracket ![u₂, u₄, u₅]), mul_comm (projBracket ![u₂, u₃, u₅])]

private theorem projBracket_finThree_swap01 (a b c : Fin 3 → ℂ) :
    projBracket ![a, b, c] = -projBracket ![b, a, c] := by
  rw [show ![a, b, c] = ![b, a, c] ∘ Equiv.swap 0 1 by ext i; fin_cases i <;> rfl,
    projBracket_comp_swap _ (by decide)]

/-- Klein $V_4$ symmetry $(u^1, u^2, u^3, u^4, u^5) \mapsto (u^3, u^4, u^1, u^2, u^5)$. -/
theorem crossRatioTwo_swap_13_24 (u₁ u₂ u₃ u₄ u₅ : Fin 3 → ℂ) :
    crossRatioTwo u₃ u₄ u₁ u₂ u₅ = crossRatioTwo u₁ u₂ u₃ u₄ u₅ := by
  rw [crossRatioTwo_def, crossRatioTwo_def, projBracket_finThree_swap01 u₃ u₁ u₅,
    projBracket_finThree_swap01 u₄ u₂ u₅, projBracket_finThree_swap01 u₃ u₂ u₅,
    projBracket_finThree_swap01 u₄ u₁ u₅, neg_mul_neg, neg_mul_neg,
    mul_comm (projBracket ![u₁, u₄, u₅])]

/-- Klein $V_4$ symmetry $(u^1, u^2, u^3, u^4, u^5) \mapsto (u^4, u^3, u^2, u^1, u^5)$. -/
theorem crossRatioTwo_swap_14_23 (u₁ u₂ u₃ u₄ u₅ : Fin 3 → ℂ) :
    crossRatioTwo u₄ u₃ u₂ u₁ u₅ = crossRatioTwo u₁ u₂ u₃ u₄ u₅ := by
  rw [crossRatioTwo_swap_12_34, crossRatioTwo_swap_13_24]

/-- Explicit non-invariance witness for swapping slots $3$ and $4$. -/
theorem crossRatioTwo_not_swap_34 : ∃ u₁ u₂ u₃ u₄ u₅ : Fin 3 → ℂ,
    crossRatioTwo u₁ u₂ u₄ u₃ u₅ ≠ crossRatioTwo u₁ u₂ u₃ u₄ u₅ := by
  refine ⟨affineLift ![3, 0], affineLift ![2, 0], affineLift ![0, 0],
    affineLift ![1, 0], ![0, 1, 0], ?_⟩
  rw [crossRatioTwo_eq_affine_of_infty, crossRatioTwo_eq_affine_of_infty]; norm_num

/-- Explicit non-invariance witness for swapping slots $4$ and $5$. -/
theorem crossRatioTwo_not_swap_45 : ∃ u₁ u₂ u₃ u₄ u₅ : Fin 3 → ℂ,
    crossRatioTwo u₁ u₂ u₃ u₅ u₄ ≠ crossRatioTwo u₁ u₂ u₃ u₄ u₅ := by
  refine ⟨affineLift ![3, 0], affineLift ![2, 0], affineLift ![0, 0],
    affineLift ![1, 0], ![0, 1, 0], ?_⟩
  rw [crossRatioTwo_eq_affine_of_infty]
  have hz : projBracket ![affineLift ![3, 0], affineLift ![0, 0], affineLift ![1, 0]] = 0 := by
    rw [projBracket_def, Matrix.det_fin_three]
    simp [(affineLift_finTwo_val _).1, (affineLift_finTwo_val _).2.1,
      (affineLift_finTwo_val _).2.2]
  rw [crossRatioTwo_def, hz, zero_mul, zero_div]; norm_num

/-- Full Klein $V_4$ characterization: a permutation preserves `crossRatioTwo` identically iff
it lies in the Klein four-group fixing the fifth slot. -/
theorem crossRatioTwo_perm_invariant_iff (σ : Equiv.Perm (Fin 5)) :
    (∀ u : Fin 5 → Fin 3 → ℂ,
        crossRatioTwo (u (σ 0)) (u (σ 1)) (u (σ 2)) (u (σ 3)) (u (σ 4)) =
          crossRatioTwo (u 0) (u 1) (u 2) (u 3) (u 4)) ↔
      σ = 1 ∨ σ = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
        σ = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ σ = Equiv.swap 0 3 * Equiv.swap 1 2 := by
  constructor
  · intro h
    let u : Fin 5 → Fin 3 → ℂ := ![affineLift ![3, 0], affineLift ![2, 0],
      affineLift ![0, 0], affineLift ![1, 0], ![0, 1, 0]]
    have hu : crossRatioTwo (u (σ 0)) (u (σ 1)) (u (σ 2)) (u (σ 3)) (u (σ 4)) = 3 / 4 := by
      refine (h u).trans ?_; rw [show u 0 = affineLift ![3, 0] from rfl,
        show u 1 = affineLift ![2, 0] from rfl, show u 2 = affineLift ![0, 0] from rfl,
        show u 3 = affineLift ![1, 0] from rfl, show u 4 = ![0, 1, 0] from rfl,
        crossRatioTwo_eq_affine_of_infty]; norm_num
    have hu_row1 : ∀ k : Fin 5, k ≠ 4 → u k 1 = 0 := fun k hk ↦ by
      fin_cases k <;> first | exact absurd rfl hk | simp [u, (affineLift_finTwo_val _).2.1]
    have hdet_zero : ∀ a b c : Fin 5, a ≠ 4 → b ≠ 4 → c ≠ 4 →
        projBracket ![u a, u b, u c] = 0 := fun a b c ha hb hc ↦ by
      rw [projBracket_def]; refine Matrix.det_eq_zero_of_row_eq_zero 1 fun j ↦ ?_
      fin_cases j <;> [exact hu_row1 a ha; exact hu_row1 b hb; exact hu_row1 c hc]
    have hσ4 : σ 4 = 4 := by
      by_contra hne
      have hz : crossRatioTwo (u (σ 0)) (u (σ 1)) (u (σ 2)) (u (σ 3)) (u (σ 4)) = 0 := by
        rw [crossRatioTwo_def]
        by_cases h02 : σ 0 ≠ 4 ∧ σ 2 ≠ 4
        · rw [hdet_zero (σ 0) (σ 2) (σ 4) h02.1 h02.2 hne, zero_mul, zero_div]
        · have hf : ∀ {a b : Fin 5}, a ≠ b → ¬(σ a ≠ 4) → σ b ≠ 4 := fun hab ha hb ↦
            hab (σ.injective ((not_not.mp ha).trans hb.symm))
          rcases not_and_or.mp h02 with h0 | h2
          · rw [hdet_zero (σ 1) (σ 3) (σ 4) (hf (a := 0) (b := 1) (by decide) h0)
              (hf (a := 0) (b := 3) (by decide) h0) hne, mul_zero, zero_div]
          · rw [hdet_zero (σ 1) (σ 3) (σ 4) (hf (a := 2) (b := 1) (by decide) h2)
              (hf (a := 2) (b := 3) (by decide) h2) hne, mul_zero, zero_div]
      rw [hz] at hu; norm_num at hu
    have hchk : ∀ {a b c d : Fin 5}, a ≠ 4 → b ≠ 4 → c ≠ 4 → d ≠ 4 →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        crossRatioTwo (u a) (u b) (u c) (u d) (u 4) = 3 / 4 →
        (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) ∨ (a = 1 ∧ b = 0 ∧ c = 3 ∧ d = 2) ∨
        (a = 2 ∧ b = 3 ∧ c = 0 ∧ d = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1 ∧ d = 0) := by
      have hc : ∀ y : Fin 5, y ≠ 4 → y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := fun y hy ↦ by
        fin_cases y <;> first | exact absurd rfl hy | decide
      rintro a b c d ha hb hc' hd hab hac had hbc hbd hcd heq
      rcases hc a ha with rfl | rfl | rfl | rfl <;> rcases hc b hb with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl hab
      all_goals rcases hc c hc' with rfl | rfl | rfl | rfl
      all_goals try (first | exact absurd rfl hac | exact absurd rfl hbc)
      all_goals rcases hc d hd with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl had | exact absurd rfl hbd | exact absurd rfl hcd | decide
        | (exfalso; dsimp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
            at heq; rw [crossRatioTwo_eq_affine_of_infty] at heq; norm_num at heq)
    have hn : ∀ x : Fin 5, x ≠ 4 → σ x ≠ 4 := fun x hx e ↦ hx (σ.injective (e.trans hσ4.symm))
    have hperm : ∀ {a b c d : Fin 5} {τ : Equiv.Perm (Fin 5)}, σ 0 = a → σ 1 = b → σ 2 = c →
        σ 3 = d → τ 0 = a ∧ τ 1 = b ∧ τ 2 = c ∧ τ 3 = d ∧ τ 4 = 4 → σ = τ := by
      rintro a b c d τ e0 e1 e2 e3 ⟨t0, t1, t2, t3, t4⟩
      refine Equiv.ext fun i ↦ ?_
      fin_cases i <;> first | exact e0.trans t0.symm | exact e1.trans t1.symm |
        exact e2.trans t2.symm | exact e3.trans t3.symm | exact hσ4.trans t4.symm
    rcases hchk (hn 0 (by decide)) (hn 1 (by decide)) (hn 2 (by decide)) (hn 3 (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
      (by simpa [hσ4] using hu) with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · exact Or.inl (hperm h0 h1 h2 h3 (by decide))
    · exact Or.inr (Or.inl (hperm h0 h1 h2 h3 (by decide)))
    · exact Or.inr (Or.inr (Or.inl (hperm h0 h1 h2 h3 (by decide))))
    · exact Or.inr (Or.inr (Or.inr (hperm h0 h1 h2 h3 (by decide))))
  · rintro (rfl | rfl | rfl | rfl) u
    · rfl
    · simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using crossRatioTwo_swap_12_34 _ _ _ _ _
    · simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using crossRatioTwo_swap_13_24 _ _ _ _ _
    · simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_def] using crossRatioTwo_swap_14_23 _ _ _ _ _

/-- Explicit determinant of three affine-lifted points in $\mathbb{C}^2$. -/
theorem projBracket_affineLift_finTwo (a b c : Fin 2 → ℂ) :
    projBracket ![affineLift a, affineLift b, affineLift c] =
      a 0 * (b 1 - c 1) - b 0 * (a 1 - c 1) + c 0 * (a 1 - b 1) := by
  rw [projBracket_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    (affineLift_finTwo_val a).1, (affineLift_finTwo_val a).2.1, (affineLift_finTwo_val a).2.2,
    (affineLift_finTwo_val b).1, (affineLift_finTwo_val b).2.1, (affineLift_finTwo_val b).2.2,
    (affineLift_finTwo_val c).1, (affineLift_finTwo_val c).2.1, (affineLift_finTwo_val c).2.2]
  ring

/-- Explicit $\mathbb{C}^2$ formula for `crossRatioTwo` on five affine lifts. -/
theorem crossRatioTwo_affineLift (z₁ z₂ z₃ z₄ z₅ : Fin 2 → ℂ) :
    crossRatioTwo (affineLift z₁) (affineLift z₂) (affineLift z₃)
        (affineLift z₄) (affineLift z₅) =
      ((z₁ 0 * (z₃ 1 - z₅ 1) - z₃ 0 * (z₁ 1 - z₅ 1) + z₅ 0 * (z₁ 1 - z₃ 1)) *
          (z₂ 0 * (z₄ 1 - z₅ 1) - z₄ 0 * (z₂ 1 - z₅ 1) + z₅ 0 * (z₂ 1 - z₄ 1))) /
        ((z₁ 0 * (z₄ 1 - z₅ 1) - z₄ 0 * (z₁ 1 - z₅ 1) + z₅ 0 * (z₁ 1 - z₄ 1)) *
          (z₂ 0 * (z₃ 1 - z₅ 1) - z₃ 0 * (z₂ 1 - z₅ 1) + z₅ 0 * (z₂ 1 - z₃ 1))) := by
  rw [crossRatioTwo_def, projBracket_affineLift_finTwo, projBracket_affineLift_finTwo,
    projBracket_affineLift_finTwo, projBracket_affineLift_finTwo]

/-! ### Theorem 1 (Dimension reduction) and literal erratum counterexample -/

private theorem omitPairBracket_dim_reduction {M : ℕ} (u : Fin (M + 4) → Fin (M + 2) → ℂ)
    (hu_last : ∀ r : Fin (M + 3), u r.castSucc (Fin.last (M + 1)) ≠ 0)
    (hu_infty : u (Fin.last (M + 3)) = Pi.single (Fin.castSucc (Fin.last M)) (1 : ℂ))
    (i' j' : Fin (M + 3)) (hij' : i' < j') :
    omitPairBracket u i'.castSucc j'.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij') =
      (-1 * ∏ m : Fin (M + 1), u (omitTwo i' j' hij' m).castSucc (Fin.last (M + 1))) *
        omitPairBracket (fun r ↦ affineLift fun s : Fin M ↦
            u r.castSucc s.castSucc.castSucc / u r.castSucc (Fin.last (M + 1))) i' j' hij' := by
  rw [omitPairBracket_def, omitPairBracket_def, projBracket_def]
  let hij := Fin.castSucc_lt_castSucc_iff.mpr hij'
  let A : Matrix (Fin (M + 2)) (Fin (M + 2)) ℂ :=
    Matrix.of fun a b ↦ u (omitTwo i'.castSucc j'.castSucc hij b) a
  change A.det = _; rw [Matrix.det_succ_column A (Fin.last (M + 1))]
  let r₀ : Fin (M + 2) := Fin.castSucc (Fin.last M)
  have hcol : ∀ r, A r (Fin.last (M + 1)) = (Pi.single r₀ (1 : ℂ) : Fin (M + 2) → ℂ) r :=
    fun r ↦ by dsimp only [A]; rw [Matrix.of_apply, omitTwo_castSucc_last hij', hu_infty]
  rw [Finset.sum_eq_single r₀]
  · have hsign : (-1 : ℂ) ^ ((r₀ : ℕ) + (Fin.last (M + 1) : ℕ)) = -1 := by
      rw [show (r₀ : ℕ) + (Fin.last (M + 1) : ℕ) = 2 * M + 1 by
        simp [r₀, Fin.val_castSucc, Fin.val_last]; omega, pow_add, pow_mul]; norm_num
    let c : Fin (M + 3) → ℂ := fun r ↦ u r.castSucc (Fin.last (M + 1))
    let z : Fin (M + 3) → Fin M → ℂ :=
      fun r s ↦ u r.castSucc s.castSucc.castSucc / u r.castSucc (Fin.last (M + 1))
    have hsub : A.submatrix r₀.succAbove (Fin.last (M + 1)).succAbove = Matrix.of fun a b ↦
        (c (omitTwo i' j' hij' b) • affineLift (z (omitTwo i' j' hij' b))) a := by
      ext a b; rw [Matrix.submatrix_apply, Matrix.of_apply]
      change u (omitTwo i'.castSucc j'.castSucc hij ((Fin.last (M + 1)).succAbove b))
          (r₀.succAbove a) = _
      rw [Fin.succAbove_last_apply, omitTwo_castSucc_castSucc hij' b]
      induction a using Fin.lastCases with
      | last =>
        rw [show r₀.succAbove (Fin.last M) = Fin.last (M + 1) by simp [r₀],
          Pi.smul_apply, smul_eq_mul, affineLift_last, mul_one]
      | cast s =>
        rw [show r₀.succAbove s.castSucc = s.castSucc.castSucc by
            simp [r₀, Fin.succAbove_castSucc_of_lt _ _ (Fin.castSucc_lt_last s)],
          Pi.smul_apply, smul_eq_mul, affineLift_castSucc]
        exact (mul_div_cancel₀ _ (hu_last (omitTwo i' j' hij' b))).symm
    rw [hsign, show A r₀ (Fin.last (M + 1)) = 1 by rw [hcol r₀, Pi.single_eq_same], mul_one,
      hsub, ← projBracket_def, projBracket_smul _ (fun b ↦ affineLift (z (omitTwo i' j' hij' b)))]
    dsimp only [c, z, Function.comp_def]; ring
  · intro r _ hr; rw [hcol r, Pi.single_eq_of_ne hr, mul_zero, zero_mul]
  · intro hr; exact absurd (Finset.mem_univ r₀) hr

/-- Dimension reduction (successor form): $z^i_s = u^i_s / u^i_{M+2}$ with $u^{M+4} = e_{M+1}$
reduces `crossRatio` in $\mathbb{CP}^{M+1}$ to $\mathbb{CP}^M$. -/
theorem crossRatio_dim_reduction_succ {M : ℕ} (hM : 1 ≤ M)
    (u : Fin (M + 4) → Fin (M + 2) → ℂ)
    (hu_last : ∀ r : Fin (M + 3), u r.castSucc (Fin.last (M + 1)) ≠ 0)
    (hu_infty : u (Fin.last (M + 3)) = Pi.single (Fin.castSucc (Fin.last M)) (1 : ℂ)) :
    crossRatio (by omega : 1 ≤ M + 1) u =
      crossRatio hM (fun r ↦ affineLift fun s : Fin M ↦
        u r.castSucc s.castSucc.castSucc / u r.castSucc (Fin.last (M + 1))) := by
  let c : Fin (M + 3) → ℂ := fun r ↦ u r.castSucc (Fin.last (M + 1))
  let p (a b : Fin (M + 3)) (hab : a < b) := ∏ m : Fin (M + 1), c (omitTwo a b hab m)
  have hred {a b : ℕ} (ha : a < M + 3) (hb : b < M + 3) (hab : a < b) :
      omitPairBracket u ⟨a, by omega⟩ ⟨b, by omega⟩ (Fin.mk_lt_mk.mpr hab) =
        (-1 * p ⟨a, ha⟩ ⟨b, hb⟩ (Fin.mk_lt_mk.mpr hab)) *
          omitPairBracket (fun r ↦ affineLift fun s : Fin M ↦
            u r.castSucc s.castSucc.castSucc / u r.castSucc (Fin.last (M + 1)))
            ⟨a, ha⟩ ⟨b, hb⟩ (Fin.mk_lt_mk.mpr hab) :=
    omitPairBracket_dim_reduction u hu_last hu_infty ⟨a, ha⟩ ⟨b, hb⟩ (Fin.mk_lt_mk.mpr hab)
  rw [crossRatio_def, crossRatio_def, hred (by omega) (by omega) (by omega),
    hred (by omega) (by omega) (by omega), hred (by omega) (by omega) (by omega),
    hred (by omega) (by omega) (by omega)]
  refine prod_div_prod_cancel ?_ (mul_ne_zero
    (mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hu_last _))
    (mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hu_last _)))
  have hneg (x y : ℂ) : (-1 * x) * (-1 * y) = x * y := by ring
  rw [hneg, hneg]; exact prod_omitTwo_pair_eq hu_last _ _ _ _ (by ring)

/-- Dimension reduction for $N \ge 2$: $z^i_j = u^i_j / u^i_{N+1}$ with $u^{N+3} = e_N$ reduces
the cross ratio in $\mathbb{CP}^N$ to $\mathbb{CP}^{N-1}$. -/
theorem crossRatio_dim_reduction {N : ℕ} (hN : 2 ≤ N) (u : Fin (N + 3) → Fin (N + 1) → ℂ)
    (hu_last : ∀ i : Fin (N + 3), (i : ℕ) < N + 2 → u i (Fin.last N) ≠ 0)
    (hu_infty : u (Fin.last (N + 2)) =
      Pi.single ⟨N - 1, Nat.lt_of_le_of_lt (Nat.sub_le N 1) (Nat.lt_succ_self N)⟩ (1 : ℂ)) :
    crossRatio (le_trans (by decide) hN) u = crossRatio (Nat.le_sub_of_add_le hN)
      (fun i ↦ affineLift fun j : Fin (N - 1) ↦
        u (Fin.castLE (Nat.add_le_add_right (Nat.sub_le N 1) 3) i)
          (Fin.castLE (Nat.le_trans (Nat.sub_le N 1) (Nat.le_succ N)) j) /
        u (Fin.castLE (Nat.add_le_add_right (Nat.sub_le N 1) 3) i) (Fin.last N)) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' (le_trans (by decide : 1 ≤ 2) hN)
  have hu_infty' : u (Fin.last (M + 3)) = Pi.single (Fin.castSucc (Fin.last M)) (1 : ℂ) := by
    convert hu_infty using 2; ext; simp
  refine (crossRatio_dim_reduction_succ (by omega) u
    (fun r ↦ hu_last r.castSucc (by simp [Fin.val_castSucc])) hu_infty').trans ?_; congr 1

/-- Counterexample at $N = 2$ with projectively distinct vectors and nonzero denominators showing
that the literal coordinate identification $z^i_j = u^i_j / u^{N+1}_j$ yields $4/3 \neq -2/3$. -/
theorem errata_thm1_literal_counterexample :
    let u : Fin 5 → Fin 3 → ℂ := ![![1, 0, 1], ![2, 0, 1], ![3, 1, 2], ![4, 0, 1], ![0, 1, 0]]
    let zLit : Fin 4 → Fin 1 → ℂ :=
      fun i j ↦ u i.castSucc j.castSucc.castSucc / u 2 j.castSucc.castSucc
    (∀ i j : Fin 5, i ≠ j → ∀ c : ℂ, u i ≠ c • u j) ∧
      (∀ j : Fin 3, u 2 j ≠ 0) ∧ (∀ i : Fin 4, u i.castSucc (Fin.last 2) ≠ 0) ∧
      u (Fin.last 4) = Pi.single (Fin.castSucc (Fin.last 1)) (1 : ℂ) ∧
      crossRatio (le_refl 1) (fun i ↦ affineLift (zLit i)) = 4 / 3 ∧
      crossRatio (by decide : 1 ≤ 2) u = -2 / 3 ∧
      crossRatio (le_refl 1) (fun i ↦ affineLift (zLit i)) ≠
        crossRatio (by decide : 1 ≤ 2) u := by
  intro u zLit
  have hdist : ∀ i j : Fin 5, i ≠ j → ∀ c : ℂ, u i ≠ c • u j := by
    intro i j hij c hc
    have h0 := congrArg Complex.re (congrFun hc 0)
    have h1 := congrArg Complex.re (congrFun hc 1)
    have h2 := congrArg Complex.re (congrFun hc 2)
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hij rfl
      | (simp [u, Complex.mul_re] at h0 h1 h2; done)
      | (simp [u, Complex.mul_re] at h0 h1 h2; linarith)
  have hrhs : crossRatio (le_refl 1) (fun i ↦ affineLift (zLit i)) = 4 / 3 := by
    rw [crossRatio_one_eq_crossRatioProj1D, crossRatioProj1D_def, bracket2_def, bracket2_def,
      bracket2_def, bracket2_def]
    simp only [zLit, u, show ∀ f : Fin 1 → ℂ, affineLift f 0 = f 0 from fun f ↦
      affineLift_castSucc f 0, show ∀ f : Fin 1 → ℂ, affineLift f 1 = 1 from affineLift_last]
    norm_num
  have hlhs : crossRatio (by decide : 1 ≤ 2) u = -2 / 3 := by
    change crossRatio (by decide : 1 ≤ 2) ![u 0, u 1, u 2, u 3, u 4] = -2 / 3
    rw [← crossRatioTwo_eq_crossRatio, crossRatioTwo_def, projBracket_def, projBracket_def,
      projBracket_def, projBracket_def, Matrix.det_fin_three, Matrix.det_fin_three,
      Matrix.det_fin_three, Matrix.det_fin_three]; norm_num [u]
  refine ⟨hdist, fun j ↦ by fin_cases j <;> simp [u], fun i ↦ by fin_cases i <;> simp [u],
    by ext j; fin_cases j <;> simp [u], hrhs, hlhs, ?_⟩
  rw [hrhs, hlhs]; norm_num

/-! ### Representative independence -/

/-- `crossRatioTuple` is invariant under nonzero scalar rescaling of each representative. -/
theorem crossRatioTuple_smul {N : ℕ} {c : Fin (N + 3) → ℂ} (hc : ∀ i, c i ≠ 0)
    (u : Fin (N + 3) → Fin (N + 1) → ℂ) :
    crossRatioTuple (fun i ↦ c i • u i) = crossRatioTuple u := by
  ext k
  rw [crossRatioTuple_apply, crossRatioTuple_apply, omitPairBracket_smul, omitPairBracket_smul,
    omitPairBracket_smul, omitPairBracket_smul]
  exact prod_div_prod_cancel (prod_omitTwo_pair_eq hc _ _ _ _ (by ring)) (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hc _) (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hc _))

/-- `crossRatio` is invariant under nonzero scalar rescaling of each representative. -/
theorem crossRatio_smul {N : ℕ} (hN : 1 ≤ N) {c : Fin (N + 3) → ℂ} (hc : ∀ i, c i ≠ 0)
    (u : Fin (N + 3) → Fin (N + 1) → ℂ) :
    crossRatio hN (fun i ↦ c i • u i) = crossRatio hN u := by
  rw [← crossRatioTuple_zero hN, crossRatioTuple_smul hc, crossRatioTuple_zero hN]

/-- `crossRatioPair` is invariant under nonzero scalar rescaling of each representative. -/
theorem crossRatioPair_smul {c₁ c₂ c₃ c₄ c₅ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hc₃ : c₃ ≠ 0) (hc₄ : c₄ ≠ 0) (hc₅ : c₅ ≠ 0) (u₁ u₂ u₃ u₄ u₅ : Fin 3 → ℂ) :
    crossRatioPair (c₁ • u₁) (c₂ • u₂) (c₃ • u₃) (c₄ • u₄) (c₅ • u₅) =
      crossRatioPair u₁ u₂ u₃ u₄ u₅ := by
  let c : Fin 5 → ℂ := ![c₁, c₂, c₃, c₄, c₅]
  have hc : ∀ i, c i ≠ 0 := fun i ↦ by fin_cases i <;> assumption
  rw [crossRatioPair_eq_crossRatioTuple, crossRatioPair_eq_crossRatioTuple,
    show ![c₁ • u₁, c₂ • u₂, c₃ • u₃, c₄ • u₄, c₅ • u₅] = fun i ↦ c i • ![u₁, u₂, u₃, u₄, u₅] i
      by ext i; fin_cases i <;> rfl, crossRatioTuple_smul hc]

/-- `crossRatioTwo` is invariant under nonzero scalar rescaling of each representative. -/
theorem crossRatioTwo_smul {c₁ c₂ c₃ c₄ c₅ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hc₃ : c₃ ≠ 0) (hc₄ : c₄ ≠ 0) (hc₅ : c₅ ≠ 0) (u₁ u₂ u₃ u₄ u₅ : Fin 3 → ℂ) :
    crossRatioTwo (c₁ • u₁) (c₂ • u₂) (c₃ • u₃) (c₄ • u₄) (c₅ • u₅) =
      crossRatioTwo u₁ u₂ u₃ u₄ u₅ := by
  rw [← crossRatioPair_fst, crossRatioPair_smul hc₁ hc₂ hc₃ hc₄ hc₅, crossRatioPair_fst]

/-! ### Invariance under invertible matrices and linear fractional maps -/

/-- `crossRatioTuple` is invariant under left multiplication by an invertible matrix. -/
theorem crossRatioTuple_mulVec {N : ℕ} {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hA : A.det ≠ 0) (u : Fin (N + 3) → Fin (N + 1) → ℂ) :
    crossRatioTuple (fun i ↦ A.mulVec (u i)) = crossRatioTuple u := by
  ext k
  rw [crossRatioTuple_apply, crossRatioTuple_apply, omitPairBracket_mulVec,
    omitPairBracket_mulVec, omitPairBracket_mulVec, omitPairBracket_mulVec]
  exact mul_div_mul_factor hA

/-- `crossRatio` is invariant under left multiplication by an invertible matrix. -/
theorem crossRatio_mulVec {N : ℕ} (hN : 1 ≤ N) {A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ}
    (hA : A.det ≠ 0) (u : Fin (N + 3) → Fin (N + 1) → ℂ) :
    crossRatio hN (fun i ↦ A.mulVec (u i)) = crossRatio hN u := by
  rw [← crossRatioTuple_zero hN, crossRatioTuple_mulVec hA, crossRatioTuple_zero hN]

/-- `crossRatioPair` is invariant under left multiplication by an invertible $3 \times 3$
matrix. -/
theorem crossRatioPair_mulVec {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.det ≠ 0)
    (u₁ u₂ u₃ u₄ u₅ : Fin 3 → ℂ) :
    crossRatioPair (A.mulVec u₁) (A.mulVec u₂) (A.mulVec u₃) (A.mulVec u₄) (A.mulVec u₅) =
      crossRatioPair u₁ u₂ u₃ u₄ u₅ := by
  rw [crossRatioPair_eq_crossRatioTuple, crossRatioPair_eq_crossRatioTuple,
    show ![A.mulVec u₁, A.mulVec u₂, A.mulVec u₃, A.mulVec u₄, A.mulVec u₅] =
      fun i ↦ A.mulVec (![u₁, u₂, u₃, u₄, u₅] i) by ext i; fin_cases i <;> rfl,
    crossRatioTuple_mulVec hA]

/-- `crossRatioTwo` is invariant under left multiplication by an invertible $3 \times 3$
matrix. -/
theorem crossRatioTwo_mulVec {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.det ≠ 0)
    (u₁ u₂ u₃ u₄ u₅ : Fin 3 → ℂ) :
    crossRatioTwo (A.mulVec u₁) (A.mulVec u₂) (A.mulVec u₃) (A.mulVec u₄) (A.mulVec u₅) =
      crossRatioTwo u₁ u₂ u₃ u₄ u₅ := by
  rw [← crossRatioPair_fst, crossRatioPair_mulVec hA, crossRatioPair_fst]

/-- `crossRatio` is invariant under `φ.assocMatrix` when $\det m_\phi \neq 0$. -/
theorem crossRatio_assocMatrix_mulVec {N : ℕ} (hN : 1 ≤ N) {φ : LinearFractionalMap N}
    (hφ : φ.assocMatrix.det ≠ 0) (u : Fin (N + 3) → Fin (N + 1) → ℂ) :
    crossRatio hN (fun i ↦ φ.assocMatrix.mulVec (u i)) = crossRatio hN u :=
  crossRatio_mulVec hN hφ u

/-- `crossRatioTuple` is invariant under `φ.assocMatrix` when $\det m_\phi \neq 0$. -/
theorem crossRatioTuple_assocMatrix_mulVec {N : ℕ} {φ : LinearFractionalMap N}
    (hφ : φ.assocMatrix.det ≠ 0) (u : Fin (N + 3) → Fin (N + 1) → ℂ) :
    crossRatioTuple (fun i ↦ φ.assocMatrix.mulVec (u i)) = crossRatioTuple u :=
  crossRatioTuple_mulVec hφ u

/-- `crossRatioPair` is invariant under `φ.assocMatrix` when $\det m_\phi \neq 0$. -/
theorem crossRatioPair_assocMatrix_mulVec {φ : LinearFractionalMap 2} (hφ : φ.assocMatrix.det ≠ 0)
    (u₁ u₂ u₃ u₄ u₅ : Fin 3 → ℂ) :
    crossRatioPair (φ.assocMatrix.mulVec u₁) (φ.assocMatrix.mulVec u₂) (φ.assocMatrix.mulVec u₃)
        (φ.assocMatrix.mulVec u₄) (φ.assocMatrix.mulVec u₅) = crossRatioPair u₁ u₂ u₃ u₄ u₅ :=
  crossRatioPair_mulVec hφ u₁ u₂ u₃ u₄ u₅

/-- `crossRatioTwo` is invariant under `φ.assocMatrix` when $\det m_\phi \neq 0$. -/
theorem crossRatioTwo_assocMatrix_mulVec {φ : LinearFractionalMap 2} (hφ : φ.assocMatrix.det ≠ 0)
    (u₁ u₂ u₃ u₄ u₅ : Fin 3 → ℂ) :
    crossRatioTwo (φ.assocMatrix.mulVec u₁) (φ.assocMatrix.mulVec u₂) (φ.assocMatrix.mulVec u₃)
        (φ.assocMatrix.mulVec u₄) (φ.assocMatrix.mulVec u₅) = crossRatioTwo u₁ u₂ u₃ u₄ u₅ :=
  crossRatioTwo_mulVec hφ u₁ u₂ u₃ u₄ u₅

end Papers.arxiv_2106_10570
