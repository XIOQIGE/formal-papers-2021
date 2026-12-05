module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cintia T. Willemyns, Claude Semay, "Some
   specific solutions to the translation-invariant $N$-body harmonic oscillator Hamiltonian",
   arXiv:2108.05171 (v1), https://arxiv.org/abs/2108.05171, DOI:
   https://doi.org/10.1088/2399-6528/ac314e. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05171.Defs

/-!
# Closed-Form Jacobi Interaction Matrix Elements

Explicit closed-form diagonal and off-diagonal entries of the one-body and two-body sequential
Jacobi interaction matrices $\mathbb{F}$ and $\mathbb{G}$ (`main.tex`
Eqs. (94)–(108), arXiv:2108.05171v1), together with symmetry, the sharp fourth-sum bound in the
diagonal formula for $\mathbb{G}$ and its discrepancy against the literal printed expression, and
concrete three-body evaluations, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `gammaF`, `gammaG`, `gammaF_pos`, `gammaG_pos`: strictly positive prefactors $\Gamma_F(\alpha)$
  and $\Gamma_G(\alpha)$ for off-diagonal entries.
* `matF_diag`, `matF_of_lt`, `matF_symm`, `matF_of_gt`: diagonal, sub-diagonal, symmetry, and
  super-diagonal formulas for $\mathbb{F}$.
* `matG_diag`, `matG_diag_literal_eq_add`, `matG_diag_literal_of_diag_zero`,
  `matG_diag_literal_counterexample`: sharp diagonal formula for $\mathbb{G}$, exact discrepancy
  $g_{i+1,i+1} / \alpha_{i+1}$ from the literal lower bound, vanishing-diagonal special case, and
  two-body counterexample.
* `matG_of_lt`, `matG_symm`, `matG_of_gt`: sub-diagonal, symmetry, and super-diagonal formulas
  for $\mathbb{G}$.
* `gammaF_three_eval`, `gammaG_three_eval`, `matF_three_eval`, `matG_three_eval`: three-body
  concrete evaluations verifying non-vacuity.
-/

public section

namespace Papers.arxiv_2108_05171

open Dynamics Finset

/-! ### 1. Prefactors $\Gamma_F(\alpha)$ and $\Gamma_G(\alpha)$ -/

/-- Off-diagonal prefactor $\Gamma_F(\alpha)_{i,j}$ for the one-body Jacobi interaction matrix. -/
noncomputable def gammaF {N : ℕ} (α : Fin N → ℝ) (i j : Fin (N - 1)) : ℝ :=
  Real.sqrt
    ((seqJacobiPartialSum α (j.1 + 2) * seqJacobiPartialSum α (i.1 + 1) * α ⟨i.1 + 1, by omega⟩) /
      (seqJacobiPartialSum α (i.1 + 2) * seqJacobiPartialSum α (j.1 + 1) *
        α ⟨j.1 + 1, by omega⟩))

/-- Defining equation for `gammaF`. -/
theorem gammaF_def {N : ℕ} (α : Fin N → ℝ) :
    gammaF α = fun i j ↦ Real.sqrt
      ((seqJacobiPartialSum α (j.1 + 2) * seqJacobiPartialSum α (i.1 + 1) *
          α ⟨i.1 + 1, by omega⟩) /
        (seqJacobiPartialSum α (i.1 + 2) * seqJacobiPartialSum α (j.1 + 1) *
          α ⟨j.1 + 1, by omega⟩)) :=
  funext fun i ↦ funext fun j ↦ gammaF.eq_1 α i j

/-- Evaluation formula for `gammaF`. -/
@[simp, grind =]
theorem gammaF_apply {N : ℕ} (α : Fin N → ℝ) (i j : Fin (N - 1)) :
    gammaF α i j = Real.sqrt
      ((seqJacobiPartialSum α (j.1 + 2) * seqJacobiPartialSum α (i.1 + 1) *
          α ⟨i.1 + 1, by omega⟩) /
        (seqJacobiPartialSum α (i.1 + 2) * seqJacobiPartialSum α (j.1 + 1) *
          α ⟨j.1 + 1, by omega⟩)) :=
  gammaF.eq_1 α i j

/-- Strict positivity of `gammaF α i j` whenever all relative mass parameters are positive. -/
theorem gammaF_pos {N : ℕ} {α : Fin N → ℝ} (hα : ∀ a, 0 < α a) (i j : Fin (N - 1)) :
    0 < gammaF α i j := by
  have hN : 0 < N := by have := i.isLt; omega
  rw [gammaF_apply]
  exact Real.sqrt_pos.mpr (div_pos
    (mul_pos (mul_pos (seqJacobiPartialSum_pos hα (by omega) hN)
      (seqJacobiPartialSum_pos hα (by omega) hN)) (hα _))
    (mul_pos (mul_pos (seqJacobiPartialSum_pos hα (by omega) hN)
      (seqJacobiPartialSum_pos hα (by omega) hN)) (hα _)))

/-- Off-diagonal prefactor $\Gamma_G(\alpha)_{i,j}$ for the two-body Jacobi interaction matrix. -/
noncomputable def gammaG {N : ℕ} (α : Fin N → ℝ) (i j : Fin (N - 1)) : ℝ :=
  (Real.sqrt (1 / seqJacobiPartialSum α (j.1 + 1) + 1 / α ⟨j.1 + 1, by omega⟩) *
    Real.sqrt (1 / seqJacobiPartialSum α (i.1 + 1) + 1 / α ⟨i.1 + 1, by omega⟩)) /
    (seqJacobiPartialSum α (i.1 + 2) * seqJacobiPartialSum α (j.1 + 2))

/-- Defining equation for `gammaG`. -/
theorem gammaG_def {N : ℕ} (α : Fin N → ℝ) :
    gammaG α = fun i j ↦
      (Real.sqrt (1 / seqJacobiPartialSum α (j.1 + 1) + 1 / α ⟨j.1 + 1, by omega⟩) *
        Real.sqrt (1 / seqJacobiPartialSum α (i.1 + 1) + 1 / α ⟨i.1 + 1, by omega⟩)) /
        (seqJacobiPartialSum α (i.1 + 2) * seqJacobiPartialSum α (j.1 + 2)) :=
  funext fun i ↦ funext fun j ↦ gammaG.eq_1 α i j

/-- Evaluation formula for `gammaG`. -/
@[simp, grind =]
theorem gammaG_apply {N : ℕ} (α : Fin N → ℝ) (i j : Fin (N - 1)) :
    gammaG α i j =
      (Real.sqrt (1 / seqJacobiPartialSum α (j.1 + 1) + 1 / α ⟨j.1 + 1, by omega⟩) *
        Real.sqrt (1 / seqJacobiPartialSum α (i.1 + 1) + 1 / α ⟨i.1 + 1, by omega⟩)) /
        (seqJacobiPartialSum α (i.1 + 2) * seqJacobiPartialSum α (j.1 + 2)) :=
  gammaG.eq_1 α i j

private lemma seqJacobiScale_eq_sqrt_inv_sum {N : ℕ} {α : Fin N → ℝ} (hα : ∀ a, 0 < α a)
    (i : Fin (N - 1)) :
    seqJacobiScale α i =
      Real.sqrt (1 / seqJacobiPartialSum α (i.1 + 1) + 1 / α ⟨i.1 + 1, by omega⟩) := by
  have hN : 0 < N := by have := i.isLt; omega
  have hM1 := seqJacobiPartialSum_ne_zero hα (by omega : 0 < i.1 + 1) hN
  have ha : α ⟨i.1 + 1, by omega⟩ ≠ 0 := (hα _).ne'
  have hsum_pos : 0 < 1 / seqJacobiPartialSum α (i.1 + 1) + 1 / α ⟨i.1 + 1, by omega⟩ :=
    add_pos (one_div_pos.mpr (seqJacobiPartialSum_pos hα (by omega) hN)) (one_div_pos.mpr (hα _))
  refine (sq_eq_sq₀ (seqJacobiScale_pos hα i).le (Real.sqrt_nonneg _)).mp ?_
  rw [seqJacobiScale_sq hα i, Real.sq_sqrt hsum_pos.le,
    seqJacobiPartialSum_succ α (by omega : i.1 + 1 < N)]
  field_simp [hM1, ha]; ring

private lemma gammaG_eq_scale_mul_div {N : ℕ} {α : Fin N → ℝ} (hα : ∀ a, 0 < α a)
    (i j : Fin (N - 1)) :
    gammaG α i j = (seqJacobiScale α i * seqJacobiScale α j) /
      (seqJacobiPartialSum α (i.1 + 2) * seqJacobiPartialSum α (j.1 + 2)) := by
  rw [gammaG_apply, ← seqJacobiScale_eq_sqrt_inv_sum hα j,
    ← seqJacobiScale_eq_sqrt_inv_sum hα i, mul_comm (seqJacobiScale α j)]

/-- Strict positivity of `gammaG α i j` whenever all relative mass parameters are positive. -/
theorem gammaG_pos {N : ℕ} {α : Fin N → ℝ} (hα : ∀ a, 0 < α a) (i j : Fin (N - 1)) :
    0 < gammaG α i j := by
  have hN : 0 < N := by have := i.isLt; omega
  rw [gammaG_eq_scale_mul_div hα]
  exact div_pos (mul_pos (seqJacobiScale_pos hα i) (seqJacobiScale_pos hα j))
    (mul_pos (seqJacobiPartialSum_pos hα (by omega) hN)
      (seqJacobiPartialSum_pos hα (by omega) hN))

/-! ### 2. Finset Partition Helpers -/

private lemma finset_Iio_succ_eq_Iic {N : ℕ} (i : Fin (N - 1)) :
    Iio (⟨i.1 + 1, by omega⟩ : Fin N) = Iic (⟨i.1, by omega⟩ : Fin N) := by
  ext x; simp only [mem_Iio, mem_Iic, Fin.lt_def, Fin.le_def]; omega

private lemma sum_fin_split_at {N : ℕ} (k : Fin N) (f : Fin N → ℝ) :
    ∑ x : Fin N, f x = (∑ x ∈ Iio k, f x) + f k + ∑ x ∈ Ioi k, f x := by
  have huniv : (univ : Finset (Fin N)) = Iio k ∪ insert k (Ioi k) := by
    ext x; simp only [mem_univ, mem_union, mem_Iio, mem_insert, mem_Ioi, true_iff]
    exact lt_trichotomy x k
  have hdisj : Disjoint (Iio k) (insert k (Ioi k)) := disjoint_left.mpr fun x h1 h2 ↦
    (mem_insert.mp h2).elim (fun e ↦ (e ▸ mem_Iio.mp h1).false)
      fun h ↦ (mem_Iio.mp h1).not_gt (mem_Ioi.mp h)
  rw [add_assoc (∑ x ∈ Iio k, f x), ← sum_insert (mem_Ioi.not.mpr (lt_irrefl k)),
    ← sum_union hdisj, ← huniv]

private lemma sum_Ici_eq_add_Ioi {N : ℕ} (k : Fin N) (f : Fin N → ℝ) :
    ∑ x ∈ Ici k, f x = f k + ∑ x ∈ Ioi k, f x := by
  have hIci : Ici k = insert k (Ioi k) := by ext x; simp [le_iff_eq_or_lt]
  rw [hIci, sum_insert (by simp)]

private lemma sum_Iic_succ_eq_add_Iic {N : ℕ} (i : Fin (N - 1)) (f : Fin N → ℝ) :
    ∑ x ∈ Iic (⟨i.1 + 1, by omega⟩ : Fin N), f x =
      f ⟨i.1 + 1, by omega⟩ + ∑ x ∈ Iic (⟨i.1, by omega⟩ : Fin N), f x := by
  have hIic : Iic (⟨i.1 + 1, by omega⟩ : Fin N) =
      insert ⟨i.1 + 1, by omega⟩ (Iic (⟨i.1, by omega⟩ : Fin N)) := by
    ext x; simp only [mem_Iic, mem_insert, Fin.ext_iff, Fin.le_def]; omega
  rw [hIic, sum_insert (by simp [Fin.le_def])]

private lemma sum_Ioi_split_at {N : ℕ} {a k : Fin N} (hak : a < k) (f : Fin N → ℝ)
    (hf : ∀ b, a < b → b < k → f b = 0) :
    ∑ b ∈ Ioi a, f b = f k + ∑ b ∈ Ioi k, f b := by
  have hset : Ioi a = (Ioi a ∩ Iio k) ∪ insert k (Ioi k) := by
    ext b; simp only [mem_Ioi, mem_union, mem_inter, mem_Iio, mem_insert]
    exact ⟨fun hab ↦ (lt_trichotomy b k).elim (fun h ↦ Or.inl ⟨hab, h⟩)
        (fun h ↦ h.elim (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr h))),
      fun h ↦ h.elim And.left (fun h ↦ h.elim (fun h ↦ h ▸ hak) hak.trans)⟩
  have hdisj : Disjoint (Ioi a ∩ Iio k) (insert k (Ioi k)) := disjoint_left.mpr fun b h1 h2 ↦
    let hbk := mem_Iio.mp (mem_inter.mp h1).2
    (mem_insert.mp h2).elim (fun e ↦ (e ▸ hbk).false) fun h ↦ hbk.not_gt (mem_Ioi.mp h)
  have hzero : ∑ b ∈ Ioi a ∩ Iio k, f b = 0 :=
    sum_eq_zero fun b hb ↦ hf b (mem_Ioi.mp (mem_inter.mp hb).1) (mem_Iio.mp (mem_inter.mp hb).2)
  rw [hset, sum_union hdisj, hzero, zero_add, sum_insert (by simp)]

/-! ### 3. Matrix Elements of $\mathbb{F}$ -/

private lemma sum_mul_seqJacobiB_eq {N : ℕ} (α : Fin N → ℝ) (i : Fin (N - 1)) (f : Fin N → ℝ) :
    ∑ p : Fin N, f p * seqJacobiB α p i =
      (α ⟨i.1 + 1, by omega⟩ / seqJacobiPartialSum α (i.1 + 2)) *
          (∑ l ∈ Iic ⟨i.1, by omega⟩, f l) -
        (seqJacobiPartialSum α (i.1 + 1) / seqJacobiPartialSum α (i.1 + 2)) *
          f ⟨i.1 + 1, by omega⟩ := by
  rw [sum_fin_split_at ⟨i.1 + 1, by omega⟩, finset_Iio_succ_eq_Iic]
  have hlow : ∑ l ∈ Iic (⟨i.1, by omega⟩ : Fin N), f l * seqJacobiB α l i =
      (α ⟨i.1 + 1, by omega⟩ / seqJacobiPartialSum α (i.1 + 2)) *
        ∑ l ∈ Iic (⟨i.1, by omega⟩ : Fin N), f l := by
    rw [mul_sum]; refine sum_congr rfl fun l hl ↦ ?_
    rw [seqJacobiB_apply_le α (Fin.le_def.mp (mem_Iic.mp hl))]; ring
  have hmid : f ⟨i.1 + 1, by omega⟩ * seqJacobiB α ⟨i.1 + 1, by omega⟩ i =
      -((seqJacobiPartialSum α (i.1 + 1) / seqJacobiPartialSum α (i.1 + 2)) *
        f ⟨i.1 + 1, by omega⟩) := by rw [seqJacobiB_apply_succ α rfl]; ring
  have hhi : ∑ p ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N), f p * seqJacobiB α p i = 0 :=
    sum_eq_zero fun p hp ↦ by rw [seqJacobiB_apply_gt α (Fin.lt_def.mp (mem_Ioi.mp hp)), mul_zero]
  rw [hlow, hmid, hhi, add_zero, sub_eq_add_neg]

/-- Closed-form diagonal matrix elements of $\mathbb{F}$. -/
theorem matF_diag {N : ℕ} {α : Fin N → ℝ} (hα : ∀ a, 0 < α a) (k : Fin N → ℝ)
    (i : Fin (N - 1)) :
    matF α k i i =
      (k ⟨i.1 + 1, by omega⟩ * seqJacobiPartialSum α (i.1 + 1) ^ 2 +
          (∑ l ∈ Iic ⟨i.1, by omega⟩, k l) * α ⟨i.1 + 1, by omega⟩ ^ 2) /
        (seqJacobiPartialSum α (i.1 + 1) * seqJacobiPartialSum α (i.1 + 2) *
          α ⟨i.1 + 1, by omega⟩) := by
  have hN : 0 < N := by have := i.isLt; omega
  have hM1 := seqJacobiPartialSum_ne_zero hα (by omega : 0 < i.1 + 1) hN
  have hM2 := seqJacobiPartialSum_ne_zero hα (by omega : 0 < i.1 + 2) hN
  have ha : α ⟨i.1 + 1, by omega⟩ ≠ 0 := (hα _).ne'
  rw [matF_apply, ← sq, seqJacobiScale_sq hα i,
    sum_mul_seqJacobiB_eq α i (fun p ↦ k p * seqJacobiB α p i)]
  have hsum : ∑ l ∈ Iic (⟨i.1, by omega⟩ : Fin N), k l * seqJacobiB α l i =
      (α ⟨i.1 + 1, by omega⟩ / seqJacobiPartialSum α (i.1 + 2)) *
        ∑ l ∈ Iic (⟨i.1, by omega⟩ : Fin N), k l := by
    rw [mul_sum]; refine sum_congr rfl fun l hl ↦ ?_
    rw [seqJacobiB_apply_le α (Fin.le_def.mp (mem_Iic.mp hl))]; ring
  rw [hsum, seqJacobiB_apply_succ α rfl]; field_simp [hM1, hM2, ha]; ring

private lemma matF_of_lt_pref {N : ℕ} {α : Fin N → ℝ} (hα : ∀ a, 0 < α a)
    (i j : Fin (N - 1)) :
    seqJacobiScale α i * seqJacobiScale α j *
        (α ⟨i.1 + 1, by omega⟩ / seqJacobiPartialSum α (i.1 + 2)) =
      gammaF α i j / seqJacobiPartialSum α (i.1 + 1) := by
  have hN : 0 < N := by have := i.isLt; omega
  have hpos : ∀ {m}, 0 < m → 0 < seqJacobiPartialSum α m := fun hm ↦
    seqJacobiPartialSum_pos hα hm hN
  refine (sq_eq_sq₀
    (mul_nonneg (mul_nonneg (seqJacobiScale_pos hα i).le (seqJacobiScale_pos hα j).le)
      (div_nonneg (hα _).le (hpos (by omega : 0 < i.1 + 2)).le))
    (div_nonneg (gammaF_pos hα i j).le (hpos (by omega : 0 < i.1 + 1)).le)).mp ?_
  have hrad : 0 ≤ (seqJacobiPartialSum α (j.1 + 2) * seqJacobiPartialSum α (i.1 + 1) *
        α ⟨i.1 + 1, by omega⟩) /
      (seqJacobiPartialSum α (i.1 + 2) * seqJacobiPartialSum α (j.1 + 1) *
        α ⟨j.1 + 1, by omega⟩) :=
    div_nonneg (mul_nonneg (mul_nonneg (hpos (by omega)).le (hpos (by omega)).le) (hα _).le)
      (mul_nonneg (mul_nonneg (hpos (by omega)).le (hpos (by omega)).le) (hα _).le)
  rw [mul_pow, mul_pow, div_pow, seqJacobiScale_sq hα i, seqJacobiScale_sq hα j,
    gammaF_apply, div_pow, Real.sq_sqrt hrad]
  field_simp [(hpos (by omega : 0 < i.1 + 1)).ne', (hpos (by omega : 0 < i.1 + 2)).ne',
    (hpos (by omega : 0 < j.1 + 1)).ne', (hpos (by omega : 0 < j.1 + 2)).ne',
    (hα ⟨i.1 + 1, by omega⟩).ne', (hα ⟨j.1 + 1, by omega⟩).ne']

/-- Closed-form sub-diagonal (`j < i`) matrix elements of $\mathbb{F}$. -/
theorem matF_of_lt {N : ℕ} {α : Fin N → ℝ} (hα : ∀ a, 0 < α a) (k : Fin N → ℝ)
    (i j : Fin (N - 1)) (hji : j < i) :
    matF α k i j =
      gammaF α i j *
        (((∑ l ∈ Iic ⟨j.1, by omega⟩, k l) * α ⟨j.1 + 1, by omega⟩ -
            k ⟨j.1 + 1, by omega⟩ * seqJacobiPartialSum α (j.1 + 1)) /
          (seqJacobiPartialSum α (j.1 + 2) * seqJacobiPartialSum α (i.1 + 1))) := by
  have hN : 0 < N := by have := i.isLt; omega
  have hM1i := seqJacobiPartialSum_ne_zero hα (by omega : 0 < i.1 + 1) hN
  have hM2i := seqJacobiPartialSum_ne_zero hα (by omega : 0 < i.1 + 2) hN
  have hM2j := seqJacobiPartialSum_ne_zero hα (by omega : 0 < j.1 + 2) hN
  have hij' : j.1 < i.1 := Fin.lt_def.mp hji
  rw [matF_apply, sum_mul_seqJacobiB_eq α j (fun p ↦ k p * seqJacobiB α p i)]
  have hsum : ∑ l ∈ Iic (⟨j.1, by omega⟩ : Fin N), k l * seqJacobiB α l i =
      (α ⟨i.1 + 1, by omega⟩ / seqJacobiPartialSum α (i.1 + 2)) *
        ∑ l ∈ Iic (⟨j.1, by omega⟩ : Fin N), k l := by
    rw [mul_sum]; refine sum_congr rfl fun l hl ↦ ?_
    have hle : l.1 ≤ j.1 := Fin.le_def.mp (mem_Iic.mp hl)
    rw [seqJacobiB_apply_le α (by omega : l.1 ≤ i.1)]; ring
  rw [hsum, seqJacobiB_apply_le α (i := ⟨j.1 + 1, by omega⟩) (by dsimp; omega)]
  have halg : ∀ s c ai M2i aj M1j M2j S k1 : ℝ, M2i ≠ 0 → M2j ≠ 0 →
      s * (aj / M2j * (ai / M2i * S) - M1j / M2j * (k1 * (ai / M2i))) =
        (s * (ai / M2i)) * ((S * aj - k1 * M1j) / M2j) := fun _ _ _ _ _ _ _ _ _ h1 h2 ↦ by
    field_simp
  rw [halg _ (seqJacobiScale α j) _ _ _ _ _ _ _ hM2i hM2j, matF_of_lt_pref hα i j]
  field_simp [hM1i, hM2j]

/-- Symmetry of the one-body Jacobi interaction matrix `matF`. -/
theorem matF_symm {N : ℕ} (α k : Fin N → ℝ) (i j : Fin (N - 1)) :
    matF α k i j = matF α k j i := by
  simpa only [star_trivial] using (isHermitian_matF α k).apply j i

/-- Closed-form super-diagonal (`i < j`) matrix elements of $\mathbb{F}$. -/
theorem matF_of_gt {N : ℕ} {α : Fin N → ℝ} (hα : ∀ a, 0 < α a) (k : Fin N → ℝ)
    (i j : Fin (N - 1)) (hij : i < j) :
    matF α k i j =
      gammaF α j i *
        (((∑ l ∈ Iic ⟨i.1, by omega⟩, k l) * α ⟨i.1 + 1, by omega⟩ -
            k ⟨i.1 + 1, by omega⟩ * seqJacobiPartialSum α (i.1 + 1)) /
          (seqJacobiPartialSum α (i.1 + 2) * seqJacobiPartialSum α (j.1 + 1))) := by
  rw [matF_symm, matF_of_lt hα k j i hij]

/-! ### 4. Matrix Elements of $\mathbb{G}$ and the Sharp Diagonal Formula -/

private lemma B_sub_lt_lt {N : ℕ} (α : Fin N → ℝ) (i : Fin (N - 1)) {a b : Fin N}
    (ha : a.1 < i.1 + 1) (hb : b.1 < i.1 + 1) : seqJacobiB α a i - seqJacobiB α b i = 0 := by
  rw [seqJacobiB_apply_le α (Nat.lt_succ_iff.mp ha),
    seqJacobiB_apply_le α (Nat.lt_succ_iff.mp hb), sub_self]

private lemma B_sub_gt {N : ℕ} (α : Fin N → ℝ) (i : Fin (N - 1)) {a b : Fin N} (hab : a < b)
    (ha : i.1 + 1 < a.1) : seqJacobiB α a i - seqJacobiB α b i = 0 := by
  rw [seqJacobiB_apply_gt α ha, seqJacobiB_apply_gt α (ha.trans (Fin.lt_def.mp hab)), sub_self]

private lemma B_sub_lt_eq {N : ℕ} (α : Fin N → ℝ) (i : Fin (N - 1))
    (hM2 : seqJacobiPartialSum α (i.1 + 2) ≠ 0) {a : Fin N} (ha : a.1 < i.1 + 1) :
    seqJacobiB α a i - seqJacobiB α ⟨i.1 + 1, by omega⟩ i = 1 := by
  rw [seqJacobiB_apply_le α (Nat.lt_succ_iff.mp ha), seqJacobiB_apply_succ α rfl]
  field_simp [hM2]; rw [seqJacobiPartialSum_succ α (by omega : i.1 + 1 < N)]; ring

private lemma B_sub_lt_gt {N : ℕ} (α : Fin N → ℝ) (i : Fin (N - 1)) {a b : Fin N}
    (ha : a.1 < i.1 + 1) (hb : i.1 + 1 < b.1) :
    seqJacobiB α a i - seqJacobiB α b i =
      α ⟨i.1 + 1, by omega⟩ / seqJacobiPartialSum α (i.1 + 2) := by
  rw [seqJacobiB_apply_le α (Nat.lt_succ_iff.mp ha), seqJacobiB_apply_gt α hb, sub_zero]

private lemma B_sub_eq_gt {N : ℕ} (α : Fin N → ℝ) (i : Fin (N - 1)) {b : Fin N}
    (hb : i.1 + 1 < b.1) :
    seqJacobiB α ⟨i.1 + 1, by omega⟩ i - seqJacobiB α b i =
      -(seqJacobiPartialSum α (i.1 + 1) / seqJacobiPartialSum α (i.1 + 2)) := by
  rw [seqJacobiB_apply_succ α rfl, seqJacobiB_apply_gt α hb, sub_zero]

private lemma sum_pair_split_diag {N : ℕ} (k : Fin N) (F : Fin N → Fin N → ℝ)
    (h1 : ∀ a b, a < b → k < a → F a b = 0) (h2 : ∀ a b, a < b → b < k → F a b = 0) :
    ∑ a : Fin N, ∑ b ∈ Ioi a, F a b =
      (∑ a ∈ Iio k, F a k) + (∑ a ∈ Iio k, ∑ b ∈ Ioi k, F a b) + ∑ b ∈ Ioi k, F k b := by
  rw [sum_fin_split_at k]
  have hlow : ∑ a ∈ Iio k, ∑ b ∈ Ioi a, F a b =
      (∑ a ∈ Iio k, F a k) + ∑ a ∈ Iio k, ∑ b ∈ Ioi k, F a b := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a ha ↦ sum_Ioi_split_at (mem_Iio.mp ha) (F a) (h2 a)
  have hhi : ∑ a ∈ Ioi k, ∑ b ∈ Ioi a, F a b = 0 :=
    sum_eq_zero fun a ha ↦ sum_eq_zero fun b hb ↦ h1 a b (mem_Ioi.mp hb) (mem_Ioi.mp ha)
  rw [hlow, hhi, add_zero]

private lemma matG_diag_alg {M1 M2 a S1 S2 S3 : ℝ} (hM1 : M1 ≠ 0) (hM2 : M2 ≠ 0) (ha : a ≠ 0)
    (hsucc : M2 = M1 + a) :
    M2 / (M1 * a) * (S1 + (a / M2) ^ 2 * S2 + (M1 / M2) ^ 2 * S3) =
      (S1 + S2) / M1 - (S3 + S2) / M2 + S1 / a + S3 / a := by
  subst hsucc; field_simp; ring

/-- Sharp closed-form diagonal matrix elements of $\mathbb{G}$, with the fourth sum taken over
strictly greater indices `l > i + 1` (1-based $l = i + 2, \ldots, N$). -/
theorem matG_diag {N : ℕ} {α : Fin N → ℝ} (hα : ∀ a, 0 < α a) (g : Fin N → Fin N → ℝ)
    (i : Fin (N - 1)) :
    matG α g i i =
      (∑ m ∈ Ici ⟨i.1 + 1, by omega⟩, ∑ l ∈ Iic ⟨i.1, by omega⟩, g l m) /
          seqJacobiPartialSum α (i.1 + 1) -
        (∑ m ∈ Ioi ⟨i.1 + 1, by omega⟩, ∑ l ∈ Iic ⟨i.1 + 1, by omega⟩, g l m) /
          seqJacobiPartialSum α (i.1 + 2) +
        (∑ l ∈ Iic ⟨i.1, by omega⟩, g l ⟨i.1 + 1, by omega⟩) / α ⟨i.1 + 1, by omega⟩ +
        (∑ l ∈ Ioi ⟨i.1 + 1, by omega⟩, g ⟨i.1 + 1, by omega⟩ l) /
          α ⟨i.1 + 1, by omega⟩ := by
  have hN : 0 < N := by have := i.isLt; omega
  have hM1 := seqJacobiPartialSum_ne_zero hα (by omega : 0 < i.1 + 1) hN
  have hM2 := seqJacobiPartialSum_ne_zero hα (by omega : 0 < i.1 + 2) hN
  have ha : α ⟨i.1 + 1, by omega⟩ ≠ 0 := (hα _).ne'
  let F : Fin N → Fin N → ℝ := fun a b ↦
    g a b * (seqJacobiB α a i - seqJacobiB α b i) * (seqJacobiB α a i - seqJacobiB α b i)
  have hsplit := sum_pair_split_diag (⟨i.1 + 1, by omega⟩ : Fin N) F
    (fun a b hab ha1 ↦ by simp [F, B_sub_gt α i hab (Fin.lt_def.mp ha1)])
    (fun a b hab hb1 ↦ by
      simp [F, B_sub_lt_lt α i (Fin.lt_def.mp (hab.trans hb1)) (Fin.lt_def.mp hb1)])
  rw [finset_Iio_succ_eq_Iic] at hsplit
  have hT1 : ∑ a ∈ Iic (⟨i.1, by omega⟩ : Fin N), F a ⟨i.1 + 1, by omega⟩ =
      ∑ l ∈ Iic (⟨i.1, by omega⟩ : Fin N), g l ⟨i.1 + 1, by omega⟩ := sum_congr rfl fun l hl ↦ by
    simp only [F, B_sub_lt_eq α i hM2 (Nat.lt_succ_of_le (Fin.le_def.mp (mem_Iic.mp hl))), mul_one]
  have hT2 : ∑ a ∈ Iic (⟨i.1, by omega⟩ : Fin N),
      ∑ b ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N), F a b =
      (α ⟨i.1 + 1, by omega⟩ / seqJacobiPartialSum α (i.1 + 2)) ^ 2 *
        ∑ m ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N), ∑ l ∈ Iic (⟨i.1, by omega⟩ : Fin N), g l m := by
    rw [sum_comm, mul_sum]; refine sum_congr rfl fun m hm ↦ ?_
    rw [mul_sum]; refine sum_congr rfl fun l hl ↦ ?_
    simp only [F, B_sub_lt_gt α i (Nat.lt_succ_of_le (Fin.le_def.mp (mem_Iic.mp hl)))
      (Fin.lt_def.mp (mem_Ioi.mp hm))]; ring
  have hT3 : ∑ b ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N), F ⟨i.1 + 1, by omega⟩ b =
      (seqJacobiPartialSum α (i.1 + 1) / seqJacobiPartialSum α (i.1 + 2)) ^ 2 *
        ∑ l ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N), g ⟨i.1 + 1, by omega⟩ l := by
    rw [mul_sum]; refine sum_congr rfl fun m hm ↦ ?_
    simp only [F, B_sub_eq_gt α i (Fin.lt_def.mp (mem_Ioi.mp hm))]; ring
  have hS1 := sum_Ici_eq_add_Ioi (⟨i.1 + 1, by omega⟩ : Fin N)
    (fun m ↦ ∑ l ∈ Iic (⟨i.1, by omega⟩ : Fin N), g l m)
  have hS2 : ∑ m ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N),
      ∑ l ∈ Iic (⟨i.1 + 1, by omega⟩ : Fin N), g l m =
      (∑ l ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N), g ⟨i.1 + 1, by omega⟩ l) +
        ∑ m ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N), ∑ l ∈ Iic (⟨i.1, by omega⟩ : Fin N), g l m := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun m _ ↦ sum_Iic_succ_eq_add_Iic i (fun l ↦ g l m)
  rw [matG_apply, ← sq, seqJacobiScale_sq hα i]
  change seqJacobiPartialSum α (i.1 + 2) /
      (seqJacobiPartialSum α (i.1 + 1) * α ⟨i.1 + 1, by omega⟩) *
      (∑ a : Fin N, ∑ b ∈ Ioi a, F a b) = _
  rw [hsplit, hT1, hT2, hT3, hS1, hS2]
  exact matG_diag_alg hM1 hM2 ha (seqJacobiPartialSum_succ α (by omega : i.1 + 1 < N))

/-- Exact discrepancy between the literal printed diagonal formula for $\mathbb{G}$ (whose fourth
sum starts at `i₁`) and `matG α g i i`: they differ by `g i₁ i₁ / α i₁`. -/
theorem matG_diag_literal_eq_add {N : ℕ} {α : Fin N → ℝ} (hα : ∀ a, 0 < α a)
    (g : Fin N → Fin N → ℝ) (i : Fin (N - 1)) :
    matG α g i i + g ⟨i.1 + 1, by omega⟩ ⟨i.1 + 1, by omega⟩ / α ⟨i.1 + 1, by omega⟩ =
      (∑ m ∈ Ici ⟨i.1 + 1, by omega⟩, ∑ l ∈ Iic ⟨i.1, by omega⟩, g l m) /
          seqJacobiPartialSum α (i.1 + 1) -
        (∑ m ∈ Ioi ⟨i.1 + 1, by omega⟩, ∑ l ∈ Iic ⟨i.1 + 1, by omega⟩, g l m) /
          seqJacobiPartialSum α (i.1 + 2) +
        (∑ l ∈ Iic ⟨i.1, by omega⟩, g l ⟨i.1 + 1, by omega⟩) / α ⟨i.1 + 1, by omega⟩ +
        (∑ l ∈ Ici ⟨i.1 + 1, by omega⟩, g ⟨i.1 + 1, by omega⟩ l) / α ⟨i.1 + 1, by omega⟩ := by
  rw [matG_diag hα g i, sum_Ici_eq_add_Ioi ⟨i.1 + 1, by omega⟩ (g ⟨i.1 + 1, by omega⟩), add_div]
  ring

/-- The literal printed diagonal formula for $\mathbb{G}$ holds whenever `g i₁ i₁ = 0`. -/
theorem matG_diag_literal_of_diag_zero {N : ℕ} {α : Fin N → ℝ} (hα : ∀ a, 0 < α a)
    (g : Fin N → Fin N → ℝ) (i : Fin (N - 1))
    (hg : g ⟨i.1 + 1, by omega⟩ ⟨i.1 + 1, by omega⟩ = 0) :
    matG α g i i =
      (∑ m ∈ Ici ⟨i.1 + 1, by omega⟩, ∑ l ∈ Iic ⟨i.1, by omega⟩, g l m) /
          seqJacobiPartialSum α (i.1 + 1) -
        (∑ m ∈ Ioi ⟨i.1 + 1, by omega⟩, ∑ l ∈ Iic ⟨i.1 + 1, by omega⟩, g l m) /
          seqJacobiPartialSum α (i.1 + 2) +
        (∑ l ∈ Iic ⟨i.1, by omega⟩, g l ⟨i.1 + 1, by omega⟩) / α ⟨i.1 + 1, by omega⟩ +
        (∑ l ∈ Ici ⟨i.1 + 1, by omega⟩, g ⟨i.1 + 1, by omega⟩ l) / α ⟨i.1 + 1, by omega⟩ := by
  have h := matG_diag_literal_eq_add hα g i; rw [hg, zero_div, add_zero] at h; exact h

/-- Concrete two-body counterexample (`N = 2`, `α = ![1, 1]`, symmetric `g = fun _ _ ↦ 1`) showing
that the literal printed fourth sum over `Finset.Ici i₁` disagrees with `matG α g 0 0`. -/
theorem matG_diag_literal_counterexample :
    let α : Fin 2 → ℝ := ![1, 1]
    let g : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let i : Fin (2 - 1) := 0
    (∀ a, 0 < α a) ∧ (∀ a b, g a b = g b a) ∧
      matG α g i i ≠
        (∑ m ∈ Ici ⟨i.1 + 1, by omega⟩, ∑ l ∈ Iic ⟨i.1, by omega⟩, g l m) /
            seqJacobiPartialSum α (i.1 + 1) -
          (∑ m ∈ Ioi ⟨i.1 + 1, by omega⟩, ∑ l ∈ Iic ⟨i.1 + 1, by omega⟩, g l m) /
            seqJacobiPartialSum α (i.1 + 2) +
          (∑ l ∈ Iic ⟨i.1, by omega⟩, g l ⟨i.1 + 1, by omega⟩) / α ⟨i.1 + 1, by omega⟩ +
          (∑ l ∈ Ici ⟨i.1 + 1, by omega⟩, g ⟨i.1 + 1, by omega⟩ l) / α ⟨i.1 + 1, by omega⟩ := by
  intro α g i
  have hα : ∀ a, 0 < α a := fun a ↦ by fin_cases a <;> simp [α]
  refine ⟨hα, fun _ _ ↦ rfl, fun heq ↦ ?_⟩
  have hdiff := matG_diag_literal_eq_add hα g i
  rw [← heq] at hdiff
  have hval : g ⟨i.1 + 1, by omega⟩ ⟨i.1 + 1, by omega⟩ / α ⟨i.1 + 1, by omega⟩ = 1 := by
    simp [α, g, i]
  linarith

private lemma sum_pair_split_off {N : ℕ} {k₁ k₂ : Fin N} (hk : k₁ < k₂) (F : Fin N → Fin N → ℝ)
    (h1 : ∀ a b, a < b → k₁ < a → F a b = 0) (h2 : ∀ a b, a < b → b < k₂ → F a b = 0) :
    ∑ a : Fin N, ∑ b ∈ Ioi a, F a b =
      (∑ a ∈ Iio k₁, F a k₂) + (∑ a ∈ Iio k₁, ∑ b ∈ Ioi k₂, F a b) +
        F k₁ k₂ + ∑ b ∈ Ioi k₂, F k₁ b := by
  rw [sum_fin_split_at k₁]
  have hlow : ∑ a ∈ Iio k₁, ∑ b ∈ Ioi a, F a b =
      (∑ a ∈ Iio k₁, F a k₂) + ∑ a ∈ Iio k₁, ∑ b ∈ Ioi k₂, F a b := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a ha ↦ sum_Ioi_split_at ((mem_Iio.mp ha).trans hk) (F a) (h2 a)
  have hhi : ∑ a ∈ Ioi k₁, ∑ b ∈ Ioi a, F a b = 0 :=
    sum_eq_zero fun a ha ↦ sum_eq_zero fun b hb ↦ h1 a b (mem_Ioi.mp hb) (mem_Ioi.mp ha)
  rw [hlow, sum_Ioi_split_at hk (F k₁) (h2 k₁), hhi, add_zero]; ring

private lemma matG_of_lt_alg {s M1i M2i M1j M2j ai aj T1 T2 T3 T4 : ℝ}
    (hM2i : M2i ≠ 0) (hM2j : M2j ≠ 0) (hsucc : M2i = M1i + ai) :
    s * (aj / M2j * T1 + ai * aj / (M2i * M2j) * T2 - M1j / M2j * T3 -
        ai * M1j / (M2i * M2j) * T4) =
      s / (M2i * M2j) *
        (aj * M1i * T1 - ai * M1j * T4 + ai * aj * (T1 + T2) - M2i * M1j * T3) := by
  subst hsucc; field_simp; ring

/-- Closed-form sub-diagonal (`j < i`) matrix elements of $\mathbb{G}$. -/
theorem matG_of_lt {N : ℕ} {α : Fin N → ℝ} (hα : ∀ a, 0 < α a) (g : Fin N → Fin N → ℝ)
    (i j : Fin (N - 1)) (hji : j < i) :
    matG α g i j =
      gammaG α i j *
        (α ⟨j.1 + 1, by omega⟩ * seqJacobiPartialSum α (i.1 + 1) *
            (∑ l ∈ Iic ⟨j.1, by omega⟩, g l ⟨i.1 + 1, by omega⟩) -
          α ⟨i.1 + 1, by omega⟩ * seqJacobiPartialSum α (j.1 + 1) *
            (∑ l ∈ Ioi ⟨i.1 + 1, by omega⟩, g ⟨j.1 + 1, by omega⟩ l) +
          α ⟨i.1 + 1, by omega⟩ * α ⟨j.1 + 1, by omega⟩ *
            (∑ m ∈ Ici ⟨i.1 + 1, by omega⟩, ∑ l ∈ Iic ⟨j.1, by omega⟩, g l m) -
          seqJacobiPartialSum α (i.1 + 2) * seqJacobiPartialSum α (j.1 + 1) *
            g ⟨j.1 + 1, by omega⟩ ⟨i.1 + 1, by omega⟩) := by
  have hN : 0 < N := by have := i.isLt; omega
  have hM2i := seqJacobiPartialSum_ne_zero hα (by omega : 0 < i.1 + 2) hN
  have hM2j := seqJacobiPartialSum_ne_zero hα (by omega : 0 < j.1 + 2) hN
  have hij' : j.1 < i.1 := Fin.lt_def.mp hji
  have hlt : (⟨j.1 + 1, by omega⟩ : Fin N) < ⟨i.1 + 1, by omega⟩ :=
    Fin.lt_def.mpr (by dsimp; omega)
  let F : Fin N → Fin N → ℝ := fun a b ↦
    g a b * (seqJacobiB α a i - seqJacobiB α b i) * (seqJacobiB α a j - seqJacobiB α b j)
  have hsplit := sum_pair_split_off hlt F
    (fun a b hab ha ↦ by simp [F, B_sub_gt α j hab (Fin.lt_def.mp ha)])
    (fun a b hab hb ↦ by
      simp [F, B_sub_lt_lt α i (Fin.lt_def.mp (hab.trans hb)) (Fin.lt_def.mp hb)])
  rw [finset_Iio_succ_eq_Iic] at hsplit
  have hT1 : ∑ a ∈ Iic (⟨j.1, by omega⟩ : Fin N), F a ⟨i.1 + 1, by omega⟩ =
      (α ⟨j.1 + 1, by omega⟩ / seqJacobiPartialSum α (j.1 + 2)) *
        ∑ l ∈ Iic (⟨j.1, by omega⟩ : Fin N), g l ⟨i.1 + 1, by omega⟩ := by
    rw [mul_sum]; refine sum_congr rfl fun l hl ↦ ?_
    have hl_le : l.1 ≤ j.1 := Fin.le_def.mp (mem_Iic.mp hl)
    have hd1 := B_sub_lt_eq α i hM2i (a := l) (by omega)
    have hd2 := B_sub_lt_gt α j (a := l) (b := ⟨i.1 + 1, by omega⟩) (by omega) (by dsimp; omega)
    simp only [F, hd1, hd2]; ring
  have hT2 : ∑ a ∈ Iic (⟨j.1, by omega⟩ : Fin N),
      ∑ b ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N), F a b =
      (α ⟨i.1 + 1, by omega⟩ * α ⟨j.1 + 1, by omega⟩ /
          (seqJacobiPartialSum α (i.1 + 2) * seqJacobiPartialSum α (j.1 + 2))) *
        ∑ m ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N), ∑ l ∈ Iic (⟨j.1, by omega⟩ : Fin N), g l m := by
    rw [sum_comm, mul_sum]; refine sum_congr rfl fun m hm ↦ ?_
    rw [mul_sum]; refine sum_congr rfl fun l hl ↦ ?_
    have hl_le : l.1 ≤ j.1 := Fin.le_def.mp (mem_Iic.mp hl)
    have hm1 : i.1 + 1 < m.1 := Fin.lt_def.mp (mem_Ioi.mp hm)
    have hd1 := B_sub_lt_gt α i (a := l) (b := m) (by omega) hm1
    have hd2 := B_sub_lt_gt α j (a := l) (b := m) (by omega) (by omega)
    simp only [F, hd1, hd2]; ring
  have hT3 : F ⟨j.1 + 1, by omega⟩ ⟨i.1 + 1, by omega⟩ =
      -(seqJacobiPartialSum α (j.1 + 1) / seqJacobiPartialSum α (j.1 + 2)) *
        g ⟨j.1 + 1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by
    have hd1 := B_sub_lt_eq α i hM2i (a := ⟨j.1 + 1, by omega⟩) (by dsimp; omega)
    have hd2 := B_sub_eq_gt α j (b := ⟨i.1 + 1, by omega⟩) (by dsimp; omega)
    simp only [F, hd1, hd2]; ring
  have hT4 : ∑ b ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N), F ⟨j.1 + 1, by omega⟩ b =
      -((α ⟨i.1 + 1, by omega⟩ * seqJacobiPartialSum α (j.1 + 1)) /
          (seqJacobiPartialSum α (i.1 + 2) * seqJacobiPartialSum α (j.1 + 2))) *
        ∑ l ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N), g ⟨j.1 + 1, by omega⟩ l := by
    rw [mul_sum]; refine sum_congr rfl fun m hm ↦ ?_
    have hm1 : i.1 + 1 < m.1 := Fin.lt_def.mp (mem_Ioi.mp hm)
    have hd1 := B_sub_lt_gt α i (a := ⟨j.1 + 1, by omega⟩) (b := m) (by dsimp; omega) hm1
    have hd2 := B_sub_eq_gt α j (b := m) (by omega)
    simp only [F, hd1, hd2]; ring
  rw [matG_apply, gammaG_eq_scale_mul_div hα]
  change seqJacobiScale α i * seqJacobiScale α j * (∑ a : Fin N, ∑ b ∈ Ioi a, F a b) = _
  rw [hsplit, hT1, hT2, hT3, hT4, sum_Ici_eq_add_Ioi (⟨i.1 + 1, by omega⟩ : Fin N)
    (fun m ↦ ∑ l ∈ Iic (⟨j.1, by omega⟩ : Fin N), g l m)]
  simpa only [sub_eq_add_neg, neg_mul] using
    matG_of_lt_alg (s := seqJacobiScale α i * seqJacobiScale α j)
      (M1i := seqJacobiPartialSum α (i.1 + 1)) (M2i := seqJacobiPartialSum α (i.1 + 2))
      (M1j := seqJacobiPartialSum α (j.1 + 1)) (M2j := seqJacobiPartialSum α (j.1 + 2))
      (ai := α ⟨i.1 + 1, by omega⟩) (aj := α ⟨j.1 + 1, by omega⟩)
      (T1 := ∑ l ∈ Iic (⟨j.1, by omega⟩ : Fin N), g l ⟨i.1 + 1, by omega⟩)
      (T2 := ∑ m ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N), ∑ l ∈ Iic (⟨j.1, by omega⟩ : Fin N), g l m)
      (T3 := g ⟨j.1 + 1, by omega⟩ ⟨i.1 + 1, by omega⟩)
      (T4 := ∑ l ∈ Ioi (⟨i.1 + 1, by omega⟩ : Fin N), g ⟨j.1 + 1, by omega⟩ l)
      hM2i hM2j (seqJacobiPartialSum_succ α (by omega : i.1 + 1 < N))

/-- Symmetry of the two-body Jacobi interaction matrix `matG`. -/
theorem matG_symm {N : ℕ} (α : Fin N → ℝ) (g : Fin N → Fin N → ℝ) (i j : Fin (N - 1)) :
    matG α g i j = matG α g j i := by
  simpa only [star_trivial] using (isHermitian_matG α g).apply j i

/-- Closed-form super-diagonal (`i < j`) matrix elements of $\mathbb{G}$. -/
theorem matG_of_gt {N : ℕ} {α : Fin N → ℝ} (hα : ∀ a, 0 < α a) (g : Fin N → Fin N → ℝ)
    (i j : Fin (N - 1)) (hij : i < j) :
    matG α g i j =
      gammaG α j i *
        (α ⟨i.1 + 1, by omega⟩ * seqJacobiPartialSum α (j.1 + 1) *
            (∑ l ∈ Iic ⟨i.1, by omega⟩, g l ⟨j.1 + 1, by omega⟩) -
          α ⟨j.1 + 1, by omega⟩ * seqJacobiPartialSum α (i.1 + 1) *
            (∑ l ∈ Ioi ⟨j.1 + 1, by omega⟩, g ⟨i.1 + 1, by omega⟩ l) +
          α ⟨j.1 + 1, by omega⟩ * α ⟨i.1 + 1, by omega⟩ *
            (∑ m ∈ Ici ⟨j.1 + 1, by omega⟩, ∑ l ∈ Iic ⟨i.1, by omega⟩, g l m) -
          seqJacobiPartialSum α (j.1 + 2) * seqJacobiPartialSum α (i.1 + 1) *
            g ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩) := by
  rw [matG_symm, matG_of_lt hα g j i hij]

/-! ### 5. Concrete Three-Body Non-Vacuity Evaluations -/

private lemma alpha3_pos : ∀ a : Fin 3, 0 < (![1, 2, 3] : Fin 3 → ℝ) a := fun a ↦ by
  fin_cases a <;> norm_num

private lemma partialSum_alpha3 :
    seqJacobiPartialSum (![1, 2, 3] : Fin 3 → ℝ) 1 = 1 ∧
      seqJacobiPartialSum (![1, 2, 3] : Fin 3 → ℝ) 2 = 3 ∧
      seqJacobiPartialSum (![1, 2, 3] : Fin 3 → ℝ) 3 = 6 := by
  simp only [seqJacobiPartialSum_def, Fin.sum_univ_three]; norm_num

/-- Concrete three-body verification of `gammaF_pos` and evaluation `gammaF ![1, 2, 3] 1 0`. -/
theorem gammaF_three_eval :
    (∀ i j : Fin 2, 0 < gammaF (![1, 2, 3] : Fin 3 → ℝ) i j) ∧
      gammaF (![1, 2, 3] : Fin 3 → ℝ) 1 0 = 3 / 2 := by
  refine ⟨fun i j ↦ gammaF_pos alpha3_pos i j, ?_⟩
  rcases partialSum_alpha3 with ⟨h1, h2, h3⟩
  rw [gammaF_apply]; dsimp; rw [h1, h2, h3]
  rw [show (3 * 3 * 3 : ℝ) / (6 * 1 * 2) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Concrete three-body verification of `gammaG_pos` and evaluation `gammaG ![1, 2, 3] 1 0`. -/
theorem gammaG_three_eval :
    (∀ i j : Fin 2, 0 < gammaG (![1, 2, 3] : Fin 3 → ℝ) i j) ∧
      gammaG (![1, 2, 3] : Fin 3 → ℝ) 1 0 = 1 / 18 := by
  refine ⟨fun i j ↦ gammaG_pos alpha3_pos i j, ?_⟩
  rcases partialSum_alpha3 with ⟨h1, h2, h3⟩
  rw [gammaG_apply]; dsimp; rw [h1, h2, h3, ← Real.sqrt_mul (by norm_num)]; norm_num

/-- Concrete three-body evaluations verifying `matF_diag` and `matF_of_lt` on `α = ![1, 2, 3]`. -/
theorem matF_three_eval :
    let α : Fin 3 → ℝ := ![1, 2, 3]
    let k : Fin 3 → ℝ := ![1, 4, 9]
    matF α k 0 0 = 4 / 3 ∧ matF α k 1 1 = 7 / 3 ∧ matF α k 1 0 = -1 / 3 := by
  intro α k
  rcases partialSum_alpha3 with ⟨h1, h2, h3⟩
  rw [matF_diag alpha3_pos k 0, matF_diag alpha3_pos k 1,
    matF_of_lt alpha3_pos k 1 0 (by decide), gammaF_three_eval.2]
  dsimp; rw [h1, h2, h3, show Iic (0 : Fin 3) = {0} from by decide,
    show Iic (1 : Fin 3) = {0, 1} from by decide]
  simp only [sum_pair (by decide : (0 : Fin 3) ≠ 1), sum_singleton]
  refine ⟨by norm_num [α, k], by norm_num [α, k], by norm_num [α, k]⟩

/-- Concrete three-body evaluations verifying `matG_diag` and `matG_of_lt` on `α = ![1, 2, 3]`. -/
theorem matG_three_eval :
    let α : Fin 3 → ℝ := ![1, 2, 3]
    let g : Fin 3 → Fin 3 → ℝ := ![![0, 1, 2], ![1, 0, 5], ![2, 5, 0]]
    matG α g 0 0 = 11 / 3 ∧ matG α g 1 1 = 14 / 3 ∧ matG α g 1 0 = -1 / 3 := by
  intro α g
  rcases partialSum_alpha3 with ⟨h1, h2, h3⟩
  rw [matG_diag alpha3_pos g 0, matG_diag alpha3_pos g 1,
    matG_of_lt alpha3_pos g 1 0 (by decide), gammaG_three_eval.2]
  dsimp; rw [h1, h2, h3, show Iic (0 : Fin 3) = {0} from by decide,
    show Iic (1 : Fin 3) = {0, 1} from by decide, show Ici (1 : Fin 3) = {1, 2} from by decide,
    show Ioi (1 : Fin 3) = {2} from by decide, show Ici (2 : Fin 3) = {2} from by decide,
    show Ioi (2 : Fin 3) = ∅ from by decide]
  simp only [sum_pair (by decide : (1 : Fin 3) ≠ 2), sum_pair (by decide : (0 : Fin 3) ≠ 1),
    sum_singleton, sum_empty]
  refine ⟨by norm_num [α, g], by norm_num [α, g], by norm_num [α, g]⟩

end Papers.arxiv_2108_05171
