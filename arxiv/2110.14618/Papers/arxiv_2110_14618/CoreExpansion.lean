module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang-An Nguyen, "The
   $\mathfrak{gl}_2$-Skein Module of Lens Spaces via the Torus and Solid Torus",
   arXiv:2110.14618, https://arxiv.org/abs/2110.14618. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14618.Defs

/-!
# Coprimality, Core-Degree Filtration, Highest-Power Expansion, and Errata Disproofs

This module formalizes the coprimality lemma, bounded-core-degree submodules, highest-power
expansion of the projected torus curves $x_{m,n} = \pi((m,n)_T)$ in $G_t(S^1 \times \mathbb{D})$,
and compiling counterexamples to two statements in the source preprint under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_14618.gluing_isCoprime`,
  `Papers.arxiv_2110_14618.gluing_coprime_linear_comb`
- `Papers.arxiv_2110_14618.coreDegreeLe`, `Papers.arxiv_2110_14618.coreDegreeLt`
  and their monotonicity, multiplication, finite-sum, and coefficient-vanishing API
- `Papers.arxiv_2110_14618.projX_step_pos`, `Papers.arxiv_2110_14618.projX_step_neg`
- `Papers.arxiv_2110_14618.projX_mem_coreDegreeLe`,
  `Papers.arxiv_2110_14618.projX_eq_finset_sum`
- `Papers.arxiv_2110_14618.projX_sub_leading_mem_coreDegreeLt`,
  `Papers.arxiv_2110_14618.core_eq_scaled_projX_add_lower`,
  `Papers.arxiv_2110_14618.core_eq_scaled_projX_add_lower_ratFunc`
- `Papers.arxiv_2110_14618.highest_power_part2_unscaled_counterexample`,
  `Papers.arxiv_2110_14618.highest_power_part2_unscaled_finset_counterexample`,
  `Papers.arxiv_2110_14618.solid_torus_opposite_sign_mul_counterexample`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.14618`):
- Lemma `` (`main.tex:1753-1775`): `gluing_isCoprime`,
  `gluing_coprime_linear_comb`.
- Lemma `` (`main.tex:1778-1822`): `coreDegreeLe`, `coreDegreeLt`,
  `projX_mem_coreDegreeLe`, `projX_eq_finset_sum`, `projX_sub_leading_mem_coreDegreeLt`,
  `core_eq_scaled_projX_add_lower`, `core_eq_scaled_projX_add_lower_ratFunc`.
- Errata counterexamples (`main.tex:1786-1790` and `` at `main.tex:813`):
  `highest_power_part2_unscaled_counterexample`,
  `highest_power_part2_unscaled_finset_counterexample`,
  `solid_torus_opposite_sign_mul_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for details on the missing leading scalar factor in the
unscaled second half of the highest-power expansion and on the sign condition in the solid-torus
core multiplication formula.
-/

public section

namespace Papers.arxiv_2110_14618

open KnotTheory

/-! ### 1. Gluing-Matrix Coprimality -/

section Coprime

/-- The first-row entries $a, p$ of a lens-space gluing matrix with determinant $-1$ are
coprime integers. -/
theorem gluing_isCoprime (a p b q : ℤ) (hdet : (gluingMatrix a p b q).det = -1) :
    IsCoprime a p := by
  refine ⟨-q, b, ?_⟩
  rw [gluingMatrix_det] at hdet
  linarith

/-- Every integer $n$ can be written as an integer linear combination $m a + k p$ of the
first-row entries $a, p$ of a gluing matrix with determinant $-1$. -/
theorem gluing_coprime_linear_comb (a p b q : ℤ) (hdet : (gluingMatrix a p b q).det = -1)
    (n : ℤ) : ∃ m k : ℤ, n = m * a + k * p := by
  rcases gluing_isCoprime a p b q hdet with ⟨x, y, hxy⟩
  refine ⟨n * x, n * y, ?_⟩
  linear_combination -n * hxy

end Coprime

/-! ### 2. Submodules of Bounded Core Degree -/

section CoreDegree

variable (R : Type*) [CommRing R]

/-- The $R$-submodule of `GL2SolidTorusSkein R` spanned by core-wedge products
$(i) * \wedge^{(j)}$ with $|i| \le d$. -/
noncomputable def coreDegreeLe (d : ℕ) : Submodule R (GL2SolidTorusSkein R) :=
  Submodule.span R
    {u | ∃ (i j : ℤ), |i| ≤ (d : ℤ) ∧
      u = GL2SolidTorusSkein.core R i * GL2SolidTorusSkein.wedge R j}

/-- Definitional formula for `coreDegreeLe`. -/
theorem coreDegreeLe_def (d : ℕ) :
    coreDegreeLe R d =
      Submodule.span R
        {u | ∃ (i j : ℤ), |i| ≤ (d : ℤ) ∧
          u = GL2SolidTorusSkein.core R i * GL2SolidTorusSkein.wedge R j} := by rfl

/-- The $R$-submodule of `GL2SolidTorusSkein R` spanned by core-wedge products
$(i) * \wedge^{(j)}$ with $|i| < d$. -/
noncomputable def coreDegreeLt (d : ℕ) : Submodule R (GL2SolidTorusSkein R) :=
  Submodule.span R
    {u | ∃ (i j : ℤ), |i| < (d : ℤ) ∧
      u = GL2SolidTorusSkein.core R i * GL2SolidTorusSkein.wedge R j}

/-- Definitional formula for `coreDegreeLt`. -/
theorem coreDegreeLt_def (d : ℕ) :
    coreDegreeLt R d =
      Submodule.span R
        {u | ∃ (i j : ℤ), |i| < (d : ℤ) ∧
          u = GL2SolidTorusSkein.core R i * GL2SolidTorusSkein.wedge R j} := by rfl

/-- Generator membership in `coreDegreeLe`. -/
theorem core_mul_wedge_mem_coreDegreeLe {d : ℕ} {i j : ℤ} (hi : |i| ≤ (d : ℤ)) :
    GL2SolidTorusSkein.core R i * GL2SolidTorusSkein.wedge R j ∈ coreDegreeLe R d := by
  rw [coreDegreeLe_def]
  exact Submodule.subset_span ⟨i, j, hi, rfl⟩

/-- Generator membership in `coreDegreeLt`. -/
theorem core_mul_wedge_mem_coreDegreeLt {d : ℕ} {i j : ℤ} (hi : |i| < (d : ℤ)) :
    GL2SolidTorusSkein.core R i * GL2SolidTorusSkein.wedge R j ∈ coreDegreeLt R d := by
  rw [coreDegreeLt_def]
  exact Submodule.subset_span ⟨i, j, hi, rfl⟩

/-- A core curve $(i)$ lies in `coreDegreeLe R d` whenever $|i| \le d$. -/
theorem core_mem_coreDegreeLe {d : ℕ} {i : ℤ} (hi : |i| ≤ (d : ℤ)) :
    GL2SolidTorusSkein.core R i ∈ coreDegreeLe R d := by
  simpa using core_mul_wedge_mem_coreDegreeLe R (j := 0) hi

/-- A core curve $(i)$ lies in `coreDegreeLt R d` whenever $|i| < d$. -/
theorem core_mem_coreDegreeLt {d : ℕ} {i : ℤ} (hi : |i| < (d : ℤ)) :
    GL2SolidTorusSkein.core R i ∈ coreDegreeLt R d := by
  simpa using core_mul_wedge_mem_coreDegreeLt R (j := 0) hi

/-- The unit element $1$ lies in `coreDegreeLe R d` for every $d$. -/
theorem one_mem_coreDegreeLe (d : ℕ) : (1 : GL2SolidTorusSkein R) ∈ coreDegreeLe R d := by
  simpa using core_mem_coreDegreeLe R (d := d) (i := 0) (by positivity)

/-- A monomial $u^k w^l$ lies in `coreDegreeLe R d` whenever $k \le d$. -/
theorem monomial_mem_coreDegreeLe {d k : ℕ} (hk : k ≤ d) (l : ℤ) :
    GL2SolidTorusSkein.monomial R k l ∈ coreDegreeLe R d := by
  rw [GL2SolidTorusSkein.monomial_eq_core_mul_wedge]
  exact core_mul_wedge_mem_coreDegreeLe R (by simpa using (Int.ofNat_le.mpr hk))

/-- A monomial $u^k w^l$ lies in `coreDegreeLt R d` whenever $k < d$. -/
theorem monomial_mem_coreDegreeLt {d k : ℕ} (hk : k < d) (l : ℤ) :
    GL2SolidTorusSkein.monomial R k l ∈ coreDegreeLt R d := by
  rw [GL2SolidTorusSkein.monomial_eq_core_mul_wedge]
  exact core_mul_wedge_mem_coreDegreeLt R (by simpa using (Int.ofNat_lt.mpr hk))

/-- Every element of strictly bounded core degree $< d$ has core degree $\le d$. -/
theorem coreDegreeLt_le_coreDegreeLe (d : ℕ) : coreDegreeLt R d ≤ coreDegreeLe R d := by
  rw [coreDegreeLt_def, coreDegreeLe_def]
  apply Submodule.span_mono
  rintro u ⟨i, j, hi, rfl⟩
  exact ⟨i, j, le_of_lt hi, rfl⟩

/-- Strict core-degree bound $d + 1$ coincides with non-strict core-degree bound $d$. -/
theorem coreDegreeLt_succ_eq_coreDegreeLe (d : ℕ) :
    coreDegreeLt R (d + 1) = coreDegreeLe R d := by
  rw [coreDegreeLt_def, coreDegreeLe_def]
  congr 1
  ext u
  constructor
  · rintro ⟨i, j, hi, rfl⟩
    exact ⟨i, j, by omega, rfl⟩
  · rintro ⟨i, j, hi, rfl⟩
    exact ⟨i, j, by omega, rfl⟩

/-- Monotonicity of `coreDegreeLe` in the degree bound. -/
theorem coreDegreeLe_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    coreDegreeLe R d₁ ≤ coreDegreeLe R d₂ := by
  rw [coreDegreeLe_def, coreDegreeLe_def]
  apply Submodule.span_mono
  rintro u ⟨i, j, hi, rfl⟩
  exact ⟨i, j, le_trans hi (Int.ofNat_le.mpr h), rfl⟩

/-- Monotonicity of `coreDegreeLt` in the degree bound. -/
theorem coreDegreeLt_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    coreDegreeLt R d₁ ≤ coreDegreeLt R d₂ := by
  rw [coreDegreeLt_def, coreDegreeLt_def]
  apply Submodule.span_mono
  rintro u ⟨i, j, hi, rfl⟩
  exact ⟨i, j, lt_of_lt_of_le hi (Int.ofNat_le.mpr h), rfl⟩

private theorem core_mul_wedge_eq_monomial (i j : ℤ) :
    GL2SolidTorusSkein.core R i * GL2SolidTorusSkein.wedge R j =
      GL2SolidTorusSkein.monomial R i.natAbs (if 0 ≤ i then j else i + j) := by
  rw [GL2SolidTorusSkein.core_def, GL2SolidTorusSkein.wedge_def]
  split_ifs with hi
  · rw [GL2SolidTorusSkein.monomial_mul_monomial, add_zero, zero_add]
    congr 1; omega
  · rw [GL2SolidTorusSkein.monomial_mul_monomial, add_zero]
    congr 1; omega

private theorem monomial_mul_mem_coreDegreeLt {d k : ℕ} {l : ℤ} {u : GL2SolidTorusSkein R}
    (hu : u ∈ coreDegreeLt R d) :
    GL2SolidTorusSkein.monomial R k l * u ∈ coreDegreeLt R (d + k) := by
  rw [coreDegreeLt_def] at hu
  refine Submodule.span_induction (p := fun x _ ↦
    GL2SolidTorusSkein.monomial R k l * x ∈ coreDegreeLt R (d + k)) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨i, j, hi, rfl⟩
    rw [core_mul_wedge_eq_monomial, GL2SolidTorusSkein.monomial_mul_monomial]
    rw [← Int.natCast_natAbs] at hi
    exact monomial_mem_coreDegreeLt R (by omega) _
  · simp
  · intro x y _ _ hx hy
    rw [mul_add]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r hx

/-- Multiplication by any exterior generator $\wedge^{(l)}$ preserves `coreDegreeLt R d`. -/
theorem wedge_mul_mem_coreDegreeLt {d : ℕ} {u : GL2SolidTorusSkein R} (l : ℤ)
    (hu : u ∈ coreDegreeLt R d) :
    GL2SolidTorusSkein.wedge R l * u ∈ coreDegreeLt R d := by
  rw [GL2SolidTorusSkein.wedge_def]
  simpa using monomial_mul_mem_coreDegreeLt R (k := 0) (l := l) hu

/-- Multiplication by any exterior generator $\wedge^{(l)}$ preserves `coreDegreeLe R d`. -/
theorem wedge_mul_mem_coreDegreeLe {d : ℕ} {u : GL2SolidTorusSkein R} (l : ℤ)
    (hu : u ∈ coreDegreeLe R d) :
    GL2SolidTorusSkein.wedge R l * u ∈ coreDegreeLe R d := by
  rw [← coreDegreeLt_succ_eq_coreDegreeLe] at hu ⊢
  exact wedge_mul_mem_coreDegreeLt R l hu

/-- Multiplication by the positive unit core $(1)$ maps `coreDegreeLt R d` into
`coreDegreeLt R (d + 1)`. -/
theorem core_one_mul_mem_coreDegreeLt_succ {d : ℕ} {u : GL2SolidTorusSkein R}
    (hu : u ∈ coreDegreeLt R d) :
    GL2SolidTorusSkein.core R 1 * u ∈ coreDegreeLt R (d + 1) := by
  rw [GL2SolidTorusSkein.core_one]
  exact monomial_mul_mem_coreDegreeLt R (k := 1) (l := 0) hu

/-- Multiplication by the negative unit core $(-1)$ maps `coreDegreeLt R d` into
`coreDegreeLt R (d + 1)`. -/
theorem core_neg_one_mul_mem_coreDegreeLt_succ {d : ℕ} {u : GL2SolidTorusSkein R}
    (hu : u ∈ coreDegreeLt R d) :
    GL2SolidTorusSkein.core R (-1) * u ∈ coreDegreeLt R (d + 1) := by
  rw [GL2SolidTorusSkein.core_neg_one]
  exact monomial_mul_mem_coreDegreeLt R (k := 1) (l := -1) hu

/-- Multiplication by the positive unit core $(1)$ maps `coreDegreeLe R d` into
`coreDegreeLe R (d + 1)`. -/
theorem core_one_mul_mem_coreDegreeLe_succ {d : ℕ} {u : GL2SolidTorusSkein R}
    (hu : u ∈ coreDegreeLe R d) :
    GL2SolidTorusSkein.core R 1 * u ∈ coreDegreeLe R (d + 1) := by
  rw [← coreDegreeLt_succ_eq_coreDegreeLe] at hu ⊢
  exact core_one_mul_mem_coreDegreeLt_succ R hu

/-- Multiplication by the negative unit core $(-1)$ maps `coreDegreeLe R d` into
`coreDegreeLe R (d + 1)`. -/
theorem core_neg_one_mul_mem_coreDegreeLe_succ {d : ℕ} {u : GL2SolidTorusSkein R}
    (hu : u ∈ coreDegreeLe R d) :
    GL2SolidTorusSkein.core R (-1) * u ∈ coreDegreeLe R (d + 1) := by
  rw [← coreDegreeLt_succ_eq_coreDegreeLe] at hu ⊢
  exact core_neg_one_mul_mem_coreDegreeLt_succ R hu

private theorem mem_span_core_wedge_iff (P : ℤ → Prop) {u : GL2SolidTorusSkein R} :
    u ∈ Submodule.span R
        {v | ∃ (i j : ℤ), P i ∧
          v = GL2SolidTorusSkein.core R i * GL2SolidTorusSkein.wedge R j} ↔
      ∃ (s : Finset (ℤ × ℤ)) (a : ℤ × ℤ → R),
        (∀ p ∈ s, P p.1) ∧
        u = ∑ p ∈ s, a p • (GL2SolidTorusSkein.core R p.1 * GL2SolidTorusSkein.wedge R p.2) := by
  classical
  constructor
  · intro hu
    refine Submodule.span_induction (p := fun x _ ↦
      ∃ (s : Finset (ℤ × ℤ)) (a : ℤ × ℤ → R), (∀ p ∈ s, P p.1) ∧
        x = ∑ p ∈ s, a p • (GL2SolidTorusSkein.core R p.1 * GL2SolidTorusSkein.wedge R p.2))
      ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, j, hi, rfl⟩
      refine ⟨{(i, j)}, fun _ ↦ 1, ?_, by simp⟩
      intro p hp
      simpa [Finset.mem_singleton.mp hp] using hi
    · exact ⟨∅, fun _ ↦ 0, by simp, by simp⟩
    · rintro x y _ _ ⟨s₁, a₁, hs₁, rfl⟩ ⟨s₂, a₂, hs₂, rfl⟩
      refine ⟨s₁ ∪ s₂, fun p ↦ (if p ∈ s₁ then a₁ p else 0) + (if p ∈ s₂ then a₂ p else 0),
        ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_union.mp hp with hp₁ | hp₂
        · exact hs₁ p hp₁
        · exact hs₂ p hp₂
      · simp_rw [add_smul]
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.sum_subset (s₁ := s₁) (s₂ := s₁ ∪ s₂) Finset.subset_union_left
            (fun p _ hp ↦ by simp [hp])]
          exact Finset.sum_congr rfl fun p hp ↦ by simp [hp]
        · rw [← Finset.sum_subset (s₁ := s₂) (s₂ := s₁ ∪ s₂) Finset.subset_union_right
            (fun p _ hp ↦ by simp [hp])]
          exact Finset.sum_congr rfl fun p hp ↦ by simp [hp]
    · rintro r x _ ⟨s, a, hs, rfl⟩
      refine ⟨s, fun p ↦ r * a p, hs, ?_⟩
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ smul_smul r (a p) _
  · rintro ⟨s, a, hs, rfl⟩
    refine Submodule.sum_mem _ fun p hp ↦ Submodule.smul_mem _ (a p) ?_
    exact Submodule.subset_span ⟨p.1, p.2, hs p hp, rfl⟩

/-- Explicit finite-sum characterization of `coreDegreeLe R d`. -/
theorem mem_coreDegreeLe_iff_exists_finset {d : ℕ} {u : GL2SolidTorusSkein R} :
    u ∈ coreDegreeLe R d ↔
      ∃ (s : Finset (ℤ × ℤ)) (a : ℤ × ℤ → R),
        (∀ p ∈ s, |p.1| ≤ (d : ℤ)) ∧
        u = ∑ p ∈ s, a p • (GL2SolidTorusSkein.core R p.1 * GL2SolidTorusSkein.wedge R p.2) := by
  rw [coreDegreeLe_def]
  exact mem_span_core_wedge_iff R (fun i ↦ |i| ≤ (d : ℤ))

/-- Explicit finite-sum characterization of `coreDegreeLt R d`. -/
theorem mem_coreDegreeLt_iff_exists_finset {d : ℕ} {u : GL2SolidTorusSkein R} :
    u ∈ coreDegreeLt R d ↔
      ∃ (s : Finset (ℤ × ℤ)) (a : ℤ × ℤ → R),
        (∀ p ∈ s, |p.1| < (d : ℤ)) ∧
        u = ∑ p ∈ s, a p • (GL2SolidTorusSkein.core R p.1 * GL2SolidTorusSkein.wedge R p.2) := by
  rw [coreDegreeLt_def]
  exact mem_span_core_wedge_iff R (fun i ↦ |i| < (d : ℤ))

/-- Every element of `coreDegreeLt R d` has zero `(k, l)`-monomial coefficient whenever
$d \le k$. -/
theorem coeff_eq_zero_of_mem_coreDegreeLt {d : ℕ} {u : GL2SolidTorusSkein R}
    (hu : u ∈ coreDegreeLt R d) {k : ℕ} (hk : d ≤ k) (l : ℤ) :
    u.toAddMonoidAlgebra.coeff (k, l) = 0 := by
  rw [coreDegreeLt_def] at hu
  refine Submodule.span_induction (p := fun x _ ↦ x.toAddMonoidAlgebra.coeff (k, l) = 0)
    ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨i, j, hi, rfl⟩
    rw [core_mul_wedge_eq_monomial, GL2SolidTorusSkein.toAddMonoidAlgebra_monomial,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hne : (i.natAbs, if 0 ≤ i then j else i + j) ≠ (k, l) := by
      intro heq
      have hfst : i.natAbs = k := congrArg Prod.fst heq
      rw [← Int.natCast_natAbs] at hi
      omega
    exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim
  · rw [GL2SolidTorusSkein.toAddMonoidAlgebra_zero]; rfl
  · intro x y _ _ hx hy
    rw [GL2SolidTorusSkein.toAddMonoidAlgebra_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hx, hy, add_zero]
  · intro r x _ hx
    rw [GL2SolidTorusSkein.toAddMonoidAlgebra_smul, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, hx, smul_zero]

end CoreDegree

/-! ### 3. Recursive Relations and Highest-Power Expansion for $x_{m,n}$ -/

section HighestPower

variable (R : Type*) [CommRing R] (t : Rˣ)

private theorem curve_mul_curve_left_zero (a m n : ℤ) :
    GL2TorusSkein.curve R t a 0 * GL2TorusSkein.curve R t m n =
      GL2TorusSkein.curve R t (m + a) n +
        GL2TorusSkein.wedge R t a 0 * GL2TorusSkein.curve R t (m - a) n := by
  rw [GL2TorusSkein.curve_mul_curve, add_comm a m, zero_add, zero_sub]
  congr 1
  have hrev : GL2TorusSkein.curve R t (a - m) (-n) =
      GL2TorusSkein.curve R t (m - a) n * GL2TorusSkein.wedge R t (a - m) (-n) := by
    symm
    have h := GL2TorusSkein.curve_mul_wedge_neg R t (m - a) n
    rwa [show -(m - a) = a - m by ring] at h
  rw [hrev, mul_assoc, GL2TorusSkein.wedge_mul_wedge]
  have h1 : 2 * ((a - m) * n - -n * m) = 2 * a * n := by ring
  have h2 : a - m + m = a := by ring
  have h3 : -n + n = 0 := by ring
  rw [h1, h2, h3, mul_smul_comm, GL2TorusSkein.curve_mul_wedge]
  have h4 : 2 * ((m - a) * 0 - n * a) = -(2 * a * n) := by ring
  rw [h4, smul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]

/-- Forward recurrence $x_{m+1,n} = (1) * x_{m,n} - \wedge^{(1)} * x_{m-1,n}$. -/
theorem projX_step_pos (m n : ℤ) :
    projX R t (m + 1) n =
      GL2SolidTorusSkein.core R 1 * projX R t m n -
        GL2SolidTorusSkein.wedge R 1 * projX R t (m - 1) n := by
  have h := congrArg (GL2SolidTorusSkein.proj R t) (curve_mul_curve_left_zero R t 1 m n)
  rw [map_add, GL2SolidTorusSkein.proj_mul, GL2SolidTorusSkein.proj_mul,
    GL2SolidTorusSkein.curve_zero_smul, GL2SolidTorusSkein.chebCore_one,
    GL2SolidTorusSkein.wedge_zero_smul] at h
  simp_rw [← projX_def] at h
  exact eq_sub_of_add_eq h.symm

/-- Backward recurrence $x_{m-1,n} = (-1) * x_{m,n} - \wedge^{(-1)} * x_{m+1,n}$. -/
theorem projX_step_neg (m n : ℤ) :
    projX R t (m - 1) n =
      GL2SolidTorusSkein.core R (-1) * projX R t m n -
        GL2SolidTorusSkein.wedge R (-1) * projX R t (m + 1) n := by
  have h := congrArg (GL2SolidTorusSkein.proj R t) (curve_mul_curve_left_zero R t (-1) m n)
  rw [show m + (-1 : ℤ) = m - 1 by ring, show m - (-1 : ℤ) = m + 1 by ring,
    map_add, GL2SolidTorusSkein.proj_mul, GL2SolidTorusSkein.proj_mul,
    GL2SolidTorusSkein.curve_zero_smul, GL2SolidTorusSkein.chebCore_neg_one,
    GL2SolidTorusSkein.wedge_zero_smul] at h
  simp_rw [← projX_def] at h
  exact eq_sub_of_add_eq h.symm

private theorem projX_nat_mem_coreDegreeLe (k : ℕ) (n : ℤ) :
    projX R t (k : ℤ) n ∈ coreDegreeLe R k ∧
      projX R t ((k + 1 : ℕ) : ℤ) n ∈ coreDegreeLe R (k + 1) := by
  induction k with
  | zero =>
    constructor
    · rw [Nat.cast_zero, projX_def, GL2SolidTorusSkein.proj_curve_zero_left]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (one_mem_coreDegreeLe R 0))
        (Submodule.smul_mem _ _ (one_mem_coreDegreeLe R 0))
    · rw [Nat.cast_one, projX_def, GL2SolidTorusSkein.proj_curve_one, Units.smul_def]
      exact Submodule.smul_mem _ _ (core_mem_coreDegreeLe R (by norm_num))
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hstep : projX R t ((k + 2 : ℕ) : ℤ) n =
        GL2SolidTorusSkein.core R 1 * projX R t ((k + 1 : ℕ) : ℤ) n -
          GL2SolidTorusSkein.wedge R 1 * projX R t (k : ℤ) n := by
      simpa [Nat.cast_add, add_assoc] using projX_step_pos R t ((k + 1 : ℕ) : ℤ) n
    rw [hstep]
    exact Submodule.sub_mem _ (core_one_mul_mem_coreDegreeLe_succ R ih.2)
      (coreDegreeLe_mono R (by omega : k ≤ k + 2) (wedge_mul_mem_coreDegreeLe R 1 ih.1))

private theorem projX_neg_nat_mem_coreDegreeLe (k : ℕ) (n : ℤ) :
    projX R t (-(k : ℤ)) n ∈ coreDegreeLe R k ∧
      projX R t (-((k + 1 : ℕ) : ℤ)) n ∈ coreDegreeLe R (k + 1) := by
  induction k with
  | zero =>
    constructor
    · simpa using (projX_nat_mem_coreDegreeLe R t 0 n).1
    · rw [Nat.cast_one, projX_def, GL2SolidTorusSkein.proj_curve_neg_one, Units.smul_def]
      exact Submodule.smul_mem _ _ (core_mem_coreDegreeLe R (by norm_num))
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have hstep : projX R t (-((k + 2 : ℕ) : ℤ)) n =
        GL2SolidTorusSkein.core R (-1) * projX R t (-((k + 1 : ℕ) : ℤ)) n -
          GL2SolidTorusSkein.wedge R (-1) * projX R t (-(k : ℤ)) n := by
      have h := projX_step_neg R t (-((k + 1 : ℕ) : ℤ)) n
      have h1 : -((k + 1 : ℕ) : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) := by push_cast; ring
      have h2 : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
      rwa [h1, h2] at h
    rw [hstep]
    exact Submodule.sub_mem _ (core_neg_one_mul_mem_coreDegreeLe_succ R ih.2)
      (coreDegreeLe_mono R (by omega : k ≤ k + 2) (wedge_mul_mem_coreDegreeLe R (-1) ih.1))

/-- Every projected torus curve $x_{m,n}$ lies in the core-degree submodule
`coreDegreeLe R m.natAbs`. -/
theorem projX_mem_coreDegreeLe (m n : ℤ) :
    projX R t m n ∈ coreDegreeLe R m.natAbs := by
  rcases le_or_gt 0 m with hm | hm
  · have hcast : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm
    rw [← hcast]
    exact (projX_nat_mem_coreDegreeLe R t m.natAbs n).1
  · have hcast : -(m.natAbs : ℤ) = m := by
      have h := Int.ofNat_natAbs_of_nonpos (le_of_lt hm)
      omega
    have hmem := (projX_neg_nat_mem_coreDegreeLe R t m.natAbs n).1
    rwa [hcast] at hmem

/-- Explicit finite-sum expansion of $x_{m,n}$ as an $R$-linear combination of basis elements
$(i) * \wedge^{(j)}$ with $-|m| \le i \le |m|$. -/
theorem projX_eq_finset_sum (m n : ℤ) :
    ∃ (s : Finset (ℤ × ℤ)) (a : ℤ × ℤ → R),
      (∀ p ∈ s, -|m| ≤ p.1 ∧ p.1 ≤ |m|) ∧
      projX R t m n =
        ∑ p ∈ s, a p • (GL2SolidTorusSkein.core R p.1 * GL2SolidTorusSkein.wedge R p.2) := by
  rcases (mem_coreDegreeLe_iff_exists_finset R).mp (projX_mem_coreDegreeLe R t m n) with
    ⟨s, a, hs, hsum⟩
  refine ⟨s, a, fun p hp ↦ ?_, hsum⟩
  exact abs_le.mp (by simpa [Int.natCast_natAbs] using hs p hp)

private theorem projX_sub_leading_nat_succ (k : ℕ) (n : ℤ) :
    projX R t ((k + 1 : ℕ) : ℤ) n -
        (t ^ n : Rˣ) • GL2SolidTorusSkein.core R ((k + 1 : ℕ) : ℤ) ∈
      coreDegreeLt R (k + 1) := by
  induction k with
  | zero =>
    rw [Nat.cast_one, projX_def, GL2SolidTorusSkein.proj_curve_one, sub_self]
    exact Submodule.zero_mem _
  | succ k ih =>
    have hstep : projX R t ((k + 2 : ℕ) : ℤ) n =
        GL2SolidTorusSkein.core R 1 * projX R t ((k + 1 : ℕ) : ℤ) n -
          GL2SolidTorusSkein.wedge R 1 * projX R t (k : ℤ) n := by
      simpa [Nat.cast_add, add_assoc] using projX_step_pos R t ((k + 1 : ℕ) : ℤ) n
    have hcore : GL2SolidTorusSkein.core R ((k + 2 : ℕ) : ℤ) =
        GL2SolidTorusSkein.core R 1 * GL2SolidTorusSkein.core R ((k + 1 : ℕ) : ℤ) := by
      rw [GL2SolidTorusSkein.core_mul_core_of_nonneg R (by norm_num) (by positivity)]
      congr 1; push_cast; ring
    have hsplit : projX R t ((k + 2 : ℕ) : ℤ) n -
        (t ^ n : Rˣ) • GL2SolidTorusSkein.core R ((k + 2 : ℕ) : ℤ) =
        GL2SolidTorusSkein.core R 1 * (projX R t ((k + 1 : ℕ) : ℤ) n -
          (t ^ n : Rˣ) • GL2SolidTorusSkein.core R ((k + 1 : ℕ) : ℤ)) -
          GL2SolidTorusSkein.wedge R 1 * projX R t (k : ℤ) n := by
      rw [hstep, hcore, mul_sub, mul_smul_comm]; ring
    rw [hsplit]
    refine Submodule.sub_mem _ (core_one_mul_mem_coreDegreeLt_succ R ih) ?_
    have hk : GL2SolidTorusSkein.wedge R 1 * projX R t (k : ℤ) n ∈ coreDegreeLe R k :=
      wedge_mul_mem_coreDegreeLe R 1 (projX_nat_mem_coreDegreeLe R t k n).1
    rw [← coreDegreeLt_succ_eq_coreDegreeLe] at hk
    exact coreDegreeLt_mono R (by omega : k + 1 ≤ k + 2) hk

private theorem projX_sub_leading_neg_nat_succ (k : ℕ) (n : ℤ) :
    projX R t (-((k + 1 : ℕ) : ℤ)) n -
        (t ^ (-n) : Rˣ) • GL2SolidTorusSkein.core R (-((k + 1 : ℕ) : ℤ)) ∈
      coreDegreeLt R (k + 1) := by
  induction k with
  | zero =>
    rw [Nat.cast_one, projX_def, GL2SolidTorusSkein.proj_curve_neg_one, sub_self]
    exact Submodule.zero_mem _
  | succ k ih =>
    have hstep : projX R t (-((k + 2 : ℕ) : ℤ)) n =
        GL2SolidTorusSkein.core R (-1) * projX R t (-((k + 1 : ℕ) : ℤ)) n -
          GL2SolidTorusSkein.wedge R (-1) * projX R t (-(k : ℤ)) n := by
      have h := projX_step_neg R t (-((k + 1 : ℕ) : ℤ)) n
      have h1 : -((k + 1 : ℕ) : ℤ) - 1 = -((k + 2 : ℕ) : ℤ) := by push_cast; ring
      have h2 : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
      rwa [h1, h2] at h
    have hcore : GL2SolidTorusSkein.core R (-((k + 2 : ℕ) : ℤ)) =
        GL2SolidTorusSkein.core R (-1) * GL2SolidTorusSkein.core R (-((k + 1 : ℕ) : ℤ)) := by
      rw [GL2SolidTorusSkein.core_mul_core_of_nonpos R (by norm_num) (by omega)]
      congr 1; push_cast; ring
    have hsplit : projX R t (-((k + 2 : ℕ) : ℤ)) n -
        (t ^ (-n) : Rˣ) • GL2SolidTorusSkein.core R (-((k + 2 : ℕ) : ℤ)) =
        GL2SolidTorusSkein.core R (-1) * (projX R t (-((k + 1 : ℕ) : ℤ)) n -
          (t ^ (-n) : Rˣ) • GL2SolidTorusSkein.core R (-((k + 1 : ℕ) : ℤ))) -
          GL2SolidTorusSkein.wedge R (-1) * projX R t (-(k : ℤ)) n := by
      rw [hstep, hcore, mul_sub, mul_smul_comm]; ring
    rw [hsplit]
    refine Submodule.sub_mem _ (core_neg_one_mul_mem_coreDegreeLt_succ R ih) ?_
    have hk : GL2SolidTorusSkein.wedge R (-1) * projX R t (-(k : ℤ)) n ∈ coreDegreeLe R k :=
      wedge_mul_mem_coreDegreeLe R (-1) (projX_neg_nat_mem_coreDegreeLe R t k n).1
    rw [← coreDegreeLt_succ_eq_coreDegreeLe] at hk
    exact coreDegreeLt_mono R (by omega : k + 1 ≤ k + 2) hk

/-- Leading-term expansion of $x_{m,n}$ for positive $m$: $x_{m,n} - t^n (m)$ has strictly lower
core degree than $|m|$. -/
theorem projX_sub_leading_mem_coreDegreeLt_pos {m : ℤ} (hm : 0 < m) (n : ℤ) :
    projX R t m n - (t ^ n : Rˣ) • GL2SolidTorusSkein.core R m ∈ coreDegreeLt R m.natAbs := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m = ((k + 1 : ℕ) : ℤ) := ⟨m.natAbs - 1, by omega⟩
  subst hk
  rw [Int.natAbs_natCast]
  exact projX_sub_leading_nat_succ R t k n

/-- Leading-term expansion of $x_{m,n}$ for negative $m$: $x_{m,n} - t^{-n} (m)$ has strictly
lower core degree than $|m|$. -/
theorem projX_sub_leading_mem_coreDegreeLt_neg {m : ℤ} (hm : m < 0) (n : ℤ) :
    projX R t m n - (t ^ (-n) : Rˣ) • GL2SolidTorusSkein.core R m ∈ coreDegreeLt R m.natAbs := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m = -((k + 1 : ℕ) : ℤ) := ⟨m.natAbs - 1, by omega⟩
  subst hk
  rw [Int.natAbs_neg, Int.natAbs_natCast]
  exact projX_sub_leading_neg_nat_succ R t k n

/-- Unified leading-term expansion of $x_{m,n}$ for any nonzero $m \in \mathbb{Z}$. -/
theorem projX_sub_leading_mem_coreDegreeLt {m : ℤ} (hm : m ≠ 0) (n : ℤ) :
    projX R t m n - (if 0 < m then t ^ n else t ^ (-n)) • GL2SolidTorusSkein.core R m ∈
      coreDegreeLt R m.natAbs := by
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · have hnot : ¬ (0 < m) := not_lt.mpr (le_of_lt hlt)
    simpa [hnot] using projX_sub_leading_mem_coreDegreeLt_neg R t hlt n
  · simpa [hgt] using projX_sub_leading_mem_coreDegreeLt_pos R t hgt n

private theorem sub_inv_smul_mem_of_sub_smul_mem {d : ℕ} {u : Rˣ} {x y : GL2SolidTorusSkein R}
    (h : x - u • y ∈ coreDegreeLt R d) :
    y - u⁻¹ • x ∈ coreDegreeLt R d := by
  have hsmul : -(((u⁻¹ : Rˣ) : R) • (x - u • y)) ∈ coreDegreeLt R d :=
    Submodule.neg_mem _ (Submodule.smul_mem _ _ h)
  have heq : -(((u⁻¹ : Rˣ) : R) • (x - u • y)) = y - u⁻¹ • x := by
    rw [smul_sub, neg_sub, ← Units.smul_def, ← Units.smul_def, smul_smul, inv_mul_cancel, one_smul]
  rwa [heq] at hsmul

/-- Isolating $(m)$ from $x_{m,n}$ for positive $m$: $(m) - t^{-n} x_{m,n}$ has strictly lower
core degree than $|m|$. -/
theorem core_sub_scaled_projX_mem_coreDegreeLt_pos {m : ℤ} (hm : 0 < m) (n : ℤ) :
    GL2SolidTorusSkein.core R m - (t ^ (-n) : Rˣ) • projX R t m n ∈ coreDegreeLt R m.natAbs := by
  rw [zpow_neg]
  exact sub_inv_smul_mem_of_sub_smul_mem R (projX_sub_leading_mem_coreDegreeLt_pos R t hm n)

/-- Isolating $(m)$ from $x_{m,n}$ for negative $m$: $(m) - t^{n} x_{m,n}$ has strictly lower
core degree than $|m|$. -/
theorem core_sub_scaled_projX_mem_coreDegreeLt_neg {m : ℤ} (hm : m < 0) (n : ℤ) :
    GL2SolidTorusSkein.core R m - (t ^ n : Rˣ) • projX R t m n ∈ coreDegreeLt R m.natAbs := by
  have h := sub_inv_smul_mem_of_sub_smul_mem R (projX_sub_leading_mem_coreDegreeLt_neg R t hm n)
  rwa [zpow_neg, inv_inv] at h

/-- At $n = 0$, the leading scalar is $1$, so $(m) - x_{m,0}$ lies in `coreDegreeLt R m.natAbs`
for every nonzero $m \in \mathbb{Z}$. -/
theorem core_sub_projX_zero_mem_coreDegreeLt {m : ℤ} (hm : m ≠ 0) :
    GL2SolidTorusSkein.core R m - projX R t m 0 ∈ coreDegreeLt R m.natAbs := by
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · simpa using core_sub_scaled_projX_mem_coreDegreeLt_neg R t hlt 0
  · simpa using core_sub_scaled_projX_mem_coreDegreeLt_pos R t hgt 0

/-- Unified unit-scaled difference membership for any nonzero $m \in \mathbb{Z}$ over any
commutative ring $R$ with unit $t \in R^\times$. -/
theorem core_sub_unit_smul_projX_mem_coreDegreeLt {m : ℤ} (hm : m ≠ 0) (n : ℤ) :
    ∃ c : Rˣ, GL2SolidTorusSkein.core R m - c • projX R t m n ∈ coreDegreeLt R m.natAbs := by
  rcases lt_or_gt_of_ne hm with hlt | hgt
  · exact ⟨t ^ n, core_sub_scaled_projX_mem_coreDegreeLt_neg R t hlt n⟩
  · exact ⟨t ^ (-n), core_sub_scaled_projX_mem_coreDegreeLt_pos R t hgt n⟩

/-- Unified unit-scaled isolation of $(m)$ from $x_{m,n}$ for any nonzero $m \in \mathbb{Z}$
over any commutative ring $R$ with unit $t \in R^\times$. -/
theorem core_eq_scaled_projX_add_lower {m : ℤ} (hm : m ≠ 0) (n : ℤ) :
    ∃ (c : Rˣ) (r : GL2SolidTorusSkein R),
      r ∈ coreDegreeLt R m.natAbs ∧
      GL2SolidTorusSkein.core R m = c • projX R t m n + r := by
  rcases core_sub_unit_smul_projX_mem_coreDegreeLt R t hm n with ⟨c, hc⟩
  exact ⟨c, GL2SolidTorusSkein.core R m - c • projX R t m n, hc, by abel⟩

end HighestPower

section HighestPowerRatFunc

/-- Complete scaled isolation of $(m)$ from $x_{m,n}$ over $\mathbb{C}(t)$ for all
$m, n \in \mathbb{Z}$, including $m = 0$. -/
theorem core_eq_scaled_projX_add_lower_ratFunc (m n : ℤ) :
    ∃ (c : RatFunc ℂ) (r : GL2SolidTorusSkein (RatFunc ℂ)),
      c ≠ 0 ∧ r ∈ coreDegreeLt (RatFunc ℂ) m.natAbs ∧
      GL2SolidTorusSkein.core (RatFunc ℂ) m = c • projX (RatFunc ℂ) ratFuncT m n + r := by
  rcases eq_or_ne m 0 with rfl | hm
  · set d : RatFunc ℂ :=
      ((ratFuncT ^ n : (RatFunc ℂ)ˣ) : RatFunc ℂ) +
        ((ratFuncT ^ (-n) : (RatFunc ℂ)ˣ) : RatFunc ℂ)
    have hd : d ≠ 0 := ratFuncT_zpow_add_inv_ne_zero n
    refine ⟨d⁻¹, 0, inv_ne_zero hd, Submodule.zero_mem _, ?_⟩
    rw [GL2SolidTorusSkein.core_zero, projX_def, GL2SolidTorusSkein.proj_curve_zero_left,
      add_zero, ← add_smul, smul_smul, inv_mul_cancel₀ hd, one_smul]
  · rcases core_eq_scaled_projX_add_lower (RatFunc ℂ) ratFuncT hm n with ⟨u, r, hr, hcore⟩
    refine ⟨(u : RatFunc ℂ), r, u.ne_zero, hr, ?_⟩
    simpa [Units.smul_def] using hcore

/-- Explicit finite-sum form of the scaled isolation of $(m)$ from $x_{m,n}$ over $\mathbb{C}(t)$
for all $m, n \in \mathbb{Z}$. -/
theorem core_eq_scaled_projX_add_finset_ratFunc (m n : ℤ) :
    ∃ (c : RatFunc ℂ) (s : Finset (ℤ × ℤ)) (a : ℤ × ℤ → RatFunc ℂ),
      c ≠ 0 ∧ (∀ p ∈ s, -|m| < p.1 ∧ p.1 < |m|) ∧
      GL2SolidTorusSkein.core (RatFunc ℂ) m =
        c • projX (RatFunc ℂ) ratFuncT m n +
          ∑ p ∈ s, a p • (GL2SolidTorusSkein.core (RatFunc ℂ) p.1 *
            GL2SolidTorusSkein.wedge (RatFunc ℂ) p.2) := by
  rcases core_eq_scaled_projX_add_lower_ratFunc m n with ⟨c, r, hc, hr, hcore⟩
  rcases (mem_coreDegreeLt_iff_exists_finset (RatFunc ℂ)).mp hr with ⟨s, a, hs, rfl⟩
  refine ⟨c, s, a, hc, fun p hp ↦ ?_, hcore⟩
  exact abs_lt.mp (by simpa [Int.natCast_natAbs] using hs p hp)

end HighestPowerRatFunc

/-! ### 4. Compiling Counterexamples for Source Discrepancies -/

section ErrataCounterexamples

/-- Disproof of the unscaled isolation claim $(m) - x_{m,n} \in \mathrm{coreDegreeLt}(|m|)$ at
$m = 1, n = 1$ over $\mathbb{C}(t)$: $(1) - x_{1,1} = (1 - t)(1)$ has nonzero $(1,0)$-coefficient
and therefore cannot lie in `coreDegreeLt (RatFunc ℂ) 1`. -/
theorem highest_power_part2_unscaled_counterexample :
    ¬ (GL2SolidTorusSkein.core (RatFunc ℂ) 1 - projX (RatFunc ℂ) ratFuncT 1 1 ∈
        coreDegreeLt (RatFunc ℂ) 1) := by
  intro hmem
  have hcoeff := coeff_eq_zero_of_mem_coreDegreeLt (RatFunc ℂ) hmem (le_refl 1) 0
  rw [projX_def, GL2SolidTorusSkein.proj_curve_one, zpow_one, Units.smul_def,
    GL2SolidTorusSkein.core_one, GL2SolidTorusSkein.toAddMonoidAlgebra_sub,
    GL2SolidTorusSkein.toAddMonoidAlgebra_smul, GL2SolidTorusSkein.toAddMonoidAlgebra_monomial,
    AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul, Finsupp.sub_apply,
    Finsupp.smul_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    smul_eq_mul, mul_one] at hcoeff
  exact ratFuncT_ne_one (sub_eq_zero.mp hcoeff).symm

/-- Explicit finite-sum disproof of the unscaled isolation formula at $m = 1, n = 1$ over
$\mathbb{C}(t)$: there is no finite linear combination of basis elements $(k) * \wedge^{(l)}$
with $-1 < k < 1$ satisfying $(1) = x_{1,1} + \sum a_{k,l} (k) * \wedge^{(l)}$. -/
theorem highest_power_part2_unscaled_finset_counterexample :
    ¬ ∃ (s : Finset (ℤ × ℤ)) (a : ℤ × ℤ → RatFunc ℂ),
      (∀ p ∈ s, (-1 : ℤ) < p.1 ∧ p.1 < 1) ∧
      GL2SolidTorusSkein.core (RatFunc ℂ) 1 =
        projX (RatFunc ℂ) ratFuncT 1 1 +
          ∑ p ∈ s, a p • (GL2SolidTorusSkein.core (RatFunc ℂ) p.1 *
            GL2SolidTorusSkein.wedge (RatFunc ℂ) p.2) := by
  rintro ⟨s, a, hs, heq⟩
  apply highest_power_part2_unscaled_counterexample
  have hsub : GL2SolidTorusSkein.core (RatFunc ℂ) 1 - projX (RatFunc ℂ) ratFuncT 1 1 =
      ∑ p ∈ s, a p • (GL2SolidTorusSkein.core (RatFunc ℂ) p.1 *
        GL2SolidTorusSkein.wedge (RatFunc ℂ) p.2) :=
    sub_eq_of_eq_add' heq
  rw [mem_coreDegreeLt_iff_exists_finset]
  exact ⟨s, a, fun p hp ↦ abs_lt.mpr (hs p hp), hsub⟩

/-- Disproof of the unrestricted solid-torus core multiplication formula $(n) * (m) = (n + m)$
for opposite signs over $\mathbb{C}(t)$: $(1) * (-1) = (2) * \wedge^{(-1)} \neq (0) = 1$. -/
theorem solid_torus_opposite_sign_mul_counterexample :
    GL2SolidTorusSkein.core (RatFunc ℂ) 1 * GL2SolidTorusSkein.core (RatFunc ℂ) (-1) ≠
      GL2SolidTorusSkein.core (RatFunc ℂ) (1 + (-1)) :=
  GL2SolidTorusSkein.core_one_mul_core_neg_one_ne_one (RatFunc ℂ)

end ErrataCounterexamples

end Papers.arxiv_2110_14618
