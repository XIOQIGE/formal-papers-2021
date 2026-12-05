module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessia Cattabriga, Elisa Ercolessi, Riccardo Gozzi, and Erika Meucci, "Kraus operators and
symmetric groups", arXiv:2102.00506, https://arxiv.org/abs/2102.00506 (DOI:
10.1142/S0219887821501425). Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2102_00506.DefiningRep
public import Papers.arxiv_2102_00506.StatesAndChannels

/-!
# Subgroup Kraus Channels, Equivalence, and Conjugacy

Formalizes the subgroup Kraus constructions and results in Section 2 of Alessia Cattabriga,
Elisa Ercolessi, Riccardo Gozzi, and Erika Meucci, *Kraus operators and symmetric groups*
(`arXiv:2102.00506`, `Time_orbit_def.tex`):

1. Permutation Kraus channels built from group-algebra elements $\sum_{\sigma \in \Sigma_n}
   c_\sigma(t) \sigma \in \mathbb{C}[\Sigma_n]$, their normalization condition
   $\sum_\sigma c_\sigma(t)\overline{c}_\sigma(t) = 1$, and preservation of diagonal matrices and
   density matrices.
2. Subgroup Kraus coefficients $g_{|S|}(t)$ (`Papers.arxiv_2102_00506.krausG`) and $f_{|S|}(t)$
   (`Papers.arxiv_2102_00506.krausF`), the subgroup Kraus evolution $F^S_{(t,0)}$
   (`Papers.arxiv_2102_00506.subgroupEvolution`), the subgroup averaging projection $B_S$
   (`Papers.arxiv_2102_00506.subgroupAverage`), the interpolation formula
   $F^S_{(t,0)}(\rho) = e^{-t}\rho + (1 - e^{-t})B_S(\rho)$, complete positivity (via
   `Papers.arxiv_2102_00506.subgroupKrausCStarMap` and Kronecker extension), trace
   preservation, and the Markov semigroup law.
3. Equivalence of subgroup Kraus maps (`Papers.arxiv_2102_00506.SubgroupKrausEquiv`),
   **Proposition 1** (``: equivalence iff identical orbit partitions on
   $\{1, \dots, n\}$), reduction to cyclic subgroups
   (`Papers.arxiv_2102_00506.exists_cyclic_subgroupKrausEquiv`), and **Remark 2**
   (``: covariance of $B_S$ and $F^S_{(t,0)}$ under subgroup conjugation).

## Main declarations

- `Papers.arxiv_2102_00506.sum_perm_kraus_mul_conjTranspose`,
  `Papers.arxiv_2102_00506.sum_perm_kraus_conjTranspose_mul`,
  `Papers.arxiv_2102_00506.perm_krausChannel_diagonal`,
  `Papers.arxiv_2102_00506.isDensityMatrix_perm_krausChannel`: permutation Kraus operator
  normalization and action on diagonal/density matrices.
- `Papers.arxiv_2102_00506.krausG`, `Papers.arxiv_2102_00506.krausF`,
  `Papers.arxiv_2102_00506.subgroupKrausCoeff`, `Papers.arxiv_2102_00506.subgroupAverage`,
  `Papers.arxiv_2102_00506.subgroupEvolution`,
  `Papers.arxiv_2102_00506.subgroupKrausCStarMap`,
  `Papers.arxiv_2102_00506.subgroupEvolution_eq_exp_add_average`,
  `Papers.arxiv_2102_00506.subgroupAverage_diagonal`,
  `Papers.arxiv_2102_00506.posSemidef_subgroupEvolution_kronecker`,
  `Papers.arxiv_2102_00506.isDensityMatrix_subgroupEvolution`,
  `Papers.arxiv_2102_00506.subgroupEvolution_semigroup`: subgroup Kraus operators, averaging,
  complete positivity, and semigroup property.
- `Papers.arxiv_2102_00506.SubgroupKrausEquiv`,
  `Papers.arxiv_2102_00506.subgroupKrausEquiv_iff_same_orbits`,
  `Papers.arxiv_2102_00506.subgroupKrausEquiv_iff_range_orbit_eq`,
  `Papers.arxiv_2102_00506.subgroupKrausEquiv_of_eq_on_diagonal_densityMatrices`,
  `Papers.arxiv_2102_00506.exists_cyclic_subgroupKrausEquiv`: Proposition 1 and reduction to
  cyclic subgroups.
- `Papers.arxiv_2102_00506.card_conj_subgroup_eq`,
  `Papers.arxiv_2102_00506.subgroupAverage_conj_subgroup`,
  `Papers.arxiv_2102_00506.subgroupEvolution_conj_subgroup`: Remark 2 (conjugate subgroups).
- `Papers.arxiv_2102_00506.exists_literal_subgroupKraus_sum_ne_one`,
  `Papers.arxiv_2102_00506.exists_literal_subgroupEvolution_trace_ne_one`,
  `Papers.arxiv_2102_00506.exists_subgroupKrausEquiv_card_ne`,
  `Papers.arxiv_2102_00506.exists_conj_subgroup_sum_ne`: compiled-source discrepancy witnesses
  for Section 2.

## Source correspondence

- `Time_orbit_def.tex`, Section 2:
  - Group-algebra Kraus normalization, eqs. ``, ``:
    `sum_perm_kraus_mul_conjTranspose`, `sum_perm_kraus_conjTranspose_mul`,
    `perm_krausChannel_diagonal`, `isDensityMatrix_perm_krausChannel`.
  - Subgroup Kraus operator $K_S$ and evolution $F^S_{(t,0)}$: `krausG`, `krausF`,
    `subgroupKrausCoeff`, `sum_subgroupKrausCoeff_mul_star`, `subgroupEvolution`,
    `subgroupEvolution_eq_g_add_f_sum`, `subgroupEvolution_eq_exp_add_average`.
  - Proposition 1 (``): `SubgroupKrausEquiv`,
    `subgroupKrausEquiv_iff_same_orbits`, `subgroupKrausEquiv_iff_range_orbit_eq`,
    `subgroupKrausEquiv_of_eq_on_diagonal_densityMatrices`.
  - Reduction to cyclic subgroups: `exists_cyclic_subgroupKrausEquiv`.
  - Remark 2 (``): `card_conj_subgroup_eq`, `subgroupAverage_conj_subgroup`,
    `subgroupEvolution_conj_subgroup`.

## Formalization notes

See `Papers/arxiv_2102_00506/README.md` (`## Formalization Notes`,
`exists_literal_subgroupKraus_sum_ne_one`, `exists_literal_subgroupEvolution_trace_ne_one`,
`exists_subgroupKrausEquiv_card_ne`, and `exists_conj_subgroup_sum_ne`).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2102_00506

section SubgroupOrbits

variable {ι : Type*} [Fintype ι]

/-- The finite set of points in the orbit of $i \in \iota$ under a subgroup $S \le \Sigma_n$. -/
def subgroupOrbitFinset (S : Subgroup (Equiv.Perm ι)) (i : ι) : Finset ι :=
  @Finset.filter ι (· ∈ MulAction.orbit S i) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `Papers.arxiv_2102_00506.subgroupOrbitFinset`. -/
theorem subgroupOrbitFinset_def (S : Subgroup (Equiv.Perm ι)) (i : ι) :
    subgroupOrbitFinset S i =
      @Finset.filter ι (· ∈ MulAction.orbit S i) (Classical.decPred _) Finset.univ := by rfl

/-- Membership in `subgroupOrbitFinset S i` is membership in `MulAction.orbit S i`. -/
@[simp, grind =]
theorem mem_subgroupOrbitFinset_iff (S : Subgroup (Equiv.Perm ι)) (i j : ι) :
    j ∈ subgroupOrbitFinset S i ↔ j ∈ MulAction.orbit S i := by
  rw [subgroupOrbitFinset_def]
  simp

end SubgroupOrbits

section SubgroupConjugacyCard

/-- Conjugate subgroups $S = \tau T \tau^{-1}$ have the same cardinality (hence identical $g$ and
$f$ coefficients). -/
theorem card_conj_subgroup_eq {ι : Type*} (T : Subgroup (Equiv.Perm ι)) (τ : Equiv.Perm ι) :
    Nat.card (Subgroup.map (MulAut.conj τ).toMonoidHom T) = Nat.card T :=
  Nat.card_congr ((MulAut.conj τ).subgroupMap T).symm.toEquiv

end SubgroupConjugacyCard

section SubgroupKraus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Normalization identity for permutation Kraus operators: for any coefficients
$c : \Sigma_n \to \mathbb{C}$,
$\sum_\sigma (c_\sigma R_\sigma)(c_\sigma R_\sigma)^\dagger =
(\sum_\sigma c_\sigma \overline{c}_\sigma) I_n$. -/
theorem sum_perm_kraus_mul_conjTranspose (c : Equiv.Perm ι → ℂ) :
    ∑ σ : Equiv.Perm ι,
      (c σ • Matrix.permMatrixHom (R := ℂ) σ) *
        (c σ • Matrix.permMatrixHom (R := ℂ) σ)ᴴ =
      (∑ σ : Equiv.Perm ι, c σ * star (c σ)) • (1 : Matrix ι ι ℂ) := by
  have hmul : ∀ σ : Equiv.Perm ι,
      Matrix.permMatrixHom (R := ℂ) σ * (Matrix.permMatrixHom (R := ℂ) σ)ᴴ = 1 := fun σ ↦ by
    rw [conjTranspose_permMatrixHom, ← map_mul, mul_inv_cancel, map_one]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hmul, smul_smul,
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [mul_comm]

/-- Adjoint normalization identity for permutation Kraus operators:
$\sum_\sigma (c_\sigma R_\sigma)^\dagger (c_\sigma R_\sigma) =
(\sum_\sigma c_\sigma \overline{c}_\sigma) I_n$. -/
theorem sum_perm_kraus_conjTranspose_mul (c : Equiv.Perm ι → ℂ) :
    ∑ σ : Equiv.Perm ι,
      (c σ • Matrix.permMatrixHom (R := ℂ) σ)ᴴ *
        (c σ • Matrix.permMatrixHom (R := ℂ) σ) =
      (∑ σ : Equiv.Perm ι, c σ * star (c σ)) • (1 : Matrix ι ι ℂ) := by
  have hmul : ∀ σ : Equiv.Perm ι,
      (Matrix.permMatrixHom (R := ℂ) σ)ᴴ * Matrix.permMatrixHom (R := ℂ) σ = 1 := fun σ ↦ by
    rw [conjTranspose_permMatrixHom, ← map_mul, inv_mul_cancel, map_one]
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hmul, smul_smul,
    Finset.sum_smul]

/-- Any Kraus channel built from scalar multiples $c_\sigma R_\sigma$ maps
$D_n(\mathbb{C})$ into itself. -/
theorem perm_krausChannel_diagonal (c : Equiv.Perm ι → ℂ) (lam : ι → ℂ) :
    krausChannel (fun σ : Equiv.Perm ι ↦ c σ • Matrix.permMatrixHom (R := ℂ) σ)
        (Matrix.diagonal lam) =
      Matrix.diagonal fun i ↦ ∑ σ : Equiv.Perm ι, (c σ * star (c σ)) * lam (σ⁻¹ i) := by
  rw [krausChannel_def]
  have hterm : ∀ σ : Equiv.Perm ι,
      (c σ • Matrix.permMatrixHom (R := ℂ) σ) * Matrix.diagonal lam *
          (c σ • Matrix.permMatrixHom (R := ℂ) σ)ᴴ =
        Matrix.diagonal fun i ↦ (c σ * star (c σ)) * lam (σ⁻¹ i) := by
    intro σ
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [permMatrixHom_conj_diagonal, ← Matrix.diagonal_smul]
    congr 1
    ext i
    simp [mul_comm]
  simp_rw [hterm]
  ext i j
  simp only [Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hij : i = j <;> simp [hij]

/-- When $\sum_\sigma c_\sigma \overline{c}_\sigma = 1$, the Kraus channel built from
$K_\sigma = c_\sigma R_\sigma$ preserves density matrices. -/
theorem isDensityMatrix_perm_krausChannel {c : Equiv.Perm ι → ℂ}
    (hc : ∑ σ : Equiv.Perm ι, c σ * star (c σ) = 1)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) :
    (krausChannel
      (fun σ : Equiv.Perm ι ↦ c σ • Matrix.permMatrixHom (R := ℂ) σ) ρ).IsDensityMatrix :=
  isDensityMatrix_krausChannel (by rw [sum_perm_kraus_conjTranspose_mul, hc, one_smul]) hρ

/-- The identity-component Kraus coefficient
$g_m(t) = \sqrt{\frac{1}{m}(1 + (m - 1) e^{-t})}$ for a subgroup of order $m$. -/
def krausG (m : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt ((1 / (m : ℝ)) * (1 + ((m : ℝ) - 1) * Real.exp (-t)))

/-- The non-identity Kraus coefficient
$f_m(t) = \sqrt{\frac{1}{m}(1 - e^{-t})}$ for a subgroup of order $m$. -/
def krausF (m : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt ((1 / (m : ℝ)) * (1 - Real.exp (-t)))

/-- Definitional expansion of `Papers.arxiv_2102_00506.krausG`. -/
theorem krausG_def (m : ℕ) (t : ℝ) :
    krausG m t = Real.sqrt ((1 / (m : ℝ)) * (1 + ((m : ℝ) - 1) * Real.exp (-t))) := by rfl

/-- Definitional expansion of `Papers.arxiv_2102_00506.krausF`. -/
theorem krausF_def (m : ℕ) (t : ℝ) :
    krausF m t = Real.sqrt ((1 / (m : ℝ)) * (1 - Real.exp (-t))) := by rfl

/-- Square of `krausG m t` for $m \ge 1$ and $t \in \mathbb{R}$. -/
@[simp, grind =]
theorem krausG_sq {m : ℕ} (hm : 0 < m) (t : ℝ) :
    krausG m t ^ 2 = (1 / (m : ℝ)) * (1 + ((m : ℝ) - 1) * Real.exp (-t)) := by
  rw [krausG_def, Real.sq_sqrt]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  have hterm : 0 ≤ 1 + ((m : ℝ) - 1) * Real.exp (-t) := by
    have : 0 ≤ ((m : ℝ) - 1) * Real.exp (-t) := mul_nonneg (sub_nonneg.mpr hm1) (Real.exp_pos _).le
    linarith
  exact mul_nonneg hm0 hterm

/-- Square of `krausF m t` for $t \ge 0$. -/
@[simp, grind =]
theorem krausF_sq (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    krausF m t ^ 2 = (1 / (m : ℝ)) * (1 - Real.exp (-t)) := by
  rw [krausF_def, Real.sq_sqrt]
  have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hexp)

/-- Exact Kraus normalization $g_m(t)^2 + (m - 1) f_m(t)^2 = 1$ for $m \ge 1$ and $t \ge 0$. -/
theorem krausG_sq_add_mul_krausF_sq {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    krausG m t ^ 2 + ((m : ℝ) - 1) * krausF m t ^ 2 = 1 := by
  rw [krausG_sq hm t, krausF_sq m ht]
  have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp [hmne]
  ring

/-- Difference identity $g_m(t)^2 - f_m(t)^2 = e^{-t}$ for $m \ge 1$ and $t \ge 0$. -/
theorem krausG_sq_sub_krausF_sq {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    krausG m t ^ 2 - krausF m t ^ 2 = Real.exp (-t) := by
  rw [krausG_sq hm t, krausF_sq m ht]
  have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp [hmne]
  ring

/-- Discrepancy witness for subgroup Kraus normalization when the identity is double-counted:
summing $f_m(t)^2$ over all $m$ elements instead of $m - 1$ non-identity elements gives
$g_m(t)^2 + m f_m(t)^2 \ne 1$ for all $m \ge 1$ and $t > 0$. -/
theorem exists_literal_subgroupKraus_sum_ne_one {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    krausG m t ^ 2 + (m : ℝ) * krausF m t ^ 2 ≠ 1 := by
  rw [krausG_sq hm t, krausF_sq m ht.le]
  have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hexp : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hval : (1 / (m : ℝ)) * (1 + ((m : ℝ) - 1) * Real.exp (-t)) +
      (m : ℝ) * ((1 / (m : ℝ)) * (1 - Real.exp (-t))) =
      1 + (1 - Real.exp (-t)) / (m : ℝ) := by
    field_simp [hmne]
    ring
  rw [hval]
  have hpos : 0 < (1 - Real.exp (-t)) / (m : ℝ) := div_pos (sub_pos.mpr hexp) hmpos
  linarith

/-- Matrix-level witness for the double-counted subgroup sum: for $S = \Sigma_2$, $t = 1$, and
the pure density matrix $\rho = \mathrm{diag}(1, 0)$, the expression
$g_{|S|}(t)^2 \rho + f_{|S|}(t)^2 \sum_{\sigma \in S} R_\sigma \rho R_\sigma^{-1}$ has trace
distinct from $1$. -/
theorem exists_literal_subgroupEvolution_trace_ne_one :
    ∃ (S : Subgroup (Equiv.Perm (Fin 2))) (t : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ),
      0 < t ∧ ρ.IsDensityMatrix ∧
      (((krausG (Nat.card S) t ^ 2 : ℝ) : ℂ) • ρ +
        ((krausF (Nat.card S) t ^ 2 : ℝ) : ℂ) •
          ∑ σ : Equiv.Perm (Fin 2),
            @ite _ (σ ∈ S) (Classical.propDecidable _)
              (Matrix.permMatrixHom (R := ℂ) σ * ρ *
                (Matrix.permMatrixHom (R := ℂ) σ)⁻¹) 0).trace ≠ 1 := by
  classical
  let S : Subgroup (Equiv.Perm (Fin 2)) := ⊤
  let lam : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let ρ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ (lam i : ℂ)
  refine ⟨S, 1, ρ, zero_lt_one, ?_, ?_⟩
  · exact isDensityMatrix_diagonal_ofReal (fun i ↦ by fin_cases i <;> norm_num [lam])
      (by simp [lam])
  · have hcard : Nat.card S = 2 := by
      rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      decide
    have hρ_tr : ρ.trace = 1 := by
      simp [ρ, lam, Fin.sum_univ_two]
    have hsum_tr :
        (∑ σ : Equiv.Perm (Fin 2),
          @ite _ (σ ∈ S) (Classical.propDecidable _)
            (Matrix.permMatrixHom (R := ℂ) σ * ρ *
              (Matrix.permMatrixHom (R := ℂ) σ)⁻¹) 0).trace = 2 := by
      rw [Matrix.trace_sum]
      have hterm : ∀ σ : Equiv.Perm (Fin 2),
          (@ite _ (σ ∈ S) (Classical.propDecidable _)
            (Matrix.permMatrixHom (R := ℂ) σ * ρ * (Matrix.permMatrixHom (R := ℂ) σ)⁻¹)
            0).trace = 1 := fun σ ↦ by
        have hmem : σ ∈ S := trivial
        simp only [hmem, ↓reduceIte, inv_permMatrixHom, trace_permMatrixHom_conj, hρ_tr]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      norm_num
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ_tr, hsum_tr, hcard]
    simp only [smul_eq_mul, mul_one]
    intro htr
    have hre := congrArg Complex.re htr
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
      Complex.ofReal_im, Complex.im_ofNat, mul_zero, sub_zero, Complex.one_re] at hre
    have hne := exists_literal_subgroupKraus_sum_ne_one (m := 2) (by decide) (t := 1) zero_lt_one
    rw [mul_comm (krausF 2 1 ^ 2)] at hre
    exact hne hre

/-- The time-dependent Kraus coefficients in $\mathbb{C}[\Sigma_n]$ associated to a subgroup
$S \le \Sigma_n$: $c_1(t) = g_{|S|}(t)$, $c_\sigma(t) = f_{|S|}(t)$ for
$\sigma \in S \setminus \{1\}$, and $0$ outside $S$. -/
def subgroupKrausCoeff (S : Subgroup (Equiv.Perm ι)) (t : ℝ) (σ : Equiv.Perm ι) : ℂ :=
  if σ = 1 then (krausG (Nat.card S) t : ℂ)
  else @ite _ (σ ∈ S) (Classical.propDecidable _) (krausF (Nat.card S) t : ℂ) 0

/-- Definitional expansion of `Papers.arxiv_2102_00506.subgroupKrausCoeff`. -/
theorem subgroupKrausCoeff_def (S : Subgroup (Equiv.Perm ι)) (t : ℝ) (σ : Equiv.Perm ι) :
    subgroupKrausCoeff S t σ =
      if σ = 1 then (krausG (Nat.card S) t : ℂ)
      else @ite _ (σ ∈ S) (Classical.propDecidable _) (krausF (Nat.card S) t : ℂ) 0 := by rfl

/-- Value of `subgroupKrausCoeff` at the identity permutation. -/
@[simp, grind =]
theorem subgroupKrausCoeff_one (S : Subgroup (Equiv.Perm ι)) (t : ℝ) :
    subgroupKrausCoeff S t 1 = (krausG (Nat.card S) t : ℂ) := by
  simp [subgroupKrausCoeff_def]

/-- Value of `subgroupKrausCoeff` at a non-identity element of `S`. -/
@[simp, grind =]
theorem subgroupKrausCoeff_of_mem_ne_one {S : Subgroup (Equiv.Perm ι)} {t : ℝ}
    {σ : Equiv.Perm ι} (hmem : σ ∈ S) (hne : σ ≠ 1) :
    subgroupKrausCoeff S t σ = (krausF (Nat.card S) t : ℂ) := by
  simp [subgroupKrausCoeff_def, hmem, hne]

/-- Vanishing of `subgroupKrausCoeff` outside `S`. -/
@[simp, grind =]
theorem subgroupKrausCoeff_of_notMem {S : Subgroup (Equiv.Perm ι)} {t : ℝ}
    {σ : Equiv.Perm ι} (hnot : σ ∉ S) :
    subgroupKrausCoeff S t σ = 0 := by
  have hne : σ ≠ 1 := fun h ↦ hnot (h ▸ S.one_mem)
  simp [subgroupKrausCoeff_def, hnot, hne]

/-- The subgroup Kraus coefficients satisfy $\sum_{\sigma \in \Sigma_n}
c_\sigma(t)\overline{c}_\sigma(t) = 1$ for every $t \ge 0$. -/
theorem sum_subgroupKrausCoeff_mul_star (S : Subgroup (Equiv.Perm ι)) {t : ℝ} (ht : 0 ≤ t) :
    ∑ σ : Equiv.Perm ι,
      subgroupKrausCoeff S t σ * star (subgroupKrausCoeff S t σ) = 1 := by
  classical
  let sS : Finset (Equiv.Perm ι) := Finset.univ.filter (· ∈ S)
  have h1S : (1 : Equiv.Perm ι) ∈ sS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.one_mem⟩
  have hcard : sS.card = Nat.card S := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpos : 0 < Nat.card S := by
    rw [← hcard]
    exact Finset.card_pos.mpr ⟨1, h1S⟩
  have hsum_filter :
      ∑ σ : Equiv.Perm ι, subgroupKrausCoeff S t σ * star (subgroupKrausCoeff S t σ) =
        ∑ σ ∈ sS, subgroupKrausCoeff S t σ * star (subgroupKrausCoeff S t σ) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot ↦ ?_
    have hnotS : σ ∉ S := by simpa [sS] using hnot
    simp [subgroupKrausCoeff_of_notMem hnotS]
  rw [hsum_filter, ← Finset.add_sum_erase _ _ h1S, subgroupKrausCoeff_one]
  have herase :
      ∑ σ ∈ sS.erase 1, subgroupKrausCoeff S t σ * star (subgroupKrausCoeff S t σ) =
        ((sS.erase 1).card : ℂ) * ((krausF (Nat.card S) t : ℂ) ^ 2) := by
    calc ∑ σ ∈ sS.erase 1, subgroupKrausCoeff S t σ * star (subgroupKrausCoeff S t σ)
        = ∑ _σ ∈ sS.erase 1, (krausF (Nat.card S) t : ℂ) ^ 2 := by
          refine Finset.sum_congr rfl fun σ hσ ↦ ?_
          have hne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
          have hmem : σ ∈ S := (Finset.mem_filter.mp (Finset.mem_erase.mp hσ).2).2
          rw [subgroupKrausCoeff_of_mem_ne_one hmem hne, Complex.star_def, Complex.conj_ofReal, sq]
      _ = ((sS.erase 1).card : ℂ) * (krausF (Nat.card S) t : ℂ) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [herase, Finset.card_erase_of_mem h1S, Complex.star_def, Complex.conj_ofReal, ← sq, hcard]
  have hreal :
      (krausG (Nat.card S) t : ℝ) ^ 2 +
        ((Nat.card S - 1 : ℕ) : ℝ) * (krausF (Nat.card S) t : ℝ) ^ 2 = 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
    exact krausG_sq_add_mul_krausF_sq hpos ht
  exact_mod_cast hreal

/-- The subgroup averaging operator
$B_S(\rho) = \frac{1}{|S|} \sum_{\sigma \in S} R_\sigma \rho R_\sigma^\dagger$. -/
def subgroupAverage (S : Subgroup (Equiv.Perm ι)) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((Nat.card S : ℂ)⁻¹) •
    ∑ σ : Equiv.Perm ι,
      @ite _ (σ ∈ S) (Classical.propDecidable _)
        (Matrix.permMatrixHom (R := ℂ) σ * ρ * (Matrix.permMatrixHom (R := ℂ) σ)ᴴ) 0

/-- Definitional expansion of `Papers.arxiv_2102_00506.subgroupAverage`. -/
theorem subgroupAverage_def (S : Subgroup (Equiv.Perm ι)) (ρ : Matrix ι ι ℂ) :
    subgroupAverage S ρ =
      ((Nat.card S : ℂ)⁻¹) •
        ∑ σ : Equiv.Perm ι,
          @ite _ (σ ∈ S) (Classical.propDecidable _)
            (Matrix.permMatrixHom (R := ℂ) σ * ρ * (Matrix.permMatrixHom (R := ℂ) σ)ᴴ) 0 := by
  rfl

private lemma subgroupAverage_eq_sum_subtype (S : Subgroup (Equiv.Perm ι)) [DecidablePred (· ∈ S)]
    (ρ : Matrix ι ι ℂ) :
    subgroupAverage S ρ =
      ((Nat.card S : ℂ)⁻¹) •
        ∑ σ : S, Matrix.permMatrixHom (R := ℂ) σ.1 * ρ *
          (Matrix.permMatrixHom (R := ℂ) σ.1)ᴴ := by
  rw [subgroupAverage_def]
  congr 1
  let sS : Finset (Equiv.Perm ι) := Finset.univ.filter (· ∈ S)
  have hsum_ite :
      ∑ σ : Equiv.Perm ι,
          @ite _ (σ ∈ S) (Classical.propDecidable _)
            (Matrix.permMatrixHom (R := ℂ) σ * ρ * (Matrix.permMatrixHom (R := ℂ) σ)ᴴ) 0 =
        ∑ σ ∈ sS,
          Matrix.permMatrixHom (R := ℂ) σ * ρ * (Matrix.permMatrixHom (R := ℂ) σ)ᴴ := by
    have hcongr :
        (∑ σ : Equiv.Perm ι,
          @ite _ (σ ∈ S) (Classical.propDecidable _)
            (Matrix.permMatrixHom (R := ℂ) σ * ρ * (Matrix.permMatrixHom (R := ℂ) σ)ᴴ) 0) =
          ∑ σ : Equiv.Perm ι,
            if σ ∈ S then
              Matrix.permMatrixHom (R := ℂ) σ * ρ * (Matrix.permMatrixHom (R := ℂ) σ)ᴴ
            else 0 := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1
    rw [hcongr, ← Finset.sum_filter]
  rw [hsum_ite]
  exact Finset.sum_subtype sS (fun σ ↦ by simp [sS])
    (fun σ ↦ Matrix.permMatrixHom (R := ℂ) σ * ρ * (Matrix.permMatrixHom (R := ℂ) σ)ᴴ)

/-- Additivity of `Papers.arxiv_2102_00506.subgroupAverage`. -/
theorem subgroupAverage_add (S : Subgroup (Equiv.Perm ι)) (A B : Matrix ι ι ℂ) :
    subgroupAverage S (A + B) = subgroupAverage S A + subgroupAverage S B := by
  classical
  rw [subgroupAverage_eq_sum_subtype, subgroupAverage_eq_sum_subtype,
    subgroupAverage_eq_sum_subtype]
  simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]

/-- Scalar homogeneity of `Papers.arxiv_2102_00506.subgroupAverage`. -/
theorem subgroupAverage_smul (S : Subgroup (Equiv.Perm ι)) (c : ℂ) (A : Matrix ι ι ℂ) :
    subgroupAverage S (c • A) = c • subgroupAverage S A := by
  classical
  rw [subgroupAverage_eq_sum_subtype, subgroupAverage_eq_sum_subtype]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [← Finset.smul_sum, smul_comm]

/-- The subgroup averaging operator is idempotent: $B_S(B_S(\rho)) = B_S(\rho)$. -/
theorem subgroupAverage_idem (S : Subgroup (Equiv.Perm ι)) (ρ : Matrix ι ι ℂ) :
    subgroupAverage S (subgroupAverage S ρ) = subgroupAverage S ρ := by
  classical
  have hpos : 0 < Nat.card S := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨⟨1, S.one_mem⟩⟩
  have hne : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [subgroupAverage_eq_sum_subtype, subgroupAverage_eq_sum_subtype]
  have hpush : ∀ σ : S,
      Matrix.permMatrixHom (R := ℂ) σ.1 *
          (((Nat.card S : ℂ)⁻¹) •
            ∑ τ : S, Matrix.permMatrixHom (R := ℂ) τ.1 * ρ *
              (Matrix.permMatrixHom (R := ℂ) τ.1)ᴴ) *
          (Matrix.permMatrixHom (R := ℂ) σ.1)ᴴ =
        ((Nat.card S : ℂ)⁻¹) •
          ∑ τ : S, Matrix.permMatrixHom (R := ℂ) σ.1 *
            (Matrix.permMatrixHom (R := ℂ) τ.1 * ρ *
              (Matrix.permMatrixHom (R := ℂ) τ.1)ᴴ) *
            (Matrix.permMatrixHom (R := ℂ) σ.1)ᴴ := fun σ ↦ by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  simp_rw [hpush, ← Finset.smul_sum, smul_smul]
  have hinner : ∀ σ : S,
      ∑ τ : S, Matrix.permMatrixHom (R := ℂ) σ.1 *
          (Matrix.permMatrixHom (R := ℂ) τ.1 * ρ * (Matrix.permMatrixHom (R := ℂ) τ.1)ᴴ) *
          (Matrix.permMatrixHom (R := ℂ) σ.1)ᴴ =
        ∑ τ : S, Matrix.permMatrixHom (R := ℂ) τ.1 * ρ *
          (Matrix.permMatrixHom (R := ℂ) τ.1)ᴴ := fun σ ↦ by
    have hmul : ∀ τ : S,
        Matrix.permMatrixHom (R := ℂ) σ.1 *
            (Matrix.permMatrixHom (R := ℂ) τ.1 * ρ * (Matrix.permMatrixHom (R := ℂ) τ.1)ᴴ) *
            (Matrix.permMatrixHom (R := ℂ) σ.1)ᴴ =
          Matrix.permMatrixHom (R := ℂ) (σ * τ).1 * ρ *
            (Matrix.permMatrixHom (R := ℂ) (σ * τ).1)ᴴ := fun τ ↦ by
      simp only [Subgroup.coe_mul, map_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp_rw [hmul]
    exact Equiv.sum_comp (Equiv.mulLeft σ)
      (fun τ : S ↦ Matrix.permMatrixHom (R := ℂ) τ.1 * ρ *
        (Matrix.permMatrixHom (R := ℂ) τ.1)ᴴ)
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul ℂ]
  rw [smul_smul]
  have hc : (Nat.card S : ℂ)⁻¹ * (Nat.card S : ℂ)⁻¹ * (Nat.card S : ℂ) = (Nat.card S : ℂ)⁻¹ := by
    field_simp [hne]
  rw [hc]

/-- The subgroup averaging operator $B_S$ preserves density matrices. -/
theorem isDensityMatrix_subgroupAverage (S : Subgroup (Equiv.Perm ι)) {ρ : Matrix ι ι ℂ}
    (hρ : ρ.IsDensityMatrix) : (subgroupAverage S ρ).IsDensityMatrix := by
  classical
  have hpos : 0 < Nat.card S := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨⟨1, S.one_mem⟩⟩
  have hne : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [subgroupAverage_eq_sum_subtype, Matrix.isDensityMatrix_iff]
  refine ⟨?_, ?_⟩
  · have hsum_psd :
        (∑ σ : S, Matrix.permMatrixHom (R := ℂ) σ.1 * ρ *
          (Matrix.permMatrixHom (R := ℂ) σ.1)ᴴ).PosSemidef :=
      Matrix.posSemidef_sum Finset.univ fun σ _ ↦
        hρ.posSemidef.mul_mul_conjTranspose_same (Matrix.permMatrixHom (R := ℂ) σ.1)
    have hinv : (0 : ℂ) ≤ (((Nat.card S : ℝ)⁻¹ : ℝ) : ℂ) :=
      Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg (Nat.card S)))
    simpa [Complex.ofReal_inv] using hsum_psd.smul hinv
  · rw [Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    simp_rw [trace_permMatrixHom_conj, hρ.trace, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hne

/-- The subgroup Kraus evolution map
$F^S_{(t,0)}(\rho) = \sum_{\sigma \in \Sigma_n} c_\sigma(t)^2 R_\sigma \rho R_\sigma^\dagger =
g_{|S|}(t)^2 \rho + f_{|S|}(t)^2 \sum_{\sigma \in S \setminus \{1\}}
R_\sigma \rho R_\sigma^\dagger$. -/
def subgroupEvolution (S : Subgroup (Equiv.Perm ι)) (t : ℝ) (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  krausChannel (fun σ : Equiv.Perm ι ↦ subgroupKrausCoeff S t σ • Matrix.permMatrixHom (R := ℂ) σ) ρ

/-- Definitional expansion of `Papers.arxiv_2102_00506.subgroupEvolution`. -/
theorem subgroupEvolution_def (S : Subgroup (Equiv.Perm ι)) (t : ℝ) (ρ : Matrix ι ι ℂ) :
    subgroupEvolution S t ρ =
      krausChannel
        (fun σ : Equiv.Perm ι ↦ subgroupKrausCoeff S t σ • Matrix.permMatrixHom (R := ℂ) σ) ρ := by
  rfl

/-- Explicit expansion of `subgroupEvolution S t ρ` into the identity term $g^2(t)\rho$ and the
sum over non-identity elements of $S$. -/
theorem subgroupEvolution_eq_g_add_f_sum (S : Subgroup (Equiv.Perm ι)) (t : ℝ)
    (ρ : Matrix ι ι ℂ) :
    subgroupEvolution S t ρ =
      ((krausG (Nat.card S) t ^ 2 : ℝ) : ℂ) • ρ +
        ((krausF (Nat.card S) t ^ 2 : ℝ) : ℂ) •
          ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm ι),
            @ite _ (σ ∈ S) (Classical.propDecidable _)
              (Matrix.permMatrixHom (R := ℂ) σ * ρ * (Matrix.permMatrixHom (R := ℂ) σ)ᴴ) 0 := by
  classical
  rw [subgroupEvolution_def, krausChannel_def,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm ι)), subgroupKrausCoeff_one]
  congr 1
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, map_one,
      Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, smul_smul, Complex.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← sq]
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    by_cases hmem : σ ∈ S
    · rw [subgroupKrausCoeff_of_mem_ne_one hmem hne,
        ite_eq_left_of_eq_true _ _ (eq_true hmem)]
      simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Complex.star_def, Complex.conj_ofReal, ← sq, ← Complex.ofReal_pow]
    · rw [subgroupKrausCoeff_of_notMem hmem, ite_eq_right_of_eq_false _ _ (eq_false hmem)]
      simp

/-- Fundamental affine-interpolation formula for any subgroup $S \le \Sigma_n$ and $t \ge 0$:
$F^S_{(t,0)}(\rho) = e^{-t} \rho + (1 - e^{-t}) B_S(\rho)$. -/
theorem subgroupEvolution_eq_exp_add_average (S : Subgroup (Equiv.Perm ι)) {t : ℝ} (ht : 0 ≤ t)
    (ρ : Matrix ι ι ℂ) :
    subgroupEvolution S t ρ =
      (Real.exp (-t) : ℂ) • ρ + ((1 - Real.exp (-t) : ℝ) : ℂ) • subgroupAverage S ρ := by
  classical
  have hpos : 0 < Nat.card S := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨⟨1, S.one_mem⟩⟩
  rw [subgroupEvolution_eq_g_add_f_sum, subgroupAverage_eq_sum_subtype]
  let sS : Finset (Equiv.Perm ι) := Finset.univ.filter (· ∈ S)
  have h1S : (1 : Equiv.Perm ι) ∈ sS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.one_mem⟩
  have hsum_sub :
      ∑ σ : S, Matrix.permMatrixHom (R := ℂ) σ.1 * ρ *
          (Matrix.permMatrixHom (R := ℂ) σ.1)ᴴ =
        ρ + ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm ι),
          @ite _ (σ ∈ S) (Classical.propDecidable _)
            (Matrix.permMatrixHom (R := ℂ) σ * ρ * (Matrix.permMatrixHom (R := ℂ) σ)ᴴ) 0 := by
    have hsubtype :
        ∑ σ : S, Matrix.permMatrixHom (R := ℂ) σ.1 * ρ *
            (Matrix.permMatrixHom (R := ℂ) σ.1)ᴴ =
          ∑ σ ∈ sS, Matrix.permMatrixHom (R := ℂ) σ * ρ *
            (Matrix.permMatrixHom (R := ℂ) σ)ᴴ :=
      (Finset.sum_subtype sS (fun σ ↦ by simp [sS])
        (fun σ ↦ Matrix.permMatrixHom (R := ℂ) σ * ρ * (Matrix.permMatrixHom (R := ℂ) σ)ᴴ)).symm
    rw [hsubtype, ← Finset.add_sum_erase _ _ h1S]
    congr 1
    · simp
    · have h1_eq : (∑ σ ∈ sS.erase 1,
          Matrix.permMatrixHom (R := ℂ) σ * ρ * (Matrix.permMatrixHom (R := ℂ) σ)ᴴ) =
          ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm ι),
            if σ ∈ S then
              Matrix.permMatrixHom (R := ℂ) σ * ρ * (Matrix.permMatrixHom (R := ℂ) σ)ᴴ
            else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun σ _ ↦ rfl
        ext σ
        simp [sS, and_comm]
      rw [h1_eq]
  rw [hsum_sub, smul_smul, smul_add, ← add_assoc, ← add_smul]
  have hf_eq : (((1 - Real.exp (-t) : ℝ) : ℂ) * (Nat.card S : ℂ)⁻¹) =
      ((krausF (Nat.card S) t ^ 2 : ℝ) : ℂ) := by
    rw [krausF_sq (Nat.card S) ht]
    push_cast
    ring
  rw [hf_eq]
  congr 1
  have hg_eq : (Real.exp (-t) : ℂ) + ((krausF (Nat.card S) t ^ 2 : ℝ) : ℂ) =
      ((krausG (Nat.card S) t ^ 2 : ℝ) : ℂ) := by
    have hdiff := krausG_sq_sub_krausF_sq hpos ht
    have : Real.exp (-t) + krausF (Nat.card S) t ^ 2 = krausG (Nat.card S) t ^ 2 := by linarith
    exact_mod_cast this
  rw [hg_eq]

/-- The subgroup Kraus evolution $F^S_{(t,0)}$ packaged as a `CompletelyPositiveMap` on
`CStarMatrix ι ι ℂ`. -/
def subgroupKrausCStarMap (S : Subgroup (Equiv.Perm ι)) (t : ℝ) :
    CStarMatrix ι ι ℂ →CP CStarMatrix ι ι ℂ :=
  krausCStarMap (fun σ : Equiv.Perm ι ↦ subgroupKrausCoeff S t σ • Matrix.permMatrixHom (R := ℂ) σ)

/-- Evaluation of `Papers.arxiv_2102_00506.subgroupKrausCStarMap` agrees with
`Papers.arxiv_2102_00506.subgroupEvolution`. -/
@[simp, grind =]
theorem subgroupKrausCStarMap_apply (S : Subgroup (Equiv.Perm ι)) (t : ℝ)
    (ρ : CStarMatrix ι ι ℂ) :
    CStarMatrix.ofMatrix.symm (subgroupKrausCStarMap S t ρ) =
      subgroupEvolution S t (CStarMatrix.ofMatrix.symm ρ) :=
  krausCStarMap_apply _ ρ

/-- Complete positivity on finite extensions $\mathcal{H}_A \otimes \mathcal{H}_B$ for the
subgroup evolution map $F^S_{(t,0)}$. -/
theorem posSemidef_subgroupEvolution_kronecker {β : Type*} [Fintype β] [DecidableEq β]
    (S : Subgroup (Equiv.Perm ι)) (t : ℝ) {M : Matrix (ι × β) (ι × β) ℂ} (hM : M.PosSemidef) :
    (∑ σ : Equiv.Perm ι,
      ((subgroupKrausCoeff S t σ • Matrix.permMatrixHom (R := ℂ) σ) ⊗ₖ (1 : Matrix β β ℂ)) * M *
        ((subgroupKrausCoeff S t σ • Matrix.permMatrixHom (R := ℂ) σ) ⊗ₖ
          (1 : Matrix β β ℂ))ᴴ).PosSemidef :=
  posSemidef_krausChannel_kronecker
    (fun σ : Equiv.Perm ι ↦ subgroupKrausCoeff S t σ • Matrix.permMatrixHom (R := ℂ) σ) hM

/-- The subgroup Kraus evolution preserves density matrices for all $t \ge 0$. -/
theorem isDensityMatrix_subgroupEvolution (S : Subgroup (Equiv.Perm ι)) {t : ℝ} (ht : 0 ≤ t)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsDensityMatrix) :
    (subgroupEvolution S t ρ).IsDensityMatrix :=
  isDensityMatrix_perm_krausChannel (sum_subgroupKrausCoeff_mul_star S ht) hρ

/-- The subgroup Kraus evolution preserves trace for all $t \ge 0$. -/
theorem trace_subgroupEvolution (S : Subgroup (Equiv.Perm ι)) {t : ℝ} (ht : 0 ≤ t)
    (ρ : Matrix ι ι ℂ) :
    (subgroupEvolution S t ρ).trace = ρ.trace :=
  trace_krausChannel_eq_trace
    (by rw [sum_perm_kraus_conjTranspose_mul, sum_subgroupKrausCoeff_mul_star S ht, one_smul]) ρ

/-- The subgroup Kraus evolution satisfies the Markov semigroup law
$F^S_{(s - t, 0)} \circ F^S_{(t, 0)} = F^S_{(s, 0)}$ for all $0 \le t \le s$. -/
theorem subgroupEvolution_semigroup (S : Subgroup (Equiv.Perm ι)) {s t : ℝ}
    (ht : 0 ≤ t) (hst : t ≤ s) (ρ : Matrix ι ι ℂ) :
    subgroupEvolution S (s - t) (subgroupEvolution S t ρ) = subgroupEvolution S s ρ := by
  have hst0 : 0 ≤ s - t := sub_nonneg.mpr hst
  have hs0 : 0 ≤ s := ht.trans hst
  rw [subgroupEvolution_eq_exp_add_average S hst0, subgroupEvolution_eq_exp_add_average S ht,
    subgroupEvolution_eq_exp_add_average S hs0]
  rw [subgroupAverage_add, subgroupAverage_smul, subgroupAverage_smul, subgroupAverage_idem]
  simp only [smul_add, smul_smul, add_assoc, ← add_smul]
  have hexp : Real.exp (-(s - t)) * Real.exp (-t) = Real.exp (-s) := by
    rw [← Real.exp_add]; congr 1; ring
  have hc1 : (Real.exp (-(s - t)) : ℂ) * (Real.exp (-t) : ℂ) = (Real.exp (-s) : ℂ) := by
    exact_mod_cast hexp
  have hc2 : (Real.exp (-(s - t)) : ℂ) * ((1 - Real.exp (-t) : ℝ) : ℂ) +
      ((1 - Real.exp (-(s - t)) : ℝ) : ℂ) *
        ((Real.exp (-t) : ℂ) + ((1 - Real.exp (-t) : ℝ) : ℂ)) =
      ((1 - Real.exp (-s) : ℝ) : ℂ) := by
    have hreal : Real.exp (-(s - t)) * (1 - Real.exp (-t)) +
        (1 - Real.exp (-(s - t))) * (Real.exp (-t) + (1 - Real.exp (-t))) =
        1 - Real.exp (-s) := by
      have : Real.exp (-(s - t)) * Real.exp (-t) = Real.exp (-s) := hexp
      linarith
    exact_mod_cast hreal
  rw [hc1, hc2]

/-- Orbit-stabilizer formula for the subgroup average of a diagonal matrix:
$(B_S(\mathrm{diag}(\lambda)))_{ii} = \frac{1}{|S \cdot i|} \sum_{j \in S \cdot i} \lambda_j$. -/
theorem subgroupAverage_diagonal (S : Subgroup (Equiv.Perm ι)) (lam : ι → ℂ) :
    subgroupAverage S (Matrix.diagonal lam) =
      Matrix.diagonal fun i ↦
        ((subgroupOrbitFinset S i).card : ℂ)⁻¹ *
          ∑ j ∈ subgroupOrbitFinset S i, lam j := by
  classical
  rw [subgroupAverage_eq_sum_subtype]
  simp_rw [permMatrixHom_conj_diagonal]
  have hsum_diag :
      ∑ σ : S, Matrix.diagonal (lam ∘ ⇑σ.1⁻¹) =
        Matrix.diagonal fun i ↦ ∑ σ : S, lam (σ.1⁻¹ i) := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.diagonal_apply, Function.comp_apply]
    by_cases hij : i = j <;> simp [hij]
  rw [hsum_diag, ← Matrix.diagonal_smul]
  congr 1
  ext i
  rw [Pi.smul_apply]
  have hfiber :
      ∑ σ : S, lam (σ.1⁻¹ i) =
        ∑ j ∈ subgroupOrbitFinset S i,
          ∑ _σ ∈ Finset.univ.filter (fun σ : S ↦ σ.1⁻¹ i = j), lam j := by
    have hcomp :
        ∑ σ : S, lam (σ.1⁻¹ i) =
          ∑ σ : S, lam (σ.1 i) :=
      Equiv.sum_comp (Equiv.inv S) (fun σ : S ↦ lam (σ.1 i))
    have hcomp2 :
        ∑ j ∈ subgroupOrbitFinset S i,
            ∑ _σ ∈ Finset.univ.filter (fun σ : S ↦ σ.1⁻¹ i = j), lam j =
          ∑ j ∈ subgroupOrbitFinset S i,
            ∑ _σ ∈ Finset.univ.filter (fun σ : S ↦ σ.1 i = j), lam j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.sum_bij (fun σ _ ↦ σ⁻¹) ?_ ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        simpa using hσ
      · intro σ₁ _ σ₂ _ h; exact inv_injective h
      · intro τ hτ
        refine ⟨τ⁻¹, ?_, inv_inv τ⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        simpa using hτ
      · intro _ _; rfl
    rw [hcomp, hcomp2]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : S ↦ σ.1 i)
      (t := subgroupOrbitFinset S i)]
    · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun σ hσ ↦ ?_
      rw [(Finset.mem_filter.mp hσ).2]
    · intro σ _
      rw [mem_subgroupOrbitFinset_iff]
      exact ⟨σ, rfl⟩
  rw [hfiber]
  have hstab_card : ∀ j ∈ subgroupOrbitFinset S i,
      (Finset.univ.filter (fun σ : S ↦ σ.1⁻¹ i = j)).card =
        Nat.card (MulAction.stabilizer S i) := by
    intro j hj
    rw [mem_subgroupOrbitFinset_iff] at hj
    obtain ⟨g, rfl⟩ := hj
    have hbij :
        (Finset.univ.filter (fun σ : S ↦ σ.1⁻¹ i = g • i)).card =
          (Finset.univ.filter (fun τ : S ↦ τ ∈ MulAction.stabilizer S i)).card := by
      refine Finset.card_bij (fun σ _ ↦ g⁻¹ * σ⁻¹) ?_ ?_ ?_
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, MulAction.mem_stabilizer_iff]
          at hσ ⊢
        change g⁻¹ • (σ⁻¹ • i) = i
        have hσ' : σ⁻¹ • i = g • i := hσ
        rw [hσ', inv_smul_smul]
      · intro σ₁ _ σ₂ _ h
        exact inv_injective (mul_left_cancel h)
      · intro τ hτ
        refine ⟨(g * τ)⁻¹, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, MulAction.mem_stabilizer_iff]
          at hτ ⊢
        change (g * τ) • i = g • i
        rw [mul_smul, hτ]
    rw [hbij, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have horb_stab :
      (subgroupOrbitFinset S i).card * Nat.card (MulAction.stabilizer S i) = Nat.card S := by
    have hcard_orb : (subgroupOrbitFinset S i).card = Nat.card (MulAction.orbit S i) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1
    rw [hcard_orb, ← Nat.card_prod]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup S i)
  have hsum_eq :
      ∑ j ∈ subgroupOrbitFinset S i,
          ∑ _σ ∈ Finset.univ.filter (fun σ : S ↦ σ.1⁻¹ i = j), lam j =
        (Nat.card (MulAction.stabilizer S i) : ℂ) * ∑ j ∈ subgroupOrbitFinset S i, lam j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_const, hstab_card j hj, nsmul_eq_mul]
  rw [hsum_eq, smul_eq_mul, ← mul_assoc]
  have hSpos : 0 < Nat.card S := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨⟨1, S.one_mem⟩⟩
  have hSne : (Nat.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hSpos.ne'
  have horb_pos : 0 < (subgroupOrbitFinset S i).card :=
    Finset.card_pos.mpr ⟨i, (mem_subgroupOrbitFinset_iff S i i).mpr (MulAction.mem_orbit_self i)⟩
  have horb_ne : ((subgroupOrbitFinset S i).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr horb_pos.ne'
  have hcast :
      ((subgroupOrbitFinset S i).card : ℂ) * (Nat.card (MulAction.stabilizer S i) : ℂ) =
        (Nat.card S : ℂ) := by
    exact_mod_cast horb_stab
  have hratio :
      (Nat.card S : ℂ)⁻¹ * (Nat.card (MulAction.stabilizer S i) : ℂ) =
        ((subgroupOrbitFinset S i).card : ℂ)⁻¹ := by
    field_simp [hSne, horb_ne]
    rw [← hcast]
    ring
  rw [hratio]

/-- Explicit diagonal formula for the subgroup evolution of a diagonal matrix for $t \ge 0$:
$(F^S_{(t,0)}(\mathrm{diag}(\lambda)))_{ii} =
e^{-t}\lambda_i + (1 - e^{-t})\frac{1}{|S \cdot i|}\sum_{j \in S \cdot i}\lambda_j$. -/
theorem subgroupEvolution_diagonal (S : Subgroup (Equiv.Perm ι)) {t : ℝ} (ht : 0 ≤ t)
    (lam : ι → ℂ) :
    subgroupEvolution S t (Matrix.diagonal lam) =
      Matrix.diagonal fun i ↦
        (Real.exp (-t) : ℂ) * lam i +
          ((1 - Real.exp (-t) : ℝ) : ℂ) *
            (((subgroupOrbitFinset S i).card : ℂ)⁻¹ *
              ∑ j ∈ subgroupOrbitFinset S i, lam j) := by
  rw [subgroupEvolution_eq_exp_add_average S ht, subgroupAverage_diagonal, ← Matrix.diagonal_smul,
    ← Matrix.diagonal_smul, Matrix.diagonal_add]
  rfl

/-- Equivalence of subgroup Kraus maps (`K_S ≅ K_T`): $S$ and $T$ determine the same evolution
function on all diagonal complex matrices $D_n(\mathbb{C})$ for all $t \ge 0$. -/
def SubgroupKrausEquiv (S T : Subgroup (Equiv.Perm ι)) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ lam : ι → ℂ,
    subgroupEvolution S t (Matrix.diagonal lam) = subgroupEvolution T t (Matrix.diagonal lam)

/-- Definitional expansion of `Papers.arxiv_2102_00506.SubgroupKrausEquiv`. -/
theorem subgroupKrausEquiv_def (S T : Subgroup (Equiv.Perm ι)) :
    SubgroupKrausEquiv S T =
      (∀ (t : ℝ), 0 ≤ t → ∀ lam : ι → ℂ,
        subgroupEvolution S t (Matrix.diagonal lam) =
          subgroupEvolution T t (Matrix.diagonal lam)) := by rfl

/-- Characterization of `Papers.arxiv_2102_00506.SubgroupKrausEquiv`. -/
@[simp, grind =]
theorem subgroupKrausEquiv_iff (S T : Subgroup (Equiv.Perm ι)) :
    SubgroupKrausEquiv S T ↔
      ∀ (t : ℝ), 0 ≤ t → ∀ lam : ι → ℂ,
        subgroupEvolution S t (Matrix.diagonal lam) =
          subgroupEvolution T t (Matrix.diagonal lam) := Iff.rfl

private lemma same_orbits_of_eq_on_basis (S T : Subgroup (Equiv.Perm ι))
    (h1 : ∀ j : ι,
      subgroupEvolution S 1 (Matrix.diagonal (Pi.single j (1 : ℂ))) =
        subgroupEvolution T 1 (Matrix.diagonal (Pi.single j (1 : ℂ)))) :
    ∀ i : ι, MulAction.orbit S i = MulAction.orbit T i := by
  classical
  intro i
  ext j
  have hj := h1 j
  rw [subgroupEvolution_eq_exp_add_average S zero_le_one,
    subgroupEvolution_eq_exp_add_average T zero_le_one] at hj
  have hcancel := add_left_cancel hj
  have hc_ne : ((1 - Real.exp (-1) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have havg := smul_right_injective (Matrix ι ι ℂ) hc_ne hcancel
  rw [subgroupAverage_diagonal, subgroupAverage_diagonal] at havg
  have hii := congrArg (fun M : Matrix ι ι ℂ ↦ M i i) havg
  simp only [Matrix.diagonal_apply_eq] at hii
  have hsum_single : ∀ U : Subgroup (Equiv.Perm ι),
      ((subgroupOrbitFinset U i).card : ℂ)⁻¹ *
        ∑ k ∈ subgroupOrbitFinset U i, Pi.single j (1 : ℂ) k =
        if j ∈ MulAction.orbit U i then ((subgroupOrbitFinset U i).card : ℂ)⁻¹ else 0 := by
    intro U
    by_cases hmem : j ∈ MulAction.orbit U i
    · have hjf : j ∈ subgroupOrbitFinset U i := (mem_subgroupOrbitFinset_iff U i j).mpr hmem
      rw [Finset.sum_eq_single j]
      · simp [hmem]
      · intro k _ hkj; simp [hkj]
      · intro h; exact absurd hjf h
    · have hzero : ∑ k ∈ subgroupOrbitFinset U i, Pi.single j (1 : ℂ) k = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hkj : k ≠ j := fun h ↦ hmem (h ▸ (mem_subgroupOrbitFinset_iff U i k).mp hk)
          simp [hkj]
      simp [hmem, hzero]
  rw [hsum_single S, hsum_single T] at hii
  have horb_ne : ∀ U : Subgroup (Equiv.Perm ι),
      ((subgroupOrbitFinset U i).card : ℂ)⁻¹ ≠ 0 := fun U ↦ by
    apply inv_ne_zero
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
      ⟨i, (mem_subgroupOrbitFinset_iff U i i).mpr (MulAction.mem_orbit_self i)⟩).ne'
  by_cases hS : j ∈ MulAction.orbit S i <;> by_cases hT : j ∈ MulAction.orbit T i
  · simp [hS, hT]
  · simp only [hS, hT, ↓reduceIte] at hii
    exact absurd hii (horb_ne S)
  · simp only [hS, hT, ↓reduceIte] at hii
    exact absurd hii.symm (horb_ne T)
  · simp [hS, hT]

/-- Subgroup Kraus equivalence criterion: two subgroup Kraus maps $K_S$ and $K_T$ are equivalent
if and only if $S$ and $T$ induce the same orbits on $\iota$. -/
theorem subgroupKrausEquiv_iff_same_orbits (S T : Subgroup (Equiv.Perm ι)) :
    SubgroupKrausEquiv S T ↔ ∀ i : ι, MulAction.orbit S i = MulAction.orbit T i := by
  constructor
  · intro h
    exact same_orbits_of_eq_on_basis S T fun j ↦ h 1 zero_le_one (Pi.single j (1 : ℂ))
  · intro horb t ht lam
    rw [subgroupEvolution_eq_exp_add_average S ht, subgroupEvolution_eq_exp_add_average T ht,
      subgroupAverage_diagonal, subgroupAverage_diagonal]
    have hdiag :
        (fun i : ι ↦
            ((subgroupOrbitFinset S i).card : ℂ)⁻¹ * ∑ j ∈ subgroupOrbitFinset S i, lam j) =
          (fun i : ι ↦
            ((subgroupOrbitFinset T i).card : ℂ)⁻¹ * ∑ j ∈ subgroupOrbitFinset T i, lam j) := by
      ext i
      have hfin : subgroupOrbitFinset S i = subgroupOrbitFinset T i := by
        ext k
        simp [mem_subgroupOrbitFinset_iff, horb i]
      rw [hfin]
    rw [hdiag]

/-- Partition-level reformulation of subgroup Kraus equivalence: $K_S \cong K_T$ if and only if
the partitions of $\iota$ into orbits $\{S \cdot i \mid i \in \iota\}$ and
$\{T \cdot i \mid i \in \iota\}$ coincide. -/
theorem subgroupKrausEquiv_iff_range_orbit_eq (S T : Subgroup (Equiv.Perm ι)) :
    SubgroupKrausEquiv S T ↔
      Set.range (fun i : ι ↦ MulAction.orbit S i) =
        Set.range (fun i : ι ↦ MulAction.orbit T i) := by
  rw [subgroupKrausEquiv_iff_same_orbits]
  constructor
  · intro h; ext O; simp [h]
  · intro h i
    have hi : MulAction.orbit S i ∈ Set.range (fun k : ι ↦ MulAction.orbit T k) := by
      rw [← h]; exact ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := hi
    dsimp only at hk
    have hik : i ∈ MulAction.orbit T k := by
      rw [hk]; exact MulAction.mem_orbit_self i
    rw [← hk, MulAction.orbit_eq_iff.mpr hik]

/-- Agreement of $F^S_{(t,0)}$ and $F^T_{(t,0)}$ on all diagonal density matrices already implies
equivalence `SubgroupKrausEquiv S T` on all of $D_n(\mathbb{C})$. -/
theorem subgroupKrausEquiv_of_eq_on_diagonal_densityMatrices (S T : Subgroup (Equiv.Perm ι))
    (h : ∀ (t : ℝ), 0 ≤ t → ∀ lam : ι → ℝ,
      (∀ i, 0 ≤ lam i) → (∑ i, lam i = 1) →
        subgroupEvolution S t (Matrix.diagonal fun i ↦ (lam i : ℂ)) =
          subgroupEvolution T t (Matrix.diagonal fun i ↦ (lam i : ℂ))) :
    SubgroupKrausEquiv S T := by
  rw [subgroupKrausEquiv_iff_same_orbits]
  refine same_orbits_of_eq_on_basis S T fun j ↦ ?_
  have h1 := h 1 zero_le_one (Pi.single j (1 : ℝ))
    (fun i ↦ by by_cases hij : i = j <;> simp [hij]) (by simp)
  have heq : (fun i : ι ↦ (((Pi.single j (1 : ℝ) : ι → ℝ) i : ℝ) : ℂ)) =
      Pi.single j (1 : ℂ) := by
    ext i
    by_cases hij : i = j <;> simp [hij]
  rwa [heq] at h1

/-- Counterexample showing that Kraus-equivalent subgroups need not have equal cardinality: for
$n = 3$, the cyclic subgroup $S = \langle (0\;1\;2) \rangle$ (order $3$) and $T = \Sigma_3$
(order $6$) satisfy `SubgroupKrausEquiv S T` yet $|S| \ne |T|$. -/
theorem exists_subgroupKrausEquiv_card_ne :
    ∃ S T : Subgroup (Equiv.Perm (Fin 3)),
      SubgroupKrausEquiv S T ∧ Nat.card S ≠ Nat.card T := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let S : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers σ
  refine ⟨S, ⊤, ?_, ?_⟩
  · rw [subgroupKrausEquiv_iff_same_orbits]
    intro i
    have hS_univ : MulAction.orbit S i = Set.univ := by
      ext j
      simp only [Set.mem_univ, iff_true, MulAction.mem_orbit_iff]
      have h0 : σ 0 = 1 := by decide
      have h1 : σ 1 = 2 := by decide
      have h2 : σ 2 = 0 := by decide
      fin_cases i <;> fin_cases j
      · exact ⟨⟨1, S.one_mem⟩, rfl⟩
      · exact ⟨⟨σ, Subgroup.mem_zpowers σ⟩, h0⟩
      · exact ⟨⟨σ ^ 2, Subgroup.pow_mem S (Subgroup.mem_zpowers σ) 2⟩, by
          change (σ * (σ * 1)) 0 = 2; simp [h0, h1]⟩
      · exact ⟨⟨σ ^ 2, Subgroup.pow_mem S (Subgroup.mem_zpowers σ) 2⟩, by
          change (σ * (σ * 1)) 1 = 0; simp [h1, h2]⟩
      · exact ⟨⟨1, S.one_mem⟩, rfl⟩
      · exact ⟨⟨σ, Subgroup.mem_zpowers σ⟩, h1⟩
      · exact ⟨⟨σ, Subgroup.mem_zpowers σ⟩, h2⟩
      · exact ⟨⟨σ ^ 2, Subgroup.pow_mem S (Subgroup.mem_zpowers σ) 2⟩, by
          change (σ * (σ * 1)) 2 = 1; simp [h2, h0]⟩
      · exact ⟨⟨1, S.one_mem⟩, rfl⟩
    have hT_univ : MulAction.orbit (⊤ : Subgroup (Equiv.Perm (Fin 3))) i = Set.univ := by
      ext j
      simp only [Set.mem_univ, iff_true, MulAction.mem_orbit_iff]
      exact ⟨⟨Equiv.swap i j, trivial⟩, Equiv.swap_apply_left i j⟩
    rw [hS_univ, hT_univ]
  · have hord : orderOf σ = 3 := by
      have h3 : σ.IsThreeCycle := by
        simpa [σ, Equiv.swap_comm (0 : Fin 3) 1] using
          Equiv.Perm.isThreeCycle_swap_mul_swap_same (a := (1 : Fin 3)) (b := 0) (c := 2)
            (by decide) (by decide) (by decide)
      exact h3.orderOf
    have hcardS : Nat.card S = 3 := by
      rw [Nat.card_zpowers, hord]
    have hcardT : Nat.card (⊤ : Subgroup (Equiv.Perm (Fin 3))) = 6 := by
      rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      decide
    omega

/-- Reduction to cyclic subgroups: for every subgroup $S \le \Sigma_n$, there exists
$\sigma \in \Sigma_n$ such that $K_S \cong K_{\langle \sigma \rangle}$. -/
theorem exists_cyclic_subgroupKrausEquiv (S : Subgroup (Equiv.Perm ι)) :
    ∃ σ : Equiv.Perm ι, SubgroupKrausEquiv S (Subgroup.zpowers σ) := by
  let orbits : Finset (Finset ι) := Finset.univ.image (subgroupOrbitFinset S)
  let orbitLists : List (List ι) := orbits.toList.map Finset.toList
  have hnodup : ∀ l ∈ orbitLists, l.Nodup := by
    intro l hl
    obtain ⟨O, _, rfl⟩ := List.mem_map.mp hl
    exact Finset.nodup_toList O
  have hdisj : orbitLists.Pairwise List.Disjoint := by
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (Finset.nodup_toList orbits)
    intro O₁ O₂ hO₁ hO₂ hne
    rw [Finset.mem_toList] at hO₁ hO₂
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hO₁
    obtain ⟨i₂, _, rfl⟩ := Finset.mem_image.mp hO₂
    intro x hx₁ hx₂
    rw [Finset.mem_toList, mem_subgroupOrbitFinset_iff] at hx₁ hx₂
    apply hne
    ext y
    simp only [mem_subgroupOrbitFinset_iff]
    have h1 : MulAction.orbit S i₁ = MulAction.orbit S x := (MulAction.orbit_eq_iff.mpr hx₁).symm
    have h2 : MulAction.orbit S i₂ = MulAction.orbit S x := (MulAction.orbit_eq_iff.mpr hx₂).symm
    rw [h1, h2]
  let cycles : List (Equiv.Perm ι) := orbitLists.map List.formPerm
  let σ : Equiv.Perm ι := cycles.prod
  have htail_fix : ∀ (L : List (List ι)) (x : ι), (∀ l' ∈ L, x ∉ l') →
      (L.map List.formPerm).prod x = x := by
    intro L
    induction L with
    | nil => intro _ _; rfl
    | cons a as ihas =>
      intro x hmem_not
      simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
      rw [ihas x (fun l' hl' ↦ hmem_not l' (List.mem_cons_of_mem a hl'))]
      exact List.formPerm_apply_of_notMem (hmem_not a List.mem_cons_self)
  have hprod_apply : ∀ (l : List ι), l ∈ orbitLists → ∀ x ∈ l, σ x = l.formPerm x := by
    have hgen : ∀ (L : List (List ι)),
        L.Pairwise List.Disjoint →
        ∀ l ∈ L, ∀ x ∈ l, (L.map List.formPerm).prod x = l.formPerm x := by
      intro L hL
      induction L with
      | nil => intro _ hl; cases hl
      | cons hd tl ih =>
        rw [List.pairwise_cons] at hL
        intro l hl x hx
        simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
        rcases List.mem_cons.mp hl with rfl | hltl
        · rw [htail_fix tl x (fun l' hl' hmem ↦ hL.1 l' hl' hx hmem)]
        · rw [ih hL.2 l hltl x hx]
          have hmem_l : l.formPerm x ∈ l := List.formPerm_mem_iff_mem.mpr hx
          have hnot_hd : l.formPerm x ∉ hd := fun hhd ↦ hL.1 l hltl hhd hmem_l
          exact List.formPerm_apply_of_notMem hnot_hd
    exact hgen orbitLists hdisj
  have hform_inv_mem : ∀ (l : List ι) (m : ℕ), ∀ y ∈ l, (l.formPerm⁻¹ ^ m) y ∈ l := by
    intro l m
    induction m with
    | zero => intro y hy; exact hy
    | succ m ihm =>
      intro y hy
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hself : l.formPerm (l.formPerm⁻¹ ((l.formPerm⁻¹ ^ m) y)) ∈ l := by
        change (l.formPerm * l.formPerm⁻¹) ((l.formPerm⁻¹ ^ m) y) ∈ l
        simpa using ihm y hy
      exact List.formPerm_mem_iff_mem.mp hself
  have hprod_zpow : ∀ (l : List ι), l ∈ orbitLists → ∀ (k : ℤ) (x : ι), x ∈ l →
      (σ ^ k) x = (l.formPerm ^ k) x := by
    intro l hl k
    have hnat : ∀ (n : ℕ) (x : ι), x ∈ l → (σ ^ n) x = (l.formPerm ^ n) x := by
      intro n
      induction n with
      | zero => intro x _; rfl
      | succ n ihn =>
        intro x hx
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ihn x hx]
        have hmem : (l.formPerm ^ n) x ∈ l := by
          clear ihn
          induction n with
          | zero => exact hx
          | succ m ihm =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            exact List.formPerm_mem_iff_mem.mpr ihm
        exact hprod_apply l hl _ hmem
    cases k with
    | ofNat n => exact hnat n
    | negSucc n =>
      intro x hx
      rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
      have hinv_mem : (l.formPerm⁻¹ ^ (n + 1)) x ∈ l := hform_inv_mem l (n + 1) x hx
      apply (σ ^ (n + 1)).injective
      have hσ_cancel : (σ ^ (n + 1)) (((σ ^ (n + 1))⁻¹) x) = x := by
        change (σ ^ (n + 1) * (σ ^ (n + 1))⁻¹) x = x
        simp
      have hl_cancel : (l.formPerm ^ (n + 1)) (((l.formPerm ^ (n + 1))⁻¹) x) = x := by
        change (l.formPerm ^ (n + 1) * (l.formPerm ^ (n + 1))⁻¹) x = x
        simp
      rw [← inv_pow] at hl_cancel hσ_cancel
      rw [hσ_cancel, hnat (n + 1) _ hinv_mem, hl_cancel]
  refine ⟨σ, (subgroupKrausEquiv_iff_same_orbits S (Subgroup.zpowers σ)).mpr fun i ↦ ?_⟩
  let O := subgroupOrbitFinset S i
  have hO_mem : O ∈ orbits := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  let l := O.toList
  have hl_mem : l ∈ orbitLists := List.mem_map.mpr ⟨O, (Finset.mem_toList).mpr hO_mem, rfl⟩
  have hl_nodup : l.Nodup := hnodup l hl_mem
  have hi_l : i ∈ l := (Finset.mem_toList).mpr
    ((mem_subgroupOrbitFinset_iff S i i).mpr (MulAction.mem_orbit_self i))
  ext j
  rw [← mem_subgroupOrbitFinset_iff S i j, ← Finset.mem_toList]
  change j ∈ l ↔ j ∈ MulAction.orbit (Subgroup.zpowers σ) i
  constructor
  · intro hj
    have hsame : l.formPerm.SameCycle i j := by
      by_cases hij : i = j
      · subst hij; exact Equiv.Perm.SameCycle.rfl
      · by_cases hlen : 2 ≤ l.length
        · have hcyc := List.isCycle_formPerm hl_nodup hlen
          have hni : l.formPerm i ≠ i :=
            (List.formPerm_apply_mem_ne_self_iff l hl_nodup i hi_l).mpr hlen
          have hnj : l.formPerm j ≠ j :=
            (List.formPerm_apply_mem_ne_self_iff l hl_nodup j hj).mpr hlen
          exact hcyc.sameCycle hni hnj
        · exfalso
          have h1 : l.length ≤ 1 := by omega
          rcases l with _ | ⟨a, tl⟩
          · cases hi_l
          · have htl : tl = [] := by
              cases tl with
              | nil => rfl
              | cons b bs => simp at h1
            subst htl
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_l hj
            exact hij (hi_l.trans hj.symm)
    obtain ⟨k, hk⟩ := hsame
    refine ⟨⟨σ ^ k, Subgroup.zpow_mem (Subgroup.zpowers σ) (Subgroup.mem_zpowers σ) k⟩, ?_⟩
    change (σ ^ k) i = j
    rw [hprod_zpow l hl_mem k i hi_l, hk]
  · rintro ⟨⟨g, hg⟩, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    change (σ ^ k) i ∈ l
    rw [hprod_zpow l hl_mem k i hi_l]
    cases k with
    | ofNat n =>
      induction n with
      | zero => exact hi_l
      | succ m ihm =>
        rw [Int.ofNat_eq_natCast, zpow_natCast, pow_succ', Equiv.Perm.mul_apply]
        exact List.formPerm_mem_iff_mem.mpr (by simpa using ihm)
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow]
      exact hform_inv_mem l (n + 1) i hi_l

/-- Average covariance under subgroup conjugation: for $S = \tau T \tau^{-1}$,
$B_S(\rho) = R_\tau B_T(R_\tau^\dagger \rho R_\tau) R_\tau^\dagger$. -/
theorem subgroupAverage_conj_subgroup (T : Subgroup (Equiv.Perm ι)) (τ : Equiv.Perm ι)
    (ρ : Matrix ι ι ℂ) :
    subgroupAverage (Subgroup.map (MulAut.conj τ).toMonoidHom T) ρ =
      Matrix.permMatrixHom (R := ℂ) τ *
        subgroupAverage T
          ((Matrix.permMatrixHom (R := ℂ) τ)ᴴ * ρ * Matrix.permMatrixHom (R := ℂ) τ) *
        (Matrix.permMatrixHom (R := ℂ) τ)ᴴ := by
  classical
  let S := Subgroup.map (MulAut.conj τ).toMonoidHom T
  rw [subgroupAverage_eq_sum_subtype S, subgroupAverage_eq_sum_subtype T, card_conj_subgroup_eq]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  let e : T ≃ S := ((MulAut.conj τ).subgroupMap T).toEquiv
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have he : (e σ).1 = τ * σ.1 * τ⁻¹ := rfl
  rw [he, map_mul, map_mul, ← conjTranspose_permMatrixHom]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Evolution covariance under subgroup conjugation: for $S = \tau T \tau^{-1}$ and $t \ge 0$,
$F^S_{(t,0)}(\rho) = R_\tau F^T_{(t,0)}(R_\tau^\dagger \rho R_\tau) R_\tau^\dagger$. -/
theorem subgroupEvolution_conj_subgroup (T : Subgroup (Equiv.Perm ι)) (τ : Equiv.Perm ι)
    {t : ℝ} (ht : 0 ≤ t) (ρ : Matrix ι ι ℂ) :
    subgroupEvolution (Subgroup.map (MulAut.conj τ).toMonoidHom T) t ρ =
      Matrix.permMatrixHom (R := ℂ) τ *
        subgroupEvolution T t
          ((Matrix.permMatrixHom (R := ℂ) τ)ᴴ * ρ * Matrix.permMatrixHom (R := ℂ) τ) *
        (Matrix.permMatrixHom (R := ℂ) τ)ᴴ := by
  rw [subgroupEvolution_eq_exp_add_average _ ht, subgroupEvolution_eq_exp_add_average T ht,
    subgroupAverage_conj_subgroup T τ ρ]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hρ :
      Matrix.permMatrixHom (R := ℂ) τ *
          ((Matrix.permMatrixHom (R := ℂ) τ)ᴴ * ρ * Matrix.permMatrixHom (R := ℂ) τ) *
          (Matrix.permMatrixHom (R := ℂ) τ)ᴴ = ρ := by
    calc Matrix.permMatrixHom (R := ℂ) τ *
            ((Matrix.permMatrixHom (R := ℂ) τ)ᴴ * ρ * Matrix.permMatrixHom (R := ℂ) τ) *
            (Matrix.permMatrixHom (R := ℂ) τ)ᴴ
        = (Matrix.permMatrixHom (R := ℂ) τ * (Matrix.permMatrixHom (R := ℂ) τ)ᴴ) * ρ *
            (Matrix.permMatrixHom (R := ℂ) τ * (Matrix.permMatrixHom (R := ℂ) τ)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = ρ := by
        have hτ : Matrix.permMatrixHom (R := ℂ) τ * (Matrix.permMatrixHom (R := ℂ) τ)ᴴ = 1 := by
          rw [conjTranspose_permMatrixHom, ← map_mul, mul_inv_cancel, map_one]
        rw [hτ, Matrix.one_mul, Matrix.mul_one]
  rw [hρ]

private lemma swap01_pow_cases (n : ℕ) :
    Equiv.swap (0 : Fin 3) 1 ^ n = 1 ∨ Equiv.swap (0 : Fin 3) 1 ^ n = Equiv.swap 0 1 := by
  induction n with
  | zero => exact Or.inl (pow_zero _)
  | succ n ih =>
    rcases ih with h | h <;> rw [pow_succ, h]
    · exact Or.inr (one_mul _)
    · exact Or.inl (Equiv.swap_mul_self 0 1)

private lemma swap01_zpow_cases (k : ℤ) :
    Equiv.swap (0 : Fin 3) 1 ^ k = 1 ∨ Equiv.swap (0 : Fin 3) 1 ^ k = Equiv.swap 0 1 := by
  cases k with
  | ofNat n => exact swap01_pow_cases n
  | negSucc n =>
    rw [zpow_negSucc]
    rcases swap01_pow_cases (n + 1) with h | h <;> simp [h]

/-- Counterexample showing that $B_T(\rho)$ and $B_{\tau T \tau^{-1}}(\rho)$ (and the
corresponding evolutions at $t = 1$) generally differ without conjugating $\rho$: for $n = 3$,
$T = \langle (0\;1) \rangle$, $\tau = (1\;2)$, and $\rho = \mathrm{diag}(1, 0, 0)$, the two
averages and evolutions are unequal. -/
theorem exists_conj_subgroup_sum_ne :
    ∃ (T : Subgroup (Equiv.Perm (Fin 3))) (τ : Equiv.Perm (Fin 3))
      (ρ : Matrix (Fin 3) (Fin 3) ℂ),
      ρ.IsDensityMatrix ∧
      subgroupAverage T ρ ≠
        subgroupAverage (Subgroup.map (MulAut.conj τ).toMonoidHom T) ρ ∧
      subgroupEvolution T 1 ρ ≠
        subgroupEvolution (Subgroup.map (MulAut.conj τ).toMonoidHom T) 1 ρ := by
  classical
  let T : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers (Equiv.swap 0 1)
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let S : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.map (MulAut.conj τ).toMonoidHom T
  let lam : Fin 3 → ℝ := ![1, 0, 0]
  let ρ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun i ↦ (lam i : ℂ)
  have havg_ne : subgroupAverage T ρ ≠ subgroupAverage S ρ := by
    intro h
    have hdiagT := subgroupAverage_diagonal T (fun i ↦ (lam i : ℂ))
    have hdiagS := subgroupAverage_diagonal S (fun i ↦ (lam i : ℂ))
    have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 1 1) h
    rw [hdiagT, hdiagS] at h11
    simp only [Matrix.diagonal_apply_eq] at h11
    have horbT : subgroupOrbitFinset T (1 : Fin 3) = {0, 1} := by
      ext j
      rw [mem_subgroupOrbitFinset_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨g, hg⟩, rfl⟩
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        rcases swap01_zpow_cases k with h1 | h2
        · right; change (Equiv.swap (0 : Fin 3) 1 ^ k) 1 = 1; rw [h1]; rfl
        · left; change (Equiv.swap (0 : Fin 3) 1 ^ k) 1 = 0; rw [h2]; decide
      · rintro (rfl | rfl)
        · exact ⟨⟨Equiv.swap 0 1, Subgroup.mem_zpowers _⟩, by decide⟩
        · exact ⟨⟨1, T.one_mem⟩, rfl⟩
    have horbS : subgroupOrbitFinset S (1 : Fin 3) = {1} := by
      ext j
      rw [mem_subgroupOrbitFinset_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨g, hg⟩, rfl⟩
        obtain ⟨t, ht, rfl⟩ := Subgroup.mem_map.mp hg
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ht
        rcases swap01_zpow_cases k with h1 | h2
        · change (τ * (Equiv.swap (0 : Fin 3) 1 ^ k) * τ⁻¹) 1 = 1
          rw [h1, mul_one, mul_inv_cancel]; rfl
        · change (τ * (Equiv.swap (0 : Fin 3) 1 ^ k) * τ⁻¹) 1 = 1
          rw [h2]; decide
      · rintro rfl
        exact MulAction.mem_orbit_self 1
    rw [horbT, horbS] at h11
    simp [lam] at h11
  refine ⟨T, τ, ρ, ?_, havg_ne, ?_⟩
  · exact isDensityMatrix_diagonal_ofReal (fun i ↦ by fin_cases i <;> norm_num [lam])
      (by simp [Fin.sum_univ_three, lam])
  · intro hev
    rw [subgroupEvolution_eq_exp_add_average T zero_le_one,
      subgroupEvolution_eq_exp_add_average S zero_le_one] at hev
    have hc_ne : ((1 - Real.exp (-1) : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    exact havg_ne (smul_right_injective (Matrix (Fin 3) (Fin 3) ℂ) hc_ne (add_left_cancel hev))

end SubgroupKraus

end Papers.arxiv_2102_00506
