module

/- Source paper attribution (adapted work):
   Adapted from: N. Uday Kiran, "An Algebraic Approach to q-Partial Fractions and
   Sylvester Denumerants", arXiv:2104.10989, https://arxiv.org/abs/2104.10989
   (The Ramanujan Journal, DOI: 10.1007/s11139-022-00595-z). Copyright (c) 2021-2022
   N. Uday Kiran, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source work; no endorsement by the original author is implied.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2104_10989.DegenerateBernoulli
public import Papers.arxiv_2104_10989.ExtendedCoverUp
public import Papers.arxiv_2104_10989.FiniteFourier

/-!
# Generalized Fourier-Dedekind Sums, Zagier Sums, and Zero-Dimensional Reciprocity

Formalization in Lean with standard axioms of the generalized Fourier-Dedekind sums, their
algebraic properties, the `eval`-to-Fourier-Dedekind power series bridge, Zagier's
higher-dimensional Dedekind sums, and the zero-dimensional reciprocity relation from N. Uday Kiran,
*An Algebraic Approach to $q$-Partial Fractions and Sylvester Denumerants*
(`main.tex`, `arXiv:2104.10989`).

## Main declarations

- **Definitions & basic identities**: `genFDS`, `genFDS_def`, `genFDSZero`, `genFDSZero_def`,
  `classicalFDS`, `classicalFDS_def`, `genFDS_fin_zero`, `classicalFDS_eq_genFDS`,
  `genFDS_one_denom`, `genFDS_X_pow`, `genFDS_add`, `genFDS_C_mul`, `genFDS_poly_expansion`.
- **Properties 1–4 & periodicity**: `genFDS_comp_equiv`, `genFDS_isRational`, `genFDS_mod_arg`,
  `genFDS_add_period`, `genFDS_sub_mul_period`, `genFDS_scale_counterexample`,
  `genFDS_scale_counterexample_t_zero`, `genFDS_scale_repaired`, `genFDS_scale_C_zero_repaired`,
  `cyclicConv`, `cyclicConv_def`, `genFDS_eq_cyclicConv`.
- **Power-series connection**: `example_eval_FDS`.
- **Zagier higher-dimensional Dedekind sums**: `zagierSum`, `zagierSum_def`, `zagierTheta`,
  `zagierTheta_def`, `zagierTheta_eq_even_subset_sum`, `zagierSum_eq_two_mul_genFDS`,
  `genFDS_zagierTheta_eq`, `zagierSum_eq_genFDS_theta_counterexample`.
- **Zero-dimensional reciprocity & Gessel trigonometric sum**: `one_eq_sum_fPoly_add_trig_sum`,
  `fPoly_eval_one_eq_trig_sum_diff`.

## Source correspondence

- Section 3.2 (`\ref{eval_FDS}`, lines 783–788): `example_eval_FDS`.
- Section 6 (`\ref{FDS}`, `\ref{gen_FDS}`, `\ref{trivial_gen_FDS}`, `\ref{classical_FDS}`,
  Remark, Properties 1–4, lines 1064–1089): `genFDS`, `genFDSZero`, `classicalFDS`,
  `genFDS_poly_expansion`, `genFDS_comp_equiv`, `genFDS_isRational`, `genFDS_mod_arg`,
  `genFDS_scale_repaired`, `genFDS_eq_cyclicConv`.
- Section 6 (Zagier example, lines 1153–1171): `zagierSum`, `zagierTheta`,
  `zagierTheta_eq_even_subset_sum`, `zagierSum_eq_two_mul_genFDS`, `genFDS_zagierTheta_eq`.
- Section 6 (`\ref{sigma_k}`, lines 1210–1217): `one_eq_sum_fPoly_add_trig_sum`,
  `fPoly_eval_one_eq_trig_sum_diff`.
- Section 7.3 (`\ref{invariance_fds}`, line 1438): `genFDS_sub_mul_period`.

## Formalization Notes

1. Property 3 (line 1087) claims invariance under scaling `(n_1, ..., n_k)` by a coprime `λ` for
   general `(m, r, p, t)`. Reindexing `j ↦ λ j mod b` also scales `t` by `λ` and alters
   `(1 - ξ_b^j)^m` and `p(ξ_b^j)` (`genFDS_scale_counterexample`,
   `genFDS_scale_counterexample_t_zero`); the repaired invariance holds for `m = 0, p = 1` with
   `t ↦ λ t` (`genFDS_scale_repaired`) and at `t = 0` with constant `p`
   (`genFDS_scale_C_zero_repaired`).
2. In the Zagier example (line 1169), `Z_t^{(m)} = S_t^{(m,1,θ(x))}` misses a factor of `2`,
   reverses the sign of `t`, and ignores the `S_{-t}^{(m,1,1)}(b)` term from canceling
   `∏ (1 - ξ_b^{j n_i})` (`zagierSum_eq_genFDS_theta_counterexample`,
   `zagierSum_eq_two_mul_genFDS`, `genFDS_zagierTheta_eq`).
-/

public section

namespace Papers.arxiv_2104_10989

open Complex Polynomial
open scoped BigOperators Polynomial PowerSeries

/-! ### Generalized Fourier-Dedekind sums and basic identities -/

/-- The `k`-dimensional generalized Fourier-Dedekind sum
`S_t^{(m, r, p(x))}(n_1, ..., n_k; b)` from Definition `FDS`. -/
noncomputable def genFDS {k : ℕ} (m r : ℕ) (p : ℚ[X]) (t : ℤ) (n : Fin k → ℕ) (b : ℕ) : ℂ :=
  ((b : ℂ) ^ r)⁻¹ * ∑ j ∈ Finset.Ico 1 b,
    ((p.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j) * rootOfUnity b ^ ((j : ℤ) * t)) /
      ((1 - rootOfUnity b ^ j) ^ m * ∏ i : Fin k, (1 - rootOfUnity b ^ (j * n i)) ^ r)

/-- Unfolding identity for `genFDS`. -/
theorem genFDS_def {k : ℕ} (m r : ℕ) (p : ℚ[X]) (t : ℤ) (n : Fin k → ℕ) (b : ℕ) :
    genFDS m r p t n b = ((b : ℂ) ^ r)⁻¹ * ∑ j ∈ Finset.Ico 1 b,
      ((p.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j) * rootOfUnity b ^ ((j : ℤ) * t)) /
        ((1 - rootOfUnity b ^ j) ^ m * ∏ i : Fin k, (1 - rootOfUnity b ^ (j * n i)) ^ r) := by rfl

/-- The `0`-dimensional generalized Fourier-Dedekind sum `S_t^{(m, r, p(x))}(b)`. -/
noncomputable def genFDSZero (m r : ℕ) (p : ℚ[X]) (t : ℤ) (b : ℕ) : ℂ :=
  ((b : ℂ) ^ r)⁻¹ * ∑ j ∈ Finset.Ico 1 b,
    ((p.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j) * rootOfUnity b ^ ((j : ℤ) * t)) /
      (1 - rootOfUnity b ^ j) ^ m

/-- Unfolding identity for `genFDSZero`. -/
theorem genFDSZero_def (m r : ℕ) (p : ℚ[X]) (t : ℤ) (b : ℕ) :
    genFDSZero m r p t b = ((b : ℂ) ^ r)⁻¹ * ∑ j ∈ Finset.Ico 1 b,
      ((p.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j) * rootOfUnity b ^ ((j : ℤ) * t)) /
        (1 - rootOfUnity b ^ j) ^ m := by rfl

/-- The classical Fourier-Dedekind sum `s_t(n_1, ..., n_k; b)`. -/
noncomputable def classicalFDS {k : ℕ} (t : ℤ) (n : Fin k → ℕ) (b : ℕ) : ℂ :=
  (b : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 b,
    rootOfUnity b ^ ((j : ℤ) * t) / ∏ i : Fin k, (1 - rootOfUnity b ^ (j * n i))

/-- Unfolding identity for `classicalFDS`. -/
theorem classicalFDS_def {k : ℕ} (t : ℤ) (n : Fin k → ℕ) (b : ℕ) :
    classicalFDS t n b = (b : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 b,
      rootOfUnity b ^ ((j : ℤ) * t) / ∏ i : Fin k, (1 - rootOfUnity b ^ (j * n i)) := by rfl

@[simp]
theorem genFDS_fin_zero (m r : ℕ) (p : ℚ[X]) (t : ℤ) (b : ℕ) :
    genFDS m r p t Fin.elim0 b = genFDSZero m r p t b := by
  simp [genFDS_def, genFDSZero_def]

/-- The classical Fourier-Dedekind sum is the specialization `m = 0, r = 1, p = 1` of `genFDS`. -/
theorem classicalFDS_eq_genFDS {k : ℕ} (t : ℤ) (n : Fin k → ℕ) (b : ℕ) :
    classicalFDS t n b = genFDS 0 1 1 t n b := by
  simp [classicalFDS_def, genFDS_def]

@[simp]
theorem genFDS_one_denom {k : ℕ} (m r : ℕ) (p : ℚ[X]) (t : ℤ) (n : Fin k → ℕ) :
    genFDS m r p t n 1 = 0 := by
  simp [genFDS_def]

@[simp]
theorem genFDSZero_one_denom (m r : ℕ) (p : ℚ[X]) (t : ℤ) :
    genFDSZero m r p t 1 = 0 := by
  simp [genFDSZero_def]

@[simp]
theorem classicalFDS_one_denom {k : ℕ} (t : ℤ) (n : Fin k → ℕ) :
    classicalFDS t n 1 = 0 := by
  simp [classicalFDS_def]

@[simp]
theorem genFDS_zero_poly {k : ℕ} (m r : ℕ) (t : ℤ) (n : Fin k → ℕ) (b : ℕ) :
    genFDS m r 0 t n b = 0 := by
  simp [genFDS_def]

/-- Monomial shift identity `S_t^{(m, r, X^α)} = S_{t + α}^{(m, r, 1)}`. -/
theorem genFDS_X_pow {k : ℕ} (m r α : ℕ) (t : ℤ) (n : Fin k → ℕ) (b : ℕ) :
    genFDS m r (Polynomial.X ^ α) t n b = genFDS m r 1 (t + α) n b := by
  rw [genFDS_def, genFDS_def]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one, one_mul]
  congr 1
  rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ (rootOfUnity_ne_zero b)]
  congr 1; push_cast; ring

/-- Additivity of `genFDS` in the numerator polynomial `p`. -/
theorem genFDS_add {k : ℕ} (m r : ℕ) (p q : ℚ[X]) (t : ℤ) (n : Fin k → ℕ) (b : ℕ) :
    genFDS m r (p + q) t n b = genFDS m r p t n b + genFDS m r q t n b := by
  simp only [genFDS_def, Polynomial.map_add, Polynomial.eval_add, add_mul, add_div,
    Finset.sum_add_distrib, mul_add]

/-- Scalar homogeneity of `genFDS` in the numerator polynomial `p`. -/
theorem genFDS_C_mul {k : ℕ} (m r : ℕ) (c : ℚ) (p : ℚ[X]) (t : ℤ) (n : Fin k → ℕ) (b : ℕ) :
    genFDS m r (Polynomial.C c * p) t n b = (c : ℂ) * genFDS m r p t n b := by
  simp only [genFDS_def, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
    Polynomial.eval_C, eq_ratCast]
  rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Expansion of `genFDS m r p t n b` as a linear combination of `genFDS m r 1 (t + α) n b`. -/
theorem genFDS_poly_expansion {k : ℕ} (m r : ℕ) (p : ℚ[X]) (t : ℤ) (n : Fin k → ℕ) (b : ℕ) :
    genFDS m r p t n b =
      ∑ α ∈ Finset.range (p.natDegree + 1), (p.coeff α : ℂ) * genFDS m r 1 (t + α) n b := by
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → ℚ[X]),
      genFDS m r (∑ α ∈ s, f α) t n b = ∑ α ∈ s, genFDS m r (f α) t n b := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, genFDS_add, ih, Finset.sum_insert ha]
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow p]
  rw [hsum]
  refine Finset.sum_congr rfl fun α _ ↦ by rw [genFDS_C_mul, genFDS_X_pow]

/-! ### Private root-of-unity & polynomial helpers -/

private lemma rootOfUnity_zpow_add_mul {b : ℕ} (hb : 1 ≤ b) (e q : ℤ) :
    rootOfUnity b ^ (e + q * (b : ℤ)) = rootOfUnity b ^ e := by
  rw [zpow_add₀ (rootOfUnity_ne_zero b), mul_comm q (b : ℤ), zpow_mul, zpow_natCast,
    rootOfUnity_pow hb, one_zpow, mul_one]

private lemma rootOfUnity_pow_mod {b : ℕ} (hb : 1 ≤ b) (a : ℕ) :
    rootOfUnity b ^ (a % b) = rootOfUnity b ^ a := by
  conv_rhs => rw [← Nat.div_add_mod a b, pow_add, pow_mul, rootOfUnity_pow hb, one_pow, one_mul]

private lemma psiPoly_map_rat_complex (b : ℕ) :
    (psiPoly ℚ b).map (algebraMap ℚ ℂ) = psiPoly ℂ b := by
  simp [psiPoly_def, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X]

private lemma eval_map_rat_complex_at_one (u : ℚ[X]) :
    (u.map (algebraMap ℚ ℂ)).eval 1 = ((u.eval 1 : ℚ) : ℂ) := by
  have h := Polynomial.eval_map_apply (f := algebraMap ℚ ℂ) (p := u) (x := (1 : ℚ))
  simpa using h

private lemma sum_eval_rootOfUnity_eq_mul_coeff_zero {b : ℕ} (hb : 1 ≤ b) (u : ℚ[X])
    (hu : u.natDegree < b) :
    ∑ j ∈ Finset.range b, (u.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j) =
      (b : ℂ) * (u.coeff 0 : ℂ) := by
  have hu_sum : u = ∑ d ∈ Finset.range b, Polynomial.C (u.coeff d) * Polynomial.X ^ d := by
    conv_lhs => rw [Polynomial.as_sum_range' u b hu]
    exact Finset.sum_congr rfl fun d _ ↦ (Polynomial.C_mul_X_pow_eq_monomial).symm
  have hterm : ∀ j : ℕ, (u.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j) =
      ∑ d ∈ Finset.range b, (u.coeff d : ℂ) * rootOfUnity b ^ ((d : ℤ) * (j : ℤ)) := fun j ↦ by
    conv_lhs => rw [hu_sum, Polynomial.map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, eq_ratCast]
    congr 1; rw [← pow_mul, mul_comm j d, ← zpow_natCast]; push_cast; rfl
  simp_rw [hterm]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_rootOfUnity_pow_zpow hb]
  rw [Finset.sum_eq_single 0]
  · simp [mul_comm]
  · intro d hd hd0
    have hd_lt : d < b := Finset.mem_range.mp hd
    have hndvd : ¬ (b : ℤ) ∣ (d : ℤ) := fun h ↦ by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (Int.natCast_dvd_natCast.mp h); omega
    simp [hndvd]
  · intro h0; exact absurd (Finset.mem_range.mpr hb) h0

private lemma polyEval_eval_rootOfUnity {b : ℕ} (hb : 1 ≤ b) (N D : ℚ[X])
    (hcop : IsCoprime D (psiPoly ℚ b)) {j : ℕ} (hj : j ∈ Finset.Ico 1 b) :
    ((polyEval N D (psiPoly ℚ b)).map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j) =
      (N.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j) /
        (D.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j) := by
  rw [Finset.mem_Ico] at hj
  have hζ := isPrimitiveRoot_rootOfUnity hb
  have hne1 : rootOfUnity b ^ j ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (Nat.ne_of_gt hj.1) hj.2
  have hpowb : (rootOfUnity b ^ j) ^ b = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hpsi : (psiPoly ℂ b).eval (rootOfUnity b ^ j) = 0 :=
    psiPoly_eval_eq_zero_of_pow_eq_one hpowb hne1
  have hmod := polyEval_mul_mod_eq N hcop
  obtain ⟨α, β, hbez⟩ := hcop
  have hDne : (D.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q : ℚ[X] ↦ (q.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j)) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, psiPoly_map_rat_complex,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, h0, hpsi, mul_zero,
      add_zero] at h1
    exact zero_ne_one h1
  have hdvd : psiPoly ℚ b ∣ polyEval N D (psiPoly ℚ b) * D - N := by
    rw [← EuclideanDomain.mod_eq_zero, Polynomial.sub_mod, hmod, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  have hev := congrArg (fun f : ℚ[X] ↦ (f.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j)) hq
  simp only [Polynomial.map_sub, Polynomial.map_mul, psiPoly_map_rat_complex, Polynomial.eval_sub,
    Polynomial.eval_mul, hpsi, zero_mul] at hev
  exact (eq_div_iff hDne).mpr (sub_eq_zero.mp hev)

private lemma isCoprime_prod_one_sub_X_pow_psiPoly {k : ℕ} (m r : ℕ) (n : Fin k → ℕ) {b : ℕ}
    (hb : 1 ≤ b) (hcop : ∀ i, Nat.Coprime (n i) b) (hn : ∀ i, 1 ≤ n i) :
    IsCoprime ((1 - Polynomial.X : ℚ[X]) ^ m * ∏ i : Fin k, (1 - Polynomial.X ^ n i) ^ r)
      (psiPoly ℚ b) := by
  have h1X : IsCoprime (1 - Polynomial.X : ℚ[X]) (psiPoly ℚ b) := isCoprime_one_sub_X_psiPoly hb
  refine (h1X.pow_left).mul_left (IsCoprime.prod_left fun i _ ↦ ?_)
  rw [← one_sub_X_mul_psiPoly (R := ℚ) (n i)]
  exact (h1X.mul_left (isCoprime_psiPoly (hcop i) (hn i) hb)).pow_left

private lemma rootOfUnity_three_props :
    rootOfUnity 3 ^ 3 = 1 ∧ 1 + rootOfUnity 3 + rootOfUnity 3 ^ 2 = 0 ∧
      1 - rootOfUnity 3 ≠ 0 ∧ 1 - rootOfUnity 3 ^ 2 ≠ 0 ∧
      (1 - rootOfUnity 3) * (1 - rootOfUnity 3 ^ 2) = 3 := by
  have h3 : rootOfUnity 3 ^ 3 = 1 := rootOfUnity_pow (by decide : 1 ≤ 3)
  have hζ := isPrimitiveRoot_rootOfUnity (by decide : 1 ≤ 3)
  have hne1 : rootOfUnity 3 ≠ 1 := by
    simpa using hζ.pow_ne_one_of_pos_of_lt (by decide : (1 : ℕ) ≠ 0) (by decide : (1 : ℕ) < 3)
  have hne2 : rootOfUnity 3 ^ 2 ≠ 1 :=
    hζ.pow_ne_one_of_pos_of_lt (by decide : (2 : ℕ) ≠ 0) (by decide : (2 : ℕ) < 3)
  have hs1 : 1 - rootOfUnity 3 ≠ 0 := sub_ne_zero.mpr hne1.symm
  have hs2 : 1 - rootOfUnity 3 ^ 2 ≠ 0 := sub_ne_zero.mpr hne2.symm
  have hsum : 1 + rootOfUnity 3 + rootOfUnity 3 ^ 2 = 0 :=
    (mul_eq_zero.mp (show (1 - rootOfUnity 3) * (1 + rootOfUnity 3 + rootOfUnity 3 ^ 2) = 0 by
      linear_combination -h3)).resolve_left hs1
  exact ⟨h3, hsum, hs1, hs2, by linear_combination h3 - hsum⟩

private lemma Ico_one_three : Finset.Ico 1 3 = ({1, 2} : Finset ℕ) := by decide

/-! ### Properties 1–4 and periodicity -/

/-- **Property 1a (Symmetry)**: `genFDS` is invariant under permuting the arguments `n`. -/
theorem genFDS_comp_equiv {k : ℕ} (m r : ℕ) (p : ℚ[X]) (t : ℤ) (n : Fin k → ℕ) (b : ℕ)
    (σ : Equiv.Perm (Fin k)) :
    genFDS m r p t (n ∘ σ) b = genFDS m r p t n b := by
  rw [genFDS_def, genFDS_def]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  exact Fintype.prod_equiv σ (fun i ↦ (1 - rootOfUnity b ^ (j * n (σ i))) ^ r)
    (fun i ↦ (1 - rootOfUnity b ^ (j * n i)) ^ r) (fun _ ↦ rfl)

/-- **Property 1b (Rationality)**: for `1 ≤ b` coprime to every `n i`, `genFDS m r p t n b` is a
rational number. -/
theorem genFDS_isRational {k : ℕ} (m r : ℕ) (p : ℚ[X]) (t : ℤ) (n : Fin k → ℕ) {b : ℕ}
    (hb : 1 ≤ b) (hcop : ∀ i, Nat.Coprime (n i) b) :
    ∃ q : ℚ, (q : ℂ) = genFDS m r p t n b := by
  rcases eq_or_lt_of_le hb with rfl | hb1
  · exact ⟨0, by simp⟩
  have hn : ∀ i : Fin k, 1 ≤ n i := fun i ↦ by
    by_contra h0
    have hni : n i = 0 := by omega
    have := hcop i; rw [hni, Nat.coprime_zero_left] at this; omega
  let t' : ℕ := (t % (b : ℤ)).toNat
  have ht'_cast : (t' : ℤ) = t % (b : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg t (by omega))
  let D : ℚ[X] := (1 - Polynomial.X) ^ m * ∏ i : Fin k, (1 - Polynomial.X ^ n i) ^ r
  have hcopD : IsCoprime D (psiPoly ℚ b) := isCoprime_prod_one_sub_X_pow_psiPoly m r n hb hcop hn
  let u : ℚ[X] := polyEval (p * Polynomial.X ^ t') D (psiPoly ℚ b)
  have hpsi_deg : 0 < (psiPoly ℚ b).degree := by
    rw [Polynomial.degree_eq_natDegree (psiPoly_ne_zero hb), natDegree_psiPoly hb]
    exact Nat.cast_pos.mpr (by omega)
  have hu_lt : u.natDegree < b := by
    have hlt := degree_polyEval_lt (p * Polynomial.X ^ t') D hpsi_deg
    by_cases hu0 : u = 0
    · rw [hu0, Polynomial.natDegree_zero]; omega
    · have hnd : u.natDegree < (psiPoly ℚ b).natDegree :=
        (Polynomial.natDegree_lt_iff_degree_lt hu0).mpr
          (hlt.trans_eq (Polynomial.degree_eq_natDegree (psiPoly_ne_zero hb)))
      rw [natDegree_psiPoly hb] at hnd; omega
  have hsum_all := sum_eval_rootOfUnity_eq_mul_coeff_zero hb u hu_lt
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hb] at hsum_all
  simp only [pow_zero, eval_map_rat_complex_at_one] at hsum_all
  have hterm : ∀ j ∈ Finset.Ico 1 b,
      (u.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j) =
        ((p.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j) * rootOfUnity b ^ ((j : ℤ) * t)) /
          ((1 - rootOfUnity b ^ j) ^ m * ∏ i : Fin k, (1 - rootOfUnity b ^ (j * n i)) ^ r) := by
    intro j hj
    rw [polyEval_eval_rootOfUnity hb (p * Polynomial.X ^ t') D hcopD hj]
    have hnum : ((p * Polynomial.X ^ t').map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j) =
        (p.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j) * rootOfUnity b ^ ((j : ℤ) * t) := by
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X]
      congr 1
      rw [← pow_mul, ← zpow_natCast, Nat.cast_mul, ht'_cast]
      have hdiv := Int.emod_add_mul_ediv t b
      have heq : (j : ℤ) * t = (j : ℤ) * (t % b) + ((j : ℤ) * (t / b)) * (b : ℤ) := by
        linear_combination (j : ℤ) * hdiv.symm
      rw [heq, rootOfUnity_zpow_add_mul hb]
    have hden : (D.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j) =
        (1 - rootOfUnity b ^ j) ^ m * ∏ i : Fin k, (1 - rootOfUnity b ^ (j * n i)) ^ r := by
      simp only [D, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
        Polynomial.map_X, Polynomial.map_prod, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_prod]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [← pow_mul]
    rw [hnum, hden]
  refine ⟨((b : ℚ) * u.coeff 0 - u.eval 1) / (b : ℚ) ^ r, ?_⟩
  rw [genFDS_def, ← Finset.sum_congr rfl hterm]
  have hIco : ∑ j ∈ Finset.Ico 1 b, (u.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j) =
      (b : ℂ) * (u.coeff 0 : ℂ) - ((u.eval 1 : ℚ) : ℂ) := by linear_combination hsum_all
  rw [hIco]; push_cast; ring

/-- **Property 2a (Modularity)**: `genFDS` depends only on `n i % b` for `1 ≤ b`. -/
theorem genFDS_mod_arg {k : ℕ} (m r : ℕ) (p : ℚ[X]) (t : ℤ) (n : Fin k → ℕ) {b : ℕ}
    (hb : 1 ≤ b) :
    genFDS m r p t (fun i ↦ n i % b) b = genFDS m r p t n b := by
  rw [genFDS_def, genFDS_def]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2; refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 2
  rw [mul_comm j (n i % b), mul_comm j (n i), pow_mul, pow_mul, rootOfUnity_pow_mod hb]

/-- **Property 2b (Periodicity)**: `genFDS` is `b`-periodic in `t` for `1 ≤ b`. -/
theorem genFDS_add_period {k : ℕ} (m r : ℕ) (p : ℚ[X]) (t : ℤ) (n : Fin k → ℕ) {b : ℕ}
    (hb : 1 ≤ b) :
    genFDS m r p (t + b) n b = genFDS m r p t n b := by
  rw [genFDS_def, genFDS_def]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  rw [show (j : ℤ) * (t + b) = (j : ℤ) * t + (j : ℤ) * (b : ℤ) by ring,
    rootOfUnity_zpow_add_mul hb]

/-- Periodicity under shifts by multiples of any multiple `N` of `b` (Eq. `invariance_fds`). -/
theorem genFDS_sub_mul_period {k : ℕ} (m r : ℕ) (p : ℚ[X]) (t q N : ℤ) (n : Fin k → ℕ) {b : ℕ}
    (hb : 1 ≤ b) (hdvd : (b : ℤ) ∣ N) :
    genFDS m r p (t - q * N) n b = genFDS m r p t n b := by
  obtain ⟨c, rfl⟩ := hdvd
  rw [genFDS_def, genFDS_def]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  rw [show (j : ℤ) * (t - q * ((b : ℤ) * c)) = (j : ℤ) * t + (-(j : ℤ) * q * c) * (b : ℤ) by ring,
    rootOfUnity_zpow_add_mul hb]

/-- **Counterexample to literal Property 3 (line 1087)**: for `m = 0, r = 1, p = 1, t = 1, b = 3`,
`n = ![1]`, and `λ = 2` (`gcd(2, 3) = 1`), `S_1^{(0,1,1)}(2; 3) = 0 ≠ -1/3 = S_1^{(0,1,1)}(1; 3)`.
-/
theorem genFDS_scale_counterexample :
    genFDS 0 1 1 1 (![2] : Fin 1 → ℕ) 3 = 0 ∧
      genFDS 0 1 1 1 (![1] : Fin 1 → ℕ) 3 = -(1 / 3 : ℂ) ∧
      genFDS 0 1 1 1 (fun i ↦ 2 * (![1] : Fin 1 → ℕ) i) 3 ≠
        genFDS 0 1 1 1 (![1] : Fin 1 → ℕ) 3 := by
  obtain ⟨h3, hsum, hs1, hs2, hprod⟩ := rootOfUnity_three_props
  have h4 : rootOfUnity 3 ^ 4 = rootOfUnity 3 := by rw [pow_succ, h3, one_mul]
  have hlhs : genFDS 0 1 1 1 (![2] : Fin 1 → ℕ) 3 = 0 := by
    rw [genFDS_def, Ico_one_three]
    simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Polynomial.map_one, Polynomial.eval_one,
      one_mul, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat, mul_one, zpow_ofNat,
      Fin.prod_univ_one, Matrix.cons_val_zero, h4]
    have hadd : rootOfUnity 3 / (1 - rootOfUnity 3 ^ 2) +
        rootOfUnity 3 ^ 2 / (1 - rootOfUnity 3) = 0 := by
      field_simp; linear_combination -rootOfUnity 3 * h3
    rw [hadd, mul_zero]
  have hrhs : genFDS 0 1 1 1 (![1] : Fin 1 → ℕ) 3 = -(1 / 3 : ℂ) := by
    rw [genFDS_def, Ico_one_three]
    simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Polynomial.map_one, Polynomial.eval_one,
      one_mul, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat, mul_one, zpow_ofNat,
      Fin.prod_univ_one, Matrix.cons_val_zero]
    have hadd : rootOfUnity 3 / (1 - rootOfUnity 3) +
        rootOfUnity 3 ^ 2 / (1 - rootOfUnity 3 ^ 2) = -1 := by
      field_simp; linear_combination -(2 : ℂ) * h3 + hprod + hsum
    rw [hadd]; norm_num
  have hfun : (fun i : Fin 1 ↦ 2 * (![1] : Fin 1 → ℕ) i) = ![2] := by
    ext i; fin_cases i; rfl
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hfun, hlhs, hrhs]; norm_num

/-- **Counterexample to literal Property 3 at `t = 0` (line 1087)**: for `m = 1, r = 1, p = 1`,
`t = 0, b = 3, n = ![1]`, and `λ = 2`,
`S_0^{(1,1,1)}(2; 3) = 2/9 ≠ 1/9 = S_0^{(1,1,1)}(1; 3)`. -/
theorem genFDS_scale_counterexample_t_zero :
    genFDS 1 1 1 0 (![2] : Fin 1 → ℕ) 3 = 2 / 9 ∧
      genFDS 1 1 1 0 (![1] : Fin 1 → ℕ) 3 = 1 / 9 ∧
      genFDS 1 1 1 0 (fun i ↦ 2 * (![1] : Fin 1 → ℕ) i) 3 ≠
        genFDS 1 1 1 0 (![1] : Fin 1 → ℕ) 3 := by
  obtain ⟨h3, hsum, hs1, hs2, hprod⟩ := rootOfUnity_three_props
  have h4 : rootOfUnity 3 ^ 4 = rootOfUnity 3 := by rw [pow_succ, h3, one_mul]
  have hlhs : genFDS 1 1 1 0 (![2] : Fin 1 → ℕ) 3 = 2 / 9 := by
    rw [genFDS_def, Ico_one_three]
    simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Polynomial.map_one, Polynomial.eval_one,
      one_mul, pow_one, mul_zero, zpow_zero, Fin.prod_univ_one, Matrix.cons_val_zero, h4]
    rw [hprod, mul_comm (1 - rootOfUnity 3 ^ 2), hprod]; norm_num
  have hrhs : genFDS 1 1 1 0 (![1] : Fin 1 → ℕ) 3 = 1 / 9 := by
    rw [genFDS_def, Ico_one_three]
    simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), Polynomial.map_one, Polynomial.eval_one,
      one_mul, pow_one, mul_zero, zpow_zero, Fin.prod_univ_one, Matrix.cons_val_zero]
    have hadd : (1 : ℂ) / ((1 - rootOfUnity 3) * (1 - rootOfUnity 3)) +
        1 / ((1 - rootOfUnity 3 ^ 2) * (1 - rootOfUnity 3 ^ 2)) = 1 / 3 := by
      have hsq : ((1 - rootOfUnity 3) * (1 - rootOfUnity 3)) *
          ((1 - rootOfUnity 3 ^ 2) * (1 - rootOfUnity 3 ^ 2)) = 9 := by
        linear_combination ((1 - rootOfUnity 3) * (1 - rootOfUnity 3 ^ 2) + 3) * hprod
      have hnum : (1 - rootOfUnity 3 ^ 2) * (1 - rootOfUnity 3 ^ 2) +
          (1 - rootOfUnity 3) * (1 - rootOfUnity 3) = 3 := by
        linear_combination rootOfUnity 3 * h3 - hsum
      have h1 : (1 - rootOfUnity 3) * (1 - rootOfUnity 3) ≠ 0 := mul_ne_zero hs1 hs1
      have h2 : (1 - rootOfUnity 3 ^ 2) * (1 - rootOfUnity 3 ^ 2) ≠ 0 := mul_ne_zero hs2 hs2
      rw [div_add_div _ _ h1 h2, one_mul, mul_one, hnum, hsq]; norm_num
    rw [hadd]; norm_num
  have hfun : (fun i : Fin 1 ↦ 2 * (![1] : Fin 1 → ℕ) i) = ![2] := by
    ext i; fin_cases i; rfl
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hfun, hlhs, hrhs]; norm_num

/-- **Repaired Property 3 (Coprime scaling)**: for `1 ≤ b` and `Nat.Coprime lam b`,
`S_{λ t}^{(0, r, 1)}(λ n_1, ..., λ n_k; b) = S_t^{(0, r, 1)}(n_1, ..., n_k; b)`. -/
theorem genFDS_scale_repaired {k : ℕ} (r : ℕ) (t : ℤ) (n : Fin k → ℕ) {lam b : ℕ}
    (hb : 1 ≤ b) (hcop : Nat.Coprime lam b) :
    genFDS 0 r 1 ((lam : ℤ) * t) (fun i ↦ lam * n i) b = genFDS 0 r 1 t n b := by
  rcases eq_or_lt_of_le hb with rfl | hb1
  · simp
  obtain ⟨u, _, hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hb1
  rw [genFDS_def, genFDS_def]; congr 1
  have hmem : ∀ j ∈ Finset.Ico 1 b, (j * lam) % b ∈ Finset.Ico 1 b := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj ⊢
    refine ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, Nat.mod_lt _ hb⟩
    have hdvd : b ∣ j := hcop.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0)
    have := Nat.le_of_dvd hj.1 hdvd; omega
  have hinj : ∀ j₁ ∈ Finset.Ico 1 b, ∀ j₂ ∈ Finset.Ico 1 b,
      (j₁ * lam) % b = (j₂ * lam) % b → j₁ = j₂ := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    rw [Finset.mem_Ico] at hj₁ hj₂
    have hmod : j₁ * lam ≡ j₂ * lam [MOD b] := heq
    have hcancel : j₁ ≡ j₂ [MOD b] := Nat.ModEq.cancel_right_of_coprime hcop.symm hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt hj₁.2, Nat.mod_eq_of_lt hj₂.2] at hcancel; exact hcancel
  have hsurj : ∀ j' ∈ Finset.Ico 1 b, ∃ j, ∃ (_ : j ∈ Finset.Ico 1 b), (j * lam) % b = j' :=
    fun j' hj' ↦ by
    rw [Finset.mem_Ico] at hj'
    refine ⟨(j' * u) % b, ?_, ?_⟩
    · rw [Finset.mem_Ico]
      refine ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, Nat.mod_lt _ hb⟩
      have h1 : (j' * u * lam) % b = 0 := by rw [Nat.mul_mod, h0, zero_mul, Nat.zero_mod]
      have h2 : (j' * u * lam) % b = j' := by
        rw [mul_assoc, mul_comm u lam, Nat.mul_mod, hu, mul_one, Nat.mod_mod,
          Nat.mod_eq_of_lt hj'.2]
      omega
    · rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc, mul_comm u lam, Nat.mul_mod, hu,
        mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hj'.2]
  refine Finset.sum_bij (fun j _ ↦ (j * lam) % b) hmem hinj hsurj fun j _ ↦ ?_
  simp only [Polynomial.map_one, Polynomial.eval_one, one_mul, pow_zero]
  congr 1
  · have hdiv := Nat.div_add_mod (j * lam) b
    have heq : (j : ℤ) * ((lam : ℤ) * t) =
        (((j * lam) % b : ℕ) : ℤ) * t + (((j * lam) / b : ℕ) * t) * (b : ℤ) := by
      have hz : ((j * lam : ℕ) : ℤ) = (b : ℤ) * ((j * lam) / b : ℕ) + ((j * lam) % b : ℕ) := by
        exact_mod_cast hdiv.symm
      rw [Nat.cast_mul] at hz; linear_combination t * hz
    rw [heq, rootOfUnity_zpow_add_mul hb]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 2
    rw [show j * (lam * n i) = (j * lam) * n i by ring,
      pow_mul (rootOfUnity b) (j * lam) (n i),
      pow_mul (rootOfUnity b) ((j * lam) % b) (n i), rootOfUnity_pow_mod hb]

/-- **Repaired Property 3 at `t = 0` with constant numerator**: for `1 ≤ b` and
`Nat.Coprime lam b`,
`S_0^{(0, r, C c)}(λ n_1, ..., λ n_k; b) = S_0^{(0, r, C c)}(n_1, ..., n_k; b)`. -/
theorem genFDS_scale_C_zero_repaired {k : ℕ} (r : ℕ) (c : ℚ) (n : Fin k → ℕ) {lam b : ℕ}
    (hb : 1 ≤ b) (hcop : Nat.Coprime lam b) :
    genFDS 0 r (Polynomial.C c) 0 (fun i ↦ lam * n i) b =
      genFDS 0 r (Polynomial.C c) 0 n b := by
  rw [← mul_one (Polynomial.C c), genFDS_C_mul, genFDS_C_mul]
  conv_lhs => rw [← mul_zero (lam : ℤ)]
  rw [genFDS_scale_repaired r 0 n hb hcop]

/-- Cyclic convolution of two `b`-periodic functions on `ℤ`:
`(f *_b g)(t) = ∑_{u=0}^{b-1} f(u) g(t - u)`. -/
def cyclicConv (b : ℕ) (f g : ℤ → ℂ) (t : ℤ) : ℂ :=
  ∑ u ∈ Finset.range b, f u * g (t - u)

/-- Unfolding identity for `cyclicConv`. -/
theorem cyclicConv_def (b : ℕ) (f g : ℤ → ℂ) (t : ℤ) :
    cyclicConv b f g t = ∑ u ∈ Finset.range b, f u * g (t - u) := by rfl

@[simp]
theorem cyclicConv_zero_denom (f g : ℤ → ℂ) (t : ℤ) : cyclicConv 0 f g t = 0 := by
  simp [cyclicConv_def]

/-- **Property 4 (Cyclic convolution)**: for `1 ≤ b`,
`S_t^{(m, 1, p(x))}(n; b) = (s_·(n; b) *_b S_·^{(m, 1, p(x))}(b))(t)`. -/
theorem genFDS_eq_cyclicConv {k : ℕ} (m : ℕ) (p : ℚ[X]) (t : ℤ) (n : Fin k → ℕ) {b : ℕ}
    (hb : 1 ≤ b) :
    genFDS m 1 p t n b =
      cyclicConv b (fun u ↦ classicalFDS u n b) (fun u ↦ genFDSZero m 1 p u b) t := by
  have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cyclicConv_def]
  simp only [classicalFDS_def, genFDSZero_def, pow_one]
  let P : ℕ → ℂ := fun j ↦ ∏ i : Fin k, (1 - rootOfUnity b ^ (j * n i))
  let Q : ℕ → ℂ := fun j ↦ (p.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j) /
    (1 - rootOfUnity b ^ j) ^ m
  have hexpand : ∀ u : ℕ, ((b : ℂ)⁻¹ * ∑ j₁ ∈ Finset.Ico 1 b,
        rootOfUnity b ^ ((j₁ : ℤ) * (u : ℤ)) / P j₁) *
      ((b : ℂ)⁻¹ * ∑ j₂ ∈ Finset.Ico 1 b,
        ((p.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j₂) *
          rootOfUnity b ^ ((j₂ : ℤ) * (t - (u : ℤ)))) / (1 - rootOfUnity b ^ j₂) ^ m) =
      (b : ℂ)⁻¹ * (b : ℂ)⁻¹ * ∑ j₁ ∈ Finset.Ico 1 b, ∑ j₂ ∈ Finset.Ico 1 b,
        (Q j₂ * rootOfUnity b ^ ((j₂ : ℤ) * t) / P j₁) *
          rootOfUnity b ^ (((j₁ : ℤ) - (j₂ : ℤ)) * (u : ℤ)) := fun u ↦ by
    rw [mul_mul_mul_comm, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    have hz : rootOfUnity b ^ ((j₁ : ℤ) * (u : ℤ)) *
        rootOfUnity b ^ ((j₂ : ℤ) * (t - (u : ℤ))) =
        rootOfUnity b ^ ((j₂ : ℤ) * t) *
          rootOfUnity b ^ (((j₁ : ℤ) - (j₂ : ℤ)) * (u : ℤ)) := by
      rw [← zpow_add₀ (rootOfUnity_ne_zero b), ← zpow_add₀ (rootOfUnity_ne_zero b)]
      congr 1; ring
    dsimp only [Q]
    calc (rootOfUnity b ^ ((j₁ : ℤ) * (u : ℤ)) / P j₁) *
          (((p.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j₂) *
            rootOfUnity b ^ ((j₂ : ℤ) * (t - (u : ℤ)))) / (1 - rootOfUnity b ^ j₂) ^ m)
        = (((p.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j₂) / (1 - rootOfUnity b ^ j₂) ^ m) /
            P j₁) * (rootOfUnity b ^ ((j₁ : ℤ) * (u : ℤ)) *
            rootOfUnity b ^ ((j₂ : ℤ) * (t - (u : ℤ)))) := by ring
      _ = (((p.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j₂) / (1 - rootOfUnity b ^ j₂) ^ m) *
            rootOfUnity b ^ ((j₂ : ℤ) * t) / P j₁) *
            rootOfUnity b ^ (((j₁ : ℤ) - (j₂ : ℤ)) * (u : ℤ)) := by rw [hz]; ring
  change genFDS m 1 p t n b = ∑ u ∈ Finset.range b,
    ((b : ℂ)⁻¹ * ∑ j₁ ∈ Finset.Ico 1 b, rootOfUnity b ^ ((j₁ : ℤ) * (u : ℤ)) / P j₁) *
      ((b : ℂ)⁻¹ * ∑ j₂ ∈ Finset.Ico 1 b,
        ((p.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j₂) *
          rootOfUnity b ^ ((j₂ : ℤ) * (t - (u : ℤ)))) / (1 - rootOfUnity b ^ j₂) ^ m)
  simp_rw [hexpand]; rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ j₁ ∈ Finset.Ico 1 b,
      ∑ u ∈ Finset.range b, ∑ j₂ ∈ Finset.Ico 1 b,
        (Q j₂ * rootOfUnity b ^ ((j₂ : ℤ) * t) / P j₁) *
          rootOfUnity b ^ (((j₁ : ℤ) - (j₂ : ℤ)) * (u : ℤ)) =
      (Q j₁ * rootOfUnity b ^ ((j₁ : ℤ) * t) / P j₁) * (b : ℂ) := fun j₁ hj₁ ↦ by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_rootOfUnity_pow_zpow hb]
    rw [Finset.sum_eq_single j₁]
    · simp
    · intro j₂ hj₂ hne
      rw [Finset.mem_Ico] at hj₁ hj₂
      have hndvd : ¬ (b : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) := fun ⟨c, hc⟩ ↦ by
        have hlt : -(b : ℤ) < (j₁ : ℤ) - (j₂ : ℤ) := by omega
        have hgt : (j₁ : ℤ) - (j₂ : ℤ) < (b : ℤ) := by omega
        have hc0 : c = 0 := by nlinarith
        subst hc0; omega
      simp [hndvd]
    · intro hnot; exact absurd hj₁ hnot
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, mul_comm _ (b : ℂ), ← mul_assoc,
    mul_assoc (b : ℂ)⁻¹, inv_mul_cancel₀ hb0, mul_one, genFDS_def, pow_one]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [Q, P]; simp only [pow_one]; ring

/-! ### Example `eval_FDS`: power-series connection to classical Fourier-Dedekind sums -/

/-- **Example `eval_FDS` (Section 3.2, lines 783–788)**: for `1 ≤ b` coprime to positive integers
`n i`, setting `h = (1 - X) * polyEval 1 ((1 - X) * ∏ i, (1 - X ^ n i)) (psiPoly ℚ b)`, the
`t`-th coefficient of `h(X) / (1 - X^b)` equals the classical Fourier-Dedekind sum
`classicalFDS (-t) n b`. -/
theorem example_eval_FDS {k : ℕ} (n : Fin k → ℕ) {b : ℕ} (hb : 1 ≤ b)
    (hcop : ∀ i, Nat.Coprime (n i) b) (hn : ∀ i, 1 ≤ n i) (t : ℕ) :
    let h : ℚ[X] := (1 - Polynomial.X) *
      polyEval 1 ((1 - Polynomial.X) * ∏ i : Fin k, (1 - Polynomial.X ^ n i)) (psiPoly ℚ b)
    PowerSeries.coeff t (((h.map (algebraMap ℚ ℂ) : ℂ[X]) : PowerSeries ℂ) *
        (1 - PowerSeries.X ^ b : PowerSeries ℂ)⁻¹) =
      classicalFDS (-(t : ℤ)) n b := by
  intro h
  let D : ℚ[X] := (1 - Polynomial.X) * ∏ i : Fin k, (1 - Polynomial.X ^ n i)
  let u : ℚ[X] := polyEval 1 D (psiPoly ℚ b)
  have hcopD : IsCoprime D (psiPoly ℚ b) := by
    simpa [D] using isCoprime_prod_one_sub_X_pow_psiPoly 1 1 n hb hcop hn
  rcases eq_or_lt_of_le hb with rfl | hb1
  · have hu0 : u = 0 := by simp [u, polyEval_def]
    have hh0 : h = 0 := by change (1 - Polynomial.X) * u = 0; rw [hu0, mul_zero]
    simp [hh0]
  have hpsi_deg : 0 < (psiPoly ℚ b).degree := by
    rw [Polynomial.degree_eq_natDegree (psiPoly_ne_zero hb), natDegree_psiPoly hb]
    exact Nat.cast_pos.mpr (by omega)
  have hh_deg : h.natDegree < b := by
    by_cases hu0 : u = 0
    · have hh0 : h = 0 := by change (1 - Polynomial.X) * u = 0; rw [hu0, mul_zero]
      rw [hh0, Polynomial.natDegree_zero]; omega
    · have hu_nd : u.natDegree < b - 1 := by
        have hlt := (Polynomial.natDegree_lt_iff_degree_lt hu0).mpr
          ((degree_polyEval_lt 1 D hpsi_deg).trans_eq
            (Polynomial.degree_eq_natDegree (psiPoly_ne_zero hb)))
        rwa [natDegree_psiPoly hb] at hlt
      have h1X : (1 - Polynomial.X : ℚ[X]).natDegree ≤ 1 := by
        simpa using Polynomial.natDegree_sub_le (1 : ℚ[X]) Polynomial.X
      have hmul : h.natDegree ≤ (1 - Polynomial.X : ℚ[X]).natDegree + u.natDegree :=
        Polynomial.natDegree_mul_le
      omega
  let hC : ℂ[X] := h.map (algebraMap ℚ ℂ)
  have hhC_deg : hC.natDegree < b := Polynomial.natDegree_map_le.trans_lt hh_deg
  let a : ℤ → ℂ := fun m ↦ hC.coeff (m % (b : ℤ)).toNat
  have ha_per : ∀ m : ℤ, a (m + b) = a m := fun m ↦ by simp [a]
  have hhC_sum : hC = ∑ j ∈ Finset.range b, Polynomial.C (a j) * Polynomial.X ^ j := by
    conv_lhs => rw [Polynomial.as_sum_range' hC b hhC_deg]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial]; congr 2
    simp [a, Int.emod_eq_of_lt (Int.natCast_nonneg j)
      (Int.ofNat_lt.mpr (Finset.mem_range.mp hj))]
  have hps := mk_periodic_mul_one_sub_X_pow hb a ha_per hC hhC_sum
  have hcc : PowerSeries.constantCoeff (1 - PowerSeries.X ^ b : PowerSeries ℂ) ≠ 0 := by
    rw [map_sub, PowerSeries.constantCoeff_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_X_pow]
    simp [show (0 : ℕ) ≠ b by omega]
  have hmk_eq : (PowerSeries.mk fun m : ℕ ↦ a m) =
      (hC : PowerSeries ℂ) * (1 - PowerSeries.X ^ b : PowerSeries ℂ)⁻¹ := by
    rw [← hps, mul_assoc, PowerSeries.mul_inv_cancel _ hcc, mul_one]
  rw [show ((h.map (algebraMap ℚ ℂ) : ℂ[X]) : PowerSeries ℂ) *
      (1 - PowerSeries.X ^ b : PowerSeries ℂ)⁻¹ = PowerSeries.mk fun m : ℕ ↦ a m from hmk_eq.symm,
    PowerSeries.coeff_mk, dft_inversion_of_periodic hb a ha_per hC hhC_sum t,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hb]
  have hhC_one : hC.eval 1 = 0 := by
    simp [hC, h, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X]
  simp only [pow_zero, hhC_one, zero_mul, zero_add, classicalFDS_def]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hζ := isPrimitiveRoot_rootOfUnity hb
  have hne1 : rootOfUnity b ^ j ≠ 1 := by
    rw [Finset.mem_Ico] at hj; exact hζ.pow_ne_one_of_pos_of_lt (Nat.ne_of_gt hj.1) hj.2
  have hs1 : 1 - rootOfUnity b ^ j ≠ 0 := sub_ne_zero.mpr hne1.symm
  have hev_u := polyEval_eval_rootOfUnity hb 1 D hcopD hj
  have hD_eval : (D.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j) =
      (1 - rootOfUnity b ^ j) * ∏ i : Fin k, (1 - rootOfUnity b ^ (j * n i)) := by
    simp only [D, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X,
      Polynomial.map_prod, Polynomial.map_pow, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_pow]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [← pow_mul]
  have hhC_eval : hC.eval (rootOfUnity b ^ j) =
      (1 - rootOfUnity b ^ j) * (u.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j) := by
    simp [hC, h, u, D, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X]
  rw [hhC_eval, show (u.map (algebraMap ℚ ℂ)).eval (rootOfUnity b ^ j) =
      1 / ((1 - rootOfUnity b ^ j) * ∏ i : Fin k, (1 - rootOfUnity b ^ (j * n i))) by
      simpa [hD_eval] using hev_u,
    mul_one_div, div_mul_eq_div_div, div_self hs1, one_div_mul_eq_div,
    show -(t : ℤ) * (j : ℤ) = (j : ℤ) * -(t : ℤ) by ring]

/-! ### Zagier's higher-dimensional Dedekind sums -/

/-- Generalization `Z_t^{(m)}(n_1, ..., n_k; b)` of Zagier's higher-dimensional Dedekind sum
(Section 6, line 1156). -/
noncomputable def zagierSum {k : ℕ} (m : ℕ) (t : ℤ) (n : Fin k → ℕ) (b : ℕ) : ℂ :=
  (2 / (b : ℂ)) * ∑ j ∈ Finset.Ico 1 b,
    ((∏ i : Fin k, (1 + rootOfUnity b ^ (j * n i))) * rootOfUnity b ^ (-(j : ℤ) * t)) /
      ((1 - rootOfUnity b ^ j) ^ m * ∏ i : Fin k, (1 - rootOfUnity b ^ (j * n i)))

/-- Unfolding identity for `zagierSum`. -/
theorem zagierSum_def {k : ℕ} (m : ℕ) (t : ℤ) (n : Fin k → ℕ) (b : ℕ) :
    zagierSum m t n b = (2 / (b : ℂ)) * ∑ j ∈ Finset.Ico 1 b,
      ((∏ i : Fin k, (1 + rootOfUnity b ^ (j * n i))) * rootOfUnity b ^ (-(j : ℤ) * t)) /
        ((1 - rootOfUnity b ^ j) ^ m * ∏ i : Fin k, (1 - rootOfUnity b ^ (j * n i))) := by rfl

@[simp]
theorem zagierSum_one_denom {k : ℕ} (m : ℕ) (t : ℤ) (n : Fin k → ℕ) :
    zagierSum m t n 1 = 0 := by
  simp [zagierSum_def]

/-- The even-subset polynomial `θ(X) = ∏ (1 + X^{n_i}) + ∏ (1 - X^{n_i})` (Section 6, line 1160).
-/
noncomputable def zagierTheta {k : ℕ} (n : Fin k → ℕ) : ℚ[X] :=
  (∏ i : Fin k, (1 + Polynomial.X ^ n i)) + (∏ i : Fin k, (1 - Polynomial.X ^ n i))

/-- Unfolding identity for `zagierTheta`. -/
theorem zagierTheta_def {k : ℕ} (n : Fin k → ℕ) :
    zagierTheta n =
      (∏ i : Fin k, (1 + Polynomial.X ^ n i)) + (∏ i : Fin k, (1 - Polynomial.X ^ n i)) := by rfl

@[simp]
theorem zagierTheta_fin_zero : zagierTheta Fin.elim0 = 2 := by
  simp [zagierTheta_def]; norm_num

/-- Subset expansion of `zagierTheta`: `θ(X) = 2 ∑_{S ⊆ Fin k, Even |S|} X^{∑_{i ∈ S} n_i}`. -/
theorem zagierTheta_eq_even_subset_sum {k : ℕ} (n : Fin k → ℕ) :
    zagierTheta n = 2 * ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter
      (fun S ↦ Even S.card), Polynomial.X ^ (∑ i ∈ S, n i) := by
  have hplus : (∏ i : Fin k, (1 + Polynomial.X ^ n i : ℚ[X])) =
      ∑ S : Finset (Fin k), Polynomial.X ^ (∑ i ∈ S, n i) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun S _ ↦ Finset.prod_pow_eq_pow_sum S n Polynomial.X
  have hminus : (∏ i : Fin k, (1 - Polynomial.X ^ n i : ℚ[X])) =
      ∑ S : Finset (Fin k), (-1 : ℚ[X]) ^ S.card * Polynomial.X ^ (∑ i ∈ S, n i) := by
    simp_rw [sub_eq_add_neg]; rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_congr rfl fun i _ ↦ neg_eq_neg_one_mul (Polynomial.X ^ n i : ℚ[X]),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  rw [zagierTheta_def, hplus, hminus, ← Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases he : Even S.card
  · simp [he, Even.neg_one_pow he, two_mul]
  · simp [he, Odd.neg_one_pow (Nat.not_even_iff_odd.mp he)]

/-- Exact relation between `zagierSum` and `genFDS` with numerator `∏ (1 + X^{n_i})`. -/
theorem zagierSum_eq_two_mul_genFDS {k : ℕ} (m : ℕ) (t : ℤ) (n : Fin k → ℕ) (b : ℕ) :
    zagierSum m t n b = 2 * genFDS m 1 (∏ i : Fin k, (1 + Polynomial.X ^ n i)) (-t) n b := by
  rw [zagierSum_def, genFDS_def, pow_one, div_eq_mul_inv, mul_assoc]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Polynomial.map_prod, Polynomial.map_add, Polynomial.map_one, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X, pow_one]
  congr 1
  · congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul]
    · congr 1; ring

/-- **Repaired Zagier-`θ` relation**: for `1 ≤ b` coprime to each `n i`,
`S_{-t}^{(m, 1, θ)}(n; b) = (1 / 2) * Z_t^{(m)}(n; b) + S_{-t}^{(m, 1, 1)}(b)`. -/
theorem genFDS_zagierTheta_eq {k : ℕ} (m : ℕ) (t : ℤ) (n : Fin k → ℕ) {b : ℕ}
    (hb : 1 ≤ b) (hcop : ∀ i, Nat.Coprime (n i) b) :
    genFDS m 1 (zagierTheta n) (-t) n b =
      (1 / 2) * zagierSum m t n b + genFDSZero m 1 1 (-t) b := by
  rw [zagierTheta_def, genFDS_add, zagierSum_eq_two_mul_genFDS]
  have hhalf : (1 / 2 : ℂ) * (2 * genFDS m 1 (∏ i : Fin k, (1 + Polynomial.X ^ n i)) (-t) n b) =
      genFDS m 1 (∏ i : Fin k, (1 + Polynomial.X ^ n i)) (-t) n b := by ring
  rw [hhalf]; congr 1
  rw [genFDS_def, genFDSZero_def]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  have hζ := isPrimitiveRoot_rootOfUnity hb
  have hprod_ne : (∏ i : Fin k, (1 - rootOfUnity b ^ (j * n i))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (Ne.symm ?_)
    intro h1
    have hdvd : b ∣ j * n i := (hζ.pow_eq_one_iff_dvd (j * n i)).mp h1
    have hbj : b ∣ j := (hcop i).symm.dvd_of_dvd_mul_right hdvd
    have := Nat.le_of_dvd hj.1 hbj; omega
  have hev : ((∏ i : Fin k, (1 - Polynomial.X ^ n i : ℚ[X])).map (algebraMap ℚ ℂ)).eval
      (rootOfUnity b ^ j) = ∏ i : Fin k, (1 - rootOfUnity b ^ (j * n i)) := by
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_mul]
  rw [hev]
  simp only [Polynomial.map_one, Polynomial.eval_one, one_mul, pow_one]
  rw [mul_comm ((1 - rootOfUnity b ^ j) ^ m), mul_div_mul_left _ _ hprod_ne]

/-- **Counterexample to literal line 1169 (`Z_t^{(m)} = S_t^{(m, 1, θ)}`)**: at odd `k = 1`,
`n = ![1]`, `b = 3`, `m = 0`, `t = 0`, `Z_0^{(0)}(1; 3) = 0 ≠ 2/3 = S_0^{(0,1,θ)}(1; 3)`. -/
theorem zagierSum_eq_genFDS_theta_counterexample :
    zagierSum 0 0 (![1] : Fin 1 → ℕ) 3 = 0 ∧
      genFDS 0 1 (zagierTheta (![1] : Fin 1 → ℕ)) 0 (![1] : Fin 1 → ℕ) 3 = 2 / 3 ∧
      zagierSum 0 0 (![1] : Fin 1 → ℕ) 3 ≠
        genFDS 0 1 (zagierTheta (![1] : Fin 1 → ℕ)) 0 (![1] : Fin 1 → ℕ) 3 := by
  obtain ⟨h3, _, hs1, hs2, _⟩ := rootOfUnity_three_props
  have hZ : zagierSum 0 0 (![1] : Fin 1 → ℕ) 3 = 0 := by
    rw [zagierSum_def, Ico_one_three]
    simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), mul_zero, zpow_zero, mul_one, pow_zero,
      one_mul, Fin.prod_univ_one, Matrix.cons_val_zero, pow_one]
    have hadd : (1 + rootOfUnity 3) / (1 - rootOfUnity 3) +
        (1 + rootOfUnity 3 ^ 2) / (1 - rootOfUnity 3 ^ 2) = 0 := by
      field_simp; linear_combination -2 * h3
    rw [hadd, mul_zero]
  have hS : genFDS 0 1 (zagierTheta (![1] : Fin 1 → ℕ)) 0 (![1] : Fin 1 → ℕ) 3 = 2 / 3 := by
    have hrel := genFDS_zagierTheta_eq (m := 0) (t := 0) (![1] : Fin 1 → ℕ) (b := 3)
      (by decide) (fun i ↦ by fin_cases i; decide)
    simp only [neg_zero, hZ, mul_zero, zero_add] at hrel
    rw [hrel, genFDSZero_def, Ico_one_three]
    simp [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; norm_num
  exact ⟨hZ, hS, by rw [hZ, hS]; norm_num⟩

/-! ### Zero-dimensional reciprocity and Gessel's trigonometric sum -/

private lemma one_sub_X_mul_q_sub_one_eq {m : ℕ} (hm : 1 ≤ m) :
    (1 - Polynomial.X : ℚ[X]) *
        (-Polynomial.C ((m : ℚ)⁻¹) * (Polynomial.X * (psiPoly ℚ m).derivative)) - 1 =
      -(Polynomial.C ((m : ℚ)⁻¹) * Polynomial.X + (1 - Polynomial.X)) * psiPoly ℚ m := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv := congrArg (fun p : ℚ[X] ↦ Polynomial.X * Polynomial.derivative p)
    (one_sub_X_mul_psiPoly (R := ℚ) m)
  simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_X, zero_sub, Polynomial.derivative_X_pow] at hderiv
  rw [show (Polynomial.X : ℚ[X]) * -(Polynomial.C (m : ℚ) * Polynomial.X ^ (m - 1)) =
      -Polynomial.C (m : ℚ) * Polynomial.X ^ m by
        rw [mul_neg, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hm, neg_mul],
    show (Polynomial.X : ℚ[X]) ^ m = 1 - (1 - Polynomial.X) * psiPoly ℚ m by
      rw [one_sub_X_mul_psiPoly]; ring] at hderiv
  have hinv : Polynomial.C (m : ℚ)⁻¹ * Polynomial.C (m : ℚ) = 1 := by
    rw [← Polynomial.C_mul, inv_mul_cancel₀ hm0, Polynomial.C_1]
  have hid : -Polynomial.C (m : ℚ)⁻¹ * (Polynomial.X * (-1 * psiPoly ℚ m +
      (1 - Polynomial.X) * (psiPoly ℚ m).derivative) -
      (-Polynomial.C (m : ℚ) * (1 - (1 - Polynomial.X) * psiPoly ℚ m))) = 0 := by
    rw [hderiv]; simp
  linear_combination hid + (1 - (1 - Polynomial.X) * psiPoly ℚ m) * hinv

private lemma fPoly_eval_rootOfUnity {m : ℕ} (hm : 1 ≤ m) (k : ℕ) {j : ℕ}
    (hj : j ∈ Finset.Ico 1 m) :
    ((fPoly m k).map (algebraMap ℚ ℂ)).eval (rootOfUnity m ^ j) =
      ((1 - rootOfUnity m ^ j) ^ k)⁻¹ := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Finset.mem_Ico] at hj
    have hζ := isPrimitiveRoot_rootOfUnity hm
    have hne1 : rootOfUnity m ^ j ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (Nat.ne_of_gt hj.1) hj.2
    have hpowm : (rootOfUnity m ^ j) ^ m = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hpsi : (psiPoly ℂ m).eval (rootOfUnity m ^ j) = 0 :=
      psiPoly_eval_eq_zero_of_pow_eq_one hpowm hne1
    let q : ℚ[X] := -Polynomial.C ((m : ℚ)⁻¹) * (Polynomial.X * (psiPoly ℚ m).derivative)
    have hq_inv : (1 - rootOfUnity m ^ j) *
        (q.map (algebraMap ℚ ℂ)).eval (rootOfUnity m ^ j) = 1 := by
      have h1 := congrArg (fun p : ℚ[X] ↦ (p.map (algebraMap ℚ ℂ)).eval (rootOfUnity m ^ j))
        (one_sub_X_mul_q_sub_one_eq hm)
      have hq_eq : (q.map (algebraMap ℚ ℂ)).eval (rootOfUnity m ^ j) =
          ((-Polynomial.C ((m : ℚ)⁻¹)).map (algebraMap ℚ ℂ)).eval (rootOfUnity m ^ j) *
            (rootOfUnity m ^ j *
              ((psiPoly ℚ m).derivative.map (algebraMap ℚ ℂ)).eval (rootOfUnity m ^ j)) := by
        simp [q, Polynomial.map_mul, Polynomial.map_X]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_X,
        psiPoly_map_rat_complex, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one,
        Polynomial.eval_X, hpsi, mul_zero] at h1
      rw [hq_eq]; exact sub_eq_zero.mp h1
    have hq_val : (q.map (algebraMap ℚ ℂ)).eval (rootOfUnity m ^ j) =
        (1 - rootOfUnity m ^ j)⁻¹ :=
      (eq_inv_of_mul_eq_one_right hq_inv)
    have hdvd : psiPoly ℚ m ∣ q ^ (k + 1) - fPoly m (k + 1) := by
      rw [fPoly_def, ite_eq_right (Nat.succ_ne_zero k)]
      exact ⟨q ^ (k + 1) / psiPoly ℚ m,
        sub_eq_iff_eq_add.mpr (EuclideanDomain.div_add_mod _ (psiPoly ℚ m)).symm⟩
    obtain ⟨r, hr⟩ := hdvd
    have hev := congrArg (fun p : ℚ[X] ↦ (p.map (algebraMap ℚ ℂ)).eval (rootOfUnity m ^ j)) hr
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, psiPoly_map_rat_complex,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul, hpsi, zero_mul] at hev
    rw [← sub_eq_zero.mp hev, hq_val, inv_pow]

private lemma fPoly_eval_zero_sub {m : ℕ} (hm : 1 < m) (k : ℕ) :
    (fPoly m k).eval 0 - (fPoly m (k + 1)).eval 0 = (fPoly m k).eval 1 / (m : ℚ) := by
  have hm1 : 1 ≤ m := by omega
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let q : ℚ[X] := -Polynomial.C ((m : ℚ)⁻¹) * (Polynomial.X * (psiPoly ℚ m).derivative)
  have hf_nd : ∀ j : ℕ, (fPoly m j).natDegree < m - 1 := fun j ↦ by
    cases j with
    | zero => rw [fPoly_zero, Polynomial.natDegree_one]; omega
    | succ j =>
      rw [fPoly_def, ite_eq_right (Nat.succ_ne_zero j), ← natDegree_psiPoly (R := ℚ) hm1]
      exact Polynomial.natDegree_mod_lt _ (by rw [natDegree_psiPoly hm1]; omega)
  have hstep_dvd : psiPoly ℚ m ∣ q * fPoly m k - fPoly m (k + 1) := by
    have hfk1 : psiPoly ℚ m ∣ q ^ (k + 1) - fPoly m (k + 1) := by
      rw [fPoly_def, ite_eq_right (Nat.succ_ne_zero k)]
      exact ⟨q ^ (k + 1) / psiPoly ℚ m,
        sub_eq_iff_eq_add.mpr (EuclideanDomain.div_add_mod _ (psiPoly ℚ m)).symm⟩
    cases k with
    | zero => simpa [pow_one] using hfk1
    | succ k =>
      have hfk : psiPoly ℚ m ∣ q ^ (k + 1) - fPoly m (k + 1) := by
        rw [fPoly_def, ite_eq_right (Nat.succ_ne_zero k)]
        exact ⟨q ^ (k + 1) / psiPoly ℚ m,
          sub_eq_iff_eq_add.mpr (EuclideanDomain.div_add_mod _ (psiPoly ℚ m)).symm⟩
      rw [show q * fPoly m (k + 1) - fPoly m (k + 2) =
        (q ^ (k + 2) - fPoly m (k + 2)) - q * (q ^ (k + 1) - fPoly m (k + 1)) by ring]
      exact dvd_sub hfk1 (dvd_mul_of_dvd_right hfk q)
  have hdvd : psiPoly ℚ m ∣ fPoly m k - (1 - Polynomial.X) * fPoly m (k + 1) := by
    have h1 := one_sub_X_mul_q_sub_one_eq hm1
    rw [show fPoly m k - (1 - Polynomial.X) * fPoly m (k + 1) =
      -((1 - Polynomial.X) * q - 1) * fPoly m k +
        (1 - Polynomial.X) * (q * fPoly m k - fPoly m (k + 1)) by ring, h1]
    exact dvd_add ⟨(Polynomial.C ((m : ℚ)⁻¹) * Polynomial.X + (1 - Polynomial.X)) * fPoly m k,
      by ring⟩ (dvd_mul_of_dvd_right hstep_dvd _)
  obtain ⟨Q, hQ⟩ := hdvd
  have h1X : (1 - Polynomial.X : ℚ[X]).natDegree ≤ 1 := by
    simpa using Polynomial.natDegree_sub_le (1 : ℚ[X]) Polynomial.X
  have hQC : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hnd := (Polynomial.natDegree_sub_le (fPoly m k)
        ((1 - Polynomial.X) * fPoly m (k + 1))).trans
        (max_le (hf_nd k).le (Polynomial.natDegree_mul_le.trans (by have := hf_nd (k + 1); omega)))
      rw [hQ, Polynomial.natDegree_mul (psiPoly_ne_zero hm1) hQ0, natDegree_psiPoly hm1] at hnd
      omega)
  have hev1 := congrArg (Polynomial.eval 1) hQ
  rw [hQC] at hev1
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_X,
    sub_self, zero_mul, sub_zero, eval_one_psiPoly, Polynomial.eval_C] at hev1
  have hQ0 : Q.coeff 0 = (fPoly m k).eval 1 / (m : ℚ) := by field_simp [hm0]; linarith
  have hpsi0 : (psiPoly ℚ m).eval 0 = 1 := by
    rw [psiPoly_def, Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [zero_pow hj]
    · intro h0; exact absurd (Finset.mem_range.mpr hm1) h0
  have hev0 := congrArg (Polynomial.eval 0) hQ
  rw [hQC] at hev0
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_X,
    sub_zero, one_mul, hpsi0, Polynomial.eval_C, hQ0] at hev0
  exact hev0

/-- **Zero-dimensional reciprocity (Section 6, Eq. `sigma_k`, line 1212)**: for `1 ≤ m` and any
`k : ℕ`, `1 = m⁻¹ * ∑_{j=0}^k f_j^{(m)}(1) + m⁻¹ * ∑_{j=1}^{m-1} (1 - ξ_m^j)^{-k}`. -/
theorem one_eq_sum_fPoly_add_trig_sum {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    (1 : ℂ) = (m : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), (((fPoly m j).eval 1 : ℚ) : ℂ) +
      (m : ℂ)⁻¹ * ∑ j ∈ Finset.Ico 1 m, ((1 - rootOfUnity m ^ j) ^ k)⁻¹ := by
  rcases eq_or_lt_of_le hm with rfl | hm1
  · have hsum1 : ∑ j ∈ Finset.range (k + 1), (((fPoly 1 j).eval 1 : ℚ) : ℂ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj0
        have hf0 : fPoly 1 j = 0 := by rw [fPoly_def, ite_eq_right hj0]; simp
        simp [hf0]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0
    simp [hsum1]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htele : 1 - (fPoly m k).eval 0 =
      (∑ j ∈ Finset.range k, (fPoly m j).eval 1) / (m : ℚ) := by
    have hsub := Finset.sum_range_sub' (fun j ↦ (fPoly m j).eval 0) k
    simp only [fPoly_zero, Polynomial.eval_one] at hsub
    rw [← hsub, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ fPoly_eval_zero_sub hm1 j
  have hf_nd : (fPoly m k).natDegree < m := by
    cases k with
    | zero => rw [fPoly_zero, Polynomial.natDegree_one]; omega
    | succ k =>
      have hlt : (fPoly m (k + 1)).natDegree < (psiPoly ℚ m).natDegree := by
        rw [fPoly_def, ite_eq_right (Nat.succ_ne_zero k)]
        exact Polynomial.natDegree_mod_lt _ (by rw [natDegree_psiPoly hm]; omega)
      rw [natDegree_psiPoly hm] at hlt; omega
  have hsum_all := sum_eval_rootOfUnity_eq_mul_coeff_zero hm (fPoly m k) hf_nd
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm, pow_zero,
    eval_map_rat_complex_at_one, Polynomial.coeff_zero_eq_eval_zero,
    Finset.sum_congr rfl fun j hj ↦ fPoly_eval_rootOfUnity hm k hj] at hsum_all
  have hteleC : (m : ℂ) * (((fPoly m k).eval 0 : ℚ) : ℂ) =
      (m : ℂ) - ∑ j ∈ Finset.range k, (((fPoly m j).eval 1 : ℚ) : ℂ) := by
    have hq : (m : ℚ) * (fPoly m k).eval 0 =
        (m : ℚ) - ∑ j ∈ Finset.range k, (fPoly m j).eval 1 := by
      have hm0q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hm0q] at htele; linarith
    exact_mod_cast hq
  rw [hteleC] at hsum_all
  rw [Finset.sum_range_succ]
  have hcomb : (∑ j ∈ Finset.range k, (((fPoly m j).eval 1 : ℚ) : ℂ) +
        (((fPoly m k).eval 1 : ℚ) : ℂ)) +
      ∑ j ∈ Finset.Ico 1 m, ((1 - rootOfUnity m ^ j) ^ k)⁻¹ = (m : ℂ) := by
    linear_combination hsum_all
  rw [← mul_add, hcomb, inv_mul_cancel₀ hm0]

/-- **Difference formula for `fPoly` at `1` (Section 6, line 1216)**: for `1 ≤ m` and `1 ≤ k`,
`f_k^{(m)}(1) = ∑_{j=1}^{m-1} ((1 - ξ_m^j)^{-(k-1)} - (1 - ξ_m^j)^{-k})`. -/
theorem fPoly_eval_one_eq_trig_sum_diff {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (((fPoly m k).eval 1 : ℚ) : ℂ) =
      ∑ j ∈ Finset.Ico 1 m,
        (((1 - rootOfUnity m ^ j) ^ (k - 1))⁻¹ - ((1 - rootOfUnity m ^ j) ^ k)⁻¹) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := one_eq_sum_fPoly_add_trig_sum hm (k - 1)
  have h2 := one_eq_sum_fPoly_add_trig_sum hm k
  rw [Nat.sub_add_cancel hk] at h1
  rw [Finset.sum_range_succ] at h2
  have hdiff : (m : ℂ)⁻¹ * ((((fPoly m k).eval 1 : ℚ) : ℂ) -
      ∑ j ∈ Finset.Ico 1 m,
        (((1 - rootOfUnity m ^ j) ^ (k - 1))⁻¹ - ((1 - rootOfUnity m ^ j) ^ k)⁻¹)) = 0 := by
    rw [Finset.sum_sub_distrib]
    linear_combination h2.symm - h1.symm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (inv_ne_zero hm0))

end Papers.arxiv_2104_10989
