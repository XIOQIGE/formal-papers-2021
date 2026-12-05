module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabiullah Khan, Saddam Husain, "Certain
   study of generalized Apostol-Bernoulli poly-daehee polynomials and its properties",
   arXiv:2104.02812 (v1), https://arxiv.org/abs/2104.02812. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2104_02812.ApostolGABPDP

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Implicit and Summation Formulae for Generalized Apostol–Bernoulli Poly-Daehee Polynomials

Formalization of Section 3 of `arXiv:2104.02812v1`, establishing bivariate and univariate implicit
summation identities for the generalized Apostol–Bernoulli poly-Daehee polynomials (GABPDP)
${_{\mathfrak{B}} \mathfrak{D}_{n, a}^{[k, m-1]}}(\gamma, \eta; \lambda)$ under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2104_02812.bivarIndex`, `Papers.arxiv_2104_02812.coeff_bivarIndex_mul`:
  bivariate multi-index $(b, c) \in \mathbb{N}^2$ in `Fin 2 →₀ ℕ` and rectangular Cauchy product
  formula on `MvPowerSeries (Fin 2) ℂ`.
- `Papers.arxiv_2104_02812.eq_E3_2_formal`, `Papers.arxiv_2104_02812.eq_E3_2_tsum`:
  formal bivariate power-series substitution identity and absolutely convergent analytic series
  rearrangement $\sum_{N=0}^{\infty} g(N) \frac{(\gamma + \eta)^N}{N!} =
  \sum_{n=0}^{\infty} \sum_{m=0}^{\infty} \frac{\gamma^n}{n!} \frac{\eta^m}{m!} g(n + m)$.
- `Papers.arxiv_2104_02812.gabpdpBivarSeries`, `Papers.arxiv_2104_02812.eq_E3_3`,
  `Papers.arxiv_2104_02812.eq_E3_4`, `Papers.arxiv_2104_02812.eq_E3_5`,
  `Papers.arxiv_2104_02812.eq_E3_6`, `Papers.arxiv_2104_02812.eq_E3_7`,
  `Papers.arxiv_2104_02812.eq_3_1`: bivariate exponential shift and double-binomial implicit
  summation formula for `gabpdp`.
- `Papers.arxiv_2104_02812.gabpdpSeries_order_add`, `Papers.arxiv_2104_02812.eq_3_2`,
  `Papers.arxiv_2104_02812.counterexample_eq_3_2_irregular`: order-addition convolution identity
  for `gabpdp` and `genApostolBernoulliPoly` on `IsRegularOrder`, together with a
  totalization-independent counterexample when either summand order is irregular.
- `Papers.arxiv_2104_02812.twoVarPolyDaeheePoly`, `Papers.arxiv_2104_02812.eq_3_3`,
  `Papers.arxiv_2104_02812.counterexample_eq_3_3_unbound_order`,
  `Papers.arxiv_2104_02812.counterexample_eq_3_3_gabpdp_factor`: two-variable poly-Daehee
  polynomial $\mathfrak{D}_n^{(k)}(\gamma; y)$, repaired convolution identity with
  `genApostolBernoulliPoly`, and concrete counterexamples for the printed display.
- `Papers.arxiv_2104_02812.gabpdpSeries_eta_add_one`, `Papers.arxiv_2104_02812.eq_3_4`:
  unit $\eta$-translation binomial summation formula for `gabpdp`.

## Source correspondence

- `main.tex` (`arXiv:2104.02812v1`), Section 3:
  - `\label{E3.2}`: `eq_E3_2_formal`, `eq_E3_2_tsum`.
  - `\label{E3.3}`–`\label{E3.7}`: `gabpdpBivarSeries`, `eq_E3_3`, `eq_E3_4`, `eq_E3_5`, `eq_E3_6`,
    `eq_E3_7`.
  - `\label{e3.1}`: `eq_3_1`.
  - `\label{e3.2}`: `gabpdpSeries_order_add`, `eq_3_2`, `counterexample_eq_3_2_irregular`.
  - `\label{e3.3}`: `twoVarPolyDaeheePoly`, `eq_3_3`, `counterexample_eq_3_3_unbound_order`,
    `counterexample_eq_3_3_gabpdp_factor`.
  - `\label{e3.4}`: `gabpdpSeries_eta_add_one`, `eq_3_4`.

## Implementation notes

In `\label{e3.1}` and `\label{E3.3}`–`\label{E3.7}`, the source writes a vestigial subscript $n$ in
${_{\mathfrak{B}} \mathfrak{D}_{n, a; b+c}^{[k, m-1]}}$ for the $(b+c)$-th polynomial and reuses
$n$ as the first summation index up to $b$ (with $p$ listed in the theorem preamble on line 414);
`eq_3_1` indexes the polynomial by $b + c$, uses $p$ for the first summation index, and quantifies
$\omega$ explicitly.

## Source notes

In `arXiv:2104.02812v1`, Section 3 (see `Papers/arxiv_2104_02812/README.md`,
`## Formalization Notes`):
1. `\label{e3.2}` requires regularity at $x = 0$ (`IsRegularOrder m a lam` and
   `IsRegularOrder m b lam`) when splitting the Apostol kernel power across orders $a$ and $b$,
   witnessed both totalization-independently by `counterexample_eq_3_2_irregular` and analytically
   by `not_exists_hasSum_gabpdp_irregular` in `AnalyticGenerating.lean`.
2. `\label{e3.3}` prints ${\mathfrak{D}}_{n-j, a}^{[k, m-1]}(\gamma; \eta - \omega)\,
   {\mathfrak{B}}_{j, b}^{[m-1]}(\omega, \lambda)$ with an unbound order $b$ and subscript
   $a, [m-1]$ on the first factor, whereas line 479 of `main.tex` factors the generating series into
   `twoVarPolyDaeheePoly` and `genApostolBernoulliSeries m a ω lam` ($b = a$). `eq_3_3` formalizes
   this repaired identity, and `counterexample_eq_3_3_unbound_order` and
   `counterexample_eq_3_3_gabpdp_factor` refute both unedited readings.
-/

public section

open Finset

namespace Papers.arxiv_2104_02812

/-! ### Bivariate multi-indices and formal series manipulation -/

section BivarSeriesManipulation

/-- Bivariate multi-index $(b, c) \in \mathbb{N}^2$ encoded in `Fin 2 →₀ ℕ`. -/
noncomputable def bivarIndex (b c : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![b, c]

/-- Definitional unfolding of `bivarIndex`. -/
theorem bivarIndex_def (b c : ℕ) : bivarIndex b c = Finsupp.equivFunOnFinite.symm ![b, c] := by rfl

@[simp]
theorem bivarIndex_zero_apply (b c : ℕ) : bivarIndex b c 0 = b := by simp [bivarIndex_def]

@[simp]
theorem bivarIndex_one_apply (b c : ℕ) : bivarIndex b c 1 = c := by simp [bivarIndex_def]

private lemma finsupp_fin2_ext {u v : Fin 2 →₀ ℕ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

/-- Every multi-index $u : \mathrm{Fin}\,2 \to_0 \mathbb{N}$ equals `bivarIndex (u 0) (u 1)`. -/
theorem eq_bivarIndex (u : Fin 2 →₀ ℕ) : u = bivarIndex (u 0) (u 1) :=
  finsupp_fin2_ext (bivarIndex_zero_apply _ _).symm (bivarIndex_one_apply _ _).symm

@[simp]
theorem bivarIndex_inj (b₁ c₁ b₂ c₂ : ℕ) :
    bivarIndex b₁ c₁ = bivarIndex b₂ c₂ ↔ b₁ = b₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hb, hc⟩ ↦ hb ▸ hc ▸ rfl⟩
  · simpa using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) h
  · simpa using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 1) h

@[simp]
theorem bivarIndex_zero_zero : bivarIndex 0 0 = 0 :=
  finsupp_fin2_ext (bivarIndex_zero_apply 0 0) (bivarIndex_one_apply 0 0)

/-- Componentwise addition of `bivarIndex`. -/
theorem bivarIndex_add (b₁ c₁ b₂ c₂ : ℕ) :
    bivarIndex (b₁ + b₂) (c₁ + c₂) = bivarIndex b₁ c₁ + bivarIndex b₂ c₂ :=
  finsupp_fin2_ext (by simp) (by simp)

/-- Decomposition of `bivarIndex b c` into coordinate singletons. -/
theorem bivarIndex_eq_single_add_single (b c : ℕ) :
    bivarIndex b c = Finsupp.single 0 b + Finsupp.single 1 c :=
  finsupp_fin2_ext (by simp) (by simp)

private lemma mem_antidiagonal_bivarIndex_iff {uv : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)} {b c : ℕ} :
    uv ∈ Finset.antidiagonal (bivarIndex b c) ↔ uv.1 0 + uv.2 0 = b ∧ uv.1 1 + uv.2 1 = c := by
  rw [Finset.mem_antidiagonal]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ ↦ finsupp_fin2_ext (by simpa using h0) (by simpa using h1)⟩
  · simpa using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) h
  · simpa using congrArg (fun u : Fin 2 →₀ ℕ ↦ u 1) h

/-- Rectangular Cauchy product formula for bivariate formal power series at `bivarIndex b c`. -/
theorem coeff_bivarIndex_mul (φ ψ : MvPowerSeries (Fin 2) ℂ) (b c : ℕ) :
    MvPowerSeries.coeff (bivarIndex b c) (φ * ψ) =
      ∑ p ∈ Finset.range (b + 1), ∑ q ∈ Finset.range (c + 1),
        MvPowerSeries.coeff (bivarIndex p q) φ *
          MvPowerSeries.coeff (bivarIndex (b - p) (c - q)) ψ := by
  classical
  rw [MvPowerSeries.coeff_mul, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun uv ↦ (uv.1 0, uv.1 1))
    (fun pq ↦ (bivarIndex pq.1 pq.2, bivarIndex (b - pq.1) (c - pq.2))) ?_ ?_ ?_ ?_ ?_
  · intro uv huv
    rcases mem_antidiagonal_bivarIndex_iff.mp huv with ⟨h0, h1⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · intro pq hpq
    rcases Finset.mem_product.mp hpq with ⟨hp, hq⟩
    have hpb : pq.1 ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hqc : pq.2 ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    rw [Finset.mem_antidiagonal, ← bivarIndex_add, Nat.add_sub_of_le hpb, Nat.add_sub_of_le hqc]
  · intro uv huv
    rcases mem_antidiagonal_bivarIndex_iff.mp huv with ⟨h0, h1⟩
    exact Prod.ext (eq_bivarIndex uv.1).symm
      (finsupp_fin2_ext (by rw [bivarIndex_zero_apply]; omega)
        (by rw [bivarIndex_one_apply]; omega))
  · intro pq _
    simp
  · intro uv huv
    rcases mem_antidiagonal_bivarIndex_iff.mp huv with ⟨h0, h1⟩
    have huv2 : uv.2 = bivarIndex (b - uv.1 0) (c - uv.1 1) :=
      finsupp_fin2_ext (by rw [bivarIndex_zero_apply]; omega) (by rw [bivarIndex_one_apply]; omega)
    rw [← eq_bivarIndex uv.1, ← huv2]

private lemma hasSubst_X0_add_X1 :
    PowerSeries.HasSubst
      (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℂ) :=
  (PowerSeries.HasSubst.X (0 : Fin 2)).add (PowerSeries.HasSubst.X (1 : Fin 2))

private lemma X0_pow_mul_X1_pow_eq_monomial (p q : ℕ) :
    (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℂ) ^ p *
        MvPowerSeries.X (1 : Fin 2) ^ q =
      MvPowerSeries.monomial (bivarIndex p q) 1 := by
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial,
    one_mul, ← bivarIndex_eq_single_add_single]

private lemma coeff_bivarIndex_X0_add_X1_pow (N b c : ℕ) :
    MvPowerSeries.coeff (bivarIndex b c)
        ((MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) :
            MvPowerSeries (Fin 2) ℂ) ^ N) =
      if N = b + c then ((b + c).choose b : ℂ) else 0 := by
  classical
  have hcast (m : ℕ) : (m : MvPowerSeries (Fin 2) ℂ) = MvPowerSeries.C (m : ℂ) :=
    (map_natCast MvPowerSeries.C m).symm
  rw [add_pow, map_sum]
  split_ifs with hN
  · subst hN
    rw [Finset.sum_eq_single b]
    · rw [hcast, MvPowerSeries.coeff_mul_C, X0_pow_mul_X1_pow_eq_monomial,
        Nat.add_sub_cancel_left, MvPowerSeries.coeff_monomial_same, one_mul]
    · intro k _ hkb
      rw [hcast, MvPowerSeries.coeff_mul_C, X0_pow_mul_X1_pow_eq_monomial,
        MvPowerSeries.coeff_monomial_ne (by simp [Ne.symm hkb]), zero_mul]
    · exact fun hb ↦ False.elim (hb (Finset.mem_range.mpr (by omega)))
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hne : bivarIndex b c ≠ bivarIndex k (N - k) := by
      rw [ne_eq, bivarIndex_inj]; rintro ⟨rfl, rfl⟩; exact hN (Nat.add_sub_of_le hkN).symm
    rw [hcast, MvPowerSeries.coeff_mul_C, X0_pow_mul_X1_pow_eq_monomial,
      MvPowerSeries.coeff_monomial_ne hne, zero_mul]

/-- Formal bivariate exponential generating series identity: substituting $X_0 + X_1$ into
$\sum_{N=0}^{\infty} g(N) \frac{X^N}{N!}$ yields coefficient $\frac{g(b + c)}{b!\,c!}$ at
$X_0^b X_1^c$. -/
theorem eq_E3_2_formal (g : ℕ → ℂ) (b c : ℕ) :
    MvPowerSeries.coeff (bivarIndex b c)
        ((PowerSeries.mk fun N ↦ g N / (N.factorial : ℂ)).subst
          (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2))) =
      g (b + c) / ((b.factorial : ℂ) * (c.factorial : ℂ)) := by
  rw [PowerSeries.coeff_subst hasSubst_X0_add_X1, finsum_eq_single _ (b + c)]
  · rw [PowerSeries.coeff_mk, coeff_bivarIndex_X0_add_X1_pow,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h, smul_eq_mul]
    have hfac_nat : (b + c).factorial = (b + c).choose b * b.factorial * c.factorial := by
      simpa using (Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right b c)).symm
    have hfac : ((b + c).factorial : ℂ) =
        ((b + c).choose b : ℂ) * (b.factorial : ℂ) * (c.factorial : ℂ) := by exact_mod_cast hfac_nat
    have hch : (((b + c).choose b : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right b c)).ne'
    have hb : (b.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    have hc : (c.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero c)
    rw [hfac]; field_simp
  · exact fun N hN ↦ by
      rw [coeff_bivarIndex_X0_add_X1_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hN, smul_zero]

/-! ### Analytic convergent series manipulation -/

private lemma sigma_fin_mk_eq {N₁ N₂ k : ℕ} (hN : N₁ = N₂)
    (hk₁ : k < N₁ + 1) (hk₂ : k < N₂ + 1) :
    (⟨N₁, ⟨k, hk₁⟩⟩ : Σ N : ℕ, Fin (N + 1)) = ⟨N₂, ⟨k, hk₂⟩⟩ := by subst hN; rfl

private def natProdEquivSigmaFin : ℕ × ℕ ≃ Σ N : ℕ, Fin (N + 1) where
  toFun p := ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right p.1 p.2)⟩⟩
  invFun s := (s.2.1, s.1 - s.2.1)
  left_inv := fun ⟨_, _⟩ ↦ by simp
  right_inv := fun ⟨N, k, hk⟩ ↦ sigma_fin_mk_eq (Nat.add_sub_of_le (Nat.lt_succ_iff.mp hk)) _ _

private lemma sum_fin_antidiag_pow_div_factorial {K : Type*} [Field K] [CharZero K]
    (x y : K) (u : ℕ → K) (N : ℕ) :
    (∑ i : Fin (N + 1),
        x ^ (i : ℕ) / ((i : ℕ).factorial : K) *
          (y ^ (N - (i : ℕ)) / ((N - (i : ℕ)).factorial : K)) * u ((i : ℕ) + (N - (i : ℕ)))) =
      u N * (x + y) ^ N / (N.factorial : K) := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ x ^ k / (k.factorial : K) *
    (y ^ (N - k) / ((N - k).factorial : K)) * u (k + (N - k))), add_pow, Finset.mul_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfac :
      (N.factorial : K) = (N.choose k : K) * (k.factorial : K) * ((N - k).factorial : K) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkN).symm
  have hch : (N.choose k : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkN).ne'
  have hkf : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hNkf : ((N - k).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - k))
  rw [Nat.add_sub_of_le hkN, hfac]
  field_simp

/-- Convergent analytic series manipulation identity: when
$\sum_{N=0}^{\infty} \|g(N)\| \frac{(\|\gamma\| + \|\eta\|)^N}{N!} < \infty$, expanding
$(\gamma + \eta)^N$ and rearranging along antidiagonals yields
$\sum_{N=0}^{\infty} g(N) \frac{(\gamma + \eta)^N}{N!} =
\sum_{n=0}^{\infty} \sum_{m=0}^{\infty} \frac{\gamma^n}{n!} \frac{\eta^m}{m!} g(n + m)$. -/
theorem eq_E3_2_tsum (g : ℕ → ℂ) (γ η : ℂ)
    (hsum : Summable fun N : ℕ ↦ ‖g N‖ * (‖γ‖ + ‖η‖) ^ N / (N.factorial : ℝ)) :
    (∑' N : ℕ, g N * (γ + η) ^ N / (N.factorial : ℂ)) =
      ∑' n : ℕ, ∑' m : ℕ, γ ^ n / (n.factorial : ℂ) * (η ^ m / (m.factorial : ℂ)) * g (n + m) := by
  let F : ℕ × ℕ → ℂ := fun p ↦
    γ ^ p.1 / (p.1.factorial : ℂ) * (η ^ p.2 / (p.2.factorial : ℂ)) * g (p.1 + p.2)
  have hfiber_norm : ∀ N : ℕ,
      (∑' i : Fin (N + 1), ‖F (natProdEquivSigmaFin.symm ⟨N, i⟩)‖) =
        ‖g N‖ * (‖γ‖ + ‖η‖) ^ N / (N.factorial : ℝ) := fun N ↦ by
    rw [tsum_fintype]
    simpa only [F, natProdEquivSigmaFin, Equiv.coe_fn_symm_mk, norm_mul, norm_div, norm_pow,
      Complex.norm_natCast] using
      sum_fin_antidiag_pow_div_factorial ‖γ‖ ‖η‖ (fun k ↦ ‖g k‖) N
  have hsum_sigma_norm :
      Summable fun s : Σ N : ℕ, Fin (N + 1) ↦ ‖F (natProdEquivSigmaFin.symm s)‖ := by
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    exact ⟨fun _ ↦ (hasSum_fintype _).summable, by simpa only [hfiber_norm] using hsum⟩
  have hsum_F : Summable F :=
    Summable.of_norm (natProdEquivSigmaFin.symm.summable_iff.mp hsum_sigma_norm)
  have hsum_F_sigma : Summable fun s : Σ N : ℕ, Fin (N + 1) ↦ F (natProdEquivSigmaFin.symm s) :=
    natProdEquivSigmaFin.symm.summable_iff.mpr hsum_F
  have hfiber_val : ∀ N : ℕ,
      (∑' i : Fin (N + 1), F (natProdEquivSigmaFin.symm ⟨N, i⟩)) =
        g N * (γ + η) ^ N / (N.factorial : ℂ) := fun N ↦ by
    rw [tsum_fintype]
    exact sum_fin_antidiag_pow_div_factorial γ η g N
  calc
    (∑' N : ℕ, g N * (γ + η) ^ N / (N.factorial : ℂ))
        = ∑' N : ℕ, ∑' i : Fin (N + 1), F (natProdEquivSigmaFin.symm ⟨N, i⟩) := by
          simp_rw [hfiber_val]
    _ = ∑' s : Σ N : ℕ, Fin (N + 1), F (natProdEquivSigmaFin.symm s) :=
          hsum_F_sigma.tsum_sigma.symm
    _ = ∑' p : ℕ × ℕ, F p := natProdEquivSigmaFin.symm.tsum_eq F
    _ = ∑' n : ℕ, ∑' m : ℕ, F (n, m) := hsum_F.tsum_prod
    _ = ∑' n : ℕ, ∑' m : ℕ,
          γ ^ n / (n.factorial : ℂ) * (η ^ m / (m.factorial : ℂ)) * g (n + m) := rfl

end BivarSeriesManipulation

/-! ### Bivariate exponential shift and double-binomial summation formula -/

section ImplicitSummationBivar

/-- Bivariate formal exponential generating series obtained by substituting $X_0 + X_1$ into
`gabpdpSeries k m a γ η lam`. -/
noncomputable def gabpdpBivarSeries (k : ℤ) (m : ℕ) (a γ η lam : ℂ) :
    MvPowerSeries (Fin 2) ℂ :=
  (gabpdpSeries k m a γ η lam).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1)

/-- Definitional unfolding of `gabpdpBivarSeries`. -/
theorem gabpdpBivarSeries_def (k : ℤ) (m : ℕ) (a γ η lam : ℂ) :
    gabpdpBivarSeries k m a γ η lam =
      (gabpdpSeries k m a γ η lam).subst (MvPowerSeries.X 0 + MvPowerSeries.X 1) := by rfl

/-- Bivariate coefficient expansion of `gabpdpBivarSeries`: the coefficient of $X_0^b X_1^c$
is ${_{\mathfrak{B}} \mathfrak{D}_{b + c, a}^{[k, m-1]}}(\gamma, \eta; \lambda) / (b!\,c!)$. -/
theorem eq_E3_3 (k : ℤ) (m : ℕ) (a γ η lam : ℂ) (b c : ℕ) :
    MvPowerSeries.coeff (bivarIndex b c) (gabpdpBivarSeries k m a γ η lam) =
      gabpdp k m a γ η lam (b + c) / ((b.factorial : ℂ) * (c.factorial : ℂ)) := by
  rw [gabpdpBivarSeries_def, ← eq_2_1, eq_E3_2_formal]

/-- Bivariate exponential shift identity factoring `gabpdpBivarSeries k m a γ η lam` as
$\exp((\eta - \omega)(X_0 + X_1))$ times `gabpdpBivarSeries k m a γ ω lam`. -/
theorem eq_E3_4 (k : ℤ) (m : ℕ) (a γ η ω lam : ℂ) :
    ((PowerSeries.rescale (η - ω) (PowerSeries.exp ℂ)).subst
        (MvPowerSeries.X 0 + MvPowerSeries.X 1)) *
      gabpdpBivarSeries k m a γ ω lam =
    gabpdpBivarSeries k m a γ η lam := by
  have hser :
      PowerSeries.rescale (η - ω) (PowerSeries.exp ℂ) * gabpdpSeries k m a γ ω lam =
        gabpdpSeries k m a γ η lam := by
    have hexp :
        PowerSeries.rescale (η - ω) (PowerSeries.exp ℂ) *
            PowerSeries.rescale ω (PowerSeries.exp ℂ) =
          PowerSeries.rescale η (PowerSeries.exp ℂ) := by
      rw [PowerSeries.exp_mul_exp_eq_exp_add, sub_add_cancel]
    rw [gabpdpSeries_def, gabpdpSeries_def, ← hexp]
    ring
  rw [gabpdpBivarSeries_def, gabpdpBivarSeries_def, ← PowerSeries.subst_mul hasSubst_X0_add_X1,
    hser]

private lemma rescale_exp_eq_mk_pow_div_factorial (δ : ℂ) :
    PowerSeries.rescale δ (PowerSeries.exp ℂ) =
      PowerSeries.mk fun N ↦ δ ^ N / (N.factorial : ℂ) := by
  ext N
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_mk, map_div₀, map_one,
    map_natCast, mul_one_div]

/-- Series expansion form of the bivariate exponential shift identity, expressing the exponential
factor via $\sum_{N=0}^{\infty} \frac{(\eta - \omega)^N (X_0 + X_1)^N}{N!}$. -/
theorem eq_E3_5 (k : ℤ) (m : ℕ) (a γ η ω lam : ℂ) :
    ((PowerSeries.mk fun N ↦ (η - ω) ^ N / (N.factorial : ℂ)).subst
        (MvPowerSeries.X 0 + MvPowerSeries.X 1)) *
      gabpdpBivarSeries k m a γ ω lam =
    gabpdpBivarSeries k m a γ η lam := by
  rw [← rescale_exp_eq_mk_pow_div_factorial, eq_E3_4]

/-- Bivariate coefficient of $\exp(\delta (X_0 + X_1))$ at $X_0^p X_1^q$, equal to
$\frac{\delta^{p + q}}{p!\,q!}$. -/
theorem eq_E3_6 (δ : ℂ) (p q : ℕ) :
    MvPowerSeries.coeff (bivarIndex p q)
        ((PowerSeries.rescale δ (PowerSeries.exp ℂ)).subst
          (MvPowerSeries.X 0 + MvPowerSeries.X 1)) =
      δ ^ (p + q) / ((p.factorial : ℂ) * (q.factorial : ℂ)) := by
  rw [rescale_exp_eq_mk_pow_div_factorial, eq_E3_2_formal]

/-- Divided-factorial form of the bivariate implicit summation formula at multi-index $(b, c)$
prior to clearing $b!\,c!$. -/
theorem eq_E3_7 (k : ℤ) (m : ℕ) (a γ η ω lam : ℂ) (b c : ℕ) :
    (∑ p ∈ Finset.range (b + 1), ∑ q ∈ Finset.range (c + 1),
        (η - ω) ^ (p + q) / ((p.factorial : ℂ) * (q.factorial : ℂ)) *
          (gabpdp k m a γ ω lam (b + c - p - q) /
            (((b - p).factorial : ℂ) * ((c - q).factorial : ℂ)))) =
      gabpdp k m a γ η lam (b + c) / ((b.factorial : ℂ) * (c.factorial : ℂ)) := by
  have h := congrArg (MvPowerSeries.coeff (bivarIndex b c)) (eq_E3_4 k m a γ η ω lam)
  rw [coeff_bivarIndex_mul, eq_E3_3] at h
  rw [← h]
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
  have hpb : p ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hqc : q ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  rw [eq_E3_6, eq_E3_3, show b - p + (c - q) = b + c - p - q by omega]

private lemma factorial_cast_eq_choose_mul {n j : ℕ} (hj : j ≤ n) :
    (n.factorial : ℂ) = (n.choose j : ℂ) * (j.factorial : ℂ) * ((n - j).factorial : ℂ) := by
  exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hj).symm

private lemma factorial_cast_ne_zero (n : ℕ) : (n.factorial : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

/-- Double-binomial implicit summation formula expressing `gabpdp k m a γ η lam (b + c)` in terms
of `gabpdp k m a γ ω lam (b + c - p - q)` and powers of $\eta - \omega$. -/
theorem eq_3_1 (k : ℤ) (m : ℕ) (a γ η ω lam : ℂ) (b c : ℕ) :
    gabpdp k m a γ η lam (b + c) =
      ∑ p ∈ Finset.range (b + 1), ∑ q ∈ Finset.range (c + 1),
        (b.choose p : ℂ) * (c.choose q : ℂ) * (η - ω) ^ (p + q) *
          gabpdp k m a γ ω lam (b + c - p - q) := by
  rw [← div_mul_cancel₀ (gabpdp k m a γ η lam (b + c))
    (mul_ne_zero (factorial_cast_ne_zero b) (factorial_cast_ne_zero c)),
    ← eq_E3_7 k m a γ η ω lam b c, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hpb : p ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hqc : q ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  have := factorial_cast_ne_zero p; have := factorial_cast_ne_zero q
  have := factorial_cast_ne_zero (b - p); have := factorial_cast_ne_zero (c - q)
  rw [factorial_cast_eq_choose_mul hpb, factorial_cast_eq_choose_mul hqc]; field_simp

end ImplicitSummationBivar

/-! ### Order-addition summation formula -/

section OrderAddition

/-- Generating-series factorization for `gabpdpSeries` at summed order $a + b$ and summed
exponential parameter $\eta + \omega$ under `IsRegularOrder`. -/
theorem gabpdpSeries_order_add (k : ℤ) {m : ℕ} {a b lam : ℂ}
    (ha : IsRegularOrder m a lam) (hb : IsRegularOrder m b lam) (γ η ω : ℂ) :
    gabpdpSeries k m (a + b) γ (η + ω) lam =
      gabpdpSeries k m a γ η lam * genApostolBernoulliSeries m b ω lam := by
  rw [gabpdpSeries_def, gabpdpSeries_def, genApostolBernoulliSeries_def,
    ← PowerSeries.exp_mul_exp_eq_exp_add, apostolKernelPow_add ha hb]; ring

/-- Order-addition convolution formula expressing
${_{\mathfrak{B}} \mathfrak{D}_{n, a + b}^{[k, m-1]}}(\gamma, \eta + \omega; \lambda)$ as a
binomial convolution of `gabpdp` with `genApostolBernoulliPoly` when both orders satisfy
`IsRegularOrder`. -/
theorem eq_3_2 (k : ℤ) {m : ℕ} {a b lam : ℂ}
    (ha : IsRegularOrder m a lam) (hb : IsRegularOrder m b lam) (γ η ω : ℂ) (n : ℕ) :
    gabpdp k m (a + b) γ (η + ω) lam n =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * gabpdp k m a γ η lam (n - j) * genApostolBernoulliPoly m b ω lam j := by
  rw [gabpdp_def, gabpdpSeries_order_add k ha hb γ η ω, factorial_mul_coeff_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← gabpdp_def, ← genApostolBernoulliPoly_def]

/-- Totalization-independent counterexample showing that the order-addition convolution fails on
standing real parameters $k = 1, m = 1, \lambda = 2, \gamma = \eta = \omega = 0, n = 0$ when either
summand order lies outside `IsRegularOrder`: for $a = -1, b = 1$ (where both $a + b = 0$ and
$b = 1$ satisfy `IsRegularOrder 1 _ 2`), the left-hand side equals $1$ whereas
`genApostolBernoulliPoly 1 1 0 2 0 = 0` forces the $n = 0$ convolution sum to equal $0$ for every
complex value $d \in \mathbb{C}$ assigned to the singular factor; symmetrically, for
$a = 1, b = -1$, `gabpdp 1 1 1 0 0 2 0 = 0` forces the $n = 0$ sum to vanish for every
$d \in \mathbb{C}$ while the left-hand side equals $1$. -/
theorem counterexample_eq_3_2_irregular :
    IsRegularOrder 1 ((-1 : ℂ) + 1) 2 ∧ IsRegularOrder 1 1 2 ∧
      (∀ d : ℂ, gabpdp 1 1 ((-1 : ℂ) + 1) 0 (0 + 0) 2 0 ≠
        ∑ j ∈ Finset.range (0 + 1),
          ((0 : ℕ).choose j : ℂ) * d * genApostolBernoulliPoly 1 1 0 2 j) ∧
      (∀ d : ℂ, gabpdp 1 1 (1 + (-1 : ℂ)) 0 (0 + 0) 2 0 ≠
        ∑ j ∈ Finset.range (0 + 1),
          ((0 : ℕ).choose j : ℂ) * gabpdp 1 1 1 0 0 2 (0 - j) * d) := by
  have hreg0 : IsRegularOrder 1 ((-1 : ℂ) + 1) 2 :=
    (isRegularOrder_iff_of_one_le le_rfl ((-1 : ℂ) + 1) 2).mpr (Or.inr ⟨0, by norm_num⟩)
  have hreg1 : IsRegularOrder 1 1 2 :=
    (isRegularOrder_iff_of_one_le le_rfl 1 2).mpr (Or.inr ⟨1, by norm_num⟩)
  have hlhs0 : gabpdp 1 1 0 0 0 2 0 = 1 := by
    rw [special_case_5, daeheePoly_zero_left, daeheeNumber_zero, map_one]
  have hcoeff0 :
      PowerSeries.constantCoeff (PowerSeries.apostolBernoulliKernel (2 : ℂ)) = 0 := by
    rw [PowerSeries.apostolBernoulliKernel_def,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
      map_mul, PowerSeries.constantCoeff_X, zero_mul]
  have hb0 : genApostolBernoulliPoly 1 1 0 2 0 = 0 := by
    rw [genApostolBernoulliPoly_one_one, Polynomial.aeval_higherOrderApostolBernoulli_zero,
      higherOrderApostolBernoulliNumber_def, pow_one, Nat.factorial_zero, Nat.cast_one, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, hcoeff0]
  have hg0 : gabpdp 1 1 1 0 0 2 0 = 0 := by
    rw [gabpdp_def, gabpdpSeries_def, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      apostolKernelPow_one_one, hcoeff0, mul_zero, mul_zero]
  refine ⟨hreg0, hreg1, fun d ↦ ?_, fun d ↦ ?_⟩
  · rw [show (-1 : ℂ) + 1 = 0 by ring, show (0 : ℂ) + 0 = 0 by ring, hlhs0,
      Finset.sum_range_one, hb0]
    norm_num
  · rw [show (1 : ℂ) + (-1 : ℂ) = 0 by ring, show (0 : ℂ) + 0 = 0 by ring, hlhs0,
      Finset.sum_range_one, Nat.sub_zero, hg0]
    norm_num

end OrderAddition

/-! ### Two-variable poly-Daehee convolution and source-errata counterexamples -/

section TwoVarPolyDaeheeAndErrata

private lemma rescale_zero_exp : PowerSeries.rescale (0 : ℂ) (PowerSeries.exp ℂ) = 1 := by
  rw [PowerSeries.rescale_zero, RingHom.coe_comp, Function.comp_apply,
    PowerSeries.constantCoeff_exp, map_one]

/-- Two-variable poly-Daehee polynomial $\mathfrak{D}_n^{(k)}(\gamma; y)$ defined by the
exponential generating series $(1 + X)^{\gamma} \frac{\log(1 + X)}{\mathrm{Li}_k(1 - e^{-X})}
\exp(y X)$. -/
noncomputable def twoVarPolyDaeheePoly (k : ℤ) (γ y : ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ) * PowerSeries.coeff n
    (PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
      PowerSeries.rescale y (PowerSeries.exp ℂ))

/-- Definitional unfolding of `twoVarPolyDaeheePoly`. -/
theorem twoVarPolyDaeheePoly_def (k : ℤ) (γ y : ℂ) (n : ℕ) :
    twoVarPolyDaeheePoly k γ y n = (n.factorial : ℂ) * PowerSeries.coeff n
      (PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
        PowerSeries.rescale y (PowerSeries.exp ℂ)) := by rfl

@[simp]
theorem twoVarPolyDaeheePoly_zero_right (k : ℤ) (γ : ℂ) (n : ℕ) :
    twoVarPolyDaeheePoly k γ 0 n = polyDaeheePoly k γ n := by
  rw [twoVarPolyDaeheePoly_def, rescale_zero_exp, mul_one, polyDaeheePoly_def]

/-- `twoVarPolyDaeheePoly k γ y n` coincides with the order-zero specialization
`gabpdp k 1 0 γ y 1 n`. -/
theorem twoVarPolyDaeheePoly_eq_gabpdp_zero (k : ℤ) (γ y : ℂ) (n : ℕ) :
    twoVarPolyDaeheePoly k γ y n = gabpdp k 1 0 γ y 1 n := by
  rw [gabpdp_def, gabpdpSeries_def, apostolKernelPow_zero (Or.inl le_rfl), mul_one,
    twoVarPolyDaeheePoly_def]

/-- Binomial convolution identity expressing `gabpdp k m a γ η lam n` in terms of
`twoVarPolyDaeheePoly k γ (η - ω)` and `genApostolBernoulliPoly m a ω lam`. -/
theorem eq_3_3 (k : ℤ) (m : ℕ) (a γ η ω lam : ℂ) (n : ℕ) :
    gabpdp k m a γ η lam n =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * twoVarPolyDaeheePoly k γ (η - ω) (n - j) *
          genApostolBernoulliPoly m a ω lam j := by
  have hexp : PowerSeries.rescale η (PowerSeries.exp ℂ) =
      PowerSeries.rescale (η - ω) (PowerSeries.exp ℂ) *
        PowerSeries.rescale ω (PowerSeries.exp ℂ) := by
    rw [PowerSeries.exp_mul_exp_eq_exp_add, sub_add_cancel]
  have hser : gabpdpSeries k m a γ η lam =
      (PowerSeries.binomialSeries ℂ γ * polyDaeheeKernel ℂ k *
        PowerSeries.rescale (η - ω) (PowerSeries.exp ℂ)) *
        genApostolBernoulliSeries m a ω lam := by
    rw [gabpdpSeries_def, genApostolBernoulliSeries_def, hexp]; ring
  rw [gabpdp_def, hser, factorial_mul_coeff_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← twoVarPolyDaeheePoly_def, ← genApostolBernoulliPoly_def]

/-- Concrete counterexample showing that if the order $b$ in `genApostolBernoulliPoly m b ω lam j`
is left unbound rather than set equal to $a$, then even at regular real parameters
$k = 1, m = 1, \lambda = 1, \gamma = 0, \eta = 0, \omega = 0, n = 1, a = 1, b = 0$, the LHS equals
$-1$ whereas the RHS equals $-1 / 2$. -/
theorem counterexample_eq_3_3_unbound_order :
    IsRegularOrder 1 1 1 ∧ IsRegularOrder 1 0 1 ∧
      gabpdp 1 1 1 0 0 1 1 ≠ ∑ j ∈ Finset.range (1 + 1), ((1 : ℕ).choose j : ℂ) *
        twoVarPolyDaeheePoly 1 0 (0 - 0) (1 - j) * genApostolBernoulliPoly 1 0 0 1 j := by
  refine ⟨(isRegularOrder_iff_of_one_le le_rfl 1 1).mpr (Or.inl rfl),
    (isRegularOrder_iff_of_one_le le_rfl 0 1).mpr (Or.inl rfl), ?_⟩
  have hg0 : genApostolBernoulliSeries 1 0 0 1 = 1 := by
    rw [genApostolBernoulliSeries_def, rescale_zero_exp, one_mul,
      apostolKernelPow_zero (Or.inl le_rfl)]
  have hb0_0 : genApostolBernoulliPoly 1 0 0 1 0 = 1 := by
    rw [genApostolBernoulliPoly_def, hg0, PowerSeries.coeff_zero_eq_constantCoeff, map_one]
    norm_num
  have hb0_1 : genApostolBernoulliPoly 1 0 0 1 1 = 0 := by
    rw [genApostolBernoulliPoly_def, hg0, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, mul_zero]
  have hb1_0 : genApostolBernoulliPoly 1 1 0 1 0 = 1 := by
    rw [genApostolBernoulliPoly_one_one, Polynomial.aeval_higherOrderApostolBernoulli_zero,
      higherOrderApostolBernoulliNumber_one_one, bernoulli_zero, map_one]
  have hb1_1 : genApostolBernoulliPoly 1 1 0 1 1 = -1 / 2 := by
    rw [genApostolBernoulliPoly_one_one, Polynomial.aeval_higherOrderApostolBernoulli_zero,
      higherOrderApostolBernoulliNumber_one_one, bernoulli_one]; norm_num
  have hd0 : twoVarPolyDaeheePoly 1 0 0 0 = 1 := by
    rw [twoVarPolyDaeheePoly_zero_right, polyDaeheePoly_one, daeheePoly_zero_left,
      daeheeNumber_zero, map_one]
  have hd1 : twoVarPolyDaeheePoly 1 0 0 1 = -1 / 2 := by
    rw [twoVarPolyDaeheePoly_zero_right, polyDaeheePoly_one, daeheePoly_zero_left,
      daeheeNumber_one]; norm_num
  have hlhs : gabpdp 1 1 1 0 0 1 1 = -1 := by
    rw [eq_3_3 1 1 1 0 0 0 1 1, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [sub_zero, Nat.sub_zero, Nat.sub_self, hd0, hd1, hb1_0, hb1_1]; norm_num
  have hrhs : (∑ j ∈ Finset.range (1 + 1), ((1 : ℕ).choose j : ℂ) *
      twoVarPolyDaeheePoly 1 0 (0 - 0) (1 - j) * genApostolBernoulliPoly 1 0 0 1 j) = -1 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [sub_zero, Nat.sub_zero, Nat.sub_self, hd0, hd1, hb0_0, hb0_1]; norm_num
  rw [hlhs, hrhs]; norm_num

/-- Concrete counterexample showing that if the first factor in the printed formula were read as
`gabpdp k m a γ (η - ω) lam (n - j)` (retaining order $a$ and level $m - 1$), then at
$k = 1, m = 2, \lambda = 1, \gamma = 0, \eta = 0, \omega = 0, n = 0, a = 1, b = 1$ the LHS equals
$2$ whereas the RHS equals $2 \cdot 2 = 4 \ne 2$. -/
theorem counterexample_eq_3_3_gabpdp_factor :
    gabpdp 1 2 1 0 0 1 0 = 2 ∧
      (∑ j ∈ Finset.range (0 + 1), ((0 : ℕ).choose j : ℂ) * gabpdp 1 2 1 0 (0 - 0) 1 (0 - j) *
        genApostolBernoulliPoly 2 1 0 1 j) = 4 ∧
      gabpdp 1 2 1 0 0 1 0 ≠ ∑ j ∈ Finset.range (0 + 1), ((0 : ℕ).choose j : ℂ) *
        gabpdp 1 2 1 0 (0 - 0) 1 (0 - j) * genApostolBernoulliPoly 2 1 0 1 j := by
  have hker : PowerSeries.constantCoeff (apostolKernelPow 2 1 1) = 2 := by
    rw [apostolKernelPow_lam_one, map_mul, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_oneAddPow 1
        (by rw [map_sub, PowerSeries.constantCoeff_hypergeomBernoulli, map_one, sub_self]),
      mul_one, show (2 : ℕ).factorial = 2 from rfl, Nat.cast_ofNat, Complex.cpow_one]
  have hlhs : gabpdp 1 2 1 0 0 1 0 = 2 := by
    rw [gabpdp_def, gabpdpSeries_def, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul,
      map_mul, PowerSeries.binomialSeries_zero, map_one, one_mul, constantCoeff_polyDaeheeKernel,
      one_mul, rescale_zero_exp, map_one, one_mul, hker]; norm_num
  have hbern : genApostolBernoulliPoly 2 1 0 1 0 = 2 := by
    rw [genApostolBernoulliPoly_def, genApostolBernoulliSeries_def,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, rescale_zero_exp, map_one, one_mul, hker]
    norm_num
  have hrhs : (∑ j ∈ Finset.range (0 + 1), ((0 : ℕ).choose j : ℂ) *
      gabpdp 1 2 1 0 (0 - 0) 1 (0 - j) * genApostolBernoulliPoly 2 1 0 1 j) = 4 := by
    rw [Finset.sum_range_one, sub_zero, Nat.sub_zero, hlhs, hbern]; norm_num
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; norm_num⟩

end TwoVarPolyDaeheeAndErrata

/-! ### Unit translation summation formula -/

section UnitTranslation

/-- Generating-series identity factoring `gabpdpSeries k m a γ (η + 1) lam` as
`gabpdpSeries k m a γ η lam * PowerSeries.exp ℂ`. -/
theorem gabpdpSeries_eta_add_one (k : ℤ) (m : ℕ) (a γ η lam : ℂ) :
    gabpdpSeries k m a γ (η + 1) lam = gabpdpSeries k m a γ η lam * PowerSeries.exp ℂ := by
  have hexp : PowerSeries.rescale (η + 1) (PowerSeries.exp ℂ) =
      PowerSeries.rescale η (PowerSeries.exp ℂ) * PowerSeries.exp ℂ := by
    rw [← PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.rescale_one, RingHom.id_apply]
  rw [gabpdpSeries_def, gabpdpSeries_def, hexp]; ring

/-- Unit $\eta$-shift summation formula expressing
${_{\mathfrak{B}} \mathfrak{D}_{n, a}^{[k, m-1]}}(\gamma, \eta + 1; \lambda)$ as the binomial sum
$\sum_{j=0}^{n} \binom{n}{j} {_{\mathfrak{B}} \mathfrak{D}_{n - j, a}^{[k, m-1]}}(\gamma, \eta;
\lambda)$. -/
theorem eq_3_4 (k : ℤ) (m : ℕ) (a γ η lam : ℂ) (n : ℕ) :
    gabpdp k m a γ (η + 1) lam n =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) * gabpdp k m a γ η lam (n - j) := by
  rw [gabpdp_def, gabpdpSeries_eta_add_one, factorial_mul_coeff_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : (j.factorial : ℂ) * PowerSeries.coeff j (PowerSeries.exp ℂ) = 1 := by
    simpa [PowerSeries.rescale_one] using factorial_mul_coeff_rescale_exp (1 : ℂ) j
  rw [← gabpdp_def, hexp, mul_one]

end UnitTranslation

end Papers.arxiv_2104_02812
