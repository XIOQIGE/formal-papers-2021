module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manik Dhar, "The Kakeya Set Conjecture for
   $\mathbb{Z}/N\mathbb{Z}$ for general $N$", arXiv:2110.14889,
   https://arxiv.org/abs/2110.14889, DOI: https://doi.org/10.19086/aic.2024.2. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Squarefree
public import Papers.arxiv_2110_14889.Defs
public import Papers.arxiv_2110_14889.HasseDecoding
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Coprime.Lemmas
import Papers.arxiv_2110_14889.CRTGeometry
import Papers.arxiv_2110_14889.CrankKronecker
import Papers.arxiv_2110_14889.GeneralModulusBound

/-!
# Square-Free Kakeya Bounds over $\mathbb{Z}/N\mathbb{Z}$

Formalizes the Dhar--Dvir square-free Kakeya bound stated in Theorem 1.5 (`\label{squarefr}`,
`body.tex:37-40`) of Manik Dhar, *"The Kakeya Set Conjecture for $\mathbb{Z}/N\mathbb{Z}$ for
general $N$"* (`arXiv:2110.14889v3`), under standard Lean axioms:

- Multiplicity Schwartz--Zippel lemma over a finite field via multivariate Hasse derivatives
  (`mvHasseDeriv_eval_eq_zero_imp_eq_zero`).
- Square-free inductive Kakeya lower bound over $\mathbb{Z}/(p_0 N_1)\mathbb{Z}$ via the
  block-upper-triangular polynomial method on affine lines, Hermite interpolation over
  $\mathbb{F}_{p_0}$, and Kronecker `crank` (`card_isKakeya_squarefree_step`), together with its
  $N_1 = 1$ prime-modulus specialization (`card_isKakeya_prime_ge`).
- Full square-free Kakeya bound $|S| \ge 2^{-rn} N^n$ in both prime-factor and explicit list
  forms (`card_isKakeya_squarefree_primeFactors_ge`, `card_isKakeya_squarefree_ge`).

## Main declarations

- `mvHasseDeriv_eval_eq_zero_imp_eq_zero`
- `card_isKakeya_squarefree_step`, `card_isKakeya_prime_ge`
- `card_isKakeya_squarefree_primeFactors_ge`, `card_isKakeya_squarefree_ge`,
  `squarefree_kakeya_nondegenerate_witness`

## Source correspondence

- Theorem 1.5 (`\label{squarefr}`, `body.tex:37-40`):
  `card_isKakeya_squarefree_primeFactors_ge`, `card_isKakeya_squarefree_ge`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_14889

open Finset Matrix Polynomial
open scoped Kronecker

section MultiplicitySchwartzZippel

private lemma finsupp_equiv_symm_cons {n : ℕ} (j : ℕ) (β : Fin n → ℕ) :
    (Finsupp.equivFunOnFinite.symm (Fin.cons j β) : Fin (n + 1) →₀ ℕ) =
      (Finsupp.equivFunOnFinite.symm β).cons j := by
  ext i
  refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp

private lemma finSuccEquiv_coeff_mvHasseDeriv {F : Type*} [CommSemiring F] {n : ℕ}
    (j : ℕ) (β : Fin n → ℕ) (f : MvPolynomial (Fin (n + 1)) F) (i : ℕ) :
    (MvPolynomial.finSuccEquiv F n (mvHasseDeriv (Fin.cons j β) f)).coeff i =
      ((i + j).choose j : F) •
        mvHasseDeriv β ((MvPolynomial.finSuccEquiv F n f).coeff (i + j)) := by
  ext m
  rw [MvPolynomial.finSuccEquiv_coeff_coeff, mvHasseDeriv_apply, MvPolynomial.hasseDeriv_coeff,
    MvPolynomial.coeff_smul, smul_eq_mul, mvHasseDeriv_apply, MvPolynomial.hasseDeriv_coeff,
    MvPolynomial.finSuccEquiv_coeff_coeff]
  rw [finsupp_equiv_symm_cons]
  have hadd : m.cons i + (Finsupp.equivFunOnFinite.symm β).cons j =
      (m + Finsupp.equivFunOnFinite.symm β).cons (i + j) := by
    ext k
    refine Fin.cases ?_ (fun r ↦ ?_) k <;> simp
  have hprod : (((Finsupp.equivFunOnFinite.symm β).cons j).prod
      fun r k ↦ ((m.cons i) r + k).choose k) =
      (i + j).choose j *
        ((Finsupp.equivFunOnFinite.symm β).prod fun r k ↦ (m r + k).choose k) := by
    rw [Finsupp.prod_fintype ((Finsupp.equivFunOnFinite.symm β).cons j) _ (fun _ ↦ by simp),
      Finsupp.prod_fintype (Finsupp.equivFunOnFinite.symm β) _ (fun _ ↦ by simp),
      Fin.prod_univ_succ]
    simp
  rw [hadd, hprod, Nat.cast_mul, mul_assoc]

/-- Multiplicity Schwartz--Zippel lemma: a polynomial in $n$ variables over a finite field $F$
of total degree strictly less than $M |F|$ whose Hasse derivatives of weight $< M$ vanish at
every point of $F^n$ is identically zero. -/
theorem mvHasseDeriv_eval_eq_zero_imp_eq_zero {F : Type*} [Field F] [Fintype F]
    {n M : ℕ} {f : MvPolynomial (Fin n) F}
    (hdeg : f.totalDegree < M * Fintype.card F)
    (hvan : ∀ (x : Fin n → F) (γ : Fin n → ℕ), multiWeight γ < M →
      MvPolynomial.eval x (mvHasseDeriv γ f) = 0) :
    f = 0 := by
  induction n generalizing M with
  | zero =>
    have hM : 0 < M := by
      by_contra! hM0
      have hM' : M = 0 := Nat.eq_zero_of_le_zero hM0
      simp [hM'] at hdeg
    obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective (Fin 0) f
    have hwt0 : multiWeight (0 : Fin 0 → ℕ) < M := by
      rw [multiWeight_zero]
      exact hM
    have h0 := hvan Fin.elim0 0 hwt0
    simp only [mvHasseDeriv_zero, MvPolynomial.eval_C] at h0
    simp [h0]
  | succ n ih =>
    by_contra hf0
    let g : (MvPolynomial (Fin n) F)[X] := MvPolynomial.finSuccEquiv F n f
    have hg0 : g ≠ 0 := by
      intro h
      exact hf0 ((MvPolynomial.finSuccEquiv F n).injective (by simpa [g] using h))
    let d : ℕ := g.natDegree
    let c_top : MvPolynomial (Fin n) F := g.coeff d
    have hc_top_ne : c_top ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
    have hdeg_le : c_top.totalDegree + d ≤ f.totalDegree :=
      MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le f d hc_top_ne
    have hF_pos : 0 < Fintype.card F := Fintype.card_pos
    let q : ℕ := d / Fintype.card F
    have hq_mul : q * Fintype.card F ≤ d := Nat.div_mul_le_self d (Fintype.card F)
    have hq_lt : q < M := by
      have hmul_lt : q * Fintype.card F < M * Fintype.card F := by omega
      exact Nat.lt_of_mul_lt_mul_right hmul_lt
    have hctop_deg : c_top.totalDegree < (M - q) * Fintype.card F := by
      have hlt : c_top.totalDegree + q * Fintype.card F < M * Fintype.card F := by omega
      rw [Nat.sub_mul]
      omega
    have hex : ∃ (x' : Fin n → F) (β : Fin n → ℕ),
        multiWeight β < M - q ∧ MvPolynomial.eval x' (mvHasseDeriv β c_top) ≠ 0 := by
      by_contra! hall
      exact hc_top_ne (ih hctop_deg hall)
    obtain ⟨x', β, hβ_lt, hβ_ne⟩ := hex
    let h : F[X] := ∑ k ∈ Finset.range (d + 1),
      Polynomial.monomial k (MvPolynomial.eval x' (mvHasseDeriv β (g.coeff k)))
    have hcoeff : ∀ k : ℕ, h.coeff k = MvPolynomial.eval x' (mvHasseDeriv β (g.coeff k)) := by
      intro k
      rw [← Polynomial.lcoeff_apply, map_sum]
      by_cases hk : k ≤ d
      · rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hmk
          simp [Polynomial.coeff_monomial, hmk]
        · intro hnot
          exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
      · have hdk : d < k := Nat.lt_of_not_ge hk
        have hg0k : g.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hdk
        rw [hg0k, map_zero, map_zero]
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hm_lt : m < k := (Finset.mem_range.mp hm).trans_le hdk
        simp [Polynomial.coeff_monomial, Nat.ne_of_lt hm_lt]
    have hh_ne : h ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : F[X] ↦ p.coeff d) h0
      rw [hcoeff d, Polynomial.coeff_zero] at hc
      exact hβ_ne hc
    have hh_deg : h.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      rw [hcoeff k, Polynomial.coeff_eq_zero_of_natDegree_lt hk, map_zero, map_zero]
    let w : ℕ := M - multiWeight β
    have hw_ge : q + 1 ≤ w := by omega
    have hd_lt : d < w * Fintype.card F := by
      have hdiv : d < (q + 1) * Fintype.card F := by
        have hmod := Nat.div_add_mod d (Fintype.card F)
        have hmlt := Nat.mod_lt d hF_pos
        dsimp only [q]
        nlinarith
      exact hdiv.trans_le (Nat.mul_le_mul_right _ hw_ge)
    have hhasse_map : ∀ j : ℕ,
        (MvPolynomial.finSuccEquiv F n (mvHasseDeriv (Fin.cons j β) f)).map
          (MvPolynomial.eval x') = Polynomial.hasseDeriv j h := by
      intro j
      ext i
      rw [Polynomial.coeff_map, finSuccEquiv_coeff_mvHasseDeriv, Algebra.smul_def, map_mul,
        MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, Polynomial.hasseDeriv_coeff,
        hcoeff (i + j)]
    have hdvd_each : ∀ x₀ : F, (Polynomial.X - Polynomial.C x₀) ^ w ∣ h := by
      intro x₀
      refine (dvd_pow_X_sub_C_iff_hasseDeriv_eval_eq_zero x₀ w h).mp fun j hj ↦ ?_
      rw [← hhasse_map j, ← MvPolynomial.eval_eq_eval_mv_eval']
      have hwt : multiWeight (Fin.cons j β) < M := by
        rw [multiWeight_def, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, ← multiWeight_def]
        omega
      exact hvan (Fin.cons x₀ x') (Fin.cons j β) hwt
    have hcop : Pairwise fun x₀ x₁ : F ↦
        IsCoprime ((Polynomial.X - Polynomial.C x₀) ^ w)
          ((Polynomial.X - Polynomial.C x₁) ^ w) := by
      intro x₀ x₁ hne
      have hx_ne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hne.symm
      refine IsCoprime.pow ?_
      refine ⟨Polynomial.C (x₁ - x₀)⁻¹, -Polynomial.C (x₁ - x₀)⁻¹, ?_⟩
      calc
        Polynomial.C (x₁ - x₀)⁻¹ * (Polynomial.X - Polynomial.C x₀) +
            -Polynomial.C (x₁ - x₀)⁻¹ * (Polynomial.X - Polynomial.C x₁)
          = Polynomial.C (x₁ - x₀)⁻¹ * Polynomial.C (x₁ - x₀) := by rw [Polynomial.C_sub]; ring
        _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hx_ne, Polynomial.C_1]
    have hdvd_prod : hermiteModulus (id : F → F) (fun _ ↦ w) ∣ h := by
      rw [hermiteModulus_def]
      exact Fintype.prod_dvd_of_coprime hcop hdvd_each
    have hdeg_ge := (hermiteModulus_monic (id : F → F) (fun _ ↦ w)).natDegree_le_of_dvd hh_ne
      hdvd_prod
    rw [natDegree_hermiteModulus, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm] at hdeg_ge
    omega

end MultiplicitySchwartzZippel

section SquarefreeStep

private lemma rank_concatCols_left_mul_le {F : Type*} [Field F] {ι r m k : Type*}
    [Finite ι] [Finite r] [Fintype m] [Fintype k]
    (H : ι → Matrix r m F) (A : ι → Matrix m k F) :
    (concatCols fun t ↦ H t * A t).rank ≤ (concatCols A).rank := by
  cases nonempty_fintype ι
  cases nonempty_fintype r
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨⟨t, i⟩, rfl⟩
  have hrow : (concatCols fun t' ↦ H t' * A t').row (t, i) =
      ∑ u : m, H t i u • (concatCols A).row (t, u) := by
    ext j
    simp [Matrix.mul_apply, smul_eq_mul]
  rw [hrow]
  exact Submodule.sum_mem _ fun u _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(t, u), rfl⟩)

private lemma rank_le_card_of_rows_in_range {m k T F : Type*} [Field F] [Finite m] [Fintype k]
    [Fintype T] (M : Matrix m k F) (φ : T → (k → F))
    (hrows : ∀ i : m, M.row i = 0 ∨ ∃ t : T, M.row i = φ t) :
    M.rank ≤ Fintype.card T := by
  classical
  cases nonempty_fintype m
  rw [Matrix.rank_eq_finrank_span_row]
  have hsub : Submodule.span F (Set.range M.row) ≤ Submodule.span F (Set.range φ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    rcases hrows i with h0 | ⟨t, ht⟩
    · rw [h0]
      exact Submodule.zero_mem _
    · rw [ht]
      exact Submodule.subset_span ⟨t, rfl⟩
  calc
    Module.finrank F (Submodule.span F (Set.range M.row))
      ≤ Module.finrank F (Submodule.span F (Set.range φ)) := Submodule.finrank_mono hsub
    _ ≤ (Set.range φ).toFinset.card := finrank_span_le_card (Set.range φ)
    _ ≤ Fintype.card T := by
          rw [Set.toFinset_range]
          exact Finset.card_image_le.trans_eq Finset.card_univ

private lemma card_isKakeya_dim_one {N : ℕ} [NeZero N] {S : Finset (Fin 1 → ZMod N)}
    (hS : IsKakeya N 1 S) :
    N ≤ S.card := by
  obtain ⟨d⟩ := ProjectiveSpaceZMod.nonempty_of_pos (NeZero.one_le : 1 ≤ N) (le_refl 1)
  rw [isKakeya_iff] at hS
  obtain ⟨a, ha⟩ := hS d
  simpa [card_projectiveLine a d] using Finset.card_le_card ha

private lemma isKakeya_eq_mod {M₁ M₂ n : ℕ} [NeZero M₁] [NeZero M₂] (h : M₁ = M₂)
    {T : Finset (Fin n → ZMod M₂)} (hT : IsKakeya M₂ n T) :
    ∃ T' : Finset (Fin n → ZMod M₁), IsKakeya M₁ n T' ∧ T'.card = T.card := by
  subst h
  exact ⟨T, hT, rfl⟩

private lemma real_prod_eq_natCast_choose (M : ℕ) :
    ∀ n : ℕ, (∏ i ∈ Finset.range n, (((M : ℝ) + (i + 1 : ℝ)) / (i + 1 : ℝ))) =
      ((Nat.choose (M + n) n : ℕ) : ℝ) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    have hnat : (M + (n + 1)).choose (n + 1) * (n + 1) = (M + n + 1) * (M + n).choose n := by
      simpa [add_assoc] using (Nat.add_one_mul_choose_eq (M + n) n).symm
    have hreal : (((M + (n + 1)).choose (n + 1) : ℕ) : ℝ) * ((n : ℝ) + 1) =
        ((M : ℝ) + (n : ℝ) + 1) * (((M + n).choose n : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [mul_div_assoc', div_eq_iff hn_ne]
    linarith [hreal]

private lemma real_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfa_ga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hfa_ga
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      hs_nn (ha_nn.trans hfa_ga)

private lemma choose_squarefree_ratio_le {p₀ n : ℕ} (hp₀ : 2 ≤ p₀) (hn : 1 ≤ n) :
    ((p₀ : ℝ) / 2) ^ n * ((Nat.choose ((2 * p₀ - 1) * n + n - 1) n : ℕ) : ℝ) ≤
      ((Nat.choose (p₀ ^ 2 * n + n - 1) n : ℕ) : ℝ) := by
  let b : ℕ := (2 * p₀ - 1) * n
  let Ndeg : ℕ := p₀ ^ 2 * n
  have hb1 : 1 ≤ b := by
    have h2p : 1 ≤ 2 * p₀ - 1 := by omega
    exact Nat.mul_pos h2p hn
  have hN1 : 1 ≤ Ndeg := by
    have hp2 : 1 ≤ p₀ ^ 2 := by nlinarith
    exact Nat.mul_pos hp2 hn
  have hch_b : ((Nat.choose (b + n - 1) n : ℕ) : ℝ) =
      ∏ i ∈ Finset.range n, (((b : ℝ) + (i : ℝ)) / (i + 1 : ℝ)) := by
    have hsub : b + n - 1 = (b - 1) + n := by omega
    rw [hsub, ← real_prod_eq_natCast_choose (b - 1) n]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hb_cast : ((b - 1 : ℕ) : ℝ) + 1 = (b : ℝ) := by exact_mod_cast (Nat.sub_add_cancel hb1)
    rw [show ((b - 1 : ℕ) : ℝ) + (i + 1 : ℝ) = (((b - 1 : ℕ) : ℝ) + 1) + (i : ℝ) by ring,
      hb_cast]
  have hch_N : ((Nat.choose (Ndeg + n - 1) n : ℕ) : ℝ) =
      ∏ i ∈ Finset.range n, (((Ndeg : ℝ) + (i : ℝ)) / (i + 1 : ℝ)) := by
    have hsub : Ndeg + n - 1 = (Ndeg - 1) + n := by omega
    rw [hsub, ← real_prod_eq_natCast_choose (Ndeg - 1) n]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hN_cast : ((Ndeg - 1 : ℕ) : ℝ) + 1 = (Ndeg : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel hN1)
    rw [show ((Ndeg - 1 : ℕ) : ℝ) + (i + 1 : ℝ) = (((Ndeg - 1 : ℕ) : ℝ) + 1) + (i : ℝ) by ring,
      hN_cast]
  have hb_real : (b : ℝ) = (2 * (p₀ : ℝ) - 1) * (n : ℝ) := by
    have h2p : ((2 * p₀ - 1 : ℕ) : ℝ) = 2 * (p₀ : ℝ) - 1 := by
      have : 1 ≤ 2 * p₀ := by omega
      rw [Nat.cast_sub this]
      push_cast
      ring
    dsimp only [b]
    rw [Nat.cast_mul, h2p]
  have hN_real : (Ndeg : ℝ) = (p₀ : ℝ) ^ 2 * (n : ℝ) := by
    dsimp only [Ndeg]
    push_cast
    ring
  have hfactor : ∀ i ∈ Finset.range n,
      ((p₀ : ℝ) / 2) * (((b : ℝ) + (i : ℝ)) / (i + 1 : ℝ)) ≤
        ((Ndeg : ℝ) + (i : ℝ)) / (i + 1 : ℝ) := by
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    have hi_le : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hin.le
    have hi1_pos : (0 : ℝ) < (i + 1 : ℝ) := by positivity
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right hi1_pos, hb_real, hN_real]
    have hp_nn : (0 : ℝ) ≤ (p₀ : ℝ) := by positivity
    have hi_nn : (0 : ℝ) ≤ (i : ℝ) := by positivity
    nlinarith
  have hprod : (∏ _i ∈ Finset.range n, ((p₀ : ℝ) / 2)) *
        ∏ i ∈ Finset.range n, (((b : ℝ) + (i : ℝ)) / (i + 1 : ℝ)) ≤
      ∏ i ∈ Finset.range n, (((Ndeg : ℝ) + (i : ℝ)) / (i + 1 : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    exact real_prod_le_prod_of_nonneg (Finset.range n) (fun _ _ ↦ by positivity) hfactor
  rwa [Finset.prod_const, Finset.card_range, ← hch_b, ← hch_N] at hprod

private lemma coeff_prod_le_and_eq {F ι : Type*} [CommRing F] (t : Finset ι)
    (P : ι → F[X]) (e : ι → ℕ)
    (hbound : ∀ i ∈ t, ∀ k, e i < k → (P i).coeff k = 0) :
    (∀ k, (∑ i ∈ t, e i) < k → (∏ i ∈ t, P i).coeff k = 0) ∧
      (∏ i ∈ t, P i).coeff (∑ i ∈ t, e i) = ∏ i ∈ t, (P i).coeff (e i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · simp only [Finset.sum_empty] at hk
      simp [Polynomial.coeff_one, Nat.ne_of_gt hk]
    · simp
  | insert i t hi ih =>
    obtain ⟨ih_gt, ih_eq⟩ := ih (fun j hj ↦ hbound j (Finset.mem_insert_of_mem hj))
    let E : ℕ := ∑ j ∈ t, e j
    have hi_gt : ∀ k, e i < k → (P i).coeff k = 0 := hbound i (Finset.mem_insert_self i t)
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [Finset.sum_insert hi] at hk
      rw [Finset.prod_insert hi, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [Finset.mem_antidiagonal] at hab
      by_cases h1 : e i < ab.1
      · rw [hi_gt ab.1 h1, zero_mul]
      · have h2 : E < ab.2 := by omega
        rw [ih_gt ab.2 h2, mul_zero]
    · rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
        Polynomial.coeff_mul, Finset.sum_eq_single (e i, E)]
      · rw [ih_eq]
      · intro ab hab hne
        rw [Finset.mem_antidiagonal] at hab
        have hlt : e i < ab.1 ∨ E < ab.2 := by
          by_contra! hle
          exact hne (Prod.ext (by omega) (by omega))
        rcases hlt with h1 | h2
        · rw [hi_gt ab.1 h1, zero_mul]
        · rw [ih_gt ab.2 h2, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (by dsimp only [E])) hnot

private lemma coeff_pow_linear_le_and_eq {F : Type*} [CommRing F] (a u : F) (m : ℕ) :
    (∀ k, m < k → ((Polynomial.C a + Polynomial.C u * Polynomial.X) ^ m).coeff k = 0) ∧
      ((Polynomial.C a + Polynomial.C u * Polynomial.X) ^ m).coeff m = u ^ m := by
  let p : F[X] := Polynomial.C a + Polynomial.C u * Polynomial.X
  have hp1 : ∀ k, 1 < k → p.coeff k = 0 := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    have hk1 : 1 ≠ k := by omega
    simp [p, Polynomial.coeff_C, Polynomial.coeff_X, hk0, hk1]
  have hpc : p.coeff 1 = u := by
    simp [p]
  have hres := coeff_prod_le_and_eq (Finset.range m) (fun _ ↦ p) (fun _ ↦ 1) (fun _ _ ↦ hp1)
  simpa [Finset.prod_const, Finset.sum_const, smul_eq_mul, hpc] using hres

private lemma coeff_aeval_line_mvHasseDeriv {F : Type*} [CommRing F] {n : ℕ}
    (a u : Fin n → F) (γ j : Fin n → ℕ) :
    let C_line : Fin n → F[X] := fun i ↦ Polynomial.C (a i) + Polynomial.C (u i) * Polynomial.X
    let P : F[X] := MvPolynomial.aeval C_line
      (mvHasseDeriv (R := F) γ (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ j i))
    (∀ k, multiWeight j - multiWeight γ < k → P.coeff k = 0) ∧
      (multiWeight γ ≤ multiWeight j →
        P.coeff (multiWeight j - multiWeight γ) =
          MvPolynomial.eval u
            (mvHasseDeriv (R := F) γ
              (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ j i))) := by
  classical
  intro C_line P
  let mj : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm j
  let dγ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm γ
  have hmon : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ j i) =
      MvPolynomial.monomial mj 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul]
    exact (Finsupp.prod_fintype mj
      (fun i e ↦ (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ e)
      (fun i ↦ pow_zero (MvPolynomial.X i))).symm
  have hhasse : mvHasseDeriv γ (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ j i) =
      MvPolynomial.monomial (mj - dγ) ((dγ.prod fun i k ↦ (mj i).choose k : ℕ) : F) := by
    rw [hmon, mvHasseDeriv_apply, MvPolynomial.hasseDeriv_monomial, mul_one]
  by_cases hle : ∀ i : Fin n, γ i ≤ j i
  · have hchoose_eq : (dγ.prod fun i k ↦ (mj i).choose k : ℕ) =
        ∏ i : Fin n, (j i).choose (γ i) := by
      rw [Finsupp.prod_fintype dγ (fun i k ↦ (mj i).choose k)
        (fun i ↦ Nat.choose_zero_right (mj i))]
      rfl
    have hP_eq : P = Polynomial.C (((∏ i : Fin n, (j i).choose (γ i) : ℕ) : F)) *
        ∏ i : Fin n, C_line i ^ (j i - γ i) := by
      dsimp only [P]
      rw [hhasse, MvPolynomial.aeval_monomial, hchoose_eq]
      congr 1
      exact Finsupp.prod_fintype (mj - dγ) (fun i e ↦ C_line i ^ e) (fun i ↦ pow_zero (C_line i))
    have hwt_sub : ∑ i : Fin n, (j i - γ i) = multiWeight j - multiWeight γ := by
      have hadd : ∑ i : Fin n, (j i - γ i) + ∑ i : Fin n, γ i = ∑ i : Fin n, j i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
      rw [multiWeight_def, multiWeight_def]
      omega
    have hprod := coeff_prod_le_and_eq Finset.univ (fun i ↦ C_line i ^ (j i - γ i))
      (fun i ↦ j i - γ i)
      (fun i _ ↦ (coeff_pow_linear_le_and_eq (a i) (u i) (j i - γ i)).1)
    rw [hwt_sub] at hprod
    refine ⟨fun k hk ↦ ?_, fun _ ↦ ?_⟩
    · rw [hP_eq, Polynomial.coeff_C_mul, hprod.1 k hk, mul_zero]
    · rw [hP_eq, Polynomial.coeff_C_mul, hprod.2]
      have heval : MvPolynomial.eval u
          (mvHasseDeriv (R := F) γ
            (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ j i)) =
          ((∏ i : Fin n, (j i).choose (γ i) : ℕ) : F) * ∏ i : Fin n, u i ^ (j i - γ i) := by
        rw [hhasse, MvPolynomial.eval_monomial, hchoose_eq]
        congr 1
        exact Finsupp.prod_fintype (mj - dγ) (fun i e ↦ u i ^ e) (fun i ↦ pow_zero (u i))
      rw [heval]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact (coeff_pow_linear_le_and_eq (a i) (u i) (j i - γ i)).2
  · push Not at hle
    obtain ⟨i₀, hi₀⟩ := hle
    have hchoose0 : (dγ.prod fun i k ↦ (mj i).choose k) = 0 := by
      rw [Finsupp.prod_fintype dγ (fun i k ↦ (mj i).choose k)
        (fun i ↦ Nat.choose_zero_right (mj i))]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      exact Nat.choose_eq_zero_of_lt hi₀
    have hzero : mvHasseDeriv γ (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ j i) =
        0 := by
      rw [hhasse, hchoose0, Nat.cast_zero, MvPolynomial.monomial_zero]
    refine ⟨fun k _ ↦ ?_, fun _ ↦ ?_⟩
    · simp [P, hzero]
    · simp [P, hzero]

private structure DegIndex (n d : ℕ) where
  val : Fin n → ℕ
  prop : multiWeight val = d

private lemma DegIndex.ext {n d : ℕ} {a b : DegIndex n d} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

private structure HasseRowIndex (M n d : ℕ) where
  val : Fin n → ℕ
  lt_M : multiWeight val < M
  le_d : multiWeight val ≤ d

private lemma HasseRowIndex.ext {M n d : ℕ} {a b : HasseRowIndex M n d} (h : a.val = b.val) :
    a = b := by
  cases a; cases b; congr

private noncomputable instance instFintypeDegIndex (n d : ℕ) : Fintype (DegIndex n d) :=
  Fintype.ofEquiv {j : BoundedMultiIndex n (d + 1) // multiWeight j.1 = d}
    { toFun := fun j ↦ ⟨j.1.1, j.2⟩
      invFun := fun j ↦ ⟨⟨j.val, by rw [j.prop]; exact Nat.lt_succ_self d⟩, j.prop⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private instance instFiniteHasseRowIndex (M n d : ℕ) : Finite (HasseRowIndex M n d) :=
  Finite.of_injective (fun γ : HasseRowIndex M n d ↦ (⟨γ.val, γ.lt_M⟩ : BoundedMultiIndex n M))
    fun _ _ h ↦ HasseRowIndex.ext (congrArg Subtype.val h)

private lemma eval_mvHasseDeriv_C_mul {F : Type*} [CommRing F] {n : ℕ}
    (x : Fin n → F) (γ : Fin n → ℕ) (a : F) (p : MvPolynomial (Fin n) F) :
    MvPolynomial.eval x (mvHasseDeriv γ (MvPolynomial.C a * p)) =
      a * MvPolynomial.eval x (mvHasseDeriv γ p) := by
  rw [← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, LinearMap.map_smul,
    Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]

private noncomputable def lineHasseModMat (p₀ n b D : ℕ) (a u : Fin n → ZMod p₀) :
    Matrix (ZMod p₀ × BoundedMultiIndex n b) (Σ d : Fin (D + 1), DegIndex n d.1) (ZMod p₀) :=
  Matrix.of fun (lam, α) ⟨_, j⟩ ↦
    MvPolynomial.eval (a + lam • u)
      (mvHasseDeriv α.1 (∏ i : Fin n, MvPolynomial.X i ^ j.val i))

private noncomputable def hasseMonomialEvalMat (p₀ n M d : ℕ) (u : Fin n → ZMod p₀) :
    Matrix (HasseRowIndex M n d) (DegIndex n d) (ZMod p₀) :=
  Matrix.of fun γ j ↦
    MvPolynomial.eval u (mvHasseDeriv γ.val (∏ i : Fin n, MvPolynomial.X i ^ j.val i))

private lemma exists_line_hermite_block_coeffs {p₀ n : ℕ} [hp : Fact p₀.Prime] (hn : 1 ≤ n)
    (a u : Fin n → ZMod p₀) :
    let M : ℕ := p₀ * n
    let D : ℕ := p₀ ^ 2 * n - 1
    let b : ℕ := (2 * p₀ - 1) * n
    ∃ C_mat : Matrix (Σ d : Fin (D + 1), HasseRowIndex M n d.1)
        (ZMod p₀ × BoundedMultiIndex n b) (ZMod p₀),
      (∀ (d d' : Fin (D + 1)) (γ : HasseRowIndex M n d.1) (j : DegIndex n d'.1), d' < d →
        (∑ p_idx : ZMod p₀ × BoundedMultiIndex n b,
          C_mat ⟨d, γ⟩ p_idx *
            MvPolynomial.eval (a + p_idx.1 • u)
              (mvHasseDeriv p_idx.2.1 (∏ i : Fin n, MvPolynomial.X i ^ j.val i))) = 0) ∧
      (∀ (d : Fin (D + 1)) (γ : HasseRowIndex M n d.1) (j : DegIndex n d.1),
        (∑ p_idx : ZMod p₀ × BoundedMultiIndex n b,
          C_mat ⟨d, γ⟩ p_idx *
            MvPolynomial.eval (a + p_idx.1 • u)
              (mvHasseDeriv p_idx.2.1 (∏ i : Fin n, MvPolynomial.X i ^ j.val i))) =
          MvPolynomial.eval u
            (mvHasseDeriv γ.val (∏ i : Fin n, MvPolynomial.X i ^ j.val i))) := by
  classical
  intro M D b
  have hp2 : 2 ≤ p₀ := hp.out.two_le
  have hM_lt_b : M < b := by
    have hp_lt : p₀ < 2 * p₀ - 1 := by omega
    dsimp only [M, b]
    exact Nat.mul_lt_mul_of_pos_right hp_lt hn
  have hD_lt : ∀ s : ℕ, s < M → D - s < p₀ * (b - s) := by
    intro s hs
    have hs_b : s ≤ b := hs.le.trans hM_lt_b.le
    have hp2_n : 1 ≤ p₀ ^ 2 * n := Nat.mul_pos (by nlinarith) hn
    have h2p1 : 1 ≤ 2 * p₀ := by omega
    have hs_D : s ≤ D := by
      have hMD : M ≤ D := by
        dsimp only [M, D]
        have : 2 * (p₀ * n) ≤ p₀ ^ 2 * n := by nlinarith
        have : 1 ≤ p₀ * n := Nat.mul_pos (by omega) hn
        omega
      exact hs.le.trans hMD
    dsimp only [b, D] at hs_b hs_D ⊢
    zify [hs_b, hp2_n, h2p1, hs_D]
    have hM_z : (s : ℤ) ≤ (p₀ : ℤ) * (n : ℤ) - 1 := by
      have : s + 1 ≤ p₀ * n := hs
      zify at this
      linarith
    have hp_z : (1 : ℤ) ≤ (p₀ : ℤ) - 1 := by omega
    nlinarith
  let C_line : Fin n → (ZMod p₀)[X] :=
    fun i ↦ Polynomial.C (a i) + Polynomial.C (u i) * Polynomial.X
  have hC_eval : ∀ lam : ZMod p₀, (fun i ↦ (C_line i).eval lam) = a + lam • u := by
    intro lam
    ext i
    simp [C_line]
    ring
  have hcomp_ex : ∀ (lam : ZMod p₀) (w : ℕ),
      ∃ b_comp : LeMultiIndex n w → ZMod p₀, ∀ f : MvPolynomial (Fin n) (ZMod p₀),
        (Polynomial.hasseDeriv w (MvPolynomial.aeval C_line f)).eval lam =
          ∑ δ : LeMultiIndex n w,
            b_comp δ * MvPolynomial.eval (a + lam • u) (mvHasseDeriv δ.1 f) := by
    intro lam w
    obtain ⟨b_comp, hb⟩ := exists_hasseDeriv_comp_coeffs n C_line w lam
    refine ⟨b_comp, fun f ↦ ?_⟩
    rw [hb f, hC_eval lam]
  choose b_comp hb_comp using hcomp_ex
  have hherm_ex : ∀ s : ℕ,
      ∃ t : (Σ lam : ZMod p₀, Fin (b - s)) → (ZMod p₀)[X],
        ∀ P : (ZMod p₀)[X],
          ∑ idx : (Σ lam : ZMod p₀, Fin (b - s)),
            Polynomial.C ((Polynomial.hasseDeriv idx.2.1 P).eval idx.1) * t idx =
            P %ₘ hermiteModulus (id : ZMod p₀ → ZMod p₀) (fun _ ↦ b - s) := by
    intro s
    obtain ⟨t, _, ht_rem, _⟩ :=
      exists_hermite_interp_polys (F := ZMod p₀) Function.injective_id (fun _ : ZMod p₀ ↦ b - s)
    exact ⟨t, ht_rem⟩
  choose t_herm ht_rem using hherm_ex
  let C_mat : Matrix (Σ d : Fin (D + 1), HasseRowIndex M n d.1)
      (ZMod p₀ × BoundedMultiIndex n b) (ZMod p₀) :=
    Matrix.of fun ⟨d, γ⟩ (lam, α) ↦
      let s := multiWeight γ.val
      ∑ w : Fin (b - s), ∑ δ : LeMultiIndex n w.1,
        if δ.1 + γ.val = α.1 then
          (t_herm s ⟨lam, w⟩).coeff (d.1 - s) * b_comp lam w.1 δ *
            ((∏ i : Fin n, (δ.1 i + γ.val i).choose (δ.1 i) : ℕ) : ZMod p₀)
        else 0
  have hsum_eq : ∀ (d d' : Fin (D + 1)) (γ : HasseRowIndex M n d.1) (j : DegIndex n d'.1),
      let s := multiWeight γ.val
      let P : (ZMod p₀)[X] := MvPolynomial.aeval C_line
        (mvHasseDeriv (R := ZMod p₀) γ.val
          (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p₀)) ^ j.val i))
      (∑ p_idx : ZMod p₀ × BoundedMultiIndex n b,
        C_mat ⟨d, γ⟩ p_idx *
          MvPolynomial.eval (a + p_idx.1 • u)
            (mvHasseDeriv p_idx.2.1 (∏ i : Fin n, MvPolynomial.X i ^ j.val i))) =
        P.coeff (d.1 - s) := by
    intro d d' γ j s P
    let m_j : MvPolynomial (Fin n) (ZMod p₀) := ∏ i : Fin n, MvPolynomial.X i ^ j.val i
    have hsM : s < M := γ.lt_M
    have hsb : s < b := hsM.trans hM_lt_b
    have hcollapse : ∀ (lam : ZMod p₀) (w : Fin (b - s)),
        ∑ δ : LeMultiIndex n w.1,
          ∑ α : BoundedMultiIndex n b,
            (if δ.1 + γ.val = α.1 then
              (t_herm s ⟨lam, w⟩).coeff (d.1 - s) * b_comp lam w.1 δ *
                ((∏ i : Fin n, (δ.1 i + γ.val i).choose (δ.1 i) : ℕ) : ZMod p₀)
            else 0) * MvPolynomial.eval (a + lam • u) (mvHasseDeriv α.1 m_j) =
          (t_herm s ⟨lam, w⟩).coeff (d.1 - s) *
            ∑ δ : LeMultiIndex n w.1,
              b_comp lam w.1 δ *
                MvPolynomial.eval (a + lam • u) (mvHasseDeriv δ.1 (mvHasseDeriv γ.val m_j)) := by
      intro lam w
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      have hlt_b : multiWeight (δ.1 + γ.val) < b := by
        have hwt_add : multiWeight (δ.1 + γ.val) = multiWeight δ.1 + multiWeight γ.val := by
          simp only [multiWeight_def, Pi.add_apply, Finset.sum_add_distrib]
        have hw_lt : w.1 < b - s := w.2
        have hδ_le : multiWeight δ.1 ≤ w.1 := δ.2
        change multiWeight (δ.1 + γ.val) < b
        rw [hwt_add]
        change multiWeight δ.1 + s < b
        omega
      let α₀ : BoundedMultiIndex n b := ⟨δ.1 + γ.val, hlt_b⟩
      rw [Finset.sum_eq_single α₀]
      · simp only [α₀, ↓reduceIte]
        have hcomp_mul :
            ((∏ i : Fin n, (δ.1 i + γ.val i).choose (δ.1 i) : ℕ) : ZMod p₀) *
              MvPolynomial.eval (a + lam • u) (mvHasseDeriv (δ.1 + γ.val) m_j) =
            MvPolynomial.eval (a + lam • u) (mvHasseDeriv δ.1 (mvHasseDeriv γ.val m_j)) := by
          let dδ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm δ.1
          let dγ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm γ.val
          have hsymm_add : dδ + dγ = Finsupp.equivFunOnFinite.symm (δ.1 + γ.val) := by
            ext i; rfl
          have hcomp := MvPolynomial.hasseDeriv_comp (R := ZMod p₀) dδ dγ
          have hcomp_app := LinearMap.congr_fun hcomp m_j
          simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp_app
          have hcomp_mv : mvHasseDeriv δ.1 (mvHasseDeriv γ.val m_j) =
              (dδ.prod fun i k ↦ (k + dγ i).choose k) •
                mvHasseDeriv (δ.1 + γ.val) m_j := by
            rw [mvHasseDeriv_apply, mvHasseDeriv_apply, mvHasseDeriv_apply, ← hsymm_add]
            exact hcomp_app
          have hprod_eq : (dδ.prod fun i k ↦ (k + dγ i).choose k) =
              ∏ i : Fin n, (δ.1 i + γ.val i).choose (δ.1 i) := by
            rw [Finsupp.prod_fintype dδ (fun i k ↦ (k + dγ i).choose k)
              (fun i ↦ by rw [zero_add]; exact Nat.choose_zero_right (dγ i))]
            rfl
          rw [hcomp_mv, hprod_eq, map_nsmul, nsmul_eq_mul]
        rw [mul_assoc, mul_assoc, hcomp_mul]
      · intro α _ hne
        have hne_val : δ.1 + γ.val ≠ α.1 := fun heq ↦ hne (Subtype.ext heq.symm)
        simp [hne_val]
      · intro hnot
        exact absurd (Finset.mem_univ α₀) hnot
    calc
      ∑ p_idx : ZMod p₀ × BoundedMultiIndex n b,
          C_mat ⟨d, γ⟩ p_idx *
            MvPolynomial.eval (a + p_idx.1 • u) (mvHasseDeriv p_idx.2.1 m_j)
        = ∑ lam : ZMod p₀, ∑ α : BoundedMultiIndex n b,
            (∑ w : Fin (b - s), ∑ δ : LeMultiIndex n w.1,
              if δ.1 + γ.val = α.1 then
                (t_herm s ⟨lam, w⟩).coeff (d.1 - s) * b_comp lam w.1 δ *
                  ((∏ i : Fin n, (δ.1 i + γ.val i).choose (δ.1 i) : ℕ) : ZMod p₀)
              else 0) * MvPolynomial.eval (a + lam • u) (mvHasseDeriv α.1 m_j) := by
            rw [Fintype.sum_prod_type]
            rfl
      _ = ∑ lam : ZMod p₀, ∑ w : Fin (b - s), ∑ δ : LeMultiIndex n w.1,
            ∑ α : BoundedMultiIndex n b,
              (if δ.1 + γ.val = α.1 then
                (t_herm s ⟨lam, w⟩).coeff (d.1 - s) * b_comp lam w.1 δ *
                  ((∏ i : Fin n, (δ.1 i + γ.val i).choose (δ.1 i) : ℕ) : ZMod p₀)
              else 0) * MvPolynomial.eval (a + lam • u) (mvHasseDeriv α.1 m_j) := by
            refine Finset.sum_congr rfl fun lam _ ↦ ?_
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_comm
      _ = ∑ lam : ZMod p₀, ∑ w : Fin (b - s),
            (t_herm s ⟨lam, w⟩).coeff (d.1 - s) *
              (Polynomial.hasseDeriv w.1 P).eval lam := by
            refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
            rw [hcollapse lam w, ← hb_comp lam w.1 (mvHasseDeriv γ.val m_j)]
      _ = (∑ idx : (Σ lam : ZMod p₀, Fin (b - s)),
            Polynomial.C ((Polynomial.hasseDeriv idx.2.1 P).eval idx.1) * t_herm s idx).coeff
              (d.1 - s) := by
            rw [← Polynomial.lcoeff_apply, map_sum, Fintype.sum_sigma]
            refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
            rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, mul_comm]
      _ = (P %ₘ hermiteModulus (id : ZMod p₀ → ZMod p₀) (fun _ ↦ b - s)).coeff (d.1 - s) := by
            rw [ht_rem s P]
      _ = P.coeff (d.1 - s) := by
            let hm := hermiteModulus (id : ZMod p₀ → ZMod p₀) (fun _ ↦ b - s)
            have hm_monic : hm.Monic := hermiteModulus_monic id (fun _ ↦ b - s)
            have hm_deg : hm.natDegree = p₀ * (b - s) := by
              rw [natDegree_hermiteModulus, Finset.sum_const, Finset.card_univ, ZMod.card,
                smul_eq_mul]
            have hP_bound := (coeff_aeval_line_mvHasseDeriv a u γ.val j.val).1
            have hP_deg : P.degree < hm.degree := by
              rw [Polynomial.degree_eq_natDegree hm_monic.ne_zero]
              by_cases hP0 : P = 0
              · simp [hP0]
              · rw [Polynomial.degree_eq_natDegree hP0]
                refine Nat.cast_lt.mpr ?_
                have hP_nat : P.natDegree ≤ D - s := by
                  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
                  apply hP_bound k
                  have hj_le : multiWeight j.val ≤ D := by
                    have hd' : d'.1 < D + 1 := d'.2
                    have hj' : multiWeight j.val = d'.1 := j.prop
                    omega
                  omega
                exact hP_nat.trans_lt (hm_deg ▸ hD_lt s hsM)
            rw [(Polynomial.modByMonic_eq_self_iff hm_monic).mpr hP_deg]
  refine ⟨C_mat, fun d d' γ j hlt ↦ ?_, fun d γ j ↦ ?_⟩
  · rw [hsum_eq d d' γ j]
    by_cases hγj : multiWeight γ.val ≤ multiWeight j.val
    · have hlt_val : multiWeight j.val < d.1 := by
        rw [j.prop]
        exact hlt
      have hk_gt : multiWeight j.val - multiWeight γ.val < d.1 - multiWeight γ.val := by omega
      exact (coeff_aeval_line_mvHasseDeriv a u γ.val j.val).1 _ hk_gt
    · have hlt_wt : multiWeight j.val < multiWeight γ.val := Nat.lt_of_not_ge hγj
      have hm_deg : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p₀)) ^
          j.val i).totalDegree < multiWeight γ.val := by
        refine (MvPolynomial.totalDegree_finsetProd _ _).trans_lt ?_
        simp only [MvPolynomial.totalDegree_X_pow, ← multiWeight_def]
        exact hlt_wt
      rw [mvHasseDeriv_eq_zero_of_totalDegree_lt hm_deg, map_zero, Polynomial.coeff_zero]
  · rw [hsum_eq d d γ j]
    have hj_le : multiWeight γ.val ≤ multiWeight j.val := by
      rw [j.prop]
      exact γ.le_d
    have hcoeff := (coeff_aeval_line_mvHasseDeriv a u γ.val j.val).2 hj_le
    rwa [j.prop] at hcoeff

private lemma eval_smul_mvHasseDeriv_homogeneous {F : Type*} [CommRing F] {n d : ℕ}
    (lam : F) (u : Fin n → F) (γ j : Fin n → ℕ) (hj : multiWeight j = d) :
    MvPolynomial.eval (lam • u) (mvHasseDeriv γ (∏ i : Fin n, MvPolynomial.X i ^ j i)) =
      lam ^ (d - multiWeight γ) *
        MvPolynomial.eval u (mvHasseDeriv γ (∏ i : Fin n, MvPolynomial.X i ^ j i)) := by
  classical
  let mj : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm j
  let dγ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm γ
  have hmon : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ j i) =
      MvPolynomial.monomial mj 1 := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul]
    exact (Finsupp.prod_fintype mj
      (fun i e ↦ (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ e)
      (fun i ↦ pow_zero (MvPolynomial.X i))).symm
  have hhasse : mvHasseDeriv γ (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ j i) =
      MvPolynomial.monomial (mj - dγ) ((dγ.prod fun i k ↦ (mj i).choose k : ℕ) : F) := by
    rw [hmon, mvHasseDeriv_apply, MvPolynomial.hasseDeriv_monomial, mul_one]
  by_cases hle : ∀ i : Fin n, γ i ≤ j i
  · have hwt_sub : ∑ i : Fin n, (j i - γ i) = d - multiWeight γ := by
      have hadd : ∑ i : Fin n, (j i - γ i) + ∑ i : Fin n, γ i = ∑ i : Fin n, j i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
      rw [← hj, multiWeight_def, multiWeight_def]
      omega
    rw [hhasse, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
    have hp1 : ((mj - dγ).prod fun i e ↦ (lam • u) i ^ e) =
        lam ^ (d - multiWeight γ) * ((mj - dγ).prod fun i e ↦ u i ^ e) := by
      rw [Finsupp.prod_fintype (mj - dγ) (fun i e ↦ (lam • u) i ^ e)
          (fun i ↦ pow_zero ((lam • u) i)),
        Finsupp.prod_fintype (mj - dγ) (fun i e ↦ u i ^ e) (fun i ↦ pow_zero (u i))]
      change (∏ i : Fin n, (lam * u i) ^ (j i - γ i)) =
        lam ^ (d - multiWeight γ) * ∏ i : Fin n, u i ^ (j i - γ i)
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hwt_sub]
    rw [hp1]
    ring
  · push Not at hle
    obtain ⟨i₀, hi₀⟩ := hle
    have hchoose0 : (dγ.prod fun i k ↦ (mj i).choose k) = 0 := by
      rw [Finsupp.prod_fintype dγ (fun i k ↦ (mj i).choose k)
        (fun i ↦ Nat.choose_zero_right (mj i))]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Nat.choose_eq_zero_of_lt hi₀)
    simp [hhasse, hchoose0]

private lemma isUnimodular_of_ne_zero_prime {p₀ n : ℕ} [hp : Fact p₀.Prime]
    {x : Fin n → ZMod p₀} (hx : x ≠ 0) :
    IsUnimodular p₀ n x := by
  have hx_ex : ∃ i : Fin n, x i ≠ 0 := by
    by_contra! hall
    exact hx (funext hall)
  obtain ⟨i, hi⟩ := hx_ex
  rw [isUnimodular_iff_ideal_span_eq_top hp.out.one_le x, Ideal.eq_top_iff_one,
    Ideal.mem_span_range_iff_exists_fun]
  refine ⟨Pi.single i (x i)⁻¹, ?_⟩
  rw [Finset.sum_eq_single i]
  · simp [inv_mul_cancel₀ hi]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi_mem
    exact absurd (Finset.mem_univ i) hi_mem

private lemma rank_hasse_monomial_block_ge {p₀ n M : ℕ} [hp : Fact p₀.Prime] (hn : 1 ≤ n)
    {d : ℕ} (hd : d < M * p₀) :
    Fintype.card (DegIndex n d) ≤
      (concatCols fun d₀ : ProjectiveSpaceZMod p₀ n ↦
        hasseMonomialEvalMat p₀ n M d d₀.rep).rank := by
  classical
  have : NeZero p₀ := ⟨hp.out.ne_zero⟩
  let A_d : ProjectiveSpaceZMod p₀ n → Matrix (HasseRowIndex M n d) (DegIndex n d) (ZMod p₀) :=
    fun d₀ ↦ hasseMonomialEvalMat p₀ n M d d₀.rep
  rw [Matrix.rank_eq_finrank_span_cols]
  have hli : LinearIndependent (ZMod p₀) (concatCols A_d).col := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let f : MvPolynomial (Fin n) (ZMod p₀) :=
      ∑ j : DegIndex n d, MvPolynomial.C (c j) * ∏ i : Fin n, MvPolynomial.X i ^ j.val i
    have eval_mvHasseDeriv_f : ∀ (x : Fin n → ZMod p₀) (γ : Fin n → ℕ),
        MvPolynomial.eval x (mvHasseDeriv γ f) =
          ∑ j : DegIndex n d,
            c j * MvPolynomial.eval x (mvHasseDeriv γ (∏ i : Fin n, MvPolynomial.X i ^ j.val i)) :=
      fun x γ ↦ by simp only [f, map_sum, eval_mvHasseDeriv_C_mul]
    have hcol_eq : ∀ (d₀ : ProjectiveSpaceZMod p₀ n) (γ : HasseRowIndex M n d),
        MvPolynomial.eval d₀.rep (mvHasseDeriv γ.val f) = 0 := by
      intro d₀ γ
      have hentry := congrFun hc (d₀, γ)
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul,
        Pi.zero_apply, concatCols_apply, A_d, hasseMonomialEvalMat, Matrix.of_apply] at hentry
      rwa [eval_mvHasseDeriv_f]
    have hdeg_le : f.totalDegree ≤ d := by
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      simp only [MvPolynomial.totalDegree_X_pow, ← multiWeight_def, j.prop, le_refl]
    have hdeg_f : f.totalDegree < M * Fintype.card (ZMod p₀) := by
      rw [ZMod.card]
      omega
    have hvan : ∀ (x : Fin n → ZMod p₀) (γ : Fin n → ℕ), multiWeight γ < M →
        MvPolynomial.eval x (mvHasseDeriv γ f) = 0 := by
      intro x γ hγM
      by_cases hγd : multiWeight γ ≤ d
      · let γ' : HasseRowIndex M n d := ⟨γ, hγM, hγd⟩
        by_cases hx0 : x = 0
        · subst hx0
          by_cases heq : multiWeight γ = d
          · obtain ⟨d₀⟩ := ProjectiveSpaceZMod.nonempty_of_pos hp.out.pos hn
            have hconst : MvPolynomial.eval (0 : Fin n → ZMod p₀) (mvHasseDeriv γ f) =
                MvPolynomial.eval d₀.rep (mvHasseDeriv γ f) := by
              rw [eval_mvHasseDeriv_f, eval_mvHasseDeriv_f]
              refine Finset.sum_congr rfl fun j _ ↦ congrArg (c j * ·) ?_
              have hj_eq : multiWeight j.val = multiWeight γ := j.prop.trans heq.symm
              by_cases hjγ : ∀ i : Fin n, γ i ≤ j.val i
              · have hj_le : j.val = γ := by
                  ext i
                  have hdiff : ∑ k : Fin n, (j.val k - γ k) = 0 := by
                    have hsum : multiWeight j.val = multiWeight γ := hj_eq
                    rw [multiWeight_def, multiWeight_def] at hsum
                    have hadd : ∑ k : Fin n, (j.val k - γ k) + ∑ k : Fin n, γ k =
                        ∑ k : Fin n, j.val k := by
                      rw [← Finset.sum_add_distrib]
                      exact Finset.sum_congr rfl fun k _ ↦ Nat.sub_add_cancel (hjγ k)
                    omega
                  have h0 : j.val i - γ i = 0 :=
                    (Finset.sum_eq_zero_iff.mp hdiff) i (Finset.mem_univ i)
                  exact le_antisymm (Nat.sub_eq_zero_iff_le.mp h0) (hjγ i)
                subst hj_le
                let dj := Finsupp.equivFunOnFinite.symm j.val
                have hmon : (∏ i : Fin n,
                    (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p₀)) ^ j.val i) =
                    MvPolynomial.monomial dj 1 := by
                  rw [MvPolynomial.monomial_eq, map_one, one_mul]
                  exact (Finsupp.prod_fintype dj
                    (fun i e ↦ (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p₀)) ^ e)
                    (fun i ↦ pow_zero (MvPolynomial.X i))).symm
                have hsub : dj - Finsupp.equivFunOnFinite.symm j.val = 0 := tsub_self dj
                rw [hmon, mvHasseDeriv_apply, MvPolynomial.hasseDeriv_monomial, hsub,
                  mul_one, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
                simp
              · push Not at hjγ
                obtain ⟨i₀, hi₀⟩ := hjγ
                let mj := Finsupp.equivFunOnFinite.symm j.val
                let dγ := Finsupp.equivFunOnFinite.symm γ
                have hmon : (∏ i : Fin n,
                    (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p₀)) ^ j.val i) =
                    MvPolynomial.monomial mj 1 := by
                  rw [MvPolynomial.monomial_eq, map_one, one_mul]
                  exact (Finsupp.prod_fintype mj
                    (fun i e ↦ (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p₀)) ^ e)
                    (fun i ↦ pow_zero (MvPolynomial.X i))).symm
                have hchoose0 : (dγ.prod fun i k ↦ (mj i).choose k) = 0 := by
                  rw [Finsupp.prod_fintype dγ (fun i k ↦ (mj i).choose k)
                    (fun i ↦ Nat.choose_zero_right (mj i))]
                  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Nat.choose_eq_zero_of_lt hi₀)
                rw [hmon, mvHasseDeriv_apply, MvPolynomial.hasseDeriv_monomial, hchoose0,
                  Nat.cast_zero, zero_mul, MvPolynomial.monomial_zero, map_zero, map_zero]
            rw [hconst]
            exact hcol_eq d₀ γ'
          · have hlt : multiWeight γ < d := Nat.lt_of_le_of_ne hγd heq
            rw [eval_mvHasseDeriv_f]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hzero_term : MvPolynomial.eval (0 : Fin n → ZMod p₀)
                (mvHasseDeriv γ (∏ i : Fin n, MvPolynomial.X i ^ j.val i)) = 0 := by
              let mj := Finsupp.equivFunOnFinite.symm j.val
              let dγ := Finsupp.equivFunOnFinite.symm γ
              have hmon : (∏ i : Fin n,
                  (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p₀)) ^ j.val i) =
                  MvPolynomial.monomial mj 1 := by
                rw [MvPolynomial.monomial_eq, map_one, one_mul]
                exact (Finsupp.prod_fintype mj
                  (fun i e ↦ (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p₀)) ^ e)
                  (fun i ↦ pow_zero (MvPolynomial.X i))).symm
              rw [hmon, mvHasseDeriv_apply, MvPolynomial.hasseDeriv_monomial, mul_one,
                MvPolynomial.eval_monomial]
              by_cases hjγ : ∀ i : Fin n, γ i ≤ j.val i
              · have hex_lt : ∃ i₀ : Fin n, γ i₀ < j.val i₀ := by
                  by_contra! hall
                  have hle_wt : multiWeight j.val ≤ multiWeight γ := by
                    rw [multiWeight_def, multiWeight_def]
                    exact Finset.sum_le_sum fun i _ ↦ hall i
                  have hj_eq := j.prop
                  omega
                obtain ⟨i₀, hi₀⟩ := hex_lt
                have hprod0 : ((mj - dγ).prod fun i e ↦ (0 : Fin n → ZMod p₀) i ^ e) = 0 := by
                  rw [Finsupp.prod_fintype (mj - dγ)
                    (fun i e ↦ (0 : Fin n → ZMod p₀) i ^ e) (fun i ↦ pow_zero _)]
                  exact Finset.prod_eq_zero (Finset.mem_univ i₀)
                    (zero_pow (by change j.val i₀ - γ i₀ ≠ 0; omega))
                rw [hprod0, mul_zero]
              · push Not at hjγ
                obtain ⟨i₀, hi₀⟩ := hjγ
                have hchoose0 : (dγ.prod fun i k ↦ (mj i).choose k) = 0 := by
                  rw [Finsupp.prod_fintype dγ (fun i k ↦ (mj i).choose k)
                    (fun i ↦ Nat.choose_zero_right (mj i))]
                  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Nat.choose_eq_zero_of_lt hi₀)
                rw [hchoose0, Nat.cast_zero, zero_mul]
            rw [hzero_term, mul_zero]
        · have hx_uni := isUnimodular_of_ne_zero_prime hx0
          let d₀ := ProjectiveSpaceZMod.mk x hx_uni
          obtain ⟨lam, hlam⟩ := ProjectiveSpaceZMod.exists_units_smul_rep hx_uni rfl
          have hsmul : lam • d₀.rep = (lam : ZMod p₀) • d₀.rep := by ext i; rfl
          rw [← hlam, hsmul, eval_mvHasseDeriv_f]
          have hhom : ∀ j : DegIndex n d,
              MvPolynomial.eval ((lam : ZMod p₀) • d₀.rep)
                (mvHasseDeriv γ (∏ i : Fin n, MvPolynomial.X i ^ j.val i)) =
                (lam : ZMod p₀) ^ (d - multiWeight γ) *
                  MvPolynomial.eval d₀.rep
                    (mvHasseDeriv γ (∏ i : Fin n, MvPolynomial.X i ^ j.val i)) :=
            fun j ↦ eval_smul_mvHasseDeriv_homogeneous (lam : ZMod p₀) d₀.rep γ j.val j.prop
          simp_rw [hhom]
          have hfactor : ∑ j : DegIndex n d, c j * ((lam : ZMod p₀) ^ (d - multiWeight γ) *
              MvPolynomial.eval d₀.rep
                (mvHasseDeriv γ (∏ i : Fin n, MvPolynomial.X i ^ j.val i))) =
              (lam : ZMod p₀) ^ (d - multiWeight γ) *
                MvPolynomial.eval d₀.rep (mvHasseDeriv γ f) := by
            rw [eval_mvHasseDeriv_f, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hfactor, hcol_eq d₀ γ', mul_zero]
      · have hlt : f.totalDegree < multiWeight γ := by omega
        rw [mvHasseDeriv_eq_zero_of_totalDegree_lt hlt, map_zero]
    have hf_zero : f = 0 := mvHasseDeriv_eval_eq_zero_imp_eq_zero hdeg_f hvan
    intro j₀
    have hcoeff0 : f.coeff (Finsupp.equivFunOnFinite.symm j₀.val) = 0 := by
      rw [hf_zero]
      rfl
    have hsum_coeff :
        (∑ j : DegIndex n d, MvPolynomial.C (c j) *
            ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p₀)) ^ j.val i).coeff
          (Finsupp.equivFunOnFinite.symm j₀.val) = c j₀ := by
      rw [← MvPolynomial.lcoeff_apply, map_sum, Finset.sum_eq_single j₀]
      · have hmon : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p₀)) ^
            j₀.val i) = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm j₀.val) 1 := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul]
          exact (Finsupp.prod_fintype (Finsupp.equivFunOnFinite.symm j₀.val)
            (fun i e ↦ (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p₀)) ^ e)
            (fun i ↦ pow_zero (MvPolynomial.X i))).symm
        simp [hmon]
      · intro j _ hne
        have hmon : (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p₀)) ^
            j.val i) = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm j.val) 1 := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul]
          exact (Finsupp.prod_fintype (Finsupp.equivFunOnFinite.symm j.val)
            (fun i e ↦ (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod p₀)) ^ e)
            (fun i ↦ pow_zero (MvPolynomial.X i))).symm
        have hne_val : j.val ≠ j₀.val := fun heq ↦ hne (DegIndex.ext heq)
        simp [hmon, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, hne_val]
      · intro hnot
        exact absurd (Finset.mem_univ j₀) hnot
    exact hsum_coeff.symm.trans hcoeff0
  rw [finrank_span_eq_card hli]

private lemma rank_upper_crt_line_block {p₀ N₁ n b D : ℕ} [Fact p₀.Prime] [NeZero p₀] [NeZero N₁]
    (hb : 1 ≤ b) (hcop : Nat.Coprime p₀ N₁)
    {S : Finset (Fin n → ZMod (p₀ * N₁))}
    (a₀ : ProjectiveSpaceZMod p₀ n → ProjectiveSpaceZMod N₁ n → (Fin n → ZMod p₀))
    (a₁ : ProjectiveSpaceZMod p₀ n → ProjectiveSpaceZMod N₁ n → (Fin n → ZMod N₁))
    (hS_sub : ∀ (d₀ : ProjectiveSpaceZMod p₀ n) (d₁ : ProjectiveSpaceZMod N₁ n),
      (projectiveLine (a₀ d₀ d₁) d₀ ×ˢ projectiveLine (a₁ d₀ d₁) d₁).image
        (crtVecEquiv hcop n).symm ⊆ S) :
    (concatCols fun p : ProjectiveSpaceZMod p₀ n × ProjectiveSpaceZMod N₁ n ↦
      lineHasseModMat p₀ n b D (a₀ p.1 p.2) p.1.rep ⊗ₖ
        ((linePointIndicatorMat (a₁ p.1 p.2) p.2.rep).map (Nat.cast : ℕ → ZMod p₀))).rank ≤
      S.card * Nat.choose (b + n - 1) n := by
  classical
  let crt := crtVecEquiv hcop n
  let fam : ProjectiveSpaceZMod p₀ n × ProjectiveSpaceZMod N₁ n →
      Matrix ((ZMod p₀ × BoundedMultiIndex n b) × ZMod N₁)
        ((Σ d : Fin (D + 1), DegIndex n d.1) × (Fin n → ZMod N₁)) (ZMod p₀) :=
    fun p ↦ lineHasseModMat p₀ n b D (a₀ p.1 p.2) p.1.rep ⊗ₖ
      ((linePointIndicatorMat (a₁ p.1 p.2) p.2.rep).map (Nat.cast : ℕ → ZMod p₀))
  let φ : S × BoundedMultiIndex n b →
      (((Σ d : Fin (D + 1), DegIndex n d.1) × (Fin n → ZMod N₁)) → ZMod p₀) :=
    fun (s, α) (col, y) ↦
      if y = (crt s.1).2 then
        MvPolynomial.eval (crt s.1).1
          (mvHasseDeriv α.1 (∏ i : Fin n, MvPolynomial.X i ^ col.2.val i))
      else 0
  have hrows : ∀ i : (ProjectiveSpaceZMod p₀ n × ProjectiveSpaceZMod N₁ n) ×
      ((ZMod p₀ × BoundedMultiIndex n b) × ZMod N₁),
      (concatCols fam).row i = 0 ∨ ∃ t : S × BoundedMultiIndex n b,
        (concatCols fam).row i = φ t := by
    rintro ⟨⟨d₀, d₁⟩, ⟨⟨lam₀, α⟩, lam₁⟩⟩
    right
    let x₀ : Fin n → ZMod p₀ := a₀ d₀ d₁ + lam₀ • d₀.rep
    let y₁ : Fin n → ZMod N₁ := a₁ d₀ d₁ + lam₁ • d₁.rep
    have hx₀ : x₀ ∈ projectiveLine (a₀ d₀ d₁) d₀ := by
      rw [projectiveLine_def, mem_affineLine_iff]
      exact ⟨lam₀, rfl⟩
    have hy₁ : y₁ ∈ projectiveLine (a₁ d₀ d₁) d₁ := by
      rw [projectiveLine_def, mem_affineLine_iff]
      exact ⟨lam₁, rfl⟩
    let s₀ : Fin n → ZMod (p₀ * N₁) := crt.symm (x₀, y₁)
    have hs₀ : s₀ ∈ S := hS_sub d₀ d₁ (mem_image_of_mem _ (mem_product.mpr ⟨hx₀, hy₁⟩))
    have hcrt : crt s₀ = (x₀, y₁) := crt.apply_symm_apply (x₀, y₁)
    refine ⟨(⟨s₀, hs₀⟩, α), ?_⟩
    ext ⟨⟨d, j⟩, y⟩
    simp only [Matrix.row_apply, concatCols_apply, fam, Matrix.kroneckerMap_apply,
      lineHasseModMat, Matrix.of_apply, Matrix.map_apply, linePointIndicatorMat_apply, φ]
    rw [congrArg Prod.fst hcrt, congrArg Prod.snd hcrt]
    by_cases hy : y = y₁
    · simp [hy, x₀, y₁]
    · simp [hy, y₁]
  refine (rank_le_card_of_rows_in_range (concatCols fam) φ hrows).trans ?_
  rw [Fintype.card_prod, Fintype.card_coe, card_boundedMultiIndex n b hb]

/-- Square-free inductive Kakeya lower bound: if $p_0$ is prime, $\gcd(p_0, N_1) = 1$, $n \ge 1$,
and every Kakeya set in $(\mathbb{Z}/N_1\mathbb{Z})^n$ has cardinality at least $R_1$, then every
Kakeya set $S \subseteq (\mathbb{Z}/(p_0 N_1)\mathbb{Z})^n$ satisfies
$|S| \ge (p_0 / 2)^n R_1$. -/
theorem card_isKakeya_squarefree_step {p₀ N₁ n : ℕ} [hp : Fact p₀.Prime] [NeZero N₁]
    (hn : 1 ≤ n) (hcop : Nat.Coprime p₀ N₁)
    {S : Finset (Fin n → ZMod (p₀ * N₁))} (hS : IsKakeya (p₀ * N₁) n S)
    {R₁ : ℝ} (hR₁ : ∀ T₁ : Finset (Fin n → ZMod N₁), IsKakeya N₁ n T₁ → R₁ ≤ (T₁.card : ℝ)) :
    ((p₀ : ℝ) / 2) ^ n * R₁ ≤ (S.card : ℝ) := by
  classical
  by_cases hR₁_nn : 0 ≤ R₁
  · have : NeZero p₀ := ⟨hp.out.ne_zero⟩
    let M : ℕ := p₀ * n
    let D : ℕ := p₀ ^ 2 * n - 1
    let b : ℕ := (2 * p₀ - 1) * n
    have hp2 : 2 ≤ p₀ := hp.out.two_le
    have hb1 : 1 ≤ b := Nat.mul_pos (by omega) hn
    have hD1 : 1 ≤ D + 1 := Nat.succ_pos D
    have hD_succ : D + 1 = p₀ ^ 2 * n := by
      have : 1 ≤ p₀ ^ 2 * n := Nat.mul_pos (by nlinarith) hn
      dsimp only [D]
      omega
    let k₁Equiv : (Σ d : Fin (D + 1), DegIndex n d.1) ≃ BoundedMultiIndex n (D + 1) :=
      { toFun := fun ⟨d, j⟩ ↦ ⟨j.val, by rw [j.prop]; exact d.2⟩
        invFun := fun α ↦ ⟨⟨multiWeight α.1, α.2⟩, ⟨α.1, rfl⟩⟩
        left_inv := fun ⟨⟨d, hd⟩, ⟨j, hj⟩⟩ ↦ by
          dsimp only
          have hdj : multiWeight j = d := hj
          subst hdj
          rfl
        right_inv := fun ⟨α, hα⟩ ↦ rfl }
    obtain ⟨a₀, a₁, hS_sub, hKak₁⟩ := exists_crt_kakeya_lines hcop hS
    let U₀ : ProjectiveSpaceZMod p₀ n → ProjectiveSpaceZMod N₁ n →
        Matrix (ZMod p₀ × BoundedMultiIndex n b) (Σ d : Fin (D + 1), DegIndex n d.1) (ZMod p₀) :=
      fun d₀ d₁ ↦ lineHasseModMat p₀ n b D (a₀ d₀ d₁) d₀.rep
    let B : ProjectiveSpaceZMod p₀ n → ProjectiveSpaceZMod N₁ n →
        Matrix (ZMod N₁) (Fin n → ZMod N₁) (ZMod p₀) :=
      fun d₀ d₁ ↦ (linePointIndicatorMat (a₁ d₀ d₁) d₁.rep).map (Nat.cast : ℕ → ZMod p₀)
    let A : ∀ d : Fin (D + 1),
        ProjectiveSpaceZMod p₀ n → Matrix (HasseRowIndex M n d.1) (DegIndex n d.1) (ZMod p₀) :=
      fun d d₀ ↦ hasseMonomialEvalMat p₀ n M d.1 d₀.rep
    have hC_ex : ∀ (d₀ : ProjectiveSpaceZMod p₀ n) (d₁ : ProjectiveSpaceZMod N₁ n),
        ∃ C_mat : Matrix (Σ d : Fin (D + 1), HasseRowIndex M n d.1)
          (ZMod p₀ × BoundedMultiIndex n b) (ZMod p₀),
          (∀ (d d' : Fin (D + 1)) (γ : HasseRowIndex M n d.1) (j : DegIndex n d'.1), d' < d →
            (C_mat * U₀ d₀ d₁) ⟨d, γ⟩ ⟨d', j⟩ = 0) ∧
          (∀ (d : Fin (D + 1)) (γ : HasseRowIndex M n d.1) (j : DegIndex n d.1),
            (C_mat * U₀ d₀ d₁) ⟨d, γ⟩ ⟨d, j⟩ = A d d₀ γ j) := by
      intro d₀ d₁
      obtain ⟨C_mat, hzero, hdiag⟩ :=
        exists_line_hermite_block_coeffs hn (a₀ d₀ d₁) d₀.rep
      refine ⟨C_mat, fun d d' γ j hlt ↦ ?_, fun d γ j ↦ ?_⟩
      · simpa [Matrix.mul_apply, U₀, lineHasseModMat] using hzero d d' γ j hlt
      · simpa [Matrix.mul_apply, U₀, lineHasseModMat, A, hasseMonomialEvalMat] using hdiag d γ j
    choose C_block hC_zero hC_diag using hC_ex
    let H_mat : ProjectiveSpaceZMod p₀ n × ProjectiveSpaceZMod N₁ n →
        Matrix ((Σ d : Fin (D + 1), HasseRowIndex M n d.1) × ZMod N₁)
          ((ZMod p₀ × BoundedMultiIndex n b) × ZMod N₁) (ZMod p₀) :=
      fun p ↦ C_block p.1 p.2 ⊗ₖ (1 : Matrix (ZMod N₁) (ZMod N₁) (ZMod p₀))
    let UB_mat : ProjectiveSpaceZMod p₀ n × ProjectiveSpaceZMod N₁ n →
        Matrix ((ZMod p₀ × BoundedMultiIndex n b) × ZMod N₁)
          ((Σ d : Fin (D + 1), DegIndex n d.1) × (Fin n → ZMod N₁)) (ZMod p₀) :=
      fun p ↦ U₀ p.1 p.2 ⊗ₖ B p.1 p.2
    let M_mat : ProjectiveSpaceZMod p₀ n × ProjectiveSpaceZMod N₁ n →
        Matrix ((Σ d : Fin (D + 1), HasseRowIndex M n d.1) × ZMod N₁)
          ((Σ d : Fin (D + 1), DegIndex n d.1) × (Fin n → ZMod N₁)) (ZMod p₀) :=
      fun p ↦ H_mat p * UB_mat p
    let rks : Finset ℕ := Finset.univ.image fun d₀ : ProjectiveSpaceZMod p₀ n ↦
      (concatCols (B d₀)).rank
    have hne : (Finset.univ : Finset (ProjectiveSpaceZMod p₀ n)).Nonempty := by
      obtain ⟨d⟩ := ProjectiveSpaceZMod.nonempty_of_pos hp.out.pos hn
      exact ⟨d, Finset.mem_univ d⟩
    let r₂ : ℕ := rks.min' (Finset.image_nonempty.mpr hne)
    have hr₂_le : ∀ d₀ : ProjectiveSpaceZMod p₀ n, r₂ ≤ (concatCols (B d₀)).rank :=
      fun d₀ ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ d₀))
    obtain ⟨d₀_min, _, hd₀_min⟩ :=
      Finset.mem_image.mp (rks.min'_mem (Finset.image_nonempty.mpr hne))
    have hR₁_le : R₁ ≤ (r₂ : ℝ) := by
      have hkak := hKak₁ d₀_min
      have hrk := claim_general_indicator_rank_eq (F := ZMod p₀) (a₁ d₀_min)
      have hle := hR₁ _ hkak
      have hcard_eq : r₂ =
          (Finset.univ.biUnion fun d₁ ↦ projectiveLine (a₁ d₀_min d₁) d₁).card := by
        change (concatCols (B d₀_min)).rank = r₂ at hd₀_min
        rw [← hd₀_min, ← hrk]
      rwa [← hcard_eq] at hle
    have hM_eq : ∀ d₀ d₁, M_mat (d₀, d₁) = (C_block d₀ d₁ * U₀ d₀ d₁) ⊗ₖ B d₀ d₁ := by
      intro d₀ d₁
      dsimp only [M_mat, H_mat, UB_mat]
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hM_zero : ∀ (d₀ : ProjectiveSpaceZMod p₀ n) (d₁ : ProjectiveSpaceZMod N₁ n)
        (d d' : Fin (D + 1)), d' < d →
        ∀ (γ : HasseRowIndex M n d.1) (u : ZMod N₁) (j : DegIndex n d'.1) (v : Fin n → ZMod N₁),
          M_mat (d₀, d₁) (⟨d, γ⟩, u) (⟨d', j⟩, v) = 0 := by
      intro d₀ d₁ d d' hlt γ u j v
      rw [hM_eq d₀ d₁, Matrix.kroneckerMap_apply, hC_zero d₀ d₁ d d' γ j hlt, zero_mul]
    have hM_diag : ∀ (d₀ : ProjectiveSpaceZMod p₀ n) (d₁ : ProjectiveSpaceZMod N₁ n)
        (d : Fin (D + 1)) (γ : HasseRowIndex M n d.1) (u : ZMod N₁)
        (j : DegIndex n d.1) (v : Fin n → ZMod N₁),
        M_mat (d₀, d₁) (⟨d, γ⟩, u) (⟨d, j⟩, v) = A d d₀ γ j * B d₀ d₁ u v := by
      intro d₀ d₁ d γ u j v
      rw [hM_eq d₀ d₁, Matrix.kroneckerMap_apply, hC_diag d₀ d₁ d γ j]
    have htri := crank_blockTriangular_kronecker_field M_mat A B r₂ hM_zero hM_diag hr₂_le
    have hA_rank : ∀ d : Fin (D + 1), Fintype.card (DegIndex n d.1) ≤ (concatCols (A d)).rank := by
      intro d
      have hd_lt : d.1 < M * p₀ := by
        have hd' : d.1 < p₀ ^ 2 * n := hD_succ ▸ d.2
        have hMp : M * p₀ = p₀ ^ 2 * n := by dsimp only [M]; ring
        omega
      exact rank_hasse_monomial_block_ge hn hd_lt
    have hsum_ranks : Nat.choose (p₀ ^ 2 * n + n - 1) n ≤
        ∑ d : Fin (D + 1), (concatCols (A d)).rank := by
      have hcard_sum : ∑ d : Fin (D + 1), Fintype.card (DegIndex n d.1) =
          Nat.choose (p₀ ^ 2 * n + n - 1) n := by
        rw [← Fintype.card_sigma, Fintype.card_congr k₁Equiv,
          card_boundedMultiIndex n (D + 1) hD1, hD_succ]
      rw [← hcard_sum]
      exact Finset.sum_le_sum fun d _ ↦ hA_rank d
    have hupper : (concatCols UB_mat).rank ≤ S.card * Nat.choose (b + n - 1) n :=
      rank_upper_crt_line_block hb1 hcop a₀ a₁ hS_sub
    have hmul_le_rank : (concatCols M_mat).rank ≤ (concatCols UB_mat).rank :=
      rank_concatCols_left_mul_le H_mat UB_mat
    have hnat : Nat.choose (p₀ ^ 2 * n + n - 1) n * r₂ ≤ S.card * Nat.choose (b + n - 1) n :=
      (Nat.mul_le_mul_right r₂ hsum_ranks).trans (htri.trans (hmul_le_rank.trans hupper))
    have hreal : ((Nat.choose (p₀ ^ 2 * n + n - 1) n : ℕ) : ℝ) * R₁ ≤
        (S.card : ℝ) * ((Nat.choose (b + n - 1) n : ℕ) : ℝ) := by
      have hcast : ((Nat.choose (p₀ ^ 2 * n + n - 1) n : ℕ) : ℝ) * (r₂ : ℝ) ≤
          (S.card : ℝ) * ((Nat.choose (b + n - 1) n : ℕ) : ℝ) := by
        exact_mod_cast hnat
      exact (mul_le_mul_of_nonneg_left hR₁_le (by positivity)).trans hcast
    have hratio := choose_squarefree_ratio_le hp2 hn
    have hch_pos : (0 : ℝ) < ((Nat.choose (b + n - 1) n : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : n ≤ b + n - 1)
    have hcombine : (((p₀ : ℝ) / 2) ^ n * R₁) * ((Nat.choose (b + n - 1) n : ℕ) : ℝ) ≤
        (S.card : ℝ) * ((Nat.choose (b + n - 1) n : ℕ) : ℝ) := by
      calc
        (((p₀ : ℝ) / 2) ^ n * R₁) * ((Nat.choose (b + n - 1) n : ℕ) : ℝ)
          = ((p₀ : ℝ) / 2) ^ n * ((Nat.choose (b + n - 1) n : ℕ) : ℝ) * R₁ := by ring
        _ ≤ ((Nat.choose (p₀ ^ 2 * n + n - 1) n : ℕ) : ℝ) * R₁ :=
              mul_le_mul_of_nonneg_right hratio hR₁_nn
        _ ≤ (S.card : ℝ) * ((Nat.choose (b + n - 1) n : ℕ) : ℝ) := hreal
    exact le_of_mul_le_mul_right hcombine hch_pos
  · calc
      ((p₀ : ℝ) / 2) ^ n * R₁ ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hR₁_nn)
      _ ≤ (S.card : ℝ) := by positivity

/-- Prime-modulus Kakeya lower bound: for any prime $p$ and $n \ge 1$, every Kakeya set
$S \subseteq (\mathbb{Z}/p\mathbb{Z})^n$ satisfies $|S| \ge (p / 2)^n$. -/
theorem card_isKakeya_prime_ge {p n : ℕ} (hp : p.Prime) [NeZero p] (hn : 1 ≤ n)
    {S : Finset (Fin n → ZMod p)} (hS : IsKakeya p n S) :
    ((p : ℝ) / 2) ^ n ≤ (S.card : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨S', hS', hcard⟩ := isKakeya_eq_mod (mul_one p) hS
  have hR₁ : ∀ T₁ : Finset (Fin n → ZMod 1), IsKakeya 1 n T₁ → (1 : ℝ) ≤ (T₁.card : ℝ) := by
    intro T₁ hT₁
    obtain ⟨d⟩ := ProjectiveSpaceZMod.nonempty_of_pos (le_refl 1) hn
    rw [isKakeya_iff] at hT₁
    obtain ⟨a, ha⟩ := hT₁ d
    have hc : 1 ≤ T₁.card := by
      have := Finset.card_le_card ha
      rwa [card_projectiveLine a d] at this
    exact_mod_cast hc
  have hstep := card_isKakeya_squarefree_step (p₀ := p) (N₁ := 1) hn (Nat.coprime_one_right p)
    hS' hR₁
  simpa [hcard] using hstep

end SquarefreeStep

section SquarefreeMain

private lemma ordProj_ordCompl_split_squarefree {N p₀ : ℕ} (hN : 1 ≤ N) (hsq : Squarefree N)
    (hp₀ : p₀ ∈ N.primeFactors) :
    let N₁ := ordCompl[p₀] N
    p₀.Prime ∧ 1 ≤ N₁ ∧ Nat.Coprime p₀ N₁ ∧ p₀ * N₁ = N ∧ Squarefree N₁ ∧
      N₁.primeFactors = N.primeFactors.erase p₀ := by
  have hp : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀
  have hN0 : N ≠ 0 := by omega
  have hdvd : p₀ ∣ N := Nat.dvd_of_mem_primeFactors hp₀
  have hfac_ge : 1 ≤ N.factorization p₀ := hp.factorization_pos_of_dvd hN0 hdvd
  have hfac_le : N.factorization p₀ ≤ 1 :=
    (Nat.squarefree_iff_factorization_le_one hN0).mp hsq p₀
  have hk1 : N.factorization p₀ = 1 := le_antisymm hfac_le hfac_ge
  let N₁ := ordCompl[p₀] N
  have hN₁_pos : 1 ≤ N₁ := Nat.ordCompl_pos p₀ hN0
  have hcop : Nat.Coprime p₀ N₁ := Nat.coprime_ordCompl hp hN0
  have hsplit : p₀ * N₁ = N := by
    have h : p₀ ^ N.factorization p₀ * N₁ = N := Nat.ordProj_mul_ordCompl_eq_self N p₀
    rwa [hk1, pow_one] at h
  have hsq₁ : Squarefree N₁ := hsq.squarefree_of_dvd (Nat.ordCompl_dvd N p₀)
  have hpf_eq : N₁.primeFactors = N.primeFactors.erase p₀ := by
    ext p
    simp only [Nat.mem_primeFactors, mem_erase, ne_eq]
    constructor
    · rintro ⟨hpp, hpdvd, _⟩
      have hne : p ≠ p₀ := by
        intro heq
        subst heq
        exact Nat.not_dvd_ordCompl hp hN0 hpdvd
      exact ⟨hne, hpp, hpdvd.trans (Nat.ordCompl_dvd N p₀), hN0⟩
    · rintro ⟨hne, hpp, hpdvd, _⟩
      refine ⟨hpp, ?_, by omega⟩
      rw [← hsplit] at hpdvd
      exact (hpp.coprime_iff_not_dvd.mpr fun h ↦
        hne ((Nat.prime_dvd_prime_iff_eq hpp hp).mp h)).dvd_of_dvd_mul_left hpdvd
  exact ⟨hp, hN₁_pos, hcop, hsplit, hsq₁, hpf_eq⟩

/-- Square-free Kakeya lower bound (prime-factor form): for any square-free integer $N \ge 1$ and
$n \ge 1$, every Kakeya set $S \subseteq (\mathbb{Z}/N\mathbb{Z})^n$ satisfies
$|S| \ge 2^{-\omega(N) n} N^n$. -/
theorem card_isKakeya_squarefree_primeFactors_ge {n N : ℕ} (hn : 1 ≤ n) [NeZero N]
    (hsq : Squarefree N) {S : Finset (Fin n → ZMod N)} (hS : IsKakeya N n S) :
    (2 : ℝ) ^ (-((N.primeFactors.card * n : ℕ) : ℝ)) * (N : ℝ) ^ n ≤ (S.card : ℝ) := by
  suffices hgen : ∀ (r M : ℕ) [NeZero M], M.primeFactors.card ≤ r → Squarefree M →
      ∀ T : Finset (Fin n → ZMod M), IsKakeya M n T →
        (2 : ℝ) ^ (-((M.primeFactors.card * n : ℕ) : ℝ)) * (M : ℝ) ^ n ≤ (T.card : ℝ) by
    exact hgen N.primeFactors.card N (le_refl _) hsq S hS
  intro r
  induction r with
  | zero =>
    intro M _ hr _ T hT
    have hpf_empty : M.primeFactors = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hr)
    have hM1 : M = 1 := by
      by_contra hne
      have hM_gt1 : 1 < M := lt_of_le_of_ne NeZero.one_le (Ne.symm hne)
      obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hM_gt1.ne'
      have hmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, NeZero.ne M⟩
      rw [hpf_empty] at hmem
      simp at hmem
    subst hM1
    obtain ⟨d⟩ := ProjectiveSpaceZMod.nonempty_of_pos (le_refl 1) hn
    rw [isKakeya_iff] at hT
    obtain ⟨a, ha⟩ := hT d
    have hcard : 1 ≤ T.card := by
      have := Finset.card_le_card ha
      rwa [card_projectiveLine a d] at this
    simpa [hpf_empty] using (by exact_mod_cast hcard : (1 : ℝ) ≤ (T.card : ℝ))
  | succ r ih =>
    intro M _ hr hsqM T hT
    by_cases hemp : M.primeFactors = ∅
    · have hM1 : M = 1 := by
        by_contra hne
        have hM_gt1 : 1 < M := lt_of_le_of_ne NeZero.one_le (Ne.symm hne)
        obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd hM_gt1.ne'
        have hmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, NeZero.ne M⟩
        rw [hemp] at hmem
        simp at hmem
      subst hM1
      obtain ⟨d⟩ := ProjectiveSpaceZMod.nonempty_of_pos (le_refl 1) hn
      rw [isKakeya_iff] at hT
      obtain ⟨a, ha⟩ := hT d
      have hcard : 1 ≤ T.card := by
        have := Finset.card_le_card ha
        rwa [card_projectiveLine a d] at this
      simpa [hemp] using (by exact_mod_cast hcard : (1 : ℝ) ≤ (T.card : ℝ))
    · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨hp, hN₁_pos, hcop, hsplit, hsq₁, hpf_eq⟩ :=
        ordProj_ordCompl_split_squarefree (NeZero.one_le : 1 ≤ M) hsqM hp₀
      let N₁ := ordCompl[p₀] M
      have : NeZero N₁ := ⟨by omega⟩
      have : Fact p₀.Prime := ⟨hp⟩
      have hr₁ : N₁.primeFactors.card ≤ r := by
        rw [hpf_eq, Finset.card_erase_of_mem hp₀]
        omega
      let R₁ : ℝ := (2 : ℝ) ^ (-((N₁.primeFactors.card * n : ℕ) : ℝ)) * (N₁ : ℝ) ^ n
      have hIH : ∀ T₁ : Finset (Fin n → ZMod N₁), IsKakeya N₁ n T₁ → R₁ ≤ (T₁.card : ℝ) :=
        fun T₁ hT₁ ↦ ih N₁ hr₁ hsq₁ T₁ hT₁
      have : NeZero (p₀ * N₁) := ⟨by rw [hsplit]; exact NeZero.ne M⟩
      obtain ⟨T', hT', hTcard⟩ := isKakeya_eq_mod hsplit hT
      have hstep := card_isKakeya_squarefree_step (p₀ := p₀) (N₁ := N₁) hn hcop hT' hIH
      rw [hTcard] at hstep
      have hcard_pf : M.primeFactors.card = N₁.primeFactors.card + 1 := by
        rw [hpf_eq, Finset.card_erase_add_one hp₀]
      have hpow2 : (2 : ℝ) ^ (-((M.primeFactors.card * n : ℕ) : ℝ)) =
          ((2 : ℝ)⁻¹) ^ n * (2 : ℝ) ^ (-((N₁.primeFactors.card * n : ℕ) : ℝ)) := by
        have hexp : -((M.primeFactors.card * n : ℕ) : ℝ) =
            (-(n : ℝ)) + (-((N₁.primeFactors.card * n : ℕ) : ℝ)) := by
          rw [hcard_pf, add_mul, one_mul, Nat.cast_add]
          ring
        rw [hexp, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast,
          inv_pow]
      have hM_pow : (M : ℝ) ^ n = (p₀ : ℝ) ^ n * (N₁ : ℝ) ^ n := by
        rw [← hsplit, Nat.cast_mul, mul_pow]
      have hlhs_eq : (2 : ℝ) ^ (-((M.primeFactors.card * n : ℕ) : ℝ)) * (M : ℝ) ^ n =
          ((p₀ : ℝ) / 2) ^ n * R₁ := by
        rw [hpow2, hM_pow, div_eq_mul_inv, mul_pow]
        dsimp only [R₁]
        ring
      rwa [hlhs_eq]

/-- Square-free Kakeya lower bound (explicit prime-product form): if $N = p_1 \cdots p_r$ is a
product of distinct primes and $n \ge 1$, every Kakeya set $S \subseteq (\mathbb{Z}/N\mathbb{Z})^n$
satisfies $|S| \ge 2^{-rn} N^n$. -/
theorem card_isKakeya_squarefree_ge {r n : ℕ} (hn : 1 ≤ n) (p : Fin r → ℕ)
    (hp : ∀ i, (p i).Prime) (hp_inj : Function.Injective p)
    {N : ℕ} (hN : N = ∏ i : Fin r, p i) [NeZero N]
    {S : Finset (Fin n → ZMod N)} (hS : IsKakeya N n S) :
    (2 : ℝ) ^ (-((r * n : ℕ) : ℝ)) * (N : ℝ) ^ n ≤ (S.card : ℝ) := by
  have hfac : N.factorization = ∑ i : Fin r, Finsupp.single (p i) 1 := by
    rw [hN, Nat.factorization_prod (fun i _ ↦ (hp i).ne_zero)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (hp i).factorization
  have hsq : Squarefree N := by
    rw [Nat.squarefree_iff_factorization_le_one (NeZero.ne N)]
    intro q
    rw [hfac, Finsupp.finsetSum_apply]
    by_cases hq : ∃ i : Fin r, p i = q
    · obtain ⟨i, rfl⟩ := hq
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hp_inj.ne hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    · push Not at hq
      have h0 : ∑ i : Fin r, Finsupp.single (p i) 1 q = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        simp [hq i]
      omega
  have hpf : N.primeFactors = Finset.univ.image p := by
    rw [← Nat.support_factorization]
    ext q
    simp only [Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
    rw [hfac, Finsupp.finsetSum_apply]
    constructor
    · intro hne
      have hex : ∃ i ∈ Finset.univ, Finsupp.single (p i) 1 q ≠ 0 := by
        by_contra! hall
        exact hne (Finset.sum_eq_zero hall)
      obtain ⟨i, _, hi⟩ := hex
      rw [Finsupp.single_apply] at hi
      split_ifs at hi with heq
      · exact ⟨i, heq⟩
      · exact absurd rfl hi
    · rintro ⟨i, rfl⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hp_inj.ne hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
  have hcard_pf : N.primeFactors.card = r := by
    rw [hpf, Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin]
  have hbound := card_isKakeya_squarefree_primeFactors_ge hn hsq hS
  rwa [hcard_pf] at hbound

/-- Non-degenerate square-free witness: $(\mathbb{Z}/6\mathbb{Z})^2 \setminus \{0\}$ ($6 = 2 \cdot
3$, $r = 2$, $n = 2$) is a proper nonempty Kakeya set satisfying the Theorem 1.5 lower bound
$|S| \ge 2^{-rn} N^n$. -/
theorem squarefree_kakeya_nondegenerate_witness :
    let S : Finset (Fin 2 → ZMod 6) := Finset.univ.erase 0
    IsKakeya 6 2 S ∧ S ≠ Finset.univ ∧ S.Nonempty ∧
      (2 : ℝ) ^ (-((2 * 2 : ℕ) : ℝ)) * (6 : ℝ) ^ 2 ≤ (S.card : ℝ) := by
  intro S
  obtain ⟨hKak, hne, hnonempty⟩ :=
    isKakeya_univ_erase_zero (N := 6) (n := 2) (by decide) (by decide)
  refine ⟨hKak, hne, hnonempty, ?_⟩
  let p : Fin 2 → ℕ := ![2, 3]
  have hp : ∀ i, (p i).Prime := fun i ↦ by fin_cases i <;> decide
  have hp_inj : Function.Injective p := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have hN : (6 : ℕ) = ∏ i : Fin 2, p i := by decide
  simpa only [Nat.cast_ofNat] using card_isKakeya_squarefree_ge (r := 2) (n := 2)
    (by decide) p hp hp_inj hN hKak

end SquarefreeMain

end Papers.arxiv_2110_14889
