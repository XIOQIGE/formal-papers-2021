module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marc Deshouillers, Mehdi Hassani,
   Mohammad Nasiri-Zare, "On a question of Luca and Schinzel over Segal-Piatetski-Shapiro
   sequences", arXiv:2104.11701, https://arxiv.org/abs/2104.11701, DOI:
   https://doi.org/10.1007/s11139-022-00684-z. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.NumberTheory.Chebyshev
import PaperLib.NumberTheory.Chebotarev.Polynomial.NonMonicDensity
import Papers.arxiv_2104_11701.TaylorFloor
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible

/-!
# Modulo-$1$ Density of Partial Sums of $\varphi(G(m)) / G(m)$ for Integral Polynomials

This module formalizes Section 1, Theorem 1 of Deshouillers, Hassani, and
Nasiri-Zare (`main.tex`, citing Deshouillers and Nasiri-Zare) under
standard Lean axioms: for every nonconstant polynomial $G \in \mathbb{Z}[X]$ taking strictly
positive values at positive integers, the sequence of partial sums
$$\left(\sum_{m \le n} \frac{\varphi(G(m))}{G(m)}\right)_{n \ge 1}$$
is dense modulo $1$.

The proof combines four ingredients:
* positive Dirichlet density of the modular root prime set of an irreducible factor of $G$ over
  $\mathbb{Q}$ (`Polynomial.hasDirichletDensity_modRootPrimeSet_splittingField_of_separable`),
  yielding finite subsets of modular root primes $p > B$ whose Euler product
  $\prod_{p \in P} (1 - 1 / p)$ is arbitrarily small (`exists_finset_polyRootPrimes_prod_lt`);
* an elementary lower bound $\varphi(N) / N \ge 1 / (2 \log N + 1)$ for $N \ge 1$, ensuring
  divergence of $\sum_{h=1}^H \varphi(G(h)) / G(h)$ as $H \to \infty$;
* finiteness of the shift-overlap set of integers $s \in \mathbb{Z}$ for which $G(X)$ and
  $G(X + s)$ share a common factor in $\mathbb{Q}[X]$, together with integer Bézout bounds
  excluding large common prime divisors at non-overlapping shifts;
* a Chinese Remainder Theorem block construction coupled with Chebyshev's upper bound on
  $\theta(L)$ and the large-prime Mertens tail bound
  `Papers.arxiv_2104_11701.exists_prod_primeFactors_ge_log_rpow_ge`, feeding into
  `Papers.arxiv_2104_11701.dense_addCircle_partialSum_of_forall_pos_exists_block`.

## Main declarations

- `Papers.arxiv_2104_11701.polyRootPrimes`,
  `Papers.arxiv_2104_11701.polyRootPrimes_def`,
  `Papers.arxiv_2104_11701.mem_polyRootPrimes_iff`,
  `Papers.arxiv_2104_11701.polyRootPrimes_one`,
  `Papers.arxiv_2104_11701.two_mem_and_three_notMem_polyRootPrimes_X_sq_add_one`
- `Papers.arxiv_2104_11701.exists_finset_polyRootPrimes_prod_lt`
- `Papers.arxiv_2104_11701.exists_block_totient_div_eval_poly`
- `Papers.arxiv_2104_11701.dense_addCircle_sum_totient_div_eval_poly`,
  `Papers.arxiv_2104_11701.subset_closure_fract_sum_totient_div_eval_poly`,
  `Papers.arxiv_2104_11701.exists_ge_one_abs_fract_sum_totient_div_eval_poly_sub_lt`,
  `Papers.arxiv_2104_11701.dense_addCircle_sum_totient_div_sq_add_one`

## Source correspondence

`main.tex`:
- Section 1, Theorem 1:
  `Papers.arxiv_2104_11701.polyRootPrimes`,
  `Papers.arxiv_2104_11701.exists_finset_polyRootPrimes_prod_lt`,
  `Papers.arxiv_2104_11701.exists_block_totient_div_eval_poly`,
  `Papers.arxiv_2104_11701.dense_addCircle_sum_totient_div_eval_poly`,
  `Papers.arxiv_2104_11701.subset_closure_fract_sum_totient_div_eval_poly`,
  `Papers.arxiv_2104_11701.exists_ge_one_abs_fract_sum_totient_div_eval_poly_sub_lt`,
  `Papers.arxiv_2104_11701.dense_addCircle_sum_totient_div_sq_add_one`.
-/

public section

open Filter Finset Polynomial
open scoped NumberField symmDiff Topology
open IsDedekindDomain (HeightOneSpectrum)

namespace Papers.arxiv_2104_11701

/-! ### Denominator Clearing for Rational Polynomials -/

section ClearDenom

private noncomputable def ratPolyDenomProd (H : Polynomial ℚ) : ℕ :=
  ∏ i ∈ H.support, (H.coeff i).den

private lemma ratPolyDenomProd_pos (H : Polynomial ℚ) : 0 < ratPolyDenomProd H :=
  Finset.prod_pos fun i _ ↦ (H.coeff i).pos

private noncomputable def clearRatPolyDenom (H : Polynomial ℚ) : Polynomial ℤ :=
  ∑ i ∈ H.support,
    Polynomial.monomial i ((H.coeff i).num * ((ratPolyDenomProd H / (H.coeff i).den : ℕ) : ℤ))

private lemma map_clearRatPolyDenom (H : Polynomial ℚ) :
    (clearRatPolyDenom H).map (Int.castRingHom ℚ) =
      Polynomial.C (ratPolyDenomProd H : ℚ) * H := by
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, clearRatPolyDenom,
    ← Polynomial.lcoeff_apply, map_sum]
  by_cases hi : i ∈ H.support
  · rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hji])
      (fun hnot ↦ (hnot hi).elim)]
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_eq_same]
    simp only [eq_intCast, Int.cast_mul, Int.cast_natCast]
    have hdvd : (H.coeff i).den ∣ ratPolyDenomProd H :=
      Finset.dvd_prod_of_mem (fun k ↦ (H.coeff k).den) hi
    have hden_ne : ((H.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (H.coeff i).den_nz
    rw [Nat.cast_div hdvd hden_ne]
    calc ((H.coeff i).num : ℚ) * ((ratPolyDenomProd H : ℚ) / ((H.coeff i).den : ℚ))
        = (ratPolyDenomProd H : ℚ) * (((H.coeff i).num : ℚ) / ((H.coeff i).den : ℚ)) := by ring
      _ = (ratPolyDenomProd H : ℚ) * H.coeff i := by rw [Rat.num_div_den]
  · rw [Finset.sum_eq_zero fun j hj ↦ by
      have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hji]]
    rw [Polynomial.notMem_support_iff.mp hi, mul_zero, map_zero]

private lemma exists_irreducible_int_factor_dvd_smul {G : Polynomial ℤ} (hdeg : 1 ≤ G.natDegree) :
    ∃ (F₀ : Polynomial ℤ) (c₀ : ℕ), 1 ≤ c₀ ∧ 1 ≤ F₀.natDegree ∧
      Irreducible (F₀.map (Int.castRingHom ℚ)) ∧ F₀ ∣ ((c₀ : Polynomial ℤ) * G) := by
  set G_Q : Polynomial ℚ := G.map (Int.castRingHom ℚ)
  have hdeg_Q : G_Q.natDegree = G.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective G
  have hnot_unit : ¬ IsUnit G_Q := Polynomial.not_isUnit_of_natDegree_pos G_Q (by omega)
  have hne_zero : G_Q ≠ 0 := fun h ↦ by simp [h] at hdeg_Q; omega
  obtain ⟨P_Q, hP_irr, ⟨Q_Q, hG_eq⟩⟩ := WfDvdMonoid.exists_irreducible_factor hnot_unit hne_zero
  set d₁ : ℕ := ratPolyDenomProd P_Q
  set d₂ : ℕ := ratPolyDenomProd Q_Q
  set F₀ : Polynomial ℤ := clearRatPolyDenom P_Q
  set H₀ : Polynomial ℤ := clearRatPolyDenom Q_Q
  have hd₁_pos : 0 < d₁ := ratPolyDenomProd_pos P_Q
  have hd₂_pos : 0 < d₂ := ratPolyDenomProd_pos Q_Q
  have hF₀_map : F₀.map (Int.castRingHom ℚ) = Polynomial.C (d₁ : ℚ) * P_Q :=
    map_clearRatPolyDenom P_Q
  have hu : IsUnit (Polynomial.C (d₁ : ℚ)) :=
    Polynomial.isUnit_C.mpr (IsUnit.mk0 _ (Nat.cast_ne_zero.mpr hd₁_pos.ne'))
  have hassoc : Associated P_Q (F₀.map (Int.castRingHom ℚ)) := by
    rw [hF₀_map, mul_comm]; exact associated_mul_unit_right P_Q _ hu
  have hF₀_irr : Irreducible (F₀.map (Int.castRingHom ℚ)) := hassoc.irreducible hP_irr
  have hF₀_deg : 1 ≤ F₀.natDegree := by
    have hmap_deg : (F₀.map (Int.castRingHom ℚ)).natDegree = F₀.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective F₀
    have hpos_deg := hF₀_irr.natDegree_pos
    omega
  have hprod_eq : F₀ * H₀ = ((d₁ * d₂ : ℕ) : Polynomial ℤ) * G := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_mul, Polynomial.map_mul, hF₀_map, map_clearRatPolyDenom Q_Q,
      Polynomial.map_natCast]
    change (Polynomial.C (d₁ : ℚ) * P_Q) * (Polynomial.C (d₂ : ℚ) * Q_Q) =
      ((d₁ * d₂ : ℕ) : Polynomial ℚ) * G_Q
    rw [hG_eq, ← Polynomial.C_eq_natCast, Nat.cast_mul, Polynomial.C_mul]
    ring
  exact ⟨F₀, d₁ * d₂, Nat.mul_pos hd₁_pos hd₂_pos, hF₀_deg, hF₀_irr, ⟨H₀, hprod_eq.symm⟩⟩

end ClearDenom

/-! ### Modular Root Primes and Arbitrarily Small Euler Products -/

section PolyRootPrimes

/-- For an integral polynomial $G \in \mathbb{Z}[X]$, the set of prime numbers $p$ such that $G$
admits an integer root modulo $p$, i.e., $p \mid G(a)$ for some $a \in \mathbb{Z}$. -/
def polyRootPrimes (G : Polynomial ℤ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ ∃ a : ℤ, (p : ℤ) ∣ G.eval a}

/-- Defining equation for `Papers.arxiv_2104_11701.polyRootPrimes`. -/
lemma polyRootPrimes_def (G : Polynomial ℤ) :
    polyRootPrimes G = {p : ℕ | p.Prime ∧ ∃ a : ℤ, (p : ℤ) ∣ G.eval a} := by
  rw [polyRootPrimes]

@[simp, grind =]
lemma mem_polyRootPrimes_iff {G : Polynomial ℤ} {p : ℕ} :
    p ∈ polyRootPrimes G ↔ p.Prime ∧ ∃ a : ℤ, (p : ℤ) ∣ G.eval a := by
  rw [polyRootPrimes_def, Set.mem_ofPred_eq]

/-- The constant polynomial $1$ has no modular root primes. -/
@[simp]
theorem polyRootPrimes_one : polyRootPrimes 1 = ∅ := by
  ext p
  simp only [mem_polyRootPrimes_iff, eval_one, Set.mem_empty_iff_false, iff_false, not_and,
    not_exists]
  intro hp _ hdvd
  exact hp.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd.mp hdvd))

/-- Concrete positive and negative membership benchmark on $X^2 + 1 \in \mathbb{Z}[X]$:
$2$ belongs to `polyRootPrimes (X ^ 2 + 1)`, whereas $3$ does not. -/
theorem two_mem_and_three_notMem_polyRootPrimes_X_sq_add_one :
    2 ∈ polyRootPrimes (Polynomial.X ^ 2 + 1) ∧
      3 ∉ polyRootPrimes (Polynomial.X ^ 2 + 1) := by
  refine ⟨mem_polyRootPrimes_iff.mpr ⟨Nat.prime_two, 1, by norm_num⟩, ?_⟩
  rw [mem_polyRootPrimes_iff]
  rintro ⟨_, a, hdvd⟩
  have hev : (Polynomial.X ^ 2 + 1 : Polynomial ℤ).eval a = a ^ 2 + 1 := by simp
  rw [hev] at hdvd
  have hz : ((a ^ 2 + 1 : ℤ) : ZMod 3) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + 1) 3).mpr hdvd
  push_cast at hz
  have hall : ∀ y : ZMod 3, y ^ 2 + 1 ≠ 0 := by decide
  exact hall (a : ZMod 3) hz

private lemma absNorm_asIdeal_injective :
    Function.Injective (fun 𝔭 : HeightOneSpectrum (𝓞 ℚ) ↦ Ideal.absNorm 𝔭.asIdeal) := by
  intro 𝔭₁ 𝔭₂ h
  dsimp only at h
  rw [Rat.HeightOneSpectrum.absNorm_asIdeal, Rat.HeightOneSpectrum.absNorm_asIdeal] at h
  exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)

private lemma mem_polyRootPrimes_of_mem_modRootPrimeSet_dvd {F₀ G : Polynomial ℤ} {c₀ : ℕ}
    (hdvd : F₀ ∣ ((c₀ : Polynomial ℤ) * G)) (hc₀ : 1 ≤ c₀)
    {𝔭 : HeightOneSpectrum (𝓞 ℚ)} (h𝔭 : 𝔭 ∈ F₀.modRootPrimeSet)
    (hgt : c₀ < Ideal.absNorm 𝔭.asIdeal) :
    Ideal.absNorm 𝔭.asIdeal ∈ polyRootPrimes G := by
  obtain ⟨x, hx⟩ := Polynomial.mem_modRootPrimeSet_iff_eval₂_eq_zero.mp h𝔭
  have hp : (Ideal.absNorm 𝔭.asIdeal).Prime :=
    (Rat.HeightOneSpectrum.instFactPrimeAbsNormAsIdeal 𝔭).out
  set a : ℤ := (x.val : ℤ)
  have hxa : Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal)) a = x := by simp [a]
  have hev0 : ((F₀.eval a : ℤ) : ZMod (Ideal.absNorm 𝔭.asIdeal)) = 0 := by
    have h1 : Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal)) (F₀.eval a) =
        F₀.eval₂ (Int.castRingHom (ZMod (Ideal.absNorm 𝔭.asIdeal))) x := by
      rw [← hxa, Polynomial.eval₂_at_apply]
    simpa using h1.trans hx
  have hp_dvd_F₀ : (Ideal.absNorm 𝔭.asIdeal : ℤ) ∣ F₀.eval a :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (F₀.eval a) (Ideal.absNorm 𝔭.asIdeal)).mp hev0
  obtain ⟨H₀, hH₀⟩ := hdvd
  have hp_dvd_prod : (Ideal.absNorm 𝔭.asIdeal : ℤ) ∣ (c₀ : ℤ) * G.eval a := by
    refine hp_dvd_F₀.trans ⟨H₀.eval a, ?_⟩
    simpa [Polynomial.eval_mul] using congrArg (Polynomial.eval a) hH₀
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hp_dvd_prod with hdvd_c | hdvd_G
  · exact absurd (Nat.le_of_dvd hc₀ (Int.ofNat_dvd.mp hdvd_c)) (by omega)
  · exact mem_polyRootPrimes_iff.mpr ⟨hp, a, hdvd_G⟩

/-- For every nonconstant integral polynomial $G \in \mathbb{Z}[X]$, cutoff $B \in \mathbb{N}$,
and $\eta > 0$, there exists a finite set $P$ of primes strictly exceeding $B$ in
`polyRootPrimes G` such that $\prod_{p \in P} (1 - 1 / p) < \eta$. -/
theorem exists_finset_polyRootPrimes_prod_lt {G : Polynomial ℤ} (hdeg : 1 ≤ G.natDegree)
    (B : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p ∈ polyRootPrimes G ∧ B < p) ∧
      ∏ p ∈ P, (1 - 1 / (p : ℝ)) < η := by
  classical
  by_contra! h_all_ge
  obtain ⟨F₀, c₀, hc₀, hF₀_deg, hF₀_irr, hdvd⟩ := exists_irreducible_int_factor_dvd_smul hdeg
  set g : Polynomial ℚ := F₀.map (Int.castRingHom ℚ)
  have hsep : g.Separable := hF₀_irr.separable
  have hdens_F₀ :=
    Polynomial.hasDirichletDensity_modRootPrimeSet_splittingField_of_separable hF₀_deg hsep
  set δ : ℝ :=
    (Nat.card {σ : g.Gal // ∃ α : g.rootSet g.SplittingField, σ (α : _) = α} : ℝ) /
      (Nat.card g.Gal : ℝ)
  have hδ_pos : 0 < δ := by
    have hdeg_g : g.natDegree = F₀.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective F₀
    have hcard_roots : Fintype.card (g.rootSet g.SplittingField) = F₀.natDegree := by
      rw [Polynomial.card_rootSet_eq_natDegree hsep (Polynomial.SplittingField.splits g), hdeg_g]
    obtain ⟨α₀⟩ :=
      Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (g.rootSet g.SplittingField))
    have _ : Nonempty {σ : g.Gal // ∃ α : g.rootSet g.SplittingField, σ (α : _) = α} :=
      ⟨⟨1, α₀, rfl⟩⟩
    exact div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)
  set B₁ : ℕ := max B c₀
  set S₁ : Set (HeightOneSpectrum (𝓞 ℚ)) :=
    {𝔭 ∈ F₀.modRootPrimeSet | B₁ < Ideal.absNorm 𝔭.asIdeal}
  have hfin_diff : (S₁ ∆ F₀.modRootPrimeSet).Finite := by
    have hsmall : {𝔭 : HeightOneSpectrum (𝓞 ℚ) | Ideal.absNorm 𝔭.asIdeal ≤ B₁}.Finite := by
      refine Set.Finite.of_finite_image ((Finset.Iic B₁).finite_toSet.subset ?_)
        (fun _ _ _ _ h ↦ absNorm_asIdeal_injective h)
      rintro _ ⟨𝔭, h𝔭, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_Iic.mpr h𝔭)
    refine hsmall.subset fun 𝔭 h𝔭 ↦ ?_
    simp only [S₁, Set.mem_symmDiff, Set.mem_sep_iff] at h𝔭
    change Ideal.absNorm 𝔭.asIdeal ≤ B₁
    by_contra! hgt; tauto
  have hdens_S₁ : NumberField.Set.HasDirichletDensity S₁ δ :=
    hdens_F₀.of_finite_symmDiff hfin_diff
  have hsum_S₁ : Summable fun 𝔭 : S₁ ↦ (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-1 : ℝ) := by
    refine summable_of_sum_le (c := max 0 (-Real.log η)) (fun _ ↦ by positivity) fun F ↦ ?_
    set P : Finset ℕ := F.image (fun 𝔭 : S₁ ↦ Ideal.absNorm 𝔭.1.asIdeal)
    have hinj : Set.InjOn (fun 𝔭 : S₁ ↦ Ideal.absNorm 𝔭.1.asIdeal) (F : Set S₁) :=
      fun _ _ _ _ h ↦ Subtype.ext (absNorm_asIdeal_injective h)
    have hP_mem : ∀ p ∈ P, p ∈ polyRootPrimes G ∧ B < p := by
      intro p hp
      obtain ⟨𝔭, _, rfl⟩ := Finset.mem_image.mp hp
      rcases 𝔭.2 with ⟨hmod, hgt⟩
      exact ⟨mem_polyRootPrimes_of_mem_modRootPrimeSet_dvd hdvd hc₀ hmod
        ((le_max_right B c₀).trans_lt hgt), (le_max_left B c₀).trans_lt hgt⟩
    have hη_le : η ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ)) := h_all_ge P hP_mem
    have hprod_exp : (∏ p ∈ P, (1 - 1 / (p : ℝ))) ≤ Real.exp (-(∑ p ∈ P, 1 / (p : ℝ))) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p _ ↦ ?_)
      · have hp_pr := (mem_polyRootPrimes_iff.mp (hP_mem p hp).1).1
        have hdiv : 1 / (p : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast hp_pr.one_le) (Nat.cast_pos.mpr hp_pr.pos).le
        linarith
      · linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))]
    have hlog_le : Real.log η ≤ -(∑ p ∈ P, 1 / (p : ℝ)) := by
      have h1 := Real.log_le_log hη (hη_le.trans hprod_exp)
      rwa [Real.log_exp] at h1
    have hsum_eq : (∑ 𝔭 ∈ F, (Ideal.absNorm 𝔭.1.asIdeal : ℝ) ^ (-1 : ℝ)) =
        ∑ p ∈ P, 1 / (p : ℝ) := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.rpow_neg_one, one_div]
    rw [hsum_eq]
    exact (by linarith : (∑ p ∈ P, 1 / (p : ℝ)) ≤ -Real.log η).trans (le_max_right 0 _)
  exact hδ_pos.ne' (hdens_S₁.unique (NumberField.Set.hasDirichletDensity_zero_of_summable hsum_S₁))

private lemma exists_finset_polyRootPrimes_sandwich {G : Polynomial ℤ} (hdeg : 1 ≤ G.natDegree)
    (B : ℕ) {y₀ ε₀ : ℝ} (hy₀_le : y₀ ≤ 1)
    (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p ∈ polyRootPrimes G ∧ B < p) ∧
      y₀ * (∏ p ∈ P, (1 - 1 / (p : ℝ))) ≤ ε₀ ∧
      ε₀ / 2 ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
  classical
  rcases le_or_gt y₀ ε₀ with hy_le | hy_gt
  · exact ⟨∅, by simp, by simpa using hy_le, by simp only [Finset.prod_empty]; linarith⟩
  · obtain ⟨P₀, hP₀_mem, hP₀_lt⟩ :=
      exists_finset_polyRootPrimes_prod_lt hdeg (max B 2) hε₀_pos
    set good : Finset (Finset ℕ) :=
      P₀.powerset.filter fun S ↦ y₀ * (∏ p ∈ S, (1 - 1 / (p : ℝ))) ≤ ε₀
    have hP₀_good : P₀ ∈ good := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, ?_⟩
      have hnn : 0 ≤ ∏ p ∈ P₀, (1 - 1 / (p : ℝ)) := Finset.prod_nonneg fun p hp ↦ by
        have hp_pr := (mem_polyRootPrimes_iff.mp (hP₀_mem p hp).1).1
        have hdiv : 1 / (p : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast hp_pr.one_le) (Nat.cast_pos.mpr hp_pr.pos).le
        linarith
      exact (mul_le_mul_of_nonneg_right hy₀_le hnn).trans (by linarith)
    obtain ⟨P, hP_in, hP_min⟩ := Finset.exists_min_image good Finset.card ⟨P₀, hP₀_good⟩
    rcases Finset.mem_filter.mp hP_in with ⟨hP_sub_pow, hP_prod_le⟩
    have hP_sub : P ⊆ P₀ := Finset.mem_powerset.mp hP_sub_pow
    have hP_ne : P.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      rintro rfl; simp only [Finset.prod_empty, mul_one] at hP_prod_le; linarith
    obtain ⟨q, hq⟩ := hP_ne
    have herase_gt : ε₀ < y₀ * (∏ p ∈ P.erase q, (1 - 1 / (p : ℝ))) := by
      by_contra! hle
      have hmin := hP_min (P.erase q) (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset q P).trans hP_sub), hle⟩)
      exact (Finset.card_erase_lt_of_mem hq).not_ge hmin
    have hq_gt2 : 2 < q := (le_max_right B 2).trans_lt (hP₀_mem q (hP_sub hq)).2
    have hq_ge3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 3 ≤ q)
    have hq_fac : 1 / 2 ≤ 1 - 1 / (q : ℝ) := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hq_ge3]
    have hprod_pos : 0 < ∏ p ∈ P, (1 - 1 / (p : ℝ)) := Finset.prod_pos fun p hp ↦ by
      have hp_gt2 : 2 < p := (le_max_right B 2).trans_lt (hP₀_mem p (hP_sub hp)).2
      have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
      linarith [div_lt_one (by positivity : (0 : ℝ) < p) |>.mpr hp_gt1]
    have hyP_ge : ε₀ / 2 ≤ y₀ * (∏ p ∈ P, (1 - 1 / (p : ℝ))) := by
      rw [← Finset.mul_prod_erase P _ hq]
      calc ε₀ / 2 = (1 / 2) * ε₀ := by ring
        _ ≤ (1 - 1 / (q : ℝ)) * (y₀ * (∏ p ∈ P.erase q, (1 - 1 / (p : ℝ)))) :=
            mul_le_mul hq_fac herase_gt.le hε₀_pos.le (by linarith)
        _ = y₀ * ((1 - 1 / (q : ℝ)) * (∏ p ∈ P.erase q, (1 - 1 / (p : ℝ)))) := by ring
    refine ⟨P, fun p hp ↦ ⟨(hP₀_mem p (hP_sub hp)).1,
      (le_max_left B 2).trans_lt (hP₀_mem p (hP_sub hp)).2⟩, hP_prod_le, ?_⟩
    calc ε₀ / 2 ≤ y₀ * (∏ p ∈ P, (1 - 1 / (p : ℝ))) := hyP_ge
      _ ≤ 1 * (∏ p ∈ P, (1 - 1 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_right hy₀_le hprod_pos.le
      _ = ∏ p ∈ P, (1 - 1 / (p : ℝ)) := one_mul _

end PolyRootPrimes

/-! ### Elementary Totient Lower Bound and Polynomial Growth Estimates -/

section TotientAndPolyBounds

private lemma one_div_card_add_one_le_prod_primes :
    ∀ (k : ℕ) (s : Finset ℕ), s.card = k → (∀ p ∈ s, p.Prime) →
      1 / ((k : ℝ) + 1) ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ))
  | 0, s, hk, _ => by rw [Finset.card_eq_zero.mp hk]; simp
  | k + 1, s, hk, hpr => by
    have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
    set q : ℕ := s.max' hs_ne
    have hq_mem : q ∈ s := Finset.max'_mem s hs_ne
    have hq_pr : q.Prime := hpr q hq_mem
    have hsub_Icc : s ⊆ Finset.Icc 2 q := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(hpr p hp).two_le, Finset.le_max' s p hp⟩
    have hcard_le : s.card ≤ (Finset.Icc 2 q).card := Finset.card_le_card hsub_Icc
    rw [Nat.card_Icc, hk] at hcard_le
    have hq_ge : k + 2 ≤ q := by have := hq_pr.two_le; omega
    have hs'_card : (s.erase q).card = k := by
      have h := Finset.card_erase_add_one hq_mem; omega
    have hih := one_div_card_add_one_le_prod_primes k (s.erase q) hs'_card
      (fun p hp ↦ hpr p (Finset.mem_of_mem_erase hp))
    have hq_real : (k : ℝ) + 2 ≤ (q : ℝ) := by exact_mod_cast hq_ge
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hq_fac : ((k : ℝ) + 1) / ((k : ℝ) + 2) ≤ 1 - 1 / (q : ℝ) := by
      have hdiv := one_div_le_one_div_of_le hk2_pos hq_real
      have heq : ((k : ℝ) + 1) / ((k : ℝ) + 2) = 1 - 1 / ((k : ℝ) + 2) := by field_simp; ring
      linarith
    rw [← Finset.mul_prod_erase s _ hq_mem]
    calc 1 / (((k + 1 : ℕ) : ℝ) + 1)
        = (((k : ℝ) + 1) / ((k : ℝ) + 2)) * (1 / ((k : ℝ) + 1)) := by
            push_cast; field_simp; ring
      _ ≤ (1 - 1 / (q : ℝ)) * (∏ p ∈ s.erase q, (1 - 1 / (p : ℝ))) :=
            mul_le_mul hq_fac hih (by positivity) (le_trans (by positivity) hq_fac)

private lemma one_div_two_mul_log_add_one_le_totient_div {N : ℕ} (hN : 1 ≤ N) :
    1 / (2 * Real.log (N : ℝ) + 1) ≤ (Nat.totient N : ℝ) / (N : ℝ) := by
  rw [totient_div_self_eq_prod_primeFactors hN]
  refine le_trans ?_ (one_div_card_add_one_le_prod_primes N.primeFactors.card N.primeFactors rfl
    (fun p hp ↦ Nat.prime_of_mem_primeFactors hp))
  have hpow_le_nat : 2 ^ N.primeFactors.card ≤ N := by
    calc 2 ^ N.primeFactors.card
        = ∏ _p ∈ N.primeFactors, 2 := (Finset.prod_const 2).symm
      _ ≤ ∏ p ∈ N.primeFactors, p :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun p hp ↦
            (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ N := Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)
  have hpow_le : (2 : ℝ) ^ N.primeFactors.card ≤ (N : ℝ) := by exact_mod_cast hpow_le_nat
  have hlog_pow : (N.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (by positivity) hpow_le
    rwa [Real.log_pow] at h
  have hlog2_gt : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h1
    linarith
  have hcard_le : (N.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left hlog2_gt (Nat.cast_nonneg N.primeFactors.card)]
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private def polyUpperConst (G : Polynomial ℤ) : ℕ :=
  (∑ i ∈ Finset.range (G.natDegree + 1), (G.coeff i).natAbs) + 1

private lemma one_le_polyUpperConst (G : Polynomial ℤ) : 1 ≤ polyUpperConst G := by
  rw [polyUpperConst]; omega

private lemma eval_le_polyUpperConst_mul_pow (G : Polynomial ℤ) {x : ℤ} (hx : 1 ≤ x) :
    G.eval x ≤ (polyUpperConst G : ℤ) * x ^ G.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  have hx0 : 0 ≤ x := by omega
  have hsum : (∑ i ∈ Finset.range (G.natDegree + 1), G.coeff i * x ^ i) ≤
      ∑ i ∈ Finset.range (G.natDegree + 1), ((G.coeff i).natAbs : ℤ) * x ^ G.natDegree := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hpow : x ^ i ≤ x ^ G.natDegree :=
      pow_le_pow_right₀ hx (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hc : G.coeff i ≤ ((G.coeff i).natAbs : ℤ) := by
      rw [Int.natCast_natAbs]; exact le_abs_self (G.coeff i)
    exact (mul_le_mul_of_nonneg_right hc (pow_nonneg hx0 i)).trans
      (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))
  refine hsum.trans ?_
  rw [← Finset.sum_mul]
  have hconst : (∑ i ∈ Finset.range (G.natDegree + 1), ((G.coeff i).natAbs : ℤ)) ≤
      (polyUpperConst G : ℤ) := by rw [polyUpperConst]; push_cast; linarith
  exact mul_le_mul_of_nonneg_right hconst (pow_nonneg hx0 G.natDegree)

private def polyTailConst (G : Polynomial ℤ) : ℕ :=
  ∑ i ∈ Finset.range G.natDegree, (G.coeff i).natAbs

private lemma sub_polyTailConst_le_eval {G : Polynomial ℤ} (hdeg : 1 ≤ G.natDegree)
    (hpos : ∀ m : ℕ, 1 ≤ m → 0 < G.eval (m : ℤ)) {n : ℕ} (hn : polyTailConst G + 1 ≤ n) :
    (n : ℤ) - (polyTailConst G : ℤ) ≤ G.eval (n : ℤ) := by
  set d := G.natDegree
  set B := polyTailConst G
  have hG_ne : G ≠ 0 := by rintro rfl; simp [d] at hdeg
  have hlc_ne : G.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hG_ne
  have htail_abs : ∀ x : ℤ, 1 ≤ x →
      -(B : ℤ) * x ^ (d - 1) ≤ ∑ i ∈ Finset.range d, G.coeff i * x ^ i ∧
        (∑ i ∈ Finset.range d, G.coeff i * x ^ i) ≤ (B : ℤ) * x ^ (d - 1) := by
    intro x hx
    have hx0 : 0 ≤ x := by omega
    have habs : |∑ i ∈ Finset.range d, G.coeff i * x ^ i| ≤ (B : ℤ) * x ^ (d - 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : (∑ i ∈ Finset.range d, |G.coeff i * x ^ i|) ≤
          ∑ i ∈ Finset.range d, ((G.coeff i).natAbs : ℤ) * x ^ (d - 1) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ d - 1 := by have := Finset.mem_range.mp hi; omega
        rw [abs_mul, ← Int.natCast_natAbs, abs_of_nonneg (pow_nonneg hx0 i)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hi_le) (Nat.cast_nonneg _)
      refine hle.trans ?_
      rw [← Finset.sum_mul]
      dsimp only [B, polyTailConst]
      rw [Nat.cast_sum]
    have hbounds := abs_le.mp habs
    exact ⟨by linarith [hbounds.1], hbounds.2⟩
  have hlc_pos : 1 ≤ G.leadingCoeff := by
    by_contra! hle0
    have hlc_le : G.leadingCoeff ≤ -1 := by omega
    set x₀ : ℕ := B + 2
    have hx₀_pos := hpos x₀ (by omega)
    have hsplit : G.eval (x₀ : ℤ) =
        (∑ i ∈ Finset.range d, G.coeff i * (x₀ : ℤ) ^ i) + G.leadingCoeff * (x₀ : ℤ) ^ d := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.leadingCoeff]
    have hpow_split : (x₀ : ℤ) ^ d = (x₀ : ℤ) * (x₀ : ℤ) ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have hpow_ge1 : 1 ≤ (x₀ : ℤ) ^ (d - 1) := one_le_pow₀ (by omega : 1 ≤ (x₀ : ℤ))
    have hub := (htail_abs (x₀ : ℤ) (by omega)).2
    have hlead_le : G.leadingCoeff * (x₀ : ℤ) ^ d ≤ -(x₀ : ℤ) * (x₀ : ℤ) ^ (d - 1) := by
      rw [hpow_split]
      linarith [mul_le_mul_of_nonneg_right hlc_le
        (mul_nonneg (by omega : 0 ≤ (x₀ : ℤ)) (by omega : 0 ≤ (x₀ : ℤ) ^ (d - 1)))]
    have hx₀_def : (x₀ : ℤ) = (B : ℤ) + 2 := by push_cast [x₀]; ring
    nlinarith
  have hsplit : G.eval (n : ℤ) =
      (∑ i ∈ Finset.range d, G.coeff i * (n : ℤ) ^ i) + G.leadingCoeff * (n : ℤ) ^ d := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.leadingCoeff]
  have hlb := (htail_abs (n : ℤ) (by omega)).1
  have hpow_split : (n : ℤ) ^ d = (n : ℤ) * (n : ℤ) ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  have hpow_ge1 : 1 ≤ (n : ℤ) ^ (d - 1) := one_le_pow₀ (by omega : 1 ≤ (n : ℤ))
  have hlead_ge : (n : ℤ) * (n : ℤ) ^ (d - 1) ≤ G.leadingCoeff * (n : ℤ) ^ d := by
    rw [hpow_split]
    linarith [mul_le_mul_of_nonneg_right hlc_pos
      (mul_nonneg (by omega : 0 ≤ (n : ℤ)) (by omega : 0 ≤ (n : ℤ) ^ (d - 1)))]
  have hn_ge_B : (B : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast hn
  nlinarith

private lemma exists_sum_totient_div_eval_ge {G : Polynomial ℤ}
    (hpos : ∀ m : ℕ, 1 ≤ m → 0 < G.eval (m : ℤ)) {T : ℝ} (hT : 0 < T) :
    ∃ H : ℕ, 1 ≤ H ∧
      T ≤ ∑ h ∈ Finset.Icc 1 H,
        (Nat.totient (G.eval (h : ℤ)).toNat : ℝ) / ↑(G.eval (h : ℤ)) := by
  set C_G := polyUpperConst G
  set d := G.natDegree
  have hCG1 : 1 ≤ C_G := one_le_polyUpperConst G
  set A : ℝ := 2 * Real.log (C_G : ℝ) + 1
  set B : ℝ := 2 * (d : ℝ)
  have hA_ge1 : 1 ≤ A := by
    linarith [Real.log_nonneg (by exact_mod_cast hCG1 : (1 : ℝ) ≤ (C_G : ℝ))]
  have hB_nn : 0 ≤ B := by positivity
  set U : ℝ := max 1 ((A + 2 * B) * T)
  set H : ℕ := ⌈U ^ 2⌉₊ + 1
  have hH1 : 1 ≤ H := by omega
  refine ⟨H, hH1, ?_⟩
  have hH_ge_U2 : U ^ 2 ≤ (H : ℝ) :=
    (Nat.le_ceil (U ^ 2)).trans (by exact_mod_cast Nat.le_succ _)
  set u : ℝ := Real.sqrt (H : ℝ)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by exact_mod_cast hH1)
  have hu_ge_U : U ≤ u := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ U)]
    exact Real.sqrt_le_sqrt hH_ge_U2
  have hu_ge1 : 1 ≤ u := (le_max_left 1 _).trans hu_ge_U
  have hu_sq : u ^ 2 = (H : ℝ) := Real.sq_sqrt (Nat.cast_nonneg H)
  have hlogH_le : Real.log (H : ℝ) ≤ 2 * u := by
    rw [← hu_sq, Real.log_pow]
    have hlog_u : Real.log u ≤ u := (Real.log_le_sub_one_of_pos hu_pos).trans (by linarith)
    push_cast; linarith
  have hterm_ge : ∀ h ∈ Finset.Icc 1 H,
      1 / (A + B * Real.log (H : ℝ)) ≤
        (Nat.totient (G.eval (h : ℤ)).toNat : ℝ) / ↑(G.eval (h : ℤ)) := by
    intro h hh
    rcases Finset.mem_Icc.mp hh with ⟨hh1, hhH⟩
    have hGh_pos : 0 < G.eval (h : ℤ) := hpos h hh1
    set N_h : ℕ := (G.eval (h : ℤ)).toNat
    have hNh_eq : (N_h : ℤ) = G.eval (h : ℤ) := Int.toNat_of_nonneg hGh_pos.le
    have hNh1 : 1 ≤ N_h := by omega
    have hNh_cast : ((G.eval (h : ℤ) : ℤ) : ℝ) = (N_h : ℝ) := by exact_mod_cast hNh_eq.symm
    rw [hNh_cast]
    refine le_trans ?_ (one_div_two_mul_log_add_one_le_totient_div hNh1)
    have hNh_le_int : (N_h : ℤ) ≤ (C_G : ℤ) * (H : ℤ) ^ d := by
      rw [hNh_eq]
      refine (eval_le_polyUpperConst_mul_pow G (by omega : 1 ≤ (h : ℤ))).trans ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by omega : 0 ≤ (h : ℤ)) (by exact_mod_cast hhH) d)
        (Nat.cast_nonneg C_G)
    have hNh_le_real : (N_h : ℝ) ≤ (C_G : ℝ) * (H : ℝ) ^ d := by exact_mod_cast hNh_le_int
    have hlog_Nh : Real.log (N_h : ℝ) ≤ Real.log (C_G : ℝ) + (d : ℝ) * Real.log (H : ℝ) := by
      have h1 := Real.log_le_log (by exact_mod_cast hNh1) hNh_le_real
      rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    have hlogH_nn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast hH1)
    exact one_div_le_one_div_of_le (by positivity) (by dsimp [A, B]; linarith)
  have hsum_ge : (H : ℝ) / (A + B * Real.log (H : ℝ)) ≤
      ∑ h ∈ Finset.Icc 1 H,
        (Nat.totient (G.eval (h : ℤ)).toNat : ℝ) / ↑(G.eval (h : ℤ)) := by
    calc (H : ℝ) / (A + B * Real.log (H : ℝ))
        = ∑ _h ∈ Finset.Icc 1 H, (1 / (A + B * Real.log (H : ℝ))) := by
            rw [Finset.sum_const, Nat.card_Icc, show H + 1 - 1 = H by omega, nsmul_eq_mul]; ring
      _ ≤ ∑ h ∈ Finset.Icc 1 H,
            (Nat.totient (G.eval (h : ℤ)).toNat : ℝ) / ↑(G.eval (h : ℤ)) :=
            Finset.sum_le_sum hterm_ge
  refine le_trans ?_ hsum_ge
  have hlogH_nn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast hH1)
  have hden_pos : 0 < A + B * Real.log (H : ℝ) := by positivity
  have hden_le : A + B * Real.log (H : ℝ) ≤ (A + 2 * B) * u := by
    linarith [mul_le_mul_of_nonneg_left hlogH_le hB_nn,
      le_mul_of_one_le_right (by positivity : 0 ≤ A) hu_ge1]
  have hu_ge_prod : (A + 2 * B) * T ≤ u := (le_max_right 1 _).trans hu_ge_U
  rw [le_div_iff₀ hden_pos]
  calc T * (A + B * Real.log (H : ℝ))
      ≤ T * ((A + 2 * B) * u) := mul_le_mul_of_nonneg_left hden_le hT.le
    _ = ((A + 2 * B) * T) * u := by ring
    _ ≤ u * u := mul_le_mul_of_nonneg_right hu_ge_prod hu_pos.le
    _ = u ^ 2 := (sq u).symm
    _ = (H : ℝ) := hu_sq

end TotientAndPolyBounds

/-! ### Bounded Shift-Overlap Set via Normalized Factors and Integer Bézout Identity -/

section ShiftOverlap

private def shiftOverlapSet (G : Polynomial ℤ) : Set ℤ :=
  {s : ℤ | ¬ IsCoprime (G.map (Int.castRingHom ℚ))
    ((G.map (Int.castRingHom ℚ)).comp (Polynomial.X + Polynomial.C (s : ℚ)))}

private lemma coeff_X_add_C_pow_pred (c : ℚ) :
    ∀ m : ℕ, ((Polynomial.X + Polynomial.C c) ^ (m + 1)).coeff m = ((m + 1 : ℕ) : ℚ) * c
  | 0 => by simp
  | m + 1 => by
    have hmon : (Polynomial.X + Polynomial.C c).Monic := Polynomial.monic_X_add_C c
    have hpow_mon : ((Polynomial.X + Polynomial.C c) ^ (m + 1)).Monic := hmon.pow (m + 1)
    have hdeg_pow : ((Polynomial.X + Polynomial.C c) ^ (m + 1)).natDegree = m + 1 := by
      rw [hmon.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    have hmon_coeff : ((Polynomial.X + Polynomial.C c) ^ (m + 1)).coeff (m + 1) = 1 := by
      rw [← hpow_mon.leadingCoeff, Polynomial.leadingCoeff, hdeg_pow]
    rw [pow_succ, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_X,
      Polynomial.coeff_mul_C, coeff_X_add_C_pow_pred c m, hmon_coeff]
    push_cast; ring

private lemma coeff_comp_X_add_C_pred {P : Polynomial ℚ} (hmon : P.Monic)
    (hdeg : 1 ≤ P.natDegree) (c : ℚ) :
    (P.comp (Polynomial.X + Polynomial.C c)).coeff (P.natDegree - 1) =
      P.coeff (P.natDegree - 1) + (P.natDegree : ℚ) * c := by
  set m : ℕ := P.natDegree - 1
  have hm_succ : P.natDegree = m + 1 := by omega
  have hP_sum : P = ∑ i ∈ Finset.range (m + 2), Polynomial.C (P.coeff i) * Polynomial.X ^ i := by
    simpa [hm_succ] using Polynomial.as_sum_range_C_mul_X_pow P
  have hcomp : P.comp (Polynomial.X + Polynomial.C c) =
      (∑ i ∈ Finset.range m, Polynomial.C (P.coeff i) * (Polynomial.X + Polynomial.C c) ^ i) +
        Polynomial.C (P.coeff m) * (Polynomial.X + Polynomial.C c) ^ m +
        Polynomial.C (P.coeff (m + 1)) * (Polynomial.X + Polynomial.C c) ^ (m + 1) := by
    conv_lhs => rw [hP_sum]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp [Polynomial.add_comp, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp]
  have hXc_mon : (Polynomial.X + Polynomial.C c).Monic := Polynomial.monic_X_add_C c
  have hlow_zero : (∑ i ∈ Finset.range m,
      Polynomial.C (P.coeff i) * (Polynomial.X + Polynomial.C c) ^ i).coeff m = 0 := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul]
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hdeg_i : ((Polynomial.X + Polynomial.C c) ^ i).natDegree = i := by
      rw [hXc_mon.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_i.trans_lt hi_lt), mul_zero]
  have hmid : (Polynomial.C (P.coeff m) * (Polynomial.X + Polynomial.C c) ^ m).coeff m =
      P.coeff m := by
    rw [Polynomial.coeff_C_mul]
    have hpow_m : ((Polynomial.X + Polynomial.C c) ^ m).Monic := hXc_mon.pow m
    have hdeg_m : ((Polynomial.X + Polynomial.C c) ^ m).natDegree = m := by
      rw [hXc_mon.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    have h1 : ((Polynomial.X + Polynomial.C c) ^ m).coeff m = 1 := by
      rw [← hpow_m.leadingCoeff, Polynomial.leadingCoeff, hdeg_m]
    rw [h1, mul_one]
  have htop_lc : P.coeff (m + 1) = 1 := by
    rw [← hmon.leadingCoeff, Polynomial.leadingCoeff, hm_succ]
  have htop : (Polynomial.C (P.coeff (m + 1)) * (Polynomial.X + Polynomial.C c) ^ (m + 1)).coeff m =
      ((m + 1 : ℕ) : ℚ) * c := by
    rw [htop_lc, map_one, one_mul, coeff_X_add_C_pow_pred c m]
  change (P.comp (Polynomial.X + Polynomial.C c)).coeff m = P.coeff m + (P.natDegree : ℚ) * c
  rw [hcomp, Polynomial.coeff_add, Polynomial.coeff_add, hlow_zero, zero_add, hmid, htop, hm_succ]

private lemma comp_X_add_sub_cancel (P : Polynomial ℚ) (c : ℚ) :
    (P.comp (Polynomial.X + Polynomial.C c)).comp (Polynomial.X - Polynomial.C c) = P := by
  rw [Polynomial.comp_assoc]
  have hinner : (Polynomial.X + Polynomial.C c).comp (Polynomial.X - Polynomial.C c) =
      Polynomial.X := by simp [Polynomial.add_comp]
  rw [hinner, Polynomial.comp_X]

private lemma comp_X_sub_add_cancel (P : Polynomial ℚ) (c : ℚ) :
    (P.comp (Polynomial.X - Polynomial.C c)).comp (Polynomial.X + Polynomial.C c) = P := by
  rw [Polynomial.comp_assoc]
  have hinner : (Polynomial.X - Polynomial.C c).comp (Polynomial.X + Polynomial.C c) =
      Polynomial.X := by simp [Polynomial.sub_comp]
  rw [hinner, Polynomial.comp_X]

private lemma irreducible_comp_X_sub_C {P : Polynomial ℚ} (hP : Irreducible P) (c : ℚ) :
    Irreducible (P.comp (Polynomial.X - Polynomial.C c)) := by
  have hdeg : (P.comp (Polynomial.X - Polynomial.C c)).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]
  refine ⟨Polynomial.not_isUnit_of_natDegree_pos _ (hdeg.symm ▸ hP.natDegree_pos), ?_⟩
  intro A B hAB
  have hAB_comp := congrArg (fun Q : Polynomial ℚ ↦ Q.comp (Polynomial.X + Polynomial.C c)) hAB
  rw [comp_X_sub_add_cancel, Polynomial.mul_comp] at hAB_comp
  rcases hP.isUnit_or_isUnit hAB_comp with hu | hu
  · left
    obtain ⟨U, hU⟩ := isUnit_iff_exists_inv.mp hu
    refine isUnit_iff_exists_inv.mpr ⟨U.comp (Polynomial.X - Polynomial.C c), ?_⟩
    have h1 := congrArg (fun Q : Polynomial ℚ ↦ Q.comp (Polynomial.X - Polynomial.C c)) hU
    simpa [Polynomial.mul_comp, comp_X_add_sub_cancel] using h1
  · right
    obtain ⟨U, hU⟩ := isUnit_iff_exists_inv.mp hu
    refine isUnit_iff_exists_inv.mpr ⟨U.comp (Polynomial.X - Polynomial.C c), ?_⟩
    have h1 := congrArg (fun Q : Polynomial ℚ ↦ Q.comp (Polynomial.X - Polynomial.C c)) hU
    simpa [Polynomial.mul_comp, comp_X_add_sub_cancel] using h1

private lemma finite_shiftOverlapSet {G : Polynomial ℤ} (hdeg : 1 ≤ G.natDegree) :
    (shiftOverlapSet G).Finite := by
  classical
  set G_Q : Polynomial ℚ := G.map (Int.castRingHom ℚ)
  have hG_deg : G_Q.natDegree = G.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective G
  have hG_ne : G_Q ≠ 0 := fun h ↦ by simp [h] at hG_deg; omega
  set S_fac : Finset (Polynomial ℚ) := (UniqueFactorizationMonoid.normalizedFactors G_Q).toFinset
  let shiftVal : Polynomial ℚ × Polynomial ℚ → ℚ := fun pq ↦
    (pq.1.coeff (pq.1.natDegree - 1) - pq.2.coeff (pq.1.natDegree - 1)) / (pq.1.natDegree : ℚ)
  set Im : Finset ℚ := (S_fac ×ˢ S_fac).image shiftVal
  refine Set.Finite.of_finite_image (f := fun s : ℤ ↦ (s : ℚ)) (Im.finite_toSet.subset ?_)
    (fun _ _ _ _ h ↦ Int.cast_injective h)
  rintro _ ⟨s, hs, rfl⟩
  have hnot_coprime : ¬ IsCoprime G_Q (G_Q.comp (Polynomial.X + Polynomial.C (s : ℚ))) := hs
  set g := EuclideanDomain.gcd G_Q (G_Q.comp (Polynomial.X + Polynomial.C (s : ℚ)))
  have hg_dvd1 : g ∣ G_Q := EuclideanDomain.gcd_dvd_left _ _
  have hg_dvd2 : g ∣ G_Q.comp (Polynomial.X + Polynomial.C (s : ℚ)) :=
    EuclideanDomain.gcd_dvd_right _ _
  have hg_ne : g ≠ 0 := fun h0 ↦ hG_ne (zero_dvd_iff.mp (h0 ▸ hg_dvd1))
  have hg_not_unit : ¬ IsUnit g := fun hu ↦ hnot_coprime <| by
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
    refine ⟨w * EuclideanDomain.gcdA G_Q (G_Q.comp (Polynomial.X + Polynomial.C (s : ℚ))),
      w * EuclideanDomain.gcdB G_Q (G_Q.comp (Polynomial.X + Polynomial.C (s : ℚ))), ?_⟩
    have hbez := EuclideanDomain.gcd_eq_gcd_ab G_Q
      (G_Q.comp (Polynomial.X + Polynomial.C (s : ℚ)))
    calc w * EuclideanDomain.gcdA G_Q _ * G_Q +
          w * EuclideanDomain.gcdB G_Q _ * (G_Q.comp (Polynomial.X + Polynomial.C (s : ℚ)))
        = w * (G_Q * EuclideanDomain.gcdA G_Q _ +
            (G_Q.comp (Polynomial.X + Polynomial.C (s : ℚ))) * EuclideanDomain.gcdB G_Q _) := by
          ring
      _ = w * g := by rw [← hbez]
      _ = 1 := by rw [mul_comm, hw]
  obtain ⟨P, hP_irr, hP_dvd_g⟩ := WfDvdMonoid.exists_irreducible_factor hg_not_unit hg_ne
  set P₁ : Polynomial ℚ := normalize P
  have hP₁_assoc : Associated P P₁ := (normalize_associated P).symm
  have hP₁_irr : Irreducible P₁ := hP₁_assoc.irreducible hP_irr
  have hP₁_mon : P₁.Monic := Polynomial.monic_normalize hP_irr.ne_zero
  have hP₁_dvd1 : P₁ ∣ G_Q := hP₁_assoc.symm.dvd.trans (hP_dvd_g.trans hg_dvd1)
  have hP₁_dvd2 : P₁ ∣ G_Q.comp (Polynomial.X + Polynomial.C (s : ℚ)) :=
    hP₁_assoc.symm.dvd.trans (hP_dvd_g.trans hg_dvd2)
  have hP₁_mem : P₁ ∈ S_fac := Multiset.mem_toFinset.mpr
    ((Polynomial.mem_normalizedFactors_iff hG_ne).mpr ⟨hP₁_irr, hP₁_mon, hP₁_dvd1⟩)
  set P₂ : Polynomial ℚ := P₁.comp (Polynomial.X - Polynomial.C (s : ℚ))
  have hP₂_mon : P₂.Monic :=
    hP₁_mon.comp (Polynomial.monic_X_sub_C (s : ℚ))
      (by rw [Polynomial.natDegree_X_sub_C]; decide)
  have hP₂_irr : Irreducible P₂ := irreducible_comp_X_sub_C hP₁_irr (s : ℚ)
  have hP₂_dvd : P₂ ∣ G_Q := by
    obtain ⟨Q₁, hQ₁⟩ := hP₁_dvd2
    refine ⟨Q₁.comp (Polynomial.X - Polynomial.C (s : ℚ)), ?_⟩
    have hcomp := congrArg (fun R : Polynomial ℚ ↦ R.comp (Polynomial.X - Polynomial.C (s : ℚ)))
      hQ₁
    rw [comp_X_add_sub_cancel, Polynomial.mul_comp] at hcomp
    exact hcomp
  have hP₂_mem : P₂ ∈ S_fac := Multiset.mem_toFinset.mpr
    ((Polynomial.mem_normalizedFactors_iff hG_ne).mpr ⟨hP₂_irr, hP₂_mon, hP₂_dvd⟩)
  have hP₁_deg : 1 ≤ P₁.natDegree := hP₁_irr.natDegree_pos
  have hcoeff : P₂.coeff (P₁.natDegree - 1) =
      P₁.coeff (P₁.natDegree - 1) + (P₁.natDegree : ℚ) * (-(s : ℚ)) := by
    have hsub_eq : Polynomial.X - Polynomial.C (s : ℚ) =
        Polynomial.X + Polynomial.C (-(s : ℚ)) := by simp [sub_eq_add_neg]
    dsimp only [P₂]; rw [hsub_eq]
    exact coeff_comp_X_add_C_pred hP₁_mon hP₁_deg (-(s : ℚ))
  have hd_ne : (P₁.natDegree : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(P₁, P₂),
    Finset.mem_product.mpr ⟨hP₁_mem, hP₂_mem⟩, ?_⟩)
  dsimp only [shiftVal]
  rw [hcoeff, div_eq_iff hd_ne]; ring

private lemma exists_bezout_bound_of_notMem_shiftOverlapSet {G : Polynomial ℤ} {s : ℤ}
    (hs : s ∉ shiftOverlapSet G) :
    ∃ R_s : ℕ, 1 ≤ R_s ∧ ∀ p : ℕ, R_s < p → ∀ a : ℤ,
      (p : ℤ) ∣ G.eval a → ¬ ((p : ℤ) ∣ G.eval (a + s)) := by
  obtain ⟨u_Q, v_Q, hbez_Q⟩ := not_not.mp hs
  set d₁ : ℕ := ratPolyDenomProd u_Q
  set d₂ : ℕ := ratPolyDenomProd v_Q
  have hd₁_pos : 0 < d₁ := ratPolyDenomProd_pos u_Q
  have hd₂_pos : 0 < d₂ := ratPolyDenomProd_pos v_Q
  set U_s : Polynomial ℤ := Polynomial.C (d₂ : ℤ) * clearRatPolyDenom u_Q
  set V_s : Polynomial ℤ := Polynomial.C (d₁ : ℤ) * clearRatPolyDenom v_Q
  set R_s : ℕ := d₁ * d₂
  have hR_pos : 1 ≤ R_s := Nat.mul_pos hd₁_pos hd₂_pos
  have hpoly_eq : U_s * G + V_s * G.comp (Polynomial.X + Polynomial.C s) =
      Polynomial.C (R_s : ℤ) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    have hcomp_map : (G.comp (Polynomial.X + Polynomial.C s)).map (Int.castRingHom ℚ) =
        (G.map (Int.castRingHom ℚ)).comp (Polynomial.X + Polynomial.C (s : ℚ)) := by
      simp [Polynomial.map_comp]
    dsimp only [U_s, V_s]
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
      map_clearRatPolyDenom, map_clearRatPolyDenom, hcomp_map]
    simp only [eq_intCast, R_s, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    calc Polynomial.C (d₂ : ℚ) * (Polynomial.C (d₁ : ℚ) * u_Q) * G.map (Int.castRingHom ℚ) +
          Polynomial.C (d₁ : ℚ) * (Polynomial.C (d₂ : ℚ) * v_Q) *
            (G.map (Int.castRingHom ℚ)).comp (Polynomial.X + Polynomial.C (s : ℚ))
        = Polynomial.C (d₁ : ℚ) * Polynomial.C (d₂ : ℚ) *
            (u_Q * G.map (Int.castRingHom ℚ) +
              v_Q * (G.map (Int.castRingHom ℚ)).comp (Polynomial.X + Polynomial.C (s : ℚ))) := by
          ring
      _ = Polynomial.C (d₁ : ℚ) * Polynomial.C (d₂ : ℚ) * 1 := by rw [hbez_Q]
      _ = Polynomial.C ((d₁ : ℚ) * (d₂ : ℚ)) := by rw [mul_one, Polynomial.C_mul]
  refine ⟨R_s, hR_pos, fun p hp a hdvd1 hdvd2 ↦ ?_⟩
  have heval := congrArg (Polynomial.eval a) hpoly_eq
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_X,
    Polynomial.eval_C] at heval
  have hdvd_R : (p : ℤ) ∣ (R_s : ℤ) := by
    rw [← heval]; exact dvd_add (hdvd1.mul_left _) (hdvd2.mul_left _)
  exact absurd (Nat.le_of_dvd hR_pos (Int.ofNat_dvd.mp hdvd_R)) (by omega)

end ShiftOverlap

/-! ### Chinese Remainder Theorem Block Construction and Main Density Theorems -/

section BlockAndDensity

private lemma prod_le_prod_of_subset_primes {s t : Finset ℕ} (hst : s ⊆ t)
    (ht : ∀ p ∈ t, p.Prime) :
    ∏ p ∈ t, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ)) := by
  classical
  rw [← Finset.prod_sdiff hst]
  have hs_nn : 0 ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ)) := Finset.prod_nonneg fun p hp ↦ by
    have hpr := ht p (hst hp)
    linarith [div_le_one_of_le₀ (by exact_mod_cast hpr.one_le : (1 : ℝ) ≤ p)
      (Nat.cast_pos.mpr hpr.pos).le]
  have hdiff_le : ∏ p ∈ t \ s, (1 - 1 / (p : ℝ)) ≤ 1 :=
    Finset.prod_le_one₀ (fun p hp ↦ by
      have hpr := ht p (Finset.sdiff_subset hp)
      linarith [div_le_one_of_le₀ (by exact_mod_cast hpr.one_le : (1 : ℝ) ≤ p)
        (Nat.cast_pos.mpr hpr.pos).le])
      (fun _ _ ↦ sub_le_self _ (by positivity))
  exact (mul_le_mul_of_nonneg_right hdiff_le hs_nn).trans_eq (one_mul _)

private lemma exists_disjoint_polyRootPrime_sets {G : Polynomial ℤ} (hdeg : 1 ≤ G.natDegree)
    (B₀ : ℕ) {a : ℕ → ℝ} (ha_le : ∀ k : ℕ, 1 ≤ k → a k ≤ 1)
    {ε₀ : ℝ} (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 1) :
    ∀ K : ℕ, ∃ P : ℕ → Finset ℕ,
      (∀ k ∈ Finset.Icc 1 K,
        (∀ p ∈ P k, p ∈ polyRootPrimes G ∧ B₀ < p) ∧
        a k * (∏ p ∈ P k, (1 - 1 / (p : ℝ))) ≤ ε₀ ∧
        ε₀ / 2 ≤ ∏ p ∈ P k, (1 - 1 / (p : ℝ))) ∧
      (∀ k₁ ∈ Finset.Icc 1 K, ∀ k₂ ∈ Finset.Icc 1 K, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂))
  | 0 => ⟨fun _ ↦ ∅, by simp, by simp⟩
  | K + 1 => by
    classical
    obtain ⟨P, hP_props, hP_disj⟩ :=
      exists_disjoint_polyRootPrime_sets hdeg B₀ ha_le hε₀_pos hε₀_le K
    set B_prev : ℕ := max B₀ (((Finset.Icc 1 K).biUnion P).sup id)
    obtain ⟨P_next, hnext_mem, hnext_ub, hnext_lb⟩ :=
      exists_finset_polyRootPrimes_sandwich hdeg B_prev
        (ha_le (K + 1) (by omega)) hε₀_pos hε₀_le
    let P' : ℕ → Finset ℕ := fun k ↦ if k = K + 1 then P_next else P k
    have hdisj_next : ∀ k ∈ Finset.Icc 1 K, Disjoint (P k) P_next := fun k hk ↦
      Finset.disjoint_left.mpr fun p hp_k hp_next ↦ by
        have hp_le : p ≤ B_prev :=
          (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨k, hk, hp_k⟩)).trans
            (le_max_right B₀ _)
        exact absurd (hnext_mem p hp_next).2 (by omega)
    refine ⟨P', fun k hk ↦ ?_, fun k₁ hk₁ k₂ hk₂ hne ↦ ?_⟩
    · have hk_split : k ∈ Finset.Icc 1 K ∨ k = K + 1 := by rw [Finset.mem_Icc] at hk ⊢; omega
      rcases hk_split with hk_old | rfl
      · have hk_ne : k ≠ K + 1 := by rw [Finset.mem_Icc] at hk_old; omega
        dsimp only [P']; rw [ite_eq_right hk_ne]; exact hP_props k hk_old
      · dsimp only [P']; rw [ite_eq_left rfl]
        exact ⟨fun p hp ↦ ⟨(hnext_mem p hp).1, (le_max_left B₀ _).trans_lt (hnext_mem p hp).2⟩,
          hnext_ub, hnext_lb⟩
    · have hs₁ : k₁ ∈ Finset.Icc 1 K ∨ k₁ = K + 1 := by rw [Finset.mem_Icc] at hk₁ ⊢; omega
      have hs₂ : k₂ ∈ Finset.Icc 1 K ∨ k₂ = K + 1 := by rw [Finset.mem_Icc] at hk₂ ⊢; omega
      dsimp only [P']
      rcases hs₁ with h₁_old | rfl <;> rcases hs₂ with h₂_old | rfl
      · have h1ne : k₁ ≠ K + 1 := by rw [Finset.mem_Icc] at h₁_old; omega
        have h2ne : k₂ ≠ K + 1 := by rw [Finset.mem_Icc] at h₂_old; omega
        rw [ite_eq_right h1ne, ite_eq_right h2ne]
        exact hP_disj k₁ h₁_old k₂ h₂_old hne
      · rw [ite_eq_right hne, ite_eq_left rfl]; exact hdisj_next k₁ h₁_old
      · rw [ite_eq_left rfl, ite_eq_right hne.symm]; exact (hdisj_next k₂ h₂_old).symm
      · exact (hne rfl).elim

private lemma exists_avoiding_residue {G : Polynomial ℤ} (hdeg : 1 ≤ G.natDegree)
    {H p : ℕ} (hp : p.Prime) (hp_deg : G.natDegree * H < p) (hp_lc : G.leadingCoeff.natAbs < p) :
    ∃ b : ℤ, ∀ h ∈ Finset.Icc 1 H, ¬ ((p : ℤ) ∣ G.eval (b + (h : ℤ))) := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  set φ_p := Int.castRingHom (ZMod p)
  set g_p : Polynomial (ZMod p) := G.map φ_p
  have hG_ne : G ≠ 0 := by rintro rfl; simp at hdeg
  have hlc_pos : 1 ≤ G.leadingCoeff.natAbs :=
    Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hG_ne))
  have hlc_ndvd : ¬ ((p : ℤ) ∣ G.leadingCoeff) := fun hdvd ↦
    absurd (Nat.le_of_dvd hlc_pos (Int.ofNat_dvd_left.mp hdvd)) (by omega)
  have hφ_lc : φ_p G.leadingCoeff ≠ 0 := by
    simpa [φ_p, ZMod.intCast_zmod_eq_zero_iff_dvd] using hlc_ndvd
  have hgp_deg : g_p.natDegree = G.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ_p hφ_lc
  have hgp_ne : g_p ≠ 0 := fun h0 ↦ by simp [h0] at hgp_deg; omega
  let badH : ℕ → Finset (ZMod p) := fun h ↦
    g_p.roots.toFinset.image fun r : ZMod p ↦ r - (h : ZMod p)
  set Bad : Finset (ZMod p) := (Finset.Icc 1 H).biUnion badH
  have hcard_Bad : Bad.card < (Finset.univ : Finset (ZMod p)).card := by
    have hcard_each : ∀ h ∈ Finset.Icc 1 H, (badH h).card ≤ G.natDegree := fun h _ ↦
      Finset.card_image_le.trans ((Multiset.toFinset_card_le g_p.roots).trans
        ((Polynomial.card_roots' g_p).trans_eq hgp_deg))
    have hbi : Bad.card ≤ G.natDegree * H := by
      refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum hcard_each).trans_eq ?_)
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_comm]
      by_cases hH0 : H = 0 <;> simp [hH0]
    rw [Finset.card_univ, ZMod.card p]; omega
  have hsdiff_ne : ((Finset.univ : Finset (ZMod p)) \ Bad).Nonempty := by
    by_contra! hemp
    exact hcard_Bad.not_ge (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp))
  obtain ⟨x₀, hx₀⟩ := hsdiff_ne
  refine ⟨(x₀.val : ℤ), fun h hh hdvd ↦ (Finset.mem_sdiff.mp hx₀).2 ?_⟩
  have hev0 : g_p.eval (x₀ + (h : ZMod p)) = 0 := by
    have hcast : ((G.eval ((x₀.val : ℤ) + (h : ℤ)) : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd
    have heval_map : g_p.eval (x₀ + (h : ZMod p)) = φ_p (G.eval ((x₀.val : ℤ) + (h : ℤ))) := by
      rw [Polynomial.eval_map, ← Polynomial.eval₂_at_apply φ_p]; congr 1; simp
    simpa [φ_p] using heval_map.trans hcast
  exact Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_image.mpr
    ⟨x₀ + (h : ZMod p), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hgp_ne).mpr hev0),
      by ring⟩⟩

private lemma exists_nat_modEq_finset_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (target : ℕ → ℤ) :
    ∃ r : ℕ, ∀ p ∈ S, (r : ℤ) ≡ target p [ZMOD (p : ℤ)] := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p s hp_not ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_pr : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨r_s, hr_s⟩ := ih hs_pr
    set M_s : ℕ := ∏ q ∈ s, q
    have hcop : p.Coprime M_s :=
      Nat.Coprime.prod_right fun q hq ↦
        (Nat.coprime_primes hp (hs_pr q hq)).mpr fun heq ↦ hp_not (heq ▸ hq)
    set t_p : ℕ := (target p % (p : ℤ)).toNat
    have hp_int_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
    have htp_eq : (t_p : ℤ) = target p % (p : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg (target p) hp_int_pos.ne')
    set crt := Nat.chineseRemainder hcop t_p r_s
    refine ⟨crt.1, fun q hq ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hq_s
    · exact (Int.natCast_modEq_iff.mpr crt.2.1).trans
        (htp_eq ▸ Int.mod_modEq (target q) (q : ℤ))
    · exact (Int.natCast_modEq_iff.mpr (crt.2.2.of_dvd (Finset.dvd_prod_of_mem id hq_s))).trans
        (hr_s q hq_s)

private lemma exists_crt_shift_primeFactors {G : Polynomial ℤ} (hdeg : 1 ≤ G.natDegree)
    (hpos : ∀ m : ℕ, 1 ≤ m → 0 < G.eval (m : ℤ)) {H B₀ L : ℕ}
    (hB₀_deg : G.natDegree * H < B₀) (hB₀_lc : G.leadingCoeff.natAbs < B₀)
    (hB₀_eval : ∀ h ∈ Finset.Icc 1 H, (G.eval (h : ℤ)).toNat ≤ B₀) {E_fin : Finset ℤ}
    (hB₀_bez : ∀ s ∈ Finset.Icc (-(H : ℤ)) (H : ℤ), s ∉ E_fin → ∀ p : ℕ, B₀ < p →
      ∀ a : ℤ, (p : ℤ) ∣ G.eval a → ¬ ((p : ℤ) ∣ G.eval (a + s)))
    {P : ℕ → Finset ℕ}
    (hP_mem : ∀ k ∈ Finset.Icc 1 H, ∀ p ∈ P k, p ∈ polyRootPrimes G ∧ B₀ < p)
    (hP_disj : ∀ k₁ ∈ Finset.Icc 1 H, ∀ k₂ ∈ Finset.Icc 1 H, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂))
    (hB₀_lt_L : B₀ < L)
    (hP_le_L : ∀ k ∈ Finset.Icc 1 H, ∀ p ∈ P k, p ≤ L) :
    ∃ m : ℕ, (∏ p ∈ Nat.primesLE L, p) ≤ m ∧ m ≤ 2 * (∏ p ∈ Nat.primesLE L, p) ∧
      ∀ h ∈ Finset.Icc 1 H,
        let N := (G.eval ((m + h : ℕ) : ℤ)).toNat
        N.primeFactors.filter (· ≤ B₀) = (G.eval (h : ℤ)).toNat.primeFactors ∧
        P h ⊆ N.primeFactors.filter (fun p ↦ B₀ < p ∧ p ≤ L) ∧
        N.primeFactors.filter (fun p ↦ B₀ < p ∧ p ≤ L) ⊆
          ((Finset.Icc 1 H).filter (fun k : ℕ ↦ ((h : ℤ) - (k : ℤ)) ∈ E_fin)).biUnion P := by
  classical
  let rootWitness : ℕ → ℤ := fun p ↦
    if hp : p ∈ polyRootPrimes G then (mem_polyRootPrimes_iff.mp hp).2.choose else 0
  let avoidWitness : ℕ → ℤ := fun p ↦
    if hp : p.Prime ∧ B₀ < p then
      (exists_avoiding_residue hdeg hp.1 (hB₀_deg.trans hp.2) (hB₀_lc.trans hp.2)).choose
    else 0
  let target : ℕ → ℤ := fun p ↦
    if p ≤ B₀ then 0
    else if hk : ∃ k ∈ Finset.Icc 1 H, p ∈ P k then rootWitness p - (hk.choose : ℤ)
    else avoidWitness p
  obtain ⟨r₀, hr₀⟩ := exists_nat_modEq_finset_primes (Nat.primesLE L)
    (fun p hp ↦ Nat.prime_of_mem_primesLE hp) target
  set R_L : ℕ := ∏ p ∈ Nat.primesLE L, p
  have hRL_pos : 0 < R_L := Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primesLE hp).pos
  set m : ℕ := R_L + r₀ % R_L
  have hm_ge : R_L ≤ m := Nat.le_add_right _ _
  have hm_le : m ≤ 2 * R_L := by have := Nat.mod_lt r₀ hRL_pos; omega
  have hm_mod : ∀ p ∈ Nat.primesLE L, (m : ℤ) ≡ target p [ZMOD (p : ℤ)] := by
    intro p hp
    have h1 : R_L + r₀ % R_L ≡ 0 + r₀ % R_L [MOD R_L] :=
      (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).add_right (r₀ % R_L)
    have h2 : 0 + r₀ % R_L ≡ r₀ [MOD R_L] := by rw [zero_add, Nat.ModEq, Nat.mod_mod]
    exact (Int.natCast_modEq_iff.mpr ((h1.trans h2).of_dvd
      (Finset.dvd_prod_of_mem id hp))).trans (hr₀ p hp)
  refine ⟨m, hm_ge, hm_le, fun h hh ↦ ?_⟩
  rcases Finset.mem_Icc.mp hh with ⟨hh1, hhH⟩
  have hGmh_pos : 0 < G.eval ((m + h : ℕ) : ℤ) := hpos (m + h) (by omega)
  set N : ℕ := (G.eval ((m + h : ℕ) : ℤ)).toNat
  have hN_int : (N : ℤ) = G.eval ((m + h : ℕ) : ℤ) := Int.toNat_of_nonneg hGmh_pos.le
  have hN1 : 1 ≤ N := by omega
  have hGh_pos : 0 < G.eval (h : ℤ) := hpos h hh1
  set N_h : ℕ := (G.eval (h : ℤ)).toNat
  have hNh_int : (N_h : ℤ) = G.eval (h : ℤ) := Int.toNat_of_nonneg hGh_pos.le
  have hNh1 : 1 ≤ N_h := by omega
  refine ⟨?_, ?_, ?_⟩
  · -- Small primes ≤ B₀
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    have hsmall_dvd : p.Prime → p ≤ B₀ → ((p : ℤ) ∣ (N : ℤ) ↔ (p : ℤ) ∣ (N_h : ℤ)) := by
      intro hp_pr hp_le
      have hm_p := hm_mod p (Nat.mem_primesLE.mpr ⟨hp_le.trans hB₀_lt_L.le, hp_pr⟩)
      dsimp only [target] at hm_p; rw [ite_eq_left hp_le] at hm_p
      have hp_dvd_m : (p : ℤ) ∣ (m : ℤ) := Int.modEq_zero_iff_dvd.mp hm_p
      have hsub := Polynomial.sub_dvd_eval_sub ((m + h : ℕ) : ℤ) (h : ℤ) G
      have hdiff_eq : ((m + h : ℕ) : ℤ) - (h : ℤ) = (m : ℤ) := by push_cast; ring
      rw [hdiff_eq] at hsub
      have hdvd_diff : (p : ℤ) ∣ (N : ℤ) - (N_h : ℤ) := by
        rw [hN_int, hNh_int]; exact hp_dvd_m.trans hsub
      exact ⟨fun hd ↦ (dvd_sub_right hd).mp hdvd_diff, fun hd ↦ (dvd_sub_left hd).mp hdvd_diff⟩
    exact ⟨fun ⟨⟨hp_pr, hdvd, _⟩, hp_le⟩ ↦ ⟨hp_pr,
        Int.ofNat_dvd.mp ((hsmall_dvd hp_pr hp_le).mp (Int.ofNat_dvd.mpr hdvd)), by omega⟩,
      fun ⟨hp_pr, hdvd, _⟩ ↦ by
        have hp_le : p ≤ B₀ := (Nat.le_of_dvd hNh1 hdvd).trans (hB₀_eval h hh)
        exact ⟨⟨hp_pr, Int.ofNat_dvd.mp ((hsmall_dvd hp_pr hp_le).mpr (Int.ofNat_dvd.mpr hdvd)),
          by omega⟩, hp_le⟩⟩
  · -- P h ⊆ S_mid
    intro p hp_Ph
    obtain ⟨hp_root, hp_gt_B₀⟩ := hP_mem h hh p hp_Ph
    have hp_pr := (mem_polyRootPrimes_iff.mp hp_root).1
    have hp_le_L : p ≤ L := hP_le_L h hh p hp_Ph
    have hm_p := hm_mod p (Nat.mem_primesLE.mpr ⟨hp_le_L, hp_pr⟩)
    have hex_k : ∃ k ∈ Finset.Icc 1 H, p ∈ P k := ⟨h, hh, hp_Ph⟩
    dsimp only [target] at hm_p
    rw [ite_eq_right (by omega : ¬ p ≤ B₀), dite_eq_left hex_k] at hm_p
    have hk_eq : hex_k.choose = h := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (hP_disj hex_k.choose hex_k.choose_spec.1 h hh hne) hex_k.choose_spec.2 hp_Ph
    rw [hk_eq] at hm_p
    have ha_p_dvd : (p : ℤ) ∣ G.eval (rootWitness p) := by
      dsimp only [rootWitness]; rw [dite_eq_left hp_root]
      exact (mem_polyRootPrimes_iff.mp hp_root).2.choose_spec
    have hm_plus_h : ((m + h : ℕ) : ℤ) ≡ rootWitness p [ZMOD (p : ℤ)] := by
      have hadd := hm_p.add_right (h : ℤ)
      have hrhs : rootWitness p - (h : ℤ) + (h : ℤ) = rootWitness p := by ring
      have hlhs : (m : ℤ) + (h : ℤ) = ((m + h : ℕ) : ℤ) := by push_cast; rfl
      rwa [hrhs, hlhs] at hadd
    have hdvd_diff : (p : ℤ) ∣ G.eval ((m + h : ℕ) : ℤ) - G.eval (rootWitness p) :=
      (Int.modEq_iff_dvd.mp hm_plus_h.symm).trans
        (Polynomial.sub_dvd_eval_sub ((m + h : ℕ) : ℤ) (rootWitness p) G)
    have hdvd_N : (p : ℤ) ∣ (N : ℤ) := hN_int ▸ (dvd_sub_left ha_p_dvd).mp hdvd_diff
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, Int.ofNat_dvd.mp hdvd_N, by omega⟩, hp_gt_B₀, hp_le_L⟩
  · -- S_mid ⊆ biUnion over k with h - k ∈ E_fin
    intro p hp_mid
    rcases Finset.mem_filter.mp hp_mid with ⟨hp_pf, hp_gt_B₀, hp_le_L⟩
    rcases Nat.mem_primeFactors.mp hp_pf with ⟨hp_pr, hp_dvd_N, _⟩
    have hp_dvd_Gmh : (p : ℤ) ∣ G.eval ((m + h : ℕ) : ℤ) := hN_int ▸ Int.ofNat_dvd.mpr hp_dvd_N
    have hm_p := hm_mod p (Nat.mem_primesLE.mpr ⟨hp_le_L, hp_pr⟩)
    dsimp only [target] at hm_p
    rw [ite_eq_right (by omega : ¬ p ≤ B₀)] at hm_p
    by_cases hex_k : ∃ k ∈ Finset.Icc 1 H, p ∈ P k
    · rw [dite_eq_left hex_k] at hm_p
      set k := hex_k.choose
      obtain ⟨hk_Icc, hp_Pk⟩ := hex_k.choose_spec
      have hp_root : p ∈ polyRootPrimes G := (hP_mem k hk_Icc p hp_Pk).1
      have ha_p_dvd : (p : ℤ) ∣ G.eval (rootWitness p) := by
        dsimp only [rootWitness]; rw [dite_eq_left hp_root]
        exact (mem_polyRootPrimes_iff.mp hp_root).2.choose_spec
      have hm_cong : ((m + h : ℕ) : ℤ) ≡ rootWitness p + ((h : ℤ) - (k : ℤ)) [ZMOD (p : ℤ)] := by
        have hadd := hm_p.add_right (h : ℤ)
        have hrhs : rootWitness p - (k : ℤ) + (h : ℤ) = rootWitness p + ((h : ℤ) - (k : ℤ)) := by
          ring
        have hlhs : (m : ℤ) + (h : ℤ) = ((m + h : ℕ) : ℤ) := by push_cast; rfl
        rwa [hrhs, hlhs] at hadd
      have hdvd_diff : (p : ℤ) ∣
          G.eval ((m + h : ℕ) : ℤ) - G.eval (rootWitness p + ((h : ℤ) - (k : ℤ))) :=
        (Int.modEq_iff_dvd.mp hm_cong.symm).trans
          (Polynomial.sub_dvd_eval_sub ((m + h : ℕ) : ℤ)
            (rootWitness p + ((h : ℤ) - (k : ℤ))) G)
      have hdvd_shift : (p : ℤ) ∣ G.eval (rootWitness p + ((h : ℤ) - (k : ℤ))) :=
        (dvd_sub_right hp_dvd_Gmh).mp hdvd_diff
      have hs_in_E : ((h : ℤ) - (k : ℤ)) ∈ E_fin := by
        by_contra hs_not
        rcases Finset.mem_Icc.mp hk_Icc with ⟨hk1, hkH⟩
        exact hB₀_bez ((h : ℤ) - (k : ℤ)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          hs_not p hp_gt_B₀ (rootWitness p) ha_p_dvd hdvd_shift
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨hk_Icc, hs_in_E⟩, hp_Pk⟩
    · exfalso
      rw [dite_eq_right hex_k] at hm_p
      have hp_cond : p.Prime ∧ B₀ < p := ⟨hp_pr, hp_gt_B₀⟩
      have hb_spec : ∀ j ∈ Finset.Icc 1 H, ¬ ((p : ℤ) ∣ G.eval (avoidWitness p + (j : ℤ))) := by
        dsimp only [avoidWitness]; rw [dite_eq_left hp_cond]
        exact (exists_avoiding_residue hdeg hp_pr
          (hB₀_deg.trans hp_gt_B₀) (hB₀_lc.trans hp_gt_B₀)).choose_spec
      have hm_cong : ((m + h : ℕ) : ℤ) ≡ avoidWitness p + (h : ℤ) [ZMOD (p : ℤ)] := by
        have hadd := hm_p.add_right (h : ℤ)
        have hlhs : (m : ℤ) + (h : ℤ) = ((m + h : ℕ) : ℤ) := by push_cast; rfl
        rwa [hlhs] at hadd
      have hdvd_diff : (p : ℤ) ∣ G.eval ((m + h : ℕ) : ℤ) - G.eval (avoidWitness p + (h : ℤ)) :=
        (Int.modEq_iff_dvd.mp hm_cong.symm).trans
          (Polynomial.sub_dvd_eval_sub ((m + h : ℕ) : ℤ) (avoidWitness p + (h : ℤ)) G)
      exact hb_spec h hh ((dvd_sub_right hp_dvd_Gmh).mp hdvd_diff)

private lemma prod_large_primeFactors_ge_half {G : Polynomial ℤ} (hdeg : 1 ≤ G.natDegree)
    (hpos : ∀ m : ℕ, 1 ≤ m → 0 < G.eval (m : ℤ)) {N_mert H L m h : ℕ}
    (hN_mert : ∀ n : ℕ, N_mert ≤ n →
      (1 / 2 : ℝ) ≤ ∏ p ∈ n.primeFactors.filter (fun p : ℕ ↦ (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) ≤ p),
        (1 - 1 / (p : ℝ)))
    (hL_prime : L.Prime) (hH_le_L : H ≤ L)
    (hNmert_le_L : N_mert + polyTailConst G + 1 ≤ L)
    (hKG_le_L : (max 1 (Real.log ((polyUpperConst G * 3 ^ G.natDegree : ℕ) : ℝ) +
      (G.natDegree : ℝ) * Real.log 4)) ^ 3 ≤ (L : ℝ))
    (hm_ge : (∏ p ∈ Nat.primesLE L, p) ≤ m)
    (hm_le : m ≤ 2 * (∏ p ∈ Nat.primesLE L, p))
    (hh : h ∈ Finset.Icc 1 H) :
    (1 / 2 : ℝ) ≤
      ∏ p ∈ ((G.eval ((m + h : ℕ) : ℤ)).toNat).primeFactors.filter (L < ·),
        (1 - 1 / (p : ℝ)) := by
  rcases Finset.mem_Icc.mp hh with ⟨hh1, hhH⟩
  set R_L : ℕ := ∏ p ∈ Nat.primesLE L, p
  have hRL_pos : 0 < R_L := Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primesLE hp).pos
  have hL_le_RL : L ≤ R_L :=
    Nat.le_of_dvd hRL_pos (Finset.dvd_prod_of_mem id (Nat.mem_primesLE.mpr ⟨le_rfl, hL_prime⟩))
  have hGmh_pos : 0 < G.eval ((m + h : ℕ) : ℤ) := hpos (m + h) (by omega)
  set N : ℕ := (G.eval ((m + h : ℕ) : ℤ)).toNat
  have hN_int : (N : ℤ) = G.eval ((m + h : ℕ) : ℤ) := Int.toNat_of_nonneg hGmh_pos.le
  have hN1 : 1 ≤ N := by omega
  have hN_ge_Nmert : N_mert ≤ N := by
    have hlb_int := sub_polyTailConst_le_eval hdeg hpos (n := m + h) (by omega)
    rw [← hN_int] at hlb_int; omega
  set d := G.natDegree
  set C_G := polyUpperConst G
  set K_G : ℝ := max 1 (Real.log ((C_G * 3 ^ d : ℕ) : ℝ) + (d : ℝ) * Real.log 4)
  have hlog_N_rpow_le_L : (Real.log (N : ℝ)) ^ (3 / 4 : ℝ) ≤ (L : ℝ) := by
    have hmh_le_3RL : m + h ≤ 3 * R_L := by omega
    have hN_le_int : (N : ℤ) ≤ ((C_G * 3 ^ d : ℕ) : ℤ) * (R_L : ℤ) ^ d := by
      rw [hN_int]
      have h1 := eval_le_polyUpperConst_mul_pow G (by omega : 1 ≤ ((m + h : ℕ) : ℤ))
      have h2 : ((m + h : ℕ) : ℤ) ^ d ≤ (3 * (R_L : ℤ)) ^ d :=
        pow_le_pow_left₀ (by omega) (by exact_mod_cast hmh_le_3RL) d
      calc G.eval ((m + h : ℕ) : ℤ)
          ≤ (C_G : ℤ) * ((m + h : ℕ) : ℤ) ^ d := h1
        _ ≤ (C_G : ℤ) * (3 * (R_L : ℤ)) ^ d := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg C_G)
        _ = ((C_G * 3 ^ d : ℕ) : ℤ) * (R_L : ℤ) ^ d := by push_cast; ring
    have hN_le_real : (N : ℝ) ≤ ((C_G * 3 ^ d : ℕ) : ℝ) * (R_L : ℝ) ^ d := by
      exact_mod_cast hN_le_int
    have hCG_pos : 1 ≤ C_G * 3 ^ d := Nat.mul_pos (one_le_polyUpperConst G) (pow_pos (by decide) d)
    have hlog_RL : Real.log (R_L : ℝ) ≤ Real.log 4 * (L : ℝ) := by
      have hcast_RL : (R_L : ℝ) = ∏ p ∈ Nat.primesLE L, (p : ℝ) := Nat.cast_prod _ _
      rw [hcast_RL, Real.log_prod (fun p hp ↦
        Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE hp).ne_zero),
        ← Chebyshev.theta_eq_sum_primesLE_log]
      exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg L)
    have hL1_real : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_prime.one_le
    have hlog_N_le : Real.log (N : ℝ) ≤ K_G * (L : ℝ) := by
      have h1 := Real.log_le_log (by exact_mod_cast hN1) hN_le_real
      rw [Real.log_mul (by exact_mod_cast (by omega : C_G * 3 ^ d ≠ 0)) (by positivity),
        Real.log_pow] at h1
      have h2 := mul_le_mul_of_nonneg_left hlog_RL (Nat.cast_nonneg d)
      have h3 := le_mul_of_one_le_right
        (Real.log_nonneg (by exact_mod_cast hCG_pos : (1 : ℝ) ≤ ((C_G * 3 ^ d : ℕ) : ℝ))) hL1_real
      have h4 : (Real.log ((C_G * 3 ^ d : ℕ) : ℝ) + (d : ℝ) * Real.log 4) * (L : ℝ) ≤
          K_G * (L : ℝ) := mul_le_mul_of_nonneg_right (le_max_right 1 _) (Nat.cast_nonneg L)
      linarith
    have hKG_pos : 0 < K_G := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    have hKL_pos : 0 < K_G * (L : ℝ) := by positivity
    have hrpow_KL_le_L : (K_G * (L : ℝ)) ^ (3 / 4 : ℝ) ≤ (L : ℝ) := by
      rw [← pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg L) (by decide : 4 ≠ 0),
        ← Real.rpow_natCast ((K_G * (L : ℝ)) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul hKL_pos.le]
      have hexp : (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = (3 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast, mul_pow]
      exact (mul_le_mul_of_nonneg_right hKG_le_L (by positivity)).trans_eq (by ring)
    exact (Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast hN1)) hlog_N_le
      (by norm_num)).trans hrpow_KL_le_L
  refine (hN_mert N hN_ge_Nmert).trans (prod_le_prod_of_subset_primes ?_
    (fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hp_pf, hp_gt_L⟩
  have hp_gt_real : (L : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt_L
  exact Finset.mem_filter.mpr ⟨hp_pf, hlog_N_rpow_le_L.trans hp_gt_real.le⟩

private lemma totient_div_self_eq_three_prod {N B₀ L : ℕ} (hN : 1 ≤ N) (hBL : B₀ < L) :
    (Nat.totient N : ℝ) / (N : ℝ) =
      (∏ p ∈ N.primeFactors.filter (· ≤ B₀), (1 - 1 / (p : ℝ))) *
        (∏ p ∈ N.primeFactors.filter (fun p ↦ B₀ < p ∧ p ≤ L), (1 - 1 / (p : ℝ))) *
        (∏ p ∈ N.primeFactors.filter (L < ·), (1 - 1 / (p : ℝ))) := by
  set S_small := N.primeFactors.filter (· ≤ B₀)
  set S_mid := N.primeFactors.filter fun p ↦ B₀ < p ∧ p ≤ L
  set S_large := N.primeFactors.filter (L < ·)
  have hpart : N.primeFactors = S_small ∪ (S_mid ∪ S_large) := by
    ext p; simp only [S_small, S_mid, S_large, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hp ↦ if h1 : p ≤ B₀ then Or.inl ⟨hp, h1⟩
        else if h2 : p ≤ L then Or.inr (Or.inl ⟨hp, by omega, h2⟩)
        else Or.inr (Or.inr ⟨hp, by omega⟩),
      fun hp ↦ by rcases hp with ⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩ <;> exact hp⟩
  have hdisj1 : Disjoint S_small (S_mid ∪ S_large) := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    have := (Finset.mem_filter.mp hp1).2
    rcases Finset.mem_union.mp hp2 with hm_p | hl_p
    · have := (Finset.mem_filter.mp hm_p).2.1; omega
    · have := (Finset.mem_filter.mp hl_p).2; omega
  have hdisj2 : Disjoint S_mid S_large := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
    have := (Finset.mem_filter.mp hp1).2.2; have := (Finset.mem_filter.mp hp2).2; omega
  rw [totient_div_self_eq_prod_primeFactors hN, hpart, Finset.prod_union hdisj1,
    Finset.prod_union hdisj2, mul_assoc]

/-- For every nonconstant integral polynomial $G \in \mathbb{Z}[X]$ taking positive values at
positive integers and every $\varepsilon > 0$, there exists a block of $H \ge 1$ consecutive
arguments $m + 1, \dots, m + H$ with $m \ge 1$ such that
$0 \le \varphi(G(m + h)) / G(m + h) < \varepsilon$ for all $1 \le h \le H$ and
$\sum_{h=1}^H \varphi(G(m + h)) / G(m + h) \ge 1$. -/
theorem exists_block_totient_div_eval_poly {G : Polynomial ℤ} (hdeg : 1 ≤ G.natDegree)
    (hpos : ∀ m : ℕ, 1 ≤ m → 0 < G.eval (m : ℤ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m H : ℕ, 1 ≤ m ∧ 1 ≤ H ∧
      (∀ h ∈ Finset.Icc 1 H,
        0 ≤ (Nat.totient (G.eval ((m + h : ℕ) : ℤ)).toNat : ℝ) /
            ↑(G.eval ((m + h : ℕ) : ℤ)) ∧
          (Nat.totient (G.eval ((m + h : ℕ) : ℤ)).toNat : ℝ) /
            ↑(G.eval ((m + h : ℕ) : ℤ)) < ε) ∧
      1 ≤ ∑ h ∈ Finset.Icc 1 H,
        (Nat.totient (G.eval ((m + h : ℕ) : ℤ)).toNat : ℝ) /
          ↑(G.eval ((m + h : ℕ) : ℤ)) := by
  classical
  set a : ℕ → ℝ := fun k ↦ (Nat.totient (G.eval (k : ℤ)).toNat : ℝ) / ↑(G.eval (k : ℤ))
  have ha_pos : ∀ k : ℕ, 1 ≤ k → 0 < a k := fun k hk ↦ by
    have hGk : 0 < G.eval (k : ℤ) := hpos k hk
    exact div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))) (Int.cast_pos.mpr hGk)
  have ha_le : ∀ k : ℕ, 1 ≤ k → a k ≤ 1 := fun k hk ↦ by
    have hGk : 0 < G.eval (k : ℤ) := hpos k hk
    set N_k := (G.eval (k : ℤ)).toNat
    have hNk_eq : ((G.eval (k : ℤ) : ℤ) : ℝ) = (N_k : ℝ) := by
      have : (N_k : ℤ) = G.eval (k : ℤ) := Int.toNat_of_nonneg hGk.le
      exact_mod_cast this.symm
    have hNk_pos : (0 : ℝ) < (N_k : ℝ) := by rw [← hNk_eq]; exact Int.cast_pos.mpr hGk
    dsimp only [a]; rw [hNk_eq, div_le_one hNk_pos]; exact_mod_cast Nat.totient_le N_k
  set ε₀ : ℝ := min (ε / 2) (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hε) (by norm_num)
  have hε₀_lt_ε : ε₀ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hε₀_le1 : ε₀ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hE_fin : (shiftOverlapSet G).Finite := finite_shiftOverlapSet hdeg
  set E_fin : Finset ℤ := hE_fin.toFinset
  set M_E : ℕ := E_fin.card
  set c_pen : ℝ := (1 / 2) * (ε₀ / 2) ^ M_E
  have hc_pen_pos : 0 < c_pen := by positivity
  obtain ⟨H, hH1, hH_sum⟩ := exists_sum_totient_div_eval_ge hpos (one_div_pos.mpr hc_pen_pos)
  set S_shifts : Finset ℤ := (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter fun s ↦ s ∉ E_fin
  let bezoutBound : ℤ → ℕ := fun s ↦
    if hs : s ∉ shiftOverlapSet G then
      (exists_bezout_bound_of_notMem_shiftOverlapSet hs).choose
    else 1
  set max_eval_H : ℕ := (Finset.Icc 1 H).sup fun h ↦ (G.eval (h : ℤ)).toNat
  set B₀ : ℕ := max (max (G.natDegree * H + 3) (G.leadingCoeff.natAbs + 1))
    (max max_eval_H (S_shifts.sup bezoutBound))
  obtain ⟨P, hP_props, hP_disj⟩ :=
    exists_disjoint_polyRootPrime_sets hdeg B₀ ha_le hε₀_pos hε₀_le1 H
  obtain ⟨N_mert, hN_mert⟩ := exists_prod_primeFactors_ge_log_rpow_ge
    (α := 3 / 4) (C := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  set K_G : ℝ := max 1 (Real.log ((polyUpperConst G * 3 ^ G.natDegree : ℕ) : ℝ) +
    (G.natDegree : ℝ) * Real.log 4)
  set P_max : ℕ := ((Finset.Icc 1 H).biUnion P).sup id
  set L₀ : ℕ := max (max (B₀ + 1) H)
    (max (P_max + 1) (max (N_mert + polyTailConst G + 1) (⌈K_G ^ 3⌉₊ + 2)))
  obtain ⟨L, hL_ge, hL_prime⟩ := Nat.exists_infinite_primes L₀
  have hB₀_lt_L : B₀ < L :=
    lt_of_lt_of_le (Nat.lt_succ_self B₀) (((le_max_left _ _).trans (le_max_left _ _)).trans hL_ge)
  have hH_le_L : H ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge
  have hPmax_lt_L : P_max < L :=
    lt_of_lt_of_le (Nat.lt_succ_self P_max)
      (((le_max_left _ _).trans (le_max_right _ _)).trans hL_ge)
  have hNmert_le_L : N_mert + polyTailConst G + 1 ≤ L :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge
  have hKG_le_L : K_G ^ 3 ≤ (L : ℝ) := by
    have hceil_le : ⌈K_G ^ 3⌉₊ + 2 ≤ L :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL_ge
    exact (Nat.le_ceil (K_G ^ 3)).trans (by exact_mod_cast (by omega : ⌈K_G ^ 3⌉₊ ≤ L))
  obtain ⟨m, hm_ge, hm_le, hm_pf⟩ :=
    exists_crt_shift_primeFactors hdeg hpos (H := H) (B₀ := B₀) (L := L) (E_fin := E_fin)
    (lt_of_lt_of_le (by omega : G.natDegree * H < G.natDegree * H + 3)
      ((le_max_left _ _).trans (le_max_left _ _)))
    (lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans (le_max_left _ _)))
    (fun h hh ↦ (Finset.le_sup (s := Finset.Icc 1 H)
      (f := fun k : ℕ ↦ (G.eval (k : ℤ)).toNat) hh).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
    (fun s hsIcc hs_not p hp_gt a hd1 hd2 ↦ by
      have hs_not_set : s ∉ shiftOverlapSet G := by simpa [E_fin] using hs_not
      have hR_le : bezoutBound s ≤ B₀ :=
        (Finset.le_sup (s := S_shifts) (f := bezoutBound)
          (Finset.mem_filter.mpr ⟨hsIcc, hs_not⟩)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      dsimp only [bezoutBound] at hR_le; rw [dite_eq_left hs_not_set] at hR_le
      exact (exists_bezout_bound_of_notMem_shiftOverlapSet hs_not_set).choose_spec.2
        p (hR_le.trans_lt hp_gt) a hd1 hd2)
    (fun k hk ↦ (hP_props k hk).1) hP_disj hB₀_lt_L
    (fun k hk p hp ↦ (Finset.le_sup (s := (Finset.Icc 1 H).biUnion P) (f := id)
      (Finset.mem_biUnion.mpr ⟨k, hk, hp⟩)).trans hPmax_lt_L.le)
  have hm1 : 1 ≤ m :=
    (Nat.le_of_dvd (Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primesLE hp).pos)
      (Finset.dvd_prod_of_mem id (Nat.mem_primesLE.mpr ⟨le_rfl, hL_prime⟩))).trans hm_ge |>
      hL_prime.one_le.trans
  have hterm_bounds : ∀ h ∈ Finset.Icc 1 H, a (m + h) ≤ ε₀ ∧ c_pen * a h ≤ a (m + h) := by
    intro h hh
    rcases Finset.mem_Icc.mp hh with ⟨hh1, _⟩
    obtain ⟨hS_small_eq, hPh_sub, hS_mid_sub⟩ := hm_pf h hh
    have hGmh_pos : 0 < G.eval ((m + h : ℕ) : ℤ) := hpos (m + h) (by omega)
    set N : ℕ := (G.eval ((m + h : ℕ) : ℤ)).toNat
    have hN_int : (N : ℤ) = G.eval ((m + h : ℕ) : ℤ) := Int.toNat_of_nonneg hGmh_pos.le
    set S_small : Finset ℕ := N.primeFactors.filter (· ≤ B₀)
    set S_mid : Finset ℕ := N.primeFactors.filter fun p ↦ B₀ < p ∧ p ≤ L
    set S_large : Finset ℕ := N.primeFactors.filter (L < ·)
    have ha_mh_eq : a (m + h) = (∏ p ∈ S_small, (1 - 1 / (p : ℝ))) *
        (∏ p ∈ S_mid, (1 - 1 / (p : ℝ))) * (∏ p ∈ S_large, (1 - 1 / (p : ℝ))) := by
      dsimp only [a]
      have hcast : ((G.eval ((m + h : ℕ) : ℤ) : ℤ) : ℝ) = (N : ℝ) := by
        exact_mod_cast hN_int.symm
      rw [hcast, totient_div_self_eq_three_prod (by omega : 1 ≤ N) hB₀_lt_L]
    have hGh_pos : 0 < G.eval (h : ℤ) := hpos h hh1
    have hprod_small : (∏ p ∈ S_small, (1 - 1 / (p : ℝ))) = a h := by
      rw [show S_small = (G.eval (h : ℤ)).toNat.primeFactors from hS_small_eq,
        ← totient_div_self_eq_prod_primeFactors (by omega)]
      dsimp only [a]
      have hNh_eq : ((G.eval (h : ℤ)).toNat : ℤ) = G.eval (h : ℤ) := Int.toNat_of_nonneg hGh_pos.le
      have hcast : ((G.eval (h : ℤ) : ℤ) : ℝ) = ((G.eval (h : ℤ)).toNat : ℝ) := by
        exact_mod_cast hNh_eq.symm
      rw [hcast]
    set K_h : Finset ℕ := (Finset.Icc 1 H).filter fun k : ℕ ↦ ((h : ℤ) - (k : ℤ)) ∈ E_fin
    have hKh_card : K_h.card ≤ M_E := by
      have hinj : Set.InjOn (fun k : ℕ ↦ (h : ℤ) - (k : ℤ)) (K_h : Set ℕ) := by
        intro k₁ _ k₂ _ heq
        dsimp only at heq
        have hk_eq : (k₁ : ℤ) = (k₂ : ℤ) := by linarith
        exact Nat.cast_injective hk_eq
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card fun s hs ↦ by
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs; exact (Finset.mem_filter.mp hk).2
    have hprod_mid_ge : (ε₀ / 2) ^ M_E ≤ ∏ p ∈ S_mid, (1 - 1 / (p : ℝ)) := by
      have hbi_pr : ∀ p ∈ K_h.biUnion P, p.Prime := fun p hp ↦ by
        obtain ⟨k, hk, hp_Pk⟩ := Finset.mem_biUnion.mp hp
        exact (mem_polyRootPrimes_iff.mp ((hP_props k (Finset.mem_filter.mp hk).1).1 p hp_Pk).1).1
      have hdisj_Kh : (K_h : Set ℕ).PairwiseDisjoint P := fun k₁ hk₁ k₂ hk₂ hne ↦
        hP_disj k₁ (Finset.mem_filter.mp hk₁).1 k₂ (Finset.mem_filter.mp hk₂).1 hne
      calc (ε₀ / 2) ^ M_E
          ≤ (ε₀ / 2) ^ K_h.card := pow_le_pow_of_le_one (by positivity) (by linarith) hKh_card
        _ = ∏ _k ∈ K_h, (ε₀ / 2) := (Finset.prod_const (ε₀ / 2)).symm
        _ ≤ ∏ k ∈ K_h, (∏ p ∈ P k, (1 - 1 / (p : ℝ))) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
              fun k hk ↦ (hP_props k (Finset.mem_filter.mp hk).1).2.2
        _ = ∏ p ∈ K_h.biUnion P, (1 - 1 / (p : ℝ)) := (Finset.prod_biUnion hdisj_Kh).symm
        _ ≤ ∏ p ∈ S_mid, (1 - 1 / (p : ℝ)) := prod_le_prod_of_subset_primes hS_mid_sub hbi_pr
    have hprod_mid_le : (∏ p ∈ S_mid, (1 - 1 / (p : ℝ))) ≤ ∏ p ∈ P h, (1 - 1 / (p : ℝ)) :=
      prod_le_prod_of_subset_primes hPh_sub
        (fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    have hprod_large_ge : (1 / 2 : ℝ) ≤ ∏ p ∈ S_large, (1 - 1 / (p : ℝ)) :=
      prod_large_primeFactors_ge_half hdeg hpos hN_mert hL_prime hH_le_L hNmert_le_L
        hKG_le_L hm_ge hm_le hh
    have hprod_large_le1 : ∏ p ∈ S_large, (1 - 1 / (p : ℝ)) ≤ 1 :=
      Finset.prod_le_one₀ (fun p hp ↦ by
        have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        linarith [div_le_one_of_le₀ (by exact_mod_cast hpr.one_le : (1 : ℝ) ≤ p)
          (Nat.cast_pos.mpr hpr.pos).le])
        (fun _ _ ↦ sub_le_self _ (by positivity))
    rw [ha_mh_eq, hprod_small]
    have hah_pos : 0 < a h := ha_pos h hh1
    have hmid_nn : 0 ≤ ∏ p ∈ S_mid, (1 - 1 / (p : ℝ)) := le_trans (by positivity) hprod_mid_ge
    exact ⟨(mul_le_mul (mul_le_mul_of_nonneg_left hprod_mid_le hah_pos.le) hprod_large_le1
        (le_trans (by norm_num) hprod_large_ge)
        (mul_nonneg hah_pos.le (le_trans hmid_nn hprod_mid_le))).trans
          (by rw [mul_one]; exact (hP_props h hh).2.1),
      (by dsimp only [c_pen]; ring : c_pen * a h = a h * (ε₀ / 2) ^ M_E * (1 / 2)).trans_le
        (mul_le_mul (mul_le_mul_of_nonneg_left hprod_mid_ge hah_pos.le) hprod_large_ge
          (by norm_num) (mul_nonneg hah_pos.le hmid_nn))⟩
  refine ⟨m, H, hm1, hH1, fun h hh ↦
    ⟨(ha_pos (m + h) (by omega)).le, (hterm_bounds h hh).1.trans_lt hε₀_lt_ε⟩, ?_⟩
  calc (1 : ℝ) = c_pen * (1 / c_pen) := (mul_one_div_cancel hc_pen_pos.ne').symm
    _ ≤ c_pen * ∑ h ∈ Finset.Icc 1 H, a h := mul_le_mul_of_nonneg_left hH_sum hc_pen_pos.le
    _ = ∑ h ∈ Finset.Icc 1 H, c_pen * a h := Finset.mul_sum _ _ _
    _ ≤ ∑ h ∈ Finset.Icc 1 H, a (m + h) := Finset.sum_le_sum fun h hh ↦ (hterm_bounds h hh).2

/-- For every nonconstant integral polynomial $G \in \mathbb{Z}[X]$ taking positive values at
positive integers, the sequence of partial sums
$\bigl(\sum_{m=1}^n \varphi(G(m)) / G(m) \bmod 1\bigr)_{n \ge 1}$ is dense in `UnitAddCircle`. -/
theorem dense_addCircle_sum_totient_div_eval_poly {G : Polynomial ℤ} (hdeg : 1 ≤ G.natDegree)
    (hpos : ∀ m : ℕ, 1 ≤ m → 0 < G.eval (m : ℤ)) :
    Dense ((fun n : ℕ ↦
      ((∑ m ∈ Finset.Icc 1 n,
        (Nat.totient (G.eval (m : ℤ)).toNat : ℝ) /
          ((G.eval (m : ℤ) : ℤ) : ℝ)) : UnitAddCircle)) ''
      Set.Ici 1) :=
  dense_addCircle_partialSum_of_forall_pos_exists_block fun _ hε ↦
    exists_block_totient_div_eval_poly hdeg hpos hε

private lemma dense_addCircle_coe_sum_totient_div_eval_poly {G : Polynomial ℤ}
    (hdeg : 1 ≤ G.natDegree) (hpos : ∀ m : ℕ, 1 ≤ m → 0 < G.eval (m : ℤ)) :
    Dense ((fun n : ℕ ↦
      (((∑ m ∈ Finset.Icc 1 n,
        (Nat.totient (G.eval (m : ℤ)).toNat : ℝ) /
          ((G.eval (m : ℤ) : ℤ) : ℝ)) : ℝ) : UnitAddCircle)) '' Set.Ici 1) := by
  have h := dense_addCircle_sum_totient_div_eval_poly hdeg hpos
  have heq : (fun n : ℕ ↦ (((∑ m ∈ Finset.Icc 1 n,
      (Nat.totient (G.eval (m : ℤ)).toNat : ℝ) /
        ((G.eval (m : ℤ) : ℤ) : ℝ)) : ℝ) : UnitAddCircle)) =
    fun n : ℕ ↦ ((∑ m ∈ Finset.Icc 1 n,
      (Nat.totient (G.eval (m : ℤ)).toNat : ℝ) /
        ((G.eval (m : ℤ) : ℤ) : ℝ)) : UnitAddCircle) := by
    ext n; simp
  rwa [heq]

/-- Fractional-part closure formulation of modulo-$1$ density for polynomial totient sums:
for every nonconstant $G \in \mathbb{Z}[X]$ taking positive values at positive integers,
$[0, 1)$ is contained in the closure of
$\bigl\{\bigl\{\sum_{m=1}^n \varphi(G(m)) / G(m)\bigr\} : n \ge 1\bigr\}$ in $\mathbb{R}$. -/
theorem subset_closure_fract_sum_totient_div_eval_poly {G : Polynomial ℤ}
    (hdeg : 1 ≤ G.natDegree) (hpos : ∀ m : ℕ, 1 ≤ m → 0 < G.eval (m : ℤ)) :
    Set.Ico (0 : ℝ) 1 ⊆
      closure ((fun n : ℕ ↦
        Int.fract (∑ m ∈ Finset.Icc 1 n,
          (Nat.totient (G.eval (m : ℤ)).toNat : ℝ) /
            ((G.eval (m : ℤ) : ℤ) : ℝ))) '' Set.Ici 1) :=
  (subset_closure_fract_image_Ici_iff_dense_addCircle _).mpr
    (dense_addCircle_coe_sum_totient_div_eval_poly hdeg hpos)

/-- Quantitative $\varepsilon$-approximation formulation of modulo-$1$ density for polynomial
totient sums: for every nonconstant $G \in \mathbb{Z}[X]$ taking positive values at positive
integers, every $\alpha \in [0, 1)$, and every $\varepsilon > 0$, there exists $n \ge 1$ with
$\bigl|\bigl\{\sum_{m=1}^n \varphi(G(m)) / G(m)\bigr\} - \alpha\bigr| < \varepsilon$. -/
theorem exists_ge_one_abs_fract_sum_totient_div_eval_poly_sub_lt {G : Polynomial ℤ}
    (hdeg : 1 ≤ G.natDegree) (hpos : ∀ m : ℕ, 1 ≤ m → 0 < G.eval (m : ℤ))
    {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧
      |Int.fract (∑ m ∈ Finset.Icc 1 n,
          (Nat.totient (G.eval (m : ℤ)).toNat : ℝ) /
            ((G.eval (m : ℤ) : ℤ) : ℝ)) - α| < ε :=
  (dense_addCircle_image_Ici_iff_forall_Ico _).mp
    (dense_addCircle_coe_sum_totient_div_eval_poly hdeg hpos) α hα ε hε

/-- Concrete nonlinear instantiation on $G(X) = X^2 + 1 \in \mathbb{Z}[X]$: the sequence
$\bigl(\sum_{m=1}^n \varphi(m^2 + 1) / (m^2 + 1) \bmod 1\bigr)_{n \ge 1}$ is dense in
`UnitAddCircle`. -/
theorem dense_addCircle_sum_totient_div_sq_add_one :
    Dense ((fun n : ℕ ↦
      ((∑ m ∈ Finset.Icc 1 n,
        (Nat.totient ((Polynomial.X ^ 2 + 1 : Polynomial ℤ).eval (m : ℤ)).toNat : ℝ) /
          (((Polynomial.X ^ 2 + 1 : Polynomial ℤ).eval (m : ℤ) : ℤ) : ℝ)) : UnitAddCircle)) ''
      Set.Ici 1) := by
  refine dense_addCircle_sum_totient_div_eval_poly ?_ fun m _ ↦ ?_
  · have hd : (Polynomial.X ^ 2 + 1 : Polynomial ℤ).natDegree = 2 := by
      simpa only [C_1] using Polynomial.natDegree_X_pow_add_C (n := 2) (r := (1 : ℤ))
    rw [hd]; decide
  · simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    positivity

end BlockAndDensity

end Papers.arxiv_2104_11701
