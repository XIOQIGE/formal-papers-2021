module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Labib Haddad, "Des crit\`eres de
   transcendance inspir\'es par un texte de kolberg dat\'e de 1962. II", arXiv:2104.12196,
   https://arxiv.org/abs/2104.12196. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2104_12196.KolbergQuartet

/-!
# Kolberg's Theorem and Haddad's Example

This module formalizes *Théorème* (Kolberg 1962), *Exemple* (Haddad), and the Kolberg
linear-combination theorem from Labib Haddad's `arXiv:2104.12196`
(`main.tex`, lines 141–160 and 328–330):

* `Papers.arxiv_2104_12196.kolberg_linearComb_transcendental`: transcendence of nonzero
  algebraic linear combinations $\sum_{k \in I} A_k K_k(x, r)$ avoiding
  `kolbergFertileQuartet.poleSet`.
* `Papers.arxiv_2104_12196.kolberg_theorem`,
  `Papers.arxiv_2104_12196.kolberg_theorem_summable`: Kolberg's 1962 theorem covering both
  $r \ne 0$ (via `kolbergQuartet`) and $r = 0$ (via the internal $r = 0$ specialization).
* `Papers.arxiv_2104_12196.haddad_example`,
  `Papers.arxiv_2104_12196.haddad_example_summable`: Haddad's family reduced to Kolberg's
  theorem at $r = 0$.
-/

namespace Papers.arxiv_2104_12196

public section

noncomputable section

open Complex Finset Filter
open scoped Nat Topology RatFunc Polynomial

private lemma one_sub_ratFunc_X_ne_zero {K : Type*} [Field K] : (1 - RatFunc.X : K⟮X⟯) ≠ 0 := by
  intro h0
  rw [← map_one (algebraMap K[X] K⟮X⟯), ← RatFunc.algebraMap_X, ← map_sub] at h0
  simpa using congrArg (Polynomial.eval 0)
    (RatFunc.algebraMap_injective K (h0.trans (map_zero _).symm))

section KolbergTheoremAndHaddadExample

private lemma rat_add_nat_ne_zero (r : ℚ) {m : ℕ} (hm : Nat.ceil ‖(r : ℂ)‖ < m) :
    (r : ℂ) + (m : ℂ) ≠ 0 := fun h0 ↦ by
  have hn : ‖(r : ℂ)‖ = (m : ℝ) := by
    rw [show (r : ℂ) = -(m : ℂ) by linear_combination h0, norm_neg, Complex.norm_natCast]
  linarith [(Nat.le_ceil ‖(r : ℂ)‖).trans_lt (by exact_mod_cast hm : (Nat.ceil ‖(r : ℂ)‖ : ℝ) < m)]

private lemma toAlgPoly (P : Polynomial ℂ) (hP : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i)) :
    ∃ P₀ : AlgC[X], P₀.map (algebraMap AlgC ℂ) = P := by
  let P₀ : AlgC[X] := ∑ i ∈ P.support,
    Polynomial.C ⟨P.coeff i, mem_algebraicClosure_iff.mpr (hP i)⟩ * Polynomial.X ^ i
  refine ⟨P₀, by
    ext i
    rw [Polynomial.coeff_map, show P₀ = _ from rfl, coeff_sum_C_mul_X_pow]
    split_ifs with h <;> [rfl; exact (Polynomial.notMem_support_iff.mp h).symm]⟩

private lemma ratFunc_eval_X_zpow.{u} {K L : Type u} [Field K] [Field L] (f : K →+* L)
    {t : L} (ht : t ≠ 0) (m : ℤ) :
    Polynomial.eval₂ f t ((RatFunc.X : K⟮X⟯) ^ m).denom ≠ 0 ∧
      RatFunc.eval f t ((RatFunc.X : K⟮X⟯) ^ m) = t ^ m := by
  rcases Int.eq_nat_or_neg m with ⟨d, rfl | rfl⟩
  · have h : (RatFunc.X : K⟮X⟯) ^ (d : ℤ) =
        algebraMap K[X] K⟮X⟯ (Polynomial.X ^ d) / algebraMap K[X] K⟮X⟯ 1 := by
      rw [map_one, div_one, map_pow, RatFunc.algebraMap_X, zpow_natCast]
    simpa [h, zpow_natCast] using ratFunc_eval_div_poly f t (Polynomial.X ^ d) 1 (by simp)
  · have h : (RatFunc.X : K⟮X⟯) ^ (-(d : ℤ)) =
        algebraMap K[X] K⟮X⟯ 1 / algebraMap K[X] K⟮X⟯ (Polynomial.X ^ d) := by
      rw [map_one, map_pow, RatFunc.algebraMap_X, zpow_neg, zpow_natCast, one_div]
    simpa [h, zpow_neg, zpow_natCast, one_div] using
      ratFunc_eval_div_poly f t 1 (Polynomial.X ^ d) (by simpa using pow_ne_zero d ht)

private lemma eval₂_C_mul_denom_ne_zero {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (z : L) (c : K) {R : K⟮X⟯} (hR : Polynomial.eval₂ f z R.denom ≠ 0) :
    Polynomial.eval₂ f z (RatFunc.C c * R).denom ≠ 0 := by
  obtain ⟨_, hk⟩ := denom_dvd_of_div (mul_ne_zero (RatFunc.denom_ne_zero _)
    (RatFunc.denom_ne_zero _)) (ratFunc_mul_eq (RatFunc.C c) R)
  intro h0; apply hR
  have hmul := congrArg (Polynomial.eval₂ f z) hk
  rwa [Polynomial.eval₂_mul, Polynomial.eval₂_mul, RatFunc.denom_C, Polynomial.eval₂_one,
    one_mul, h0, zero_mul] at hmul

/-- **Kolberg linear-combination transcendence theorem** (`main.tex` lines 328–330):
for finite `I : Finset ℤ`, algebraic `A : ℤ → ℂ` not all zero on `I`, `r : ℚ` avoiding
`kolbergFertileQuartet.poleSet I`, and nonzero algebraic `x` with `‖x‖ < e⁻¹`,
$\sum_{k \in I} A_k K_k(x, r)$ is transcendental over $\mathbb{Q}$. -/
theorem kolberg_linearComb_transcendental (I : Finset ℤ) (A : ℤ → ℂ)
    (hA : ∀ k ∈ I, IsAlgebraic ℚ (A k)) (hAne : ∃ k ∈ I, A k ≠ 0) (r : ℚ)
    (hr : (r : ℂ) ∉ kolbergFertileQuartet.poleSet (I : Set ℤ)) {x : ℂ} (hx0 : x ≠ 0)
    (hx_norm : ‖x‖ < Real.exp (-1)) (hx_alg : IsAlgebraic ℚ x) :
    Transcendental ℚ (∑ k ∈ I, A k * kolbergQuartet.K k x (r : ℂ)) := by
  let g : AlgC⟮X⟯ := ∑ k ∈ I.attach,
    RatFunc.C (⟨A k.1, mem_algebraicClosure_iff.mpr (hA k.1 k.2)⟩ : AlgC) *
      ratFuncEvalYAlg (kolbergR k.1) r
  have hdom (k : ℤ) : (ratFuncCoeffPoles (kolbergFertileQuartet.R k))ᶜ ⊆
      kolbergFertileQuartet.toQuartet.domainY k := by
    rw [kolbergFertileQuartet_R, ratFuncCoeffPoles_kolbergR, compl_compl,
      kolbergFertileQuartet_toQuartet, kolbergQuartet_domainY]
  have hnot_exc : ¬ ∃ (n : ℤ) (c : AlgC),
      g = RatFunc.C c * (RatFunc.X : AlgC⟮X⟯) ^ (-n) ∧ (c = 0 ∨ r = (n : ℚ)) := by
    rintro ⟨n, c, hg_eq, hcr⟩
    let c' : ℂ := algebraMap AlgC ℂ c
    let f : ℂ → ℂ := fun z ↦ ∑ k ∈ I, A k * kolbergH k z (r : ℂ)
    have hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 (Real.exp (-1))) :=
      Finset.analyticOnNhd_fun_sum I fun k _ ↦
        analyticOnNhd_const.mul (analyticOnNhd_kolbergH k (r : ℂ))
    have hf_ball : ∀ z ∈ Metric.ball (0 : ℂ) (Real.exp (-1)) \ {0},
        f z = Complex.exp ((r : ℂ) * treeSeries z) * (c' * (treeSeries z) ^ (-n)) := by
      intro z ⟨hz_ball, hz0⟩
      have hzn : ‖z‖ < Real.exp (-1) := by simpa [Metric.mem_ball, dist_zero_right] using hz_ball
      let t := treeSeries z; have ht_kd := treeSeries_mem_kolbergDomain hzn
      have hden_k (k : I) : Polynomial.eval₂ (algebraMap AlgC ℂ) t
          (ratFuncEvalYAlg (kolbergR k.1) r).denom ≠ 0 := by
        have hpy : (r : ℂ) ∉ ratFuncCoeffPoles (kolbergR k.1) := by
          rw [ratFuncCoeffPoles_kolbergR]
          exact fun h ↦ h (mem_kolbergDomainY_of_not_mem_poleSet hr k.2)
        simpa [ratFuncEvalYComplex_denom_rat, Polynomial.aeval_def, Algebra.algebraMap_self,
          Polynomial.eval₂_map] using (aeval_polyEvalYComplex_denom_ne_zero
          (kolbergR_denom_dvd k.1).choose_spec hpy (kolbergDomain_ne_one ht_kd)).2
      have hev_g : RatFunc.eval (algebraMap AlgC ℂ) t g =
          ∑ k ∈ I, A k * ratFuncEvalXY (kolbergR k) t (r : ℂ) := by
        dsimp only [g]
        rw [(ratFunc_eval_sum (algebraMap AlgC ℂ) t I.attach _ fun k _ ↦
          eval₂_C_mul_denom_ne_zero _ t _ (hden_k k)).2,
          show (∑ k ∈ I.attach, RatFunc.eval (algebraMap AlgC ℂ) t (RatFunc.C ⟨A k.1,
            mem_algebraicClosure_iff.mpr (hA k.1 k.2)⟩ * ratFuncEvalYAlg (kolbergR k.1) r)) =
            ∑ k ∈ I.attach, A k.1 * ratFuncEvalXY (kolbergR k.1) t (r : ℂ) from
          Finset.sum_congr rfl fun k _ ↦ by
            rw [RatFunc.eval_mul (algebraMap AlgC ℂ) t (by simp) (hden_k k),
              RatFunc.eval_C, ratFuncEvalXY_rat_eq_eval_alg]; rfl]
        exact Finset.sum_attach I fun k ↦ A k * ratFuncEvalXY (kolbergR k) t (r : ℂ)
      have hev_rhs : RatFunc.eval (algebraMap AlgC ℂ) t g = c' * t ^ (-n) := by
        have hx := ratFunc_eval_X_zpow (algebraMap AlgC ℂ) (treeSeries_ne_zero hz0 hzn) (-n)
        rw [hg_eq]; rw [RatFunc.eval_mul (algebraMap AlgC ℂ) t (by simp) hx.1, RatFunc.eval_C, hx.2]
      calc f z = ∑ k ∈ I, A k * (Complex.exp ((r : ℂ) * t) *
              ratFuncEvalXY (kolbergR k) t (r : ℂ)) := Finset.sum_congr rfl fun k hk ↦ by
            rw [← kolbergG_eq_exp_mul_ratFunc k (mem_kolbergDomainY_of_not_mem_poleSet hr hk) ht_kd,
              kolbergQuartet_G, treeSeries_mul_exp_neg hzn]
        _ = Complex.exp ((r : ℂ) * t) * (c' * t ^ (-n)) := by
            rw [← hev_rhs, hev_g, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    obtain ⟨d, c'', hf_poly⟩ : ∃ (d : ℕ) (c'' : ℂ),
        ∀ z ∈ Metric.ball (0 : ℂ) (Real.exp (-1)), f z = c'' * z ^ d := by
      by_cases hc0 : c' = 0
      · refine ⟨0, 0, fun z hz ↦ ?_⟩; rw [zero_mul]
        exact continuousAt_eq_of_open_diff_finite Metric.isOpen_ball hz (Set.finite_singleton 0)
          (hf_an z hz).continuousAt continuousAt_const fun w hw ↦ by simp [hf_ball w hw, hc0]
      · have hr_eq : (r : ℂ) = (n : ℂ) := by
          exact_mod_cast hcr.resolve_left fun h0 ↦ hc0 (by simp [c', h0])
        have hf_zpow : ∀ z ∈ Metric.ball (0 : ℂ) (Real.exp (-1)) \ {0}, f z = c' * z ^ (-n) := by
          intro z hz
          have hzn : ‖z‖ < Real.exp (-1) := by simpa [Metric.mem_ball, dist_zero_right] using hz.1
          have hpow : z ^ (-n) = (treeSeries z) ^ (-n) * Complex.exp ((n : ℂ) * treeSeries z) := by
            conv_lhs => rw [← treeSeries_mul_exp_neg hzn]
            rw [mul_zpow, ← Complex.exp_int_mul, show ((-n : ℤ) : ℂ) * (-treeSeries z) =
              (n : ℂ) * treeSeries z by push_cast; ring]
          rw [hf_ball z hz, hr_eq, hpow]; ring
        by_cases hn_pos : 0 < n
        · have hc'_eq0 : (0 : ℂ) ^ n.toNat * f 0 = c' := continuousAt_eq_of_open_diff_finite
            Metric.isOpen_ball (Metric.mem_ball_self (Real.exp_pos (-1))) (Set.finite_singleton 0)
            ((continuousAt_id.pow n.toNat).mul
              (hf_an 0 (Metric.mem_ball_self (Real.exp_pos (-1)))).continuousAt)
            continuousAt_const fun w ⟨hw1, hw0⟩ ↦ by
              dsimp only [Pi.mul_apply, Pi.pow_apply, id_eq]
              rw [hf_zpow w ⟨hw1, hw0⟩, ← zpow_natCast, show (n.toNat : ℤ) = n by omega,
                ← mul_assoc, mul_comm (w ^ n), mul_assoc, ← zpow_add₀ hw0, add_neg_cancel,
                zpow_zero, mul_one]
          rw [zero_pow (by omega), zero_mul] at hc'_eq0; exact absurd hc'_eq0.symm hc0
        · refine ⟨(-n).toNat, c', fun z hz ↦ continuousAt_eq_of_open_diff_finite
            Metric.isOpen_ball hz (Set.finite_singleton 0) (hf_an z hz).continuousAt
            ((continuousAt_const (y := c')).mul (continuousAt_id.pow (-n).toNat)) fun w hw ↦ by
              dsimp only [Pi.mul_apply, Pi.pow_apply, id_eq]
              conv_lhs =>
                rw [hf_zpow w hw, show (-n : ℤ) = ((-n).toNat : ℤ) by omega, zpow_natCast]⟩
    have hiter_zero (m : ℕ) (hm : d < m) : iteratedDeriv m f 0 = 0 := by
      have hev : f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ ∑' j : ℕ, (if j = d then c'' else 0) * z ^ j :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (Real.exp_pos (-1))) fun z hz ↦ by
          dsimp only; rw [hf_poly z hz, tsum_eq_single d fun j hj ↦ by simp [hj]]; simp
      rw [hev.iteratedDeriv_eq, iteratedDeriv_tsum_pow_zero zero_lt_one fun _ _ _ ↦
        summable_of_ne_finset_zero (s := {d}) fun j hj ↦ by simp [Finset.mem_singleton.not.mp hj]]
      simp [hm.ne']
    let c_seq : ℕ → ℂ := fun m ↦
      ∑ k ∈ I, A k * ((r : ℂ) + (m : ℂ)) ^ ((m : ℤ) - k) / (m.factorial : ℂ)
    have hf_tsum : ∀ z ∈ Metric.ball (0 : ℂ) (Real.exp (-1)), f z = ∑' m : ℕ, c_seq m * z ^ m := by
      intro z hz
      have hzn : ‖z‖ < Real.exp (-1) := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hsum_k : ∀ k ∈ I, Summable fun m : ℕ ↦
          (A k * ((r : ℂ) + (m : ℂ)) ^ ((m : ℤ) - k) / (m.factorial : ℂ)) * z ^ m := fun k _ ↦
        ((summable_kolbergTerm k hzn (r : ℂ)).mul_left (A k)).congr fun m ↦ by
          simp only [kolbergTerm_def]; ring
      calc f z = ∑ k ∈ I, ∑' m : ℕ,
              (A k * ((r : ℂ) + (m : ℂ)) ^ ((m : ℤ) - k) / (m.factorial : ℂ)) * z ^ m :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [kolbergH_def, ← tsum_mul_left]
              exact tsum_congr fun m ↦ by simp only [kolbergTerm_def]; ring
        _ = ∑' m : ℕ, c_seq m * z ^ m := by
            rw [← Summable.tsum_finsetSum hsum_k]
            exact tsum_congr fun m ↦ by simp only [c_seq, Finset.sum_mul]
    have hsum_c : ∀ r₀ : ℝ, 0 ≤ r₀ → r₀ < Real.exp (-1) →
        Summable fun m : ℕ ↦ ‖c_seq m‖ * r₀ ^ m := fun r₀ hr₀0 hr₀ ↦
      Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr₀0 m))
        (fun m ↦ ((mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans <| Finset.sum_le_sum
          fun k _ ↦ by rw [mul_div_assoc, norm_mul]) (pow_nonneg hr₀0 m))).trans_eq <| by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
        (summable_sum fun k _ ↦ (summable_norm_kolberg_coeff k (r : ℂ) hr₀0 hr₀).mul_left ‖A k‖)
    have hiter_f (m : ℕ) :
        iteratedDeriv m f 0 = ∑ k ∈ I, A k * ((r : ℂ) + (m : ℂ)) ^ ((m : ℤ) - k) := by
      have hev : f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ ∑' m : ℕ, c_seq m * z ^ m :=
        Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (Real.exp_pos (-1))) hf_tsum
      rw [hev.iteratedDeriv_eq, iteratedDeriv_tsum_pow_zero (Real.exp_pos (-1)) hsum_c m]
      simp only [c_seq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
    obtain ⟨k₀, hk₀, hAk₀⟩ := hAne
    let k_max : ℤ := I.sup' ⟨k₀, hk₀⟩ id
    let Q : Polynomial ℂ := ∑ k ∈ I, Polynomial.C (A k) * Polynomial.X ^ (k_max - k).toNat
    have hQ : Q ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff (k_max - k₀).toNat) h0
      rw [Polynomial.coeff_zero, show Q = _ from rfl, ← Polynomial.lcoeff_apply, map_sum] at hc
      have hterm : ∀ k ∈ I, (Polynomial.lcoeff ℂ (k_max - k₀).toNat)
          (Polynomial.C (A k) * Polynomial.X ^ (k_max - k).toNat) =
          if k = k₀ then A k else 0 := fun k hk ↦ by
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        have hk1 := Finset.le_sup' id hk; have hk0 := Finset.le_sup' id hk₀
        dsimp only [id_eq] at hk1 hk0
        by_cases heq : k = k₀
        · simp only [heq, ↓reduceIte]
        · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr fun h ↦ absurd h heq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr fun h ↦ absurd hk₀ h] at hc
      exact hAk₀ hc
    let M : ℕ := max (d + 1) (max k_max.toNat (Nat.ceil ‖(r : ℂ)‖ + 1))
    have hQ_zero (j : ℕ) : Polynomial.aeval ((r : ℂ) + ((j + M : ℕ) : ℂ)) Q = 0 := by
      let m := j + M; have hrm_ne : (r : ℂ) + (m : ℂ) ≠ 0 := rat_add_nat_ne_zero r (by omega)
      have hsum0 := (hiter_f m).symm.trans (hiter_zero m (by omega))
      have hpow_fac : ∑ k ∈ I, A k * ((r : ℂ) + (m : ℂ)) ^ ((m : ℤ) - k) =
          ((r : ℂ) + (m : ℂ)) ^ ((m : ℤ) - k_max).toNat *
            Polynomial.aeval ((r : ℂ) + (m : ℂ)) Q := by
        rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le := Finset.le_sup' id hk; dsimp only [id_eq] at hk_le
        simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
          Algebra.algebraMap_self, RingHom.id_apply]
        rw [show (m : ℤ) - k = (((m : ℤ) - k_max).toNat : ℤ) + ((k_max - k).toNat : ℤ) by omega,
          zpow_add₀ hrm_ne, zpow_natCast, zpow_natCast]; ring
      rw [hpow_fac] at hsum0; exact (mul_eq_zero.mp hsum0).resolve_left (pow_ne_zero _ hrm_ne)
    have hinf : (Set.range fun j : ℕ ↦ (r : ℂ) + ((j + M : ℕ) : ℂ)).Infinite :=
      Set.infinite_range_of_injective fun a b hab ↦ Nat.cast_injective <| by
        have : ((a + M : ℕ) : ℂ) = ((b + M : ℕ) : ℂ) := by linear_combination hab
        push_cast at this; linear_combination this
    exact hinf ((finite_aeval_zero Q hQ).subset fun z ⟨j, hj⟩ ↦ hj ▸ hQ_zero j)
  have hres := kolbergization_criterion_of_not_mem_poleSet kolbergFertileQuartet I A hA hdom r hr
    hx0 hx_norm hx_alg
    (fun h0 ↦ hnot_exc ⟨0, 0, (by simpa only [kolbergFertileQuartet_R] using h0 : g = 0).trans
      (by simp), Or.inl rfl⟩)
    fun n hn hreq ↦ by
      obtain ⟨c, hc⟩ := mem_monomialExceptionalSet_iff_eq_C_mul_zpow.mp hn
      exact hnot_exc ⟨n, c, by simpa only [kolbergFertileQuartet_R] using hc, Or.inr hreq⟩
  simpa only [kolbergFertileQuartet_toQuartet] using hres

private def zeroKolbergTerm (k : ℤ) (n : ℕ) (x : ℂ) : ℂ :=
  if n = 0 then 0 else (n : ℂ) ^ ((n : ℤ) - k) * x ^ n / (n.factorial : ℂ)

private def zeroKolbergS (k : ℤ) (x : ℂ) : ℂ := ∑' n : ℕ, zeroKolbergTerm k n x

private lemma zeroKolbergS_eq_tsum (k : ℤ) : zeroKolbergS k = fun x : ℂ ↦
    ∑' n : ℕ, (if n = 0 then (0 : ℂ) else (n : ℂ) ^ ((n : ℤ) - k) / (n.factorial : ℂ)) * x ^ n :=
  funext fun _ ↦ tsum_congr fun n ↦ by cases n <;> simp [zeroKolbergTerm]; ring

private lemma summable_norm_zeroKolberg_coeff (k : ℤ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < Real.exp (-1)) : Summable fun n : ℕ ↦
    ‖if n = 0 then (0 : ℂ) else (n : ℂ) ^ ((n : ℤ) - k) / (n.factorial : ℂ)‖ * r ^ n :=
  Summable.of_norm_bounded (summable_norm_kolberg_coeff k 0 hr0 hr) fun n ↦ by
    cases n with
    | zero =>
      simp only [↓reduceIte, norm_zero, pow_zero, zero_mul]
      exact mul_nonneg (norm_nonneg _) (pow_nonneg hr0 0)
    | succ _ => simp [Real.norm_of_nonneg (pow_nonneg hr0 _)]

private lemma zeroKolbergS_one (x : ℂ) : zeroKolbergS 1 x = treeSeries x :=
  tsum_congr fun n ↦ by
    cases n with
    | zero => simp [zeroKolbergTerm]
    | succ m =>
      rw [zeroKolbergTerm, ite_eq_right (Nat.add_one_ne_zero m), treeSeriesTerm_succ,
        show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, zpow_natCast]; push_cast; ring

private lemma summable_zeroKolbergTerm (k : ℤ) {x : ℂ} (hx : ‖x‖ < Real.exp (-1)) :
    Summable fun n : ℕ ↦ zeroKolbergTerm k n x :=
  Summable.of_norm_bounded (summable_kolbergTerm k hx 0).norm fun n ↦ by
    cases n with
    | zero => simp only [zeroKolbergTerm, ↓reduceIte, norm_zero, norm_nonneg]
    | succ n => simp only [zeroKolbergTerm, Nat.add_one_ne_zero, ↓reduceIte, kolbergTerm_def,
        zero_add, le_refl]

private lemma analyticOnNhd_zeroKolbergS (k : ℤ) :
    AnalyticOnNhd ℂ (zeroKolbergS k) (Metric.ball 0 (Real.exp (-1))) :=
  (zeroKolbergS_eq_tsum k).symm ▸ analyticOnNhd_tsum_of_summable_norm (Real.exp_pos (-1))
    fun _ hr0 hr ↦ summable_norm_zeroKolberg_coeff k hr0 hr

private lemma iteratedDeriv_zeroKolbergS (k : ℤ) (n : ℕ) :
    iteratedDeriv n (zeroKolbergS k) 0 = if n = 0 then 0 else (n : ℂ) ^ ((n : ℤ) - k) := by
  rw [zeroKolbergS_eq_tsum k, iteratedDeriv_tsum_pow_zero (Real.exp_pos (-1))
    fun _ hr0 hr ↦ summable_norm_zeroKolberg_coeff k hr0 hr]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1)))]

private lemma zeroKolbergS_ode (k : ℤ) {x : ℂ} (hx : x ∈ Metric.ball (0 : ℂ) (Real.exp (-1))) :
    x * deriv (zeroKolbergS (k + 1)) x = zeroKolbergS k x := by
  have hf := analyticOnNhd_zeroKolbergS (k + 1)
  have hf0 := hf 0 (Metric.mem_ball_self (Real.exp_pos (-1)))
  refine analytic_eq_of_iteratedDeriv_zero (convex_ball (0 : ℂ) (Real.exp (-1))).isPreconnected
    (Metric.mem_ball_self (Real.exp_pos (-1))) (fun z hz ↦ analyticAt_id.mul (hf.deriv z hz))
    (analyticOnNhd_zeroKolbergS k) (fun n ↦ ?_) hx
  change iteratedDeriv n (fun z ↦ z * deriv (zeroKolbergS (k + 1)) z) 0 = _
  rw [iteratedDeriv_id_mul_zero hf0.deriv, iteratedDeriv_zeroKolbergS]
  cases n with
  | zero => simp
  | succ m =>
    have hm0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.add_one_ne_zero m)
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← iteratedDeriv_succ',
      iteratedDeriv_zeroKolbergS]
    rw [show ((m + 1 : ℕ) : ℤ) - k = 1 + (((m + 1 : ℕ) : ℤ) - (k + 1)) by omega,
      zpow_add₀ hm0, zpow_one]

private def zeroKolbergPolyPosStep (P : AlgC[X]) : AlgC[X] :=
  let R := (1 - Polynomial.X) * P.divX
  ∑ j ∈ R.support, Polynomial.C (R.coeff j / ((j + 1 : ℕ) : AlgC)) * Polynomial.X ^ (j + 1)

private def zeroKolbergPolyPos : ℕ → AlgC[X]
  | 0 => Polynomial.X
  | m + 1 => zeroKolbergPolyPosStep (zeroKolbergPolyPos m)

private lemma zeroKolbergPolyPos_coeff_zero (m : ℕ) : (zeroKolbergPolyPos m).coeff 0 = 0 := by
  cases m with
  | zero => simp [zeroKolbergPolyPos]
  | succ m =>
    rw [zeroKolbergPolyPos, zeroKolbergPolyPosStep, ← Polynomial.lcoeff_apply, map_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by simp

private lemma zeroKolbergPolyPos_ode (m : ℕ) :
    Polynomial.X * (zeroKolbergPolyPos (m + 1)).derivative =
      (1 - Polynomial.X) * zeroKolbergPolyPos m := by
  have hderiv : (zeroKolbergPolyPosStep (zeroKolbergPolyPos m)).derivative =
      (1 - Polynomial.X) * (zeroKolbergPolyPos m).divX := by
    ext i; let R := (1 - Polynomial.X) * (zeroKolbergPolyPos m).divX
    rw [Polynomial.coeff_derivative, zeroKolbergPolyPosStep, ← Polynomial.lcoeff_apply, map_sum]
    have hterm (j : ℕ) (_ : j ∈ R.support) : Polynomial.lcoeff AlgC (i + 1)
        (Polynomial.C (R.coeff j / ((j + 1 : ℕ) : AlgC)) * Polynomial.X ^ (j + 1)) =
        if j = i then R.coeff i / ((i + 1 : ℕ) : AlgC) else 0 := by
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      by_cases hj : j = i
      · subst hj; simp
      · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; split_ifs with hi
    · rw [Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ (by exact_mod_cast Nat.add_one_ne_zero i)]
    · rw [zero_mul, Polynomial.notMem_support_iff.mp hi]
  rw [zeroKolbergPolyPos, hderiv, mul_left_comm]; congr 1
  simpa [zeroKolbergPolyPos_coeff_zero m] using Polynomial.X_mul_divX_add (zeroKolbergPolyPos m)

private def zeroKolbergRNeg : ℕ → AlgC⟮X⟯
  | 0 => RatFunc.X
  | n + 1 => (RatFunc.X / (1 - RatFunc.X)) * RatFunc.deriv (zeroKolbergRNeg n)

private lemma zeroKolbergRNeg_prop : ∀ n : ℕ, ∃ d : ℕ, ∃ P : AlgC[X],
    zeroKolbergRNeg n = algebraMap AlgC[X] AlgC⟮X⟯ (Polynomial.X * P) /
      algebraMap AlgC[X] AlgC⟮X⟯ ((Polynomial.X - 1) ^ d)
  | 0 => ⟨0, 1, by simp [zeroKolbergRNeg, RatFunc.algebraMap_X]⟩
  | n + 1 => by
    obtain ⟨d, P, hR⟩ := zeroKolbergRNeg_prop n; let Q : AlgC[X] := (Polynomial.X - 1) ^ d
    refine ⟨2 * d + 1, -(Q * (Polynomial.X * P).derivative - (Polynomial.X * P) * Q.derivative), ?_⟩
    rw [zeroKolbergRNeg, hR, RatFunc.deriv_div _ Q,
      show (1 - RatFunc.X : AlgC⟮X⟯) = -(RatFunc.X - 1) by ring]
    simp only [Q, map_neg, map_sub, map_mul, map_pow, map_one, RatFunc.algebraMap_X]
    field_simp [show (RatFunc.X - 1 : AlgC⟮X⟯) ≠ 0 from
      fun h ↦ one_sub_ratFunc_X_ne_zero (by linear_combination -h)]; ring

private def zeroKolbergR (k : ℤ) : AlgC⟮X⟯ :=
  if 1 ≤ k then algebraMap AlgC[X] AlgC⟮X⟯ (zeroKolbergPolyPos (k - 1).toNat)
  else zeroKolbergRNeg (1 - k).toNat

private lemma zeroKolbergR_denom_dvd (k : ℤ) :
    ∃ d : ℕ, (zeroKolbergR k).denom ∣ (Polynomial.X - 1) ^ d := by
  rw [zeroKolbergR]; split_ifs
  · exact ⟨0, (RatFunc.denom_dvd one_ne_zero).mpr ⟨zeroKolbergPolyPos (k - 1).toNat, by simp⟩⟩
  · obtain ⟨d, _, hR⟩ := zeroKolbergRNeg_prop (1 - k).toNat
    exact ⟨d, denom_dvd_of_div ((Polynomial.monic_X_sub_C (1 : AlgC)).pow d).ne_zero hR⟩

private lemma zeroKolbergR_denom_ne_zero (k : ℤ) {z : ℂ} (hz : z ∈ kolbergDomain) :
    Polynomial.aeval z (zeroKolbergR k).denom ≠ 0 := by
  obtain ⟨d, hd⟩ := zeroKolbergR_denom_dvd k
  refine aeval_ne_zero_of_dvd hd ?_; rw [map_pow, map_sub, Polynomial.aeval_X, map_one]
  exact pow_ne_zero d fun h0 ↦ Quartet.one_sub_ne_zero_of_kd hz (by linear_combination -h0)

private lemma zeroKolbergR_eval_zero (k : ℤ) :
    (zeroKolbergR k).denom.eval 0 ≠ 0 ∧ (zeroKolbergR k).num.eval 0 = 0 := by
  rw [zeroKolbergR]; split_ifs with hk
  · rw [RatFunc.denom_algebraMap, RatFunc.num_algebraMap]
    exact ⟨by simp, by rw [← Polynomial.coeff_zero_eq_eval_zero, zeroKolbergPolyPos_coeff_zero]⟩
  · obtain ⟨d, P, hR⟩ := zeroKolbergRNeg_prop (1 - k).toNat
    have hq : Polynomial.eval₂ (RingHom.id AlgC) 0 ((Polynomial.X - 1 : AlgC[X]) ^ d) ≠ 0 := by
      simp only [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_X,
        Polynomial.eval₂_one, zero_sub]
      exact pow_ne_zero d (neg_ne_zero.mpr (one_ne_zero (α := AlgC)))
    obtain ⟨hd, hv⟩ := ratFunc_eval_div_poly (RingHom.id AlgC) 0 (Polynomial.X * P) _ hq
    rw [← hR] at hd hv; rw [Polynomial.eval₂_id] at hd
    refine ⟨hd, ?_⟩
    rw [RatFunc.eval, Polynomial.eval₂_id, Polynomial.eval₂_id] at hv
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_X, zero_mul, zero_div] at hv
    exact (div_eq_zero_iff.mp hv).resolve_right hd

private lemma zeroKolbergR_ode (k : ℤ) :
    RatFunc.X * RatFunc.deriv (zeroKolbergR (k + 1)) = (1 - RatFunc.X) * zeroKolbergR k := by
  by_cases hk : 1 ≤ k
  · simp only [zeroKolbergR, hk, show 1 ≤ k + 1 by omega, ↓reduceIte,
      show (k + 1 - 1).toNat = (k - 1).toNat + 1 by omega]
    rw [RatFunc.deriv_algebraMap,
      ← RatFunc.algebraMap_X, ← map_mul, zeroKolbergPolyPos_ode, map_mul, map_sub, map_one,
      RatFunc.algebraMap_X]
  · have hk' : ¬ 1 ≤ k + 1 ∨ k = 0 := by omega
    rcases hk' with hk1 | rfl
    · simp only [zeroKolbergR, hk, hk1, ↓reduceIte,
        show (1 - k).toNat = (1 - (k + 1)).toNat + 1 by omega, zeroKolbergRNeg]
      field_simp [one_sub_ratFunc_X_ne_zero (K := AlgC)]
    · rw [show zeroKolbergR 0 = RatFunc.X / (1 - RatFunc.X) by
          simp [zeroKolbergR, zeroKolbergRNeg, RatFunc.deriv_X],
        show zeroKolbergR (0 + 1) = RatFunc.X by
          simp [zeroKolbergR, zeroKolbergPolyPos, RatFunc.algebraMap_X],
        RatFunc.deriv_X, mul_one, mul_div_cancel₀ _ (one_sub_ratFunc_X_ne_zero (K := AlgC))]

private lemma zeroKolbergG_eq_ratFunc (k : ℤ) {t : ℂ} (ht : t ∈ kolbergDomain) :
    zeroKolbergS k (t * Complex.exp (-t)) =
      RatFunc.eval (algebraMap AlgC ℂ) t (zeroKolbergR k) := by
  have hG_an (j : ℤ) : AnalyticOnNhd ℂ (fun z ↦ zeroKolbergS j (z * Complex.exp (-z)))
      kolbergDomain := fun z hz ↦ (analyticOnNhd_zeroKolbergS j _ (Quartet.mem_ball_of_kd hz)).comp
        (f := fun w : ℂ ↦ w * Complex.exp (-w)) (by fun_prop)
  have hR_an (j : ℤ) : AnalyticOnNhd ℂ (fun z ↦ RatFunc.eval (algebraMap AlgC ℂ) z
      (zeroKolbergR j)) kolbergDomain := fun z hz ↦ by
    simpa only [RatFunc.eval, Polynomial.aeval_def, Pi.div_def] using
      (analyticAt_polynomial_aeval (zeroKolbergR j).num z).div
        (analyticAt_polynomial_aeval (zeroKolbergR j).denom z) (zeroKolbergR_denom_ne_zero j hz)
  have hG_ode (j : ℤ) {z : ℂ} (hz : z ∈ kolbergDomain) :
      (z / (1 - z)) * deriv (fun w ↦ zeroKolbergS (j + 1) (w * Complex.exp (-w))) z =
        zeroKolbergS j (z * Complex.exp (-z)) := by
    have hcomp := (((analyticOnNhd_zeroKolbergS (j + 1) _
      (Quartet.mem_ball_of_kd hz)).differentiableAt.hasDerivAt).comp z
      ((hasDerivAt_id z).mul (hasDerivAt_id z).neg.cexp)).deriv
    simp only [Function.comp_def, Pi.mul_apply, Pi.neg_apply, id_eq] at hcomp
    rw [hcomp, ← zeroKolbergS_ode j (Quartet.mem_ball_of_kd hz)]
    field_simp [Quartet.one_sub_ne_zero_of_kd hz]; ring
  have hR_ode (j : ℤ) {z : ℂ} (hz : z ∈ kolbergDomain) :
      (z / (1 - z)) * deriv (fun w ↦ RatFunc.eval (algebraMap AlgC ℂ) w (zeroKolbergR (j + 1))) z =
        RatFunc.eval (algebraMap AlgC ℂ) z (zeroKolbergR j) := by
    have hd₁ : Polynomial.eval₂ (algebraMap AlgC ℂ) z (zeroKolbergR (j + 1)).denom ≠ 0 := by
      simpa [Polynomial.aeval_def] using zeroKolbergR_denom_ne_zero (j + 1) hz
    have hd₀ : Polynomial.eval₂ (algebraMap AlgC ℂ) z (zeroKolbergR j).denom ≠ 0 := by
      simpa [Polynomial.aeval_def] using zeroKolbergR_denom_ne_zero j hz
    have hder_den : Polynomial.eval₂ (algebraMap AlgC ℂ) z
        (RatFunc.deriv (zeroKolbergR (j + 1))).denom ≠ 0 := by
      obtain ⟨_, hk⟩ := denom_dvd_of_div (pow_ne_zero 2 (RatFunc.denom_ne_zero _))
        (RatFunc.deriv_def (zeroKolbergR (j + 1)))
      intro h0; apply pow_ne_zero 2 hd₁
      have hmul := congrArg (Polynomial.eval₂ (algebraMap AlgC ℂ) z) hk
      rwa [Polynomial.eval₂_pow, Polynomial.eval₂_mul, h0, zero_mul] at hmul
    have h1x : (1 - RatFunc.X : AlgC⟮X⟯) = algebraMap AlgC[X] AlgC⟮X⟯ (1 - Polynomial.X) := by
      simp [RatFunc.algebraMap_X]
    have h1x_den : Polynomial.eval₂ (algebraMap AlgC ℂ) z (1 - RatFunc.X : AlgC⟮X⟯).denom ≠ 0 := by
      rw [h1x, RatFunc.denom_algebraMap, Polynomial.eval₂_one]; exact one_ne_zero
    have hev := congrArg (RatFunc.eval (algebraMap AlgC ℂ) z) (zeroKolbergR_ode j)
    rw [RatFunc.eval_mul _ _ (by simp [RatFunc.denom_X]) hder_den, RatFunc.eval_mul _ _ h1x_den hd₀,
      RatFunc.eval_X, show RatFunc.eval (algebraMap AlgC ℂ) z (1 - RatFunc.X : AlgC⟮X⟯) = 1 - z by
        rw [h1x, RatFunc.eval_algebraMap]; simp,
      ← (hasDerivAt_ratFunc_eval_alg (zeroKolbergR (j + 1))
        (zeroKolbergR_denom_ne_zero (j + 1) hz)).deriv] at hev
    rw [div_mul_eq_mul_div, hev, mul_div_cancel_left₀ _ (Quartet.one_sub_ne_zero_of_kd hz)]
  have hbase (z : ℂ) (hz : z ∈ kolbergDomain) : zeroKolbergS 1 (z * Complex.exp (-z)) =
      RatFunc.eval (algebraMap AlgC ℂ) z (zeroKolbergR 1) := by
    rw [zeroKolbergS_one, treeSeries_mul_exp_neg_eq_self hz, zeroKolbergR,
      ite_eq_left_iff.mpr (by omega), sub_self, Int.toNat_zero, zeroKolbergPolyPos,
      RatFunc.algebraMap_X, RatFunc.eval_X]
  rcases le_or_gt 1 k with hk | hk
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 : ℤ) + m = k := ⟨(k - 1).toNat, by omega⟩; subst hm; clear hk
    induction m generalizing t with
    | zero => simpa using hbase t ht
    | succ m ih =>
      let D : ℂ → ℂ := fun z ↦ zeroKolbergS (1 + ((m + 1 : ℕ) : ℤ)) (z * Complex.exp (-z)) -
        RatFunc.eval (algebraMap AlgC ℂ) z (zeroKolbergR (1 + ((m + 1 : ℕ) : ℤ)))
      have hD_an : AnalyticOnNhd ℂ D kolbergDomain := (hG_an _).sub (hR_an _)
      have hD_ode (z : ℂ) (hz : z ∈ kolbergDomain) : (z / (1 - z)) * deriv D z = 0 := by
        have hd := deriv_fun_sub (hG_an (1 + ((m + 1 : ℕ) : ℤ)) z hz).differentiableAt
          (hR_an (1 + ((m + 1 : ℕ) : ℤ)) z hz).differentiableAt
        have heq_i : (1 : ℤ) + (m : ℤ) + 1 = 1 + ((m + 1 : ℕ) : ℤ) := by push_cast; omega
        dsimp only [D] at hd ⊢
        rw [hd, mul_sub, ← heq_i, hG_ode (1 + (m : ℤ)) hz, hR_ode (1 + (m : ℤ)) hz, ih hz, sub_self]
      have hderiv0 (z : ℂ) (hz : z ∈ kolbergDomain) : deriv D z = 0 :=
        continuousAt_eq_of_open_diff_finite isOpen_kolbergDomain hz (Set.finite_singleton 0)
          ((hD_an.deriv z hz).continuousAt) continuousAt_const fun w ⟨hw_kd, hw0⟩ ↦
          (mul_eq_zero.mp (hD_ode w hw_kd)).resolve_left
            (div_ne_zero hw0 (Quartet.one_sub_ne_zero_of_kd hw_kd))
      refine sub_eq_zero.mp (analytic_eq_of_iteratedDeriv_zero isPreconnected_kolbergDomain
        zero_mem_kolbergDomain hD_an analyticOnNhd_const (fun n ↦ ?_) ht)
      cases n with
      | zero =>
        have hS0 : zeroKolbergS (1 + ((m + 1 : ℕ) : ℤ)) 0 = 0 :=
          (tsum_congr fun i ↦ by cases i <;> simp [zeroKolbergTerm]).trans tsum_zero
        have hR0 : RatFunc.eval (algebraMap AlgC ℂ) 0
            (zeroKolbergR (1 + ((m + 1 : ℕ) : ℤ))) = 0 := by
          have he := Polynomial.hom_eval₂ (zeroKolbergR (1 + ((m + 1 : ℕ) : ℤ))).num
            (RingHom.id AlgC) (algebraMap AlgC ℂ) 0
          rw [RingHom.comp_id, map_zero, Polynomial.eval₂_id, (zeroKolbergR_eval_zero _).2,
            map_zero] at he
          rw [RatFunc.eval, ← he, zero_div]
        simp only [iteratedDeriv_zero, D, zero_mul, hS0, hR0, sub_self, iteratedDeriv_const,
          ↓reduceIte]
      | succ n =>
        have hev : deriv D =ᶠ[𝓝 (0 : ℂ)] 0 :=
          Filter.eventually_of_mem (isOpen_kolbergDomain.mem_nhds zero_mem_kolbergDomain) hderiv0
        rw [iteratedDeriv_succ', hev.iteratedDeriv_eq]; simp
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, (1 : ℤ) - m = k := ⟨(1 - k).toNat, by omega⟩; subst hm; clear hk
    induction m generalizing t with
    | zero => simpa using hbase t ht
    | succ m ih =>
      have heq_i : (1 : ℤ) - ((m + 1 : ℕ) : ℤ) + 1 = 1 - (m : ℤ) := by push_cast; omega
      have hderiv : deriv (fun w ↦ zeroKolbergS (1 - ((m + 1 : ℕ) : ℤ) + 1)
            (w * Complex.exp (-w))) t =
          deriv (fun w ↦ RatFunc.eval (algebraMap AlgC ℂ) w
            (zeroKolbergR (1 - ((m + 1 : ℕ) : ℤ) + 1))) t :=
        Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_kolbergDomain.mem_nhds ht)
          fun w hw ↦ by simpa only [heq_i] using ih hw)
      rw [← hG_ode _ ht, ← hR_ode _ ht, hderiv]

/-- Summability of Kolberg's series on `‖x‖ < e⁻¹` (`main.tex` lines 141–142). -/
theorem kolberg_theorem_summable (a : ℕ) (r : ℚ) (P : Polynomial ℂ)
    {x : ℂ} (hx_norm : ‖x‖ < Real.exp (-1)) :
    Summable fun n : ℕ ↦ if n = 0 then (0 : ℂ) else
      ((n : ℂ) + (r : ℂ)) ^ ((n : ℤ) - (a : ℤ)) * P.eval (n : ℂ) * x ^ n /
        (n.factorial : ℂ) := by
  let Q : Polynomial ℂ := P.comp (Polynomial.X - Polynomial.C (r : ℂ))
  let N : ℕ := Nat.ceil ‖(r : ℂ)‖ + a + 1
  rw [← summable_nat_add_iff N]
  have hsum : Summable fun m : ℕ ↦ ∑ i ∈ Finset.range (Q.natDegree + 1),
      Q.coeff i * kolbergTerm ((a : ℤ) - (i : ℤ)) (m + N) x (r : ℂ) :=
    summable_sum fun i _ ↦ ((summable_kolbergTerm ((a : ℤ) - (i : ℤ)) hx_norm
      (r : ℂ)).mul_left (Q.coeff i)).comp_injective (add_left_injective N)
  refine hsum.congr fun m ↦ ?_; let n : ℕ := m + N
  have hnr : (n : ℂ) + (r : ℂ) ≠ 0 := by
    rw [add_comm]; exact rat_add_nat_ne_zero r (by omega)
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
    show P.eval (n : ℂ) = Q.eval ((n : ℂ) + (r : ℂ)) by simp [Q, Polynomial.eval_comp],
    Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [kolbergTerm_def, add_comm (r : ℂ) (n : ℂ),
    show ((n : ℤ) - ((a : ℤ) - (i : ℤ))) = ((n : ℤ) - (a : ℤ)) + (i : ℤ) by omega,
    zpow_add₀ hnr, zpow_natCast]; ring

/-- **Kolberg's theorem (1962)** (`main.tex` lines 141–142): for any `a > 0`, rational
`r ∉ {-1, -2, ..., -(a - 1)}`, nonzero algebraic-coefficient polynomial `P`, and nonzero
algebraic `x` with `‖x‖ < e⁻¹`,
$\sum_{n=1}^{\infty} (n + r)^{n - a} P(n) \frac{x^n}{n!}$ is transcendental over $\mathbb{Q}$. -/
theorem kolberg_theorem {a : ℕ} (ha : 0 < a) {r : ℚ} (hr : ∀ j ∈ Finset.Ico 1 a, r ≠ -(j : ℚ))
    {P : Polynomial ℂ} (hP : P ≠ 0) (hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i))
    {x : ℂ} (hx0 : x ≠ 0) (hx_norm : ‖x‖ < Real.exp (-1)) (hx_alg : IsAlgebraic ℚ x) :
    Transcendental ℚ (∑' n : ℕ, if n = 0 then (0 : ℂ) else
      ((n : ℂ) + (r : ℂ)) ^ ((n : ℤ) - (a : ℤ)) * P.eval (n : ℂ) * x ^ n /
        (n.factorial : ℂ)) := by
  by_cases hr0 : r = 0
  · subst hr0; let t := treeSeries x
    have ht_eq := treeSeries_mul_exp_neg hx_norm; have ht_kd := treeSeries_mem_kolbergDomain hx_norm
    have ht_trans := complex_transcendental_of_mul_exp_neg_isAlgebraic
      (ht_eq.symm ▸ hx0) (ht_eq.symm ▸ hx_alg)
    have ht_ac : Transcendental AlgC t := complex_transcendental_algebraicClosure_iff.mpr ht_trans
    obtain ⟨P₀, hP₀⟩ := toAlgPoly P hP_alg
    let g : AlgC⟮X⟯ := ∑ i ∈ Finset.range (P.natDegree + 1),
      RatFunc.C (P₀.coeff i) * zeroKolbergR ((a : ℤ) - (i : ℤ))
    have hS_eq : (∑' n : ℕ, if n = 0 then (0 : ℂ) else
        ((n : ℂ) + ((0 : ℚ) : ℂ)) ^ ((n : ℤ) - (a : ℤ)) * P.eval (n : ℂ) * x ^ n /
          (n.factorial : ℂ)) =
        t ^ ((0 : ℚ) : ℂ) * RatFunc.eval (algebraMap AlgC ℂ) t g := by
      have hterm_eq (n : ℕ) : (if n = 0 then (0 : ℂ) else
          ((n : ℂ) + ((0 : ℚ) : ℂ)) ^ ((n : ℤ) - (a : ℤ)) * P.eval (n : ℂ) * x ^ n /
            (n.factorial : ℂ)) =
          ∑ i ∈ Finset.range (P.natDegree + 1),
            P.coeff i * zeroKolbergTerm ((a : ℤ) - (i : ℤ)) n x := by
        cases n with
        | zero => simp [zeroKolbergTerm]
        | succ m =>
          have hm0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.add_one_ne_zero m)
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.add_one_ne_zero m)), Rat.cast_zero,
            add_zero, Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [zeroKolbergTerm, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.add_one_ne_zero m)),
            show ((m + 1 : ℕ) : ℤ) - ((a : ℤ) - (i : ℤ)) =
              ((m + 1 : ℕ) : ℤ) - (a : ℤ) + (i : ℤ) by omega, zpow_add₀ hm0, zpow_natCast]; ring
      simp_rw [hterm_eq]
      rw [Summable.tsum_finsetSum fun i _ ↦ (summable_zeroKolbergTerm _ hx_norm).mul_left _,
        ratFunc_eval_sum_of_transcendental ht_ac, Rat.cast_zero, Complex.cpow_zero, one_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [tsum_mul_left, ratFunc_eval_mul_of_transcendental ht_ac, RatFunc.eval_C,
        ← Polynomial.coeff_map, hP₀, ← zeroKolbergG_eq_ratFunc _ ht_kd, ht_eq]; rfl
    have hg0 : g ≠ 0 := by
      intro hg_zero
      let f : ℂ → ℂ := fun z ↦
        ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * zeroKolbergS ((a : ℤ) - (i : ℤ)) z
      have hf0 (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) (Real.exp (-1))) : f z = 0 := by
        have hzn : ‖z‖ < Real.exp (-1) := by simpa [Metric.mem_ball, dist_zero_right] using hz
        let tz := treeSeries z; have htz_kd := treeSeries_mem_kolbergDomain hzn
        have hdz (i : ℕ) : Polynomial.eval₂ (algebraMap AlgC ℂ) tz
            (zeroKolbergR ((a : ℤ) - (i : ℤ))).denom ≠ 0 := by
          simpa [Polynomial.aeval_def] using zeroKolbergR_denom_ne_zero ((a : ℤ) - (i : ℤ)) htz_kd
        have hev_g := (ratFunc_eval_sum (algebraMap AlgC ℂ) tz (Finset.range (P.natDegree + 1)) _
          fun i _ ↦ eval₂_C_mul_denom_ne_zero _ tz (P₀.coeff i) (hdz i)).2
        rw [show ∑ i ∈ Finset.range (P.natDegree + 1), RatFunc.C (P₀.coeff i) *
            zeroKolbergR ((a : ℤ) - (i : ℤ)) = g from rfl, hg_zero, RatFunc.eval_zero] at hev_g
        change ∑ i ∈ Finset.range (P.natDegree + 1),
          P.coeff i * zeroKolbergS ((a : ℤ) - (i : ℤ)) z = 0
        rw [hev_g]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RatFunc.eval_mul (algebraMap AlgC ℂ) tz (by simp [RatFunc.denom_C]) (hdz i),
          RatFunc.eval_C, ← Polynomial.coeff_map, hP₀, ← zeroKolbergG_eq_ratFunc _ htz_kd,
          treeSeries_mul_exp_neg hzn]
      have hP_zero (j : ℕ) : Polynomial.aeval ((j + (a + 1) : ℕ) : ℂ) P = 0 := by
        let m : ℕ := j + (a + 1); have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hiter0 : iteratedDeriv m f 0 = 0 := by
          have hev : f =ᶠ[𝓝 (0 : ℂ)] 0 :=
            Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (Real.exp_pos (-1))) hf0
          rw [hev.iteratedDeriv_eq]; simp
        have hsum_iter : iteratedDeriv m f 0 = ∑ i ∈ Finset.range (P.natDegree + 1),
            P.coeff i * iteratedDeriv m (zeroKolbergS ((a : ℤ) - (i : ℤ))) 0 := by
          dsimp only [f]
          have hcd (i : ℤ) : ContDiffAt ℂ ⊤ (zeroKolbergS i) 0 :=
            (analyticOnNhd_zeroKolbergS i 0 (Metric.mem_ball_self (Real.exp_pos (-1)))).contDiffAt
          rw [iteratedDeriv_fun_sum fun i _ ↦ (contDiffAt_const.mul (hcd _)).of_le le_top]
          exact Finset.sum_congr rfl fun i _ ↦ iteratedDeriv_const_mul _ ((hcd _).of_le le_top)
        have hfac : ∑ i ∈ Finset.range (P.natDegree + 1),
            P.coeff i * iteratedDeriv m (zeroKolbergS ((a : ℤ) - (i : ℤ))) 0 =
            (m : ℂ) ^ ((m : ℤ) - (a : ℤ)) * Polynomial.aeval (m : ℂ) P := by
          rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
            Polynomial.eval_eq_sum_range, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [iteratedDeriv_zeroKolbergS, ite_eq_right_iff.mpr (by omega),
            show ((m : ℤ) - ((a : ℤ) - (i : ℤ))) = (m : ℤ) - (a : ℤ) + (i : ℤ) by omega,
            zpow_add₀ hm0, zpow_natCast]; ring
        rw [hsum_iter, hfac] at hiter0
        exact (mul_eq_zero.mp hiter0).resolve_left (zpow_ne_zero _ hm0)
      have hinf : (Set.range fun j : ℕ ↦ ((j + (a + 1) : ℕ) : ℂ)).Infinite :=
        Set.infinite_range_of_injective fun i j hij ↦ by
          have : i + (a + 1) = j + (a + 1) := Nat.cast_injective hij; omega
      exact hinf ((finite_aeval_zero P hP).subset fun z ⟨j, hj⟩ ↦ hj ▸ hP_zero j)
    have hrE : ∀ n ∈ monomialExceptionalSet g, (0 : ℚ) ≠ (n : ℚ) := by
      intro n hn h0
      have hn0 : n = 0 := Int.cast_injective h0.symm; subst hn0
      obtain ⟨c, hc⟩ := mem_monomialExceptionalSet_iff_eq_C_mul_zpow.mp hn
      have hdz0 (i : ℕ) : Polynomial.eval₂ (RingHom.id AlgC) 0
          (zeroKolbergR ((a : ℤ) - (i : ℤ))).denom ≠ 0 := by
        rw [Polynomial.eval₂_id]; exact (zeroKolbergR_eval_zero _).1
      have hsum0 : RatFunc.eval (RingHom.id AlgC) 0 g = 0 := by
        dsimp only [g]
        rw [(ratFunc_eval_sum (RingHom.id AlgC) 0 (Finset.range (P.natDegree + 1)) _
          fun i _ ↦ eval₂_C_mul_denom_ne_zero _ 0 (P₀.coeff i) (hdz0 i)).2]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [RatFunc.eval_mul (RingHom.id AlgC) 0 (by simp) (hdz0 i), RatFunc.eval_C]
        simp only [RatFunc.eval, Polynomial.eval₂_id, (zeroKolbergR_eval_zero _).2, zero_div,
          mul_zero]
      have hc0 : c = 0 := (by rw [hc, neg_zero, zpow_zero, mul_one, RatFunc.eval_C,
        RingHom.id_apply] : RatFunc.eval (RingHom.id AlgC) 0 g = c).symm.trans hsum0
      exact hg0 (by rw [hc, hc0, neg_zero, zpow_zero, mul_one, map_zero])
    rw [hS_eq]; exact complex_transcendental_cpow_mul_eval hg0 hrE ht_trans
  · let Q : Polynomial ℂ := P.comp (Polynomial.X - Polynomial.C (r : ℂ))
    have hQ_ne : Q ≠ 0 := fun h0 ↦ by
      rcases Polynomial.comp_eq_zero_iff.mp h0 with hP0 | ⟨_, hX⟩
      · exact hP hP0
      · have hd := congrArg Polynomial.natDegree hX
        rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_C] at hd; omega
    have hQ_alg : ∀ i : ℕ, IsAlgebraic ℚ (Q.coeff i) := by
      obtain ⟨P₀, hP₀⟩ := toAlgPoly P hP_alg
      let Q₀ : AlgC[X] := P₀.comp (Polynomial.X - Polynomial.C (r : AlgC))
      have hQ_map : Q₀.map (algebraMap AlgC ℂ) = Q := by simp [Q₀, Q, Polynomial.map_comp, hP₀]
      intro i; rw [← hQ_map, Polynomial.coeff_map]; exact mem_algebraicClosure_iff.mp (Q₀.coeff i).2
    let I : Finset ℤ := (Finset.range (Q.natDegree + 1)).image (fun j : ℕ ↦ (a : ℤ) - (j : ℤ))
    let A : ℤ → ℂ := fun k ↦ Q.coeff (a - k).toNat
    have hA : ∀ k ∈ I, IsAlgebraic ℚ (A k) := fun k _ ↦ hQ_alg _
    have hAne : ∃ k ∈ I, A k ≠ 0 := ⟨(a : ℤ) - (Q.natDegree : ℤ),
      Finset.mem_image.mpr ⟨Q.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _), rfl⟩, by
        simpa [A] using Polynomial.leadingCoeff_ne_zero.mpr hQ_ne⟩
    have hr_pole : (r : ℂ) ∉ kolbergFertileQuartet.poleSet (I : Set ℤ) := fun hmem ↦ by
      rw [kolbergFertileQuartet_poleSet_eq, Set.mem_iUnion₂] at hmem
      obtain ⟨k, hkI, hk_not⟩ := hmem
      simp only [Set.mem_compl_iff, mem_kolbergDomainY_iff, not_forall, Classical.not_not] at hk_not
      obtain ⟨j, hj_lt, hrj⟩ := hk_not; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hkI
      have hrj_q : r = -(j : ℚ) := by exact_mod_cast hrj
      have hj0 : 1 ≤ j := by
        by_contra h0; have hjz : j = 0 := by omega
        subst hjz; simp only [Nat.cast_zero, neg_zero] at hrj_q; exact hr0 hrj_q
      exact hr j (Finset.mem_Ico.mpr ⟨hj0, by omega⟩) hrj_q
    have hL_eq : ∑ k ∈ I, A k * kolbergQuartet.K k x (r : ℂ) =
        x ^ (r : ℂ) * ((r : ℂ) ^ (-(a : ℤ)) * P.eval 0 + ∑' n : ℕ, if n = 0 then (0 : ℂ) else
          ((n : ℂ) + (r : ℂ)) ^ ((n : ℤ) - (a : ℤ)) * P.eval (n : ℂ) * x ^ n /
            (n.factorial : ℂ)) := by
      have hK_sum : ∑ k ∈ I, A k * kolbergQuartet.K k x (r : ℂ) = x ^ (r : ℂ) *
          ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * kolbergH ((a : ℤ) - j) x (r : ℂ) := by
        rw [Finset.sum_image (fun i _ j _ hij ↦ by omega), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [kolbergQuartet_K, show A ((a : ℤ) - j) = Q.coeff j by simp [A]]; ring
      have hsum_j : ∀ j ∈ Finset.range (Q.natDegree + 1),
          Summable fun n : ℕ ↦ Q.coeff j * kolbergTerm ((a : ℤ) - j) n x (r : ℂ) :=
        fun j _ ↦ (summable_kolbergTerm _ hx_norm (r : ℂ)).mul_left _
      have htsum_j : ∑ j ∈ Finset.range (Q.natDegree + 1),
          Q.coeff j * kolbergH ((a : ℤ) - j) x (r : ℂ) =
          ∑' n : ℕ, ∑ j ∈ Finset.range (Q.natDegree + 1),
            Q.coeff j * kolbergTerm ((a : ℤ) - j) n x (r : ℂ) := by
        simp_rw [kolbergH_def, ← tsum_mul_left]; exact (Summable.tsum_finsetSum hsum_j).symm
      have hzero_term : (∑ j ∈ Finset.range (Q.natDegree + 1),
          Q.coeff j * kolbergTerm ((a : ℤ) - j) 0 x (r : ℂ)) = (r : ℂ) ^ (-(a : ℤ)) * P.eval 0 := by
        have hrC : (r : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hr0
        rw [show P.eval 0 = Q.eval (r : ℂ) by simp [Q, Polynomial.eval_comp],
          Polynomial.eval_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [kolbergTerm_def, Nat.cast_zero, add_zero, zero_sub, neg_sub, pow_zero, mul_one,
          Nat.factorial_zero, Nat.cast_one, div_one, show (j : ℤ) - (a : ℤ) = -(a : ℤ) + j by omega,
          zpow_add₀ hrC, zpow_natCast]; ring
      have hrest : (∑' n : ℕ, ∑ j ∈ Finset.range (Q.natDegree + 1),
          Q.coeff j * kolbergTerm ((a : ℤ) - j) (n + 1) x (r : ℂ)) =
          ∑' n : ℕ, if n = 0 then (0 : ℂ) else
            ((n : ℂ) + (r : ℂ)) ^ ((n : ℤ) - (a : ℤ)) * P.eval (n : ℂ) * x ^ n /
              (n.factorial : ℂ) := by
        conv_rhs => rw [(kolberg_theorem_summable a r P hx_norm).tsum_eq_zero_add]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
        refine tsum_congr fun m ↦ ?_
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.add_one_ne_zero m)),
          show P.eval ((m + 1 : ℕ) : ℂ) = Q.eval (((m + 1 : ℕ) : ℂ) + (r : ℂ)) by
            simp [Q, Polynomial.eval_comp],
          Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [kolbergTerm_def, add_comm (r : ℂ) ((m + 1 : ℕ) : ℂ)]
        by_cases hmr : ((m + 1 : ℕ) : ℂ) + (r : ℂ) = 0
        · have ha_le : a ≤ m + 1 := by
            by_contra hlt
            exact hr (m + 1) (Finset.mem_Ico.mpr ⟨Nat.le_add_left 1 m, not_le.mp hlt⟩)
              (by exact_mod_cast (show (r : ℂ) = -((m + 1 : ℕ) : ℂ) by linear_combination hmr))
          rw [← show ((m + 1 - a : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) - (a : ℤ) by omega,
            ← show ((m + 1 - a + j : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) - ((a : ℤ) - (j : ℤ)) by omega,
            zpow_natCast, zpow_natCast, pow_add]; ring
        · rw [show ((m + 1 : ℕ) : ℤ) - ((a : ℤ) - (j : ℤ)) =
              ((m + 1 : ℕ) : ℤ) - (a : ℤ) + (j : ℤ) by omega, zpow_add₀ hmr, zpow_natCast]; ring
      rw [hK_sum, htsum_j, (summable_sum hsum_j).tsum_eq_zero_add, hzero_term, hrest]
    intro hS_alg
    exact kolberg_linearComb_transcendental I A hA hAne r hr_pole hx0 hx_norm hx_alg <| by
      rw [hL_eq]
      exact (complex_isAlgebraic_cpow_of_isAlgebraic hx0 hx_alg r).mul
        (((isAlgebraic_zpow (isAlgebraic_algebraMap r) (-(a : ℤ))).mul
          (by simpa [← Polynomial.coeff_zero_eq_eval_zero] using hP_alg 0)).add hS_alg)

private lemma haddad_term_eq (a : ℤ) (P : Polynomial ℂ) (x : ℂ) (n : ℕ) :
    let d := P.natDegree
    let P_rev := ∑ i ∈ Finset.range (d + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ (d - i)
    let a' := (max 1 ((d : ℤ) - a)).toNat
    let m := ((a' : ℤ) + a - (d : ℤ)).toNat
    let Q := (Polynomial.X - 1) * Polynomial.X ^ m * P_rev
    (if n < 2 then (0 : ℂ) else ((n : ℂ) - 1) * (n : ℂ) ^ ((n : ℤ) + a) *
        P.eval (1 / (n : ℂ)) * x ^ n / (n.factorial : ℂ)) =
      if n = 0 then (0 : ℂ) else ((n : ℂ) + ((0 : ℚ) : ℂ)) ^ ((n : ℤ) - (a' : ℤ)) *
        Q.eval (n : ℂ) * x ^ n / (n.factorial : ℂ) := by
  intro d P_rev a' m Q
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    simp
  · simp [Q]
  · have hn0 : n ≠ 0 := by omega
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hPre : (n : ℂ) ^ d * P.eval (1 / (n : ℂ)) = P_rev.eval (n : ℂ) := by
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, show P_rev.eval (n : ℂ) =
          ∑ i ∈ Finset.range (d + 1), P.coeff i * (n : ℂ) ^ (d - i) by
        dsimp only [P_rev]; rw [← Polynomial.coe_evalRingHom (n : ℂ), map_sum]
        simp [Polynomial.coe_evalRingHom]]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [one_div, inv_pow, mul_left_comm,
          ← pow_sub₀ (n : ℂ) hnC (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    have hpow : (n : ℂ) ^ ((n : ℤ) - (a' : ℤ)) * (n : ℂ) ^ m * (n : ℂ) ^ d =
        (n : ℂ) ^ ((n : ℤ) + a) := by
      rw [← zpow_natCast (n : ℂ) m, ← zpow_natCast (n : ℂ) d, ← zpow_add₀ hnC, ← zpow_add₀ hnC,
        show ((n : ℤ) - (a' : ℤ)) + (m : ℤ) + (d : ℤ) = (n : ℤ) + a by omega]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h hn0),
      Rat.cast_zero, add_zero]
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_pow, ← hPre]
    rw [show (n : ℂ) ^ ((n : ℤ) + a) =
      (n : ℂ) ^ ((n : ℤ) - (a' : ℤ)) * (n : ℂ) ^ m * (n : ℂ) ^ d from hpow.symm]; ring

/-- Summability of Haddad's example series on `‖x‖ < e⁻¹` (`main.tex` line 149). -/
theorem haddad_example_summable (a : ℤ) (P : Polynomial ℂ) {x : ℂ} (hx_norm : ‖x‖ < Real.exp (-1)) :
    Summable fun n : ℕ ↦ if n < 2 then (0 : ℂ) else
      ((n : ℂ) - 1) * (n : ℂ) ^ ((n : ℤ) + a) * P.eval (1 / (n : ℂ)) * x ^ n /
        (n.factorial : ℂ) := by
  let d := P.natDegree; let a' := (max 1 ((d : ℤ) - a)).toNat
  let P_rev := ∑ i ∈ Finset.range (d + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ (d - i)
  exact (kolberg_theorem_summable a' 0 ((Polynomial.X - 1) *
    Polynomial.X ^ ((a' : ℤ) + a - (d : ℤ)).toNat * P_rev) hx_norm).congr
    fun n ↦ (haddad_term_eq a P x n).symm

/-- **Haddad's example** (`main.tex` lines 148–159): for any `a : ℤ`, nonzero algebraic-coefficient
polynomial `P`, and nonzero algebraic `x` with `‖x‖ < e⁻¹`,
$\sum_{n=2}^{\infty} (n - 1) n^{n + a} P(1 / n) \frac{x^n}{n!}$ is transcendental over $\mathbb{Q}$.
-/
theorem haddad_example (a : ℤ) {P : Polynomial ℂ} (hP : P ≠ 0)
    (hP_alg : ∀ i : ℕ, IsAlgebraic ℚ (P.coeff i)) {x : ℂ} (hx0 : x ≠ 0)
    (hx_norm : ‖x‖ < Real.exp (-1)) (hx_alg : IsAlgebraic ℚ x) :
    Transcendental ℚ (∑' n : ℕ, if n < 2 then (0 : ℂ) else
      ((n : ℂ) - 1) * (n : ℂ) ^ ((n : ℤ) + a) * P.eval (1 / (n : ℂ)) * x ^ n /
        (n.factorial : ℂ)) := by
  let d := P.natDegree; let a' := (max 1 ((d : ℤ) - a)).toNat
  let m := ((a' : ℤ) + a - (d : ℤ)).toNat
  let P_rev := ∑ i ∈ Finset.range (d + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ (d - i)
  let Q : Polynomial ℂ := (Polynomial.X - 1) * Polynomial.X ^ m * P_rev
  have hPre_ne : P_rev ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) h0
    rw [Polynomial.coeff_zero, show P_rev = _ from rfl, ← Polynomial.lcoeff_apply, map_sum] at hc
    have hterm (i : ℕ) (hi : i ∈ Finset.range (d + 1)) : Polynomial.lcoeff ℂ 0
        (Polynomial.C (P.coeff i) * Polynomial.X ^ (d - i)) =
        if i = d then P.coeff d else 0 := by
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hid : i = d
      · subst hid; simp
      · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (fun h ↦ absurd h hid)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)] at hc
    exact Polynomial.leadingCoeff_ne_zero.mpr hP
      (by rw [Polynomial.leadingCoeff, ← show d = P.natDegree from rfl]; exact hc)
  have hX1 : (Polynomial.X - 1 : ℂ[X]) ≠ 0 := by
    rw [← Polynomial.C_1]; exact Polynomial.X_sub_C_ne_zero 1
  have hQ_ne : Q ≠ 0 := mul_ne_zero (mul_ne_zero hX1 (pow_ne_zero m Polynomial.X_ne_zero)) hPre_ne
  have hQ_alg : ∀ i : ℕ, IsAlgebraic ℚ (Q.coeff i) := by
    obtain ⟨P₀, hP₀⟩ := toAlgPoly P hP_alg
    let P_rev₀ : AlgC[X] :=
      ∑ i ∈ Finset.range (d + 1), Polynomial.C (P₀.coeff i) * Polynomial.X ^ (d - i)
    let Q₀ : AlgC[X] := (Polynomial.X - 1) * Polynomial.X ^ m * P_rev₀
    have hPre_map : P_rev₀.map (algebraMap AlgC ℂ) = P_rev := by
      simp_rw [P_rev₀, P_rev, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, ← Polynomial.coeff_map, hP₀]
    have hQ_map : Q₀.map (algebraMap AlgC ℂ) = Q := by simp [Q₀, Q, Polynomial.map_mul, hPre_map]
    intro i; rw [← hQ_map, Polynomial.coeff_map]; exact mem_algebraicClosure_iff.mp (Q₀.coeff i).2
  rw [tsum_congr fun n ↦ haddad_term_eq a P x n]
  exact kolberg_theorem (by omega : 0 < a') (fun j hj h ↦ by
    linarith [show (1 : ℚ) ≤ j from by exact_mod_cast (Finset.mem_Ico.mp hj).1])
    hQ_ne hQ_alg hx0 hx_norm hx_alg

end KolbergTheoremAndHaddadExample

end

end

end Papers.arxiv_2104_12196
