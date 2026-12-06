module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank den Hollander, Maarten Markering,
   "Breaking of ensemble equivalence for dense random graphs under a single constraint",
   arXiv:2107.04351, https://arxiv.org/abs/2107.04351, DOI:
   https://doi.org/10.1017/jpr.2022.127. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04351.ErrataConstructions
public import Papers.arxiv_2107_04351.ReplicaSymmetry

import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Finite
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Source Discrepancy Counterexamples and Intended-Domain Witnesses

Genuine-carrier Lean 4 counterexamples for all four compiled source discrepancies in
`arXiv:2107.04351`, together with joint intended-domain non-vacuity witnesses on `K_4` and `K_6`,
all proved under standard Lean axioms:

1. **Missing factor `1 / 2` in the second-order Taylor coefficient** of the specific relative
   entropy at `T_1(k)` and `T_2(k)` (`erratum1_K4_card_edgeFinset`, `erratum1_K4_maxDegree`,
   `erratum1_taylor_coeff_ne`, `erratum1_paper_asymptotic_false` on `K_4`).
2. **Replica-symmetry subinterval discrepancy** for graphs with `Δ(F) > kZero`: on `K_8`
   (`erratum2_K8_invariants`: `k = 28, Δ = 7`), the planted half-clique graphon witnesses failure
   of both replica symmetry and the exact `s_∞` formula strictly inside `(T_1(28), T_1(7))`
   (`erratum2_rs_claim_false`, `erratum2_thm_entropy_formula_false`), whereas for `K_4`
   (`Δ = 3 ≤ kZero`) the entire breaking interval `(T_1(6), T_2(6))` is uniquely replica symmetric
   (`erratum2_K4_entire_bee_rs`).
3. **Non-uniqueness of the coexistence multiplier `θ̂(k)` for `1 ≤ k ≤ kZero`**: on `K_3`
   (`k = 3 ≤ kZero`), no breaking occurs and the coexistence-multiplier characterization is
   vacuously satisfied by every nonnegative real (`erratum3_K3_no_bee`,
   `erratum3_thetaHat_not_unique`).
4. **Failure of literal Theorem 1.3 and Lemma 5.3 without microcanonical volume regularity**: on
   `K_2 ⊕g K_3` (`k = 4, Δ = 2`) along the prime-count graphical sequence `erratum4Seq n → 32/243`,
   the canonical multipliers converge to `φ_4((32/243)^{1/4})` where `s_∞ = 0`, yet the specific
   relative entropy converges to `-J_4(32/243) > 0` and the microcanonical ensemble stays uniformly
   bounded away in cut distance from the unique constant entropy minimizer
   (`erratum4Theta_soft`, `tendsto_erratum4Theta`, `erratum4_variational_zero`,
   `erratum4_relativeEntropy_tendsto_pos`, `erratum4_lemma5_3_false`).
5. **Intended-domain joint non-vacuity witnesses** on `K_4` (`k = 6, Δ = 3 ≤ kZero`) at `tZero`
   and on `K_6` (`k = 15, Δ = 5 > kZero`) inside `(T_1(15), T_2(15)) ∩ InRSRegion K_6`
   (`intended_domain_witness_K4`, `intended_domain_witness_K6`).
-/

public section

namespace Papers.arxiv_2107_04351

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.DenseGraphLimits
open scoped ENNReal NNReal Topology unitInterval Asymptotics

/-! ### Private Helpers -/

private theorem card_edgeFinset_top_fin (m : ℕ) :
    (⊤ : SimpleGraph (Fin m)).edgeFinset.card = m.choose 2 := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private theorem maxDegree_top_fin {m : ℕ} (hm : 0 < m) :
    (⊤ : SimpleGraph (Fin m)).maxDegree = m - 1 := by
  have hdeg : ∀ v : Fin m, (⊤ : SimpleGraph (Fin m)).degree v = m - 1 := fun v ↦ by
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    have hfilt : Finset.univ.filter (fun w : Fin m ↦ (⊤ : SimpleGraph (Fin m)).Adj v w) =
        Finset.univ.erase v := by
      ext w; simp [SimpleGraph.top_adj, ne_comm]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  refine le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v ↦ (hdeg v).le) ?_
  have hv : (⊤ : SimpleGraph (Fin m)).degree ⟨0, hm⟩ ≤ (⊤ : SimpleGraph (Fin m)).maxDegree :=
    SimpleGraph.degree_le_maxDegree _ _
  rwa [hdeg] at hv

private theorem lFun_le_limitingFreeEnergy_aux {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (θ : ℝ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    lFun θ (F.edgeFinset.card : ℝ) u ≤ limitingFreeEnergy F θ := by
  have h := le_ciSup (bddAbove_limitingFreeEnergy F θ)
    (SeparationQuotient.mk (Graphon.const (volume : Measure I) ⟨u, hu⟩))
  rw [homDensityOnSpace_mk, homDensity_const, graphonEntropy_const] at h
  rwa [limitingFreeEnergy_def, lFun_def, Real.rpow_natCast]

private theorem limitingFreeEnergy_thetaHat_eq_tOne {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hgt : kZero < (F.edgeFinset.card : ℝ)) :
    limitingFreeEnergy F (thetaHat (F.edgeFinset.card : ℝ)) =
      thetaHat (F.edgeFinset.card : ℝ) * tOne (F.edgeFinset.card : ℝ) -
        jFun (F.edgeFinset.card : ℝ) (tOne (F.edgeFinset.card : ℝ)) := by
  set k : ℝ := (F.edgeFinset.card : ℝ)
  have hk : 1 ≤ F.edgeFinset.card := by
    have h1 : (1 : ℝ) ≤ (F.edgeFinset.card : ℝ) := (kZero_spec.1.trans hgt).le
    exact_mod_cast h1
  have hq1 : IsLMax (thetaHat k) k (qOne k) :=
    (isLMax_iff_of_eq_thetaHat hgt).mpr (Or.inl (qOne_def k))
  rw [limitingFreeEnergy_eq_lSup F hk (thetaHat_pos hgt).le, ← hq1.lFun_eq_lSup, lFun_def,
    ← tOne_def, jFun_def, tOne_rpow_inv hgt]

private theorem isMaxOn_thetaHat_of_mem_Ioo {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hgt : kZero < (F.edgeFinset.card : ℝ)) {T₀ : ℝ}
    (hT₀ : T₀ ∈ Ioo (tOne (F.edgeFinset.card : ℝ)) (tTwo (F.edgeFinset.card : ℝ))) :
    IsMaxOn (fun t ↦ t * T₀ - limitingFreeEnergy F t) univ
      (thetaHat (F.edgeFinset.card : ℝ)) := by
  set k : ℝ := (F.edgeFinset.card : ℝ)
  have hden : 0 < tTwo k - tOne k := sub_pos.mpr (tOne_tTwo_chain hgt).2.1
  set a : ℝ := (tTwo k - T₀) / (tTwo k - tOne k)
  set b : ℝ := (T₀ - tOne k) / (tTwo k - tOne k)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hT₀.2.le) hden.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hT₀.1.le) hden.le
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [hden.ne']; ring
  have hcomb : a * tOne k + b * tTwo k = T₀ := by dsimp [a, b]; field_simp [hden.ne']; ring
  have hq1 : qOne k ∈ Icc (0 : ℝ) 1 :=
    ((isLMax_def _ _ _).mp ((isLMax_iff_of_eq_thetaHat hgt).mpr (Or.inl (qOne_def k)))).1
  have hq2 : qTwo k ∈ Icc (0 : ℝ) 1 :=
    ((isLMax_def _ _ _).mp ((isLMax_iff_of_eq_thetaHat hgt).mpr (Or.inr (qTwo_def k)))).1
  have hhat1 : limitingFreeEnergy F (thetaHat k) =
      thetaHat k * tOne k - bernoulliEntropy (qOne k) := by
    rw [limitingFreeEnergy_thetaHat_eq_tOne F hgt, jFun_def, tOne_rpow_inv hgt]
  have hhat2 : limitingFreeEnergy F (thetaHat k) =
      thetaHat k * tTwo k - bernoulliEntropy (qTwo k) := by
    rw [limitingFreeEnergy_thetaHat_eq_tOne F hgt, jFun_common_tangent hgt, jFun_def,
      tTwo_rpow_inv hgt]
  intro t _
  have hle1 := lFun_le_limitingFreeEnergy_aux F t hq1
  have hle2 := lFun_le_limitingFreeEnergy_aux F t hq2
  rw [lFun_def, ← tOne_def] at hle1; rw [lFun_def, ← tTwo_def] at hle2
  have hlin : a * (t * tOne k - bernoulliEntropy (qOne k)) +
      b * (t * tTwo k - bernoulliEntropy (qTwo k)) ≤
      (a + b) * limitingFreeEnergy F t := by
    linarith [mul_le_mul_of_nonneg_left hle1 ha, mul_le_mul_of_nonneg_left hle2 hb]
  rw [hab, one_mul] at hlin
  change t * T₀ - limitingFreeEnergy F t ≤ thetaHat k * T₀ - limitingFreeEnergy F (thetaHat k)
  have hhat_comb : thetaHat k * T₀ - limitingFreeEnergy F (thetaHat k) =
      a * bernoulliEntropy (qOne k) + b * bernoulliEntropy (qTwo k) := by
    linear_combination -a * hhat1 - b * hhat2 - thetaHat k * hcomb +
      limitingFreeEnergy F (thetaHat k) * hab
  have ht_comb : a * (t * tOne k - bernoulliEntropy (qOne k)) +
      b * (t * tTwo k - bernoulliEntropy (qTwo k)) =
      t * T₀ - (a * bernoulliEntropy (qOne k) + b * bernoulliEntropy (qTwo k)) := by
    linear_combination t * hcomb
  linarith

private theorem homDensityFin_bot_right {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hk : 1 ≤ F.edgeFinset.card) (n : ℕ) :
    homDensityFin F (⊥ : SimpleGraph (Fin n)) = 0 := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp hk
  induction e using Sym2.ind with
  | _ u v =>
    have huv : F.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    have hempty : IsEmpty (F →g (⊥ : SimpleGraph (Fin n))) :=
      ⟨fun f ↦ (SimpleGraph.bot_adj _ _).mp (f.map_rel huv)⟩
    rw [homDensityFin_def, Nat.card_of_isEmpty, Nat.cast_zero, zero_div]

private theorem tendsto_homDensityFin_top_right {V : Type*} [Fintype V] (F : SimpleGraph V) :
    Tendsto (fun n : ℕ ↦ homDensityFin F (⊤ : SimpleGraph (Fin n))) atTop (𝓝 1) := by
  set m : ℕ := Fintype.card V
  have hlow : ∀ n : ℕ, (n.descFactorial m : ℝ) / (n : ℝ) ^ m ≤
      homDensityFin F (⊤ : SimpleGraph (Fin n)) := fun n ↦ by
    rw [homDensityFin_def, Fintype.card_fin]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg n) m)
    let emb : (V ↪ Fin n) → (F →g (⊤ : SimpleGraph (Fin n))) := fun f ↦
      ⟨f, fun h ↦ (SimpleGraph.top_adj _ _).mpr (f.injective.ne h.ne)⟩
    have hemb_inj : Function.Injective emb := fun f g h ↦
      DFunLike.ext' (congrArg (fun φ : F →g (⊤ : SimpleGraph (Fin n)) ↦ (φ : V → Fin n)) h)
    have hcard : n.descFactorial m ≤ Nat.card (F →g (⊤ : SimpleGraph (Fin n))) := by
      have h1 : Fintype.card (V ↪ Fin n) = n.descFactorial m := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin]
      rw [← h1, ← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective emb hemb_inj
    exact_mod_cast hcard
  have hprod : Tendsto (fun n : ℕ ↦ ∏ i ∈ Finset.range m, (1 - (i : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    have hterm : ∀ i : ℕ, Tendsto (fun n : ℕ ↦ 1 - (i : ℝ) / (n : ℝ)) atTop (𝓝 1) := fun i ↦ by
      simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
          Tendsto (fun n : ℕ ↦ (i : ℝ) / (n : ℝ)) atTop (𝓝 0))
    induction m with
    | zero => simp
    | succ k ih =>
      simpa only [Finset.prod_range_succ, mul_one] using ih.mul (hterm k)
  have hdesc_lim : Tendsto (fun n : ℕ ↦ (n.descFactorial m : ℝ) / (n : ℝ) ^ m) atTop (𝓝 1) := by
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (max m 1)] with n hn
    have hm_le : m ≤ n := (le_max_left m 1).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast ((le_max_right m 1).trans hn)
    have hdesc : (n.descFactorial m : ℝ) = ∏ i ∈ Finset.range m, ((n : ℝ) - (i : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      exact Nat.cast_sub ((Finset.mem_range.mp hi).le.trans hm_le)
    rw [hdesc, show (n : ℝ) ^ m = ∏ _i ∈ Finset.range m, (n : ℝ) by simp, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [sub_div, div_self hn_pos.ne']
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hdesc_lim tendsto_const_nhds hlow
    fun n ↦ homDensityFin_le_one F _

private noncomputable def chooseCanonicalMultiplier {V : Type*} [Fintype V] (F : SimpleGraph V)
    (T : ℕ → ℝ) (n : ℕ) : ℝ := by
  classical
  exact if h : ∃ θ : ℝ,
      ∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n θ = T n then
    Classical.choose h else 0

private theorem chooseCanonicalMultiplier_soft {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hk : 1 ≤ F.edgeFinset.card) {T : ℕ → ℝ} {T₀ : ℝ}
    (hT : Tendsto T atTop (𝓝 T₀)) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ n in atTop,
      ∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n
        (chooseCanonicalMultiplier F T n) = T n := by
  have hlt : ∀ᶠ n in atTop, T n < homDensityFin F (⊤ : SimpleGraph (Fin n)) := by
    have hmid : T₀ < (T₀ + 1) / 2 := by linarith [hT₀.2]
    have hmid' : (T₀ + 1) / 2 < 1 := by linarith [hT₀.2]
    filter_upwards [hT.eventually (Iio_mem_nhds hmid),
      (tendsto_homDensityFin_top_right F).eventually (Ioi_mem_nhds hmid')] with n h1 h2
    exact h1.trans h2
  filter_upwards [eventually_ge_atTop 1, hT.eventually (Ioi_mem_nhds hT₀.1), hlt] with
      n hn1 hpos htop
  have hex : ∃ θ : ℝ,
      ∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n θ = T n := by
    obtain ⟨θ, hθ, _⟩ := existsUnique_canonicalMultiplier F hn1
      ⟨⊥, ⊤, by rwa [homDensityFin_bot_right F hk n], htop⟩
    exact ⟨θ, hθ⟩
  classical
  simp only [chooseCanonicalMultiplier, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private theorem tendsto_of_unique_limiting_max {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {T θ : ℕ → ℝ} {T₀ θ₀ : ℝ}
    (hT : Tendsto T atTop (𝓝 T₀))
    (hsoft : ∀ᶠ n in atTop,
      ∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n (θ n) = T n)
    (hstrict : ∀ t : ℝ, t ≠ θ₀ →
      t * T₀ - limitingFreeEnergy F t < θ₀ * T₀ - limitingFreeEnergy F θ₀) :
    Tendsto θ atTop (𝓝 θ₀) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let g : ℝ → ℝ := fun t ↦ t * T₀ - limitingFreeEnergy F t
  let gn : ℕ → ℝ → ℝ := fun n t ↦ t * T n - freeEnergy F n t
  have hlim : ∀ t : ℝ, Tendsto (fun n ↦ gn n t) atTop (𝓝 (g t)) := fun t ↦
    (tendsto_const_nhds.mul hT).sub (tendsto_freeEnergy_of_tendsto F tendsto_const_nhds)
  have hL : g (θ₀ - ε) < g θ₀ := hstrict (θ₀ - ε) (by linarith)
  have hR : g (θ₀ + ε) < g θ₀ := hstrict (θ₀ + ε) (by linarith)
  have hevL : ∀ᶠ n in atTop, gn n (θ₀ - ε) < gn n θ₀ := by
    have hdiff := ((hlim θ₀).sub (hlim (θ₀ - ε))).eventually (Ioi_mem_nhds (sub_pos.mpr hL))
    filter_upwards [hdiff] with n hn; linarith
  have hevR : ∀ᶠ n in atTop, gn n (θ₀ + ε) < gn n θ₀ := by
    have hdiff := ((hlim θ₀).sub (hlim (θ₀ + ε))).eventually (Ioi_mem_nhds (sub_pos.mpr hR))
    filter_upwards [hdiff] with n hn; linarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_ge_atTop 1 |>.and (hsoft.and (hevL.and hevR)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rcases hN n hn with ⟨hn1, hsoft_n, hL_n, hR_n⟩
  have hmax_n : IsMaxOn (gn n) univ (θ n) :=
    (canonical_soft_constraint_iff_isMaxOn F hn1 (T n) (θ n)).mp hsoft_n
  have hlin : ConcaveOn ℝ univ (fun t : ℝ ↦ t * T n) :=
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
  have hconc : ConcaveOn ℝ univ (gn n) := hlin.sub (convexOn_freeEnergy F hn1)
  rw [Real.dist_eq, abs_lt]
  constructor
  · by_contra hle; push Not at hle
    have hden : 0 < θ₀ - θ n := by linarith
    set a : ℝ := ε / (θ₀ - θ n)
    set b : ℝ := (θ₀ - ε - θ n) / (θ₀ - θ n)
    have ha : 0 ≤ a := div_nonneg hε.le hden.le
    have hb : 0 ≤ b := div_nonneg (by linarith) hden.le
    have hab : a + b = 1 := by dsimp [a, b]; field_simp [hden.ne']; ring
    have hcomb : a * θ n + b * θ₀ = θ₀ - ε := by dsimp [a, b]; field_simp [hden.ne']; ring
    have hc := hconc.2 (mem_univ (θ n)) (mem_univ θ₀) ha hb hab
    simp only [smul_eq_mul, hcomb] at hc
    have hge : gn n θ₀ ≤ gn n (θ n) := hmax_n (mem_univ θ₀)
    have hge' : gn n θ₀ ≤ a * gn n (θ n) + b * gn n θ₀ := by
      calc gn n θ₀ = a * gn n θ₀ + b * gn n θ₀ := by linear_combination -gn n θ₀ * hab
        _ ≤ a * gn n (θ n) + b * gn n θ₀ := by nlinarith
    linarith
  · by_contra hle; push Not at hle
    have hden : 0 < θ n - θ₀ := by linarith
    set a : ℝ := (θ n - (θ₀ + ε)) / (θ n - θ₀)
    set b : ℝ := ε / (θ n - θ₀)
    have ha : 0 ≤ a := div_nonneg (by linarith) hden.le
    have hb : 0 ≤ b := div_nonneg hε.le hden.le
    have hab : a + b = 1 := by dsimp [a, b]; field_simp [hden.ne']; ring
    have hcomb : a * θ₀ + b * θ n = θ₀ + ε := by dsimp [a, b]; field_simp [hden.ne']; ring
    have hc := hconc.2 (mem_univ θ₀) (mem_univ (θ n)) ha hb hab
    simp only [smul_eq_mul, hcomb] at hc
    have hge : gn n θ₀ ≤ gn n (θ n) := hmax_n (mem_univ θ₀)
    have hge' : gn n θ₀ ≤ a * gn n θ₀ + b * gn n (θ n) := by
      calc gn n θ₀ = a * gn n θ₀ + b * gn n θ₀ := by linear_combination -gn n θ₀ * hab
        _ ≤ a * gn n θ₀ + b * gn n (θ n) := by nlinarith
    linarith

private theorem not_isBigO_cubic_of_ne_coeff_nhdsGT {f : ℝ → ℝ} {x₀ c₁ c₂ : ℝ} (hne : c₁ ≠ c₂)
    (h1 : (fun T ↦ f T - c₁ * (T - x₀) ^ 2) =O[𝓝[>] x₀] fun T ↦ (T - x₀) ^ 3) :
    ¬ ((fun T ↦ f T - c₂ * (T - x₀) ^ 2) =O[𝓝[>] x₀] fun T ↦ (T - x₀) ^ 3) := by
  intro h2
  have hsub : (fun T ↦ (c₂ - c₁) * (T - x₀) ^ 2) =O[𝓝[>] x₀] fun T ↦ (T - x₀) ^ 3 := by
    have h := h1.sub h2
    refine h.congr' (Eventually.of_forall fun T ↦ ?_) EventuallyEq.rfl
    ring
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hsub
  set M : ℝ := max C 0 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hdiff_pos : 0 < |c₂ - c₁| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  set δ : ℝ := |c₂ - c₁| / M
  have hδ : 0 < δ := div_pos hdiff_pos hM
  obtain ⟨T, hTC, hTIoo⟩ := (hC.and (Ioo_mem_nhdsGT (lt_add_of_pos_right x₀ hδ))).exists
  have hpos : 0 < T - x₀ := sub_pos.mpr hTIoo.1
  have hlt : T - x₀ < δ := by linarith [hTIoo.2]
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hpos] at hTC
  have hleC : C * (T - x₀) ^ 3 ≤ M * (T - x₀) ^ 3 :=
    mul_le_mul_of_nonneg_right (by dsimp [M]; linarith [le_max_left C 0]) (by positivity)
  have hleM : |c₂ - c₁| * (T - x₀) ^ 2 ≤ M * (T - x₀) ^ 3 := hTC.trans hleC
  have hdiv : |c₂ - c₁| ≤ M * (T - x₀) := by nlinarith [sq_pos_of_pos hpos]
  have hlt' : M * (T - x₀) < |c₂ - c₁| := by
    calc M * (T - x₀) < M * δ := mul_lt_mul_of_pos_left hlt hM
      _ = |c₂ - c₁| := mul_div_cancel₀ _ hM.ne'
  linarith

private theorem not_isBigO_cubic_of_ne_coeff_nhdsLT {f : ℝ → ℝ} {x₀ c₁ c₂ : ℝ} (hne : c₁ ≠ c₂)
    (h1 : (fun T ↦ f T - c₁ * (T - x₀) ^ 2) =O[𝓝[<] x₀] fun T ↦ (T - x₀) ^ 3) :
    ¬ ((fun T ↦ f T - c₂ * (T - x₀) ^ 2) =O[𝓝[<] x₀] fun T ↦ (T - x₀) ^ 3) := by
  intro h2
  have hsub : (fun T ↦ (c₂ - c₁) * (T - x₀) ^ 2) =O[𝓝[<] x₀] fun T ↦ (T - x₀) ^ 3 := by
    have h := h1.sub h2
    refine h.congr' (Eventually.of_forall fun T ↦ ?_) EventuallyEq.rfl
    ring
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hsub
  set M : ℝ := max C 0 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hdiff_pos : 0 < |c₂ - c₁| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
  set δ : ℝ := |c₂ - c₁| / M
  have hδ : 0 < δ := div_pos hdiff_pos hM
  obtain ⟨T, hTC, hTIoo⟩ := (hC.and (Ioo_mem_nhdsLT (sub_lt_self x₀ hδ))).exists
  have hpos : 0 < x₀ - T := sub_pos.mpr hTIoo.2
  have hlt : x₀ - T < δ := by linarith [hTIoo.1]
  have habs : |T - x₀| = x₀ - T := by rw [abs_of_neg (sub_neg.mpr hTIoo.2)]; ring
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, habs] at hTC
  have hleC : C * (x₀ - T) ^ 3 ≤ M * (x₀ - T) ^ 3 :=
    mul_le_mul_of_nonneg_right (by dsimp [M]; linarith [le_max_left C 0]) (by positivity)
  have hleM : |c₂ - c₁| * (x₀ - T) ^ 2 ≤ M * (x₀ - T) ^ 3 := hTC.trans hleC
  have hdiv : |c₂ - c₁| ≤ M * (x₀ - T) := by nlinarith [sq_pos_of_pos hpos]
  have hlt' : M * (x₀ - T) < |c₂ - c₁| := by
    calc M * (x₀ - T) < M * δ := mul_lt_mul_of_pos_left hlt hM
      _ = |c₂ - c₁| := mul_div_cancel₀ _ hM.ne'
  linarith

/-! ### 1. Erratum 1: Missing Factor `1 / 2` in Theorem 1.8 Taylor Coefficient -/

/-- `K_4` has `6` edges. -/
theorem erratum1_K4_card_edgeFinset : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by
  rw [card_edgeFinset_top_fin]; rfl

/-- `K_4` has maximum degree `3`. -/
theorem erratum1_K4_maxDegree : (⊤ : SimpleGraph (Fin 4)).maxDegree = 3 :=
  maxDegree_top_fin (by omega)

/-- At both coexistence endpoints `T_1(6)` and `T_2(6)` of `K_4`, the printed coefficient
`paperEntropyTaylorCoeff` strictly differs from the true Taylor coefficient
`entropyTaylorCoeff = paperEntropyTaylorCoeff / 2`. -/
theorem erratum1_taylor_coeff_ne :
    paperEntropyTaylorCoeff (tOne 6) 6 ≠ entropyTaylorCoeff (tOne 6) 6 ∧
      paperEntropyTaylorCoeff (tTwo 6) 6 ≠ entropyTaylorCoeff (tTwo 6) 6 := by
  have hk6 : kZero < (6 : ℝ) := lt_trans kZero_bounds.2 (by norm_num)
  have hch := tOne_tTwo_chain hk6
  have ht1 : tOne 6 ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_trans (Real.rpow_pos_of_pos (by norm_num) _) hch.1, hch.2.1.trans hch.2.2⟩
  have ht2 : tTwo 6 ∈ Ioo (0 : ℝ) 1 := ⟨ht1.1.trans hch.2.1, hch.2.2⟩
  have heq1 := entropyTaylorCoeff_eq_half_paper (by norm_num : (0 : ℝ) < 6) ht1
  have heq2 := entropyTaylorCoeff_eq_half_paper (by norm_num : (0 : ℝ) < 6) ht2
  have hpos1 : 0 < entropyTaylorCoeff (tOne 6) 6 := by
    rw [entropyTaylorCoeff_def]; linarith [jFun_deriv2_tOne_pos hk6]
  have hpos2 : 0 < entropyTaylorCoeff (tTwo 6) 6 := by
    rw [entropyTaylorCoeff_def]; linarith [jFun_deriv2_tTwo_pos hk6]
  exact ⟨by linarith, by linarith⟩

/-- Counterexample to the printed second-order Taylor asymptotic in Theorem 1.8 on `K_4`:
the cubic-remainder asymptotic fails with `paperEntropyTaylorCoeff` at both `T_1(6)` and
`T_2(6)`. -/
theorem erratum1_paper_asymptotic_false :
    ¬ ((fun T ↦ specificRelativeEntropyVar (⊤ : SimpleGraph (Fin 4)) T (thetaHat 6) -
          paperEntropyTaylorCoeff (tOne 6) 6 * (T - tOne 6) ^ 2)
        =O[𝓝[>] (tOne 6)] (fun T ↦ (T - tOne 6) ^ 3)) ∧
      ¬ ((fun T ↦ specificRelativeEntropyVar (⊤ : SimpleGraph (Fin 4)) T (thetaHat 6) -
          paperEntropyTaylorCoeff (tTwo 6) 6 * (T - tTwo 6) ^ 2)
        =O[𝓝[<] (tTwo 6)] (fun T ↦ (T - tTwo 6) ^ 3)) := by
  have hk6 : kZero < ((⊤ : SimpleGraph (Fin 4)).edgeFinset.card : ℝ) := by
    rw [erratum1_K4_card_edgeFinset]; norm_num; exact lt_trans kZero_bounds.2 (by norm_num)
  have hdk : (⊤ : SimpleGraph (Fin 4)).maxDegree < (⊤ : SimpleGraph (Fin 4)).edgeFinset.card := by
    rw [erratum1_K4_maxDegree, erratum1_K4_card_edgeFinset]; omega
  obtain ⟨hR, hL⟩ := thm_entropy_asymptotics (⊤ : SimpleGraph (Fin 4)) hk6 hdk
  rw [erratum1_K4_card_edgeFinset] at hR hL
  norm_num at hR hL
  exact ⟨not_isBigO_cubic_of_ne_coeff_nhdsGT erratum1_taylor_coeff_ne.1.symm hR,
    not_isBigO_cubic_of_ne_coeff_nhdsLT erratum1_taylor_coeff_ne.2.symm hL⟩

/-! ### 2. Erratum 2: Replica-Symmetry Subinterval for `Δ(F) > kZero` -/

/-- `K_8` has `28` edges and maximum degree `7`. -/
theorem erratum2_K8_invariants :
    (⊤ : SimpleGraph (Fin 8)).edgeFinset.card = 28 ∧ (⊤ : SimpleGraph (Fin 8)).maxDegree = 7 :=
  ⟨by rw [card_edgeFinset_top_fin]; rfl, maxDegree_top_fin (by omega)⟩

/-- Counterexample to the claim that `(T_1(k), T_1(Δ)]` is replica symmetric when `Δ > kZero`:
for `K_8` (`k = 28, Δ = 7`), `erratum2Density ∈ (T_1(28), T_1(7)) ⊂ (T_1(28), T_2(28))` yet
replica symmetry fails. -/
theorem erratum2_rs_claim_false :
    erratum2Density ∈ Ioo (tOne 28) (tOne 7) ∧ tOne 7 < tTwo 28 ∧
      ¬ IsReplicaSymmetric (⊤ : SimpleGraph (Fin 8)) (1 / 2) erratum2Density := by
  obtain ⟨h1, h2, h3⟩ := erratum2Density_mem_paper_rs_interval
  refine ⟨⟨h1, h2⟩, h3, fun hRS ↦ ?_⟩
  obtain ⟨x, hx, hlt⟩ := erratum2_not_replicaSymmetric
  have hge := (isReplicaSymmetric_def _ _ _).mp hRS x ((mem_constrainedGraphons _).mp hx).ge
  rw [erratum2_K8_invariants.1] at hge
  norm_num at hge
  rw [graphonEntropy_def, jFun_def, bernoulliEntropy_eq_bernoulliRate_sub] at hlt
  linarith

/-- Counterexample to literal Theorem 1.8 on `K_8`: at `erratum2Density ∈ (T_1(28), T_1(7))`,
the true variational specific relative entropy is strictly smaller than `sInftyFormula 28`. -/
theorem erratum2_thm_entropy_formula_false :
    specificRelativeEntropyVar (⊤ : SimpleGraph (Fin 8)) erratum2Density (thetaHat 28) <
      sInftyFormula 28 erratum2Density := by
  have hk28 : kZero < ((⊤ : SimpleGraph (Fin 8)).edgeFinset.card : ℝ) := by
    rw [erratum2_K8_invariants.1]; norm_num; exact lt_trans kZero_bounds.2 (by norm_num)
  have hne : (constrainedGraphons (⊤ : SimpleGraph (Fin 8)) erratum2Density).Nonempty :=
    ⟨plantedHalfCliqueGraphon, (mem_constrainedGraphons _).mpr erratum2Density_def.symm⟩
  have hpsi := limitingFreeEnergy_thetaHat_eq_tOne (⊤ : SimpleGraph (Fin 8)) hk28
  rw [erratum2_K8_invariants.1] at hpsi
  norm_num at hpsi
  have hbdd : BddBelow (graphonEntropy '' constrainedGraphons (⊤ : SimpleGraph (Fin 8))
      erratum2Density) :=
    ⟨-(Real.log 2 / 2), fun _ ⟨y, _, h⟩ ↦ h ▸ (graphonEntropy_mem_Icc y).1⟩
  have hsInf_le : sInf (graphonEntropy '' constrainedGraphons (⊤ : SimpleGraph (Fin 8))
      erratum2Density) ≤ graphonEntropy plantedHalfCliqueGraphon :=
    csInf_le hbdd
      ⟨plantedHalfCliqueGraphon, (mem_constrainedGraphons _).mpr erratum2Density_def.symm, rfl⟩
  rw [specificRelativeEntropyVar_eq_add_sInf _ hne (thetaHat 28), hpsi, sInftyFormula_def]
  linarith [graphonEntropy_plantedHalfClique_lt_const]

/-- Positive contrast for `Δ ≤ kZero`: for `K_4` (`k = 6, Δ = 3 ≤ kZero`), every point of the
entire breaking interval `(T_1(6), T_2(6))` lies in `InRSRegion` and is uniquely replica
symmetric. -/
theorem erratum2_K4_entire_bee_rs {T : ℝ} (hT : T ∈ Ioo (tOne 6) (tTwo 6)) :
    InRSRegion (⊤ : SimpleGraph (Fin 4)) T ∧
      IsUniqueReplicaSymmetric (⊤ : SimpleGraph (Fin 4)) (1 / 2) T := by
  have hk6 : kZero < (6 : ℝ) := lt_trans kZero_bounds.2 (by norm_num)
  have hch := tOne_tTwo_chain hk6
  have hd3 : ((⊤ : SimpleGraph (Fin 4)).maxDegree : ℝ) ≤ kZero := by
    rw [erratum1_K4_maxDegree]; norm_num; linarith [kZero_bounds.1]
  have hT_gt : (1 / 2 : ℝ) ^ (⊤ : SimpleGraph (Fin 4)).edgeFinset.card < T := by
    rw [erratum1_K4_card_edgeFinset, ← Real.rpow_natCast]
    simpa using hch.1.trans hT.1
  have hRS : InRSRegion (⊤ : SimpleGraph (Fin 4)) T :=
    (inRSRegion_iff_of_le_kZero _ hd3 T).mpr ⟨hT_gt.le, hT.2.trans hch.2.2⟩
  refine ⟨hRS, (unique_graphonEntropy_minimizer_of_inRSRegion (⊤ : SimpleGraph (Fin 4)) ?_ ?_ hRS
    hT_gt).1⟩
  · rw [erratum1_K4_card_edgeFinset]; omega
  · rw [erratum1_K4_maxDegree]; omega

/-! ### 3. Erratum 3: Non-Uniqueness of `θ̂(k)` in Theorem 1.5(b) for `1 ≤ k ≤ kZero` -/

/-- For `K_3` (`k = 3 ≤ kZero`), ensemble equivalence holds throughout `[(1/2)^3, 1)`. -/
theorem erratum3_K3_no_bee {T₀ θ₀ : ℝ} (hT₀ : T₀ ∈ Ico ((1 / 2 : ℝ) ^ 3) 1)
    (hmax : IsMaxOn (fun t ↦ t * T₀ - limitingFreeEnergy (⊤ : SimpleGraph (Fin 3)) t) univ θ₀) :
    specificRelativeEntropyVar (⊤ : SimpleGraph (Fin 3)) T₀ θ₀ = 0 := by
  have hcard : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
    rw [card_edgeFinset_top_fin]; rfl
  have hk1 : 1 ≤ (⊤ : SimpleGraph (Fin 3)).edgeFinset.card := by omega
  have hle : ((⊤ : SimpleGraph (Fin 3)).edgeFinset.card : ℝ) ≤ kZero := by
    rw [hcard]; norm_num; linarith [kZero_bounds.1]
  exact (thm_subgraph_bee_iff (⊤ : SimpleGraph (Fin 3)) hk1 (by rwa [hcard]) hmax).1 hle

/-- Counterexample to the unqualified uniqueness of `θ̂(k)` in Theorem 1.5(b) for `1 ≤ k ≤ kZero`:
for `K_3` (`k = 3`), both `0` and `1` satisfy the coexistence-multiplier specification vacuously. -/
theorem erratum3_thetaHat_not_unique :
    ¬ ∃! θHat_val : ℝ, 0 ≤ θHat_val ∧
      ∀ {T₀ θ₀ : ℝ},
        T₀ ∈ Ico ((1 / 2 : ℝ) ^ (⊤ : SimpleGraph (Fin 3)).edgeFinset.card) 1 →
        IsMaxOn (fun t ↦ t * T₀ - limitingFreeEnergy (⊤ : SimpleGraph (Fin 3)) t) univ θ₀ →
        specificRelativeEntropyVar (⊤ : SimpleGraph (Fin 3)) T₀ θ₀ ≠ 0 → θ₀ = θHat_val := by
  have hcard : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
    rw [card_edgeFinset_top_fin]; rfl
  rintro ⟨θ, _, huniq⟩
  have hsat : ∀ c : ℝ, 0 ≤ c →
      0 ≤ c ∧ ∀ {T₀ θ₀ : ℝ},
        T₀ ∈ Ico ((1 / 2 : ℝ) ^ (⊤ : SimpleGraph (Fin 3)).edgeFinset.card) 1 →
        IsMaxOn (fun t ↦ t * T₀ - limitingFreeEnergy (⊤ : SimpleGraph (Fin 3)) t) univ θ₀ →
        specificRelativeEntropyVar (⊤ : SimpleGraph (Fin 3)) T₀ θ₀ ≠ 0 → θ₀ = c := fun c hc ↦
    ⟨hc, fun hT₀ hmax hne ↦ absurd (erratum3_K3_no_bee (by rwa [← hcard]) hmax) hne⟩
  have h0 : (0 : ℝ) = θ := huniq 0 (hsat 0 le_rfl)
  have h1 : (1 : ℝ) = θ := huniq 1 (hsat 1 zero_le_one)
  linarith

/-! ### 4. Erratum 4: Failure of Literal Theorem 1.3 and Lemma 5.3 without Regularity -/

/-- Canonical multiplier sequence `θ_n` realizing the soft constraint `E_can[t(K_2 ⊕g K_3, G)] =
erratum4Seq n` for all sufficiently large `n`. -/
noncomputable def erratum4Theta (n : ℕ) : ℝ :=
  chooseCanonicalMultiplier erratum4Graph erratum4Seq n

/-- Eventually `erratum4Theta n` solves the canonical soft constraint for `erratum4Seq n`. -/
theorem erratum4Theta_soft :
    ∀ᶠ n in atTop,
      ∫ G : SimpleGraph (Fin n), homDensityFin erratum4Graph G ∂
        canonicalMeasure erratum4Graph n (erratum4Theta n) = erratum4Seq n :=
  chooseCanonicalMultiplier_soft erratum4Graph (by rw [erratum4Graph_edgeCard]; omega)
    tendsto_erratum4Seq ⟨by rw [erratum4Target_def]; norm_num, by rw [erratum4Target_def]; norm_num⟩

private theorem erratum4_limiting_max_spec :
    let θ₀ : ℝ := phiFun 4 (erratum4Target ^ (1 / 4 : ℝ))
    0 ≤ θ₀ ∧
      limitingFreeEnergy erratum4Graph θ₀ = θ₀ * erratum4Target - jFun 4 erratum4Target ∧
      IsMaxOn (fun t ↦ t * erratum4Target - limitingFreeEnergy erratum4Graph t) univ θ₀ ∧
      ∀ t : ℝ, t ≠ θ₀ →
        t * erratum4Target - limitingFreeEnergy erratum4Graph t <
          θ₀ * erratum4Target - limitingFreeEnergy erratum4Graph θ₀ := by
  set u₀ : ℝ := erratum4Target ^ (1 / 4 : ℝ)
  set θ₀ : ℝ := phiFun 4 u₀
  have hT_pos : 0 < erratum4Target := by rw [erratum4Target_def]; norm_num
  have hT_Ico : erratum4Target ∈ Ico ((1 / 2 : ℝ) ^ erratum4Graph.edgeFinset.card) 1 := by
    rw [erratum4Graph_edgeCard, erratum4Target_def]; norm_num
  have hu₀_pow : u₀ ^ (4 : ℝ) = erratum4Target := by
    dsimp [u₀]; rw [← Real.rpow_mul hT_pos.le]; norm_num
  have hu₀_pow_nat : u₀ ^ erratum4Graph.edgeFinset.card = erratum4Target := by
    rw [erratum4Graph_edgeCard, ← Real.rpow_natCast]; simpa using hu₀_pow
  have hu₀_Ico : u₀ ∈ Ico (1 / 2 : ℝ) 1 := by
    refine ⟨?_, Real.rpow_lt_one hT_pos.le (by rw [erratum4Target_def]; norm_num) (by norm_num)⟩
    have h1 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (1 / 2) ^ (4 : ℝ))
      (show (1 / 2 : ℝ) ^ (4 : ℝ) ≤ erratum4Target by
        rw [erratum4Target_def, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h1
  have hu₀_Icc : u₀ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu₀_Ico.1], hu₀_Ico.2.le⟩
  obtain ⟨hθ₀_nn, hu₀_max⟩ := forall_exists_theta_isLMax_of_le_kZero (by norm_num : (1 : ℝ) ≤ 4)
    kZero_gt_four.le hu₀_Ico
  have hk1 : 1 ≤ erratum4Graph.edgeFinset.card := by rw [erratum4Graph_edgeCard]; omega
  have hpsi : limitingFreeEnergy erratum4Graph θ₀ =
      θ₀ * erratum4Target - jFun 4 erratum4Target := by
    have h1 := limitingFreeEnergy_eq_lSup erratum4Graph hk1 hθ₀_nn
    rw [erratum4Graph_edgeCard] at h1; norm_num at h1
    rw [h1, ← hu₀_max.lFun_eq_lSup, lFun_def, hu₀_pow, jFun_def]
  have hmax : IsMaxOn (fun t ↦ t * erratum4Target - limitingFreeEnergy erratum4Graph t) univ θ₀ :=
    fun t _ ↦ by
      have hle := lFun_le_limitingFreeEnergy_aux erratum4Graph t hu₀_Icc
      rw [erratum4Graph_edgeCard] at hle; norm_num at hle
      rw [lFun_def, hu₀_pow, ← jFun_def (k := 4) (x := erratum4Target)] at hle
      change t * erratum4Target - limitingFreeEnergy erratum4Graph t ≤
        θ₀ * erratum4Target - limitingFreeEnergy erratum4Graph θ₀
      linarith
  refine ⟨hθ₀_nn, hpsi, hmax, fun t hne ↦ lt_of_le_of_ne (hmax (mem_univ t)) fun heq ↦ hne ?_⟩
  have hmax_t : IsMaxOn (fun s ↦ s * erratum4Target - limitingFreeEnergy erratum4Graph s) univ t :=
    fun s _ ↦ (hmax (mem_univ s)).trans_eq heq.symm
  have hu₀_max' : IsLMax θ₀ (erratum4Graph.edgeFinset.card : ℝ) u₀ := by
    rw [erratum4Graph_edgeCard]; simpa using hu₀_max
  exact (thm_subgraph_a erratum4Graph hk1 hT_Ico hmax_t).2 θ₀ hθ₀_nn u₀ hu₀_max' hu₀_pow_nat

/-- The canonical multipliers `erratum4Theta n` converge to `φ_4((32 / 243)^{1/4})`. -/
theorem tendsto_erratum4Theta :
    Tendsto erratum4Theta atTop (𝓝 (phiFun 4 (erratum4Target ^ (1 / 4 : ℝ)))) :=
  tendsto_of_unique_limiting_max erratum4Graph tendsto_erratum4Seq erratum4Theta_soft
    erratum4_limiting_max_spec.2.2.2

/-- The variational specific relative entropy vanishes for `(K_2 ⊕g K_3, 32 / 243)`. -/
theorem erratum4_variational_zero :
    specificRelativeEntropyVar erratum4Graph erratum4Target
      (phiFun 4 (erratum4Target ^ (1 / 4 : ℝ))) = 0 := by
  have hk1 : 1 ≤ erratum4Graph.edgeFinset.card := by rw [erratum4Graph_edgeCard]; omega
  have hT_Ico : erratum4Target ∈ Ico ((1 / 2 : ℝ) ^ erratum4Graph.edgeFinset.card) 1 := by
    rw [erratum4Graph_edgeCard, erratum4Target_def]; norm_num
  have hle : (erratum4Graph.edgeFinset.card : ℝ) ≤ kZero := by
    rw [erratum4Graph_edgeCard]; norm_num; exact kZero_gt_four.le
  exact (thm_subgraph_bee_iff erratum4Graph hk1 hT_Ico erratum4_limiting_max_spec.2.2.1).1 hle

/-- Counterexample to literal Theorem 1.3 without microcanonical volume regularity: along the
graphical sequence `erratum4Seq n → 32 / 243` with canonical multipliers `erratum4Theta n`, the
specific relative entropy converges to `-J_4(32 / 243) > 0`, whereas the variational formula
predicts `0`. -/
theorem erratum4_relativeEntropy_tendsto_pos :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) *
        relativeEntropy erratum4Graph n (erratum4Seq n) (erratum4Theta n))
      atTop (𝓝 (-jFun 4 erratum4Target)) ∧
      0 < -jFun 4 erratum4Target ∧
      ¬ Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) *
          relativeEntropy erratum4Graph n (erratum4Seq n) (erratum4Theta n))
        atTop (𝓝 (specificRelativeEntropyVar erratum4Graph erratum4Target
          (phiFun 4 (erratum4Target ^ (1 / 4 : ℝ))))) := by
  set θ₀ : ℝ := phiFun 4 (erratum4Target ^ (1 / 4 : ℝ))
  have hlim : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) *
      relativeEntropy erratum4Graph n (erratum4Seq n) (erratum4Theta n))
      atTop (𝓝 (-jFun 4 erratum4Target)) := by
    have h1 := tendsto_erratum4_microcanonical_log_card.neg.sub
      ((tendsto_erratum4Theta.mul tendsto_erratum4Seq).sub
        (tendsto_freeEnergy_of_tendsto erratum4Graph tendsto_erratum4Theta))
    rw [neg_zero, zero_sub, erratum4_limiting_max_spec.2.1,
      show -(θ₀ * erratum4Target - (θ₀ * erratum4Target - jFun 4 erratum4Target)) =
        -jFun 4 erratum4Target by ring] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn2 : ((n : ℝ) ^ 2) ≠ 0 := by positivity
    rw [relativeEntropy_eq_of_isGraphical erratum4Graph (erratum4Seq_graphical n) (erratum4Theta n)]
    field_simp [hn2]
  have hpos : 0 < -jFun 4 erratum4Target := by
    have hT_pos : 0 < erratum4Target := by rw [erratum4Target_def]; norm_num
    have hu_lt : erratum4Target ^ (1 / 4 : ℝ) < 1 :=
      Real.rpow_lt_one hT_pos.le (by rw [erratum4Target_def]; norm_num) (by norm_num)
    have hu_ge : (1 / 2 : ℝ) ≤ erratum4Target ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (1 / 2) ^ (4 : ℝ))
        (show (1 / 2 : ℝ) ^ (4 : ℝ) ≤ erratum4Target by
          rw [erratum4Target_def, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num)
        (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        show (4 : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h1
    have hlt := strictMonoOn_bernoulliEntropy ⟨hu_ge, hu_lt.le⟩ ⟨by norm_num, le_rfl⟩ hu_lt
    rw [bernoulliEntropy_one, ← jFun_def] at hlt
    linarith
  refine ⟨hlim, hpos, fun hlim0 ↦ ?_⟩
  rw [erratum4_variational_zero] at hlim0
  linarith [tendsto_nhds_unique hlim hlim0]

/-- Counterexample to literal Lemma 5.3 without microcanonical regularity: `(K_2 ⊕g K_3, 32 / 243)`
is uniquely replica symmetric (its unique constrained entropy minimizer is the constant graphon
`(32 / 243)^{1/4}`), yet under `microcanonicalMeasure erratum4Graph n (erratum4Seq n)` the
probability of remaining at cut distance at least `c₀ > 0` from this constant graphon equals `1`
eventually and fails to converge to `0`. -/
theorem erratum4_lemma5_3_false :
    IsUniqueReplicaSymmetric erratum4Graph (1 / 2) erratum4Target ∧
      ∃ c₀ > 0,
        (∀ᶠ n in atTop,
          (microcanonicalMeasure erratum4Graph n (erratum4Seq n)
            {G | c₀ ≤ dist (SeparationQuotient.mk (finiteGraphGraphon G) : GraphonSpaceI)
              (SeparationQuotient.mk (Graphon.const (volume : Measure I)
                ⟨erratum4Target ^ (1 / 4 : ℝ),
                  Real.rpow_nonneg (by rw [erratum4Target_def]; norm_num) _,
                  Real.rpow_le_one (by rw [erratum4Target_def]; norm_num)
                    (by rw [erratum4Target_def]; norm_num) (by norm_num)⟩))}).toReal = 1) ∧
        ¬ Tendsto (fun n ↦
          (microcanonicalMeasure erratum4Graph n (erratum4Seq n)
            {G | c₀ ≤ dist (SeparationQuotient.mk (finiteGraphGraphon G) : GraphonSpaceI)
              (SeparationQuotient.mk (Graphon.const (volume : Measure I)
                ⟨erratum4Target ^ (1 / 4 : ℝ),
                  Real.rpow_nonneg (by rw [erratum4Target_def]; norm_num) _,
                  Real.rpow_le_one (by rw [erratum4Target_def]; norm_num)
                    (by rw [erratum4Target_def]; norm_num) (by norm_num)⟩))}).toReal)
          atTop (𝓝 0) := by
  have hk1 : 1 ≤ erratum4Graph.edgeFinset.card := by rw [erratum4Graph_edgeCard]; omega
  have hd1 : 1 ≤ erratum4Graph.maxDegree := by rw [erratum4Graph_maxDegree]; omega
  have hd_le : (erratum4Graph.maxDegree : ℝ) ≤ kZero := by
    rw [erratum4Graph_maxDegree]; norm_num; linarith [kZero_bounds.1]
  have hT_gt : (1 / 2 : ℝ) ^ erratum4Graph.edgeFinset.card < erratum4Target := by
    rw [erratum4Graph_edgeCard, erratum4Target_def]; norm_num
  have hRS : InRSRegion erratum4Graph erratum4Target :=
    (inRSRegion_iff_of_le_kZero erratum4Graph hd_le erratum4Target).mpr
      ⟨hT_gt.le, by rw [erratum4Target_def]; norm_num⟩
  have hURS : IsUniqueReplicaSymmetric erratum4Graph (1 / 2) erratum4Target :=
    (unique_graphonEntropy_minimizer_of_inRSRegion erratum4Graph hk1 hd1 hRS hT_gt).1
  obtain ⟨c₀, hc₀, hev⟩ := erratum4_microcanonical_bounded_away
  have hprob1 : ∀ᶠ n in atTop,
      (microcanonicalMeasure erratum4Graph n (erratum4Seq n)
        {G | c₀ ≤ dist (SeparationQuotient.mk (finiteGraphGraphon G) : GraphonSpaceI)
          (SeparationQuotient.mk (Graphon.const (volume : Measure I)
            ⟨erratum4Target ^ (1 / 4 : ℝ),
              Real.rpow_nonneg (by rw [erratum4Target_def]; norm_num) _,
              Real.rpow_le_one (by rw [erratum4Target_def]; norm_num)
                (by rw [erratum4Target_def]; norm_num) (by norm_num)⟩))}).toReal = 1 := by
    filter_upwards [hev] with n hn
    have hgr := erratum4Seq_graphical n
    have : IsProbabilityMeasure (microcanonicalMeasure erratum4Graph n (erratum4Seq n)) :=
      isProbabilityMeasure_microcanonicalMeasure erratum4Graph hgr
    have hsub : microcanonicalSet erratum4Graph n (erratum4Seq n) ⊆
        {G | c₀ ≤ dist (SeparationQuotient.mk (finiteGraphGraphon G) : GraphonSpaceI)
          (SeparationQuotient.mk (Graphon.const (volume : Measure I)
            ⟨erratum4Target ^ (1 / 4 : ℝ),
              Real.rpow_nonneg (by rw [erratum4Target_def]; norm_num) _,
              Real.rpow_le_one (by rw [erratum4Target_def]; norm_num)
                (by rw [erratum4Target_def]; norm_num) (by norm_num)⟩))} := hn
    have hmeas1 : microcanonicalMeasure erratum4Graph n (erratum4Seq n)
        {G | c₀ ≤ dist (SeparationQuotient.mk (finiteGraphGraphon G) : GraphonSpaceI)
          (SeparationQuotient.mk (Graphon.const (volume : Measure I)
            ⟨erratum4Target ^ (1 / 4 : ℝ),
              Real.rpow_nonneg (by rw [erratum4Target_def]; norm_num) _,
              Real.rpow_le_one (by rw [erratum4Target_def]; norm_num)
                (by rw [erratum4Target_def]; norm_num) (by norm_num)⟩))} = 1 := by
      refine le_antisymm prob_le_one ?_
      have hself : microcanonicalMeasure erratum4Graph n (erratum4Seq n)
          (microcanonicalSet erratum4Graph n (erratum4Seq n)) = 1 := by
        rw [microcanonicalMeasure_def]
        exact ProbabilityTheory.uniformOn_self (Set.toFinite _) ((isGraphical_def _ _ _).mp hgr)
      exact hself ▸ measure_mono hsub
    rw [hmeas1, ENNReal.toReal_one]
  refine ⟨hURS, c₀, hc₀, hprob1, fun h0 ↦ ?_⟩
  have h1 : Tendsto (fun n ↦
      (microcanonicalMeasure erratum4Graph n (erratum4Seq n)
        {G | c₀ ≤ dist (SeparationQuotient.mk (finiteGraphGraphon G) : GraphonSpaceI)
          (SeparationQuotient.mk (Graphon.const (volume : Measure I)
            ⟨erratum4Target ^ (1 / 4 : ℝ),
              Real.rpow_nonneg (by rw [erratum4Target_def]; norm_num) _,
              Real.rpow_le_one (by rw [erratum4Target_def]; norm_num)
                (by rw [erratum4Target_def]; norm_num) (by norm_num)⟩))}).toReal)
      atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (by filter_upwards [hprob1] with n hn; exact hn.symm)
  linarith [tendsto_nhds_unique h1 h0]

/-! ### 5. Intended-Domain Joint Non-Vacuity Witnesses (`K_4` and `K_6`) -/

/-- Intended-domain joint non-vacuity witness on `K_4` (`k = 6 > kZero`, `Δ = 3 ≤ kZero`) at
`T₀ = tZero`: all hypotheses and conclusions of `th_Limit`, `thm_subgraph_a`/`b`,
`thm_phase_a_1d`, `thm_entropy_exact`, and `unique_graphonEntropy_minimizer_of_inRSRegion` hold
simultaneously with an explicit microcanonically regular sequence `T n → tZero` and canonical
multiplier sequence `θ n → thetaHat 6`. -/
theorem intended_domain_witness_K4 :
    let K4 : SimpleGraph (Fin 4) := ⊤
    K4.edgeFinset.card = 6 ∧
      K4.maxDegree = 3 ∧
      kZero < (K4.edgeFinset.card : ℝ) ∧
      (K4.maxDegree : ℝ) ≤ kZero ∧
      tZero ∈ Ioo (tOne 6) (tTwo 6) ∧
      kCrit tZero < (K4.edgeFinset.card : ℝ) ∧
      InRSRegion K4 tZero ∧
      IsUniqueReplicaSymmetric K4 (1 / 2) tZero ∧
      IsMaxOn (fun t ↦ t * tZero - limitingFreeEnergy K4 t) univ (thetaHat 6) ∧
      0 < specificRelativeEntropyVar K4 tZero (thetaHat 6) ∧
      specificRelativeEntropyVar K4 tZero (thetaHat 6) = sInftyFormula 6 tZero ∧
      spectralGapFormula 6 tZero < 0 ∧
      ∃ T θ : ℕ → ℝ,
        IsMicrocanonicallyRegular K4 T tZero ∧
        (∀ᶠ n in atTop,
          ∫ G : SimpleGraph (Fin n), homDensityFin K4 G ∂canonicalMeasure K4 n (θ n) = T n) ∧
        Tendsto θ atTop (𝓝 (thetaHat 6)) ∧
        Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) * relativeEntropy K4 n (T n) (θ n))
          atTop (𝓝 (specificRelativeEntropyVar K4 tZero (thetaHat 6))) := by
  let K4 : SimpleGraph (Fin 4) := ⊤
  have hcard : K4.edgeFinset.card = 6 := erratum1_K4_card_edgeFinset
  have hdeg : K4.maxDegree = 3 := erratum1_K4_maxDegree
  have hk1 : 1 ≤ K4.edgeFinset.card := by omega
  have hk6 : kZero < (6 : ℝ) := lt_trans kZero_bounds.2 (by norm_num)
  have hk_gt : kZero < (K4.edgeFinset.card : ℝ) := by rw [hcard]; norm_num; exact hk6
  have hd_le : (K4.maxDegree : ℝ) ≤ kZero := by rw [hdeg]; norm_num; linarith [kZero_bounds.1]
  have hkcrit : kCrit tZero < (K4.edgeFinset.card : ℝ) := by rw [kCrit_tZero]; exact hk_gt
  have htZero_Ioo : tZero ∈ Ioo (tOne 6) (tTwo 6) := by
    have hne := (thm_phase_a_1d (k := 6) tZero_mem_Ioo).2.mpr (by rw [kCrit_tZero]; exact hk6)
    by_contra hnot
    exact hne ((jConvexEnvelope_eq_jFun_iff hk6 (Ioo_subset_Icc_self tZero_mem_Ioo)).mpr hnot)
  obtain ⟨hRS, hURS⟩ := erratum2_K4_entire_bee_rs htZero_Ioo
  have htZero_Ioo' :
      tZero ∈ Ioo (tOne (K4.edgeFinset.card : ℝ)) (tTwo (K4.edgeFinset.card : ℝ)) := by
    rw [hcard]; norm_num; exact htZero_Ioo
  have hmax : IsMaxOn (fun t ↦ t * tZero - limitingFreeEnergy K4 t) univ (thetaHat 6) := by
    have h := isMaxOn_thetaHat_of_mem_Ioo K4 hk_gt htZero_Ioo'
    rw [hcard] at h; norm_num at h; exact h
  obtain ⟨hform1, _, hpos⟩ := thm_entropy_exact K4 hk_gt htZero_Ioo' hRS
  rw [hcard] at hform1 hpos; norm_num at hform1 hpos
  have hform : specificRelativeEntropyVar K4 tZero (thetaHat 6) = sInftyFormula 6 tZero := by
    rw [hform1, sInftyFormula_def]
  have hspec : spectralGapFormula 6 tZero < 0 := spectralGapFormula_neg hk6 htZero_Ioo
  obtain ⟨T, hreg⟩ := exists_isMicrocanonicallyRegular K4 hk1 (Ioo_subset_Icc_self tZero_mem_Ioo)
  let θ : ℕ → ℝ := chooseCanonicalMultiplier K4 T
  have hT_lim : Tendsto T atTop (𝓝 tZero) :=
    ((isMicrocanonicallyRegular_def K4 T tZero).mp hreg).2.1
  have hsoft : ∀ᶠ n in atTop,
      ∫ G : SimpleGraph (Fin n), homDensityFin K4 G ∂canonicalMeasure K4 n (θ n) = T n :=
    chooseCanonicalMultiplier_soft K4 hk1 hT_lim tZero_mem_Ioo
  have hstrict : ∀ t : ℝ, t ≠ thetaHat 6 →
      t * tZero - limitingFreeEnergy K4 t <
        thetaHat 6 * tZero - limitingFreeEnergy K4 (thetaHat 6) :=
    fun t hne ↦ lt_of_le_of_ne (hmax (mem_univ t)) fun heq ↦ hne <| by
      have hmax_t : IsMaxOn (fun s ↦ s * tZero - limitingFreeEnergy K4 s) univ t :=
        fun s _ ↦ (hmax (mem_univ s)).trans_eq heq.symm
      have hT_Ico : tZero ∈ Ico ((1 / 2 : ℝ) ^ K4.edgeFinset.card) 1 :=
        ((inRSRegion_def K4 tZero).mp hRS).1
      have hbee := (thm_subgraph_bee_iff K4 hk1 hT_Ico hmax_t).2 hk_gt
      have ht_eq := hbee.2 (hbee.1.mpr htZero_Ioo')
      rw [hcard] at ht_eq; norm_num at ht_eq; exact ht_eq
  have hθ_lim : Tendsto θ atTop (𝓝 (thetaHat 6)) :=
    tendsto_of_unique_limiting_max K4 hT_lim hsoft hstrict
  have hne_W : (constrainedGraphons K4 tZero).Nonempty :=
    nonempty_constrainedGraphons K4 hk1 (Ioo_subset_Icc_self tZero_mem_Ioo)
  have hlim := th_Limit K4 hreg hθ_lim hne_W
  exact ⟨hcard, hdeg, hk_gt, hd_le, htZero_Ioo, hkcrit, hRS, hURS, hmax, hpos, hform, hspec,
    T, θ, hreg, hsoft, hθ_lim, hlim⟩

/-- Intended-domain joint non-vacuity witness on `K_6` (`k = 15 > kZero`, `Δ = 5 > kZero`,
`Δ < k`): there exists `T₀ ∈ (T_1(15), T_2(15)) ∩ InRSRegion K_6` at which unique replica
symmetry, strict positivity and exactness of `s_∞`, and negativity of `spectralGapFormula`
all hold simultaneously. -/
theorem intended_domain_witness_K6 :
    let K6 : SimpleGraph (Fin 6) := ⊤
    K6.edgeFinset.card = 15 ∧
      K6.maxDegree = 5 ∧
      kZero < (K6.edgeFinset.card : ℝ) ∧
      kZero < (K6.maxDegree : ℝ) ∧
      K6.maxDegree < K6.edgeFinset.card ∧
      ∃ T₀ ∈ Ioo (tOne 15) (tTwo 15),
        InRSRegion K6 T₀ ∧
        IsUniqueReplicaSymmetric K6 (1 / 2) T₀ ∧
        0 < specificRelativeEntropyVar K6 T₀ (thetaHat 15) ∧
        specificRelativeEntropyVar K6 T₀ (thetaHat 15) = sInftyFormula 15 T₀ ∧
        spectralGapFormula 15 T₀ < 0 := by
  let K6 : SimpleGraph (Fin 6) := ⊤
  have hcard : K6.edgeFinset.card = 15 := by rw [card_edgeFinset_top_fin]; rfl
  have hdeg : K6.maxDegree = 5 := maxDegree_top_fin (by omega)
  have hk1 : 1 ≤ K6.edgeFinset.card := by omega
  have hd1 : 1 ≤ K6.maxDegree := by omega
  have hdk : K6.maxDegree < K6.edgeFinset.card := by omega
  have hk15 : kZero < (15 : ℝ) := lt_trans kZero_bounds.2 (by norm_num)
  have hk_gt : kZero < (K6.edgeFinset.card : ℝ) := by rw [hcard]; norm_num; exact hk15
  have hd_gt : kZero < (K6.maxDegree : ℝ) := by
    rw [hdeg]; norm_num; exact lt_trans kZero_bounds.2 (by norm_num)
  obtain ⟨T₀, hT₀_Ioo', hRS⟩ := (eventually_inRSRegion_nhdsGT_tOne K6 hk_gt hdk).exists
  have hT₀_Ioo : T₀ ∈ Ioo (tOne 15) (tTwo 15) := by
    rw [hcard] at hT₀_Ioo'; norm_num at hT₀_Ioo'; exact hT₀_Ioo'
  have hT₀_gt : (1 / 2 : ℝ) ^ K6.edgeFinset.card < T₀ := by
    rw [hcard, ← Real.rpow_natCast]
    simpa using (tOne_tTwo_chain hk15).1.trans hT₀_Ioo.1
  have hURS : IsUniqueReplicaSymmetric K6 (1 / 2) T₀ :=
    (unique_graphonEntropy_minimizer_of_inRSRegion K6 hk1 hd1 hRS hT₀_gt).1
  obtain ⟨hform1, _, hpos⟩ := thm_entropy_exact K6 hk_gt hT₀_Ioo' hRS
  rw [hcard] at hform1 hpos; norm_num at hform1 hpos
  have hform : specificRelativeEntropyVar K6 T₀ (thetaHat 15) = sInftyFormula 15 T₀ := by
    rw [hform1, sInftyFormula_def]
  have hspec : spectralGapFormula 15 T₀ < 0 := spectralGapFormula_neg hk15 hT₀_Ioo
  exact ⟨hcard, hdeg, hk_gt, hd_gt, hdk, T₀, hT₀_Ioo, hRS, hURS, hpos, hform, hspec⟩

end Papers.arxiv_2107_04351
