module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Sarajlija, "Intersections of various
   spectra of operator matrices", arXiv:2108.12310, https://arxiv.org/abs/2108.12310. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12310.WeylUnion
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Order

import PaperLib.Analysis.Fredholm.Incomparability
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Counterexample for Erratum 4 (`\label{JAKOUTAPANJE}` in Theorem 3.5)

This module formalizes the Banach-space counterexample demonstrating Erratum 4 in
`arXiv:2108.12310v1` (`main.tex`, Section 2, Definition
`\label{JAKOUTAPANJE}`, and Section 3, Theorem 3.5 / `\label{FREDHOLM}`):

- `erratum4_weakly_vs_strongly_embedded`: on $X = \ell^1(\mathbb{N})$ and
  $Y = \ell^1(\mathbb{N}) \times \ell^2(\mathbb{N})$, the split-quantifier predicate
  `IsWeaklyStronglyEmbedded X Y` holds whereas the single-witness property `IsStronglyEmbedded X Y`
  fails (by total incomparability of $\ell^1(\mathbb{N})$ and $\ell^2(\mathbb{N})$).
- `erratum4_thm35_weakly_strongly_counterexample`: on
  $X_0 = \ell^1(\mathbb{N}) \times \ell^2(\mathbb{N})$ and $X_1 = \ell^1(\mathbb{N})$, with
  $D_0(f, g) = (\mathrm{lpEvenEmbed}_1 f, \mathrm{lpEvenEmbed}_2 g)$ and
  $D_1 f = \mathrm{lpEvenExtract}_1 f$, both $D_0$ and $D_1$ are regular at $\lambda = 0$, the
  literal split-quantifier predicate `IsWeaklyStronglyEmbedded` holds for
  $\ker(D_1) \preceq_{ws} X_0 / \mathcal{R}(D_0)$, and $0$ lies outside the right-hand side of
  Theorem 3.5, yet $0 \in \sigma_e(T_2^d(A))$ for every $A \in \mathcal{B}_2$.
-/

public section

namespace Papers.arxiv_2108_12310

open scoped ENNReal Topology
open ContinuousLinearMap Filter Module Submodule

section Erratum4

private noncomputable def lpEvenExtract (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) :
    lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun k ↦ f (2 * k),
          memℓp_gen (((lp.hasSum_norm hp0 f).summable).comp_injective
            (fun _ _ h ↦ by omega))⟩
      map_add' := fun _ _ ↦ lp.ext <| funext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ lp.ext <| funext fun _ ↦ rfl }
    1
    (fun f ↦ by
      rw [one_mul]
      have hle : ‖(⟨fun k ↦ f (2 * k),
          memℓp_gen (((lp.hasSum_norm hp0 f).summable).comp_injective
            (fun _ _ h ↦ by omega))⟩ : lp (fun _ : ℕ ↦ ℂ) p)‖ ^ p.toReal ≤
          ‖f‖ ^ p.toReal := by
        calc ‖(⟨fun k ↦ f (2 * k),
              memℓp_gen (((lp.hasSum_norm hp0 f).summable).comp_injective
                (fun _ _ h ↦ by omega))⟩ : lp (fun _ : ℕ ↦ ℂ) p)‖ ^ p.toReal
            = ∑' k : ℕ, ‖f (2 * k)‖ ^ p.toReal :=
                (lp.hasSum_norm hp0 _).tsum_eq.symm
          _ ≤ ∑' n : ℕ, ‖f n‖ ^ p.toReal :=
                tsum_comp_le_tsum_of_inj (lp.hasSum_norm hp0 f).summable
                  (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun _ _ h ↦ by omega)
          _ = ‖f‖ ^ p.toReal := (lp.hasSum_norm hp0 f).tsum_eq
      exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp0).mp hle)

private noncomputable def lpOddExtract (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) :
    lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun k ↦ f (2 * k + 1),
          memℓp_gen (((lp.hasSum_norm hp0 f).summable).comp_injective
            (fun _ _ h ↦ by omega))⟩
      map_add' := fun _ _ ↦ lp.ext <| funext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ lp.ext <| funext fun _ ↦ rfl }
    1
    (fun f ↦ by
      rw [one_mul]
      have hle : ‖(⟨fun k ↦ f (2 * k + 1),
          memℓp_gen (((lp.hasSum_norm hp0 f).summable).comp_injective
            (fun _ _ h ↦ by omega))⟩ : lp (fun _ : ℕ ↦ ℂ) p)‖ ^ p.toReal ≤
          ‖f‖ ^ p.toReal := by
        calc ‖(⟨fun k ↦ f (2 * k + 1),
              memℓp_gen (((lp.hasSum_norm hp0 f).summable).comp_injective
                (fun _ _ h ↦ by omega))⟩ : lp (fun _ : ℕ ↦ ℂ) p)‖ ^ p.toReal
            = ∑' k : ℕ, ‖f (2 * k + 1)‖ ^ p.toReal :=
                (lp.hasSum_norm hp0 _).tsum_eq.symm
          _ ≤ ∑' n : ℕ, ‖f n‖ ^ p.toReal :=
                tsum_comp_le_tsum_of_inj (lp.hasSum_norm hp0 f).summable
                  (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun _ _ h ↦ by omega)
          _ = ‖f‖ ^ p.toReal := (lp.hasSum_norm hp0 f).tsum_eq
      exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp0).mp hle)

private lemma hasSum_lpEvenEmbed {p : ℝ≥0∞} (hp0 : 0 < p.toReal)
    (f : lp (fun _ : ℕ ↦ ℂ) p) :
    HasSum (fun n : ℕ ↦ ‖if Even n then f (n / 2) else 0‖ ^ p.toReal) (‖f‖ ^ p.toReal) := by
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := fun _ _ h ↦ by dsimp only at h; omega
  refine (hinj.hasSum_iff ?_).1 ?_
  · intro n hn
    have hnot : ¬ Even n := fun ⟨k, hk⟩ ↦ hn ⟨k, (two_mul k).trans hk.symm⟩
    simp [hnot, Real.zero_rpow hp0.ne']
  · convert lp.hasSum_norm hp0 f using 1
    ext k
    simp [even_two_mul k]

private noncomputable def lpEvenEmbed (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) :
    lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun n ↦ if Even n then f (n / 2) else 0,
          memℓp_gen ⟨_, hasSum_lpEvenEmbed hp0 f⟩⟩
      map_add' := fun f g ↦ lp.ext <| funext fun n ↦ by
        simp only [lp.coeFn_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c f ↦ lp.ext <| funext fun n ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
    1
    (fun f ↦ by
      rw [one_mul]
      have hnorm : ‖(⟨fun n ↦ if Even n then f (n / 2) else 0,
          memℓp_gen ⟨_, hasSum_lpEvenEmbed hp0 f⟩⟩ : lp (fun _ : ℕ ↦ ℂ) p)‖ = ‖f‖ :=
        (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp0.ne').mp
          ((lp.hasSum_norm hp0 _).unique (hasSum_lpEvenEmbed hp0 f))
      exact hnorm.le)

private lemma hasSum_lpOddEmbed {p : ℝ≥0∞} (hp0 : 0 < p.toReal)
    (f : lp (fun _ : ℕ ↦ ℂ) p) :
    HasSum (fun n : ℕ ↦ ‖if Odd n then f (n / 2) else 0‖ ^ p.toReal) (‖f‖ ^ p.toReal) := by
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun _ _ h ↦ by dsimp only at h; omega
  refine (hinj.hasSum_iff ?_).1 ?_
  · intro n hn
    have hnot : ¬ Odd n := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩
    simp [hnot, Real.zero_rpow hp0.ne']
  · convert lp.hasSum_norm hp0 f using 1
    ext k
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp [hodd, hdiv]

private noncomputable def lpOddEmbed (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp0 : 0 < p.toReal) :
    lp (fun _ : ℕ ↦ ℂ) p →L[ℂ] lp (fun _ : ℕ ↦ ℂ) p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ⟨fun n ↦ if Odd n then f (n / 2) else 0,
          memℓp_gen ⟨_, hasSum_lpOddEmbed hp0 f⟩⟩
      map_add' := fun f g ↦ lp.ext <| funext fun n ↦ by
        simp only [lp.coeFn_add, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c f ↦ lp.ext <| funext fun n ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
    1
    (fun f ↦ by
      rw [one_mul]
      have hnorm : ‖(⟨fun n ↦ if Odd n then f (n / 2) else 0,
          memℓp_gen ⟨_, hasSum_lpOddEmbed hp0 f⟩⟩ : lp (fun _ : ℕ ↦ ℂ) p)‖ = ‖f‖ :=
        (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp0.ne').mp
          ((lp.hasSum_norm hp0 _).unique (hasSum_lpOddEmbed hp0 f))
      exact hnorm.le)

@[simp] private lemma lpEvenExtract_lpEvenEmbed {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : 0 < p.toReal)
    (f : lp (fun _ : ℕ ↦ ℂ) p) : lpEvenExtract p hp0 (lpEvenEmbed p hp0 f) = f := by
  ext k; simp [lpEvenExtract, lpEvenEmbed]

@[simp] private lemma lpOddExtract_lpEvenEmbed {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : 0 < p.toReal)
    (f : lp (fun _ : ℕ ↦ ℂ) p) : lpOddExtract p hp0 (lpEvenEmbed p hp0 f) = 0 := by
  ext k
  have hnot : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ⟨k, rfl⟩
  simp [lpOddExtract, lpEvenEmbed]

@[simp] private lemma lpEvenExtract_lpOddEmbed {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : 0 < p.toReal)
    (f : lp (fun _ : ℕ ↦ ℂ) p) : lpEvenExtract p hp0 (lpOddEmbed p hp0 f) = 0 := by
  ext k
  have hnot : ¬ Odd (2 * k) := Nat.not_odd_iff_even.mpr (even_two_mul k)
  simp [lpEvenExtract, lpOddEmbed, hnot]

@[simp] private lemma lpOddExtract_lpOddEmbed {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : 0 < p.toReal)
    (f : lp (fun _ : ℕ ↦ ℂ) p) : lpOddExtract p hp0 (lpOddEmbed p hp0 f) = f := by
  ext k
  have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [lpOddExtract, lpOddEmbed, hdiv]

private lemma lpEvenEmbed_add_lpOddEmbed {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : 0 < p.toReal)
    (f : lp (fun _ : ℕ ↦ ℂ) p) :
    lpEvenEmbed p hp0 (lpEvenExtract p hp0 f) + lpOddEmbed p hp0 (lpOddExtract p hp0 f) = f := by
  ext n
  rw [lp.coeFn_add, Pi.add_apply]
  rcases Nat.even_or_odd n with hev | hod
  · have hnot : ¬ Odd n := Nat.not_odd_iff_even.mpr hev
    have hmul : 2 * (n / 2) = n := by rcases hev with ⟨k, rfl⟩; omega
    simp [lpEvenEmbed, lpEvenExtract, lpOddEmbed, hev, hnot, hmul]
  · have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hod
    have hmul : 2 * (n / 2) + 1 = n := by rcases hod with ⟨k, rfl⟩; omega
    simp [lpEvenEmbed, lpOddEmbed, lpOddExtract, hod, hnot, hmul]

private lemma exists_surjective_lp1_to_lp2 :
    ∃ S : lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2, Function.Surjective S := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
    lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  obtain ⟨u, hu_dense⟩ := TopologicalSpace.exists_dense_seq (lp (fun _ : ℕ ↦ ℂ) 2)
  let v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun k ↦
    if ‖u k‖ ≤ 1 then u k else ((‖u k‖ : ℂ)⁻¹) • u k
  have hv_norm : ∀ k : ℕ, ‖v k‖ ≤ 1 := by
    intro k
    dsimp only [v]
    split_ifs with hk
    · exact hk
    · have hk_pos : 0 < ‖u k‖ := lt_trans zero_lt_one (not_le.mp hk)
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hk_pos.le,
        inv_mul_cancel₀ hk_pos.ne']
  have hv_approx : ∀ z : lp (fun _ : ℕ ↦ ℂ) 2, ‖z‖ ≤ 1 → ∃ k : ℕ, ‖z - v k‖ ≤ 1 / 2 := by
    intro z hz
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp hu_dense z (1 / 4) (by norm_num)
    rw [dist_eq_norm] at hk
    refine ⟨k, ?_⟩
    dsimp only [v]
    split_ifs with hle
    · linarith
    · have hk_gt : 1 < ‖u k‖ := not_le.mp hle
      have hdiff_v : ((‖u k‖ : ℂ)⁻¹) • u k - u k =
          (((‖u k‖⁻¹ - 1 : ℝ) : ℂ)) • u k := by
        calc ((‖u k‖ : ℂ)⁻¹) • u k - u k
            = ((‖u k‖ : ℂ)⁻¹) • u k - (1 : ℂ) • u k := by rw [one_smul]
          _ = (((‖u k‖⁻¹ - 1 : ℝ) : ℂ)) • u k := by
              rw [← sub_smul]
              simp [Complex.ofReal_sub, Complex.ofReal_inv]
      have hnorm_vu : ‖((‖u k‖ : ℂ)⁻¹) • u k - u k‖ = ‖u k‖ - 1 := by
        rw [hdiff_v, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ hk_gt.le)), neg_sub, sub_mul,
          one_mul, inv_mul_cancel₀ (zero_lt_one.trans hk_gt).ne']
      have hnorm_uz : ‖u k‖ - ‖z‖ ≤ ‖z - u k‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le (u k) z
      have hv_lt : ‖((‖u k‖ : ℂ)⁻¹) • u k - u k‖ < 1 / 4 := by
        rw [hnorm_vu]; linarith
      calc ‖z - ((‖u k‖ : ℂ)⁻¹) • u k‖
          = ‖(z - u k) - (((‖u k‖ : ℂ)⁻¹) • u k - u k)‖ := by abel_nf
        _ ≤ ‖z - u k‖ + ‖((‖u k‖ : ℂ)⁻¹) • u k - u k‖ := norm_sub_le _ _
        _ ≤ 1 / 2 := by linarith
  have hg_summable : ∀ g : lp (fun _ : ℕ ↦ ℂ) 1,
      Summable (fun k : ℕ ↦ g k • v k) := by
    intro g
    refine Summable.of_norm_bounded (lp.hasSum_norm_one g).summable fun k ↦ ?_
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hv_norm k)
  let S : lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ∑' k : ℕ, g k • v k
        map_add' := fun g₁ g₂ ↦ by
          simp only [lp.coeFn_add, Pi.add_apply, add_smul]
          exact (hg_summable g₁).tsum_add (hg_summable g₂)
        map_smul' := fun c g ↦ by
          simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
          have hsum_smul := ((hg_summable g).hasSum.const_smul c).tsum_eq
          simpa only [smul_smul] using hsum_smul }
      1
      (fun g ↦ by
        rw [one_mul]
        have htend_lhs : Tendsto (fun N : ℕ ↦ ‖∑ k ∈ Finset.range N, g k • v k‖)
            atTop (𝓝 ‖∑' k : ℕ, g k • v k‖) :=
          (hg_summable g).hasSum.tendsto_sum_nat.norm
        have htend_rhs : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ‖g k‖)
            atTop (𝓝 ‖g‖) :=
          (lp.hasSum_norm_one g).tendsto_sum_nat
        refine le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall fun N ↦ ?_)
        calc ‖∑ k ∈ Finset.range N, g k • v k‖
            ≤ ∑ k ∈ Finset.range N, ‖g k • v k‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range N, ‖g k‖ :=
              Finset.sum_le_sum fun k _ ↦ by
                rw [norm_smul]
                exact mul_le_of_le_one_right (norm_nonneg _) (hv_norm k))
  have hS_single : ∀ k : ℕ, S (lp.single (E := fun _ : ℕ ↦ ℂ) 1 k (1 : ℂ)) = v k := by
    intro k
    change ∑' j : ℕ, (lp.single (E := fun _ : ℕ ↦ ℂ) 1 k (1 : ℂ)) j • v j = v k
    rw [tsum_eq_single k]
    · simp [lp.single_apply]
    · intro j hjk
      simp [lp.single_apply, hjk]
  have h_unit_ball : ∀ w₀ : lp (fun _ : ℕ ↦ ℂ) 2, ‖w₀‖ ≤ 1 →
      ∃ g₀ : lp (fun _ : ℕ ↦ ℂ) 1, S g₀ = w₀ := by
    intro w₀ hw₀
    let step : ∀ (m : ℕ) (r : { x : lp (fun _ : ℕ ↦ ℂ) 2 // ‖x‖ ≤ (1 / 2 : ℝ) ^ m }),
        { p : ℕ × { x' : lp (fun _ : ℕ ↦ ℂ) 2 // ‖x'‖ ≤ (1 / 2 : ℝ) ^ (m + 1) } //
          p.2.1 = r.1 - ((1 / 2 : ℂ) ^ m) • v p.1 } := by
      intro m rm
      let zm : lp (fun _ : ℕ ↦ ℂ) 2 := ((2 : ℂ) ^ m) • rm.1
      have hzm : ‖zm‖ ≤ 1 := by
        calc ‖zm‖ = ‖(2 : ℂ) ^ m‖ * ‖rm.1‖ := norm_smul _ _
          _ = (2 : ℝ) ^ m * ‖rm.1‖ := by norm_num
          _ ≤ (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m := mul_le_mul_of_nonneg_left rm.2 (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      let km : ℕ := Classical.choose (hv_approx zm hzm)
      have hkm : ‖zm - v km‖ ≤ 1 / 2 := Classical.choose_spec (hv_approx zm hzm)
      let x' : lp (fun _ : ℕ ↦ ℂ) 2 := rm.1 - ((1 / 2 : ℂ) ^ m) • v km
      have hx'_eq : x' = ((1 / 2 : ℂ) ^ m) • (zm - v km) := by
        dsimp only [x', zm]
        rw [smul_sub, smul_smul, ← mul_pow]
        norm_num
      have hx'_bound : ‖x'‖ ≤ (1 / 2 : ℝ) ^ (m + 1) := by
        rw [hx'_eq, norm_smul]
        have hnorm_half : ‖(1 / 2 : ℂ) ^ m‖ = (1 / 2 : ℝ) ^ m := by norm_num
        rw [hnorm_half, pow_succ]
        exact mul_le_mul_of_nonneg_left hkm (by positivity)
      exact ⟨(km, ⟨x', hx'_bound⟩), rfl⟩
    let rem : ∀ m : ℕ, { x : lp (fun _ : ℕ ↦ ℂ) 2 // ‖x‖ ≤ (1 / 2 : ℝ) ^ m } :=
      Nat.rec ⟨w₀, by simpa using hw₀⟩ fun m rm ↦ (step m rm).1.2
    let idx : ℕ → ℕ := fun m ↦ (step m (rem m)).1.1
    have hrem_succ : ∀ m : ℕ, (rem (m + 1)).1 = (rem m).1 - ((1 / 2 : ℂ) ^ m) • v (idx m) :=
      fun m ↦ (step m (rem m)).2
    let term : ℕ → lp (fun _ : ℕ ↦ ℂ) 1 := fun m ↦
      ((1 / 2 : ℂ) ^ m) • lp.single (E := fun _ : ℕ ↦ ℂ) 1 (idx m) (1 : ℂ)
    have hterm_summable : Summable term := by
      refine Summable.of_norm_bounded summable_geometric_two fun m ↦ ?_
      dsimp only [term]
      rw [norm_smul, lp.norm_single one_pos, norm_one, mul_one]
      norm_num
    let g₀ : lp (fun _ : ℕ ↦ ℂ) 1 := ∑' m : ℕ, term m
    refine ⟨g₀, ?_⟩
    have hS_terms : ∀ m : ℕ, S (term m) = ((1 / 2 : ℂ) ^ m) • v (idx m) := fun m ↦ by
      dsimp only [term]
      rw [map_smul, hS_single]
    have hSg : S g₀ = ∑' m : ℕ, ((1 / 2 : ℂ) ^ m) • v (idx m) := by
      calc S g₀ = ∑' m : ℕ, S (term m) := S.map_tsum hterm_summable
        _ = ∑' m : ℕ, ((1 / 2 : ℂ) ^ m) • v (idx m) := tsum_congr hS_terms
    have hv_sum : Summable (fun m : ℕ ↦ ((1 / 2 : ℂ) ^ m) • v (idx m)) := by
      refine Summable.of_norm_bounded summable_geometric_two fun m ↦ ?_
      rw [norm_smul]
      have hnorm_half : ‖(1 / 2 : ℂ) ^ m‖ = (1 / 2 : ℝ) ^ m := by norm_num
      rw [hnorm_half]
      exact mul_le_of_le_one_right (by positivity) (hv_norm (idx m))
    have htend_Sg : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, ((1 / 2 : ℂ) ^ m) • v (idx m))
        atTop (𝓝 (S g₀)) := by
      rw [hSg]
      exact hv_sum.hasSum.tendsto_sum_nat
    have hpartial : ∀ N : ℕ,
        (∑ m ∈ Finset.range N, ((1 / 2 : ℂ) ^ m) • v (idx m)) = w₀ - (rem N).1 := by
      intro N
      induction N with
      | zero => simp [rem]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, hrem_succ N]
        abel
    have hrem_tend : Tendsto (fun N : ℕ ↦ (rem N).1) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ (rem N).2)
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
    have htend_w0 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, ((1 / 2 : ℂ) ^ m) • v (idx m))
        atTop (𝓝 w₀) := by
      simp_rw [hpartial]
      simpa only [sub_zero] using tendsto_const_nhds.sub hrem_tend
    exact tendsto_nhds_unique htend_Sg htend_w0
  refine ⟨S, fun w ↦ ?_⟩
  by_cases hw : w = 0
  · subst hw; exact ⟨0, map_zero S⟩
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let w₀ : lp (fun _ : ℕ ↦ ℂ) 2 := ((‖w‖ : ℂ)⁻¹) • w
    have hw₀ : ‖w₀‖ ≤ 1 := by
      have : ‖w₀‖ = 1 := by
        dsimp only [w₀]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hwn.le,
          inv_mul_cancel₀ hwn.ne']
      exact this.le
    obtain ⟨g₀, hg₀⟩ := h_unit_ball w₀ hw₀
    refine ⟨(‖w‖ : ℂ) • g₀, ?_⟩
    rw [map_smul, hg₀]
    dsimp only [w₀]
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hwn.ne'), one_smul]

private lemma not_finiteDimensional_lp1 :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 1) := fun _ ↦
  Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 1) (𝕜 := ℂ)).finite

private lemma not_finiteDimensional_lp2 :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun _ ↦
  Infinite.not_finite (lp.linearIndependent_single_one (ι := ℕ) (p := 2) (𝕜 := ℂ)).finite

private lemma not_isFredholm_lp1_to_lp1ProdLp2
    (P : lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] (lp (fun _ : ℕ ↦ ℂ) 1 × lp (fun _ : ℕ ↦ ℂ) 2)) :
    ¬ P.IsFredholm := by
  intro hP
  have : FiniteDimensional ℂ P.ker := hP.finite_ker
  have hker_comp : P.ker.ClosedComplemented :=
    Submodule.ClosedComplemented.of_finiteDimensional P.ker
  have hclosed : IsClosed (P.range : Set (lp (fun _ : ℕ ↦ ℂ) 1 × lp (fun _ : ℕ ↦ ℂ) 2)) :=
    hP.hasClosedFiniteCoker.isClosed_range
  have : FiniteDimensional ℂ ((lp (fun _ : ℕ ↦ ℂ) 1 × lp (fun _ : ℕ ↦ ℂ) 2) ⧸ P.range) :=
    hP.hasClosedFiniteCoker.finite_coker
  have hrange_comp : P.range.ClosedComplemented :=
    Submodule.ClosedComplemented.of_finiteDimensional_quotient hclosed
  obtain ⟨L, hL⟩ := (isRelativelyRegular_iff_satisfiesComplementsCond P).mpr
    ⟨hker_comp, hclosed, hrange_comp⟩
  let L₂ : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1 :=
    L.comp (ContinuousLinearMap.inr ℂ _ _)
  let P₂ : lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    (ContinuousLinearMap.snd ℂ _ _).comp P
  let F : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    ContinuousLinearMap.id ℂ _ - P₂.comp L₂
  let N : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := F.ker
  have hN_closed : IsClosed (N : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := F.isClosed_ker
  let g : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ]
      ((lp (fun _ : ℕ ↦ ℂ) 1 × lp (fun _ : ℕ ↦ ℂ) 2) ⧸ P.range) :=
    P.range.mkQ.comp (LinearMap.inr ℂ (lp (fun _ : ℕ ↦ ℂ) 1) (lp (fun _ : ℕ ↦ ℂ) 2))
  have hg_le : LinearMap.ker g ≤ N := by
    intro z hz
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.inr_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hz
    obtain ⟨x, hx⟩ := hz
    have hx' : P x = (0, z) := hx
    have hPLP : P (L (P x)) = P x := DFunLike.congr_fun hL x
    have hPLz : P (L (0, z)) = (0, z) := by
      rw [← hx', hPLP]
    have hP₂L₂ : P₂ (L₂ z) = z := congrArg Prod.snd hPLz
    rw [LinearMap.mem_ker, coe_coe]
    change z - P₂ (L₂ z) = 0
    rw [hP₂L₂, sub_self]
  have : FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2 ⧸ LinearMap.ker g) :=
    FiniteDimensional.of_injective
      ((LinearMap.range g).subtype.comp (LinearMap.quotKerEquivRange g).toLinearMap)
      ((Submodule.subtype_injective _).comp (LinearMap.quotKerEquivRange g).injective)
  have hN_cofg : FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2 ⧸ N) :=
    Module.Finite.of_surjective (Submodule.factor hg_le) (Submodule.factor_surjective hg_le)
  have hN_inf : ¬ Module.Finite ℂ N := by
    intro hN_fin
    obtain ⟨U, hU⟩ := N.exists_isCompl
    have : FiniteDimensional ℂ U := (N.quotientEquivOfIsCompl U hU).finiteDimensional
    exact not_finiteDimensional_lp2
      (Submodule.prodEquivOfIsCompl N U hU).finiteDimensional
  have : CompleteSpace N := hN_closed.completeSpace_coe
  let f : N →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1 := L₂.comp N.subtypeL
  have hf_anti : AntilipschitzWith ‖P₂‖₊ f := by
    refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
    have hFx : F (x : lp (fun _ : ℕ ↦ ℂ) 2) = 0 := x.2
    have hFy : F (y : lp (fun _ : ℕ ↦ ℂ) 2) = 0 := y.2
    have hx_id : (x : lp (fun _ : ℕ ↦ ℂ) 2) = P₂ (L₂ (x : lp (fun _ : ℕ ↦ ℂ) 2)) :=
      sub_eq_zero.mp hFx
    have hy_id : (y : lp (fun _ : ℕ ↦ ℂ) 2) = P₂ (L₂ (y : lp (fun _ : ℕ ↦ ℂ) 2)) :=
      sub_eq_zero.mp hFy
    have hfxy : f x - f y =
        L₂ (x : lp (fun _ : ℕ ↦ ℂ) 2) - L₂ (y : lp (fun _ : ℕ ↦ ℂ) 2) := rfl
    calc dist x y = dist (x : lp (fun _ : ℕ ↦ ℂ) 2) (y : lp (fun _ : ℕ ↦ ℂ) 2) := rfl
      _ = ‖(x : lp (fun _ : ℕ ↦ ℂ) 2) - (y : lp (fun _ : ℕ ↦ ℂ) 2)‖ := dist_eq_norm _ _
      _ = ‖P₂ (f x - f y)‖ := by rw [hfxy, map_sub, ← hx_id, ← hy_id]
      _ ≤ ‖P₂‖ * ‖f x - f y‖ := P₂.le_opNorm _
      _ = ‖P₂‖₊ * dist (f x) (f y) := by rw [dist_eq_norm, coe_nnNorm]
  exact (NormedSpace.isTotallyIncomparable_l1_l2 ℂ).symm N hN_closed hN_inf
    ⟨f, hf_anti.isClosedEmbedding f.uniformContinuous⟩

private lemma isWeaklyStronglyEmbedded_congr {E₁ E₂ F₁ F₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [SeminormedAddCommGroup F₁] [NormedSpace ℂ F₁]
    [SeminormedAddCommGroup F₂] [NormedSpace ℂ F₂]
    (eE : E₁ ≃L[ℂ] E₂) (eF : F₁ ≃L[ℂ] F₂)
    (h : IsWeaklyStronglyEmbedded E₁ F₁) : IsWeaklyStronglyEmbedded E₂ F₂ := by
  obtain ⟨hE, J, hcofg⟩ := h
  obtain ⟨J₀, R₀, hRJ₀⟩ := isEmbedded_iff.mp hE
  refine ⟨isEmbedded_iff.mpr ⟨eF.toContinuousLinearMap.comp (J₀.comp eE.symm.toContinuousLinearMap),
      eE.toContinuousLinearMap.comp (R₀.comp eF.symm.toContinuousLinearMap), fun x ↦ ?_⟩, ?_⟩
  · change eE (R₀ (eF.symm (eF (J₀ (eE.symm x))))) = x
    rw [eF.symm_apply_apply, hRJ₀, eE.apply_symm_apply]
  · let J' : E₂ →L[ℂ] F₂ := eF.toContinuousLinearMap.comp (J.comp eE.symm.toContinuousLinearMap)
    have : FiniteDimensional ℂ (F₁ ⧸ J.range) := hcofg
    let q : (F₁ ⧸ J.range) →ₗ[ℂ] (F₂ ⧸ J'.range) :=
      Submodule.liftQ J.range (J'.range.mkQ.comp eF.toLinearMap) fun y hy ↦ by
        obtain ⟨x, rfl⟩ := hy
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, LinearMap.mem_range, coe_coe, J']
        exact ⟨eE x, by simp⟩
    have hsurj : Function.Surjective q := by
      intro w
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective J'.range w
      refine ⟨Submodule.Quotient.mk (eF.symm z), ?_⟩
      change J'.range.mkQ (eF (eF.symm z)) = J'.range.mkQ z
      rw [eF.apply_symm_apply]
    exact ⟨J', Module.Finite.of_surjective q hsurj⟩

/-- **Erratum 4 (`\label{JAKOUTAPANJE}`, Part 1)**: On $X = \ell^1(\mathbb{N})$ and
$Y = \ell^1(\mathbb{N}) \times \ell^2(\mathbb{N})$, the split-quantifier predicate
`IsWeaklyStronglyEmbedded X Y` holds whereas `IsStronglyEmbedded X Y` fails. -/
theorem erratum4_weakly_vs_strongly_embedded :
    let X := lp (fun _ : ℕ ↦ ℂ) 1
    let Y := lp (fun _ : ℕ ↦ ℂ) 1 × lp (fun _ : ℕ ↦ ℂ) 2
    IsWeaklyStronglyEmbedded X Y ∧ ¬ IsStronglyEmbedded X Y := by
  intro X Y
  refine ⟨⟨isEmbedded_iff.mpr ⟨ContinuousLinearMap.inl ℂ _ _,
      ContinuousLinearMap.fst ℂ _ _, fun _ ↦ rfl⟩, ?_⟩, ?_⟩
  · obtain ⟨S, hS_surj⟩ := exists_surjective_lp1_to_lp2
    have hp1 : 0 < (1 : ℝ≥0∞).toReal := by norm_num
    let J : X →L[ℂ] Y :=
      (lpEvenExtract 1 hp1).prod (S.comp (lpOddExtract 1 hp1))
    have hJ_range : J.range = ⊤ := by
      rw [LinearMap.range_eq_top]
      rintro ⟨a, b⟩
      obtain ⟨c, hc⟩ := hS_surj b
      refine ⟨lpEvenEmbed 1 hp1 a + lpOddEmbed 1 hp1 c, Prod.ext ?_ ?_⟩
      · rw [map_add]
        change lpEvenExtract 1 hp1 (lpEvenEmbed 1 hp1 a) +
          lpEvenExtract 1 hp1 (lpOddEmbed 1 hp1 c) = a
        simp
      · rw [map_add]
        change S (lpOddExtract 1 hp1 (lpEvenEmbed 1 hp1 a)) +
          S (lpOddExtract 1 hp1 (lpOddEmbed 1 hp1 c)) = b
        simp [hc]
    refine ⟨J, ?_⟩
    unfold Submodule.CoFG
    rw [hJ_range]
    have : Subsingleton (Y ⧸ (⊤ : Submodule ℂ Y)) :=
      Submodule.Quotient.subsingleton_iff.mpr rfl
    infer_instance
  · rintro ⟨J, hJL, hJ_cofg⟩
    have hJ_fred : J.IsFredholm := by
      refine IsFredholm.of_finite_ker_coker J ?_ hJ_cofg
      rw [LinearMap.ker_eq_bot.mpr hJL.injective]
      infer_instance
    exact not_isFredholm_lp1_to_lp1ProdLp2 J hJ_fred

/-- Coordinate Banach space family for `erratum4_thm35_weakly_strongly_counterexample`:
$X_0 = \ell^1(\mathbb{N}) \times \ell^2(\mathbb{N})$ and $X_1 = \ell^1(\mathbb{N})$. -/
abbrev Erratum4Space (i : Fin 2) : Type :=
  match i with
  | ⟨0, _⟩ => lp (fun _ : ℕ ↦ ℂ) 1 × lp (fun _ : ℕ ↦ ℂ) 2
  | ⟨1, _⟩ => lp (fun _ : ℕ ↦ ℂ) 1

noncomputable instance instNormedAddCommGroupErratum4Space (i : Fin 2) :
    NormedAddCommGroup (Erratum4Space i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance

noncomputable instance instNormedSpaceErratum4Space (i : Fin 2) :
    NormedSpace ℂ (Erratum4Space i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance

instance instCompleteSpaceErratum4Space (i : Fin 2) :
    CompleteSpace (Erratum4Space i) :=
  match i with
  | ⟨0, _⟩ => inferInstance
  | ⟨1, _⟩ => inferInstance

/-- First diagonal block $D_0(f, g) = (\mathrm{lpEvenEmbed}_1 f, \mathrm{lpEvenEmbed}_2 g)$
on $X_0 = \ell^1(\mathbb{N}) \times \ell^2(\mathbb{N})$. -/
noncomputable def erratum4D0 :
    Erratum4Space (0 : Fin 2) →L[ℂ] Erratum4Space (0 : Fin 2) :=
  (lpEvenEmbed 1 (by norm_num)).prodMap (lpEvenEmbed 2 (by norm_num))

/-- Second diagonal block $D_1 f = \mathrm{lpEvenExtract}_1 f$ on $X_1 = \ell^1(\mathbb{N})$. -/
noncomputable def erratum4D1 :
    Erratum4Space (1 : Fin 2) →L[ℂ] Erratum4Space (1 : Fin 2) :=
  lpEvenExtract 1 (by norm_num)

/-- Diagonal operator tuple $D = \mathrm{diag}(D_0, D_1)$ for the Theorem 3.5 counterexample. -/
noncomputable def erratum4D :
    ∀ i : Fin 2, Erratum4Space i →L[ℂ] Erratum4Space i
  | ⟨0, _⟩ => erratum4D0
  | ⟨1, _⟩ => erratum4D1

private lemma erratum4_all_ess (A : UpperTriangularTuple Erratum4Space) :
    (0 : ℂ) ∈ ContinuousLinearMap.essentialSpectrum ℂ
      (upperTriangularOp erratum4D A) := by
  have hp1 : 0 < (1 : ℝ≥0∞).toReal := by norm_num
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  let L₀ : Erratum4Space (0 : Fin 2) →L[ℂ] Erratum4Space (0 : Fin 2) :=
    (lpEvenExtract 1 hp1).prodMap (lpEvenExtract 2 hp2)
  let R₁ : Erratum4Space (1 : Fin 2) →L[ℂ] Erratum4Space (1 : Fin 2) :=
    lpEvenEmbed 1 hp1
  let q₀ : Erratum4Space (0 : Fin 2) →L[ℂ]
      (lp (fun _ : ℕ ↦ ℂ) 1 × lp (fun _ : ℕ ↦ ℂ) 2) :=
    (lpOddExtract 1 hp1).prodMap (lpOddExtract 2 hp2)
  let ι₀ : (lp (fun _ : ℕ ↦ ℂ) 1 × lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
      Erratum4Space (0 : Fin 2) :=
    (lpOddEmbed 1 hp1).prodMap (lpOddEmbed 2 hp2)
  have hq₀_ι₀ : ∀ z, q₀ (ι₀ z) = z := fun ⟨a, b⟩ ↦
    Prod.ext (lpOddExtract_lpOddEmbed hp1 a) (lpOddExtract_lpOddEmbed hp2 b)
  have hq₀_D0 : ∀ x, q₀ (erratum4D0 x) = 0 := fun ⟨a, b⟩ ↦
    Prod.ext (lpOddExtract_lpEvenEmbed hp1 a) (lpOddExtract_lpEvenEmbed hp2 b)
  have hdecomp0 : ∀ y : Erratum4Space (0 : Fin 2),
      erratum4D0 (L₀ y) + ι₀ (q₀ y) = y := fun ⟨a, b⟩ ↦
    Prod.ext (lpEvenEmbed_add_lpOddEmbed hp1 a) (lpEvenEmbed_add_lpOddEmbed hp2 b)
  rw [mem_essentialSpectrum_iff_not_isFredholm_shiftOp]
  intro h0
  have hT_eq : shiftOp (upperTriangularOp erratum4D A) (0 : ℂ) =
      -(upperTriangularOp erratum4D A) := by
    ext x i; simp [shiftOp_apply, upperTriangularOp_apply]
  rw [hT_eq] at h0
  have hT_fred : (upperTriangularOp erratum4D A).IsFredholm :=
    neg_neg (upperTriangularOp erratum4D A) ▸ h0.neg
  let A01 : Erratum4Space (1 : Fin 2) →L[ℂ] Erratum4Space (0 : Fin 2) :=
    A (0 : Fin 2) (1 : Fin 2) (by decide)
  let ι₁ : lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] Erratum4Space (1 : Fin 2) :=
    lpOddEmbed 1 hp1
  let P : lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] (lp (fun _ : ℕ ↦ ℂ) 1 × lp (fun _ : ℕ ↦ ℂ) 2) :=
    q₀.comp (A01.comp ι₁)
  have hP_ker : FiniteDimensional ℂ P.ker := by
    let ψ : P.ker →ₗ[ℂ] (upperTriangularOp erratum4D A).ker :=
      { toFun := fun v ↦ ⟨fun i ↦ match i with
            | ⟨0, _⟩ => -L₀ (A01 (ι₁ v.1))
            | ⟨1, _⟩ => ι₁ v.1, by
          rw [LinearMap.mem_ker]
          ext i
          fin_cases i
          · have hv : q₀ (A01 (ι₁ v.1)) = 0 := v.2
            have hdec := hdecomp0 (A01 (ι₁ v.1))
            rw [hv, map_zero, add_zero] at hdec
            simp only [coe_coe, upperTriangularOp_apply, Fin.sum_univ_two, Pi.zero_apply,
              erratum4D, A01, map_neg, hdec]
            simp
          · simp only [Fin.mk_one, Fin.isValue, coe_coe, upperTriangularOp_apply,
              Fin.sum_univ_two, not_lt_zero, ↓reduceDIte, lt_self_iff_false, add_zero,
              Pi.zero_apply]
            exact lpEvenExtract_lpOddEmbed _ v.1⟩
        map_add' := fun a b ↦ Subtype.ext (funext fun i ↦ by
          fin_cases i
          · simp only [Submodule.coe_add, Pi.add_apply, map_add]
            abel
          · simp only [Submodule.coe_add, Pi.add_apply, map_add])
        map_smul' := fun c a ↦ Subtype.ext (funext fun i ↦ by
          fin_cases i
          · simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, map_smul, smul_neg]
          · simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, map_smul]) }
    have hinj : Function.Injective ψ := by
      intro u v huv
      have h1 := congrFun (congrArg Subtype.val huv) (1 : Fin 2)
      change ι₁ u.1 = ι₁ v.1 at h1
      exact Subtype.ext ((lpOddExtract_lpOddEmbed hp1 u.1).symm.trans
        ((congrArg (lpOddExtract 1 hp1) h1).trans (lpOddExtract_lpOddEmbed hp1 v.1)))
    have : FiniteDimensional ℂ (upperTriangularOp erratum4D A).ker := hT_fred.finite_ker
    exact FiniteDimensional.of_injective ψ hinj
  have hP_cofg : P.range.CoFG := by
    let π : (∀ i : Fin 2, Erratum4Space i) →ₗ[ℂ]
        ((lp (fun _ : ℕ ↦ ℂ) 1 × lp (fun _ : ℕ ↦ ℂ) 2) ⧸ P.range) :=
      { toFun := fun y ↦
          P.range.mkQ (q₀ (y (0 : Fin 2)) - q₀ (A01 (R₁ (y (1 : Fin 2)))))
        map_add' := fun y₁ y₂ ↦ by
          change P.range.mkQ
              (q₀ (y₁ (0 : Fin 2) + y₂ (0 : Fin 2)) -
                q₀ (A01 (R₁ (y₁ (1 : Fin 2) + y₂ (1 : Fin 2))))) =
            P.range.mkQ (q₀ (y₁ (0 : Fin 2)) - q₀ (A01 (R₁ (y₁ (1 : Fin 2))))) +
              P.range.mkQ (q₀ (y₂ (0 : Fin 2)) - q₀ (A01 (R₁ (y₂ (1 : Fin 2)))))
          rw [← map_add P.range.mkQ]
          congr 1
          rw [map_add q₀, map_add R₁, map_add A01, map_add q₀]
          abel
        map_smul' := fun c _ ↦ by
          simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
          rw [← smul_sub, map_smul] }
    have hT_le : (upperTriangularOp erratum4D A).range ≤ LinearMap.ker π := by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      simp only [π, LinearMap.coe_mk, AddHom.coe_mk, coe_coe, upperTriangularOp_apply,
        Fin.sum_univ_two]
      have hlt01 : (0 : Fin 2) < (1 : Fin 2) := by decide
      have hnot10 : ¬ ((1 : Fin 2) < (0 : Fin 2)) := by decide
      simp only [Fin.lt_irrefl, dite_false, zero_add, hlt01, dite_true, hnot10, add_zero]
      change P.range.mkQ
        (q₀ (erratum4D0 (x (0 : Fin 2)) + A01 (x (1 : Fin 2))) -
          q₀ (A01 (R₁ (erratum4D1 (x (1 : Fin 2)))))) = 0
      rw [map_add q₀, hq₀_D0, zero_add, ← map_sub q₀, ← map_sub A01]
      have hx1_dec := lpEvenEmbed_add_lpOddEmbed hp1 (x (1 : Fin 2))
      have hdiff : x (1 : Fin 2) - R₁ (erratum4D1 (x (1 : Fin 2))) =
          ι₁ (lpOddExtract 1 hp1 (x (1 : Fin 2))) := by
        change x (1 : Fin 2) - lpEvenEmbed 1 hp1 (lpEvenExtract 1 hp1 (x (1 : Fin 2))) =
          lpOddEmbed 1 hp1 (lpOddExtract 1 hp1 (x (1 : Fin 2)))
        exact sub_eq_of_eq_add' hx1_dec.symm
      rw [hdiff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨lpOddExtract 1 hp1 (x (1 : Fin 2)), rfl⟩
    have hπ_surj : Function.Surjective π := by
      intro w
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective P.range w
      refine ⟨fun i ↦ match i with | ⟨0, _⟩ => ι₀ z | ⟨1, _⟩ => 0, ?_⟩
      change P.range.mkQ (q₀ (ι₀ z) - q₀ (A01 (R₁ 0))) = P.range.mkQ z
      rw [hq₀_ι₀, map_zero, map_zero, map_zero, sub_zero]
    have : FiniteDimensional ℂ ((∀ i : Fin 2, Erratum4Space i) ⧸
        (upperTriangularOp erratum4D A).range) :=
      hT_fred.hasClosedFiniteCoker.finite_coker
    let fac : ((∀ i : Fin 2, Erratum4Space i) ⧸ (upperTriangularOp erratum4D A).range) →ₗ[ℂ]
        ((∀ i : Fin 2, Erratum4Space i) ⧸ LinearMap.ker π) :=
      Submodule.factor hT_le
    have : FiniteDimensional ℂ ((∀ i : Fin 2, Erratum4Space i) ⧸ LinearMap.ker π) :=
      Module.Finite.of_surjective fac (Submodule.factor_surjective hT_le)
    exact Module.Finite.of_surjective
      (Submodule.liftQ (LinearMap.ker π) π le_rfl)
      (fun w ↦ let ⟨y, hy⟩ := hπ_surj w; ⟨Submodule.Quotient.mk y, hy⟩)
  exact not_isFredholm_lp1_to_lp1ProdLp2 P
    (IsFredholm.of_finite_ker_coker P hP_ker hP_cofg)

/-- **Erratum 4 (`\label{JAKOUTAPANJE}` in Theorem 3.5 / `\label{FREDHOLM}`, Part 2)**:
With $X_0 = \ell^1(\mathbb{N}) \times \ell^2(\mathbb{N})$, $X_1 = \ell^1(\mathbb{N})$,
$D_0(f, g) = (\mathrm{lpEvenEmbed}_1 f, \mathrm{lpEvenEmbed}_2 g)$, and
$D_1 f = \mathrm{lpEvenExtract}_1 f$, both $D_0$ and $D_1$ are regular at $\lambda = 0$, the
literal split-quantifier predicate `IsWeaklyStronglyEmbedded` holds for
$\ker(D_1) \preceq_{ws} X_0 / \mathcal{R}(D_0)$, and $0$ lies outside the right-hand side of
Theorem 3.5, yet $0 \in \sigma_e(T_2^d(A))$ for every $A \in \mathcal{B}_2$. -/
theorem erratum4_thm35_weakly_strongly_counterexample :
    (∀ i : Fin 2, IsRelativelyRegular (erratum4D i - (0 : ℂ) • 1)) ∧
      IsWeaklyStronglyEmbedded (erratum4D (1 : Fin 2) - (0 : ℂ) • 1).ker
        (Erratum4Space (0 : Fin 2) ⧸ (erratum4D (0 : Fin 2) - (0 : ℂ) • 1).range) ∧
      (0 : ℂ) ∉ leftEssentialSpectrum (erratum4D (0 : Fin 2)) ∪
        rightEssentialSpectrum (erratum4D (1 : Fin 2)) ∪
        ({ μ : ℂ | ¬ (erratum4D (0 : Fin 2) - μ • 1).range.CoFG ∧
            FiniteDimensional ℂ (erratum4D (1 : Fin 2) - μ • 1).ker } ∪
         { μ : ℂ | ¬ FiniteDimensional ℂ (erratum4D (1 : Fin 2) - μ • 1).ker ∧
            (erratum4D (0 : Fin 2) - μ • 1).range.CoFG }) ∧
      (∀ A : UpperTriangularTuple Erratum4Space,
        (0 : ℂ) ∈ ContinuousLinearMap.essentialSpectrum ℂ
          (upperTriangularOp erratum4D A)) := by
  have hp1 : 0 < (1 : ℝ≥0∞).toReal := by norm_num
  have hp2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  let L₀ : Erratum4Space (0 : Fin 2) →L[ℂ] Erratum4Space (0 : Fin 2) :=
    (lpEvenExtract 1 hp1).prodMap (lpEvenExtract 2 hp2)
  have hL₀D₀ : ∀ x : Erratum4Space (0 : Fin 2), L₀ (erratum4D0 x) = x := fun ⟨a, b⟩ ↦
    Prod.ext (lpEvenExtract_lpEvenEmbed hp1 a) (lpEvenExtract_lpEvenEmbed hp2 b)
  let R₁ : Erratum4Space (1 : Fin 2) →L[ℂ] Erratum4Space (1 : Fin 2) :=
    lpEvenEmbed 1 hp1
  have hD₁R₁ : ∀ x : Erratum4Space (1 : Fin 2), erratum4D1 (R₁ x) = x := fun x ↦
    lpEvenExtract_lpEvenEmbed hp1 x
  have hreg : ∀ i : Fin 2, IsRelativelyRegular (erratum4D i - (0 : ℂ) • 1) := by
    intro i
    simp only [zero_smul, sub_zero]
    fin_cases i
    · refine ⟨L₀, ContinuousLinearMap.ext fun x ↦ ?_⟩
      change erratum4D0 (L₀ (erratum4D0 x)) = erratum4D0 x
      rw [hL₀D₀]
    · refine ⟨R₁, ContinuousLinearMap.ext fun x ↦ ?_⟩
      change erratum4D1 (R₁ (erratum4D1 x)) = erratum4D1 x
      rw [hD₁R₁]
  let q₀ : Erratum4Space (0 : Fin 2) →L[ℂ]
      (lp (fun _ : ℕ ↦ ℂ) 1 × lp (fun _ : ℕ ↦ ℂ) 2) :=
    (lpOddExtract 1 hp1).prodMap (lpOddExtract 2 hp2)
  let ι₀ : (lp (fun _ : ℕ ↦ ℂ) 1 × lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
      Erratum4Space (0 : Fin 2) :=
    (lpOddEmbed 1 hp1).prodMap (lpOddEmbed 2 hp2)
  have hq₀_ι₀ : ∀ z, q₀ (ι₀ z) = z := fun ⟨a, b⟩ ↦
    Prod.ext (lpOddExtract_lpOddEmbed hp1 a) (lpOddExtract_lpOddEmbed hp2 b)
  have hq₀_D0 : ∀ x, q₀ (erratum4D0 x) = 0 := fun ⟨a, b⟩ ↦
    Prod.ext (lpOddExtract_lpEvenEmbed hp1 a) (lpOddExtract_lpEvenEmbed hp2 b)
  have hdecomp0 : ∀ y : Erratum4Space (0 : Fin 2),
      erratum4D0 (L₀ y) + ι₀ (q₀ y) = y := fun ⟨a, b⟩ ↦
    Prod.ext (lpEvenEmbed_add_lpOddEmbed hp1 a) (lpEvenEmbed_add_lpOddEmbed hp2 b)
  have hrange0_eq : (erratum4D (0 : Fin 2) - (0 : ℂ) • 1).range = q₀.ker := by
    ext y
    simp only [LinearMap.mem_range, coe_coe, zero_smul, sub_zero, LinearMap.mem_ker]
    refine ⟨?_, fun hy ↦ ⟨L₀ y, ?_⟩⟩
    · rintro ⟨x, rfl⟩; exact hq₀_D0 x
    · have h := hdecomp0 y
      have hq : q₀ y = 0 := hy
      change erratum4D0 (L₀ y) + ι₀ (q₀ y) = y at h
      rw [hq, map_zero, add_zero] at h
      exact h
  have hclosed0 : IsClosed ((erratum4D (0 : Fin 2) - (0 : ℂ) • 1).range :
      Set (Erratum4Space (0 : Fin 2))) := by
    rw [hrange0_eq]; exact q₀.isClosed_ker
  have hcompl0 : (erratum4D (0 : Fin 2) - (0 : ℂ) • 1).range.IsTopCompl ι₀.range := by
    have hidem : IsIdempotentElem (erratum4D0.comp L₀) := by
      ext y <;> simp [erratum4D0, L₀]
    have hr_eq : (erratum4D0.comp L₀).range = (erratum4D (0 : Fin 2) - (0 : ℂ) • 1).range := by
      apply le_antisymm
      · rintro _ ⟨y, rfl⟩; exact ⟨L₀ y, by simp [erratum4D]⟩
      · rintro _ ⟨x, rfl⟩; exact ⟨erratum4D0 x, by simp [erratum4D, hL₀D₀]⟩
    have hk_eq : (erratum4D0.comp L₀).ker = ι₀.range := by
      ext y
      simp only [LinearMap.mem_ker, coe_coe, comp_apply, LinearMap.mem_range]
      refine ⟨fun hy ↦ ⟨q₀ y, ?_⟩, ?_⟩
      · have h := hdecomp0 y
        change erratum4D0 (L₀ y) + ι₀ (q₀ y) = y at h
        rw [hy, zero_add] at h
        exact h
      · rintro ⟨⟨a, b⟩, rfl⟩
        refine Prod.ext ?_ ?_
        · change lpEvenEmbed 1 hp1 (lpEvenExtract 1 hp1 (lpOddEmbed 1 hp1 a)) = 0
          simp
        · change lpEvenEmbed 2 hp2
            (lpEvenExtract 2 hp2 (lpOddEmbed 2 hp2 b)) = 0
          simp
    simpa only [hr_eq, hk_eq] using hidem.isTopCompl
  let e_ι₀ : ι₀.range ≃L[ℂ] (lp (fun _ : ℕ ↦ ℂ) 1 × lp (fun _ : ℕ ↦ ℂ) 2) :=
    { toFun := fun v ↦ q₀ v.1
      invFun := fun z ↦ ⟨ι₀ z, ⟨z, rfl⟩⟩
      left_inv := fun ⟨_, ⟨z, rfl⟩⟩ ↦ Subtype.ext (congrArg ι₀ (hq₀_ι₀ z))
      right_inv := hq₀_ι₀
      map_add' := fun _ _ ↦ map_add q₀ _ _
      map_smul' := fun _ _ ↦ map_smul q₀ _ _
      continuous_toFun := q₀.continuous.comp continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk ι₀.continuous _ }
  let e₀ : (Erratum4Space (0 : Fin 2) ⧸ (erratum4D (0 : Fin 2) - (0 : ℂ) • 1).range) ≃L[ℂ]
      (lp (fun _ : ℕ ↦ ℂ) 1 × lp (fun _ : ℕ ↦ ℂ) 2) :=
    ((erratum4D (0 : Fin 2) - (0 : ℂ) • 1).range.quotientEquivOfIsTopCompl
      ι₀.range hcompl0).trans e_ι₀
  have hodd1_mem : ∀ f : lp (fun _ : ℕ ↦ ℂ) 1,
      lpOddEmbed 1 hp1 f ∈ (erratum4D (1 : Fin 2) - (0 : ℂ) • 1).ker := fun f ↦ by
    simp only [LinearMap.mem_ker, coe_coe, zero_smul, sub_zero, erratum4D, erratum4D1]
    exact lpEvenExtract_lpOddEmbed hp1 f
  let e₁ : (erratum4D (1 : Fin 2) - (0 : ℂ) • 1).ker ≃L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1 :=
    { toFun := fun v ↦ lpOddExtract 1 hp1 v.1
      invFun := fun f ↦ ⟨lpOddEmbed 1 hp1 f, hodd1_mem f⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext <| by
        have hx0 : lpEvenExtract 1 hp1 x = 0 := by
          simpa [LinearMap.mem_ker, erratum4D, erratum4D1] using hx
        have h := lpEvenEmbed_add_lpOddEmbed hp1 x
        rw [hx0, map_zero, zero_add] at h
        exact h
      right_inv := fun f ↦ lpOddExtract_lpOddEmbed hp1 f
      map_add' := fun _ _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ map_smul _ _ _
      continuous_toFun := (lpOddExtract 1 hp1).continuous.comp continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk (lpOddEmbed 1 hp1).continuous hodd1_mem }
  obtain ⟨hweak_base, _⟩ := erratum4_weakly_vs_strongly_embedded
  have hweak : IsWeaklyStronglyEmbedded (erratum4D (1 : Fin 2) - (0 : ℂ) • 1).ker
      (Erratum4Space (0 : Fin 2) ⧸ (erratum4D (0 : Fin 2) - (0 : ℂ) • 1).range) :=
    isWeaklyStronglyEmbedded_congr e₁.symm e₀.symm hweak_base
  have hker0_bot : (erratum4D (0 : Fin 2) - (0 : ℂ) • 1).ker = ⊥ := by
    simp only [zero_smul, sub_zero]
    rw [LinearMap.ker_eq_bot]
    exact Function.LeftInverse.injective hL₀D₀
  have hrange1_top : (erratum4D (1 : Fin 2) - (0 : ℂ) • 1).range = ⊤ := by
    simp only [zero_smul, sub_zero]
    rw [LinearMap.range_eq_top]
    exact fun x ↦ ⟨R₁ x, hD₁R₁ x⟩
  have hnot_rhs : (0 : ℂ) ∉ leftEssentialSpectrum (erratum4D (0 : Fin 2)) ∪
      rightEssentialSpectrum (erratum4D (1 : Fin 2)) ∪
      ({ μ : ℂ | ¬ (erratum4D (0 : Fin 2) - μ • 1).range.CoFG ∧
          FiniteDimensional ℂ (erratum4D (1 : Fin 2) - μ • 1).ker } ∪
       { μ : ℂ | ¬ FiniteDimensional ℂ (erratum4D (1 : Fin 2) - μ • 1).ker ∧
          (erratum4D (0 : Fin 2) - μ • 1).range.CoFG }) := by
    intro hmem
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hmem
    rcases hmem with (hle0 | hre1) | ⟨_, hfin1⟩ | ⟨_, hcofg0⟩
    · rw [mem_leftEssentialSpectrum_iff, isLeftFredholm_shiftOp_iff, isLeftFredholm_iff] at hle0
      exact hle0 ⟨by rw [hker0_bot]; infer_instance, hclosed0⟩
    · rw [mem_rightEssentialSpectrum_iff, isRightFredholm_shiftOp_iff,
        isRightFredholm_iff] at hre1
      apply hre1
      unfold Submodule.CoFG
      rw [hrange1_top]
      have : Subsingleton (Erratum4Space (1 : Fin 2) ⧸
          (⊤ : Submodule ℂ (Erratum4Space (1 : Fin 2)))) :=
        Submodule.Quotient.subsingleton_iff.mpr rfl
      infer_instance
    · exact not_finiteDimensional_lp1 e₁.toLinearEquiv.finiteDimensional
    · have : FiniteDimensional ℂ
          (Erratum4Space (0 : Fin 2) ⧸ (erratum4D (0 : Fin 2) - (0 : ℂ) • 1).range) := hcofg0
      have : FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 1 × lp (fun _ : ℕ ↦ ℂ) 2) :=
        e₀.toLinearEquiv.finiteDimensional
      have hinj : Function.Injective
          (LinearMap.inl ℂ (lp (fun _ : ℕ ↦ ℂ) 1) (lp (fun _ : ℕ ↦ ℂ) 2)) :=
        fun _ _ h ↦ congrArg Prod.fst h
      exact not_finiteDimensional_lp1 (FiniteDimensional.of_injective _ hinj)
  exact ⟨hreg, hweak, hnot_rhs, erratum4_all_ess⟩

end Erratum4

end Papers.arxiv_2108_12310
