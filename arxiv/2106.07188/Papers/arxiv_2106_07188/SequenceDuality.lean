module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabdolla Akishev, "On exact estimates of
   the order of approximation of functions of several variables in the anisotropic
   Lorentz-Zygmund space", arXiv:2106.07188, https://arxiv.org/abs/2106.07188, DOI:
   https://doi.org/10.62918/hjma.v4i1.51. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07188.HyperbolicCrossBase
public import Papers.arxiv_2106_07188.MixedSequenceSpace

import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# Discrete Mixed-Norm Sequence Duality and Lower-Bound Test Families

This module establishes the exact discrete duality principle for the mixed-norm sequence spaces
$\ell_{\bar{\tau}}(\mathbb{Z}_+^m)$ on finite index sets together with the fibered hyperbolic-cross
boundary test sets used in the lower bound of Theorem 1 of Gabdolla Akishev, *"On exact estimates
of the order of approximation of functions of several variables in the anisotropic
Lorentz-Zygmund space"*, `arXiv:2106.07188v2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_07188.exists_dual_eMixedSeqNorm`: exact finite-support dualizer realizing
  the mixed sequence norm `eMixedSeqNorm` via pairing with a conjugate-exponent unit-ball sequence.
* `Papers.arxiv_2106_07188.exists_theorem_one_lower_test_set`: construction of finite index sets
  `Λ ⊆ {s ≥ 1 : ⟨s, γ'⟩ ≥ n}` witnessing the sharp mixed-norm lower bound across all active
  coordinates, mixed exponents `θ` vs. `τ₂`, and arbitrary polynomial weights `lam`.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2106_07188

/-! ### Exact Discrete Dualizer for Mixed Sequence Norms -/

/-- Exact discrete dualizer for the mixed-norm sequence space on a finite index set: for exponents
`τ j > 1` and a finite-valued sequence `u` supported in `Λ`, there exists a finite-valued sequence
`v` supported in `Λ` with conjugate mixed norm at most `1` whose pairing with `u` attains the mixed
norm of `u`. -/
theorem exists_dual_eMixedSeqNorm {m : ℕ} {τ : Fin m → ℝ} (hτ : ∀ j, 1 < τ j)
    (Λ : Finset (Fin m → ℕ)) {u : (Fin m → ℕ) → ℝ≥0∞}
    (hsupp : ∀ s, s ∉ Λ → u s = 0) (hfin : ∀ s ∈ Λ, u s < ∞) :
    ∃ v : (Fin m → ℕ) → ℝ≥0∞,
      (∀ s, s ∉ Λ → v s = 0) ∧
      (∀ s ∈ Λ, v s < ∞) ∧
      eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ j / (τ j - 1))) v ≤ 1 ∧
      ∑ s ∈ Λ, u s * v s = eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ j)) u := by
  classical
  induction m with
  | zero =>
    refine ⟨fun s ↦ if s ∈ Λ then 1 else 0, fun _ hs ↦ by simp [hs], fun _ hs ↦ by simp [hs],
      by rw [eMixedSeqNorm_fin_zero]; split_ifs <;> simp, ?_⟩
    rw [eMixedSeqNorm_fin_zero]
    by_cases h0 : Fin.elim0 ∈ Λ
    · have hΛ : Λ = {Fin.elim0} := Finset.ext fun s ↦ by
        simp only [Finset.mem_singleton]
        exact ⟨fun _ ↦ Subsingleton.elim s Fin.elim0, fun hs ↦ hs ▸ h0⟩
      rw [hΛ, Finset.sum_singleton]; simp
    · have hΛ : Λ = ∅ := Finset.ext fun s ↦ by
        simp only [Finset.notMem_empty, iff_false]
        rwa [Subsingleton.elim s Fin.elim0]
      rw [hΛ, Finset.sum_empty, hsupp Fin.elim0 h0]
  | succ m ih =>
    let Λ_last : Finset ℕ := Λ.image (fun s ↦ s (Fin.last m))
    let Λ_slice : ℕ → Finset (Fin m → ℕ) :=
      fun k ↦ (Λ.filter (fun s ↦ s (Fin.last m) = k)).image Fin.init
    have hmem_slice : ∀ k sInit, sInit ∈ Λ_slice k ↔ Fin.snoc sInit k ∈ Λ := fun k sInit ↦ by
      simp only [Λ_slice, Finset.mem_image, Finset.mem_filter]
      refine ⟨?_, fun h ↦ ⟨Fin.snoc sInit k, ⟨h, Fin.snoc_last _ _⟩, Fin.init_snoc _ _⟩⟩
      rintro ⟨s, ⟨hsΛ, hslast⟩, hsinit⟩
      rwa [show Fin.snoc sInit k = s by rw [← hsinit, ← hslast, Fin.snoc_init_self]]
    have hslice_ex : ∀ k : ℕ, ∃ v0 : (Fin m → ℕ) → ℝ≥0∞,
        (∀ sInit, sInit ∉ Λ_slice k → v0 sInit = 0) ∧
        (∀ sInit ∈ Λ_slice k, v0 sInit < ∞) ∧
        eMixedSeqNorm (fun j ↦ ENNReal.ofReal (Fin.init τ j / (Fin.init τ j - 1))) v0 ≤ 1 ∧
        ∑ sInit ∈ Λ_slice k, u (Fin.snoc sInit k) * v0 sInit =
          eMixedSeqNorm (fun j ↦ ENNReal.ofReal (Fin.init τ j))
            (fun sInit ↦ u (Fin.snoc sInit k)) := fun k ↦
      ih (fun j ↦ hτ j.castSucc) (Λ_slice k)
        (fun sInit hs ↦ hsupp _ (mt (hmem_slice k sInit).mpr hs))
        (fun sInit hs ↦ hfin _ ((hmem_slice k sInit).mp hs))
    choose v_init hv_supp hv_fin hv_norm hv_sum using hslice_ex
    let U : ℕ → ℝ≥0∞ := fun k ↦
      eMixedSeqNorm (fun j ↦ ENNReal.ofReal (Fin.init τ j)) (fun sInit ↦ u (Fin.snoc sInit k))
    let p : ℝ := τ (Fin.last m)
    have hp1 : 1 < p := hτ (Fin.last m)
    have hp0 : 0 < p := zero_lt_one.trans hp1
    have hpm1 : 0 < p - 1 := sub_pos.mpr hp1
    let q : ℝ := p / (p - 1)
    have hq0 : 0 < q := div_pos hp0 hpm1
    have hU_fin : ∀ k, U k < ∞ := fun k ↦ by
      dsimp only [U]
      rw [← hv_sum k]
      exact ENNReal.sum_lt_top.mpr fun sInit hs ↦
        ENNReal.mul_lt_top (hfin _ ((hmem_slice k sInit).mp hs)) (hv_fin k sInit hs)
    have hU_supp : ∀ k, k ∉ Λ_last → U k = 0 := fun k hk ↦ by
      dsimp only [U]
      rw [← hv_sum k]
      have hempty : Λ_slice k = ∅ := Finset.ext fun sInit ↦ by
        simp only [Finset.notMem_empty, iff_false, hmem_slice]
        exact fun hmem ↦ hk (Finset.mem_image.mpr ⟨Fin.snoc sInit k, hmem, Fin.snoc_last _ _⟩)
      rw [hempty, Finset.sum_empty]
    let N : ℝ≥0∞ := eSeqNorm1D (ENNReal.ofReal p) U
    have hN_eq : N = eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ j)) u := by
      rw [eMixedSeqNorm_succ]; rfl
    have htsum_U : ∑' k, U k ^ p = ∑ k ∈ Λ_last, U k ^ p :=
      tsum_eq_sum fun k hk ↦ by rw [hU_supp k hk, ENNReal.zero_rpow_of_pos hp0]
    have hN_lt_top : N < ∞ := by
      rw [show N = (∑' k, U k ^ p) ^ (1 / p) from eSeqNorm1D_ofReal_eq_tsum hp0 U, htsum_U]
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (ENNReal.sum_lt_top.mpr fun k _ ↦
          ENNReal.rpow_lt_top_of_nonneg hp0.le (hU_fin k).ne).ne
    rcases eq_or_ne N 0 with hN0 | hN_ne0
    · refine ⟨fun _ ↦ 0, fun _ _ ↦ rfl, fun _ _ ↦ ENNReal.zero_lt_top,
        by rw [eMixedSeqNorm_zero']; exact zero_le_one, by rw [← hN_eq, hN0]; simp⟩
    · have hNp_ne0 : N ^ (p - 1) ≠ 0 := fun h ↦ by
        rcases ENNReal.rpow_eq_zero_iff.mp h with ⟨h0, _⟩ | ⟨htop, _⟩
        · exact hN_ne0 h0
        · exact hN_lt_top.ne htop
      have hNp_ne_top : N ^ (p - 1) ≠ ∞ :=
        (ENNReal.rpow_lt_top_of_nonneg hpm1.le hN_lt_top.ne).ne
      let w : ℕ → ℝ≥0∞ := fun k ↦ U k ^ (p - 1) / N ^ (p - 1)
      let v : (Fin (m + 1) → ℕ) → ℝ≥0∞ :=
        fun s ↦ v_init (s (Fin.last m)) (Fin.init s) * w (s (Fin.last m))
      refine ⟨v, ?_, ?_, ?_, ?_⟩
      · intro s hs
        have hnot : Fin.init s ∉ Λ_slice (s (Fin.last m)) := by
          rwa [hmem_slice, Fin.snoc_init_self]
        simp [v, hv_supp _ _ hnot]
      · intro s hs
        have hmem : Fin.init s ∈ Λ_slice (s (Fin.last m)) := by
          rwa [hmem_slice, Fin.snoc_init_self]
        exact ENNReal.mul_lt_top (hv_fin _ _ hmem)
          (ENNReal.div_lt_top (ENNReal.rpow_lt_top_of_nonneg hpm1.le (hU_fin _).ne).ne hNp_ne0)
      · rw [eMixedSeqNorm_succ]
        have hinner : ∀ k, eMixedSeqNorm
              (Fin.init fun j ↦ ENNReal.ofReal (τ j / (τ j - 1)))
              (fun sInit ↦ v (Fin.snoc sInit k)) ≤ w k := fun k ↦ by
          have hv_eq : (fun sInit ↦ v (Fin.snoc sInit k)) = fun sInit ↦ w k * v_init k sInit :=
            funext fun sInit ↦ by simp [v, mul_comm]
          rw [hv_eq, eMixedSeqNorm_const_mul]
          calc w k * eMixedSeqNorm (Fin.init fun j ↦ ENNReal.ofReal (τ j / (τ j - 1))) (v_init k)
              ≤ w k * 1 := by gcongr; exact hv_norm k
            _ = w k := mul_one _
        refine (eSeqNorm1D_mono hinner).trans ?_
        have hw_eq : w = fun k ↦ (N ^ (p - 1))⁻¹ * U k ^ (p - 1) :=
          funext fun k ↦ by dsimp only [w]; rw [div_eq_mul_inv, mul_comm]
        rw [hw_eq, eSeqNorm1D_const_mul]
        have hnorm_U : eSeqNorm1D (ENNReal.ofReal q) (fun k ↦ U k ^ (p - 1)) = N ^ (p - 1) := by
          rw [eSeqNorm1D_ofReal_eq_tsum hq0,
            show N = (∑' k, U k ^ p) ^ (1 / p) from eSeqNorm1D_ofReal_eq_tsum hp0 U,
            ← ENNReal.rpow_mul]
          have hmq : (p - 1) * q = p := by dsimp [q]; field_simp [hpm1.ne']
          have hdiv : 1 / p * (p - 1) = 1 / q := by dsimp [q]; field_simp [hp0.ne', hpm1.ne']
          simp_rw [← ENNReal.rpow_mul, hmq]
          rw [hdiv]
        rw [hnorm_U, ENNReal.inv_mul_cancel hNp_ne0 hNp_ne_top]
      · rw [← hN_eq]
        have hpart : ∑ s ∈ Λ, u s * v s =
            ∑ k ∈ Λ_last, ∑ s ∈ Λ.filter (fun s ↦ s (Fin.last m) = k), u s * v s :=
          (Finset.sum_fiberwise_of_maps_to
            (fun s hs ↦ Finset.mem_image.mpr ⟨s, hs, rfl⟩) _).symm
        have hfib : ∀ k ∈ Λ_last,
            ∑ s ∈ Λ.filter (fun s ↦ s (Fin.last m) = k), u s * v s = U k * w k := fun k _ ↦ by
          dsimp only [U]
          rw [← hv_sum k, Finset.sum_mul, Finset.sum_image]
          · refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hlast : s (Fin.last m) = k := (Finset.mem_filter.mp hs).2
            rw [show Fin.snoc (Fin.init s) k = s by rw [← hlast, Fin.snoc_init_self]]
            dsimp [v]; rw [hlast, mul_assoc]
          · intro s₁ hs₁ s₂ hs₂ hinit
            have h1 : s₁ (Fin.last m) = k := (Finset.mem_filter.mp (Finset.mem_coe.mp hs₁)).2
            have h2 : s₂ (Fin.last m) = k := (Finset.mem_filter.mp (Finset.mem_coe.mp hs₂)).2
            rw [← Fin.snoc_init_self s₁, ← Fin.snoc_init_self s₂, h1, h2, hinit]
        rw [hpart, Finset.sum_congr rfl hfib]
        have hterm : ∀ k, U k * w k = U k ^ p * (N ^ (p - 1))⁻¹ := fun k ↦ by
          dsimp [w]; rw [div_eq_mul_inv, ← mul_assoc]; congr 1
          calc U k * U k ^ (p - 1)
              = U k ^ (1 : ℝ) * U k ^ (p - 1) := by rw [ENNReal.rpow_one]
            _ = U k ^ (1 + (p - 1)) := (ENNReal.rpow_add_of_nonneg _ _ zero_le_one hpm1.le).symm
            _ = U k ^ p := by ring_nf
        simp_rw [hterm]
        rw [← Finset.sum_mul, ← htsum_U]
        have hN_pow : ∑' k, U k ^ p = N ^ p := by
          rw [show N = (∑' k, U k ^ p) ^ (1 / p) from eSeqNorm1D_ofReal_eq_tsum hp0 U,
            ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
        rw [hN_pow]
        calc N ^ p * (N ^ (p - 1))⁻¹
            = (N ^ (1 : ℝ) * N ^ (p - 1)) * (N ^ (p - 1))⁻¹ := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one hpm1.le]; ring_nf
          _ = N * (N ^ (p - 1) * (N ^ (p - 1))⁻¹) := by rw [ENNReal.rpow_one, mul_assoc]
          _ = N := by rw [ENNReal.mul_inv_cancel hNp_ne0 hNp_ne_top, mul_one]

/-! ### Fibered Boxes and Exact Mixed-Norm Indicator Identity -/

private lemma eSeqNorm1D_ite_mem_const {θ : ℝ≥0∞} (hθ : 0 < θ) {I : Finset ℕ} (hI : I.Nonempty)
    (c : ℝ≥0∞) :
    eSeqNorm1D θ (fun k ↦ if k ∈ I then c else 0) = (I.card : ℝ≥0∞) ^ (θ⁻¹).toReal * c := by
  rcases eq_or_ne θ ∞ with rfl | hntop
  · rw [eSeqNorm1D_top, ENNReal.inv_top, ENNReal.toReal_zero, ENNReal.rpow_zero, one_mul]
    refine le_antisymm (iSup_le fun k ↦ by split_ifs <;> simp) ?_
    obtain ⟨k₀, hk₀⟩ := hI
    exact (show c = if k₀ ∈ I then c else 0 by simp [hk₀]).trans_le
      (le_iSup (fun k ↦ if k ∈ I then c else 0) k₀)
  · have hp : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hntop
    rw [eSeqNorm1D_eq_tsum_rpow hθ.ne' hntop, ENNReal.toReal_inv, one_div]
    have htsum : (∑' k, (if k ∈ I then c else 0) ^ θ.toReal) = (I.card : ℝ≥0∞) * c ^ θ.toReal := by
      rw [tsum_eq_sum (s := I)]
      · calc ∑ k ∈ I, (if k ∈ I then c else 0) ^ θ.toReal
            = ∑ _k ∈ I, c ^ θ.toReal := Finset.sum_congr rfl fun k hk ↦ by simp [hk]
          _ = (I.card : ℝ≥0∞) * c ^ θ.toReal := by rw [Finset.sum_const, nsmul_eq_mul]
      · intro k hk; simp [hk, ENNReal.zero_rpow_of_pos hp]
    rw [htsum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]

private lemma eSeqNorm1D_ite_eq_const {θ : ℝ≥0∞} (hθ : 0 < θ) (k₀ : ℕ) (c : ℝ≥0∞) :
    eSeqNorm1D θ (fun k ↦ if k = k₀ then c else 0) = c := by
  simpa using eSeqNorm1D_ite_mem_const hθ (Finset.singleton_nonempty k₀) c

private lemma prod_fin_succ_subset {m : ℕ} {α : Type*} [CommMonoid α]
    (B : Finset (Fin (m + 1))) (f : Fin (m + 1) → α) :
    ∏ j ∈ B, f j =
      (∏ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.castSucc ∈ B), f j.castSucc) *
        (if Fin.last m ∈ B then f (Fin.last m) else 1) := by
  have h1 : ∏ j ∈ B, f j = ∏ j : Fin (m + 1), if j ∈ B then f j else 1 := by
    rw [← Finset.prod_filter]; congr 1; ext j; simp
  rw [h1, Fin.prod_univ_castSucc, Finset.prod_filter]

private def fiberedBox {m : ℕ} (B : Finset (Fin m)) (I : Fin m → Finset ℕ)
    (φ : Fin m → (Fin m → ℕ) → ℕ) : Set (Fin m → ℕ) :=
  { s | (∀ j ∈ B, s j ∈ I j) ∧ (∀ j, j ∉ B → s j = φ j s) }

private lemma fiberedBox_snoc_iff {m : ℕ} (B : Finset (Fin (m + 1))) (I : Fin (m + 1) → Finset ℕ)
    (φ : Fin (m + 1) → (Fin (m + 1) → ℕ) → ℕ)
    (hdep : ∀ j s t, (∀ i, j < i → s i = t i) → φ j s = φ j t)
    (sInit : Fin m → ℕ) (sLast : ℕ) :
    Fin.snoc sInit sLast ∈ fiberedBox B I φ ↔
      (if Fin.last m ∈ B then sLast ∈ I (Fin.last m) else sLast = φ (Fin.last m) (fun _ ↦ 0)) ∧
      sInit ∈ fiberedBox
        (Finset.univ.filter (fun j : Fin m ↦ j.castSucc ∈ B))
        (fun j ↦ I j.castSucc)
        (fun j t ↦ φ j.castSucc (Fin.snoc t sLast)) := by
  have hφ_last : φ (Fin.last m) (Fin.snoc sInit sLast) = φ (Fin.last m) (fun _ ↦ 0) :=
    hdep (Fin.last m) _ _ fun i hi ↦ absurd hi (not_lt.mpr (Fin.le_last i))
  simp only [fiberedBox, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hB, hnB⟩
    refine ⟨?_, fun j hj ↦ by simpa using hB j.castSucc hj,
      fun j hj ↦ by simpa using hnB j.castSucc hj⟩
    split_ifs with hlast
    · simpa using hB (Fin.last m) hlast
    · simpa [hφ_last] using hnB (Fin.last m) hlast
  · rintro ⟨hlast_cond, hBinit, hnBinit⟩
    refine ⟨?_, ?_⟩
    · intro j hj
      refine Fin.lastCases ?_ (fun i hi ↦ by simpa using hBinit i hi) j hj
      intro hlast
      simp only [hlast, ↓reduceIte] at hlast_cond
      simpa using hlast_cond
    · intro j hj
      refine Fin.lastCases ?_ (fun i hi ↦ by simpa using hnBinit i hi) j hj
      intro hlast
      simp only [hlast, ↓reduceIte] at hlast_cond
      simpa [hφ_last] using hlast_cond

private lemma fiberedBox_init_dep {m : ℕ} (φ : Fin (m + 1) → (Fin (m + 1) → ℕ) → ℕ)
    (hdep : ∀ j s t, (∀ i, j < i → s i = t i) → φ j s = φ j t) (sLast : ℕ) :
    ∀ j s t, (∀ i : Fin m, j < i → s i = t i) →
      φ j.castSucc (Fin.snoc s sLast) = φ j.castSucc (Fin.snoc t sLast) := fun j s t hst ↦
  hdep j.castSucc _ _ fun i hi ↦
    Fin.lastCases (by simp) (fun k hk ↦ by simpa using hst k (Fin.castSucc_lt_castSucc_iff.mp hk))
      i hi

private lemma fiberedBox_nonempty {m : ℕ} (B : Finset (Fin m)) (I : Fin m → Finset ℕ)
    (φ : Fin m → (Fin m → ℕ) → ℕ) (hI : ∀ j ∈ B, (I j).Nonempty)
    (hdep : ∀ j s t, (∀ i, j < i → s i = t i) → φ j s = φ j t) :
    (fiberedBox B I φ).Nonempty := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  | succ m ih =>
    have hstep : ∀ sLast : ℕ,
        (if Fin.last m ∈ B then sLast ∈ I (Fin.last m) else sLast = φ (Fin.last m) (fun _ ↦ 0)) →
        (fiberedBox B I φ).Nonempty := fun sLast hsLast ↦ by
      obtain ⟨sInit, hsInit⟩ := ih _ (fun j ↦ I j.castSucc)
        (fun j t ↦ φ j.castSucc (Fin.snoc t sLast))
        (fun j hj ↦ hI j.castSucc (Finset.mem_filter.mp hj).2)
        (fiberedBox_init_dep φ hdep sLast)
      exact ⟨Fin.snoc sInit sLast,
        (fiberedBox_snoc_iff B I φ hdep sInit sLast).mpr ⟨hsLast, hsInit⟩⟩
    by_cases hlast : Fin.last m ∈ B
    · obtain ⟨sLast, hsLast⟩ := hI (Fin.last m) hlast
      exact hstep sLast (by simp [hlast, hsLast])
    · exact hstep (φ (Fin.last m) (fun _ ↦ 0)) (by simp [hlast])

private lemma fiberedBox_finite {m : ℕ} (B : Finset (Fin m)) (I : Fin m → Finset ℕ)
    (φ : Fin m → (Fin m → ℕ) → ℕ)
    (hdep : ∀ j s t, (∀ i, j < i → s i = t i) → φ j s = φ j t) :
    (fiberedBox B I φ).Finite := by
  classical
  induction m with
  | zero => exact Set.toFinite _
  | succ m ih =>
    let S_last : Finset ℕ :=
      if Fin.last m ∈ B then I (Fin.last m) else {φ (Fin.last m) (fun _ ↦ 0)}
    have hsub : fiberedBox B I φ ⊆
        ⋃ sLast ∈ (S_last : Set ℕ),
          (fun sInit ↦ Fin.snoc sInit sLast) ''
            fiberedBox (Finset.univ.filter (fun j : Fin m ↦ j.castSucc ∈ B))
              (fun j ↦ I j.castSucc) (fun j t ↦ φ j.castSucc (Fin.snoc t sLast)) := by
      intro s hs
      have hsnoc : Fin.snoc (Fin.init s) (s (Fin.last m)) ∈ fiberedBox B I φ := by
        simpa [Fin.snoc_init_self] using hs
      obtain ⟨hlast_cond, hinit_mem⟩ := (fiberedBox_snoc_iff B I φ hdep _ _).mp hsnoc
      refine Set.mem_iUnion₂.mpr ⟨s (Fin.last m), ?_, Fin.init s, hinit_mem, Fin.snoc_init_self s⟩
      dsimp [S_last]
      split_ifs at hlast_cond ⊢ <;> simpa using hlast_cond
    exact (S_last.finite_toSet.biUnion fun sLast _ ↦
      (ih _ _ _ (fiberedBox_init_dep φ hdep sLast)).image _).subset hsub

private lemma eMixedSeqNorm_fiberedBox {m : ℕ} (B : Finset (Fin m)) (I : Fin m → Finset ℕ)
    (φ : Fin m → (Fin m → ℕ) → ℕ) (hI : ∀ j ∈ B, (I j).Nonempty)
    (hdep : ∀ j s t, (∀ i, j < i → s i = t i) → φ j s = φ j t)
    {η : Fin m → ℝ≥0∞} (hη : ∀ j, 0 < η j) :
    eMixedSeqNorm η (Set.indicator (fiberedBox B I φ) fun _ ↦ 1) =
      ∏ j ∈ B, ((I j).card : ℝ≥0∞) ^ (η j)⁻¹.toReal := by
  induction m with
  | zero =>
    rw [eMixedSeqNorm_fin_zero]
    have hB : B = ∅ := Finset.eq_empty_of_isEmpty B
    simp [hB, fiberedBox]
  | succ m ih =>
    rw [eMixedSeqNorm_succ, prod_fin_succ_subset B (fun j ↦ ((I j).card : ℝ≥0∞) ^ (η j)⁻¹.toReal)]
    let B_init : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ j.castSucc ∈ B)
    let P : ℝ≥0∞ := ∏ j ∈ B_init, ((I j.castSucc).card : ℝ≥0∞) ^ (η j.castSucc)⁻¹.toReal
    have hI_init : ∀ j ∈ B_init, (I j.castSucc).Nonempty :=
      fun j hj ↦ hI j.castSucc (Finset.mem_filter.mp hj).2
    by_cases hlast : Fin.last m ∈ B
    · have hinner : (fun sLast : ℕ ↦
          eMixedSeqNorm (Fin.init η)
            (fun sInit ↦ Set.indicator (fiberedBox B I φ) (fun _ ↦ 1) (Fin.snoc sInit sLast))) =
          fun sLast ↦ if sLast ∈ I (Fin.last m) then P else 0 := by
        ext sLast
        by_cases hsLast : sLast ∈ I (Fin.last m)
        · have heq : (fun sInit ↦
              Set.indicator (fiberedBox B I φ) (fun _ ↦ (1 : ℝ≥0∞)) (Fin.snoc sInit sLast)) =
              Set.indicator (fiberedBox B_init (fun j ↦ I j.castSucc)
                (fun j t ↦ φ j.castSucc (Fin.snoc t sLast))) (fun _ ↦ (1 : ℝ≥0∞)) := by
            ext sInit
            have hiff := fiberedBox_snoc_iff B I φ hdep sInit sLast
            simp only [hlast, ↓reduceIte, hsLast, true_and] at hiff
            by_cases hm : Fin.snoc sInit sLast ∈ fiberedBox B I φ
            · simp [hm, hiff.mp hm, B_init]
            · simp [hm, mt hiff.mpr hm, B_init]
          rw [heq]
          simp only [hsLast, ↓reduceIte]
          exact ih B_init (fun j ↦ I j.castSucc) (fun j t ↦ φ j.castSucc (Fin.snoc t sLast))
            hI_init (fiberedBox_init_dep φ hdep sLast) (fun j ↦ hη j.castSucc)
        · have heq : (fun sInit ↦
              Set.indicator (fiberedBox B I φ) (fun _ ↦ (1 : ℝ≥0∞)) (Fin.snoc sInit sLast)) =
              fun _ ↦ (0 : ℝ≥0∞) := by
            ext sInit
            have hnot : Fin.snoc sInit sLast ∉ fiberedBox B I φ := by
              rw [fiberedBox_snoc_iff B I φ hdep]; simp [hlast, hsLast]
            simp [hnot]
          rw [heq, eMixedSeqNorm_zero']
          simp [hsLast]
      rw [hinner, eSeqNorm1D_ite_mem_const (hη (Fin.last m)) (hI (Fin.last m) hlast) P]
      simp only [hlast, ↓reduceIte, mul_comm, P, B_init]
    · let k₀ := φ (Fin.last m) (fun _ ↦ 0)
      have hinner : (fun sLast : ℕ ↦
          eMixedSeqNorm (Fin.init η)
            (fun sInit ↦ Set.indicator (fiberedBox B I φ) (fun _ ↦ 1) (Fin.snoc sInit sLast))) =
          fun sLast ↦ if sLast = k₀ then P else 0 := by
        ext sLast
        by_cases hsLast : sLast = k₀
        · subst hsLast
          have heq : (fun sInit ↦
              Set.indicator (fiberedBox B I φ) (fun _ ↦ (1 : ℝ≥0∞)) (Fin.snoc sInit k₀)) =
              Set.indicator (fiberedBox B_init (fun j ↦ I j.castSucc)
                (fun j t ↦ φ j.castSucc (Fin.snoc t k₀))) (fun _ ↦ (1 : ℝ≥0∞)) := by
            ext sInit
            have hiff : Fin.snoc sInit k₀ ∈ fiberedBox B I φ ↔
                sInit ∈ fiberedBox B_init (fun j ↦ I j.castSucc)
                  (fun j t ↦ φ j.castSucc (Fin.snoc t k₀)) := by
              rw [fiberedBox_snoc_iff B I φ hdep]
              simp only [hlast, ↓reduceIte, B_init]
              exact and_iff_right rfl
            by_cases hm : Fin.snoc sInit k₀ ∈ fiberedBox B I φ
            · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hiff.mp hm)]
            · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hiff.mpr hm)]
          rw [heq]
          simp only [↓reduceIte]
          exact ih B_init (fun j ↦ I j.castSucc) (fun j t ↦ φ j.castSucc (Fin.snoc t k₀))
            hI_init (fiberedBox_init_dep φ hdep k₀) (fun j ↦ hη j.castSucc)
        · have heq : (fun sInit ↦
              Set.indicator (fiberedBox B I φ) (fun _ ↦ (1 : ℝ≥0∞)) (Fin.snoc sInit sLast)) =
              fun _ ↦ (0 : ℝ≥0∞) := by
            ext sInit
            have hnot : Fin.snoc sInit sLast ∉ fiberedBox B I φ := by
              rw [fiberedBox_snoc_iff B I φ hdep]; simp [hlast, hsLast, k₀]
            simp [hnot]
          rw [heq, eMixedSeqNorm_zero']
          simp [hsLast]
      rw [hinner, eSeqNorm1D_ite_eq_const (hη (Fin.last m)) k₀ P]
      simp only [hlast, ↓reduceIte, mul_one, P, B_init]

private lemma eMixedSeqNorm_singleton {m : ℕ} {η : Fin m → ℝ≥0∞} (hη : ∀ j, 0 < η j)
    (s₀ : Fin m → ℕ) (a : (Fin m → ℕ) → ℝ≥0∞) :
    eMixedSeqNorm η (Set.indicator ({s₀} : Set (Fin m → ℕ)) a) = a s₀ := by
  have hbox : fiberedBox (∅ : Finset (Fin m)) (fun _ ↦ ∅) (fun j _ ↦ s₀ j) = {s₀} := by
    ext s; simp [fiberedBox, funext_iff]
  have hind : Set.indicator ({s₀} : Set (Fin m → ℕ)) a =
      fun s ↦ a s₀ * Set.indicator (fiberedBox ∅ (fun _ ↦ ∅) (fun j _ ↦ s₀ j)) (fun _ ↦ 1) s := by
    ext s; rw [hbox]; by_cases hs : s = s₀ <;> simp [hs]
  rw [hind, eMixedSeqNorm_const_mul,
    eMixedSeqNorm_fiberedBox ∅ (fun _ ↦ ∅) (fun j _ ↦ s₀ j) (by simp) (fun _ _ _ _ ↦ rfl) hη]
  simp

private lemma ennreal_ofReal_prod_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ENNReal.ofReal (∏ i ∈ s, f i) = ∏ i ∈ s, ENNReal.ofReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ENNReal.ofReal_mul (hf a (Finset.mem_insert_self a s)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-! ### Theorem 1 Lower-Bound Sequence Family -/

private lemma dualGap_gap_pos {τ : ℝ} (hτ : 1 < τ) {θ : ℝ≥0∞} (hθ : 0 < θ)
    (hlt : ENNReal.ofReal τ < θ) : 0 < 1 / τ - (θ⁻¹).toReal := by
  have hτpos : 0 < τ := zero_lt_one.trans hτ
  rcases eq_or_ne θ ∞ with rfl | hntop
  · rw [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero]; positivity
  · have hlt_r : τ < θ.toReal := by
      have := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hntop).mpr hlt
      rwa [ENNReal.toReal_ofReal hτpos.le] at this
    rw [ENNReal.toReal_inv, ← one_div]
    exact sub_pos.mpr (one_div_lt_one_div_of_lt hτpos hlt_r)

private lemma setExponent_dualGap_eq {m : ℕ} (A : Finset (Fin (m + 1))) (hA : A.Nonempty)
    {τ₂ : Fin (m + 1) → ℝ} (hτ₂ : ∀ j, 1 < τ₂ j) {θ : Fin (m + 1) → ℝ≥0∞} (hθ : ∀ j, 0 < θ j)
    (lam : Fin (m + 1) → ℝ) :
    setExponent A hA (fun j ↦ dualGapExponent (ENNReal.ofReal (τ₂ j)) (θ j)) lam =
      ∑ j ∈ A, lam j +
        ∑ j ∈ (A.erase (A.min' hA)).filter (fun j ↦ ENNReal.ofReal (τ₂ j) < θ j),
          (1 / τ₂ j - (θ j)⁻¹.toReal) := by
  classical
  rw [setExponent_def]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (A.erase (A.min' hA))
    (fun j ↦ ENNReal.ofReal (τ₂ j) < θ j)]
  have hD0 : ∑ j ∈ (A.erase (A.min' hA)).filter (fun j ↦ ¬ ENNReal.ofReal (τ₂ j) < θ j),
      (dualGapExponent (ENNReal.ofReal (τ₂ j)) (θ j))⁻¹.toReal = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hle : θ j ≤ ENNReal.ofReal (τ₂ j) := not_lt.mp (Finset.mem_filter.mp hj).2
    have hτpos : 0 < τ₂ j := zero_lt_one.trans (hτ₂ j)
    have hntop : θ j ≠ ∞ := (hle.trans_lt ENNReal.ofReal_lt_top).ne
    have hθr : 0 < (θ j).toReal := ENNReal.toReal_pos (hθ j).ne' hntop
    have hle_r : (θ j).toReal ≤ τ₂ j := by
      have := (ENNReal.toReal_le_toReal hntop ENNReal.ofReal_ne_top).mpr hle
      rwa [ENNReal.toReal_ofReal hτpos.le] at this
    rw [inv_dualGapExponent_ofReal_toReal hτpos (hθ j), ENNReal.toReal_inv, ← one_div]
    exact max_eq_right (sub_nonpos.mpr (one_div_le_one_div_of_le hθr hle_r))
  rw [hD0, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hgap := dualGap_gap_pos (hτ₂ j) (hθ j) (Finset.mem_filter.mp hj).2
  rw [inv_dualGapExponent_ofReal_toReal (zero_lt_one.trans (hτ₂ j)) (hθ j), max_eq_left hgap.le]

private lemma lower_test_set_large {m : ℕ} {γ' γ : Fin (m + 1) → ℝ}
    (hγ' : ∀ j, 0 < γ' j) (hγ : ∀ j, γ' j ≤ γ j) (hmin : minRatio γ' γ = 1)
    {α : ℝ} (hα : 0 < α) {τ₂ : Fin (m + 1) → ℝ} (hτ₂ : ∀ j, 1 < τ₂ j)
    {θ : Fin (m + 1) → ℝ≥0∞} (hθ : ∀ j, 0 < θ j) (lam : Fin (m + 1) → ℝ) :
    ∃ (C_big : ℝ) (N₀ : ℕ), 0 < C_big ∧ 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ Λ : Finset (Fin (m + 1) → ℕ),
        Λ.Nonempty ∧
        (∀ s ∈ Λ, ∀ j, 1 ≤ s j) ∧
        (∀ s ∈ Λ, (n : ℝ) ≤ ∑ j, (s j : ℝ) * γ' j) ∧
        eMixedSeqNorm θ (Set.indicator (Λ : Set _) fun _ ↦ 1) ≠ 0 ∧
        eMixedSeqNorm θ (Set.indicator (Λ : Set _) fun _ ↦ 1) ≠ ∞ ∧
        ENNReal.ofReal (C_big * (2 : ℝ) ^ (-(n : ℝ) * α) *
          ((n : ℝ) + 1) ^ setExponent (activeCoords γ' γ) (activeCoords_nonempty γ' γ)
            (fun j ↦ dualGapExponent (ENNReal.ofReal (τ₂ j)) (θ j)) lam) *
          eMixedSeqNorm θ (Set.indicator (Λ : Set _) fun _ ↦ 1) ≤
        eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ₂ j))
          (Set.indicator (Λ : Set _) fun s ↦
            ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (s j : ℝ) * γ j) *
              ∏ j, ((s j : ℝ) + 1) ^ lam j)) := by
  classical
  have hγ_pos : ∀ j, 0 < γ j := fun j ↦ (hγ' j).trans_le (hγ j)
  let A := activeCoords γ' γ
  have hA : A.Nonempty := activeCoords_nonempty γ' γ
  let j₁ := A.min' hA
  have hj₁A : j₁ ∈ A := Finset.min'_mem A hA
  have hγ_eq_A : ∀ j ∈ A, γ j = γ' j := fun j hj ↦ by
    have hdiv : γ j / γ' j = 1 := by
      rw [← hmin]; exact (mem_activeCoords (γ' := γ') (γ := γ)).mp hj
    exact (div_eq_one_iff_eq (hγ' j).ne').mp hdiv
  let B := (A.erase j₁).filter (fun j ↦ ENNReal.ofReal (τ₂ j) < θ j)
  let D := (A.erase j₁).filter (fun j ↦ ¬ ENNReal.ofReal (τ₂ j) < θ j)
  have hBA : ∀ j ∈ B, j ∈ A := fun j hj ↦ Finset.mem_of_mem_erase (Finset.mem_filter.mp hj).1
  have hDA : ∀ j ∈ D, j ∈ A := fun j hj ↦ Finset.mem_of_mem_erase (Finset.mem_filter.mp hj).1
  have hj₁_lt_B : ∀ j ∈ B, j₁ < j := fun j hj ↦
    lt_of_le_of_ne (Finset.min'_le A j (hBA j hj))
      (Finset.ne_of_mem_erase (Finset.mem_filter.mp hj).1).symm
  have hj₁_not_B : j₁ ∉ B := fun h ↦ lt_irrefl j₁ (hj₁_lt_B j₁ h)
  have hj₁_not_D : j₁ ∉ D := fun h ↦ Finset.notMem_erase j₁ A (Finset.mem_filter.mp h).1
  have hgap_pos : ∀ j ∈ B, 0 < 1 / τ₂ j - (θ j)⁻¹.toReal :=
    fun j hj ↦ dualGap_gap_pos (hτ₂ j) (hθ j) (Finset.mem_filter.mp hj).2
  let S_A : ℝ := ∑ j ∈ A, γ j
  have hS_A : 0 < S_A := Finset.sum_pos (fun j _ ↦ hγ_pos j) hA
  let S_out : ℝ := ∑ j ∈ Aᶜ, γ' j
  have hS_out : 0 ≤ S_out := Finset.sum_nonneg fun j _ ↦ (hγ' j).le
  let S_diff : ℝ := ∑ j ∈ Aᶜ, (γ j - γ' j)
  have hS_diff : 0 ≤ S_diff := Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (hγ j)
  let B_card : ℝ := (B.card : ℝ) + 1
  have hB_card_ge1 : 1 ≤ B_card := by
    dsimp [B_card]; linarith [Nat.cast_nonneg (α := ℝ) B.card]
  have hB_card_pos : 0 < B_card := zero_lt_one.trans_le hB_card_ge1
  let M_γ : ℝ := Finset.univ.sup' Finset.univ_nonempty γ
  let m_γ : ℝ := Finset.univ.inf' Finset.univ_nonempty γ
  have hM_γ_ge : ∀ j, γ j ≤ M_γ := fun j ↦ Finset.le_sup' γ (Finset.mem_univ j)
  have hm_γ_le : ∀ j, m_γ ≤ γ j := fun j ↦ Finset.inf'_le γ (Finset.mem_univ j)
  have hM_γ : 0 < M_γ := (hγ_pos j₁).trans_le (hM_γ_ge j₁)
  have hm_γ : 0 < m_γ := by
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty γ
    dsimp [m_γ]; rw [hj₀]; exact hγ_pos j₀
  let N₀ : ℕ := max 1 ⌈max (4 * (S_out + S_A)) (32 * B_card * M_γ)⌉₊
  let a_lo : ℝ := min (min (1 / (4 * S_A)) (1 / (32 * B_card * M_γ))) (1 / (16 * M_γ))
  let a_hi : ℝ := max (max (1 / (2 * S_A) + 2) (3 / (4 * B_card * m_γ))) (1 / m_γ + 2)
  have ha_lo : 0 < a_lo := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have ha_hi : 0 < a_hi := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let k_poly : Fin (m + 1) → ℝ := fun j ↦ min (a_lo ^ lam j) (a_hi ^ lam j)
  have hk_poly : ∀ j, 0 < k_poly j := fun j ↦ lt_min (by positivity) (by positivity)
  let c_card : ℝ := 1 / (64 * B_card * M_γ)
  have hc_card : 0 < c_card := by positivity
  let C_big : ℝ := (2 : ℝ) ^ (-α * (γ j₁ + S_diff)) *
    (∏ j ∈ Aᶜ, (2 : ℝ) ^ lam j) * (∏ j ∈ A, k_poly j) *
    (∏ j ∈ B, c_card ^ (1 / τ₂ j - (θ j)⁻¹.toReal))
  have hC_big : 0 < C_big := mul_pos (mul_pos (mul_pos (by positivity)
    (Finset.prod_pos fun _ _ ↦ by positivity)) (Finset.prod_pos fun j _ ↦ hk_poly j))
    (Finset.prod_pos fun _ _ ↦ by positivity)
  refine ⟨C_big, N₀, hC_big, le_max_left _ _, fun n hnN₀ ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hnN₀
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hceil_le : (⌈max (4 * (S_out + S_A)) (32 * B_card * M_γ)⌉₊ : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (le_max_right _ _).trans hnN₀
  have hn_ge1 : 4 * (S_out + S_A) ≤ (n : ℝ) :=
    (le_max_left _ _).trans ((Nat.le_ceil _).trans hceil_le)
  have hn_ge2 : 32 * B_card * M_γ ≤ (n : ℝ) :=
    (le_max_right _ _).trans ((Nat.le_ceil _).trans hceil_le)
  let s_D : ℕ := ⌊(n : ℝ) / (2 * S_A)⌋₊ + 1
  let t_n : ℝ := (n : ℝ) - S_out - ∑ j ∈ D, (s_D : ℝ) * γ j
  have hsum_D_le : ∑ j ∈ D, (s_D : ℝ) * γ j ≤ (n : ℝ) / 2 + S_A := by
    have hsD_le : (s_D : ℝ) ≤ (n : ℝ) / (2 * S_A) + 1 := by
      dsimp [s_D]; push_cast
      linarith [Nat.floor_le (show (0 : ℝ) ≤ (n : ℝ) / (2 * S_A) by positivity)]
    calc ∑ j ∈ D, (s_D : ℝ) * γ j
        = (s_D : ℝ) * ∑ j ∈ D, γ j := (Finset.mul_sum _ _ _).symm
      _ ≤ ((n : ℝ) / (2 * S_A) + 1) * S_A :=
          mul_le_mul hsD_le (Finset.sum_le_sum_of_subset_of_nonneg hDA fun j _ _ ↦ (hγ_pos j).le)
            (Finset.sum_nonneg fun j _ ↦ (hγ_pos j).le) (by positivity)
      _ = (n : ℝ) / 2 + S_A := by field_simp [hS_A.ne']
  have htn_lo : (n : ℝ) / 4 ≤ t_n := by dsimp [t_n]; linarith
  have htn_hi : t_n ≤ (n : ℝ) := by
    have hD_nn : 0 ≤ ∑ j ∈ D, (s_D : ℝ) * γ j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hγ_pos j).le
    dsimp [t_n]; linarith
  have htn_pos : 0 < t_n := by linarith
  let X : Fin (m + 1) → ℝ := fun j ↦ t_n / (4 * B_card * γ j)
  let lo : Fin (m + 1) → ℕ := fun j ↦ ⌈X j⌉₊
  let hi : Fin (m + 1) → ℕ := fun j ↦ ⌊2 * X j⌋₊
  let I : Fin (m + 1) → Finset ℕ := fun j ↦ Finset.Icc (lo j) (hi j)
  have hX_ge2 : ∀ j, 2 ≤ X j := fun j ↦ by
    have hγj := hγ_pos j
    rw [show X j = t_n / (4 * B_card * γ j) from rfl, le_div_iff₀ (by positivity)]
    have h1 : 8 * B_card * γ j ≤ 8 * B_card * M_γ :=
      mul_le_mul_of_nonneg_left (hM_γ_ge j) (by positivity)
    linarith
  have hX_lo : ∀ j, ((n : ℝ) + 1) / (32 * B_card * M_γ) ≤ X j := fun j ↦ by
    have hγj := hγ_pos j
    calc ((n : ℝ) + 1) / (32 * B_card * M_γ)
        = (((n : ℝ) + 1) / 8) / (4 * B_card * M_γ) := by rw [div_div]; congr 1; ring
      _ ≤ t_n / (4 * B_card * γ j) :=
          div_le_div₀ htn_pos.le (by linarith) (by positivity)
            (mul_le_mul_of_nonneg_left (hM_γ_ge j) (by positivity))
  have hX_hi : ∀ j, X j ≤ ((n : ℝ) + 1) / (4 * B_card * m_γ) := fun j ↦ by
    have hγj := hγ_pos j
    exact div_le_div₀ (by positivity) (by linarith) (by positivity)
      (mul_le_mul_of_nonneg_left (hm_γ_le j) (by positivity))
  have hlo_ge1 : ∀ j, 1 ≤ lo j := fun j ↦ by
    have h1 : (1 : ℝ) ≤ (lo j : ℝ) := by linarith [hX_ge2 j, Nat.le_ceil (X j)]
    exact_mod_cast h1
  have hcard_gap : ∀ j, X j / 2 < (hi j : ℝ) + 1 - (lo j : ℝ) := fun j ↦ by
    linarith [hX_ge2 j, Nat.lt_floor_add_one (2 * X j),
      Nat.ceil_lt_add_one (show 0 ≤ X j by linarith [hX_ge2 j])]
  have hlo_le_hi : ∀ j, lo j ≤ hi j := fun j ↦ by
    have hnat : lo j < hi j + 1 := by exact_mod_cast (by linarith [hcard_gap j, hX_ge2 j] :
      (lo j : ℝ) < (hi j : ℝ) + 1)
    omega
  have hI_nonempty : ∀ j ∈ B, (I j).Nonempty :=
    fun j _ ↦ Finset.nonempty_Icc.mpr (hlo_le_hi j)
  have hI_card_ge : ∀ j, c_card * ((n : ℝ) + 1) ≤ ((I j).card : ℝ) := fun j ↦ by
    have hcard : ((I j).card : ℝ) = (hi j : ℝ) + 1 - (lo j : ℝ) := by
      rw [Nat.card_Icc, Nat.cast_sub (Nat.le_succ_of_le (hlo_le_hi j)), Nat.cast_succ]
    have hhalf : c_card * ((n : ℝ) + 1) ≤ X j / 2 := by
      calc c_card * ((n : ℝ) + 1) = (((n : ℝ) + 1) / (32 * B_card * M_γ)) / 2 := by
            dsimp [c_card]; rw [div_div, one_div_mul_eq_div]; congr 1; ring
        _ ≤ X j / 2 := by linarith [hX_lo j]
    linarith [hcard_gap j]
  let φ : Fin (m + 1) → (Fin (m + 1) → ℕ) → ℕ := fun j s ↦
    if j = j₁ then ⌈(t_n - ∑ i ∈ B, (s i : ℝ) * γ i) / γ j₁⌉₊
    else if j ∈ D then s_D else 1
  have hdep : ∀ j s t, (∀ i, j < i → s i = t i) → φ j s = φ j t := fun j s t hst ↦ by
    dsimp [φ]
    split_ifs with hj1
    · subst hj1
      have hsum : ∑ i ∈ B, (s i : ℝ) * γ i = ∑ i ∈ B, (t i : ℝ) * γ i :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hst i (hj₁_lt_B i hi)]
      rw [hsum]
    · rfl
    · rfl
  have hbox_fin : (fiberedBox B I φ).Finite := fiberedBox_finite B I φ hdep
  let Λ : Finset (Fin (m + 1) → ℕ) := hbox_fin.toFinset
  have hΛ_coe : (Λ : Set (Fin (m + 1) → ℕ)) = fiberedBox B I φ := hbox_fin.coe_toFinset
  have hΛ_nonempty : Λ.Nonempty := by
    obtain ⟨s, hs⟩ := fiberedBox_nonempty B I φ hI_nonempty hdep
    exact ⟨s, hbox_fin.mem_toFinset.mpr hs⟩
  -- Coordinatewise bounds for every s ∈ Λ
  have hs_props : ∀ s ∈ Λ,
      (∀ j, 1 ≤ s j) ∧ (n : ℝ) ≤ ∑ j, (s j : ℝ) * γ' j ∧
      ∑ j, (s j : ℝ) * γ j < (n : ℝ) + γ j₁ + S_diff ∧
      (∀ j ∈ Aᶜ, s j = 1) ∧
      ∀ j ∈ A, a_lo * ((n : ℝ) + 1) ≤ (s j : ℝ) + 1 ∧
        (s j : ℝ) + 1 ≤ a_hi * ((n : ℝ) + 1) := by
    intro s hsΛ
    obtain ⟨hsB, hsnB⟩ := hbox_fin.mem_toFinset.mp hsΛ
    have hB_term_le : ∀ j ∈ B, (s j : ℝ) * γ j ≤ t_n / (2 * B_card) := fun j hj ↦ by
      have hγj := hγ_pos j
      have h1 : (s j : ℝ) ≤ 2 * X j := (Nat.cast_le.mpr (Finset.mem_Icc.mp (hsB j hj)).2).trans
        (Nat.floor_le (by linarith [hX_ge2 j]))
      have h2 : 2 * X j * γ j = t_n / (2 * B_card) := by
        dsimp [X]; field_simp [hB_card_pos.ne', hγj.ne']; ring
      exact (mul_le_mul_of_nonneg_right h1 hγj.le).trans_eq h2
    have hsum_B_le : ∑ j ∈ B, (s j : ℝ) * γ j ≤ t_n / 2 := by
      calc ∑ j ∈ B, (s j : ℝ) * γ j
          ≤ ∑ _j ∈ B, t_n / (2 * B_card) := Finset.sum_le_sum hB_term_le
        _ = (B.card : ℝ) * (t_n / (2 * B_card)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ B_card * (t_n / (2 * B_card)) :=
            mul_le_mul_of_nonneg_right (by dsimp [B_card]; linarith) (by positivity)
        _ = t_n / 2 := by field_simp [hB_card_pos.ne']
    have hsum_B_nn : 0 ≤ ∑ j ∈ B, (s j : ℝ) * γ j :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hγ_pos j).le
    let rem : ℝ := t_n - ∑ j ∈ B, (s j : ℝ) * γ j
    have hrem_lo : t_n / 2 ≤ rem := by dsimp [rem]; linarith
    have hrem_hi : rem ≤ t_n := by dsimp [rem]; linarith
    have hs_j1_eq : s j₁ = ⌈rem / γ j₁⌉₊ := by simpa [φ, rem] using hsnB j₁ hj₁_not_B
    have hs_j1_lo : rem / γ j₁ ≤ (s j₁ : ℝ) := hs_j1_eq ▸ Nat.le_ceil _
    have hs_j1_hi : (s j₁ : ℝ) < rem / γ j₁ + 1 :=
      hs_j1_eq ▸ Nat.ceil_lt_add_one (div_nonneg (by linarith) (hγ_pos j₁).le)
    have hs_D_eq : ∀ j ∈ D, s j = s_D := fun j hj ↦ by
      have hnotB : j ∉ B := fun hB ↦ (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hB).2
      have hne : j ≠ j₁ := fun h ↦ hj₁_not_D (h ▸ hj)
      simpa [φ, hne, hj] using hsnB j hnotB
    have hs_Ac_eq : ∀ j ∈ Aᶜ, s j = 1 := fun j hj ↦ by
      have hjA : j ∉ A := Finset.mem_compl.mp hj
      have hnotB : j ∉ B := fun hB ↦ hjA (hBA j hB)
      have hnotD : j ∉ D := fun hD ↦ hjA (hDA j hD)
      have hne : j ≠ j₁ := fun h ↦ hjA (h ▸ hj₁A)
      simpa [φ, hne, hnotD] using hsnB j hnotB
    have hs_j1_lb : (n : ℝ) / (8 * M_γ) ≤ (s j₁ : ℝ) := by
      have h1 : (n : ℝ) / (8 * M_γ) ≤ rem / γ j₁ := by
        calc (n : ℝ) / (8 * M_γ) = ((n : ℝ) / 8) / M_γ := by ring
          _ ≤ rem / γ j₁ := div_le_div₀ (by linarith) (by linarith) (hγ_pos j₁) (hM_γ_ge j₁)
      exact h1.trans hs_j1_lo
    have hs_j1_ge1 : 1 ≤ s j₁ := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) / (8 * M_γ) := by
        rw [one_le_div (by positivity)]
        have : 8 * M_γ ≤ 32 * B_card * M_γ := by
          have := mul_le_mul_of_nonneg_right hB_card_ge1 hM_γ.le; linarith
        linarith
      exact_mod_cast h1.trans hs_j1_lb
    have hall_ge1 : ∀ j, 1 ≤ s j := fun j ↦ by
      by_cases hjA : j ∈ A
      · by_cases hj1 : j = j₁
        · exact hj1 ▸ hs_j1_ge1
        · have her : j ∈ A.erase j₁ := Finset.mem_erase.mpr ⟨hj1, hjA⟩
          by_cases hjB : ENNReal.ofReal (τ₂ j) < θ j
          · exact (hlo_ge1 j).trans (Finset.mem_Icc.mp (hsB j (Finset.mem_filter.mpr ⟨her, hjB⟩))).1
          · rw [hs_D_eq j (Finset.mem_filter.mpr ⟨her, hjB⟩)]
            exact Nat.succ_le_succ (Nat.zero_le _)
      · rw [hs_Ac_eq j (Finset.mem_compl.mpr hjA)]
    have hsplit_sum : ∀ f : Fin (m + 1) → ℝ,
        ∑ j, f j = (∑ j ∈ Aᶜ, f j) + (∑ j ∈ D, f j) + (f j₁ + ∑ j ∈ B, f j) := fun f ↦ by
      have h1 := (Finset.sum_add_sum_compl A f).symm
      have h2 := (Finset.add_sum_erase A f hj₁A).symm
      have h3 := (Finset.sum_filter_add_sum_filter_not (A.erase j₁)
        (fun j ↦ ENNReal.ofReal (τ₂ j) < θ j) f).symm
      linarith
    have hslab_lo : t_n ≤ (s j₁ : ℝ) * γ j₁ + ∑ j ∈ B, (s j : ℝ) * γ j := by
      have hmul : rem ≤ (s j₁ : ℝ) * γ j₁ := (div_le_iff₀ (hγ_pos j₁)).mp hs_j1_lo
      dsimp [rem] at hmul; linarith
    have hslab_hi : (s j₁ : ℝ) * γ j₁ + ∑ j ∈ B, (s j : ℝ) * γ j < t_n + γ j₁ := by
      have hmul : (s j₁ : ℝ) * γ j₁ < rem + γ j₁ := by
        have := (mul_lt_mul_iff_left₀ (hγ_pos j₁)).mpr hs_j1_hi
        rwa [add_mul, div_mul_cancel₀ _ (hγ_pos j₁).ne', one_mul] at this
      dsimp [rem] at hmul; linarith
    have hge_n : (n : ℝ) ≤ ∑ j, (s j : ℝ) * γ' j := by
      rw [hsplit_sum]
      have hAc' : ∑ j ∈ Aᶜ, (s j : ℝ) * γ' j = S_out :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hs_Ac_eq j hj, Nat.cast_one, one_mul]
      have hD' : ∑ j ∈ D, (s j : ℝ) * γ' j = ∑ j ∈ D, (s_D : ℝ) * γ j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hs_D_eq j hj, hγ_eq_A j (hDA j hj)]
      have hB' : ∑ j ∈ B, (s j : ℝ) * γ' j = ∑ j ∈ B, (s j : ℝ) * γ j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hγ_eq_A j (hBA j hj)]
      rw [hAc', hD', hB', ← hγ_eq_A j₁ hj₁A]
      dsimp [t_n] at hslab_lo; linarith
    have hlt_n : ∑ j, (s j : ℝ) * γ j < (n : ℝ) + γ j₁ + S_diff := by
      rw [hsplit_sum]
      have hAc : ∑ j ∈ Aᶜ, (s j : ℝ) * γ j = S_out + S_diff := by
        dsimp [S_out, S_diff]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [hs_Ac_eq j hj, Nat.cast_one, one_mul]; ring
      have hD : ∑ j ∈ D, (s j : ℝ) * γ j = ∑ j ∈ D, (s_D : ℝ) * γ j :=
        Finset.sum_congr rfl fun j hj ↦ by rw [hs_D_eq j hj]
      rw [hAc, hD]; dsimp [t_n] at hslab_hi; linarith
    have hA_bounds : ∀ j ∈ A, a_lo * ((n : ℝ) + 1) ≤ (s j : ℝ) + 1 ∧
        (s j : ℝ) + 1 ≤ a_hi * ((n : ℝ) + 1) := fun j hjA ↦ by
      by_cases hj1 : j = j₁
      · subst hj1
        refine ⟨?_, ?_⟩
        · have h1 : ((n : ℝ) + 1) / (16 * M_γ) ≤ (n : ℝ) / (8 * M_γ) := by
            calc ((n : ℝ) + 1) / (16 * M_γ) = (((n : ℝ) + 1) / 2) / (8 * M_γ) := by ring
              _ ≤ (n : ℝ) / (8 * M_γ) :=
                  div_le_div_of_nonneg_right (by linarith) (by positivity)
          calc a_lo * ((n : ℝ) + 1) ≤ (1 / (16 * M_γ)) * ((n : ℝ) + 1) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
            _ = ((n : ℝ) + 1) / (16 * M_γ) := by ring
            _ ≤ (s j₁ : ℝ) + 1 := by linarith
        · have hrem_div : rem / γ j₁ ≤ (n : ℝ) / m_γ :=
            div_le_div₀ (by positivity) (by linarith) hm_γ (hm_γ_le j₁)
          have h2 : (n : ℝ) / m_γ + 2 ≤ (1 / m_γ + 2) * ((n : ℝ) + 1) := by
            have h3 : (n : ℝ) / m_γ ≤ ((n : ℝ) + 1) / m_γ :=
              div_le_div_of_nonneg_right (by linarith) hm_γ.le
            have h4 : (1 / m_γ + 2) * ((n : ℝ) + 1) = ((n : ℝ) + 1) / m_γ + 2 * (n : ℝ) + 2 := by
              ring
            linarith
          exact (by linarith : (s j₁ : ℝ) + 1 ≤ (1 / m_γ + 2) * ((n : ℝ) + 1)).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      · have her : j ∈ A.erase j₁ := Finset.mem_erase.mpr ⟨hj1, hjA⟩
        by_cases hjB : ENNReal.ofReal (τ₂ j) < θ j
        · obtain ⟨hlo_s, hs_hi⟩ := Finset.mem_Icc.mp (hsB j (Finset.mem_filter.mpr ⟨her, hjB⟩))
          refine ⟨?_, ?_⟩
          · calc a_lo * ((n : ℝ) + 1) ≤ (1 / (32 * B_card * M_γ)) * ((n : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _))
                    (by positivity)
              _ = ((n : ℝ) + 1) / (32 * B_card * M_γ) := by ring
              _ ≤ X j := hX_lo j
              _ ≤ (s j : ℝ) + 1 := by
                  linarith [Nat.le_ceil (X j), (Nat.cast_le.mpr hlo_s : (lo j : ℝ) ≤ (s j : ℝ))]
          · have h2 : (s j : ℝ) + 1 ≤ 3 * X j := by
              have h3 : (s j : ℝ) ≤ 2 * X j :=
                (Nat.cast_le.mpr hs_hi).trans (Nat.floor_le (by linarith [hX_ge2 j]))
              linarith [hX_ge2 j]
            calc (s j : ℝ) + 1 ≤ 3 * X j := h2
              _ ≤ 3 * (((n : ℝ) + 1) / (4 * B_card * m_γ)) := by gcongr; exact hX_hi j
              _ = (3 / (4 * B_card * m_γ)) * ((n : ℝ) + 1) := by ring
              _ ≤ a_hi * ((n : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _))
                    (by positivity)
        · rw [hs_D_eq j (Finset.mem_filter.mpr ⟨her, hjB⟩)]
          refine ⟨?_, ?_⟩
          · have h2 : (n : ℝ) / (2 * S_A) < (s_D : ℝ) := by
              dsimp [s_D]; push_cast; exact Nat.lt_floor_add_one _
            have h3 : ((n : ℝ) + 1) / (4 * S_A) ≤ (n : ℝ) / (2 * S_A) := by
              calc ((n : ℝ) + 1) / (4 * S_A) = (((n : ℝ) + 1) / 2) / (2 * S_A) := by ring
                _ ≤ (n : ℝ) / (2 * S_A) := div_le_div_of_nonneg_right (by linarith) (by positivity)
            calc a_lo * ((n : ℝ) + 1) ≤ (1 / (4 * S_A)) * ((n : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
                    (by positivity)
              _ = ((n : ℝ) + 1) / (4 * S_A) := by ring
              _ ≤ (s_D : ℝ) + 1 := by linarith
          · have h2 : (s_D : ℝ) + 1 ≤ (n : ℝ) / (2 * S_A) + 2 := by
              dsimp [s_D]; push_cast
              linarith [Nat.floor_le (show (0 : ℝ) ≤ (n : ℝ) / (2 * S_A) by positivity)]
            have h3 : (n : ℝ) / (2 * S_A) + 2 ≤ (1 / (2 * S_A) + 2) * ((n : ℝ) + 1) := by
              have h4 : (n : ℝ) / (2 * S_A) ≤ ((n : ℝ) + 1) / (2 * S_A) :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)
              have h5 : (1 / (2 * S_A) + 2) * ((n : ℝ) + 1) =
                  ((n : ℝ) + 1) / (2 * S_A) + 2 * (n : ℝ) + 2 := by ring
              linarith
            exact (h2.trans h3).trans
              (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
                (by positivity))
    exact ⟨hall_ge1, hge_n, hlt_n, hs_Ac_eq, hA_bounds⟩
  -- Exact mixed-norm indicator evaluations via fiberedBox
  have hnorm_θ : eMixedSeqNorm θ (Set.indicator (Λ : Set _) fun _ ↦ 1) =
      ∏ j ∈ B, ((I j).card : ℝ≥0∞) ^ (θ j)⁻¹.toReal :=
    hΛ_coe ▸ eMixedSeqNorm_fiberedBox B I φ hI_nonempty hdep hθ
  have hnorm_τ₂ : eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ₂ j))
        (Set.indicator (Λ : Set _) fun _ ↦ 1) =
      ∏ j ∈ B, ((I j).card : ℝ≥0∞) ^ (1 / τ₂ j) := by
    rw [hΛ_coe, eMixedSeqNorm_fiberedBox B I φ hI_nonempty hdep
      (fun j ↦ ENNReal.ofReal_pos.mpr (zero_lt_one.trans (hτ₂ j)))]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (zero_lt_one.trans (hτ₂ j)).le, one_div]
  have hθ_ne0 : eMixedSeqNorm θ (Set.indicator (Λ : Set _) fun _ ↦ 1) ≠ 0 := by
    rw [hnorm_θ]
    refine Finset.prod_ne_zero_iff.mpr fun j hj hr ↦ ?_
    rcases ENNReal.rpow_eq_zero_iff.mp hr with ⟨h, _⟩ | ⟨h, _⟩
    · exact Nat.cast_ne_zero.mpr (hI_nonempty j hj).card_pos.ne' h
    · exact ENNReal.natCast_ne_top (I j).card h
  have hθ_ntop : eMixedSeqNorm θ (Set.indicator (Λ : Set _) fun _ ↦ 1) ≠ ∞ := by
    rw [hnorm_θ]
    exact (ENNReal.prod_lt_top fun j _ ↦
      ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.natCast_ne_top _)).ne
  let W_pt : ℝ := (2 : ℝ) ^ (-α * (γ j₁ + S_diff)) *
    (∏ j ∈ Aᶜ, (2 : ℝ) ^ lam j) * (∏ j ∈ A, k_poly j) *
    (2 : ℝ) ^ (-(n : ℝ) * α) * ((n : ℝ) + 1) ^ (∑ j ∈ A, lam j)
  have hW_pt_nn : 0 ≤ W_pt :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun _ _ ↦ by positivity))
      (Finset.prod_nonneg fun j _ ↦ (hk_poly j).le)) (by positivity)) (by positivity)
  have hpt_le : ∀ s : Fin (m + 1) → ℕ,
      ENNReal.ofReal W_pt * Set.indicator (Λ : Set (Fin (m + 1) → ℕ)) (fun _ ↦ 1) s ≤
      Set.indicator (Λ : Set (Fin (m + 1) → ℕ)) (fun s ↦
        ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (s j : ℝ) * γ j) *
          ∏ j, ((s j : ℝ) + 1) ^ lam j)) s := fun s ↦ by
    by_cases hs : s ∈ Λ
    · simp only [Set.indicator_of_mem (Finset.mem_coe.mpr hs), mul_one]
      refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨_, _, hlt_n, hs_Ac, hA_bds⟩ := hs_props s hs
      have hexp_le : (2 : ℝ) ^ (-α * (γ j₁ + S_diff)) * (2 : ℝ) ^ (-(n : ℝ) * α) ≤
          (2 : ℝ) ^ (-α * ∑ j, (s j : ℝ) * γ j) := by
        rw [← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hmul := mul_le_mul_of_nonpos_left hlt_n.le (neg_nonpos.mpr hα.le)
        linarith
      have hpoly_A : (∏ j ∈ A, k_poly j) * ((n : ℝ) + 1) ^ (∑ j ∈ A, lam j) ≤
          ∏ j ∈ A, ((s j : ℝ) + 1) ^ lam j := by
        rw [Real.rpow_sum_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
          ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀
          (fun j _ ↦ mul_nonneg (hk_poly j).le (by positivity)) fun j hj ↦ ?_
        obtain ⟨hlo_s, hhi_s⟩ := hA_bds j hj
        rcases le_or_gt 0 (lam j) with hlam | hlam
        · calc k_poly j * ((n : ℝ) + 1) ^ lam j ≤ a_lo ^ lam j * ((n : ℝ) + 1) ^ lam j :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
            _ = (a_lo * ((n : ℝ) + 1)) ^ lam j := (Real.mul_rpow ha_lo.le (by positivity)).symm
            _ ≤ ((s j : ℝ) + 1) ^ lam j := Real.rpow_le_rpow (by positivity) hlo_s hlam
        · calc k_poly j * ((n : ℝ) + 1) ^ lam j ≤ a_hi ^ lam j * ((n : ℝ) + 1) ^ lam j :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
            _ = (a_hi * ((n : ℝ) + 1)) ^ lam j := (Real.mul_rpow ha_hi.le (by positivity)).symm
            _ ≤ ((s j : ℝ) + 1) ^ lam j := Real.rpow_le_rpow_of_nonpos (by positivity) hhi_s hlam.le
      have hpoly_Ac : ∏ j ∈ Aᶜ, ((s j : ℝ) + 1) ^ lam j = ∏ j ∈ Aᶜ, (2 : ℝ) ^ lam j :=
        Finset.prod_congr rfl fun j hj ↦ by rw [hs_Ac j hj]; norm_num
      have hpoly_all : (∏ j ∈ Aᶜ, (2 : ℝ) ^ lam j) *
          ((∏ j ∈ A, k_poly j) * ((n : ℝ) + 1) ^ (∑ j ∈ A, lam j)) ≤
          ∏ j, ((s j : ℝ) + 1) ^ lam j := by
        rw [← Finset.prod_mul_prod_compl A, hpoly_Ac, mul_comm (∏ j ∈ A, ((s j : ℝ) + 1) ^ lam j)]
        exact mul_le_mul_of_nonneg_left hpoly_A
          (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg zero_le_two (lam j))
      calc W_pt = ((2 : ℝ) ^ (-α * (γ j₁ + S_diff)) * (2 : ℝ) ^ (-(n : ℝ) * α)) *
            ((∏ j ∈ Aᶜ, (2 : ℝ) ^ lam j) *
              ((∏ j ∈ A, k_poly j) * ((n : ℝ) + 1) ^ (∑ j ∈ A, lam j))) := by dsimp [W_pt]; ring
        _ ≤ (2 : ℝ) ^ (-α * ∑ j, (s j : ℝ) * γ j) * ∏ j, ((s j : ℝ) + 1) ^ lam j :=
            mul_le_mul hexp_le hpoly_all (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)
              (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (hk_poly _).le) (by positivity)))
              (by positivity)
    · simp [hs]
  have hratio :
      ENNReal.ofReal ((∏ j ∈ B, c_card ^ (1 / τ₂ j - (θ j)⁻¹.toReal)) *
          ((n : ℝ) + 1) ^ (∑ j ∈ B, (1 / τ₂ j - (θ j)⁻¹.toReal))) *
        eMixedSeqNorm θ (Set.indicator (Λ : Set _) fun _ ↦ 1) ≤
      eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ₂ j)) (Set.indicator (Λ : Set _) fun _ ↦ 1) := by
    rw [hnorm_θ, hnorm_τ₂]
    have hsplit_B : ∏ j ∈ B, ((I j).card : ℝ≥0∞) ^ (1 / τ₂ j) =
        (∏ j ∈ B, ((I j).card : ℝ≥0∞) ^ (1 / τ₂ j - (θ j)⁻¹.toReal)) *
          ∏ j ∈ B, ((I j).card : ℝ≥0∞) ^ (θ j)⁻¹.toReal := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (hgap_pos j hj).le ENNReal.toReal_nonneg,
          sub_add_cancel]
    rw [hsplit_B]
    gcongr
    rw [Real.rpow_sum_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), ← Finset.prod_mul_distrib,
      ennreal_ofReal_prod_of_nonneg B (fun j _ ↦ by positivity)]
    refine Finset.prod_le_prod fun j hj ↦ ?_
    rw [← Real.mul_rpow hc_card.le (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (hgap_pos j hj).le]
    refine ENNReal.rpow_le_rpow ?_ (hgap_pos j hj).le
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hI_card_ge j)
  refine ⟨Λ, hΛ_nonempty, fun s hs ↦ (hs_props s hs).1, fun s hs ↦ (hs_props s hs).2.1,
    hθ_ne0, hθ_ntop, ?_⟩
  have hLHS_eq :
      ENNReal.ofReal (C_big * (2 : ℝ) ^ (-(n : ℝ) * α) *
        ((n : ℝ) + 1) ^ setExponent A hA
          (fun j ↦ dualGapExponent (ENNReal.ofReal (τ₂ j)) (θ j)) lam) =
      ENNReal.ofReal W_pt *
        ENNReal.ofReal ((∏ j ∈ B, c_card ^ (1 / τ₂ j - (θ j)⁻¹.toReal)) *
          ((n : ℝ) + 1) ^ (∑ j ∈ B, (1 / τ₂ j - (θ j)⁻¹.toReal))) := by
    rw [← ENNReal.ofReal_mul hW_pt_nn, setExponent_dualGap_eq A hA hτ₂ hθ lam,
      Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    congr 1; dsimp [C_big, W_pt]; ring
  calc ENNReal.ofReal (C_big * (2 : ℝ) ^ (-(n : ℝ) * α) *
          ((n : ℝ) + 1) ^ setExponent A hA
            (fun j ↦ dualGapExponent (ENNReal.ofReal (τ₂ j)) (θ j)) lam) *
          eMixedSeqNorm θ (Set.indicator (Λ : Set _) fun _ ↦ 1)
      = ENNReal.ofReal W_pt *
          (ENNReal.ofReal ((∏ j ∈ B, c_card ^ (1 / τ₂ j - (θ j)⁻¹.toReal)) *
            ((n : ℝ) + 1) ^ (∑ j ∈ B, (1 / τ₂ j - (θ j)⁻¹.toReal))) *
          eMixedSeqNorm θ (Set.indicator (Λ : Set _) fun _ ↦ 1)) := by rw [hLHS_eq, mul_assoc]
    _ ≤ ENNReal.ofReal W_pt *
          eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ₂ j))
            (Set.indicator (Λ : Set _) fun _ ↦ 1) := by gcongr
    _ = eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ₂ j))
          (fun s ↦ ENNReal.ofReal W_pt * Set.indicator (Λ : Set _) (fun _ ↦ 1) s) :=
        (eMixedSeqNorm_const_mul _ _ _).symm
    _ ≤ eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ₂ j))
          (Set.indicator (Λ : Set _) fun s ↦
            ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (s j : ℝ) * γ j) *
              ∏ j, ((s j : ℝ) + 1) ^ lam j)) := eMixedSeqNorm_mono hpt_le

/-- Existence of a family of finite hyperbolic-cross test sets witnessing the sharp mixed-norm
lower bound across all active coordinates, mixed exponents `θ` vs. `τ₂`, and arbitrary polynomial
weights `lam`. -/
theorem exists_theorem_one_lower_test_set {m : ℕ} {γ' γ : Fin (m + 1) → ℝ}
    (hγ' : ∀ j, 0 < γ' j) (hγ : ∀ j, γ' j ≤ γ j) (hmin : minRatio γ' γ = 1)
    {α : ℝ} (hα : 0 < α) {τ₂ : Fin (m + 1) → ℝ} (hτ₂ : ∀ j, 1 < τ₂ j)
    {θ : Fin (m + 1) → ℝ≥0∞} (hθ : ∀ j, 0 < θ j) (lam : Fin (m + 1) → ℝ) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n →
      ∃ Λ : Finset (Fin (m + 1) → ℕ),
        Λ.Nonempty ∧
        (∀ s ∈ Λ, ∀ j, 1 ≤ s j) ∧
        (∀ s ∈ Λ, (n : ℝ) ≤ ∑ j, (s j : ℝ) * γ' j) ∧
        eMixedSeqNorm θ (Set.indicator (Λ : Set _) fun _ ↦ 1) ≠ 0 ∧
        eMixedSeqNorm θ (Set.indicator (Λ : Set _) fun _ ↦ 1) ≠ ∞ ∧
        ENNReal.ofReal (c * (2 : ℝ) ^ (-(n : ℝ) * α) *
          ((n : ℝ) + 1) ^ setExponent (activeCoords γ' γ) (activeCoords_nonempty γ' γ)
            (fun j ↦ dualGapExponent (ENNReal.ofReal (τ₂ j)) (θ j)) lam) *
          eMixedSeqNorm θ (Set.indicator (Λ : Set _) fun _ ↦ 1) ≤
        eMixedSeqNorm (fun j ↦ ENNReal.ofReal (τ₂ j))
          (Set.indicator (Λ : Set _) fun s ↦
            ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (s j : ℝ) * γ j) *
              ∏ j, ((s j : ℝ) + 1) ^ lam j)) := by
  classical
  obtain ⟨C_big, N₀, hC_big, _, hlarge⟩ :=
    lower_test_set_large hγ' hγ hmin hα hτ₂ hθ lam
  let A := activeCoords γ' γ
  have hA := activeCoords_nonempty γ' γ
  let j₁ := A.min' hA
  let s_sm : ℕ → Fin (m + 1) → ℕ :=
    fun n j ↦ if j = j₁ then ⌈(n : ℝ) / γ' j₁⌉₊ + 1 else 1
  let c_sm : ℕ → ℝ := fun n ↦
    ((2 : ℝ) ^ (-α * ∑ j, (s_sm n j : ℝ) * γ j) * ∏ j, ((s_sm n j : ℝ) + 1) ^ lam j) /
      ((2 : ℝ) ^ (-(n : ℝ) * α) *
        ((n : ℝ) + 1) ^ setExponent A hA
          (fun j ↦ dualGapExponent (ENNReal.ofReal (τ₂ j)) (θ j)) lam)
  have hc_sm_pos : ∀ n : ℕ, 0 < c_sm n := fun n ↦
    div_pos (mul_pos (by positivity) (Finset.prod_pos fun _ _ ↦ by positivity))
      (mul_pos (by positivity) (by positivity))
  let S_sm : Finset ℕ := Finset.Ico 1 N₀
  let c : ℝ := if hS : S_sm.Nonempty then min C_big (S_sm.inf' hS c_sm) else C_big
  have hc_pos : 0 < c := by
    dsimp [c]
    split_ifs with hS
    · exact lt_min hC_big ((Finset.lt_inf'_iff hS).mpr fun n _ ↦ hc_sm_pos n)
    · exact hC_big
  have hc_le_big : c ≤ C_big := by
    dsimp [c]; split_ifs with hS
    · exact min_le_left _ _
    · exact le_rfl
  refine ⟨c, hc_pos, fun n hn1 ↦ ?_⟩
  by_cases hn_big : N₀ ≤ n
  · obtain ⟨Λ, hne, hge1, hge_n, h0, htop, hineq⟩ := hlarge n hn_big
    refine ⟨Λ, hne, hge1, hge_n, h0, htop, le_trans ?_ hineq⟩
    gcongr
  · push Not at hn_big
    have hn_mem : n ∈ S_sm := Finset.mem_Ico.mpr ⟨hn1, hn_big⟩
    have hS_ne : S_sm.Nonempty := ⟨n, hn_mem⟩
    have hc_le_sm : c ≤ c_sm n := by
      have hEq : c = min C_big (S_sm.inf' hS_ne c_sm) := by
        simp only [c, hS_ne, ↓reduceDIte]
      rw [hEq]
      exact (min_le_right _ _).trans (Finset.inf'_le c_sm hn_mem)
    refine ⟨{s_sm n}, Finset.singleton_nonempty _, ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs j
      rw [Finset.mem_singleton.mp hs]; dsimp [s_sm]; split_ifs <;> omega
    · intro s hs
      rw [Finset.mem_singleton.mp hs]
      have hterm : (n : ℝ) ≤ (s_sm n j₁ : ℝ) * γ' j₁ := by
        dsimp [s_sm]; simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
        have h2 : (n : ℝ) ≤ (⌈(n : ℝ) / γ' j₁⌉₊ : ℝ) * γ' j₁ :=
          (div_le_iff₀ (hγ' j₁)).mp (Nat.le_ceil _)
        have h3 := hγ' j₁
        linarith
      exact hterm.trans (Finset.single_le_sum
        (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hγ' j).le) (Finset.mem_univ j₁))
    · simp only [Finset.coe_singleton, eMixedSeqNorm_singleton hθ]; exact one_ne_zero
    · simp only [Finset.coe_singleton, eMixedSeqNorm_singleton hθ]; exact ENNReal.one_ne_top
    · simp only [Finset.coe_singleton, eMixedSeqNorm_singleton hθ, mul_one,
        eMixedSeqNorm_singleton (fun j ↦ ENNReal.ofReal_pos.mpr (zero_lt_one.trans (hτ₂ j)))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hden_pos : 0 < (2 : ℝ) ^ (-(n : ℝ) * α) *
          ((n : ℝ) + 1) ^ setExponent A hA
            (fun j ↦ dualGapExponent (ENNReal.ofReal (τ₂ j)) (θ j)) lam :=
        mul_pos (by positivity) (by positivity)
      calc c * (2 : ℝ) ^ (-(n : ℝ) * α) *
            ((n : ℝ) + 1) ^ setExponent A hA
              (fun j ↦ dualGapExponent (ENNReal.ofReal (τ₂ j)) (θ j)) lam
          = c * ((2 : ℝ) ^ (-(n : ℝ) * α) *
              ((n : ℝ) + 1) ^ setExponent A hA
                (fun j ↦ dualGapExponent (ENNReal.ofReal (τ₂ j)) (θ j)) lam) := by ring
        _ ≤ c_sm n * ((2 : ℝ) ^ (-(n : ℝ) * α) *
              ((n : ℝ) + 1) ^ setExponent A hA
                (fun j ↦ dualGapExponent (ENNReal.ofReal (τ₂ j)) (θ j)) lam) :=
            mul_le_mul_of_nonneg_right hc_le_sm hden_pos.le
        _ = (2 : ℝ) ^ (-α * ∑ j, (s_sm n j : ℝ) * γ j) *
              ∏ j, ((s_sm n j : ℝ) + 1) ^ lam j := div_mul_cancel₀ _ hden_pos.ne'

end Papers.arxiv_2106_07188
