module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongyang Chen, Tomasz Kania, Yingbin Ruan,
   "$(1+)$-complemented, $(1+)$-isomorphic copies of $L_{1}$ in dual Banach spaces",
   arXiv:2108.03057, https://arxiv.org/abs/2108.03057, DOI:
   https://doi.org/10.1007/s00013-022-01778-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_03057.CantorPartition
public import Papers.arxiv_2108_03057.HobbyRiceBisection
public import Papers.arxiv_2108_03057.QuantitativeInvariants
public import TauCeti.Analysis.Normed.Module.Dual.LocalReflexivity

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.VectorMeasure.AddContent
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym

/-!
# Hagler–Stegall Tree Construction via Local Reflexivity and Hobby–Rice Bisection

Formalizes Hagler and Stegall's dyadic tree construction (`[HS, Lemma 3]`, used in
Chen, Kania, and Ruan, `arXiv:2108.03057`, Section 3, Step 3 and Step 5) under standard Lean
axioms:

1. **`exists_radonNikodym_density`**: Radon–Nikodym density representation for bounded linear
   functionals on `L1UnitInterval`.
2. **`exists_biorthogonal_linfty_block`**: local reflexivity lifting
   (`LinearIsometry.exists_continuousLinearMap_of_doubleDual`) of biorthogonal
   $\ell_\infty^{2^n}$-blocks of distortion at most $c(1 + \delta)$.
3. **`haglerStegall_tree`, `haglerStegall_tree_eval_of_le`**: recursive construction of the dyadic
   tree $(f_{n,i})_{(n,i) \in \mathcal{F}}$ and $(x_{n,i})_{(n,i) \in \mathcal{F}}$ satisfying the
   nested-partition variant of `[HS, Lemma 3]` (exact match on all `m ≤ n` via
   `haglerStegall_tree_eval_of_le`, which suffices for Steps 3 and 5).

## Source correspondence

- `main.tex` (Section 2, lines 217–224; Section 3, lines 346–356
  and line 427).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2108_03057

/-! ### Helper lemmas for `TreeIndex.le` (from `CantorPartition`) -/

section TreeIndexHelpers

instance instDecidableTreeIndexLe (a b : TreeIndex) : Decidable (TreeIndex.le a b) :=
  decidable_of_iff
    (b.n ≤ a.n ∧ 2 ^ (a.n - b.n) * b.i.1 ≤ a.i.1 ∧
      a.i.1 ≤ 2 ^ (a.n - b.n) * (b.i.1 + 1) - 1)
    (TreeIndex.le_def a b).symm.to_iff

private lemma treeIndex_le_same_level_iff {n : ℕ} {i j : Fin (2 ^ n)} :
    TreeIndex.le ⟨n, i⟩ ⟨n, j⟩ ↔ i = j := by
  simp [TreeIndex.le_iff_eq_of_n_eq (a := ⟨n, i⟩) (b := ⟨n, j⟩) rfl]

private lemma treeIndex_le_succ_left_iff {m n : ℕ} (hmn : m ≤ n) (i : Fin (2 ^ (n + 1)))
    (j : Fin (2 ^ m)) : TreeIndex.le ⟨n + 1, i⟩ ⟨m, j⟩ ↔
      TreeIndex.le ⟨n, ⟨i.1 / 2, Nat.div_lt_of_lt_mul (by
        rw [← pow_succ']; exact i.2)⟩⟩ ⟨m, j⟩ := by
  simp only [TreeIndex.le_def]
  have hsub : n + 1 - m = (n - m) + 1 := by omega
  set d : ℕ := 2 ^ (n - m)
  have hpow1 : 2 ^ (n + 1 - m) * j.1 = 2 * (d * j.1) := by rw [hsub, pow_succ]; ring
  have hpow2 : 2 ^ (n + 1 - m) * (j.1 + 1) = 2 * (d * (j.1 + 1)) := by rw [hsub, pow_succ]; ring
  have hpos : 1 ≤ d * (j.1 + 1) := Nat.mul_pos Nat.one_le_two_pow (Nat.succ_pos _)
  rw [hpow1, hpow2]
  refine ⟨fun ⟨_, hlo, hhi⟩ ↦ ⟨hmn, by omega, by omega⟩,
    fun ⟨_, hlo, hhi⟩ ↦ ⟨by omega, by omega, by omega⟩⟩

private lemma treeIndex_le_succ_right_iff {n m : ℕ} (hnm : n + 1 ≤ m) (j : Fin (2 ^ m))
    (k : Fin (2 ^ n)) : TreeIndex.le ⟨m, j⟩ ⟨n, k⟩ ↔
      TreeIndex.le ⟨m, j⟩ ⟨n + 1, ⟨2 * k.1, by rw [pow_succ']; omega⟩⟩ ∨
        TreeIndex.le ⟨m, j⟩ ⟨n + 1, ⟨2 * k.1 + 1, by rw [pow_succ']; omega⟩⟩ := by
  simp only [TreeIndex.le_def]
  have hsub : m - n = (m - (n + 1)) + 1 := by omega
  set d : ℕ := 2 ^ (m - (n + 1))
  have hpow1 : 2 ^ (m - n) * k.1 = d * (2 * k.1) := by rw [hsub, pow_succ]; ring
  have hpow2 : 2 ^ (m - n) * (k.1 + 1) = d * (2 * k.1 + 1 + 1) := by rw [hsub, pow_succ]; ring
  have hpos : 1 ≤ d := Nat.one_le_two_pow
  have hd1 : d * (2 * k.1 + 1) = d * (2 * k.1) + d := by ring
  have hd2 : d * (2 * k.1 + 1 + 1) = d * (2 * k.1 + 1) + d := by ring
  rw [hpow1, hpow2]
  refine ⟨fun ⟨_, hlo, hhi⟩ ↦ ?_, fun h ↦ ⟨by omega, ?_, ?_⟩⟩
  · by_cases hmid : j.1 ≤ d * (2 * k.1 + 1) - 1
    · exact Or.inl ⟨hnm, hlo, hmid⟩
    · exact Or.inr ⟨hnm, by omega, hhi⟩
  · rcases h with ⟨_, hlo, _⟩ | ⟨_, hlo, _⟩ <;> omega
  · rcases h with ⟨_, _, hhi⟩ | ⟨_, _, hhi⟩ <;> omega

end TreeIndexHelpers

/-! ### Radon–Nikodym representation of functionals on `L1UnitInterval` -/

section RadonNikodymRepresentation

/-- A constant indicator function on a measurable set belongs to $L^1([0,1])$. -/
lemma memLp_indicator_const' {S : Set ℝ} (hS : MeasurableSet S) (a : ℝ) :
    MemLp (S.indicator fun _ ↦ a) 1 unitIntervalMeasure :=
  memLp_one_iff_integrable.mpr ((integrable_indicator_iff hS).mpr
    (integrableOn_const (measure_ne_top _ S)))

private noncomputable def indUnitLp {S : Set ℝ} (hS : MeasurableSet S) : L1UnitInterval :=
  (memLp_indicator_const' hS 1).toLp (S.indicator fun _ ↦ 1)

private lemma indUnitLp_of_measure_zero {S : Set ℝ} (hS : MeasurableSet S)
    (h0 : unitIntervalMeasure S = 0) : indUnitLp hS = 0 := by
  ext1; refine EventuallyEq.trans (MemLp.coeFn_toLp _) ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 1 unitIntervalMeasure).symm
  rw [EventuallyEq, ae_iff]; refine measure_mono_null (fun t ht ↦ ?_) h0
  by_contra htS; simp [htS] at ht

private lemma indUnitLp_union {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hdisj : Disjoint S T) : indUnitLp (hS.union hT) = indUnitLp hS + indUnitLp hT := by
  ext1; refine EventuallyEq.trans (MemLp.coeFn_toLp _) ?_
  filter_upwards [Lp.coeFn_add (indUnitLp hS) (indUnitLp hT),
    MemLp.coeFn_toLp (memLp_indicator_const' hS 1),
    MemLp.coeFn_toLp (memLp_indicator_const' hT 1)] with t ht1 ht2 ht3
  dsimp [indUnitLp] at ht1 ⊢; rw [ht1, ht2, ht3, indicator_union_of_disjoint hdisj]

/-- **Radon–Nikodym representation of bounded linear functionals on `L1UnitInterval`**:
for every `Λ : L1UnitInterval →L[ℝ] ℝ`, there exists `ψ : ℝ → ℝ` with
`Integrable ψ unitIntervalMeasure` such that for every measurable set `S : Set ℝ` and every
scalar `a : ℝ`, evaluating `Λ` on the `L1UnitInterval` class of `S.indicator (fun _ ↦ a)` equals
`a * ∫ t in S, ψ t ∂unitIntervalMeasure`. -/
theorem exists_radonNikodym_density (Λ : L1UnitInterval →L[ℝ] ℝ) :
    ∃ ψ : ℝ → ℝ, Integrable ψ unitIntervalMeasure ∧
      ∀ {S : Set ℝ} (hS : MeasurableSet S) (a : ℝ),
        Λ ((memLp_indicator_const' hS a).toLp (S.indicator fun _ ↦ a)) =
          a * ∫ t in S, ψ t ∂unitIntervalMeasure := by
  classical
  let m : Set ℝ → ℝ := fun S ↦ if hS : MeasurableSet S then Λ (indUnitLp hS) else 0
  let μ' : Measure ℝ := (‖Λ‖₊ : ℝ≥0∞) • unitIntervalMeasure
  have : IsFiniteMeasure μ' := ⟨by simp [μ']⟩
  have hm_le : ∀ S : Set ℝ, ‖m S‖ₑ ≤ μ' S := by
    intro S; dsimp [m]; split_ifs with hS
    · have hnorm_ind : ‖indUnitLp hS‖ = (unitIntervalMeasure S).toReal := by
        rw [indUnitLp, Lp.norm_def, eLpNorm_congr_ae (memLp_indicator_const' hS 1).coeFn_toLp,
          eLpNorm_one_eq_lintegral_eNorm (memLp_indicator_const' hS 1).aestronglyMeasurable]
        have hfun : (fun t ↦ ‖(S.indicator (fun _ ↦ (1 : ℝ))) t‖ₑ) = S.indicator 1 := by
          ext t; by_cases ht : t ∈ S <;> simp [ht]
        rw [hfun, lintegral_indicator_one hS]
      have hle : ‖Λ (indUnitLp hS)‖ ≤ ‖Λ‖ * (unitIntervalMeasure S).toReal := by
        simpa [hnorm_ind] using Λ.le_opNorm (indUnitLp hS)
      rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]
      calc ENNReal.ofReal ‖Λ (indUnitLp hS)‖
          ≤ ENNReal.ofReal (‖Λ‖ * (unitIntervalMeasure S).toReal) := ENNReal.ofReal_le_ofReal hle
        _ = ENNReal.ofReal ‖Λ‖ * ENNReal.ofReal (unitIntervalMeasure S).toReal :=
            ENNReal.ofReal_mul (norm_nonneg Λ)
        _ = μ' S := by
            dsimp [μ']; rw [ENNReal.ofReal_toReal (measure_ne_top unitIntervalMeasure S),
              ofReal_norm]; rfl
    · simp
  let s : SignedMeasure ℝ := VectorMeasure.of_additive_of_le_measure m hm_le
    (fun S T hS hT hdisj ↦ by
      simp only [m, hS, hT, hS.union hT, ↓reduceDIte, indUnitLp_union hS hT hdisj, map_add])
    (fun S hS ↦ dite_eq_right_iff.mpr fun h ↦ absurd h hS)
  have hs_ac : s ≪ᵥ unitIntervalMeasure.toENNRealVectorMeasure := by
    rw [VectorMeasure.AbsolutelyContinuous]; intro S hS0
    suffices h : m S = 0 from h
    dsimp [m]; split_ifs with hS
    · have hm0 : unitIntervalMeasure S = 0 := by
        simpa [Measure.toENNRealVectorMeasure_apply_measurable hS] using hS0
      rw [indUnitLp_of_measure_zero hS hm0, map_zero]
    · rfl
  let ψ : ℝ → ℝ := s.rnDeriv unitIntervalMeasure
  refine ⟨ψ, SignedMeasure.integrable_rnDeriv s unitIntervalMeasure, fun {S} hS a ↦ ?_⟩
  have hwd : unitIntervalMeasure.withDensityᵥ ψ = s :=
    SignedMeasure.withDensityᵥ_rnDeriv_eq s unitIntervalMeasure hs_ac
  have hs_eval : s S = ∫ t in S, ψ t ∂unitIntervalMeasure := by
    rw [← hwd, withDensityᵥ_apply (SignedMeasure.integrable_rnDeriv s unitIntervalMeasure) hS]
  have hlp_smul :
      (memLp_indicator_const' hS a).toLp (S.indicator fun _ ↦ a) = a • indUnitLp hS := by
    ext1; refine EventuallyEq.trans (MemLp.coeFn_toLp _) ?_
    filter_upwards [Lp.coeFn_smul a (indUnitLp hS),
      MemLp.coeFn_toLp (memLp_indicator_const' hS 1)] with t ht1 ht2
    dsimp [indUnitLp] at ht1 ⊢; rw [ht1, ht2, indicator, indicator]; split_ifs <;> ring
  rw [hlp_smul, map_smul, smul_eq_mul, ← hs_eval]
  exact congrArg (a * ·) (dite_eq_left_iff.mpr fun h ↦ absurd hS h).symm

end RadonNikodymRepresentation

/-! ### Local reflexivity lifting for biorthogonal $\ell_\infty^{2^n}$-blocks -/

section LocalReflexivityBlock

/-- Given `A : L1UnitInterval →L[ℝ] StrongDual ℝ X` and `B : StrongDual ℝ X →L[ℝ] L1UnitInterval`
with `B.comp A = id`, `‖A‖ = 1`, `‖B‖ < c`, `δ > 0`, and `2 ^ n` pairwise disjoint
measurable sets `E : Fin (2 ^ n) → Set ℝ` of measure `2⁻¹ ^ n`, there exist vectors
`x : Fin (2 ^ n) → X` biorthogonal to `A (fLp i)` (`f i = 2 ^ n • (E i).indicator 1`) and
spanning an $\ell_\infty^{2^n}$-block of distortion at most `c * (1 + δ)`. -/
theorem exists_biorthogonal_linfty_block {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : L1UnitInterval →L[ℝ] StrongDual ℝ X)
    (B : StrongDual ℝ X →L[ℝ] L1UnitInterval)
    (hBA : B.comp A = ContinuousLinearMap.id ℝ L1UnitInterval)
    (hA_norm : ‖A‖ = 1) {c : ℝ} (hB_norm : ‖B‖ < c)
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (E : Fin (2 ^ n) → Set ℝ)
    (hE_meas : ∀ i, MeasurableSet (E i)) (hE_disj : Pairwise (Disjoint on E))
    (hE_val : ∀ i, unitIntervalMeasure (E i) = (2⁻¹ : ℝ≥0∞) ^ n) :
    let f : Fin (2 ^ n) → ℝ → ℝ := fun i ↦ (2 : ℝ) ^ n • (E i).indicator 1
    let hf_mem : ∀ i, MemLp (f i) 1 unitIntervalMeasure := fun i ↦
      (show f i = (E i).indicator fun _ ↦ (2 : ℝ) ^ n by
        ext t; dsimp [f]; rw [Pi.smul_apply, smul_eq_mul]
        by_cases ht : t ∈ E i <;> simp [ht]) ▸
      memLp_indicator_const' (hE_meas i) ((2 : ℝ) ^ n)
    ∃ x : Fin (2 ^ n) → X,
      (∀ i j : Fin (2 ^ n), A ((hf_mem i).toLp (f i)) (x j) = if i = j then 1 else 0) ∧
      (∀ t : Fin (2 ^ n) → ℝ,
        ((Finset.univ.sup fun i ↦ ‖t i‖₊ : ℝ≥0) : ℝ) ≤ ‖∑ i : Fin (2 ^ n), t i • x i‖ ∧
        ‖∑ i : Fin (2 ^ n), t i • x i‖ ≤
          c * (1 + δ) * ((Finset.univ.sup fun i ↦ ‖t i‖₊ : ℝ≥0) : ℝ)) := by
  intro f hf_mem
  let fLp : Fin (2 ^ n) → L1UnitInterval := fun i ↦ (hf_mem i).toLp (f i)
  let φ : Fin (2 ^ n) → StrongDual ℝ X := fun i ↦ A (fLp i)
  have hfLp_norm : ∀ i : Fin (2 ^ n), ‖fLp i‖ = 1 := fun i ↦ by
    dsimp [fLp]; rw [Lp.norm_def, eLpNorm_congr_ae (hf_mem i).coeFn_toLp,
      eLpNorm_one_eq_lintegral_eNorm (hf_mem i).aestronglyMeasurable]
    have hfun : (fun t ↦ ‖f i t‖ₑ) = (E i).indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ n)) := by
      ext t; by_cases ht : t ∈ E i <;> simp [f, ht, Real.eNorm_eq_ofReal_abs]
    rw [hfun, lintegral_indicator_const (hE_meas i), hE_val i,
      ENNReal.ofReal_pow (zero_le_two : (0 : ℝ) ≤ 2) n, ENNReal.ofReal_ofNat, ← mul_pow,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, ENNReal.toReal_one]
  have hφ_norm : ∀ i : Fin (2 ^ n), ‖φ i‖ ≤ 1 := fun i ↦
    (A.le_opNorm (fLp i)).trans_eq (by rw [hA_norm, hfLp_norm i, mul_one])
  let W := PiLp ⊤ (fun _ : Fin (2 ^ n) ↦ ℝ)
  have hι_eval_bound : ∀ (w : W) (ψ : StrongDual ℝ X),
      ‖∑ i : Fin (2 ^ n), w.ofLp i * ∫ t in E i, (B ψ : ℝ → ℝ) t ∂unitIntervalMeasure‖ ≤
        (‖B‖ * ‖w‖) * ‖ψ‖ := by
    intro w ψ
    have hB_int : Integrable (B ψ) unitIntervalMeasure := (Lp.memLp (B ψ)).integrable le_rfl
    have hw_coord : ∀ i : Fin (2 ^ n), |w.ofLp i| ≤ ‖w‖ := fun i ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
    have hint_union :
        (∑ i : Fin (2 ^ n), ∫ t in E i, ‖(B ψ : ℝ → ℝ) t‖ ∂unitIntervalMeasure) =
          ∫ t in ⋃ i : Fin (2 ^ n), E i, ‖(B ψ : ℝ → ℝ) t‖ ∂unitIntervalMeasure := by
      simpa using (integral_biUnion_finset Finset.univ (fun i _ ↦ hE_meas i)
        (fun i _ j _ hij ↦ hE_disj hij)
        (fun _ _ ↦ ((Lp.memLp (B ψ)).integrable le_rfl).norm.integrableOn)).symm
    have hnormB : ‖B ψ‖ = ∫ t, ‖(B ψ : ℝ → ℝ) t‖ ∂unitIntervalMeasure := by
      rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.memLp (B ψ)).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hB_int,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
    rw [Real.norm_eq_abs]
    calc |∑ i : Fin (2 ^ n), w.ofLp i * ∫ t in E i, (B ψ : ℝ → ℝ) t ∂unitIntervalMeasure|
        ≤ ∑ i : Fin (2 ^ n), |w.ofLp i * ∫ t in E i, (B ψ : ℝ → ℝ) t ∂unitIntervalMeasure| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (2 ^ n), ‖w‖ * ∫ t in E i, ‖(B ψ : ℝ → ℝ) t‖ ∂unitIntervalMeasure := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]; refine mul_le_mul (hw_coord i) ?_ (abs_nonneg _) (norm_nonneg w)
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ = ‖w‖ * ∫ t in ⋃ i : Fin (2 ^ n), E i, ‖(B ψ : ℝ → ℝ) t‖ ∂unitIntervalMeasure := by
          rw [← Finset.mul_sum, hint_union]
      _ ≤ ‖w‖ * ∫ t, ‖(B ψ : ℝ → ℝ) t‖ ∂unitIntervalMeasure := mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hB_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _))
          (norm_nonneg w)
      _ ≤ (‖B‖ * ‖w‖) * ‖ψ‖ := by
          rw [← hnormB]; calc ‖w‖ * ‖B ψ‖ ≤ ‖w‖ * (‖B‖ * ‖ψ‖) :=
                mul_le_mul_of_nonneg_left (B.le_opNorm ψ) (norm_nonneg w)
            _ = (‖B‖ * ‖w‖) * ‖ψ‖ := by ring
  let ι₀_fun : W → StrongDual ℝ (StrongDual ℝ X) := fun w ↦ LinearMap.mkContinuous
    { toFun := fun ψ ↦
        ∑ i : Fin (2 ^ n), w.ofLp i * ∫ t in E i, (B ψ : ℝ → ℝ) t ∂unitIntervalMeasure
      map_add' := fun ψ₁ ψ₂ ↦ by
        have hae : (B (ψ₁ + ψ₂) : ℝ → ℝ) =ᵐ[unitIntervalMeasure]
            (B ψ₁ : ℝ → ℝ) + (B ψ₂ : ℝ → ℝ) := by rw [map_add]; exact Lp.coeFn_add _ _
        simp_rw [← Finset.sum_add_distrib, ← mul_add]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1; rw [← integral_add ((Lp.memLp (B ψ₁)).integrable le_rfl).integrableOn
          ((Lp.memLp (B ψ₂)).integrable le_rfl).integrableOn]
        exact integral_congr_ae (ae_restrict_of_ae hae)
      map_smul' := fun r ψ ↦ by
        have hae : (B (r • ψ) : ℝ → ℝ) =ᵐ[unitIntervalMeasure] r • (B ψ : ℝ → ℝ) := by
          rw [map_smul]; exact Lp.coeFn_smul r (B ψ)
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_congr_ae (ae_restrict_of_ae hae)]
        simp only [Pi.smul_apply, smul_eq_mul]; rw [integral_const_mul]; ring }
    (‖B‖ * ‖w‖) (hι_eval_bound w)
  let ι₀ : W →L[ℝ] StrongDual ℝ (StrongDual ℝ X) := LinearMap.mkContinuous
    { toFun := ι₀_fun
      map_add' := fun w₁ w₂ ↦ by
        ext ψ; simp only [LinearMap.coe_mk, AddHom.coe_mk, ι₀_fun, LinearMap.mkContinuous_apply,
          add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; change (w₁.ofLp i + w₂.ofLp i) * _ = _; ring
      map_smul' := fun r w ↦ by
        ext ψ; simp only [LinearMap.coe_mk, AddHom.coe_mk, ι₀_fun, LinearMap.mkContinuous_apply,
          RingHom.id_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; change (r * w.ofLp i) * _ = _; ring }
    ‖B‖ fun w ↦ LinearMap.mkContinuous_norm_le _
      (mul_nonneg (norm_nonneg B) (norm_nonneg w)) (hι_eval_bound w)
  have hι₀_norm : ∀ w : W, ‖ι₀ w‖ ≤ ‖B‖ * ‖w‖ := fun w ↦
    LinearMap.mkContinuous_norm_le _ (mul_nonneg (norm_nonneg B) (norm_nonneg w)) (hι_eval_bound w)
  have hι₀_eval : ∀ (w : W) (j : Fin (2 ^ n)), ι₀ w (φ j) = w.ofLp j := fun w j ↦ by
    change ∑ i : Fin (2 ^ n), w.ofLp i * ∫ t in E i, (B (φ j) : ℝ → ℝ) t ∂unitIntervalMeasure =
      w.ofLp j
    have hBA_j : B (φ j) = fLp j := by
      simpa [φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        DFunLike.congr_fun hBA (fLp j)
    have hae : (B (φ j) : ℝ → ℝ) =ᵐ[unitIntervalMeasure] f j := hBA_j ▸ MemLp.coeFn_toLp (hf_mem j)
    have hint_ij : ∀ i : Fin (2 ^ n),
        (∫ t in E i, (B (φ j) : ℝ → ℝ) t ∂unitIntervalMeasure) = if i = j then 1 else 0 := by
      intro i; rw [integral_congr_ae (ae_restrict_of_ae hae)]
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
        have heq_on : EqOn (f i) (fun _ ↦ (2 : ℝ) ^ n) (E i) := fun t ht ↦ by simp [f, ht]
        rw [setIntegral_congr_fun (hE_meas i) heq_on, setIntegral_const, smul_eq_mul,
          Measure.real, hE_val i, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
          inv_pow, inv_mul_cancel₀ (by positivity)]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)]
        have heq_on : EqOn (f j) 0 (E i) := fun t ht ↦ by
          have hnot : t ∉ E j := Set.disjoint_left.mp (hE_disj hij) ht; simp [f, hnot]
        rw [setIntegral_congr_fun (hE_meas i) heq_on]; simp
    simp_rw [hint_ij]; simp
  have hV_fd : FiniteDimensional ℝ (LinearMap.range ι₀.toLinearMap) := inferInstance
  have hG_fd : FiniteDimensional ℝ (Submodule.span ℝ (Set.range φ)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range φ)
  obtain ⟨T, hT_norm, hT_pair, _⟩ :=
    (LinearMap.range ι₀.toLinearMap).subtypeₗᵢ.exists_continuousLinearMap_of_doubleDual
      (Submodule.span ℝ (Set.range φ)) hδ
  let x : Fin (2 ^ n) → X := fun j ↦ T ⟨ι₀ (PiLp.single ⊤ j 1), ⟨PiLp.single ⊤ j 1, rfl⟩⟩
  have hbiorth : ∀ i j : Fin (2 ^ n), φ i (x j) = if i = j then 1 else 0 := fun i j ↦ by
    have hp := hT_pair ⟨ι₀ (PiLp.single ⊤ j 1), ⟨PiLp.single ⊤ j 1, rfl⟩⟩ (φ i)
      (Submodule.subset_span ⟨i, rfl⟩)
    change φ i (x j) = ι₀ (PiLp.single ⊤ j 1) (φ i) at hp; rw [hp, hι₀_eval]
    by_cases hij : i = j <;> simp [hij]
  refine ⟨x, hbiorth, fun t ↦ ⟨?_, ?_⟩⟩
  · rw [← coe_nnNorm (∑ i : Fin (2 ^ n), t i • x i), NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_; rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    have heval : φ i (∑ j : Fin (2 ^ n), t j • x j) = t i := by
      rw [map_sum]; simp_rw [map_smul, smul_eq_mul, hbiorth]; simp
    calc ‖t i‖ = ‖φ i (∑ j : Fin (2 ^ n), t j • x j)‖ := by rw [heval]
      _ ≤ ‖φ i‖ * ‖∑ j : Fin (2 ^ n), t j • x j‖ := (φ i).le_opNorm _
      _ ≤ 1 * ‖∑ j : Fin (2 ^ n), t j • x j‖ :=
          mul_le_mul_of_nonneg_right (hφ_norm i) (norm_nonneg _)
      _ = ‖∑ j : Fin (2 ^ n), t j • x j‖ := one_mul _
  · let w : W := WithLp.toLp ⊤ t
    have hw_sum : w = ∑ j : Fin (2 ^ n), t j • PiLp.single ⊤ j 1 := by
      ext i; simp only [w, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, PiLp.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [Ne.symm hbi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hx_sum : (∑ j : Fin (2 ^ n), t j • x j) = T ⟨ι₀ w, ⟨w, rfl⟩⟩ := by
      have hv : (⟨ι₀ w, ⟨w, rfl⟩⟩ : LinearMap.range ι₀.toLinearMap) =
          ∑ j : Fin (2 ^ n), t j •
            (⟨ι₀ (PiLp.single ⊤ j 1), ⟨PiLp.single ⊤ j 1, rfl⟩⟩ :
              LinearMap.range ι₀.toLinearMap) := by
        ext1; simp only [Submodule.coe_sum, Submodule.coe_smul, hw_sum, map_sum, map_smul]
      rw [hv, map_sum]; simp only [map_smul, x]
    have hw_norm : ‖w‖ = ((Finset.univ.sup fun i ↦ ‖t i‖₊ : ℝ≥0) : ℝ) := by
      rw [PiLp.norm_toLp, Pi.norm_def]
    calc ‖∑ j : Fin (2 ^ n), t j • x j‖ = ‖T ⟨ι₀ w, ⟨w, rfl⟩⟩‖ := by rw [hx_sum]
      _ ≤ (1 + δ) * ‖(⟨ι₀ w, ⟨w, rfl⟩⟩ : LinearMap.range ι₀.toLinearMap)‖ := (hT_norm _).2
      _ = (1 + δ) * ‖ι₀ w‖ := rfl
      _ ≤ (1 + δ) * (‖B‖ * ‖w‖) := mul_le_mul_of_nonneg_left (hι₀_norm w) (by linarith)
      _ ≤ (1 + δ) * (c * ‖w‖) := by gcongr
      _ = c * (1 + δ) * ((Finset.univ.sup fun i ↦ ‖t i‖₊ : ℝ≥0) : ℝ) := by rw [hw_norm]; ring

end LocalReflexivityBlock

/-! ### Hagler–Stegall Tree Theorem (`[HS, Lemma 3]`) -/

section HaglerStegallMain

private def baseLevel {α : ℕ → Type*} (x0 : α 0) : ∀ {m}, m ≤ 0 → α m := fun hm ↦
  (Nat.le_zero.mp hm).symm ▸ x0

private def extendLevel {α : ℕ → Type*} {N : ℕ} (prev : ∀ m ≤ N, α m) (next : α (N + 1)) :
    ∀ m ≤ N + 1, α m := fun m hm ↦
  if h : m ≤ N then prev m h else (by omega : m = N + 1) ▸ next

private lemma extendLevel_of_le {α : ℕ → Type*} {N : ℕ} (prev : ∀ m ≤ N, α m) (next : α (N + 1))
    {m : ℕ} (hm : m ≤ N) : extendLevel prev next m (Nat.le_succ_of_le hm) = prev m hm := by
  dsimp [extendLevel]; split_ifs; rfl

private lemma extendLevel_top {α : ℕ → Type*} {N : ℕ} (prev : ∀ m ≤ N, α m) (next : α (N + 1)) :
    extendLevel prev next (N + 1) le_rfl = next := by
  dsimp [extendLevel]; split_ifs with h
  · omega
  · rfl

private noncomputable def dyadicStepFun (n : ℕ) (S : Set ℝ) : ℝ → ℝ :=
  S.indicator fun _ ↦ (2 : ℝ) ^ n

private lemma dyadicStepFun_memLp (n : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    MemLp (dyadicStepFun n S) 1 unitIntervalMeasure := memLp_indicator_const' hS ((2 : ℝ) ^ n)

private noncomputable def dyadicStepLp (n : ℕ) {S : Set ℝ} (hS : MeasurableSet S) :
    L1UnitInterval :=
  (dyadicStepFun_memLp n hS).toLp (dyadicStepFun n S)

private lemma dyadicStepLp_congr (n : ℕ) {S T : Set ℝ} (hST : S = T) (hS : MeasurableSet S)
    (hT : MeasurableSet T) : dyadicStepLp n hS = dyadicStepLp n hT := by subst hST; rfl

private lemma dyadicStepLp_norm_one (n : ℕ) {S : Set ℝ} (hS : MeasurableSet S)
    (hval : unitIntervalMeasure S = (2⁻¹ : ℝ≥0∞) ^ n) : ‖dyadicStepLp n hS‖ = 1 := by
  rw [dyadicStepLp, Lp.norm_def, eLpNorm_congr_ae (dyadicStepFun_memLp n hS).coeFn_toLp,
    eLpNorm_one_eq_lintegral_eNorm (dyadicStepFun_memLp n hS).aestronglyMeasurable]
  have hfun : (fun t ↦ ‖dyadicStepFun n S t‖ₑ) =
      S.indicator (fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ n)) := by
    ext t; by_cases ht : t ∈ S <;> simp [dyadicStepFun, ht, Real.eNorm_eq_ofReal_abs]
  rw [hfun, lintegral_indicator_const hS, hval,
    ENNReal.ofReal_pow (zero_le_two : (0 : ℝ) ≤ 2) n, ENNReal.ofReal_ofNat, ← mul_pow,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, ENNReal.toReal_one]

private lemma dyadicStepLp_split (n : ℕ) {S S₀ S₁ : Set ℝ}
    (hS : MeasurableSet S) (hS₀ : MeasurableSet S₀) (hS₁ : MeasurableSet S₁)
    (hdisj : Disjoint S₀ S₁) (hunion : S₀ ∪ S₁ = S) :
    dyadicStepLp n hS = (1 / 2 : ℝ) • (dyadicStepLp (n + 1) hS₀ + dyadicStepLp (n + 1) hS₁) := by
  ext1; refine EventuallyEq.trans (MemLp.coeFn_toLp _) ?_
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (dyadicStepLp (n + 1) hS₀ + dyadicStepLp (n + 1) hS₁),
    Lp.coeFn_add (dyadicStepLp (n + 1) hS₀) (dyadicStepLp (n + 1) hS₁),
    MemLp.coeFn_toLp (dyadicStepFun_memLp (n + 1) hS₀),
    MemLp.coeFn_toLp (dyadicStepFun_memLp (n + 1) hS₁)] with t ht1 ht2 ht3 ht4
  dsimp [dyadicStepLp] at ht1 ht2 ⊢; rw [ht1, ht2, ht3, ht4]
  simp only [dyadicStepFun, ← hunion]
  by_cases ht₀ : t ∈ S₀
  · have ht₁ : t ∉ S₁ := Set.disjoint_left.mp hdisj ht₀; simp [ht₀, ht₁, pow_succ]; ring
  · by_cases ht₁ : t ∈ S₁
    · simp [ht₀, ht₁, pow_succ]; ring
    · simp [ht₀, ht₁]

private structure PartialTree {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : L1UnitInterval →L[ℝ] StrongDual ℝ X) (c : ℝ) (ε : ℕ → ℝ) (N : ℕ) where
  E : ∀ m ≤ N, Fin (2 ^ m) → Set ℝ
  hE_meas : ∀ m (hm : m ≤ N) i, MeasurableSet (E m hm i)
  hE_sub : ∀ m (hm : m ≤ N) i, E m hm i ⊆ unitInterval
  hE_disj : ∀ m (hm : m ≤ N), Pairwise (Disjoint on E m hm)
  hE_val : ∀ m (hm : m ≤ N) i, unitIntervalMeasure (E m hm i) = (2⁻¹ : ℝ≥0∞) ^ m
  hE_split : ∀ m (hm : m + 1 ≤ N) (i : Fin (2 ^ m)),
    E (m + 1) hm ⟨2 * i.1, by rw [pow_succ']; omega⟩ ∪
      E (m + 1) hm ⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩ = E m (Nat.le_of_succ_le hm) i
  x : ∀ m ≤ N, Fin (2 ^ m) → X
  hx_eval_le : ∀ n (hn : n ≤ N) (i : Fin (2 ^ n)) m (hm : m ≤ n) (j : Fin (2 ^ m)),
    A (dyadicStepLp n (hE_meas n hn i)) (x m (hm.trans hn) j) =
      if TreeIndex.le ⟨n, i⟩ ⟨m, j⟩ then 1 else 0
  hx_sup_le : ∀ n (hn : n ≤ N) (t : Fin (2 ^ n) → ℝ),
    ((Finset.univ.sup fun i ↦ ‖t i‖₊ : ℝ≥0) : ℝ) ≤ ‖∑ i : Fin (2 ^ n), t i • x n hn i‖
  hx_le_sup : ∀ n (hn : n ≤ N) (t : Fin (2 ^ n) → ℝ),
    ‖∑ i : Fin (2 ^ n), t i • x n hn i‖ ≤
      c * (1 + ε n) * ((Finset.univ.sup fun i ↦ ‖t i‖₊ : ℝ≥0) : ℝ)

private noncomputable def buildPartialTree {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : L1UnitInterval →L[ℝ] StrongDual ℝ X)
    (B : StrongDual ℝ X →L[ℝ] L1UnitInterval)
    (hBA : B.comp A = ContinuousLinearMap.id ℝ L1UnitInterval)
    (hA_norm : ‖A‖ = 1) {c : ℝ} (hB_norm : ‖B‖ < c)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (N : ℕ) : PartialTree A c ε N :=
  Nat.rec (motive := PartialTree A c ε)
    (by
      let E0 : Fin (2 ^ 0) → Set ℝ := fun _ ↦ unitInterval
      have hE0_meas : ∀ i, MeasurableSet (E0 i) := fun _ ↦ measurableSet_Icc
      have hE0_sub : ∀ i, E0 i ⊆ unitInterval := fun _ ↦ Subset.rfl
      have hE0_disj : Pairwise (Disjoint on E0) := fun i j hij ↦
        False.elim (hij (Fin.ext (by have := i.2; have := j.2; omega)))
      have hE0_val : ∀ i, unitIntervalMeasure (E0 i) = (2⁻¹ : ℝ≥0∞) ^ 0 := fun _ ↦ by
        dsimp [E0]; rw [pow_zero, unitIntervalMeasure_def, Measure.restrict_apply_self,
          show (unitInterval : Set ℝ) = Icc 0 1 from rfl, Real.volume_Icc]; norm_num
      let hblk := exists_biorthogonal_linfty_block A B hBA hA_norm hB_norm (hε 0) 0 E0
        hE0_meas hE0_disj hE0_val
      let x0 : Fin (2 ^ 0) → X := Classical.choose hblk
      have hx0 := Classical.choose_spec hblk
      exact {
        E := @baseLevel (fun m ↦ Fin (2 ^ m) → Set ℝ) E0
        hE_meas := fun m hm ↦ by obtain rfl := Nat.le_zero.mp hm; exact hE0_meas
        hE_sub := fun m hm ↦ by obtain rfl := Nat.le_zero.mp hm; exact hE0_sub
        hE_disj := fun m hm ↦ by obtain rfl := Nat.le_zero.mp hm; exact hE0_disj
        hE_val := fun m hm ↦ by obtain rfl := Nat.le_zero.mp hm; exact hE0_val
        hE_split := fun _ hm _ ↦ by dsimp at hm; omega
        x := @baseLevel (fun m ↦ Fin (2 ^ m) → X) x0
        hx_eval_le := fun n hn i m hm j ↦ by
          obtain rfl := Nat.le_zero.mp hn; obtain rfl := Nat.le_zero.mp hm
          have hij : i = j := Fin.ext (by have := i.2; have := j.2; omega)
          subst hij
          have heq0 : dyadicStepLp 0 (hE0_meas i) =
              (memLp_indicator_const' (hE0_meas i) 1).toLp ((E0 i).indicator 1) := by
            ext1; refine EventuallyEq.trans (MemLp.coeFn_toLp _)
              (EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm)
            exact Eventually.of_forall fun t ↦ by
              dsimp [dyadicStepFun]; by_cases ht : t ∈ E0 i <;> simp [ht]
          simpa [baseLevel, TreeIndex.le_refl, heq0] using hx0.1 i i
        hx_sup_le := fun n hn t ↦ by obtain rfl := Nat.le_zero.mp hn; exact (hx0.2 t).1
        hx_le_sup := fun n hn t ↦ by obtain rfl := Nat.le_zero.mp hn; exact (hx0.2 t).2 })
    (fun N prev ↦ by
      let Idx := Σ m : Fin (N + 1), Fin (2 ^ m.1)
      let k : ℕ := Fintype.card Idx
      let eIdx : Idx ≃ Fin k := Fintype.equivFin Idx
      let Λ_idx : Idx → (L1UnitInterval →L[ℝ] ℝ) := fun p ↦
        (ContinuousLinearMap.apply ℝ ℝ (prev.x p.1.1 (Nat.le_of_lt_succ p.1.2) p.2)).comp A
      let ψ : Fin k → ℝ → ℝ := fun r ↦
        Classical.choose (exists_radonNikodym_density (Λ_idx (eIdx.symm r)))
      have hψ : ∀ r : Fin k, Integrable (ψ r) unitIntervalMeasure ∧
          ∀ {S : Set ℝ} (hS : MeasurableSet S) (a : ℝ),
            Λ_idx (eIdx.symm r) ((memLp_indicator_const' hS a).toLp (S.indicator fun _ ↦ a)) =
              a * ∫ t in S, ψ r t ∂unitIntervalMeasure := fun r ↦
        Classical.choose_spec (exists_radonNikodym_density (Λ_idx (eIdx.symm r)))
      let bisect (i : Fin (2 ^ N)) := hobbyRice_bisection ψ (fun r ↦ (hψ r).1)
        (prev.hE_meas N le_rfl i) (prev.hE_sub N le_rfl i)
      let E₀ : Fin (2 ^ N) → Set ℝ := fun i ↦ Classical.choose (bisect i)
      let E₁ : Fin (2 ^ N) → Set ℝ := fun i ↦ Classical.choose (Classical.choose_spec (bisect i))
      have hbisect : ∀ i : Fin (2 ^ N), MeasurableSet (E₀ i) ∧ MeasurableSet (E₁ i) ∧
          E₀ i ⊆ prev.E N le_rfl i ∧ E₁ i ⊆ prev.E N le_rfl i ∧ Disjoint (E₀ i) (E₁ i) ∧
          E₀ i ∪ E₁ i = prev.E N le_rfl i ∧
          unitIntervalMeasure (E₀ i) = (1 / 2 : ℝ≥0∞) * unitIntervalMeasure (prev.E N le_rfl i) ∧
          unitIntervalMeasure (E₁ i) = (1 / 2 : ℝ≥0∞) * unitIntervalMeasure (prev.E N le_rfl i) ∧
          ∀ r : Fin k, ∫ t in E₀ i, ψ r t ∂unitIntervalMeasure =
            ∫ t in E₁ i, ψ r t ∂unitIntervalMeasure := fun i ↦
        Classical.choose_spec (Classical.choose_spec (bisect i))
      let parentOf (l : Fin (2 ^ (N + 1))) : Fin (2 ^ N) :=
        ⟨l.1 / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact l.2)⟩
      let ENext : Fin (2 ^ (N + 1)) → Set ℝ := fun l ↦
        if l.1 % 2 = 0 then E₀ (parentOf l) else E₁ (parentOf l)
      have hENext_meas : ∀ l, MeasurableSet (ENext l) := fun l ↦ by
        dsimp [ENext]; split_ifs; exacts [(hbisect _).1, (hbisect _).2.1]
      have hENext_sub : ∀ l, ENext l ⊆ unitInterval := fun l ↦ by
        dsimp [ENext]; split_ifs
        exacts [(hbisect _).2.2.1.trans (prev.hE_sub N le_rfl _),
          (hbisect _).2.2.2.1.trans (prev.hE_sub N le_rfl _)]
      have hENext_disj : Pairwise (Disjoint on ENext) := by
        intro l₁ l₂ hne
        change Disjoint (if l₁.1 % 2 = 0 then E₀ (parentOf l₁) else E₁ (parentOf l₁))
          (if l₂.1 % 2 = 0 then E₀ (parentOf l₂) else E₁ (parentOf l₂))
        by_cases hp : parentOf l₁ = parentOf l₂
        · have hp_val : l₁.1 / 2 = l₂.1 / 2 := congrArg Fin.val hp
          have hmod_ne : (l₁.1 % 2 = 0) ↔ ¬ (l₂.1 % 2 = 0) := by
            have : l₁.1 ≠ l₂.1 := Fin.val_ne_of_ne hne; omega
          by_cases h1 : l₁.1 % 2 = 0 <;> by_cases h2 : l₂.1 % 2 = 0
          · exfalso; exact (hmod_ne.mp h1) h2
          · simp only [hp, h1, h2, ↓reduceIte]; exact (hbisect _).2.2.2.2.1
          · simp only [hp, h1, h2, ↓reduceIte]; exact (hbisect _).2.2.2.2.1.symm
          · exfalso; have := mt hmod_ne.mpr h1; push Not at this; exact h2 this
        · refine (prev.hE_disj N le_rfl hp).mono ?_ ?_ <;>
            (split_ifs; exacts [(hbisect _).2.2.1, (hbisect _).2.2.2.1])
      have hENext_val : ∀ l, unitIntervalMeasure (ENext l) = (2⁻¹ : ℝ≥0∞) ^ (N + 1) := fun l ↦ by
        dsimp [ENext]; split_ifs
        · rw [(hbisect _).2.2.2.2.2.2.1, prev.hE_val N le_rfl _, one_div, pow_succ']
        · rw [(hbisect _).2.2.2.2.2.2.2.1, prev.hE_val N le_rfl _, one_div, pow_succ']
      let hblk := exists_biorthogonal_linfty_block A B hBA hA_norm hB_norm (hε (N + 1)) (N + 1)
        ENext hENext_meas hENext_disj hENext_val
      let xNext : Fin (2 ^ (N + 1)) → X := Classical.choose hblk
      have hxNext := Classical.choose_spec hblk
      have hENext_split : ∀ i : Fin (2 ^ N), ENext ⟨2 * i.1, by rw [pow_succ']; omega⟩ ∪
          ENext ⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩ = prev.E N le_rfl i := fun i ↦ by
        have hp0 : parentOf ⟨2 * i.1, by rw [pow_succ']; omega⟩ = i :=
          Fin.ext (by dsimp [parentOf]; omega)
        have hp1 : parentOf ⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩ = i :=
          Fin.ext (by dsimp [parentOf]; omega)
        dsimp [ENext]; rw [hp0, hp1]; split_ifs <;> first | omega | exact (hbisect i).2.2.2.2.2.1
      have hA_bisect_eq : ∀ (m : ℕ) (hm : m ≤ N) (j : Fin (2 ^ m)) (l : Fin (2 ^ (N + 1))),
          A (dyadicStepLp (N + 1) (hENext_meas l)) (prev.x m hm j) =
            A (dyadicStepLp N (prev.hE_meas N le_rfl (parentOf l))) (prev.x m hm j) := by
        intro m hm j l; let p : Idx := ⟨⟨m, Nat.lt_succ_of_le hm⟩, j⟩; let r : Fin k := eIdx p
        have hΛ_apply : ∀ (n' : ℕ) {S : Set ℝ} (hS : MeasurableSet S),
            A (dyadicStepLp n' hS) (prev.x m hm j) =
              (2 : ℝ) ^ n' * ∫ t in S, ψ r t ∂unitIntervalMeasure := fun n' S hS ↦ by
          have h1 := (hψ r).2 hS ((2 : ℝ) ^ n'); rwa [eIdx.symm_apply_apply p] at h1
        rw [hΛ_apply (N + 1) (hENext_meas l), hΛ_apply N (prev.hE_meas N le_rfl (parentOf l))]
        have hint_sum : (∫ t in E₀ (parentOf l), ψ r t ∂unitIntervalMeasure) +
            (∫ t in E₁ (parentOf l), ψ r t ∂unitIntervalMeasure) =
            ∫ t in prev.E N le_rfl (parentOf l), ψ r t ∂unitIntervalMeasure := by
          rw [← setIntegral_union (hbisect (parentOf l)).2.2.2.2.1 (hbisect (parentOf l)).2.1
            ((hψ r).1.integrableOn) ((hψ r).1.integrableOn), (hbisect (parentOf l)).2.2.2.2.2.1]
        have hint_eq := (hbisect (parentOf l)).2.2.2.2.2.2.2.2 r
        have hint_half : (∫ t in ENext l, ψ r t ∂unitIntervalMeasure) =
            (1 / 2 : ℝ) * ∫ t in prev.E N le_rfl (parentOf l), ψ r t ∂unitIntervalMeasure := by
          dsimp [ENext]; split_ifs <;> linarith
        rw [hint_half, pow_succ']; ring
      have hExtE : ∀ {P : ∀ m, (Fin (2 ^ m) → Set ℝ) → Prop},
          (∀ m (hm : m ≤ N), P m (prev.E m hm)) → P (N + 1) ENext →
          ∀ m (hm : m ≤ N + 1), P m (extendLevel prev.E ENext m hm) := fun hP0 hP1 m hm ↦ by
        by_cases h : m ≤ N
        · rw [extendLevel_of_le prev.E ENext h]; exact hP0 m h
        · obtain rfl : m = N + 1 := by omega
          rw [extendLevel_top]; exact hP1
      have hExtX : ∀ {P : ∀ m, (Fin (2 ^ m) → X) → Prop},
          (∀ m (hm : m ≤ N), P m (prev.x m hm)) → P (N + 1) xNext →
          ∀ m (hm : m ≤ N + 1), P m (extendLevel prev.x xNext m hm) := fun hP0 hP1 m hm ↦ by
        by_cases h : m ≤ N
        · rw [extendLevel_of_le prev.x xNext h]; exact hP0 m h
        · obtain rfl : m = N + 1 := by omega
          rw [extendLevel_top]; exact hP1
      exact {
        E := extendLevel prev.E ENext
        hE_meas := hExtE (P := fun m E' ↦ ∀ i : Fin (2 ^ m), MeasurableSet (E' i))
          prev.hE_meas hENext_meas
        hE_sub := hExtE (P := fun m E' ↦ ∀ i : Fin (2 ^ m), E' i ⊆ unitInterval)
          prev.hE_sub hENext_sub
        hE_disj := hExtE (P := fun _ E' ↦ Pairwise (Disjoint on E')) prev.hE_disj hENext_disj
        hE_val := hExtE (P := fun m E' ↦ ∀ i : Fin (2 ^ m),
            unitIntervalMeasure (E' i) = (2⁻¹ : ℝ≥0∞) ^ m) prev.hE_val hENext_val
        hE_split := fun m hm i ↦ by
          by_cases h : m + 1 ≤ N
          · rw [extendLevel_of_le prev.E ENext h, extendLevel_of_le prev.E ENext (by omega)]
            exact prev.hE_split m h i
          · obtain rfl : m = N := by omega
            rw [extendLevel_top, extendLevel_of_le prev.E ENext (le_refl _)]; exact hENext_split i
        x := extendLevel prev.x xNext
        hx_eval_le := fun n hn i m hm j ↦ by
          by_cases hn_le : n ≤ N
          · rw [dyadicStepLp_congr n (congrFun (extendLevel_of_le prev.E ENext hn_le) i)
                _ (prev.hE_meas n hn_le i), extendLevel_of_le prev.x xNext (hm.trans hn_le)]
            exact prev.hx_eval_le n hn_le i m hm j
          · obtain rfl : n = N + 1 := by omega
            rw [dyadicStepLp_congr (N + 1) (congrFun (extendLevel_top prev.E ENext) i)
              _ (hENext_meas i)]
            by_cases hm_le : m ≤ N
            · rw [extendLevel_of_le prev.x xNext hm_le, hA_bisect_eq m hm_le j i,
                prev.hx_eval_le N le_rfl _ m hm_le j]
              simp only [treeIndex_le_succ_left_iff hm_le i j]; rfl
            · obtain rfl : m = N + 1 := by omega
              rw [extendLevel_top]; simp only [treeIndex_le_same_level_iff]
              have heqN : dyadicStepLp (N + 1) (hENext_meas i) =
                  (((show (2 : ℝ) ^ (N + 1) • (ENext i).indicator 1 =
                        (ENext i).indicator fun _ ↦ (2 : ℝ) ^ (N + 1) by
                      ext t; rw [Pi.smul_apply, smul_eq_mul]
                      by_cases ht : t ∈ ENext i <;> simp [ht]) ▸
                    memLp_indicator_const' (hENext_meas i) ((2 : ℝ) ^ (N + 1))) :
                      MemLp ((2 : ℝ) ^ (N + 1) • (ENext i).indicator 1) 1 unitIntervalMeasure).toLp
                    ((2 : ℝ) ^ (N + 1) • (ENext i).indicator 1) := by
                ext1; refine EventuallyEq.trans (MemLp.coeFn_toLp _)
                  (EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm)
                exact Eventually.of_forall fun t ↦ by
                  dsimp [dyadicStepFun]; by_cases ht : t ∈ ENext i <;> simp [ht]
              rw [heqN]; exact hxNext.1 i j
        hx_sup_le := hExtX (P := fun n v ↦ ∀ t : Fin (2 ^ n) → ℝ,
            ((Finset.univ.sup fun i ↦ ‖t i‖₊ : ℝ≥0) : ℝ) ≤ ‖∑ i : Fin (2 ^ n), t i • v i‖)
          prev.hx_sup_le (fun t ↦ (hxNext.2 t).1)
        hx_le_sup := hExtX (P := fun n v ↦ ∀ t : Fin (2 ^ n) → ℝ,
            ‖∑ i : Fin (2 ^ n), t i • v i‖ ≤
              c * (1 + ε n) * ((Finset.univ.sup fun i ↦ ‖t i‖₊ : ℝ≥0) : ℝ))
          prev.hx_le_sup (fun t ↦ (hxNext.2 t).2) })
    N

private lemma partialTree_agree {α : ℕ → Type*} (F : ∀ N m, m ≤ N → α m)
    (hstep : ∀ N m (hm : m ≤ N), F (N + 1) m (Nat.le_succ_of_le hm) = F N m hm)
    (N m : ℕ) (hm : m ≤ N) : F N m hm = F m m le_rfl := by
  induction N with
  | zero => obtain rfl := Nat.le_zero.mp hm; rfl
  | succ N ih =>
    by_cases h : m ≤ N
    · exact (hstep N m h).trans (ih h)
    · obtain rfl : m = N + 1 := by omega
      rfl

/-- **Hagler–Stegall Tree Theorem (`[HS, Lemma 3]`, `main.tex:346-356`)**:
Let `X` be a real normed space, let `A : L1UnitInterval →L[ℝ] StrongDual ℝ X` and
`B : StrongDual ℝ X →L[ℝ] L1UnitInterval` satisfy `B.comp A = id`, `‖A‖ = 1`, and `‖B‖ < c`,
and let `ε : ℕ → ℝ` satisfy `∀ n, 0 < ε n`. Then there exist a family of measurable
functions `f : (n : ℕ) → Fin (2 ^ n) → ℝ → ℝ` (with
`hf_mem : ∀ n i, MemLp (f n i) 1 unitIntervalMeasure`) and a family
`x : (n : ℕ) → Fin (2 ^ n) → X` satisfying the nested-partition variant of `[HS, Lemma 3]`:
1. `0 ≤ f n i t` everywhere and `‖(hf_mem n i).toLp (f n i)‖ = 1`;
2. For each `n` and `i ≠ j`, `f n i t` and `f n j t` cannot both be non-zero at the same `t`;
3. For all `n, i, m, j`, `A ((hf_mem n i).toLp (f n i)) (x m j)` equals `1` if
   `TreeIndex.le ⟨n, i⟩ ⟨m, j⟩`, `(2 : ℝ)⁻¹ ^ (m - n)` if `TreeIndex.le ⟨m, j⟩ ⟨n, i⟩` and `n < m`,
   and `0` otherwise (matching `main.tex:350-354` on all `m ≤ n` via
   `haglerStegall_tree_eval_of_le`);
4. For all `n : ℕ` and `t : Fin (2 ^ n) → ℝ`,
   `sup_i ‖t i‖ ≤ ‖∑ i, t i • x n i‖ ≤ c * (1 + ε n) * sup_i ‖t i‖`. -/
theorem haglerStegall_tree {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : L1UnitInterval →L[ℝ] StrongDual ℝ X) (B : StrongDual ℝ X →L[ℝ] L1UnitInterval)
    (hBA : B.comp A = ContinuousLinearMap.id ℝ L1UnitInterval)
    (hA_norm : ‖A‖ = 1) {c : ℝ} (hB_norm : ‖B‖ < c)
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) :
    ∃ (f : (n : ℕ) → Fin (2 ^ n) → ℝ → ℝ)
      (hf_mem : ∀ n i, MemLp (f n i) 1 unitIntervalMeasure)
      (x : (n : ℕ) → Fin (2 ^ n) → X),
      (∀ n i t, 0 ≤ f n i t) ∧ (∀ n i, ‖(hf_mem n i).toLp (f n i)‖ = 1) ∧
      (∀ n (i j : Fin (2 ^ n)), i ≠ j → ∀ t, ¬(f n i t ≠ 0 ∧ f n j t ≠ 0)) ∧
      (∀ n (i : Fin (2 ^ n)) m (j : Fin (2 ^ m)),
        A ((hf_mem n i).toLp (f n i)) (x m j) =
          if TreeIndex.le ⟨n, i⟩ ⟨m, j⟩ then 1
          else if TreeIndex.le ⟨m, j⟩ ⟨n, i⟩ then (2 : ℝ)⁻¹ ^ (m - n) else 0) ∧
      (∀ n (t : Fin (2 ^ n) → ℝ),
        ((Finset.univ.sup fun i ↦ ‖t i‖₊ : ℝ≥0) : ℝ) ≤ ‖∑ i : Fin (2 ^ n), t i • x n i‖ ∧
        ‖∑ i : Fin (2 ^ n), t i • x n i‖ ≤
          c * (1 + ε n) * ((Finset.univ.sup fun i ↦ ‖t i‖₊ : ℝ≥0) : ℝ)) := by
  classical
  let tree := buildPartialTree A B hBA hA_norm hB_norm hε
  let E : (n : ℕ) → Fin (2 ^ n) → Set ℝ := fun n i ↦ (tree n).E n le_rfl i
  have hE_meas : ∀ n i, MeasurableSet (E n i) := fun n i ↦ (tree n).hE_meas n le_rfl i
  have hE_disj : ∀ n, Pairwise (Disjoint on E n) := fun n ↦ (tree n).hE_disj n le_rfl
  have hE_val : ∀ n i, unitIntervalMeasure (E n i) = (2⁻¹ : ℝ≥0∞) ^ n := fun n i ↦
    (tree n).hE_val n le_rfl i
  have htree_E_agree : ∀ (N m : ℕ) (hm : m ≤ N) (i : Fin (2 ^ m)),
      (tree N).E m hm i = E m i := fun N m hm i ↦
    congrFun (partialTree_agree (α := fun m' ↦ Fin (2 ^ m') → Set ℝ)
      (fun N' m' hm' ↦ (tree N').E m' hm') (fun N' m' h ↦ by
        dsimp [tree, buildPartialTree]; exact extendLevel_of_le _ _ h) N m hm) i
  have htree_x_agree : ∀ (N m : ℕ) (hm : m ≤ N) (j : Fin (2 ^ m)),
      (tree N).x m hm j = (tree m).x m le_rfl j := fun N m hm j ↦
    congrFun (partialTree_agree (α := fun m' ↦ Fin (2 ^ m') → X)
      (fun N' m' hm' ↦ (tree N').x m' hm') (fun N' m' h ↦ by
        dsimp [tree, buildPartialTree]; exact extendLevel_of_le _ _ h) N m hm) j
  have hE_split : ∀ n (i : Fin (2 ^ n)), E (n + 1) ⟨2 * i.1, by rw [pow_succ']; omega⟩ ∪
      E (n + 1) ⟨2 * i.1 + 1, by rw [pow_succ']; omega⟩ = E n i := fun n i ↦ by
    have hs := (tree (n + 1)).hE_split n le_rfl i
    rwa [htree_E_agree (n + 1) n (Nat.le_succ n) i] at hs
  let f : (n : ℕ) → Fin (2 ^ n) → ℝ → ℝ := fun n i ↦ dyadicStepFun n (E n i)
  let x : (n : ℕ) → Fin (2 ^ n) → X := fun n j ↦ (tree n).x n le_rfl j
  refine ⟨f, fun n i ↦ dyadicStepFun_memLp n (hE_meas n i), x, ?_, ?_, ?_, ?_, ?_⟩
  · intro n i t; dsimp [f, dyadicStepFun]; by_cases ht : t ∈ E n i <;> simp [ht, pow_nonneg]
  · intro n i; exact dyadicStepLp_norm_one n (hE_meas n i) (hE_val n i)
  · intro n i j hij t ⟨hti, htj⟩
    have hmem_i : t ∈ E n i := by by_contra h; simp [f, dyadicStepFun, h] at hti
    have hmem_j : t ∈ E n j := by by_contra h; simp [f, dyadicStepFun, h] at htj
    exact Set.disjoint_left.mp (hE_disj n hij) hmem_i hmem_j
  · intro n i m j
    by_cases hmn : m ≤ n
    · change A (dyadicStepLp n (hE_meas n i)) ((tree m).x m le_rfl j) = _
      rw [← htree_x_agree n m hmn j, (tree n).hx_eval_le n le_rfl i m hmn j]
      split_ifs with h1 h2
      · rfl
      · exfalso; obtain rfl : n = m := Nat.le_antisymm h2.1 hmn
        rw [treeIndex_le_same_level_iff] at h2; subst h2; exact h1 (TreeIndex.le_refl _)
      · rfl
    · push Not at hmn
      have hnot1 : ¬ TreeIndex.le ⟨n, i⟩ ⟨m, j⟩ := fun h ↦ by have h1 := h.1; dsimp at h1; omega
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot1 h)]
      let child0 {n₀ : ℕ} (k : Fin (2 ^ n₀)) : Fin (2 ^ (n₀ + 1)) :=
        ⟨2 * k.1, by rw [pow_succ']; omega⟩
      let child1 {n₀ : ℕ} (k : Fin (2 ^ n₀)) : Fin (2 ^ (n₀ + 1)) :=
        ⟨2 * k.1 + 1, by rw [pow_succ']; omega⟩
      have hstep_split : ∀ (n₀ : ℕ) (k : Fin (2 ^ n₀)) (m' : ℕ) (j' : Fin (2 ^ m')),
          A (dyadicStepLp n₀ (hE_meas n₀ k)) (x m' j') =
            (1 / 2 : ℝ) * (A (dyadicStepLp (n₀ + 1) (hE_meas (n₀ + 1) (child0 k))) (x m' j') +
              A (dyadicStepLp (n₀ + 1) (hE_meas (n₀ + 1) (child1 k))) (x m' j')) := by
        intro n₀ k m' j'
        have hdisj_k : Disjoint (E (n₀ + 1) (child0 k)) (E (n₀ + 1) (child1 k)) :=
          hE_disj (n₀ + 1) (Fin.ne_of_val_ne (by dsimp [child0, child1]; omega))
        rw [dyadicStepLp_split n₀ (hE_meas n₀ k) _ _ hdisj_k (hE_split n₀ k),
          map_smul, map_add, smul_apply, add_apply, smul_eq_mul]
      have h_ind : ∀ d : ℕ, ∀ (n₀ : ℕ) (k : Fin (2 ^ n₀)) (j' : Fin (2 ^ (n₀ + d + 1))),
          A (dyadicStepLp n₀ (hE_meas n₀ k)) (x (n₀ + d + 1) j') =
            if TreeIndex.le ⟨n₀ + d + 1, j'⟩ ⟨n₀, k⟩ then (2 : ℝ)⁻¹ ^ (d + 1) else 0 := by
        intro d; induction d with
        | zero =>
          intro n₀ k j'; rw [hstep_split]
          have hev0 : A (dyadicStepLp (n₀ + 1) (hE_meas (n₀ + 1) (child0 k))) (x (n₀ + 1) j') =
              if TreeIndex.le ⟨n₀ + 1, j'⟩ ⟨n₀ + 1, child0 k⟩ then 1 else 0 := by
            simpa only [treeIndex_le_same_level_iff, eq_comm] using
              (tree (n₀ + 1)).hx_eval_le (n₀ + 1) le_rfl (child0 k) (n₀ + 1) le_rfl j'
          have hev1 : A (dyadicStepLp (n₀ + 1) (hE_meas (n₀ + 1) (child1 k))) (x (n₀ + 1) j') =
              if TreeIndex.le ⟨n₀ + 1, j'⟩ ⟨n₀ + 1, child1 k⟩ then 1 else 0 := by
            simpa only [treeIndex_le_same_level_iff, eq_comm] using
              (tree (n₀ + 1)).hx_eval_le (n₀ + 1) le_rfl (child1 k) (n₀ + 1) le_rfl j'
          rw [hev0, hev1]
          simp only [treeIndex_le_succ_right_iff (le_refl (n₀ + 1)) j' k,
            treeIndex_le_same_level_iff]
          by_cases hj0 : j' = child0 k
          · subst hj0; have hne : child0 k ≠ child1 k :=
              Fin.ne_of_val_ne (by dsimp [child0, child1]; omega)
            dsimp [child0, child1] at hne ⊢; simp [hne]
          · by_cases hj1 : j' = child1 k
            · subst hj1; dsimp [child0, child1] at hj0 ⊢; simp [hj0]
            · dsimp [child0, child1] at hj0 hj1 ⊢; simp [hj0, hj1]
        | succ d ih =>
          intro n₀ k j'; rw [hstep_split]
          have hrec : ∀ l : Fin (2 ^ (n₀ + 1)),
              A (dyadicStepLp (n₀ + 1) (hE_meas (n₀ + 1) l)) (x (n₀ + (d + 1) + 1) j') =
                if TreeIndex.le ⟨n₀ + (d + 1) + 1, j'⟩ ⟨n₀ + 1, l⟩ then
                  (2 : ℝ)⁻¹ ^ (d + 1) else 0 := fun l ↦ by
            generalize hm' : n₀ + (d + 1) + 1 = m' at j' ⊢
            obtain rfl : m' = (n₀ + 1) + d + 1 := by omega
            exact ih (n₀ + 1) l j'
          rw [hrec (child0 k), hrec (child1 k)]
          simp only [treeIndex_le_succ_right_iff (by omega) j' k]
          by_cases hle0 : TreeIndex.le ⟨n₀ + (d + 1) + 1, j'⟩ ⟨n₀ + 1, child0 k⟩
          · have hnot_le1 : ¬ TreeIndex.le ⟨n₀ + (d + 1) + 1, j'⟩ ⟨n₀ + 1, child1 k⟩ :=
              fun hle1 ↦ by
              obtain ⟨_, hlo0, hhi0⟩ := hle0; obtain ⟨_, hlo1, hhi1⟩ := hle1
              dsimp [child0, child1] at hlo0 hhi0 hlo1 hhi1
              set D := 2 ^ (n₀ + (d + 1) + 1 - (n₀ + 1))
              have hD : D * (2 * k.1 + 1) = D * (2 * k.1) + D := by ring
              have hDpos : 1 ≤ D := Nat.one_le_two_pow; omega
            simp [child0, child1, hle0, hnot_le1, pow_succ']
          · by_cases hle1 : TreeIndex.le ⟨n₀ + (d + 1) + 1, j'⟩ ⟨n₀ + 1, child1 k⟩
            · simp [child0, child1, hle0, hle1, pow_succ']
            · simp [child0, child1, hle0, hle1]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hmn; subst hd
      have hm_sub : n + d + 1 - n = d + 1 := by omega
      rw [hm_sub]; exact h_ind d n i j
  · intro n t; exact ⟨(tree n).hx_sup_le n le_rfl t, (tree n).hx_le_sup n le_rfl t⟩

/-- Corollary of `haglerStegall_tree` for `m ≤ n`:
`A ((hf_mem n i).toLp (f n i)) (x m j) = if TreeIndex.le ⟨n, i⟩ ⟨m, j⟩ then 1 else 0`. -/
theorem haglerStegall_tree_eval_of_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : L1UnitInterval →L[ℝ] StrongDual ℝ X} {f : (n : ℕ) → Fin (2 ^ n) → ℝ → ℝ}
    {hf_mem : ∀ n i, MemLp (f n i) 1 unitIntervalMeasure} {x : (n : ℕ) → Fin (2 ^ n) → X}
    (heval : ∀ n (i : Fin (2 ^ n)) m (j : Fin (2 ^ m)),
      A ((hf_mem n i).toLp (f n i)) (x m j) =
        if TreeIndex.le ⟨n, i⟩ ⟨m, j⟩ then 1
        else if TreeIndex.le ⟨m, j⟩ ⟨n, i⟩ then (2 : ℝ)⁻¹ ^ (m - n) else 0)
    {n m : ℕ} (hmn : m ≤ n) (i : Fin (2 ^ n)) (j : Fin (2 ^ m)) :
    A ((hf_mem n i).toLp (f n i)) (x m j) = if TreeIndex.le ⟨n, i⟩ ⟨m, j⟩ then 1 else 0 := by
  rw [heval]; split_ifs with h1 h2 <;> try rfl
  exfalso; obtain rfl : n = m := Nat.le_antisymm h2.1 hmn
  rw [treeIndex_le_same_level_iff] at h2; subst h2; exact h1 (TreeIndex.le_refl _)

end HaglerStegallMain

end Papers.arxiv_2108_03057
