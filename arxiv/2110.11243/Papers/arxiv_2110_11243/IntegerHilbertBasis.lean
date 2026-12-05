module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Younus Bhat, "Characterization of
   Nonhomogeneous Wavelet Bi-frames for Reducing Subspaces of Sobolev Spaces over Local Fields
   of Prime Characteristics", arXiv:2110.11243, https://arxiv.org/abs/2110.11243. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11243.WavePacketSystem

/-!
# Complete Orthonormal Character Basis of $L^2(\mathcal{O}_K)$

This module formalizes the Pontryagin duality completeness of $\{\chi_{u(n)}|_{\mathcal{O}_K} :
n \in \mathbb{N}\}$ in $L^2(\mathcal{O}_K)$ from Section 2.1–2.2 of M. Y. Bhat,
*Characterization of Nonhomogeneous Wavelet Bi-frames for Reducing Subspaces of Sobolev Spaces
over Local Fields of Prime Characteristics* (`arXiv:2110.11243`).

## Main declarations

* `Papers.«arxiv-2110.11243».integerAddHaar`: the restricted Haar measure $\mu_K|_{\mathcal{O}_K}$.
* `Papers.«arxiv-2110.11243».integerCharL2`: the $n$-th character $\chi_{u(n)}|_{\mathcal{O}_K}$ in
  $L^2(\mathcal{O}_K)$.
* `Papers.«arxiv-2110.11243».orthonormal_integerCharL2`: orthonormality of
  $\{\chi_{u(n)}|_{\mathcal{O}_K} : n \in \mathbb{N}\}$.
* `Papers.«arxiv-2110.11243».dense_span_integerCharL2`: density of
  $\mathrm{span}_{\mathbb{C}}\{\chi_{u(n)}|_{\mathcal{O}_K} : n \in \mathbb{N}\}$ in
  $L^2(\mathcal{O}_K)$.
* `Papers.«arxiv-2110.11243».integerCharHilbertBasis`: the complete orthonormal Hilbert basis
  $\{\chi_{u(n)}|_{\mathcal{O}_K} : n \in \mathbb{N}\}$ of $L^2(\mathcal{O}_K)$.
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology ValuativeRel TauCeti
open scoped ENNReal NNReal Pointwise InnerProductSpace lp

namespace Papers.arxiv_2110_11243

section IntegerHaar
noncomputable section

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Restricted Haar measure $\mu_{\mathcal{O}_K} = \mu_K|_{\mathcal{O}_K}$ on $\mathcal{O}_K$. -/
def integerAddHaar : Measure K :=
  (localAddHaar K).restrict (𝒪[K] : Set K)

theorem integerAddHaar_def :
    integerAddHaar K = (localAddHaar K).restrict (𝒪[K] : Set K) := rfl

instance instIsFiniteMeasureIntegerAddHaar : IsFiniteMeasure (integerAddHaar K) :=
  ⟨by
    rw [integerAddHaar_def, Measure.restrict_apply_univ, localAddHaar_integer]
    exact ENNReal.one_lt_top⟩

end
end IntegerHaar

section L2IntegerBasisAndDiscreteFT
noncomputable section

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
  {p c : ℕ} [hp : Fact p.Prime] [CharP K p]

lemma integerCharMemLp {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (n : ℕ) :
    MemLp (fun x : K ↦ charPairing hζ hπ (cosetRep p c ζ π n) x) 2 (integerAddHaar K) :=
  MemLp.of_bound
    ((isSmoothUnitaryAddChar_explicitChar hζ hπ).1.comp
      ((continuous_const (y := cosetRep p c ζ π n)).mul continuous_id)).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun x ↦ by
      change ‖charPairing hζ hπ (cosetRep p c ζ π n) x‖ ≤ 1
      rw [charPairing_apply, (isSmoothUnitaryAddChar_explicitChar hζ hπ).2.1])

/-- The $n$-th character $\chi_{u(n)}|_{\mathcal{O}_K}$ as an element of $L^2(\mathcal{O}_K)$. -/
def integerCharL2 {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (n : ℕ) :
    Lp ℂ 2 (integerAddHaar K) :=
  (integerCharMemLp hζ hπ n).toLp _

theorem integerCharL2_def {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (n : ℕ) :
    integerCharL2 hζ hπ n = (integerCharMemLp hζ hπ n).toLp _ := rfl

/-- Orthonormality of $\{\chi_{u(n)}|_{\mathcal{O}_K} : n \in \mathbb{N}\}$ in $L^2(\mathcal{O}_K)$
(Section 2.1, line 70). -/
theorem orthonormal_integerCharL2 {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    Orthonormal ℂ (integerCharL2 hζ hπ) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def]
  have hcongr : ∀ᵐ x ∂(integerAddHaar K),
      inner ℂ ((integerCharL2 hζ hπ m : K → ℂ) x) ((integerCharL2 hζ hπ n : K → ℂ) x) =
        charPairing hζ hπ (cosetRep p c ζ π n) x *
          star (charPairing hζ hπ (cosetRep p c ζ π m) x) := by
    dsimp only [integerCharL2]
    filter_upwards [MemLp.coeFn_toLp (integerCharMemLp hζ hπ m),
      MemLp.coeFn_toLp (integerCharMemLp hζ hπ n)] with x hm hn
    rw [hm, hn, RCLike.inner_apply, starRingEnd_apply]
  rw [integral_congr_ae hcongr, integerAddHaar_def, integral_integer_charPairing_cosetRep hζ hπ n m]
  by_cases hnm : n = m
  · subst hnm; simp
  · simp [hnm, Ne.symm hnm]

omit [MeasurableSpace K] [BorelSpace K] in
/-- Finite Fourier inversion on $\mathcal{O}_K / \mathfrak{B}^k$: for $x, a \in \mathcal{O}_K$,
$\sum_{n < q^k} \overline{\chi_{u(n)}(a)}\,\chi_{u(n)}(x) = q^k$ if $x - a \in B_K(k)$ and $0$
otherwise. -/
theorem sum_charPairing_cosetRep_range_pow {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (k : ℕ) {a x : K} (ha : a ∈ 𝒪[K]) (hx : x ∈ 𝒪[K])
    [Decidable (x - a ∈ valuationBall K k)] :
    (∑ n ∈ Finset.range ((p ^ c) ^ k),
      star (charPairing hζ hπ (cosetRep p c ζ π n) a) *
        charPairing hζ hπ (cosetRep p c ζ π n) x) =
      if x - a ∈ valuationBall K k then ((p ^ c : ℂ) ^ k) else 0 := by
  classical
  have hchar := isSmoothUnitaryAddChar_explicitChar hζ hπ
  have hq : 1 < p ^ c := Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
  have hq_pos : 0 < p ^ c := zero_lt_one.trans hq
  have hterm (n : ℕ) :
      star (charPairing hζ hπ (cosetRep p c ζ π n) a) *
        charPairing hζ hπ (cosetRep p c ζ π n) x =
      explicitChar hζ hπ (cosetRep p c ζ π n * (x - a)) := by
    rw [charPairing_apply, charPairing_apply, ← hchar.apply_neg,
      ← AddChar.map_add_eq_mul, ← mul_neg, ← mul_add, add_comm (-a), ← sub_eq_add_neg]
  simp_rw [hterm]
  set y := x - a
  have hy_int : y ∈ 𝒪[K] := sub_mem hx ha
  have hmul_pi_pow : ∀ (m : ℕ) (n : ℕ), n < (p ^ c) ^ m →
      cosetRep p c ζ π n * ((π ^ m : Kˣ) : K) ∈ 𝒪[K] := by
    intro m
    induction m with
    | zero =>
      intro n hn
      have hn0 : n = 0 := by simpa using hn
      simp [hn0]
    | succ m ihm =>
      intro n hn
      have hdiv_lt : n / (p ^ c) < (p ^ c) ^ m := by
        rw [Nat.div_lt_iff_lt_mul hq_pos]; rwa [← pow_succ]
      rw [cosetRep_step p c hc, add_mul]
      refine add_mem ?_ ?_
      · have hpi_cancel : ((π⁻¹ : Kˣ) : K) * ((π ^ (m + 1) : Kˣ) : K) = ((π : K) ^ m) := by
          rw [← Units.val_mul, pow_succ', ← mul_assoc, inv_mul_cancel, one_mul,
            Units.val_pow_eq_pow_val]
        rw [digitBlock_def, mul_assoc, hpi_cancel]
        refine mul_mem (sum_mem fun i _ ↦ nsmul_mem (hζ.2.1 i) _) ?_
        rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, _, hϖπ⟩
        exact pow_mem (hϖπ ▸ ϖ.2) m
      · have hcancel : (cosetRep p c ζ π (n / p ^ c) * ((π⁻¹ : Kˣ) : K)) *
            ((π ^ (m + 1) : Kˣ) : K) =
            cosetRep p c ζ π (n / p ^ c) * ((π ^ m : Kˣ) : K) := by
          rw [mul_assoc, ← Units.val_mul, pow_succ', ← mul_assoc π⁻¹, inv_mul_cancel, one_mul]
        rw [hcancel]
        exact ihm (n / p ^ c) hdiv_lt
  split_ifs with hy_ball
  · change y ∈ valuationBall K k at hy_ball
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) k, mem_smul_set] at hy_ball
    rcases hy_ball with ⟨z, hz, hy_eq⟩
    have hsum1 : ∑ n ∈ Finset.range ((p ^ c) ^ k),
        explicitChar hζ hπ (cosetRep p c ζ π n * y) =
        ∑ _n ∈ Finset.range ((p ^ c) ^ k), (1 : ℂ) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_range] at hn
      apply explicitChar_of_mem_integer hζ hπ
      rw [← hy_eq, smul_eq_mul, zpow_natCast, ← mul_assoc]
      exact mul_mem (hmul_pi_pow k n hn) hz
    rw [hsum1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; norm_cast
  · change y ∉ valuationBall K k at hy_ball
    have hy0 : y ≠ 0 := fun h0 ↦ hy_ball (h0 ▸ zero_mem_valuationBall k)
    set v : ℤ := (normalizedValuation K (Units.mk0 y hy0)).toAdd
    have hy_val_eq : normalizedValuationWithZero K y =
        WithZero.exp ((normalizedValuation K (Units.mk0 y hy0)).toAdd) :=
      normalizedValuationWithZero_coe (Units.mk0 y hy0)
    have hv_nonneg : 0 ≤ v := by
      have hy_ball0 : y ∈ valuationBall K 0 := by rwa [valuationBall_zero]
      rw [mem_valuationBall_iff, or_iff_right hy0, hy_val_eq, WithZero.exp_le_exp] at hy_ball0
      exact hy_ball0
    have hv_lt : v < (k : ℤ) := by
      by_contra hge; push Not at hge
      refine hy_ball (Or.inr ?_)
      rw [hy_val_eq, WithZero.exp_le_exp]
      exact hge
    set r : ℕ := v.toNat
    have hr_lt : r < k := by omega
    have hr_eq : (r : ℤ) = v := Int.toNat_of_nonneg hv_nonneg
    let w : K := ((π ^ (-(r : ℤ)) : Kˣ) : K) * y
    have hw_val : normalizedValuationWithZero K w = WithZero.exp 0 := by
      rw [map_mul, normalizedValuationWithZero_coe,
        normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def π).mp hπ),
        ← WithZero.exp_eq_coe_ofAdd, hy_val_eq, ← WithZero.exp_add]
      congr 2; omega
    have hw_int : w ∈ 𝒪[K] := by
      rw [← SetLike.mem_coe, ← valuationBall_zero, mem_valuationBall_iff, hw_val]
      exact Or.inr le_rfl
    have hw_not_max : (⟨w, hw_int⟩ : 𝒪[K]) ∉ 𝓂[K] := by
      intro hmax
      rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ, hϖπ⟩
      rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hmax
      rcases hmax with ⟨z', hz'⟩
      have hw_eq : w = (π : K) * (z' : K) := by simpa [hϖπ] using congrArg Subtype.val hz'
      have hball1 : w ∈ valuationBall K 1 := by
        rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) 1, mem_smul_set]
        exact ⟨z', z'.2, by simp [hw_eq]⟩
      rw [mem_valuationBall_iff, hw_val] at hball1
      rcases hball1 with h0 | hle
      · rw [h0, map_zero] at hw_val; exact WithZero.exp_ne_zero hw_val.symm
      · exact not_le.mpr (WithZero.exp_lt_exp.mpr (by omega : (0 : ℤ) < 1)) hle
    have hex_i0 : ∃ i₀ : Fin c,
        leadingCharCoord hζ hπ ((w * ζ i₀) * ((π⁻¹ : Kˣ) : K)) ≠ 0 := by
      by_contra hall
      push Not at hall
      have : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
      have hcharO : CharP 𝒪[K] p := ⟨fun n ↦ by
        rw [← Subtype.coe_inj, Subring.coe_natCast, ZeroMemClass.coe_zero,
          CharP.cast_eq_zero_iff K p]⟩
      have hcharRes : CharP 𝓀[K] p := ⟨fun n ↦ by
        refine ⟨fun hn ↦ ?_, fun hdiv ↦ ?_⟩
        · by_contra hndiv
          have hnz : (n : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
          let u : ℕ := ((n : ZMod p)⁻¹).val
          have hu_mod : ((n * u : ℕ) : ZMod p) = 1 := by
            rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hnz]
          have hdvd1 : p ∣ n * u - 1 := by
            rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by
              rcases Nat.eq_zero_or_pos (n * u) with h0 | hpos
              · simp [h0] at hu_mod
              · exact hpos), hu_mod, Nat.cast_one, sub_self]
          rcases hdvd1 with ⟨q, hq_eq⟩
          have hnu_eq : n * u = 1 + p * q := by
            have h1 : 1 ≤ n * u := by
              rcases Nat.eq_zero_or_pos (n * u) with h0 | hpos
              · simp [h0] at hu_mod
              · exact hpos
            omega
          have hp0 : (p : 𝓀[K]) = 0 := by
            have hpO : (p : 𝒪[K]) = 0 := (CharP.cast_eq_zero_iff 𝒪[K] p p).mpr dvd_rfl
            rw [← map_natCast (IsLocalRing.residue 𝒪[K]), hpO, map_zero]
          have h01 : (0 : 𝓀[K]) = 1 := by
            calc (0 : 𝓀[K])
              _ = (n : 𝓀[K]) * (u : 𝓀[K]) := by rw [hn, zero_mul]
              _ = ((n * u : ℕ) : 𝓀[K]) := by rw [Nat.cast_mul]
              _ = ((1 + p * q : ℕ) : 𝓀[K]) := by rw [hnu_eq]
              _ = 1 + (p : 𝓀[K]) * (q : 𝓀[K]) := by push_cast; rfl
              _ = 1 := by rw [hp0, zero_mul, add_zero]
          exact zero_ne_one h01
        · have hnO : (n : 𝒪[K]) = 0 := (CharP.cast_eq_zero_iff 𝒪[K] p n).mpr hdiv
          rw [← map_natCast (IsLocalRing.residue 𝒪[K]), hnO, map_zero]⟩
      let _ : Algebra (ZMod p) 𝓀[K] := ZMod.algebra 𝓀[K] p
      have hres_w_ne : IsLocalRing.residue 𝒪[K] ⟨w, hw_int⟩ ≠ 0 :=
        mt (IsLocalRing.residue_eq_zero_iff (x := (⟨w, hw_int⟩ : 𝒪[K]))).mp hw_not_max
      have hli : LinearIndependent (ZMod p)
          (fun i : Fin c ↦ IsLocalRing.residue 𝒪[K] ⟨ζ i, hζ.2.1 i⟩) := by
        rw [Fintype.linearIndependent_iff]
        intro a ha
        have ha' : (∑ i : Fin c, (a i).val • IsLocalRing.residue 𝒪[K] ⟨ζ i, hζ.2.1 i⟩) = 0 := by
          convert ha using 2 with i _
          rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
        exact funext_iff.mp (hζ.2.2.2.1 a ha')
      have hcard_fin : Fintype.card (Fin c) = Module.finrank (ZMod p) 𝓀[K] := by
        have h1 : Fintype.card 𝓀[K] = p ^ Module.finrank (ZMod p) 𝓀[K] := by
          rw [Module.card_eq_pow_finrank (K := ZMod p) (V := 𝓀[K]), ZMod.card]
        have h2 : Fintype.card 𝓀[K] = p ^ c := by rw [← Nat.card_eq_fintype_card, hζ.1]
        rw [Fintype.card_fin]
        exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt (h2.symm.trans h1)
      have : Nonempty (Fin c) := ⟨⟨0, hc⟩⟩
      let b : Module.Basis (Fin c) (ZMod p) 𝓀[K] :=
        basisOfLinearIndependentOfCardEqFinrank hli hcard_fin
      let inv_w : 𝓀[K] := (IsLocalRing.residue 𝒪[K] ⟨w, hw_int⟩)⁻¹
      let a : Fin c → ZMod p := fun i ↦ b.repr inv_w i
      have hsum_inv : ∑ i : Fin c, (a i).val •
          IsLocalRing.residue 𝒪[K] ⟨w * ζ i, mul_mem hw_int (hζ.2.1 i)⟩ = 1 := by
        have h1 : ∑ i : Fin c, a i • b i = inv_w := b.sum_repr inv_w
        have h2 : IsLocalRing.residue 𝒪[K] ⟨w, hw_int⟩ * inv_w = 1 :=
          mul_inv_cancel₀ hres_w_ne
        rw [← h2, ← h1, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val,
          show (⟨w * ζ i, mul_mem hw_int (hζ.2.1 i)⟩ : 𝒪[K]) =
            ⟨w, hw_int⟩ * ⟨ζ i, hζ.2.1 i⟩ from rfl,
          map_mul, ← smul_mul_assoc]
        simp only [Algebra.smul_def, b, coe_basisOfLinearIndependentOfCardEqFinrank]
        ring
      let S : 𝒪[K] := ∑ i : Fin c, (a i).val • ⟨w * ζ i, mul_mem hw_int (hζ.2.1 i)⟩
      have hS_res : IsLocalRing.residue 𝒪[K] S = 1 := by rw [_root_.map_sum]; exact hsum_inv
      have hS_sub : S - 1 ∈ 𝓂[K] := by
        rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hS_res, map_one, sub_self]
      have hS_pi_sub : (S : K) * ((π⁻¹ : Kˣ) : K) - ((π⁻¹ : Kˣ) : K) ∈ 𝒪[K] := by
        rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ, hϖπ⟩
        rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hS_sub
        rcases hS_sub with ⟨u, hu⟩
        have huK : (S : K) - 1 = (π : K) * (u : K) := by
          simpa [hϖπ] using congrArg Subtype.val hu
        have heq : (S : K) * ((π⁻¹ : Kˣ) : K) - ((π⁻¹ : Kˣ) : K) = (u : K) := by
          calc (S : K) * ((π⁻¹ : Kˣ) : K) - ((π⁻¹ : Kˣ) : K)
            _ = ((S : K) - 1) * ((π⁻¹ : Kˣ) : K) := by ring
            _ = ((π : K) * (u : K)) * ((π⁻¹ : Kˣ) : K) := by rw [huK]
            _ = (u : K) * (((π : K) * ((π⁻¹ : Kˣ) : K))) := by ring
            _ = (u : K) := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        rw [heq]; exact u.2
      have hlead_S : leadingCharCoord hζ hπ ((S : K) * ((π⁻¹ : Kˣ) : K)) =
          leadingCharCoord hζ hπ ((π⁻¹ : Kˣ) : K) := by
        have hdiff0 : leadingCharCoord hζ hπ
            ((S : K) * ((π⁻¹ : Kˣ) : K) - ((π⁻¹ : Kˣ) : K)) = 0 := by
          have hidx0 : cosetIndex hζ hπ
              ((S : K) * ((π⁻¹ : Kˣ) : K) - ((π⁻¹ : Kˣ) : K)) = 0 :=
            cosetIndex_eq_of_sub_mem_integer hζ hπ (by simpa using hS_pi_sub)
          rw [leadingCharCoord_apply, hidx0, Nat.zero_mod, Nat.zero_mod, Nat.cast_zero]
        rw [map_sub, sub_eq_zero] at hdiff0
        exact hdiff0
      have hlead_S_zero : leadingCharCoord hζ hπ ((S : K) * ((π⁻¹ : Kˣ) : K)) = 0 := by
        have hS_val : (S : K) * ((π⁻¹ : Kˣ) : K) =
            ∑ i : Fin c, (a i).val • ((w * ζ i) * ((π⁻¹ : Kˣ) : K)) := by
          simp only [S, nsmul_eq_mul]
          push_cast
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hS_val, _root_.map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_nsmul, hall i, smul_zero]
      have hlead_pi_ne : leadingCharCoord hζ hπ ((π⁻¹ : Kˣ) : K) ≠ 0 := by
        intro h0
        apply explicitChar_uniformizer_inv_ne_one hζ hπ
        simp only [explicitChar_apply, h0, ZMod.val_zero, Nat.cast_zero]
        norm_num
      exact hlead_pi_ne (hlead_S.symm.trans hlead_S_zero)
    rcases hex_i0 with ⟨i₀, hi₀⟩
    let d₀ : ℕ := p ^ (i₀ : ℕ)
    have hd₀_lt : d₀ < p ^ c := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt i₀.2
    let n₀ : ℕ := d₀ * (p ^ c) ^ r
    have hn₀_lt : n₀ < (p ^ c) ^ k := by
      calc d₀ * (p ^ c) ^ r
        _ < (p ^ c) * (p ^ c) ^ r := Nat.mul_lt_mul_of_pos_right hd₀_lt (pow_pos hq_pos r)
        _ = (p ^ c) ^ (r + 1) := by rw [pow_succ']
        _ ≤ (p ^ c) ^ k := Nat.pow_le_pow_right hq_pos hr_lt
    have hu_n₀ : cosetRep p c ζ π n₀ = ζ i₀ * ((π ^ (-((r + 1 : ℕ) : ℤ)) : Kˣ) : K) := by
      have h1 := cosetRep_mul_pow_add p c hc ζ π d₀ r 0 (pow_pos hq_pos r)
      rw [add_zero, cosetRep_zero, add_zero, cosetRep_of_lt p c hc ζ π hd₀_lt] at h1
      have hdb0 : digitBlock p c ζ π d₀ = ζ i₀ * ((π⁻¹ : Kˣ) : K) := by
        rw [digitBlock_def, Finset.sum_eq_single i₀]
        · simp [d₀, Nat.div_self (pow_pos (Fact.out : p.Prime).pos (i₀ : ℕ)),
            Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt]
        · intro j _ hji
          by_cases hlt : (j : ℕ) < (i₀ : ℕ)
          · have hdvd : p ^ (j : ℕ) ∣ d₀ := pow_dvd_pow p hlt.le
            rcases hdvd with ⟨m, hm⟩
            have hp_dvd : p ∣ m := by
              have hpow : p ^ (i₀ : ℕ) = p ^ (j : ℕ) * p ^ ((i₀ : ℕ) - (j : ℕ)) := by
                rw [← pow_add, Nat.add_sub_cancel' hlt.le]
              have hpos : 0 < (i₀ : ℕ) - (j : ℕ) := by omega
              have hmul_eq : m = p ^ ((i₀ : ℕ) - (j : ℕ)) :=
                Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos _) (hm.symm.trans hpow)
              rw [hmul_eq]; exact dvd_pow_self p hpos.ne'
            rw [hm, Nat.mul_div_cancel_left _ (pow_pos (Fact.out : p.Prime).pos _),
              Nat.dvd_iff_mod_eq_zero.mp hp_dvd, zero_smul]
          · have hgt : (i₀ : ℕ) < (j : ℕ) :=
              lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hji.symm)
            rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hgt),
              Nat.zero_mod, zero_smul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [h1, hdb0, mul_assoc, ← Units.val_mul, ← zpow_neg_one, ← zpow_add]
      congr 2; ext; simp
    have hprod_n₀ : cosetRep p c ζ π n₀ * y = (w * ζ i₀) * ((π⁻¹ : Kˣ) : K) := by
      rw [hu_n₀]
      have hy_w : y = ((π ^ (r : ℤ) : Kˣ) : K) * w := by
        dsimp only [w]
        rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
          Units.val_one, one_mul]
      rw [hy_w]
      calc (ζ i₀ * ((π ^ (-((r + 1 : ℕ) : ℤ)) : Kˣ) : K)) * (((π ^ (r : ℤ) : Kˣ) : K) * w)
        _ = (w * ζ i₀) * (((π ^ (-((r + 1 : ℕ) : ℤ)) : Kˣ) : K) * ((π ^ (r : ℤ) : Kˣ) : K)) := by
            ring
        _ = (w * ζ i₀) * ((π⁻¹ : Kˣ) : K) := by
            rw [← Units.val_mul, ← zpow_add, ← zpow_neg_one]; congr 3; omega
    have hchi_n₀_ne : explicitChar hζ hπ (cosetRep p c ζ π n₀ * y) ≠ 1 := by
      rw [hprod_n₀]
      intro h1
      apply hi₀
      rw [explicitChar_apply, Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨m, hm⟩
      have h2pi : (2 * Real.pi * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hm_eq : (((leadingCharCoord hζ hπ ((w * ζ i₀) * ((π⁻¹ : Kˣ) : K))).val : ℝ) /
          (p : ℝ) : ℂ) = (m : ℂ) := by
        apply mul_left_cancel₀ h2pi
        calc 2 * ↑Real.pi * Complex.I * _
          _ = ↑m * (2 * ↑Real.pi * Complex.I) := by simpa using hm
          _ = 2 * ↑Real.pi * Complex.I * ↑m := by ring
      have hm_real : ((leadingCharCoord hζ hπ ((w * ζ i₀) * ((π⁻¹ : Kˣ) : K))).val : ℝ) /
          (p : ℝ) = (m : ℝ) := by exact_mod_cast hm_eq
      have hval_lt : (leadingCharCoord hζ hπ ((w * ζ i₀) * ((π⁻¹ : Kˣ) : K))).val < p :=
        ZMod.val_lt _
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by rw [← hm_real]; positivity
      have hm_lt1 : (m : ℝ) < 1 := by
        rw [← hm_real, div_lt_one (by exact_mod_cast (Fact.out : p.Prime).pos)]
        exact_mod_cast hval_lt
      have hm_int0 : m = 0 := by
        have h0 : (0 : ℤ) ≤ m := by exact_mod_cast hm_nonneg
        have h1' : m < 1 := by exact_mod_cast hm_lt1
        omega
      rw [hm_int0, Int.cast_zero, div_eq_zero_iff] at hm_real
      have hval0 : (leadingCharCoord hζ hπ ((w * ζ i₀) * ((π⁻¹ : Kˣ) : K))).val = 0 := by
        rcases hm_real with h | hp0
        · exact_mod_cast h
        · exact absurd (by exact_mod_cast hp0) (Fact.out : p.Prime).ne_zero
      exact ZMod.val_injective p (hval0.trans ZMod.val_zero.symm)
    let σ : ℕ → ℕ := fun n ↦ cosetIndex hζ hπ (cosetRep p c ζ π n + cosetRep p c ζ π n₀)
    have hσ_mem : ∀ n ∈ Finset.range ((p ^ c) ^ k), σ n ∈ Finset.range ((p ^ c) ^ k) := by
      intro n hn
      rw [Finset.mem_range] at hn ⊢
      obtain ⟨m, hm⟩ := cosetRep_add_mem_range (hc := hc) ζ π n n₀
      have hσ_eq : σ n = m := by simp [σ, hm]
      rw [hσ_eq]
      by_contra hge; push Not at hge
      have hmul_int : cosetRep p c ζ π m * ((π ^ k : Kˣ) : K) ∈ 𝒪[K] := by
        rw [← hm, add_mul]
        exact add_mem (hmul_pi_pow k n hn) (hmul_pi_pow k n₀ hn₀_lt)
      have hqk_pos : 0 < (p ^ c) ^ k := pow_pos hq_pos k
      have hr'_ne : m / (p ^ c) ^ k ≠ 0 := Nat.ne_of_gt (Nat.div_pos hge hqk_pos)
      have hs'_lt : m % (p ^ c) ^ k < (p ^ c) ^ k := Nat.mod_lt m hqk_pos
      have hm_decomp : cosetRep p c ζ π m =
          cosetRep p c ζ π (m / (p ^ c) ^ k) * ((π ^ (-(k : ℤ)) : Kˣ) : K) +
            cosetRep p c ζ π (m % (p ^ c) ^ k) := by
        have h1 := cosetRep_mul_pow_add p c hc ζ π (m / (p ^ c) ^ k) k (m % (p ^ c) ^ k) hs'_lt
        rwa [Nat.div_add_mod'] at h1
      have htail_int : cosetRep p c ζ π (m % (p ^ c) ^ k) * ((π ^ k : Kˣ) : K) ∈ 𝒪[K] :=
        hmul_pi_pow k (m % (p ^ c) ^ k) hs'_lt
      have hhead_int : cosetRep p c ζ π (m / (p ^ c) ^ k) ∈ 𝒪[K] := by
        have hsub : cosetRep p c ζ π (m / (p ^ c) ^ k) =
            cosetRep p c ζ π m * ((π ^ k : Kˣ) : K) -
              cosetRep p c ζ π (m % (p ^ c) ^ k) * ((π ^ k : Kˣ) : K) := by
          rw [hm_decomp, add_mul, mul_assoc, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
            neg_add_cancel, zpow_zero, Units.val_one, mul_one]; ring
        rw [hsub]; exact sub_mem hmul_int htail_int
      exact hr'_ne ((cosetRep_mem_integer_iff hζ hπ _).mp hhead_int)
    have hσ_inj : Set.InjOn σ (Finset.range ((p ^ c) ^ k)) := by
      intro n₁ _ n₂ _ h12
      have hrep12 : cosetRep p c ζ π n₁ + cosetRep p c ζ π n₀ =
          cosetRep p c ζ π n₂ + cosetRep p c ζ π n₀ := by
        obtain ⟨m₁, hm₁⟩ := cosetRep_add_mem_range (hc := hc) ζ π n₁ n₀
        obtain ⟨m₂, hm₂⟩ := cosetRep_add_mem_range (hc := hc) ζ π n₂ n₀
        have h1 : σ n₁ = m₁ := by simp [σ, hm₁]
        have h2 : σ n₂ = m₂ := by simp [σ, hm₂]
        rw [hm₁, hm₂, ← h1, ← h2, h12]
      exact cosetRep_injective hζ hπ (add_right_cancel hrep12)
    have hσ_img : (Finset.range ((p ^ c) ^ k)).image σ = Finset.range ((p ^ c) ^ k) :=
      Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hσ_mem)
        (by rw [Finset.card_image_of_injOn hσ_inj])
    set S := ∑ n ∈ Finset.range ((p ^ c) ^ k), explicitChar hζ hπ (cosetRep p c ζ π n * y)
    have hshift : explicitChar hζ hπ (cosetRep p c ζ π n₀ * y) * S = S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      have hbij : ∑ n ∈ Finset.range ((p ^ c) ^ k),
          explicitChar hζ hπ (cosetRep p c ζ π (σ n) * y) =
          ∑ m ∈ Finset.range ((p ^ c) ^ k),
            explicitChar hζ hπ (cosetRep p c ζ π m * y) := by
        conv_rhs => rw [← hσ_img]
        rw [Finset.sum_image hσ_inj]
      rw [← hbij]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      obtain ⟨m, hm⟩ := cosetRep_add_mem_range (hc := hc) ζ π n n₀
      have hσ_eq : σ n = m := by simp [σ, hm]
      rw [hσ_eq, ← hm, add_mul, add_comm (cosetRep p c ζ π n * y), AddChar.map_add_eq_mul]
    exact (mul_eq_zero.mp (show (explicitChar hζ hπ (cosetRep p c ζ π n₀ * y) - 1) * S = 0 by
      linear_combination hshift)).resolve_left (sub_ne_zero.mpr hchi_n₀_ne)

/-- Completeness of $\{\chi_{u(n)}|_{\mathcal{O}_K} : n \in \mathbb{N}\}$ in $L^2(\mathcal{O}_K)$
(Section 2.1, line 70 & Section 2.2, line 130). -/
theorem dense_span_integerCharL2 {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    Dense (Submodule.span ℂ (Set.range (integerCharL2 hζ hπ)) :
      Set (Lp ℂ 2 (integerAddHaar K))) := by
  let S_cl : Submodule ℂ (Lp ℂ 2 (integerAddHaar K)) :=
    (Submodule.span ℂ (Set.range (integerCharL2 hζ hπ))).topologicalClosure
  suffices htop : S_cl = ⊤ by
    intro g
    have hg : g ∈ (S_cl : Set (Lp ℂ 2 (integerAddHaar K))) := by rw [htop]; trivial
    exact hg
  ext g
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  refine Lp.induction (motive := fun g ↦ g ∈ S_cl) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    (fun c₀ E hE_meas hE_fin ↦ ?_)
    (fun f g _ _ _ hf hg ↦ S_cl.add_mem hf hg)
    (Submodule.isClosed_topologicalClosure _) g
  change indicatorConstLp 2 hE_meas hE_fin.ne c₀ ∈ S_cl
  have hcoe_ind : indicatorConstLp 2 hE_meas hE_fin.ne c₀ =
      c₀ • indicatorConstLp 2 hE_meas hE_fin.ne (1 : ℂ) := by
    rw [Lp.ext_iff]
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := integerAddHaar K) (hs := hE_meas)
        (hμs := hE_fin.ne) (c := c₀),
      Lp.coeFn_smul c₀ (indicatorConstLp 2 hE_meas hE_fin.ne (1 : ℂ)),
      indicatorConstLp_coeFn (p := 2) (μ := integerAddHaar K) (hs := hE_meas)
        (hμs := hE_fin.ne) (c := (1 : ℂ))] with x hx1 hx2 hx3
    rw [hx1, hx2, Pi.smul_apply, hx3]
    by_cases hx : x ∈ E <;> simp [hx]
  rw [hcoe_ind]
  refine S_cl.smul_mem c₀ ?_
  change indicatorConstLp 2 hE_meas hE_fin.ne (1 : ℂ) ∈
    (Submodule.span ℂ (Set.range (integerCharL2 hζ hπ))).topologicalClosure
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  -- Replace `E` by `E ∩ 𝒪[K]` (identical `μO`-a.e.)
  let E₀ : Set K := E ∩ (𝒪[K] : Set K)
  have hO_open : IsOpen (𝒪[K] : Set K) := Valuation.isOpen_integer
  have hE₀_meas : MeasurableSet E₀ := hE_meas.inter hO_open.measurableSet
  have hE₀_fin : integerAddHaar K E₀ ≠ ∞ :=
    ne_top_of_le_ne_top hE_fin.ne (measure_mono inter_subset_left)
  have h_ind_eq : indicatorConstLp 2 hE_meas hE_fin.ne (1 : ℂ) =
      indicatorConstLp 2 hE₀_meas hE₀_fin (1 : ℂ) := by
    rw [Lp.ext_iff]
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := integerAddHaar K) (hs := hE_meas)
        (hμs := hE_fin.ne) (c := (1 : ℂ)),
      indicatorConstLp_coeFn (p := 2) (μ := integerAddHaar K) (hs := hE₀_meas)
        (hμs := hE₀_fin) (c := (1 : ℂ)),
      ae_restrict_iff' hO_open.measurableSet |>.mpr (Filter.Eventually.of_forall fun x hx ↦ hx)]
      with x hx1 hx2 hxO
    rw [hx1, hx2]
    by_cases hx : x ∈ E <;> simp [E₀, hx, hxO]
  rw [h_ind_eq]
  -- Outer regularity of `integerAddHaar K` gives open `U ⊇ E₀` with `μO (U \ E₀) < (ε / 2)^2`
  have hδ_pos : 0 < ENNReal.ofReal ((ε / 2) ^ 2) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨U, hE₀U, hU_open, hU_lt⟩ :=
    E₀.exists_isOpen_lt_of_lt (μ := integerAddHaar K)
      (integerAddHaar K E₀ + ENNReal.ofReal ((ε / 2) ^ 2))
      (ENNReal.lt_add_right (measure_ne_top (integerAddHaar K) E₀) hδ_pos.ne')
  have hU_diff : integerAddHaar K (U \ E₀) < ENNReal.ofReal ((ε / 2) ^ 2) := by
    rw [measure_sdiff hE₀U hE₀_meas.nullMeasurableSet hE₀_fin]
    exact ENNReal.sub_lt_of_lt_add (measure_mono hE₀U) (by rwa [add_comm] at hU_lt)
  let U₀ : Set K := U ∩ (𝒪[K] : Set K)
  have hU₀_open : IsOpen U₀ := hU_open.inter hO_open
  have hball_cover : ∀ a ∈ U₀, ∃ k : ℕ, a +ᵥ valuationBall K (k : ℤ) ⊆ U₀ := by
    intro a ha
    have hV_open : IsOpen ((fun z ↦ a + z) ⁻¹' U₀) := hU₀_open.preimage (continuous_const_add a)
    rw [← normalizedNormedField_topology_eq K] at hV_open
    let _ := normalizedNormedField K
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open 0 (by simpa using ha)
    have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr_pos (inv_lt_one_of_one_lt₀ hq1)
    refine ⟨k, fun x hx ↦ ?_⟩
    rcases hx with ⟨z, hz, rfl⟩
    apply hr_sub
    rw [Metric.mem_ball, dist_zero_right, normalizedNormedField_norm_def]
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) k, mem_smul_set] at hz
    rcases hz with ⟨y, hy, rfl⟩
    rw [smul_eq_mul, zpow_natCast, Units.val_pow_eq_pow_val, map_mul, map_pow]
    rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, hϖ, hϖπ⟩
    have hpi_abs : normalizedAbsoluteValue K (π : K) = (Nat.card 𝓀[K] : ℚ≥0)⁻¹ := by
      simpa [hϖπ] using normalizedAbsoluteValue_irreducible hϖ
    have hy_abs : normalizedAbsoluteValue K y ≤ 1 :=
      (mem_integer_iff_normalizedAbsoluteValue_le_one y).mp hy
    have hmul_le : normalizedAbsoluteValue K (π : K) ^ k * normalizedAbsoluteValue K y ≤
        ((Nat.card 𝓀[K] : ℚ≥0)⁻¹) ^ k := by
      rw [hpi_abs]; exact mul_le_of_le_one_right (by positivity) hy_abs
    have hmul_real :
        ((normalizedAbsoluteValue K (π : K) ^ k * normalizedAbsoluteValue K y : ℚ≥0) : ℝ) ≤
          ((Nat.card 𝓀[K] : ℝ)⁻¹) ^ k := by
      simpa only [NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_inv, NNRat.cast_natCast] using
        (NNRat.cast_le (K := ℝ)).mpr hmul_le
    exact lt_of_le_of_lt hmul_real hk
  let canonBall : ℕ × ℕ → Set K := fun nk ↦
    ((π ^ (nk.2 : ℤ) : Kˣ) : K) * cosetRep p c ζ π nk.1 +ᵥ valuationBall K (nk.2 : ℤ)
  have hcanon_open (nk : ℕ × ℕ) : IsOpen (canonBall nk) := by
    have hvb_open : IsOpen (valuationBall K (nk.2 : ℤ)) := by
      rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) nk.2]
      exact (isOpenMap_smul₀ (Units.ne_zero (π ^ (nk.2 : ℤ)))) _ hO_open
    have himg : canonBall nk =
        (Homeomorph.addLeft (((π ^ (nk.2 : ℤ) : Kˣ) : K) * cosetRep p c ζ π nk.1)) ''
          valuationBall K (nk.2 : ℤ) := by
      ext x; simp [canonBall, mem_vadd_set_iff_neg_vadd_mem, add_comm]
    rw [himg]; exact (Homeomorph.addLeft _).isOpen_image.mpr hvb_open
  have hcanon_eq {a : K} {k : ℕ} :
      a +ᵥ valuationBall K (k : ℤ) =
        canonBall (cosetIndex hζ hπ (((π ^ (-(k : ℤ)) : Kˣ) : K) * a), k) := by
    set n := cosetIndex hζ hπ (((π ^ (-(k : ℤ)) : Kˣ) : K) * a)
    have hsub_int : ((π ^ (-(k : ℤ)) : Kˣ) : K) * a - cosetRep p c ζ π n ∈ (𝒪[K] : Set K) :=
      sub_cosetRep_cosetIndex_mem_integer hζ hπ _
    have hdiff_ball : a - ((π ^ (k : ℤ) : Kˣ) : K) * cosetRep p c ζ π n ∈
        valuationBall K (k : ℤ) := by
      rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) k, mem_smul_set]
      refine ⟨((π ^ (-(k : ℤ)) : Kˣ) : K) * a - cosetRep p c ζ π n, hsub_int, ?_⟩
      rw [smul_eq_mul, mul_sub, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel,
        zpow_zero, Units.val_one, one_mul]
    have hball_add {m : ℤ} {z₁ z₂ : K} (hz₁ : z₁ ∈ valuationBall K m)
        (hz₂ : z₂ ∈ valuationBall K m) : z₁ + z₂ ∈ valuationBall K m := by
      rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) m, mem_smul_set] at hz₁ hz₂ ⊢
      rcases hz₁ with ⟨y₁, hy₁, rfl⟩; rcases hz₂ with ⟨y₂, hy₂, rfl⟩
      exact ⟨y₁ + y₂, add_mem hy₁ hy₂, by simp [smul_eq_mul, mul_add]⟩
    have hball_sub {m : ℤ} {z₁ z₂ : K} (hz₁ : z₁ ∈ valuationBall K m)
        (hz₂ : z₂ ∈ valuationBall K m) : z₁ - z₂ ∈ valuationBall K m := by
      rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) m, mem_smul_set] at hz₁ hz₂ ⊢
      rcases hz₁ with ⟨y₁, hy₁, rfl⟩; rcases hz₂ with ⟨y₂, hy₂, rfl⟩
      exact ⟨y₁ - y₂, sub_mem hy₁ hy₂, by simp [smul_eq_mul, mul_sub]⟩
    ext x
    simp only [canonBall, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have h1 : x - ((π ^ (k : ℤ) : Kˣ) : K) * cosetRep p c ζ π n =
          (x - a) + (a - ((π ^ (k : ℤ) : Kˣ) : K) * cosetRep p c ζ π n) := by ring
      rw [h1]; exact hball_add hx hdiff_ball
    · have h1 : x - a =
          (x - ((π ^ (k : ℤ) : Kˣ) : K) * cosetRep p c ζ π n) -
            (a - ((π ^ (k : ℤ) : Kˣ) : K) * cosetRep p c ζ π n) := by ring
      rw [h1]; exact hball_sub hx hdiff_ball
  classical
  let seqBall : ℕ → Set K := fun m ↦
    match Encodable.decode₂ (ℕ × ℕ) m with
    | some nk => if canonBall nk ⊆ U₀ then canonBall nk else ∅
    | none => ∅
  have hseq_sub (m : ℕ) : seqBall m ⊆ U₀ := by
    dsimp only [seqBall]
    cases Encodable.decode₂ (ℕ × ℕ) m with
    | none => exact empty_subset _
    | some nk => dsimp only; split_ifs with hsub <;> [exact hsub; exact empty_subset _]
  have hseq_union : (⋃ m : ℕ, seqBall m) = U₀ := by
    apply Subset.antisymm (iUnion_subset hseq_sub)
    intro a ha
    obtain ⟨k, hk⟩ := hball_cover a ha
    set nk : ℕ × ℕ := (cosetIndex hζ hπ (((π ^ (-(k : ℤ)) : Kˣ) : K) * a), k)
    have hnk_sub : canonBall nk ⊆ U₀ := by rwa [← hcanon_eq]
    refine mem_iUnion.mpr ⟨Encodable.encode nk, ?_⟩
    dsimp only [seqBall]
    rw [Encodable.decode₂_encode]
    dsimp only
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hnk_sub hnot, ← hcanon_eq]
    exact ⟨0, zero_mem_valuationBall (k : ℤ), by simp⟩
  let F : ℕ → Set K := fun N ↦ ⋃ m ∈ Finset.range N, seqBall m
  have hF_mono : Monotone F :=
    fun _ _ hle ↦ biUnion_mono (Finset.range_mono hle) fun _ _ ↦ Subset.rfl
  have hF_union : (⋃ N : ℕ, F N) = U₀ := by
    rw [← hseq_union]; ext x; simp only [F, mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨_, m, _, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨m + 1, m, Nat.lt_succ_self m, hm⟩⟩
  have hU₀_fin : integerAddHaar K U₀ ≠ ∞ :=
    ne_top_of_le_ne_top (by simp [integerAddHaar, localAddHaar_integer])
      (measure_mono inter_subset_right)
  have hF_tend : Tendsto (fun N ↦ integerAddHaar K (F N)) atTop (𝓝 (integerAddHaar K U₀)) := by
    rw [← hF_union]; exact tendsto_measure_iUnion_atTop hF_mono
  have hex_N : ∃ N : ℕ, integerAddHaar K (U₀ \ F N) < ENNReal.ofReal ((ε / 2) ^ 2) := by
    by_cases hU₀_zero : integerAddHaar K U₀ = 0
    · refine ⟨0, ?_⟩
      have hsub0 : integerAddHaar K (U₀ \ F 0) ≤ integerAddHaar K U₀ :=
        measure_mono Set.sdiff_subset
      rw [hU₀_zero] at hsub0; exact lt_of_le_of_lt hsub0 hδ_pos
    · have hlt_self : integerAddHaar K U₀ - ENNReal.ofReal ((ε / 2) ^ 2) < integerAddHaar K U₀ :=
        ENNReal.sub_lt_self hU₀_fin hU₀_zero hδ_pos.ne'
      obtain ⟨N, hN_gt⟩ := ((tendsto_order.mp hF_tend).1 _ hlt_self).exists
      refine ⟨N, ?_⟩
      have hFN_sub : F N ⊆ U₀ := Set.iUnion₂_subset fun m _ ↦ hseq_sub m
      have hFN_meas₀ : NullMeasurableSet (F N) (integerAddHaar K) :=
        (Finset.measurableSet_biUnion _ fun m _ ↦ by
          dsimp only [seqBall]
          cases Encodable.decode₂ (ℕ × ℕ) m with
          | none => exact MeasurableSet.empty
          | some nk =>
            dsimp only
            split_ifs <;>
              [exact (hcanon_open nk).measurableSet; exact MeasurableSet.empty]).nullMeasurableSet
      have hFN_fin₀ : integerAddHaar K (F N) ≠ ∞ :=
        ne_top_of_le_ne_top hU₀_fin (measure_mono hFN_sub)
      rw [measure_sdiff hFN_sub hFN_meas₀ hFN_fin₀]
      exact ENNReal.sub_lt_of_lt_add (measure_mono hFN_sub)
        (ENNReal.lt_add_of_sub_lt_left (Or.inl hU₀_fin) hN_gt)
  obtain ⟨N, hFN_diff⟩ := hex_N
  have hball_mono {m₁ m₂ : ℤ} (hm : m₁ ≤ m₂) : valuationBall K m₂ ⊆ valuationBall K m₁ := by
    intro z hz; rw [mem_valuationBall_iff] at hz ⊢
    rcases hz with rfl | hle
    · exact Or.inl rfl
    · exact Or.inr ((WithZero.exp_le_exp.mpr hm).trans hle)
  have hball_add' {m : ℤ} {z₁ z₂ : K} (hz₁ : z₁ ∈ valuationBall K m)
      (hz₂ : z₂ ∈ valuationBall K m) : z₁ + z₂ ∈ valuationBall K m := by
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) m, mem_smul_set] at hz₁ hz₂ ⊢
    rcases hz₁ with ⟨y₁, hy₁, rfl⟩; rcases hz₂ with ⟨y₂, hy₂, rfl⟩
    exact ⟨y₁ + y₂, add_mem hy₁ hy₂, by simp [smul_eq_mul, mul_add]⟩
  have hball_sub' {m : ℤ} {z₁ z₂ : K} (hz₁ : z₁ ∈ valuationBall K m)
      (hz₂ : z₂ ∈ valuationBall K m) : z₁ - z₂ ∈ valuationBall K m := by
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) m, mem_smul_set] at hz₁ hz₂ ⊢
    rcases hz₁ with ⟨y₁, hy₁, rfl⟩; rcases hz₂ with ⟨y₂, hy₂, rfl⟩
    exact ⟨y₁ - y₂, sub_mem hy₁ hy₂, by simp [smul_eq_mul, mul_sub]⟩
  have htrichotomy : ∀ (b₁ b₂ : ℕ × ℕ),
      Disjoint (canonBall b₁) (canonBall b₂) ∨
        canonBall b₁ ⊆ canonBall b₂ ∨ canonBall b₂ ⊆ canonBall b₁ := by
    intro b₁ b₂
    by_cases hdisj : Disjoint (canonBall b₁) (canonBall b₂)
    · exact Or.inl hdisj
    · rw [Set.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨x, hx₁, hx₂⟩
      simp only [canonBall, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hx₁ hx₂
      rcases le_total b₁.2 b₂.2 with hle | hle
      · refine Or.inr (Or.inr fun y hy ↦ ?_)
        simp only [canonBall, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hy ⊢
        have hx₂' := hball_mono (Int.ofNat_le.mpr hle) hx₂
        have hy' := hball_mono (Int.ofNat_le.mpr hle) hy
        have hdecomp : y - ((π ^ (b₁.2 : ℤ) : Kˣ) : K) * cosetRep p c ζ π b₁.1 =
            (y - ((π ^ (b₂.2 : ℤ) : Kˣ) : K) * cosetRep p c ζ π b₂.1) -
              (x - ((π ^ (b₂.2 : ℤ) : Kˣ) : K) * cosetRep p c ζ π b₂.1) +
              (x - ((π ^ (b₁.2 : ℤ) : Kˣ) : K) * cosetRep p c ζ π b₁.1) := by ring
        rw [hdecomp]; exact hball_add' (hball_sub' hy' hx₂') hx₁
      · refine Or.inr (Or.inl fun y hy ↦ ?_)
        simp only [canonBall, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] at hy ⊢
        have hx₁' := hball_mono (Int.ofNat_le.mpr hle) hx₁
        have hy' := hball_mono (Int.ofNat_le.mpr hle) hy
        have hdecomp : y - ((π ^ (b₂.2 : ℤ) : Kˣ) : K) * cosetRep p c ζ π b₂.1 =
            (y - ((π ^ (b₁.2 : ℤ) : Kˣ) : K) * cosetRep p c ζ π b₁.1) -
              (x - ((π ^ (b₁.2 : ℤ) : Kˣ) : K) * cosetRep p c ζ π b₁.1) +
              (x - ((π ^ (b₂.2 : ℤ) : Kˣ) : K) * cosetRep p c ζ π b₂.1) := by ring
        rw [hdecomp]; exact hball_add' (hball_sub' hy' hx₁') hx₂
  have hdisj_decomp : ∀ (s : Finset (ℕ × ℕ)), (∀ nk ∈ s, canonBall nk ⊆ U₀) →
      ∃ L : Finset (ℕ × ℕ), (L : Set (ℕ × ℕ)).PairwiseDisjoint canonBall ∧
        (∀ nk ∈ L, canonBall nk ⊆ U₀) ∧
        (⋃ nk ∈ L, canonBall nk) = (⋃ nk ∈ s, canonBall nk) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨∅, by simp, by simp, by simp⟩
    | @insert b s hb ih =>
      intro hs
      obtain ⟨L, hL_disj, hL_sub, hL_eq⟩ := ih fun nk hnk ↦ hs nk (Finset.mem_insert_of_mem hnk)
      have hb_sub : canonBall b ⊆ U₀ := hs b (Finset.mem_insert_self b s)
      by_cases hex : ∃ b₀ ∈ L, canonBall b ⊆ canonBall b₀
      · rcases hex with ⟨b₀, hb₀, hbb₀⟩
        refine ⟨L, hL_disj, hL_sub, ?_⟩
        rw [Finset.set_biUnion_insert, ← hL_eq]
        exact (union_eq_right.mpr (hbb₀.trans (subset_biUnion_of_mem hb₀))).symm
      · push Not at hex
        let L' := L.filter (fun nk ↦ ¬ canonBall nk ⊆ canonBall b)
        refine ⟨insert b L', ?_, ?_, ?_⟩
        · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
          refine ⟨hL_disj.subset (Finset.filter_subset _ _), fun nk hnk _ ↦ ?_⟩
          have hnk_L : nk ∈ L := (Finset.mem_filter.mp hnk).1
          have hnk_not : ¬ canonBall nk ⊆ canonBall b := (Finset.mem_filter.mp hnk).2
          rcases htrichotomy b nk with hdisj | h1 | h2
          · exact hdisj
          · exact absurd h1 (hex nk hnk_L)
          · exact absurd h2 hnk_not
        · intro nk hnk
          rcases Finset.mem_insert.mp hnk with rfl | hnk'
          · exact hb_sub
          · exact hL_sub nk (Finset.mem_filter.mp hnk').1
        · rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert, ← hL_eq]
          ext x; simp only [L', mem_union, mem_iUnion, Finset.mem_filter]
          refine ⟨?_, ?_⟩
          · rintro (hx | ⟨nk, ⟨hnk, _⟩, hx⟩); exacts [Or.inl hx, Or.inr ⟨nk, hnk, hx⟩]
          · rintro (hx | ⟨nk, hnk, hx⟩)
            · exact Or.inl hx
            · by_cases hsub : canonBall nk ⊆ canonBall b
              · exact Or.inl (hsub hx)
              · exact Or.inr ⟨nk, ⟨hnk, hsub⟩, hx⟩
  let sN : Finset (ℕ × ℕ) :=
    (Finset.range N).biUnion fun m ↦
      match Encodable.decode₂ (ℕ × ℕ) m with
      | some nk => if canonBall nk ⊆ U₀ then {nk} else ∅
      | none => ∅
  have hsN_sub : ∀ nk ∈ sN, canonBall nk ⊆ U₀ := by
    intro nk hnk; rw [Finset.mem_biUnion] at hnk; rcases hnk with ⟨m, _, hm⟩
    cases hdec : Encodable.decode₂ (ℕ × ℕ) m with
    | none => simp [hdec] at hm
    | some nk' =>
      rw [hdec] at hm; dsimp only at hm; split_ifs at hm with hsub
      · rw [Finset.mem_singleton] at hm; rwa [hm]
      · simp at hm
  have hFN_eq : F N = ⋃ nk ∈ sN, canonBall nk := by
    ext x; simp only [F, sN, seqBall, mem_iUnion, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨m, hmN, hx⟩
      cases hdec : Encodable.decode₂ (ℕ × ℕ) m with
      | none => simp [hdec] at hx
      | some nk =>
        rw [hdec] at hx; dsimp only at hx; split_ifs at hx with hsub
        · refine ⟨nk, ⟨m, hmN, ?_⟩, hx⟩
          rw [hdec]; dsimp only
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hsub hnot]
          exact Finset.mem_singleton_self nk
        · simp at hx
    · rintro ⟨nk, ⟨m, hmN, hnk⟩, hx⟩
      refine ⟨m, hmN, ?_⟩
      cases hdec : Encodable.decode₂ (ℕ × ℕ) m with
      | none => simp [hdec] at hnk
      | some nk' =>
        rw [hdec] at hnk; dsimp only at hnk; split_ifs at hnk with hsub
        · rw [Finset.mem_singleton] at hnk; dsimp only
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hsub hnot, ← hnk]; exact hx
        · simp at hnk
  obtain ⟨L, hL_disj, hL_sub, hL_eq⟩ := hdisj_decomp sN hsN_sub
  have coeFn_finset_sum {ι : Type} [DecidableEq ι] (s : Finset ι)
      (g : ι → Lp ℂ 2 (integerAddHaar K)) :
      (⇑(∑ i ∈ s, g i)) =ᵐ[integerAddHaar K] fun x ↦ ∑ i ∈ s, (g i : K → ℂ) x := by
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℂ 2 (integerAddHaar K)] with x hx
      simp only [Finset.sum_empty]; rw [hx]; rfl
    | @insert a s ha ih =>
      filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with x hadd hsum
      rw [Finset.sum_insert ha, hadd, Pi.add_apply, hsum, Finset.sum_insert ha]
  have hball_mem_span : ∀ nk : ℕ × ℕ, canonBall nk ⊆ U₀ →
      ∀ (hmeas : MeasurableSet (canonBall nk)) (hfin : integerAddHaar K (canonBall nk) ≠ ∞),
      indicatorConstLp 2 hmeas hfin (1 : ℂ) ∈
        Submodule.span ℂ (Set.range (integerCharL2 hζ hπ)) := by
    intro ⟨n, k⟩ hnk_sub hmeas hfin
    set a : K := ((π ^ (k : ℤ) : Kˣ) : K) * cosetRep p c ζ π n
    have ha_mem : a ∈ canonBall (n, k) := ⟨0, zero_mem_valuationBall (k : ℤ), by simp [a]⟩
    have ha_int : a ∈ (𝒪[K] : Set K) := (hnk_sub ha_mem).2
    have hq_ne : ((p ^ c : ℂ) ^ k) ≠ 0 := by
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      exact pow_ne_zero k (pow_ne_zero c hp0)
    have h_eq_ind : indicatorConstLp 2 hmeas hfin (1 : ℂ) =
        (((p ^ c : ℂ) ^ k)⁻¹) •
          ∑ m ∈ Finset.range ((p ^ c) ^ k),
            star (charPairing hζ hπ (cosetRep p c ζ π m) a) • integerCharL2 hζ hπ m := by
      rw [Lp.ext_iff]
      have hterm_ae (m : ℕ) :
          (⇑(star (charPairing hζ hπ (cosetRep p c ζ π m) a) •
            integerCharL2 hζ hπ m)) =ᵐ[integerAddHaar K]
            fun x ↦ star (charPairing hζ hπ (cosetRep p c ζ π m) a) *
              charPairing hζ hπ (cosetRep p c ζ π m) x := by
        filter_upwards [Lp.coeFn_smul (star (charPairing hζ hπ (cosetRep p c ζ π m) a))
            (integerCharL2 hζ hπ m),
          MemLp.coeFn_toLp (integerCharMemLp hζ hπ m)] with x h1 h2
        rw [h1, Pi.smul_apply, integerCharL2, h2, smul_eq_mul]
      have hsum_ae : (⇑(∑ m ∈ Finset.range ((p ^ c) ^ k),
          star (charPairing hζ hπ (cosetRep p c ζ π m) a) •
            integerCharL2 hζ hπ m)) =ᵐ[integerAddHaar K]
          fun x ↦ ∑ m ∈ Finset.range ((p ^ c) ^ k),
            star (charPairing hζ hπ (cosetRep p c ζ π m) a) *
              charPairing hζ hπ (cosetRep p c ζ π m) x := by
        filter_upwards [coeFn_finset_sum (Finset.range ((p ^ c) ^ k))
            (fun m ↦ star (charPairing hζ hπ (cosetRep p c ζ π m) a) • integerCharL2 hζ hπ m),
          (ae_ball_iff (Finset.range ((p ^ c) ^ k)).countable_toSet).mpr
            fun m _ ↦ hterm_ae m] with x hx hterms
        rw [hx]; exact Finset.sum_congr rfl fun m hm ↦ hterms m hm
      filter_upwards
        [indicatorConstLp_coeFn (hs := hmeas) (hμs := hfin) (c := (1 : ℂ)),
        Lp.coeFn_smul (((p ^ c : ℂ) ^ k)⁻¹)
          (∑ m ∈ Finset.range ((p ^ c) ^ k),
            star (charPairing hζ hπ (cosetRep p c ζ π m) a) • integerCharL2 hζ hπ m),
        hsum_ae, ae_restrict_iff' hO_open.measurableSet |>.mpr
          (Filter.Eventually.of_forall fun x hx ↦ hx)] with x hx_ind hx_smul hx_sum hx_int
      rw [hx_ind, hx_smul, Pi.smul_apply, hx_sum, smul_eq_mul,
        sum_charPairing_cosetRep_range_pow hζ hπ k ha_int hx_int]
      by_cases hx_ball : x ∈ canonBall (n, k)
      · have hx_sub : x - a ∈ valuationBall K k := by
          simpa [canonBall, a, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using
            hx_ball
        rw [Set.indicator_of_mem hx_ball, ite_eq_left_iff.mpr fun h ↦ absurd hx_sub h,
          inv_mul_cancel₀ hq_ne]
      · have hx_sub : x - a ∉ valuationBall K k := by
          simpa [canonBall, a, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub] using
            hx_ball
        rw [Set.indicator_of_notMem hx_ball, ite_eq_right_iff.mpr fun h ↦ absurd h hx_sub,
          mul_zero]
    rw [h_eq_ind]
    exact Submodule.smul_mem _ (((p ^ c : ℂ) ^ k)⁻¹)
      (Submodule.sum_mem _ fun m _ ↦
        Submodule.smul_mem _ (star (charPairing hζ hπ (cosetRep p c ζ π m) a))
          (Submodule.subset_span ⟨m, rfl⟩))
  have hFN_meas : MeasurableSet (F N) := by
    rw [hFN_eq, ← hL_eq]
    exact Finset.measurableSet_biUnion L fun nk _ ↦ (hcanon_open nk).measurableSet
  have hFN_fin : integerAddHaar K (F N) ≠ ∞ :=
    ne_top_of_le_ne_top hU₀_fin (measure_mono (Set.iUnion₂_subset fun m _ ↦ hseq_sub m))
  have hFN_mem_span : indicatorConstLp 2 hFN_meas hFN_fin (1 : ℂ) ∈
      Submodule.span ℂ (Set.range (integerCharL2 hζ hπ)) := by
    have hsum_eq : indicatorConstLp 2 hFN_meas hFN_fin (1 : ℂ) =
        ∑ nk ∈ L.attach, indicatorConstLp 2 (hcanon_open nk.1).measurableSet
          (ne_top_of_le_ne_top hU₀_fin (measure_mono (hL_sub nk.1 nk.2))) (1 : ℂ) := by
      rw [Lp.ext_iff]
      have hcoe_sum := coeFn_finset_sum L.attach fun nk ↦
        indicatorConstLp 2 (hcanon_open nk.1).measurableSet
          (ne_top_of_le_ne_top hU₀_fin (measure_mono (hL_sub nk.1 nk.2))) (1 : ℂ)
      have hae_each : ∀ᵐ x ∂(integerAddHaar K), ∀ nk ∈ L.attach,
          (indicatorConstLp 2 (hcanon_open nk.1).measurableSet
            (ne_top_of_le_ne_top hU₀_fin (measure_mono (hL_sub nk.1 nk.2))) (1 : ℂ) : K → ℂ) x =
          (canonBall nk.1).indicator (fun _ ↦ (1 : ℂ)) x :=
        (ae_ball_iff L.attach.countable_toSet).mpr fun nk _ ↦ indicatorConstLp_coeFn
      filter_upwards
        [indicatorConstLp_coeFn (hs := hFN_meas) (hμs := hFN_fin) (c := (1 : ℂ)),
        hcoe_sum, hae_each] with x hx1 hx2 hx_each
      rw [hx1, hx2, hFN_eq, ← hL_eq]
      have hsum_ind : ∑ nk ∈ L.attach,
          (indicatorConstLp 2 (hcanon_open nk.1).measurableSet
            (ne_top_of_le_ne_top hU₀_fin (measure_mono (hL_sub nk.1 nk.2))) (1 : ℂ) : K → ℂ) x =
          ∑ nk ∈ L.attach, (canonBall nk.1).indicator (fun _ ↦ (1 : ℂ)) x :=
        Finset.sum_congr rfl fun nk hnk ↦ hx_each nk hnk
      rw [hsum_ind]
      by_cases hxF : x ∈ ⋃ nk ∈ L, canonBall nk
      · rw [Set.indicator_of_mem hxF]; simp only [mem_iUnion] at hxF
        rcases hxF with ⟨nk₀, hnk₀, hx_nk₀⟩
        symm
        rw [Finset.sum_eq_single ⟨nk₀, hnk₀⟩]
        · exact Set.indicator_of_mem hx_nk₀ _
        · intro nk _ hne
          have hne' : nk.1 ≠ nk₀ := fun h ↦ hne (Subtype.ext h)
          exact Set.indicator_of_notMem
            (Set.disjoint_left.mp (hL_disj hnk₀ nk.2 hne'.symm) hx_nk₀) _
        · intro hmem; exact absurd (Finset.mem_attach L ⟨nk₀, hnk₀⟩) hmem
      · rw [Set.indicator_of_notMem hxF]
        symm
        exact Finset.sum_eq_zero fun (nk : L) _ ↦
          Set.indicator_of_notMem (fun hx_nk ↦ hxF (Set.mem_biUnion nk.2 hx_nk)) _
    rw [hsum_eq]
    exact Submodule.sum_mem _ fun nk _ ↦ hball_mem_span nk.1 (hL_sub nk.1 nk.2) _ _
  refine ⟨indicatorConstLp 2 hFN_meas hFN_fin (1 : ℂ), hFN_mem_span, ?_⟩
  rw [dist_eq_norm, Lp.norm_def]
  have hnorm_ae : ∀ᵐ x ∂(integerAddHaar K),
      ‖(indicatorConstLp 2 hE₀_meas hE₀_fin (1 : ℂ) -
          indicatorConstLp 2 hFN_meas hFN_fin (1 : ℂ)) x‖ =
        ‖(symmDiff E₀ (F N)).indicator (fun _ ↦ (1 : ℂ)) x‖ := by
    filter_upwards [Lp.coeFn_sub (indicatorConstLp 2 hE₀_meas hE₀_fin (1 : ℂ))
        (indicatorConstLp 2 hFN_meas hFN_fin (1 : ℂ)),
      indicatorConstLp_coeFn (p := 2) (μ := integerAddHaar K) (hs := hE₀_meas)
        (hμs := hE₀_fin) (c := (1 : ℂ)),
      indicatorConstLp_coeFn (p := 2) (μ := integerAddHaar K) (hs := hFN_meas)
        (hμs := hFN_fin) (c := (1 : ℂ))] with x hsub hx1 hx2
    rw [hsub, Pi.sub_apply, hx1, hx2]
    by_cases hxE : x ∈ E₀ <;> by_cases hxF : x ∈ F N <;> simp [Set.mem_symmDiff, hxE, hxF]
  have help_eq : eLpNorm (⇑(indicatorConstLp 2 hE₀_meas hE₀_fin (1 : ℂ) -
        indicatorConstLp 2 hFN_meas hFN_fin (1 : ℂ))) 2 (integerAddHaar K) =
      integerAddHaar K (symmDiff E₀ (F N)) ^ ((1 : ℝ) / 2) := by
    have h1 : eLpNorm (⇑(indicatorConstLp 2 hE₀_meas hE₀_fin (1 : ℂ) -
          indicatorConstLp 2 hFN_meas hFN_fin (1 : ℂ))) 2 (integerAddHaar K) =
        eLpNorm ((symmDiff E₀ (F N)).indicator (fun _ ↦ (1 : ℂ))) 2 (integerAddHaar K) :=
      eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
        ((aestronglyMeasurable_const).indicator (hE₀_meas.symmDiff hFN_meas)) hnorm_ae
    rw [h1, eLpNorm_indicator_const (hE₀_meas.symmDiff hFN_meas).nullMeasurableSet
      (by norm_num) (by norm_num)]
    simp
  rw [help_eq, ← ENNReal.toReal_rpow]
  have hsymm_sub : symmDiff E₀ (F N) ⊆ (U₀ \ F N) ∪ (U \ E₀) := by
    intro x hx; rw [Set.mem_symmDiff] at hx
    rcases hx with ⟨hxE₀, hxF⟩ | ⟨hxF, hxE₀⟩
    · exact Or.inl ⟨⟨hE₀U hxE₀, hxE₀.2⟩, hxF⟩
    · have hxU₀ : x ∈ U₀ := by
        rw [hFN_eq, ← hL_eq] at hxF; simp only [mem_iUnion] at hxF
        rcases hxF with ⟨nk, hnk, hx_nk⟩; exact hL_sub nk hnk hx_nk
      exact Or.inr ⟨hxU₀.1, hxE₀⟩
  have hmeas_symm : integerAddHaar K (symmDiff E₀ (F N)) <
      ENNReal.ofReal ((ε / 2) ^ 2 + (ε / 2) ^ 2) := by
    refine lt_of_le_of_lt ((measure_mono hsymm_sub).trans (measure_union_le _ _)) ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.add_lt_add hFN_diff hU_diff
  have htoReal_lt : (integerAddHaar K (symmDiff E₀ (F N))).toReal <
      (ε / 2) ^ 2 + (ε / 2) ^ 2 := by
    have h1 := ENNReal.toReal_strict_mono
      (ENNReal.ofReal_ne_top : ENNReal.ofReal ((ε / 2) ^ 2 + (ε / 2) ^ 2) ≠ ∞) hmeas_symm
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hrpow_lt : ((integerAddHaar K (symmDiff E₀ (F N))).toReal) ^ ((1 : ℝ) / 2) < ε := by
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt ((integerAddHaar K (symmDiff E₀ (F N))).toReal)
      _ < Real.sqrt ((ε / 2) ^ 2 + (ε / 2) ^ 2) :=
          Real.sqrt_lt_sqrt ENNReal.toReal_nonneg htoReal_lt
      _ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
      _ = ε := Real.sqrt_sq hε.le
  simpa using hrpow_lt

/-- The complete orthonormal Hilbert basis $\{\chi_{u(n)}|_{\mathcal{O}_K} : n \in \mathbb{N}\}$
of $L^2(\mathcal{O}_K)$ (Section 2.1, line 70 & Section 2.2, line 130). -/
def integerCharHilbertBasis {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (integerAddHaar K)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_integerCharL2 hζ hπ) (by
    rw [← Submodule.orthogonal_closure,
      Submodule.dense_iff_topologicalClosure_eq_top.mp (dense_span_integerCharL2 hζ hπ)]
    exact Submodule.top_orthogonal_eq_bot)

@[simp]
theorem integerCharHilbertBasis_apply {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (n : ℕ) :
    integerCharHilbertBasis hζ hπ n = integerCharL2 hζ hπ n := by
  simp [integerCharHilbertBasis]

end

end L2IntegerBasisAndDiscreteFT

end Papers.arxiv_2110_11243
