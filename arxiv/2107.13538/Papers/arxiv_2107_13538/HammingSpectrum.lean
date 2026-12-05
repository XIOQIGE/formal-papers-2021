module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aleksandr Kutsenko, "On constructions and properties of self-dual generalized bent functions",
arXiv:2107.13538 (v1), https://arxiv.org/abs/2107.13538. Original paper copyright (c) 2021 the
author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2107_13538.Constructions

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic

/-!
# Hamming Distance Spectrum of (Anti-)Self-Dual Maiorana–McFarland Gbent Functions

This module formalizes Subsection 4.1 (*Hamming distance spectrum*) of Section 4
(``) of arXiv:2107.13538v1, proving from first
principles both the binary Maiorana–McFarland Hamming distance spectrum (Kutsenko 2018) and its
generalized counterpart for all even $q \ge 2$:

1. **Orthogonal matrix kernel bound over $\mathbb{F}_2$**:
   Every orthogonal matrix $M \in \mathcal{O}_k$ ($k \ge 1$) fixes the all-ones vector
   $\mathbf{1} = (1, \dots, 1) \in \mathbb{F}_2^k$, so
   $\dim_{\mathbb{F}_2} \ker(L_1 + L_2) \ge 1$ for all $L_1, L_2 \in \mathcal{O}_k$.
2. **Cycle permutation witnesses**:
   For every $r \in \{0, \dots, k - 1\}$, the permutation matrix $P_r \in \mathcal{O}_k$ of a cycle
   of length $r + 1$ satisfies $|\ker(I_k + P_r)| = 2^{k - r}$, realizing both signs
   $2^{2k - 1} \pm 2^{2k - 1 - r}$ within $\mathrm{SB}_{\mathcal{M}}^+(2k)$.
3. **Binary and generalized Hamming distance spectra (Subsection 4.1 Proposition)**:
   For every $k \ge 1$ and even $q \ge 2$,
   $$\mathrm{Sp}_H\bigl(\mathrm{SB}_{\mathcal{GM}^q}^+(2k) \cup
   \mathrm{SB}_{\mathcal{GM}^q}^-(2k)\bigr) =
   \mathrm{Sp}_H\bigl(\mathrm{SB}_{\mathcal{M}}^+(2k) \cup
   \mathrm{SB}_{\mathcal{M}}^-(2k)\bigr) =
   \{2^{2k - 1}\} \cup \bigcup_{r = 0}^{k - 1} \{2^{2k - 1} \pm 2^{2k - 1 - r}\},$$
   and every distance in this set is attained.

## Main declarations

- `Papers.arxiv_2107_13538.hammingSpectrumSet`, `Papers.arxiv_2107_13538.hammingSpectrum`:
  Hamming distance spectrum set and pairwise Hamming spectrum functional.
- `Papers.arxiv_2107_13538.hammingDist_selfDual_antiSelfDual_bool`: cross-parity Boolean Hamming
  distance $2^{n - 1}$.
- `Papers.arxiv_2107_13538.exists_selfDualMM_bool_hammingDist`: explicit attainment of $2^{2k - 1}
  \pm 2^{2k - 1 - r}$ within $\mathrm{SB}_{\mathcal{M}}^+(2k)$.
- `Papers.arxiv_2107_13538.hammingSpectrum_bool_mm`: binary Maiorana–McFarland Hamming spectrum.
- `Papers.arxiv_2107_13538.mem_genMM_iff_exists_bool_lift`: lift decomposition $f = \frac{q}{2} h
  + d$ for $f \in \mathrm{SB}_{\mathcal{GM}^q}^\pm(2k)$.
- `Papers.arxiv_2107_13538.hammingSpectrum_gen_mm_eq_bool`: Subsection 4.1 Proposition.

## Source correspondence

Section 4 (``), lines 382–410 (binary spectrum
and Subsection 4.1 Proposition) of Aleksandr Kutsenko, *On constructions and properties of
self-dual generalized bent functions* (`arXiv:2107.13538v1`).

## Formalization Notes

None for Subsection 4.1.
-/

@[expose] public section

namespace Papers.arxiv_2107_13538

open scoped BigOperators Matrix ComplexConjugate

/-! ### Binary Maiorana–McFarland Hamming Distance Spectrum -/

/-- For two Boolean functions $h_1, h_2 : \mathbb{F}_2^n \to \mathbb{Z}_2$,
$\sum_{x \in \mathbb{F}_2^n} \omega_2^{h_1(x)} \overline{\omega_2^{h_2(x)}} =
2^n - 2 \cdot \mathrm{dist}_H(h_1, h_2)$. -/
lemma sum_sign_bool_diff_eq {n : ℕ} (h₁ h₂ : GenBoolFun n 2) :
    (∑ x : Fin n → ZMod 2, signFun h₁ x * conj (signFun h₂ x)) =
      ((2 : ℂ) ^ n - 2 * (hammingDist h₁ h₂ : ℂ)) := by
  have h2 : omega 2 = -1 := by
    simpa using omega_pow_half (by decide : 0 < 2) (by decide : Even 2)
  have hterm : ∀ x : Fin n → ZMod 2,
      signFun h₁ x * conj (signFun h₂ x) = if h₁ x = h₂ x then 1 else -1 := by
    intro x
    rw [signFun_def, signFun_def, h2, map_pow, map_neg, map_one]
    rcases zmod2_eq_zero_or_one (h₁ x) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (h₂ x) with hb | hb <;>
      rw [ha, hb] <;> simp [ZMod.val_one, show (1 : ZMod 2) ≠ 0 by decide]
  simp_rw [hterm]
  classical
  have hpart :
      (∑ x : Fin n → ZMod 2, (if h₁ x = h₂ x then (1 : ℂ) else -1)) =
        (∑ x : Fin n → ZMod 2, ((1 : ℂ) - if h₁ x ≠ h₂ x then 2 else 0)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : h₁ x = h₂ x
    · simp [h]
    · simp [h]; norm_num
  rw [hpart, Finset.sum_sub_distrib]
  have hcard : (∑ _ : Fin n → ZMod 2, (1 : ℂ)) = (2 : ℂ) ^ n := by
    simp [Fintype.card_pi]
  have hdist : (∑ x : Fin n → ZMod 2, (if h₁ x ≠ h₂ x then (2 : ℂ) else 0)) =
      2 * (hammingDist h₁ h₂ : ℂ) := by
    rw [hammingDist, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  rw [hcard, hdist]

/-- Any self-dual Boolean bent function $h_1 \in \mathrm{SB}_2^+(n)$ and anti-self-dual Boolean
bent function $h_2 \in \mathrm{SB}_2^-(n)$ lie at exact Hamming distance $2^{n - 1}$ ($n \ge 1$). -/
theorem hammingDist_selfDual_antiSelfDual_bool {n : ℕ} (hn : 1 ≤ n)
    {h₁ h₂ : GenBoolFun n 2} (hh₁ : IsSelfDualGbent h₁) (hh₂ : IsAntiSelfDualGbent h₂) :
    hammingDist h₁ h₂ = 2 ^ (n - 1) := by
  have hpos := isSelfDualGbent_iff_normHadamard.mp hh₁
  have hneg := (isAntiSelfDualGbent_iff_normHadamard (by decide : Even 2)).mp hh₂
  have horth : (∑ x : Fin n → ZMod 2, signFun h₁ x * conj (signFun h₂ x)) = 0 := by
    have h1 := normHadamard_selfAdjoint (signFun h₁) (signFun h₂)
    rw [hpos, hneg] at h1
    simp only [Pi.neg_apply, map_neg, mul_neg, Finset.sum_neg_distrib] at h1
    have h2 : (2 : ℂ) * ∑ x : Fin n → ZMod 2, signFun h₁ x * conj (signFun h₂ x) = 0 := by
      linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  rw [sum_sign_bool_diff_eq] at horth
  have hnat : 2 * hammingDist h₁ h₂ = 2 ^ n := by
    have hc : (2 * (hammingDist h₁ h₂ : ℂ)) = (2 : ℂ) ^ n := by linear_combination -horth
    exact_mod_cast hc
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  omega

/-- Every orthogonal matrix $M \in \mathcal{O}_k$ over $\mathbb{F}_2$ fixes the all-ones vector
$\mathbf{1} = (1, \dots, 1)$. -/
lemma orth_mulVec_allOnes {k : ℕ} {M : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hM : M ∈ Matrix.orthogonalGroup (Fin k) (ZMod 2)) :
    M.mulVec (fun _ ↦ 1) = fun _ ↦ 1 := by
  have hMMT : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin k) (ZMod 2)).mp hM
  funext i
  have hdiag : (M * Mᵀ) i i = 1 := by rw [hMMT, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at hdiag
  simp only [Matrix.transpose_apply] at hdiag
  have hsq : ∀ a : ZMod 2, a * a = a := fun a ↦ by
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide
  simp_rw [hsq] at hdiag
  simp only [Matrix.mulVec, dotProduct, mul_one]
  exact hdiag

/-- For $k \ge 1$ and $L_1, L_2 \in \mathcal{O}_k$, the kernel of $(L_1 + L_2)$ contains
$L_2^{\mathrm{T}} \mathbf{1} \ne 0$, so its $\mathbb{F}_2$-dimension is at least $1$. -/
lemma one_le_finrank_ker_add_orth {k : ℕ} (hk : 1 ≤ k)
    {L₁ L₂ : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hL₁ : L₁ ∈ Matrix.orthogonalGroup (Fin k) (ZMod 2))
    (hL₂ : L₂ ∈ Matrix.orthogonalGroup (Fin k) (ZMod 2)) :
    1 ≤ Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin (L₁ + L₂))) := by
  let ones : Fin k → ZMod 2 := fun _ ↦ 1
  let v : Fin k → ZMod 2 := L₂ᵀ.mulVec ones
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 : L₂.mulVec v = 0 := by rw [hv0, Matrix.mulVec_zero]
    have h2 : L₂.mulVec v = ones := orth_mulVec_transpose hL₂ ones
    have h3 : ones ⟨0, by omega⟩ = 0 := congrFun (h2.symm.trans h1) ⟨0, by omega⟩
    exact absurd h3 (by decide)
  have hv_ker : v ∈ LinearMap.ker (Matrix.mulVecLin (L₁ + L₂)) := by
    change (L₁ + L₂).mulVec v = 0
    rw [Matrix.add_mulVec]
    have h2 : L₂.mulVec v = ones := orth_mulVec_transpose hL₂ ones
    have hL2T : L₂ᵀ ∈ Matrix.orthogonalGroup (Fin k) (ZMod 2) := by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
      exact (Matrix.mem_orthogonalGroup_iff' (Fin k) (ZMod 2)).mp hL₂
    have hprod : L₁ * L₂ᵀ ∈ Matrix.orthogonalGroup (Fin k) (ZMod 2) :=
      Submonoid.mul_mem _ hL₁ hL2T
    have h1 : L₁.mulVec v = ones := by
      change L₁.mulVec (L₂ᵀ.mulVec ones) = ones
      rw [Matrix.mulVec_mulVec]
      exact orth_mulVec_allOnes hprod
    rw [h1, h2, add_self_zmod2_vec]
  have hpos : 0 < Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin (L₁ + L₂))) := by
    apply Module.finrank_pos_iff.mpr
    exact ⟨⟨v, hv_ker⟩, 0, fun h ↦ hv_ne (congrArg Subtype.val h)⟩
  omega

/-- Binary character sum over an affine fiber $\{y \in \mathbb{F}_2^k \mid A y = u\}$:
either $0$, or $\pm 2^s$ where $s = \dim_{\mathbb{F}_2} \ker A$. -/
private lemma sum_walshChar_affine_fiber {k : ℕ} (A : Matrix (Fin k) (Fin k) (ZMod 2))
    (u v : Fin k → ZMod 2) :
    let s := Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin A))
    (∑ y : Fin k → ZMod 2, if A.mulVec y = u then walshChar v y else 0) = 0 ∨
    (∑ y : Fin k → ZMod 2, if A.mulVec y = u then walshChar v y else 0) = (2 : ℂ) ^ s ∨
    (∑ y : Fin k → ZMod 2, if A.mulVec y = u then walshChar v y else 0) = -((2 : ℂ) ^ s) := by
  intro s
  classical
  by_cases hex : ∃ y₀ : Fin k → ZMod 2, A.mulVec y₀ = u
  · rcases hex with ⟨y₀, hy₀⟩
    let K := LinearMap.ker (Matrix.mulVecLin A)
    have hcardK : Fintype.card K = 2 ^ s := by
      have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := K)
      rw [ZMod.card] at hc
      simpa only [Nat.card_eq_fintype_card] using hc
    have hshift :
        (∑ y : Fin k → ZMod 2, if A.mulVec y = u then walshChar v y else 0) =
          walshChar v y₀ * ∑ z : Fin k → ZMod 2, if z ∈ K then walshChar v z else 0 := by
      rw [← Equiv.sum_comp (Equiv.addRight y₀)
        (fun y ↦ if A.mulVec y = u then walshChar v y else 0)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      change (if A.mulVec (z + y₀) = u then walshChar v (z + y₀) else 0) = _
      have hcond : A.mulVec (z + y₀) = u ↔ z ∈ K := by
        rw [Matrix.mulVec_add, hy₀]
        change A.mulVec z + u = u ↔ A.mulVec z = 0
        constructor
        · intro h
          have h1 : A.mulVec z + u + u = u + u := congrArg (· + u) h
          rw [add_assoc, add_self_zmod2_vec, add_zero] at h1
          exact h1
        · intro h; rw [h, zero_add]
      by_cases hz : z ∈ K
      · simp only [hcond.mpr hz, hz, ↓reduceIte, walshChar_add_right, mul_comm]
      · simp only [mt hcond.mp hz, hz, ↓reduceIte, mul_zero]
    have hKsum :
        (∑ z : Fin k → ZMod 2, if z ∈ K then walshChar v z else 0) = 0 ∨
        (∑ z : Fin k → ZMod 2, if z ∈ K then walshChar v z else 0) = (2 : ℂ) ^ s := by
      by_cases hall : ∀ z ∈ K, walshChar v z = 1
      · right
        have h1 : (∑ z : Fin k → ZMod 2, if z ∈ K then walshChar v z else 0) =
            ((Finset.univ.filter (fun z : Fin k → ZMod 2 ↦ z ∈ K)).card : ℂ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          by_cases hz : z ∈ K
          · simp [hz, hall z hz]
          · simp [hz]
        rw [h1, ← Fintype.card_subtype, hcardK, Nat.cast_pow, Nat.cast_ofNat]
      · left
        push Not at hall
        rcases hall with ⟨z₀, hz₀K, hz₀_ne⟩
        have hz₀_val : walshChar v z₀ = -1 := by
          rw [walshChar_def] at hz₀_ne ⊢
          rcases zmod2_eq_zero_or_one (v ⬝ᵥ z₀) with h0 | h1
          · rw [h0] at hz₀_ne; simp at hz₀_ne
          · rw [h1, ZMod.val_one, pow_one]
        have htr : (∑ z : Fin k → ZMod 2, if z ∈ K then walshChar v z else 0) =
            ∑ z : Fin k → ZMod 2, if z + z₀ ∈ K then walshChar v (z + z₀) else 0 :=
          (Equiv.sum_comp (Equiv.addRight z₀)
            (fun z ↦ if z ∈ K then walshChar v z else 0)).symm
        have hneg : (∑ z : Fin k → ZMod 2, if z + z₀ ∈ K then walshChar v (z + z₀) else 0) =
            -(∑ z : Fin k → ZMod 2, if z ∈ K then walshChar v z else 0) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          have hmem : z + z₀ ∈ K ↔ z ∈ K := by
            constructor
            · intro h
              have := K.add_mem h hz₀K
              simpa only [add_assoc, add_self_zmod2_vec, add_zero] using this
            · intro h; exact K.add_mem h hz₀K
          by_cases hz : z ∈ K
          · simp [hmem.mpr hz, hz, walshChar_add_right, hz₀_val]
          · simp [mt hmem.mp hz, hz]
        set S_K := ∑ z : Fin k → ZMod 2, if z ∈ K then walshChar v z else 0
        have heq : S_K = -S_K := htr.trans hneg
        have h2 : (2 : ℂ) * S_K = 0 := by linear_combination heq
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rcases hKsum with h0 | hpow
    · left; rw [hshift, h0, mul_zero]
    · right
      rw [hshift, hpow]
      rcases zmod2_eq_zero_or_one (v ⬝ᵥ y₀) with h0 | h1
      · left; rw [walshChar_def, h0, ZMod.val_zero, pow_zero, one_mul]
      · right; rw [walshChar_def, h1, ZMod.val_one, pow_one, neg_one_mul]
  · left
    push Not at hex
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    simp [hex y]

/-- The Hamming distance spectrum set in $2k$ variables:
$\{2^{2k - 1}\} \cup \bigcup_{r = 0}^{k - 1} \{2^{2k - 1} + 2^{2k - 1 - r},\;
2^{2k - 1} - 2^{2k - 1 - r}\}$. -/
def hammingSpectrumSet (k : ℕ) : Set ℕ :=
  {2 ^ (2 * k - 1)} ∪
    ⋃ r ∈ Finset.range k,
      ({2 ^ (2 * k - 1) + 2 ^ (2 * k - 1 - r), 2 ^ (2 * k - 1) - 2 ^ (2 * k - 1 - r)} : Set ℕ)

/-- The set of all pairwise Hamming distances $\mathrm{Sp}_H(S) = \{\mathrm{dist}_H(f_1, f_2)
\mid f_1, f_2 \in S\}$ on a subset $S \subseteq \mathcal{GF}_n^q$. -/
def hammingSpectrum {n q : ℕ} (S : Set (GenBoolFun n q)) : Set ℕ :=
  {d | ∃ f₁ ∈ S, ∃ f₂ ∈ S, hammingDist f₁ f₂ = d}

/-- For any $k \ge 1$, $L_1, L_2 \in \mathcal{O}_k$, $b_1, b_2 \in \mathbb{F}_2^k$, and
$d_1, d_2 \in \mathbb{Z}_2$, the Hamming distance between `genMMParamFun L₁ b₁ d₁` and
`genMMParamFun L₂ b₂ d₂` belongs to `hammingSpectrumSet k`. -/
private lemma hammingDist_genMMParamFun_mem {k : ℕ} (hk : 1 ≤ k)
    {L₁ L₂ : Matrix (Fin k) (Fin k) (ZMod 2)}
    (hL₁ : L₁ ∈ Matrix.orthogonalGroup (Fin k) (ZMod 2))
    (hL₂ : L₂ ∈ Matrix.orthogonalGroup (Fin k) (ZMod 2))
    (b₁ b₂ : Fin k → ZMod 2) (d₁ d₂ : ZMod 2) :
    hammingDist (genMMParamFun L₁ b₁ d₁) (genMMParamFun L₂ b₂ d₂) ∈ hammingSpectrumSet k := by
  classical
  have h2k : k + k = 2 * k := by ring
  let A := L₁ + L₂
  let u := L₁.mulVec b₁ + L₂.mulVec b₂
  let v := b₁ + b₂
  let c := d₁ + d₂
  let s := Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin A))
  have hs_ge : 1 ≤ s := one_le_finrank_ker_add_orth hk hL₁ hL₂
  have hs_le : s ≤ k := by
    have hle := Submodule.finrank_le (LinearMap.ker (Matrix.mulVecLin A))
    simpa [Module.finrank_fin_fun] using hle
  have hsum_eval :
      (∑ z : Fin (k + k) → ZMod 2,
          signFun (genMMParamFun L₁ b₁ d₁) z * conj (signFun (genMMParamFun L₂ b₂ d₂) z)) =
        (-1 : ℂ) ^ c.val * (2 : ℂ) ^ k *
          ∑ y : Fin k → ZMod 2, if A.mulVec y = u then walshChar v y else 0 := by
    have hom2 : omega 2 = -1 := by
      simpa using omega_pow_half (by decide : 0 < 2) (by decide : Even 2)
    rw [← Equiv.sum_comp (splitHalfEquiv k), Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hpt : ∀ x : Fin k → ZMod 2,
        signFun (genMMParamFun L₁ b₁ d₁) (splitHalfEquiv k (x, y)) *
          conj (signFun (genMMParamFun L₂ b₂ d₂) (splitHalfEquiv k (x, y))) =
        (-1 : ℂ) ^ c.val * walshChar v y * walshChar x (A.mulVec y + u) := by
      intro x
      rw [signFun_def, signFun_def, conj_omega_pow_zmod, ← omega_pow_zmod_add, hom2]
      have hdiff :
          genMMParamFun L₁ b₁ d₁ (splitHalfEquiv k (x, y)) +
            (-genMMParamFun L₂ b₂ d₂ (splitHalfEquiv k (x, y))) =
          x ⬝ᵥ (A.mulVec y + u) + v ⬝ᵥ y + c := by
        rw [genMMParamFun_split, genMMParamFun_split]
        have h2div : ((2 / 2 : ℕ) : ZMod 2) = 1 := by decide
        have hval_cast : ∀ a : ZMod 2, (a.val : ZMod 2) = a := fun a ↦ by
          rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide
        have hneg2 : ∀ a : ZMod 2, -a = a := fun a ↦ by
          rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide
        rw [h2div, one_mul, one_mul, one_mul, one_mul, hval_cast, hval_cast, hval_cast,
          hval_cast, hneg2]
        dsimp only [A, u, v, c]
        rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.add_mulVec, dotProduct_add,
          dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_add, add_dotProduct]
        ring
      rw [hdiff, neg_one_pow_zmod2_add, neg_one_pow_zmod2_add, walshChar_def, walshChar_def]
      ring
    simp_rw [hpt, ← Finset.mul_sum, sum_walshChar]
    have hcond : A.mulVec y + u = 0 ↔ A.mulVec y = u := by
      constructor
      · intro h
        have h1 : A.mulVec y + u + u = 0 + u := congrArg (· + u) h
        rw [add_assoc, add_self_zmod2_vec, add_zero, zero_add] at h1
        exact h1
      · intro h; rw [h, add_self_zmod2_vec]
    by_cases hy : A.mulVec y = u
    · have h0 : A.mulVec y + u = 0 := hcond.mpr hy
      rw [h0]
      simp only [hy, ↓reduceIte]
      ring
    · have hne0 : A.mulVec y + u ≠ 0 := mt hcond.mp hy
      simp only [hne0, hy, ↓reduceIte]
      ring
  rw [sum_sign_bool_diff_eq] at hsum_eval
  have hpow2k : 2 ^ (k + k) = 2 * 2 ^ (2 * k - 1) := by
    rw [h2k]
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ, mul_comm]
  have hpow_ks : 2 ^ (k + s) = 2 * 2 ^ (2 * k - 1 - (k - s)) := by
    conv_lhs => rw [show k + s = (2 * k - 1 - (k - s)) + 1 by omega, pow_succ, mul_comm]
  rcases sum_walshChar_affine_fiber A u v with h0 | hpos | hneg
  · rw [h0, mul_zero] at hsum_eval
    have hd : 2 * hammingDist (genMMParamFun L₁ b₁ d₁) (genMMParamFun L₂ b₂ d₂) =
        2 ^ (k + k) := by
      have hc : (2 * (hammingDist (genMMParamFun L₁ b₁ d₁) (genMMParamFun L₂ b₂ d₂) : ℂ)) =
          (2 : ℂ) ^ (k + k) := by linear_combination -hsum_eval
      exact_mod_cast hc
    left; simp only [Set.mem_singleton_iff]; omega
  · rw [hpos] at hsum_eval
    right
    rw [Set.mem_iUnion₂]
    refine ⟨k - s, Finset.mem_range.mpr (by omega), ?_⟩
    rcases zmod2_eq_zero_or_one c with hc0 | hc1
    · rw [hc0, ZMod.val_zero, pow_zero, one_mul, ← pow_add] at hsum_eval
      have hnat : 2 * hammingDist (genMMParamFun L₁ b₁ d₁) (genMMParamFun L₂ b₂ d₂) +
          2 ^ (k + s) = 2 ^ (k + k) := by
        have hc : (2 * (hammingDist (genMMParamFun L₁ b₁ d₁) (genMMParamFun L₂ b₂ d₂) : ℂ)) +
            (2 : ℂ) ^ (k + s) = (2 : ℂ) ^ (k + k) := by linear_combination -hsum_eval
        exact_mod_cast hc
      right; simp only [Set.mem_singleton_iff]; omega
    · rw [hc1, ZMod.val_one, pow_one, neg_one_mul, neg_mul, ← pow_add] at hsum_eval
      have hnat : 2 * hammingDist (genMMParamFun L₁ b₁ d₁) (genMMParamFun L₂ b₂ d₂) =
          2 ^ (k + k) + 2 ^ (k + s) := by
        have hc : (2 * (hammingDist (genMMParamFun L₁ b₁ d₁) (genMMParamFun L₂ b₂ d₂) : ℂ)) =
            (2 : ℂ) ^ (k + k) + (2 : ℂ) ^ (k + s) := by linear_combination -hsum_eval
        exact_mod_cast hc
      left; omega
  · rw [hneg] at hsum_eval
    right
    rw [Set.mem_iUnion₂]
    refine ⟨k - s, Finset.mem_range.mpr (by omega), ?_⟩
    rcases zmod2_eq_zero_or_one c with hc0 | hc1
    · rw [hc0, ZMod.val_zero, pow_zero, one_mul, mul_neg, ← pow_add] at hsum_eval
      have hnat : 2 * hammingDist (genMMParamFun L₁ b₁ d₁) (genMMParamFun L₂ b₂ d₂) =
          2 ^ (k + k) + 2 ^ (k + s) := by
        have hc : (2 * (hammingDist (genMMParamFun L₁ b₁ d₁) (genMMParamFun L₂ b₂ d₂) : ℂ)) =
            (2 : ℂ) ^ (k + k) + (2 : ℂ) ^ (k + s) := by linear_combination -hsum_eval
        exact_mod_cast hc
      left; omega
    · rw [hc1, ZMod.val_one, pow_one] at hsum_eval
      have hpos' : (-1 : ℂ) * (2 : ℂ) ^ k * -((2 : ℂ) ^ s) = (2 : ℂ) ^ (k + s) := by
        rw [pow_add]; ring
      rw [hpos'] at hsum_eval
      have hnat : 2 * hammingDist (genMMParamFun L₁ b₁ d₁) (genMMParamFun L₂ b₂ d₂) +
          2 ^ (k + s) = 2 ^ (k + k) := by
        have hc : (2 * (hammingDist (genMMParamFun L₁ b₁ d₁) (genMMParamFun L₂ b₂ d₂) : ℂ)) +
            (2 : ℂ) ^ (k + s) = (2 : ℂ) ^ (k + k) := by linear_combination -hsum_eval
        exact_mod_cast hc
      right; simp only [Set.mem_singleton_iff]; omega

/-- Cycle permutation $\sigma_r$ on `Fin k` ($r < k$): cycles $0 \mapsto 1 \mapsto \dots \mapsto r
\mapsto 0$ and fixes $j > r$. -/
def cyclePrefixPerm {k : ℕ} (r : ℕ) (hr : r < k) : Equiv.Perm (Fin k) where
  toFun i :=
    if _ : i.val ≤ r then
      if _ : i.val < r then ⟨i.val + 1, by omega⟩ else ⟨0, by omega⟩
    else i
  invFun i :=
    if _ : i.val ≤ r then
      if _ : i.val = 0 then ⟨r, hr⟩ else ⟨i.val - 1, by omega⟩
    else i
  left_inv i := by
    dsimp only
    by_cases h1 : i.val ≤ r
    · by_cases h2 : i.val < r
      · simp only [h1, h2, ↓reduceDIte]
        have h3 : i.val + 1 ≤ r := by omega
        have h4 : i.val + 1 ≠ 0 := by omega
        simp only [h3, h4, ↓reduceDIte]
        exact Fin.ext (by simp)
      · have heq : i.val = r := by omega
        simp only [h1, h2, ↓reduceDIte, Nat.zero_le]
        exact Fin.ext heq.symm
    · simp only [h1, ↓reduceDIte]
  right_inv i := by
    dsimp only
    by_cases h1 : i.val ≤ r
    · by_cases h2 : i.val = 0
      · simp only [h2, Nat.zero_le, ↓reduceDIte]
        have h3 : (⟨r, hr⟩ : Fin k).val ≤ r := le_rfl
        have h4 : ¬ ((⟨r, hr⟩ : Fin k).val < r) := lt_irrefl r
        simp only [h3, h4, ↓reduceDIte]
        exact Fin.ext h2.symm
      · simp only [h1, h2, ↓reduceDIte]
        have h3 : i.val - 1 ≤ r := by omega
        have h4 : i.val - 1 < r := by omega
        simp only [h3, h4, ↓reduceDIte]
        apply Fin.ext
        change i.val - 1 + 1 = i.val
        omega
    · simp only [h1, ↓reduceDIte]

/-- Evaluation of `cyclePrefixPerm`. -/
lemma cyclePrefixPerm_apply {k : ℕ} (r : ℕ) (hr : r < k) (i : Fin k) :
    cyclePrefixPerm r hr i =
      if _ : i.val ≤ r then
        if _ : i.val < r then ⟨i.val + 1, by omega⟩ else ⟨0, by omega⟩
      else i :=
  rfl

/-- Permutation matrix $P_\sigma$ over $\mathbb{F}_2$ associated to $\sigma \in S_k$:
$(P_\sigma y)_i = y_{\sigma(i)}$. -/
def permOrthMatrix {k : ℕ} (σ : Equiv.Perm (Fin k)) : Matrix (Fin k) (Fin k) (ZMod 2) :=
  Matrix.of fun i j ↦ if j = σ i then 1 else 0

/-- `permOrthMatrix σ` acts by `(permOrthMatrix σ).mulVec y i = y (σ i)`. -/
@[simp, grind =]
lemma permOrthMatrix_mulVec {k : ℕ} (σ : Equiv.Perm (Fin k)) (y : Fin k → ZMod 2) (i : Fin k) :
    (permOrthMatrix σ).mulVec y i = y (σ i) := by
  simp only [permOrthMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Every permutation matrix belongs to $\mathcal{O}_k$. -/
lemma permOrthMatrix_mem_orthogonalGroup {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    permOrthMatrix σ ∈ Matrix.orthogonalGroup (Fin k) (ZMod 2) := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [permOrthMatrix, Matrix.transpose_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro l _ hl; simp [hl]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hl : l = σ i
    · have hl2 : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
      simp [hl, hl2]
    · simp [hl]

/-- For $0 \le r < k$, a vector $y \in \mathbb{F}_2^k$ satisfies
$(I_k + P_{\sigma_r}) y = 0$ if and only if $y_0 = y_1 = \dots = y_r$. -/
private lemma ker_one_add_cyclePrefixPerm_iff {k : ℕ} {r : ℕ} (hr : r < k)
    (y : Fin k → ZMod 2) :
    ((1 : Matrix (Fin k) (Fin k) (ZMod 2)) + permOrthMatrix (cyclePrefixPerm r hr)).mulVec y = 0 ↔
      ∀ i : Fin k, i.val ≤ r → y i = y ⟨0, by omega⟩ := by
  have hstep :
      ((1 : Matrix (Fin k) (Fin k) (ZMod 2)) +
          permOrthMatrix (cyclePrefixPerm r hr)).mulVec y = 0 ↔
        ∀ i : Fin k, y i = y (cyclePrefixPerm r hr i) := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, funext_iff]
    refine forall_congr' fun i ↦ ?_
    rw [Pi.add_apply, Pi.zero_apply, permOrthMatrix_mulVec]
    constructor
    · intro h
      have h1 : y i + y (cyclePrefixPerm r hr i) + y (cyclePrefixPerm r hr i) =
          0 + y (cyclePrefixPerm r hr i) := congrArg (· + y (cyclePrefixPerm r hr i)) h
      rcases zmod2_eq_zero_or_one (y (cyclePrefixPerm r hr i)) with h0 | h1'
      · simpa [h0] using h1
      · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
        simpa [add_assoc, h1', h11] using h1
    · intro h
      rw [h]
      rcases zmod2_eq_zero_or_one (y (cyclePrefixPerm r hr i)) with h0 | h1'
      · rw [h0]; decide
      · rw [h1']; decide
  rw [hstep]
  constructor
  · intro hall i hi
    have hind : ∀ m : ℕ, (hm : m ≤ r) → y ⟨m, by omega⟩ = y ⟨0, by omega⟩ := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m ih =>
        intro hm
        have hm' : m < r := by omega
        have hm_le : m ≤ r := by omega
        have heq := hall ⟨m, by omega⟩
        have hcyc : cyclePrefixPerm r hr ⟨m, by omega⟩ = ⟨m + 1, by omega⟩ := by
          rw [cyclePrefixPerm_apply]
          simp only [hm_le, hm', ↓reduceDIte]
        rw [hcyc] at heq
        rw [← heq, ih hm_le]
    exact hind i.val hi
  · intro hconst i
    by_cases h1 : i.val ≤ r
    · by_cases h2 : i.val < r
      · have hcyc : cyclePrefixPerm r hr i = ⟨i.val + 1, by omega⟩ := by
          rw [cyclePrefixPerm_apply]
          simp only [h1, h2, ↓reduceDIte]
        have h1' : (⟨i.val + 1, by omega⟩ : Fin k).val ≤ r := by simp; omega
        rw [hcyc, hconst i h1, hconst ⟨i.val + 1, by omega⟩ h1']
      · have hcyc : cyclePrefixPerm r hr i = ⟨0, by omega⟩ := by
          rw [cyclePrefixPerm_apply]
          simp only [h1, h2, ↓reduceDIte]
        rw [hcyc, hconst i h1]
    · have hcyc : cyclePrefixPerm r hr i = i := by
        rw [cyclePrefixPerm_apply]
        simp only [h1, ↓reduceDIte]
      rw [hcyc]

/-- Explicit cardinality of $\{y \in \mathbb{F}_2^k \mid (I_k + P_{\sigma_r}) y = 0\}$ is
$2^{k - r}$ for every $r < k$. -/
private lemma card_ker_one_add_cyclePrefixPerm {k : ℕ} {r : ℕ} (hr : r < k) :
    (Finset.univ.filter fun y : Fin k → ZMod 2 ↦
      ((1 : Matrix (Fin k) (Fin k) (ZMod 2)) +
        permOrthMatrix (cyclePrefixPerm r hr)).mulVec y = 0).card = 2 ^ (k - r) := by
  let S := {y : Fin k → ZMod 2 // ∀ i : Fin k, i.val ≤ r → y i = y ⟨0, by omega⟩}
  let e : S ≃ ZMod 2 × (Fin (k - 1 - r) → ZMod 2) :=
    { toFun := fun y ↦ (y.1 ⟨0, by omega⟩, fun j ↦ y.1 ⟨r + 1 + j.val, by omega⟩)
      invFun := fun p ↦
        ⟨fun i ↦ if _ : i.val ≤ r then p.1 else p.2 ⟨i.val - (r + 1), by omega⟩,
          fun i hi ↦ by simp [hi]⟩
      left_inv := fun y ↦ by
        apply Subtype.ext
        funext i
        dsimp only
        by_cases hi : i.val ≤ r
        · simp only [hi, ↓reduceDIte]
          exact (y.2 i hi).symm
        · simp only [hi, ↓reduceDIte]
          exact congrArg y.1 (Fin.ext (by simp; omega))
      right_inv := fun p ↦ by
        rcases p with ⟨a, f⟩
        refine Prod.ext ?_ (funext fun j ↦ ?_)
        · simp
        · dsimp only
          have hnot : ¬ (r + 1 + j.val ≤ r) := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg f (Fin.ext (by simp)) }
  have hcardS : Fintype.card S = 2 ^ (k - r) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ZMod.card]
    have hexp : k - 1 - r + 1 = k - r := by omega
    rw [← pow_succ', hexp]
  have hfilt :
      (Finset.univ.filter fun y : Fin k → ZMod 2 ↦
        ((1 : Matrix (Fin k) (Fin k) (ZMod 2)) +
          permOrthMatrix (cyclePrefixPerm r hr)).mulVec y = 0) =
      Finset.univ.filter (fun y : Fin k → ZMod 2 ↦
        ∀ i : Fin k, i.val ≤ r → y i = y ⟨0, by omega⟩) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ker_one_add_cyclePrefixPerm_iff]
  rw [hfilt, ← Fintype.card_subtype]
  exact hcardS

/-- Explicit attainment of both $2^{2k - 1} - 2^{2k - 1 - r}$ and $2^{2k - 1} + 2^{2k - 1 - r}$
within $\mathrm{SB}_{\mathcal{M}}^+(2k)$ for every $0 \le r < k$. -/
theorem exists_selfDualMM_bool_hammingDist {k : ℕ} {r : ℕ} (hr : r < k) :
    (∃ h₁ ∈ selfDualMMSet k 2, ∃ h₂ ∈ selfDualMMSet k 2,
      hammingDist h₁ h₂ = 2 ^ (2 * k - 1) - 2 ^ (2 * k - 1 - r)) ∧
    (∃ h₁ ∈ selfDualMMSet k 2, ∃ h₂ ∈ selfDualMMSet k 2,
      hammingDist h₁ h₂ = 2 ^ (2 * k - 1) + 2 ^ (2 * k - 1 - r)) := by
  have hk : 1 ≤ k := by omega
  have h2k : k + k = 2 * k := by ring
  let L₁ : Matrix (Fin k) (Fin k) (ZMod 2) := 1
  let L₂ : Matrix (Fin k) (Fin k) (ZMod 2) := permOrthMatrix (cyclePrefixPerm r hr)
  have hL₁ : L₁ ∈ Matrix.orthogonalGroup (Fin k) (ZMod 2) := Submonoid.one_mem _
  have hL₂ : L₂ ∈ Matrix.orthogonalGroup (Fin k) (ZMod 2) :=
    permOrthMatrix_mem_orthogonalGroup _
  have hb0 : Even (hammingNorm (0 : Fin k → ZMod 2)) := by simp
  have hmem (L : Matrix (Fin k) (Fin k) (ZMod 2))
      (hL : L ∈ Matrix.orthogonalGroup (Fin k) (ZMod 2)) (d : ZMod 2) :
      genMMParamFun L 0 d ∈ selfDualMMSet k 2 :=
    (mem_selfDualMMSet_iff (by decide : 2 ≤ 2) (by decide : Even 2)).mpr
      ⟨L, hL, 0, hb0, d, rfl⟩
  have hdist_d : ∀ d : ZMod 2,
      ((2 : ℂ) ^ (k + k) -
        2 * (hammingDist (genMMParamFun L₁ 0 (0 : ZMod 2)) (genMMParamFun L₂ 0 d) : ℂ)) =
        (-1 : ℂ) ^ d.val * (2 : ℂ) ^ (2 * k - r) := by
    intro d
    rw [← sum_sign_bool_diff_eq]
    have hom2 : omega 2 = -1 := by
      simpa using omega_pow_half (by decide : 0 < 2) (by decide : Even 2)
    rw [← Equiv.sum_comp (splitHalfEquiv k), Fintype.sum_prod_type, Finset.sum_comm]
    have hpt : ∀ y x : Fin k → ZMod 2,
        signFun (genMMParamFun L₁ 0 (0 : ZMod 2)) (splitHalfEquiv k (x, y)) *
          conj (signFun (genMMParamFun L₂ 0 d) (splitHalfEquiv k (x, y))) =
        (-1 : ℂ) ^ d.val * walshChar x ((L₁ + L₂).mulVec y) := by
      intro y x
      rw [signFun_def, signFun_def, conj_omega_pow_zmod, ← omega_pow_zmod_add, hom2]
      have hdiff :
          genMMParamFun L₁ 0 (0 : ZMod 2) (splitHalfEquiv k (x, y)) +
            (-genMMParamFun L₂ 0 d (splitHalfEquiv k (x, y))) =
          x ⬝ᵥ ((L₁ + L₂).mulVec y) + d := by
        rw [genMMParamFun_split, genMMParamFun_split]
        have h2div : ((2 / 2 : ℕ) : ZMod 2) = 1 := by decide
        have hval_cast : ∀ a : ZMod 2, (a.val : ZMod 2) = a := fun a ↦ by
          rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide
        have hneg2 : ∀ a : ZMod 2, -a = a := fun a ↦ by
          rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide
        simp only [h2div, one_mul, add_zero, zero_dotProduct, ZMod.val_zero, Nat.cast_zero,
          hval_cast, hneg2, Matrix.add_mulVec, dotProduct_add]
        ring
      rw [hdiff, neg_one_pow_zmod2_add, walshChar_def]
      ring
    have hinner : ∀ y : Fin k → ZMod 2,
        (∑ x : Fin k → ZMod 2,
          signFun (genMMParamFun L₁ 0 (0 : ZMod 2)) (splitHalfEquiv k (x, y)) *
            conj (signFun (genMMParamFun L₂ 0 d) (splitHalfEquiv k (x, y)))) =
        (-1 : ℂ) ^ d.val * (2 : ℂ) ^ k * if (L₁ + L₂).mulVec y = 0 then 1 else 0 := by
      intro y
      simp_rw [hpt y, ← Finset.mul_sum, sum_walshChar]
      split_ifs <;> ring
    simp_rw [hinner, ← Finset.mul_sum]
    have hcard_ker :
        (∑ y : Fin k → ZMod 2, (if (L₁ + L₂).mulVec y = 0 then (1 : ℂ) else 0)) =
          (2 : ℂ) ^ (k - r) := by
      have hc : (∑ y : Fin k → ZMod 2, (if (L₁ + L₂).mulVec y = 0 then (1 : ℂ) else 0)) =
          ((Finset.univ.filter (fun y : Fin k → ZMod 2 ↦ (L₁ + L₂).mulVec y = 0)).card : ℂ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs <;> simp
      rw [hc, card_ker_one_add_cyclePrefixPerm hr, Nat.cast_pow, Nat.cast_ofNat]
    rw [hcard_ker, mul_assoc, ← pow_add, show k + (k - r) = 2 * k - r by omega]
  have hpow2k : 2 ^ (k + k) = 2 * 2 ^ (2 * k - 1) := by
    rw [h2k]
    conv_lhs => rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ, mul_comm]
  have hpow_r : 2 ^ (2 * k - r) = 2 * 2 ^ (2 * k - 1 - r) := by
    conv_lhs => rw [show 2 * k - r = (2 * k - 1 - r) + 1 by omega, pow_succ, mul_comm]
  constructor
  · refine ⟨genMMParamFun L₁ 0 (0 : ZMod 2), hmem L₁ hL₁ 0,
      genMMParamFun L₂ 0 (0 : ZMod 2), hmem L₂ hL₂ 0, ?_⟩
    have hd0 := hdist_d 0
    simp only [ZMod.val_zero, pow_zero, one_mul] at hd0
    have hnat : 2 * hammingDist (genMMParamFun L₁ 0 (0 : ZMod 2))
        (genMMParamFun L₂ 0 (0 : ZMod 2)) + 2 ^ (2 * k - r) = 2 ^ (k + k) := by
      have hc : (2 * (hammingDist (genMMParamFun L₁ 0 (0 : ZMod 2))
          (genMMParamFun L₂ 0 (0 : ZMod 2)) : ℂ)) +
          (2 : ℂ) ^ (2 * k - r) = (2 : ℂ) ^ (k + k) := by linear_combination -hd0
      exact_mod_cast hc
    omega
  · refine ⟨genMMParamFun L₁ 0 (0 : ZMod 2), hmem L₁ hL₁ 0,
      genMMParamFun L₂ 0 (1 : ZMod 2), hmem L₂ hL₂ 1, ?_⟩
    have hd1 := hdist_d 1
    simp only [ZMod.val_one, pow_one, neg_one_mul] at hd1
    have hnat : 2 * hammingDist (genMMParamFun L₁ 0 (0 : ZMod 2))
        (genMMParamFun L₂ 0 (1 : ZMod 2)) = 2 ^ (k + k) + 2 ^ (2 * k - r) := by
      have hc : (2 * (hammingDist (genMMParamFun L₁ 0 (0 : ZMod 2))
          (genMMParamFun L₂ 0 (1 : ZMod 2)) : ℂ)) =
          (2 : ℂ) ^ (k + k) + (2 : ℂ) ^ (2 * k - r) := by linear_combination -hd1
      exact_mod_cast hc
    omega

/-- **Binary Maiorana–McFarland Hamming distance spectrum (Kutsenko 2018)**:
For every $k \ge 1$,
$$\mathrm{Sp}_H\bigl(\mathrm{SB}_{\mathcal{M}}^+(2k) \cup \mathrm{SB}_{\mathcal{M}}^-(2k)\bigr)
= \mathrm{hammingSpectrumSet}\,k.$$ -/
theorem hammingSpectrum_bool_mm {k : ℕ} (hk : 1 ≤ k) :
    hammingSpectrum (selfDualMMSet k 2 ∪ antiSelfDualMMSet k 2) = hammingSpectrumSet k := by
  ext d
  constructor
  · rintro ⟨h₁, hh₁, h₂, hh₂, rfl⟩
    have h2k : k + k = 2 * k := by ring
    rcases hh₁ with hh₁ | hh₁ <;> rcases hh₂ with hh₂ | hh₂
    · rcases (mem_selfDualMMSet_iff (by decide : 2 ≤ 2) (by decide : Even 2)).mp hh₁ with
        ⟨L₁, hL₁, b₁, _, d₁, rfl⟩
      rcases (mem_selfDualMMSet_iff (by decide : 2 ≤ 2) (by decide : Even 2)).mp hh₂ with
        ⟨L₂, hL₂, b₂, _, d₂, rfl⟩
      exact hammingDist_genMMParamFun_mem hk hL₁ hL₂ b₁ b₂ d₁ d₂
    · left
      rw [Set.mem_singleton_iff,
        hammingDist_selfDual_antiSelfDual_bool (by omega) hh₁.2 hh₂.2, h2k]
    · left
      rw [Set.mem_singleton_iff, hammingDist_comm,
        hammingDist_selfDual_antiSelfDual_bool (by omega) hh₂.2 hh₁.2, h2k]
    · rcases (mem_antiSelfDualMMSet_iff (by decide : 2 ≤ 2) (by decide : Even 2)).mp hh₁ with
        ⟨L₁, hL₁, b₁, _, d₁, rfl⟩
      rcases (mem_antiSelfDualMMSet_iff (by decide : 2 ≤ 2) (by decide : Even 2)).mp hh₂ with
        ⟨L₂, hL₂, b₂, _, d₂, rfl⟩
      exact hammingDist_genMMParamFun_mem hk hL₁ hL₂ b₁ b₂ d₁ d₂
  · intro hd
    rcases hd with hd | hd
    · rw [Set.mem_singleton_iff] at hd
      subst hd
      let L : Matrix (Fin k) (Fin k) (ZMod 2) := 1
      have hL : L ∈ Matrix.orthogonalGroup (Fin k) (ZMod 2) := Submonoid.one_mem _
      have hb0 : Even (hammingNorm (0 : Fin k → ZMod 2)) := by simp
      let e₀ : Fin k → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
      have hbe : Odd (hammingNorm e₀) := by
        rw [← dotProduct_self_eq_one_iff_odd, dotProduct, Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [e₀]
        · intro j _ hj; simp [e₀, Pi.single_eq_of_ne hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hh₁ : genMMParamFun L 0 (0 : ZMod 2) ∈ selfDualMMSet k 2 :=
        (mem_selfDualMMSet_iff (by decide : 2 ≤ 2) (by decide : Even 2)).mpr
          ⟨L, hL, 0, hb0, 0, rfl⟩
      have hh₂ : genMMParamFun L e₀ (0 : ZMod 2) ∈ antiSelfDualMMSet k 2 :=
        (mem_antiSelfDualMMSet_iff (by decide : 2 ≤ 2) (by decide : Even 2)).mpr
          ⟨L, hL, e₀, hbe, 0, rfl⟩
      refine ⟨genMMParamFun L 0 0, Or.inl hh₁, genMMParamFun L e₀ 0, Or.inr hh₂, ?_⟩
      rw [hammingDist_selfDual_antiSelfDual_bool (by omega) hh₁.2 hh₂.2,
        show k + k = 2 * k by ring]
    · rw [Set.mem_iUnion₂] at hd
      rcases hd with ⟨r, hr, hcases⟩
      have hr' : r < k := Finset.mem_range.mp hr
      rcases exists_selfDualMM_bool_hammingDist hr' with ⟨⟨h₁, hh₁, h₂, hh₂, hd_sub⟩,
        ⟨h₁', hh₁', h₂', hh₂', hd_add⟩⟩
      rcases hcases with rfl | hd_eq
      · exact ⟨h₁', Or.inl hh₁', h₂', Or.inl hh₂', hd_add⟩
      · rw [Set.mem_singleton_iff] at hd_eq
        subst hd_eq
        exact ⟨h₁, Or.inl hh₁, h₂, Or.inl hh₂, hd_sub⟩

/-! ### Generalized Hamming Distance Spectrum (Subsection 4.1 Proposition) -/

/-- Decomposition of any $f \in \mathrm{SB}_{\mathcal{GM}^q}^\pm(2k)$ as
$f(z) = \frac{q}{2} h(z) + d$ with $h \in \mathrm{SB}_{\mathcal{M}}^\pm(2k)$ and
$d \in \mathbb{Z}_q$. -/
lemma mem_genMM_iff_exists_bool_lift {k q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (heven : Even q)
    {f : GenBoolFun (k + k) q} :
    (f ∈ selfDualMMSet k q ↔
      ∃ (h : GenBoolFun (k + k) 2) (_ : h ∈ selfDualMMSet k 2) (d : ZMod q),
        f = fun z ↦ ((q / 2 : ℕ) : ZMod q) * ((h z).val : ZMod q) + d) ∧
    (f ∈ antiSelfDualMMSet k q ↔
      ∃ (h : GenBoolFun (k + k) 2) (_ : h ∈ antiSelfDualMMSet k 2) (d : ZMod q),
        f = fun z ↦ ((q / 2 : ℕ) : ZMod q) * ((h z).val : ZMod q) + d) := by
  have h2div : ((2 / 2 : ℕ) : ZMod 2) = 1 := by decide
  have hval_cast : ∀ a : ZMod 2, (a.val : ZMod 2) = a := fun a ↦ by
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide
  have hadd_half : ∀ a b : ZMod 2,
      ((q / 2 : ℕ) : ZMod q) * ((a + b).val : ZMod q) =
        ((q / 2 : ℕ) : ZMod q) * (a.val : ZMod q) +
          ((q / 2 : ℕ) : ZMod q) * (b.val : ZMod q) := by
    intro a b
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl
    · simp
    · simp
    · simp
    · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      rw [h11, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
        half_zmod_add_self heven]
  have hbridge : ∀ (L : Matrix (Fin k) (Fin k) (ZMod 2)) (b : Fin k → ZMod 2)
      (d₂ : ZMod 2) (dq : ZMod q),
      (fun z ↦ ((q / 2 : ℕ) : ZMod q) * ((genMMParamFun L b d₂ z).val : ZMod q) + dq) =
        genMMParamFun L b (((q / 2 : ℕ) : ZMod q) * (d₂.val : ZMod q) + dq) := by
    intro L b d₂ dq
    funext z
    simp only [genMMParamFun_def, h2div, one_mul, hval_cast, hadd_half]
    ring
  constructor
  · constructor
    · intro hf
      rcases (mem_selfDualMMSet_iff hq2 heven).mp hf with ⟨L, hL, b, hb, d, rfl⟩
      have hh : genMMParamFun L b (0 : ZMod 2) ∈ selfDualMMSet k 2 :=
        (mem_selfDualMMSet_iff (by decide : 2 ≤ 2) (by decide : Even 2)).mpr
          ⟨L, hL, b, hb, 0, rfl⟩
      refine ⟨genMMParamFun L b 0, hh, d, ?_⟩
      simpa using (hbridge L b 0 d).symm
    · rintro ⟨h, hh, d, rfl⟩
      rcases (mem_selfDualMMSet_iff (by decide : 2 ≤ 2) (by decide : Even 2)).mp hh with
        ⟨L, hL, b, hb, d₂, rfl⟩
      rw [hbridge]
      exact (mem_selfDualMMSet_iff hq2 heven).mpr ⟨L, hL, b, hb, _, rfl⟩
  · constructor
    · intro hf
      rcases (mem_antiSelfDualMMSet_iff hq2 heven).mp hf with ⟨L, hL, b, hb, d, rfl⟩
      have hh : genMMParamFun L b (0 : ZMod 2) ∈ antiSelfDualMMSet k 2 :=
        (mem_antiSelfDualMMSet_iff (by decide : 2 ≤ 2) (by decide : Even 2)).mpr
          ⟨L, hL, b, hb, 0, rfl⟩
      refine ⟨genMMParamFun L b 0, hh, d, ?_⟩
      simpa using (hbridge L b 0 d).symm
    · rintro ⟨h, hh, d, rfl⟩
      rcases (mem_antiSelfDualMMSet_iff (by decide : 2 ≤ 2) (by decide : Even 2)).mp hh with
        ⟨L, hL, b, hb, d₂, rfl⟩
      rw [hbridge]
      exact (mem_antiSelfDualMMSet_iff hq2 heven).mpr ⟨L, hL, b, hb, _, rfl⟩

/-- Exact Hamming distance formula for two lifted Boolean functions
$f_i(z) = \frac{q}{2} h_i(z) + d_i$ ($i = 1, 2$). -/
lemma hammingDist_bool_lift {n q : ℕ} [NeZero q] (hq2 : 2 ≤ q) (heven : Even q)
    (h₁ h₂ : GenBoolFun n 2) (d₁ d₂ : ZMod q) :
    let f₁ : GenBoolFun n q := fun z ↦ ((q / 2 : ℕ) : ZMod q) * ((h₁ z).val : ZMod q) + d₁
    let f₂ : GenBoolFun n q := fun z ↦ ((q / 2 : ℕ) : ZMod q) * ((h₂ z).val : ZMod q) + d₂
    (d₁ - d₂ = 0 → hammingDist f₁ f₂ = hammingDist h₁ h₂) ∧
    (d₁ - d₂ = ((q / 2 : ℕ) : ZMod q) → hammingDist f₁ f₂ = hammingDist h₁ (fun z ↦ h₂ z + 1)) ∧
    (d₁ - d₂ ≠ 0 → d₁ - d₂ ≠ ((q / 2 : ℕ) : ZMod q) → hammingDist f₁ f₂ = 2 ^ n) := by
  intro f₁ f₂
  have hhalf_ne := half_zmod_ne_zero hq2 heven
  have hhalf_2 := half_zmod_add_self heven
  refine ⟨fun hd0 ↦ ?_, fun hdh ↦ ?_, fun hne0 hneh ↦ ?_⟩
  · have hd : d₁ = d₂ := sub_eq_zero.mp hd0
    dsimp only [hammingDist, f₁, f₂]
    congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd]
    rcases zmod2_eq_zero_or_one (h₁ z) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (h₂ z) with hb | hb
    · simp [ha, hb]
    · rw [ha, hb, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
        zero_add]
      constructor
      · intro _; decide
      · intro _ h; exact hhalf_ne (by linear_combination -h)
    · rw [ha, hb, ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero,
        zero_add]
      constructor
      · intro _; decide
      · intro _ h; exact hhalf_ne (by linear_combination h)
    · simp [ha, hb]
  · have hd : d₁ = ((q / 2 : ℕ) : ZMod q) + d₂ := eq_add_of_sub_eq hdh
    dsimp only [hammingDist, f₁, f₂]
    congr 1; ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hd]
    rcases zmod2_eq_zero_or_one (h₁ z) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (h₂ z) with hb | hb
    · rw [ha, hb, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_add, zero_add]
      constructor
      · intro _; decide
      · intro _ h; exact hhalf_ne (by linear_combination h)
    · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      rw [ha, hb, h11, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, mul_zero,
        mul_one, zero_add]
      simp
    · rw [ha, hb, ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero,
        zero_add, zero_add]
      have h0 : ((q / 2 : ℕ) : ZMod q) + (((q / 2 : ℕ) : ZMod q) + d₂) = d₂ := by
        rw [← add_assoc, hhalf_2, zero_add]
      rw [h0]; simp
    · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      rw [ha, hb, h11, ZMod.val_one, Nat.cast_one, mul_one]
      have h0 : ((q / 2 : ℕ) : ZMod q) + (((q / 2 : ℕ) : ZMod q) + d₂) = d₂ := by
        rw [← add_assoc, hhalf_2, zero_add]
      rw [h0]
      constructor
      · intro _; decide
      · intro _ h; exact hhalf_ne (by linear_combination -h)
  · have hall : ∀ z : Fin n → ZMod 2, f₁ z ≠ f₂ z := by
      intro z h
      dsimp only [f₁, f₂] at h
      rcases zmod2_eq_zero_or_one (h₁ z) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (h₂ z) with hb | hb
      · rw [ha, hb, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_add, zero_add] at h
        exact hne0 (sub_eq_zero.mpr h)
      · rw [ha, hb, ZMod.val_zero, ZMod.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
          zero_add] at h
        have : d₁ - d₂ = ((q / 2 : ℕ) : ZMod q) := by linear_combination h
        exact hneh this
      · rw [ha, hb, ZMod.val_one, ZMod.val_zero, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero,
          zero_add] at h
        have hsub : d₁ - d₂ + ((q / 2 : ℕ) : ZMod q) = 0 := by linear_combination h
        have hadd : (d₁ - d₂ + ((q / 2 : ℕ) : ZMod q)) + ((q / 2 : ℕ) : ZMod q) =
            0 + ((q / 2 : ℕ) : ZMod q) := congrArg (· + ((q / 2 : ℕ) : ZMod q)) hsub
        rw [add_assoc, hhalf_2, add_zero, zero_add] at hadd
        exact hneh hadd
      · rw [ha, hb] at h
        exact hne0 (sub_eq_zero.mpr (add_left_cancel h))
    rw [hammingDist, Finset.filter_true_of_mem (fun z _ ↦ hall z), Finset.card_univ,
      Fintype.card_pi]
    simp

/-- **Subsection 4.1 Proposition**: For every $k \ge 1$ and even $q \ge 2$, the Hamming distance
spectrum of generalized (anti-)self-dual Maiorana–McFarland bent functions coincides with that of
the binary case:
$$\mathrm{Sp}_H\bigl(\mathrm{SB}_{\mathcal{GM}^q}^+(2k) \cup
\mathrm{SB}_{\mathcal{GM}^q}^-(2k)\bigr) =
\mathrm{Sp}_H\bigl(\mathrm{SB}_{\mathcal{M}}^+(2k) \cup
\mathrm{SB}_{\mathcal{M}}^-(2k)\bigr) = \mathrm{hammingSpectrumSet}\,k,$$
and every distance in this set is attained. -/
theorem hammingSpectrum_gen_mm_eq_bool {k q : ℕ} [NeZero q] (hk : 1 ≤ k) (hq2 : 2 ≤ q)
    (heven : Even q) :
    hammingSpectrum (selfDualMMSet k q ∪ antiSelfDualMMSet k q) =
      hammingSpectrum (selfDualMMSet k 2 ∪ antiSelfDualMMSet k 2) := by
  rw [hammingSpectrum_bool_mm hk]
  ext d
  constructor
  · rintro ⟨f₁, hf₁, f₂, hf₂, rfl⟩
    have hlift1 : ∃ h₁ ∈ selfDualMMSet k 2 ∪ antiSelfDualMMSet k 2, ∃ d₁ : ZMod q,
        f₁ = fun z ↦ ((q / 2 : ℕ) : ZMod q) * ((h₁ z).val : ZMod q) + d₁ := by
      rcases hf₁ with hf₁ | hf₁
      · rcases (mem_genMM_iff_exists_bool_lift hq2 heven).1.mp hf₁ with ⟨h₁, hh₁, d₁, rfl⟩
        exact ⟨h₁, Or.inl hh₁, d₁, rfl⟩
      · rcases (mem_genMM_iff_exists_bool_lift hq2 heven).2.mp hf₁ with ⟨h₁, hh₁, d₁, rfl⟩
        exact ⟨h₁, Or.inr hh₁, d₁, rfl⟩
    have hlift2 : ∃ h₂ ∈ selfDualMMSet k 2 ∪ antiSelfDualMMSet k 2, ∃ d₂ : ZMod q,
        f₂ = fun z ↦ ((q / 2 : ℕ) : ZMod q) * ((h₂ z).val : ZMod q) + d₂ := by
      rcases hf₂ with hf₂ | hf₂
      · rcases (mem_genMM_iff_exists_bool_lift hq2 heven).1.mp hf₂ with ⟨h₂, hh₂, d₂, rfl⟩
        exact ⟨h₂, Or.inl hh₂, d₂, rfl⟩
      · rcases (mem_genMM_iff_exists_bool_lift hq2 heven).2.mp hf₂ with ⟨h₂, hh₂, d₂, rfl⟩
        exact ⟨h₂, Or.inr hh₂, d₂, rfl⟩
    rcases hlift1 with ⟨h₁, hh₁, d₁, rfl⟩
    rcases hlift2 with ⟨h₂, hh₂, d₂, rfl⟩
    rcases hammingDist_bool_lift hq2 heven h₁ h₂ d₁ d₂ with ⟨hc0, hch, hcfull⟩
    by_cases h0 : d₁ - d₂ = 0
    · rw [hc0 h0, ← hammingSpectrum_bool_mm hk]
      exact ⟨h₁, hh₁, h₂, hh₂, rfl⟩
    · by_cases hh : d₁ - d₂ = ((q / 2 : ℕ) : ZMod q)
      · rw [hch hh, ← hammingSpectrum_bool_mm hk]
        have hh₂' : (fun z ↦ h₂ z + 1) ∈ selfDualMMSet k 2 ∪ antiSelfDualMMSet k 2 := by
          rcases hh₂ with hh₂ | hh₂
          · left
            rcases (mem_selfDualMMSet_iff (by decide : 2 ≤ 2) (by decide : Even 2)).mp hh₂ with
              ⟨L, hL, b, hb, d₀, rfl⟩
            refine (mem_selfDualMMSet_iff (by decide : 2 ≤ 2) (by decide : Even 2)).mpr
              ⟨L, hL, b, hb, d₀ + 1, ?_⟩
            funext z; simp [genMMParamFun_def, add_assoc]
          · right
            rcases (mem_antiSelfDualMMSet_iff (by decide : 2 ≤ 2) (by decide : Even 2)).mp hh₂ with
              ⟨L, hL, b, hb, d₀, rfl⟩
            refine (mem_antiSelfDualMMSet_iff (by decide : 2 ≤ 2) (by decide : Even 2)).mpr
              ⟨L, hL, b, hb, d₀ + 1, ?_⟩
            funext z; simp [genMMParamFun_def, add_assoc]
        exact ⟨h₁, hh₁, _, hh₂', rfl⟩
      · rw [hcfull h0 hh]
        right
        rw [Set.mem_iUnion₂]
        refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
        left
        have h2k : k + k = (2 * k - 1) + 1 := by omega
        rw [Nat.sub_zero, h2k, pow_succ]
        ring
  · intro hd
    rw [← hammingSpectrum_bool_mm hk] at hd
    rcases hd with ⟨h₁, hh₁, h₂, hh₂, rfl⟩
    let f₁ : GenBoolFun (k + k) q := fun z ↦ ((q / 2 : ℕ) : ZMod q) * ((h₁ z).val : ZMod q) + 0
    let f₂ : GenBoolFun (k + k) q := fun z ↦ ((q / 2 : ℕ) : ZMod q) * ((h₂ z).val : ZMod q) + 0
    have hf₁ : f₁ ∈ selfDualMMSet k q ∪ antiSelfDualMMSet k q := by
      rcases hh₁ with hh₁ | hh₁
      · left; exact (mem_genMM_iff_exists_bool_lift hq2 heven).1.mpr ⟨h₁, hh₁, 0, rfl⟩
      · right; exact (mem_genMM_iff_exists_bool_lift hq2 heven).2.mpr ⟨h₁, hh₁, 0, rfl⟩
    have hf₂ : f₂ ∈ selfDualMMSet k q ∪ antiSelfDualMMSet k q := by
      rcases hh₂ with hh₂ | hh₂
      · left; exact (mem_genMM_iff_exists_bool_lift hq2 heven).1.mpr ⟨h₂, hh₂, 0, rfl⟩
      · right; exact (mem_genMM_iff_exists_bool_lift hq2 heven).2.mpr ⟨h₂, hh₂, 0, rfl⟩
    refine ⟨f₁, hf₁, f₂, hf₂, ?_⟩
    exact (hammingDist_bool_lift hq2 heven h₁ h₂ 0 0).1 (sub_self 0)

end Papers.arxiv_2107_13538
