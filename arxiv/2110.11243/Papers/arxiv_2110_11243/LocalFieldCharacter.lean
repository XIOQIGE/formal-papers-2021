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

public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import Papers.arxiv_2110_11243.LocalFieldCosets

/-!
# Scale Cap $\kappa(k)$ and Explicit Additive Character $\chi$ in Prime Characteristic

This module formalizes the scale cap $\kappa(k)$ and the explicit smooth unitary additive
character $\chi : K^+ \to \mathbb{C}^\times$ from Section 2.1 of M. Y. Bhat, *Characterization of
Nonhomogeneous Wavelet Bi-frames for Reducing Subspaces of Sobolev Spaces over Local Fields of
Prime Characteristics* (`arXiv:2110.11243`), together with character orthogonality on
$\mathcal{O}_K$ and vanishing of $\chi(u(n) u(m)) - 1$ on $\mathcal{Z} \times \mathcal{Z}$.

## Main declarations

* `Papers.«arxiv-2110.11243».scaleCap`,
  `Papers.«arxiv-2110.11243».mul_uniformizer_pow_cosetRep_mem_range_iff`: the scale index
  $\kappa(k)$ characterizing when $\varpi^j u(k) \in \mathcal{Z}$ for $k \ne 0$.
* `Papers.«arxiv-2110.11243».explicitChar`,
  `Papers.«arxiv-2110.11243».isSmoothUnitaryAddChar_explicitChar`: explicit construction of a
  smooth unitary additive character $\chi : K^+ \to \mathbb{C}^\times$ trivial on
  $\mathcal{O}_K$ and nontrivial on $\varpi^{-1}\mathcal{O}_K$.
* `Papers.«arxiv-2110.11243».explicitChar_cosetRep_mul_cosetRep`,
  `Papers.«arxiv-2110.11243».charPairing`,
  `Papers.«arxiv-2110.11243».integral_integer_charPairing_cosetRep`: vanishing of
  $\chi(u(n) u(m)) - 1$ on $\mathcal{Z}$ and $L^2(\mathcal{O}_K)$-orthonormality of
  $\{\chi_{u(n)}|_{\mathcal{O}_K} : n \in \mathbb{N}\}$.

## Source correspondence

* `main.tex` (Section 2.1, lines 69–96 & Section 2.2, lines 162–167):
  - Characters $\chi_y(x) = \chi(yx)$ and orthonormality on $\mathfrak{D}$ (lines 70, 126–133):
    `charPairing`, `integral_integer_charPairing_cosetRep`.
  - Explicit character $\chi$ in characteristic $p > 0$ (lines 89–95): `explicitChar`,
    `isSmoothUnitaryAddChar_explicitChar`.
  - Integral periodicity $\chi_{u(n)}(\omega + u(m)) = \chi_{u(n)}(\omega)$ (lines 163–166):
    `explicitChar_cosetRep_mul_cosetRep`, `charPairing_add_cosetRep`.

## Formalization notes

* Line 70 of `main.tex` writes $\chi_y(x) = \chi(y, x)$ (comma notation) for the pairing character
  $\chi_y(x) = \chi(yx)$.
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology ValuativeRel TauCeti
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2110_11243

section ScaleCap

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p c : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- The scale index $\kappa(k)$ ($q$-adic valuation of $k$ for $k \ge 1$), bounding the dilation
levels $0 \le j \le \kappa(k)$ for which $\varpi^j u(k) \in \mathcal{Z}$. -/
def scaleCap (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    if _hq : 2 ≤ q then
      if q ∣ (k + 1) then 1 + scaleCap q ((k + 1) / q) else 0
    else 0
termination_by k => k
decreasing_by
  exact Nat.div_lt_self (Nat.succ_pos k) (by omega)

@[simp, grind =]
theorem scaleCap_zero (q : ℕ) : scaleCap q 0 = 0 := by simp [scaleCap]

theorem scaleCap_step {q k : ℕ} (hq : 2 ≤ q) (hk : k ≠ 0) :
    scaleCap q k = if q ∣ k then 1 + scaleCap q (k / q) else 0 := by
  cases k with
  | zero => exact absurd rfl hk
  | succ k =>
    rw [scaleCap]
    exact dite_eq_left_iff.mpr fun hnot ↦ absurd hq hnot

/-- For $k \ne 0$ and $q = p^c$, $q^{\kappa(k)} \mid k$. -/
theorem pow_scaleCap_dvd {q : ℕ} (hq : 2 ≤ q) :
    ∀ k : ℕ, k ≠ 0 → q ^ scaleCap q k ∣ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rw [scaleCap_step hq hk]
    split_ifs with hdvd
    · rw [pow_add, pow_one]
      rcases hdvd with ⟨m, rfl⟩
      have hm0 : m ≠ 0 := fun h0 ↦ hk (by simp [h0])
      rw [Nat.mul_div_cancel_left _ (by omega : 0 < q)]
      exact Nat.mul_dvd_mul_left q
        (ih m ((Nat.lt_mul_iff_one_lt_left (Nat.pos_of_ne_zero hm0)).mpr (by omega)) hm0)
    · simp

/-- Exact characterization of $\varpi^j u(k) \in \mathcal{Z}$ for $k \ne 0$:
$\varpi^j u(k) \in \mathrm{range}(u) \iff j \le \kappa(k)$. -/
theorem mul_uniformizer_pow_cosetRep_mem_range_iff {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {k : ℕ} (hk : k ≠ 0) (j : ℕ) :
    ((π ^ j : Kˣ) : K) * cosetRep p c ζ π k ∈ Set.range (cosetRep p c ζ π) ↔
      j ≤ scaleCap (p ^ c) k := by
  have hq : 2 ≤ p ^ c := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc 2 = 2 ^ 1 := by ring
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp2 1
      _ ≤ p ^ c := Nat.pow_le_pow_right (by omega) hc
  have hq_pos : 0 < p ^ c := by omega
  have hπ_int : (π : K) ∈ 𝒪[K] := by
    rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, _, hϖπ⟩
    exact hϖπ ▸ ϖ.2
  have hmul_pi_pow : ∀ (s : ℕ) (b : ℕ), b < (p ^ c) ^ s →
      ((π ^ s : Kˣ) : K) * cosetRep p c ζ π b ∈ 𝒪[K] := by
    intro s
    induction s with
    | zero =>
      intro b hb
      have hb0 : b = 0 := by simpa using hb
      simp [hb0]
    | succ s ihs =>
      intro b hb
      have hdiv_lt : b / (p ^ c) < (p ^ c) ^ s := by
        rw [Nat.div_lt_iff_lt_mul hq_pos]; rwa [← pow_succ]
      rw [cosetRep_step p c hc, mul_add]
      refine add_mem ?_ ?_
      · rw [digitBlock_def, mul_comm _ ((π⁻¹ : Kˣ) : K), ← mul_assoc, ← Units.val_mul,
          pow_succ, mul_assoc (π ^ s), mul_inv_cancel, mul_one]
        exact mul_mem (pow_mem hπ_int s) (sum_mem fun i _ ↦ nsmul_mem (hζ.2.1 i) _)
      · have hcancel : ((π ^ (s + 1) : Kˣ) : K) *
            (cosetRep p c ζ π (b / p ^ c) * ((π⁻¹ : Kˣ) : K)) =
            ((π ^ s : Kˣ) : K) * cosetRep p c ζ π (b / p ^ c) := by
          rw [mul_comm (cosetRep p c ζ π (b / p ^ c)), ← mul_assoc, ← Units.val_mul,
            pow_succ, mul_assoc (π ^ s), mul_inv_cancel, mul_one]
        rw [hcancel]
        exact ihs (b / p ^ c) hdiv_lt
  refine ⟨fun hmem ↦ ?_, fun hj ↦ ?_⟩
  · by_contra hgt
    push Not at hgt
    set r := scaleCap (p ^ c) k
    obtain ⟨m, hk_eq⟩ := pow_scaleCap_dvd hq k hk
    have hm0 : m ≠ 0 := fun h0 ↦ hk (by rw [hk_eq, h0, mul_zero])
    have hm_ndvd : ¬ (p ^ c ∣ m) := by
      intro hdvd
      have hsc_pow : ∀ (t : ℕ) (u : ℕ), u ≠ 0 →
          scaleCap (p ^ c) ((p ^ c) ^ t * u) = t + scaleCap (p ^ c) u := by
        intro t
        induction t with
        | zero => intro u _; simp
        | succ t iht =>
          intro u hu
          rw [pow_succ', mul_assoc,
            scaleCap_step hq (mul_ne_zero hq_pos.ne'
              (mul_ne_zero (pow_ne_zero _ hq_pos.ne') hu))]
          simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hq_pos, iht u hu]
          omega
      have hsc := hsc_pow r m hm0
      rw [← hk_eq, scaleCap_step hq hm0] at hsc
      simp only [hdvd, ↓reduceIte] at hsc
      omega
    have hm_mod : m % (p ^ c) ≠ 0 := fun hmod ↦ hm_ndvd (Nat.dvd_of_mod_eq_zero hmod)
    have hrep : cosetRep p c ζ π k =
        cosetRep p c ζ π m * ((π ^ (-(r : ℤ)) : Kˣ) : K) := by
      have h1 := cosetRep_mul_pow_add p c hc ζ π m r 0 (pow_pos hq_pos r)
      rw [mul_comm, add_zero, cosetRep_zero, add_zero, ← hk_eq] at h1
      exact h1
    set s : ℕ := j - r - 1
    have hj_eq : (j : ℤ) - (r : ℤ) = (s : ℤ) + 1 := by omega
    have hprod : ((π ^ j : Kˣ) : K) * cosetRep p c ζ π k =
        ((π ^ s : Kˣ) : K) * (((π : Kˣ) : K) * cosetRep p c ζ π m) := by
      rw [hrep, mul_comm (cosetRep p c ζ π m), ← mul_assoc, ← mul_assoc, ← Units.val_mul,
        ← Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add]
      congr 2; ext
      simp only [Units.val_mul, Units.val_zpow_eq_zpow_val]
      rw [← zpow_add_one₀ π.ne_zero]
      exact congrArg ((π : K) ^ ·) (by omega)
    let S : K := ∑ i : Fin c, ((m % (p ^ c) / p ^ (i : ℕ)) % p : ℕ) • ζ i
    have hS_int : S ∈ 𝒪[K] := sum_mem fun i _ ↦ nsmul_mem (hζ.2.1 i) _
    have hS_ne0 : S ≠ 0 := by
      intro hS0
      have hdb0 : digitBlock p c ζ π (m % p ^ c) = 0 := by
        rw [digitBlock_def]; change S * _ = 0; rw [hS0, zero_mul]
      have hmod_lt : m % (p ^ c) < p ^ c := Nat.mod_lt _ hq_pos
      have hm_mod0 : m % (p ^ c) = 0 := by
        have h1 := cosetRep_of_lt p c hc ζ π hmod_lt
        rw [hdb0] at h1
        exact (cosetRep_eq_zero_iff hζ hπ (m % p ^ c)).mp h1
      exact hm_mod hm_mod0
    have hpi_m : ((π : Kˣ) : K) * cosetRep p c ζ π m = S + cosetRep p c ζ π (m / p ^ c) := by
      rw [cosetRep_step p c hc, mul_add]
      congr 1
      · rw [digitBlock_def, mul_comm _ ((π⁻¹ : Kˣ) : K), ← mul_assoc, ← Units.val_mul,
          mul_inv_cancel, Units.val_one, one_mul]
      · rw [mul_comm (cosetRep p c ζ π (m / p ^ c)), ← mul_assoc, ← Units.val_mul,
          mul_inv_cancel, Units.val_one, one_mul]
    set a : ℕ := (m / p ^ c) / (p ^ c) ^ s
    set b : ℕ := (m / p ^ c) % (p ^ c) ^ s
    have hb_lt : b < (p ^ c) ^ s := Nat.mod_lt _ (pow_pos hq_pos s)
    have hmq_decomp : cosetRep p c ζ π (m / p ^ c) =
        cosetRep p c ζ π a * ((π ^ (-(s : ℤ)) : Kˣ) : K) + cosetRep p c ζ π b := by
      have h1 := cosetRep_mul_pow_add p c hc ζ π a s b hb_lt
      rw [mul_comm a ((p ^ c) ^ s), Nat.div_add_mod] at h1
      exact h1
    rcases hmem with ⟨n, hn⟩
    have hn_eq : cosetRep p c ζ π n =
        cosetRep p c ζ π a + ((π ^ s : Kˣ) : K) * (S + cosetRep p c ζ π b) := by
      rw [hn, hprod, hpi_m, hmq_decomp, mul_add, mul_add,
        mul_comm (cosetRep p c ζ π a), ← mul_assoc, ← Units.val_mul, ← zpow_natCast,
        ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]
      ring
    have hdiff_int : cosetRep p c ζ π n - cosetRep p c ζ π a ∈ 𝒪[K] := by
      rw [hn_eq, add_sub_cancel_left, mul_add]
      exact add_mem (mul_mem (pow_mem hπ_int s) hS_int) (hmul_pi_pow s b hb_lt)
    have hna : n = a := (cosetRep_sub_mem_integer_iff hζ hπ n a).mp hdiff_int
    have hSb0 : S + cosetRep p c ζ π b = 0 := by
      have hmul0 : ((π ^ s : Kˣ) : K) * (S + cosetRep p c ζ π b) = 0 := by
        have h1 := congrArg (fun z : K ↦ z - cosetRep p c ζ π a) hn_eq
        simpa [hna] using h1
      exact (mul_eq_zero.mp hmul0).resolve_left (Units.ne_zero _)
    by_cases hb0 : b = 0
    · simp only [hb0, cosetRep_zero, add_zero] at hSb0
      exact hS_ne0 hSb0
    · have hb_not_int : cosetRep p c ζ π b ∉ 𝒪[K] :=
        mt (cosetRep_mem_integer_iff hζ hπ b).mp hb0
      have hb_eq : cosetRep p c ζ π b = -S := eq_neg_of_add_eq_zero_right hSb0
      exact hb_not_int (hb_eq ▸ neg_mem hS_int)
  · have hdvd : (p ^ c) ^ j ∣ k := dvd_trans (pow_dvd_pow _ hj) (pow_scaleCap_dvd hq k hk)
    rcases hdvd with ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    have h1 := cosetRep_mul_pow_add p c hc ζ π m j 0 (pow_pos hq_pos j)
    rw [mul_comm, add_zero, cosetRep_zero, add_zero] at h1
    rw [h1, mul_comm (cosetRep p c ζ π m), ← mul_assoc, ← Units.val_mul,
      ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]

end ScaleCap

section BasePDigitsAux

private lemma base_p_digit_extraction {p c : ℕ} [Fact p.Prime] (coeff : Fin c → ℕ)
    (hcoeff_lt : ∀ i : Fin c, coeff i < p) :
    (∑ i : Fin c, coeff i * p ^ (i : ℕ)) < p ^ c ∧
      ∀ i : Fin c, ((∑ j : Fin c, coeff j * p ^ (j : ℕ)) / p ^ (i : ℕ)) % p = coeff i := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  set d : ℕ := ∑ i : Fin c, coeff i * p ^ (i : ℕ)
  refine ⟨?_, fun i ↦ ?_⟩
  · have hbound : ∀ (m : ℕ) (f : ℕ → ℕ), (∀ j < m, f j < p) →
        (∑ j ∈ Finset.range m, f j * p ^ j) < p ^ m := by
      intro m f hf
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ]
        have h1 := ih (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj))
        have h2 : f m ≤ p - 1 := Nat.le_pred_of_lt (hf m (Nat.lt_succ_self m))
        calc (∑ j ∈ Finset.range m, f j * p ^ j) + f m * p ^ m
          _ < p ^ m + (p - 1) * p ^ m := add_lt_add_of_lt_of_le h1 (Nat.mul_le_mul_right _ h2)
          _ = p ^ m * p := by
              rw [Nat.sub_mul, one_mul, mul_comm p (p ^ m),
                Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ hp_pos)]
    have hsum_eq : d = ∑ j ∈ Finset.range c,
        (if hj : j < c then coeff ⟨j, hj⟩ else 0) * p ^ j := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    rw [hsum_eq]; exact hbound c _ fun j hj ↦ by simp [hj, hcoeff_lt ⟨j, hj⟩]
  · have hsplit : d = (∑ j ∈ Finset.filter (fun j : Fin c ↦ (j : ℕ) < (i : ℕ)) Finset.univ,
        coeff j * p ^ (j : ℕ)) + coeff i * p ^ (i : ℕ) +
        (∑ j ∈ Finset.filter (fun j : Fin c ↦ (i : ℕ) < (j : ℕ)) Finset.univ,
        coeff j * p ^ (j : ℕ)) := by
      dsimp only [d]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin c ↦ (j : ℕ) ≤ (i : ℕ))]
      congr 1
      · rw [← Finset.sum_filter_add_sum_filter_not
          (Finset.filter (fun j : Fin c ↦ (j : ℕ) ≤ (i : ℕ)) Finset.univ)
          (fun j : Fin c ↦ (j : ℕ) < (i : ℕ))]
        congr 1
        · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · have hsingle : Finset.filter (fun j : Fin c ↦ ¬(j : ℕ) < (i : ℕ))
              (Finset.filter (fun j : Fin c ↦ (j : ℕ) ≤ (i : ℕ)) Finset.univ) = {i} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]; omega
          rw [hsingle, Finset.sum_singleton]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hlow_lt : (∑ j ∈ Finset.filter (fun j : Fin c ↦ (j : ℕ) < (i : ℕ)) Finset.univ,
        coeff j * p ^ (j : ℕ)) < p ^ (i : ℕ) := by
      have hsub : (∑ j ∈ Finset.filter (fun j : Fin c ↦ (j : ℕ) < (i : ℕ)) Finset.univ,
          coeff j * p ^ (j : ℕ)) ≤ ∑ m ∈ Finset.range (i : ℕ), (p - 1) * p ^ m := by
        calc (∑ j ∈ Finset.filter (fun j : Fin c ↦ (j : ℕ) < (i : ℕ)) Finset.univ,
              coeff j * p ^ (j : ℕ))
          _ ≤ ∑ j ∈ Finset.filter (fun j : Fin c ↦ (j : ℕ) < (i : ℕ)) Finset.univ,
                (p - 1) * p ^ (j : ℕ) :=
              Finset.sum_le_sum fun j _ ↦
                Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (hcoeff_lt j))
          _ = ∑ m ∈ (Finset.filter (fun j : Fin c ↦ (j : ℕ) < (i : ℕ)) Finset.univ).image
                Fin.val, (p - 1) * p ^ m := by
              rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.ext h)]
          _ ≤ ∑ m ∈ Finset.range (i : ℕ), (p - 1) * p ^ m := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
              intro x hx
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
              rcases hx with ⟨j, hj, rfl⟩
              exact Finset.mem_range.mpr hj
      have hgeom : (∑ m ∈ Finset.range (i : ℕ), (p - 1) * p ^ m) + 1 = p ^ (i : ℕ) := by
        induction (i : ℕ) with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, pow_succ]
          have : p ^ m * p = (p - 1) * p ^ m + p ^ m := by
            rw [Nat.sub_mul, one_mul, mul_comm p (p ^ m)]
            exact (Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hp_pos)).symm
          omega
      omega
    have hhigh_dvd : p ^ ((i : ℕ) + 1) ∣
        (∑ j ∈ Finset.filter (fun j : Fin c ↦ (i : ℕ) < (j : ℕ)) Finset.univ,
          coeff j * p ^ (j : ℕ)) := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact dvd_mul_of_dvd_right (pow_dvd_pow p hj) _
    rcases hhigh_dvd with ⟨M, hM⟩
    have hpow_pos : 0 < p ^ (i : ℕ) := pow_pos hp_pos _
    rw [hsplit, hM, pow_succ,
      add_assoc (∑ j ∈ Finset.filter (fun j : Fin c ↦ (j : ℕ) < (i : ℕ)) Finset.univ, _),
      show coeff i * p ^ (i : ℕ) + p ^ (i : ℕ) * p * M =
        (coeff i + p * M) * p ^ (i : ℕ) by ring,
      Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlow_lt, zero_add,
      add_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (hcoeff_lt i)]

end BasePDigitsAux

section ExplicitCharacter

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p c : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- The additive coordinate functional
$x \mapsto a_0(\mathrm{cosetIndex}(x)) \in \mathbb{Z}/p\mathbb{Z}$
extracting the $\zeta_0 \varpi^{-1}$ coefficient of $x \in K$ (Section 2.1, lines 89–95). -/
noncomputable def leadingCharCoord {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    K →+ ZMod p where
  toFun x := ((cosetIndex hζ hπ x % (p ^ c)) % p : ℕ)
  map_zero' := by simp
  map_add' x y := by
    set n := cosetIndex hζ hπ x
    set m := cosetIndex hζ hπ y
    have hx : x - cosetRep p c ζ π n ∈ 𝒪[K] := sub_cosetRep_cosetIndex_mem_integer hζ hπ x
    have hy : y - cosetRep p c ζ π m ∈ 𝒪[K] := sub_cosetRep_cosetIndex_mem_integer hζ hπ y
    have hq : 1 < p ^ c := Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
    let coeff : Fin c → ℕ := fun j ↦ (((n % p ^ c) / p ^ (j : ℕ)) % p +
      ((m % p ^ c) / p ^ (j : ℕ)) % p) % p
    let d : ℕ := ∑ j : Fin c, coeff j * p ^ (j : ℕ)
    obtain ⟨hd_lt, hd_digit⟩ := base_p_digit_extraction coeff fun j ↦
      Nat.mod_lt _ (Fact.out : p.Prime).pos
    have hd_eq : digitBlock p c ζ π (n % p ^ c) + digitBlock p c ζ π (m % p ^ c) =
        digitBlock p c ζ π d := by
      simp only [digitBlock_def, ← add_mul, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hd_digit j, ← add_nsmul]
      dsimp only [coeff]
      have hmod := Nat.mod_add_div (((n % p ^ c) / p ^ (j : ℕ)) % p +
        ((m % p ^ c) / p ^ (j : ℕ)) % p) p
      calc (((n % p ^ c) / p ^ (j : ℕ)) % p + ((m % p ^ c) / p ^ (j : ℕ)) % p) • ζ j
        _ = ((((n % p ^ c) / p ^ (j : ℕ)) % p + ((m % p ^ c) / p ^ (j : ℕ)) % p) % p +
              p * ((((n % p ^ c) / p ^ (j : ℕ)) % p +
                ((m % p ^ c) / p ^ (j : ℕ)) % p) / p)) • ζ j := by rw [hmod]
        _ = ((((n % p ^ c) / p ^ (j : ℕ)) % p +
              ((m % p ^ c) / p ^ (j : ℕ)) % p) % p) • ζ j := by
              rw [add_nsmul, mul_nsmul, nsmul_eq_mul p (ζ j), CharP.cast_eq_zero K p,
                zero_mul, smul_zero, add_zero]
    have hd0 : d % p = coeff ⟨0, hc⟩ := by
      have h0 := hd_digit ⟨0, hc⟩
      simpa using h0
    obtain ⟨r, hr⟩ := cosetRep_add_mem_range (hc := hc) ζ π (n / p ^ c) (m / p ^ c)
    have hsum_rep : cosetRep p c ζ π n + cosetRep p c ζ π m =
        cosetRep p c ζ π (r * (p ^ c) + d) := by
      have hstep := cosetRep_step p c hc ζ π (r * (p ^ c) + d)
      rw [add_comm (r * p ^ c) d, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd_lt,
        Nat.add_mul_div_right _ _ (zero_lt_one.trans hq), Nat.div_eq_of_lt hd_lt, zero_add]
        at hstep
      rw [add_comm (r * p ^ c) d, hstep, ← hr, ← hd_eq, cosetRep_step p c hc ζ π n,
        cosetRep_step p c hc ζ π m]; ring
    have hidx : cosetIndex hζ hπ (x + y) = r * (p ^ c) + d := by
      apply cosetIndex_eq_of_sub_mem_integer hζ hπ
      rw [← hsum_rep, show x + y - (cosetRep p c ζ π n + cosetRep p c ζ π m) =
        (x - cosetRep p c ζ π n) + (y - cosetRep p c ζ π m) by ring]
      exact add_mem hx hy
    rw [hidx, add_comm (r * p ^ c) d, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd_lt, hd0]
    simp [coeff, Nat.cast_add]

theorem leadingCharCoord_apply {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (x : K) :
    leadingCharCoord hζ hπ x = ((cosetIndex hζ hπ x % (p ^ c)) % p : ℕ) := rfl

/-- Explicit smooth unitary additive character $\chi : K^+ \to \mathbb{C}^\times$ in prime
characteristic $p > 0$ (Section 2.1, lines 89–95):
$\chi(\zeta_0 \varpi^{-1}) = \exp(2\pi i / p)$ and $\chi = 1$ on $\mathcal{O}_K$ and on all
other basis elements $\zeta_\mu \varpi^{-j}$. -/
noncomputable def explicitChar {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    AddChar K ℂ where
  toFun x := Complex.exp (2 * Real.pi * Complex.I *
    (((leadingCharCoord hζ hπ x).val : ℝ) / (p : ℝ)))
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [map_add, ← Complex.exp_add]
    have hval : ((leadingCharCoord hζ hπ x + leadingCharCoord hζ hπ y).val : ℕ) =
        ((leadingCharCoord hζ hπ x).val + (leadingCharCoord hζ hπ y).val) % p :=
      ZMod.val_add _ _
    have hmod := Nat.mod_add_div
      ((leadingCharCoord hζ hπ x).val + (leadingCharCoord hζ hπ y).val) p
    set q := ((leadingCharCoord hζ hπ x).val + (leadingCharCoord hζ hπ y).val) / p
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hexp_eq :
        (2 * Real.pi * Complex.I *
          (((leadingCharCoord hζ hπ x).val : ℝ) / (p : ℝ))) +
        (2 * Real.pi * Complex.I *
          (((leadingCharCoord hζ hπ y).val : ℝ) / (p : ℝ))) =
        (2 * Real.pi * Complex.I *
          (((leadingCharCoord hζ hπ x + leadingCharCoord hζ hπ y).val : ℝ) / (p : ℝ))) +
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast [hval]
      have hmodC : (((leadingCharCoord hζ hπ x).val : ℂ) +
          ((leadingCharCoord hζ hπ y).val : ℂ)) =
          ((((leadingCharCoord hζ hπ x).val + (leadingCharCoord hζ hπ y).val) % p : ℕ) : ℂ) +
            (p : ℂ) * (q : ℂ) := by
        exact_mod_cast hmod.symm
      calc 2 * ↑Real.pi * Complex.I * (↑(leadingCharCoord hζ hπ x).val / ↑p) +
            2 * ↑Real.pi * Complex.I * (↑(leadingCharCoord hζ hπ y).val / ↑p)
        _ = 2 * ↑Real.pi * Complex.I *
              ((↑(leadingCharCoord hζ hπ x).val + ↑(leadingCharCoord hζ hπ y).val) / ↑p) := by
              ring
        _ = 2 * ↑Real.pi * Complex.I *
              ((↑(((leadingCharCoord hζ hπ x).val + (leadingCharCoord hζ hπ y).val) % p) +
                ↑p * ↑q) / ↑p) := by rw [hmodC]
        _ = 2 * ↑Real.pi * Complex.I *
              (↑(((leadingCharCoord hζ hπ x).val + (leadingCharCoord hζ hπ y).val) % p) / ↑p) +
              ↑q * (2 * ↑Real.pi * Complex.I) := by
              field_simp [hp0]
    rw [hexp_eq, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem explicitChar_apply {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (x : K) :
    explicitChar hζ hπ x = Complex.exp (2 * Real.pi * Complex.I *
      (((leadingCharCoord hζ hπ x).val : ℝ) / (p : ℝ))) := rfl

/-- $\chi(z) = 1$ for every $z \in \mathcal{O}_K$. -/
@[simp, grind =]
theorem explicitChar_of_mem_integer {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    {z : K} (hz : z ∈ 𝒪[K]) :
    explicitChar hζ hπ z = 1 := by
  have hidx : cosetIndex hζ hπ z = 0 :=
    cosetIndex_eq_of_sub_mem_integer hζ hπ (by simpa using hz)
  simp [explicitChar, leadingCharCoord, hidx]

/-- $\chi(\varpi^{-1}) = \exp(2\pi i / p)$ (Section 2.1, line 92). -/
theorem explicitChar_uniformizer_inv {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    explicitChar hζ hπ ((π⁻¹ : Kˣ) : K) =
      Complex.exp (2 * Real.pi * Complex.I * (1 / (p : ℝ))) := by
  have h1_lt_q : 1 < p ^ c := Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hu1 : cosetRep p c ζ π 1 = ((π⁻¹ : Kˣ) : K) := by
    rw [cosetRep_of_lt p c hc ζ π h1_lt_q, digitBlock_def, Finset.sum_eq_single ⟨0, hc⟩]
    · simp [hζ.2.2.1, Nat.mod_eq_of_lt hp1]
    · intro i _ hi0
      have hi_pos : 1 ≤ (i : ℕ) := Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))
      have hp_pow : 1 < p ^ (i : ℕ) :=
        Nat.one_lt_pow (by omega) hp1
      simp [Nat.div_eq_of_lt hp_pow]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hidx : cosetIndex hζ hπ ((π⁻¹ : Kˣ) : K) = 1 := by
    rw [← hu1, cosetIndex_cosetRep]
  simp only [explicitChar, leadingCharCoord, AddChar.coe_mk, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, hidx, Nat.mod_eq_of_lt h1_lt_q, Nat.mod_eq_of_lt hp1, Nat.cast_one,
    ZMod.val_one, one_div]
  simp

/-- $\chi(\varpi^{-1}) \ne 1$, showing $\chi$ is nontrivial on
$\mathfrak{B}^{-1} = \varpi^{-1}\mathcal{O}_K$. -/
theorem explicitChar_uniformizer_inv_ne_one {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    explicitChar hζ hπ ((π⁻¹ : Kˣ) : K) ≠ 1 := by
  rw [explicitChar_uniformizer_inv hζ hπ]
  intro heq
  rw [Complex.exp_eq_one_iff] at heq
  rcases heq with ⟨k, hk⟩
  have h2pi : (2 * Real.pi * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hk_eq : ((1 : ℂ) / (p : ℂ)) = (k : ℂ) := by
    apply mul_left_cancel₀ h2pi
    calc 2 * ↑Real.pi * Complex.I * (1 / ↑p)
      _ = ↑k * (2 * ↑Real.pi * Complex.I) := by simpa using hk
      _ = 2 * ↑Real.pi * Complex.I * ↑k := by ring
  have hk_real : (1 : ℝ) / (p : ℝ) = (k : ℝ) := by
    have hk_re := congrArg Complex.re hk_eq
    simpa using hk_re
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpos : (0 : ℝ) < (k : ℝ) := by rw [← hk_real]; positivity
  have hlt1 : (k : ℝ) < 1 := by rw [← hk_real]; rw [div_lt_one (by linarith)]; linarith
  have hk_int_pos : (0 : ℤ) < k := by exact_mod_cast hpos
  have hk_int_lt : k < 1 := by exact_mod_cast hlt1
  omega

/-- `explicitChar` is a smooth nontrivial unitary additive character on $K$ with conductor $0$. -/
theorem isSmoothUnitaryAddChar_explicitChar {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) :
    IsSmoothUnitaryAddChar (explicitChar hζ hπ) := by
  refine ⟨?_, ?_, ((π⁻¹ : Kˣ) : K), explicitChar_uniformizer_inv_ne_one hζ hπ⟩
  · rw [continuous_iff_continuousAt]
    intro x₀
    have hopen : IsOpen (x₀ +ᵥ (𝒪[K] : Set K)) := Valuation.isOpen_integer.vadd x₀
    have hmem : x₀ ∈ x₀ +ᵥ (𝒪[K] : Set K) := ⟨0, zero_mem 𝒪[K], add_zero x₀⟩
    refine ContinuousAt.congr_of_eventuallyEq (f := fun _ : K ↦ explicitChar hζ hπ x₀)
      continuousAt_const (Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun x hx ↦ ?_)
    rcases hx with ⟨z, hz, hxz⟩
    rw [← hxz]
    dsimp only
    rw [vadd_eq_add, AddChar.map_add_eq_mul, explicitChar_of_mem_integer hζ hπ hz, mul_one]
  · intro x
    have hre : (2 * Real.pi * Complex.I *
        (((leadingCharCoord hζ hπ x).val : ℝ) / (p : ℝ))).re = 0 := by
      simp [Complex.mul_re]
    rw [explicitChar, AddChar.coe_mk, Complex.norm_exp, hre, Real.exp_zero]

/-- In characteristic $p > 0$, $\chi(u(n)\,u(m)) = 1$ for all $n, m \in \mathbb{N}$
(used for integral periodicity in Section 2.2, lines 163–166). -/
theorem explicitChar_cosetRep_mul_cosetRep {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (n m : ℕ) :
    explicitChar hζ hπ (cosetRep p c ζ π n * cosetRep p c ζ π m) = 1 := by
  have hmul_closure := hζ.2.2.2.2
  have hq : 1 < p ^ c := Nat.one_lt_pow hc.ne' (Fact.out : p.Prime).one_lt
  have hq_pos : 0 < p ^ c := zero_lt_one.trans hq
  have hpi_inv : ((π ^ (-((1 : ℕ) : ℤ)) : Kˣ) : K) = ((π⁻¹ : Kˣ) : K) := by
    congr 1
    exact zpow_neg_one π
  let InHighCoset : K → Prop := fun x ↦ ∃ M : ℕ, x = cosetRep p c ζ π (M * p ^ c)
  have hzero_mem : InHighCoset 0 := ⟨0, by simp⟩
  have hadd_mem : ∀ {x y : K}, InHighCoset x → InHighCoset y → InHighCoset (x + y) := by
    rintro x y ⟨M₁, rfl⟩ ⟨M₂, rfl⟩
    have hshift : cosetRep p c ζ π (M₁ * p ^ c) + cosetRep p c ζ π (M₂ * p ^ c) =
        (cosetRep p c ζ π M₁ + cosetRep p c ζ π M₂) * ((π⁻¹ : Kˣ) : K) := by
      have h1 := cosetRep_mul_pow_add p c hc ζ π M₁ 1 0 (pow_pos hq_pos 1)
      have h2 := cosetRep_mul_pow_add p c hc ζ π M₂ 1 0 (pow_pos hq_pos 1)
      simp only [pow_one, add_zero, cosetRep_zero] at h1 h2
      rw [h1, h2, hpi_inv]; ring
    obtain ⟨M₃, hM₃⟩ := cosetRep_add_mem_range (hc := hc) ζ π M₁ M₂
    have h3 := cosetRep_mul_pow_add p c hc ζ π M₃ 1 0 (pow_pos hq_pos 1)
    simp only [pow_one, add_zero, cosetRep_zero] at h3
    rw [hpi_inv] at h3
    exact ⟨M₃, by rw [hshift, hM₃, ← h3]⟩
  have hmul_pi_inv : ∀ {x : K}, InHighCoset x → InHighCoset (x * ((π⁻¹ : Kˣ) : K)) := by
    rintro x ⟨M, rfl⟩
    refine ⟨M * p ^ c, ?_⟩
    have h1 := cosetRep_mul_pow_add p c hc ζ π (M * p ^ c) 1 0 (pow_pos hq_pos 1)
    simp only [pow_one, add_zero, cosetRep_zero] at h1
    rw [hpi_inv] at h1
    exact h1.symm
  suffices hex : InHighCoset (cosetRep p c ζ π n * cosetRep p c ζ π m) by
    rcases hex with ⟨M, hM⟩
    have hidx : cosetIndex hζ hπ (cosetRep p c ζ π n * cosetRep p c ζ π m) = M * p ^ c := by
      rw [hM, cosetIndex_cosetRep]
    simp [explicitChar, leadingCharCoord, hidx]
  -- Base case: product of two digitBlocks lies in `InHighCoset`
  have hdb_prod : ∀ d₁ d₂ : ℕ, InHighCoset (digitBlock p c ζ π d₁ * digitBlock p c ζ π d₂) := by
    intro d₁ d₂
    have hterm : ∀ a : Fin c → ZMod p,
        InHighCoset ((∑ i : Fin c, (a i).val • ζ i) * ((π ^ (-2 : ℤ) : Kˣ) : K)) := by
      intro a
      let d : ℕ := ∑ i : Fin c, (a i).val * p ^ (i : ℕ)
      obtain ⟨hd_lt, hd_digit⟩ := base_p_digit_extraction (fun i ↦ (a i).val) fun i ↦ ZMod.val_lt _
      have hdb : digitBlock p c ζ π d =
          (∑ i : Fin c, (a i).val • ζ i) * ((π⁻¹ : Kˣ) : K) := by
        rw [digitBlock_def]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hd_digit i]
      refine ⟨d, ?_⟩
      have hmul_rep := cosetRep_mul_pow_add p c hc ζ π d 1 0 (pow_pos hq_pos 1)
      simp only [pow_one, add_zero, cosetRep_zero] at hmul_rep
      rw [hmul_rep, cosetRep_of_lt p c hc ζ π hd_lt, hdb, mul_assoc, ← Units.val_mul,
        ← zpow_neg_one, ← zpow_add]
      congr 2
    have hpair : ∀ i j : Fin c, InHighCoset
        ((((d₁ / p ^ (i : ℕ)) % p) * ((d₂ / p ^ (j : ℕ)) % p)) •
          ((ζ i * ζ j) * ((π ^ (-2 : ℤ) : Kˣ) : K))) := by
      intro i j
      rcases hmul_closure i j with ⟨a, ha⟩
      rw [ha]
      set N := ((d₁ / p ^ (i : ℕ)) % p) * ((d₂ / p ^ (j : ℕ)) % p)
      induction N with
      | zero => simpa using hzero_mem
      | succ N ihN =>
        rw [succ_nsmul]
        exact hadd_mem ihN (hterm a)
    have hsum_prod : digitBlock p c ζ π d₁ * digitBlock p c ζ π d₂ =
        ∑ ij : Fin c × Fin c,
          ((((d₁ / p ^ (ij.1 : ℕ)) % p) * ((d₂ / p ^ (ij.2 : ℕ)) % p)) •
            ((ζ ij.1 * ζ ij.2) * ((π ^ (-2 : ℤ) : Kˣ) : K))) := by
      rw [Fintype.sum_prod_type]
      simp only [digitBlock_def]
      have hpow2 : ((π⁻¹ : Kˣ) : K) * ((π⁻¹ : Kˣ) : K) =
          ((π ^ (-2 : ℤ) : Kˣ) : K) := by
        rw [← Units.val_mul, ← zpow_neg_one, ← zpow_add]; congr 2
      calc ((∑ i : Fin c, ((d₁ / p ^ (i : ℕ)) % p : ℕ) • ζ i) * ((π⁻¹ : Kˣ) : K)) *
            ((∑ j : Fin c, ((d₂ / p ^ (j : ℕ)) % p : ℕ) • ζ j) * ((π⁻¹ : Kˣ) : K))
        _ = ((∑ i : Fin c, ((d₁ / p ^ (i : ℕ)) % p : ℕ) • ζ i) *
              (∑ j : Fin c, ((d₂ / p ^ (j : ℕ)) % p : ℕ) • ζ j)) *
              (((π⁻¹ : Kˣ) : K) * ((π⁻¹ : Kˣ) : K)) := by ring
        _ = ∑ i : Fin c, ∑ j : Fin c,
              ((((d₁ / p ^ (i : ℕ)) % p) * ((d₂ / p ^ (j : ℕ)) % p)) •
                ((ζ i * ζ j) * ((π ^ (-2 : ℤ) : Kˣ) : K))) := by
            rw [hpow2, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul]; ring
    rw [hsum_prod]
    induction (Finset.univ : Finset (Fin c × Fin c)) using Finset.cons_induction with
    | empty => simpa using hzero_mem
    | @cons ij S _ ihS =>
      rw [Finset.sum_cons]
      exact hadd_mem (hpair ij.1 ij.2) ihS
  -- Step 1: `digitBlock d₁ * cosetRep k ∈ InHighCoset` for all `k`
  have hdb_coset : ∀ (d₁ k : ℕ), InHighCoset (digitBlock p c ζ π d₁ * cosetRep p c ζ π k) := by
    intro d₁ k
    induction k using Nat.strong_induction_on with
    | ind k ihk =>
      by_cases hk0 : k = 0
      · simpa [hk0] using hzero_mem
      · rw [cosetRep_step p c hc ζ π k, mul_add, ← mul_assoc]
        exact hadd_mem (hdb_prod d₁ (k % p ^ c))
          (hmul_pi_inv (ihk (k / p ^ c) (Nat.div_lt_self (Nat.pos_of_ne_zero hk0) hq)))
  -- Step 2: `cosetRep n * cosetRep m ∈ InHighCoset` for all `n, m`
  induction n using Nat.strong_induction_on with
  | ind n ihn =>
    by_cases hn0 : n = 0
    · simpa [hn0] using hzero_mem
    · rw [cosetRep_step p c hc ζ π n, add_mul]
      refine hadd_mem (hdb_coset (n % p ^ c) m) ?_
      have hreassoc : (cosetRep p c ζ π (n / p ^ c) * ((π⁻¹ : Kˣ) : K)) * cosetRep p c ζ π m =
          (cosetRep p c ζ π (n / p ^ c) * cosetRep p c ζ π m) * ((π⁻¹ : Kˣ) : K) := by ring
      rw [hreassoc]
      exact hmul_pi_inv (ihn (n / p ^ c) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hq))

/-- The pairing character $\chi_y(x) = \chi(y x)$ on $K^+$ (Section 2.1, line 70). -/
noncomputable def charPairing {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (y : K) :
    AddChar K ℂ where
  toFun x := explicitChar hζ hπ (y * x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by rw [mul_add, AddChar.map_add_eq_mul]

@[simp, grind =]
theorem charPairing_apply {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (y x : K) :
    charPairing hζ hπ y x = explicitChar hζ hπ (y * x) := rfl

/-- $\chi_{u(n)}(u(m)) = 1$ for all $n, m \in \mathbb{N}$ (Section 2.2, line 164). -/
theorem charPairing_cosetRep_cosetRep {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (n m : ℕ) :
    charPairing hζ hπ (cosetRep p c ζ π n) (cosetRep p c ζ π m) = 1 :=
  explicitChar_cosetRep_mul_cosetRep hζ hπ n m

/-- Periodicity $\chi_{u(n)}(\omega + u(m)) = \chi_{u(n)}(\omega)$ for all $\omega \in K$ and
$n, m \in \mathbb{N}$. -/
theorem charPairing_cosetRep_add_cosetRep {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (ω : K) (n m : ℕ) :
    charPairing hζ hπ (cosetRep p c ζ π n) (ω + cosetRep p c ζ π m) =
      charPairing hζ hπ (cosetRep p c ζ π n) ω := by
  rw [AddChar.map_add_eq_mul, charPairing_cosetRep_cosetRep, mul_one]

/-- Orthonormality of $\{\chi_{u(n)}|_{\mathcal{O}_K} : n \in \mathbb{N}\}$ in $L^2(\mathcal{O}_K)$
(Section 2.1, line 70 & Section 2.2, line 160). -/
theorem integral_integer_charPairing_cosetRep [MeasurableSpace K] [BorelSpace K]
    {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (m n : ℕ) :
    ∫ x in (𝒪[K] : Set K),
      charPairing hζ hπ (cosetRep p c ζ π m) x *
        star (charPairing hζ hπ (cosetRep p c ζ π n) x) ∂(localAddHaar K) =
      if m = n then 1 else 0 := by
  have hchar := isSmoothUnitaryAddChar_explicitChar hζ hπ
  have hprod (x : K) :
      charPairing hζ hπ (cosetRep p c ζ π m) x *
        star (charPairing hζ hπ (cosetRep p c ζ π n) x) =
      explicitChar hζ hπ ((cosetRep p c ζ π m - cosetRep p c ζ π n) * x) := by
    rw [charPairing_apply, charPairing_apply, ← hchar.apply_neg,
      ← AddChar.map_add_eq_mul, ← neg_mul, ← add_mul, ← sub_eq_add_neg]
  simp_rw [hprod]
  split_ifs with hmn
  · subst hmn
    simp only [sub_self, zero_mul, AddChar.map_zero_eq_one, setIntegral_const, Measure.real,
      localAddHaar_integer, ENNReal.toReal_one, one_smul]
  · set z : K := cosetRep p c ζ π m - cosetRep p c ζ π n
    have hz_not_int : z ∉ 𝒪[K] := mt (cosetRep_sub_mem_integer_iff hζ hπ m n).mp hmn
    have hz_ne0 : z ≠ 0 := fun h0 ↦ hz_not_int (h0 ▸ zero_mem 𝒪[K])
    set q : ℚ≥0 := (Nat.card 𝓀[K] : ℚ≥0)
    have hq_gt1 : (1 : ℚ≥0) < q := by
      dsimp only [q]
      exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
    have hq_pos : (0 : ℚ≥0) < q := zero_lt_one.trans hq_gt1
    have hv_le : (normalizedValuation K (Units.mk0 z hz_ne0)).toAdd ≤ -1 := by
      by_contra hgt; push Not at hgt
      refine hz_not_int ?_
      rw [mem_integer_iff_normalizedAbsoluteValue_le_one,
        normalizedAbsoluteValue_apply_ne_zero z hz_ne0]
      exact zpow_le_one_of_nonpos₀ hq_gt1.le (by omega)
    let y₀ : K := ((π⁻¹ : Kˣ) : K) * (((Units.mk0 z hz_ne0)⁻¹ : Kˣ) : K)
    have hzy₀ : z * y₀ = ((π⁻¹ : Kˣ) : K) := by
      dsimp only [y₀]
      rw [← mul_assoc, mul_comm z _, mul_assoc, Units.val_inv_eq_inv_val]
      simp [mul_inv_cancel₀ hz_ne0]
    have hy₀_int : y₀ ∈ 𝒪[K] := by
      rw [mem_integer_iff_normalizedAbsoluteValue_le_one]
      have habs_prod : normalizedAbsoluteValue K z * normalizedAbsoluteValue K y₀ = q := by
        rw [← map_mul, hzy₀, normalizedAbsoluteValue_coe, map_inv, (isUniformizer_def π).mp hπ]
        simp [q]
      have hle_pos : (1 : ℤ) ≤ -(normalizedValuation K (Units.mk0 z hz_ne0)).toAdd := by omega
      have habs_z_ge : q ≤ normalizedAbsoluteValue K z := by
        rw [normalizedAbsoluteValue_apply_ne_zero z hz_ne0, ← zpow_one q]
        exact zpow_le_zpow_right₀ hq_gt1.le hle_pos
      have hmul_le : q * normalizedAbsoluteValue K y₀ ≤ q * 1 := by
        calc q * normalizedAbsoluteValue K y₀
          _ ≤ normalizedAbsoluteValue K z * normalizedAbsoluteValue K y₀ :=
              mul_le_mul_of_nonneg_right habs_z_ge zero_le
          _ = q * 1 := by rw [habs_prod, mul_one]
      exact (mul_le_mul_iff_right₀ hq_pos).mp hmul_le
    have hne1 : explicitChar hζ hπ (z * y₀) ≠ 1 := by
      rw [hzy₀]; exact explicitChar_uniformizer_inv_ne_one hζ hπ
    set I : ℂ := ∫ x in (𝒪[K] : Set K), explicitChar hζ hπ (z * x) ∂(localAddHaar K)
    have hshift : explicitChar hζ hπ (z * y₀) * I = I := by
      dsimp only [I]
      rw [← integral_const_mul]
      simp_rw [show ∀ x : K, explicitChar hζ hπ (z * y₀) * explicitChar hζ hπ (z * x) =
          explicitChar hζ hπ (z * (x + y₀)) from fun x ↦ by
        rw [mul_add, add_comm (z * x), AddChar.map_add_eq_mul]]
      have hO_meas : MeasurableSet (𝒪[K] : Set K) := Valuation.isOpen_integer.measurableSet
      rw [← integral_indicator hO_meas, ← integral_indicator hO_meas]
      have hind_shift (x : K) :
          (𝒪[K] : Set K).indicator (fun w ↦ explicitChar hζ hπ (z * (w + y₀))) x =
          (𝒪[K] : Set K).indicator (fun w ↦ explicitChar hζ hπ (z * w)) (x + y₀) := by
        have hmem_iff : x ∈ (𝒪[K] : Set K) ↔ x + y₀ ∈ (𝒪[K] : Set K) :=
          ⟨fun hx ↦ add_mem hx hy₀_int, fun hxy ↦ by simpa using sub_mem hxy hy₀_int⟩
        by_cases hx : x ∈ (𝒪[K] : Set K) <;> simp [hx, hmem_iff.mp, mt hmem_iff.mpr]
      simp_rw [hind_shift]
      rw [localAddHaar_def]
      exact integral_add_right_eq_self
        ((𝒪[K] : Set K).indicator fun w ↦ explicitChar hζ hπ (z * w)) y₀
    exact (mul_eq_zero.mp (show (explicitChar hζ hπ (z * y₀) - 1) * I = 0 by
      linear_combination hshift)).resolve_left (sub_ne_zero.mpr hne1)

end ExplicitCharacter

end Papers.arxiv_2110_11243
