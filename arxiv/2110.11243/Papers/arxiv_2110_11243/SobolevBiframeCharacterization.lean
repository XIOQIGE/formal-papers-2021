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

public import Papers.arxiv_2110_11243.SobolevWaveletBiframe

/-!
# $\mathcal{O}_K$-Periodization and Parseval Correlation Identity

This module formalizes the coset-scaling identities and Lemma 2.3 ($\mathcal{O}_K$-periodization
and $L^2(\mathcal{O}_K)$-Parseval correlation identity) from Section 2 of M. Y. Bhat,
*Characterization of Nonhomogeneous Wavelet Bi-frames for Reducing Subspaces of Sobolev Spaces
over Local Fields of Prime Characteristics* (`arXiv:2110.11243`).

## Main declarations

* `Papers.«arxiv-2110.11243».cosetOrder_eq_scaleCap`: agreement of `cosetOrder p c k` with
  `scaleCap (p ^ c) k` for $k \ne 0$.
* `Papers.«arxiv-2110.11243».cosetRep_neg_mem_range`,
  `Papers.«arxiv-2110.11243».cosetRep_cosetSubEquiv`,
  `Papers.«arxiv-2110.11243».cosetRep_mul_pow_eq`: additive and scaling identities for coset
  representatives $u(k)$.
* `Papers.«arxiv-2110.11243».uniformizer_pow_mul_cosetRep_mem_integer`,
  `Papers.«arxiv-2110.11243».cosetRep_notMem_valuationBall_of_ge`,
  `Papers.«arxiv-2110.11243».cosetIndex_lt_of_mem_valuationBall`: valuation-ball bounds
  relating $x \in B_K(-R)$ to $u(k)$ with $k < (p^c)^R$.
* `Papers.«arxiv-2110.11243».periodizeToInteger`,
  `Papers.«arxiv-2110.11243».inner_integerCharL2_periodizeToInteger`,
  `Papers.«arxiv-2110.11243».periodized_correlation_identity`: $\mathcal{O}_K$-periodization and
  Parseval correlation identity (Lemma 2.3).

## Source correspondence

* `main.tex` (Section 2, lines 180–212):
  - Lemma 2.3 (`l 2.3`, lines 182–211): `inner_integerCharL2_periodizeToInteger`,
    `periodized_correlation_identity`.
-/

public section
noncomputable section

open Filter MeasureTheory Measure Set Topology ValuativeRel TauCeti
open scoped ENNReal NNReal Pointwise InnerProductSpace lp

namespace Papers.arxiv_2110_11243

section PeriodizationAndCosets

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]
  {p c : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- For $k \ne 0$, `cosetOrder p c k` agrees with `scaleCap (p ^ c) k`. -/
theorem cosetOrder_eq_scaleCap {hc : 0 < c} {k : ℕ} (hk : k ≠ 0) :
    cosetOrder p c k = scaleCap (p ^ c) k := by
  have hq : 2 ≤ p ^ c := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc 2 = 2 ^ 1 := by ring
      _ ≤ p ^ 1 := Nat.pow_le_pow_left hp2 1
      _ ≤ p ^ c := Nat.pow_le_pow_right (by omega) hc
  have hnot_dvd : ∀ n : ℕ, n ≠ 0 → ¬ (p ^ c) ^ (scaleCap (p ^ c) n + 1) ∣ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      rw [scaleCap_step hq hn]
      split_ifs with hdvd
      · rcases hdvd with ⟨m, hm_eq⟩
        have hm0 : m ≠ 0 := fun h0 ↦ hn (by rw [hm_eq, h0, mul_zero])
        rw [hm_eq, Nat.mul_div_cancel_left _ (by omega : 0 < p ^ c)]
        intro hdiv
        have hdiv' : (p ^ c) * (p ^ c) ^ (scaleCap (p ^ c) m + 1) ∣ (p ^ c) * m := by
          convert hdiv using 1; ring
        exact ih m (hm_eq ▸ (Nat.lt_mul_iff_one_lt_left (Nat.pos_of_ne_zero hm0)).mpr hq) hm0
          ((Nat.mul_dvd_mul_iff_left (by omega : 0 < p ^ c)).mp hdiv')
      · rw [zero_add, pow_one]; exact hdvd
  refine le_antisymm ?_ ?_
  · exact Nat.lt_succ_iff.mp (by
      by_contra hge; push Not at hge
      have h1 : (p ^ c) ^ (scaleCap (p ^ c) k + 1) ∣ k :=
        (pow_dvd_iff_le_cosetOrder (p := p) (c := c) (hc := hc) hk _).mpr hge
      exact hnot_dvd k hk h1)
  · exact (pow_dvd_iff_le_cosetOrder (p := p) (c := c) (hc := hc) hk _).mp
      (pow_scaleCap_dvd hq k hk)

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] in
/-- In characteristic $p$, $-u(m) \in \mathrm{range}(u)$ for every $m \in \mathbb{N}$. -/
theorem cosetRep_neg_mem_range {hc : 0 < c} (ζ : Fin c → K) (π : Kˣ) (m : ℕ) :
    -cosetRep p c ζ π m ∈ Set.range (cosetRep p c ζ π) := by
  have hnsmul : ∀ r : ℕ, r • cosetRep p c ζ π m ∈ Set.range (cosetRep p c ζ π) := by
    intro r
    induction r with
    | zero => exact ⟨0, by simp⟩
    | succ r ihr =>
      rcases ihr with ⟨n, hn⟩
      rw [succ_nsmul, ← hn]
      rcases cosetRep_add_mem_range (hc := hc) ζ π n m with ⟨m', hm'⟩
      exact ⟨m', hm'.symm⟩
  have hneg_eq : -cosetRep p c ζ π m = (p - 1) • cosetRep p c ζ π m := by
    apply add_right_cancel (b := cosetRep p c ζ π m)
    rw [neg_add_cancel, ← succ_nsmul, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
    simp [nsmul_eq_mul]
  rw [hneg_eq]
  exact hnsmul (p - 1)

omit [MeasurableSpace K] [BorelSpace K] in
/-- Exact coset-representative subtraction identity
$u(\mathrm{cosetSubEquiv}(m)(n)) = u(n) - u(m)$ in characteristic $p$. -/
theorem cosetRep_cosetSubEquiv {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π) (m n : ℕ) :
    cosetRep p c ζ π (cosetSubEquiv hζ hπ m n) =
      cosetRep p c ζ π n - cosetRep p c ζ π m := by
  rcases cosetRep_sub_mem_range (p := p) (c := c) (hc := hc) ζ π n m with ⟨k, hk⟩
  rw [cosetSubEquiv_apply, hk, cosetIndex_cosetRep]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [MeasurableSpace K] [BorelSpace K] [CharP K p] in
/-- Scaling relation $\mathfrak{p}^j u((p^c)^j r) = u(r)$ for all $j, r \in \mathbb{N}$. -/
theorem cosetRep_mul_pow_eq {hc : 0 < c} (ζ : Fin c → K) (π : Kˣ) (j r : ℕ) :
    ((π ^ (j : ℤ) : Kˣ) : K) * cosetRep p c ζ π ((p ^ c) ^ j * r) =
      cosetRep p c ζ π r := by
  have hmul := cosetRep_mul_pow_add p c hc ζ π r j 0
    (pow_pos (pow_pos (Fact.out : p.Prime).pos c) j)
  rw [add_zero, cosetRep_zero, add_zero] at hmul
  rw [Nat.mul_comm ((p ^ c) ^ j) r, hmul, mul_comm (cosetRep p c ζ π r), ← mul_assoc,
    ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]

omit [MeasurableSpace K] [BorelSpace K] [CharP K p] in
/-- For $r < (p^c)^R$, $\mathfrak{p}^R u(r) \in \mathcal{O}_K$. -/
theorem uniformizer_pow_mul_cosetRep_mem_integer {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (R r : ℕ) (hr : r < (p ^ c) ^ R) :
    ((π ^ (R : ℤ) : Kˣ) : K) * cosetRep p c ζ π r ∈ 𝒪[K] := by
  have hq_pos : 0 < p ^ c := pow_pos (Fact.out : p.Prime).pos c
  have hπ_int : (π : K) ∈ 𝒪[K] := by
    rcases (isUniformizer_iff_exists_irreducible K π).mp hπ with ⟨ϖ, _, hϖπ⟩
    exact hϖπ ▸ ϖ.2
  induction R generalizing r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    simp [hr0]
  | succ R ihR =>
    have hdiv_lt : r / (p ^ c) < (p ^ c) ^ R := by
      rw [Nat.div_lt_iff_lt_mul hq_pos]; rwa [← pow_succ]
    rw [cosetRep_step p c hc, mul_add]
    refine add_mem ?_ ?_
    · rw [digitBlock_def, mul_comm _ ((π⁻¹ : Kˣ) : K), ← mul_assoc, ← Units.val_mul,
        zpow_natCast, pow_succ, mul_assoc (π ^ R), mul_inv_cancel, mul_one,
        Units.val_pow_eq_pow_val]
      exact mul_mem (pow_mem hπ_int R) (sum_mem fun i _ ↦ nsmul_mem (hζ.2.1 i) _)
    · have hcancel : ((π ^ ((R + 1 : ℕ) : ℤ) : Kˣ) : K) *
          (cosetRep p c ζ π (r / p ^ c) * ((π⁻¹ : Kˣ) : K)) =
          ((π ^ (R : ℤ) : Kˣ) : K) * cosetRep p c ζ π (r / p ^ c) := by
        rw [mul_comm (cosetRep p c ζ π (r / p ^ c)), ← mul_assoc, ← Units.val_mul,
          zpow_natCast, zpow_natCast, pow_succ, mul_assoc (π ^ R), mul_inv_cancel, mul_one]
      rw [hcancel]
      exact ihR (r / p ^ c) hdiv_lt

omit [MeasurableSpace K] [BorelSpace K] in
/-- If $m \ge (p^c)^R$, then $u(m) \notin B_K(-R)$. -/
theorem cosetRep_notMem_valuationBall_of_ge {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (R m : ℕ) (hm : (p ^ c) ^ R ≤ m) :
    cosetRep p c ζ π m ∉ valuationBall K (-(R : ℤ)) := by
  intro hmem
  have hpi_pow_int : ((π ^ (R : ℤ) : Kˣ) : K) * cosetRep p c ζ π m ∈ 𝒪[K] := by
    rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ)), mem_smul_set]
      at hmem
    rcases hmem with ⟨z, hz, hzeq⟩
    rw [← hzeq]
    change ((π ^ (R : ℤ) : Kˣ) : K) * (((π ^ (-(R : ℤ)) : Kˣ) : K) * (z : K)) ∈ 𝒪[K]
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
      Units.val_one, one_mul]
    exact hz
  have hqR_pos : 0 < (p ^ c) ^ R := pow_pos (pow_pos (Fact.out : p.Prime).pos c) R
  have hdecomp := cosetRep_mul_pow_add p c hc ζ π (m / (p ^ c) ^ R) R (m % (p ^ c) ^ R)
    (Nat.mod_lt m hqR_pos)
  rw [Nat.mul_comm (m / (p ^ c) ^ R), Nat.div_add_mod] at hdecomp
  have hmul : ((π ^ (R : ℤ) : Kˣ) : K) * cosetRep p c ζ π m =
      cosetRep p c ζ π (m / (p ^ c) ^ R) +
        ((π ^ (R : ℤ) : Kˣ) : K) * cosetRep p c ζ π (m % (p ^ c) ^ R) := by
    rw [hdecomp, mul_add, mul_comm (cosetRep p c ζ π (m / (p ^ c) ^ R)), ← mul_assoc,
      ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]
  have hrem_int : ((π ^ (R : ℤ) : Kˣ) : K) * cosetRep p c ζ π (m % (p ^ c) ^ R) ∈ 𝒪[K] :=
    uniformizer_pow_mul_cosetRep_mem_integer hζ hπ R (m % (p ^ c) ^ R) (Nat.mod_lt m hqR_pos)
  have hquot_int : cosetRep p c ζ π (m / (p ^ c) ^ R) ∈ 𝒪[K] := by
    have heq : cosetRep p c ζ π (m / (p ^ c) ^ R) =
        ((π ^ (R : ℤ) : Kˣ) : K) * cosetRep p c ζ π m -
          ((π ^ (R : ℤ) : Kˣ) : K) * cosetRep p c ζ π (m % (p ^ c) ^ R) := by
      rw [hmul]; ring
    rw [heq]; exact sub_mem hpi_pow_int hrem_int
  have hquot0 : m / (p ^ c) ^ R = 0 :=
    (cosetRep_mem_integer_iff hζ hπ (m / (p ^ c) ^ R)).mp hquot_int
  have hlt : m < (p ^ c) ^ R := (Nat.div_eq_zero_iff_lt hqR_pos).mp hquot0
  omega

omit [MeasurableSpace K] [BorelSpace K] in
/-- For $x \in \mathcal{O}_K$ and $m \ge (p^c)^R$, $x + u(m) \notin B_K(-R)$. -/
theorem add_cosetRep_notMem_valuationBall_of_ge {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (R m : ℕ) (hm : (p ^ c) ^ R ≤ m) {x : K} (hx : x ∈ (𝒪[K] : Set K)) :
    x + cosetRep p c ζ π m ∉ valuationBall K (-(R : ℤ)) := by
  intro hmem
  have hx_ball : x ∈ valuationBall K (-(R : ℤ)) := by
    rw [← valuationBall_zero] at hx
    rw [mem_valuationBall_iff] at hx ⊢
    rcases hx with rfl | hle
    · exact Or.inl rfl
    · exact Or.inr ((WithZero.exp_le_exp.mpr (by omega)).trans hle)
  have hu_ball : cosetRep p c ζ π m ∈ valuationBall K (-(R : ℤ)) := by
    have heq : cosetRep p c ζ π m = (x + cosetRep p c ζ π m) + (-x) := by ring
    rw [heq]
    exact add_mem_valuationBall hmem (neg_mem_valuationBall hx_ball)
  exact cosetRep_notMem_valuationBall_of_ge hζ hπ R m hm hu_ball

omit [MeasurableSpace K] [BorelSpace K] in
/-- Conversely, for $x \in B_K(-R)$, the unique coset index `cosetIndex x` satisfies
`cosetIndex x < (p ^ c) ^ R`. -/
theorem cosetIndex_lt_of_mem_valuationBall {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (R : ℕ) {x : K} (hx : x ∈ valuationBall K (-(R : ℤ))) :
    cosetIndex hζ hπ x < (p ^ c) ^ R := by
  by_contra hge; push Not at hge
  have hsub : x - cosetRep p c ζ π (cosetIndex hζ hπ x) ∈ (𝒪[K] : Set K) :=
    sub_cosetRep_cosetIndex_mem_integer hζ hπ x
  have heq : x = (x - cosetRep p c ζ π (cosetIndex hζ hπ x)) +
      cosetRep p c ζ π (cosetIndex hζ hπ x) := by ring
  rw [heq] at hx
  exact add_cosetRep_notMem_valuationBall_of_ge hζ hπ R (cosetIndex hζ hπ x) hge hsub hx

/-- Finite $\mathcal{O}_K$-periodization $Ph(\omega) = \sum_{m < (p^c)^R} h(\omega + u(m))$
in $L^2(\mathcal{O}_K)$ for a function $h$ supported in $B_K(-R)$. -/
def periodizeToInteger (p c : ℕ) (ζ : Fin c → K) (π : Kˣ)
    (R : ℕ) {h : K → ℂ}
    (hh_memLp : ∀ m : ℕ, MemLp (fun ω : K ↦ h (ω + cosetRep p c ζ π m)) 2 (integerAddHaar K)) :
    Lp ℂ 2 (integerAddHaar K) :=
  ∑ m ∈ Finset.range ((p ^ c) ^ R), (hh_memLp m).toLp _

/-- Fourier coefficient identity for $\mathcal{O}_K$-periodization (Lemma 2.3):
$\langle \chi_{u(n)}, Ph \rangle_{L^2(\mathcal{O}_K)} =
\int_K h(\omega)\overline{\chi_{u(n)}(\omega)}\,d\omega$. -/
theorem inner_integerCharL2_periodizeToInteger {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (R : ℕ) {h : K → ℂ}
    (hh_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → h ω = 0)
    (hh_memLp : ∀ m : ℕ, MemLp (fun ω : K ↦ h (ω + cosetRep p c ζ π m)) 2 (integerAddHaar K))
    (n : ℕ) :
    ⟪integerCharL2 hζ hπ n, periodizeToInteger p c ζ π R hh_memLp⟫_ℂ =
      ∫ ω, h ω * star (charPairing hζ hπ (cosetRep p c ζ π n) ω) ∂(localAddHaar K) := by
  rw [periodizeToInteger, inner_sum]
  have hO_meas : MeasurableSet (𝒪[K] : Set K) := Valuation.isOpen_integer.measurableSet
  have hterm (m : ℕ) :
      ⟪integerCharL2 hζ hπ n, (hh_memLp m).toLp _⟫_ℂ =
        ∫ ω in cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K),
          h ω * star (charPairing hζ hπ (cosetRep p c ζ π n) ω) ∂(localAddHaar K) := by
    rw [L2.inner_def]
    have hae : ∀ᵐ ω ∂(integerAddHaar K),
        inner ℂ ((integerCharL2 hζ hπ n : K → ℂ) ω)
          (((hh_memLp m).toLp _ : K → ℂ) ω) =
        h (ω + cosetRep p c ζ π m) *
          star (charPairing hζ hπ (cosetRep p c ζ π n) (ω + cosetRep p c ζ π m)) := by
      filter_upwards [MemLp.coeFn_toLp (integerCharMemLp hζ hπ n),
        MemLp.coeFn_toLp (hh_memLp m)] with ω h1 h2
      rw [integerCharL2_def, h1, h2, RCLike.inner_apply, starRingEnd_apply,
        charPairing_cosetRep_add_cosetRep hζ hπ ω n m, mul_comm]
    rw [integral_congr_ae hae, integerAddHaar_def]
    have hshift :
        (∫ ω in (𝒪[K] : Set K),
          h (ω + cosetRep p c ζ π m) *
            star (charPairing hζ hπ (cosetRep p c ζ π n) (ω + cosetRep p c ζ π m))
            ∂(localAddHaar K)) =
        ∫ ω in cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K),
          h ω * star (charPairing hζ hπ (cosetRep p c ζ π n) ω) ∂(localAddHaar K) := by
      rw [← integral_indicator hO_meas, ← integral_indicator (hO_meas.const_vadd _)]
      have hind_eq (ω : K) :
          (𝒪[K] : Set K).indicator
            (fun x ↦ h (x + cosetRep p c ζ π m) *
              star (charPairing hζ hπ (cosetRep p c ζ π n) (x + cosetRep p c ζ π m))) ω =
          (cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K)).indicator
            (fun x ↦ h x * star (charPairing hζ hπ (cosetRep p c ζ π n) x))
            (ω + cosetRep p c ζ π m) := by
        have hmem_iff : ω ∈ (𝒪[K] : Set K) ↔
            ω + cosetRep p c ζ π m ∈ cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K) := by
          simp only [Set.mem_vadd_set, vadd_eq_add]
          exact ⟨fun hω ↦ ⟨ω, hω, add_comm _ _⟩,
            fun ⟨y, hy, hy_eq⟩ ↦ by
              have : y = ω := add_left_cancel (hy_eq.trans (add_comm _ _))
              rwa [← this]⟩
        by_cases hω : ω ∈ (𝒪[K] : Set K) <;> simp [hω, hmem_iff.mp, mt hmem_iff.mpr]
      simp_rw [hind_eq, localAddHaar_def]
      exact integral_add_right_eq_self _ (cosetRep p c ζ π m)
    exact hshift
  simp_rw [hterm]
  have hdisj : (Finset.range ((p ^ c) ^ R) : Set ℕ).PairwiseDisjoint
      (fun m ↦ cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K)) := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [Set.mem_vadd_set, vadd_eq_add] at hx₁ hx₂
    rcases hx₁ with ⟨y₁, hy₁, rfl⟩
    rcases hx₂ with ⟨y₂, hy₂, hy_eq⟩
    have hdiff : cosetRep p c ζ π m₁ - cosetRep p c ζ π m₂ ∈ (𝒪[K] : Set K) := by
      have : cosetRep p c ζ π m₁ - cosetRep p c ζ π m₂ = y₂ - y₁ := by
        linear_combination -hy_eq
      rw [this]; exact sub_mem hy₂ hy₁
    exact hne ((cosetRep_sub_mem_integer_iff hζ hπ m₁ m₂).mp hdiff)
  have hint_on (m : ℕ) (_hm : m ∈ Finset.range ((p ^ c) ^ R)) :
      IntegrableOn (fun ω ↦ h ω * star (charPairing hζ hπ (cosetRep p c ζ π n) ω))
        (cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K)) (localAddHaar K) := by
    have h1 := (hh_memLp m).integrable_mul (integerCharMemLp hζ hπ n).star
    have hshift_int :
        IntegrableOn (fun ω ↦ h (ω + cosetRep p c ζ π m) *
          star (charPairing hζ hπ (cosetRep p c ζ π n) (ω + cosetRep p c ζ π m)))
          (𝒪[K] : Set K) (localAddHaar K) := by
      rw [IntegrableOn, ← integerAddHaar_def]
      refine h1.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.mul_apply, Pi.star_apply]
      rw [charPairing_cosetRep_add_cosetRep hζ hπ ω n m]
    rw [← integrable_indicator_iff hO_meas] at hshift_int
    rw [← integrable_indicator_iff (hO_meas.const_vadd _)]
    have hind_eq (ω : K) :
        (cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K)).indicator
          (fun x ↦ h x * star (charPairing hζ hπ (cosetRep p c ζ π n) x))
          (ω + cosetRep p c ζ π m) =
        (𝒪[K] : Set K).indicator
          (fun x ↦ h (x + cosetRep p c ζ π m) *
            star (charPairing hζ hπ (cosetRep p c ζ π n) (x + cosetRep p c ζ π m))) ω := by
      have hmem_iff : ω ∈ (𝒪[K] : Set K) ↔
          ω + cosetRep p c ζ π m ∈ cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K) := by
        simp only [Set.mem_vadd_set, vadd_eq_add]
        exact ⟨fun hω ↦ ⟨ω, hω, add_comm _ _⟩,
          fun ⟨y, hy, hy_eq⟩ ↦ by
            have : y = ω := add_left_cancel (hy_eq.trans (add_comm _ _))
            rwa [← this]⟩
      by_cases hω : ω ∈ (𝒪[K] : Set K) <;> simp [hω, hmem_iff.mp, mt hmem_iff.mpr]
    have hemb : MeasurableEmbedding (fun ω : K ↦ ω + cosetRep p c ζ π m) :=
      (Homeomorph.addRight (cosetRep p c ζ π m)).measurableEmbedding
    have hmap : Measure.map (fun ω : K ↦ ω + cosetRep p c ζ π m) (localAddHaar K) =
        localAddHaar K := by
      rw [localAddHaar_def]
      exact MeasureTheory.measurePreserving_add_right _ (cosetRep p c ζ π m) |>.map_eq
    have hcomp_int : Integrable
        (((cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K)).indicator
          (fun x ↦ h x * star (charPairing hζ hπ (cosetRep p c ζ π n) x))) ∘
          fun ω : K ↦ ω + cosetRep p c ζ π m) (localAddHaar K) :=
      hshift_int.congr (Filter.Eventually.of_forall fun ω ↦ (hind_eq ω).symm)
    rw [← hmap]
    exact hemb.integrable_map_iff.mpr hcomp_int
  rw [← integral_biUnion_finset _ (fun m _ ↦ hO_meas.const_vadd _) hdisj hint_on]
  have hsupp_sub : Function.support
      (fun ω ↦ h ω * star (charPairing hζ hπ (cosetRep p c ζ π n) ω)) ⊆
      ⋃ m ∈ Finset.range ((p ^ c) ^ R), cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K) := by
    intro ω hω
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hω
    have hball : ω ∈ valuationBall K (-(R : ℤ)) := by
      by_contra hnot; exact hω.1 (hh_supp ω hnot)
    simp only [mem_iUnion, Finset.mem_range]
    exact ⟨cosetIndex hζ hπ ω, cosetIndex_lt_of_mem_valuationBall hζ hπ R hball,
      mem_vadd_integer_cosetIndex hζ hπ ω⟩
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun ω hnot ↦
    Function.notMem_support.mp (fun hmem ↦ hnot (hsupp_sub hmem))

/-- Parseval correlation identity for $\mathcal{O}_K$-periodizations (Lemma 2.3): for functions
$h_1, h_2$ supported in $B_K(-R)$ whose coset translates lie in $L^2(\mathcal{O}_K)$,
$$\sum_{k=0}^\infty \left(\int_K h_1(\omega)\overline{\chi_{u(k)}(\omega)}\,d\omega\right)
\overline{\left(\int_K h_2(\omega)\overline{\chi_{u(k)}(\omega)}\,d\omega\right)} =
\sum_{k < (p^c)^R} \int_K h_1(\omega)\overline{h_2(\omega + u(k))}\,d\omega.$$ -/
theorem periodized_correlation_identity {hc : 0 < c} {ζ : Fin c → K}
    (hζ : IsResidueBasisLifts K p hc ζ) {π : Kˣ} (hπ : IsUniformizer K π)
    (R : ℕ) {h₁ h₂ : K → ℂ}
    (hh₁_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → h₁ ω = 0)
    (hh₂_supp : ∀ ω : K, ω ∉ valuationBall K (-(R : ℤ)) → h₂ ω = 0)
    (hh₁_memLp : ∀ m : ℕ, MemLp (fun ω : K ↦ h₁ (ω + cosetRep p c ζ π m)) 2 (integerAddHaar K))
    (hh₂_memLp : ∀ m : ℕ, MemLp (fun ω : K ↦ h₂ (ω + cosetRep p c ζ π m)) 2 (integerAddHaar K)) :
    HasSum (fun k : ℕ ↦
      (∫ ω, h₁ ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω) ∂(localAddHaar K)) *
      star (∫ ω, h₂ ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω) ∂(localAddHaar K)))
      (∑ k ∈ Finset.range ((p ^ c) ^ R),
        ∫ ω, h₁ ω * star (h₂ (ω + cosetRep p c ζ π k)) ∂(localAddHaar K)) := by
  have hparseval := (integerCharHilbertBasis hζ hπ).hasSum_inner_mul_inner
    (periodizeToInteger p c ζ π R hh₂_memLp) (periodizeToInteger p c ζ π R hh₁_memLp)
  have hterm_eq : (fun k : ℕ ↦
      ⟪periodizeToInteger p c ζ π R hh₂_memLp, integerCharHilbertBasis hζ hπ k⟫_ℂ *
        ⟪integerCharHilbertBasis hζ hπ k, periodizeToInteger p c ζ π R hh₁_memLp⟫_ℂ) =
      fun k : ℕ ↦
        (∫ ω, h₁ ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω) ∂(localAddHaar K)) *
        star (∫ ω, h₂ ω * star (charPairing hζ hπ (cosetRep p c ζ π k) ω) ∂(localAddHaar K)) := by
    ext k
    rw [integerCharHilbertBasis_apply, ← inner_conj_symm,
      inner_integerCharL2_periodizeToInteger hζ hπ R hh₁_supp hh₁_memLp k,
      inner_integerCharL2_periodizeToInteger hζ hπ R hh₂_supp hh₂_memLp k, mul_comm]
    rfl
  rw [hterm_eq] at hparseval
  convert hparseval using 1
  symm
  rw [L2.inner_def]
  have hO_meas : MeasurableSet (𝒪[K] : Set K) := Valuation.isOpen_integer.measurableSet
  have hdisj : (Finset.range ((p ^ c) ^ R) : Set ℕ).PairwiseDisjoint
      (fun m ↦ cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K)) := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [Set.mem_vadd_set, vadd_eq_add] at hx₁ hx₂
    rcases hx₁ with ⟨y₁, hy₁, rfl⟩
    rcases hx₂ with ⟨y₂, hy₂, hy_eq⟩
    have hdiff : cosetRep p c ζ π m₁ - cosetRep p c ζ π m₂ ∈ (𝒪[K] : Set K) := by
      have : cosetRep p c ζ π m₁ - cosetRep p c ζ π m₂ = y₂ - y₁ := by linear_combination -hy_eq
      rw [this]; exact sub_mem hy₂ hy₁
    exact hne ((cosetRep_sub_mem_integer_iff hζ hπ m₁ m₂).mp hdiff)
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
  have hae_int : ∀ᵐ ω ∂(integerAddHaar K),
      inner ℂ ((periodizeToInteger p c ζ π R hh₂_memLp : K → ℂ) ω)
        ((periodizeToInteger p c ζ π R hh₁_memLp : K → ℂ) ω) =
      ∑ m ∈ Finset.range ((p ^ c) ^ R), ∑ k ∈ Finset.range ((p ^ c) ^ R),
        h₁ (ω + cosetRep p c ζ π m) *
          star (h₂ ((ω + cosetRep p c ζ π m) + cosetRep p c ζ π k)) := by
    filter_upwards [coeFn_finset_sum (Finset.range ((p ^ c) ^ R)) (fun m ↦ (hh₁_memLp m).toLp _),
      coeFn_finset_sum (Finset.range ((p ^ c) ^ R)) (fun m ↦ (hh₂_memLp m).toLp _),
      (ae_ball_iff (Finset.range ((p ^ c) ^ R)).countable_toSet).mpr
        (fun m _ ↦ MemLp.coeFn_toLp (hh₁_memLp m)),
      (ae_ball_iff (Finset.range ((p ^ c) ^ R)).countable_toSet).mpr
        (fun m _ ↦ MemLp.coeFn_toLp (hh₂_memLp m)),
      ((integerAddHaar_def (K := K)).symm ▸
        (ae_restrict_iff' hO_meas |>.mpr (Filter.Eventually.of_forall fun ω hω ↦ hω)))] with
      ω hsum1 hsum2 h1m h2m hωO
    rw [periodizeToInteger, periodizeToInteger, hsum1, hsum2, RCLike.inner_apply,
      starRingEnd_apply, mul_comm]
    have hs1 : ∑ m ∈ Finset.range ((p ^ c) ^ R), ((hh₁_memLp m).toLp _ : K → ℂ) ω =
        ∑ m ∈ Finset.range ((p ^ c) ^ R), h₁ (ω + cosetRep p c ζ π m) :=
      Finset.sum_congr rfl fun m hm ↦ h1m m hm
    have hs2 : ∑ n ∈ Finset.range ((p ^ c) ^ R), ((hh₂_memLp n).toLp _ : K → ℂ) ω =
        ∑ n ∈ Finset.range ((p ^ c) ^ R), h₂ (ω + cosetRep p c ζ π n) :=
      Finset.sum_congr rfl fun n hn ↦ h2m n hn
    rw [hs1, hs2, mul_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hreindex : ∑ n ∈ Finset.range ((p ^ c) ^ R), h₂ (ω + cosetRep p c ζ π n) =
        ∑ k ∈ Finset.range ((p ^ c) ^ R), h₂ ((ω + cosetRep p c ζ π m) + cosetRep p c ζ π k) := by
      let e := cosetSubEquiv hζ hπ m
      have harg (n : ℕ) :
          h₂ (ω + cosetRep p c ζ π n) =
            h₂ ((ω + cosetRep p c ζ π m) + cosetRep p c ζ π (e n)) := by
        have heq : (ω + cosetRep p c ζ π m) + cosetRep p c ζ π (e n) =
            ω + cosetRep p c ζ π n := by
          rw [cosetRep_cosetSubEquiv hζ hπ m n]; ring
        rw [heq]
      simp_rw [harg]
      refine Finset.sum_bij_ne_zero (fun n _ _ ↦ e n) ?_ ?_ ?_ ?_
      · intro n _ hnz
        rw [Finset.mem_range]
        have hball : (ω + cosetRep p c ζ π m) + cosetRep p c ζ π (e n) ∈
            valuationBall K (-(R : ℤ)) := by
          by_contra hnot; exact hnz (hh₂_supp _ hnot)
        have hwm_ball : ω + cosetRep p c ζ π m ∈ valuationBall K (-(R : ℤ)) := by
          have hsub : (𝒪[K] : Set K) ⊆ valuationBall K (-(R : ℤ)) := by
            intro y hy
            rw [← valuationBall_zero] at hy
            rw [mem_valuationBall_iff] at hy ⊢
            rcases hy with rfl | hle
            · exact Or.inl rfl
            · exact Or.inr ((WithZero.exp_le_exp.mpr (by omega)).trans hle)
          have hidx_eq : cosetIndex hζ hπ (ω + cosetRep p c ζ π m) = m := by
            apply cosetIndex_eq_of_sub_mem_integer hζ hπ
            simpa using hωO
          by_contra hnot_wm
          exact absurd (hidx_eq ▸ hm) (not_lt.mpr (by
            by_contra hlt; push Not at hlt
            rw [hidx_eq] at hlt
            have hum : cosetRep p c ζ π m ∈ valuationBall K (-(R : ℤ)) := by
              rw [valuationBall_eq_smul_integer ((isUniformizer_def π).mp hπ) (-(R : ℤ)),
                mem_smul_set]
              have hpi_int := uniformizer_pow_mul_cosetRep_mem_integer hζ hπ R m hlt
              refine ⟨_, hpi_int, ?_⟩
              change ((π ^ (-(R : ℤ)) : Kˣ) : K) *
                (((π ^ (R : ℤ) : Kˣ) : K) * cosetRep p c ζ π m) = cosetRep p c ζ π m
              rw [← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
                Units.val_one, one_mul]
            exact hnot_wm (add_mem_valuationBall (hsub hωO) hum)))
        have huk_ball : cosetRep p c ζ π (e n) ∈ valuationBall K (-(R : ℤ)) := by
          have heq : cosetRep p c ζ π (e n) =
              ((ω + cosetRep p c ζ π m) + cosetRep p c ζ π (e n)) +
                (-(ω + cosetRep p c ζ π m)) := by
            ring
          rw [heq]; exact add_mem_valuationBall hball (neg_mem_valuationBall hwm_ball)
        by_contra hge; push Not at hge
        exact cosetRep_notMem_valuationBall_of_ge hζ hπ R (e n) hge huk_ball
      · intro n _ _ n₂ _ _ heq; exact e.injective heq
      · intro k hk hnz
        refine ⟨e.symm k, ?_, ?_, e.apply_symm_apply k⟩
        · rw [Finset.mem_range]
          have hball : ω + cosetRep p c ζ π (e.symm k) ∈ valuationBall K (-(R : ℤ)) := by
            by_contra hnot
            have h0 : h₂ ((ω + cosetRep p c ζ π m) + cosetRep p c ζ π k) = 0 := by
              have heq : (ω + cosetRep p c ζ π m) + cosetRep p c ζ π k =
                  ω + cosetRep p c ζ π (e.symm k) := by
                have h1 := cosetRep_cosetSubEquiv hζ hπ m (e.symm k)
                rw [e.apply_symm_apply] at h1
                calc (ω + cosetRep p c ζ π m) + cosetRep p c ζ π k
                  _ = ω + (cosetRep p c ζ π m +
                        (cosetRep p c ζ π ((cosetSubEquiv hζ hπ m).symm k) -
                          cosetRep p c ζ π m)) := by rw [← h1]; ring
                  _ = ω + cosetRep p c ζ π ((cosetSubEquiv hζ hπ m).symm k) := by ring
              rw [heq]; exact hh₂_supp _ hnot
            exact hnz h0
          have hidx_eq : cosetIndex hζ hπ (ω + cosetRep p c ζ π (e.symm k)) = e.symm k := by
            apply cosetIndex_eq_of_sub_mem_integer hζ hπ
            simpa using hωO
          rw [← hidx_eq]
          exact cosetIndex_lt_of_mem_valuationBall hζ hπ R hball
        · intro h0
          rw [e.apply_symm_apply] at h0
          exact hnz h0
      · intro n _ _; rfl
    rw [hreindex, star_sum, Finset.mul_sum]
  rw [integral_congr_ae hae_int]
  rw [integerAddHaar_def]
  have hint_m_k (m k : ℕ) :
      Integrable (fun ω ↦ h₁ (ω + cosetRep p c ζ π m) *
        star (h₂ ((ω + cosetRep p c ζ π m) + cosetRep p c ζ π k)))
        ((localAddHaar K).restrict (𝒪[K] : Set K)) := by
    have h1 := (hh₁_memLp m).integrable_mul (hh₂_memLp ((cosetSubEquiv hζ hπ m).symm k)).star
    rw [← integerAddHaar_def]
    refine h1.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.mul_apply, Pi.star_apply]
    have hsub := cosetRep_cosetSubEquiv hζ hπ m ((cosetSubEquiv hζ hπ m).symm k)
    rw [(cosetSubEquiv hζ hπ m).apply_symm_apply] at hsub
    have heq : (ω + cosetRep p c ζ π m) + cosetRep p c ζ π k =
        ω + cosetRep p c ζ π ((cosetSubEquiv hζ hπ m).symm k) := by
      calc (ω + cosetRep p c ζ π m) + cosetRep p c ζ π k
        _ = ω + (cosetRep p c ζ π m +
              (cosetRep p c ζ π ((cosetSubEquiv hζ hπ m).symm k) -
                cosetRep p c ζ π m)) := by rw [← hsub]; ring
        _ = ω + cosetRep p c ζ π ((cosetSubEquiv hζ hπ m).symm k) := by ring
    rw [heq]
  have integrable_sum_finset {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → K → ℂ)
      (hf : ∀ i ∈ s, Integrable (f i) ((localAddHaar K).restrict (𝒪[K] : Set K))) :
      Integrable (fun ω ↦ ∑ i ∈ s, f i ω) ((localAddHaar K).restrict (𝒪[K] : Set K)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i (hi : i ∈ s) ↦ hf i (Finset.mem_insert_of_mem hi))
  have integral_sum_finset {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → K → ℂ)
      (hf : ∀ i ∈ s, Integrable (f i) ((localAddHaar K).restrict (𝒪[K] : Set K))) :
      (∫ ω in (𝒪[K] : Set K), ∑ i ∈ s, f i ω ∂(localAddHaar K)) =
        ∑ i ∈ s, ∫ ω in (𝒪[K] : Set K), f i ω ∂(localAddHaar K) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_sum_finset s f fun i (hi : i ∈ s) ↦ hf i (Finset.mem_insert_of_mem hi))).trans
        (congrArg ((∫ ω in (𝒪[K] : Set K), f a ω ∂(localAddHaar K)) + ·)
          (ih fun i (hi : i ∈ s) ↦ hf i (Finset.mem_insert_of_mem hi)))
  rw [integral_sum_finset _ _ fun m _ ↦ integrable_sum_finset _ _ fun k _ ↦ hint_m_k m k]
  simp_rw [integral_sum_finset _ _ fun k _ ↦ hint_m_k _ k]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hshift_m (m : ℕ) :
      (∫ ω in (𝒪[K] : Set K),
        h₁ (ω + cosetRep p c ζ π m) *
          star (h₂ ((ω + cosetRep p c ζ π m) + cosetRep p c ζ π k)) ∂(localAddHaar K)) =
      ∫ ω in cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K),
        h₁ ω * star (h₂ (ω + cosetRep p c ζ π k)) ∂(localAddHaar K) := by
    rw [← integral_indicator hO_meas, ← integral_indicator (hO_meas.const_vadd _)]
    have hind_eq (ω : K) :
        (𝒪[K] : Set K).indicator
          (fun x ↦ h₁ (x + cosetRep p c ζ π m) *
            star (h₂ ((x + cosetRep p c ζ π m) + cosetRep p c ζ π k))) ω =
        (cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K)).indicator
          (fun x ↦ h₁ x * star (h₂ (x + cosetRep p c ζ π k))) (ω + cosetRep p c ζ π m) := by
      have hmem_iff : ω ∈ (𝒪[K] : Set K) ↔
          ω + cosetRep p c ζ π m ∈ cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K) := by
        simp only [Set.mem_vadd_set, vadd_eq_add]
        exact ⟨fun hω ↦ ⟨ω, hω, add_comm _ _⟩,
          fun ⟨y, hy, hy_eq⟩ ↦ by
            have : y = ω := add_left_cancel (hy_eq.trans (add_comm _ _))
            rwa [← this]⟩
      by_cases hω : ω ∈ (𝒪[K] : Set K) <;> simp [hω, hmem_iff.mp, mt hmem_iff.mpr]
    simp_rw [hind_eq, localAddHaar_def]
    exact integral_add_right_eq_self _ (cosetRep p c ζ π m)
  simp_rw [hshift_m]
  have hint_on_k (m : ℕ) (_hm : m ∈ Finset.range ((p ^ c) ^ R)) :
      IntegrableOn (fun ω ↦ h₁ ω * star (h₂ (ω + cosetRep p c ζ π k)))
        (cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K)) (localAddHaar K) := by
    rw [← integrable_indicator_iff (hO_meas.const_vadd _)]
    have h1 : IntegrableOn (fun ω ↦ h₁ (ω + cosetRep p c ζ π m) *
        star (h₂ ((ω + cosetRep p c ζ π m) + cosetRep p c ζ π k)))
        (𝒪[K] : Set K) (localAddHaar K) := hint_m_k m k
    rw [← integrable_indicator_iff hO_meas] at h1
    have hind_eq (ω : K) :
        (cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K)).indicator
          (fun x ↦ h₁ x * star (h₂ (x + cosetRep p c ζ π k))) (ω + cosetRep p c ζ π m) =
        (𝒪[K] : Set K).indicator
          (fun x ↦ h₁ (x + cosetRep p c ζ π m) *
            star (h₂ ((x + cosetRep p c ζ π m) + cosetRep p c ζ π k))) ω := by
      have hmem_iff : ω ∈ (𝒪[K] : Set K) ↔
          ω + cosetRep p c ζ π m ∈ cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K) := by
        simp only [Set.mem_vadd_set, vadd_eq_add]
        exact ⟨fun hω ↦ ⟨ω, hω, add_comm _ _⟩,
          fun ⟨y, hy, hy_eq⟩ ↦ by
            have : y = ω := add_left_cancel (hy_eq.trans (add_comm _ _))
            rwa [← this]⟩
      by_cases hω : ω ∈ (𝒪[K] : Set K) <;> simp [hω, hmem_iff.mp, mt hmem_iff.mpr]
    have hemb : MeasurableEmbedding (fun ω : K ↦ ω + cosetRep p c ζ π m) :=
      (Homeomorph.addRight (cosetRep p c ζ π m)).measurableEmbedding
    have hmap : Measure.map (fun ω : K ↦ ω + cosetRep p c ζ π m) (localAddHaar K) =
        localAddHaar K := by
      rw [localAddHaar_def]
      exact MeasureTheory.measurePreserving_add_right _ (cosetRep p c ζ π m) |>.map_eq
    have hcomp_int : Integrable
        (((cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K)).indicator
          (fun x ↦ h₁ x * star (h₂ (x + cosetRep p c ζ π k)))) ∘
          fun ω : K ↦ ω + cosetRep p c ζ π m) (localAddHaar K) :=
      h1.congr (Filter.Eventually.of_forall fun ω ↦ (hind_eq ω).symm)
    rw [← hmap]
    exact hemb.integrable_map_iff.mpr hcomp_int
  rw [← integral_biUnion_finset _ (fun m _ ↦ hO_meas.const_vadd _) hdisj hint_on_k]
  have hsupp_sub : Function.support
      (fun ω ↦ h₁ ω * star (h₂ (ω + cosetRep p c ζ π k))) ⊆
      ⋃ m ∈ Finset.range ((p ^ c) ^ R), cosetRep p c ζ π m +ᵥ (𝒪[K] : Set K) := by
    intro ω hω
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hω
    have hball : ω ∈ valuationBall K (-(R : ℤ)) := by
      by_contra hnot; exact hω.1 (hh₁_supp ω hnot)
    simp only [mem_iUnion, Finset.mem_range]
    exact ⟨cosetIndex hζ hπ ω, cosetIndex_lt_of_mem_valuationBall hζ hπ R hball,
      mem_vadd_integer_cosetIndex hζ hπ ω⟩
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun ω hnot ↦
    Function.notMem_support.mp (fun hmem ↦ hnot (hsupp_sub hmem))

end PeriodizationAndCosets

end Papers.arxiv_2110_11243
