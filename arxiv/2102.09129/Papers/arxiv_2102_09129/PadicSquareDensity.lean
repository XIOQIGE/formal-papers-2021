module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Minimally Intersective
   Polynomials with Arbitrarily Many Quadratic Factors", arXiv:2102.09129,
   https://arxiv.org/abs/2102.09129. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09129.LocalSolvability

import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Asymptotic Natural Density of Finite Intersections of $p$-adic Square Sets

This module defines the local $p$-adic square density $d_p$ ($d_2 = 1/6$ and
$d_p = \frac{q_p p}{p^2 - 1}$ for odd primes $p$), proves $0 < d_p < 1$, and establishes by
Chinese Remainder Theorem truncation that for any finite set of primes $P$, the set of natural
numbers that are $p$-adic squares for every $p \in P$ has asymptotic natural density
$\prod_{p \in P} d_p$.

## Main declarations

* `padicSquareDensity`, `padicSquareDensity_def`: local asymptotic density $d_p$ of $p$-adic
  squares.
* `padicSquareDensity_pos`, `padicSquareDensity_lt_one`: positivity and strict upper bound
  $0 < d_p < 1$ for every prime $p$.
* `hasAsymptoticDensity_forall_isPadicSquare`: exact asymptotic natural density
  $\prod_{p \in P} d_p$ of $\{m \in \mathbb{N} \mid \forall p \in P,\ \mathrm{IsPadicSquare}\ p\
  m\}$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2102_09129

open scoped Topology

/-! ### Exact Asymptotic Density of Finite Intersections of $p$-adic Square Sets -/

private lemma tendsto_finset_prod_nhds {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 (L i))) :
    Filter.Tendsto (fun K ↦ ∏ i ∈ s, f i K) Filter.atTop (𝓝 (∏ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s' hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s')).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (L : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 (L i))) :
    Filter.Tendsto (fun K ↦ ∑ i ∈ s, f i K) Filter.atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s' hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s')).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private noncomputable def quadResCount (p : ℕ) : ℕ :=
  let := Classical.decPred (fun r : ℕ ↦ ∀ hp : p.Prime, @legendreSym p ⟨hp⟩ (r : ℤ) = 1)
  ((Finset.range p).filter (fun r : ℕ ↦ ∀ hp : p.Prime, @legendreSym p ⟨hp⟩ (r : ℤ) = 1)).card

/-- Asymptotic natural density of $\{m \in \mathbb{N} \mid \mathrm{IsPadicSquare}\ p\ m\}$:
$1/6$ for $p = 2$ and $\frac{q_p \cdot p}{p^2 - 1} = \frac{p}{2(p+1)}$ for odd primes $p$. -/
@[expose] noncomputable def padicSquareDensity (p : ℕ) : ℝ :=
  let := Classical.decPred (fun r : ℕ ↦ ∀ hp : p.Prime, @legendreSym p ⟨hp⟩ (r : ℤ) = 1)
  if p = 2 then 1 / 6
  else (((Finset.range p).filter
    (fun r : ℕ ↦ ∀ hp : p.Prime, @legendreSym p ⟨hp⟩ (r : ℤ) = 1)).card : ℝ) *
      (p : ℝ) / ((p : ℝ) ^ 2 - 1)

/-- Definitional unfolding of `padicSquareDensity`. -/
theorem padicSquareDensity_def (p : ℕ) :
    padicSquareDensity p =
      let := Classical.decPred (fun r : ℕ ↦ ∀ hp : p.Prime, @legendreSym p ⟨hp⟩ (r : ℤ) = 1)
      if p = 2 then 1 / 6
      else (((Finset.range p).filter
        (fun r : ℕ ↦ ∀ hp : p.Prime, @legendreSym p ⟨hp⟩ (r : ℤ) = 1)).card : ℝ) *
          (p : ℝ) / ((p : ℝ) ^ 2 - 1) := rfl

/-- For every prime $p$, the local $p$-adic square density `padicSquareDensity p` is strictly
positive. -/
theorem padicSquareDensity_pos {p : ℕ} (hp : p.Prime) : 0 < padicSquareDensity p := by
  let := Classical.decPred (fun r : ℕ ↦ ∀ hp : p.Prime, @legendreSym p ⟨hp⟩ (r : ℤ) = 1)
  rw [padicSquareDensity_def]
  split_ifs with hp2
  · norm_num
  · have : Fact p.Prime := ⟨hp⟩
    have h1_mem : 1 ∈ (Finset.range p).filter
        (fun r : ℕ ↦ ∀ hp' : p.Prime, @legendreSym p ⟨hp'⟩ (r : ℤ) = 1) := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hp.one_lt, fun hp' ↦ ?_⟩
      have : Fact p.Prime := ⟨hp'⟩
      exact legendreSym.at_one p
    have hq_pos : 0 < (quadResCount p : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, h1_mem⟩)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hp2_gt : (1 : ℝ) < (p : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp.two_le
      nlinarith
    exact div_pos (mul_pos hq_pos hp_pos) (sub_pos.mpr hp2_gt)

/-- For every prime $p$, the local $p$-adic square density `padicSquareDensity p` is strictly less
than $1$. -/
theorem padicSquareDensity_lt_one {p : ℕ} (hp : p.Prime) : padicSquareDensity p < 1 := by
  let := Classical.decPred (fun r : ℕ ↦ ∀ hp : p.Prime, @legendreSym p ⟨hp⟩ (r : ℤ) = 1)
  rw [padicSquareDensity_def]
  split_ifs with hp2
  · norm_num
  · have : Fact p.Prime := ⟨hp⟩
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hrchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    obtain ⟨u_unit, hu_neg⟩ := quadraticChar_exists_neg_one' (F := ZMod p) hrchar
    let r₁ : ℕ := (u_unit : ZMod p).val
    have hr₁_lt : r₁ < p := ZMod.val_lt (u_unit : ZMod p)
    have hr₁_ne0 : r₁ ≠ 0 := by
      intro h0
      have hval : (u_unit : ZMod p).val = 0 := h0
      have hz : ((u_unit : ZMod p)) = 0 := by
        rw [← ZMod.natCast_zmod_val (u_unit : ZMod p), hval, Nat.cast_zero]
      exact u_unit.ne_zero hz
    let QR := (Finset.range p).filter
      (fun r : ℕ ↦ ∀ hp' : p.Prime, @legendreSym p ⟨hp'⟩ (r : ℤ) = 1)
    let NQR := (Finset.range p).filter
      (fun r : ℕ ↦ ¬ ∀ hp' : p.Prime, @legendreSym p ⟨hp'⟩ (r : ℤ) = 1)
    have h0_mem : 0 ∈ NQR := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hp.pos, fun h ↦ ?_⟩
      have h0 := h hp
      rw [Nat.cast_zero, legendreSym.at_zero] at h0
      norm_num at h0
    have hr₁_mem : r₁ ∈ NQR := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hr₁_lt, fun h ↦ ?_⟩
      have h1 := h hp
      have hcast : ((r₁ : ℤ) : ZMod p) = (u_unit : ZMod p) := by
        exact_mod_cast ZMod.natCast_zmod_val (u_unit : ZMod p)
      rw [legendreSym, hcast, hu_neg] at h1
      norm_num at h1
    have h2_le_NQR : 2 ≤ NQR.card := by
      have hsub : ({0, r₁} : Finset ℕ) ⊆ NQR := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h0_mem
        · rcases Finset.mem_singleton.mp hx' with rfl
          exact hr₁_mem
      have hcard2 : ({0, r₁} : Finset ℕ).card = 2 := Finset.card_pair hr₁_ne0.symm
      linarith [Finset.card_le_card hsub]
    have hsum : quadResCount p + NQR.card = p := by
      simpa [quadResCount, QR, NQR] using Finset.card_filter_add_card_filter_not
        (s := Finset.range p) (p := fun r : ℕ ↦ ∀ hp' : p.Prime, @legendreSym p ⟨hp'⟩ (r : ℤ) = 1)
    have hnat_lt : quadResCount p * p + 1 < p ^ 2 := by nlinarith
    have hreal_lt : (((Finset.range p).filter
        (fun r : ℕ ↦ ∀ hp' : p.Prime, @legendreSym p ⟨hp'⟩ (r : ℤ) = 1)).card : ℝ) *
        (p : ℝ) + 1 < (p : ℝ) ^ 2 := by
      exact_mod_cast hnat_lt
    have hp2_gt : (1 : ℝ) < (p : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp.two_le
      nlinarith
    rw [div_lt_one (sub_pos.mpr hp2_gt)]
    linarith

private lemma hasAsymptoticDensity_of_periodic {M : ℕ} (hM : M ≠ 0) {A : Set ℕ}
    [DecidablePred (· ∈ A)] (hper : ∀ n : ℕ, n ∈ A ↔ n % M ∈ A) :
    ProbabilityTheory.HasAsymptoticDensity A
      (((Finset.range M).filter (· ∈ A)).card / (M : ℝ)) := by
  let R : Finset ℕ := (Finset.range M).filter (· ∈ A)
  let B : ℕ → Set ℕ := fun r ↦ {k : ℕ | k % M = r % M}
  have hunion : A = ⋃ r ∈ R, B r := by
    ext n
    simp only [R, B, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range, exists_prop,
      Set.mem_ofPred_eq]
    constructor
    · intro hn
      exact ⟨n % M, ⟨Nat.mod_lt n (Nat.pos_of_ne_zero hM), (hper n).mp hn⟩,
        (Nat.mod_mod n M).symm⟩
    · rintro ⟨r, ⟨hrM, hrA⟩, hmod⟩
      rw [Nat.mod_eq_of_lt hrM] at hmod
      exact (hper n).mpr (hmod ▸ hrA)
  have hdisj : (R : Set ℕ).PairwiseDisjoint B := by
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint (B r₁) (B r₂)
    rw [Set.disjoint_left]
    intro k hk₁ hk₂
    simp only [R, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    simp only [B, Set.mem_ofPred_eq] at hk₁ hk₂
    apply hne
    calc r₁ = r₁ % M := (Nat.mod_eq_of_lt hr₁.1).symm
      _ = k % M := hk₁.symm
      _ = r₂ % M := hk₂
      _ = r₂ := Nat.mod_eq_of_lt hr₂.1
  have hdens := ProbabilityTheory.hasAsymptoticDensity_biUnion_disjoint R hdisj
    (fun r _ ↦ ProbabilityTheory.hasAsymptoticDensity_mod hM r)
  have hsum_eq : (∑ _r ∈ R, (1 : ℝ) / (M : ℝ)) = (R.card : ℝ) / (M : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [← hunion, hsum_eq] at hdens
  exact hdens

private lemma periodic_inter_card {M₁ M₂ : ℕ} (hcop : Nat.Coprime M₁ M₂)
    (hM₁ : M₁ ≠ 0) (hM₂ : M₂ ≠ 0) {A B : Set ℕ}
    [DecidablePred (· ∈ A)] [DecidablePred (· ∈ B)] [DecidablePred (· ∈ A ∩ B)]
    (hA : ∀ n : ℕ, n ∈ A ↔ n % M₁ ∈ A) (hB : ∀ n : ℕ, n ∈ B ↔ n % M₂ ∈ B) :
    (∀ n : ℕ, n ∈ A ∩ B ↔ n % (M₁ * M₂) ∈ A ∩ B) ∧
      ((Finset.range (M₁ * M₂)).filter (· ∈ A ∩ B)).card =
        ((Finset.range M₁).filter (· ∈ A)).card *
          ((Finset.range M₂).filter (· ∈ B)).card := by
  have hper12 : ∀ n : ℕ, n ∈ A ∩ B ↔ n % (M₁ * M₂) ∈ A ∩ B := by
    intro n
    simp only [Set.mem_inter_iff]
    rw [hA n, hA (n % (M₁ * M₂)), hB n, hB (n % (M₁ * M₂)),
      Nat.mod_mod_of_dvd n (dvd_mul_right M₁ M₂),
      Nat.mod_mod_of_dvd n (dvd_mul_left M₂ M₁)]
  refine ⟨hper12, ?_⟩
  have hM₁₂_pos : 0 < M₁ * M₂ := Nat.mul_pos (Nat.pos_of_ne_zero hM₁) (Nat.pos_of_ne_zero hM₂)
  conv_rhs => rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun x _ ↦ (Nat.chineseRemainder hcop x.1 x.2).1 % (M₁ * M₂))
    ?_ ?_ ?_
  · rintro ⟨r₁, r₂⟩ hx
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_filter,
      Finset.mem_range] at hx
    obtain ⟨⟨hr₁_lt, hr₁A⟩, ⟨hr₂_lt, hr₂B⟩⟩ := hx
    set crt := Nat.chineseRemainder hcop r₁ r₂
    have hmod1 : (crt.1 % (M₁ * M₂)) % M₁ = r₁ := by
      rw [Nat.mod_mod_of_dvd crt.1 (dvd_mul_right M₁ M₂), crt.2.1, Nat.mod_eq_of_lt hr₁_lt]
    have hmod2 : (crt.1 % (M₁ * M₂)) % M₂ = r₂ := by
      rw [Nat.mod_mod_of_dvd crt.1 (dvd_mul_left M₂ M₁), crt.2.2, Nat.mod_eq_of_lt hr₂_lt]
    rw [Finset.mem_filter, Finset.mem_range, Set.mem_inter_iff]
    refine ⟨Nat.mod_lt _ hM₁₂_pos, (hA _).mpr ?_, (hB _).mpr ?_⟩
    · rw [hmod1]; exact hr₁A
    · rw [hmod2]; exact hr₂B
  · rintro ⟨r₁, r₂⟩ hx ⟨r₁', r₂'⟩ hx' heq
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_filter,
      Finset.mem_range] at hx hx'
    set c := Nat.chineseRemainder hcop r₁ r₂
    set c' := Nat.chineseRemainder hcop r₁' r₂'
    have hr1 : r₁ = r₁' := by
      have h1 : (c.1 % (M₁ * M₂)) % M₁ = (c'.1 % (M₁ * M₂)) % M₁ := congrArg (· % M₁) heq
      rwa [Nat.mod_mod_of_dvd _ (dvd_mul_right M₁ M₂),
        Nat.mod_mod_of_dvd _ (dvd_mul_right M₁ M₂), c.2.1, c'.2.1,
        Nat.mod_eq_of_lt hx.1.1, Nat.mod_eq_of_lt hx'.1.1] at h1
    have hr2 : r₂ = r₂' := by
      have h2 : (c.1 % (M₁ * M₂)) % M₂ = (c'.1 % (M₁ * M₂)) % M₂ := congrArg (· % M₂) heq
      rwa [Nat.mod_mod_of_dvd _ (dvd_mul_left M₂ M₁),
        Nat.mod_mod_of_dvd _ (dvd_mul_left M₂ M₁), c.2.2, c'.2.2,
        Nat.mod_eq_of_lt hx.2.1, Nat.mod_eq_of_lt hx'.2.1] at h2
    ext <;> simp [hr1, hr2]
  · intro y hy
    rw [Finset.mem_filter, Finset.mem_range, Set.mem_inter_iff] at hy
    obtain ⟨hy_lt, hyA, hyB⟩ := hy
    refine ⟨(y % M₁, y % M₂), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_filter,
        Finset.mem_range]
      exact ⟨⟨Nat.mod_lt y (Nat.pos_of_ne_zero hM₁), (hA y).mp hyA⟩,
        ⟨Nat.mod_lt y (Nat.pos_of_ne_zero hM₂), (hB y).mp hyB⟩⟩
    · set c := Nat.chineseRemainder hcop (y % M₁) (y % M₂)
      have hmod1 : c.1 % (M₁ * M₂) ≡ y [MOD M₁] := by
        rw [Nat.ModEq, Nat.mod_mod_of_dvd c.1 (dvd_mul_right M₁ M₂)]
        simpa [Nat.ModEq] using c.2.1
      have hmod2 : c.1 % (M₁ * M₂) ≡ y [MOD M₂] := by
        rw [Nat.ModEq, Nat.mod_mod_of_dvd c.1 (dvd_mul_left M₂ M₁)]
        simpa [Nat.ModEq] using c.2.2
      have hmod12 := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod1, hmod2⟩
      rw [Nat.ModEq, Nat.mod_eq_of_lt (Nat.mod_lt _ hM₁₂_pos), Nat.mod_eq_of_lt hy_lt] at hmod12
      exact hmod12

private lemma periodic_mul_card {M : ℕ} (hM : M ≠ 0) (d : ℕ) {A : Set ℕ}
    [DecidablePred (· ∈ A)] (hper : ∀ n : ℕ, n ∈ A ↔ n % M ∈ A) :
    ((Finset.range (d * M)).filter (· ∈ A)).card =
      d * ((Finset.range M).filter (· ∈ A)).card := by
  conv_rhs => rw [← Finset.card_range d, ← Finset.card_product]
  symm
  refine Finset.card_bij (fun x _ ↦ M * x.1 + x.2) ?_ ?_ ?_
  · rintro ⟨q, r⟩ hx
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨hqd, hrM, hrA⟩ := hx
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by nlinarith, (hper (M * q + r)).mpr ?_⟩
    rwa [Nat.mul_add_mod, Nat.mod_eq_of_lt hrM]
  · rintro ⟨q₁, r₁⟩ hx₁ ⟨q₂, r₂⟩ hx₂ heq
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
    have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    have hq : q₁ = q₂ := by
      have hdiv := congrArg (· / M) heq
      rwa [Nat.mul_add_div hM_pos, Nat.mul_add_div hM_pos,
        Nat.div_eq_of_lt hx₁.2.1, Nat.div_eq_of_lt hx₂.2.1, add_zero, add_zero] at hdiv
    have hr : r₁ = r₂ := by
      have hmod := congrArg (· % M) heq
      rwa [Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hx₁.2.1, Nat.mod_eq_of_lt hx₂.2.1] at hmod
    ext <;> simp [hq, hr]
  · intro y hy
    rw [Finset.mem_filter, Finset.mem_range] at hy
    obtain ⟨hy_lt, hyA⟩ := hy
    have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    refine ⟨(y / M, y % M), ?_, Nat.div_add_mod y M⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
    exact ⟨(Nat.div_lt_iff_lt_mul hM_pos).mpr hy_lt, Nat.mod_lt y hM_pos, (hper y).mp hyA⟩

private def padicSquareMod (p K : ℕ) : ℕ :=
  if p = 2 then 2 ^ (2 * K + 1) else p ^ (2 * K)

private lemma padicSquareMod_ne_zero {p : ℕ} (hp : p.Prime) (K : ℕ) :
    padicSquareMod p K ≠ 0 := by
  dsimp only [padicSquareMod]
  split_ifs
  · exact pow_ne_zero _ (by decide)
  · exact pow_ne_zero _ hp.ne_zero

private def padicSquareTrunc (p K : ℕ) : Set ℕ :=
  {m : ℕ | m ≠ 0 ∧ m.factorization p < 2 * K ∧ IsPadicSquare p m}

private lemma factorization_pow_mul_eq {p v u : ℕ} (hp : p.Prime) (hu0 : u ≠ 0) (hpu : ¬ p ∣ u) :
    (p ^ v * u).factorization p = v := by
  rw [Nat.factorization_mul (pow_ne_zero v hp.ne_zero) hu0, Nat.factorization_pow,
    Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hp.factorization_self, mul_one, Nat.factorization_eq_zero_of_not_dvd hpu, add_zero]

private lemma padicSquareTrunc_periodic {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ∀ n : ℕ, n ∈ padicSquareTrunc p K ↔ n % padicSquareMod p K ∈ padicSquareTrunc p K := by
  intro n
  rcases Nat.eq_zero_or_pos K with rfl | hK_pos
  · simp [padicSquareTrunc]
  set M : ℕ := padicSquareMod p K
  have hM0 : M ≠ 0 := padicSquareMod_ne_zero hp K
  have hp2K_dvd_M : p ^ (2 * K) ∣ M := by
    dsimp only [M, padicSquareMod]
    split_ifs with hp2
    · subst hp2
      exact Nat.pow_dvd_pow 2 (by omega)
    · exact dvd_rfl
  by_cases hp2K_n : p ^ (2 * K) ∣ n
  · have hp2K_r : p ^ (2 * K) ∣ n % M := (Nat.dvd_mod_iff hp2K_dvd_M).mpr hp2K_n
    have hL : n ∉ padicSquareTrunc p K := by
      rintro ⟨hn0, hlt, _⟩
      have hle := (hp.pow_dvd_iff_le_factorization hn0).mp hp2K_n
      omega
    have hR : n % M ∉ padicSquareTrunc p K := by
      rintro ⟨hr0, hlt, _⟩
      have hle := (hp.pow_dvd_iff_le_factorization hr0).mp hp2K_r
      omega
    simp [hL, hR]
  · have hn0 : n ≠ 0 := fun h ↦ hp2K_n (h ▸ dvd_zero _)
    have hr0 : n % M ≠ 0 := by
      intro h0
      exact hp2K_n (hp2K_dvd_M.trans (Nat.dvd_of_mod_eq_zero h0))
    have hp2K_r : ¬ p ^ (2 * K) ∣ n % M := by
      intro hdr
      exact hp2K_n ((Nat.dvd_mod_iff hp2K_dvd_M).mp hdr)
    have hn_lt : n.factorization p < 2 * K := by
      by_contra hle
      exact hp2K_n ((hp.pow_dvd_iff_le_factorization hn0).mpr (by omega))
    have hr_lt : (n % M).factorization p < 2 * K := by
      by_contra hle
      exact hp2K_r ((hp.pow_dvd_iff_le_factorization hr0).mpr (by omega))
    set r : ℕ := n % M
    set q : ℕ := n / M
    have hn_eq : M * q + r = n := Nat.div_add_mod n M
    set v : ℕ := r.factorization p
    set u_r : ℕ := r / p ^ v
    have hr_eq : p ^ v * u_r = r := Nat.mul_div_cancel' (Nat.ordProj_dvd r p)
    have hur0 : u_r ≠ 0 := fun h ↦ hr0 (by rw [← hr_eq, h, mul_zero])
    have hpur : ¬ p ∣ u_r := by
      rintro ⟨w, hw⟩
      have hdvd : p ^ (v + 1) ∣ r := ⟨w, by rw [← hr_eq, hw, pow_succ]; ring⟩
      have hle := (hp.pow_dvd_iff_le_factorization hr0).mp hdvd
      omega
    have hsq_iff : IsPadicSquare p n ↔ IsPadicSquare p r := by
      by_cases hp2 : p = 2
      · subst hp2
        have hM_eq : M = 2 ^ (2 * K + 1) := ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)
        have hv_le : v + 1 ≤ 2 * K + 1 := by omega
        set u_n : ℕ := 2 ^ (2 * K + 1 - v) * q + u_r
        have hn_fac_eq : 2 ^ v * u_n = n := by
          calc 2 ^ v * (2 ^ (2 * K + 1 - v) * q + u_r)
            _ = (2 ^ v * 2 ^ (2 * K + 1 - v)) * q + 2 ^ v * u_r := by ring
            _ = 2 ^ (2 * K + 1) * q + r := by rw [← pow_add, Nat.add_sub_of_le (by omega), hr_eq]
            _ = M * q + r := by rw [hM_eq]
            _ = n := hn_eq
        have hun0 : u_n ≠ 0 := fun h ↦ hn0 (by rw [← hn_fac_eq, h, mul_zero])
        have h2un : ¬ 2 ∣ u_n := by
          have h2pow : 2 ∣ 2 ^ (2 * K + 1 - v) := dvd_pow_self 2 (by omega)
          intro hdvd
          exact hpur ((Nat.dvd_add_right (dvd_mul_of_dvd_left h2pow q)).mp hdvd)
        have hn_v : n.factorization 2 = v := by
          rw [← hn_fac_eq]
          exact factorization_pow_mul_eq Nat.prime_two hun0 h2un
        have hn_u : n / 2 ^ v = u_n := by
          rw [← hn_fac_eq, Nat.mul_div_right u_n (pow_pos Nat.prime_two.pos v)]
        rw [isPadicSquare_two_iff hn0, isPadicSquare_two_iff hr0, hn_v, hn_u]
        change (Even v ∧ u_n % 8 = 1) ↔ (Even v ∧ u_r % 8 = 1)
        constructor
        · rintro ⟨hev, hun_mod⟩
          refine ⟨hev, ?_⟩
          rcases hev with ⟨j, hj⟩
          have h3_le : 3 ≤ 2 * K + 1 - v := by omega
          have h8_dvd : 8 ∣ 2 ^ (2 * K + 1 - v) := by
            rw [show (8 : ℕ) = 2 ^ 3 by decide]
            exact Nat.pow_dvd_pow 2 h3_le
          have hmod : u_n % 8 = u_r % 8 := by
            dsimp only [u_n]
            rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left h8_dvd q), zero_add,
              Nat.mod_mod]
          omega
        · rintro ⟨hev, hur_mod⟩
          refine ⟨hev, ?_⟩
          rcases hev with ⟨j, hj⟩
          have h3_le : 3 ≤ 2 * K + 1 - v := by omega
          have h8_dvd : 8 ∣ 2 ^ (2 * K + 1 - v) := by
            rw [show (8 : ℕ) = 2 ^ 3 by decide]
            exact Nat.pow_dvd_pow 2 h3_le
          have hmod : u_n % 8 = u_r % 8 := by
            dsimp only [u_n]
            rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left h8_dvd q), zero_add,
              Nat.mod_mod]
          omega
      · have hM_eq : M = p ^ (2 * K) := ite_eq_right_iff.mpr (fun h ↦ (hp2 h).elim)
        have hv_le : v + 1 ≤ 2 * K := by omega
        set u_n : ℕ := p ^ (2 * K - v) * q + u_r
        have hn_fac_eq : p ^ v * u_n = n := by
          calc p ^ v * (p ^ (2 * K - v) * q + u_r)
            _ = (p ^ v * p ^ (2 * K - v)) * q + p ^ v * u_r := by ring
            _ = p ^ (2 * K) * q + r := by rw [← pow_add, Nat.add_sub_of_le (by omega), hr_eq]
            _ = M * q + r := by rw [hM_eq]
            _ = n := hn_eq
        have hun0 : u_n ≠ 0 := fun h ↦ hn0 (by rw [← hn_fac_eq, h, mul_zero])
        have hpun : ¬ p ∣ u_n := by
          have hppow : p ∣ p ^ (2 * K - v) := dvd_pow_self p (by omega)
          intro hdvd
          exact hpur ((Nat.dvd_add_right (dvd_mul_of_dvd_left hppow q)).mp hdvd)
        have hn_v : n.factorization p = v := by
          rw [← hn_fac_eq]
          exact factorization_pow_mul_eq hp hun0 hpun
        have hn_u : n / p ^ v = u_n := by
          rw [← hn_fac_eq, Nat.mul_div_right u_n (pow_pos hp.pos v)]
        rw [isPadicSquare_odd_prime_iff hp hp2 hn0, isPadicSquare_odd_prime_iff hp hp2 hr0, hn_v,
          hn_u]
        change (Even v ∧ @legendreSym p ⟨hp⟩ (u_n : ℤ) = 1) ↔
          (Even v ∧ @legendreSym p ⟨hp⟩ (u_r : ℤ) = 1)
        have hleg_eq : @legendreSym p ⟨hp⟩ (u_n : ℤ) = @legendreSym p ⟨hp⟩ (u_r : ℤ) := by
          refine legendreSym_congr_dvd_sub hp ?_
          have hppow : p ∣ p ^ (2 * K - v) := dvd_pow_self p (by omega)
          obtain ⟨w, hw⟩ := dvd_mul_of_dvd_left hppow q
          refine ⟨(w : ℤ), ?_⟩
          have hcast : (u_n : ℤ) = (p : ℤ) * (w : ℤ) + (u_r : ℤ) := by
            dsimp only [u_n]
            rw [hw]
            push_cast
            ring
          linarith
        rw [hleg_eq]
    dsimp only [padicSquareTrunc, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨hr0, hr_lt, hsq_iff.mp h.2.2⟩, fun h ↦ ⟨hn0, hn_lt, hsq_iff.mpr h.2.2⟩⟩

private lemma padicSquareTrunc_card {p : ℕ} (hp : p.Prime)
    [∀ k, DecidablePred (· ∈ padicSquareTrunc p k)] (K : ℕ) :
    (((Finset.range (padicSquareMod p K)).filter (· ∈ padicSquareTrunc p K)).card : ℝ) /
        (padicSquareMod p K : ℝ) =
      padicSquareDensity p * (1 - (1 / (p : ℝ) ^ 2) ^ K) := by
  induction K with
  | zero =>
    have hempty : (Finset.range (padicSquareMod p 0)).filter (· ∈ padicSquareTrunc p 0) = ∅ := by
      ext m
      simp [padicSquareTrunc]
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div, pow_zero, sub_self, mul_zero]
  | succ K ih =>
    let T : ℕ → Finset ℕ := fun k ↦
      (Finset.range (padicSquareMod p k)).filter (· ∈ padicSquareTrunc p k)
    change ((T (K + 1)).card : ℝ) / (padicSquareMod p (K + 1) : ℝ) =
      padicSquareDensity p * (1 - (1 / (p : ℝ) ^ 2) ^ (K + 1))
    let A := (T (K + 1)).filter (fun m ↦ m.factorization p < 2 * K)
    let B := (T (K + 1)).filter (fun m ↦ ¬ m.factorization p < 2 * K)
    have hsplit : (T (K + 1)).card = A.card + B.card :=
      (Finset.card_filter_add_card_filter_not
        (s := T (K + 1)) (p := fun m ↦ m.factorization p < 2 * K)).symm
    have hA_eq : A = (Finset.range (padicSquareMod p (K + 1))).filter
        (· ∈ padicSquareTrunc p K) := by
      ext m
      simp only [A, T, Finset.mem_filter]
      simp only [padicSquareTrunc, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨hr, h0, _, hsq⟩, hlt⟩ ↦ ⟨hr, h0, hlt, hsq⟩,
        fun ⟨hr, h0, hlt, hsq⟩ ↦ ⟨⟨hr, h0, by omega, hsq⟩, hlt⟩⟩
    by_cases hp2 : p = 2
    · subst hp2
      have hM_succ : padicSquareMod 2 (K + 1) = 4 * padicSquareMod 2 K := by
        simp only [padicSquareMod, ↓reduceIte]
        rw [show 2 * (K + 1) + 1 = (2 * K + 1) + 2 by omega, pow_add, mul_comm]
        norm_num
      have hA_card : A.card = 4 * (T K).card := by
        rw [hA_eq, hM_succ]
        exact periodic_mul_card (padicSquareMod_ne_zero Nat.prime_two K) 4
          (padicSquareTrunc_periodic Nat.prime_two K)
      have hB_eq : B = {2 ^ (2 * K)} := by
        ext m
        simp only [B, T, Finset.mem_filter, Finset.mem_singleton]
        simp only [padicSquareTrunc, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨hm_rng, hm0, hm_lt2, hm_sq⟩, hm_ge⟩
          have hm_lt : m < padicSquareMod 2 (K + 1) := Finset.mem_range.mp hm_rng
          rw [isPadicSquare_two_iff hm0] at hm_sq
          obtain ⟨⟨j, hj⟩, humod⟩ := hm_sq
          have hv : m.factorization 2 = 2 * K := by omega
          rw [hv] at humod
          set u : ℕ := m / 2 ^ (2 * K)
          have hm_eq : 2 ^ (2 * K) * u = m := Nat.mul_div_cancel' (hv ▸ Nat.ordProj_dvd m 2)
          have hmod_lt : m < 2 ^ (2 * K + 3) := by
            simpa [padicSquareMod, show 2 * (K + 1) + 1 = 2 * K + 3 by omega] using hm_lt
          have hu_lt : u < 8 := by
            have hpow_pos : 0 < 2 ^ (2 * K) := pow_pos (by decide) (2 * K)
            have hmul_lt : 2 ^ (2 * K) * u < 2 ^ (2 * K) * 8 := by
              calc 2 ^ (2 * K) * u = m := hm_eq
                _ < 2 ^ (2 * K + 3) := hmod_lt
                _ = 2 ^ (2 * K) * 8 := by rw [pow_add]; norm_num
            exact (Nat.mul_lt_mul_left hpow_pos).mp hmul_lt
          have hu1 : u = 1 := by rw [← Nat.mod_eq_of_lt hu_lt]; exact humod
          rw [← hm_eq, hu1, mul_one]
        · rintro rfl
          have h0 : 2 ^ (2 * K) ≠ 0 := pow_ne_zero _ (by decide)
          have hfac : (2 ^ (2 * K)).factorization 2 = 2 * K := by
            simp [Nat.factorization_pow, Nat.prime_two.factorization_self]
          refine ⟨⟨Finset.mem_range.mpr ?_, h0, by rw [hfac]; omega, ?_⟩, by rw [hfac]; omega⟩
          · simp only [padicSquareMod, ↓reduceIte]
            exact Nat.pow_lt_pow_right (by decide) (by omega)
          · rw [isPadicSquare_two_iff h0, hfac, Nat.div_self (pow_pos (by decide) (2 * K))]
            exact ⟨⟨K, by ring⟩, by decide⟩
      have hB_card : B.card = 1 := by rw [hB_eq, Finset.card_singleton]
      have hM_real : (padicSquareMod 2 (K + 1) : ℝ) = 4 * (padicSquareMod 2 K : ℝ) := by
        exact_mod_cast hM_succ
      have hM_ne0 : (padicSquareMod 2 K : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (padicSquareMod_ne_zero Nat.prime_two K)
      have hM_pow : (padicSquareMod 2 K : ℝ) = 2 * (4 : ℝ) ^ K := by
        simp only [padicSquareMod, ↓reduceIte]
        push_cast
        rw [pow_add, pow_mul]
        norm_num
        ring
      have hd2 : padicSquareDensity 2 = 1 / 6 := by
        rw [padicSquareDensity_def]
        exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
      have h14 : (1 / ((2 : ℕ) : ℝ) ^ 2) = (1 / 4 : ℝ) := by norm_num
      rw [h14] at ih
      rw [hsplit, hA_card, hB_card]
      push_cast
      rw [hM_real]
      calc (4 * ((T K).card : ℝ) + 1) / (4 * (padicSquareMod 2 K : ℝ))
        _ = ((T K).card : ℝ) / (padicSquareMod 2 K : ℝ) +
              1 / (4 * (padicSquareMod 2 K : ℝ)) := by field_simp
        _ = padicSquareDensity 2 * (1 - (1 / 4 : ℝ) ^ K) +
              1 / (4 * (2 * (4 : ℝ) ^ K)) := by rw [ih, hM_pow]
        _ = padicSquareDensity 2 * (1 - (1 / ((2 : ℕ) : ℝ) ^ 2) ^ (K + 1)) := by
            rw [hd2, h14, pow_succ]
            have hinv : 1 / (4 * (2 * (4 : ℝ) ^ K)) = (1 / 8) * (1 / 4 : ℝ) ^ K := by
              rw [one_div_pow]
              field_simp
              ring
            rw [hinv]
            ring
    · have hM_succ : padicSquareMod p (K + 1) = p ^ 2 * padicSquareMod p K := by
        simp only [padicSquareMod, hp2, ↓reduceIte]
        rw [show 2 * (K + 1) = 2 * K + 2 by omega, pow_add, mul_comm]
      have hA_card : A.card = p ^ 2 * (T K).card := by
        rw [hA_eq, hM_succ]
        exact periodic_mul_card (padicSquareMod_ne_zero hp K) (p ^ 2)
          (padicSquareTrunc_periodic hp K)
      have hB_card : B.card = quadResCount p * p := by
        let := Classical.decPred (fun r : ℕ ↦ ∀ hp : p.Prime, @legendreSym p ⟨hp⟩ (r : ℤ) = 1)
        let QR : Finset ℕ := (Finset.range p).filter
          (fun r : ℕ ↦ ∀ hp : p.Prime, @legendreSym p ⟨hp⟩ (r : ℤ) = 1)
        have hcard_prod : quadResCount p * p = (Finset.range p ×ˢ QR).card := by
          rw [Finset.card_product, Finset.card_range, mul_comm]
          rfl
        rw [hcard_prod]
        symm
        refine Finset.card_bij (fun x _ ↦ p ^ (2 * K) * (x.1 * p + x.2)) ?_ ?_ ?_
        · rintro ⟨q, r⟩ hx
          simp only [QR, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hx
          obtain ⟨hqp, hrp, hr_leg⟩ := hx
          set u : ℕ := q * p + r
          set m : ℕ := p ^ (2 * K) * u
          have hpr : ¬ p ∣ r := by
            intro hdvd
            have h0 := hr_leg hp
            rw [legendreSym_eq_zero_of_dvd hp hdvd] at h0
            norm_num at h0
          have hpu : ¬ p ∣ u := by
            intro hdvd
            exact hpr ((Nat.dvd_add_right (dvd_mul_left p q)).mp hdvd)
          have hu0 : u ≠ 0 := fun h ↦ hpu (h ▸ dvd_zero p)
          have hm0 : m ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hu0
          have hfac : m.factorization p = 2 * K := factorization_pow_mul_eq hp hu0 hpu
          have hu_eq : m / p ^ (2 * K) = u :=
            Nat.mul_div_right u (pow_pos hp.pos (2 * K))
          have hu_lt : u < p ^ 2 := by
            have hq1 : q + 1 ≤ p := hqp
            calc u = q * p + r := rfl
              _ < q * p + p := Nat.add_lt_add_left hrp (q * p)
              _ = (q + 1) * p := by ring
              _ ≤ p * p := Nat.mul_le_mul_right p hq1
              _ = p ^ 2 := (sq p).symm
          have hm_lt : m < padicSquareMod p (K + 1) := by
            simp only [padicSquareMod, hp2, ↓reduceIte]
            rw [show 2 * (K + 1) = 2 * K + 2 by omega, pow_add]
            exact Nat.mul_lt_mul_of_pos_left hu_lt (pow_pos hp.pos (2 * K))
          have hleg_u : @legendreSym p ⟨hp⟩ (u : ℤ) = 1 := by
            have hdvd : (p : ℤ) ∣ (u : ℤ) - (r : ℤ) := ⟨(q : ℤ), by push_cast [u]; ring⟩
            exact (legendreSym_congr_dvd_sub hp hdvd).trans (hr_leg hp)
          simp only [B, T, Finset.mem_filter]
          simp only [Finset.mem_range, padicSquareTrunc, Set.mem_ofPred_eq]
          refine ⟨⟨hm_lt, hm0, by omega, ?_⟩, by omega⟩
          rw [isPadicSquare_odd_prime_iff hp hp2 hm0, hfac, hu_eq]
          exact ⟨⟨K, by ring⟩, hleg_u⟩
        · rintro ⟨q₁, r₁⟩ hx₁ ⟨q₂, r₂⟩ hx₂ heq
          simp only [QR, Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hx₁ hx₂
          have heq_u : q₁ * p + r₁ = q₂ * p + r₂ :=
            Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (2 * K)) heq
          have hq : q₁ = q₂ := by
            have hdiv := congrArg (· / p) heq_u
            rw [mul_comm q₁ p, mul_comm q₂ p, Nat.mul_add_div hp.pos, Nat.mul_add_div hp.pos,
              Nat.div_eq_of_lt hx₁.2.1, Nat.div_eq_of_lt hx₂.2.1, add_zero, add_zero] at hdiv
            exact hdiv
          have hr : r₁ = r₂ := by
            have hmod := congrArg (· % p) heq_u
            rwa [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
              Nat.mod_eq_of_lt hx₁.2.1, Nat.mod_eq_of_lt hx₂.2.1] at hmod
          ext <;> simp [hq, hr]
        · intro m hm
          simp only [B, T, Finset.mem_filter] at hm
          simp only [Finset.mem_range, padicSquareTrunc, Set.mem_ofPred_eq] at hm
          obtain ⟨⟨hm_lt, hm0, hm_lt2, hm_sq⟩, hm_ge⟩ := hm
          rw [isPadicSquare_odd_prime_iff hp hp2 hm0] at hm_sq
          obtain ⟨⟨j, hj⟩, humod⟩ := hm_sq
          have hv : m.factorization p = 2 * K := by omega
          rw [hv] at humod
          set u : ℕ := m / p ^ (2 * K)
          have hm_eq : p ^ (2 * K) * u = m := Nat.mul_div_cancel' (hv ▸ Nat.ordProj_dvd m p)
          have hmod_lt : m < p ^ (2 * K + 2) := by
            simpa [padicSquareMod, hp2, show 2 * (K + 1) = 2 * K + 2 by omega] using hm_lt
          have hu_lt : u < p ^ 2 := by
            have hmul_lt : p ^ (2 * K) * u < p ^ (2 * K) * p ^ 2 := by
              calc p ^ (2 * K) * u = m := hm_eq
                _ < p ^ (2 * K + 2) := hmod_lt
                _ = p ^ (2 * K) * p ^ 2 := pow_add p (2 * K) 2
            exact (Nat.mul_lt_mul_left (pow_pos hp.pos (2 * K))).mp hmul_lt
          refine ⟨(u / p, u % p), ?_, by rw [mul_comm (u / p) p, Nat.div_add_mod, hm_eq]⟩
          simp only [QR, Finset.mem_product, Finset.mem_range, Finset.mem_filter]
          refine ⟨(Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [sq] using hu_lt),
            Nat.mod_lt u hp.pos, fun hp' ↦ ?_⟩
          have hdm : (p : ℤ) * ((u / p : ℕ) : ℤ) + ((u % p : ℕ) : ℤ) = (u : ℤ) := by
            exact_mod_cast Nat.div_add_mod u p
          have hdvd : (p : ℤ) ∣ ((u % p : ℕ) : ℤ) - (u : ℤ) :=
            ⟨-((u / p : ℕ) : ℤ), by linarith⟩
          exact (legendreSym_congr_dvd_sub hp' hdvd).trans humod
      have hM_real : (padicSquareMod p (K + 1) : ℝ) = (p : ℝ) ^ 2 * (padicSquareMod p K : ℝ) := by
        exact_mod_cast hM_succ
      have hM_pow : (padicSquareMod p K : ℝ) = ((p : ℝ) ^ 2) ^ K := by
        simp only [padicSquareMod, hp2, ↓reduceIte]
        push_cast
        rw [pow_mul]
      have hp_ne0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hp2_sub_ne0 : (p : ℝ) ^ 2 - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hp.two_le
        nlinarith
      have hdp : padicSquareDensity p =
          (quadResCount p : ℝ) * (p : ℝ) / ((p : ℝ) ^ 2 - 1) := by
        rw [padicSquareDensity_def]
        exact ite_eq_right_iff.mpr fun h ↦ (hp2 h).elim
      have hterm : (quadResCount p : ℝ) * (p : ℝ) / ((p : ℝ) ^ 2 * ((p : ℝ) ^ 2) ^ K) =
          padicSquareDensity p * (((1 / (p : ℝ) ^ 2) ^ K) * (1 - 1 / (p : ℝ) ^ 2)) := by
        rw [hdp, one_div_pow]
        have hp2_ne : ((p : ℝ) ^ 2) ^ K ≠ 0 := pow_ne_zero K (pow_ne_zero 2 hp_ne0)
        have hp2_0 : (p : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hp_ne0
        field_simp
      rw [hsplit, hA_card, hB_card]
      push_cast
      rw [hM_real]
      calc ((p : ℝ) ^ 2 * ((T K).card : ℝ) + (quadResCount p : ℝ) * (p : ℝ)) /
            ((p : ℝ) ^ 2 * (padicSquareMod p K : ℝ))
        _ = ((T K).card : ℝ) / (padicSquareMod p K : ℝ) +
              (quadResCount p : ℝ) * (p : ℝ) / ((p : ℝ) ^ 2 * (padicSquareMod p K : ℝ)) := by
            field_simp
        _ = padicSquareDensity p * (1 - (1 / (p : ℝ) ^ 2) ^ K) +
              (quadResCount p : ℝ) * (p : ℝ) / ((p : ℝ) ^ 2 * ((p : ℝ) ^ 2) ^ K) := by
            rw [ih, hM_pow]
        _ = padicSquareDensity p * (1 - (1 / (p : ℝ) ^ 2) ^ (K + 1)) := by
            rw [hterm, pow_succ]
            ring

private lemma padicSquareTrunc_density {p : ℕ} (hp : p.Prime) (K : ℕ) :
    ProbabilityTheory.HasAsymptoticDensity (padicSquareTrunc p K)
      (padicSquareDensity p * (1 - (1 / (p : ℝ) ^ 2) ^ K)) := by
  let := Classical.propDecidable
  rw [← padicSquareTrunc_card hp K]
  exact hasAsymptoticDensity_of_periodic (padicSquareMod_ne_zero hp K)
    (padicSquareTrunc_periodic hp K)

private lemma padicSquareTrunc_biInter_spec (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (K : ℕ) :
    ∃ M : ℕ, M ≠ 0 ∧
      (∀ n : ℕ, n ∈ (⋂ p ∈ P, padicSquareTrunc p K) ↔
        n % M ∈ (⋂ p ∈ P, padicSquareTrunc p K)) ∧
      (∀ q : ℕ, q.Prime → q ∣ M → q ∈ P) ∧
      ProbabilityTheory.HasAsymptoticDensity (⋂ p ∈ P, padicSquareTrunc p K)
        (∏ p ∈ P, padicSquareDensity p * (1 - (1 / (p : ℝ) ^ 2) ^ K)) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨1, one_ne_zero, by simp, fun q hq hdvd ↦ (hq.not_dvd_one hdvd).elim, ?_⟩
    simpa using ProbabilityTheory.hasAsymptoticDensity_univ
  | insert p P' hpP' ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P')
    have hP' : ∀ q ∈ P', q.Prime := fun q hq ↦ hP q (Finset.mem_insert_of_mem hq)
    obtain ⟨M', hM'0, hper', hprimes', hdens'⟩ := ih hP'
    set M₁ : ℕ := padicSquareMod p K
    have hM₁0 : M₁ ≠ 0 := padicSquareMod_ne_zero hp K
    have hM₁_primes : ∀ q : ℕ, q.Prime → q ∣ M₁ → q = p := by
      intro q hq hdvd
      dsimp only [M₁, padicSquareMod] at hdvd
      split_ifs at hdvd with hp2
      · subst hp2
        exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hdvd)
      · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd)
    have hcop : Nat.Coprime M₁ M' := by
      by_contra hnot
      obtain ⟨q, hq_prime, hq₁, hq'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
      have hqp : q = p := hM₁_primes q hq_prime hq₁
      have hqP' : q ∈ P' := hprimes' q hq_prime hq'
      exact hpP' (hqp ▸ hqP')
    have hinter_eq : (⋂ q ∈ insert p P', padicSquareTrunc q K) =
        padicSquareTrunc p K ∩ (⋂ q ∈ P', padicSquareTrunc q K) := by
      ext m
      simp
    obtain ⟨hper_inter, hcard_inter⟩ :=
      periodic_inter_card hcop hM₁0 hM'0 (padicSquareTrunc_periodic hp K) hper'
    refine ⟨M₁ * M', mul_ne_zero hM₁0 hM'0, ?_, ?_, ?_⟩
    · intro n
      rw [hinter_eq]
      exact hper_inter n
    · intro q hq hdvd
      rcases hq.dvd_mul.mp hdvd with hq₁ | hq'
      · rw [hM₁_primes q hq hq₁]
        exact Finset.mem_insert_self p P'
      · exact Finset.mem_insert_of_mem (hprimes' q hq hq')
    · rw [hinter_eq, Finset.prod_insert hpP']
      have hdens_p := hasAsymptoticDensity_of_periodic hM₁0 (padicSquareTrunc_periodic hp K)
      have hdens_p_eq : (((Finset.range M₁).filter (· ∈ padicSquareTrunc p K)).card : ℝ) /
          (M₁ : ℝ) = padicSquareDensity p * (1 - (1 / (p : ℝ) ^ 2) ^ K) :=
        padicSquareTrunc_card hp K
      have hdens'_per := hasAsymptoticDensity_of_periodic hM'0 hper'
      have hdens'_eq :
          (((Finset.range M').filter (· ∈ ⋂ q ∈ P', padicSquareTrunc q K)).card : ℝ) /
              (M' : ℝ) =
            ∏ q ∈ P', padicSquareDensity q * (1 - (1 / (q : ℝ) ^ 2) ^ K) :=
        hdens'_per.unique hdens'
      have hdens_inter := hasAsymptoticDensity_of_periodic (mul_ne_zero hM₁0 hM'0) hper_inter
      have hprod_val :
          (((Finset.range (M₁ * M')).filter
              (· ∈ padicSquareTrunc p K ∩ ⋂ p ∈ P', padicSquareTrunc p K)).card : ℝ) /
              ((M₁ * M' : ℕ) : ℝ) =
            (padicSquareDensity p * (1 - (1 / (p : ℝ) ^ 2) ^ K)) *
              (∏ x ∈ P', padicSquareDensity x * (1 - (1 / (x : ℝ) ^ 2) ^ K)) := by
        rw [hcard_inter, ← hdens_p_eq, ← hdens'_eq]
        push_cast
        ring
      convert hdens_inter using 1
      exact hprod_val.symm

private lemma natInitialDensity_biUnion_le {ι : Type*} (s : Finset ι) (B : ι → Set ℕ) (n : ℕ) :
    ProbabilityTheory.natInitialDensity (⋃ i ∈ s, B i) n ≤
      ∑ i ∈ s, ProbabilityTheory.natInitialDensity (B i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ProbabilityTheory.natInitialDensity_empty]
  | insert i s' hi ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
    have hsub : B i ∪ (⋃ j ∈ s', B j) = B i ∪ ((⋃ j ∈ s', B j) \ B i) := by
      ext x
      simp only [Set.mem_union, Set.mem_sdiff]
      tauto
    have hdisj := ProbabilityTheory.natInitialDensity_union_disjoint
      (disjoint_sdiff_self_right (x := B i) (y := ⋃ j ∈ s', B j)) n
    rw [← hsub] at hdisj
    have hdiff_le := ProbabilityTheory.natInitialDensity_mono_set
      (Set.sdiff_subset (s := ⋃ j ∈ s', B j) (t := B i)) n
    linarith

/-- Exact asymptotic density of the set of natural numbers that are $p$-adic squares for every
prime $p$ in a finite set $P$. -/
theorem hasAsymptoticDensity_forall_isPadicSquare {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ProbabilityTheory.HasAsymptoticDensity {m : ℕ | ∀ p ∈ P, IsPadicSquare p m}
      (∏ p ∈ P, padicSquareDensity p) := by
  classical
  let Full : Set ℕ := {m : ℕ | ∀ p ∈ P, IsPadicSquare p m}
  let d : ℝ := ∏ p ∈ P, padicSquareDensity p
  let dTrunc : ℕ → ℝ := fun K ↦ ∏ p ∈ P, padicSquareDensity p * (1 - (1 / (p : ℝ) ^ 2) ^ K)
  have hd_tendsto : Filter.Tendsto dTrunc Filter.atTop (𝓝 d) := by
    refine tendsto_finset_prod_nhds P _ _ fun p hp ↦ ?_
    have hprime := hP p hp
    have hp2_gt : (1 : ℝ) < (p : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hprime.two_le
      nlinarith
    have hpow : Filter.Tendsto (fun K : ℕ ↦ (1 / (p : ℝ) ^ 2) ^ K) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one (by positivity)).mpr hp2_gt)
    have hsub : Filter.Tendsto (fun K : ℕ ↦ 1 - (1 / (p : ℝ) ^ 2) ^ K) Filter.atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hpow
    simpa using (tendsto_const_nhds (x := padicSquareDensity p)).mul hsub
  have herr_tendsto :
      Filter.Tendsto (fun K : ℕ ↦ ∑ p ∈ P, (1 / (p : ℝ) ^ 2) ^ K) Filter.atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _p ∈ P, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finset_sum_nhds P _ _ fun p hp ↦ ?_
    have hprime := hP p hp
    have hp2_gt : (1 : ℝ) < (p : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hprime.two_le
      nlinarith
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).mpr hp2_gt)
  rw [ProbabilityTheory.hasAsymptoticDensity_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hd_tendsto (ε / 4) (by linarith)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp herr_tendsto (ε / 4) (by linarith)
  let K : ℕ := max K₁ K₂
  have hdK : |dTrunc K - d| < ε / 4 := by
    simpa [Real.dist_eq] using hK₁ K (le_max_left K₁ K₂)
  have herrK : ∑ p ∈ P, (1 / (p : ℝ) ^ 2) ^ K < ε / 4 := by
    have h := hK₂ K (le_max_right K₁ K₂)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (Finset.sum_nonneg fun p _ ↦ pow_nonneg (by positivity) K)] at h
    exact h
  let Trunc : Set ℕ := ⋂ p ∈ P, padicSquareTrunc p K
  let DivSet : ℕ → Set ℕ := fun p ↦ {m : ℕ | m % p ^ (2 * K) = 0 % p ^ (2 * K)}
  let Err : Set ℕ := ({0} : Set ℕ) ∪ ⋃ p ∈ P, DivSet p
  have hTrunc_sub : Trunc ⊆ Full := by
    intro m hm p hp
    simp only [Trunc, Set.mem_iInter] at hm
    exact (hm p hp).2.2
  have hFull_sub : Full ⊆ Trunc ∪ Err := by
    intro m hm
    by_cases hm0 : m = 0
    · exact Or.inr (Or.inl hm0)
    · by_cases hmT : m ∈ Trunc
      · exact Or.inl hmT
      · right
        right
        simp only [Trunc, Set.mem_iInter, not_forall] at hmT
        obtain ⟨p, hp, hnot⟩ := hmT
        have hm_sq : IsPadicSquare p m := hm p hp
        have hle : 2 * K ≤ m.factorization p := by
          by_contra hlt
          exact hnot ⟨hm0, by omega, hm_sq⟩
        have hdvd : p ^ (2 * K) ∣ m :=
          ((hP p hp).pow_dvd_iff_le_factorization hm0).mpr hle
        exact Set.mem_iUnion₂.mpr ⟨p, hp, by simp [DivSet, Nat.dvd_iff_mod_eq_zero.mp hdvd]⟩
  obtain ⟨_, _, _, _, hdens_Trunc⟩ := padicSquareTrunc_biInter_spec P hP K
  rw [ProbabilityTheory.hasAsymptoticDensity_iff, Metric.tendsto_atTop] at hdens_Trunc
  obtain ⟨N₁, hN₁⟩ := hdens_Trunc (ε / 4) (by linarith)
  have hdens_zero := ProbabilityTheory.hasAsymptoticDensity_singleton 0
  rw [ProbabilityTheory.hasAsymptoticDensity_iff, Metric.tendsto_atTop] at hdens_zero
  obtain ⟨N₂, hN₂⟩ := hdens_zero (ε / 8) (by linarith)
  have hdens_div : ∀ p ∈ P, ProbabilityTheory.HasAsymptoticDensity (DivSet p)
      ((1 / (p : ℝ) ^ 2) ^ K) := by
    intro p hp
    have hpow_ne0 : p ^ (2 * K) ≠ 0 := pow_ne_zero _ (hP p hp).ne_zero
    have hmod := ProbabilityTheory.hasAsymptoticDensity_mod hpow_ne0 0
    have heq_val : (1 : ℝ) / ((p ^ (2 * K) : ℕ) : ℝ) = (1 / (p : ℝ) ^ 2) ^ K := by
      push_cast
      rw [pow_mul, one_div_pow]
    rwa [heq_val] at hmod
  have hsum_div_tendsto :
      Filter.Tendsto (fun N ↦ ∑ p ∈ P, ProbabilityTheory.natInitialDensity (DivSet p) N)
        Filter.atTop (𝓝 (∑ p ∈ P, (1 / (p : ℝ) ^ 2) ^ K)) :=
    tendsto_finset_sum_nhds P _ _ fun p hp ↦
      ProbabilityTheory.hasAsymptoticDensity_iff.mp (hdens_div p hp)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hsum_div_tendsto (ε / 8) (by linarith)
  refine ⟨max N₁ (max N₂ N₃), fun N hN ↦ ?_⟩
  have h1 : |ProbabilityTheory.natInitialDensity Trunc N - dTrunc K| < ε / 4 :=
    hN₁ N (le_trans (le_max_left _ _) hN)
  have h2 : ProbabilityTheory.natInitialDensity {0} N < ε / 8 := by
    have h := hN₂ N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ProbabilityTheory.natInitialDensity_nonneg _ N)] at h
    exact h
  have h3 : ∑ p ∈ P, ProbabilityTheory.natInitialDensity (DivSet p) N <
      (∑ p ∈ P, (1 / (p : ℝ) ^ 2) ^ K) + ε / 8 := by
    have h := hN₃ N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    rw [Real.dist_eq, abs_lt] at h
    linarith
  have hlo : ProbabilityTheory.natInitialDensity Trunc N ≤
      ProbabilityTheory.natInitialDensity Full N :=
    ProbabilityTheory.natInitialDensity_mono_set hTrunc_sub N
  have hhi : ProbabilityTheory.natInitialDensity Full N ≤
      ProbabilityTheory.natInitialDensity Trunc N + ProbabilityTheory.natInitialDensity Err N := by
    have hsub' : Full ⊆ Trunc ∪ (Err \ Trunc) := by
      intro m hm
      rcases hFull_sub hm with hT | hE
      · exact Or.inl hT
      · by_cases hmT : m ∈ Trunc
        · exact Or.inl hmT
        · exact Or.inr ⟨hE, hmT⟩
    have hle1 := ProbabilityTheory.natInitialDensity_mono_set hsub' N
    have hdisj := ProbabilityTheory.natInitialDensity_union_disjoint
      (disjoint_sdiff_self_right (x := Trunc) (y := Err)) N
    have hle2 := ProbabilityTheory.natInitialDensity_mono_set
      (Set.sdiff_subset (s := Err) (t := Trunc)) N
    linarith
  have herr_le : ProbabilityTheory.natInitialDensity Err N ≤
      ProbabilityTheory.natInitialDensity {0} N +
        ∑ p ∈ P, ProbabilityTheory.natInitialDensity (DivSet p) N := by
    have hsub' : Err ⊆ ({0} : Set ℕ) ∪ ((⋃ p ∈ P, DivSet p) \ {0}) := by
      intro m hm
      rcases hm with rfl | hU
      · exact Or.inl rfl
      · by_cases hm0 : m = 0
        · exact Or.inl hm0
        · exact Or.inr ⟨hU, hm0⟩
    have hle1 := ProbabilityTheory.natInitialDensity_mono_set hsub' N
    have hdisj := ProbabilityTheory.natInitialDensity_union_disjoint
      (disjoint_sdiff_self_right (x := ({0} : Set ℕ)) (y := ⋃ p ∈ P, DivSet p)) N
    have hle2 := ProbabilityTheory.natInitialDensity_mono_set
      (Set.sdiff_subset (s := ⋃ p ∈ P, DivSet p) (t := ({0} : Set ℕ))) N
    have hle3 := natInitialDensity_biUnion_le P DivSet N
    linarith
  rw [Real.dist_eq, abs_lt]
  have h1' := abs_lt.mp h1
  have hdK' := abs_lt.mp hdK
  constructor <;> linarith

end Papers.arxiv_2102_09129
