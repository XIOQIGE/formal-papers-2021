module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Livinsky, "A construction for bipatite
   Tur\'an numbers", arXiv:2101.06726, https://arxiv.org/abs/2101.06726. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.FurediZarankiewicz
public import Papers.arxiv_2101_06726.GeneralConstruction
public import Papers.arxiv_2101_06726.ThreeByThree

import TauCeti.NumberTheory.Chebotarev.Density.PrimesCongruent
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Asymptotic Bipartite Turán Bounds from Füredi Graphs $G(q, t)$

This module formalizes the asymptotic bipartite Turán formulas and second-order edge expansions of
Ivan Livinsky, *A construction for bipartite Turán numbers* (`arXiv:2101.06726v1`) inside
`namespace Papers.arxiv_2101_06726`, connecting the algebraic graphs $G(q, t)$ of Sections 1–3
directly to `SimpleGraph.extremalNumber`:

1. **Vertex-padding monotonicity of complete bipartite Turán numbers**: embedding an $H$-free
   finite simple graph `G` with `Fintype.card V ≤ n` into `Fin n` by adding isolated vertices
   preserves edge count and $K_{s, t}$-freeness (`1 ≤ s`, `1 ≤ t`), showing that
   `#G.edgeFinset ≤ extremalNumber n (completeBipartiteGraph (Fin s) (Fin t))` and that
   `extremalNumber m (completeBipartiteGraph (Fin s) (Fin t))` is monotone in `m`.
2. **Primes $p \equiv 1 \pmod{t}$ in short multiplicative intervals and unified prime-step
   scaling**: combining Dirichlet's theorem on the natural density $\varphi(t)^{-1}$ of rational
   primes congruent to $1$ modulo $t$ with the prime ideal theorem over $\mathbb{Q}$ yields primes
   $p$ with $t \mid p - 1$ inside $(c x, x]$ for every $0 < c < 1$ and $t \ge 1$ as $x \to \infty$,
   converting prime-power Füredi graph constructions into asymptotic lower bounds on
   `SimpleGraph.extremalNumber` for all $n$.
3. **Asymptotic lower bound for $\mathrm{ex}(n, K_{2, t + 1})$**: for every $t \ge 1$, Füredi's
   graphs $G(p, t)$ establish
   $$\mathrm{ex}(n, K_{2, t + 1}) \ge \frac{1}{2} t^{1/2} n^{3/2} (1 + o(1)).$$
4. **Second-order edge expansion of $G(q^2, q + 1)$ and exact $K_{3, 3}$ Turán asymptotics**:
   along $n = q^3 - q^2 + q - 1$, $G(q^2, q + 1)$ has
   $\frac{1}{2} n^{5/3} + \frac{1}{3} n^{4/3} + \mathrm{O}(n)$ edges uniformly over all prime
   powers $q$. Combining the prime-step lower bound from $G(p^2, p + 1)$ with Füredi's
   dependent-neighborhood upper bound yields the Brown–Füredi asymptotic formula
   $$\mathrm{ex}(n, K_{3, 3}) = \frac{1}{2} n^{5/3} (1 + o(1)).$$
5. **Asymptotic lower bounds for $K_{3, 2 t^2 + 1}$, $K_{r, (r - 1)! + 1}$, and
   $K_{r, t^{r - 1}(r - 1)! + 1}$**: from $G(p^2, t(p + 1))$,
   $G(p^{r - 1}, \sum_{k = 0}^{r - 2} p^k)$, and $G(p^{r - 1}, t \sum_{k = 0}^{r - 2} p^k)$ with
   prime $p \equiv 1 \pmod{t}$, we establish for all $t \ge 1$ and $r \ge 2$:
   $$\mathrm{ex}(n, K_{3, 2 t^2 + 1}) \ge \frac{1}{2} t^{2/3} n^{5/3} (1 + o(1)),$$
   $$\mathrm{ex}(n, K_{r, (r - 1)! + 1}) \ge \frac{1}{2} n^{2 - 1/r} (1 + o(1)),$$
   $$\mathrm{ex}(n, K_{r, t^{r - 1}(r - 1)! + 1}) \ge
     \frac{1}{2} t^{(r - 1)/r} n^{2 - 1/r} (1 + o(1)).$$

## Main declarations

All declarations below live in `namespace Papers.arxiv_2101_06726`:

- `card_edgeFinset_le_extremalNumber_of_card_le`,
  `extremalNumber_completeBipartiteGraph_mono_left`
- `div_le_extremalNumber_completeBipartiteGraph_two`,
  `cast_div_le_extremalNumber_completeBipartiteGraph_two`,
  `eventually_le_extremalNumber_completeBipartiteGraph_two`,
  `exists_isLittleO_one_le_extremalNumber_completeBipartiteGraph_two`
- `card_edgeFinset_furediGraph_sq_le_extremalNumber`,
  `abs_card_edgeFinset_furediGraph_sq_sub_rpow_le`,
  `isBigO_card_edgeFinset_furediGraph_sq_sub_rpow`,
  `le_extremalNumber_completeBipartiteGraph_three_three_of_isPrimePow`
- `tendsto_extremalNumber_completeBipartiteGraph_three_three_div_rpow`,
  `tendsto_extremalNumber_completeBipartiteGraph_three_three_div_half_rpow`,
  `isEquivalent_extremalNumber_completeBipartiteGraph_three_three`,
  `exists_isLittleO_one_extremalNumber_completeBipartiteGraph_three_three_eq`
- `div_le_extremalNumber_completeBipartiteGraph_three_two_mul_sq`,
  `cast_div_le_extremalNumber_completeBipartiteGraph_three_two_mul_sq`,
  `eventually_le_extremalNumber_completeBipartiteGraph_three_two_mul_sq`,
  `exists_isLittleO_one_le_extremalNumber_completeBipartiteGraph_three_two_mul_sq`
- `div_two_le_extremalNumber_completeBipartiteGraph_factorial`,
  `cast_div_two_le_extremalNumber_completeBipartiteGraph_factorial`,
  `eventually_le_extremalNumber_completeBipartiteGraph_factorial`,
  `exists_isLittleO_one_le_extremalNumber_completeBipartiteGraph_factorial`
- `div_le_extremalNumber_completeBipartiteGraph_pow_mul_factorial`,
  `cast_div_le_extremalNumber_completeBipartiteGraph_pow_mul_factorial`,
  `eventually_le_extremalNumber_completeBipartiteGraph_pow_mul_factorial`,
  `exists_isLittleO_one_le_extremalNumber_completeBipartiteGraph_pow_mul_factorial`
- `le_extremalNumber_twelve_completeBipartiteGraph_two_three`,
  `le_extremalNumber_twenty_completeBipartiteGraph_three_three`,
  `extremalNumber_twenty_completeBipartiteGraph_three_three_le`,
  `le_extremalNumber_ten_completeBipartiteGraph_three_nine`,
  `le_extremalNumber_fifty_six_completeBipartiteGraph_four_seven`,
  `le_extremalNumber_two_fifty_two_completeBipartiteGraph_four_forty_nine`

## Source correspondence

All references below correspond to `arXiv:2101.06726v1` (`main.tex`,
abstract line 32, Section 2 lines 168–171 and 188–191, and Section 3 lines 252–255 and 272–275);
all formalized theorems live in `namespace Papers.arxiv_2101_06726`:

- Asymptotic lower bound for $\mathrm{ex}(n, K_{2, t + 1})$ from $G(q, t)$ (abstract line 32 and
  Section 1 lines 43–57):
  `div_le_extremalNumber_completeBipartiteGraph_two`,
  `cast_div_le_extremalNumber_completeBipartiteGraph_two`,
  `eventually_le_extremalNumber_completeBipartiteGraph_two`,
  `exists_isLittleO_one_le_extremalNumber_completeBipartiteGraph_two`.
- Second-order edge expansion $\frac{1}{2} n^{5/3} + \frac{1}{3} n^{4/3} + \mathrm{O}(n)$ for
  $G(q^2, q + 1)$ at $n = q^3 - q^2 + q - 1$ (Section 2, line 168):
  `abs_card_edgeFinset_furediGraph_sq_sub_rpow_le`,
  `isBigO_card_edgeFinset_furediGraph_sq_sub_rpow`,
  `le_extremalNumber_completeBipartiteGraph_three_three_of_isPrimePow`.
- Exact asymptotic formula $\mathrm{ex}(n, K_{3, 3}) = \frac{1}{2} n^{5/3} (1 + o(1))$ (Section 2,
  lines 168–171):
  `card_edgeFinset_furediGraph_sq_le_extremalNumber`,
  `tendsto_extremalNumber_completeBipartiteGraph_three_three_div_rpow`,
  `tendsto_extremalNumber_completeBipartiteGraph_three_three_div_half_rpow`,
  `isEquivalent_extremalNumber_completeBipartiteGraph_three_three`,
  `exists_isLittleO_one_extremalNumber_completeBipartiteGraph_three_three_eq`.
- Asymptotic lower bound $\mathrm{ex}(n, K_{3, 2 t^2 + 1}) \ge
  \frac{1}{2} t^{2/3} n^{5/3} (1 + o(1))$ (Section 2, lines 188–191):
  `div_le_extremalNumber_completeBipartiteGraph_three_two_mul_sq`,
  `cast_div_le_extremalNumber_completeBipartiteGraph_three_two_mul_sq`,
  `eventually_le_extremalNumber_completeBipartiteGraph_three_two_mul_sq`,
  `exists_isLittleO_one_le_extremalNumber_completeBipartiteGraph_three_two_mul_sq`.
- Asymptotic lower bound $\mathrm{ex}(n, K_{r, (r - 1)! + 1}) \ge
  \frac{1}{2} n^{2 - 1/r} (1 + o(1))$ (Section 3, lines 252–255):
  `div_two_le_extremalNumber_completeBipartiteGraph_factorial`,
  `cast_div_two_le_extremalNumber_completeBipartiteGraph_factorial`,
  `eventually_le_extremalNumber_completeBipartiteGraph_factorial`,
  `exists_isLittleO_one_le_extremalNumber_completeBipartiteGraph_factorial`.
- Asymptotic lower bound $\mathrm{ex}(n, K_{r, t^{r - 1}(r - 1)! + 1}) \ge
  \frac{1}{2} t^{(r - 1)/r} n^{2 - 1/r} (1 + o(1))$ (Section 3, lines 272–275):
  `div_le_extremalNumber_completeBipartiteGraph_pow_mul_factorial`,
  `cast_div_le_extremalNumber_completeBipartiteGraph_pow_mul_factorial`,
  `eventually_le_extremalNumber_completeBipartiteGraph_pow_mul_factorial`,
  `exists_isLittleO_one_le_extremalNumber_completeBipartiteGraph_pow_mul_factorial`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_06726

open Finset Filter Asymptotics SimpleGraph
open scoped Topology

/-! ### 1. Vertex-Padding Monotonicity of Complete Bipartite Extremal Numbers -/

section Monotonicity

/-- If a finite simple graph `G` on at most `n` vertices is $K_{s, t}$-free (`1 ≤ s`, `1 ≤ t`),
then `#G.edgeFinset ≤ extremalNumber n (completeBipartiteGraph (Fin s) (Fin t))`. -/
theorem card_edgeFinset_le_extremalNumber_of_card_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {s t n : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hFree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) (hn : Fintype.card V ≤ n) :
    #G.edgeFinset ≤ extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) := by
  classical
  let f : V ↪ Fin n := (Fintype.equivFin V).toEmbedding.trans (Fin.castLEEmb hn)
  let G' : SimpleGraph (Fin n) := G.map f
  have hFree' : (completeBipartiteGraph (Fin s) (Fin t)).Free G' := by
    rintro ⟨c⟩
    let i₀ : Fin s := ⟨0, hs⟩
    let j₀ : Fin t := ⟨0, ht⟩
    have himg : ∀ x : Fin s ⊕ Fin t, ∃ u : V, f u = c x := by
      rintro (i | j)
      · have hadj :
            (completeBipartiteGraph (Fin s) (Fin t)).Adj (Sum.inl i) (Sum.inr j₀) := by
          simp [completeBipartiteGraph_adj]
        obtain ⟨_, u, _, _, hu, _⟩ := c.toHom.map_adj hadj
        exact ⟨u, hu⟩
      · have hadj :
            (completeBipartiteGraph (Fin s) (Fin t)).Adj (Sum.inr j) (Sum.inl i₀) := by
          simp [completeBipartiteGraph_adj]
        obtain ⟨_, u, _, _, hu, _⟩ := c.toHom.map_adj hadj
        exact ⟨u, hu⟩
    choose g hg using himg
    exact hFree ⟨{
      toHom := {
        toFun := g
        map_rel' := fun {x y} hadj ↦ by
          obtain ⟨_, u, v, huv, hu, hv⟩ := c.toHom.map_adj hadj
          rw [← f.injective (hu.trans (hg x).symm), ← f.injective (hv.trans (hg y).symm)]
          exact huv
      }
      injective' := fun x y hxy ↦ c.injective (by
        change c x = c y
        rw [← hg x, ← hg y]
        exact congrArg f hxy)
    }⟩
  have hedges : #G.edgeFinset ≤ #G'.edgeFinset := by
    rw [← G.card_edgeSet, ← G'.card_edgeSet]
    exact Fintype.card_le_of_injective _ (Embedding.map f G).mapEdgeSet.injective
  have hex : #G'.edgeFinset ≤ extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) := by
    simpa [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hFree'
  exact hedges.trans hex

/-- For `1 ≤ s` and `1 ≤ t`, the Turán extremal number
`extremalNumber n (completeBipartiteGraph (Fin s) (Fin t))` is monotone in the vertex count `n`. -/
theorem extremalNumber_completeBipartiteGraph_mono_left {s t m n : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hmn : m ≤ n) :
    extremalNumber m (completeBipartiteGraph (Fin s) (Fin t)) ≤
      extremalNumber n (completeBipartiteGraph (Fin s) (Fin t)) := by
  rw [← Fintype.card_fin m, extremalNumber_le_iff]
  intro G _ hFree
  exact card_edgeFinset_le_extremalNumber_of_card_le hs ht hFree (by simpa using hmn)

end Monotonicity

/-! ### 2. Primes $p \equiv 1 \pmod{t}$ in Short Intervals and Unified Prime-Step Scaling -/

section PrimeStepEngine

open scoped NumberField in
private lemma exists_prime_dvd_sub_one_in_ratio_interval {t : ℕ} (ht : 1 ≤ t) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, Nat.Prime p ∧ t ∣ p - 1 ∧ c * x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  classical
  have : NeZero t := ⟨by omega⟩
  let S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :=
    {𝔭 | Ideal.absNorm 𝔭.asIdeal % t = 1 % t}
  let δ : ℝ := (Nat.totient t : ℝ)⁻¹
  have hδ_pos : 0 < δ := by
    have htot : 0 < Nat.totient t := Nat.totient_pos.mpr ht
    positivity
  have hnat : NumberField.Set.HasNaturalDensity S δ :=
    NumberField.Set.hasNaturalDensity_iff_isLittleO_logIntegral.mpr
      (NumberField.Chebotarev.primeCount_primesCongruent_sub_mul_logIntegral_isLittleO t 1
        (by simp))
  have hPNT :
      Tendsto (fun x : ℝ ↦ TauCeti.primeCount ℚ S x / (x / Real.log x)) atTop (𝓝 δ) :=
    NumberField.Set.hasNaturalDensity_iff_tendsto_div_div_log.mp hnat
  have hPNTc :
      Tendsto (fun x : ℝ ↦ TauCeti.primeCount ℚ S (c * x) / ((c * x) / Real.log (c * x)))
        atTop (𝓝 δ) :=
    hPNT.comp (tendsto_id.const_mul_atTop hc0)
  have hlog_ratio : Tendsto (fun x : ℝ ↦ Real.log x / Real.log (c * x)) atTop (𝓝 1) := by
    have hinv :
        Tendsto (fun x : ℝ ↦ Real.log c * (Real.log x)⁻¹ + 1)
          atTop (𝓝 (Real.log c * 0 + 1)) :=
      ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log c)).add
        tendsto_const_nhds
    rw [mul_zero, zero_add] at hinv
    have hinv2 := hinv.inv₀ one_ne_zero
    rw [inv_one] at hinv2
    refine hinv2.congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 (2 / c))] with x hx
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    rw [Real.log_mul hc0.ne' (by linarith)]
    field_simp [hlogx]
  have hc_term :
      Tendsto (fun x : ℝ ↦ TauCeti.primeCount ℚ S (c * x) / (x / Real.log x))
        atTop (𝓝 (c * δ)) := by
    have hprod := (hPNTc.mul hlog_ratio).const_mul c
    have hlim : c * (δ * 1) = c * δ := by ring
    rw [hlim] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (max 2 (2 / c))] with x hx
    have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
    have hcx2 : 2 ≤ c * x := by
      have hmul := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hx) hc0.le
      rwa [mul_div_cancel₀ _ hc0.ne'] at hmul
    have hx0 : x ≠ 0 := by linarith
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlogcx : Real.log (c * x) ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp [hc0.ne', hx0, hlogx, hlogcx]
  have hdiff :
      Tendsto
        (fun x : ℝ ↦ (TauCeti.primeCount ℚ S x - TauCeti.primeCount ℚ S (c * x)) /
          (x / Real.log x))
        atTop (𝓝 ((1 - c) * δ)) := by
    have hsub := hPNT.sub hc_term
    have hlim : δ - c * δ = (1 - c) * δ := by ring
    rw [hlim] at hsub
    exact hsub.congr fun x ↦ (sub_div _ _ _).symm
  have hpos_lim : 0 < (1 - c) * δ := mul_pos (sub_pos.mpr hc1) hδ_pos
  filter_upwards [eventually_ge_atTop (max 2 (2 / c)),
    hdiff.eventually (lt_mem_nhds hpos_lim)] with x hx hdiff_pos
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hx
  have hquot_pos : 0 < x / Real.log x :=
    _root_.div_pos (by linarith) (Real.log_pos (by linarith))
  have hnum_pos : 0 < TauCeti.primeCount ℚ S x - TauCeti.primeCount ℚ S (c * x) := by
    have hmul := mul_pos hdiff_pos hquot_pos
    rwa [div_mul_cancel₀ _ hquot_pos.ne'] at hmul
  rw [TauCeti.primeCount_eq_card, TauCeti.primeCount_eq_card] at hnum_pos
  have hcard_lt :
      #((TauCeti.primesLE ℚ (c * x)).filter (· ∈ S)) <
        #((TauCeti.primesLE ℚ x).filter (· ∈ S)) := by
    exact_mod_cast sub_pos.mp hnum_pos
  obtain ⟨𝔭, h𝔭_hi, h𝔭_not_lo⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  rw [Finset.mem_filter, TauCeti.mem_normLE] at h𝔭_hi
  have h𝔭_gt : c * x < (Ideal.absNorm 𝔭.asIdeal : ℝ) := by
    by_contra! hle
    exact h𝔭_not_lo (Finset.mem_filter.mpr ⟨(TauCeti.mem_normLE _).mpr hle, h𝔭_hi.2⟩)
  let p : ℕ := Rat.HeightOneSpectrum.natGenerator 𝔭
  have hp_prime : Nat.Prime p := Rat.HeightOneSpectrum.prime_natGenerator 𝔭
  have hnorm : Ideal.absNorm 𝔭.asIdeal = p := Rat.HeightOneSpectrum.absNorm_asIdeal 𝔭
  have hmod : p % t = 1 % t := hnorm ▸ h𝔭_hi.2
  have hdvd : t ∣ p - 1 := by
    rcases eq_or_lt_of_le ht with rfl | ht2
    · exact one_dvd _
    · have h1 : 1 % t = 1 := Nat.mod_eq_of_lt ht2
      have hdiv := Nat.div_add_mod p t
      have hp2 := hp_prime.two_le
      exact ⟨p / t, by omega⟩
  exact ⟨p, hp_prime, hdvd, hnorm ▸ h𝔭_gt, hnorm ▸ h𝔭_hi.1⟩

private lemma one_sub_mul_le_pow_sub {η : ℝ} (hη1 : η ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * η ≤ (1 - η) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (1 - (k : ℝ) * η) * (1 - η) ≤ (1 - η) ^ k * (1 - η) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    rw [← pow_succ] at hmul
    push_cast
    nlinarith [sq_nonneg η]

private lemma sub_one_pow_le_pow_sub_one {a : ℝ} (ha : 1 ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    (a - 1) ^ k ≤ a ^ k - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have hstep := ih hm1
    have hmul : (a - 1) ^ (m + 1) * (a - 1) ≤ (a ^ (m + 1) - 1) * (a - 1) :=
      mul_le_mul_of_nonneg_right hstep (by linarith)
    have hapow : 1 ≤ a ^ (m + 1) := one_le_pow₀ ha
    calc
      (a - 1) ^ (m + 1 + 1) = (a - 1) ^ (m + 1) * (a - 1) := pow_succ _ _
      _ ≤ (a ^ (m + 1) - 1) * (a - 1) := hmul
      _ = a ^ (m + 1) * a - 1 - (a ^ (m + 1) + a - 2) := by ring
      _ ≤ a ^ (m + 1) * a - 1 := by linarith
      _ = a ^ (m + 1 + 1) - 1 := by ring

private lemma eventually_one_sub_mul_le_of_prime_step {r t : ℕ} (hr : 2 ≤ r) (ht : 1 ≤ t)
    {f : ℕ → ℝ}
    (hf : ∀ {p n : ℕ}, Nat.Prime p → t ∣ p - 1 → p ^ r ≤ t * n →
      ((p : ℝ) ^ (2 * r - 2) - 1) * ((p : ℝ) - 1) / (2 * (t : ℝ)) ≤ f n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1 - ε) *
          ((1 / 2 : ℝ) * (t : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) *
            (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ))) ≤
        f n := by
  let ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le_half : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  let m : ℕ := 2 * r - 1
  have hm_pos : 0 < (m : ℝ) := by
    have : 3 ≤ m := by omega
    exact_mod_cast (by omega : 0 < m)
  let η : ℝ := ε' / (4 * (m : ℝ))
  have hη0 : 0 < η := by positivity
  have hη_lt : η < 1 / 4 := by
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 3 ≤ m by omega)
    rw [div_lt_iff₀ (by positivity : 0 < 4 * (m : ℝ))]
    linarith
  let c : ℝ := 1 - η
  have hc0 : 0 < c := by dsimp [c]; linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  have hr_pos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  let x : ℕ → ℝ := fun n ↦ ((t : ℝ) * (n : ℝ)) ^ (1 / (r : ℝ))
  have hx_atTop : Tendsto x atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (r : ℝ))).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop ht_pos)
  filter_upwards [eventually_ge_atTop 1,
    hx_atTop.eventually (exists_prime_dvd_sub_one_in_ratio_interval ht hc0 hc1),
    hx_atTop.eventually_ge_atTop (1 / η)] with n hn1 ⟨p, hp, hdvd, hp_lo, hp_hi⟩ hx_big
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have htn_pos : 0 < (t : ℝ) * (n : ℝ) := mul_pos ht_pos hn_pos
  have hpr_le : p ^ r ≤ t * n := by
    have hp_pow : (p : ℝ) ^ r ≤ x n ^ r := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_hi r
    have hxr : x n ^ r = (t : ℝ) * (n : ℝ) := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul htn_pos.le]
      have hexp : 1 / (r : ℝ) * (r : ℝ) = 1 := one_div_mul_cancel hr_pos.ne'
      rw [hexp, Real.rpow_one]
    rw [hxr] at hp_pow
    exact_mod_cast hp_pow
  have hf_step : ((p : ℝ) ^ (2 * r - 2) - 1) * ((p : ℝ) - 1) / (2 * (t : ℝ)) ≤ f n :=
    hf hp hdvd hpr_le
  have h1_le_ηx : 1 ≤ η * x n := by
    have hmul := mul_le_mul_of_nonneg_left hx_big hη0.le
    rwa [mul_div_cancel₀ _ hη0.ne'] at hmul
  have hp_sub_ge : (1 - 2 * η) * x n ≤ (p : ℝ) - 1 := by
    dsimp only [c] at hp_lo
    linarith
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
  have hm_eq : (2 * r - 2) + 1 = m := by omega
  have hpow_step : ((p : ℝ) - 1) ^ m ≤ ((p : ℝ) ^ (2 * r - 2) - 1) * ((p : ℝ) - 1) := by
    have hk1 : 1 ≤ 2 * r - 2 := by omega
    have hsub := sub_one_pow_le_pow_sub_one hp1 hk1
    calc
      ((p : ℝ) - 1) ^ m = ((p : ℝ) - 1) ^ (2 * r - 2) * ((p : ℝ) - 1) := by
        rw [← hm_eq, pow_succ]
      _ ≤ ((p : ℝ) ^ (2 * r - 2) - 1) * ((p : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hsub (by linarith)
  have hx_nonneg : 0 ≤ x n := Real.rpow_nonneg htn_pos.le _
  have hpow_lo : (1 - 2 * η) ^ m * x n ^ m ≤ ((p : ℝ) - 1) ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) hx_nonneg) hp_sub_ge m
  have hbern : 1 - ε' ≤ (1 - 2 * η) ^ m := by
    have hb := one_sub_mul_le_pow_sub (by linarith : 2 * η ≤ 1) m
    have hm_eta : (m : ℝ) * (2 * η) = ε' / 2 := by
      dsimp only [η]
      field_simp [hm_pos.ne']
      ring
    linarith
  have hxm_eq :
      x n ^ m / (2 * (t : ℝ)) =
        (1 / 2 : ℝ) * (t : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) *
          (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) := by
    have hexp_m : 1 / (r : ℝ) * (m : ℝ) = (2 : ℝ) - 1 / (r : ℝ) := by
      have hm_cast : (m : ℝ) = 2 * (r : ℝ) - 1 := by
        dsimp only [m]
        have h1 : 1 ≤ 2 * r := by omega
        push_cast [h1]
        ring
      rw [hm_cast]
      field_simp [hr_pos.ne']
    have hxm :
        x n ^ m =
          (t : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) * (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul htn_pos.le, hexp_m,
        Real.mul_rpow ht_pos.le hn_pos.le]
    have ht_split :
        (t : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) =
          (t : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) * (t : ℝ) := by
      have hexp_t : (2 : ℝ) - 1 / (r : ℝ) = ((r : ℝ) - 1) / (r : ℝ) + 1 := by
        field_simp [hr_pos.ne']
        ring
      rw [hexp_t, Real.rpow_add ht_pos, Real.rpow_one]
    rw [hxm, ht_split]
    field_simp [ht_pos.ne']
  let M : ℝ :=
    (1 / 2 : ℝ) * (t : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) *
      (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ))
  have hM_nonneg : 0 ≤ M := by
    dsimp only [M]
    positivity
  calc
    (1 - ε) * M ≤ (1 - ε') * M :=
      mul_le_mul_of_nonneg_right (by linarith) hM_nonneg
    _ ≤ (1 - 2 * η) ^ m * M :=
      mul_le_mul_of_nonneg_right hbern hM_nonneg
    _ = (1 - 2 * η) ^ m * x n ^ m / (2 * (t : ℝ)) := by
      dsimp only [M]
      rw [← hxm_eq, mul_div_assoc]
    _ ≤ ((p : ℝ) - 1) ^ m / (2 * (t : ℝ)) :=
      div_le_div_of_nonneg_right hpow_lo (by positivity)
    _ ≤ ((p : ℝ) ^ (2 * r - 2) - 1) * ((p : ℝ) - 1) / (2 * (t : ℝ)) :=
      div_le_div_of_nonneg_right hpow_step (by positivity)
    _ ≤ f n := hf_step

private lemma exists_isLittleO_one_le_of_eventually_le {M f : ℕ → ℝ} (hM0 : M 0 = 0)
    (hM_pos : ∀ {n : ℕ}, 1 ≤ n → 0 < M n) (hf_nonneg : ∀ n : ℕ, 0 ≤ f n)
    (hlo : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n : ℕ in atTop, (1 - ε) * M n ≤ f n) :
    ∃ g : ℕ → ℝ, g =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ n : ℕ, M n * (1 + g n) ≤ f n := by
  let g : ℕ → ℝ := fun n ↦ if n = 0 then 0 else min 0 (f n / M n - 1)
  refine ⟨g, (isLittleO_one_iff ℝ).mpr ?_, fun n ↦ ?_⟩
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_ge_atTop 1, hlo (half_pos hε)] with n hn1 hfn
    have hMn : 0 < M n := hM_pos hn1
    have hdiv : 1 - ε / 2 ≤ f n / M n := (le_div_iff₀ hMn).mpr hfn
    have hgn_eq : g n = min 0 (f n / M n - 1) := by
      have hn0 : n ≠ 0 := by omega
      simp [g, hn0]
    have hgn_le : g n ≤ 0 := hgn_eq ▸ min_le_left _ _
    have hgn_ge : -(ε / 2) ≤ g n := by
      rw [hgn_eq]
      exact le_min (by linarith) (by linarith)
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · rw [hM0, zero_mul]
      exact hf_nonneg 0
    · have hMn : 0 < M n := hM_pos (Nat.pos_of_ne_zero hn0)
      have hgn : g n ≤ f n / M n - 1 := by
        simp [g, hn0]
      have hcancel : M n * (1 + (f n / M n - 1)) = M n * (f n / M n) := by ring
      calc
        M n * (1 + g n) ≤ M n * (1 + (f n / M n - 1)) :=
          mul_le_mul_of_nonneg_left (by linarith) hMn.le
        _ = f n := by
          rw [hcancel, mul_div_cancel₀ (f n) hMn.ne']

private lemma vertex_pow_mul_geomSum_le_of_pow_le {p r t n : ℕ} (hp : 2 ≤ p) (hr : 2 ≤ r)
    (ht : t ∣ p - 1) (hpn : p ^ r ≤ t * n) :
    (p ^ (r - 1) + 1) * ((p - 1) / t) ≤ n := by
  have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos ht (by omega)
  have hp_le : p ≤ p ^ (r - 1) := by
    calc
      p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hprod_le : (p ^ (r - 1) + 1) * (p - 1) ≤ p ^ r := by
    have hpow_r : p ^ (r - 1) * p = p ^ r := by
      rw [← pow_succ, show r - 1 + 1 = r by omega]
    zify [show 1 ≤ p by omega] at hp_le hpow_r ⊢
    nlinarith
  have hmul_eq : t * ((p ^ (r - 1) + 1) * ((p - 1) / t)) = (p ^ (r - 1) + 1) * (p - 1) := by
    conv_rhs => rw [← Nat.mul_div_cancel' ht]
    ring
  exact Nat.le_of_mul_le_mul_left (hmul_eq.trans_le (hprod_le.trans hpn)) ht_pos

end PrimeStepEngine

/-! ### 3. Asymptotic Lower Bound for $\mathrm{ex}(n, K_{2, t + 1})$ -/

section TwoByTPlusOne

/-- For any prime power `q`, divisor `t ∣ q - 1`, and `n` with `(q ^ 2 - 1) / t ≤ n`, Füredi's
graph $G(q, t)$ gives `(q ^ 2 - 1) * (q - 1) / (2 * t) ≤ ex(n, K_{2, t + 1})`. -/
theorem div_le_extremalNumber_completeBipartiteGraph_two {q t n : ℕ} (hq : IsPrimePow q)
    (ht : t ∣ q - 1) (hn : (q ^ 2 - 1) / t ≤ n) :
    (q ^ 2 - 1) * (q - 1) / (2 * t) ≤
      extremalNumber n (completeBipartiteGraph (Fin 2) (Fin (t + 1))) := by
  have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos ht (Nat.sub_pos_of_lt hq.one_lt)
  have hcard : Fintype.card (FurediQTVertex q hq t) ≤ n := by
    rw [card_furediQTVertex hq ht]
    exact hn
  have hex := card_edgeFinset_le_extremalNumber_of_card_le (by norm_num) (Nat.succ_pos t)
    (free_completeBipartiteGraph_two_furediGraph hq ht) hcard
  have hedges : (q ^ 2 - 1) * (q - 1) / (2 * t) ≤ #(furediGraph q hq t).edgeFinset :=
    Nat.div_le_of_le_mul (le_two_mul_mul_card_edgeFinset_furediGraph hq ht)
  exact hedges.trans hex

/-- Real-valued lower bound
`((q : ℝ) ^ 2 - 1) * ((q : ℝ) - 1) / (2 * (t : ℝ)) ≤ (ex(n, K_{2, t + 1}) : ℝ)` whenever `q` is a
prime power, `t ∣ q - 1`, and `(q ^ 2 - 1) / t ≤ n`. -/
theorem cast_div_le_extremalNumber_completeBipartiteGraph_two {q t n : ℕ} (hq : IsPrimePow q)
    (ht : t ∣ q - 1) (hn : (q ^ 2 - 1) / t ≤ n) :
    ((q : ℝ) ^ 2 - 1) * ((q : ℝ) - 1) / (2 * (t : ℝ)) ≤
      (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) := by
  have hcard : Fintype.card (FurediQTVertex q hq t) ≤ n := by
    rw [card_furediQTVertex hq ht]
    exact hn
  have hex :
      (#(furediGraph q hq t).edgeFinset : ℝ) ≤
        (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) := by
    exact_mod_cast card_edgeFinset_le_extremalNumber_of_card_le (by norm_num) (Nat.succ_pos t)
      (free_completeBipartiteGraph_two_furediGraph hq ht) hcard
  exact (div_le_card_edgeFinset_furediGraph hq ht).trans hex

/-- Eventual `(1 - ε)` asymptotic lower bound on $\mathrm{ex}(n, K_{2, t + 1})$ (`1 ≤ t`): for
every `ε > 0`, eventually
`(1 - ε) * ((1 / 2) * t ^ (1 / 2) * n ^ (3 / 2)) ≤ ex(n, K_{2, t + 1})`. -/
theorem eventually_le_extremalNumber_completeBipartiteGraph_two {t : ℕ} (ht : 1 ≤ t) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1 - ε) * ((1 / 2 : ℝ) * (t : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2)) ≤
        (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) := by
  have h := eventually_one_sub_mul_le_of_prime_step (r := 2) (t := t) (by norm_num) ht
    (f := fun n ↦ (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ))
    (fun {p n} hp hdvd hpn ↦ by
      have hv : (p ^ 2 - 1) / t ≤ n := by
        have hle : p ^ 2 - 1 ≤ t * n := (Nat.sub_le _ _).trans hpn
        exact Nat.div_le_of_le_mul hle
      simpa using cast_div_le_extremalNumber_completeBipartiteGraph_two hp.isPrimePow hdvd hv)
    hε
  refine h.mono fun n hn ↦ ?_
  norm_num at hn
  exact hn

/-- Asymptotic lower bound $\mathrm{ex}(n, K_{2, t + 1}) \ge
\frac{1}{2} t^{1/2} n^{3/2} (1 + o(1))$ for every `1 ≤ t`, witnessed by an explicit sequence
`g =o[atTop] 1`. -/
theorem exists_isLittleO_one_le_extremalNumber_completeBipartiteGraph_two {t : ℕ} (ht : 1 ≤ t) :
    ∃ g : ℕ → ℝ, g =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ n : ℕ,
        (1 / 2 : ℝ) * (t : ℝ) ^ ((1 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) * (1 + g n) ≤
          (extremalNumber n (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) :=
  exists_isLittleO_one_le_of_eventually_le
    (by simp)
    (fun {n} hn1 ↦ by
      have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
      positivity)
    (fun n ↦ Nat.cast_nonneg _)
    (eventually_le_extremalNumber_completeBipartiteGraph_two ht)

end TwoByTPlusOne

/-! ### 4. Second-Order Expansion of $G(q^2, q + 1)$ and Exact $K_{3, 3}$ Turán Asymptotics -/

section ThreeByThreeAsymptotics

/-- For every prime power `q` and every `n` with `q ^ 3 - q ^ 2 + q - 1 ≤ n`, the edge count of
$G(q^2, q + 1)$ lower-bounds `extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3))`. -/
theorem card_edgeFinset_furediGraph_sq_le_extremalNumber {q n : ℕ} (hq : IsPrimePow q)
    (hn : q ^ 3 - q ^ 2 + q - 1 ≤ n) :
    #(furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).edgeFinset ≤
      extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  have hcard :
      Fintype.card (FurediQTVertex (q ^ 2) (hq.pow (by norm_num)) (q + 1)) ≤ n := by
    rw [card_furediQTVertex_sq hq]
    exact hn
  exact card_edgeFinset_le_extremalNumber_of_card_le (by norm_num) (by norm_num)
    (free_completeBipartiteGraph_three_three_furediGraph_sq hq) hcard

private lemma edge_furediGraph_sq_approx {q : ℕ} (hq : IsPrimePow q) :
    |(#(furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).edgeFinset : ℝ) -
        ((1 / 2 : ℝ) * (q : ℝ) ^ 5 - (1 / 2 : ℝ) * (q : ℝ) ^ 4)| ≤
      (1 / 2 : ℝ) * (q : ℝ) ^ 3 := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hq2_sq : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hq2_mul : 2 * (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 3 := by nlinarith
  rcases Nat.even_or_odd q with heven | hodd
  · rw [cast_card_edgeFinset_furediGraph_sq_of_even hq heven, abs_le]
    constructor <;> linarith
  · rw [cast_card_edgeFinset_furediGraph_sq_of_odd hq hodd, abs_le]
    constructor <;> linarith

private lemma div_two_le_card_edgeFinset_furediGraph_sq {q : ℕ} (hq : IsPrimePow q) :
    ((q : ℝ) ^ 4 - 1) * ((q : ℝ) - 1) / 2 ≤
      (#(furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).edgeFinset : ℝ) := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hdiff :
      0 ≤ ((q : ℝ) ^ 5 - (q : ℝ) ^ 4 + (q : ℝ) ^ 3 - 2 * (q : ℝ) ^ 2) -
        ((q : ℝ) ^ 4 - 1) * ((q : ℝ) - 1) := by
    have hfac :
        ((q : ℝ) ^ 5 - (q : ℝ) ^ 4 + (q : ℝ) ^ 3 - 2 * (q : ℝ) ^ 2) -
            ((q : ℝ) ^ 4 - 1) * ((q : ℝ) - 1) =
          (q : ℝ) * ((q : ℝ) - 1) ^ 2 - 1 := by ring
    rw [hfac]
    have hqm1 : 1 ≤ ((q : ℝ) - 1) ^ 2 := by nlinarith
    nlinarith
  rcases Nat.even_or_odd q with heven | hodd
  · rw [cast_card_edgeFinset_furediGraph_sq_of_even hq heven]
    linarith
  · rw [cast_card_edgeFinset_furediGraph_sq_of_odd hq hodd]
    linarith

private lemma abs_half_pow_sub_rpow_cubic_le {Q : ℝ} (hQ2 : 2 ≤ Q) :
    let N := Q ^ 3 - Q ^ 2 + Q - 1
    |(1 / 2 : ℝ) * Q ^ 5 - (1 / 2 : ℝ) * Q ^ 4 -
        ((1 / 2 : ℝ) * N ^ ((5 : ℝ) / 3) + (1 / 3 : ℝ) * N ^ ((4 : ℝ) / 3))| ≤
      (23 / 2 : ℝ) * Q ^ 3 := by
  intro N
  have hN_pos : 0 < N := by
    dsimp only [N]
    have hfac : Q ^ 3 - Q ^ 2 + Q - 1 = (Q ^ 2 + 1) * (Q - 1) := by ring
    rw [hfac]
    exact mul_pos (by positivity) (by linarith)
  let x : ℝ := N ^ ((1 : ℝ) / 3)
  have hx0 : 0 ≤ x := Real.rpow_nonneg hN_pos.le _
  have hx3 : x ^ 3 = Q ^ 3 - Q ^ 2 + Q - 1 := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    norm_num
    rfl
  have hx4 : N ^ ((4 : ℝ) / 3) = x ^ 4 := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    norm_num
  have hx5 : N ^ ((5 : ℝ) / 3) = x ^ 5 := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    norm_num
  have hx_lo : Q - 1 ≤ x := by
    by_contra! hlt
    have hpow : x ^ 3 < (Q - 1) ^ 3 := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have hdiff : 0 ≤ (Q ^ 3 - Q ^ 2 + Q - 1) - (Q - 1) ^ 3 := by
      have hfac : (Q ^ 3 - Q ^ 2 + Q - 1) - (Q - 1) ^ 3 = 2 * Q * (Q - 1) := by ring
      rw [hfac]
      exact mul_nonneg (by linarith) (by linarith)
    linarith
  have hx_hi : x ≤ Q := by
    by_contra! hgt
    have hpow : Q ^ 3 < x ^ 3 := pow_lt_pow_left₀ hgt (by linarith) (by norm_num)
    have hdiff : 0 ≤ Q ^ 3 - (Q ^ 3 - Q ^ 2 + Q - 1) := by
      have hfac : Q ^ 3 - (Q ^ 3 - Q ^ 2 + Q - 1) = Q * (Q - 1) + 1 := by ring
      rw [hfac]
      have hprod : 0 ≤ Q * (Q - 1) := mul_nonneg (by linarith) (by linarith)
      linarith
    linarith
  let δ : ℝ := Q - x
  have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith
  have hδ1 : δ ≤ 1 := by dsimp [δ]; linarith
  have hx_sub : x = Q - δ := by dsimp [δ]; ring
  have hδ_cubic : Q ^ 2 * (3 * δ - 1) = 3 * Q * δ ^ 2 - δ ^ 3 - Q + 1 := by
    have hcube : (Q - δ) ^ 3 = Q ^ 3 - Q ^ 2 + Q - 1 := hx_sub ▸ hx3
    linear_combination -hcube
  have hδ2_le : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0 hδ1
  have hδ3_le : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0 hδ1
  have hδ4_le : δ ^ 4 ≤ 1 := pow_le_one₀ hδ0 hδ1
  have hδ5_le : δ ^ 5 ≤ 1 := pow_le_one₀ hδ0 hδ1
  have hδ2_0 : 0 ≤ δ ^ 2 := pow_nonneg hδ0 2
  have hδ3_0 : 0 ≤ δ ^ 3 := pow_nonneg hδ0 3
  have hδ4_0 : 0 ≤ δ ^ 4 := pow_nonneg hδ0 4
  have hδ5_0 : 0 ≤ δ ^ 5 := pow_nonneg hδ0 5
  have hcubic_abs : |Q ^ 2 * (3 * δ - 1)| ≤ 3 * Q := by
    rw [hδ_cubic, abs_le]
    have hQd2_0 : 0 ≤ Q * δ ^ 2 := mul_nonneg (by linarith) hδ2_0
    have hQd2_le : Q * δ ^ 2 ≤ Q := mul_le_of_le_one_right (by linarith) hδ2_le
    exact ⟨by linarith, by linarith⟩
  have hterm0 : |(5 / 6 : ℝ) * Q ^ 2 * (Q ^ 2 * (3 * δ - 1))| ≤ (5 / 2 : ℝ) * Q ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (5 / 6 : ℝ) * Q ^ 2)]
    calc
      (5 / 6 : ℝ) * Q ^ 2 * |Q ^ 2 * (3 * δ - 1)|
        ≤ (5 / 6 : ℝ) * Q ^ 2 * (3 * Q) :=
          mul_le_mul_of_nonneg_left hcubic_abs (by positivity)
      _ = (5 / 2 : ℝ) * Q ^ 3 := by ring
  have hQ2_le : Q ^ 2 ≤ (1 / 2 : ℝ) * Q ^ 3 := by
    have hfac : (1 / 2 : ℝ) * Q ^ 3 - Q ^ 2 = (1 / 2 : ℝ) * (Q - 2) * Q ^ 2 := by ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * (Q - 2) * Q ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg Q)
    linarith
  have hQ1_le : Q ≤ (1 / 2 : ℝ) * Q ^ 2 := by
    have hfac : (1 / 2 : ℝ) * Q ^ 2 - Q = (1 / 2 : ℝ) * (Q - 2) * Q := by ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * (Q - 2) * Q :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
    linarith
  have hQ3_ge8 : 8 ≤ Q ^ 3 := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hQ2 3
    norm_num at hpow
    exact hpow
  have ht1 : |(-5 * δ ^ 2 + 4 / 3 * δ) * Q ^ 3| ≤ 5 * Q ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Q ^ 3)]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)
  have ht2 : |(5 * δ ^ 3 - 2 * δ ^ 2) * Q ^ 2| ≤ (5 / 2 : ℝ) * Q ^ 3 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg Q)]
    have hc : |5 * δ ^ 3 - 2 * δ ^ 2| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      |5 * δ ^ 3 - 2 * δ ^ 2| * Q ^ 2 ≤ 5 * ((1 / 2 : ℝ) * Q ^ 3) :=
        mul_le_mul hc hQ2_le (sq_nonneg Q) (by norm_num)
      _ = (5 / 2 : ℝ) * Q ^ 3 := by ring
  have ht3 : |(-5 / 2 * δ ^ 4 + 4 / 3 * δ ^ 3) * Q| ≤ (5 / 4 : ℝ) * Q ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ Q)]
    have hc : |-5 / 2 * δ ^ 4 + 4 / 3 * δ ^ 3| ≤ 5 / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hQ_le_Q3 : Q ≤ (1 / 4 : ℝ) * Q ^ 3 := by linarith
    calc
      |-5 / 2 * δ ^ 4 + 4 / 3 * δ ^ 3| * Q ≤ (5 / 2 : ℝ) * ((1 / 2 : ℝ) * Q ^ 3) :=
        mul_le_mul hc (by linarith) (by linarith) (by norm_num)
      _ = (5 / 4 : ℝ) * Q ^ 3 := by ring
  have ht4 : |1 / 2 * δ ^ 5 - 1 / 3 * δ ^ 4| ≤ (1 / 4 : ℝ) * Q ^ 3 := by
    have hc : |1 / 2 * δ ^ 5 - 1 / 3 * δ ^ 4| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  rw [hx5, hx4, hx_sub]
  have hid :
      (1 / 2 : ℝ) * Q ^ 5 - (1 / 2 : ℝ) * Q ^ 4 -
          ((1 / 2 : ℝ) * (Q - δ) ^ 5 + (1 / 3 : ℝ) * (Q - δ) ^ 4) =
        (((5 / 6 : ℝ) * Q ^ 2 * (Q ^ 2 * (3 * δ - 1)) +
            (-5 * δ ^ 2 + 4 / 3 * δ) * Q ^ 3) +
          (5 * δ ^ 3 - 2 * δ ^ 2) * Q ^ 2) +
          ((-5 / 2 * δ ^ 4 + 4 / 3 * δ ^ 3) * Q +
            (1 / 2 * δ ^ 5 - 1 / 3 * δ ^ 4)) := by
    ring
  rw [hid]
  have habs1 := abs_add_le
    (((5 / 6 : ℝ) * Q ^ 2 * (Q ^ 2 * (3 * δ - 1)) + (-5 * δ ^ 2 + 4 / 3 * δ) * Q ^ 3) +
      (5 * δ ^ 3 - 2 * δ ^ 2) * Q ^ 2)
    ((-5 / 2 * δ ^ 4 + 4 / 3 * δ ^ 3) * Q + (1 / 2 * δ ^ 5 - 1 / 3 * δ ^ 4))
  have habs2 := abs_add_le
    ((5 / 6 : ℝ) * Q ^ 2 * (Q ^ 2 * (3 * δ - 1)) + (-5 * δ ^ 2 + 4 / 3 * δ) * Q ^ 3)
    ((5 * δ ^ 3 - 2 * δ ^ 2) * Q ^ 2)
  have habs3 := abs_add_le
    ((5 / 6 : ℝ) * Q ^ 2 * (Q ^ 2 * (3 * δ - 1)))
    ((-5 * δ ^ 2 + 4 / 3 * δ) * Q ^ 3)
  have habs4 := abs_add_le
    ((-5 / 2 * δ ^ 4 + 4 / 3 * δ ^ 3) * Q)
    (1 / 2 * δ ^ 5 - 1 / 3 * δ ^ 4)
  linarith

/-- Uniform second-order edge expansion of $G(q^2, q + 1)$ along its vertex count
`n = Fintype.card (FurediQTVertex (q ^ 2) _ (q + 1)) = q ^ 3 - q ^ 2 + q - 1`: for every prime
power `q`,
`#E(G(q^2, q + 1))` differs from `(1 / 2) * n ^ (5 / 3) + (1 / 3) * n ^ (4 / 3)` by at most
`24 * n`. -/
theorem abs_card_edgeFinset_furediGraph_sq_sub_rpow_le {q : ℕ} (hq : IsPrimePow q) :
    let n := Fintype.card (FurediQTVertex (q ^ 2) (hq.pow (by norm_num)) (q + 1))
    |(#(furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).edgeFinset : ℝ) -
        ((1 / 2 : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 3) +
          (1 / 3 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3))| ≤
      24 * (n : ℝ) := by
  intro n
  have hn_eq : n = q ^ 3 - q ^ 2 + q - 1 := card_furediQTVertex_sq hq
  have hQ2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hN_cast : (n : ℝ) = (q : ℝ) ^ 3 - (q : ℝ) ^ 2 + (q : ℝ) - 1 := by
    rw [hn_eq]
    have hle1 : q ^ 2 ≤ q ^ 3 := Nat.pow_le_pow_right hq.one_lt.le (by norm_num)
    have hle2 : 1 ≤ q ^ 3 - q ^ 2 + q := by
      have := hq.two_le
      omega
    push_cast [hle1, hle2]
    ring
  have hQ3_le_2N : (q : ℝ) ^ 3 ≤ 2 * (n : ℝ) := by
    rw [hN_cast]
    have hfac :
        2 * ((q : ℝ) ^ 3 - (q : ℝ) ^ 2 + (q : ℝ) - 1) - (q : ℝ) ^ 3 =
          ((q : ℝ) - 2) * (q : ℝ) ^ 2 + 2 * ((q : ℝ) - 1) := by ring
    have hnn : 0 ≤ ((q : ℝ) - 2) * (q : ℝ) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hedge := edge_furediGraph_sq_approx hq
  have hpoly := abs_half_pow_sub_rpow_cubic_le hQ2
  dsimp only at hpoly
  rw [← hN_cast] at hpoly
  have hsplit :
      (#(furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).edgeFinset : ℝ) -
          ((1 / 2 : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 3) + (1 / 3 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3)) =
        ((#(furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).edgeFinset : ℝ) -
            ((1 / 2 : ℝ) * (q : ℝ) ^ 5 - (1 / 2 : ℝ) * (q : ℝ) ^ 4)) +
          ((1 / 2 : ℝ) * (q : ℝ) ^ 5 - (1 / 2 : ℝ) * (q : ℝ) ^ 4 -
            ((1 / 2 : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 3) +
              (1 / 3 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3))) := by
    ring
  rw [hsplit]
  have habs := abs_add_le
    ((#(furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).edgeFinset : ℝ) -
      ((1 / 2 : ℝ) * (q : ℝ) ^ 5 - (1 / 2 : ℝ) * (q : ℝ) ^ 4))
    ((1 / 2 : ℝ) * (q : ℝ) ^ 5 - (1 / 2 : ℝ) * (q : ℝ) ^ 4 -
      ((1 / 2 : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 3) + (1 / 3 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3)))
  linarith

/-- Big-`O` form of the second-order edge expansion of $G(q^2, q + 1)$ along prime powers `q`:
`#E(G(q^2, q + 1)) - ((1 / 2) * n ^ (5 / 3) + (1 / 3) * n ^ (4 / 3)) = O(n)` where
`n = |V(G(q^2, q + 1))| = q ^ 3 - q ^ 2 + q - 1`. -/
theorem isBigO_card_edgeFinset_furediGraph_sq_sub_rpow :
    (fun q : {q : ℕ // IsPrimePow q} ↦
      (#(furediGraph (q.1 ^ 2) (q.2.pow (by norm_num)) (q.1 + 1)).edgeFinset : ℝ) -
        ((1 / 2 : ℝ) *
            (Fintype.card (FurediQTVertex (q.1 ^ 2) (q.2.pow (by norm_num)) (q.1 + 1)) : ℝ) ^
              ((5 : ℝ) / 3) +
          (1 / 3 : ℝ) *
            (Fintype.card (FurediQTVertex (q.1 ^ 2) (q.2.pow (by norm_num)) (q.1 + 1)) : ℝ) ^
              ((4 : ℝ) / 3))) =O[atTop]
      (fun q : {q : ℕ // IsPrimePow q} ↦
        (Fintype.card (FurediQTVertex (q.1 ^ 2) (q.2.pow (by norm_num)) (q.1 + 1)) : ℝ)) := by
  refine IsBigO.of_bound 24 (Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact abs_card_edgeFinset_furediGraph_sq_sub_rpow_le q.2

/-- Second-order lower bound on `extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3))` at
`n = q ^ 3 - q ^ 2 + q - 1` for every prime power `q`. -/
theorem le_extremalNumber_completeBipartiteGraph_three_three_of_isPrimePow {q : ℕ}
    (hq : IsPrimePow q) :
    let n : ℕ := q ^ 3 - q ^ 2 + q - 1
    (1 / 2 : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 3) + (1 / 3 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3) -
        24 * (n : ℝ) ≤
      (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) := by
  intro n
  have habs := abs_card_edgeFinset_furediGraph_sq_sub_rpow_le hq
  dsimp only at habs
  rw [card_furediQTVertex_sq hq] at habs
  change |(#(furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).edgeFinset : ℝ) -
      ((1 / 2 : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 3) + (1 / 3 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3))| ≤
    24 * (n : ℝ) at habs
  have hlo :
      (1 / 2 : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 3) + (1 / 3 : ℝ) * (n : ℝ) ^ ((4 : ℝ) / 3) -
          24 * (n : ℝ) ≤
        (#(furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).edgeFinset : ℝ) := by
    linarith [(abs_le.mp habs).1]
  have hex :
      (#(furediGraph (q ^ 2) (hq.pow (by norm_num)) (q + 1)).edgeFinset : ℝ) ≤
        (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) := by
    exact_mod_cast card_edgeFinset_furediGraph_sq_le_extremalNumber hq le_rfl
  exact hlo.trans hex

/-- **Exact $K_{3, 3}$ Turán Asymptotic Formula** (Brown, Füredi, Livinsky):
$$\lim_{n \to \infty} \frac{\mathrm{ex}(n, K_{3, 3})}{n^{5/3}} = \frac{1}{2}.$$ -/
theorem tendsto_extremalNumber_completeBipartiteGraph_three_three_div_rpow :
    Tendsto
      (fun n : ℕ ↦
        (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) /
          (n : ℝ) ^ ((5 : ℝ) / 3))
      atTop (𝓝 (1 / 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcbrt_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have hup :
      ∀ᶠ n : ℕ in atTop,
        (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) /
            (n : ℝ) ^ ((5 : ℝ) / 3) <
          1 / 2 + ε := by
    filter_upwards [eventually_ge_atTop 1,
      hcbrt_atTop.eventually_gt_atTop (3 / (2 * ε))] with n hn1 hx_gt
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
    let x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3)
    have hx_ge1 : 1 ≤ x := Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
    have hx_pos : 0 < x := by linarith
    have hx3 : (n : ℝ) = x ^ 3 := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      norm_num
    have hx4 : (n : ℝ) ^ ((4 : ℝ) / 3) = x ^ 4 := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      norm_num
    have hx5 : (n : ℝ) ^ ((5 : ℝ) / 3) = x ^ 5 := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      norm_num
    have hfuredi := extremalNumber_completeBipartiteGraph_three_three_le n
    rw [hx5, hx4, hx3] at hfuredi
    rw [hx5]
    have hdiv_le :
        (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) / x ^ 5 ≤
          1 / 2 + 3 / (2 * x) := by
      have hnum_le :
          (1 / 2 : ℝ) * x ^ 5 + x ^ 4 + (1 / 2 : ℝ) * x ^ 3 ≤
            (1 / 2 : ℝ) * x ^ 5 + (3 / 2 : ℝ) * x ^ 4 := by
        have hx34 : x ^ 3 ≤ x ^ 4 := by
          calc
            x ^ 3 = x ^ 3 * 1 := (mul_one _).symm
            _ ≤ x ^ 3 * x := mul_le_mul_of_nonneg_left hx_ge1 (by positivity)
            _ = x ^ 4 := by ring
        linarith
      have hquot :
          ((1 / 2 : ℝ) * x ^ 5 + (3 / 2 : ℝ) * x ^ 4) / x ^ 5 = 1 / 2 + 3 / (2 * x) := by
        field_simp [hx_pos.ne']
      exact (div_le_div_of_nonneg_right (hfuredi.trans hnum_le) (by positivity)).trans_eq hquot
    have herr_lt : 3 / (2 * x) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hmul := mul_lt_mul_of_pos_left hx_gt (by positivity : 0 < 2 * ε)
      rw [mul_div_cancel₀ _ (by positivity)] at hmul
      linarith
    linarith
  have hlo_step := eventually_one_sub_mul_le_of_prime_step (r := 3) (t := 1) (by norm_num)
    (by norm_num)
    (f := fun n ↦ (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ))
    (fun {p n} hp hdvd hpn ↦ by
      have hv : p ^ 3 - p ^ 2 + p - 1 ≤ n := by
        have hv0 := vertex_pow_mul_geomSum_le_of_pow_le (r := 3) hp.two_le (by norm_num) hdvd hpn
        have hmul : (p ^ 2 + 1) * (p - 1) = p ^ 3 - p ^ 2 + p - 1 := by
          have hp2_le_p3 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp.one_lt.le (by norm_num)
          have h1 : 1 ≤ p ^ 3 - p ^ 2 + p := by
            have := hp.two_le
            omega
          zify [hp.one_lt.le, hp2_le_p3, h1]
          ring
        simpa [hmul] using hv0
      have hex :
          (#(furediGraph (p ^ 2) (hp.isPrimePow.pow (by norm_num)) (p + 1)).edgeFinset : ℝ) ≤
            (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) := by
        exact_mod_cast card_edgeFinset_furediGraph_sq_le_extremalNumber hp.isPrimePow hv
      have hedge_ge :
          ((p : ℝ) ^ (2 * 3 - 2) - 1) * ((p : ℝ) - 1) / (2 * ((1 : ℕ) : ℝ)) ≤
            (#(furediGraph (p ^ 2) (hp.isPrimePow.pow (by norm_num)) (p + 1)).edgeFinset : ℝ) := by
        simpa using div_two_le_card_edgeFinset_furediGraph_sq hp.isPrimePow
      exact hedge_ge.trans hex)
    hε
  have hlo :
      ∀ᶠ n : ℕ in atTop,
        1 / 2 - ε <
          (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) /
            (n : ℝ) ^ ((5 : ℝ) / 3) := by
    filter_upwards [eventually_ge_atTop 1, hlo_step] with n hn1 hge
    norm_num at hge
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hrpow_pos : 0 < (n : ℝ) ^ ((5 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
    have hdiv :
        (1 - ε) * (1 / 2 : ℝ) ≤
          (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) /
            (n : ℝ) ^ ((5 : ℝ) / 3) := by
      rw [le_div_iff₀ hrpow_pos]
      linarith
    linarith
  filter_upwards [hup, hlo] with n hn_up hn_lo
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Normalized ratio form of the $K_{3, 3}$ Turán asymptotic formula:
`ex(n, K_{3, 3}) / ((1 / 2) * n ^ (5 / 3)) → 1` as `n → ∞`. -/
theorem tendsto_extremalNumber_completeBipartiteGraph_three_three_div_half_rpow :
    Tendsto
      (fun n : ℕ ↦
        (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) /
          ((1 / 2 : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 3)))
      atTop (𝓝 1) := by
  have h :=
    tendsto_extremalNumber_completeBipartiteGraph_three_three_div_rpow.const_mul (2 : ℝ)
  norm_num at h
  refine h.congr fun n ↦ ?_
  ring

/-- `Asymptotics.IsEquivalent` form of the $K_{3, 3}$ Turán asymptotic formula:
`ex(n, K_{3, 3}) ~[atTop] (1 / 2) * n ^ (5 / 3)`. -/
theorem isEquivalent_extremalNumber_completeBipartiteGraph_three_three :
    (fun n : ℕ ↦ (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (1 / 2 : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 3)) := by
  refine (isEquivalent_iff_tendsto_one ?_).mpr
    tendsto_extremalNumber_completeBipartiteGraph_three_three_div_half_rpow
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  positivity

/-- Multiplicative `1 + o(1)` identity $\mathrm{ex}(n, K_{3, 3}) =
\frac{1}{2} n^{5/3} (1 + g(n))$ valid for all `n : ℕ` with `g =o[atTop] 1`. -/
theorem exists_isLittleO_one_extremalNumber_completeBipartiteGraph_three_three_eq :
    ∃ g : ℕ → ℝ, g =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ n : ℕ,
        (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) =
          (1 / 2 : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 3) * (1 + g n) := by
  let M : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 3)
  let g : ℕ → ℝ := fun n ↦
    if n = 0 then 0
    else (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) / M n - 1
  refine ⟨g, (isLittleO_one_iff ℝ).mpr ?_, fun n ↦ ?_⟩
  · have hsub :=
      tendsto_extremalNumber_completeBipartiteGraph_three_three_div_half_rpow.sub
        (tendsto_const_nhds (x := (1 : ℝ)))
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn0 : n ≠ 0 := by omega
    simp [g, M, hn0]
  · rcases eq_or_ne n 0 with rfl | hn0
    · have hex0 : extremalNumber 0 (completeBipartiteGraph (Fin 3) (Fin 3)) = 0 := by
        apply Nat.eq_zero_of_le_zero
        rw [← Fintype.card_fin 0, extremalNumber_le_iff]
        intro G _ _
        exact Nat.le_zero.mpr (Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty _))
      simp [hex0]
    · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hMn : M n ≠ 0 := by
        dsimp only [M]
        positivity
      have hg_eq :
          g n = (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) / M n - 1 := by
        simp [g, hn0]
      rw [hg_eq]
      change (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) =
        M n * (1 + ((extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) / M n - 1))
      have hcancel :
          M n * (1 + ((extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) / M n - 1)) =
            M n * ((extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) / M n) := by
        ring
      rw [hcancel, mul_div_cancel₀ _ hMn]

end ThreeByThreeAsymptotics

/-! ### 5. Asymptotic Lower Bound for $\mathrm{ex}(n, K_{3, 2 t^2 + 1})$ -/

section ThreeByTwoTSqPlusOne

/-- For any prime power `q`, divisor `t ∣ q - 1`, and `n` with `(q ^ 2 + 1) * ((q - 1) / t) ≤ n`,
the graph $G(q^2, t(q + 1))$ gives
`(q ^ 4 - 1) * (q - 1) / (2 * t) ≤ ex(n, K_{3, 2 t^2 + 1})`. -/
theorem div_le_extremalNumber_completeBipartiteGraph_three_two_mul_sq {q t n : ℕ}
    (hq : IsPrimePow q) (ht : t ∣ q - 1) (hn : (q ^ 2 + 1) * ((q - 1) / t) ≤ n) :
    (q ^ 4 - 1) * (q - 1) / (2 * t) ≤
      extremalNumber n (completeBipartiteGraph (Fin 3) (Fin (2 * t ^ 2 + 1))) := by
  have hcard :
      Fintype.card (FurediQTVertex (q ^ 2) (hq.pow (by norm_num)) (t * (q + 1))) ≤ n := by
    rw [card_furediQTVertex_sq_mul hq ht]
    exact hn
  have hex := card_edgeFinset_le_extremalNumber_of_card_le (by norm_num) (Nat.succ_pos _)
    (free_completeBipartiteGraph_three_two_mul_sq_furediGraph hq ht) hcard
  have hedges :
      (q ^ 4 - 1) * (q - 1) / (2 * t) ≤
        #(furediGraph (q ^ 2) (hq.pow (by norm_num)) (t * (q + 1))).edgeFinset :=
    Nat.div_le_of_le_mul (le_two_mul_mul_card_edgeFinset_furediGraph_sq_mul hq ht)
  exact hedges.trans hex

/-- Real-valued lower bound
`((q : ℝ) ^ 4 - 1) * ((q : ℝ) - 1) / (2 * (t : ℝ)) ≤ (ex(n, K_{3, 2 t^2 + 1}) : ℝ)` whenever `q`
is a prime power, `t ∣ q - 1`, and `(q ^ 2 + 1) * ((q - 1) / t) ≤ n`. -/
theorem cast_div_le_extremalNumber_completeBipartiteGraph_three_two_mul_sq {q t n : ℕ}
    (hq : IsPrimePow q) (ht : t ∣ q - 1) (hn : (q ^ 2 + 1) * ((q - 1) / t) ≤ n) :
    ((q : ℝ) ^ 4 - 1) * ((q : ℝ) - 1) / (2 * (t : ℝ)) ≤
      (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin (2 * t ^ 2 + 1))) : ℝ) := by
  have hcard :
      Fintype.card (FurediQTVertex (q ^ 2) (hq.pow (by norm_num)) (t * (q + 1))) ≤ n := by
    rw [card_furediQTVertex_sq_mul hq ht]
    exact hn
  have hex :
      (#(furediGraph (q ^ 2) (hq.pow (by norm_num)) (t * (q + 1))).edgeFinset : ℝ) ≤
        (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin (2 * t ^ 2 + 1))) : ℝ) := by
    exact_mod_cast card_edgeFinset_le_extremalNumber_of_card_le (by norm_num) (Nat.succ_pos _)
      (free_completeBipartiteGraph_three_two_mul_sq_furediGraph hq ht) hcard
  exact (div_le_card_edgeFinset_furediGraph_sq_mul hq ht).trans hex

/-- Eventual `(1 - ε)` asymptotic lower bound on $\mathrm{ex}(n, K_{3, 2 t^2 + 1})$ (`1 ≤ t`):
for every `ε > 0`, eventually
`(1 - ε) * ((1 / 2) * t ^ (2 / 3) * n ^ (5 / 3)) ≤ ex(n, K_{3, 2 t^2 + 1})`. -/
theorem eventually_le_extremalNumber_completeBipartiteGraph_three_two_mul_sq {t : ℕ} (ht : 1 ≤ t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1 - ε) * ((1 / 2 : ℝ) * (t : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((5 : ℝ) / 3)) ≤
        (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin (2 * t ^ 2 + 1))) : ℝ) := by
  have h := eventually_one_sub_mul_le_of_prime_step (r := 3) (t := t) (by norm_num) ht
    (f := fun n ↦ (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin (2 * t ^ 2 + 1))) : ℝ))
    (fun {p n} hp hdvd hpn ↦ by
      have hv : (p ^ 2 + 1) * ((p - 1) / t) ≤ n :=
        vertex_pow_mul_geomSum_le_of_pow_le (r := 3) hp.two_le (by norm_num) hdvd hpn
      simpa using
        cast_div_le_extremalNumber_completeBipartiteGraph_three_two_mul_sq hp.isPrimePow hdvd hv)
    hε
  refine h.mono fun n hn ↦ ?_
  norm_num at hn
  exact hn

/-- Asymptotic lower bound $\mathrm{ex}(n, K_{3, 2 t^2 + 1}) \ge
\frac{1}{2} t^{2/3} n^{5/3} (1 + o(1))$ for every `1 ≤ t`, witnessed by an explicit sequence
`g =o[atTop] 1`. -/
theorem exists_isLittleO_one_le_extremalNumber_completeBipartiteGraph_three_two_mul_sq {t : ℕ}
    (ht : 1 ≤ t) :
    ∃ g : ℕ → ℝ, g =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ n : ℕ,
        (1 / 2 : ℝ) * (t : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((5 : ℝ) / 3) * (1 + g n) ≤
          (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin (2 * t ^ 2 + 1))) : ℝ) :=
  exists_isLittleO_one_le_of_eventually_le
    (by simp)
    (fun {n} hn1 ↦ by
      have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
      positivity)
    (fun n ↦ Nat.cast_nonneg _)
    (eventually_le_extremalNumber_completeBipartiteGraph_three_two_mul_sq ht)

end ThreeByTwoTSqPlusOne

/-! ### 6. Asymptotic Lower Bounds for $K_{r, (r - 1)! + 1}$ and $K_{r, t^{r - 1}(r - 1)! + 1}$ -/

section HigherCompleteBipartite

/-- For any prime power `q`, integer `r ≥ 2`, and `n` with `(q ^ (r - 1) + 1) * (q - 1) ≤ n`,
Füredi's graph $G(q^{r - 1}, q^{r - 2} + \cdots + q + 1)$ gives
`(q ^ (2 * r - 2) - 1) * (q - 1) / 2 ≤ ex(n, K_{r, (r - 1)! + 1})`. -/
theorem div_two_le_extremalNumber_completeBipartiteGraph_factorial {q r n : ℕ} (hq : IsPrimePow q)
    (hr : 2 ≤ r) (hn : (q ^ (r - 1) + 1) * (q - 1) ≤ n) :
    (q ^ (2 * r - 2) - 1) * (q - 1) / 2 ≤
      extremalNumber n (completeBipartiteGraph (Fin r) (Fin ((r - 1).factorial + 1))) := by
  have hcard :
      Fintype.card
        (FurediQTVertex (q ^ (r - 1)) (hq.pow (by omega)) (∑ k ∈ Finset.range (r - 1), q ^ k)) ≤
        n := by
    rw [card_furediQTVertex_pow_geomSum hq hr]
    exact hn
  have hex := card_edgeFinset_le_extremalNumber_of_card_le (by omega) (Nat.succ_pos _)
    (free_completeBipartiteGraph_factorial_furediGraph hq hr) hcard
  have hedges :
      (q ^ (2 * r - 2) - 1) * (q - 1) / 2 ≤
        #(furediGraph (q ^ (r - 1)) (hq.pow (by omega))
          (∑ k ∈ Finset.range (r - 1), q ^ k)).edgeFinset :=
    Nat.div_le_of_le_mul (le_two_mul_card_edgeFinset_furediGraph_pow_geomSum hq hr)
  exact hedges.trans hex

/-- Real-valued lower bound
`((q : ℝ) ^ (2 * r - 2) - 1) * ((q : ℝ) - 1) / 2 ≤ (ex(n, K_{r, (r - 1)! + 1}) : ℝ)` whenever `q`
is a prime power, `2 ≤ r`, and `(q ^ (r - 1) + 1) * (q - 1) ≤ n`. -/
theorem cast_div_two_le_extremalNumber_completeBipartiteGraph_factorial {q r n : ℕ}
    (hq : IsPrimePow q) (hr : 2 ≤ r) (hn : (q ^ (r - 1) + 1) * (q - 1) ≤ n) :
    ((q : ℝ) ^ (2 * r - 2) - 1) * ((q : ℝ) - 1) / 2 ≤
      (extremalNumber n (completeBipartiteGraph (Fin r) (Fin ((r - 1).factorial + 1))) : ℝ) := by
  have hcard :
      Fintype.card
        (FurediQTVertex (q ^ (r - 1)) (hq.pow (by omega)) (∑ k ∈ Finset.range (r - 1), q ^ k)) ≤
        n := by
    rw [card_furediQTVertex_pow_geomSum hq hr]
    exact hn
  have hex :
      (#(furediGraph (q ^ (r - 1)) (hq.pow (by omega))
          (∑ k ∈ Finset.range (r - 1), q ^ k)).edgeFinset : ℝ) ≤
        (extremalNumber n (completeBipartiteGraph (Fin r) (Fin ((r - 1).factorial + 1))) : ℝ) := by
    exact_mod_cast card_edgeFinset_le_extremalNumber_of_card_le (by omega) (Nat.succ_pos _)
      (free_completeBipartiteGraph_factorial_furediGraph hq hr) hcard
  exact (div_two_le_card_edgeFinset_furediGraph_pow_geomSum hq hr).trans hex

/-- Eventual `(1 - ε)` asymptotic lower bound on $\mathrm{ex}(n, K_{r, (r - 1)! + 1})$ (`2 ≤ r`):
for every `ε > 0`, eventually
`(1 - ε) * ((1 / 2) * n ^ (2 - 1 / r)) ≤ ex(n, K_{r, (r - 1)! + 1})`. -/
theorem eventually_le_extremalNumber_completeBipartiteGraph_factorial {r : ℕ} (hr : 2 ≤ r)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1 - ε) * ((1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ))) ≤
        (extremalNumber n (completeBipartiteGraph (Fin r) (Fin ((r - 1).factorial + 1))) : ℝ) := by
  have h := eventually_one_sub_mul_le_of_prime_step (r := r) (t := 1) hr (by norm_num)
    (f := fun n ↦
      (extremalNumber n (completeBipartiteGraph (Fin r) (Fin ((r - 1).factorial + 1))) : ℝ))
    (fun {p n} hp hdvd hpn ↦ by
      have hv : (p ^ (r - 1) + 1) * (p - 1) ≤ n := by
        simpa using vertex_pow_mul_geomSum_le_of_pow_le hp.two_le hr hdvd hpn
      simpa using
        cast_div_two_le_extremalNumber_completeBipartiteGraph_factorial hp.isPrimePow hr hv)
    hε
  simpa using h

/-- Asymptotic lower bound $\mathrm{ex}(n, K_{r, (r - 1)! + 1}) \ge
\frac{1}{2} n^{2 - 1/r} (1 + o(1))$ for every `2 ≤ r`, witnessed by an explicit sequence
`g =o[atTop] 1`. -/
theorem exists_isLittleO_one_le_extremalNumber_completeBipartiteGraph_factorial {r : ℕ}
    (hr : 2 ≤ r) :
    ∃ g : ℕ → ℝ, g =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ n : ℕ,
        (1 / 2 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) * (1 + g n) ≤
          (extremalNumber n
            (completeBipartiteGraph (Fin r) (Fin ((r - 1).factorial + 1))) : ℝ) := by
  have hexp_ne : (2 : ℝ) - 1 / (r : ℝ) ≠ 0 := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hdiv_le : 1 / (r : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hr2
    linarith
  exact exists_isLittleO_one_le_of_eventually_le
    (by rw [Nat.cast_zero, Real.zero_rpow hexp_ne, mul_zero])
    (fun {n} hn1 ↦ by
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
      positivity)
    (fun n ↦ Nat.cast_nonneg _)
    (eventually_le_extremalNumber_completeBipartiteGraph_factorial hr)

/-- For any prime power `q`, integer `r ≥ 2`, divisor `t ∣ q - 1`, and `n` with
`(q ^ (r - 1) + 1) * ((q - 1) / t) ≤ n`, Füredi's graph
$G(q^{r - 1}, t(q^{r - 2} + \cdots + q + 1))$ gives
`(q ^ (2 * r - 2) - 1) * (q - 1) / (2 * t) ≤ ex(n, K_{r, t^{r - 1}(r - 1)! + 1})`. -/
theorem div_le_extremalNumber_completeBipartiteGraph_pow_mul_factorial {q r t n : ℕ}
    (hq : IsPrimePow q) (hr : 2 ≤ r) (ht : t ∣ q - 1)
    (hn : (q ^ (r - 1) + 1) * ((q - 1) / t) ≤ n) :
    (q ^ (2 * r - 2) - 1) * (q - 1) / (2 * t) ≤
      extremalNumber n
        (completeBipartiteGraph (Fin r) (Fin (t ^ (r - 1) * (r - 1).factorial + 1))) := by
  have hcard :
      Fintype.card
        (FurediQTVertex (q ^ (r - 1)) (hq.pow (by omega))
          (t * ∑ k ∈ Finset.range (r - 1), q ^ k)) ≤ n := by
    rw [card_furediQTVertex_pow_mul_geomSum hq hr ht]
    exact hn
  have hex := card_edgeFinset_le_extremalNumber_of_card_le (by omega) (Nat.succ_pos _)
    (free_completeBipartiteGraph_pow_mul_factorial_furediGraph hq hr ht) hcard
  have hedges :
      (q ^ (2 * r - 2) - 1) * (q - 1) / (2 * t) ≤
        #(furediGraph (q ^ (r - 1)) (hq.pow (by omega))
          (t * ∑ k ∈ Finset.range (r - 1), q ^ k)).edgeFinset :=
    Nat.div_le_of_le_mul (le_two_mul_mul_card_edgeFinset_furediGraph_pow_mul_geomSum hq hr ht)
  exact hedges.trans hex

/-- Real-valued lower bound
`((q : ℝ) ^ (2 * r - 2) - 1) * ((q : ℝ) - 1) / (2 * (t : ℝ)) ≤
(ex(n, K_{r, t^{r - 1}(r - 1)! + 1}) : ℝ)` whenever `q` is a prime power, `2 ≤ r`, `t ∣ q - 1`,
and `(q ^ (r - 1) + 1) * ((q - 1) / t) ≤ n`. -/
theorem cast_div_le_extremalNumber_completeBipartiteGraph_pow_mul_factorial {q r t n : ℕ}
    (hq : IsPrimePow q) (hr : 2 ≤ r) (ht : t ∣ q - 1)
    (hn : (q ^ (r - 1) + 1) * ((q - 1) / t) ≤ n) :
    ((q : ℝ) ^ (2 * r - 2) - 1) * ((q : ℝ) - 1) / (2 * (t : ℝ)) ≤
      (extremalNumber n
        (completeBipartiteGraph (Fin r) (Fin (t ^ (r - 1) * (r - 1).factorial + 1))) : ℝ) := by
  have hcard :
      Fintype.card
        (FurediQTVertex (q ^ (r - 1)) (hq.pow (by omega))
          (t * ∑ k ∈ Finset.range (r - 1), q ^ k)) ≤ n := by
    rw [card_furediQTVertex_pow_mul_geomSum hq hr ht]
    exact hn
  have hex :
      (#(furediGraph (q ^ (r - 1)) (hq.pow (by omega))
          (t * ∑ k ∈ Finset.range (r - 1), q ^ k)).edgeFinset : ℝ) ≤
        (extremalNumber n
          (completeBipartiteGraph (Fin r) (Fin (t ^ (r - 1) * (r - 1).factorial + 1))) : ℝ) := by
    exact_mod_cast card_edgeFinset_le_extremalNumber_of_card_le (by omega) (Nat.succ_pos _)
      (free_completeBipartiteGraph_pow_mul_factorial_furediGraph hq hr ht) hcard
  exact (div_le_card_edgeFinset_furediGraph_pow_mul_geomSum hq hr ht).trans hex

/-- Eventual `(1 - ε)` asymptotic lower bound on
$\mathrm{ex}(n, K_{r, t^{r - 1}(r - 1)! + 1})$ (`2 ≤ r`, `1 ≤ t`): for every `ε > 0`, eventually
`(1 - ε) * ((1 / 2) * t ^ ((r - 1) / r) * n ^ (2 - 1 / r)) ≤
ex(n, K_{r, t^{r - 1}(r - 1)! + 1})`. -/
theorem eventually_le_extremalNumber_completeBipartiteGraph_pow_mul_factorial {r t : ℕ}
    (hr : 2 ≤ r) (ht : 1 ≤ t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1 - ε) *
          ((1 / 2 : ℝ) * (t : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) *
            (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ))) ≤
        (extremalNumber n
          (completeBipartiteGraph (Fin r) (Fin (t ^ (r - 1) * (r - 1).factorial + 1))) : ℝ) :=
  eventually_one_sub_mul_le_of_prime_step hr ht
    (fun hp hdvd hpn ↦
      cast_div_le_extremalNumber_completeBipartiteGraph_pow_mul_factorial hp.isPrimePow hr hdvd
        (vertex_pow_mul_geomSum_le_of_pow_le hp.two_le hr hdvd hpn))
    hε

/-- Asymptotic lower bound $\mathrm{ex}(n, K_{r, t^{r - 1}(r - 1)! + 1}) \ge
\frac{1}{2} t^{(r - 1)/r} n^{2 - 1/r} (1 + o(1))$ for every `2 ≤ r` and `1 ≤ t`, witnessed by an
explicit sequence `g =o[atTop] 1`. -/
theorem exists_isLittleO_one_le_extremalNumber_completeBipartiteGraph_pow_mul_factorial {r t : ℕ}
    (hr : 2 ≤ r) (ht : 1 ≤ t) :
    ∃ g : ℕ → ℝ, g =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) ∧
      ∀ n : ℕ,
        (1 / 2 : ℝ) * (t : ℝ) ^ (((r : ℝ) - 1) / (r : ℝ)) *
            (n : ℝ) ^ ((2 : ℝ) - 1 / (r : ℝ)) * (1 + g n) ≤
          (extremalNumber n
            (completeBipartiteGraph (Fin r)
              (Fin (t ^ (r - 1) * (r - 1).factorial + 1))) : ℝ) := by
  have hexp_ne : (2 : ℝ) - 1 / (r : ℝ) ≠ 0 := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hdiv_le : 1 / (r : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hr2
    linarith
  exact exists_isLittleO_one_le_of_eventually_le
    (by rw [Nat.cast_zero, Real.zero_rpow hexp_ne, mul_zero])
    (fun {n} hn1 ↦ by
      have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
      positivity)
    (fun n ↦ Nat.cast_nonneg _)
    (eventually_le_extremalNumber_completeBipartiteGraph_pow_mul_factorial hr ht)

end HigherCompleteBipartite

/-! ### 7. Concrete Intended-Domain Extremal Benchmarks -/

section ConcreteBenchmarks

/-- From the `12`-vertex $K_{2, 3}$-free graph $G(5, 2)$, `24 ≤ ex(12, K_{2, 3})`. -/
theorem le_extremalNumber_twelve_completeBipartiteGraph_two_three :
    24 ≤ extremalNumber 12 (completeBipartiteGraph (Fin 2) (Fin 3)) := by
  have h := div_le_extremalNumber_completeBipartiteGraph_two (q := 5) (t := 2) (n := 12)
    (Nat.Prime.isPrimePow (by decide)) (by decide) (by decide)
  norm_num at h
  exact h

/-- From the `20`-vertex, `86`-edge $K_{3, 3}$-free graph $G(9, 4)$ (`q = 3`),
`86 ≤ ex(20, K_{3, 3})`. -/
theorem le_extremalNumber_twenty_completeBipartiteGraph_three_three :
    86 ≤ extremalNumber 20 (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  have h := card_edgeFinset_furediGraph_sq_le_extremalNumber (q := 3) (n := 20)
    (Nat.Prime.isPrimePow (by decide)) (by decide)
  have hedge := card_edgeFinset_furediGraph_sq_of_odd (q := 3)
    (Nat.Prime.isPrimePow (by decide)) ⟨1, rfl⟩
  rw [hedge] at h
  norm_num at h
  exact h

/-- Füredi's upper bound at `n = 20` yields `ex(20, K_{3, 3}) ≤ 137`. -/
theorem extremalNumber_twenty_completeBipartiteGraph_three_three_le :
    extremalNumber 20 (completeBipartiteGraph (Fin 3) (Fin 3)) ≤ 137 := by
  have hf := extremalNumber_completeBipartiteGraph_three_three_le 20
  norm_num only [Nat.cast_ofNat] at hf
  let x : ℝ := (20 : ℝ) ^ ((1 : ℝ) / 3)
  have hx0 : 0 ≤ x := by positivity
  have hx_lt : x < 5429 / 2000 := by
    by_contra! hge
    have hpow : ((5429 / 2000 : ℝ)) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
    have hx3 : x ^ 3 = 20 := by
      dsimp only [x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 20)]
      norm_num
    rw [hx3] at hpow
    norm_num at hpow
  have hx4 : (20 : ℝ) ^ ((4 : ℝ) / 3) = x ^ 4 := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 20)]
    norm_num
  have hx5 : (20 : ℝ) ^ ((5 : ℝ) / 3) = x ^ 5 := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 20)]
    norm_num
  rw [hx5, hx4] at hf
  have hx4_lt : x ^ 4 < (5429 / 2000 : ℝ) ^ 4 := pow_lt_pow_left₀ hx_lt hx0 (by norm_num)
  have hx5_lt : x ^ 5 < (5429 / 2000 : ℝ) ^ 5 := pow_lt_pow_left₀ hx_lt hx0 (by norm_num)
  have hlt138 : (extremalNumber 20 (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) < 138 := by
    linarith [show (1 / 2 : ℝ) * (5429 / 2000 : ℝ) ^ 5 + (5429 / 2000 : ℝ) ^ 4 +
        (1 / 2 : ℝ) * 20 < 138 by norm_num]
  have hnat : extremalNumber 20 (completeBipartiteGraph (Fin 3) (Fin 3)) < 138 := by
    exact_mod_cast hlt138
  omega

/-- From the `10`-vertex $K_{3, 9}$-free graph $G(9, 8)$ (`q = 3, t = 2`),
`40 ≤ ex(10, K_{3, 9})`. -/
theorem le_extremalNumber_ten_completeBipartiteGraph_three_nine :
    40 ≤ extremalNumber 10 (completeBipartiteGraph (Fin 3) (Fin 9)) := by
  have h := div_le_extremalNumber_completeBipartiteGraph_three_two_mul_sq (q := 3) (t := 2)
    (n := 10) (Nat.Prime.isPrimePow (by decide)) (by decide) (by decide)
  norm_num at h
  exact h

/-- From the `56`-vertex $K_{4, 7}$-free graph $G(27, 13)$ (`r = 4, q = 3`),
`728 ≤ ex(56, K_{4, 7})`. -/
theorem le_extremalNumber_fifty_six_completeBipartiteGraph_four_seven :
    728 ≤ extremalNumber 56 (completeBipartiteGraph (Fin 4) (Fin 7)) := by
  have h := div_two_le_extremalNumber_completeBipartiteGraph_factorial (q := 3) (r := 4)
    (n := 56) (Nat.Prime.isPrimePow (by decide)) (by decide) (by decide)
  norm_num at h
  exact h

/-- From the `252`-vertex $K_{4, 49}$-free graph $G(125, 62)$ (`r = 4, q = 5, t = 2`),
`15624 ≤ ex(252, K_{4, 49})`. -/
theorem le_extremalNumber_two_fifty_two_completeBipartiteGraph_four_forty_nine :
    15624 ≤ extremalNumber 252 (completeBipartiteGraph (Fin 4) (Fin 49)) := by
  have h := div_le_extremalNumber_completeBipartiteGraph_pow_mul_factorial (q := 5) (r := 4)
    (t := 2) (n := 252) (Nat.Prime.isPrimePow (by decide)) (by decide) (by decide) (by decide)
  norm_num at h
  exact h

end ConcreteBenchmarks

end Papers.arxiv_2101_06726
