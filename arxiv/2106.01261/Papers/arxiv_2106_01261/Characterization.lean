module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monu Kadyan, Bikash Bhattacharjya,
   "Integral mixed circulant graph", arXiv:2106.01261, https://arxiv.org/abs/2106.01261. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_01261.Basic
public import Papers.arxiv_2106_01261.Spectrum
public import Papers.arxiv_2106_01261.Sufficient
public import Papers.arxiv_2106_01261.CyclotomicQi

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Characterization and Counting of Integral Mixed Circulant Graphs

Formalization of the sufficient-condition corollaries of Section 3 and the full characterization
and counting results of Section 5 of Monu Kadyan and Bikash Bhattacharjya, *Integral mixed
circulant graphs* (`arXiv:2106.01261`):

1. **Sufficient conditions for oriented and mixed circulants**: skew-symmetry, looplessness, and
   Hermitian integrality for oriented circulants with symbol set
   $\bigcup_{d \in \mathscr{D}} S_n(d)$ and mixed circulants splitting into divisor unions.
2. **Subspace characterization via Vandermonde matrix $E$**: the signed mod-4 indicator vectors
   `uVec n d`, the invertible $(n-1) \times (n-1)$ matrix `eMat n` with entries $i w_n^{st}$, the
   rational-spectrum subspace `uSubspace n`, its spanning subspace `uSpan n`, the inclusion
   `range (eMapU n) ≤ uSpan n` via irreducibility over $\mathbb{Q}(i)$, and equality
   `uSubspace n = uSpan n` by dimension comparison.
3. **Complete characterizations**: characterization of integral oriented circulant graphs for
   $4 \nmid n$ (necessarily empty symbol set) and $4 \mid n$, and the headline characterization of
   all integral mixed circulant graphs on $\mathbb{Z}_n$.
4. **Exact symbol-set counts and isomorphism-class upper bounds**: exact count $2^{\tau(n)-1}$ for
   simple integral circulant symbol sets and $k(n)$ for mixed integral circulant symbol sets, with
   the corresponding upper bounds on digraph isomorphism classes.
5. **Intended-domain witnesses**: a genuine mixed (neither simple nor oriented) integral circulant
   graph on $\mathbb{Z}_{12}$ and a non-integral oriented circulant graph on $\mathbb{Z}_3$.

## Main declarations

- `Papers.arxiv_2106_01261.zero_notMem_biUnion_gSetMod`,
  `Papers.arxiv_2106_01261.isSkewSymmZMod_biUnion_gSetMod`,
  `Papers.arxiv_2106_01261.isHermitianIntegral_orientedCirculant_of_biUnion_gSetMod`,
  `Papers.arxiv_2106_01261.isHermitianIntegral_mixedCirculant_of_biUnion`
- `Papers.arxiv_2106_01261.uVec`, `Papers.arxiv_2106_01261.eMat`,
  `Papers.arxiv_2106_01261.isUnit_det_eMat`, `Papers.arxiv_2106_01261.eMat_mulVec_injective`,
  `Papers.arxiv_2106_01261.uSubspace`, `Papers.arxiv_2106_01261.uSpan`,
  `Papers.arxiv_2106_01261.uSpan_le_uSubspace`, `Papers.arxiv_2106_01261.eMapU`,
  `Papers.arxiv_2106_01261.range_eMapU_le_uSpan`, `Papers.arxiv_2106_01261.uSubspace_eq_uSpan`
- `Papers.arxiv_2106_01261.isHermitianIntegral_orientedCirculant_iff_not_four_dvd`,
  `Papers.arxiv_2106_01261.isHermitianIntegral_orientedCirculant_iff_four_dvd`,
  `Papers.arxiv_2106_01261.isHermitianIntegral_mixedCirculant_iff`
- `Papers.arxiv_2106_01261.integralMixedCirculantBound`,
  `Papers.arxiv_2106_01261.card_integral_simpleCirculant_symbolSets`,
  `Papers.arxiv_2106_01261.integralSimpleCirculantIsoSetoid`,
  `Papers.arxiv_2106_01261.card_integral_simpleCirculant_isoClasses`,
  `Papers.arxiv_2106_01261.card_integral_mixedCirculant_symbolSets`,
  `Papers.arxiv_2106_01261.integralMixedCirculantIsoSetoid`,
  `Papers.arxiv_2106_01261.card_integral_mixedCirculant_isoClasses`
- `Papers.arxiv_2106_01261.exists_strictlyMixed_integral_circulant_twelve`,
  `Papers.arxiv_2106_01261.not_isHermitianIntegral_orientedCirculant_three`

## Source correspondence

- `Mixed_circulant_20May.tex` (`arXiv:2106.01261`):
  - `\label{iocg6}` (L304–306): `zero_notMem_biUnion_gSetMod`, `isSkewSymmZMod_biUnion_gSetMod`,
    `isHermitianIntegral_orientedCirculant_of_biUnion_gSetMod`.
  - `\label{iocg7}` (L311–313): `isHermitianIntegral_mixedCirculant_of_biUnion`.
  - Section 5 definitions (L399–410): `uVec`, `eMat`, `isUnit_det_eMat`, `eMat_mulVec_injective`,
    `uSubspace`, `uSpan`, `uSpan_le_uSubspace`, `eMapU`.
  - `\label{iocg11}` (L413–430): `range_eMapU_le_uSpan`.
  - `\label{iocg12}` (L434–439): `uSubspace_eq_uSpan`.
  - `\label{iocg13}` (L443–468):
    `isHermitianIntegral_orientedCirculant_iff_not_four_dvd`,
    `isHermitianIntegral_orientedCirculant_iff_four_dvd`.
  - `\label{iocg14}` (L472–483): `isHermitianIntegral_mixedCirculant_iff`.
  - `\label{iocgws}` (L487–489): `card_integral_simpleCirculant_symbolSets`,
    `card_integral_simpleCirculant_isoClasses`.
  - Counting bound `k(n)` (L493–505): `integralMixedCirculantBound`,
    `card_integral_mixedCirculant_symbolSets`, `card_integral_mixedCirculant_isoClasses`.

## Formalization Notes

None for the results formalized in this module.
-/

public section

open scoped BigOperators Polynomial ComplexConjugate

namespace Papers.arxiv_2106_01261

/-! ### Private Arithmetic & Primitive-Root Helpers -/

section Helpers

private lemma four_mul_dvd_of_dvd_div_four {n d : ℕ} (h4 : 4 ∣ n) (hd : d ∣ n / 4) :
    4 * d ∣ n := by
  obtain ⟨k, hk⟩ := hd
  exact ⟨k, by calc n = 4 * (n / 4) := (Nat.mul_div_cancel' h4).symm
    _ = 4 * (d * k) := by rw [hk]
    _ = 4 * d * k := by ring⟩

private lemma dvd_div_four_iff {n d : ℕ} (h4 : 4 ∣ n) : d ∣ n / 4 ↔ 4 * d ∣ n := by
  refine ⟨four_mul_dvd_of_dvd_div_four h4, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    (by calc 4 * (n / 4) = n := Nat.mul_div_cancel' h4
      _ = 4 * (d * k) := by rw [hk]; ring)

private lemma self_mem_gSetMod_one {n d : ℕ} (hn : 0 < n) (h4d : 4 * d ∣ n) :
    d ∈ gSetMod n d 1 := by
  obtain ⟨g, hg⟩ := h4d
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hg; omega
  have hg0 : 0 < g := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hg; omega
  have hdltn : d < n := by
    have := Nat.le_mul_of_pos_right (4 * d) hg0; omega
  exact mem_gSetMod.mpr ⟨hd0, hdltn, Nat.gcd_eq_left ⟨4 * g, by rw [hg]; ring⟩,
    by rw [Nat.div_self hd0]⟩

private lemma natCast_mem_gSetZMod {n d : ℕ} [NeZero n] (hd : d ∣ n) (hd_lt : d < n) :
    (d : ZMod n) ∈ gSetZMod n d := by
  rw [mem_gSetZMod, ZMod.val_natCast_of_lt hd_lt]
  exact mem_gSet.mpr ⟨Nat.pos_of_dvd_of_pos hd (by omega), hd_lt, Nat.gcd_eq_left hd⟩

private lemma natCast_mem_gSetModZMod_one {n d : ℕ} [NeZero n] (h4d : 4 * d ∣ n) :
    (d : ZMod n) ∈ gSetModZMod n d 1 := by
  have hm := self_mem_gSetMod_one (NeZero.pos n) h4d
  rwa [mem_gSetModZMod, ZMod.val_natCast_of_lt (mem_gSetMod.mp hm).2.1]

private lemma neg_natCast_mem_gSetModZMod_three {n d : ℕ} [NeZero n] (h4d : 4 * d ∣ n) :
    -(d : ZMod n) ∈ gSetModZMod n d 3 :=
  (neg_mem_gSetModZMod_three_iff h4d).mpr (natCast_mem_gSetModZMod_one h4d)

private lemma neg_mem_gSetZMod {n d : ℕ} [NeZero n] {x : ZMod n} (hx : x ∈ gSetZMod n d) :
    -x ∈ gSetZMod n d :=
  (isSymmZMod_iff _).mp isSymmZMod_gSetZMod x hx

private lemma zero_notMem_biUnion_gSetZMod {n : ℕ} [NeZero n] (D : Finset ℕ) :
    (0 : ZMod n) ∉ D.biUnion (fun d ↦ gSetZMod n d) := by
  simp only [Finset.mem_biUnion, not_exists, not_and]
  exact fun _ _ ↦ zero_notMem_gSetZMod

private lemma isSymmZMod_biUnion_gSetZMod {n : ℕ} [NeZero n] (D : Finset ℕ) :
    IsSymmZMod (D.biUnion (fun d ↦ gSetZMod n d)) := by
  rw [isSymmZMod_iff]
  intro a ha
  rcases Finset.mem_biUnion.mp ha with ⟨d, hd, had⟩
  exact Finset.mem_biUnion.mpr ⟨d, hd, neg_mem_gSetZMod had⟩

private lemma sub_mem_gSet {n d r : ℕ} (hr : r ∈ gSet n d) : n - r ∈ gSet n d := by
  obtain ⟨hr0, hrn, hgcd⟩ := mem_gSet.mp hr
  have hgcd' : Nat.gcd (n - r) n = d := by
    calc Nat.gcd (n - r) n
        = Nat.gcd (n - r) (r + (n - r)) := by rw [Nat.add_sub_of_le hrn.le]
      _ = Nat.gcd (n - r) r := Nat.gcd_add_self_right (n - r) r
      _ = Nat.gcd r (n - r) := Nat.gcd_comm _ _
      _ = Nat.gcd r (n - r + r) := (Nat.gcd_add_self_right r (n - r)).symm
      _ = Nat.gcd r n := by rw [Nat.sub_add_cancel hrn.le]
      _ = d := hgcd
  exact mem_gSet.mpr ⟨Nat.sub_pos_of_lt hrn, Nat.sub_lt (by omega) hr0, hgcd'⟩

private lemma primRoot_pow_mul_sub {n a b : ℕ} (hn : 0 < n) (ha : a ≤ n) :
    primRoot n ^ ((n - a) * b) = (primRoot n ^ (a * b))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add, ← add_mul, Nat.sub_add_cancel ha, pow_mul, primRoot_pow_self hn, one_pow]

private lemma primRoot_pow_mul_val_neg {n : ℕ} (hn : 0 < n) (j : ℕ) (k : ZMod n) :
    primRoot n ^ (j * (-k).val) = (primRoot n ^ (j * k.val))⁻¹ := by
  have : NeZero n := ⟨hn.ne'⟩
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_add, ← mul_add, primRoot_pow_eq_one_iff hn]
  have h0 : (((-k).val + k.val : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_add_cancel]
  exact dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff _ n).mp h0) j

private lemma primRoot_pow_self_pow {n r : ℕ} (hn : 0 < n) : (primRoot n ^ r) ^ n = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, primRoot_pow_self hn, one_pow]

private lemma val_neg_natCast_of_pos_lt {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hkn : k < n) :
    (-((k : ℕ) : ZMod n)).val = n - k := by
  have h1 : (((n - k : ℕ) : ZMod n)) = -((k : ℕ) : ZMod n) := by
    rw [Nat.cast_sub hkn.le, ZMod.natCast_self, zero_sub]
  rw [← h1, ZMod.val_natCast_of_lt (Nat.sub_lt (NeZero.pos n) hk0)]

end Helpers

/-! ### 1. Section 3 Corollaries (`iocg6` and `iocg7`) -/

section SufficientCorollaries

/-- A union of mod-4 gcd-fiber symbol sets `S d ∈ {G_n^1(d), G_n^3(d)}` never contains `0`. -/
theorem zero_notMem_biUnion_gSetMod {n : ℕ} [NeZero n] {D : Finset ℕ}
    (S : ℕ → Finset (ZMod n))
    (hS : ∀ d ∈ D, S d = gSetModZMod n d 1 ∨ S d = gSetModZMod n d 3) :
    (0 : ZMod n) ∉ D.biUnion S := by
  simp only [Finset.mem_biUnion, not_exists, not_and]
  intro d hd
  rcases hS d hd with h | h <;> rw [h] <;> exact zero_notMem_gSetModZMod

/-- For `4 ∣ n` and `D ⊆ (n / 4).divisors`, any choice `S d ∈ {G_n^1(d), G_n^3(d)}` yields a
skew-symmetric symbol set `D.biUnion S`. -/
theorem isSkewSymmZMod_biUnion_gSetMod {n : ℕ} [NeZero n] (h4 : 4 ∣ n)
    {D : Finset ℕ} (hD : D ⊆ (n / 4).divisors) (S : ℕ → Finset (ZMod n))
    (hS : ∀ d ∈ D, S d = gSetModZMod n d 1 ∨ S d = gSetModZMod n d 3) :
    IsSkewSymmZMod (D.biUnion S) := by
  rw [isSkewSymmZMod_iff]
  intro a ha hneg
  rcases Finset.mem_biUnion.mp ha with ⟨d₁, hd₁, ha₁⟩
  rcases Finset.mem_biUnion.mp hneg with ⟨d₂, hd₂, ha₂⟩
  have hsub : ∀ d ∈ D, S d ⊆ gSetZMod n d := fun d hd ↦ by
    rcases hS d hd with h | h <;> rw [h] <;> exact gSetModZMod_subset_gSetZMod
  have hd_eq : d₁ = d₂ := by
    by_contra hne
    exact Finset.disjoint_left.mp (disjoint_gSetZMod hne)
      (neg_mem_gSetZMod (hsub d₁ hd₁ ha₁)) (hsub d₂ hd₂ ha₂)
  subst hd_eq
  have h4d : 4 * d₁ ∣ n := four_mul_dvd_of_dvd_div_four h4 (Nat.dvd_of_mem_divisors (hD hd₁))
  rcases hS d₁ hd₁ with h1 | h3
  · rw [h1] at ha₁ ha₂
    exact (isSkewSymmZMod_iff _).mp (isSkewSymmZMod_gSetModZMod_one h4d) a ha₁ ha₂
  · rw [h3] at ha₁ ha₂
    exact (isSkewSymmZMod_iff _).mp (isSkewSymmZMod_gSetModZMod_three h4d) a ha₁ ha₂

private lemma orientedCirculantEig_gSetModZMod_one {n d : ℕ} [NeZero n] (h4d : 4 * d ∣ n)
    (j : ℕ) :
    orientedCirculantEig n (gSetModZMod n d 1) j =
      (∑ q ∈ gSetMod n d 1, Complex.I * (primRoot n ^ j) ^ q) -
        (∑ q ∈ gSetMod n d 3, Complex.I * (primRoot n ^ j) ^ q) := by
  have hn : 0 < n := NeZero.pos n
  rw [orientedCirculantEig_def, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, Finset.mul_sum]
  have hsum_img : ∀ r,
      ∑ k ∈ gSetModZMod n d r, Complex.I * primRoot n ^ (j * k.val) =
        ∑ q ∈ gSetMod n d r, Complex.I * (primRoot n ^ j) ^ q := fun r ↦ by
    rw [gSetModZMod_def, Finset.sum_image]
    · exact Finset.sum_congr rfl fun q hq ↦ by
        rw [ZMod.val_natCast_of_lt (mem_gSetMod.mp hq).2.1, pow_mul]
    · intro a ha b hb hab
      have hval := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt (mem_gSetMod.mp ha).2.1,
        ZMod.val_natCast_of_lt (mem_gSetMod.mp hb).2.1] at hval
  congr 1
  · exact hsum_img 1
  · rw [← hsum_img 3]
    refine Finset.sum_bij (fun k _ ↦ -k)
      (fun k hk ↦ (neg_mem_gSetModZMod_three_iff h4d).mpr hk)
      (fun _ _ _ _ h ↦ neg_injective h)
      (fun k hk ↦ ⟨-k, (neg_mem_gSetModZMod_one_iff h4d).mpr hk, neg_neg k⟩)
      (fun k _ ↦ by rw [primRoot_pow_mul_val_neg hn j k])

private lemma orientedCirculantEig_gSetModZMod_three {n d : ℕ} [NeZero n] (h4d : 4 * d ∣ n)
    (j : ℕ) :
    orientedCirculantEig n (gSetModZMod n d 3) j =
      -orientedCirculantEig n (gSetModZMod n d 1) j := by
  have hn : 0 < n := NeZero.pos n
  rw [orientedCirculantEig_def, orientedCirculantEig_def, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ -k)
    (fun k hk ↦ (neg_mem_gSetModZMod_one_iff h4d).mpr hk)
    (fun _ _ _ _ h ↦ neg_injective h)
    (fun k hk ↦ ⟨-k, (neg_mem_gSetModZMod_three_iff h4d).mpr hk, neg_neg k⟩)
    (fun k _ ↦ by rw [primRoot_pow_mul_val_neg hn j k, inv_inv, neg_sub])

/-- Sufficient integrality condition for oriented circulant graphs: for `4 ∣ n`,
`D ⊆ (n / 4).divisors`, and `S d ∈ {G_n^1(d), G_n^3(d)}`, the oriented circulant graph
`\mathrm{Circ}(\mathbb{Z}_n, \bigcup_{d \in D} S(d))` is Hermitian integral. -/
theorem isHermitianIntegral_orientedCirculant_of_biUnion_gSetMod {n : ℕ} [NeZero n]
    (h4 : 4 ∣ n) {D : Finset ℕ} (hD : D ⊆ (n / 4).divisors)
    (S : ℕ → Finset (ZMod n))
    (hS : ∀ d ∈ D, S d = gSetModZMod n d 1 ∨ S d = gSetModZMod n d 3) :
    IsHermitianIntegral (mixedCirculantGraph n (D.biUnion S)) := by
  rw [isHermitianIntegral_orientedCirculantGraph_iff (isSkewSymmZMod_biUnion_gSetMod h4 hD S hS)]
  intro j
  have hpw : (D : Set ℕ).PairwiseDisjoint S := fun d₁ hd₁ d₂ hd₂ hne ↦ by
    have h1 : S d₁ ⊆ gSetZMod n d₁ := by
      rcases hS d₁ hd₁ with h | h <;> rw [h] <;> exact gSetModZMod_subset_gSetZMod
    have h2 : S d₂ ⊆ gSetZMod n d₂ := by
      rcases hS d₂ hd₂ with h | h <;> rw [h] <;> exact gSetModZMod_subset_gSetZMod
    exact (disjoint_gSetZMod hne).mono h1 h2
  have hmem : orientedCirculantEig n (D.biUnion S) j.val ∈ (Int.castRingHom ℂ).range := by
    rw [orientedCirculantEig_def, Finset.sum_biUnion hpw, Finset.mul_sum]
    refine Subring.sum_mem _ fun d hd ↦ ?_
    rw [← orientedCirculantEig_def]
    have hd_dvd : d ∣ n / 4 := Nat.dvd_of_mem_divisors (hD hd)
    have h4d : 4 * d ∣ n := four_mul_dvd_of_dvd_div_four h4 hd_dvd
    have h1_int := I_mul_sum_gSetMod_one_sub_three_mem_range_intCast (NeZero.pos n) h4 hd_dvd
      (primRoot_pow_self_pow (r := j.val) (NeZero.pos n))
    rcases hS d hd with h1 | h3
    · rw [h1, orientedCirculantEig_gSetModZMod_one h4d j.val]; exact h1_int
    · rw [h3, orientedCirculantEig_gSetModZMod_three h4d j.val,
        orientedCirculantEig_gSetModZMod_one h4d j.val]
      exact Subring.neg_mem _ h1_int
  obtain ⟨m, hm⟩ := hmem
  exact ⟨m, hm.symm⟩

/-- Sufficient integrality condition for mixed circulant graphs: for `4 ∣ n`, if the symmetric
part of `C` is a union of `G_n(d)` (`d ∈ D₁ ⊆ n.divisors`) and the skew-symmetric part is a
disjoint-divisor union of `S d ∈ {G_n^1(d), G_n^3(d)}` (`d ∈ D₂ ⊆ (n / 4).divisors`), then
`\mathrm{Circ}(\mathbb{Z}_n, C)` is Hermitian integral. -/
theorem isHermitianIntegral_mixedCirculant_of_biUnion {n : ℕ} [NeZero n] (h4 : 4 ∣ n)
    {C : Finset (ZMod n)} {D₁ D₂ : Finset ℕ} (hD₁ : D₁ ⊆ n.divisors)
    (hD₂ : D₂ ⊆ (n / 4).divisors) (hdisj : Disjoint D₁ D₂)
    (S : ℕ → Finset (ZMod n))
    (hS : ∀ d ∈ D₂, S d = gSetModZMod n d 1 ∨ S d = gSetModZMod n d 3)
    (hSymm : symmPart C = D₁.biUnion (fun d ↦ gSetZMod n d))
    (hSkew : skewPart C = D₂.biUnion S) :
    IsHermitianIntegral (mixedCirculantGraph n C) := by
  have hdisj_sets : Disjoint (D₁.biUnion (fun d ↦ gSetZMod n d)) (D₂.biUnion S) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_biUnion.mp hx₁ with ⟨d₁, hd₁, hx₁'⟩
    rcases Finset.mem_biUnion.mp hx₂ with ⟨d₂, hd₂, hx₂'⟩
    have hne : d₁ ≠ d₂ := fun heq ↦ Finset.disjoint_left.mp hdisj hd₁ (heq ▸ hd₂)
    have hx₂_g : x ∈ gSetZMod n d₂ := by
      rcases hS d₂ hd₂ with h | h <;> exact gSetModZMod_subset_gSetZMod (h ▸ hx₂')
    exact Finset.disjoint_left.mp (disjoint_gSetZMod hne) hx₁' hx₂_g
  have hC_eq : C = D₁.biUnion (fun d ↦ gSetZMod n d) ∪ D₂.biUnion S := by
    rw [← symmPart_union_skewPart C, hSymm, hSkew]
  rw [hC_eq, isHermitianIntegral_mixedCirculant_iff_parts,
    symmPart_union_of_symm_skew (isSymmZMod_biUnion_gSetZMod D₁)
      (isSkewSymmZMod_biUnion_gSetMod h4 hD₂ S hS) hdisj_sets,
    skewPart_union_of_symm_skew (isSymmZMod_biUnion_gSetZMod D₁)
      (isSkewSymmZMod_biUnion_gSetMod h4 hD₂ S hS) hdisj_sets]
  exact ⟨(isHermitianIntegral_simpleCirculant_iff (zero_notMem_biUnion_gSetZMod D₁)
      (isSymmZMod_biUnion_gSetZMod D₁)).mpr ⟨D₁, hD₁, rfl⟩,
    isHermitianIntegral_orientedCirculant_of_biUnion_gSetMod h4 hD₂ S hS⟩

end SufficientCorollaries

/-! ### 2. Subspace Characterization (`uVec`, `eMat`, `uSubspace`, `uSpan`, `iocg11`, `iocg12`) -/

section SubspaceCharacterization

/-- The signed mod-4 indicator vector `u(d) ∈ ℚ^{n - 1}`, whose `k`-th coordinate (indexing
`1 ≤ k + 1 < n`) is `1` on `G_n^1(d)`, `-1` on `G_n^3(d)`, and `0` elsewhere. -/
def uVec (n d : ℕ) : Fin (n - 1) → ℚ :=
  fun k ↦ if k.val + 1 ∈ gSetMod n d 1 then 1
    else if k.val + 1 ∈ gSetMod n d 3 then -1 else 0

theorem uVec_def (n d : ℕ) :
    uVec n d = fun k ↦ if k.val + 1 ∈ gSetMod n d 1 then 1
      else if k.val + 1 ∈ gSetMod n d 3 then -1 else 0 := by
  unfold uVec; rfl

@[simp, grind =]
theorem uVec_apply (n d : ℕ) (k : Fin (n - 1)) :
    uVec n d k = if k.val + 1 ∈ gSetMod n d 1 then 1
      else if k.val + 1 ∈ gSetMod n d 3 then -1 else 0 := by
  rw [uVec_def]

private lemma uVec_eq_zero_of_ne_gcd {n d : ℕ} {k : Fin (n - 1)}
    (hne : d ≠ Nat.gcd (k.val + 1) n) : uVec n d k = 0 := by
  have h1 : k.val + 1 ∉ gSetMod n d 1 := fun hm ↦ hne (mem_gSetMod.mp hm).2.2.1.symm
  have h3 : k.val + 1 ∉ gSetMod n d 3 := fun hm ↦ hne (mem_gSetMod.mp hm).2.2.1.symm
  simp only [uVec_apply, h1, h3, ↓reduceIte]

/-- The `(n - 1) × (n - 1)` complex matrix `E` with entries `e_{st} = i w_n^{(s + 1)(t + 1)}`. -/
noncomputable def eMat (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ :=
  Matrix.of fun s t ↦ Complex.I * primRoot n ^ ((s.val + 1) * (t.val + 1))

theorem eMat_def (n : ℕ) :
    eMat n = Matrix.of fun s t ↦ Complex.I * primRoot n ^ ((s.val + 1) * (t.val + 1)) := by
  unfold eMat; rfl

@[simp, grind =]
theorem eMat_apply (n : ℕ) (s t : Fin (n - 1)) :
    eMat n s t = Complex.I * primRoot n ^ ((s.val + 1) * (t.val + 1)) := by
  rw [eMat_def]; rfl

/-- For `0 < n`, the matrix `eMat n` is invertible (`IsUnit (eMat n).det`). -/
theorem isUnit_det_eMat {n : ℕ} (hn : 0 < n) : IsUnit (eMat n).det := by
  let v : Fin (n - 1) → ℂ := fun s ↦ primRoot n ^ (s.val + 1)
  have hfac : eMat n = Matrix.diagonal (fun s ↦ Complex.I * v s) * Matrix.vandermonde v := by
    ext s t
    simp only [eMat_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vandermonde_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, v]
    rw [mul_assoc, ← pow_succ', ← pow_mul]
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal]
  refine IsUnit.mul ?_ ?_
  · rw [isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun s _ ↦ mul_ne_zero Complex.I_ne_zero (pow_ne_zero _ (primRoot_ne_zero n))
  · rw [isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
    intro s₁ s₂ h
    have heq := (isPrimitiveRoot_primRoot hn.ne').pow_inj (by omega) (by omega) h
    exact Fin.ext (by omega)

/-- For `0 < n`, multiplication by `eMat n` is injective on `Fin (n - 1) → ℂ`. -/
theorem eMat_mulVec_injective {n : ℕ} (hn : 0 < n) :
    Function.Injective (eMat n).mulVec := by
  intro x y hxy
  have h := congrArg (eMat n)⁻¹.mulVec hxy
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_eMat hn)] using h

/-- The `ℚ`-subspace `\mathbb{U} = {u ∈ ℚ^{n-1} : E u ∈ ℚ^{n-1}}` of vectors mapped into
`ℚ^{n-1}` by `eMat n`. -/
def uSubspace (n : ℕ) : Submodule ℚ (Fin (n - 1) → ℚ) where
  carrier := { u | ∀ s : Fin (n - 1),
    (eMat n).mulVec (fun t ↦ (u t : ℂ)) s ∈ (algebraMap ℚ ℂ).range }
  add_mem' {x y} hx hy s := by
    have hadd : (fun t : Fin (n - 1) ↦ ((x + y) t : ℂ)) =
        (fun t ↦ (x t : ℂ)) + (fun t ↦ (y t : ℂ)) := by ext t; simp
    rw [hadd, Matrix.mulVec_add, Pi.add_apply]
    exact (algebraMap ℚ ℂ).range.add_mem (hx s) (hy s)
  zero_mem' s := by
    have hzero : (fun t : Fin (n - 1) ↦ ((0 : Fin (n - 1) → ℚ) t : ℂ)) = 0 := by ext t; simp
    rw [hzero, Matrix.mulVec_zero, Pi.zero_apply]
    exact (algebraMap ℚ ℂ).range.zero_mem
  smul_mem' c {x} hx s := by
    have hsmul : (fun t : Fin (n - 1) ↦ ((c • x) t : ℂ)) =
        (c : ℂ) • (fun t ↦ (x t : ℂ)) := by ext t; simp
    rw [hsmul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    exact (algebraMap ℚ ℂ).range.mul_mem ⟨c, rfl⟩ (hx s)

@[simp, grind =]
theorem mem_uSubspace_iff {n : ℕ} {u : Fin (n - 1) → ℚ} :
    u ∈ uSubspace n ↔
      ∀ s : Fin (n - 1), (eMat n).mulVec (fun t ↦ (u t : ℂ)) s ∈ (algebraMap ℚ ℂ).range :=
  Iff.rfl

/-- The `ℚ`-linear span of `{uVec n d : d ∣ n / 4}` inside `Fin (n - 1) → ℚ`. -/
def uSpan (n : ℕ) : Submodule ℚ (Fin (n - 1) → ℚ) :=
  Submodule.span ℚ (uVec n '' ((n / 4).divisors : Set ℕ))

theorem uSpan_def (n : ℕ) :
    uSpan n = Submodule.span ℚ (uVec n '' ((n / 4).divisors : Set ℕ)) := by
  unfold uSpan; rfl

private lemma eMat_mulVec_uVec {n d : ℕ} (s : Fin (n - 1)) :
    (eMat n).mulVec (fun t ↦ (uVec n d t : ℂ)) s =
      (∑ q ∈ gSetMod n d 1, Complex.I * (primRoot n ^ (s.val + 1)) ^ q) -
        (∑ q ∈ gSetMod n d 3, Complex.I * (primRoot n ^ (s.val + 1)) ^ q) := by
  have hterm : ∀ t : Fin (n - 1),
      eMat n s t * (uVec n d t : ℂ) =
        (if t.val + 1 ∈ gSetMod n d 1 then Complex.I * (primRoot n ^ (s.val + 1)) ^ (t.val + 1)
          else 0) -
        (if t.val + 1 ∈ gSetMod n d 3 then Complex.I * (primRoot n ^ (s.val + 1)) ^ (t.val + 1)
          else 0) := by
    intro t
    rw [eMat_apply, uVec_apply, pow_mul]
    by_cases h1 : t.val + 1 ∈ gSetMod n d 1
    · have h3 := Finset.disjoint_left.mp (disjoint_gSetMod_one_three n d) h1
      simp [h1, h3]
    · by_cases h3 : t.val + 1 ∈ gSetMod n d 3 <;> simp [h1, h3]
  have hsum_mod : ∀ r,
      ∑ t : Fin (n - 1),
        (if t.val + 1 ∈ gSetMod n d r then Complex.I * (primRoot n ^ (s.val + 1)) ^ (t.val + 1)
          else 0) =
      ∑ q ∈ gSetMod n d r, Complex.I * (primRoot n ^ (s.val + 1)) ^ q := fun r ↦ by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ ↦ t.val + 1)
      (fun _ ht ↦ (Finset.mem_filter.mp ht).2)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨hq0, hqn, _, _⟩ := mem_gSetMod.mp hq
    refine ⟨⟨q - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Nat.sub_add_cancel hq0⟩
    simpa [Nat.sub_add_cancel hq0] using hq
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t, Finset.sum_sub_distrib, hsum_mod 1, hsum_mod 3]

/-- For `0 < n` with `4 ∣ n`, every spanning vector `uVec n d` (`d ∣ n / 4`) lies in
`uSubspace n`, so `uSpan n ≤ uSubspace n`. -/
theorem uSpan_le_uSubspace {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) : uSpan n ≤ uSubspace n := by
  rw [uSpan_def, Submodule.span_le]
  rintro _ ⟨d, hd, rfl⟩
  rw [SetLike.mem_coe, mem_uSubspace_iff]
  intro s
  rw [eMat_mulVec_uVec s]
  obtain ⟨m, hm⟩ := I_mul_sum_gSetMod_one_sub_three_mem_range_intCast hn h4
    (Nat.dvd_of_mem_divisors hd) (primRoot_pow_self_pow hn)
  exact ⟨(m : ℚ), by simpa using hm⟩

/-- The `ℚ`-linear map `u ↦ E u` from `uSubspace n` to `Fin (n - 1) → ℚ`. -/
noncomputable def eMapU (n : ℕ) : uSubspace n →ₗ[ℚ] (Fin (n - 1) → ℚ) where
  toFun u s := (u.2 s).choose
  map_add' u₁ u₂ := by
    ext s
    apply Rat.cast_injective (α := ℂ)
    have h1 : (((u₁.2 s).choose : ℚ) : ℂ) = (eMat n).mulVec (fun t ↦ (u₁.1 t : ℂ)) s :=
      (u₁.2 s).choose_spec
    have h2 : (((u₂.2 s).choose : ℚ) : ℂ) = (eMat n).mulVec (fun t ↦ (u₂.1 t : ℂ)) s :=
      (u₂.2 s).choose_spec
    have h12 : ((((u₁ + u₂).2 s).choose : ℚ) : ℂ) =
        (eMat n).mulVec (fun t ↦ ((u₁.1 + u₂.1) t : ℂ)) s := ((u₁ + u₂).2 s).choose_spec
    have hadd : (fun t : Fin (n - 1) ↦ ((u₁.1 + u₂.1) t : ℂ)) =
        (fun t ↦ (u₁.1 t : ℂ)) + (fun t ↦ (u₂.1 t : ℂ)) := by ext t; simp
    rw [hadd, Matrix.mulVec_add, Pi.add_apply, ← h1, ← h2] at h12
    simpa [Rat.cast_add] using h12
  map_smul' c u := by
    ext s
    apply Rat.cast_injective (α := ℂ)
    have h1 : (((u.2 s).choose : ℚ) : ℂ) = (eMat n).mulVec (fun t ↦ (u.1 t : ℂ)) s :=
      (u.2 s).choose_spec
    have hc : ((((c • u).2 s).choose : ℚ) : ℂ) =
        (eMat n).mulVec (fun t ↦ ((c • u.1) t : ℂ)) s := ((c • u).2 s).choose_spec
    have hsmul : (fun t : Fin (n - 1) ↦ ((c • u.1) t : ℂ)) =
        (c : ℂ) • (fun t ↦ (u.1 t : ℂ)) := by ext t; simp
    rw [hsmul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ← h1] at hc
    simpa [Rat.cast_mul] using hc

/-- Casting `eMapU n u s` to `ℂ` recovers the `s`-th coordinate of `eMat n *ᵥ u`. -/
theorem eMapU_apply_cast {n : ℕ} (u : uSubspace n) (s : Fin (n - 1)) :
    (eMapU n u s : ℂ) = (eMat n).mulVec (fun t ↦ (u.1 t : ℂ)) s :=
  (u.2 s).choose_spec

/-- For `0 < n`, `eMapU n` is injective. -/
theorem eMapU_injective {n : ℕ} (hn : 0 < n) : Function.Injective (eMapU n) := by
  intro u₁ u₂ h
  have hmul : (eMat n).mulVec (fun t ↦ (u₁.1 t : ℂ)) =
      (eMat n).mulVec (fun t ↦ (u₂.1 t : ℂ)) := by
    ext s
    rw [← eMapU_apply_cast u₁ s, ← eMapU_apply_cast u₂ s, congrFun h s]
  ext t
  exact Rat.cast_injective (congrFun (eMat_mulVec_injective hn hmul) t)

private lemma eMapU_antisymm {n : ℕ} (hn : 0 < n) (u : uSubspace n) (s : Fin (n - 1)) :
    eMapU n u ⟨n - 2 - s.val, by omega⟩ = -eMapU n u s := by
  apply Rat.cast_injective (α := ℂ)
  rw [Rat.cast_neg, eMapU_apply_cast, eMapU_apply_cast]
  have hconj : starRingEnd ℂ ((eMat n).mulVec (fun t ↦ (u.1 t : ℂ)) s) =
      (eMat n).mulVec (fun t ↦ (u.1 t : ℂ)) s := by
    rw [← eMapU_apply_cast u s, map_ratCast]
  rw [← hconj]
  simp only [Matrix.mulVec, dotProduct, eMat_apply, map_sum, map_mul, Complex.conj_I,
    conj_primRoot_pow, map_ratCast, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [show n - 2 - s.val + 1 = n - (s.val + 1) by omega,
    primRoot_pow_mul_sub hn (by omega : s.val + 1 ≤ n)]
  ring

private noncomputable def eMapUPoly {n : ℕ} (u : uSubspace n) (c : ℚ) : gaussianRat[X] :=
  let iQ : gaussianRat := ⟨Complex.I, I_mem_gaussianRat⟩
  (∑ t : Fin (n - 1), Polynomial.C (iQ * (u.1 t : gaussianRat)) * Polynomial.X ^ (t.val + 1)) -
    Polynomial.C (c : gaussianRat)

private lemma aeval_eMapUPoly {n : ℕ} (u : uSubspace n) (c : ℚ) (s : Fin (n - 1)) :
    Polynomial.aeval (primRoot n ^ (s.val + 1)) (eMapUPoly u c) =
      (eMapU n u s : ℂ) - (c : ℂ) := by
  simp only [eMapUPoly, map_sub, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
    IntermediateField.algebraMap_apply, map_ratCast, eMapU_apply_cast, Matrix.mulVec, dotProduct,
    eMat_apply]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← pow_mul]
  ring

private lemma eMapU_const_on_gSetMod_one {n d : ℕ} (h4d : 4 * d ∣ n) (u : uSubspace n)
    {s t : Fin (n - 1)} (hs : s.val + 1 ∈ gSetMod n d 1) (ht : t.val + 1 ∈ gSetMod n d 1) :
    eMapU n u s = eMapU n u t := by
  have hps : Polynomial.aeval (primRoot n ^ (s.val + 1)) (eMapUPoly u (eMapU n u s)) = 0 := by
    rw [aeval_eMapUPoly, sub_self]
  have hpt := aeval_eq_zero_of_mem_gSetMod_one h4d hs ht hps
  rw [aeval_eMapUPoly, sub_eq_zero] at hpt
  exact (Rat.cast_injective hpt).symm

private lemma eMapU_eq_zero_of_not_four_mul_dvd {n d : ℕ} (hn : 0 < n) (hd : d ∣ n)
    (hd_lt : d < n) (hnot4 : ¬ 4 * d ∣ n) (u : uSubspace n) {r : Fin (n - 1)}
    (hr : r.val + 1 ∈ gSet n d) :
    eMapU n u r = 0 := by
  let r' : Fin (n - 1) := ⟨n - 2 - r.val, by omega⟩
  have hr' : r'.val + 1 ∈ gSet n d := by
    rw [show r'.val + 1 = n - (r.val + 1) by dsimp [r']; omega]
    exact sub_mem_gSet hr
  have hpr : Polynomial.aeval (primRoot n ^ (r.val + 1)) (eMapUPoly u (eMapU n u r)) = 0 := by
    rw [aeval_eMapUPoly, sub_self]
  have hpr' := aeval_eq_zero_of_mem_gSet_not_four_dvd hd hd_lt hnot4 hr hr' hpr
  rw [aeval_eMapUPoly, sub_eq_zero] at hpr'
  have heq : eMapU n u r' = eMapU n u r := Rat.cast_injective hpr'
  have hanti : eMapU n u r' = -eMapU n u r := eMapU_antisymm hn u r
  linarith

/-- For `0 < n` with `4 ∣ n`, the image `E(\mathbb{U})` lies inside
`\mathrm{span}_{\mathbb{Q}}\{u(d) : d \mid n / 4\}`. -/
theorem range_eMapU_le_uSpan {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    LinearMap.range (eMapU n) ≤ uSpan n := by
  have : NeZero n := ⟨hn.ne'⟩
  rintro _ ⟨u, rfl⟩
  let coeff : ℕ → ℚ := fun d ↦
    if hd : 0 < d ∧ d < n then eMapU n u ⟨d - 1, by omega⟩ else 0
  have hdecomp : eMapU n u = ∑ d ∈ (n / 4).divisors, coeff d • uVec n d := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    set d₀ := Nat.gcd (k.val + 1) n
    have hk_gSet : k.val + 1 ∈ gSet n d₀ := mem_gSet.mpr ⟨by omega, by omega, rfl⟩
    have hd₀_dvd : d₀ ∣ n := Nat.gcd_dvd_right (k.val + 1) n
    have hd₀_pos : 0 < d₀ := Nat.pos_of_dvd_of_pos hd₀_dvd hn
    have hd₀_lt : d₀ < n := lt_of_le_of_lt (Nat.gcd_le_left n (by omega)) (by omega)
    by_cases h4d₀ : 4 * d₀ ∣ n
    · have hd₀_mem : d₀ ∈ (n / 4).divisors :=
        Nat.mem_divisors.mpr ⟨(dvd_div_four_iff h4).mpr h4d₀, by omega⟩
      rw [Finset.sum_eq_single d₀ (fun d _ hne ↦ by rw [uVec_eq_zero_of_ne_gcd hne, mul_zero])
        (fun hnot ↦ absurd hd₀_mem hnot)]
      have hcoeff : coeff d₀ = eMapU n u ⟨d₀ - 1, by omega⟩ := by
        simp [coeff, hd₀_pos, hd₀_lt]
      rw [hcoeff]
      have hd₀_self : (⟨d₀ - 1, by omega⟩ : Fin (n - 1)).val + 1 ∈ gSetMod n d₀ 1 := by
        simpa [Nat.sub_add_cancel hd₀_pos] using self_mem_gSetMod_one hn h4d₀
      obtain ⟨g, hg⟩ := h4d₀
      have hg0 : 0 < g := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hg; omega
      have hk13 : k.val + 1 ∈ gSetMod n d₀ 1 ∪ gSetMod n d₀ 3 := by
        rwa [← gSet_eq_gSetMod_one_union_three hg hd₀_pos hg0]
      rcases Finset.mem_union.mp hk13 with hk1 | hk3
      · simp only [uVec_apply, hk1, ↓reduceIte, mul_one]
        exact eMapU_const_on_gSetMod_one ⟨g, hg⟩ u hk1 hd₀_self
      · have hnot1 := Finset.disjoint_right.mp (disjoint_gSetMod_one_three n d₀) hk3
        simp only [uVec_apply, hnot1, hk3, ↓reduceIte, mul_neg_one]
        let k' : Fin (n - 1) := ⟨n - 2 - k.val, by omega⟩
        have hk'1 : k'.val + 1 ∈ gSetMod n d₀ 1 := by
          have hk3z : ((k.val + 1 : ℕ) : ZMod n) ∈ gSetModZMod n d₀ 3 := by
            rwa [mem_gSetModZMod, ZMod.val_natCast_of_lt (by omega : k.val + 1 < n)]
          have hneg1 := (neg_mem_gSetModZMod_one_iff ⟨g, hg⟩).mpr hk3z
          rw [mem_gSetModZMod,
            val_neg_natCast_of_pos_lt (by omega : 0 < k.val + 1) (by omega : k.val + 1 < n)]
            at hneg1
          rwa [show k'.val + 1 = n - (k.val + 1) by dsimp [k']; omega]
        have hconst := eMapU_const_on_gSetMod_one ⟨g, hg⟩ u hk'1 hd₀_self
        have hanti := eMapU_antisymm hn u k
        linarith
    · rw [Finset.sum_eq_zero fun d hd ↦ by
        have hne : d ≠ Nat.gcd (k.val + 1) n := fun heq ↦ by
          subst d
          exact h4d₀ (four_mul_dvd_of_dvd_div_four h4 (Nat.dvd_of_mem_divisors hd))
        rw [uVec_eq_zero_of_ne_gcd hne, mul_zero]]
      exact eMapU_eq_zero_of_not_four_mul_dvd hn hd₀_dvd hd₀_lt h4d₀ u hk_gSet
  rw [hdecomp]
  refine Submodule.sum_mem _ fun d hd ↦ Submodule.smul_mem _ _ ?_
  rw [uSpan_def]
  exact Submodule.subset_span ⟨d, hd, rfl⟩

/-- For `0 < n` with `4 ∣ n`, the rational-spectrum subspace `\mathbb{U}` coincides with
`\mathrm{span}_{\mathbb{Q}}\{u(d) : d \mid n / 4\}`. -/
theorem uSubspace_eq_uSpan {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) : uSubspace n = uSpan n := by
  have hle := uSpan_le_uSubspace hn h4
  have hfin : Module.finrank ℚ (uSpan n) = Module.finrank ℚ (uSubspace n) :=
    le_antisymm (Submodule.finrank_mono hle) <|
      calc Module.finrank ℚ (uSubspace n)
          = Module.finrank ℚ (LinearMap.range (eMapU n)) :=
            (LinearMap.finrank_range_of_inj (eMapU_injective hn)).symm
        _ ≤ Module.finrank ℚ (uSpan n) :=
            Submodule.finrank_mono (range_eMapU_le_uSpan hn h4)
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm

end SubspaceCharacterization

/-! ### 3. Main Characterization Theorems (`iocg13` and `iocg14`) -/

section MainCharacterizations

private def skewIndicator (n : ℕ) (C : Finset (ZMod n)) : Fin (n - 1) → ℚ :=
  fun k ↦ if ((k.val + 1 : ℕ) : ZMod n) ∈ C then 1
    else if -((k.val + 1 : ℕ) : ZMod n) ∈ C then -1 else 0

private lemma skewIndicator_of_mem {n : ℕ} {C : Finset (ZMod n)} {k : Fin (n - 1)}
    (h : ((k.val + 1 : ℕ) : ZMod n) ∈ C) : skewIndicator n C k = 1 := by
  simp only [skewIndicator, h, ↓reduceIte]

private lemma skewIndicator_of_not_mem_pos {n : ℕ} {C : Finset (ZMod n)} {k : Fin (n - 1)}
    (h1 : ((k.val + 1 : ℕ) : ZMod n) ∉ C) (h2 : -((k.val + 1 : ℕ) : ZMod n) ∈ C) :
    skewIndicator n C k = -1 := by
  simp only [skewIndicator, h1, h2, ↓reduceIte]

private lemma skewIndicator_of_not_mem_both {n : ℕ} {C : Finset (ZMod n)} {k : Fin (n - 1)}
    (h1 : ((k.val + 1 : ℕ) : ZMod n) ∉ C) (h2 : -((k.val + 1 : ℕ) : ZMod n) ∉ C) :
    skewIndicator n C k = 0 := by
  simp only [skewIndicator, h1, h2, ↓reduceIte]

private lemma eMat_mulVec_skewIndicator {n : ℕ} [NeZero n] {C : Finset (ZMod n)}
    (h0 : (0 : ZMod n) ∉ C) (hC : IsSkewSymmZMod C) (s : Fin (n - 1)) :
    (eMat n).mulVec (fun t ↦ (skewIndicator n C t : ℂ)) s =
      orientedCirculantEig n C (s.val + 1) := by
  have hn : 0 < n := NeZero.pos n
  have hterm : ∀ t : Fin (n - 1),
      eMat n s t * (skewIndicator n C t : ℂ) =
        (if ((t.val + 1 : ℕ) : ZMod n) ∈ C then
          Complex.I * primRoot n ^ ((s.val + 1) * (t.val + 1)) else 0) -
        (if -((t.val + 1 : ℕ) : ZMod n) ∈ C then
          Complex.I * primRoot n ^ ((s.val + 1) * (t.val + 1)) else 0) := by
    intro t
    rw [eMat_apply]
    by_cases h1 : ((t.val + 1 : ℕ) : ZMod n) ∈ C
    · have h2 := (isSkewSymmZMod_iff C).mp hC _ h1
      rw [skewIndicator_of_mem h1]
      simp only [h1, h2, ↓reduceIte, Rat.cast_one, mul_one, sub_zero]
    · by_cases h2 : -((t.val + 1 : ℕ) : ZMod n) ∈ C
      · rw [skewIndicator_of_not_mem_pos h1 h2]
        simp only [h1, h2, ↓reduceIte, Rat.cast_neg, Rat.cast_one, mul_neg, mul_one, zero_sub]
      · rw [skewIndicator_of_not_mem_both h1 h2]
        simp only [h1, h2, ↓reduceIte, Rat.cast_zero, mul_zero, sub_self]
  have hsum_pos :
      ∑ t : Fin (n - 1),
        (if ((t.val + 1 : ℕ) : ZMod n) ∈ C then
          Complex.I * primRoot n ^ ((s.val + 1) * (t.val + 1)) else 0) =
      ∑ k ∈ C, Complex.I * primRoot n ^ ((s.val + 1) * k.val) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ ↦ ((t.val + 1 : ℕ) : ZMod n))
      (fun _ ht ↦ (Finset.mem_filter.mp ht).2)
      (fun t₁ _ t₂ _ hab ↦ by
        have hv := congrArg ZMod.val hab
        rw [ZMod.val_natCast_of_lt (by omega : t₁.val + 1 < n),
          ZMod.val_natCast_of_lt (by omega : t₂.val + 1 < n)] at hv
        exact Fin.ext (by omega))
      (fun k hk ↦ ?_)
      (fun t _ ↦ by rw [ZMod.val_natCast_of_lt (by omega : t.val + 1 < n)])
    have hk_pos : 0 < k.val :=
      Nat.pos_of_ne_zero fun h ↦ h0 (((ZMod.val_eq_zero k).mp h) ▸ hk)
    have hk_lt : k.val < n := ZMod.val_lt k
    refine ⟨⟨k.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa [Nat.sub_add_cancel hk_pos] using hk
    · simp [Nat.sub_add_cancel hk_pos]
  have hsum_neg :
      ∑ t : Fin (n - 1),
        (if -((t.val + 1 : ℕ) : ZMod n) ∈ C then
          Complex.I * primRoot n ^ ((s.val + 1) * (t.val + 1)) else 0) =
      ∑ k ∈ C, Complex.I * (primRoot n ^ ((s.val + 1) * k.val))⁻¹ := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun t _ ↦ -((t.val + 1 : ℕ) : ZMod n))
      (fun _ ht ↦ (Finset.mem_filter.mp ht).2)
      (fun t₁ _ t₂ _ hab ↦ by
        have hv := congrArg ZMod.val (neg_injective hab)
        rw [ZMod.val_natCast_of_lt (by omega : t₁.val + 1 < n),
          ZMod.val_natCast_of_lt (by omega : t₂.val + 1 < n)] at hv
        exact Fin.ext (by omega))
      (fun k hk ↦ ?_) (fun t _ ↦ ?_)
    · have hk_pos : 0 < (-k).val :=
        Nat.pos_of_ne_zero fun h ↦ h0 ((neg_eq_zero.mp ((ZMod.val_eq_zero (-k)).mp h)) ▸ hk)
      have hk_lt : (-k).val < n := ZMod.val_lt (-k)
      refine ⟨⟨(-k).val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · simpa [Nat.sub_add_cancel hk_pos] using hk
      · simp [Nat.sub_add_cancel hk_pos]
    · have hinv := primRoot_pow_mul_val_neg hn (s.val + 1) ((t.val + 1 : ℕ) : ZMod n)
      rw [ZMod.val_natCast_of_lt (by omega : t.val + 1 < n)] at hinv
      rw [hinv, inv_inv]
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t, Finset.sum_sub_distrib, hsum_pos, hsum_neg,
    orientedCirculantEig_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ (mul_sub _ _ _).symm

private lemma exists_coeffs_of_mem_uSpan {n : ℕ} {v : Fin (n - 1) → ℚ} (hv : v ∈ uSpan n) :
    ∃ c : ℕ → ℚ, v = ∑ d ∈ (n / 4).divisors, c d • uVec n d := by
  rw [uSpan_def] at hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨d, hd, rfl⟩
    refine ⟨fun d' ↦ if d' = d then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single d (fun d' _ hne ↦ by simp [hne]) (fun hnot ↦ absurd hd hnot)]
    simp
  · exact ⟨0, by simp⟩
  · rintro x y _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    refine ⟨c₁ + c₂, ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Pi.add_apply, add_smul]
  · rintro a x _ ⟨c, rfl⟩
    refine ⟨a • c, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_smul]

/-- Characterization of integral oriented circulant graphs when `4 ∤ n`: a loopless oriented
circulant graph `\mathrm{Circ}(\mathbb{Z}_n, C)` is Hermitian integral if and only if `C = ∅`. -/
theorem isHermitianIntegral_orientedCirculant_iff_not_four_dvd {n : ℕ} [NeZero n]
    (h4 : ¬ 4 ∣ n) {C : Finset (ZMod n)} (h0 : (0 : ZMod n) ∉ C) (hC : IsSkewSymmZMod C) :
    IsHermitianIntegral (mixedCirculantGraph n C) ↔ C = ∅ := by
  rw [isHermitianIntegral_orientedCirculantGraph_iff hC]
  refine ⟨fun hint ↦ ?_, by rintro rfl j; exact ⟨0, by simp⟩⟩
  have hn : 0 < n := NeZero.pos n
  have heig_zero : ∀ s : Fin (n - 1), orientedCirculantEig n C (s.val + 1) = 0 := by
    intro s
    obtain ⟨m, hm⟩ := hint ⟨s.val + 1, by omega⟩
    set d := Nat.gcd (s.val + 1) n
    have hd_dvd : d ∣ n := Nat.gcd_dvd_right (s.val + 1) n
    have hd_lt : d < n := lt_of_le_of_lt (Nat.gcd_le_left n (by omega)) (by omega)
    have hnot4d : ¬ 4 * d ∣ n := fun ⟨g, hg⟩ ↦ h4 ⟨d * g, by rw [hg]; ring⟩
    have hs_mem : s.val + 1 ∈ gSet n d := mem_gSet.mpr ⟨by omega, by omega, rfl⟩
    let iQ : gaussianRat := ⟨Complex.I, I_mem_gaussianRat⟩
    let P : gaussianRat[X] :=
      Polynomial.C iQ *
        (∑ k ∈ C, (Polynomial.X ^ k.val - Polynomial.X ^ (n - k.val))) -
        Polynomial.C (m : gaussianRat)
    have haeval : ∀ r : ℕ,
        Polynomial.aeval (primRoot n ^ r) P = orientedCirculantEig n C r - (m : ℂ) := by
      intro r
      simp only [P, map_sub, map_mul, map_sum, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        IntermediateField.algebraMap_apply, map_intCast, orientedCirculantEig_def]
      congr 2
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← pow_mul, ← pow_mul, mul_comm r (n - k.val),
        primRoot_pow_mul_sub hn (ZMod.val_lt k).le, mul_comm k.val r]
    have hPns := aeval_eq_zero_of_mem_gSet_not_four_dvd hd_dvd hd_lt hnot4d hs_mem
      (sub_mem_gSet hs_mem) (by rw [haeval, hm, sub_self])
    rw [haeval, sub_eq_zero, ← hm, orientedCirculantEig_sub C (by omega : s.val + 1 ≤ n)] at hPns
    have h2 : (2 : ℂ) * orientedCirculantEig n C (s.val + 1) = 0 := by linear_combination -hPns
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hmul0 : (eMat n).mulVec (fun t ↦ (skewIndicator n C t : ℂ)) = (eMat n).mulVec 0 := by
    ext s
    rw [eMat_mulVec_skewIndicator h0 hC s, heig_zero s, Matrix.mulVec_zero, Pi.zero_apply]
  have hind0 := eMat_mulVec_injective hn hmul0
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ h0 (((ZMod.val_eq_zero x).mp h) ▸ hx)
  have hx_lt : x.val < n := ZMod.val_lt x
  let t : Fin (n - 1) := ⟨x.val - 1, by omega⟩
  have ht0 : skewIndicator n C t = 0 := by simpa using congrFun hind0 t
  have ht1 : skewIndicator n C t = 1 :=
    skewIndicator_of_mem (by simpa [t, Nat.sub_add_cancel hx_pos] using hx)
  linarith

/-- Characterization of integral oriented circulant graphs when `4 ∣ n`: a loopless oriented
circulant graph `\mathrm{Circ}(\mathbb{Z}_n, C)` is Hermitian integral if and only if `C` is a
union of mod-4 gcd fibers `S d ∈ {G_n^1(d), G_n^3(d)}` over some `D ⊆ (n / 4).divisors`. -/
theorem isHermitianIntegral_orientedCirculant_iff_four_dvd {n : ℕ} [NeZero n]
    (h4 : 4 ∣ n) {C : Finset (ZMod n)} (h0 : (0 : ZMod n) ∉ C) (hC : IsSkewSymmZMod C) :
    IsHermitianIntegral (mixedCirculantGraph n C) ↔
      ∃ D ⊆ (n / 4).divisors, ∃ S : ℕ → Finset (ZMod n),
        (∀ d ∈ D, S d = gSetModZMod n d 1 ∨ S d = gSetModZMod n d 3) ∧ C = D.biUnion S := by
  have hn : 0 < n := NeZero.pos n
  refine ⟨fun hint ↦ ?_, fun ⟨D, hD, S, hS, hCeq⟩ ↦
    hCeq ▸ isHermitianIntegral_orientedCirculant_of_biUnion_gSetMod h4 hD S hS⟩
  rw [isHermitianIntegral_orientedCirculantGraph_iff hC] at hint
  have hu_mem : skewIndicator n C ∈ uSubspace n := by
    rw [mem_uSubspace_iff]
    intro s
    rw [eMat_mulVec_skewIndicator h0 hC s]
    obtain ⟨m, hm⟩ := hint ⟨s.val + 1, by omega⟩
    exact ⟨(m : ℚ), by simpa using hm.symm⟩
  rw [uSubspace_eq_uSpan hn h4] at hu_mem
  obtain ⟨c, hc⟩ := exists_coeffs_of_mem_uSpan hu_mem
  have heval : ∀ k : Fin (n - 1),
      skewIndicator n C k = ∑ d ∈ (n / 4).divisors, c d * uVec n d k := fun k ↦ by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc k
  have hc_val : ∀ d ∈ (n / 4).divisors, c d = 0 ∨ c d = 1 ∨ c d = -1 := by
    intro d hd
    have hself := self_mem_gSetMod_one hn
      (four_mul_dvd_of_dvd_div_four h4 (Nat.dvd_of_mem_divisors hd))
    obtain ⟨hd0, hd_lt, hdgcd, _⟩ := mem_gSetMod.mp hself
    let k : Fin (n - 1) := ⟨d - 1, by omega⟩
    have hk_eq : k.val + 1 = d := Nat.sub_add_cancel hd0
    have hsum : ∑ d' ∈ (n / 4).divisors, c d' * uVec n d' k = c d := by
      rw [Finset.sum_eq_single d (fun d' _ hne ↦ by
          rw [uVec_eq_zero_of_ne_gcd (by rw [hk_eq, hdgcd]; exact hne), mul_zero])
        (fun hnot ↦ absurd hd hnot)]
      simp only [uVec_apply, hk_eq, hself, ↓reduceIte, mul_one]
    have hcd : c d = skewIndicator n C k := hsum.symm.trans (heval k).symm
    rw [hcd]; dsimp [skewIndicator]; split_ifs <;> simp
  let D : Finset ℕ := (n / 4).divisors.filter (fun d ↦ c d ≠ 0)
  let S : ℕ → Finset (ZMod n) := fun d ↦
    if c d = 1 then gSetModZMod n d 1 else gSetModZMod n d 3
  refine ⟨D, Finset.filter_subset _ _, S, fun d _ ↦ by dsimp [S]; split_ifs <;> simp, ?_⟩
  ext x
  simp only [Finset.mem_biUnion, D, Finset.mem_filter]
  constructor
  · intro hx
    have hx_pos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ h0 (((ZMod.val_eq_zero x).mp h) ▸ hx)
    have hx_lt : x.val < n := ZMod.val_lt x
    let k : Fin (n - 1) := ⟨x.val - 1, by omega⟩
    have hk_eq : k.val + 1 = x.val := Nat.sub_add_cancel hx_pos
    have huk : skewIndicator n C k = 1 :=
      skewIndicator_of_mem (by simpa [hk_eq] using hx)
    set d₀ := Nat.gcd x.val n
    have hd₀_mem : d₀ ∈ (n / 4).divisors := by
      by_contra hnot
      have hsum0 : ∑ d ∈ (n / 4).divisors, c d * uVec n d k = 0 :=
        Finset.sum_eq_zero fun d hd ↦ by
          have hne : d ≠ Nat.gcd (k.val + 1) n := fun heq ↦ by
            subst d
            rw [hk_eq] at hd
            exact hnot hd
          rw [uVec_eq_zero_of_ne_gcd hne, mul_zero]
      linarith [heval k]
    have hterm : c d₀ * uVec n d₀ k = 1 := by
      have hsum : ∑ d ∈ (n / 4).divisors, c d * uVec n d k = c d₀ * uVec n d₀ k :=
        Finset.sum_eq_single d₀ (fun d _ hne ↦ by
            rw [uVec_eq_zero_of_ne_gcd (by rw [hk_eq]; exact hne), mul_zero])
          (fun hnot ↦ absurd hd₀_mem hnot)
      linarith [heval k]
    obtain ⟨g, hg⟩ := four_mul_dvd_of_dvd_div_four h4 (Nat.dvd_of_mem_divisors hd₀_mem)
    have hd₀_pos : 0 < d₀ := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_right x.val n) hn
    have hg0 : 0 < g := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hg; omega
    have hx13 : x.val ∈ gSetMod n d₀ 1 ∪ gSetMod n d₀ 3 := by
      rw [← gSet_eq_gSetMod_one_union_three hg hd₀_pos hg0]
      exact mem_gSet.mpr ⟨hx_pos, hx_lt, rfl⟩
    refine ⟨d₀, ⟨hd₀_mem, left_ne_zero_of_mul_eq_one hterm⟩, ?_⟩
    rcases Finset.mem_union.mp hx13 with hx1 | hx3
    · have hu1 : uVec n d₀ k = 1 := by simp only [uVec_apply, hk_eq, hx1, ↓reduceIte]
      rw [hu1, mul_one] at hterm
      simpa [S, hterm, mem_gSetModZMod] using hx1
    · have hnot1 := Finset.disjoint_right.mp (disjoint_gSetMod_one_three n d₀) hx3
      have hu3 : uVec n d₀ k = -1 := by simp only [uVec_apply, hk_eq, hnot1, hx3, ↓reduceIte]
      rw [hu3, mul_neg_one] at hterm
      have hne1 : c d₀ ≠ 1 := by linarith
      simpa [S, hne1, mem_gSetModZMod] using hx3
  · rintro ⟨d, ⟨hd_mem, hcd_ne⟩, hxS⟩
    have hx_gSet : x ∈ gSetZMod n d := by
      dsimp [S] at hxS; split_ifs at hxS <;> exact gSetModZMod_subset_gSetZMod hxS
    obtain ⟨hx_pos, hx_lt, hxgcd⟩ := mem_gSet.mp (mem_gSetZMod.mp hx_gSet)
    let k : Fin (n - 1) := ⟨x.val - 1, by omega⟩
    have hk_eq : k.val + 1 = x.val := Nat.sub_add_cancel hx_pos
    have hsum : ∑ d' ∈ (n / 4).divisors, c d' * uVec n d' k = c d * uVec n d k :=
      Finset.sum_eq_single d (fun d' _ hne ↦ by
          rw [uVec_eq_zero_of_ne_gcd (by rw [hk_eq, hxgcd]; exact hne), mul_zero])
        (fun hnot ↦ absurd hd_mem hnot)
    have huk1 : skewIndicator n C k = 1 := by
      rw [heval k, hsum]
      rcases hc_val d hd_mem with h0' | h1' | h3'
      · exact absurd h0' hcd_ne
      · have hx1 : x.val ∈ gSetMod n d 1 := by simpa [S, h1', mem_gSetModZMod] using hxS
        simp only [h1', uVec_apply, hk_eq, hx1, ↓reduceIte, mul_one]
      · have hne1 : c d ≠ 1 := by linarith
        have hx3 : x.val ∈ gSetMod n d 3 := by simpa [S, hne1, mem_gSetModZMod] using hxS
        have hnot1 := Finset.disjoint_right.mp (disjoint_gSetMod_one_three n d) hx3
        simp only [h3', uVec_apply, hk_eq, hnot1, hx3, ↓reduceIte]; ring
    by_contra hxC
    have hnotmem : ((k.val + 1 : ℕ) : ZMod n) ∉ C := by simpa [hk_eq] using hxC
    by_cases hneg : -((k.val + 1 : ℕ) : ZMod n) ∈ C
    · linarith [skewIndicator_of_not_mem_pos hnotmem hneg]
    · linarith [skewIndicator_of_not_mem_both hnotmem hneg]

/-- **Main characterization of integral mixed circulant graphs**: a loopless mixed circulant
graph `\mathrm{Circ}(\mathbb{Z}_n, C)` is Hermitian integral if and only if its symmetric part is
a union of `G_n(d)` over `D₁ ⊆ n.divisors` and its skew-symmetric part is empty when `4 ∤ n`, or
a disjoint-divisor union of `S d ∈ {G_n^1(d), G_n^3(d)}` over `D₂ ⊆ (n / 4).divisors` when
`4 ∣ n`. -/
theorem isHermitianIntegral_mixedCirculant_iff {n : ℕ} [NeZero n] {C : Finset (ZMod n)}
    (h0 : (0 : ZMod n) ∉ C) :
    IsHermitianIntegral (mixedCirculantGraph n C) ↔
      ∃ D₁ ⊆ n.divisors, symmPart C = D₁.biUnion (fun d ↦ gSetZMod n d) ∧
        if 4 ∣ n then
          ∃ D₂ ⊆ (n / 4).divisors, Disjoint D₁ D₂ ∧ ∃ S : ℕ → Finset (ZMod n),
            (∀ d ∈ D₂, S d = gSetModZMod n d 1 ∨ S d = gSetModZMod n d 3) ∧
            skewPart C = D₂.biUnion S
        else skewPart C = ∅ := by
  have h0_symm : (0 : ZMod n) ∉ symmPart C := fun h ↦ h0 (symmPart_subset C h)
  have h0_skew : (0 : ZMod n) ∉ skewPart C := fun h ↦ h0 (skewPart_subset C h)
  rw [isHermitianIntegral_mixedCirculant_iff_parts C,
    isHermitianIntegral_simpleCirculant_iff h0_symm (isSymmZMod_symmPart C)]
  by_cases h4 : 4 ∣ n
  · simp only [h4, ↓reduceIte]
    rw [isHermitianIntegral_orientedCirculant_iff_four_dvd h4 h0_skew (isSkewSymmZMod_skewPart C)]
    refine ⟨fun ⟨⟨D₁, hD₁, hSymm⟩, ⟨D₂, hD₂, S, hS, hSkew⟩⟩ ↦
        ⟨D₁, hD₁, hSymm, D₂, hD₂, ?_, S, hS, hSkew⟩,
      fun ⟨D₁, hD₁, hSymm, D₂, hD₂, _, S, hS, hSkew⟩ ↦
        ⟨⟨D₁, hD₁, hSymm⟩, ⟨D₂, hD₂, S, hS, hSkew⟩⟩⟩
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    have h4d : 4 * d ∣ n := four_mul_dvd_of_dvd_div_four h4 (Nat.dvd_of_mem_divisors (hD₂ hd₂))
    obtain ⟨x, hxS⟩ : (S d).Nonempty := by
      rcases hS d hd₂ with h1 | h3
      · exact ⟨(d : ZMod n), h1 ▸ natCast_mem_gSetModZMod_one h4d⟩
      · exact ⟨-(d : ZMod n), h3 ▸ neg_natCast_mem_gSetModZMod_three h4d⟩
    have hx_gSet : x ∈ gSetZMod n d := by
      rcases hS d hd₂ with h | h <;> exact gSetModZMod_subset_gSetZMod (h ▸ hxS)
    exact Finset.disjoint_left.mp (disjoint_symmPart_skewPart C)
      (hSymm ▸ Finset.mem_biUnion.mpr ⟨d, hd₁, hx_gSet⟩)
      (hSkew ▸ Finset.mem_biUnion.mpr ⟨d, hd₂, hxS⟩)
  · simp only [h4, ↓reduceIte]
    rw [isHermitianIntegral_orientedCirculant_iff_not_four_dvd h4 h0_skew
      (isSkewSymmZMod_skewPart C)]
    exact ⟨fun ⟨⟨D₁, hD₁, hSymm⟩, hSkew⟩ ↦ ⟨D₁, hD₁, hSymm, hSkew⟩,
      fun ⟨D₁, hD₁, hSymm, hSkew⟩ ↦ ⟨⟨D₁, hD₁, hSymm⟩, hSkew⟩⟩

end MainCharacterizations

/-! ### 4. Counting Corollaries (`iocgws` and $k(n)$) -/

section CountingCorollaries

/-- The upper bound `k(n)` on the number of non-isomorphic integral mixed circulant graphs on `n`
vertices (and exact count of their symbol sets on `ZMod n`). -/
def integralMixedCirculantBound (n : ℕ) : ℕ :=
  if 4 ∣ n then 2 ^ ((n / 4).divisors.card + n.divisors.card - 1)
  else 2 ^ (n.divisors.card - 1)

theorem integralMixedCirculantBound_def (n : ℕ) :
    integralMixedCirculantBound n =
      if 4 ∣ n then 2 ^ ((n / 4).divisors.card + n.divisors.card - 1)
      else 2 ^ (n.divisors.card - 1) := by
  unfold integralMixedCirculantBound; rfl

theorem integralMixedCirculantBound_of_four_dvd {n : ℕ} (h4 : 4 ∣ n) :
    integralMixedCirculantBound n = 2 ^ ((n / 4).divisors.card + n.divisors.card - 1) := by
  simp only [integralMixedCirculantBound_def, h4, ↓reduceIte]

theorem integralMixedCirculantBound_of_not_four_dvd {n : ℕ} (h4 : ¬ 4 ∣ n) :
    integralMixedCirculantBound n = 2 ^ (n.divisors.card - 1) := by
  simp only [integralMixedCirculantBound_def, h4, ↓reduceIte]

private lemma card_properDivisors_eq {n : ℕ} [NeZero n] :
    n.properDivisors.card = n.divisors.card - 1 := by
  have hcard : n.divisors.card = n.properDivisors.card + 1 := by
    rw [← Nat.cons_self_properDivisors (NeZero.ne n), Finset.card_cons]
  omega

/-- Exact count of symbol sets of integral simple circulant graphs on `ZMod n`: there are
`2 ^ (n.divisors.card - 1)` loopless symmetric symbol sets `C ⊆ ZMod n` giving an integral
circulant graph. -/
theorem card_integral_simpleCirculant_symbolSets {n : ℕ} [NeZero n]
    [DecidablePred fun C : Finset (ZMod n) ↦
      (0 : ZMod n) ∉ C ∧ IsSymmZMod C ∧ IsHermitianIntegral (mixedCirculantGraph n C)] :
    (Finset.univ.filter fun C : Finset (ZMod n) ↦
      (0 : ZMod n) ∉ C ∧ IsSymmZMod C ∧ IsHermitianIntegral (mixedCirculantGraph n C)).card =
    2 ^ (n.divisors.card - 1) := by
  rw [← card_properDivisors_eq, ← Finset.card_powerset]
  have hsub_inj : ∀ {D₁ D₂ : Finset ℕ}, D₁ ⊆ n.properDivisors →
      D₁.biUnion (fun d ↦ gSetZMod n d) = D₂.biUnion (fun d ↦ gSetZMod n d) → D₁ ⊆ D₂ := by
    intro D₁ D₂ hD₁ heq d hd₁
    obtain ⟨hd_dvd, hd_lt⟩ := Nat.mem_properDivisors.mp (hD₁ hd₁)
    have hx : (d : ZMod n) ∈ D₂.biUnion (fun d' ↦ gSetZMod n d') :=
      heq ▸ Finset.mem_biUnion.mpr ⟨d, hd₁, natCast_mem_gSetZMod hd_dvd hd_lt⟩
    rcases Finset.mem_biUnion.mp hx with ⟨d', hd', hxd'⟩
    have heq_d : d = d' := by
      by_contra hne
      exact Finset.disjoint_left.mp (disjoint_gSetZMod hne)
        (natCast_mem_gSetZMod hd_dvd hd_lt) hxd'
    exact heq_d ▸ hd'
  refine (Finset.card_bij (fun D _ ↦ D.biUnion (fun d ↦ gSetZMod n d)) ?_ ?_ ?_).symm
  · intro D hD
    have hDsub := (Finset.mem_powerset.mp hD).trans Nat.properDivisors_subset_divisors
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, zero_notMem_biUnion_gSetZMod D,
      isSymmZMod_biUnion_gSetZMod D, (isHermitianIntegral_simpleCirculant_iff
        (zero_notMem_biUnion_gSetZMod D) (isSymmZMod_biUnion_gSetZMod D)).mpr ⟨D, hDsub, rfl⟩⟩
  · intro D₁ hD₁ D₂ hD₂ heq
    exact Finset.Subset.antisymm (hsub_inj (Finset.mem_powerset.mp hD₁) heq)
      (hsub_inj (Finset.mem_powerset.mp hD₂) heq.symm)
  · intro C hC
    obtain ⟨_, h0, hsymm, hint⟩ := Finset.mem_filter.mp hC
    obtain ⟨D, hD, hCeq⟩ := (isHermitianIntegral_simpleCirculant_iff h0 hsymm).mp hint
    refine ⟨D.erase n, Finset.mem_powerset.mpr fun d hd ↦ ?_, ?_⟩
    · obtain ⟨hne, hdD⟩ := Finset.mem_erase.mp hd
      obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp (hD hdD)
      exact Nat.mem_properDivisors.mpr
        ⟨hd_dvd, lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos n) hd_dvd) hne⟩
    · rw [hCeq]
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_erase]
      refine ⟨fun ⟨d, ⟨_, hd⟩, hx⟩ ↦ ⟨d, hd, hx⟩, fun ⟨d, hd, hx⟩ ↦ ⟨d, ⟨?_, hd⟩, hx⟩⟩
      rintro rfl; simp at hx

/-- Digraph-isomorphism setoid on the subtype of loopless symmetric symbol sets giving integral
simple circulant graphs on `ZMod n`. -/
def integralSimpleCirculantIsoSetoid (n : ℕ) [NeZero n] :
    Setoid { C : Finset (ZMod n) //
      (0 : ZMod n) ∉ C ∧ IsSymmZMod C ∧ IsHermitianIntegral (mixedCirculantGraph n C) } where
  r C₁ C₂ := Nonempty ((mixedCirculantGraph n C₁.1).Iso (mixedCirculantGraph n C₂.1))
  iseqv := ⟨fun _ ↦ ⟨RelIso.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- **Wasin So's upper bound**: there are at most `2 ^ (n.divisors.card - 1)` non-isomorphic
integral simple circulant graphs on `ZMod n`. -/
theorem card_integral_simpleCirculant_isoClasses {n : ℕ} [NeZero n] :
    Nat.card (Quotient (integralSimpleCirculantIsoSetoid n)) ≤ 2 ^ (n.divisors.card - 1) := by
  classical
  have hsub :
      Nat.card { C : Finset (ZMod n) //
        (0 : ZMod n) ∉ C ∧ IsSymmZMod C ∧ IsHermitianIntegral (mixedCirculantGraph n C) } =
      2 ^ (n.divisors.card - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact card_integral_simpleCirculant_symbolSets
  exact (Nat.card_le_card_of_surjective Quotient.mk'' Quotient.exists_rep).trans hsub.le

/-- `Fintype.card` formulation of Wasin So's upper bound on isomorphism classes of integral
simple circulant graphs on `ZMod n`. -/
theorem fintype_card_integral_simpleCirculant_isoClasses {n : ℕ} [NeZero n]
    [Fintype (Quotient (integralSimpleCirculantIsoSetoid n))] :
    Fintype.card (Quotient (integralSimpleCirculantIsoSetoid n)) ≤ 2 ^ (n.divisors.card - 1) := by
  rw [← Nat.card_eq_fintype_card]
  exact card_integral_simpleCirculant_isoClasses

private def pieceA (n d : ℕ) : Bool × Bool → Finset (ZMod n)
  | (false, false) => ∅
  | (false, true) => gSetZMod n d
  | (true, false) => gSetModZMod n d 1
  | (true, true) => gSetModZMod n d 3

private def pieceB (n d : ℕ) (b : Bool) : Finset (ZMod n) :=
  if b then gSetZMod n d else ∅

private lemma pieceA_subset_gSetZMod {n d : ℕ} [NeZero n] (b : Bool × Bool) :
    pieceA n d b ⊆ gSetZMod n d := by
  rcases b with ⟨_ | _, _ | _⟩ <;> simp [pieceA, gSetModZMod_subset_gSetZMod]

private lemma pieceB_subset_gSetZMod {n d : ℕ} (b : Bool) : pieceB n d b ⊆ gSetZMod n d := by
  cases b <;> simp [pieceB]

private lemma pieceA_injective {n d : ℕ} [NeZero n] (h4d : 4 * d ∣ n) :
    Function.Injective (pieceA n d) := by
  intro ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ heq
  have hx1 : (d : ZMod n) ∈ gSetModZMod n d 1 := natCast_mem_gSetModZMod_one h4d
  have hx3 : -(d : ZMod n) ∈ gSetModZMod n d 3 := neg_natCast_mem_gSetModZMod_three h4d
  have hx1_not3 : (d : ZMod n) ∉ gSetModZMod n d 3 := fun h ↦
    (isSkewSymmZMod_iff _).mp (isSkewSymmZMod_gSetModZMod_three h4d) (-(d : ZMod n)) hx3
      (by simpa using h)
  have hx3_not1 : -(d : ZMod n) ∉ gSetModZMod n d 1 :=
    (isSkewSymmZMod_iff _).mp (isSkewSymmZMod_gSetModZMod_one h4d) (d : ZMod n) hx1
  have hx1_g : (d : ZMod n) ∈ gSetZMod n d := gSetModZMod_subset_gSetZMod hx1
  have hx3_g : -(d : ZMod n) ∈ gSetZMod n d := gSetModZMod_subset_gSetZMod hx3
  have h1 : (d : ZMod n) ∈ pieceA n d (a₁, c₁) ↔ (d : ZMod n) ∈ pieceA n d (a₂, c₂) := by
    rw [heq]
  have h3 : -(d : ZMod n) ∈ pieceA n d (a₁, c₁) ↔ -(d : ZMod n) ∈ pieceA n d (a₂, c₂) := by
    rw [heq]
  cases a₁ <;> cases c₁ <;> cases a₂ <;> cases c₂ <;>
    simp [pieceA, hx1, hx3, hx1_not3, hx3_not1, hx1_g, hx3_g] at h1 h3 ⊢

private lemma pieceB_injective {n d : ℕ} [NeZero n] (hd : d ∣ n) (hd_lt : d < n) :
    Function.Injective (pieceB n d) := by
  intro b₁ b₂ heq
  have hmem := natCast_mem_gSetZMod hd hd_lt
  have h1 : (d : ZMod n) ∈ pieceB n d b₁ ↔ (d : ZMod n) ∈ pieceB n d b₂ := by rw [heq]
  cases b₁ <;> cases b₂ <;> simp [pieceB, hmem] at h1 ⊢

private lemma mixedChoice_build_mem {n : ℕ} [NeZero n] (h4 : 4 ∣ n)
    (fg : (((n / 4).divisors : Finset ℕ) → Bool × Bool) ×
      (((n.properDivisors \ (n / 4).divisors : Finset ℕ)) → Bool)) :
    let C := (Finset.univ.biUnion fun d : ((n / 4).divisors : Finset ℕ) ↦ pieceA n d.1 (fg.1 d)) ∪
      (Finset.univ.biUnion fun d : ((n.properDivisors \ (n / 4).divisors : Finset ℕ)) ↦
        pieceB n d.1 (fg.2 d))
    (0 : ZMod n) ∉ C ∧ IsHermitianIntegral (mixedCirculantGraph n C) := by
  classical
  let A : Finset ℕ := (n / 4).divisors
  let B : Finset ℕ := n.properDivisors \ A
  let C : Finset (ZMod n) :=
    (Finset.univ.biUnion fun d : A ↦ pieceA n d.1 (fg.1 d)) ∪
      (Finset.univ.biUnion fun d : B ↦ pieceB n d.1 (fg.2 d))
  have hA_sub : A ⊆ n.properDivisors := fun d hd ↦ by
    have h4d := four_mul_dvd_of_dvd_div_four h4 (Nat.dvd_of_mem_divisors hd)
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans (dvd_mul_left d 4) h4d,
      (mem_gSetMod.mp (self_mem_gSetMod_one (NeZero.pos n) h4d)).2.1⟩
  have hdisj_AB : Disjoint A B := Finset.disjoint_sdiff
  have h0 : (0 : ZMod n) ∉ C := by
    simp only [C, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, not_or,
      not_exists]
    exact ⟨fun d h ↦ zero_notMem_gSetZMod (pieceA_subset_gSetZMod _ h),
      fun d h ↦ zero_notMem_gSetZMod (pieceB_subset_gSetZMod _ h)⟩
  let D₁ : Finset ℕ :=
    (Finset.univ.filter fun d : A ↦ fg.1 d = (false, true)).image Subtype.val ∪
      (Finset.univ.filter fun d : B ↦ fg.2 d = true).image Subtype.val
  let D₂ : Finset ℕ :=
    (Finset.univ.filter fun d : A ↦ (fg.1 d).1 = true).image Subtype.val
  let S : ℕ → Finset (ZMod n) := fun d ↦
    if h : d ∈ A then
      if (fg.1 ⟨d, h⟩).2 = false then gSetModZMod n d 1 else gSetModZMod n d 3
    else gSetModZMod n d 1
  have hD₁_sub : D₁ ⊆ n.divisors := by
    intro d hd
    simp only [D₁, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hd
    rcases hd with ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩
    · exact Nat.properDivisors_subset_divisors (hA_sub a.2)
    · exact Nat.properDivisors_subset_divisors (Finset.mem_sdiff.mp b.2).1
  have hD₂_sub : D₂ ⊆ (n / 4).divisors := by
    intro d hd
    simp only [D₂, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hd
    rcases hd with ⟨a, _, rfl⟩; exact a.2
  have hdisj_D : Disjoint D₁ D₂ := by
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    simp only [D₁, D₂, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hd₁ hd₂
    rcases hd₂ with ⟨a₂, ha₂, rfl⟩
    rcases hd₁ with ⟨a₁, ha₁, heq⟩ | ⟨b₁, _, heq⟩
    · have : a₁ = a₂ := Subtype.ext heq; subst this; simp [ha₁] at ha₂
    · exact Finset.disjoint_left.mp hdisj_AB a₂.2 (heq ▸ b₁.2)
  have hS_spec : ∀ d ∈ D₂, S d = gSetModZMod n d 1 ∨ S d = gSetModZMod n d 3 := fun d _ ↦ by
    dsimp [S]; split_ifs <;> simp
  have hC_eq : C = D₁.biUnion (fun d ↦ gSetZMod n d) ∪ D₂.biUnion S := by
    ext x
    simp only [C, D₁, D₂, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨a, hx⟩ | ⟨b, hx⟩)
      · rcases hfa : fg.1 a with ⟨b₁, b₂⟩
        rw [hfa] at hx
        cases b₁ <;> cases b₂
        · simp [pieceA] at hx
        · exact Or.inl ⟨a.1, Or.inl ⟨a, hfa, rfl⟩, hx⟩
        · exact Or.inr ⟨a.1, ⟨a, by simp [hfa], rfl⟩, by simpa [S, a.2, hfa, pieceA] using hx⟩
        · exact Or.inr ⟨a.1, ⟨a, by simp [hfa], rfl⟩, by simpa [S, a.2, hfa, pieceA] using hx⟩
      · cases hfb : fg.2 b
        · simp [pieceB, hfb] at hx
        · exact Or.inl ⟨b.1, Or.inr ⟨b, hfb, rfl⟩, by simpa [pieceB, hfb] using hx⟩
    · rintro (⟨d, ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩, hx⟩ | ⟨d, ⟨a, ha, rfl⟩, hx⟩)
      · exact Or.inl ⟨a, by simpa [ha, pieceA] using hx⟩
      · exact Or.inr ⟨b, by simpa [hb, pieceB] using hx⟩
      · rcases hfa : fg.1 a with ⟨b₁, b₂⟩
        rw [hfa] at ha; subst ha
        cases b₂
        · exact Or.inl ⟨a, by simpa [S, a.2, hfa, pieceA] using hx⟩
        · exact Or.inl ⟨a, by simpa [S, a.2, hfa, pieceA] using hx⟩
  have hdisj_sets : Disjoint (D₁.biUnion (fun d ↦ gSetZMod n d)) (D₂.biUnion S) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_biUnion.mp hx₁ with ⟨d₁, hd₁, hx₁'⟩
    rcases Finset.mem_biUnion.mp hx₂ with ⟨d₂, hd₂, hx₂'⟩
    have hne : d₁ ≠ d₂ := fun heq ↦ Finset.disjoint_left.mp hdisj_D hd₁ (heq ▸ hd₂)
    have hx₂_g : x ∈ gSetZMod n d₂ := by
      rcases hS_spec d₂ hd₂ with h | h <;> exact gSetModZMod_subset_gSetZMod (h ▸ hx₂')
    exact Finset.disjoint_left.mp (disjoint_gSetZMod hne) hx₁' hx₂_g
  have hsymm := isSymmZMod_biUnion_gSetZMod (n := n) D₁
  have hskew := isSkewSymmZMod_biUnion_gSetMod h4 hD₂_sub S hS_spec
  refine ⟨h0, isHermitianIntegral_mixedCirculant_of_biUnion h4 hD₁_sub hD₂_sub hdisj_D S hS_spec
    ?_ ?_⟩
  · change symmPart C = D₁.biUnion (fun d ↦ gSetZMod n d)
    rw [hC_eq, symmPart_union_of_symm_skew hsymm hskew hdisj_sets]
  · change skewPart C = D₂.biUnion S
    rw [hC_eq, skewPart_union_of_symm_skew hsymm hskew hdisj_sets]

/-- Exact count of symbol sets of integral mixed circulant graphs on `ZMod n`: there are
`integralMixedCirculantBound n` loopless symbol sets `C ⊆ ZMod n` giving an integral mixed
circulant graph. -/
theorem card_integral_mixedCirculant_symbolSets {n : ℕ} [NeZero n]
    [DecidablePred fun C : Finset (ZMod n) ↦
      (0 : ZMod n) ∉ C ∧ IsHermitianIntegral (mixedCirculantGraph n C)] :
    (Finset.univ.filter fun C : Finset (ZMod n) ↦
      (0 : ZMod n) ∉ C ∧ IsHermitianIntegral (mixedCirculantGraph n C)).card =
    integralMixedCirculantBound n := by
  classical
  by_cases h4 : 4 ∣ n
  · rw [integralMixedCirculantBound_of_four_dvd h4]
    let A : Finset ℕ := (n / 4).divisors
    let B : Finset ℕ := n.properDivisors \ A
    have hA_sub : A ⊆ n.properDivisors := fun d hd ↦ by
      have h4d := four_mul_dvd_of_dvd_div_four h4 (Nat.dvd_of_mem_divisors hd)
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans (dvd_mul_left d 4) h4d,
        (mem_gSetMod.mp (self_mem_gSetMod_one (NeZero.pos n) h4d)).2.1⟩
    have hdisj_AB : Disjoint A B := Finset.disjoint_sdiff
    have hAB_union : A ∪ B = n.properDivisors := Finset.union_sdiff_of_subset hA_sub
    have hcard_dom :
        Fintype.card ((A → Bool × Bool) × (B → Bool)) =
          2 ^ (A.card + n.divisors.card - 1) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_prod,
        Fintype.card_bool, Fintype.card_coe, Fintype.card_coe,
        show (2 : ℕ) * 2 = 2 ^ 2 by decide, ← pow_mul, ← pow_add,
        Finset.card_sdiff_of_subset hA_sub, card_properDivisors_eq]
      have hAle : A.card ≤ n.divisors.card - 1 := by
        rw [← card_properDivisors_eq]; exact Finset.card_le_card hA_sub
      have hpos : 1 ≤ n.divisors.card :=
        Finset.one_le_card.mpr ⟨n, Nat.mem_divisors_self n (NeZero.ne n)⟩
      congr 1; omega
    rw [← hcard_dom, ← Finset.card_univ]
    let build : (A → Bool × Bool) × (B → Bool) → Finset (ZMod n) := fun fg ↦
      (Finset.univ.biUnion fun d : A ↦ pieceA n d.1 (fg.1 d)) ∪
        (Finset.univ.biUnion fun d : B ↦ pieceB n d.1 (fg.2 d))
    have hbuild_inter_A : ∀ fg (d : A), build fg ∩ gSetZMod n d.1 = pieceA n d.1 (fg.1 d) := by
      intro fg d; ext x
      simp only [build, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      refine ⟨fun ⟨hx, hxd⟩ ↦ ?_, fun hx ↦ ⟨Or.inl ⟨d, hx⟩, pieceA_subset_gSetZMod _ hx⟩⟩
      rcases hx with ⟨d', hx'⟩ | ⟨d', hx'⟩
      · have heq : d' = d := Subtype.ext <| by
          by_contra hne
          exact Finset.disjoint_left.mp (disjoint_gSetZMod hne) (pieceA_subset_gSetZMod _ hx') hxd
        exact heq ▸ hx'
      · have hne : d'.1 ≠ d.1 := fun heq ↦ Finset.disjoint_left.mp hdisj_AB d.2 (heq ▸ d'.2)
        exact absurd hxd (Finset.disjoint_left.mp (disjoint_gSetZMod hne)
          (pieceB_subset_gSetZMod _ hx'))
    have hbuild_inter_B : ∀ fg (d : B), build fg ∩ gSetZMod n d.1 = pieceB n d.1 (fg.2 d) := by
      intro fg d; ext x
      simp only [build, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
        true_and]
      refine ⟨fun ⟨hx, hxd⟩ ↦ ?_, fun hx ↦ ⟨Or.inr ⟨d, hx⟩, pieceB_subset_gSetZMod _ hx⟩⟩
      rcases hx with ⟨d', hx'⟩ | ⟨d', hx'⟩
      · have hne : d'.1 ≠ d.1 := fun heq ↦ Finset.disjoint_left.mp hdisj_AB d'.2 (heq ▸ d.2)
        exact absurd hxd (Finset.disjoint_left.mp (disjoint_gSetZMod hne)
          (pieceA_subset_gSetZMod _ hx'))
      · have heq : d' = d := Subtype.ext <| by
          by_contra hne
          exact Finset.disjoint_left.mp (disjoint_gSetZMod hne) (pieceB_subset_gSetZMod _ hx') hxd
        exact heq ▸ hx'
    refine (Finset.card_bij (fun fg _ ↦ build fg) ?_ ?_ ?_).symm
    · intro fg _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mixedChoice_build_mem h4 fg⟩
    · intro fg₁ _ fg₂ _ heq
      ext d
      · exact congrArg Prod.fst <| pieceA_injective
          (four_mul_dvd_of_dvd_div_four h4 (Nat.dvd_of_mem_divisors d.2))
          (by rw [← hbuild_inter_A fg₁ d, ← hbuild_inter_A fg₂ d, heq])
      · exact congrArg Prod.snd <| pieceA_injective
          (four_mul_dvd_of_dvd_div_four h4 (Nat.dvd_of_mem_divisors d.2))
          (by rw [← hbuild_inter_A fg₁ d, ← hbuild_inter_A fg₂ d, heq])
      · obtain ⟨hd_dvd, hd_lt⟩ := Nat.mem_properDivisors.mp (Finset.mem_sdiff.mp d.2).1
        exact pieceB_injective hd_dvd hd_lt
          (by rw [← hbuild_inter_B fg₁ d, ← hbuild_inter_B fg₂ d, heq])
    · intro C hC
      obtain ⟨_, h0, hint⟩ := Finset.mem_filter.mp hC
      obtain ⟨D₁, hD₁, hSymm, hrest⟩ := (isHermitianIntegral_mixedCirculant_iff h0).mp hint
      simp only [h4, ↓reduceIte] at hrest
      obtain ⟨D₂, hD₂, hdisj_D, S, hS, hSkew⟩ := hrest
      let f : A → Bool × Bool := fun d ↦
        if d.1 ∈ D₁ then (false, true)
        else if d.1 ∈ D₂ then
          if S d.1 = gSetModZMod n d.1 1 then (true, false) else (true, true)
        else (false, false)
      let g : B → Bool := fun d ↦ decide (d.1 ∈ D₁)
      refine ⟨(f, g), Finset.mem_univ _, ?_⟩
      rw [← symmPart_union_skewPart C, hSymm, hSkew]
      ext x
      simp only [build, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨d, hx⟩ | ⟨d, hx⟩)
        · dsimp [f] at hx
          split_ifs at hx with hd₁ hd₂ hS1
          · exact Or.inl ⟨d.1, hd₁, hx⟩
          · exact Or.inr ⟨d.1, hd₂, hS1.symm ▸ hx⟩
          · rcases hS d.1 hd₂ with h1 | h3
            · exact absurd h1 hS1
            · exact Or.inr ⟨d.1, hd₂, h3.symm ▸ hx⟩
          · simp [pieceA] at hx
        · dsimp [g] at hx
          by_cases hd₁ : d.1 ∈ D₁
          · exact Or.inl ⟨d.1, hd₁, by simpa [pieceB, hd₁] using hx⟩
          · simp [pieceB, hd₁] at hx
      · rintro (⟨d, hd₁, hx⟩ | ⟨d, hd₂, hx⟩)
        · have hne_n : d ≠ n := by rintro rfl; simp at hx
          obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp (hD₁ hd₁)
          have hd_prop : d ∈ A ∪ B := hAB_union.symm ▸ Nat.mem_properDivisors.mpr
            ⟨hd_dvd, lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos n) hd_dvd) hne_n⟩
          rcases Finset.mem_union.mp hd_prop with hdA | hdB
          · exact Or.inl ⟨⟨d, hdA⟩, by simpa [f, hd₁, pieceA] using hx⟩
          · exact Or.inr ⟨⟨d, hdB⟩, by simpa [g, hd₁, pieceB] using hx⟩
        · have hnot1 : d ∉ D₁ := Finset.disjoint_right.mp hdisj_D hd₂
          left
          refine ⟨⟨d, hD₂ hd₂⟩, ?_⟩
          dsimp [f]
          simp only [hnot1, hd₂, ↓reduceIte]
          rcases hS d hd₂ with h1 | h3
          · simp only [h1, ↓reduceIte, pieceA]; exact h1 ▸ hx
          · by_cases h13 : S d = gSetModZMod n d 1
            · simp only [h13, ↓reduceIte, pieceA]; exact h13 ▸ hx
            · simp only [h13, ↓reduceIte, pieceA]; exact h3 ▸ hx
  · rw [integralMixedCirculantBound_of_not_four_dvd h4]
    have hfilt_eq :
        (Finset.univ.filter fun C : Finset (ZMod n) ↦
          (0 : ZMod n) ∉ C ∧ IsHermitianIntegral (mixedCirculantGraph n C)) =
        (Finset.univ.filter fun C : Finset (ZMod n) ↦
          (0 : ZMod n) ∉ C ∧ IsSymmZMod C ∧ IsHermitianIntegral (mixedCirculantGraph n C)) := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨h0, hint⟩ ↦ ⟨h0, ?_, hint⟩, fun ⟨h0, _, hint⟩ ↦ ⟨h0, hint⟩⟩
      obtain ⟨_, _, _, hSkew⟩ := (isHermitianIntegral_mixedCirculant_iff h0).mp hint
      simp only [h4, ↓reduceIte] at hSkew
      have hCeq : C = symmPart C :=
        calc C = symmPart C ∪ skewPart C := (symmPart_union_skewPart C).symm
          _ = symmPart C := by rw [hSkew, Finset.union_empty]
      exact hCeq ▸ isSymmZMod_symmPart C
    rw [hfilt_eq]
    exact card_integral_simpleCirculant_symbolSets

/-- Digraph-isomorphism setoid on the subtype of loopless symbol sets giving integral mixed
circulant graphs on `ZMod n`. -/
def integralMixedCirculantIsoSetoid (n : ℕ) [NeZero n] :
    Setoid { C : Finset (ZMod n) //
      (0 : ZMod n) ∉ C ∧ IsHermitianIntegral (mixedCirculantGraph n C) } where
  r C₁ C₂ := Nonempty ((mixedCirculantGraph n C₁.1).Iso (mixedCirculantGraph n C₂.1))
  iseqv := ⟨fun _ ↦ ⟨RelIso.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩

/-- **Upper bound on non-isomorphic integral mixed circulant graphs**: there are at most
`integralMixedCirculantBound n` non-isomorphic integral mixed circulant graphs on `ZMod n`. -/
theorem card_integral_mixedCirculant_isoClasses {n : ℕ} [NeZero n] :
    Nat.card (Quotient (integralMixedCirculantIsoSetoid n)) ≤
      integralMixedCirculantBound n := by
  classical
  have hsub :
      Nat.card { C : Finset (ZMod n) //
        (0 : ZMod n) ∉ C ∧ IsHermitianIntegral (mixedCirculantGraph n C) } =
      integralMixedCirculantBound n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact card_integral_mixedCirculant_symbolSets
  exact (Nat.card_le_card_of_surjective Quotient.mk'' Quotient.exists_rep).trans hsub.le

/-- `Fintype.card` formulation of the upper bound on isomorphism classes of integral mixed
circulant graphs on `ZMod n`. -/
theorem fintype_card_integral_mixedCirculant_isoClasses {n : ℕ} [NeZero n]
    [Fintype (Quotient (integralMixedCirculantIsoSetoid n))] :
    Fintype.card (Quotient (integralMixedCirculantIsoSetoid n)) ≤
      integralMixedCirculantBound n := by
  rw [← Nat.card_eq_fintype_card]
  exact card_integral_mixedCirculant_isoClasses

end CountingCorollaries

/-! ### 5. Concrete Intended-Domain Witnesses -/

section Witnesses

/-- Concrete non-degenerate witness on `ZMod 12`: `C = G_{12}(2) ∪ G_{12}^1(1)` is loopless,
neither symmetric nor skew-symmetric (strictly mixed), and yields a Hermitian integral mixed
circulant graph. -/
theorem exists_strictlyMixed_integral_circulant_twelve :
    ∃ C : Finset (ZMod 12),
      (0 : ZMod 12) ∉ C ∧ ¬ IsSymmZMod C ∧ ¬ IsSkewSymmZMod C ∧
        IsHermitianIntegral (mixedCirculantGraph 12 C) := by
  let C : Finset (ZMod 12) := gSetZMod 12 2 ∪ gSetModZMod 12 1 1
  have hdisj : Disjoint (gSetZMod 12 2) (gSetModZMod 12 1 1) :=
    (disjoint_gSetZMod (by decide : (2 : ℕ) ≠ 1)).mono_right gSetModZMod_subset_gSetZMod
  have hsymm2 : IsSymmZMod (gSetZMod 12 2) := isSymmZMod_gSetZMod
  have hskew1 : IsSkewSymmZMod (gSetModZMod 12 1 1) :=
    isSkewSymmZMod_gSetModZMod_one (by decide : 4 * 1 ∣ 12)
  have h0 : (0 : ZMod 12) ∉ C := by
    simp only [C, Finset.mem_union, not_or]
    exact ⟨zero_notMem_gSetZMod, zero_notMem_gSetModZMod⟩
  have hnotSymm : ¬ IsSymmZMod C := by
    rw [isSymmZMod_iff]
    intro hsymm
    have h1_mem : (1 : ZMod 12) ∈ C :=
      Finset.mem_union_right _ (natCast_mem_gSetModZMod_one (by decide : 4 * 1 ∣ 12))
    rcases Finset.mem_union.mp (hsymm (1 : ZMod 12) h1_mem) with h2 | h1
    · exact Finset.disjoint_left.mp (disjoint_gSetZMod (by decide : (2 : ℕ) ≠ 1)) h2
        (gSetModZMod_subset_gSetZMod
          (neg_natCast_mem_gSetModZMod_three (by decide : 4 * 1 ∣ 12)))
    · exact (isSkewSymmZMod_iff _).mp hskew1 (1 : ZMod 12)
        (natCast_mem_gSetModZMod_one (by decide : 4 * 1 ∣ 12)) h1
  have hnotSkew : ¬ IsSkewSymmZMod C := by
    rw [isSkewSymmZMod_iff]
    intro hskew
    have h2_mem : (2 : ZMod 12) ∈ gSetZMod 12 2 :=
      natCast_mem_gSetZMod (by decide : 2 ∣ 12) (by decide : 2 < 12)
    exact hskew (2 : ZMod 12) (Finset.mem_union_left _ h2_mem)
      (Finset.mem_union_left _ (neg_mem_gSetZMod h2_mem))
  have hint : IsHermitianIntegral (mixedCirculantGraph 12 C) := by
    have hSymm : symmPart C = ({2} : Finset ℕ).biUnion (fun d ↦ gSetZMod 12 d) := by
      rw [symmPart_union_of_symm_skew hsymm2 hskew1 hdisj, Finset.singleton_biUnion]
    have hSkew : skewPart C = ({1} : Finset ℕ).biUnion (fun d ↦ gSetModZMod 12 d 1) := by
      rw [skewPart_union_of_symm_skew hsymm2 hskew1 hdisj, Finset.singleton_biUnion]
    exact isHermitianIntegral_mixedCirculant_of_biUnion (by decide : 4 ∣ 12)
      (by intro d hd; simp only [Finset.mem_singleton] at hd; subst hd; decide)
      (by intro d hd; simp only [Finset.mem_singleton] at hd; subst hd; decide)
      (by decide : Disjoint ({2} : Finset ℕ) {1})
      (fun d ↦ gSetModZMod 12 d 1) (fun _ _ ↦ Or.inl rfl) hSymm hSkew
  exact ⟨C, h0, hnotSymm, hnotSkew, hint⟩

/-- Sharpness witness on `ZMod 3`: the directed 3-cycle `\mathrm{Circ}(\mathbb{Z}_3, \{1\})` is a
loopless oriented circulant graph that is not Hermitian integral. -/
theorem not_isHermitianIntegral_orientedCirculant_three :
    (0 : ZMod 3) ∉ ({1} : Finset (ZMod 3)) ∧
      IsSkewSymmZMod ({1} : Finset (ZMod 3)) ∧
        ¬ IsHermitianIntegral (mixedCirculantGraph 3 {1}) := by
  have h0 : (0 : ZMod 3) ∉ ({1} : Finset (ZMod 3)) := by decide
  have hskew : IsSkewSymmZMod ({1} : Finset (ZMod 3)) := by
    rw [isSkewSymmZMod_iff]
    intro a ha; simp only [Finset.mem_singleton] at ha; subst ha; decide
  refine ⟨h0, hskew, fun hint ↦ ?_⟩
  exact Finset.singleton_ne_empty (1 : ZMod 3)
    ((isHermitianIntegral_orientedCirculant_iff_not_four_dvd (by decide : ¬ 4 ∣ 3) h0 hskew).mp
      hint)

end Witnesses

end Papers.arxiv_2106_01261
