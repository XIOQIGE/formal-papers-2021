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
public import Papers.arxiv_2106_01261.Characterization
public import Papers.arxiv_2106_01261.SineSum

/-!
# Integrality of Ramanujan-Type Sine Sums and Eigenvalues of Integral Circulant Graphs

Formalization of Section 6 (characterization of integral sine sums and Ramanujan-sum spectrum
representations) of Monu Kadyan and Bikash Bhattacharjya, *Integral mixed circulant graphs*
(`arXiv:2106.01261`):

1. **Integrality characterization of `s_n^{\mathcal{C}}(q)`**: for a skew-symmetric subset
   `C` of `G_n(1)`, `s_n^{\mathcal{C}}(q) ∈ ℤ` for all `q ∈ ℕ` is impossible when `n ≥ 2` and
   `4 ∤ n`, and holds when `4 ∣ n` if and only if `C = G_n^1(1)` or `C = G_n^3(1)`. In
   particular, `s_n(q) ∈ ℤ` for all `n, q` with `0 < n` and `4 ∣ n`.
2. **Spectra of basic integral circulant and oriented circulant graphs**:
   - For a proper divisor `d ∣ n`, the simple circulant graph `\mathrm{Circ}(\mathbb{Z}_n, G_n(d))`
     has eigenvalues `\lambda_j = c_{n/d}(j)`, and its Hermitian spectrum consists of `d` copies of
     `{c_{n/d}(0), ..., c_{n/d}(n/d - 1)}` (Wasin So).
   - For `4 ∣ n` and `d ∣ n / 4`, the oriented circulant graph
     `\mathrm{Circ}(\mathbb{Z}_n, G_n^1(d))` has eigenvalues `\mu_j = -s_{n/d}(j)`, and its
     Hermitian spectrum consists of `d` copies of `{-s_{n/d}(0), ..., -s_{n/d}(n/d - 1)}`
     (while `G_n^3(d)` gives `\mu_j = +s_{n/d}(j)`).
3. **General eigenvalue decompositions**:
   - Every integral oriented circulant graph on `n ≡ 0 (mod 4)` vertices has eigenvalues
     `\mu_j = ∑_{d ∈ D} ± s_{n/d}(j)` for some `D ⊆ (n / 4).divisors`.
   - Every integral mixed circulant graph on `n` vertices has eigenvalues
     `\gamma_j = ∑_{d ∈ D₁} c_{n/d}(j) + ∑_{d ∈ D₂} ± s_{n/d}(j)` with `D₁ ⊆ n.properDivisors`,
     `D₂ ⊆ (if 4 ∣ n then (n / 4).divisors else ∅)`, and `Disjoint D₁ D₂`.

## Main declarations

- `Papers.arxiv_2106_01261.not_exists_integral_sineSum_of_not_four_dvd`
- `Papers.arxiv_2106_01261.forall_sineSum_mem_int_iff`
- `Papers.arxiv_2106_01261.orientRamanujanSum_mem_int`
- `Papers.arxiv_2106_01261.simpleCirculantEig_gSetZMod`
- `Papers.arxiv_2106_01261.hermitianSpectrum_simpleCirculant_gSetZMod`
- `Papers.arxiv_2106_01261.orientedCirculantEig_gSetModZMod_one`
- `Papers.arxiv_2106_01261.orientedCirculantEig_gSetModZMod_three`
- `Papers.arxiv_2106_01261.hermitianSpectrum_orientedCirculant_gSetModZMod_one`
- `Papers.arxiv_2106_01261.orientedCirculantEig_eq_sum_orientRamanujanSum`
- `Papers.arxiv_2106_01261.mixedCirculantEig_eq_sum_ramanujan_orientRamanujan`

## Source correspondence

- `Mixed_circulant_20May.tex` (Section 6, lines 546–614):
  - Theorem `\label{sumchara}` (lines 546–551): `not_exists_integral_sineSum_of_not_four_dvd`,
    `forall_sineSum_mem_int_iff`, and integrality consequence (line 560)
    `orientRamanujanSum_mem_int`.
  - Theorem (lines 562–566, citing Wasin So): `simpleCirculantEig_gSetZMod`,
    `hermitianSpectrum_simpleCirculant_gSetZMod`.
  - Theorem `\label{OriEigInt}` (lines 571–586): `orientedCirculantEig_gSetModZMod_one`,
    `hermitianSpectrum_orientedCirculant_gSetModZMod_one`.
  - Corollary (lines 588–598): `orientedCirculantEig_eq_sum_orientRamanujanSum`.
  - Corollary (lines 600–614): `mixedCirculantEig_eq_sum_ramanujan_orientRamanujan`.

## Formalization Notes

None for Section 6 (lines 546–614). Note that in the theorem on lines 562–566 and the corollary on
lines 600–603, divisors `d` indexing nonempty `G_n(d)` are proper divisors (`d < n`, consistent with
`G_n(n) = ∅` on line 149 and line 215, since `c_1(j) = 1 ≠ 0`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2106_01261

/-! ### 1. Integrality Characterization of `s_n^{\mathcal{C}}(q)` -/

section SineSumCharacterization

private lemma one_mem_gSetZMod_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (1 : ZMod n) ∈ gSetZMod n 1 := by
  rw [mem_gSetZMod, mem_gSet]
  have h1 : (1 : ZMod n).val = 1 := by
    simpa using ZMod.val_natCast_of_lt (n := n) (a := 1) (by omega)
  rw [h1]
  exact ⟨by omega, by omega, Nat.gcd_one_left n⟩

private lemma four_mul_dvd_of_dvd_div_four {n d : ℕ} (h4 : 4 ∣ n) (hd : d ∣ n / 4) :
    4 * d ∣ n := by
  obtain ⟨k, hk⟩ := hd
  refine ⟨k, ?_⟩
  have hmul : 4 * (n / 4) = n := Nat.mul_div_cancel' h4
  calc n = 4 * (n / 4) := hmul.symm
    _ = 4 * (d * k) := by rw [hk]
    _ = 4 * d * k := by ring

private lemma natCast_mem_gSetModZMod_one {n d : ℕ} [NeZero n] (h4d : 4 * d ∣ n) :
    (d : ZMod n) ∈ gSetModZMod n d 1 := by
  have hn : 0 < n := NeZero.pos n
  obtain ⟨g, hg⟩ := h4d
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hg; omega
  have hg0 : 0 < g := Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hg; omega
  have hd_lt : d < n := by
    have : 4 * d ≤ 4 * d * g := Nat.le_mul_of_pos_right (4 * d) hg0
    omega
  rw [mem_gSetModZMod, ZMod.val_natCast_of_lt hd_lt, mem_gSetMod]
  refine ⟨hd0, hd_lt, ?_, ?_⟩
  · exact Nat.gcd_eq_left ⟨4 * g, by rw [hg]; ring⟩
  · rw [Nat.div_self hd0]

private lemma neg_natCast_mem_gSetModZMod_three {n d : ℕ} [NeZero n] (h4d : 4 * d ∣ n) :
    -(d : ZMod n) ∈ gSetModZMod n d 3 := by
  rw [neg_mem_gSetModZMod_three_iff h4d]
  exact natCast_mem_gSetModZMod_one h4d

/-- **Theorem (`sumchara`, part (i))**: when `n ≥ 2` and `4 ∤ n`, there is no skew-symmetric subset
`C` of `G_n(1)` such that `s_n^{\mathcal{C}}(q) ∈ ℤ` for all `q : ℕ`. -/
theorem not_exists_integral_sineSum_of_not_four_dvd {n : ℕ} (hn : 2 ≤ n) (h4 : ¬ 4 ∣ n) :
    ¬ ∃ C : Finset (ZMod n),
      IsSkewSymmInUnitSet n C ∧ ∀ q : ℕ, ∃ m : ℤ, sineSum n C q = (m : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  rintro ⟨C, hC, hint⟩
  rcases (isSkewSymmInUnitSet_iff n C).mp hC with ⟨hsub, hskew, hunion⟩
  have h0 : (0 : ZMod n) ∉ C := fun h ↦ zero_notMem_gSetZMod (hsub h)
  have hGraphInt : IsHermitianIntegral (mixedCirculantGraph n C) := by
    rw [isHermitianIntegral_orientedCirculantGraph_iff hskew]
    intro j
    obtain ⟨m, hm⟩ := hint j.val
    refine ⟨-m, ?_⟩
    rw [orientedCirculantEig_eq_neg_sineSum, hm]
    push_cast
    ring
  have hEmpty : C = ∅ :=
    (isHermitianIntegral_orientedCirculant_iff_not_four_dvd h4 h0 hskew).mp hGraphInt
  rw [hEmpty, Finset.image_empty, Finset.union_empty] at hunion
  exact Finset.notMem_empty (1 : ZMod n) (hunion ▸ one_mem_gSetZMod_one hn)

/-- **Theorem (`sumchara`, part (ii))**: when `0 < n` and `4 ∣ n`, a skew-symmetric subset `C` of
`G_n(1)` satisfies `s_n^{\mathcal{C}}(q) ∈ ℤ` for all `q : ℕ` if and only if
`C = G_n^1(1)` or `C = G_n^3(1)`. -/
theorem forall_sineSum_mem_int_iff {n : ℕ} [NeZero n] (h4 : 4 ∣ n) {C : Finset (ZMod n)}
    (hC : IsSkewSymmInUnitSet n C) :
    (∀ q : ℕ, ∃ m : ℤ, sineSum n C q = (m : ℝ)) ↔
      C = gSetModZMod n 1 1 ∨ C = gSetModZMod n 1 3 := by
  have hn : 0 < n := NeZero.pos n
  have hn4 : 4 ≤ n := Nat.le_of_dvd hn h4
  rcases (isSkewSymmInUnitSet_iff n C).mp hC with ⟨hsub, hskew, hunion⟩
  have h0 : (0 : ZMod n) ∉ C := fun h ↦ zero_notMem_gSetZMod (hsub h)
  constructor
  · intro hint
    have hGraphInt : IsHermitianIntegral (mixedCirculantGraph n C) := by
      rw [isHermitianIntegral_orientedCirculantGraph_iff hskew]
      intro j
      obtain ⟨m, hm⟩ := hint j.val
      refine ⟨-m, ?_⟩
      rw [orientedCirculantEig_eq_neg_sineSum, hm]
      push_cast
      ring
    obtain ⟨D, hD, S, hS, hCeq⟩ :=
      (isHermitianIntegral_orientedCirculant_iff_four_dvd h4 h0 hskew).mp hGraphInt
    have hD_sub : D ⊆ {1} := by
      intro d hd
      have h4d : 4 * d ∣ n := four_mul_dvd_of_dvd_div_four h4 (Nat.dvd_of_mem_divisors (hD hd))
      obtain ⟨x, hxS⟩ : (S d).Nonempty := by
        rcases hS d hd with h1 | h3
        · exact ⟨(d : ZMod n), h1 ▸ natCast_mem_gSetModZMod_one h4d⟩
        · exact ⟨-(d : ZMod n), h3 ▸ neg_natCast_mem_gSetModZMod_three h4d⟩
      have hxC : x ∈ C := hCeq ▸ Finset.mem_biUnion.mpr ⟨d, hd, hxS⟩
      have hx1 : x ∈ gSetZMod n 1 := hsub hxC
      have hxd : x ∈ gSetZMod n d := by
        rcases hS d hd with h1 | h3
        · exact gSetModZMod_subset_gSetZMod (h1 ▸ hxS)
        · exact gSetModZMod_subset_gSetZMod (h3 ▸ hxS)
      have hd1 : d = 1 := by
        by_contra hne
        exact Finset.disjoint_left.mp (disjoint_gSetZMod hne) hxd hx1
      simp [hd1]
    have hD_ne : D.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.biUnion_empty] at hCeq
      rw [hCeq, Finset.image_empty, Finset.union_empty] at hunion
      exact Finset.notMem_empty (1 : ZMod n) (hunion ▸ one_mem_gSetZMod_one (by omega))
    have hD_eq : D = {1} := Finset.Subset.antisymm hD_sub (by
      intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      obtain ⟨d, hd⟩ := hD_ne
      have hd1 : d = 1 := Finset.mem_singleton.mp (hD_sub hd)
      exact hd1 ▸ hd)
    rw [hD_eq, Finset.singleton_biUnion] at hCeq
    rw [hCeq]
    exact hS 1 (hD_eq ▸ Finset.mem_singleton_self 1)
  · intro hchoice
    have h1_mem : 1 ∈ (n / 4).divisors := Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    have hGraphInt : IsHermitianIntegral (mixedCirculantGraph n C) := by
      have hCeq : C = ({1} : Finset ℕ).biUnion (fun _ ↦ C) := by simp
      rw [hCeq]
      refine isHermitianIntegral_orientedCirculant_of_biUnion_gSetMod h4
        (Finset.singleton_subset_iff.mpr h1_mem) (fun _ ↦ C) ?_
      intro d hd
      rw [Finset.mem_singleton.mp hd]
      exact hchoice
    have hEigInt := (isHermitianIntegral_orientedCirculantGraph_iff hskew).mp hGraphInt
    intro q
    obtain ⟨m, hm⟩ := hEigInt ⟨q % n, Nat.mod_lt q hn⟩
    refine ⟨-m, ?_⟩
    apply Complex.ofReal_injective
    have hmod : orientedCirculantEig n C q = (m : ℂ) := by
      rw [← orientedCirculantEig_mod n C q]
      exact hm
    rw [orientedCirculantEig_eq_neg_sineSum] at hmod
    have hC' : (sineSum n C q : ℂ) = ((-m : ℤ) : ℂ) := by
      push_cast
      linear_combination -hmod
    simpa using hC'

/-- For every `n > 0` divisible by `4` and every `q : ℕ`, the oriented Ramanujan sine sum `s_n(q)`
is an integer. -/
theorem orientRamanujanSum_mem_int {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) (q : ℕ) :
    ∃ m : ℤ, orientRamanujanSum n q = (m : ℝ) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [orientRamanujanSum_eq_sineSum]
  exact (forall_sineSum_mem_int_iff h4 (isSkewSymmInUnitSet_gSetModZMod_one h4)).mpr
    (Or.inl rfl) q

end SineSumCharacterization

/-! ### 2. Ramanujan-Sum Spectra of Basic Integral Circulant and Oriented Circulant Graphs -/

section BasicSpectra

private lemma primRoot_pow_mul_val_neg {n : ℕ} [NeZero n] (j : ℕ) (k : ZMod n) :
    primRoot n ^ (j * (-k).val) = (primRoot n ^ (j * k.val))⁻¹ := by
  have hn : 0 < n := NeZero.pos n
  by_cases hk : k = 0
  · subst hk; simp
  · have hval : (-k).val = n - k.val := by
      have h0 : ((k.val + (-k).val : ℕ) : ZMod n) = 0 := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel]
      obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ n).mp h0
      have hpos1 : 0 < k.val := Nat.pos_of_ne_zero fun h ↦ hk ((ZMod.val_eq_zero k).mp h)
      have hpos2 : 0 < (-k).val := Nat.pos_of_ne_zero fun h ↦
        hk (neg_eq_zero.mp ((ZMod.val_eq_zero (-k)).mp h))
      have hlt1 : k.val < n := ZMod.val_lt k
      have hlt2 : (-k).val < n := ZMod.val_lt (-k)
      have hm1 : m = 1 := by nlinarith
      subst hm1; omega
    rw [hval, mul_comm j (n - k.val), pow_mul, primRoot_pow_sub_eq_inv hn (ZMod.val_lt k).le,
      inv_pow, ← pow_mul, mul_comm]

private lemma multiset_map_fin_univ_eq_range {α : Type*} (n : ℕ) (f : ℕ → α) :
    (Finset.univ : Finset (Fin n)).val.map (fun j : Fin n ↦ f j.val) =
      (Finset.range n).val.map f := by
  have hrange :
      (Finset.univ : Finset (Fin n)).map ⟨Fin.val, Fin.val_injective⟩ = Finset.range n := by
    ext k
    simp only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_range]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ j.isLt, fun hk ↦ ⟨⟨k, hk⟩, rfl⟩⟩
  rw [← hrange, Finset.map_val, Multiset.map_map]
  rfl

private lemma multiset_map_range_mul_of_mod {α : Type*} {d m : ℕ} (f : ℕ → α)
    (hf : ∀ j, f (j % m) = f j) :
    (Finset.range (d * m)).val.map f = d • ((Finset.range m).val.map f) := by
  induction d with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.range ((k + 1) * m) = Finset.range (k * m) ∪
        (Finset.range m).image (fun r ↦ k * m + r) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hx
        by_cases hlt : x < k * m
        · exact Or.inl hlt
        · exact Or.inr ⟨x - k * m, by rw [Nat.add_mul, one_mul] at hx; omega, by omega⟩
      · rintro (hx | ⟨r, hr, rfl⟩)
        · rw [Nat.add_mul, one_mul]; omega
        · rw [Nat.add_mul, one_mul]; omega
    have hdisj : Disjoint (Finset.range (k * m)) ((Finset.range m).image (fun r ↦ k * m + r)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_range] at hx1
      rcases Finset.mem_image.mp hx2 with ⟨r, _, rfl⟩
      omega
    have himg : ((Finset.range m).image (fun r ↦ k * m + r)).val.map f =
        (Finset.range m).val.map f := by
      have hinj : Function.Injective (fun r : ℕ ↦ k * m + r) := add_right_injective (k * m)
      rw [Finset.image_val_of_injOn hinj.injOn, Multiset.map_map]
      refine Multiset.map_congr rfl fun r _ ↦ ?_
      change f (k * m + r) = f r
      rw [← hf (k * m + r), Nat.mul_add_mod_self_right, hf r]
    rw [hsplit, ← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val, Multiset.map_add, ih,
      himg, add_nsmul, one_nsmul]

private lemma ramanujanSum_mod {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    Nat.ramanujanSum m (j % m) = Nat.ramanujanSum m j := by
  have hC : (Nat.ramanujanSum m (j % m) : ℂ) = (Nat.ramanujanSum m j : ℂ) := by
    rw [ramanujanSum_eq_sum_primRoot hm, ramanujanSum_eq_sum_primRoot hm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact primRoot_pow_eq_of_modEq (by omega) ((Nat.mod_modEq j m).mul_left a)
  exact_mod_cast hC

/-- **Wasin So's eigenvalue formula** for basic integral circulant graphs: for a proper divisor
`d ∣ n` (`d < n`), the `j`-th eigenvalue of `\mathrm{Circ}(\mathbb{Z}_n, G_n(d))` equals the
Ramanujan sum `c_{n/d}(j)`. -/
theorem simpleCirculantEig_gSetZMod {n d : ℕ} (hd : d ∣ n) (hd_lt : d < n) (j : ℕ) :
    simpleCirculantEig n (gSetZMod n d) j = (Nat.ramanujanSum (n / d) j : ℂ) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le d) hd_lt
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hnd : 2 ≤ n / d := by
    have hmul := Nat.mul_div_cancel' hd
    rcases Nat.lt_trichotomy (n / d) 2 with hlt | heq | hgt
    · have hle : n / d ≤ 1 := Nat.lt_succ_iff.mp hlt
      have : d * (n / d) ≤ d * 1 := Nat.mul_le_mul_left d hle
      omega
    · omega
    · omega
  rw [simpleCirculantEig_def, gSetZMod_def, Finset.sum_image]
  · calc ∑ k ∈ gSet n d, primRoot n ^ (j * (k : ZMod n).val)
        = ∑ k ∈ gSet n d, primRoot n ^ (j * k) :=
          Finset.sum_congr rfl fun k hk ↦ by rw [ZMod.val_natCast_of_lt (mem_gSet.mp hk).2.1]
      _ = ∑ k ∈ (gSet (n / d) 1).image (d * ·), primRoot n ^ (j * k) := by
          rw [gSet_eq_image_mul hd hd0]
      _ = ∑ a ∈ gSet (n / d) 1, primRoot n ^ (j * (d * a)) :=
          Finset.sum_image fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd0 h
      _ = ∑ a ∈ gSet (n / d) 1, primRoot (n / d) ^ (a * j) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [show j * (d * a) = d * (a * j) by ring, pow_mul, primRoot_pow_mul_div hn hd]
      _ = (Nat.ramanujanSum (n / d) j : ℂ) := (ramanujanSum_eq_sum_primRoot hnd j).symm
  · intro a ha b hb hab
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (mem_gSet.mp ha).2.1,
      ZMod.val_natCast_of_lt (mem_gSet.mp hb).2.1] at hval

/-- **Wasin So's spectrum theorem** for basic integral circulant graphs: for a proper divisor
`d ∣ n` (`d < n`), the Hermitian spectrum of `\mathrm{Circ}(\mathbb{Z}_n, G_n(d))` equals `d`
copies of `{c_{n/d}(0), c_{n/d}(1), ..., c_{n/d}(n/d - 1)}`. -/
theorem hermitianSpectrum_simpleCirculant_gSetZMod {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (hd_lt : d < n) :
    hermitianSpectrum (mixedCirculantGraph n (gSetZMod n d)) =
      d • ((Finset.range (n / d)).val.map fun j ↦ (Nat.ramanujanSum (n / d) j : ℝ)) := by
  have hn : 0 < n := NeZero.pos n
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hnd : 2 ≤ n / d := by
    have hmul := Nat.mul_div_cancel' hd
    rcases Nat.lt_trichotomy (n / d) 2 with hlt | heq | hgt
    · have hle : n / d ≤ 1 := Nat.lt_succ_iff.mp hlt
      have : d * (n / d) ≤ d * 1 := Nat.mul_le_mul_left d hle
      omega
    · omega
    · omega
  apply Multiset.map_injective Complex.ofReal_injective
  rw [hermitianSpectrum_simpleCirculantGraph_map_ofReal isSymmZMod_gSetZMod]
  have hEq : (Finset.univ : Finset (Fin n)).val.map
        (fun j : Fin n ↦ simpleCirculantEig n (gSetZMod n d) j.val) =
      (Finset.range n).val.map (fun j ↦ (Nat.ramanujanSum (n / d) j : ℂ)) := by
    rw [← multiset_map_fin_univ_eq_range]
    exact Multiset.map_congr rfl fun j _ ↦ simpleCirculantEig_gSetZMod hd hd_lt j.val
  have hrange := multiset_map_range_mul_of_mod (d := d) (m := n / d)
    (fun j ↦ (Nat.ramanujanSum (n / d) j : ℂ))
    (fun j ↦ by rw [ramanujanSum_mod hnd j])
  rw [Nat.mul_div_cancel' hd] at hrange
  rw [hEq, hrange, Multiset.map_nsmul, Multiset.map_map]
  rfl

/-- **Theorem (`OriEigInt`, eigenvalue formula)**: for `0 < n`, `4 ∣ n`, and `d ∣ n / 4`, the
`j`-th eigenvalue of the integral oriented circulant graph `\mathrm{Circ}(\mathbb{Z}_n, G_n^1(d))`
equals `-s_{n/d}(j)`. -/
theorem orientedCirculantEig_gSetModZMod_one {n d : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (hd : d ∣ n / 4) (j : ℕ) :
    orientedCirculantEig n (gSetModZMod n d 1) j = -(orientRamanujanSum (n / d) j : ℂ) := by
  have h4d : 4 * d ∣ n := four_mul_dvd_of_dvd_div_four h4 hd
  have hdn : d ∣ n := dvd_trans (dvd_mul_left d 4) h4d
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
  rw [orientedCirculantEig_eq_neg_sineSum, ofReal_sineSum_eq_sum_primRoot,
    ofReal_orientRamanujanSum_eq_sum_primRoot]
  congr 1
  rw [gSetModZMod_def, Finset.sum_image]
  · calc ∑ k ∈ gSetMod n d 1,
            (primRoot n ^ ((k : ZMod n).val * j) - (primRoot n ^ ((k : ZMod n).val * j))⁻¹) /
              Complex.I
        = ∑ k ∈ gSetMod n d 1,
            (primRoot n ^ (k * j) - (primRoot n ^ (k * j))⁻¹) / Complex.I :=
          Finset.sum_congr rfl fun k hk ↦ by rw [ZMod.val_natCast_of_lt (mem_gSetMod.mp hk).2.1]
      _ = ∑ k ∈ (gSetMod (n / d) 1 1).image (d * ·),
            (primRoot n ^ (k * j) - (primRoot n ^ (k * j))⁻¹) / Complex.I := by
          rw [gSetMod_eq_image_mul hdn hd0]
      _ = ∑ a ∈ gSetMod (n / d) 1 1,
            (primRoot n ^ (d * a * j) - (primRoot n ^ (d * a * j))⁻¹) / Complex.I :=
          Finset.sum_image fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd0 h
      _ = ∑ a ∈ gSetMod (n / d) 1 1,
            (primRoot (n / d) ^ (a * j) - (primRoot (n / d) ^ (a * j))⁻¹) / Complex.I := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [mul_assoc, pow_mul, primRoot_pow_mul_div hn hdn]
  · intro a ha b hb hab
    have hval := congrArg ZMod.val hab
    rwa [ZMod.val_natCast_of_lt (mem_gSetMod.mp ha).2.1,
      ZMod.val_natCast_of_lt (mem_gSetMod.mp hb).2.1] at hval

/-- Companion eigenvalue formula for `G_n^3(d)`: for `0 < n`, `4 ∣ n`, and `d ∣ n / 4`, the `j`-th
eigenvalue of `\mathrm{Circ}(\mathbb{Z}_n, G_n^3(d))` equals `+s_{n/d}(j)`. -/
theorem orientedCirculantEig_gSetModZMod_three {n d : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (hd : d ∣ n / 4) (j : ℕ) :
    orientedCirculantEig n (gSetModZMod n d 3) j = (orientRamanujanSum (n / d) j : ℂ) := by
  have : NeZero n := ⟨hn.ne'⟩
  have h4d : 4 * d ∣ n := four_mul_dvd_of_dvd_div_four h4 hd
  have h3_eq : gSetModZMod n d 3 = (gSetModZMod n d 1).image Neg.neg := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · intro hx
      exact ⟨-x, (neg_mem_gSetModZMod_one_iff h4d).mpr hx, neg_neg x⟩
    · rintro ⟨y, hy, rfl⟩
      exact (neg_mem_gSetModZMod_three_iff h4d).mpr hy
  have hneg : orientedCirculantEig n (gSetModZMod n d 3) j =
      -orientedCirculantEig n (gSetModZMod n d 1) j := by
    rw [orientedCirculantEig_def, orientedCirculantEig_def, h3_eq,
      Finset.sum_image (fun _ _ _ _ h ↦ neg_injective h), ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [primRoot_pow_mul_val_neg j k, inv_inv, neg_sub]
  rw [hneg, orientedCirculantEig_gSetModZMod_one hn h4 hd j, neg_neg]

/-- **Theorem (`OriEigInt`, spectrum multiplicity)**: for `0 < n`, `4 ∣ n`, and `d ∣ n / 4`, the
Hermitian spectrum of `\mathrm{Circ}(\mathbb{Z}_n, G_n^1(d))` equals `d` copies of
`{-s_{n/d}(0), -s_{n/d}(1), ..., -s_{n/d}(n/d - 1)}`. -/
theorem hermitianSpectrum_orientedCirculant_gSetModZMod_one {n d : ℕ} [NeZero n] (h4 : 4 ∣ n)
    (hd : d ∣ n / 4) :
    hermitianSpectrum (mixedCirculantGraph n (gSetModZMod n d 1)) =
      d • ((Finset.range (n / d)).val.map fun j ↦ -orientRamanujanSum (n / d) j) := by
  have hn : 0 < n := NeZero.pos n
  have h4d : 4 * d ∣ n := four_mul_dvd_of_dvd_div_four h4 hd
  have hdn : d ∣ n := dvd_trans (dvd_mul_left d 4) h4d
  have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) (Nat.pos_of_dvd_of_pos hdn hn)
  apply Multiset.map_injective Complex.ofReal_injective
  rw [hermitianSpectrum_orientedCirculantGraph_map_ofReal (isSkewSymmZMod_gSetModZMod_one h4d)]
  have hEq : (Finset.univ : Finset (Fin n)).val.map
        (fun j : Fin n ↦ orientedCirculantEig n (gSetModZMod n d 1) j.val) =
      (Finset.range n).val.map (fun j ↦ -(orientRamanujanSum (n / d) j : ℂ)) := by
    rw [← multiset_map_fin_univ_eq_range]
    exact Multiset.map_congr rfl fun j _ ↦ orientedCirculantEig_gSetModZMod_one hn h4 hd j.val
  have hrange := multiset_map_range_mul_of_mod (d := d) (m := n / d)
    (fun j ↦ -(orientRamanujanSum (n / d) j : ℂ))
    (fun j ↦ by rw [orientRamanujanSum_eq_of_modEq hnd_pos (Nat.mod_modEq j (n / d))])
  rw [Nat.mul_div_cancel' hdn] at hrange
  rw [hEq, hrange, Multiset.map_nsmul, Multiset.map_map]
  simp [Function.comp_def]

end BasicSpectra

/-! ### 3. General Eigenvalue Decompositions for Integral Oriented and Mixed Circulants -/

section GeneralEigenvalueCorollaries

private lemma orientedCirculantEig_biUnion {n : ℕ} (D : Finset ℕ) (S : ℕ → Finset (ZMod n))
    (hdisj : (D : Set ℕ).PairwiseDisjoint S) (j : ℕ) :
    orientedCirculantEig n (D.biUnion S) j = ∑ d ∈ D, orientedCirculantEig n (S d) j := by
  simp_rw [orientedCirculantEig_def]
  rw [Finset.sum_biUnion hdisj, Finset.mul_sum]

private lemma simpleCirculantEig_biUnion {n : ℕ} (D : Finset ℕ) (S : ℕ → Finset (ZMod n))
    (hdisj : (D : Set ℕ).PairwiseDisjoint S) (j : ℕ) :
    simpleCirculantEig n (D.biUnion S) j = ∑ d ∈ D, simpleCirculantEig n (S d) j := by
  simp_rw [simpleCirculantEig_def]
  exact Finset.sum_biUnion hdisj

/-- **Corollary (oriented circulant eigenvalue decomposition)**: every loopless integral oriented
circulant graph `\mathrm{Circ}(\mathbb{Z}_n, C)` on `n ≡ 0 (mod 4)` vertices has eigenvalues
`\mu_j = ∑_{d ∈ D} ε(d) s_{n/d}(j)` with `D ⊆ (n / 4).divisors` and `ε(d) ∈ {1, -1}`. -/
theorem orientedCirculantEig_eq_sum_orientRamanujanSum {n : ℕ} [NeZero n] (h4 : 4 ∣ n)
    {C : Finset (ZMod n)} (h0 : (0 : ZMod n) ∉ C) (hC : IsSkewSymmZMod C)
    (hint : IsHermitianIntegral (mixedCirculantGraph n C)) :
    ∃ D ⊆ (n / 4).divisors, ∃ ε : ℕ → ℤ,
      (∀ d ∈ D, ε d = 1 ∨ ε d = -1) ∧
      ∀ j : ℕ, orientedCirculantEig n C j =
        ∑ d ∈ D, (ε d : ℂ) * (orientRamanujanSum (n / d) j : ℂ) := by
  classical
  have hn : 0 < n := NeZero.pos n
  obtain ⟨D, hD, S, hS, hCeq⟩ :=
    (isHermitianIntegral_orientedCirculant_iff_four_dvd h4 h0 hC).mp hint
  let ε : ℕ → ℤ := fun d ↦ if S d = gSetModZMod n d 1 then -1 else 1
  refine ⟨D, hD, ε, fun d _ ↦ by dsimp [ε]; split_ifs <;> simp, fun j ↦ ?_⟩
  have hdisj : (D : Set ℕ).PairwiseDisjoint S := by
    intro d₁ hd₁ d₂ hd₂ hne
    have hsub₁ : S d₁ ⊆ gSetZMod n d₁ := by
      rcases hS d₁ hd₁ with h | h <;> rw [h] <;> exact gSetModZMod_subset_gSetZMod
    have hsub₂ : S d₂ ⊆ gSetZMod n d₂ := by
      rcases hS d₂ hd₂ with h | h <;> rw [h] <;> exact gSetModZMod_subset_gSetZMod
    exact (disjoint_gSetZMod hne).mono hsub₁ hsub₂
  rw [hCeq, orientedCirculantEig_biUnion D S hdisj j]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_dvd : d ∣ n / 4 := Nat.dvd_of_mem_divisors (hD hd)
  by_cases h1 : S d = gSetModZMod n d 1
  · simp only [ε, h1, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_one_mul]
    exact orientedCirculantEig_gSetModZMod_one hn h4 hd_dvd j
  · have h3 : S d = gSetModZMod n d 3 := (hS d hd).resolve_left h1
    simp only [ε, h1, ↓reduceIte, Int.cast_one, one_mul]
    rw [h3]
    exact orientedCirculantEig_gSetModZMod_three hn h4 hd_dvd j

/-- **Corollary (mixed circulant eigenvalue decomposition)**: every loopless integral mixed
circulant graph `\mathrm{Circ}(\mathbb{Z}_n, C)` has eigenvalues
`\gamma_j = ∑_{d ∈ D₁} c_{n/d}(j) + ∑_{d ∈ D₂} ε(d) s_{n/d}(j)` for disjoint divisor sets
`D₁ ⊆ n.properDivisors` and `D₂ ⊆ (if 4 ∣ n then (n / 4).divisors else ∅)`, with signs
`ε(d) ∈ {1, -1}`. -/
theorem mixedCirculantEig_eq_sum_ramanujan_orientRamanujan {n : ℕ} [NeZero n]
    {C : Finset (ZMod n)} (h0 : (0 : ZMod n) ∉ C)
    (hint : IsHermitianIntegral (mixedCirculantGraph n C)) :
    ∃ D₁ ⊆ n.properDivisors, ∃ D₂ ⊆ (if 4 ∣ n then (n / 4).divisors else ∅),
      Disjoint D₁ D₂ ∧ ∃ ε : ℕ → ℤ, (∀ d ∈ D₂, ε d = 1 ∨ ε d = -1) ∧
      ∀ j : ℕ, mixedCirculantEig n C j =
        (∑ d ∈ D₁, (Nat.ramanujanSum (n / d) j : ℂ)) +
          ∑ d ∈ D₂, (ε d : ℂ) * (orientRamanujanSum (n / d) j : ℂ) := by
  classical
  have hn : 0 < n := NeZero.pos n
  obtain ⟨D₁_raw, hD₁_raw, hSymm, hRest⟩ :=
    (isHermitianIntegral_mixedCirculant_iff h0).mp hint
  let D₁ : Finset ℕ := D₁_raw.erase n
  have hD₁_sub : D₁ ⊆ n.properDivisors := by
    intro d hd
    rw [Finset.mem_erase] at hd
    have hdiv := Nat.dvd_of_mem_divisors (hD₁_raw hd.2)
    exact Nat.mem_properDivisors.mpr ⟨hdiv, lt_of_le_of_ne (Nat.le_of_dvd hn hdiv) hd.1⟩
  have hSymm' : symmPart C = D₁.biUnion (fun d ↦ gSetZMod n d) := by
    rw [hSymm]
    ext x
    simp only [Finset.mem_biUnion, D₁, Finset.mem_erase]
    constructor
    · rintro ⟨d, hd, hx⟩
      have hne : d ≠ n := fun h ↦ by subst h; simp at hx
      exact ⟨d, ⟨hne, hd⟩, hx⟩
    · rintro ⟨d, ⟨_, hd⟩, hx⟩
      exact ⟨d, hd, hx⟩
  have hdisj₁ : (D₁ : Set ℕ).PairwiseDisjoint (fun d ↦ gSetZMod n d) :=
    fun _ _ _ _ hne ↦ disjoint_gSetZMod hne
  have hSimpleEig : ∀ j : ℕ, simpleCirculantEig n (symmPart C) j =
      ∑ d ∈ D₁, (Nat.ramanujanSum (n / d) j : ℂ) := by
    intro j
    rw [hSymm', simpleCirculantEig_biUnion D₁ _ hdisj₁ j]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    obtain ⟨hd_dvd, hd_lt⟩ := Nat.mem_properDivisors.mp (hD₁_sub hd)
    exact simpleCirculantEig_gSetZMod hd_dvd hd_lt j
  by_cases h4 : 4 ∣ n
  · simp only [h4, ↓reduceIte] at hRest ⊢
    obtain ⟨D₂, hD₂, hdisj_raw, S, hS, hSkew⟩ := hRest
    have hdisj₁₂ : Disjoint D₁ D₂ := hdisj_raw.mono_left (Finset.erase_subset n D₁_raw)
    let ε : ℕ → ℤ := fun d ↦ if S d = gSetModZMod n d 1 then -1 else 1
    refine ⟨D₁, hD₁_sub, D₂, hD₂, hdisj₁₂, ε, fun d _ ↦ by dsimp [ε]; split_ifs <;> simp,
      fun j ↦ ?_⟩
    have hdisj₂ : (D₂ : Set ℕ).PairwiseDisjoint S := by
      intro d₁ hd₁ d₂ hd₂ hne
      have hsub₁ : S d₁ ⊆ gSetZMod n d₁ := by
        rcases hS d₁ hd₁ with h | h <;> rw [h] <;> exact gSetModZMod_subset_gSetZMod
      have hsub₂ : S d₂ ⊆ gSetZMod n d₂ := by
        rcases hS d₂ hd₂ with h | h <;> rw [h] <;> exact gSetModZMod_subset_gSetZMod
      exact (disjoint_gSetZMod hne).mono hsub₁ hsub₂
    rw [mixedCirculantEig_def, hSimpleEig j, hSkew, orientedCirculantEig_biUnion D₂ S hdisj₂ j]
    congr 1
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ n / 4 := Nat.dvd_of_mem_divisors (hD₂ hd)
    by_cases h1 : S d = gSetModZMod n d 1
    · simp only [ε, h1, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_one_mul]
      exact orientedCirculantEig_gSetModZMod_one hn h4 hd_dvd j
    · have h3 : S d = gSetModZMod n d 3 := (hS d hd).resolve_left h1
      simp only [ε, h1, ↓reduceIte, Int.cast_one, one_mul]
      rw [h3]
      exact orientedCirculantEig_gSetModZMod_three hn h4 hd_dvd j
  · simp only [h4, ↓reduceIte] at hRest ⊢
    refine ⟨D₁, hD₁_sub, ∅, Finset.Subset.refl _, Finset.disjoint_empty_right D₁,
      fun _ ↦ 1, fun _ h ↦ absurd h (Finset.notMem_empty _), fun j ↦ ?_⟩
    rw [mixedCirculantEig_def, hSimpleEig j, hRest, orientedCirculantEig_empty, Finset.sum_empty]

end GeneralEigenvalueCorollaries

end Papers.arxiv_2106_01261
