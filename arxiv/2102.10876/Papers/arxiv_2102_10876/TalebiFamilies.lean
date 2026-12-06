module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behnam Khosravi, Cheryl E. Praeger, "Normal
   edge-transitive Cayley graphs and Frattini-like subgroups", arXiv:2102.10876 (v1),
   https://arxiv.org/abs/2102.10876, DOI: https://doi.org/10.1016/j.jalgebra.2021.03.035.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10876.TetravalentModels
public import Mathlib.GroupTheory.SpecificGroups.KleinFour

/-!
# Automorphism Stabilizers, Overlap, and Multiplicity for Talebi's Tetravalent Families

Complete formalization of Proposition 4.3 (``) and Remark 4.4
(``) of Behnam Khosravi and Cheryl E. Praeger, *Normal edge-transitive Cayley
graphs and Frattini-like subgroups* (`arXiv:2102.10876v1`), under standard Lean axioms.

For the two four-element dihedral connection-set families on `DihedralGroup n` ($n \ge 3$):
* First family (`dihedralTalebiASet n i`): $C = \{b, ba, ba^i, ba^{1 - i}\}$ with
  `IsTalebiFamilyAWitness n i`. We determine $\mathrm{Aut}(D_{2n}; C)$ completely: it equals
  $\langle \tau_{n/2+1}, \tau_{n-1}\varphi \rangle \cong D_8$ when
  $(i = n/2 \lor i = n/2 + 1) \land 4 \mid n$, and
  $\langle \tau_{n-1}\varphi, \tau_{2i-1}\varphi^{1-i} \rangle \cong \mathbb{Z}_2 \times
  \mathbb{Z}_2$ (`IsKleinFour`) otherwise.
* Second family (`dihedralTalebiBSet n k`): $C = \{b, ba, ba^{k+1}, ba^{k^2+k+1}\}$ with
  `IsTalebiFamilyBWitness n k`. We determine $\mathrm{Aut}(D_{2n}; C)$ completely: it equals
  $\langle \tau_{n/2+1}, \tau_{n/2-1}\varphi \rangle \cong D_8$ when $k = n/2 - 1 \land 4 \mid n$,
  and $\langle \tau_k\varphi \rangle \cong \mathbb{Z}_4$ otherwise.
* Overlap and parameter multiplicity: a subset $C$ belongs to both families if and only if
  $4 \mid n$ and $C = \{b, ba, ba^{n/2}, ba^{n/2+1}\}$; the parameter $k$ in the second family is
  uniquely determined by $C$, whereas each set in the first family arises from exactly two
  parameters $\{i, n + 1 - i\}$ (allowing $2 \le i \le n / 2$).
* Infinite subfamilies, odd prime-power obstruction, odd composite example ($n = 21, i = 7$), and
  the $D_8$ complete bipartite case $K_{4, 4}$ ($n = 4$).

## Main declarations

* **Coprimality and exceptional intersection set**:
  `Papers.arxiv_2102_10876.coprime_half_add_one_of_four_dvd`,
  `Papers.arxiv_2102_10876.coprime_half_sub_one_of_four_dvd`,
  `Papers.arxiv_2102_10876.dihedralTalebiOverlapSet`,
  `Papers.arxiv_2102_10876.isTalebiFamilyAWitness_half_of_even`,
  `Papers.arxiv_2102_10876.isTalebiFamilyAWitness_half_of_four_dvd`,
  `Papers.arxiv_2102_10876.isTalebiFamilyAWitness_half_add_one_of_four_dvd`,
  `Papers.arxiv_2102_10876.isTalebiFamilyBWitness_half_sub_one_of_four_dvd`.
* **Setwise stabilizers for both families** (Proposition 4.3(a)(i)–(ii)):
  `Papers.arxiv_2102_10876.autSetStab_dihedralTalebiASet_of_four_dvd`,
  `Papers.arxiv_2102_10876.autSetStab_dihedralTalebiASet_mulEquiv_dihedralFour`,
  `Papers.arxiv_2102_10876.autSetStab_dihedralTalebiASet_of_not_four_dvd`,
  `Papers.arxiv_2102_10876.isKleinFour_autSetStab_dihedralTalebiASet`,
  `Papers.arxiv_2102_10876.autSetStab_dihedralTalebiASet_mulEquiv_kleinFour`,
  `Papers.arxiv_2102_10876.autSetStab_dihedralTalebiASet`,
  `Papers.arxiv_2102_10876.autSetStab_dihedralTalebiBSet_of_four_dvd`,
  `Papers.arxiv_2102_10876.autSetStab_dihedralTalebiBSet_mulEquiv_dihedralFour`,
  `Papers.arxiv_2102_10876.autSetStab_dihedralTalebiBSet_of_not_four_dvd`,
  `Papers.arxiv_2102_10876.autSetStab_dihedralTalebiBSet_mulEquiv_zmodFour`,
  `Papers.arxiv_2102_10876.autSetStab_dihedralTalebiBSet`.
* **Overlap and parameter multiplicity** (Proposition 4.3(b)–(c)):
  `Papers.arxiv_2102_10876.isTalebiFamilyASet_and_isTalebiFamilyBSet_iff`,
  `Papers.arxiv_2102_10876.dihedralTalebiBSet_eq_iff`,
  `Papers.arxiv_2102_10876.isTalebiFamilyAWitness_sub`,
  `Papers.arxiv_2102_10876.sub_ne_self_of_isTalebiFamilyAWitness`,
  `Papers.arxiv_2102_10876.dihedralTalebiASet_sub`,
  `Papers.arxiv_2102_10876.dihedralTalebiASet_eq_iff`,
  `Papers.arxiv_2102_10876.setOf_dihedralTalebiASet_eq`,
  `Papers.arxiv_2102_10876.natCard_setOf_dihedralTalebiASet_eq`.
* **Consequences, infinite families, obstructions, and $K_{4,4}$** (Remark 4.4(a)–(c)):
  `Papers.arxiv_2102_10876.isTalebiFamilyASet_iff_le_half`,
  `Papers.arxiv_2102_10876.infinite_isTalebiFamilyASet`,
  `Papers.arxiv_2102_10876.not_exists_isTalebiFamilyAWitness_odd_prime_pow`,
  `Papers.arxiv_2102_10876.isTalebiFamilyAWitness_twenty_one_seven`,
  `Papers.arxiv_2102_10876.isTalebiFamilyBWitness_mul_sq_add_one`,
  `Papers.arxiv_2102_10876.infinite_isTalebiFamilyBSet`,
  `Papers.arxiv_2102_10876.autSetStab_dihedralTalebiBSet_four_one`,
  `Papers.arxiv_2102_10876.cayleyGraph_dihedralTalebiBSet_four_one_iso_completeBipartite`.

## Source correspondence

Corresponds to `main.tex` (Subsection 4.1, lines 627–696):
* Proposition 4.3 (``, lines 627–683).
* Remark 4.4 (``, lines 685–696). In Remark 4.4(c) (line 692), for $n = 4$ the
  two valid `2 ≤ i ≤ n - 1` parameters of the first family yielding $C = b\langle a \rangle$ are
  $i = n / 2 = 2$ and $i = n / 2 + 1 = 3$ (matching Proposition 4.3(b)), whereas $i = 1$ gives the
  two-element set $\{b, ba\}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_10876

/-! ### 1. Arithmetic Helpers and Exceptional Overlap Set -/

private lemma unit_val_ne_zero {n : ℕ} (hn : 3 ≤ n) (u : (ZMod n)ˣ) : (u : ZMod n) ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  exact Units.ne_zero u

private lemma zmod_natCast_ne_zero {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) : (m : ZMod n) ≠ 0 := by
  intro h0
  exact absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff m n).mp h0)) (by omega)

private lemma zmod_natCast_ne_one {n m : ℕ} (hm2 : 2 ≤ m) (hmn : m < n) : (m : ZMod n) ≠ 1 := by
  intro h1
  have h0 : ((m - 1 : ℕ) : ZMod n) = 0 := by
    rw [Nat.cast_sub (by omega), h1, Nat.cast_one, sub_self]
  exact zmod_natCast_ne_zero (by omega) (by omega) h0

private lemma eq_of_dvd_of_lt_two_mul {n m : ℕ} (hm0 : 0 < m) (hmn : m < 2 * n)
    (hdvd : n ∣ m) : m = n := by
  obtain ⟨t, rfl⟩ := hdvd
  have ht0 : 0 < t := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm0
  have ht2 : t < 2 := lt_of_mul_lt_mul_left (by omega : n * t < n * 2) (Nat.zero_le n)
  have ht1 : t = 1 := by omega
  subst ht1; exact mul_one n

private lemma four_dvd_of_two_mul_of_coprime {n m c : ℕ} (hn : 2 * m = n) (hcop : Nat.Coprime c n)
    (hodd : Odd (c + m)) : 4 ∣ n := by
  by_cases hm : Even m
  · obtain ⟨s, rfl⟩ := hm; exact ⟨s, by omega⟩
  · obtain ⟨s, hs⟩ : Odd m := Nat.not_even_iff_odd.mp hm
    obtain ⟨t, ht⟩ := hodd
    exact absurd hcop (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
      ⟨t - s, by omega⟩ ⟨m, hn.symm⟩)

private lemma coprime_of_unit_eq_natCast {n m : ℕ} (hn : 1 ≤ n) {u : (ZMod n)ˣ}
    (hu : (u : ZMod n) = (m : ZMod n)) : Nat.Coprime m n := by
  have : NeZero n := ⟨by omega⟩
  have hcop_val : Nat.Coprime (u : ZMod n).val n := ZMod.val_coe_unit_coprime u
  rw [hu, ZMod.val_natCast] at hcop_val
  refine Nat.coprime_of_dvd fun p hp hpm hpn ↦ hp.not_dvd_one ?_
  have hpmod : p ∣ m % n := (Nat.dvd_mod_iff hpn).mpr hpm
  exact hcop_val.gcd_eq_one ▸ Nat.dvd_gcd hpmod hpn

/-- When $4 \mid n$, $\gcd(n / 2 + 1, n) = 1$. -/
theorem coprime_half_add_one_of_four_dvd {n : ℕ} (h4 : 4 ∣ n) : Nat.Coprime (n / 2 + 1) n := by
  obtain ⟨q, rfl⟩ := h4
  have hdiv : 4 * q / 2 = 2 * q := by omega
  rw [hdiv]
  refine Nat.coprime_of_dvd fun p hp hp1 hp2 ↦ ?_
  have hp_two : p ∣ 2 := by
    have hlin : 2 * (2 * q + 1) = 4 * q + 2 := by omega
    have hmul : p ∣ 2 * (2 * q + 1) := dvd_mul_of_dvd_right hp1 2
    rwa [hlin, Nat.dvd_add_right hp2] at hmul
  rcases (Nat.dvd_prime Nat.prime_two).mp hp_two with rfl | rfl
  · exact hp.ne_one rfl
  · omega

/-- When $3 \le n$ and $4 \mid n$, $\gcd(n / 2 - 1, n) = 1$. -/
theorem coprime_half_sub_one_of_four_dvd {n : ℕ} (hn : 3 ≤ n) (h4 : 4 ∣ n) :
    Nat.Coprime (n / 2 - 1) n := by
  obtain ⟨q, rfl⟩ := h4
  have hq : 1 ≤ q := by omega
  have hdiv : 4 * q / 2 - 1 = 2 * q - 1 := by omega
  rw [hdiv]
  refine Nat.coprime_of_dvd fun p hp hp1 hp2 ↦ ?_
  have hp_two : p ∣ 2 := by
    have hlin : 4 * q = 2 * (2 * q - 1) + 2 := by omega
    rw [hlin, Nat.dvd_add_right (dvd_mul_of_dvd_right hp1 2)] at hp2
    exact hp2
  rcases (Nat.dvd_prime Nat.prime_two).mp hp_two with rfl | rfl
  · exact hp.ne_one rfl
  · omega

/-- The four-reflection overlap set $\{b, ba, ba^{n/2}, ba^{n/2+1}\} \subseteq D_{2n}$. -/
@[expose] def dihedralTalebiOverlapSet (n : ℕ) : Set (DihedralGroup n) :=
  {DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.sr ((n / 2 : ℕ) : ZMod n),
    DihedralGroup.sr ((n / 2 + 1 : ℕ) : ZMod n)}

theorem dihedralTalebiOverlapSet_def (n : ℕ) :
    dihedralTalebiOverlapSet n =
      {DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.sr ((n / 2 : ℕ) : ZMod n),
        DihedralGroup.sr ((n / 2 + 1 : ℕ) : ZMod n)} := rfl

@[simp, grind =]
theorem mem_dihedralTalebiOverlapSet_iff {n : ℕ} {x : DihedralGroup n} :
    x ∈ dihedralTalebiOverlapSet n ↔
      x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr 1 ∨
        x = DihedralGroup.sr ((n / 2 : ℕ) : ZMod n) ∨
        x = DihedralGroup.sr ((n / 2 + 1 : ℕ) : ZMod n) := by
  simp [dihedralTalebiOverlapSet]

/-- For every even $n \ge 4$, $i = n / 2$ satisfies `IsTalebiFamilyAWitness n (n / 2)`. -/
theorem isTalebiFamilyAWitness_half_of_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    IsTalebiFamilyAWitness n (n / 2) := by
  obtain ⟨m, rfl⟩ := heven
  have hm2 : 2 ≤ m := by omega
  rw [show (m + m) / 2 = m by omega, isTalebiFamilyAWitness_iff]
  refine ⟨by omega, hm2, by omega, ?_, ?_⟩
  · refine Nat.coprime_of_dvd fun p hp hp1 hp2 ↦ hp.not_dvd_one ?_
    rwa [show m + m = (2 * m - 1) + 1 by omega, Nat.dvd_add_right hp1] at hp2
  · obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
    rw [Nat.modEq_zero_iff_dvd, show t + 2 - 1 = t + 1 by omega]
    exact ⟨t + 1, by ring⟩

/-- When $3 \le n$ and $4 \mid n$, $i = n / 2$ satisfies `IsTalebiFamilyAWitness n (n / 2)`. -/
theorem isTalebiFamilyAWitness_half_of_four_dvd {n : ℕ} (hn : 3 ≤ n) (h4 : 4 ∣ n) :
    IsTalebiFamilyAWitness n (n / 2) := by
  obtain ⟨q, rfl⟩ := h4
  exact isTalebiFamilyAWitness_half_of_even (by omega) ⟨2 * q, by omega⟩

/-- When $3 \le n$ and $4 \mid n$, $i = n / 2 + 1$ satisfies
`IsTalebiFamilyAWitness n (n / 2 + 1)`. -/
theorem isTalebiFamilyAWitness_half_add_one_of_four_dvd {n : ℕ} (hn : 3 ≤ n) (h4 : 4 ∣ n) :
    IsTalebiFamilyAWitness n (n / 2 + 1) := by
  obtain ⟨q, rfl⟩ := h4
  have hq : 1 ≤ q := by omega
  rw [show 4 * q / 2 = 2 * q by omega, isTalebiFamilyAWitness_iff]
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · rw [show 2 * (2 * q + 1) - 1 = 4 * q + 1 by omega]
    exact Nat.coprime_of_dvd fun p hp hp1 hp2 ↦ hp.not_dvd_one ((Nat.dvd_add_right hp2).mp hp1)
  · rw [Nat.modEq_zero_iff_dvd, show 2 * q + 1 - 1 = 2 * q by omega]
    exact ⟨2 * q + 1, by ring⟩

/-- When $3 \le n$ and $4 \mid n$, $k = n / 2 - 1$ satisfies
`IsTalebiFamilyBWitness n (n / 2 - 1)`. -/
theorem isTalebiFamilyBWitness_half_sub_one_of_four_dvd {n : ℕ} (hn : 3 ≤ n) (h4 : 4 ∣ n) :
    IsTalebiFamilyBWitness n (n / 2 - 1) := by
  have hcop := coprime_half_sub_one_of_four_dvd hn h4
  obtain ⟨q, rfl⟩ := h4
  have hq : 1 ≤ q := by omega
  have hdiv : 4 * q / 2 - 1 = 2 * q - 1 := by omega
  rw [isTalebiFamilyBWitness_iff]
  refine ⟨by omega, by omega, by omega, hcop, ?_⟩
  rw [hdiv, Nat.modEq_zero_iff_dvd]
  obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
  have hsub : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
  rw [hsub]
  exact ⟨2 * t ^ 2 + 2 * t + 1, by ring⟩

/-- For even $n$, `dihedralTalebiASet n (n / 2)` equals `dihedralTalebiOverlapSet n`. -/
theorem dihedralTalebiASet_half_eq_overlap {n : ℕ} (heven : Even n) :
    dihedralTalebiASet n (n / 2) = dihedralTalebiOverlapSet n := by
  have h2m : ((n / 2 : ℕ) : ZMod n) + ((n / 2 : ℕ) : ZMod n) = 0 := by
    obtain ⟨m, rfl⟩ := heven
    have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv, ← Nat.cast_add, ZMod.natCast_self]
  have h1m : 1 - ((n / 2 : ℕ) : ZMod n) = ((n / 2 + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_one]; linear_combination -h2m
  simp only [dihedralTalebiASet_def, dihedralTalebiOverlapSet_def, h1m]

/-- For even $n$, `dihedralTalebiASet n (n / 2 + 1)` equals `dihedralTalebiOverlapSet n`. -/
theorem dihedralTalebiASet_half_add_one_eq_overlap {n : ℕ} (heven : Even n) :
    dihedralTalebiASet n (n / 2 + 1) = dihedralTalebiOverlapSet n := by
  have h2m : ((n / 2 : ℕ) : ZMod n) + ((n / 2 : ℕ) : ZMod n) = 0 := by
    obtain ⟨m, rfl⟩ := heven
    have hdiv : (m + m) / 2 = m := by omega
    rw [hdiv, ← Nat.cast_add, ZMod.natCast_self]
  have h1m : 1 - ((n / 2 + 1 : ℕ) : ZMod n) = ((n / 2 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_one]; linear_combination -h2m
  ext x
  simp only [mem_dihedralTalebiASet_iff, mem_dihedralTalebiOverlapSet_iff, h1m]
  tauto

/-- When $3 \le n$ and $4 \mid n$, `dihedralTalebiBSet n (n / 2 - 1)` equals
`dihedralTalebiOverlapSet n`. -/
theorem dihedralTalebiBSet_half_sub_one_eq_overlap {n : ℕ} (hn : 3 ≤ n) (h4 : 4 ∣ n) :
    dihedralTalebiBSet n (n / 2 - 1) = dihedralTalebiOverlapSet n := by
  obtain ⟨q, rfl⟩ := h4
  have hq : 1 ≤ q := by omega
  have hdiv : 4 * q / 2 = 2 * q := by omega
  have hk1 : (4 * q / 2 - 1) + 1 = 4 * q / 2 := by omega
  have hk2 : (((4 * q / 2 - 1) ^ 2 + (4 * q / 2 - 1) + 1 : ℕ) : ZMod (4 * q)) =
      ((4 * q / 2 + 1 : ℕ) : ZMod (4 * q)) := by
    rw [hdiv]
    obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
    have hsub : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
    rw [hsub]
    have hmod : (2 * t + 1) ^ 2 + (2 * t + 1) + 1 =
        (4 * (t + 1)) * t + (2 * (t + 1) + 1) := by ring
    rw [hmod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  simp only [dihedralTalebiBSet_def, dihedralTalebiOverlapSet_def, hk1, hk2]

/-! ### 2. Exceptional $D_8$ Stabilizer on `dihedralTalebiOverlapSet` -/

private lemma cubic_zmod_of_familyBWitness {n k : ℕ} (h : IsTalebiFamilyBWitness n k) :
    1 + (k : ZMod n) + (k : ZMod n) ^ 2 + (k : ZMod n) ^ 3 = 0 := by
  have h0 : ((1 + k + k ^ 2 + k ^ 3 : ℕ) : ZMod n) = 0 :=
    (ZMod.natCast_eq_zero_iff _ n).mpr (Nat.modEq_zero_iff_dvd.mp h.2.2.2.2)
  simpa [Nat.cast_add, Nat.cast_pow] using h0

private lemma familyB_gen_spec {n k : ℕ} (h : IsTalebiFamilyBWitness n k) :
    let γ := dihedralAffAut n (ZMod.unitOfCoprime k h.2.2.2.1) 1
    γ (DihedralGroup.sr 0) = DihedralGroup.sr 1 ∧
      γ (DihedralGroup.sr 1) = DihedralGroup.sr ((k + 1 : ℕ) : ZMod n) ∧
      γ (DihedralGroup.sr ((k + 1 : ℕ) : ZMod n)) =
        DihedralGroup.sr ((k ^ 2 + k + 1 : ℕ) : ZMod n) ∧
      γ (DihedralGroup.sr ((k ^ 2 + k + 1 : ℕ) : ZMod n)) = DihedralGroup.sr 0 ∧
      γ ∈ autSetStab (DihedralGroup n) (dihedralTalebiBSet n k) ∧
      γ ^ 4 = 1 := by
  have hpoly := cubic_zmod_of_familyBWitness h
  have hT := isTransitiveGenSet_dihedralTalebiBSet h
  set γ := dihedralAffAut n (ZMod.unitOfCoprime k h.2.2.2.1) 1
  have h0 : γ (DihedralGroup.sr 0) = DihedralGroup.sr 1 := by simp [γ]
  have h1 : γ (DihedralGroup.sr 1) = DihedralGroup.sr ((k + 1 : ℕ) : ZMod n) := by
    simp [γ, Nat.cast_add]
  have h2 : γ (DihedralGroup.sr ((k + 1 : ℕ) : ZMod n)) =
      DihedralGroup.sr ((k ^ 2 + k + 1 : ℕ) : ZMod n) := by
    simp only [γ, dihedralAffAut_sr, ZMod.coe_unitOfCoprime, DihedralGroup.sr.injEq,
      Nat.cast_add, Nat.cast_pow, Nat.cast_one]; ring
  have h3 : γ (DihedralGroup.sr ((k ^ 2 + k + 1 : ℕ) : ZMod n)) = DihedralGroup.sr 0 := by
    simp only [γ, dihedralAffAut_sr, ZMod.coe_unitOfCoprime, DihedralGroup.sr.injEq,
      Nat.cast_add, Nat.cast_pow, Nat.cast_one]; linear_combination hpoly
  have hmem : γ ∈ autSetStab (DihedralGroup n) (dihedralTalebiBSet n k) := by
    rw [mem_autSetStab_iff]; ext x
    simp only [Set.mem_image, mem_dihedralTalebiBSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
      exacts [Or.inr (Or.inl h0), Or.inr (Or.inr (Or.inl h1)),
        Or.inr (Or.inr (Or.inr h2)), Or.inl h3]
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨_, Or.inr (Or.inr (Or.inr rfl)), h3⟩, ⟨_, Or.inl rfl, h0⟩,
        ⟨_, Or.inr (Or.inl rfl), h1⟩, ⟨_, Or.inr (Or.inr (Or.inl rfl)), h2⟩]
  have hpow4 : γ ^ 4 = 1 :=
    eq_one_of_mem_autSetStab_of_fix_genSet hT.closure_eq_top fun c hc ↦ by
      rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, pow_add, pow_add, pow_add, pow_one, mul_assoc,
        mul_assoc]
      rcases mem_dihedralTalebiBSet_iff.mp hc with rfl | rfl | rfl | rfl <;>
        rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.mul_apply]
      · rw [h0, h1, h2, h3]
      · rw [h1, h2, h3, h0]
      · rw [h2, h3, h0, h1]
      · rw [h3, h0, h1, h2]
  exact ⟨h0, h1, h2, h3, hmem, hpow4⟩

private lemma overlap_tau_mul_alpha {n : ℕ} (hn : 3 ≤ n) (h4 : 4 ∣ n) :
    dihedralAffAut n (-1) 1 *
        dihedralTauUnit n (ZMod.unitOfCoprime (n / 2 + 1) (coprime_half_add_one_of_four_dvd h4)) =
      dihedralAffAut n
        (ZMod.unitOfCoprime (n / 2 - 1) (coprime_half_sub_one_of_four_dvd hn h4)) 1 := by
  rw [dihedralTauUnit_def, dihedralAffAut_mul, dihedralAffAut_eq_iff]
  refine ⟨Units.ext ?_, by simp⟩
  simp only [Units.val_mul, Units.val_neg, Units.val_one, ZMod.coe_unitOfCoprime]
  obtain ⟨q, rfl⟩ := h4
  have hq : 1 ≤ q := by omega
  have hdiv1 : 4 * q / 2 + 1 = 2 * q + 1 := by omega
  have hdiv2 : 4 * q / 2 - 1 = 2 * q - 1 := by omega
  rw [hdiv1, hdiv2, Nat.cast_sub (by omega)]
  have h4q : ((4 * q : ℕ) : ZMod (4 * q)) = 0 := ZMod.natCast_self (4 * q)
  push_cast at h4q ⊢
  linear_combination -h4q

private lemma closure_overlap_eq_closure_tau_gamma {n : ℕ} (hn : 3 ≤ n) (h4 : 4 ∣ n) :
    Subgroup.closure
        {dihedralTauUnit n (ZMod.unitOfCoprime (n / 2 + 1) (coprime_half_add_one_of_four_dvd h4)),
          dihedralAffAut n (-1) 1} =
      Subgroup.closure
        {dihedralTauUnit n (ZMod.unitOfCoprime (n / 2 + 1) (coprime_half_add_one_of_four_dvd h4)),
          dihedralAffAut n
            (ZMod.unitOfCoprime (n / 2 - 1) (coprime_half_sub_one_of_four_dvd hn h4)) 1} := by
  set τ := dihedralTauUnit n (ZMod.unitOfCoprime (n / 2 + 1) (coprime_half_add_one_of_four_dvd h4))
  set α := dihedralAffAut n (-1) 1
  set γ := dihedralAffAut n
    (ZMod.unitOfCoprime (n / 2 - 1) (coprime_half_sub_one_of_four_dvd hn h4)) 1
  have hγ_eq : α * τ = γ := overlap_tau_mul_alpha hn h4
  have hτ_sq : τ * τ = 1 := by
    rw [dihedralTauUnit_mul, ← dihedralTauUnit_one n]
    congr 1; ext
    simp only [Units.val_mul, ZMod.coe_unitOfCoprime, Units.val_one]
    obtain ⟨q, rfl⟩ := h4
    have hdiv : 4 * q / 2 + 1 = 2 * q + 1 := by omega
    rw [hdiv]
    have hmod : (2 * q + 1) * (2 * q + 1) = (4 * q) * (q + 1) + 1 := by ring
    have hcast := congrArg (Nat.cast : ℕ → ZMod (4 * q)) hmod
    simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using hcast
  have hα_eq : γ * τ = α := by rw [← hγ_eq, mul_assoc, hτ_sq, mul_one]
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_)
  · rintro x (rfl | rfl)
    · exact Subgroup.subset_closure (Or.inl rfl)
    · rw [← hα_eq]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inr rfl))
        (Subgroup.subset_closure (Or.inl rfl))
  · rintro x (rfl | rfl)
    · exact Subgroup.subset_closure (Or.inl rfl)
    · rw [← hγ_eq]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inr rfl))
        (Subgroup.subset_closure (Or.inl rfl))

private lemma autSetStab_overlapSet_eq_and_dihedralFour {n : ℕ} (hn : 3 ≤ n) (h4 : 4 ∣ n) :
    autSetStab (DihedralGroup n) (dihedralTalebiOverlapSet n) =
      Subgroup.closure
        {dihedralTauUnit n (ZMod.unitOfCoprime (n / 2 + 1) (coprime_half_add_one_of_four_dvd h4)),
          dihedralAffAut n
            (ZMod.unitOfCoprime (n / 2 - 1) (coprime_half_sub_one_of_four_dvd hn h4)) 1} ∧
      Nonempty (autSetStab (DihedralGroup n) (dihedralTalebiOverlapSet n) ≃* DihedralGroup 4) := by
  have hk_wit := isTalebiFamilyBWitness_half_sub_one_of_four_dvd hn h4
  have hC_eq := dihedralTalebiBSet_half_sub_one_eq_overlap hn h4
  set C := dihedralTalebiOverlapSet n
  set τ := dihedralTauUnit n (ZMod.unitOfCoprime (n / 2 + 1) (coprime_half_add_one_of_four_dvd h4))
  set γ := dihedralAffAut n
    (ZMod.unitOfCoprime (n / 2 - 1) (coprime_half_sub_one_of_four_dvd hn h4)) 1
  set H := Subgroup.closure ({τ, γ} : Set (MulAut (DihedralGroup n)))
  have hγ_eq : dihedralAffAut n (-1) 1 * τ = γ := overlap_tau_mul_alpha hn h4
  obtain ⟨hγ0, hγ1', hγ2', _, hγ_mem', hγ_pow4⟩ := familyB_gen_spec hk_wit
  have hk1_eq : n / 2 - 1 + 1 = n / 2 := by obtain ⟨q, rfl⟩ := h4; omega
  have hγ1 : γ (DihedralGroup.sr 1) = DihedralGroup.sr ((n / 2 : ℕ) : ZMod n) := by
    rwa [hk1_eq] at hγ1'
  have hγ2 : γ (DihedralGroup.sr ((n / 2 : ℕ) : ZMod n)) =
      DihedralGroup.sr ((n / 2 + 1 : ℕ) : ZMod n) := by
    rw [hk1_eq] at hγ2'
    refine hγ2'.trans (congrArg DihedralGroup.sr ?_)
    obtain ⟨q, rfl⟩ := h4
    obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
    have hsub : 4 * (t + 1) / 2 - 1 = 2 * t + 1 := by omega
    have hdiv : 4 * (t + 1) / 2 = 2 * (t + 1) := by omega
    rw [hsub, hdiv]
    have hmod : (2 * t + 1) ^ 2 + (2 * t + 1) + 1 =
        (4 * (t + 1)) * t + (2 * (t + 1) + 1) := by ring
    rw [hmod, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  have hγ_mem : γ ∈ autSetStab (DihedralGroup n) C := hC_eq ▸ hγ_mem'
  have hτ_sr0 : τ (DihedralGroup.sr 0) = DihedralGroup.sr 0 := by simp [τ]
  have hτ_sr1 : τ (DihedralGroup.sr 1) = DihedralGroup.sr ((n / 2 + 1 : ℕ) : ZMod n) := by simp [τ]
  have hτ_srm : τ (DihedralGroup.sr ((n / 2 : ℕ) : ZMod n)) =
      DihedralGroup.sr ((n / 2 : ℕ) : ZMod n) := by
    simp only [τ, dihedralTauUnit_sr, ZMod.coe_unitOfCoprime, DihedralGroup.sr.injEq]
    obtain ⟨q, rfl⟩ := h4
    rw [show 4 * q / 2 = 2 * q by omega]
    have hcast := congrArg (Nat.cast : ℕ → ZMod (4 * q))
      (by ring : (2 * q + 1) * (2 * q) = (4 * q) * q + 2 * q)
    simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using hcast
  have hτ_srm1 : τ (DihedralGroup.sr ((n / 2 + 1 : ℕ) : ZMod n)) = DihedralGroup.sr 1 := by
    simp only [τ, dihedralTauUnit_sr, ZMod.coe_unitOfCoprime, DihedralGroup.sr.injEq]
    obtain ⟨q, rfl⟩ := h4
    rw [show 4 * q / 2 + 1 = 2 * q + 1 by omega]
    have hcast := congrArg (Nat.cast : ℕ → ZMod (4 * q))
      (by ring : (2 * q + 1) * (2 * q + 1) = (4 * q) * (q + 1) + 1)
    simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self] using hcast
  have hτ_mem : τ ∈ autSetStab (DihedralGroup n) C := by
    rw [mem_autSetStab_iff]; ext x
    simp only [Set.mem_image, C, mem_dihedralTalebiOverlapSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
      exacts [Or.inl hτ_sr0, Or.inr (Or.inr (Or.inr hτ_sr1)),
        Or.inr (Or.inr (Or.inl hτ_srm)), Or.inr (Or.inl hτ_srm1)]
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨_, Or.inl rfl, hτ_sr0⟩, ⟨_, Or.inr (Or.inr (Or.inr rfl)), hτ_srm1⟩,
        ⟨_, Or.inr (Or.inr (Or.inl rfl)), hτ_srm⟩, ⟨_, Or.inr (Or.inl rfl), hτ_sr1⟩]
  have hgenC : Subgroup.closure C = ⊤ := by
    rw [← hC_eq]; exact (isTransitiveGenSet_dihedralTalebiBSet hk_wit).closure_eq_top
  have hτ_sq : τ * τ = 1 :=
    eq_one_of_mem_autSetStab_of_fix_genSet hgenC fun c hc ↦ by
      rcases mem_dihedralTalebiOverlapSet_iff.mp hc with rfl | rfl | rfl | rfl
      · rw [MulAut.mul_apply, hτ_sr0, hτ_sr0]
      · rw [MulAut.mul_apply, hτ_sr1, hτ_srm1]
      · rw [MulAut.mul_apply, hτ_srm, hτ_srm]
      · rw [MulAut.mul_apply, hτ_srm1, hτ_sr1]
  have hconj : τ * γ * τ = γ⁻¹ := by
    apply mul_eq_one_iff_eq_inv.mp
    rw [← hγ_eq]
    have hα_sq : dihedralAffAut n (-1) 1 * dihedralAffAut n (-1) 1 = 1 := by
      rw [dihedralAffAut_mul]; simp
    calc τ * (dihedralAffAut n (-1) 1 * τ) * τ * (dihedralAffAut n (-1) 1 * τ)
        = τ * dihedralAffAut n (-1) 1 * (τ * τ) * dihedralAffAut n (-1) 1 * τ := by group
      _ = τ * (dihedralAffAut n (-1) 1 * dihedralAffAut n (-1) 1) * τ := by rw [hτ_sq]; group
      _ = 1 := by rw [hα_sq, mul_one, hτ_sq]
  have hA0_eq : autSetStab (DihedralGroup n) C = H := by
    refine le_antisymm (fun σ hσ ↦ ?_) ((Subgroup.closure_le _).mpr ?_)
    · have hhit : ∃ k : Fin 4, (γ ^ k.val) (DihedralGroup.sr 0) = σ (DihedralGroup.sr 0) := by
        rcases mem_dihedralTalebiOverlapSet_iff.mp
          (apply_mem_of_mem_autSetStab hσ (Or.inl rfl : DihedralGroup.sr 0 ∈ C)) with
          h | h | h | h
        · exact ⟨0, by simp [h]⟩
        · exact ⟨1, by rw [Fin.val_one, pow_one, hγ0, h]⟩
        · exact ⟨2, by rw [Fin.val_two, pow_two, MulAut.mul_apply, hγ0, hγ1, h]⟩
        · exact ⟨3, by change (γ ^ 3) (DihedralGroup.sr 0) = _; rw [show (3 : ℕ) = 2 + 1 from rfl,
            pow_add, pow_one, pow_two, MulAut.mul_apply, MulAut.mul_apply, hγ0, hγ1, hγ2, h]⟩
      obtain ⟨k, hk⟩ := hhit
      set σ₀ := (γ ^ k.val)⁻¹ * σ
      have hσ₀_mem : σ₀ ∈ autSetStab (DihedralGroup n) C :=
        (autSetStab _ _).mul_mem ((autSetStab _ _).inv_mem ((autSetStab _ _).pow_mem hγ_mem _)) hσ
      have hfix0 : σ₀ (DihedralGroup.sr 0) = DihedralGroup.sr 0 := by
        rw [MulAut.mul_apply, ← hk, MulAut.inv_apply_self]
      obtain ⟨v, hv_eq⟩ := (mem_dihedralTauSubgroup_iff_fix_sr_zero hn).mpr hfix0
        |> mem_dihedralTauSubgroup_iff.mp
      have hsr1 : σ₀ (DihedralGroup.sr 1) ∈ C :=
        apply_mem_of_mem_autSetStab hσ₀_mem (Or.inr (Or.inl rfl))
      rw [← hv_eq, dihedralTauUnit_sr, mul_one] at hsr1
      have hγH : γ ^ k.val ∈ H := H.pow_mem (Subgroup.subset_closure (Or.inr rfl)) _
      have hσ_eq : σ = γ ^ k.val * σ₀ := by simp [σ₀]
      rw [hσ_eq]
      rcases mem_dihedralTalebiOverlapSet_iff.mp hsr1 with hv0 | hv1 | hvm | hvm1
      · exact absurd (DihedralGroup.sr.inj hv0) (unit_val_ne_zero hn v)
      · have hv_one : v = 1 := Units.ext (DihedralGroup.sr.inj hv1)
        rw [← hv_eq, hv_one, dihedralTauUnit_one, mul_one]; exact hγH
      · exfalso
        have hvm' : (v : ZMod n) = ((n / 2 : ℕ) : ZMod n) := DihedralGroup.sr.inj hvm
        have hcop_m : Nat.Coprime (n / 2) n := coprime_of_unit_eq_natCast (by omega) hvm'
        obtain ⟨q, rfl⟩ := h4
        exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
          ⟨q, by omega⟩ ⟨2 * q, by omega⟩ hcop_m
      · have hv_tau : v = ZMod.unitOfCoprime (n / 2 + 1) (coprime_half_add_one_of_four_dvd h4) :=
          Units.ext (DihedralGroup.sr.inj hvm1)
        rw [← hv_eq, hv_tau]
        exact H.mul_mem hγH (Subgroup.subset_closure (Or.inl rfl))
    · rintro x (rfl | rfl) <;> assumption
  refine ⟨hA0_eq, ?_⟩
  have hψ_mod : ∀ a : ℕ, γ ^ (a % 4) = γ ^ a := fun a ↦ by
    conv_rhs => rw [← Nat.div_add_mod a 4, pow_add, pow_mul, hγ_pow4, one_pow, one_mul]
  have hconj_pow : ∀ k : ℕ, τ * γ ^ k * τ = (γ⁻¹) ^ k := fun k ↦ by
    induction k with
    | zero => simp [hτ_sq]
    | succ k ih =>
      have hstep : τ * γ ^ (k + 1) * τ = (τ * γ ^ k * τ) * (τ * γ * τ) := by
        rw [pow_succ]
        calc τ * (γ ^ k * γ) * τ = τ * γ ^ k * (τ * τ) * γ * τ := by rw [hτ_sq]; group
          _ = (τ * γ ^ k * τ) * (τ * γ * τ) := by group
      rw [hstep, ih, hconj, pow_succ]
  have hψ_add : ∀ i j : ZMod 4, γ ^ (i + j).val = γ ^ i.val * γ ^ j.val := fun i j ↦ by
    rw [ZMod.val_add, hψ_mod, pow_add]
  have hψ_neg : ∀ i : ZMod 4, τ * γ ^ i.val * τ = γ ^ (-i).val := fun i ↦ by
    rw [hconj_pow, inv_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add, ← hψ_mod, ← ZMod.val_add, add_neg_cancel, ZMod.val_zero, pow_zero]
  let f : DihedralGroup 4 →* H :=
    { toFun := fun g ↦ match g with
        | .r i => ⟨γ ^ i.val, H.pow_mem (Subgroup.subset_closure (Or.inr rfl)) _⟩
        | .sr i => ⟨τ * γ ^ i.val, H.mul_mem (Subgroup.subset_closure (Or.inl rfl))
            (H.pow_mem (Subgroup.subset_closure (Or.inr rfl)) _)⟩
      map_one' := Subtype.ext (by change γ ^ (0 : ZMod 4).val = 1; simp)
      map_mul' := fun x y ↦ Subtype.ext <| by
        rcases x with i | i <;> rcases y with j | j
        · simp only [DihedralGroup.r_mul_r, Subgroup.coe_mul]; exact hψ_add i j
        · simp only [DihedralGroup.r_mul_sr, Subgroup.coe_mul]
          exact (calc γ ^ i.val * (τ * γ ^ j.val)
              = (τ * τ) * γ ^ i.val * τ * γ ^ j.val := by rw [hτ_sq]; group
            _ = τ * (τ * γ ^ i.val * τ) * γ ^ j.val := by group
            _ = τ * γ ^ (-i).val * γ ^ j.val := by rw [hψ_neg]
            _ = τ * γ ^ (j - i).val := by rw [mul_assoc, ← hψ_add, sub_eq_neg_add]).symm
        · simp only [DihedralGroup.sr_mul_r, Subgroup.coe_mul, mul_assoc, hψ_add]
        · simp only [DihedralGroup.sr_mul_sr, Subgroup.coe_mul]
          exact (calc (τ * γ ^ i.val) * (τ * γ ^ j.val)
              = (τ * γ ^ i.val * τ) * γ ^ j.val := by group
            _ = γ ^ (-i).val * γ ^ j.val := by rw [hψ_neg]
            _ = γ ^ (j - i).val := by rw [← hψ_add, sub_eq_neg_add]).symm }
  have h1_ne_0 : (DihedralGroup.sr 1 : DihedralGroup n) ≠ DihedralGroup.sr 0 := fun h ↦
    zmod_natCast_ne_zero (n := n) (m := 1) (by omega) (by omega)
      (by simpa using DihedralGroup.sr.inj h)
  have hm_ne_0 : (DihedralGroup.sr ((n / 2 : ℕ) : ZMod n) : DihedralGroup n) ≠
      DihedralGroup.sr 0 := fun h ↦ by
    obtain ⟨q, rfl⟩ := h4
    exact zmod_natCast_ne_zero (n := 4 * q) (m := 4 * q / 2) (by omega) (by omega)
      (DihedralGroup.sr.inj h)
  have hm1_ne_0 : (DihedralGroup.sr ((n / 2 + 1 : ℕ) : ZMod n) : DihedralGroup n) ≠
      DihedralGroup.sr 0 := fun h ↦ by
    obtain ⟨q, rfl⟩ := h4
    exact zmod_natCast_ne_zero (n := 4 * q) (m := 4 * q / 2 + 1) (by omega) (by omega)
      (DihedralGroup.sr.inj h)
  have hm1_ne_1 : (DihedralGroup.sr ((n / 2 + 1 : ℕ) : ZMod n) : DihedralGroup n) ≠
      DihedralGroup.sr 1 := fun h ↦ by
    obtain ⟨q, rfl⟩ := h4
    exact zmod_natCast_ne_one (n := 4 * q) (m := 4 * q / 2 + 1) (by omega) (by omega)
      (DihedralGroup.sr.inj h)
  have hpow_sr0_eq : ∀ i : ZMod 4, (γ ^ i.val) (DihedralGroup.sr 0) = DihedralGroup.sr 0 →
      i = 0 := fun i hi ↦ by
    have hz4 : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
    rcases hz4 i with rfl | rfl | rfl | rfl
    · rfl
    · change (γ ^ 1) (DihedralGroup.sr 0) = DihedralGroup.sr 0 at hi
      rw [pow_one, hγ0] at hi; exact absurd hi h1_ne_0
    · change (γ ^ 2) (DihedralGroup.sr 0) = DihedralGroup.sr 0 at hi
      rw [pow_two, MulAut.mul_apply, hγ0, hγ1] at hi; exact absurd hi hm_ne_0
    · change (γ ^ 3) (DihedralGroup.sr 0) = DihedralGroup.sr 0 at hi
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, pow_two,
        MulAut.mul_apply, MulAut.mul_apply, hγ0, hγ1, hγ2] at hi
      exact absurd hi hm1_ne_0
  have hf_inj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have hval := congrArg Subtype.val hx
    rcases x with i | i
    · have hi0 : i = 0 := hpow_sr0_eq i (congrArg (· (DihedralGroup.sr 0)) hval)
      subst hi0; rfl
    · exfalso
      have hτ_pow : γ ^ i.val = τ := by
        calc γ ^ i.val = (τ * τ) * γ ^ i.val := by rw [hτ_sq, one_mul]
          _ = τ * (τ * γ ^ i.val) := by group
          _ = τ := by rw [show τ * γ ^ i.val = 1 from hval, mul_one]
      have hi0 : i = 0 := hpow_sr0_eq i (by rw [hτ_pow, hτ_sr0])
      subst hi0
      simp only [ZMod.val_zero, pow_zero] at hτ_pow
      exact hm1_ne_1 (hτ_sr1.symm.trans (by rw [← hτ_pow]; rfl))
  have hf_surj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, eq_top_iff]
    have hle : H ≤ (H.subtype.comp f).range := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · exact ⟨DihedralGroup.sr 0, by change τ * γ ^ 0 = τ; simp⟩
      · exact ⟨DihedralGroup.r 1, by change γ ^ 1 = γ; exact pow_one γ⟩
    intro y _
    obtain ⟨x, hx⟩ := hle y.2
    exact ⟨x, Subtype.ext hx⟩
  exact ⟨(MulEquiv.subgroupCongr hA0_eq).trans (MulEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm⟩

/-! ### 3. Stabilizers for the First Talebi Family (Proposition 4.3(a)(i)) -/

/-- Exceptional $D_8$ stabilizer for the first Talebi family when
$(i = n / 2 \lor i = n / 2 + 1) \land 4 \mid n$. -/
theorem autSetStab_dihedralTalebiASet_of_four_dvd {n i : ℕ} (h : IsTalebiFamilyAWitness n i)
    (hexc : (i = n / 2 ∨ i = n / 2 + 1) ∧ 4 ∣ n) :
    autSetStab (DihedralGroup n) (dihedralTalebiASet n i) =
      Subgroup.closure
        {dihedralTauUnit n (ZMod.unitOfCoprime (n / 2 + 1)
          (coprime_half_add_one_of_four_dvd hexc.2)),
          dihedralAffAut n (-1) 1} := by
  have heven : Even n := by obtain ⟨q, hq⟩ := hexc.2; exact ⟨2 * q, by omega⟩
  have hC_eq : dihedralTalebiASet n i = dihedralTalebiOverlapSet n := by
    rcases hexc.1 with rfl | rfl
    · exact dihedralTalebiASet_half_eq_overlap heven
    · exact dihedralTalebiASet_half_add_one_eq_overlap heven
  rw [hC_eq, (autSetStab_overlapSet_eq_and_dihedralFour h.1 hexc.2).1,
    closure_overlap_eq_closure_tau_gamma h.1 hexc.2]

/-- In the exceptional case $(i = n / 2 \lor i = n / 2 + 1) \land 4 \mid n$ of the first Talebi
family, $\mathrm{Aut}(D_{2n}; C) \simeq^* D_8$ (`DihedralGroup 4`). -/
theorem autSetStab_dihedralTalebiASet_mulEquiv_dihedralFour {n i : ℕ}
    (h : IsTalebiFamilyAWitness n i) (hexc : (i = n / 2 ∨ i = n / 2 + 1) ∧ 4 ∣ n) :
    Nonempty (autSetStab (DihedralGroup n) (dihedralTalebiASet n i) ≃* DihedralGroup 4) := by
  have heven : Even n := by obtain ⟨q, hq⟩ := hexc.2; exact ⟨2 * q, by omega⟩
  have hC_eq : dihedralTalebiASet n i = dihedralTalebiOverlapSet n := by
    rcases hexc.1 with rfl | rfl
    · exact dihedralTalebiASet_half_eq_overlap heven
    · exact dihedralTalebiASet_half_add_one_eq_overlap heven
  rw [hC_eq]
  exact (autSetStab_overlapSet_eq_and_dihedralFour h.1 hexc.2).2

private lemma isKleinFour_of_mulEquiv_prod {G : Type*} [Group G]
    (e : G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) : IsKleinFour G where
  card_four := by
    rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_eq_fintype_card]; decide
  exponent_two := by
    have hdvd : Monoid.exponent G ∣ 2 :=
      Monoid.exponent_dvd_of_forall_pow_eq_one fun g ↦ e.injective <| by
        rw [map_pow, map_one]
        exact (by decide :
          ∀ x : Multiplicative (ZMod 2) × Multiplicative (ZMod 2), x ^ 2 = 1) (e g)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exfalso
      have h1' := Monoid.pow_exponent_eq_one (e.symm (Multiplicative.ofAdd 1, 1))
      rw [h1, pow_one] at h1'
      have heq : (Multiplicative.ofAdd (1 : ZMod 2), (1 : Multiplicative (ZMod 2))) = 1 :=
        (e.apply_symm_apply _).symm.trans ((congrArg e h1').trans (map_one e))
      exact (by decide : (Multiplicative.ofAdd (1 : ZMod 2), (1 : Multiplicative (ZMod 2))) ≠ 1) heq
    · exact h2

private lemma two_mul_zmod_of_familyAWitness {n i : ℕ} (h : IsTalebiFamilyAWitness n i) :
    (2 : ZMod n) * (i : ZMod n) * ((i : ZMod n) - 1) = 0 := by
  have hdvd : n ∣ 2 * i * (i - 1) := Nat.modEq_zero_iff_dvd.mp h.2.2.2.2
  have h0 : ((2 * i * (i - 1) : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ n).mpr hdvd
  have hi2 := h.2.1
  rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_two, Nat.cast_one] at h0

/-- Generic Klein-four stabilizer for the first Talebi family when
$\neg ((i = n / 2 \lor i = n / 2 + 1) \land 4 \mid n)$. -/
theorem autSetStab_dihedralTalebiASet_of_not_four_dvd {n i : ℕ} (h : IsTalebiFamilyAWitness n i)
    (hgen : ¬ ((i = n / 2 ∨ i = n / 2 + 1) ∧ 4 ∣ n)) :
    autSetStab (DihedralGroup n) (dihedralTalebiASet n i) =
      Subgroup.closure
        {dihedralAffAut n (-1) 1,
          dihedralAffAut n (ZMod.unitOfCoprime (2 * i - 1) h.2.2.2.1) (1 - (i : ZMod n))} := by
  have h2i_zmod := two_mul_zmod_of_familyAWitness h
  rcases h with ⟨hn, hi2, hin1, hcop, _⟩
  set C := dihedralTalebiASet n i
  set α := dihedralAffAut n (-1) 1
  set u := ZMod.unitOfCoprime (2 * i - 1) hcop
  have hu_val : (u : ZMod n) = 2 * (i : ZMod n) - 1 := by
    change ((2 * i - 1 : ℕ) : ZMod n) = 2 * (i : ZMod n) - 1
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_two, Nat.cast_one]
  set β := dihedralAffAut n u (1 - (i : ZMod n))
  set B := Subgroup.closure ({α, β} : Set (MulAut (DihedralGroup n)))
  have hα0 : α (DihedralGroup.sr 0) = DihedralGroup.sr 1 := by simp [α]
  have hα1 : α (DihedralGroup.sr 1) = DihedralGroup.sr 0 := by simp [α]
  have hαi : α (DihedralGroup.sr (i : ZMod n)) = DihedralGroup.sr (1 - (i : ZMod n)) := by
    simp [α]; ring
  have hα1i : α (DihedralGroup.sr (1 - (i : ZMod n))) = DihedralGroup.sr (i : ZMod n) := by
    simp [α]
  have hβ0 : β (DihedralGroup.sr 0) = DihedralGroup.sr (1 - (i : ZMod n)) := by simp [β]
  have hβ1 : β (DihedralGroup.sr 1) = DihedralGroup.sr (i : ZMod n) := by simp [β, hu_val]; ring
  have hβi : β (DihedralGroup.sr (i : ZMod n)) = DihedralGroup.sr 1 := by
    simp only [β, dihedralAffAut_sr, hu_val, DihedralGroup.sr.injEq]; linear_combination h2i_zmod
  have hβ1i : β (DihedralGroup.sr (1 - (i : ZMod n))) = DihedralGroup.sr 0 := by
    simp only [β, dihedralAffAut_sr, hu_val, DihedralGroup.sr.injEq]; linear_combination -h2i_zmod
  have hα_mem : α ∈ autSetStab (DihedralGroup n) C := by
    rw [mem_autSetStab_iff]; ext x
    simp only [Set.mem_image, C, mem_dihedralTalebiASet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
      exacts [Or.inr (Or.inl hα0), Or.inl hα1, Or.inr (Or.inr (Or.inr hαi)),
        Or.inr (Or.inr (Or.inl hα1i))]
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨_, Or.inr (Or.inl rfl), hα1⟩, ⟨_, Or.inl rfl, hα0⟩,
        ⟨_, Or.inr (Or.inr (Or.inr rfl)), hα1i⟩, ⟨_, Or.inr (Or.inr (Or.inl rfl)), hαi⟩]
  have hβ_mem : β ∈ autSetStab (DihedralGroup n) C := by
    rw [mem_autSetStab_iff]; ext x
    simp only [Set.mem_image, C, mem_dihedralTalebiASet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
      exacts [Or.inr (Or.inr (Or.inr hβ0)), Or.inr (Or.inr (Or.inl hβ1)),
        Or.inr (Or.inl hβi), Or.inl hβ1i]
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨_, Or.inr (Or.inr (Or.inr rfl)), hβ1i⟩, ⟨_, Or.inr (Or.inr (Or.inl rfl)), hβi⟩,
        ⟨_, Or.inr (Or.inl rfl), hβ1⟩, ⟨_, Or.inl rfl, hβ0⟩]
  have hBle : B ≤ autSetStab (DihedralGroup n) C :=
    (Subgroup.closure_le _).mpr (by rintro _ (rfl | rfl) <;> assumption)
  refine le_antisymm (fun σ hσ ↦ ?_) hBle
  have hfrom0 : ∃ b ∈ B, b (DihedralGroup.sr 0) = σ (DihedralGroup.sr 0) := by
    rcases mem_dihedralTalebiASet_iff.mp
      (apply_mem_of_mem_autSetStab hσ (Or.inl rfl : DihedralGroup.sr 0 ∈ C)) with h | h | h | h
    · exact ⟨1, B.one_mem, h.symm⟩
    · exact ⟨α, Subgroup.subset_closure (Or.inl rfl), hα0.trans h.symm⟩
    · exact ⟨β * α, B.mul_mem (Subgroup.subset_closure (Or.inr rfl))
        (Subgroup.subset_closure (Or.inl rfl)), by rw [MulAut.mul_apply, hα0, hβ1, h]⟩
    · exact ⟨β, Subgroup.subset_closure (Or.inr rfl), hβ0.trans h.symm⟩
  obtain ⟨b, hbB, hb0⟩ := hfrom0
  set σ₀ := b⁻¹ * σ
  have hσ₀_mem : σ₀ ∈ autSetStab (DihedralGroup n) C :=
    (autSetStab _ _).mul_mem ((autSetStab _ _).inv_mem (hBle hbB)) hσ
  have hfix0 : σ₀ (DihedralGroup.sr 0) = DihedralGroup.sr 0 := by
    rw [MulAut.mul_apply, ← hb0, MulAut.inv_apply_self]
  obtain ⟨v, hv_eq⟩ := (mem_dihedralTauSubgroup_iff_fix_sr_zero hn).mpr hfix0
    |> mem_dihedralTauSubgroup_iff.mp
  have hsr1 : σ₀ (DihedralGroup.sr 1) ∈ C :=
    apply_mem_of_mem_autSetStab hσ₀_mem (Or.inr (Or.inl rfl))
  rw [← hv_eq, dihedralTauUnit_sr, mul_one] at hsr1
  have hσ_eq : σ = b * σ₀ := by simp [σ₀]
  rw [hσ_eq]
  rcases mem_dihedralTalebiASet_iff.mp hsr1 with hv0 | hv1 | hvi | hv1i
  · exact absurd (DihedralGroup.sr.inj hv0) (unit_val_ne_zero hn v)
  · have hv_one : v = 1 := Units.ext (DihedralGroup.sr.inj hv1)
    rw [← hv_eq, hv_one, dihedralTauUnit_one, mul_one]; exact hbB
  · exfalso
    have hvi' : (v : ZMod n) = (i : ZMod n) := DihedralGroup.sr.inj hvi
    have hcop_i : Nat.Coprime i n := coprime_of_unit_eq_natCast (by omega) hvi'
    have h2im1 : ((2 * (i - 1) : ℕ) : ZMod n) = 0 := by
      have hmul : (v : ZMod n) * (2 * ((i : ZMod n) - 1)) = 0 := by
        rw [hvi']; linear_combination h2i_zmod
      have hzero : 2 * ((i : ZMod n) - 1) = 0 := by
        have := congrArg (((v⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) hmul
        simpa [← mul_assoc] using this
      rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_two, Nat.cast_one]
    have hn_eq : 2 * (i - 1) = n :=
      eq_of_dvd_of_lt_two_mul (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ n).mp h2im1)
    exact hgen ⟨Or.inr (by omega), four_dvd_of_two_mul_of_coprime hn_eq hcop_i ⟨i - 1, by omega⟩⟩
  · exfalso
    have hv1i' : (v : ZMod n) = 1 - (i : ZMod n) := DihedralGroup.sr.inj hv1i
    have hv_nat : (v : ZMod n) = ((n + 1 - i : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one, hv1i']
    have hcop_sub : Nat.Coprime (n + 1 - i) n := coprime_of_unit_eq_natCast (by omega) hv_nat
    have h2i0 : ((2 * i : ℕ) : ZMod n) = 0 := by
      have hmul : (v : ZMod n) * (-(2 * (i : ZMod n))) = 0 := by
        rw [hv1i']; linear_combination h2i_zmod
      have hneg0 : -(2 * (i : ZMod n)) = 0 := by
        simpa [← mul_assoc] using congrArg (((v⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) hmul
      simpa [Nat.cast_mul, Nat.cast_two] using neg_eq_zero.mp hneg0
    have hn_eq : 2 * i = n :=
      eq_of_dvd_of_lt_two_mul (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ n).mp h2i0)
    rw [show n + 1 - i = i + 1 by omega] at hcop_sub
    exact hgen ⟨Or.inl (by omega), four_dvd_of_two_mul_of_coprime hn_eq hcop_sub ⟨i, by omega⟩⟩

/-- Explicit multiplicative isomorphism
$\mathrm{Aut}(D_{2n}; C) \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \times
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ in the generic case of the first Talebi family. -/
noncomputable def autSetStab_dihedralTalebiASet_mulEquiv_kleinFour {n i : ℕ}
    (h : IsTalebiFamilyAWitness n i)
    (hgen : ¬ ((i = n / 2 ∨ i = n / 2 + 1) ∧ 4 ∣ n)) :
    autSetStab (DihedralGroup n) (dihedralTalebiASet n i) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := by
  have hA0 := autSetStab_dihedralTalebiASet_of_not_four_dvd h hgen
  have h2i_zmod := two_mul_zmod_of_familyAWitness h
  rcases h with ⟨hn, hi2, hin1, hcop, _⟩
  set α := dihedralAffAut n (-1) 1
  set u := ZMod.unitOfCoprime (2 * i - 1) hcop
  have hu_val : (u : ZMod n) = 2 * (i : ZMod n) - 1 := by
    change ((2 * i - 1 : ℕ) : ZMod n) = 2 * (i : ZMod n) - 1
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_two, Nat.cast_one]
  set β := dihedralAffAut n u (1 - (i : ZMod n))
  set B := Subgroup.closure ({α, β} : Set (MulAut (DihedralGroup n)))
  have hα_sq : α ^ 2 = 1 := by rw [sq, dihedralAffAut_mul]; simp
  have hβ_sq : β ^ 2 = 1 := by
    rw [sq, dihedralAffAut_mul, ← dihedralAffAut_one n, dihedralAffAut_eq_iff]
    refine ⟨Units.ext ?_, ?_⟩
    · simp only [Units.val_mul, hu_val, Units.val_one]; linear_combination 2 * h2i_zmod
    · simp only [hu_val]; linear_combination -h2i_zmod
  have hcomm : α * β = β * α := by
    simp only [α, β, dihedralAffAut_mul, dihedralAffAut_eq_iff, mul_comm (-1 : (ZMod n)ˣ) u,
      true_and, Units.val_neg, Units.val_one, hu_val]; ring
  have hα_mod : ∀ a : ℕ, α ^ (a % 2) = α ^ a := fun a ↦ by
    conv_rhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul, hα_sq, one_pow, one_mul]
  have hβ_mod : ∀ a : ℕ, β ^ (a % 2) = β ^ a := fun a ↦ by
    conv_rhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul, hβ_sq, one_pow, one_mul]
  have hcomm_pow : ∀ a b : ℕ, Commute (α ^ a) (β ^ b) :=
    fun a b ↦ (Commute.pow_left hcomm a).pow_right b
  let f : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* B :=
    { toFun := fun pq ↦ ⟨α ^ pq.1.toAdd.val * β ^ pq.2.toAdd.val,
        B.mul_mem (B.pow_mem (Subgroup.subset_closure (Or.inl rfl)) _)
          (B.pow_mem (Subgroup.subset_closure (Or.inr rfl)) _)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun pq₁ pq₂ ↦ Subtype.ext <| by
        change α ^ (pq₁.1.toAdd + pq₂.1.toAdd).val * β ^ (pq₁.2.toAdd + pq₂.2.toAdd).val =
          (α ^ pq₁.1.toAdd.val * β ^ pq₁.2.toAdd.val) *
            (α ^ pq₂.1.toAdd.val * β ^ pq₂.2.toAdd.val)
        rw [ZMod.val_add, ZMod.val_add, hα_mod, hβ_mod, pow_add, pow_add]
        calc α ^ pq₁.1.toAdd.val * α ^ pq₂.1.toAdd.val *
              (β ^ pq₁.2.toAdd.val * β ^ pq₂.2.toAdd.val)
            = α ^ pq₁.1.toAdd.val * (α ^ pq₂.1.toAdd.val * β ^ pq₁.2.toAdd.val) *
                β ^ pq₂.2.toAdd.val := by group
          _ = (α ^ pq₁.1.toAdd.val * β ^ pq₁.2.toAdd.val) *
                (α ^ pq₂.1.toAdd.val * β ^ pq₂.2.toAdd.val) := by
                rw [(hcomm_pow _ _).eq]; group }
  have h1_ne_0 : (1 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := n) (m := 1) (by omega) (by omega)
  have hi_ne_0 : (i : ZMod n) ≠ 0 := zmod_natCast_ne_zero (by omega) (by omega)
  have h1i_ne_0 : 1 - (i : ZMod n) ≠ 0 := fun h0 ↦
    zmod_natCast_ne_one (n := n) hi2 (by omega) (sub_eq_zero.mp h0).symm
  have hf_inj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨x, y⟩ hxy
    rw [MonoidHom.mem_ker] at hxy
    have hval : (α ^ x.toAdd.val * β ^ y.toAdd.val) (DihedralGroup.sr 0) = DihedralGroup.sr 0 :=
      congrArg (fun σ : MulAut (DihedralGroup n) ↦ σ (DihedralGroup.sr 0))
        (congrArg Subtype.val hxy)
    have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hz2 x.toAdd with hx0 | hx1 <;> rcases hz2 y.toAdd with hy0 | hy1
    · exact Prod.ext (Multiplicative.toAdd.injective hx0) (Multiplicative.toAdd.injective hy0)
    · exfalso
      rw [hx0, hy1] at hval; change (α ^ 0 * β ^ 1) (DihedralGroup.sr 0) = _ at hval
      simp only [pow_zero, pow_one, one_mul, β, dihedralAffAut_sr, mul_zero, zero_add] at hval
      exact h1i_ne_0 (DihedralGroup.sr.inj hval)
    · exfalso
      rw [hx1, hy0] at hval; change (α ^ 1 * β ^ 0) (DihedralGroup.sr 0) = _ at hval
      simp only [pow_one, pow_zero, mul_one, α, dihedralAffAut_sr, mul_zero, zero_add] at hval
      exact h1_ne_0 (DihedralGroup.sr.inj hval)
    · exfalso
      rw [hx1, hy1] at hval; change (α ^ 1 * β ^ 1) (DihedralGroup.sr 0) = _ at hval
      simp only [pow_one, MulAut.mul_apply, α, β, dihedralAffAut_sr, hu_val, Units.val_neg,
        Units.val_one] at hval
      exact hi_ne_0 (by linear_combination DihedralGroup.sr.inj hval)
  have hf_surj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, eq_top_iff]
    have hle : B ≤ (B.subtype.comp f).range := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · exact ⟨(Multiplicative.ofAdd 1, 1), by change α ^ 1 * β ^ 0 = α; simp⟩
      · exact ⟨(1, Multiplicative.ofAdd 1), by change α ^ 0 * β ^ 1 = β; simp⟩
    intro z _
    obtain ⟨w, hw⟩ := hle z.2
    exact ⟨w, Subtype.ext hw⟩
  exact (MulEquiv.subgroupCongr hA0).trans (MulEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm

/-- In the generic case $\neg ((i = n / 2 \lor i = n / 2 + 1) \land 4 \mid n)$ of the first Talebi
family, $\mathrm{Aut}(D_{2n}; C)$ is a Klein four-group (`IsKleinFour`). -/
theorem isKleinFour_autSetStab_dihedralTalebiASet {n i : ℕ} (h : IsTalebiFamilyAWitness n i)
    (hgen : ¬ ((i = n / 2 ∨ i = n / 2 + 1) ∧ 4 ∣ n)) :
    IsKleinFour (autSetStab (DihedralGroup n) (dihedralTalebiASet n i)) :=
  isKleinFour_of_mulEquiv_prod (autSetStab_dihedralTalebiASet_mulEquiv_kleinFour h hgen)

/-- Combined case-split classification of $\mathrm{Aut}(D_{2n}; C)$ for the first Talebi family. -/
theorem autSetStab_dihedralTalebiASet {n i : ℕ} (h : IsTalebiFamilyAWitness n i) :
    (((i = n / 2 ∨ i = n / 2 + 1) ∧ 4 ∣ n) ∧
      ∃ h4 : 4 ∣ n,
        autSetStab (DihedralGroup n) (dihedralTalebiASet n i) =
          Subgroup.closure
            {dihedralTauUnit n (ZMod.unitOfCoprime (n / 2 + 1)
              (coprime_half_add_one_of_four_dvd h4)), dihedralAffAut n (-1) 1} ∧
        Nonempty (autSetStab (DihedralGroup n) (dihedralTalebiASet n i) ≃* DihedralGroup 4)) ∨
    (¬ ((i = n / 2 ∨ i = n / 2 + 1) ∧ 4 ∣ n) ∧
      autSetStab (DihedralGroup n) (dihedralTalebiASet n i) =
        Subgroup.closure
          {dihedralAffAut n (-1) 1,
            dihedralAffAut n (ZMod.unitOfCoprime (2 * i - 1) h.2.2.2.1) (1 - (i : ZMod n))} ∧
      IsKleinFour (autSetStab (DihedralGroup n) (dihedralTalebiASet n i)) ∧
      Nonempty (autSetStab (DihedralGroup n) (dihedralTalebiASet n i) ≃*
        Multiplicative (ZMod 2) × Multiplicative (ZMod 2))) := by
  by_cases hexc : (i = n / 2 ∨ i = n / 2 + 1) ∧ 4 ∣ n
  · exact Or.inl ⟨hexc, hexc.2, autSetStab_dihedralTalebiASet_of_four_dvd h hexc,
      autSetStab_dihedralTalebiASet_mulEquiv_dihedralFour h hexc⟩
  · exact Or.inr ⟨hexc, autSetStab_dihedralTalebiASet_of_not_four_dvd h hexc,
      isKleinFour_autSetStab_dihedralTalebiASet h hexc,
      ⟨autSetStab_dihedralTalebiASet_mulEquiv_kleinFour h hexc⟩⟩

/-! ### 4. Stabilizers for the Second Talebi Family (Proposition 4.3(a)(ii)) -/

/-- Exceptional $D_8$ stabilizer for the second Talebi family when $k = n / 2 - 1 \land 4 \mid n$.
-/
theorem autSetStab_dihedralTalebiBSet_of_four_dvd {n k : ℕ} (h : IsTalebiFamilyBWitness n k)
    (hexc : k = n / 2 - 1 ∧ 4 ∣ n) :
    autSetStab (DihedralGroup n) (dihedralTalebiBSet n k) =
      Subgroup.closure
        {dihedralTauUnit n (ZMod.unitOfCoprime (n / 2 + 1)
          (coprime_half_add_one_of_four_dvd hexc.2)),
          dihedralAffAut n
            (ZMod.unitOfCoprime (n / 2 - 1) (coprime_half_sub_one_of_four_dvd h.1 hexc.2)) 1} := by
  obtain ⟨hk_eq, h4⟩ := hexc; subst hk_eq
  rw [dihedralTalebiBSet_half_sub_one_eq_overlap h.1 h4]
  exact (autSetStab_overlapSet_eq_and_dihedralFour h.1 h4).1

/-- In the exceptional case $k = n / 2 - 1 \land 4 \mid n$ of the second Talebi family,
$\mathrm{Aut}(D_{2n}; C) \simeq^* D_8$ (`DihedralGroup 4`). -/
theorem autSetStab_dihedralTalebiBSet_mulEquiv_dihedralFour {n k : ℕ}
    (h : IsTalebiFamilyBWitness n k) (hexc : k = n / 2 - 1 ∧ 4 ∣ n) :
    Nonempty (autSetStab (DihedralGroup n) (dihedralTalebiBSet n k) ≃* DihedralGroup 4) := by
  obtain ⟨hk_eq, h4⟩ := hexc; subst hk_eq
  rw [dihedralTalebiBSet_half_sub_one_eq_overlap h.1 h4]
  exact (autSetStab_overlapSet_eq_and_dihedralFour h.1 h4).2

/-- Generic cyclic stabilizer $\langle \tau_k \varphi \rangle$ for the second Talebi family when
$\neg (k = n / 2 - 1 \land 4 \mid n)$. -/
theorem autSetStab_dihedralTalebiBSet_of_not_four_dvd {n k : ℕ} (h : IsTalebiFamilyBWitness n k)
    (hgen : ¬ (k = n / 2 - 1 ∧ 4 ∣ n)) :
    autSetStab (DihedralGroup n) (dihedralTalebiBSet n k) =
      Subgroup.zpowers (dihedralAffAut n (ZMod.unitOfCoprime k h.2.2.2.1) 1) := by
  have hpoly := cubic_zmod_of_familyBWitness h
  obtain ⟨hγ0, hγ1, hγ2, _, hγ_mem, _⟩ := familyB_gen_spec h
  rcases h with ⟨hn, hk1, hkn2, hcop, _⟩
  set C := dihedralTalebiBSet n k
  set γ := dihedralAffAut n (ZMod.unitOfCoprime k hcop) 1
  refine le_antisymm (fun σ hσ ↦ ?_) (Subgroup.zpowers_le.mpr hγ_mem)
  have hhit : ∃ t : Fin 4, (γ ^ t.val) (DihedralGroup.sr 0) = σ (DihedralGroup.sr 0) := by
    rcases mem_dihedralTalebiBSet_iff.mp
      (apply_mem_of_mem_autSetStab hσ (Or.inl rfl : DihedralGroup.sr 0 ∈ C)) with h | h | h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by rw [Fin.val_one, pow_one, hγ0, h]⟩
    · exact ⟨2, by rw [Fin.val_two, pow_two, MulAut.mul_apply, hγ0, hγ1, h]⟩
    · exact ⟨3, by change (γ ^ 3) (DihedralGroup.sr 0) = _; rw [show (3 : ℕ) = 2 + 1 from rfl,
        pow_add, pow_one, pow_two, MulAut.mul_apply, MulAut.mul_apply, hγ0, hγ1, hγ2, h]⟩
  obtain ⟨t, ht⟩ := hhit
  set σ₀ := (γ ^ t.val)⁻¹ * σ
  have hσ₀_mem : σ₀ ∈ autSetStab (DihedralGroup n) C :=
    (autSetStab _ _).mul_mem ((autSetStab _ _).inv_mem ((autSetStab _ _).pow_mem hγ_mem _)) hσ
  have hfix0 : σ₀ (DihedralGroup.sr 0) = DihedralGroup.sr 0 := by
    rw [MulAut.mul_apply, ← ht, MulAut.inv_apply_self]
  obtain ⟨v, hv_eq⟩ := (mem_dihedralTauSubgroup_iff_fix_sr_zero hn).mpr hfix0
    |> mem_dihedralTauSubgroup_iff.mp
  have hsr1 : σ₀ (DihedralGroup.sr 1) ∈ C :=
    apply_mem_of_mem_autSetStab hσ₀_mem (Or.inr (Or.inl rfl))
  rw [← hv_eq, dihedralTauUnit_sr, mul_one] at hsr1
  rw [show σ = γ ^ t.val * σ₀ by simp [σ₀]]
  rcases mem_dihedralTalebiBSet_iff.mp hsr1 with hv0 | hv1 | hvk1 | hvk2
  · exact absurd (DihedralGroup.sr.inj hv0) (unit_val_ne_zero hn v)
  · rw [← hv_eq, show v = 1 from Units.ext (DihedralGroup.sr.inj hv1), dihedralTauUnit_one, mul_one]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers γ) _
  · exfalso
    have hvk1' : (v : ZMod n) = ((k + 1 : ℕ) : ZMod n) := DihedralGroup.sr.inj hvk1
    have hk_sq_p1 : (k : ZMod n) ^ 2 + 1 = 0 := by
      have hmul : (v : ZMod n) * ((k : ZMod n) ^ 2 + 1) = 0 := by
        rw [hvk1', Nat.cast_add, Nat.cast_one]; linear_combination hpoly
      simpa [← mul_assoc] using congrArg (((v⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) hmul
    have hk2_eq_k : ((k ^ 2 + k + 1 : ℕ) : ZMod n) = (k : ZMod n) := by
      push_cast; linear_combination hk_sq_p1
    have himg_k : σ₀ (DihedralGroup.sr (k : ZMod n)) ∈ C :=
      apply_mem_of_mem_autSetStab hσ₀_mem (hk2_eq_k ▸ Or.inr (Or.inr (Or.inr rfl)))
    have hvk_eq : ((k + 1 : ℕ) : ZMod n) * (k : ZMod n) = (k : ZMod n) - 1 := by
      push_cast; linear_combination hk_sq_p1
    rw [← hv_eq, dihedralTauUnit_sr, hvk1', hvk_eq] at himg_k
    rcases mem_dihedralTalebiBSet_iff.mp himg_k with hc0 | hc1 | hck1 | hck2
    · have : NeZero n := ⟨by omega⟩
      have hv1 := congrArg ZMod.val (sub_eq_zero.mp (DihedralGroup.sr.inj hc0))
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_one'' (by omega)] at hv1
      subst hv1
      have h2_0 : ((2 : ℕ) : ZMod n) = 0 := by push_cast at hk_sq_p1 ⊢; linear_combination hk_sq_p1
      exact zmod_natCast_ne_zero (n := n) (m := 2) (by omega) (by omega) h2_0
    · have : NeZero n := ⟨by omega⟩
      have hkm1 : ((k - 1 : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by
        rw [Nat.cast_sub hk1, Nat.cast_one]; exact DihedralGroup.sr.inj hc1
      have hv1 := congrArg ZMod.val hkm1
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv1
      have hk_eq_2 : k = 2 := by omega
      subst hk_eq_2
      have h5_0 : ((5 : ℕ) : ZMod n) = 0 := by push_cast at hk_sq_p1 ⊢; linear_combination hk_sq_p1
      have hn5 : n = 5 := by
        rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp
          ((ZMod.natCast_eq_zero_iff 5 n).mp h5_0) with rfl | rfl <;> omega
      subst hn5
      have himg3 : σ₀ (DihedralGroup.sr 3) ∈ dihedralTalebiBSet 5 2 :=
        apply_mem_of_mem_autSetStab hσ₀_mem (Or.inr (Or.inr (Or.inl rfl)))
      rw [← hv_eq, dihedralTauUnit_sr, hvk1'] at himg3
      simp only [mem_dihedralTalebiBSet_iff, DihedralGroup.sr.injEq] at himg3
      revert himg3; decide
    · have h2_0 : ((2 : ℕ) : ZMod n) = 0 := by
        have hsr := DihedralGroup.sr.inj hck1
        push_cast at hsr ⊢; linear_combination -hsr
      exact zmod_natCast_ne_zero (n := n) (m := 2) (by omega) (by omega) h2_0
    · rw [hk2_eq_k] at hck2
      have h1_0 : (1 : ZMod n) = 0 := by linear_combination -(DihedralGroup.sr.inj hck2)
      exact zmod_natCast_ne_zero (n := n) (m := 1) (by omega) (by omega) (by simpa using h1_0)
  · exfalso
    have hvk2' : (v : ZMod n) = ((k ^ 2 + k + 1 : ℕ) : ZMod n) := DihedralGroup.sr.inj hvk2
    have himg_k1 : σ₀ (DihedralGroup.sr ((k + 1 : ℕ) : ZMod n)) ∈ C :=
      apply_mem_of_mem_autSetStab hσ₀_mem (Or.inr (Or.inr (Or.inl rfl)))
    have hprod_eq : ((k ^ 2 + k + 1 : ℕ) : ZMod n) * ((k + 1 : ℕ) : ZMod n) =
        (k : ZMod n) ^ 2 + (k : ZMod n) := by push_cast; linear_combination hpoly
    rw [← hv_eq, dihedralTauUnit_sr, hvk2', hprod_eq] at himg_k1
    rcases mem_dihedralTalebiBSet_iff.mp himg_k1 with hc0 | hc1 | hck1 | hck2
    · let hu_k := ZMod.unitOfCoprime k hcop
      have hmul : (hu_k : ZMod n) * ((k : ZMod n) + 1) = 0 := by
        simp only [hu_k, ZMod.coe_unitOfCoprime]; linear_combination DihedralGroup.sr.inj hc0
      have hk1_0 : ((k + 1 : ℕ) : ZMod n) = 0 := by
        have : (k : ZMod n) + 1 = 0 := by
          simpa [← mul_assoc] using congrArg (((hu_k⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) hmul
        simpa [Nat.cast_add] using this
      exact zmod_natCast_ne_zero (by omega) (by omega) hk1_0
    · have hk2k_1 : (k : ZMod n) ^ 2 + (k : ZMod n) = 1 := DihedralGroup.sr.inj hc1
      have h2k1_0 : ((2 * k + 1 : ℕ) : ZMod n) = 0 := by
        push_cast; linear_combination hpoly - (k : ZMod n) * hk2k_1
      have hn_eq : 2 * k + 1 = n :=
        eq_of_dvd_of_lt_two_mul (by omega) (by omega)
          ((ZMod.natCast_eq_zero_iff (2 * k + 1) n).mp h2k1_0)
      have h5_0 : ((5 : ℕ) : ZMod n) = 0 := by
        have hn0 : ((2 * k + 1 : ℕ) : ZMod n) = 0 := hn_eq.symm ▸ ZMod.natCast_self n
        push_cast at hn0 ⊢
        linear_combination (2 * (k : ZMod n) + 1) * hn0 - 4 * hk2k_1
      have hn5 : n = 5 := by
        rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp
          ((ZMod.natCast_eq_zero_iff 5 n).mp h5_0) with rfl | rfl <;> omega
      have hk2 : k = 2 := by omega
      subst hn5 hk2
      have himg_last : σ₀ (DihedralGroup.sr ((2 ^ 2 + 2 + 1 : ℕ) : ZMod 5)) ∈
          dihedralTalebiBSet 5 2 :=
        apply_mem_of_mem_autSetStab hσ₀_mem (Or.inr (Or.inr (Or.inr rfl)))
      rw [← hv_eq, dihedralTauUnit_sr, hvk2'] at himg_last
      simp only [mem_dihedralTalebiBSet_iff, DihedralGroup.sr.injEq] at himg_last
      revert himg_last; decide
    · have hk_sq_1 : (k : ZMod n) ^ 2 = 1 := by
        have hsr := DihedralGroup.sr.inj hck1; push_cast at hsr; linear_combination hsr
      have h2k2_0 : ((2 * (k + 1) : ℕ) : ZMod n) = 0 := by
        push_cast; linear_combination hpoly - ((k : ZMod n) + 1) * hk_sq_1
      have hn_eq : 2 * (k + 1) = n :=
        eq_of_dvd_of_lt_two_mul (by omega) (by omega)
          ((ZMod.natCast_eq_zero_iff (2 * (k + 1)) n).mp h2k2_0)
      exact hgen ⟨by omega, four_dvd_of_two_mul_of_coprime hn_eq hcop ⟨k, by omega⟩⟩
    · have h1_0 : (1 : ZMod n) = 0 := by
        have hsr := DihedralGroup.sr.inj hck2; push_cast at hsr; linear_combination -hsr
      exact zmod_natCast_ne_zero (n := n) (m := 1) (by omega) (by omega) (by simpa using h1_0)

/-- Explicit multiplicative isomorphism
$\mathrm{Aut}(D_{2n}; C) \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ in the generic
case of the second Talebi family. -/
noncomputable def autSetStab_dihedralTalebiBSet_mulEquiv_zmodFour {n k : ℕ}
    (h : IsTalebiFamilyBWitness n k) (hgen : ¬ (k = n / 2 - 1 ∧ 4 ∣ n)) :
    autSetStab (DihedralGroup n) (dihedralTalebiBSet n k) ≃* Multiplicative (ZMod 4) := by
  have hA0 := autSetStab_dihedralTalebiBSet_of_not_four_dvd h hgen
  have hpoly := cubic_zmod_of_familyBWitness h
  obtain ⟨hγ0, hγ1, hγ2, _, _, hγ_pow4⟩ := familyB_gen_spec h
  rcases h with ⟨hn, hk1, hkn2, hcop, _⟩
  set γ := dihedralAffAut n (ZMod.unitOfCoprime k hcop) 1
  have hγ_mod : ∀ a : ℕ, γ ^ (a % 4) = γ ^ a := fun a ↦ by
    conv_rhs => rw [← Nat.div_add_mod a 4, pow_add, pow_mul, hγ_pow4, one_pow, one_mul]
  let f : Multiplicative (ZMod 4) →* Subgroup.zpowers γ :=
    { toFun := fun z ↦ ⟨γ ^ z.toAdd.val, Subgroup.pow_mem _ (Subgroup.mem_zpowers γ) _⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext <| by
        change γ ^ (x.toAdd + y.toAdd).val = γ ^ x.toAdd.val * γ ^ y.toAdd.val
        rw [ZMod.val_add, hγ_mod, pow_add] }
  have h1_ne_0 : (1 : ZMod n) ≠ 0 := by
    simpa using zmod_natCast_ne_zero (n := n) (m := 1) (by omega) (by omega)
  have hk1_ne_0 : ((k + 1 : ℕ) : ZMod n) ≠ 0 := zmod_natCast_ne_zero (by omega) (by omega)
  have hk2_ne_0 : ((k ^ 2 + k + 1 : ℕ) : ZMod n) ≠ 0 := fun h0 ↦ by
    have : NeZero n := ⟨by omega⟩
    have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
    let u := ZMod.unitOfCoprime k hcop
    have hk3 : (u : ZMod n) ^ 3 = 0 := by
      change (k : ZMod n) ^ 3 = 0
      have h0' : (k : ZMod n) ^ 2 + (k : ZMod n) + 1 = 0 := by
        simpa [Nat.cast_add, Nat.cast_pow] using h0
      linear_combination hpoly - h0'
    exact Units.ne_zero (u ^ 3) (by simpa using hk3)
  have hf_inj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro z hz
    rw [MonoidHom.mem_ker] at hz
    have hval : (γ ^ z.toAdd.val) (DihedralGroup.sr 0) = DihedralGroup.sr 0 :=
      congrArg (fun σ : MulAut (DihedralGroup n) ↦ σ (DihedralGroup.sr 0))
        (congrArg Subtype.val hz)
    have hz4 : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by decide
    rcases hz4 z.toAdd with hz0 | hz1 | hz2 | hz3
    · exact Multiplicative.toAdd.injective hz0
    · rw [hz1] at hval; change (γ ^ 1) (DihedralGroup.sr 0) = _ at hval
      rw [pow_one, hγ0] at hval; exact absurd (DihedralGroup.sr.inj hval) h1_ne_0
    · rw [hz2] at hval; change (γ ^ 2) (DihedralGroup.sr 0) = _ at hval
      rw [pow_two, MulAut.mul_apply, hγ0, hγ1] at hval
      exact absurd (DihedralGroup.sr.inj hval) hk1_ne_0
    · rw [hz3] at hval; change (γ ^ 3) (DihedralGroup.sr 0) = _ at hval
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, pow_two,
        MulAut.mul_apply, MulAut.mul_apply, hγ0, hγ1, hγ2] at hval
      exact absurd (DihedralGroup.sr.inj hval) hk2_ne_0
  have hf_surj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, eq_top_iff]
    have hle : Subgroup.zpowers γ ≤ ((Subgroup.zpowers γ).subtype.comp f).range := by
      rw [Subgroup.zpowers_le]
      exact ⟨Multiplicative.ofAdd 1, by change γ ^ 1 = γ; exact pow_one γ⟩
    intro y _
    obtain ⟨x, hx⟩ := hle y.2
    exact ⟨x, Subtype.ext hx⟩
  exact (MulEquiv.subgroupCongr hA0).trans (MulEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm

/-- Combined case-split classification of $\mathrm{Aut}(D_{2n}; C)$ for the second Talebi family.
-/
theorem autSetStab_dihedralTalebiBSet {n k : ℕ} (h : IsTalebiFamilyBWitness n k) :
    ((k = n / 2 - 1 ∧ 4 ∣ n) ∧
      ∃ h4 : 4 ∣ n,
        autSetStab (DihedralGroup n) (dihedralTalebiBSet n k) =
          Subgroup.closure
            {dihedralTauUnit n (ZMod.unitOfCoprime (n / 2 + 1)
              (coprime_half_add_one_of_four_dvd h4)),
              dihedralAffAut n (ZMod.unitOfCoprime (n / 2 - 1)
                (coprime_half_sub_one_of_four_dvd h.1 h4)) 1} ∧
        Nonempty (autSetStab (DihedralGroup n) (dihedralTalebiBSet n k) ≃* DihedralGroup 4)) ∨
    (¬ (k = n / 2 - 1 ∧ 4 ∣ n) ∧
      autSetStab (DihedralGroup n) (dihedralTalebiBSet n k) =
        Subgroup.zpowers (dihedralAffAut n (ZMod.unitOfCoprime k h.2.2.2.1) 1) ∧
      Nonempty (autSetStab (DihedralGroup n) (dihedralTalebiBSet n k) ≃*
        Multiplicative (ZMod 4))) := by
  by_cases hexc : k = n / 2 - 1 ∧ 4 ∣ n
  · exact Or.inl ⟨hexc, hexc.2, autSetStab_dihedralTalebiBSet_of_four_dvd h hexc,
      autSetStab_dihedralTalebiBSet_mulEquiv_dihedralFour h hexc⟩
  · exact Or.inr ⟨hexc, autSetStab_dihedralTalebiBSet_of_not_four_dvd h hexc,
      ⟨autSetStab_dihedralTalebiBSet_mulEquiv_zmodFour h hexc⟩⟩

/-! ### 5. Family Overlap and Parameter Multiplicity (Proposition 4.3(b)–(c)) -/

/-- A subset $C \subseteq D_{2n}$ ($n \ge 3$) arises in both Talebi families if and only if
$4 \mid n$ and $C = \{b, ba, ba^{n/2}, ba^{n/2+1}\}$. -/
theorem isTalebiFamilyASet_and_isTalebiFamilyBSet_iff {n : ℕ} (hn : 3 ≤ n)
    {C : Set (DihedralGroup n)} :
    IsTalebiFamilyASet n C ∧ IsTalebiFamilyBSet n C ↔
      4 ∣ n ∧ C = {DihedralGroup.sr 0, DihedralGroup.sr 1,
        DihedralGroup.sr ((n / 2 : ℕ) : ZMod n), DihedralGroup.sr ((n / 2 + 1 : ℕ) : ZMod n)} := by
  refine ⟨?_, fun ⟨h4, hC⟩ ↦ ?_⟩
  · rintro ⟨⟨i, hi, rfl⟩, ⟨k, hk, hAB⟩⟩
    have h2i_zmod := two_mul_zmod_of_familyAWitness hi
    have hpoly := cubic_zmod_of_familyBWitness hk
    rcases hk with ⟨_, hk1, hkn2, hcopB, _⟩
    have hk1_mem : DihedralGroup.sr ((k + 1 : ℕ) : ZMod n) ∈ dihedralTalebiASet n i :=
      hAB ▸ Or.inr (Or.inr (Or.inl rfl))
    have hk1_ne_0 : ((k + 1 : ℕ) : ZMod n) ≠ 0 := zmod_natCast_ne_zero (by omega) (by omega)
    have hk1_ne_1 : ((k + 1 : ℕ) : ZMod n) ≠ 1 := zmod_natCast_ne_one (by omega) (by omega)
    have h2kk1 : (2 : ZMod n) * (k : ZMod n) * ((k : ZMod n) + 1) = 0 := by
      rcases mem_dihedralTalebiASet_iff.mp hk1_mem with h0 | h1 | hi_eq | h1i_eq
      · exact absurd (DihedralGroup.sr.inj h0) hk1_ne_0
      · exact absurd (DihedralGroup.sr.inj h1) hk1_ne_1
      · have hik : (i : ZMod n) = (k : ZMod n) + 1 := by
          simpa [Nat.cast_add] using (DihedralGroup.sr.inj hi_eq).symm
        rw [hik] at h2i_zmod; linear_combination h2i_zmod
      · have hik : (i : ZMod n) = -(k : ZMod n) := by
          have hsr := DihedralGroup.sr.inj h1i_eq; push_cast at hsr; linear_combination hsr
        rw [hik] at h2i_zmod; linear_combination h2i_zmod
    have h2k1_0 : ((2 * (k + 1) : ℕ) : ZMod n) = 0 := by
      push_cast; linear_combination 2 * hpoly - (k : ZMod n) * h2kk1
    have hn_eq : 2 * (k + 1) = n :=
      eq_of_dvd_of_lt_two_mul (by omega) (by omega)
        ((ZMod.natCast_eq_zero_iff (2 * (k + 1)) n).mp h2k1_0)
    have h4 : 4 ∣ n := four_dvd_of_two_mul_of_coprime hn_eq hcopB ⟨k, by omega⟩
    refine ⟨h4, ?_⟩
    rw [hAB, show k = n / 2 - 1 by omega, dihedralTalebiBSet_half_sub_one_eq_overlap hn h4,
      dihedralTalebiOverlapSet_def]
  · rw [← dihedralTalebiOverlapSet_def] at hC
    have heven : Even n := by obtain ⟨q, rfl⟩ := h4; exact ⟨2 * q, by omega⟩
    exact ⟨⟨n / 2, isTalebiFamilyAWitness_half_of_four_dvd hn h4,
        hC.trans (dihedralTalebiASet_half_eq_overlap heven).symm⟩,
      ⟨n / 2 - 1, isTalebiFamilyBWitness_half_sub_one_of_four_dvd hn h4,
        hC.trans (dihedralTalebiBSet_half_sub_one_eq_overlap hn h4).symm⟩⟩

/-- In the second Talebi family, the parameter $k$ is uniquely determined by
`dihedralTalebiBSet n k`. -/
theorem dihedralTalebiBSet_eq_iff {n k ℓ : ℕ} (hk : IsTalebiFamilyBWitness n k)
    (hℓ : IsTalebiFamilyBWitness n ℓ) :
    dihedralTalebiBSet n k = dihedralTalebiBSet n ℓ ↔ k = ℓ := by
  refine ⟨fun hEq ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hne
  have hrel : ∀ {a b : ℕ}, IsTalebiFamilyBWitness n a → IsTalebiFamilyBWitness n b → a ≠ b →
      dihedralTalebiBSet n a = dihedralTalebiBSet n b →
      (a : ZMod n) = (b : ZMod n) ^ 2 + (b : ZMod n) := by
    intro a b ⟨hna, ha1, han2, _, _⟩ ⟨_, hb1, hbn2, _, _⟩ hab hSet
    have : NeZero n := ⟨by omega⟩
    have hmem : DihedralGroup.sr ((a + 1 : ℕ) : ZMod n) ∈ dihedralTalebiBSet n b :=
      hSet ▸ Or.inr (Or.inr (Or.inl rfl))
    rcases mem_dihedralTalebiBSet_iff.mp hmem with h0 | h1 | hsame | hcross
    · exact absurd (DihedralGroup.sr.inj h0) (zmod_natCast_ne_zero (by omega) (by omega))
    · exact absurd (DihedralGroup.sr.inj h1) (zmod_natCast_ne_one (by omega) (by omega))
    · exfalso
      have hv := congrArg ZMod.val (DihedralGroup.sr.inj hsame)
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      exact hab (by omega)
    · have hsr := DihedralGroup.sr.inj hcross; push_cast at hsr; linear_combination hsr
  have hk_rel := hrel hk hℓ hne hEq
  have hℓ_rel := hrel hℓ hk (Ne.symm hne) hEq.symm
  have hpolyk := cubic_zmod_of_familyBWitness hk
  have hpolyℓ := cubic_zmod_of_familyBWitness hℓ
  rcases hk with ⟨hn, hk1, hkn2, _, _⟩
  rcases hℓ with ⟨_, hℓ1, hℓn2, _, _⟩
  have h2k1_0 : ((2 * k + 1 : ℕ) : ZMod n) = 0 := by
    rw [hℓ_rel] at hk_rel; push_cast; linear_combination ((k : ZMod n) + 1) * hpolyk + hk_rel
  have h2ℓ1_0 : ((2 * ℓ + 1 : ℕ) : ZMod n) = 0 := by
    rw [hk_rel] at hℓ_rel; push_cast; linear_combination ((ℓ : ZMod n) + 1) * hpolyℓ + hℓ_rel
  have hnk : 2 * k + 1 = n :=
    eq_of_dvd_of_lt_two_mul (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ n).mp h2k1_0)
  have hnℓ : 2 * ℓ + 1 = n :=
    eq_of_dvd_of_lt_two_mul (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ n).mp h2ℓ1_0)
  exact hne (by omega)

/-- Partner parameter symmetry for the first Talebi family: if `IsTalebiFamilyAWitness n i`, then
`IsTalebiFamilyAWitness n (n + 1 - i)`. -/
theorem isTalebiFamilyAWitness_sub {n i : ℕ} (hi : IsTalebiFamilyAWitness n i) :
    IsTalebiFamilyAWitness n (n + 1 - i) := by
  have h2i_zmod := two_mul_zmod_of_familyAWitness hi
  rcases hi with ⟨hn, hi2, hin1, hcop, _⟩
  refine ⟨hn, by omega, by omega, ?_, ?_⟩
  · have hsub : 2 * (n + 1 - i) - 1 = 2 * n - (2 * i - 1) := by omega
    rw [hsub]
    refine Nat.coprime_of_dvd fun p hp hp1 hp2 ↦ ?_
    have hp_2i1 : p ∣ 2 * i - 1 := by
      have hlin : 2 * n = (2 * n - (2 * i - 1)) + (2 * i - 1) := by omega
      have h2n : p ∣ 2 * n := dvd_mul_of_dvd_right hp2 2
      rwa [hlin, Nat.dvd_add_right hp1] at h2n
    exact hp.not_dvd_one (Nat.dvd_gcd hp_2i1 hp2 |> (hcop.gcd_eq_one ▸ ·))
  · rw [Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff]
    have hsub1 : n + 1 - i - 1 = n - i := by omega
    rw [hsub1, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_two, Nat.cast_one, zero_sub]
    linear_combination h2i_zmod

/-- Under `IsTalebiFamilyAWitness n i`, the partner parameter $n + 1 - i$ is distinct from $i$. -/
theorem sub_ne_self_of_isTalebiFamilyAWitness {n i : ℕ} (hi : IsTalebiFamilyAWitness n i) :
    n + 1 - i ≠ i := by
  rcases hi with ⟨hn, hi2, hin1, hcop, _⟩
  intro heq
  have hn_eq : 2 * i - 1 = n := by omega
  rw [hn_eq, Nat.coprime_self] at hcop
  omega

/-- Partner parameter equality `dihedralTalebiASet n (n + 1 - i) = dihedralTalebiASet n i` for
parameters satisfying `IsTalebiFamilyAWitness n i`. -/
theorem dihedralTalebiASet_sub {n i : ℕ} (hi : IsTalebiFamilyAWitness n i) :
    dihedralTalebiASet n (n + 1 - i) = dihedralTalebiASet n i := by
  rcases hi with ⟨hn, hi2, hin1, _, _⟩
  have hcast : ((n + 1 - i : ℕ) : ZMod n) = 1 - (i : ZMod n) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  have hcast2 : 1 - (1 - (i : ZMod n)) = (i : ZMod n) := sub_sub_cancel 1 _
  ext x
  simp only [mem_dihedralTalebiASet_iff, hcast, hcast2]
  tauto

/-- Two parameters in the first Talebi family define the same connection set if and only if they
are equal or sum to $n + 1$. -/
theorem dihedralTalebiASet_eq_iff {n i j : ℕ} (hi : IsTalebiFamilyAWitness n i)
    (hj : IsTalebiFamilyAWitness n j) :
    dihedralTalebiASet n i = dihedralTalebiASet n j ↔ j = i ∨ i + j = n + 1 := by
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · rcases hi with ⟨hn, hi2, hin1, _, _⟩
    rcases hj with ⟨_, hj2, hjn1, _, _⟩
    have : NeZero n := ⟨by omega⟩
    have hmem : DihedralGroup.sr (j : ZMod n) ∈ dihedralTalebiASet n i :=
      hEq.symm ▸ Or.inr (Or.inr (Or.inl rfl))
    rcases mem_dihedralTalebiASet_iff.mp hmem with h0 | h1 | hsame | hcross
    · exact absurd (DihedralGroup.sr.inj h0) (zmod_natCast_ne_zero (by omega) (by omega))
    · exact absurd (DihedralGroup.sr.inj h1) (zmod_natCast_ne_one hj2 (by omega))
    · left
      have hv := congrArg ZMod.val (DihedralGroup.sr.inj hsame)
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    · right
      have hcast : 1 - (i : ZMod n) = ((n + 1 - i : ℕ) : ZMod n) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
      have hv := congrArg ZMod.val ((DihedralGroup.sr.inj hcross).trans hcast)
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      omega
  · rintro (rfl | hsum)
    · rfl
    · rw [show j = n + 1 - i by omega, dihedralTalebiASet_sub hi]

/-- The set of parameters in the first Talebi family producing `dihedralTalebiASet n i` equals
$\{i, n + 1 - i\}$. -/
theorem setOf_dihedralTalebiASet_eq {n i : ℕ} (hi : IsTalebiFamilyAWitness n i) :
    {j : ℕ | IsTalebiFamilyAWitness n j ∧ dihedralTalebiASet n j = dihedralTalebiASet n i} =
      {i, n + 1 - i} := by
  ext j
  simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hj, heq⟩ ↦ ?_, ?_⟩
  · rcases (dihedralTalebiASet_eq_iff hj hi).mp heq with rfl | hsum
    · exact Or.inl rfl
    · have := hi.2.2.1; exact Or.inr (by omega)
  · rintro (rfl | rfl)
    · exact ⟨hi, rfl⟩
    · exact ⟨isTalebiFamilyAWitness_sub hi, dihedralTalebiASet_sub hi⟩

/-- Every set in the first Talebi family arises from exactly $2$ valid parameters. -/
theorem natCard_setOf_dihedralTalebiASet_eq {n i : ℕ} (hi : IsTalebiFamilyAWitness n i) :
    Nat.card {j : ℕ | IsTalebiFamilyAWitness n j ∧
      dihedralTalebiASet n j = dihedralTalebiASet n i} = 2 := by
  rw [setOf_dihedralTalebiASet_eq hi]
  have hfin : ({i, n + 1 - i} : Set ℕ) = ↑({i, n + 1 - i} : Finset ℕ) := by simp
  rw [hfin, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact Finset.card_pair (sub_ne_self_of_isTalebiFamilyAWitness hi).symm

/-! ### 6. Parameter Reduction, Infinite Families, Obstructions, and $K_{4,4}$ (Remark 4.4) -/

/-- Every set in the first Talebi family can be represented with $2 \le i \le n / 2$. -/
theorem isTalebiFamilyASet_iff_le_half {n : ℕ} {C : Set (DihedralGroup n)} :
    IsTalebiFamilyASet n C ↔
      ∃ i : ℕ, IsTalebiFamilyAWitness n i ∧ 2 ≤ i ∧ i ≤ n / 2 ∧ C = dihedralTalebiASet n i := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hle : i ≤ n / 2
    · exact ⟨i, hi, hi.2.1, hle, rfl⟩
    · have hpartner := isTalebiFamilyAWitness_sub hi
      have hlt_le : n + 1 - i ≤ n / 2 := by
        have hne := sub_ne_self_of_isTalebiFamilyAWitness hi
        have := hi.2.2.1; omega
      exact ⟨n + 1 - i, hpartner, hpartner.2.1, hlt_le, (dihedralTalebiASet_sub hi).symm⟩
  · rintro ⟨i, hi, _, _, rfl⟩
    exact ⟨i, hi, rfl⟩

/-- Infinitely many dihedral orders $n$ admit a connection set in the first Talebi family. -/
theorem infinite_isTalebiFamilyASet :
    {n : ℕ | ∃ C : Set (DihedralGroup n), IsTalebiFamilyASet n C}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 2 * (m + 2))
    (fun a b (hab : 2 * (a + 2) = 2 * (b + 2)) ↦ by omega) fun m ↦ ?_
  exact ⟨dihedralTalebiASet (2 * (m + 2)) (m + 2), m + 2,
    by simpa [Nat.mul_div_right _ zero_lt_two] using
      isTalebiFamilyAWitness_half_of_even (n := 2 * (m + 2)) (by omega) ⟨m + 2, by omega⟩, rfl⟩

/-- No odd prime power $n = p^r$ ($r \ge 1$) admits a parameter in the first Talebi family. -/
theorem not_exists_isTalebiFamilyAWitness_odd_prime_pow {p r : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hr : 1 ≤ r) : ¬ ∃ i : ℕ, IsTalebiFamilyAWitness (p ^ r) i := by
  rintro ⟨i, _, hi2, hin1, _, hmod⟩
  have hpos : 0 < p ^ r := zero_lt_one.trans (one_lt_pow₀ hp.one_lt (Nat.ne_zero_of_lt hr))
  have hin : i < p ^ r := Nat.lt_of_le_pred hpos hin1
  have hdvd_2 : p ^ r ∣ 2 * (i * (i - 1)) := by
    simpa [mul_assoc] using Nat.modEq_zero_iff_dvd.mp hmod
  have hcop_p2 : Nat.Coprime (p ^ r) 2 := by
    refine (Nat.coprime_primes hp Nat.prime_two).mpr (fun hpeq ↦ ?_) |>.pow_left r
    subst hpeq; obtain ⟨t, ht⟩ := hodd; omega
  have hdvd_ii : p ^ r ∣ i * (i - 1) := hcop_p2.dvd_of_dvd_mul_left hdvd_2
  have hcop_ii : Nat.Coprime i (i - 1) := by
    refine Nat.coprime_of_dvd fun q hq hqi hqi1 ↦ hq.not_dvd_one ?_
    rwa [show i = (i - 1) + 1 by omega, Nat.dvd_add_right hqi1] at hqi
  by_cases hpi : p ∣ i
  · have hcop_pr_i1 : Nat.Coprime (p ^ r) (i - 1) :=
      (hp.coprime_iff_not_dvd.mpr fun hpi1 ↦
        hp.not_dvd_one (hcop_ii.gcd_eq_one ▸ Nat.dvd_gcd hpi hpi1)).pow_left r
    exact absurd (Nat.le_of_dvd (by omega) (hcop_pr_i1.dvd_of_dvd_mul_right hdvd_ii))
      (not_le_of_gt hin)
  · have hcop_pr_i : Nat.Coprime (p ^ r) i := (hp.coprime_iff_not_dvd.mpr hpi).pow_left r
    have hle := Nat.le_of_dvd (by omega) (hcop_pr_i.dvd_of_dvd_mul_left hdvd_ii)
    exact absurd (le_trans hle (Nat.sub_le i 1)) (not_le_of_gt hin)

/-- Odd composite example $n = 21$, $i = 7$ in the first Talebi family. -/
theorem isTalebiFamilyAWitness_twenty_one_seven : IsTalebiFamilyAWitness 21 7 := by
  rw [isTalebiFamilyAWitness_iff, Nat.ModEq]; decide

/-- Parametric infinite family in the second Talebi family: for $k \ge 2$ and any positive divisor
$d \mid k + 1$, $n = d (k^2 + 1)$ satisfies `IsTalebiFamilyBWitness (d * (k ^ 2 + 1)) k`. -/
theorem isTalebiFamilyBWitness_mul_sq_add_one {k d : ℕ} (hk : 2 ≤ k) (hd1 : 1 ≤ d)
    (hd : d ∣ k + 1) : IsTalebiFamilyBWitness (d * (k ^ 2 + 1)) k := by
  have hk_sq : k + 2 ≤ k ^ 2 + 1 := by nlinarith
  have hn_bound : k + 2 ≤ d * (k ^ 2 + 1) := by nlinarith
  refine ⟨by omega, by omega, by omega, Nat.Coprime.mul_right ?_ ?_, ?_⟩
  · refine Nat.coprime_of_dvd fun p hp hpk hpd ↦ hp.not_dvd_one ?_
    exact (Nat.dvd_add_right hpk).mp (dvd_trans hpd hd)
  · refine Nat.coprime_of_dvd fun p hp hpk hpsq ↦ hp.not_dvd_one ?_
    exact (Nat.dvd_add_right (sq k ▸ dvd_mul_of_dvd_left hpk k)).mp hpsq
  · obtain ⟨q, hq⟩ := hd
    exact Nat.modEq_zero_iff_dvd.mpr ⟨q, by linear_combination (k ^ 2 + 1) * hq⟩

/-- Infinitely many dihedral orders $n$ admit a connection set in the second Talebi family. -/
theorem infinite_isTalebiFamilyBSet :
    {n : ℕ | ∃ C : Set (DihedralGroup n), IsTalebiFamilyBSet n C}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ (m + 2) ^ 2 + 1)
    (fun a b (hab : (a + 2) ^ 2 + 1 = (b + 2) ^ 2 + 1) ↦ by nlinarith) fun m ↦ ?_
  have hwit := isTalebiFamilyBWitness_mul_sq_add_one (k := m + 2) (d := 1)
    (by omega) (by omega) (one_dvd _)
  rw [one_mul] at hwit
  exact ⟨dihedralTalebiBSet ((m + 2) ^ 2 + 1) (m + 2), m + 2, hwit, rfl⟩

/-- Witness `IsTalebiFamilyBWitness 4 1` on $D_8$ (`DihedralGroup 4`). -/
theorem isTalebiFamilyBWitness_four_one : IsTalebiFamilyBWitness 4 1 := by
  rw [isTalebiFamilyBWitness_iff, Nat.ModEq]; decide

/-- Witness `IsTalebiFamilyAWitness 4 2` on $D_8$ (`DihedralGroup 4`).
(For $n = 4$, the two valid $2 \le i \le n - 1$ parameters in the first family are $i = 2$ and
$i = 3$, whereas $i = 1$ yields the two-element set $\{b, ba\}$.) -/
theorem isTalebiFamilyAWitness_four_two : IsTalebiFamilyAWitness 4 2 := by
  rw [isTalebiFamilyAWitness_iff, Nat.ModEq]; decide

/-- Witness `IsTalebiFamilyAWitness 4 3` on $D_8$ (`DihedralGroup 4`). -/
theorem isTalebiFamilyAWitness_four_three : IsTalebiFamilyAWitness 4 3 := by
  rw [isTalebiFamilyAWitness_iff, Nat.ModEq]; decide

/-- On $D_8$, `dihedralTalebiBSet 4 1` equals the set of all four reflections. -/
theorem dihedralTalebiBSet_four_one_eq_allReflections :
    dihedralTalebiBSet 4 1 = dihedralAllReflections 4 := by
  ext x; rcases x with z | z
  · simp [mem_dihedralTalebiBSet_iff, mem_dihedralAllReflections_iff]
  · simp only [mem_dihedralTalebiBSet_iff, mem_dihedralAllReflections_iff, DihedralGroup.sr.injEq,
      exists_eq, iff_true]; revert z; decide

/-- On $D_8$, `dihedralTalebiASet 4 2` equals the set of all four reflections. -/
theorem dihedralTalebiASet_four_two_eq_allReflections :
    dihedralTalebiASet 4 2 = dihedralAllReflections 4 := by
  rw [show (2 : ℕ) = 4 / 2 from rfl, dihedralTalebiASet_half_eq_overlap ⟨2, rfl⟩,
    ← dihedralTalebiBSet_half_sub_one_eq_overlap (by decide) ⟨1, rfl⟩,
    dihedralTalebiBSet_four_one_eq_allReflections]

/-- On $D_8$, `dihedralTalebiASet 4 3` equals the set of all four reflections. -/
theorem dihedralTalebiASet_four_three_eq_allReflections :
    dihedralTalebiASet 4 3 = dihedralAllReflections 4 := by
  rw [show (3 : ℕ) = 4 + 1 - 2 from rfl, dihedralTalebiASet_sub isTalebiFamilyAWitness_four_two,
    dihedralTalebiASet_four_two_eq_allReflections]

/-- On $D_8$, the setwise stabilizer of `dihedralTalebiBSet 4 1` is the full automorphism group
$\mathrm{Aut}(D_8) \cong D_8$. -/
theorem autSetStab_dihedralTalebiBSet_four_one :
    autSetStab (DihedralGroup 4) (dihedralTalebiBSet 4 1) = ⊤ :=
  dihedralTalebiBSet_four_one_eq_allReflections ▸ autSetStab_dihedralAllReflections (by decide)

/-- Explicit graph isomorphism $\mathrm{Cay}(D_8; C) \simeq_g K_{4, 4}$ for $n = 4, k = 1$. -/
def cayleyGraph_dihedralTalebiBSet_four_one_iso_completeBipartite :
    cayleyGraph (DihedralGroup 4) (dihedralTalebiBSet 4 1) ≃g
      completeBipartiteGraph (Fin 4) (Fin 4) :=
  dihedralTalebiBSet_four_one_eq_allReflections ▸
    cayleyGraphDihedralAllReflectionsIsoCompleteBipartiteFin (by decide)

/-- Nonemptiness of the graph isomorphism $\mathrm{Cay}(D_8; C) \simeq_g K_{4, 4}$ for
$n = 4, k = 1$. -/
theorem nonempty_cayleyGraph_dihedralTalebiBSet_four_one_iso_completeBipartite :
    Nonempty (cayleyGraph (DihedralGroup 4) (dihedralTalebiBSet 4 1) ≃g
      completeBipartiteGraph (Fin 4) (Fin 4)) :=
  ⟨cayleyGraph_dihedralTalebiBSet_four_one_iso_completeBipartite⟩

end Papers.arxiv_2102_10876

end
