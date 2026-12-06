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
public import Papers.arxiv_2102_10876.Decomposition
public import PaperLib.NumberTheory.Diophantine.ConsecutivePowers
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.Bertrand

/-!
# The New Klein-Four Tetravalent Dihedral Family and Infinite Counterexample Construction

Complete formalization of Proposition 4.7 (``), Lemma 4.8 (``), and
Proposition 4.9 (``) of Behnam Khosravi and Cheryl E. Praeger, *Normal
edge-transitive Cayley graphs and Frattini-like subgroups* (`arXiv:2102.10876v1`), under standard
Lean axioms.

For the third four-element dihedral connection-set family $C = \{b, ba^i, ba^j, ba^k\} \subseteq
D_{2n}$ (`dihedralNewSet n i j k`) satisfying `IsNewFamilyWitness n i j k ℓ m`:
* When $n$ is even, $n / 2 \notin \{i, j, k\}$ (`half_ne_of_isNewFamilyWitness`,
  `half_notMem_of_isNewFamilyWitness`), complementing $|C| = 4$ (`natCard_dihedralNewSet`) and
  $C \in \mathcal{T}(D_{2n})$ (`isTransitiveGenSet_dihedralNewSet`).
* The setwise stabilizer $A_0 = \mathrm{Aut}(D_{2n}; C)$ satisfies $A_0 \cap \langle \varphi \rangle
  = \bot$ (`autSetStab_dihedralNewSet_inf_phi_eq_bot`), is abelian
  (`autSetStab_dihedralNewSet_comm`), equals $\langle \tau_\ell \varphi^i, \tau_m \varphi^j \rangle$
  (`autSetStab_dihedralNewSet`), and is isomorphic to $\mathbb{Z}_2 \times \mathbb{Z}_2$
  (`autSetStab_dihedralNewSet_mulEquiv_kleinFour`, `isKleinFour_autSetStab_dihedralNewSet`).
* No $\mathrm{Aut}(D_{2n})$-image $\sigma(C)$ belongs to either of Talebi's two families
  (`not_isTalebiSet_image_dihedralNewSet`, `not_isTalebiSet_image_of_isNewFamilySet`).
* Using Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`), there are infinitely many odd
  primes that are not Mersenne primes (`infinite_odd_primes_not_isMersennePrime`), and every such
  prime $p$ with an odd prime divisor $q \mid p + 1$ yields a valid witness on $D_{4pq}$ with
  $n = 2pq$ (`isNewFamilyWitness_two_mul_primes`), giving infinitely many dihedral orders admitting
  tetravalent normal edge-transitive Cayley graphs outside Talebi's families
  (`infinite_isNewFamilySet`).

## Main declarations

* **Half-order avoidance**:
  `Papers.arxiv_2102_10876.half_ne_of_isNewFamilyWitness`,
  `Papers.arxiv_2102_10876.half_notMem_of_isNewFamilyWitness`,
  `Papers.arxiv_2102_10876.card_and_transitive_and_half_notMem_dihedralNewSet`.
* **Klein-four stabilizer and non-equivalence to Talebi sets**:
  `Papers.arxiv_2102_10876.autSetStab_dihedralNewSet_inf_phi_eq_bot`,
  `Papers.arxiv_2102_10876.autSetStab_dihedralNewSet_comm`,
  `Papers.arxiv_2102_10876.autSetStab_dihedralNewSet`,
  `Papers.arxiv_2102_10876.autSetStab_dihedralNewSet_mulEquiv_kleinFour`,
  `Papers.arxiv_2102_10876.nonempty_autSetStab_dihedralNewSet_mulEquiv_kleinFour`,
  `Papers.arxiv_2102_10876.isKleinFour_autSetStab_dihedralNewSet`,
  `Papers.arxiv_2102_10876.not_isTalebiSet_image_dihedralNewSet`,
  `Papers.arxiv_2102_10876.not_isTalebiSet_image_of_isNewFamilySet`.
* **Non-Mersenne primes and infinite counterexample family**:
  `Papers.arxiv_2102_10876.infinite_odd_primes_not_isMersennePrime`,
  `Papers.arxiv_2102_10876.infinite_odd_primes_not_mersenne`,
  `Papers.arxiv_2102_10876.exists_odd_prime_dvd_succ_of_not_isMersennePrime`,
  `Papers.arxiv_2102_10876.not_isMersennePrime_of_odd_prime_dvd_succ`,
  `Papers.arxiv_2102_10876.isNewFamilyWitness_two_mul_primes`,
  `Papers.arxiv_2102_10876.isNewFamilySet_two_mul_primes`,
  `Papers.arxiv_2102_10876.exists_isNewFamilySet_of_not_isMersennePrime`,
  `Papers.arxiv_2102_10876.isRegularOfDegree_cayleyGraph_dihedralNewSet`,
  `Papers.arxiv_2102_10876.infinite_isNewFamilySet`.

## Source correspondence

Corresponds to `main.tex`:
* Proposition 4.7 (``, lines 723–768).
* Subsection 4.2, Lemma 4.8 (``, lines 824–835).
* Subsection 4.2, Proposition 4.9 (``, lines 837–861).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_10876

/-! ### 1. Half-Order Avoidance for the New Family -/

private lemma two_dvd_of_coprime_of_one_lt_gcd_two_mul {x y : ℕ} (hxy : Nat.Coprime x y)
    (hy : 1 < Nat.gcd y (2 * x)) : 2 ∣ y := by
  set g := Nat.gcd y (2 * x)
  have hp : g.minFac.Prime := Nat.minFac_prime (by omega)
  have hpg : g.minFac ∣ g := Nat.minFac_dvd g
  have hpy : g.minFac ∣ y := dvd_trans hpg (Nat.gcd_dvd_left y (2 * x))
  have hp2x : g.minFac ∣ 2 * x := dvd_trans hpg (Nat.gcd_dvd_right y (2 * x))
  rcases hp.dvd_mul.mp hp2x with hp2 | hpx
  · rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with h1 | h2
    · exact absurd h1 hp.ne_one
    · rwa [h2] at hpy
  · exact absurd (hxy.gcd_eq_one ▸ Nat.dvd_gcd hpx hpy) hp.not_dvd_one

private lemma ne_two_mul_of_coprime_triple {n x y z : ℕ} (hn_eq : n = 2 * x)
    (hxy : Nat.Coprime x y) (hxz : Nat.Coprime x z) (hyz : Nat.Coprime y z)
    (hy : 1 < Nat.gcd y n) (hz : 1 < Nat.gcd z n) : False := by
  subst hn_eq
  have hy2 : 2 ∣ y := two_dvd_of_coprime_of_one_lt_gcd_two_mul hxy hy
  have hz2 : 2 ∣ z := two_dvd_of_coprime_of_one_lt_gcd_two_mul hxz hz
  exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) hy2 hz2 hyz

/-- Under `IsNewFamilyWitness n i j k ℓ m`, if $n$ is even then $n / 2$ differs from each of
$i, j, k$. -/
theorem half_ne_of_isNewFamilyWitness {n i j k ℓ m : ℕ} (h : IsNewFamilyWitness n i j k ℓ m)
    (heven : Even n) : n / 2 ≠ i ∧ n / 2 ≠ j ∧ n / 2 ≠ k := by
  obtain ⟨x, rfl⟩ := heven
  have hdiv : (x + x) / 2 = x := by omega
  have h2x : x + x = 2 * x := by omega
  rcases h with ⟨_, _, ⟨hij, hik, hjk⟩, ⟨hgi, hgj, hgk⟩, _⟩
  rw [hdiv]
  refine ⟨fun hxi ↦ ?_, fun hxj ↦ ?_, fun hxk ↦ ?_⟩
  · subst hxi; exact ne_two_mul_of_coprime_triple h2x hij hik hjk hgj hgk
  · subst hxj; exact ne_two_mul_of_coprime_triple h2x hij.symm hjk hik hgi hgk
  · subst hxk; exact ne_two_mul_of_coprime_triple h2x hik.symm hjk.symm hij hgi hgj

/-- Set-nonmembership form $n / 2 \notin \{i, j, k\}$ when `Even n` and
`IsNewFamilyWitness n i j k ℓ m`. -/
theorem half_notMem_of_isNewFamilyWitness {n i j k ℓ m : ℕ} (h : IsNewFamilyWitness n i j k ℓ m)
    (heven : Even n) : n / 2 ∉ ({i, j, k} : Set ℕ) := by
  obtain ⟨hi, hj, hk⟩ := half_ne_of_isNewFamilyWitness h heven
  simp [hi, hj, hk]

/-- Combined cardinality, transitivity, and half-order avoidance properties for
`dihedralNewSet n i j k`. -/
theorem card_and_transitive_and_half_notMem_dihedralNewSet {n i j k ℓ m : ℕ}
    (h : IsNewFamilyWitness n i j k ℓ m) :
    Nat.card ↥(dihedralNewSet n i j k) = 4 ∧
      IsTransitiveGenSet (dihedralNewSet n i j k) ∧
      (Even n → n / 2 ∉ ({i, j, k} : Set ℕ)) :=
  ⟨natCard_dihedralNewSet h, isTransitiveGenSet_dihedralNewSet h,
    half_notMem_of_isNewFamilyWitness h⟩

/-! ### 2. Trivial Intersection with Translations and Klein-Four Setwise Stabilizer -/

private lemma distinct_four_zmod_of_newFamilyWitness {n i j k ℓ m : ℕ}
    (h : IsNewFamilyWitness n i j k ℓ m) :
    (i : ZMod n) ≠ 0 ∧ (j : ZMod n) ≠ 0 ∧ (k : ZMod n) ≠ 0 ∧
      (i : ZMod n) ≠ (j : ZMod n) ∧ (i : ZMod n) ≠ (k : ZMod n) ∧ (j : ZMod n) ≠ (k : ZMod n) := by
  rcases h with ⟨hn, ⟨hi1, hin, hj1, hjn, hk1, hkn⟩, ⟨hij, hik, hjk⟩, _⟩
  have : NeZero n := ⟨by omega⟩
  have hnz : ∀ {a : ℕ}, 1 < a → a < n → (a : ZMod n) ≠ 0 := fun {a} ha1 han h0 ↦
    absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff a n).mp h0)) (by omega)
  have hne : ∀ {a b : ℕ}, 1 < a → a < n → b < n → Nat.Coprime a b →
      (a : ZMod n) ≠ (b : ZMod n) := fun {a b} ha1 han hbn hcop heq ↦ by
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt han, ZMod.val_natCast_of_lt hbn] at hv
    subst hv; have := hcop.gcd_eq_one; rw [Nat.gcd_self] at this; omega
  exact ⟨hnz hi1 hin, hnz hj1 hjn, hnz hk1 hkn,
    hne hi1 hin hjn hij, hne hi1 hin hkn hik, hne hj1 hjn hkn hjk⟩

private lemma triple_subset_of_three_distinct {α : Type*} {a₁ a₂ a₃ x₁ x₂ x₃ : α}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hx1 : x₁ = a₁ ∨ x₁ = a₂ ∨ x₁ = a₃)
    (hx2 : x₂ = a₁ ∨ x₂ = a₂ ∨ x₂ = a₃)
    (hx3 : x₃ = a₁ ∨ x₃ = a₂ ∨ x₃ = a₃) :
    ∀ y, (y = a₁ ∨ y = a₂ ∨ y = a₃) → (y = x₁ ∨ y = x₂ ∨ y = x₃) := by
  intro y hy
  rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h2 | h2 | h2 <;>
    rcases hx3 with h3 | h3 | h3
  all_goals
    try exact absurd h2.symm h12
    try exact absurd h3.symm h13
    try exact absurd (h2.trans h3.symm) h23
  all_goals
    rcases hy with rfl | rfl | rfl <;> simp [h2, h3]

/-- For `dihedralNewSet n i j k`, the setwise stabilizer $\mathrm{Aut}(D_{2n}; C)$ intersects the
translation subgroup $\langle \varphi \rangle$ trivially. -/
theorem autSetStab_dihedralNewSet_inf_phi_eq_bot {n i j k ℓ m : ℕ}
    (h : IsNewFamilyWitness n i j k ℓ m) :
    autSetStab (DihedralGroup n) (dihedralNewSet n i j k) ⊓ dihedralPhiSubgroup n = ⊥ := by
  rw [eq_bot_iff]
  rintro σ ⟨hσC, hσPhi⟩
  rw [Subgroup.mem_bot]
  obtain ⟨u, rfl⟩ := mem_dihedralPhiSubgroup_iff.mp hσPhi
  suffices hu0 : u = 0 by rw [hu0, dihedralAffAut_one]
  by_contra hu0
  have hn5 : 5 ≤ n := h.1
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hi0, hj0, hk0, hij_ne, hik_ne, hjk_ne⟩ := distinct_four_zmod_of_newFamilyWitness h
  set S : Set (ZMod n) := {0, (i : ZMod n), (j : ZMod n), (k : ZMod n)}
  have hmemS : ∀ z : ZMod n, z ∈ S ↔ DihedralGroup.sr z ∈ dihedralNewSet n i j k := fun z ↦ by
    simp [S, mem_dihedralNewSet_iff]
  have hstep : ∀ z ∈ S, z + u ∈ S := fun z hz ↦ by
    rw [hmemS] at hz ⊢
    have himg := apply_mem_of_mem_autSetStab hσC hz
    simpa [dihedralAffAut_sr, add_comm] using himg
  have h0S : (0 : ZMod n) ∈ S := Or.inl rfl
  have huS : u ∈ S := by simpa using hstep 0 h0S
  have h2uS : u + u ∈ S := hstep u huS
  have h3uS : u + u + u ∈ S := hstep (u + u) h2uS
  have h4uS : u + u + u + u ∈ S := hstep (u + u + u) h3uS
  have hmem_triple : ∀ {z : ZMod n}, z ∈ S → z ≠ 0 →
      z = (i : ZMod n) ∨ z = (j : ZMod n) ∨ z = (k : ZMod n) := by
    rintro z (rfl | h1 | h2 | h3) hne
    · exact absurd rfl hne
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  by_cases h2u : u + u = 0
  · have h2u_nat : ((2 * u.val : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_mul, Nat.cast_two, ZMod.natCast_zmod_val]; linear_combination h2u
    have hu_pos : 0 < u.val := Nat.pos_of_ne_zero fun hval0 ↦ hu0 ((ZMod.val_eq_zero u).mp hval0)
    have hu_lt : u.val < n := u.val_lt
    obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff (2 * u.val) n).mp h2u_nat
    have ht0 : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ht; omega
    have ht2 : t < 2 := lt_of_mul_lt_mul_left
      (calc n * t = 2 * u.val := ht.symm
        _ < n * 2 := by omega) (Nat.zero_le n)
    have ht1 : t = 1 := by omega
    subst ht1
    rw [mul_one] at ht
    have heven : Even n := ⟨u.val, by omega⟩
    have hu_half : u.val = n / 2 := by omega
    have hnotMem := half_notMem_of_isNewFamilyWitness h heven
    rcases hmem_triple huS hu0 with hui | huj | huk
    · have hv := congrArg ZMod.val hui
      rw [ZMod.val_natCast_of_lt h.2.1.2.1, hu_half] at hv
      exact hnotMem (Or.inl hv)
    · have hv := congrArg ZMod.val huj
      rw [ZMod.val_natCast_of_lt h.2.1.2.2.2.1, hu_half] at hv
      exact hnotMem (Or.inr (Or.inl hv))
    · have hv := congrArg ZMod.val huk
      rw [ZMod.val_natCast_of_lt h.2.1.2.2.2.2.2, hu_half] at hv
      exact hnotMem (Or.inr (Or.inr hv))
  · have hu_ne_2u : u ≠ u + u := fun heq ↦ hu0 (by linear_combination -heq)
    have h3u : u + u + u ≠ 0 := by
      intro h3u0
      have hnot_sub : ¬ ((i : ZMod n) ∈ ({u, u + u} : Set (ZMod n)) ∧
          (j : ZMod n) ∈ ({u, u + u} : Set (ZMod n)) ∧
          (k : ZMod n) ∈ ({u, u + u} : Set (ZMod n))) := by
        rintro ⟨hi_u | hi_2u, hj_u | hj_2u, hk_u | hk_2u⟩
        · exact hij_ne (hi_u.trans hj_u.symm)
        · exact hij_ne (hi_u.trans hj_u.symm)
        · exact hik_ne (hi_u.trans hk_u.symm)
        · exact hjk_ne (hj_2u.trans hk_2u.symm)
        · exact hjk_ne (hj_u.trans hk_u.symm)
        · exact hik_ne (hi_2u.trans hk_2u.symm)
        · exact hij_ne (hi_2u.trans hj_2u.symm)
        · exact hij_ne (hi_2u.trans hj_2u.symm)
      have hex_w : ∃ w : ZMod n, (w = (i : ZMod n) ∨ w = (j : ZMod n) ∨ w = (k : ZMod n)) ∧
          w ≠ u ∧ w ≠ u + u := by
        by_cases hi_in : (i : ZMod n) ∈ ({u, u + u} : Set (ZMod n))
        · by_cases hj_in : (j : ZMod n) ∈ ({u, u + u} : Set (ZMod n))
          · have hk_nin : (k : ZMod n) ∉ ({u, u + u} : Set (ZMod n)) := fun hk_in ↦
              hnot_sub ⟨hi_in, hj_in, hk_in⟩
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk_nin
            exact ⟨(k : ZMod n), Or.inr (Or.inr rfl), hk_nin.1, hk_nin.2⟩
          · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hj_in
            exact ⟨(j : ZMod n), Or.inr (Or.inl rfl), hj_in.1, hj_in.2⟩
        · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hi_in
          exact ⟨(i : ZMod n), Or.inl rfl, hi_in.1, hi_in.2⟩
      obtain ⟨w, hw_mem, hw_ne_u, hw_ne_2u⟩ := hex_w
      have hw_ne_0 : w ≠ 0 := by
        rcases hw_mem with rfl | rfl | rfl <;> assumption
      have hcov := triple_subset_of_three_distinct hu_ne_2u hw_ne_u.symm hw_ne_2u.symm
        (hmem_triple huS hu0) (hmem_triple h2uS h2u) hw_mem
      have hwS : w ∈ S := by
        rcases hw_mem with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      rcases hstep w hwS with hwu0 | hwui | hwuj | hwuk
      · exact hw_ne_2u (by linear_combination hwu0 - h3u0)
      · rcases hcov _ (Or.inl hwui) with h1 | h2 | h3
        · exact hw_ne_0 (by linear_combination h1)
        · exact hw_ne_u (by linear_combination h2)
        · exact hu0 (by linear_combination h3)
      · rcases hcov _ (Or.inr (Or.inl hwuj)) with h1 | h2 | h3
        · exact hw_ne_0 (by linear_combination h1)
        · exact hw_ne_u (by linear_combination h2)
        · exact hu0 (by linear_combination h3)
      · rcases hcov _ (Or.inr (Or.inr hwuk)) with h1 | h2 | h3
        · exact hw_ne_0 (by linear_combination h1)
        · exact hw_ne_u (by linear_combination h2)
        · exact hu0 (by linear_combination h3)
    have hu_ne_3u : u ≠ u + u + u := fun heq ↦ h2u (by linear_combination -heq)
    have h2u_ne_3u : u + u ≠ u + u + u := fun heq ↦ hu0 (by linear_combination -heq)
    have hcov := triple_subset_of_three_distinct hu_ne_2u hu_ne_3u h2u_ne_3u
      (hmem_triple huS hu0) (hmem_triple h2uS h2u) (hmem_triple h3uS h3u)
    have h4u0 : u + u + u + u = 0 := by
      by_contra h4u_ne
      rcases hcov _ (hmem_triple h4uS h4u_ne) with h1 | h2 | h3
      · exact h3u (by linear_combination h1)
      · exact h2u (by linear_combination h2)
      · exact hu0 (by linear_combination h3)
    have h4u_nat : ((4 * u.val : ℕ) : ZMod n) = 0 := by
      rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl]; push_cast
      rw [ZMod.natCast_zmod_val]; linear_combination h4u0
    have hu_pos : 0 < u.val := Nat.pos_of_ne_zero fun hval0 ↦ hu0 ((ZMod.val_eq_zero u).mp hval0)
    have hu_lt : u.val < n := u.val_lt
    obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff (4 * u.val) n).mp h4u_nat
    have ht0 : 0 < t := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ht; omega
    have ht4 : t < 4 := lt_of_mul_lt_mul_left
      (calc n * t = 4 * u.val := ht.symm
        _ < n * 4 := by omega) (Nat.zero_le n)
    have ht_ne_2 : t ≠ 2 := by
      rintro rfl
      have h2u_0 : ((2 * u.val : ℕ) : ZMod n) = 0 := by
        rw [show 2 * u.val = n by omega]; exact ZMod.natCast_self n
      rw [Nat.cast_mul, Nat.cast_two, ZMod.natCast_zmod_val] at h2u_0
      exact h2u (by linear_combination h2u_0)
    have h4_dvd_n : 4 ∣ n := by
      rcases (by omega : t = 1 ∨ t = 3) with rfl | rfl
      · exact ⟨u.val, by omega⟩
      · have hcop43 : Nat.Coprime 4 3 := by decide
        exact hcop43.dvd_of_dvd_mul_right ⟨u.val, by omega⟩
    obtain ⟨y, rfl⟩ := h4_dvd_n
    have hy_dvd_u : y ∣ u.val := by
      rcases (by omega : t = 1 ∨ t = 3) with rfl | rfl
      · exact ⟨1, by omega⟩
      · exact ⟨3, by omega⟩
    have hy_dvd_triple : ∀ z : ZMod (4 * y),
        (z = u ∨ z = u + u ∨ z = u + u + u) → y ∣ z.val := by
      rintro z (rfl | rfl | rfl)
      · exact hy_dvd_u
      · rw [ZMod.val_add]
        exact (Nat.dvd_mod_iff ⟨4, by ring⟩).mpr (dvd_add hy_dvd_u hy_dvd_u)
      · rw [ZMod.val_add, ZMod.val_add]
        have h12 : y ∣ (u.val + u.val) % (4 * y) :=
          (Nat.dvd_mod_iff ⟨4, by ring⟩).mpr (dvd_add hy_dvd_u hy_dvd_u)
        exact (Nat.dvd_mod_iff ⟨4, by ring⟩).mpr (dvd_add h12 hy_dvd_u)
    have hy_i : y ∣ i := by
      have hi_val : ((i : ZMod (4 * y))).val = i := ZMod.val_natCast_of_lt h.2.1.2.1
      rw [← hi_val]
      exact hy_dvd_triple _ (hcov _ (Or.inl rfl))
    have hy_j : y ∣ j := by
      have hj_val : ((j : ZMod (4 * y))).val = j := ZMod.val_natCast_of_lt h.2.1.2.2.2.1
      rw [← hj_val]
      exact hy_dvd_triple _ (hcov _ (Or.inr (Or.inl rfl)))
    exact Nat.not_coprime_of_dvd_of_dvd (by omega : 1 < y) hy_i hy_j h.2.2.1.1

/-- Elements of the setwise stabilizer $\mathrm{Aut}(D_{2n}; C)$ of `dihedralNewSet n i j k`
pairwise commute. -/
theorem autSetStab_dihedralNewSet_comm {n i j k ℓ m : ℕ} (h : IsNewFamilyWitness n i j k ℓ m)
    {σ τ : MulAut (DihedralGroup n)}
    (hσ : σ ∈ autSetStab (DihedralGroup n) (dihedralNewSet n i j k))
    (hτ : τ ∈ autSetStab (DihedralGroup n) (dihedralNewSet n i j k)) :
    σ * τ = τ * σ := by
  have hn3 : 3 ≤ n := by have := h.1; omega
  obtain ⟨u₁, b₁, rfl⟩ := exists_dihedralAffAut hn3 σ
  obtain ⟨u₂, b₂, rfl⟩ := exists_dihedralAffAut hn3 τ
  set c := dihedralAffAut n u₁ b₁ * dihedralAffAut n u₂ b₂ *
    (dihedralAffAut n u₁ b₁)⁻¹ * (dihedralAffAut n u₂ b₂)⁻¹
  have hc_stab : c ∈ autSetStab (DihedralGroup n) (dihedralNewSet n i j k) := by
    dsimp only [c]
    exact (autSetStab _ _).mul_mem
      ((autSetStab _ _).mul_mem ((autSetStab _ _).mul_mem hσ hτ) ((autSetStab _ _).inv_mem hσ))
      ((autSetStab _ _).inv_mem hτ)
  have hc_phi : c ∈ dihedralPhiSubgroup n := by
    have hu_unit : u₁ * u₂ * u₁⁻¹ * u₂⁻¹ = 1 := by
      rw [mul_right_comm u₁ u₂ u₁⁻¹, mul_inv_cancel, one_mul, mul_inv_cancel]
    have hc_aff : ∃ b : ZMod n, dihedralAffAut n (u₁ * u₂ * u₁⁻¹ * u₂⁻¹) b = c := by
      simp only [c, dihedralAffAut_inv, dihedralAffAut_mul]
      exact ⟨_, rfl⟩
    obtain ⟨b, hb⟩ := hc_aff
    rw [hu_unit] at hb
    exact mem_dihedralPhiSubgroup_iff.mpr ⟨b, hb⟩
  have hc1 : c = 1 := by
    have hmem : c ∈ autSetStab (DihedralGroup n) (dihedralNewSet n i j k) ⊓ dihedralPhiSubgroup n :=
      ⟨hc_stab, hc_phi⟩
    rwa [autSetStab_dihedralNewSet_inf_phi_eq_bot h, Subgroup.mem_bot] at hmem
  dsimp only [c] at hc1
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hc1)

private lemma newFamily_gen_spec {n i j k ℓ m : ℕ} (h : IsNewFamilyWitness n i j k ℓ m) :
    let σ₁ := dihedralAffAut n (ZMod.unitOfCoprime ℓ h.coprime_left) (i : ZMod n)
    let σ₂ := dihedralAffAut n (ZMod.unitOfCoprime m h.coprime_right) (j : ZMod n)
    σ₁ (DihedralGroup.sr 0) = DihedralGroup.sr (i : ZMod n) ∧
      σ₁ (DihedralGroup.sr (i : ZMod n)) = DihedralGroup.sr 0 ∧
      σ₁ (DihedralGroup.sr (j : ZMod n)) = DihedralGroup.sr (k : ZMod n) ∧
      σ₁ (DihedralGroup.sr (k : ZMod n)) = DihedralGroup.sr (j : ZMod n) ∧
      σ₂ (DihedralGroup.sr 0) = DihedralGroup.sr (j : ZMod n) ∧
      σ₂ (DihedralGroup.sr (j : ZMod n)) = DihedralGroup.sr 0 ∧
      σ₂ (DihedralGroup.sr (i : ZMod n)) = DihedralGroup.sr (k : ZMod n) ∧
      σ₂ (DihedralGroup.sr (k : ZMod n)) = DihedralGroup.sr (i : ZMod n) ∧
      σ₁ ∈ autSetStab (DihedralGroup n) (dihedralNewSet n i j k) ∧
      σ₂ ∈ autSetStab (DihedralGroup n) (dihedralNewSet n i j k) := by
  set σ₁ := dihedralAffAut n (ZMod.unitOfCoprime ℓ h.coprime_left) (i : ZMod n)
  set σ₂ := dihedralAffAut n (ZMod.unitOfCoprime m h.coprime_right) (j : ZMod n)
  have h1_0 : σ₁ (DihedralGroup.sr 0) = DihedralGroup.sr (i : ZMod n) := by simp [σ₁]
  have h1_i : σ₁ (DihedralGroup.sr (i : ZMod n)) = DihedralGroup.sr 0 := by
    simp only [σ₁, dihedralAffAut_sr, ZMod.coe_unitOfCoprime, DihedralGroup.sr.injEq]
    have h0 := (ZMod.natCast_eq_zero_iff (i * (ℓ + 1)) n).mpr
      (Nat.modEq_zero_iff_dvd.mp h.2.2.2.2.2.2.2.1)
    push_cast at h0; linear_combination h0
  have h1_j : σ₁ (DihedralGroup.sr (j : ZMod n)) = DihedralGroup.sr (k : ZMod n) := by
    simp only [σ₁, dihedralAffAut_sr, ZMod.coe_unitOfCoprime, DihedralGroup.sr.injEq]
    have hk := (ZMod.natCast_eq_natCast_iff k (j * ℓ + i) n).mpr h.2.2.2.2.2.2.1.1
    push_cast at hk; linear_combination -hk
  have h1_k : σ₁ (DihedralGroup.sr (k : ZMod n)) = DihedralGroup.sr (j : ZMod n) := by
    simp only [σ₁, dihedralAffAut_sr, ZMod.coe_unitOfCoprime, DihedralGroup.sr.injEq]
    have hj := (ZMod.natCast_eq_natCast_iff j (k * ℓ + i) n).mpr h.modEq_j
    push_cast at hj; linear_combination -hj
  have h2_0 : σ₂ (DihedralGroup.sr 0) = DihedralGroup.sr (j : ZMod n) := by simp [σ₂]
  have h2_j : σ₂ (DihedralGroup.sr (j : ZMod n)) = DihedralGroup.sr 0 := by
    simp only [σ₂, dihedralAffAut_sr, ZMod.coe_unitOfCoprime, DihedralGroup.sr.injEq]
    have h0 := (ZMod.natCast_eq_zero_iff (j * (m + 1)) n).mpr
      (Nat.modEq_zero_iff_dvd.mp h.2.2.2.2.2.2.2.2)
    push_cast at h0; linear_combination h0
  have h2_i : σ₂ (DihedralGroup.sr (i : ZMod n)) = DihedralGroup.sr (k : ZMod n) := by
    simp only [σ₂, dihedralAffAut_sr, ZMod.coe_unitOfCoprime, DihedralGroup.sr.injEq]
    have hk := (ZMod.natCast_eq_natCast_iff k (i * m + j) n).mpr h.2.2.2.2.2.2.1.2
    push_cast at hk; linear_combination -hk
  have h2_k : σ₂ (DihedralGroup.sr (k : ZMod n)) = DihedralGroup.sr (i : ZMod n) := by
    simp only [σ₂, dihedralAffAut_sr, ZMod.coe_unitOfCoprime, DihedralGroup.sr.injEq]
    have hi := (ZMod.natCast_eq_natCast_iff i (k * m + j) n).mpr h.modEq_i
    push_cast at hi; linear_combination -hi
  have h1_mem : σ₁ ∈ autSetStab (DihedralGroup n) (dihedralNewSet n i j k) := by
    rw [mem_autSetStab_iff]; ext x
    simp only [Set.mem_image, mem_dihedralNewSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
      exacts [Or.inr (Or.inl h1_0), Or.inl h1_i,
        Or.inr (Or.inr (Or.inr h1_j)), Or.inr (Or.inr (Or.inl h1_k))]
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨_, Or.inr (Or.inl rfl), h1_i⟩, ⟨_, Or.inl rfl, h1_0⟩,
        ⟨_, Or.inr (Or.inr (Or.inr rfl)), h1_k⟩, ⟨_, Or.inr (Or.inr (Or.inl rfl)), h1_j⟩]
  have h2_mem : σ₂ ∈ autSetStab (DihedralGroup n) (dihedralNewSet n i j k) := by
    rw [mem_autSetStab_iff]; ext x
    simp only [Set.mem_image, mem_dihedralNewSet_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
      exacts [Or.inr (Or.inr (Or.inl h2_0)), Or.inr (Or.inr (Or.inr h2_i)),
        Or.inl h2_j, Or.inr (Or.inl h2_k)]
    · rintro (rfl | rfl | rfl | rfl)
      exacts [⟨_, Or.inr (Or.inr (Or.inl rfl)), h2_j⟩, ⟨_, Or.inr (Or.inr (Or.inr rfl)), h2_k⟩,
        ⟨_, Or.inl rfl, h2_0⟩, ⟨_, Or.inr (Or.inl rfl), h2_i⟩]
  exact ⟨h1_0, h1_i, h1_j, h1_k, h2_0, h2_j, h2_i, h2_k, h1_mem, h2_mem⟩

/-- Exact setwise stabilizer $\mathrm{Aut}(D_{2n}; C) = \langle \tau_\ell \varphi^i,
\tau_m \varphi^j \rangle$ for `dihedralNewSet n i j k`. -/
theorem autSetStab_dihedralNewSet {n i j k ℓ m : ℕ} (h : IsNewFamilyWitness n i j k ℓ m) :
    autSetStab (DihedralGroup n) (dihedralNewSet n i j k) =
      Subgroup.closure
        {dihedralAffAut n (ZMod.unitOfCoprime ℓ h.coprime_left) (i : ZMod n),
          dihedralAffAut n (ZMod.unitOfCoprime m h.coprime_right) (j : ZMod n)} := by
  obtain ⟨h1_0, _, _, _, h2_0, _, h2_i, _, h1_mem, h2_mem⟩ := newFamily_gen_spec h
  set C := dihedralNewSet n i j k
  set σ₁ := dihedralAffAut n (ZMod.unitOfCoprime ℓ h.coprime_left) (i : ZMod n)
  set σ₂ := dihedralAffAut n (ZMod.unitOfCoprime m h.coprime_right) (j : ZMod n)
  set A := Subgroup.closure ({σ₁, σ₂} : Set (MulAut (DihedralGroup n)))
  have hAle : A ≤ autSetStab (DihedralGroup n) C :=
    (Subgroup.closure_le _).mpr (by rintro _ (rfl | rfl) <;> assumption)
  have htrans : ∀ c ∈ C, ∃ α ∈ A, α (DihedralGroup.sr 0) = c := by
    rintro c (rfl | rfl | rfl | rfl)
    · exact ⟨1, A.one_mem, rfl⟩
    · exact ⟨σ₁, Subgroup.subset_closure (Or.inl rfl), h1_0⟩
    · exact ⟨σ₂, Subgroup.subset_closure (Or.inr rfl), h2_0⟩
    · exact ⟨σ₂ * σ₁, A.mul_mem (Subgroup.subset_closure (Or.inr rfl))
        (Subgroup.subset_closure (Or.inl rfl)), by rw [MulAut.mul_apply, h1_0, h2_i]⟩
  refine le_antisymm (fun σ hσ ↦ ?_) hAle
  obtain ⟨α, hαA, hα0⟩ := htrans (σ (DihedralGroup.sr 0))
    (apply_mem_of_mem_autSetStab hσ (Or.inl rfl))
  set τ := α⁻¹ * σ
  have hτ_mem : τ ∈ autSetStab (DihedralGroup n) C :=
    (autSetStab _ _).mul_mem ((autSetStab _ _).inv_mem (hAle hαA)) hσ
  have hτ0 : τ (DihedralGroup.sr 0) = DihedralGroup.sr 0 := by
    rw [MulAut.mul_apply, ← hα0, MulAut.inv_apply_self]
  have hτ_eq_one : τ = 1 :=
    eq_one_of_mem_autSetStab_of_fix_genSet (isTransitiveGenSet_dihedralNewSet h).closure_eq_top
      fun c hc ↦ by
        obtain ⟨β, hβA, rfl⟩ := htrans c hc
        have hcomm := autSetStab_dihedralNewSet_comm h hτ_mem (hAle hβA)
        calc τ (β (DihedralGroup.sr 0)) = (τ * β) (DihedralGroup.sr 0) := rfl
          _ = (β * τ) (DihedralGroup.sr 0) := by rw [hcomm]
          _ = β (DihedralGroup.sr 0) := by rw [MulAut.mul_apply, hτ0]
  dsimp only [τ] at hτ_eq_one
  rwa [← inv_mul_eq_one.mp hτ_eq_one]

/-- Explicit multiplicative isomorphism
$\mathrm{Aut}(D_{2n}; C) \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \times
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ for `dihedralNewSet n i j k`. -/
noncomputable def autSetStab_dihedralNewSet_mulEquiv_kleinFour {n i j k ℓ m : ℕ}
    (h : IsNewFamilyWitness n i j k ℓ m) :
    autSetStab (DihedralGroup n) (dihedralNewSet n i j k) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2) := by
  have hA0 := autSetStab_dihedralNewSet h
  obtain ⟨h1_0, h1_i, h1_j, h1_k, h2_0, h2_j, h2_i, h2_k, h1_mem, h2_mem⟩ := newFamily_gen_spec h
  obtain ⟨hi0, hj0, hk0, _, _, _⟩ := distinct_four_zmod_of_newFamilyWitness h
  have hgenC := (isTransitiveGenSet_dihedralNewSet h).closure_eq_top
  set σ₁ := dihedralAffAut n (ZMod.unitOfCoprime ℓ h.coprime_left) (i : ZMod n)
  set σ₂ := dihedralAffAut n (ZMod.unitOfCoprime m h.coprime_right) (j : ZMod n)
  set A := Subgroup.closure ({σ₁, σ₂} : Set (MulAut (DihedralGroup n)))
  have hσ₁_sq : σ₁ ^ 2 = 1 :=
    eq_one_of_mem_autSetStab_of_fix_genSet hgenC fun c hc ↦ by
      rw [sq, MulAut.mul_apply]
      rcases mem_dihedralNewSet_iff.mp hc with rfl | rfl | rfl | rfl
      · rw [h1_0, h1_i]
      · rw [h1_i, h1_0]
      · rw [h1_j, h1_k]
      · rw [h1_k, h1_j]
  have hσ₂_sq : σ₂ ^ 2 = 1 :=
    eq_one_of_mem_autSetStab_of_fix_genSet hgenC fun c hc ↦ by
      rw [sq, MulAut.mul_apply]
      rcases mem_dihedralNewSet_iff.mp hc with rfl | rfl | rfl | rfl
      · rw [h2_0, h2_j]
      · rw [h2_i, h2_k]
      · rw [h2_j, h2_0]
      · rw [h2_k, h2_i]
  have hcomm : σ₁ * σ₂ = σ₂ * σ₁ := autSetStab_dihedralNewSet_comm h h1_mem h2_mem
  have h1_mod : ∀ a : ℕ, σ₁ ^ (a % 2) = σ₁ ^ a := fun a ↦ by
    conv_rhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul, hσ₁_sq, one_pow, one_mul]
  have h2_mod : ∀ a : ℕ, σ₂ ^ (a % 2) = σ₂ ^ a := fun a ↦ by
    conv_rhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul, hσ₂_sq, one_pow, one_mul]
  have hcomm_pow : ∀ a b : ℕ, Commute (σ₁ ^ a) (σ₂ ^ b) :=
    fun a b ↦ (Commute.pow_left hcomm a).pow_right b
  let f : Multiplicative (ZMod 2) × Multiplicative (ZMod 2) →* A :=
    { toFun := fun pq ↦ ⟨σ₁ ^ pq.1.toAdd.val * σ₂ ^ pq.2.toAdd.val,
        A.mul_mem (A.pow_mem (Subgroup.subset_closure (Or.inl rfl)) _)
          (A.pow_mem (Subgroup.subset_closure (Or.inr rfl)) _)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun pq₁ pq₂ ↦ Subtype.ext <| by
        change σ₁ ^ (pq₁.1.toAdd + pq₂.1.toAdd).val * σ₂ ^ (pq₁.2.toAdd + pq₂.2.toAdd).val =
          (σ₁ ^ pq₁.1.toAdd.val * σ₂ ^ pq₁.2.toAdd.val) *
            (σ₁ ^ pq₂.1.toAdd.val * σ₂ ^ pq₂.2.toAdd.val)
        rw [ZMod.val_add, ZMod.val_add, h1_mod, h2_mod, pow_add, pow_add]
        calc σ₁ ^ pq₁.1.toAdd.val * σ₁ ^ pq₂.1.toAdd.val *
              (σ₂ ^ pq₁.2.toAdd.val * σ₂ ^ pq₂.2.toAdd.val)
            = σ₁ ^ pq₁.1.toAdd.val * (σ₁ ^ pq₂.1.toAdd.val * σ₂ ^ pq₁.2.toAdd.val) *
                σ₂ ^ pq₂.2.toAdd.val := by group
          _ = (σ₁ ^ pq₁.1.toAdd.val * σ₂ ^ pq₁.2.toAdd.val) *
                (σ₁ ^ pq₂.1.toAdd.val * σ₂ ^ pq₂.2.toAdd.val) := by
                rw [(hcomm_pow _ _).eq]; group }
  have hf_inj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨x, y⟩ hxy
    rw [MonoidHom.mem_ker] at hxy
    have hval : (σ₁ ^ x.toAdd.val * σ₂ ^ y.toAdd.val) (DihedralGroup.sr 0) = DihedralGroup.sr 0 :=
      congrArg (fun σ : MulAut (DihedralGroup n) ↦ σ (DihedralGroup.sr 0))
        (congrArg Subtype.val hxy)
    have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hz2 x.toAdd with hx0 | hx1 <;> rcases hz2 y.toAdd with hy0 | hy1
    · exact Prod.ext (Multiplicative.toAdd.injective hx0) (Multiplicative.toAdd.injective hy0)
    · exfalso
      rw [hx0, hy1] at hval; change (σ₁ ^ 0 * σ₂ ^ 1) (DihedralGroup.sr 0) = _ at hval
      rw [pow_zero, pow_one, one_mul, h2_0] at hval
      exact hj0 (DihedralGroup.sr.inj hval)
    · exfalso
      rw [hx1, hy0] at hval; change (σ₁ ^ 1 * σ₂ ^ 0) (DihedralGroup.sr 0) = _ at hval
      rw [pow_one, pow_zero, mul_one, h1_0] at hval
      exact hi0 (DihedralGroup.sr.inj hval)
    · exfalso
      rw [hx1, hy1] at hval; change (σ₁ ^ 1 * σ₂ ^ 1) (DihedralGroup.sr 0) = _ at hval
      rw [pow_one, pow_one, hcomm, MulAut.mul_apply, h1_0, h2_i] at hval
      exact hk0 (DihedralGroup.sr.inj hval)
  have hf_surj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top, eq_top_iff]
    have hle : A ≤ (A.subtype.comp f).range := by
      rw [Subgroup.closure_le]
      rintro _ (rfl | rfl)
      · exact ⟨(Multiplicative.ofAdd 1, 1), by change σ₁ ^ 1 * σ₂ ^ 0 = σ₁; simp⟩
      · exact ⟨(1, Multiplicative.ofAdd 1), by change σ₁ ^ 0 * σ₂ ^ 1 = σ₂; simp⟩
    intro z _
    obtain ⟨w, hw⟩ := hle z.2
    exact ⟨w, Subtype.ext hw⟩
  exact (MulEquiv.subgroupCongr hA0).trans (MulEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm

/-- Nonemptiness of the isomorphism
$\mathrm{Aut}(D_{2n}; C) \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z}) \times
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ for `dihedralNewSet n i j k`. -/
theorem nonempty_autSetStab_dihedralNewSet_mulEquiv_kleinFour {n i j k ℓ m : ℕ}
    (h : IsNewFamilyWitness n i j k ℓ m) :
    Nonempty (autSetStab (DihedralGroup n) (dihedralNewSet n i j k) ≃*
      Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
  ⟨autSetStab_dihedralNewSet_mulEquiv_kleinFour h⟩

/-- The setwise stabilizer $\mathrm{Aut}(D_{2n}; C)$ of `dihedralNewSet n i j k` is a Klein
four-group (`IsKleinFour`). -/
theorem isKleinFour_autSetStab_dihedralNewSet {n i j k ℓ m : ℕ}
    (h : IsNewFamilyWitness n i j k ℓ m) :
    IsKleinFour (autSetStab (DihedralGroup n) (dihedralNewSet n i j k)) := by
  set e := autSetStab_dihedralNewSet_mulEquiv_kleinFour h
  refine ⟨?_, ?_⟩
  · rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_eq_fintype_card]; decide
  · have hdvd : Monoid.exponent (autSetStab (DihedralGroup n) (dihedralNewSet n i j k)) ∣ 2 :=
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

/-! ### 3. Non-Equivalence to Talebi's Families under $\mathrm{Aut}(D_{2n})$ -/

private lemma sr_zero_and_one_mem_of_isTalebiSet {n : ℕ} {D : Set (DihedralGroup n)}
    (hD : IsTalebiSet n D) : DihedralGroup.sr 0 ∈ D ∧ DihedralGroup.sr 1 ∈ D := by
  rcases hD with ⟨i', _, rfl⟩ | ⟨k', _, rfl⟩ <;> simp

private lemma not_one_lt_int_gcd_of_mul_eq_one {n : ℕ} [NeZero n] {y : ZMod n} {d : ℤ}
    (h : y * (d : ZMod n) = 1) : ¬ 1 < Int.gcd d n := by
  intro hgt
  set g := Int.gcd d n
  have hp : g.minFac.Prime := Nat.minFac_prime (by omega)
  have hpg : (g.minFac : ℤ) ∣ (g : ℤ) := Int.ofNat_dvd.mpr (Nat.minFac_dvd g)
  have hpd : (g.minFac : ℤ) ∣ d := dvd_trans hpg (Int.gcd_dvd_left d n)
  have hpn : (g.minFac : ℤ) ∣ (n : ℤ) := dvd_trans hpg (Int.gcd_dvd_right d n)
  have hdvd_sub : (n : ℤ) ∣ (y.val : ℤ) * d - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [ZMod.natCast_zmod_val, h, sub_self]
  have hp1 : (g.minFac : ℤ) ∣ 1 := by
    have h1 : (g.minFac : ℤ) ∣ (y.val : ℤ) * d := dvd_mul_of_dvd_right hpd _
    have h2 : (g.minFac : ℤ) ∣ (y.val : ℤ) * d - 1 := dvd_trans hpn hdvd_sub
    have hdiff : (1 : ℤ) = (y.val : ℤ) * d - ((y.val : ℤ) * d - 1) := by ring
    rw [hdiff]; exact dvd_sub h1 h2
  exact hp.not_dvd_one (Int.ofNat_dvd.mp hp1)

/-- For `IsNewFamilyWitness n i j k ℓ m` and every automorphism $\sigma \in \mathrm{Aut}(D_{2n})$,
the image $\sigma(C)$ does not belong to either of Talebi's two families (`IsTalebiSet`). -/
theorem not_isTalebiSet_image_dihedralNewSet {n i j k ℓ m : ℕ}
    (h : IsNewFamilyWitness n i j k ℓ m) (σ : MulAut (DihedralGroup n)) :
    ¬ IsTalebiSet n (σ '' dihedralNewSet n i j k) := by
  intro hT
  have hn5 : 5 ≤ n := h.1
  have : NeZero n := ⟨by omega⟩
  obtain ⟨y, u, rfl⟩ := exists_dihedralAffAut (by omega : 3 ≤ n) σ
  obtain ⟨h0_mem, h1_mem⟩ := sr_zero_and_one_mem_of_isTalebiSet hT
  have hex : ∀ z : ZMod n, DihedralGroup.sr z ∈ dihedralAffAut n y u '' dihedralNewSet n i j k →
      ∃ x : ℕ, (x = 0 ∨ x = i ∨ x = j ∨ x = k) ∧ (y : ZMod n) * (x : ZMod n) + u = z := by
    rintro z ⟨g, hg, hgz⟩
    rcases mem_dihedralNewSet_iff.mp hg with rfl | rfl | rfl | rfl <;> rw [dihedralAffAut_sr] at hgz
    · exact ⟨0, Or.inl rfl, by rw [Nat.cast_zero]; exact DihedralGroup.sr.inj hgz⟩
    · exact ⟨i, Or.inr (Or.inl rfl), DihedralGroup.sr.inj hgz⟩
    · exact ⟨j, Or.inr (Or.inr (Or.inl rfl)), DihedralGroup.sr.inj hgz⟩
    · exact ⟨k, Or.inr (Or.inr (Or.inr rfl)), DihedralGroup.sr.inj hgz⟩
  obtain ⟨x₀, hx₀, heq0⟩ := hex 0 h0_mem
  obtain ⟨x₁, hx₁, heq1⟩ := hex 1 h1_mem
  have hmul : (y : ZMod n) * (((x₁ : ℤ) - (x₀ : ℤ) : ℤ) : ZMod n) = 1 := by
    push_cast; linear_combination heq1 - heq0
  refine not_one_lt_int_gcd_of_mul_eq_one hmul ?_
  have hgi : 1 < Nat.gcd i n := h.2.2.2.1.1
  have hgj : 1 < Nat.gcd j n := h.2.2.2.1.2.1
  have hgk : 1 < Nat.gcd k n := h.2.2.2.1.2.2
  have hki := h.gcd_sub_ki
  have hjk := h.gcd_sub_jk
  have hij := h.gcd_sub_ij
  have hneg_gcd : ∀ a b : ℤ, Int.gcd (a - b) n = Int.gcd (b - a) n := fun a b ↦ by
    rw [Int.gcd, Int.gcd, show a - b = -(b - a) by ring, Int.natAbs_neg]
  rcases hx₀ with rfl | rfl | rfl | rfl <;> rcases hx₁ with rfl | rfl | rfl | rfl
  · simp; omega
  · simpa using hgi
  · simpa using hgj
  · simpa using hgk
  · rw [hneg_gcd]; simpa using hgi
  · simp; omega
  · rw [hneg_gcd, hij]; exact hgk
  · rw [hki]; exact hgj
  · rw [hneg_gcd]; simpa using hgj
  · rw [hij]; exact hgk
  · simp; omega
  · rw [hneg_gcd, hjk]; exact hgi
  · rw [hneg_gcd]; simpa using hgk
  · rw [hneg_gcd, hki]; exact hgj
  · rw [hjk]; exact hgi
  · simp; omega

/-- Existential-predicate form: no $\mathrm{Aut}(D_{2n})$-image of a set satisfying
`IsNewFamilySet n C` belongs to `IsTalebiSet n`. -/
theorem not_isTalebiSet_image_of_isNewFamilySet {n : ℕ} {C : Set (DihedralGroup n)}
    (hC : IsNewFamilySet n C) (σ : MulAut (DihedralGroup n)) :
    ¬ IsTalebiSet n (σ '' C) := by
  obtain ⟨i, j, k, ℓ, m, hw, rfl⟩ := hC
  exact not_isTalebiSet_image_dihedralNewSet hw σ

/-! ### 4. Mersenne Primes and Infinitely Many Odd Non-Mersenne Primes -/

private lemma nat_isMersennePrime_iff_mersenne {p : ℕ} :
    Nat.IsMersennePrime p ↔ p.Prime ∧ ∃ r : ℕ, p = mersenne r := by
  rw [Nat.isMersennePrime_iff]
  refine and_congr_right fun hp ↦ ⟨fun ⟨r, _, hr⟩ ↦ ⟨r, hr⟩, fun ⟨r, hr⟩ ↦ ?_⟩
  refine ⟨r, Nat.pos_of_ne_zero fun hr0 ↦ ?_, hr⟩
  rw [hr0, mersenne_zero] at hr
  exact hp.ne_zero hr

/-- There are infinitely many odd primes that are not Mersenne primes. -/
theorem infinite_odd_primes_not_isMersennePrime :
    {p : ℕ | p.Prime ∧ Odd p ∧ ¬ Nat.IsMersennePrime p}.Infinite := by
  have hex : ∀ m : ℕ, ∃ p : ℕ, p.Prime ∧ mersenne (m + 2) < p ∧ p ≤ 2 * mersenne (m + 2) :=
    fun m ↦ Nat.exists_prime_lt_and_le_two_mul (mersenne (m + 2))
      (Nat.ne_zero_of_lt (mersenne_pos.mpr (by omega)))
  choose f hf_prime hf_gt hf_le using hex
  have hf_lt_succ : ∀ m : ℕ, f m < mersenne (m + 3) := fun m ↦ by
    have hsucc : mersenne (m + 3) = 2 * mersenne (m + 2) + 1 := mersenne_succ (m + 2)
    have := hf_le m; omega
  have hf_strict : StrictMono f :=
    strictMono_nat_of_lt_succ fun m ↦ lt_trans (hf_lt_succ m) (hf_gt (m + 1))
  refine Set.infinite_of_injective_forall_mem hf_strict.injective fun m ↦ ?_
  have hm2 : 3 ≤ mersenne (m + 2) := by
    have hle : mersenne 2 ≤ mersenne (m + 2) := mersenne_le_mersenne.mpr (by omega)
    have h2 : mersenne 2 = 3 := rfl
    omega
  have hp_gt : 3 < f m := lt_of_le_of_lt hm2 (hf_gt m)
  refine ⟨hf_prime m, (hf_prime m).odd_of_ne_two (by omega), fun hM ↦ ?_⟩
  obtain ⟨_, r, hr_eq⟩ := nat_isMersennePrime_iff_mersenne.mp hM
  have h1 : m + 2 < r := mersenne_lt_mersenne.mp (hr_eq ▸ hf_gt m)
  have h2 : r < m + 3 := mersenne_lt_mersenne.mp (hr_eq ▸ hf_lt_succ m)
  omega

/-- Direct `mersenne`-formulation of the infinitude of odd non-Mersenne primes. -/
theorem infinite_odd_primes_not_mersenne :
    {p : ℕ | p.Prime ∧ Odd p ∧ ¬ ∃ r : ℕ, p = mersenne r}.Infinite := by
  refine Set.Infinite.mono ?_ infinite_odd_primes_not_isMersennePrime
  rintro p ⟨hp, hodd, hnm⟩
  exact ⟨hp, hodd, fun hex ↦ hnm (nat_isMersennePrime_iff_mersenne.mpr ⟨hp, hex⟩)⟩

/-! ### 5. Explicit Infinite Family on $D_{4pq}$ ($n = 2pq$) -/

private lemma eq_two_pow_of_forall_prime_dvd {M : ℕ} (hM : 0 < M)
    (h : ∀ q : ℕ, q.Prime → q ∣ M → q = 2) : ∃ r : ℕ, M = 2 ^ r := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    rcases (by omega : M = 1 ∨ 1 < M) with rfl | hgt1
    · exact ⟨0, rfl⟩
    · have hq_prime : M.minFac.Prime := Nat.minFac_prime (by omega)
      have hq_dvd : M.minFac ∣ M := Nat.minFac_dvd M
      have h2_dvd : 2 ∣ M := h M.minFac hq_prime hq_dvd ▸ hq_dvd
      obtain ⟨M', rfl⟩ := h2_dvd
      obtain ⟨r, rfl⟩ := ih M' (by omega) (by omega) fun q hqp hqM' ↦
        h q hqp (dvd_mul_of_dvd_right hqM' 2)
      exact ⟨r + 1, by rw [pow_succ']⟩

/-- Every prime $p$ that is not a Mersenne prime admits an odd prime divisor $q \mid p + 1$. -/
theorem exists_odd_prime_dvd_succ_of_not_isMersennePrime {p : ℕ} (hp : p.Prime)
    (hnm : ¬ Nat.IsMersennePrime p) : ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ p + 1 := by
  by_contra hno
  push Not at hno
  have hall2 : ∀ q : ℕ, q.Prime → q ∣ p + 1 → q = 2 := fun q hqp hqd ↦ by
    by_contra hne2
    exact hno q hqp (hqp.odd_of_ne_two hne2) hqd
  obtain ⟨r, hr⟩ := eq_two_pow_of_forall_prime_dvd (Nat.succ_pos p) hall2
  exact hnm (nat_isMersennePrime_iff_mersenne.mpr ⟨hp, r, by rw [mersenne]; omega⟩)

/-- If an odd prime $q$ divides $p + 1$, then $p$ is not a Mersenne prime. -/
theorem not_isMersennePrime_of_odd_prime_dvd_succ {p q : ℕ} (hq : q.Prime) (hq_odd : Odd q)
    (hdvd : q ∣ p + 1) : ¬ Nat.IsMersennePrime p := by
  intro hM
  obtain ⟨_, r, rfl⟩ := nat_isMersennePrime_iff_mersenne.mp hM
  rw [succ_mersenne] at hdvd
  have hq2 : q ∣ 2 := hq.dvd_of_dvd_pow hdvd
  rcases (Nat.dvd_prime Nat.prime_two).mp hq2 with rfl | rfl
  · exact hq.ne_one rfl
  · obtain ⟨t, ht⟩ := hq_odd; omega

private lemma lt_of_odd_prime_dvd_succ {p q : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hq : q.Prime) (hq_odd : Odd q) (hdvd : q ∣ p + 1) : q < p := by
  have hp3 : 3 ≤ p := by obtain ⟨a, ha⟩ := hp_odd; have := hp.two_le; omega
  have hq3 : 3 ≤ q := by obtain ⟨b, hb⟩ := hq_odd; have := hq.two_le; omega
  obtain ⟨a, ha⟩ := hp_odd
  have hp1 : p + 1 = 2 * (a + 1) := by omega
  rw [hp1] at hdvd
  have hcop_q2 : Nat.Coprime q 2 := (Nat.coprime_primes hq Nat.prime_two).mpr
    (by obtain ⟨b, hb⟩ := hq_odd; omega)
  have hqa : q ∣ a + 1 := hcop_q2.dvd_of_dvd_mul_left hdvd
  have hle : q ≤ a + 1 := Nat.le_of_dvd (by omega) hqa
  omega

/-- For any odd prime $p$ and any odd prime divisor $q \mid p + 1$, the tuple
$(n, i, j, k, \ell, m) = (2pq, p, q, p + q, 2p + 1, 2pq - 2p - 1)$ satisfies
`IsNewFamilyWitness`. -/
theorem isNewFamilyWitness_two_mul_primes {p q : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hq : q.Prime) (hq_odd : Odd q) (hdvd : q ∣ p + 1) :
    IsNewFamilyWitness (2 * p * q) p q (p + q) (2 * p + 1) (2 * p * q - 2 * p - 1) := by
  have hp3 : 3 ≤ p := by obtain ⟨a, ha⟩ := hp_odd; have := hp.two_le; omega
  have hq3 : 3 ≤ q := by obtain ⟨b, hb⟩ := hq_odd; have := hq.two_le; omega
  have hqp : q < p := lt_of_odd_prime_dvd_succ hp hp_odd hq hq_odd hdvd
  have hp_ne_q : p ≠ q := by omega
  have hpq_cop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hp_ne_q
  set n := 2 * p * q
  have hn18 : 18 ≤ n := by dsimp [n]; nlinarith
  have : NeZero n := ⟨by omega⟩
  have hk_lt : p + q < n := by dsimp [n]; nlinarith
  have h2p3_le : 2 * p + 3 ≤ n := by dsimp [n]; nlinarith
  have hm_eq : 2 * p * q - 2 * p - 1 = n - (2 * p + 1) := by dsimp [n]; omega
  rw [hm_eq, isNewFamilyWitness_iff]
  obtain ⟨d, hd⟩ := hdvd
  have hn0 : (n : ZMod n) = 0 := ZMod.natCast_self n
  have hℓ_sq : ((2 * p + 1 : ℕ) : ZMod n) ^ 2 = 1 := by
    have hnat : (2 * p + 1) ^ 2 = n * (2 * d) + 1 := by dsimp [n]; linear_combination 4 * p * hd
    rw [← Nat.cast_pow, hnat, Nat.cast_add, Nat.cast_mul, hn0, zero_mul, zero_add, Nat.cast_one]
  have hm_cast : ((n - (2 * p + 1) : ℕ) : ZMod n) = -((2 * p + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by omega), hn0, zero_sub]
  have hp_ann : ((p * (2 * p + 1 + 1) : ℕ) : ZMod n) = 0 := by
    have hnat : p * (2 * p + 1 + 1) = n * d := by dsimp [n]; linear_combination 2 * p * hd
    rw [hnat, Nat.cast_mul, hn0, zero_mul]
  refine ⟨by omega, ⟨by omega, by dsimp [n]; nlinarith, by omega, by dsimp [n]; nlinarith,
      by omega, hk_lt⟩,
    ⟨hpq_cop, Nat.coprime_self_add_right.mpr hpq_cop,
      by rw [add_comm]; exact Nat.coprime_self_add_right.mpr hpq_cop.symm⟩,
    ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hdiv : p ∣ Nat.gcd p n := Nat.dvd_gcd dvd_rfl ⟨2 * q, by dsimp [n]; ring⟩
    have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) hdiv
    omega
  · have hdiv : q ∣ Nat.gcd q n := Nat.dvd_gcd dvd_rfl ⟨2 * p, by dsimp [n]; ring⟩
    have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) hdiv
    omega
  · obtain ⟨a, ha⟩ := hp_odd; obtain ⟨b, hb⟩ := hq_odd
    have hdiv : 2 ∣ Nat.gcd (p + q) n :=
      Nat.dvd_gcd ⟨a + b + 1, by omega⟩ ⟨p * q, by dsimp [n]; ring⟩
    have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) hdiv
    omega
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, hℓ_sq, Nat.cast_one]
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, hm_cast, neg_sq, hℓ_sq, Nat.cast_one]
  · intro h1
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  · intro h1
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
  · intro h1
    have hz : (((2 * p + 1) * (n - (2 * p + 1)) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) :=
      (ZMod.natCast_eq_natCast_iff _ _ n).mpr h1
    rw [Nat.cast_mul, hm_cast, mul_neg, ← sq, hℓ_sq, Nat.cast_one] at hz
    have h2_0 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination -hz
    have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 n).mp h2_0)
    omega
  · rw [← ZMod.natCast_eq_natCast_iff]
    have hnat : q * (2 * p + 1) + p = n + (p + q) := by dsimp [n]; ring
    rw [hnat]; simp only [Nat.cast_add, hn0, zero_add]
  · rw [← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_add, Nat.cast_mul, hm_cast]
    have hp0 : (p : ZMod n) * (2 * (p : ZMod n) + 1) + (p : ZMod n) = 0 := by
      have h := hp_ann
      push_cast at h
      linear_combination h
    push_cast; linear_combination hp0
  · exact Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff _ n).mp hp_ann)
  · refine Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff _ n).mp ?_)
    have hn_prod : 2 * (p : ZMod n) * (q : ZMod n) = 0 := by
      have h := hn0; dsimp only [n] at h; push_cast at h; exact h
    simp only [Nat.cast_mul, Nat.cast_add, hm_cast, Nat.cast_one]
    push_cast
    linear_combination -hn_prod

/-- For any odd prime $p$ and any odd prime divisor $q \mid p + 1$,
`dihedralNewSet (2 * p * q) p q (p + q)` satisfies `IsNewFamilySet (2 * p * q)`. -/
theorem isNewFamilySet_two_mul_primes {p q : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hq : q.Prime) (hq_odd : Odd q) (hdvd : q ∣ p + 1) :
    IsNewFamilySet (2 * p * q) (dihedralNewSet (2 * p * q) p q (p + q)) :=
  ⟨p, q, p + q, 2 * p + 1, 2 * p * q - 2 * p - 1,
    isNewFamilyWitness_two_mul_primes hp hp_odd hq hq_odd hdvd, rfl⟩

/-- Every odd non-Mersenne prime $p$ yields an odd prime divisor $q \mid p + 1$ for which
`dihedralNewSet (2 * p * q) p q (p + q)` belongs to the new Klein-four family. -/
theorem exists_isNewFamilySet_of_not_isMersennePrime {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hnm : ¬ Nat.IsMersennePrime p) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ p + 1 ∧
      IsNewFamilyWitness (2 * p * q) p q (p + q) (2 * p + 1) (2 * p * q - 2 * p - 1) ∧
      IsNewFamilySet (2 * p * q) (dihedralNewSet (2 * p * q) p q (p + q)) := by
  obtain ⟨q, hq, hq_odd, hdvd⟩ := exists_odd_prime_dvd_succ_of_not_isMersennePrime hp hnm
  exact ⟨q, hq, hq_odd, hdvd, isNewFamilyWitness_two_mul_primes hp hp_odd hq hq_odd hdvd,
    isNewFamilySet_two_mul_primes hp hp_odd hq hq_odd hdvd⟩

/-- Decidable membership in `dihedralNewSet n i j k`. -/
local instance instDecidablePredMemDihedralNewSet (n i j k : ℕ) :
    DecidablePred (· ∈ dihedralNewSet n i j k) :=
  fun x ↦ decidable_of_iff
    (x = DihedralGroup.sr 0 ∨ x = DihedralGroup.sr (i : ZMod n) ∨
      x = DihedralGroup.sr (j : ZMod n) ∨ x = DihedralGroup.sr (k : ZMod n))
    mem_dihedralNewSet_iff.symm

/-- Decidable adjacency on `cayleyGraph (DihedralGroup n) (dihedralNewSet n i j k)`. -/
local instance instDecidableRelCayleyGraphDihedralNewSet (n i j k : ℕ) :
    DecidableRel (cayleyGraph (DihedralGroup n) (dihedralNewSet n i j k)).Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ (v * u⁻¹ ∈ dihedralNewSet n i j k ∨ u * v⁻¹ ∈ dihedralNewSet n i j k))
    SimpleGraph.rightCayley_adj_iff_mul_inv.symm

/-- For `IsNewFamilyWitness n i j k ℓ m`, the Cayley graph
$\mathrm{Cay}(D_{2n}; \mathrm{dihedralNewSet}\, n\, i\, j\, k)$ is regular of degree $4$. -/
theorem isRegularOfDegree_cayleyGraph_dihedralNewSet {n i j k ℓ m : ℕ} [NeZero n]
    (h : IsNewFamilyWitness n i j k ℓ m) :
    (cayleyGraph (DihedralGroup n) (dihedralNewSet n i j k)).IsRegularOfDegree 4 := by
  have hdeg := isRegularOfDegree_cayleyGraph (isTransitiveGenSet_dihedralNewSet h).isInvClosedSet
  rwa [natCard_dihedralNewSet h] at hdeg

/-- Infinitely many dihedral parameters $n$ admit a four-valent normal edge-transitive Cayley graph
arising from `IsNewFamilySet n C` whose connection set has no $\mathrm{Aut}(D_{2n})$-image in
either of Talebi's families. -/
theorem infinite_isNewFamilySet :
    {n : ℕ | ∃ (C : Set (DihedralGroup n))
        (_ : (cayleyGraph (DihedralGroup n) C).LocallyFinite),
      IsNewFamilySet n C ∧
        (cayleyGraph (DihedralGroup n) C).IsRegularOfDegree 4 ∧
        IsNormalEdgeTransitiveCayley C ∧
        ∀ σ : MulAut (DihedralGroup n), ¬ IsTalebiSet n (σ '' C)}.Infinite := by
  classical
  let S : Set ℕ := {p : ℕ | p.Prime ∧ Odd p ∧ ¬ Nat.IsMersennePrime p}
  have hS_inf : S.Infinite := infinite_odd_primes_not_isMersennePrime
  have : Infinite ↥S := hS_inf.to_subtype
  have hchoose : ∀ x : ↥S, ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ x.1 + 1 :=
    fun x ↦ exists_odd_prime_dvd_succ_of_not_isMersennePrime x.2.1 x.2.2.2
  choose q hq_prime hq_odd hq_dvd using hchoose
  let g : ↥S → ℕ := fun x ↦ 2 * x.1 * q x
  have hg_inj : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    have hprod : x.1 * q x = y.1 * q y :=
      Nat.eq_of_mul_eq_mul_left zero_lt_two (by dsimp [g] at hxy; linear_combination hxy)
    have hqx_lt : q x < x.1 :=
      lt_of_odd_prime_dvd_succ x.2.1 x.2.2.1 (hq_prime x) (hq_odd x) (hq_dvd x)
    have hqy_lt : q y < y.1 :=
      lt_of_odd_prime_dvd_succ y.2.1 y.2.2.1 (hq_prime y) (hq_odd y) (hq_dvd y)
    have hxdvd : x.1 ∣ y.1 * q y := ⟨q x, by rw [← hprod, mul_comm]⟩
    rcases x.2.1.dvd_mul.mp hxdvd with hxy_dvd | hxq_dvd
    · exact ((Nat.Prime.dvd_iff_eq y.2.1 x.2.1.ne_one).mp hxy_dvd).symm
    · have hqy_eq_x : q y = x.1 :=
        (Nat.Prime.dvd_iff_eq (hq_prime y) x.2.1.ne_one).mp hxq_dvd
      have hydvd : y.1 ∣ x.1 * q x := ⟨q y, by rw [hprod, mul_comm]⟩
      rcases y.2.1.dvd_mul.mp hydvd with hyx_dvd | hyq_dvd
      · exact (Nat.Prime.dvd_iff_eq x.2.1 y.2.1.ne_one).mp hyx_dvd
      · have hqx_eq_y : q x = y.1 :=
          (Nat.Prime.dvd_iff_eq (hq_prime x) y.2.1.ne_one).mp hyq_dvd
        omega
  refine Set.infinite_of_injective_forall_mem hg_inj fun x ↦ ?_
  have hw := isNewFamilyWitness_two_mul_primes x.2.1 x.2.2.1 (hq_prime x) (hq_odd x) (hq_dvd x)
  have hT := isTransitiveGenSet_dihedralNewSet hw
  set n := g x
  set C := dihedralNewSet n x.1 (q x) (x.1 + q x)
  have : NeZero n := ⟨Nat.ne_zero_of_lt (lt_of_lt_of_le (by decide : 0 < 5) hw.1)⟩
  exact ⟨C, inferInstance, ⟨x.1, q x, x.1 + q x, 2 * x.1 + 1, n - 2 * x.1 - 1, hw, rfl⟩,
    isRegularOfDegree_cayleyGraph_dihedralNewSet hw,
    (isNormalEdgeTransitiveCayley_iff_isTransitiveGenSet hT.isInvClosedGenSet).mpr hT,
    not_isTalebiSet_image_dihedralNewSet hw⟩

end Papers.arxiv_2102_10876

end
