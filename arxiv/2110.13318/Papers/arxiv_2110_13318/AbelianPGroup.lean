module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "Generalizing the
   Lehmer's totient problem", arXiv:2110.13318, https://arxiv.org/abs/2110.13318. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteAbelian.HillarRhea
public import Mathlib.GroupTheory.PGroup

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Automorphism Group Order and Prime Non-Divisibility for Finite Abelian $p$-Groups

This module formalizes Theorem 2.1 and Corollary 2.2 of Marius Tărnăuceanu's *Generalizing the
Lehmer's totient problem* (`arXiv:2110.13318v1`) under standard Lean axioms, building on
`PaperLib.GroupTheory.FiniteAbelian.HillarRhea` and
`PaperLib.GroupTheory.FiniteAbelian.PrimaryUlm`:

1. **Automorphism cardinality of finite abelian $p$-groups (Theorem 2.1)**: 1-indexed
   equal-exponent block boundaries `blockMaxIdx` and `blockMinIdx` ($\max\{s \mid n_s = n_r\}$
   and $\min\{s \mid n_s = n_r\}$), equality with `AddCommGroup.hillarRheaMaxIdx` and
   `AddCommGroup.hillarRheaMinIdx` under monotonicity, and the three-product formula for both
   `AddAut` (`card_addAut_pi_zmod_prime_pow`) and `MulAut` (`card_mulAut_pi_zmod_prime_pow`,
   `card_mulAut_eq_of_mulEquiv_pi_zmod_prime_pow`).
2. **Prime non-divisibility criterion for finite abelian $p$-groups (Corollary 2.2)**:
   derivation from the three-product formula (`eq_one_of_not_dvd_card_addAut_pi_zmod_prime_pow`),
   sorted prime-power decomposition of finite abelian $p$-groups, repaired isomorphism
   characterizations under `[Nontrivial]` (`nonempty_addEquiv_zmod_prime_of_not_dvd_card_addAut`,
   `nonempty_mulEquiv_zmod_prime_of_not_dvd_card_mulAut`), unconditional equivalences including
   trivial groups, and the trivial-group counterexample (`PUnit`).

## Main declarations

- **Block indices and automorphism cardinality (Theorem 2.1)**:
  - `equalExponentIndices`, `equalExponentIndices_def`, `equalExponentIndices_nonempty`,
    `blockMaxIdx`, `blockMaxIdx_def`, `blockMinIdx`, `blockMinIdx_def`.
  - `blockMaxIdx_eq_hillarRheaMaxIdx`, `blockMinIdx_eq_hillarRheaMinIdx`,
    `one_le_blockMinIdx`, `blockMinIdx_le_blockMaxIdx`, `blockMaxIdx_le`, `blockMinIdx_le`,
    `card_addAut_pi_zmod_prime_pow`, `card_mulAut_pi_zmod_prime_pow`,
    `card_mulAut_eq_of_mulEquiv_pi_zmod_prime_pow`.
- **Finite abelian $p$-group criterion (Corollary 2.2)**:
  - `eq_one_of_not_dvd_card_addAut_pi_zmod_prime_pow`,
    `exists_monotone_pi_zmod_prime_pow_addEquiv_of_isAddPGroup`,
    `exists_monotone_pi_zmod_prime_pow_mulEquiv_of_isPGroup`.
  - `nonempty_addEquiv_zmod_prime_of_not_dvd_card_addAut`,
    `nonempty_mulEquiv_zmod_prime_of_not_dvd_card_mulAut`,
    `not_dvd_card_addAut_iff_subsingleton_or_nonempty_addEquiv`,
    `not_dvd_card_mulAut_iff_subsingleton_or_nonempty_mulEquiv`,
    `punit_isPGroup_and_not_dvd_card_mulAut_and_isEmpty_mulEquiv`.

## Source correspondence

- `main.tex` (`arXiv:2110.13318v1`):
  - Section 2, Theorem 2.1 (lines 83–91): `blockMaxIdx`, `blockMinIdx`,
    `card_addAut_pi_zmod_prime_pow`, `card_mulAut_pi_zmod_prime_pow`,
    `card_mulAut_eq_of_mulEquiv_pi_zmod_prime_pow`.
  - Section 2, Corollary 2.2 (lines 95–101): `eq_one_of_not_dvd_card_addAut_pi_zmod_prime_pow`,
    `nonempty_addEquiv_zmod_prime_of_not_dvd_card_addAut`,
    `nonempty_mulEquiv_zmod_prime_of_not_dvd_card_mulAut`,
    `not_dvd_card_addAut_iff_subsingleton_or_nonempty_addEquiv`,
    `not_dvd_card_mulAut_iff_subsingleton_or_nonempty_mulEquiv`,
    `punit_isPGroup_and_not_dvd_card_mulAut_and_isEmpty_mulEquiv`.

## Formalization Notes

Corollary 2.2 (lines 95–101) omits excluding the trivial $p$-group ($|G| = 1$, corresponding to
$k = 0$ empty product factors): `PUnit` is a finite abelian $p$-group with
$|\mathrm{Aut}(\mathrm{PUnit})| = 1$ (so $p \nmid |\mathrm{Aut}(\mathrm{PUnit})|$), yet
$\mathrm{PUnit} \not\cong \mathbb{Z}_p$. We prove the `[Nontrivial]`-repaired criteria, exact
unconditional equivalences, and the `PUnit` counterexample (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2110_13318

/-! ### 1. Equal-Exponent Block Boundaries and Automorphism Cardinality -/

section AutomorphismFormula

/-- The finite set of $1$-indexed coordinates $\{s + 1 \mid n(s) = n(r)\} \subseteq \{1, \dots, k\}$
whose exponent equals $n(r)$. -/
def equalExponentIndices {k : ℕ} (n : Fin k → ℕ) (r : Fin k) : Finset ℕ :=
  (Finset.univ.filter fun s : Fin k ↦ n s = n r).image fun s ↦ s.1 + 1

/-- Definitional expansion of `equalExponentIndices`. -/
theorem equalExponentIndices_def {k : ℕ} (n : Fin k → ℕ) (r : Fin k) :
    equalExponentIndices n r =
      (Finset.univ.filter fun s : Fin k ↦ n s = n r).image fun s ↦ s.1 + 1 := by rfl

/-- The set `equalExponentIndices n r` is always nonempty since $r + 1$ belongs to it. -/
theorem equalExponentIndices_nonempty {k : ℕ} (n : Fin k → ℕ) (r : Fin k) :
    (equalExponentIndices n r).Nonempty := by
  rw [equalExponentIndices_def]
  exact ⟨r.1 + 1, Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩, rfl⟩⟩

/-- The $1$-indexed upper block-boundary index $a_r = \max\{s + 1 \mid n(s) = n(r)\}$ for a
prime-power exponent tuple. -/
def blockMaxIdx {k : ℕ} (n : Fin k → ℕ) (r : Fin k) : ℕ :=
  (equalExponentIndices n r).max' (equalExponentIndices_nonempty n r)

/-- Definitional expansion of `blockMaxIdx`. -/
theorem blockMaxIdx_def {k : ℕ} (n : Fin k → ℕ) (r : Fin k) :
    blockMaxIdx n r =
      (equalExponentIndices n r).max' (equalExponentIndices_nonempty n r) := by rfl

/-- The $1$-indexed lower block-boundary index $b_r = \min\{s + 1 \mid n(s) = n(r)\}$ for a
prime-power exponent tuple. -/
def blockMinIdx {k : ℕ} (n : Fin k → ℕ) (r : Fin k) : ℕ :=
  (equalExponentIndices n r).min' (equalExponentIndices_nonempty n r)

/-- Definitional expansion of `blockMinIdx`. -/
theorem blockMinIdx_def {k : ℕ} (n : Fin k → ℕ) (r : Fin k) :
    blockMinIdx n r =
      (equalExponentIndices n r).min' (equalExponentIndices_nonempty n r) := by rfl

/-- For a monotone exponent tuple $n : \mathrm{Fin}\,k \to \mathbb{N}$, `blockMaxIdx n r` equals
`AddCommGroup.hillarRheaMaxIdx n r`. -/
theorem blockMaxIdx_eq_hillarRheaMaxIdx {k : ℕ} {n : Fin k → ℕ} (hn : Monotone n) (r : Fin k) :
    blockMaxIdx n r = AddCommGroup.hillarRheaMaxIdx n r := by
  refine le_antisymm ?_ ?_
  · rw [blockMaxIdx_def]
    refine Finset.max'_le _ _ _ fun m hm ↦ ?_
    rw [equalExponentIndices_def] at hm
    rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
    have hns : n s = n r := (Finset.mem_filter.mp hs).2
    exact (AddCommGroup.eq_iff_hillarRheaMinIdx_le_and_le_hillarRheaMaxIdx hn r s).mp hns |>.2
  · rw [blockMaxIdx_def]
    refine Finset.le_max' _ _ ?_
    rw [equalExponentIndices_def]
    have hr_le := AddCommGroup.le_hillarRheaMaxIdx_of_monotone hn r
    have hle := AddCommGroup.hillarRheaMaxIdx_le n r
    have hmin_le := AddCommGroup.hillarRheaMinIdx_le_hillarRheaMaxIdx_of_monotone hn r
    let s : Fin k := ⟨AddCommGroup.hillarRheaMaxIdx n r - 1, by omega⟩
    have hs1 : s.1 + 1 = AddCommGroup.hillarRheaMaxIdx n r := by dsimp [s]; omega
    have hns : n s = n r :=
      (AddCommGroup.eq_iff_hillarRheaMinIdx_le_and_le_hillarRheaMaxIdx hn r s).mpr
        ⟨by rw [hs1]; exact hmin_le, by rw [hs1]⟩
    exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hns⟩, hs1⟩

/-- For a monotone exponent tuple $n : \mathrm{Fin}\,k \to \mathbb{N}$, `blockMinIdx n r` equals
`AddCommGroup.hillarRheaMinIdx n r`. -/
theorem blockMinIdx_eq_hillarRheaMinIdx {k : ℕ} {n : Fin k → ℕ} (hn : Monotone n) (r : Fin k) :
    blockMinIdx n r = AddCommGroup.hillarRheaMinIdx n r := by
  refine le_antisymm ?_ ?_
  · rw [blockMinIdx_def]
    refine Finset.min'_le _ _ ?_
    rw [equalExponentIndices_def]
    have h1 := AddCommGroup.one_le_hillarRheaMinIdx n r
    have hle := AddCommGroup.hillarRheaMinIdx_le n r
    have hmin_le := AddCommGroup.hillarRheaMinIdx_le_hillarRheaMaxIdx_of_monotone hn r
    let s : Fin k := ⟨AddCommGroup.hillarRheaMinIdx n r - 1, by omega⟩
    have hs1 : s.1 + 1 = AddCommGroup.hillarRheaMinIdx n r := by dsimp [s]; omega
    have hns : n s = n r :=
      (AddCommGroup.eq_iff_hillarRheaMinIdx_le_and_le_hillarRheaMaxIdx hn r s).mpr
        ⟨by rw [hs1], by rw [hs1]; exact hmin_le⟩
    exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hns⟩, hs1⟩
  · rw [blockMinIdx_def]
    refine Finset.le_min' _ _ _ fun m hm ↦ ?_
    rw [equalExponentIndices_def] at hm
    rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
    have hns : n s = n r := (Finset.mem_filter.mp hs).2
    exact (AddCommGroup.eq_iff_hillarRheaMinIdx_le_and_le_hillarRheaMaxIdx hn r s).mp hns |>.1

/-- Every `blockMinIdx n r` satisfies $1 \le b_r$. -/
theorem one_le_blockMinIdx {k : ℕ} (n : Fin k → ℕ) (r : Fin k) :
    1 ≤ blockMinIdx n r := by
  have hmem := Finset.min'_mem _ (equalExponentIndices_nonempty n r)
  rw [← blockMinIdx_def, equalExponentIndices_def] at hmem
  rcases Finset.mem_image.mp hmem with ⟨s, _, hs⟩
  omega

/-- For every exponent tuple $n : \mathrm{Fin}\,k \to \mathbb{N}$ and index $r$,
$b_r \le a_r$. -/
theorem blockMinIdx_le_blockMaxIdx {k : ℕ} (n : Fin k → ℕ) (r : Fin k) :
    blockMinIdx n r ≤ blockMaxIdx n r := by
  rw [blockMinIdx_def, blockMaxIdx_def]
  exact Finset.min'_le _ _ (Finset.max'_mem _ (equalExponentIndices_nonempty n r))

/-- Every `blockMaxIdx n r` satisfies $a_r \le k$. -/
theorem blockMaxIdx_le {k : ℕ} (n : Fin k → ℕ) (r : Fin k) :
    blockMaxIdx n r ≤ k := by
  have hmem := Finset.max'_mem _ (equalExponentIndices_nonempty n r)
  rw [← blockMaxIdx_def, equalExponentIndices_def] at hmem
  rcases Finset.mem_image.mp hmem with ⟨s, _, hs⟩
  have hlt := s.isLt
  omega

/-- Every `blockMinIdx n r` satisfies $b_r \le k$. -/
theorem blockMinIdx_le {k : ℕ} (n : Fin k → ℕ) (r : Fin k) :
    blockMinIdx n r ≤ k :=
  (blockMinIdx_le_blockMaxIdx n r).trans (blockMaxIdx_le n r)

private def piMultiplicativeEquiv {ι : Type*} (A : ι → Type*) [∀ i, AddGroup (A i)] :
    (∀ i, Multiplicative (A i)) ≃* Multiplicative (∀ i, A i) where
  toFun f := Multiplicative.ofAdd fun i ↦ Multiplicative.toAdd (f i)
  invFun x i := Multiplicative.ofAdd (Multiplicative.toAdd x i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma card_mulAut_pi_multiplicative {ι : Type*} (A : ι → Type*) [∀ i, AddGroup (A i)] :
    Nat.card (MulAut (∀ i, Multiplicative (A i))) = Nat.card (AddAut (∀ i, A i)) := by
  have h1 : Nat.card (MulAut (∀ i, Multiplicative (A i))) =
      Nat.card (MulAut (Multiplicative (∀ i, A i))) :=
    Nat.card_congr (MulAut.congr (piMultiplicativeEquiv A)).toEquiv
  have h2 : Nat.card (AddAut (∀ i, A i)) = Nat.card (MulAut (Multiplicative (∀ i, A i))) :=
    Nat.card_congr (Multiplicative.ofAdd.trans (MulAutMultiplicative (∀ i, A i)).symm.toEquiv)
  exact h1.trans h2.symm

/-- Exact automorphism cardinality formula for a finite additive abelian $p$-group
$\prod_{i : \mathrm{Fin}\,k} \mathbb{Z}/p^{n_i}\mathbb{Z}$ with $1 \le n_0 \le \cdots \le n_{k-1}$:
$$|\mathrm{AddAut}(G)| = \left(\prod_{i} (p^{a_i} - p^i)\right)
  \left(\prod_{u} p^{n_u (k - a_u)}\right) \left(\prod_{v} p^{(n_v - 1)(k - b_v + 1)}\right).$$ -/
theorem card_addAut_pi_zmod_prime_pow {p k : ℕ} (hp : p.Prime) {n : Fin k → ℕ}
    (hn : Monotone n) (hpos : ∀ i, 1 ≤ n i) :
    Nat.card (AddAut (∀ i : Fin k, ZMod (p ^ n i))) =
      (∏ i : Fin k, (p ^ blockMaxIdx n i - p ^ i.1)) *
        (∏ u : Fin k, p ^ (n u * (k - blockMaxIdx n u))) *
        (∏ v : Fin k, p ^ ((n v - 1) * (k - blockMinIdx n v + 1))) := by
  rw [AddCommGroup.card_addAut_pi_zmod_prime_pow_hillarRhea hp hn hpos]
  congr 1
  · congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ by rw [blockMaxIdx_eq_hillarRheaMaxIdx hn i]
    · exact Finset.prod_congr rfl fun u _ ↦ by rw [blockMaxIdx_eq_hillarRheaMaxIdx hn u]
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hmin_le : AddCommGroup.hillarRheaMinIdx n v ≤ k := AddCommGroup.hillarRheaMinIdx_le n v
    rw [blockMinIdx_eq_hillarRheaMinIdx hn v]
    congr 2
    omega

/-- Exact automorphism cardinality formula for a finite multiplicative abelian $p$-group
$\prod_{i : \mathrm{Fin}\,k} \mathrm{Multiplicative}(\mathbb{Z}/p^{n_i}\mathbb{Z})$ with
$1 \le n_0 \le \cdots \le n_{k-1}$. -/
theorem card_mulAut_pi_zmod_prime_pow {p k : ℕ} (hp : p.Prime) {n : Fin k → ℕ}
    (hn : Monotone n) (hpos : ∀ i, 1 ≤ n i) :
    Nat.card (MulAut (∀ i : Fin k, Multiplicative (ZMod (p ^ n i)))) =
      (∏ i : Fin k, (p ^ blockMaxIdx n i - p ^ i.1)) *
        (∏ u : Fin k, p ^ (n u * (k - blockMaxIdx n u))) *
        (∏ v : Fin k, p ^ ((n v - 1) * (k - blockMinIdx n v + 1))) := by
  rw [card_mulAut_pi_multiplicative, card_addAut_pi_zmod_prime_pow hp hn hpos]

/-- Transported automorphism cardinality formula for any group multiplicatively isomorphic to
$\prod_{i : \mathrm{Fin}\,k} \mathrm{Multiplicative}(\mathbb{Z}/p^{n_i}\mathbb{Z})$. -/
theorem card_mulAut_eq_of_mulEquiv_pi_zmod_prime_pow {G : Type*} [Group G] {p k : ℕ}
    (hp : p.Prime) {n : Fin k → ℕ} (hn : Monotone n) (hpos : ∀ i, 1 ≤ n i)
    (e : G ≃* ∀ i : Fin k, Multiplicative (ZMod (p ^ n i))) :
    Nat.card (MulAut G) =
      (∏ i : Fin k, (p ^ blockMaxIdx n i - p ^ i.1)) *
        (∏ u : Fin k, p ^ (n u * (k - blockMaxIdx n u))) *
        (∏ v : Fin k, p ^ ((n v - 1) * (k - blockMinIdx n v + 1))) := by
  rw [Nat.card_congr (MulAut.congr e).toEquiv, card_mulAut_pi_zmod_prime_pow hp hn hpos]

end AutomorphismFormula

/-! ### 2. Finite Abelian $p$-Groups with $p \nmid |\mathrm{Aut}(G)|$ -/

section AbelianPGroupCorollary

/-- Core arithmetic step for the abelian $p$-group criterion: if $k \ge 1$, $n$ is monotone with
$1 \le n_i$, and $p \nmid |\mathrm{AddAut}(\prod_{i : \mathrm{Fin}\,k} \mathbb{Z}/p^{n_i}
\mathbb{Z})|$, then necessarily $k = 1$ and $n_i = 1$ for all $i$. -/
theorem eq_one_of_not_dvd_card_addAut_pi_zmod_prime_pow {p k : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) {n : Fin k → ℕ} (hn : Monotone n) (hpos : ∀ i, 1 ≤ n i)
    (hnd : ¬ p ∣ Nat.card (AddAut (∀ i : Fin k, ZMod (p ^ n i)))) :
    k = 1 ∧ ∀ i : Fin k, n i = 1 := by
  rw [card_addAut_pi_zmod_prime_pow hp hn hpos] at hnd
  have hn1 : ∀ i : Fin k, n i = 1 := by
    intro i
    by_contra hne
    have h2 : 2 ≤ n i := by have := hpos i; omega
    have hble : blockMinIdx n i ≤ k := blockMinIdx_le n i
    have hexp : 1 ≤ (n i - 1) * (k - blockMinIdx n i + 1) :=
      Nat.mul_pos (by omega) (by omega)
    have hp_pow : p ∣ p ^ ((n i - 1) * (k - blockMinIdx n i + 1)) :=
      dvd_pow_self p (by omega)
    have hpow_prod : p ^ ((n i - 1) * (k - blockMinIdx n i + 1)) ∣
        ∏ v : Fin k, p ^ ((n v - 1) * (k - blockMinIdx n v + 1)) :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact hnd (hp_pow.trans (hpow_prod.trans (dvd_mul_left _ _)))
  refine ⟨?_, hn1⟩
  have hn_eq : n = fun _ : Fin k ↦ 1 := funext hn1
  have ha_eq : ∀ i : Fin k, blockMaxIdx n i = k := fun i ↦ by
    rw [blockMaxIdx_eq_hillarRheaMaxIdx hn i, hn_eq, AddCommGroup.hillarRheaMaxIdx_const]
  have hprod1 : (∏ u : Fin k, p ^ (n u * (k - blockMaxIdx n u))) = 1 := by
    refine Finset.prod_eq_one fun u _ ↦ ?_
    rw [ha_eq u, Nat.sub_self, mul_zero, pow_zero]
  have hprod2 : (∏ v : Fin k, p ^ ((n v - 1) * (k - blockMinIdx n v + 1))) = 1 := by
    refine Finset.prod_eq_one fun v _ ↦ ?_
    rw [hn1 v, Nat.sub_self, zero_mul, pow_zero]
  have hfirst : ¬ p ∣ ∏ i : Fin k, (p ^ k - p ^ i.1) := by
    rwa [hprod1, hprod2, mul_one, mul_one,
      Finset.prod_congr rfl fun i _ ↦ by rw [ha_eq i]] at hnd
  by_contra hk1
  have hk2 : 2 ≤ k := by omega
  let i1 : Fin k := ⟨1, by omega⟩
  have hp_dvd_term : p ∣ p ^ k - p ^ i1.1 := by
    have hi1 : i1.1 = 1 := rfl
    rw [hi1, pow_one]
    exact Nat.dvd_sub (dvd_pow_self p (by omega)) dvd_rfl
  exact hfirst (hp_dvd_term.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i1)))

private lemma exists_monotone_pi_zmod_prime_pow_addEquiv_of_card_eq_pow
    {A : Type*} [AddCommGroup A] [Finite A] {p m : ℕ} (hp : p.Prime)
    (hcard : Nat.card A = p ^ m) :
    ∃ (k : ℕ) (n : Fin k → ℕ),
      Monotone n ∧ (∀ i, 1 ≤ n i) ∧
        Nonempty (A ≃+ ∀ i : Fin k, ZMod (p ^ n i)) := by
  classical
  obtain ⟨ι, q, e, _, hq, he, ⟨iso⟩⟩ := AddCommGroup.exists_pi_zmod_prime_pow_pos_addEquiv A
  let _ := Fintype.ofFinite ι
  have hqp : ∀ i : ι, q i = p := fun i ↦ by
    have : NeZero (q i ^ e i) := ⟨pow_ne_zero (e i) (hq i).ne_zero⟩
    have hdvd : q i ∣ Nat.card A := by
      have hcard' : Nat.card A = ∏ j : ι, q j ^ e j := by
        rw [Nat.card_congr iso.toEquiv, Nat.card_pi]
        exact Finset.prod_congr rfl fun j _ ↦ Nat.card_zmod _
      rw [hcard']
      exact (dvd_pow_self (q i) (he i).ne').trans
        (Finset.dvd_prod_of_mem (fun j ↦ q j ^ e j) (Finset.mem_univ i))
    rw [hcard] at hdvd
    exact (Nat.prime_dvd_prime_iff_eq (hq i) hp).mp ((hq i).dvd_of_dvd_pow hdvd)
  let equivFin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let e' : Fin (Fintype.card ι) → ℕ := fun j ↦ e (equivFin.symm j)
  let σ : Equiv.Perm (Fin (Fintype.card ι)) := Tuple.sort e'
  let n : Fin (Fintype.card ι) → ℕ := e' ∘ σ
  have hn_mono : Monotone n := Tuple.monotone_sort e'
  have hn_pos : ∀ j, 1 ≤ n j := fun j ↦ he (equivFin.symm (σ j))
  let reidx1 : (∀ i : ι, ZMod (p ^ e i)) ≃+ ∀ j : Fin (Fintype.card ι), ZMod (p ^ e' j) :=
    (RingEquiv.piCongrLeft' (fun i : ι ↦ ZMod (p ^ e i)) equivFin).toAddEquiv
  let reidx2 : (∀ j : Fin (Fintype.card ι), ZMod (p ^ e' j)) ≃+
      ∀ j : Fin (Fintype.card ι), ZMod (p ^ n j) :=
    (RingEquiv.piCongrLeft' (fun j ↦ ZMod (p ^ e' j)) σ.symm).toAddEquiv
  let full : A ≃+ ∀ j : Fin (Fintype.card ι), ZMod (p ^ n j) :=
    iso.trans <|
      ((AddEquiv.piCongrRight fun i ↦
        (ZMod.ringEquivCongr (by rw [hqp i])).toAddEquiv).trans reidx1).trans reidx2
  exact ⟨Fintype.card ι, n, hn_mono, hn_pos, ⟨full⟩⟩

/-- Every finite additive abelian $p$-group is additively isomorphic to a finite product
$\prod_{i : \mathrm{Fin}\,k} \mathbb{Z}/p^{n_i}\mathbb{Z}$ with monotone positive exponents
$1 \le n_0 \le \cdots \le n_{k-1}$. -/
theorem exists_monotone_pi_zmod_prime_pow_addEquiv_of_isAddPGroup
    {A : Type*} [AddCommGroup A] [Finite A] {p : ℕ} (hp : p.Prime) (hpA : IsAddPGroup p A) :
    ∃ (k : ℕ) (n : Fin k → ℕ),
      Monotone n ∧ (∀ i, 1 ≤ n i) ∧
        Nonempty (A ≃+ ∀ i : Fin k, ZMod (p ^ n i)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := IsAddPGroup.iff_card.mp hpA
  exact exists_monotone_pi_zmod_prime_pow_addEquiv_of_card_eq_pow hp hm

/-- Every finite multiplicative abelian $p$-group is multiplicatively isomorphic to a finite
product $\prod_{i : \mathrm{Fin}\,k} \mathrm{Multiplicative}(\mathbb{Z}/p^{n_i}\mathbb{Z})$ with
monotone positive exponents $1 \le n_0 \le \cdots \le n_{k-1}$. -/
theorem exists_monotone_pi_zmod_prime_pow_mulEquiv_of_isPGroup
    {G : Type*} [CommGroup G] [Finite G] {p : ℕ} (hp : p.Prime) (hpG : IsPGroup p G) :
    ∃ (k : ℕ) (n : Fin k → ℕ),
      Monotone n ∧ (∀ i, 1 ≤ n i) ∧
        Nonempty (G ≃* ∀ i : Fin k, Multiplicative (ZMod (p ^ n i))) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hpG
  have hm_add : Nat.card (Additive G) = p ^ m := by rwa [Nat.card_congr Additive.toMul]
  obtain ⟨k, n, hn, hpos, ⟨iso⟩⟩ :=
    exists_monotone_pi_zmod_prime_pow_addEquiv_of_card_eq_pow hp hm_add
  let gIso : G ≃* ∀ i : Fin k, Multiplicative (ZMod (p ^ n i)) :=
    { toFun := fun g i ↦ Multiplicative.ofAdd (iso (Additive.ofMul g) i)
      invFun := fun f ↦ Additive.toMul (iso.symm fun i ↦ Multiplicative.toAdd (f i))
      left_inv := fun g ↦ iso.symm_apply_apply (Additive.ofMul g)
      right_inv := fun f ↦ by
        ext i
        exact congrFun (iso.apply_symm_apply fun j ↦ Multiplicative.toAdd (f j)) i
      map_mul' := fun g₁ g₂ ↦ by
        ext i
        exact congrFun (iso.map_add (Additive.ofMul g₁) (Additive.ofMul g₂)) i }
  exact ⟨k, n, hn, hpos, ⟨gIso⟩⟩

private def finOnePiZModEquiv {p : ℕ} (n : Fin 1 → ℕ) (hn : ∀ i : Fin 1, n i = 1) :
    (∀ i : Fin 1, ZMod (p ^ n i)) ≃+ ZMod p where
  toFun f := (ZMod.ringEquivCongr (by rw [hn 0, pow_one])).toAddEquiv (f 0)
  invFun x i := (ZMod.ringEquivCongr (by rw [hn i, pow_one])).symm.toAddEquiv x
  left_inv f := funext fun i ↦ by
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact (ZMod.ringEquivCongr (by rw [hn 0, pow_one])).symm_apply_apply (f 0)
  right_inv x := (ZMod.ringEquivCongr (by rw [hn 0, pow_one])).apply_symm_apply x
  map_add' f g := map_add (ZMod.ringEquivCongr (by rw [hn 0, pow_one])).toAddEquiv (f 0) (g 0)

/-- If $A$ is a nontrivial finite additive abelian $p$-group and $p \nmid |\mathrm{AddAut}(A)|$,
then $A \simeq_+ \mathbb{Z}/p\mathbb{Z}$. -/
theorem nonempty_addEquiv_zmod_prime_of_not_dvd_card_addAut
    {A : Type*} [AddCommGroup A] [Finite A] [Nontrivial A] {p : ℕ}
    (hp : p.Prime) (hpA : IsAddPGroup p A) (hnd : ¬ p ∣ Nat.card (AddAut A)) :
    Nonempty (A ≃+ ZMod p) := by
  obtain ⟨k, n, hn, hpos, ⟨iso⟩⟩ :=
    exists_monotone_pi_zmod_prime_pow_addEquiv_of_isAddPGroup hp hpA
  have hnt_pi : Nontrivial (∀ i : Fin k, ZMod (p ^ n i)) := iso.injective.nontrivial
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk : k = 0 := by omega
    subst hk
    obtain ⟨x, y, hxy⟩ := hnt_pi
    exact hxy (Subsingleton.elim x y)
  have hnd_pi : ¬ p ∣ Nat.card (AddAut (∀ i : Fin k, ZMod (p ^ n i))) := by
    rwa [← Nat.card_congr (AddAut.congr iso).toEquiv]
  obtain ⟨hk1, hn1⟩ :=
    eq_one_of_not_dvd_card_addAut_pi_zmod_prime_pow hp hk_pos hn hpos hnd_pi
  subst hk1
  exact ⟨iso.trans (finOnePiZModEquiv n hn1)⟩

/-- If $G$ is a nontrivial finite multiplicative abelian $p$-group and
$p \nmid |\mathrm{MulAut}(G)|$, then
$G \simeq_* \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$. -/
theorem nonempty_mulEquiv_zmod_prime_of_not_dvd_card_mulAut
    {G : Type*} [CommGroup G] [Finite G] [Nontrivial G] {p : ℕ}
    (hp : p.Prime) (hpG : IsPGroup p G) (hnd : ¬ p ∣ Nat.card (MulAut G)) :
    Nonempty (G ≃* Multiplicative (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hpG
  have hm_add : Nat.card (Additive G) = p ^ m := by rwa [Nat.card_congr Additive.toMul]
  have hnt_add : Nontrivial (Additive G) := Additive.toMul.injective.nontrivial
  have hp_add : IsAddPGroup p (Additive G) := IsAddPGroup.iff_card.mpr ⟨m, hm_add⟩
  have hnd_add : ¬ p ∣ Nat.card (AddAut (Additive G)) := by
    have heq : Nat.card (MulAut G) = Nat.card (AddAut (Additive G)) :=
      Nat.card_congr ((AddAutAdditive G).toEquiv.trans Additive.toMul).symm
    rwa [← heq]
  obtain ⟨e⟩ := nonempty_addEquiv_zmod_prime_of_not_dvd_card_addAut hp hp_add hnd_add
  exact ⟨{ toFun := fun g ↦ Multiplicative.ofAdd (e (Additive.ofMul g))
           invFun := fun x ↦ Additive.toMul (e.symm (Multiplicative.toAdd x))
           left_inv := fun g ↦ e.symm_apply_apply (Additive.ofMul g)
           right_inv := fun x ↦ e.apply_symm_apply (Multiplicative.toAdd x)
           map_mul' := fun g₁ g₂ ↦ e.map_add (Additive.ofMul g₁) (Additive.ofMul g₂) }⟩

/-- Unconditional characterization of $p \nmid |\mathrm{AddAut}(A)|$ for any finite additive
abelian $p$-group $A$ (including the trivial group): $p \nmid |\mathrm{AddAut}(A)|$ if and only
if $A$ is trivial (`Subsingleton A`) or $A \simeq_+ \mathbb{Z}/p\mathbb{Z}$. -/
theorem not_dvd_card_addAut_iff_subsingleton_or_nonempty_addEquiv
    {A : Type*} [AddCommGroup A] [Finite A] {p : ℕ} (hp : p.Prime) (hpA : IsAddPGroup p A) :
    ¬ p ∣ Nat.card (AddAut A) ↔ Subsingleton A ∨ Nonempty (A ≃+ ZMod p) := by
  refine ⟨fun hnd ↦ ?_, ?_⟩
  · by_cases hsub : Subsingleton A
    · exact Or.inl hsub
    · have : Nontrivial A := not_subsingleton_iff_nontrivial.mp hsub
      exact Or.inr (nonempty_addEquiv_zmod_prime_of_not_dvd_card_addAut hp hpA hnd)
  · rintro (hsub | h)
    · have : Unique (AddAut A) :=
        { default := AddEquiv.refl A
          uniq := fun φ ↦ AddEquiv.ext fun x ↦ Subsingleton.elim (φ x) x }
      rw [Nat.card_unique]
      exact hp.not_dvd_one
    · obtain ⟨e⟩ := h
      have : NeZero p := ⟨hp.ne_zero⟩
      have : IsCyclic (Multiplicative (ZMod p)) := isAddCyclic_additive_iff.mp inferInstance
      have hm : Nat.card (AddAut (ZMod p)) = Nat.card (MulAut (Multiplicative (ZMod p))) :=
        Nat.card_congr (Multiplicative.ofAdd.trans (MulAutMultiplicative (ZMod p)).symm.toEquiv)
      rw [Nat.card_congr (AddAut.congr e).toEquiv, hm, IsCyclic.card_mulAut,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.totient_prime hp]
      intro hdvd
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdvd
      have h1 : 1 < p := hp.one_lt
      omega

/-- Unconditional characterization of $p \nmid |\mathrm{MulAut}(G)|$ for any finite
multiplicative abelian $p$-group $G$ (including the trivial group): $p \nmid |\mathrm{MulAut}(G)|$
if and only if $G$ is trivial (`Subsingleton G`) or
$G \simeq_* \mathrm{Multiplicative}(\mathbb{Z}/p\mathbb{Z})$. -/
theorem not_dvd_card_mulAut_iff_subsingleton_or_nonempty_mulEquiv
    {G : Type*} [CommGroup G] [Finite G] {p : ℕ} (hp : p.Prime) (hpG : IsPGroup p G) :
    ¬ p ∣ Nat.card (MulAut G) ↔
      Subsingleton G ∨ Nonempty (G ≃* Multiplicative (ZMod p)) := by
  refine ⟨fun hnd ↦ ?_, ?_⟩
  · by_cases hsub : Subsingleton G
    · exact Or.inl hsub
    · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
      exact Or.inr (nonempty_mulEquiv_zmod_prime_of_not_dvd_card_mulAut hp hpG hnd)
  · rintro (hsub | h)
    · have : Unique (MulAut G) :=
        { default := MulEquiv.refl G
          uniq := fun φ ↦ MulEquiv.ext fun x ↦ Subsingleton.elim (φ x) x }
      rw [Nat.card_unique]
      exact hp.not_dvd_one
    · obtain ⟨e⟩ := h
      have : NeZero p := ⟨hp.ne_zero⟩
      have : IsCyclic (Multiplicative (ZMod p)) := isAddCyclic_additive_iff.mp inferInstance
      rw [Nat.card_congr (MulAut.congr e).toEquiv, IsCyclic.card_mulAut,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.totient_prime hp]
      intro hdvd
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdvd
      have h1 : 1 < p := hp.one_lt
      omega

/-- Counterexample showing why `[Nontrivial G]` is required for the implication
$p \nmid |\mathrm{Aut}(G)| \Rightarrow G \cong \mathbb{Z}_p$: for every prime $p$, the trivial
group `PUnit` is a finite abelian $p$-group with $|\mathrm{Aut}(\mathrm{PUnit})| = 1$ (not
divisible by $p$), yet `PUnit` is not isomorphic to $\mathrm{Multiplicative}(\mathbb{Z}/p
\mathbb{Z})$. -/
theorem punit_isPGroup_and_not_dvd_card_mulAut_and_isEmpty_mulEquiv {p : ℕ} (hp : p.Prime) :
    IsPGroup p PUnit ∧ ¬ p ∣ Nat.card (MulAut PUnit) ∧
      IsEmpty (PUnit ≃* Multiplicative (ZMod p)) := by
  refine ⟨IsPGroup.of_subsingleton p PUnit, ?_, ⟨fun e ↦ ?_⟩⟩
  · have : Unique (MulAut PUnit) :=
      { default := MulEquiv.refl PUnit
        uniq := fun φ ↦ MulEquiv.ext fun x ↦ Subsingleton.elim (φ x) x }
    rw [Nat.card_unique]
    exact hp.not_dvd_one
  · have : NeZero p := ⟨hp.ne_zero⟩
    have hcard := Nat.card_congr e.toEquiv
    rw [Nat.card_unique, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at hcard
    exact hp.ne_one hcard.symm

end AbelianPGroupCorollary

end Papers.arxiv_2110_13318
