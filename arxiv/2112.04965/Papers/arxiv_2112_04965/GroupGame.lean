module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Permutations of counters on
   a table", arXiv:2112.04965, https://arxiv.org/abs/2112.04965. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.NatCard
public import Papers.arxiv_2112_04965.Game
public import Papers.arxiv_2112_04965.Impossibility
public import Papers.arxiv_2112_04965.TriangularStrategy

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Fin

/-!
# General Subgroup Counter-Permutation Games

Full characterization of winnable $(S, m)$-counter-permutation games in terms of the generated
permutation subgroup $G = \langle S \rangle \le S_n$ and the modulus $m$, from Section 1 and
Section 6 of Samuel Korsky's "Permutations of counters on a table" (`arXiv:2112.04965`).

## Main declarations

- `Papers.arxiv_2112_04965.semiHomogeneous`: semi-homogeneity predicate along orbits of a
  prime-order permutation `c ∈ G` starting at a non-fixed position `i₀`.
- `Papers.arxiv_2112_04965.semiHomogeneous_of_forall_permAct_add`: invariance step showing
  that if every move-shifted `S`-permutation of `x` is semi-homogeneous modulo `q` (for prime
  `q ≠ p`), then `x` itself is semi-homogeneous.
- `Papers.arxiv_2112_04965.lemma_6_2`: necessary prime-power condition on winnable `(S, m)`
  games with `1 ∈ S`.
- `Papers.arxiv_2112_04965.exists_triangularBasis_of_isPGroup`: existence of a `G`-invariant
  upper-triangular basis for $\mathbb{Z}_p^n$ whenever $|G| = p^a$.
- `Papers.arxiv_2112_04965.lemma_6_3_explicit`, `Papers.arxiv_2112_04965.lemma_6_3`:
  constructive winning strategy of length $p^n - 1$ for $(G, p)$ when $|G| = p^a$.
- `Papers.arxiv_2112_04965.theorem_1_2`: complete characterization of when `CanWin n m S`
  holds (when `1 ∈ S` and `0 < m`).
- `Papers.arxiv_2112_04965.dihedral4Subgroup`,
  `Papers.arxiv_2112_04965.natCard_dihedral4Subgroup`,
  `Papers.arxiv_2112_04965.dihedral4_nonabelian`,
  `Papers.arxiv_2112_04965.canWin_dihedral4_mod4`,
  `Papers.arxiv_2112_04965.not_canWin_sym3_mod2`: concrete non-abelian dihedral and
  symmetric group witnesses confirming the theorem on intended domains.
- `Papers.arxiv_2112_04965.canWin_iff_leftInvMul_of_commute`: repaired left-shift reduction
  between `(S, m)` and `(t⁻¹ * S, m)` when `t` commutes with every element of `S`.
- `Papers.arxiv_2112_04965.footnote_1_reduction_counterexample`,
  `Papers.arxiv_2112_04965.footnote_1_no_id_counterexample`: finite counterexamples in $S_3$
  showing that the unrestricted shift reduction and the `1 ∈ S`-omitted theorem fail in general.

## Source correspondence

- Section 1 (`main.tex`): `theorem_1_2` (Theorem 1.2, retaining `1 ∈ S` explicitly), together with
  `canWin_iff_leftInvMul_of_commute`, `footnote_1_reduction_counterexample`, and
  `footnote_1_no_id_counterexample` addressing Footnote 1 (`main.tex`, line 60; see
  `README.md ## Formalization Notes`).
- Section 6 (`main.tex`): `semiHomogeneous` and `lemma_6_2` (Lemma 6.2 in `arXiv:2112.04965v2`,
  numbered Lemma 6.1 in the November 2021 `main.tex`), `lemma_6_3` and `lemma_6_3_explicit`
  (Lemma 6.3 in `arXiv:2112.04965v2`, numbered Lemma 6.2 in the November 2021 `main.tex`, where
  Theorem 1.2 is not separately numbered as Theorem 6.1), and the inductive lifting proof of
  Theorem 1.2. Note that `lemma_6_2` selects a non-fixed coordinate `i₀` with `c i₀ ≠ i₀`
  (guaranteed to exist because `c` has prime order `p`, hence `c ≠ 1`, matching the paper's
  convention of labeling a moved position `1`).
-/

@[expose] public section

namespace Papers.arxiv_2112_04965

section SemiHomogeneous

/-- A configuration `x : Fin n → ZMod q` is semi-homogeneous with respect to a subgroup `G ≤ S_n`,
a permutation `c`, a bound `p`, and a base coordinate `i₀` if `x` takes the same value at
`(g * c ^ k) i₀` and `g i₀` for all `g ∈ G` and `k < p`. -/
def semiHomogeneous {n q : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (c : Equiv.Perm (Fin n)) (p : ℕ) (i₀ : Fin n) (x : Fin n → ZMod q) : Prop :=
  ∀ g ∈ G, ∀ k < p, x ((g * c ^ k) i₀) = x (g i₀)

lemma semiHomogeneous_def {n q : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (c : Equiv.Perm (Fin n)) (p : ℕ) (i₀ : Fin n) (x : Fin n → ZMod q) :
    semiHomogeneous G c p i₀ x ↔ ∀ g ∈ G, ∀ k < p, x ((g * c ^ k) i₀) = x (g i₀) :=
  Iff.rfl

@[simp]
lemma semiHomogeneous_zero {n q : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (c : Equiv.Perm (Fin n)) (p : ℕ) (i₀ : Fin n) :
    semiHomogeneous G c p i₀ (0 : Fin n → ZMod q) :=
  fun _ _ _ _ ↦ rfl

lemma semiHomogeneous_iff_forall_mul {n q : ℕ} {G : Subgroup (Equiv.Perm (Fin n))}
    {c : Equiv.Perm (Fin n)} {p : ℕ} (hcG : c ∈ G) (hp : 1 < p) (i₀ : Fin n)
    (x : Fin n → ZMod q) :
    semiHomogeneous G c p i₀ x ↔ ∀ g ∈ G, x ((g * c) i₀) = x (g i₀) := by
  constructor
  · intro h g hg
    simpa [pow_one] using h g hg 1 hp
  · intro h g hg k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc]
      exact (h (g * c ^ k) (G.mul_mem hg (G.pow_mem hcG k))).trans
        (ih (Nat.lt_of_succ_lt hk))

/-- If `1 ∈ S` generates `G`, `c ∈ G` has prime order `p`, `q` is a prime distinct from `p`, and
`permAct s x + y` is semi-homogeneous for all `s ∈ S`, then `x` is already semi-homogeneous. -/
theorem semiHomogeneous_of_forall_permAct_add {n p q : ℕ} {S : Set (Equiv.Perm (Fin n))}
    (h1 : (1 : Equiv.Perm (Fin n)) ∈ S) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    {c : Equiv.Perm (Fin n)} (hc : c ∈ Subgroup.closure S) (hord : orderOf c = p)
    (i₀ : Fin n) {x y : Fin n → ZMod q}
    (h : ∀ s ∈ S, semiHomogeneous (Subgroup.closure S) c p i₀ (permAct s x + y)) :
    semiHomogeneous (Subgroup.closure S) c p i₀ x := by
  have _ : Fact (Nat.Prime q) := ⟨hq⟩
  let G := Subgroup.closure S
  let diff : Equiv.Perm (Fin n) → ZMod q := fun g ↦ x (g i₀) - x ((g * c) i₀)
  have h1_mul : ∀ g ∈ G, diff g = y ((g * c) i₀) - y (g i₀) := by
    intro g hg
    have heq := (semiHomogeneous_iff_forall_mul hc hp.one_lt i₀ (permAct 1 x + y)).mp (h 1 h1) g hg
    simp only [Pi.add_apply, permAct_one] at heq
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← heq, add_comm])
  have hs_inv_mul : ∀ s ∈ S, ∀ g ∈ G, diff (s⁻¹ * g) = diff g := by
    intro s hs g hg
    have heq := (semiHomogeneous_iff_forall_mul hc hp.one_lt i₀ (permAct s x + y)).mp (h s hs) g hg
    simp only [Pi.add_apply, permAct_apply] at heq
    have hs1 : s⁻¹ (g i₀) = (s⁻¹ * g) i₀ := rfl
    have hs2 : s⁻¹ ((g * c) i₀) = ((s⁻¹ * g) * c) i₀ := by
      simp [Equiv.Perm.mul_apply]
    have hsub : x ((s⁻¹ * g) i₀) - x (((s⁻¹ * g) * c) i₀) = y ((g * c) i₀) - y (g i₀) := by
      rw [← hs1, ← hs2]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← heq, add_comm])
    exact hsub.trans (h1_mul g hg).symm
  have hs_mul : ∀ s ∈ S, ∀ g ∈ G, diff (s * g) = diff g := by
    intro s hs g hg
    have hsg : s * g ∈ G := G.mul_mem (Subgroup.subset_closure hs) hg
    have hinv := hs_inv_mul s hs (s * g) hsg
    simpa [← mul_assoc, eq_comm] using hinv
  have hG_mul : ∀ a ∈ G, ∀ g ∈ G, diff (a * g) = diff g := by
    intro a ha
    induction ha using Subgroup.closure_induction with
    | mem s hs => exact hs_mul s hs
    | one => intro g _; simp
    | mul a b _ _ iha ihb =>
      intro g hg
      rw [mul_assoc, iha (b * g) (G.mul_mem ‹_› hg), ihb g hg]
    | inv a ha iha =>
      intro g hg
      have hag : a⁻¹ * g ∈ G := G.mul_mem (G.inv_mem ha) hg
      have heq := iha (a⁻¹ * g) hag
      simpa [← mul_assoc] using heq.symm
  have hdiff_c : ∀ d ∈ G, diff (d * c) = diff d := by
    intro d hd
    have hconj : d * c * d⁻¹ ∈ G := G.mul_mem (G.mul_mem hd hc) (G.inv_mem hd)
    have heq := hG_mul (d * c * d⁻¹) hconj d hd
    simpa [mul_assoc] using heq
  have hdiff_pow : ∀ d ∈ G, ∀ k : ℕ, diff (d * c ^ k) = diff d := by
    intro d hd k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, hdiff_c (d * c ^ k) (G.mul_mem hd (G.pow_mem hc k)), ih]
  have hzero : ∀ d ∈ G, diff d = 0 := by
    intro d hd
    have hsum : (∑ k ∈ Finset.range p, diff (d * c ^ k)) = 0 := by
      have hterm : ∀ k, diff (d * c ^ k) = x ((d * c ^ k) i₀) - x ((d * c ^ (k + 1)) i₀) := by
        intro k
        simp [diff, pow_succ]
      simp_rw [hterm]
      rw [Finset.sum_range_sub' (fun k ↦ x ((d * c ^ k) i₀)) p]
      have hcp : c ^ p = 1 := hord ▸ pow_orderOf_eq_one c
      simp [hcp]
    have hconst : (∑ k ∈ Finset.range p, diff (d * c ^ k)) = (p : ZMod q) * diff d := by
      rw [Finset.sum_congr rfl fun k _ ↦ hdiff_pow d hd k, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    have hmul : (p : ZMod q) * diff d = 0 := hconst.symm.trans hsum
    have hp_ne : (p : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      rcases (Nat.dvd_prime hp).mp hdvd with hq1 | hqp
      · exact hq.ne_one hq1
      · exact hpq hqp.symm
    exact (mul_eq_zero.mp hmul).resolve_left hp_ne
  rw [semiHomogeneous_iff_forall_mul hc hp.one_lt]
  intro d hd
  exact (sub_eq_zero.mp (hzero d hd)).symm

private lemma exists_perm_not_winsFrom_of_not_semiHomogeneous {n p q : ℕ}
    {S : Set (Equiv.Perm (Fin n))} (h1 : (1 : Equiv.Perm (Fin n)) ∈ S)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    {c : Equiv.Perm (Fin n)} (hc : c ∈ Subgroup.closure S) (hord : orderOf c = p)
    (i₀ : Fin n) :
    ∀ (rest : List (Fin n → ZMod q)) (w : Fin n → ZMod q),
      ¬ semiHomogeneous (Subgroup.closure S) c p i₀ w →
        ∃ s ∈ S, ¬ WinsFrom S (permAct s w) rest
  | [], w, hw => by
    refine ⟨1, h1, fun hwin ↦ hw ?_⟩
    rw [winsFrom_nil, permAct_one] at hwin
    subst hwin
    exact semiHomogeneous_zero _ c p i₀
  | y :: rest', w, hw => by
    have hnot : ¬ ∀ s ∈ S, semiHomogeneous (Subgroup.closure S) c p i₀ (permAct s w + y) :=
      fun hall ↦ hw (semiHomogeneous_of_forall_permAct_add h1 hp hq hpq hc hord i₀ hall)
    push Not at hnot
    rcases hnot with ⟨s, hs, hns⟩
    obtain ⟨s', hs', hnowin⟩ :=
      exists_perm_not_winsFrom_of_not_semiHomogeneous h1 hp hq hpq hc hord i₀ rest'
        (permAct s w + y) hns
    refine ⟨s, hs, fun hwin ↦ ?_⟩
    rw [winsFrom_cons] at hwin
    rcases hwin with hzero | hrest
    · rw [permAct_eq_zero_iff] at hzero
      subst hzero
      exact hw (semiHomogeneous_zero _ c p i₀)
    · exact hnowin (hrest s' hs')

/-- If the `(S, m)`-game is winnable with `1 ∈ S` and `0 < m`, then either the generated subgroup
`G = Subgroup.closure S` has order `1`, `m = 1`, or `|G|` and `m` are powers of a single prime. -/
theorem lemma_6_2 {n m : ℕ} (hm : 0 < m) {S : Set (Equiv.Perm (Fin n))}
    (h1 : (1 : Equiv.Perm (Fin n)) ∈ S) (hw : CanWin n m S) :
    Nat.card (Subgroup.closure S) = 1 ∨ m = 1 ∨
      ∃ p a b : ℕ, Nat.Prime p ∧ Nat.card (Subgroup.closure S) = p ^ a ∧ m = p ^ b := by
  let G := Subgroup.closure S
  have hG_pos : 0 < Nat.card G := Nat.card_pos
  by_cases hG1 : Nat.card G = 1
  · exact Or.inl hG1
  by_cases hm1 : m = 1
  · exact Or.inr (Or.inl hm1)
  have h_eq : ∀ {p q : ℕ}, Nat.Prime p → p ∣ Nat.card G → Nat.Prime q → q ∣ m → p = q := by
    intro p q hp hpG hq hqm
    by_contra hpq
    have _ : Fact (Nat.Prime p) := ⟨hp⟩
    have _ : Fact (Nat.Prime q) := ⟨hq⟩
    obtain ⟨moves, hmoves⟩ := hw
    let φ : ZMod m →+ ZMod q := (ZMod.castHom hqm (ZMod q)).toAddMonoidHom
    have hsurj : Function.Surjective φ := ZMod.castHom_surjective hqm
    let moves' : List (Fin n → ZMod q) := moves.map (fun y i ↦ φ (y i))
    have hmoves' : Wins S moves' := hmoves.map_addMonoidHom φ hsurj
    obtain ⟨c, hcord⟩ := exists_prime_orderOf_dvd_card' p (G := G) hpG
    have hc_ne_one : c.1 ≠ 1 := by
      intro hc1
      have hord1 : orderOf c = 1 := by
        rw [← Subgroup.orderOf_coe c, hc1, orderOf_one]
      rw [hord1] at hcord
      exact hp.ne_one hcord.symm
    have hi₀_ex : ∃ i₀ : Fin n, c.1 i₀ ≠ i₀ := by
      by_contra hfix
      push Not at hfix
      exact hc_ne_one (Equiv.Perm.ext hfix)
    obtain ⟨i₀, hi₀⟩ := hi₀_ex
    have hord : orderOf c.1 = p := by
      simpa [Subgroup.orderOf_mk] using hcord
    let u0 : Fin n → ZMod q := fun i ↦ if i = i₀ then 1 else 0
    let u1 : Fin n → ZMod q := fun i ↦ if i = c.1 i₀ then 1 else 0
    have hu0_nsh : ¬ semiHomogeneous G c.1 p i₀ u0 := by
      intro hsh
      have heq := hsh 1 G.one_mem 1 hp.one_lt
      simp [u0, hi₀] at heq
    have hu1_nsh : ¬ semiHomogeneous G c.1 p i₀ u1 := by
      intro hsh
      have heq := hsh 1 G.one_mem 1 hp.one_lt
      simp [u1, Ne.symm hi₀] at heq
    have hu01 : u0 ≠ u1 := by
      intro heq
      have hval := congrFun heq i₀
      simp [u0, u1, Ne.symm hi₀] at hval
    cases hms : moves' with
    | nil =>
      have h0 : u0 = 0 := (winsFrom_nil S u0).mp (hms ▸ hmoves' u0)
      have h0' := congrFun h0 i₀
      simp [u0] at h0'
    | cons y rest =>
      have hmoves'' : Wins S (y :: rest) := hms ▸ hmoves'
      by_cases h0 : u0 - y = 0
      · have hx : u1 - y ≠ 0 := by
          intro h1'
          exact hu01 ((sub_eq_zero.mp h0).trans (sub_eq_zero.mp h1').symm)
        have hwin := hmoves'' (u1 - y)
        rw [winsFrom_cons] at hwin
        have hrest := hwin.resolve_left hx
        obtain ⟨s, hs, hns⟩ :=
          exists_perm_not_winsFrom_of_not_semiHomogeneous h1 hp hq hpq c.2 hord i₀ rest u1 hu1_nsh
        rw [← sub_add_cancel u1 y] at hns
        exact hns (hrest s hs)
      · have hwin := hmoves'' (u0 - y)
        rw [winsFrom_cons] at hwin
        have hrest := hwin.resolve_left h0
        obtain ⟨s, hs, hns⟩ :=
          exists_perm_not_winsFrom_of_not_semiHomogeneous h1 hp hq hpq c.2 hord i₀ rest u0 hu0_nsh
        rw [← sub_add_cancel u0 y] at hns
        exact hns (hrest s hs)
  let p := (Nat.card G).minFac
  have hp : Nat.Prime p := Nat.minFac_prime hG1
  have hpG : p ∣ Nat.card G := Nat.minFac_dvd (Nat.card G)
  let q := m.minFac
  have hq : Nat.Prime q := Nat.minFac_prime hm1
  have hqm : q ∣ m := Nat.minFac_dvd m
  have hpq : p = q := h_eq hp hpG hq hqm
  have hpm : p ∣ m := hpq ▸ hqm
  have hG_pf : (Nat.card G).primeFactors = {p} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨Nat.mem_primeFactors.mpr ⟨hp, hpG, hG_pos.ne'⟩, fun r hr ↦ ?_⟩
    have hr' := Nat.mem_primeFactors.mp hr
    exact h_eq hr'.1 hr'.2.1 hp hpm
  have hm_pf : m.primeFactors = {p} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    refine ⟨Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.ne'⟩, fun q' hq' ↦ ?_⟩
    have hq'' := Nat.mem_primeFactors.mp hq'
    exact (h_eq hp hpG hq''.1 hq''.2.1).symm
  refine Or.inr (Or.inr ⟨p, (Nat.card G).factorization p, m.factorization p, hp, ?_, ?_⟩)
  · calc
      Nat.card G = ∏ r ∈ (Nat.card G).primeFactors, r ^ (Nat.card G).factorization r :=
        Nat.prod_primeFactors_pow_factorization hG_pos.ne'
      _ = p ^ (Nat.card G).factorization p := by rw [hG_pf, Finset.prod_singleton]
  · calc
      m = ∏ r ∈ m.primeFactors, r ^ m.factorization r :=
        Nat.prod_primeFactors_pow_factorization hm.ne'
      _ = p ^ m.factorization p := by rw [hm_pf, Finset.prod_singleton]

end SemiHomogeneous

section TriangularBasisAndLemma63

private def permActAddHom {n p : ℕ} (g : Equiv.Perm (Fin n)) :
    (Fin n → ZMod p) →+ (Fin n → ZMod p) where
  toFun := permAct g
  map_zero' := permAct_zero g
  map_add' := permAct_add g

@[instance_reducible]
private def quotientMulAction {n p : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (W : Submodule (ZMod p) (Fin n → ZMod p))
    (hinv : ∀ g ∈ G, ∀ w ∈ W, permAct g w ∈ W) :
    MulAction G ((Fin n → ZMod p) ⧸ W.toAddSubgroup) where
  smul g := QuotientAddGroup.lift W.toAddSubgroup
    ((QuotientAddGroup.mk' W.toAddSubgroup).comp (permActAddHom g.1))
    (fun w hw ↦ (QuotientAddGroup.eq_zero_iff (permAct g.1 w)).mpr (hinv g.1 g.2 w hw))
  one_smul q := Quotient.inductionOn' q fun v ↦ by
    change QuotientAddGroup.mk (permAct (1 : Equiv.Perm (Fin n)) v) = QuotientAddGroup.mk v
    simp
  mul_smul g₁ g₂ q := Quotient.inductionOn' q fun v ↦ by
    change QuotientAddGroup.mk (permAct (g₁.1 * g₂.1) v) =
      QuotientAddGroup.mk (permAct g₁.1 (permAct g₂.1 v))
    simp

private lemma range_snoc_eq {α : Type*} {k : ℕ} (xs : Fin k → α) (v : α) :
    Set.range (Fin.snoc xs v) = insert v (Set.range xs) := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      exact Or.inr ⟨j, by simp⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last k, by simp⟩
    · exact ⟨j.castSucc, by simp⟩

private lemma exists_partialTriangularBasis {n p : ℕ} (hp : Nat.Prime p)
    (G : Subgroup (Equiv.Perm (Fin n))) (hP : IsPGroup p G) :
    ∀ k ≤ n, ∃ (W : Submodule (ZMod p) (Fin n → ZMod p)) (xs : Fin k → (Fin n → ZMod p)),
      Submodule.span (ZMod p) (Set.range xs) = W ∧
      Nat.card W = p ^ k ∧
      (∀ g ∈ G, ∀ w ∈ W, permAct g w ∈ W) ∧
      (∀ (j : Fin k) (g : Equiv.Perm (Fin n)), g ∈ G →
        permAct g (xs j) - xs j ∈
          Submodule.span (ZMod p) ((fun i : Fin k ↦ xs i) '' {i | i < j}))
  | 0, _ => by
    refine ⟨⊥, Fin.elim0, ?_, ?_, ?_, fun j ↦ j.elim0⟩
    · rw [Set.range_eq_empty, Submodule.span_empty]
    · simp
    · intro g _ w hw
      rw [Submodule.mem_bot] at hw
      subst hw
      simp
  | k + 1, hk => by
    have _ : Fact (Nat.Prime p) := ⟨hp⟩
    obtain ⟨W, xs, hspan, hcard, hinv, htri⟩ :=
      exists_partialTriangularBasis hp G hP k (Nat.le_of_lt hk)
    let V := Fin n → ZMod p
    have hcardV : Nat.card V = p ^ n := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hcardW_add : Nat.card W.toAddSubgroup = p ^ k := by
      simpa using hcard
    have hindex_mul := W.toAddSubgroup.index_mul_card
    rw [hcardW_add, hcardV] at hindex_mul
    have hpow_n : p ^ n = p ^ (n - k) * p ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hk)]
    have hindex_eq : W.toAddSubgroup.index = p ^ (n - k) :=
      Nat.mul_right_cancel (Nat.pow_pos hp.pos) (hindex_mul.trans hpow_n)
    have hdvd_quot : p ∣ Nat.card (V ⧸ W.toAddSubgroup) := by
      change p ∣ W.toAddSubgroup.index
      rw [hindex_eq]
      exact dvd_pow_self p (Nat.sub_ne_zero_of_lt hk)
    let _ : MulAction G (V ⧸ W.toAddSubgroup) := quotientMulAction G W hinv
    have h0_fix : (0 : V ⧸ W.toAddSubgroup) ∈ MulAction.fixedPoints G (V ⧸ W.toAddSubgroup) := by
      rw [MulAction.mem_fixedPoints]
      intro g
      exact map_zero (QuotientAddGroup.lift W.toAddSubgroup
        ((QuotientAddGroup.mk' W.toAddSubgroup).comp (permActAddHom g.1))
        (fun w hw ↦ (QuotientAddGroup.eq_zero_iff (permAct g.1 w)).mpr (hinv g.1 g.2 w hw)))
    obtain ⟨q, hq_fix, hq_ne⟩ :=
      hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point (V ⧸ W.toAddSubgroup)
        hdvd_quot h0_fix
    obtain ⟨v, hvq⟩ := QuotientAddGroup.mk'_surjective W.toAddSubgroup q
    subst hvq
    have hv_notMem : v ∉ W := by
      intro hvW
      apply hq_ne
      exact ((QuotientAddGroup.eq_zero_iff v).mpr hvW).symm
    have hv_fix : ∀ g ∈ G, permAct g v - v ∈ W := by
      intro g hg
      have hfix := (MulAction.mem_fixedPoints.mp hq_fix) ⟨g, hg⟩
      have hsmul : (⟨g, hg⟩ : G) • (QuotientAddGroup.mk' W.toAddSubgroup v) =
          (permAct g v : V ⧸ W.toAddSubgroup) := rfl
      have hv_mk : QuotientAddGroup.mk' W.toAddSubgroup v = (v : V ⧸ W.toAddSubgroup) := rfl
      have heq : (permAct g v : V ⧸ W.toAddSubgroup) = (v : V ⧸ W.toAddSubgroup) := by
        rw [← hsmul, hfix, hv_mk]
      rw [QuotientAddGroup.eq] at heq
      have hneg : -(-permAct g v + v) ∈ W.toAddSubgroup := W.toAddSubgroup.neg_mem heq
      simpa [sub_eq_add_neg, add_comm] using hneg
    let W' := W ⊔ Submodule.span (ZMod p) {v}
    let xs' : Fin (k + 1) → V := Fin.snoc xs v
    refine ⟨W', xs', ?_, ?_, ?_, ?_⟩
    · rw [range_snoc_eq, Set.insert_eq, Set.union_comm, Submodule.span_union, hspan]
    · let f : W × ZMod p → W' := fun ⟨w, c⟩ ↦
        ⟨w.1 + c • v, Submodule.add_mem _ (Submodule.mem_sup_left w.2)
          (Submodule.mem_sup_right (Submodule.smul_mem _ c (Submodule.subset_span rfl)))⟩
      have hbij : Function.Bijective f := by
        constructor
        · rintro ⟨⟨w₁, hw₁⟩, c₁⟩ ⟨⟨w₂, hw₂⟩, c₂⟩ heq
          have hveq : w₁ + c₁ • v = w₂ + c₂ • v := congrArg Subtype.val heq
          have hsub : (c₁ - c₂) • v = w₂ - w₁ := by
            rw [sub_smul]
            exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, hveq, add_comm])
          have hmem : (c₁ - c₂) • v ∈ W := by
            rw [hsub]
            exact W.sub_mem hw₂ hw₁
          have hc : c₁ = c₂ := by
            by_contra hc_ne
            have hne0 : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hc_ne
            have hvW : v ∈ W := by
              have hinv_mem := W.smul_mem (c₁ - c₂)⁻¹ hmem
              rwa [inv_smul_smul₀ hne0] at hinv_mem
            exact hv_notMem hvW
          subst hc
          have hw : w₁ = w₂ := by simpa using hveq
          subst hw
          rfl
        · rintro ⟨u, hu⟩
          rcases Submodule.mem_sup.mp hu with ⟨w, hw, y, hy, rfl⟩
          rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
          exact ⟨(⟨w, hw⟩, c), rfl⟩
      rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod, hcard,
        Nat.card_eq_fintype_card, ZMod.card, pow_succ]
    · intro g hg u hu
      rcases Submodule.mem_sup.mp hu with ⟨w, hw, y, hy, rfl⟩
      rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
      have hpw : permAct g w ∈ W' := Submodule.mem_sup_left (hinv g hg w hw)
      have hpv : permAct g v ∈ W' := by
        have hsub : permAct g v - v ∈ W' := Submodule.mem_sup_left (hv_fix g hg)
        have hv' : v ∈ W' := Submodule.mem_sup_right (Submodule.subset_span rfl)
        simpa [sub_add_cancel] using W'.add_mem hsub hv'
      rw [permAct_add, permAct_smul]
      exact W'.add_mem hpw (W'.smul_mem c hpv)
    · intro j g hg
      refine Fin.lastCases (fun g hg ↦ ?_) (fun j₀ g hg ↦ ?_) j g hg
      · simp only [xs', Fin.snoc_last]
        refine Submodule.span_mono ?_ (hspan ▸ hv_fix g hg)
        rintro _ ⟨i, rfl⟩
        exact ⟨i.castSucc, Fin.castSucc_lt_last i, by simp⟩
      · simp only [xs', Fin.snoc_castSucc]
        refine Submodule.span_mono ?_ (htri j₀ g hg)
        rintro _ ⟨i, hi, rfl⟩
        exact ⟨i.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hi, by simp⟩

/-- Any subgroup `G ≤ S_n` of prime-power order `p ^ a` admits a basis of `Fin n → ZMod p`
on which `G` acts upper-triangularly. -/
theorem exists_triangularBasis_of_isPGroup (n p a : ℕ) (hp : Nat.Prime p)
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : Nat.card G = p ^ a) :
    ∃ x : Fin n → (Fin n → ZMod p),
      Submodule.span (ZMod p) (Set.range x) = ⊤ ∧
      ∀ (j : Fin n) (g : Equiv.Perm (Fin n)), g ∈ G →
        permAct g (x j) - x j ∈
          Submodule.span (ZMod p) ((fun i : Fin n ↦ x i) '' {i | i < j}) := by
  have _ : Fact (Nat.Prime p) := ⟨hp⟩
  have hP : IsPGroup p G := IsPGroup.of_card hG
  obtain ⟨W, x, hspan, hcard, _, htri⟩ := exists_partialTriangularBasis hp G hP n le_rfl
  have hcardV : Nat.card (Fin n → ZMod p) = p ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hcardW_add : Nat.card W.toAddSubgroup = p ^ n := by
    simpa using hcard
  have hindex_mul := W.toAddSubgroup.index_mul_card
  rw [hcardW_add, hcardV] at hindex_mul
  have hindex1 : W.toAddSubgroup.index = 1 :=
    Nat.mul_right_cancel (Nat.pow_pos hp.pos) (hindex_mul.trans (one_mul (p ^ n)).symm)
  have hW_top : W = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hadd_top : W.toAddSubgroup = ⊤ := AddSubgroup.index_eq_one.mp hindex1
    change v ∈ W.toAddSubgroup
    rw [hadd_top]
    trivial
  exact ⟨x, hspan.trans hW_top, htri⟩

/-- Explicit winning move sequence of length `p ^ n - 1` for the `(G, p)`-game whenever `G ≤ S_n`
has prime-power order `p ^ a`. -/
theorem lemma_6_3_explicit {n p a : ℕ} (hp : Nat.Prime p)
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : Nat.card G = p ^ a) :
    ∃ moves : List (Fin n → ZMod p),
      Wins (G : Set (Equiv.Perm (Fin n))) moves ∧ moves.length = p ^ n - 1 := by
  obtain ⟨x, hspan, htri⟩ := exists_triangularBasis_of_isPGroup n p a hp G hG
  refine ⟨padicBlock p (fun k ↦ if h : k < n then x ⟨k, h⟩ else 0) n, ?_, ?_⟩
  · exact wins_padicBlock_of_triangular hp G x hspan htri
  · exact padicBlock_length hp.pos _ n

/-- Winnability of the `(G, p)`-game whenever `G ≤ S_n` has prime-power order `p ^ a`. -/
theorem lemma_6_3 {n p a : ℕ} (hp : Nat.Prime p)
    (G : Subgroup (Equiv.Perm (Fin n))) (hG : Nat.card G = p ^ a) :
    CanWin n p (G : Set (Equiv.Perm (Fin n))) :=
  let ⟨moves, hw, _⟩ := lemma_6_3_explicit hp G hG
  ⟨moves, hw⟩

end TriangularBasisAndLemma63

section MainTheoremAndWitnesses

/-- Complete characterization of winnable `(S, m)`-games for `0 < m` and `1 ∈ S`: the player can
win if and only if `|⟨S⟩| = 1`, `m = 1`, or `(|⟨S⟩|, m) = (p ^ a, p ^ b)` for a prime `p`. -/
theorem theorem_1_2 {n m : ℕ} (hm : 0 < m) {S : Set (Equiv.Perm (Fin n))}
    (h1 : (1 : Equiv.Perm (Fin n)) ∈ S) :
    CanWin n m S ↔
      Nat.card (Subgroup.closure S) = 1 ∨ m = 1 ∨
        ∃ p a b : ℕ, Nat.Prime p ∧ Nat.card (Subgroup.closure S) = p ^ a ∧ m = p ^ b := by
  constructor
  · exact lemma_6_2 hm h1
  · rintro (hG1 | rfl | ⟨p, a, b, hp, hG, rfl⟩)
    · have hsub : Subsingleton (Subgroup.closure S) := (Nat.card_eq_one_iff_unique.mp hG1).1
      refine canWin_of_subsingleton_group hm fun s hs ↦ ?_
      have hs1 : (⟨s, Subgroup.subset_closure hs⟩ : Subgroup.closure S) = 1 :=
        Subsingleton.elim _ _
      exact congrArg Subtype.val hs1
    · exact canWin_one_mod S
    · obtain ⟨yMoves, hy, hyLen⟩ := lemma_6_3_explicit hp (Subgroup.closure S) hG
      obtain ⟨moves, hw, _⟩ := exists_wins_pow_of_wins_prime hp (Subgroup.closure S) hy hyLen b
      exact CanWin.of_subset Subgroup.subset_closure ⟨moves, hw⟩

/-- Dihedral subgroup $D_4 \le S_4$ of symmetries of the square, realized as the centralizer of
the half-turn `rotateStep 4 ^ 2`. -/
def dihedral4Subgroup : Subgroup (Equiv.Perm (Fin 4)) :=
  Subgroup.centralizer {rotateStep 4 ^ 2}

private def mkDihedral4Perm (a : Fin 4) (flip : Bool) : Equiv.Perm (Fin 4) :=
  let b : Fin 4 := if flip then a + 1 else a + 3
  { toFun := fun i ↦
      match i with
      | 0 => a
      | 1 => b
      | 2 => a + 2
      | 3 => b + 2
    invFun := fun x ↦
      if x = a then 0
      else if x = b then 1
      else if x = a + 2 then 2
      else 3
    left_inv := by
      intro i
      fin_cases a <;> cases flip <;> fin_cases i <;> rfl
    right_inv := by
      intro x
      fin_cases a <;> cases flip <;> fin_cases x <;> rfl }

private lemma mkDihedral4Perm_mem (a : Fin 4) (flip : Bool) :
    mkDihedral4Perm a flip ∈ dihedral4Subgroup := by
  rw [dihedral4Subgroup, Subgroup.mem_centralizer_iff]
  rintro c rfl
  ext i
  fin_cases a <;> cases flip <;> fin_cases i <;> rfl

private def dihedral4Equiv : dihedral4Subgroup ≃ Fin 4 × Bool where
  toFun σ := (σ.1 0, decide (σ.1 1 = σ.1 0 + 1))
  invFun p := ⟨mkDihedral4Perm p.1 p.2, mkDihedral4Perm_mem p.1 p.2⟩
  left_inv := by
    rintro ⟨σ, hσ⟩
    refine Subtype.ext (Equiv.Perm.ext fun i ↦ ?_)
    have hc : σ * rotateStep 4 ^ 2 = rotateStep 4 ^ 2 * σ := by
      exact ((Subgroup.mem_centralizer_iff.mp hσ) (rotateStep 4 ^ 2) rfl).symm
    have h2 : σ 2 = σ 0 + 2 := by
      have hc0 := congrFun (congrArg DFunLike.coe hc) 0
      have hr0 : (rotateStep 4 ^ 2) 0 = 2 := rfl
      have hr2 : ∀ x : Fin 4, (rotateStep 4 ^ 2) x = x + 2 := by
        intro x
        fin_cases x <;> rfl
      simpa [Equiv.Perm.mul_apply, hr0, hr2] using hc0
    have h3 : σ 3 = σ 1 + 2 := by
      have hc1 := congrFun (congrArg DFunLike.coe hc) 1
      have hr1 : (rotateStep 4 ^ 2) 1 = 3 := rfl
      have hr3 : ∀ x : Fin 4, (rotateStep 4 ^ 2) x = x + 2 := by
        intro x
        fin_cases x <;> rfl
      simpa [Equiv.Perm.mul_apply, hr1, hr3] using hc1
    have h10 : σ 1 ≠ σ 0 := by
      intro h
      exact absurd (σ.injective h) (by decide)
    have h12 : σ 1 ≠ σ 0 + 2 := by
      intro h
      rw [← h2] at h
      exact absurd (σ.injective h) (by decide)
    have hcase : σ 1 = σ 0 + 1 ∨ σ 1 = σ 0 + 3 := by
      generalize ha : σ 0 = a at h10 h12
      generalize hb : σ 1 = b at h10 h12
      fin_cases a <;> fin_cases b <;> revert h10 h12 <;> decide
    rcases hcase with h11 | h13
    · have hdec : decide (σ 1 = σ 0 + 1) = true := decide_eq_true h11
      change (mkDihedral4Perm (σ 0) (decide (σ 1 = σ 0 + 1))) i = σ i
      rw [hdec]
      fin_cases i
      · rfl
      · exact h11.symm
      · exact h2.symm
      · exact (h3.trans (congrArg (· + 2) h11)).symm
    · have hne : σ 1 ≠ σ 0 + 1 := by
        rw [h13]
        generalize σ 0 = a
        fin_cases a <;> decide
      have hdec : decide (σ 1 = σ 0 + 1) = false := decide_eq_false hne
      change (mkDihedral4Perm (σ 0) (decide (σ 1 = σ 0 + 1))) i = σ i
      rw [hdec]
      fin_cases i
      · rfl
      · exact h13.symm
      · exact h2.symm
      · exact (h3.trans (congrArg (· + 2) h13)).symm
  right_inv := by
    rintro ⟨a, flip⟩
    fin_cases a <;> cases flip <;> rfl

/-- The dihedral subgroup $D_4 \le S_4$ has order `8 = 2 ^ 3`. -/
theorem natCard_dihedral4Subgroup : Nat.card dihedral4Subgroup = 8 := by
  rw [Nat.card_congr dihedral4Equiv, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_bool]

/-- The dihedral subgroup $D_4 \le S_4$ is non-abelian. -/
theorem dihedral4_nonabelian : ∃ a b : dihedral4Subgroup, a * b ≠ b * a := by
  have hr : rotateStep 4 ∈ dihedral4Subgroup := by
    rw [dihedral4Subgroup, Subgroup.mem_centralizer_iff]
    rintro c rfl
    ext i
    fin_cases i <;> rfl
  have hs : Equiv.swap (0 : Fin 4) 2 ∈ dihedral4Subgroup := by
    rw [dihedral4Subgroup, Subgroup.mem_centralizer_iff]
    rintro c rfl
    ext i
    fin_cases i <;> rfl
  refine ⟨⟨rotateStep 4, hr⟩, ⟨Equiv.swap 0 2, hs⟩, ?_⟩
  intro hcomm
  have hval := congrFun (congrArg DFunLike.coe (congrArg Subtype.val hcomm)) 0
  dsimp at hval
  revert hval
  decide

/-- The non-abelian `2`-group game `(dihedral4Subgroup, 4)` on four counters is winnable. -/
theorem canWin_dihedral4_mod4 : CanWin 4 4 (dihedral4Subgroup : Set (Equiv.Perm (Fin 4))) := by
  have h1 : (1 : Equiv.Perm (Fin 4)) ∈ (dihedral4Subgroup : Set (Equiv.Perm (Fin 4))) :=
    dihedral4Subgroup.one_mem
  refine (theorem_1_2 (by decide : 0 < 4) h1).mpr ?_
  refine Or.inr (Or.inr ⟨2, 3, 2, Nat.prime_two, ?_, rfl⟩)
  rw [Subgroup.closure_eq dihedral4Subgroup, natCard_dihedral4Subgroup]
  decide

/-- The full symmetric group game `(S_3, 2)` on three counters modulo `2` is unwinnable, since
`|S_3| = 6` is not a power of `2`. -/
theorem not_canWin_sym3_mod2 : ¬ CanWin 3 2 (Set.univ : Set (Equiv.Perm (Fin 3))) := by
  intro hw
  have hcard : Nat.card (Subgroup.closure (Set.univ : Set (Equiv.Perm (Fin 3)))) = 6 := by
    rw [Subgroup.closure_univ, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_perm,
      Nat.card_fin]
    decide
  rcases (theorem_1_2 (by decide : 0 < 2) (Set.mem_univ 1)).mp hw with
    h1 | hm1 | ⟨p, a, b, hp, hG, hm⟩
  · omega
  · omega
  · rw [hcard] at hG
    have hp2 : p = 2 := by
      have hb0 : b ≠ 0 := by
        rintro rfl
        simp at hm
      have hpdvd : p ∣ 2 := by
        rw [hm]
        exact dvd_pow_self p hb0
      exact (Nat.dvd_prime Nat.prime_two).mp hpdvd |>.resolve_left hp.ne_one
    rw [hp2] at hG
    have h3dvd : 3 ∣ 2 ^ a := by
      rw [← hG]
      decide
    have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by decide) h3dvd
    omega

end MainTheoremAndWitnesses

section FootnoteCounterexamples

private def shiftMoves {n m : ℕ} (t g : Equiv.Perm (Fin n)) :
    List (Fin n → ZMod m) → List (Fin n → ZMod m)
  | [] => []
  | y :: rest => permAct g y :: shiftMoves t (g * t) rest

private lemma winsFrom_leftMul_shiftMoves {n m : ℕ} {S : Set (Equiv.Perm (Fin n))}
    {t : Equiv.Perm (Fin n)} (ht : ∀ s ∈ S, t * s = s * t) :
    ∀ (rest : List (Fin n → ZMod m)) (g : Equiv.Perm (Fin n)),
      g * t = t * g → (∀ s ∈ S, g * s = s * g) →
      ∀ u : Fin n → ZMod m, WinsFrom S u rest →
        WinsFrom ((fun s ↦ t * s) '' S) (permAct g u) (shiftMoves t g rest)
  | [], g, _, _, u, hu => by
    rw [winsFrom_nil] at hu
    subst hu
    simp [shiftMoves]
  | y :: rest, g, hgt, hgs, u, hu => by
    rw [winsFrom_cons] at hu
    simp only [shiftMoves, winsFrom_cons]
    rcases hu with rfl | hrest
    · exact Or.inl (permAct_zero g)
    · refine Or.inr ?_
      have hgts : ∀ s' ∈ S, (g * t) * s' = s' * (g * t) := fun s' hs' ↦ by
        rw [mul_assoc, ht s' hs', ← mul_assoc, hgs s' hs', mul_assoc]
      have hgtt : (g * t) * t = t * (g * t) := by
        calc
          (g * t) * t = (t * g) * t := by rw [hgt]
          _ = t * (g * t) := mul_assoc _ _ _
      rintro _ ⟨s, hs, rfl⟩
      have hperm : (t * s) * g = (g * t) * s := by
        calc
          (t * s) * g = t * (s * g) := mul_assoc _ _ _
          _ = t * (g * s) := by rw [hgs s hs]
          _ = (t * g) * s := (mul_assoc _ _ _).symm
          _ = (g * t) * s := by rw [hgt]
      have hact : permAct (t * s) (permAct g u + permAct g y) =
          permAct (g * t) (permAct s (u + y)) := by
        rw [← permAct_add, ← permAct_mul, ← permAct_mul, hperm]
      rw [hact]
      exact winsFrom_leftMul_shiftMoves ht rest (g * t) hgtt hgts (permAct s (u + y))
        (hrest s hs)

/-- If `t` commutes with every permutation in `S`, then the `(S, m)`-game is winnable if and
only if the shifted game `(t⁻¹ * S, m)` is winnable. -/
theorem canWin_iff_leftInvMul_of_commute {n m : ℕ} {S : Set (Equiv.Perm (Fin n))}
    {t : Equiv.Perm (Fin n)} (hcomm : ∀ s ∈ S, t * s = s * t) :
    CanWin n m S ↔ CanWin n m ((fun s ↦ t⁻¹ * s) '' S) := by
  constructor
  · rintro ⟨moves, hmoves⟩
    have hcomm_inv : ∀ s ∈ S, t⁻¹ * s = s * t⁻¹ := fun s hs ↦ by
      refine inv_mul_eq_iff_eq_mul.mpr ?_
      rw [← mul_assoc, hcomm s hs, mul_assoc, mul_inv_cancel, mul_one]
    refine ⟨shiftMoves t⁻¹ 1 moves, fun x ↦ ?_⟩
    simpa [permAct_one] using
      winsFrom_leftMul_shiftMoves hcomm_inv moves 1 (by simp) (fun _ _ ↦ by simp) x (hmoves x)
  · rintro ⟨moves, hmoves⟩
    have hcomm' : ∀ s' ∈ (fun s ↦ t⁻¹ * s) '' S, t * s' = s' * t := by
      rintro _ ⟨s, hs, rfl⟩
      calc
        t * (t⁻¹ * s) = s := by rw [← mul_assoc, mul_inv_cancel, one_mul]
        _ = t⁻¹ * (t * s) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
        _ = t⁻¹ * (s * t) := by rw [hcomm s hs]
        _ = (t⁻¹ * s) * t := by rw [mul_assoc]
    have himg : (fun s' ↦ t * s') '' ((fun s ↦ t⁻¹ * s) '' S) = S := by
      ext s
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        simpa using hx
      · intro hs
        exact ⟨t⁻¹ * s, ⟨s, hs, rfl⟩, by simp⟩
    refine ⟨shiftMoves t 1 moves, fun x ↦ ?_⟩
    have hwin := winsFrom_leftMul_shiftMoves hcomm' moves 1 (by simp) (fun _ _ ↦ by simp) x
      (hmoves x)
    rwa [permAct_one, himg] at hwin

private def inTarget (i : Fin 5) (x : Fin 3 → ZMod 2) : Bool :=
  match i with
  | 0 => decide (x ≠ 0)
  | 1 => decide (x ≠ 0 ∧ x ≠ ![1, 1, 1])
  | 2 => decide (x ≠ 0 ∧ x ≠ ![1, 0, 1])
  | 3 => decide (x ≠ 0 ∧ x ≠ ![0, 1, 0])
  | 4 => decide (x ≠ 0 ∧ x ≠ ![0, 1, 0] ∧ x ≠ ![1, 0, 1])

private def nextTarget (i : Fin 5) (y : Fin 3 → ZMod 2) : Fin 5 :=
  match i with
  | 0 =>
    if y = ![0, 1, 1] then 2
    else if y = ![1, 0, 0] then 3
    else if y = ![1, 1, 1] then 1
    else 0
  | 1 =>
    if y = ![0, 0, 0] ∨ y = ![1, 1, 1] then 1
    else if y = ![0, 1, 1] ∨ y = ![1, 0, 0] then 4
    else 0
  | 2 =>
    if y = ![1, 1, 1] ∨ y = ![0, 1, 0] then 1
    else if y = ![0, 1, 1] ∨ y = ![1, 1, 0] then 2
    else if y = ![1, 0, 0] ∨ y = ![0, 0, 1] then 3
    else 0
  | 3 =>
    if y = ![1, 1, 1] ∨ y = ![1, 0, 1] then 1
    else if y = ![0, 1, 1] ∨ y = ![0, 0, 1] then 2
    else if y = ![1, 0, 0] ∨ y = ![1, 1, 0] then 3
    else 0
  | 4 =>
    if y = ![1, 1, 1] ∨ y = ![1, 0, 1] ∨ y = ![0, 1, 0] then 1
    else if y = ![0, 1, 1] then 2
    else if y = ![1, 0, 0] then 3
    else if y = ![0, 0, 1] ∨ y = ![1, 1, 0] then 4
    else 0

private lemma inTarget_ne_zero {i : Fin 5} {x : Fin 3 → ZMod 2}
    (hx : inTarget i x = true) : x ≠ 0 := by
  fin_cases i <;> simp_all [inTarget]

private lemma inTarget_001 (i : Fin 5) : inTarget i ![0, 0, 1] = true := by
  fin_cases i <;> decide

private lemma exists_step_inTarget (i : Fin 5) (y z : Fin 3 → ZMod 2)
    (hz : inTarget (nextTarget i y) z = true) :
    ∃ x : Fin 3 → ZMod 2, inTarget i x = true ∧
      (permAct (rotateStep 3) (x + y) = z ∨ permAct (Equiv.swap 0 1) (x + y) = z) := by
  have hy : y = ![y 0, y 1, y 2] := by
    ext k
    fin_cases k <;> rfl
  rw [hy] at hz ⊢
  generalize y 0 = a at hz ⊢
  generalize y 1 = b at hz ⊢
  generalize y 2 = c at hz ⊢
  revert z hz
  fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma not_winsFrom_inTarget :
    ∀ (rest : List (Fin 3 → ZMod 2)) (i : Fin 5),
      ∃ x : Fin 3 → ZMod 2, inTarget i x = true ∧
        ¬ WinsFrom ({rotateStep 3, Equiv.swap 0 1} : Set (Equiv.Perm (Fin 3))) x rest
  | [], i =>
    ⟨![0, 0, 1], inTarget_001 i, fun hw ↦ inTarget_ne_zero (inTarget_001 i) hw⟩
  | y :: rest, i => by
    obtain ⟨z, hz, hnowin⟩ := not_winsFrom_inTarget rest (nextTarget i y)
    obtain ⟨x, hx, hstep⟩ := exists_step_inTarget i y z hz
    refine ⟨x, hx, fun hw ↦ ?_⟩
    rw [winsFrom_cons] at hw
    rcases hw with hx0 | hrest
    · exact inTarget_ne_zero hx hx0
    · rcases hstep with hr | hsw
      · exact hnowin (hr ▸ hrest (rotateStep 3) (Or.inl rfl))
      · exact hnowin (hsw ▸ hrest (Equiv.swap 0 1) (Or.inr rfl))

/-- For `S = {rotateStep 3, Equiv.swap 0 1}` and `t = rotateStep 3`, we have `t ∈ S` and the
shifted game `(t⁻¹ * S, 2)` is winnable, whereas the original game `(S, 2)` is unwinnable. -/
theorem footnote_1_reduction_counterexample :
    let S : Set (Equiv.Perm (Fin 3)) := {rotateStep 3, Equiv.swap 0 1}
    let t := rotateStep 3
    t ∈ S ∧ CanWin 3 2 ((fun s ↦ t⁻¹ * s) '' S) ∧ ¬ CanWin 3 2 S := by
  intro S t
  refine ⟨Or.inl rfl, ?_, ?_⟩
  · have ht1 : t⁻¹ * rotateStep 3 = 1 := inv_mul_cancel _
    have ht2 : t⁻¹ * Equiv.swap (0 : Fin 3) 1 = Equiv.swap 1 2 := by
      ext i
      fin_cases i <;> rfl
    have hS' : (fun s ↦ t⁻¹ * s) '' S = {1, Equiv.swap (1 : Fin 3) 2} := by
      ext s
      simp only [S, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨a, rfl | rfl, rfl⟩
        · exact Or.inl ht1
        · exact Or.inr ht2
      · rintro (rfl | rfl)
        · exact ⟨rotateStep 3, Or.inl rfl, ht1⟩
        · exact ⟨Equiv.swap 0 1, Or.inr rfl, ht2⟩
    have h1 : (1 : Equiv.Perm (Fin 3)) ∈ (fun s ↦ t⁻¹ * s) '' S := by
      rw [hS']
      exact Or.inl rfl
    have hcl : Subgroup.closure ((fun s ↦ t⁻¹ * s) '' S) =
        Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2) := by
      rw [hS']
      apply le_antisymm
      · rw [Subgroup.closure_le]
        rintro s (rfl | rfl)
        · exact (Subgroup.zpowers _).one_mem
        · exact Subgroup.mem_zpowers _
      · rw [Subgroup.zpowers_le]
        exact Subgroup.subset_closure (Or.inr rfl)
    have hord : orderOf (Equiv.swap (1 : Fin 3) 2) = 2 := by
      refine orderOf_eq_prime ?_ ?_
      · ext i
        fin_cases i <;> rfl
      · intro h
        have h12 := congrFun (congrArg DFunLike.coe h) 1
        revert h12
        decide
    refine (theorem_1_2 (by decide : 0 < 2) h1).mpr ?_
    refine Or.inr (Or.inr ⟨2, 1, 1, Nat.prime_two, ?_, rfl⟩)
    rw [hcl, Nat.card_zpowers, hord, pow_one]
  · rintro ⟨moves, hmoves⟩
    obtain ⟨x, _, hnowin⟩ := not_winsFrom_inTarget moves 0
    exact hnowin (hmoves x)

private def toggleMoves {n m : ℕ} (τ : Equiv.Perm (Fin n)) :
    List (Fin n → ZMod m) → Bool → List (Fin n → ZMod m)
  | [], _ => []
  | y :: ys, false => y :: toggleMoves τ ys true
  | y :: ys, true => permAct τ y :: toggleMoves τ ys false

private lemma winsFrom_toggleMoves :
    ∀ (rest : List (Fin 3 → ZMod 3)) (x : Fin 3 → ZMod 3) (b : Bool),
      WinsFrom (rotationSet 3) x rest →
        WinsFrom ({Equiv.swap (0 : Fin 3) 1, Equiv.swap 0 2} : Set (Equiv.Perm (Fin 3)))
          (if b then permAct (Equiv.swap 0 1) x else x)
          (toggleMoves (Equiv.swap 0 1) rest b)
  | [], x, b, hx => by
    rw [winsFrom_nil] at hx
    subst hx
    cases b <;> simp [toggleMoves]
  | y :: rest, x, false, hx => by
    rw [winsFrom_cons] at hx
    simp only [Bool.false_eq_true, ↓reduceIte, toggleMoves, winsFrom_cons]
    rcases hx with rfl | hrest
    · exact Or.inl rfl
    · refine Or.inr ?_
      rintro s (rfl | rfl)
      · have hs : permAct (Equiv.swap (0 : Fin 3) 1) (x + y) =
            permAct (Equiv.swap 0 1) (permAct 1 (x + y)) := by simp
        rw [hs]
        exact winsFrom_toggleMoves rest (permAct 1 (x + y)) true (hrest 1 (one_mem_rotationSet 3))
      · have hrot : Equiv.swap (0 : Fin 3) 2 = Equiv.swap 0 1 * ((rotateStep 3 ^ 1)⁻¹) := by
          ext i
          fin_cases i <;> rfl
        have hact : permAct (Equiv.swap (0 : Fin 3) 2) (x + y) =
            permAct (Equiv.swap 0 1) (permAct ((rotateStep 3 ^ 1)⁻¹) (x + y)) := by
          rw [hrot, permAct_mul]
        rw [hact]
        exact winsFrom_toggleMoves rest (permAct ((rotateStep 3 ^ 1)⁻¹) (x + y)) true
          (hrest _ (inv_rotateStep_pow_mem_rotationSet 3 1))
  | y :: rest, x, true, hx => by
    rw [winsFrom_cons] at hx
    simp only [↓reduceIte, toggleMoves, winsFrom_cons]
    rcases hx with rfl | hrest
    · exact Or.inl (permAct_zero _)
    · refine Or.inr ?_
      rintro s (rfl | rfl)
      · have hsw : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 1 = 1 := by
          ext i
          fin_cases i <;> rfl
        have hact : permAct (Equiv.swap (0 : Fin 3) 1)
            (permAct (Equiv.swap 0 1) x + permAct (Equiv.swap 0 1) y) =
            permAct 1 (x + y) := by
          rw [← permAct_add, ← permAct_mul, hsw]
        rw [hact]
        exact winsFrom_toggleMoves rest (permAct 1 (x + y)) false
          (hrest 1 (one_mem_rotationSet 3))
      · have hrot : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 = rotateStep 3 := by
          ext i
          fin_cases i <;> rfl
        have hact : permAct (Equiv.swap (0 : Fin 3) 2)
            (permAct (Equiv.swap 0 1) x + permAct (Equiv.swap 0 1) y) =
            permAct (rotateStep 3) (x + y) := by
          rw [← permAct_add, ← permAct_mul, hrot]
        rw [hact]
        exact winsFrom_toggleMoves rest (permAct (rotateStep 3) (x + y)) false
          (hrest (rotateStep 3) (rotateStep_mem_rotationSet 3))

/-- For `S = {Equiv.swap 0 1, Equiv.swap 0 2} ⊆ S_3`, the identity is not in `S` and
`|⟨S⟩| = 6`, yet the `(S, 3)`-game is winnable. -/
theorem footnote_1_no_id_counterexample :
    let S : Set (Equiv.Perm (Fin 3)) := {Equiv.swap 0 1, Equiv.swap 0 2}
    (1 : Equiv.Perm (Fin 3)) ∉ S ∧ Nat.card (Subgroup.closure S) = 6 ∧ CanWin 3 3 S := by
  intro S
  refine ⟨?_, ?_, ?_⟩
  · rintro (h01 | h02)
    · have h0 := congrFun (congrArg DFunLike.coe h01) 0
      revert h0
      decide
    · have h0 := congrFun (congrArg DFunLike.coe h02) 0
      revert h0
      decide
  · have hcl : Subgroup.closure S = ⊤ := by
      rw [eq_top_iff]
      intro σ _
      have ha : Equiv.swap (0 : Fin 3) 1 ∈ Subgroup.closure S :=
        Subgroup.subset_closure (Or.inl rfl)
      have hb : Equiv.swap (0 : Fin 3) 2 ∈ Subgroup.closure S :=
        Subgroup.subset_closure (Or.inr rfl)
      have hba : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 ∈ Subgroup.closure S :=
        (Subgroup.closure S).mul_mem hb ha
      have hab : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 ∈ Subgroup.closure S :=
        (Subgroup.closure S).mul_mem ha hb
      have haba : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 * Equiv.swap 0 1 ∈
          Subgroup.closure S :=
        (Subgroup.closure S).mul_mem hab ha
      have h01 : σ 0 ≠ σ 1 := fun h ↦ absurd (σ.injective h) (by decide)
      have h02 : σ 0 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
      have h12 : σ 1 ≠ σ 2 := fun h ↦ absurd (σ.injective h) (by decide)
      have hc : (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) ∨
          (σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2) ∨
          (σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0) ∨
          (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∨
          (σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1) ∨
          (σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1) := by
        generalize ha0 : σ 0 = x0 at h01 h02
        generalize ha1 : σ 1 = x1 at h01 h12
        generalize ha2 : σ 2 = x2 at h02 h12
        fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> revert h01 h02 h12 <;> decide
      have hext : ∀ g : Equiv.Perm (Fin 3),
          σ 0 = g 0 → σ 1 = g 1 → σ 2 = g 2 → σ = g := fun g e0 e1 e2 ↦
        Equiv.Perm.ext fun i ↦ by fin_cases i <;> assumption
      rcases hc with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
          ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact (hext 1 h0 h1 h2) ▸ (Subgroup.closure S).one_mem
      · exact (hext (Equiv.swap 0 1)
          (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide))) ▸ ha
      · exact (hext (Equiv.swap 0 2)
          (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide))) ▸ hb
      · exact (hext (Equiv.swap 0 2 * Equiv.swap 0 1)
          (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide))) ▸ hba
      · exact (hext (Equiv.swap 0 1 * Equiv.swap 0 2)
          (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide))) ▸ hab
      · exact (hext (Equiv.swap 0 1 * Equiv.swap 0 2 * Equiv.swap 0 1)
          (h0.trans (by decide)) (h1.trans (by decide)) (h2.trans (by decide))) ▸ haba
    rw [hcl, Nat.card_congr Subgroup.topEquiv.toEquiv, Nat.card_perm, Nat.card_fin]
    decide
  · obtain ⟨moves, hmoves⟩ :=
      lemma_6_3 Nat.prime_three (rotationSubgroup 3) (by rw [natCard_rotationSubgroup (by decide),
        pow_one])
    refine ⟨toggleMoves (Equiv.swap 0 1) moves false, fun x ↦ ?_⟩
    simpa using winsFrom_toggleMoves moves x false (hmoves x)

end FootnoteCounterexamples

end Papers.arxiv_2112_04965

end
