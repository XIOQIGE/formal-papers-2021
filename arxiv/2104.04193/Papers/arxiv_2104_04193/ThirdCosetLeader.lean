module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinmei Huang, Qin Yue, Yansheng Wu,
   Xiaoping Shi, "Ternary primitive LCD BCH codes", arXiv:2104.04193 (v1),
   https://arxiv.org/abs/2104.04193. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04193.TernaryCosetWords

/-!
# Third Largest Absolute Coset Leader ($m \equiv 0 \pmod 4$)

This module formalizes Theorem 3.3(1) (``) of Huang, Yue, Wu, and Shi, *Ternary
primitive LCD BCH codes* (`arXiv:2104.04193v1`), determining the third largest absolute coset
leader $\delta_3 = (3^m - 1)/5$ of $3$-cyclotomic cosets modulo $n = 3^m - 1$ for
$m \equiv 0 \pmod 4$ ($m \ge 4$) under standard Lean axioms, together with the counterexample for
the literal $4$-tuple written in Theorem 3.3(1). (The $m \equiv 2 \pmod 4$ case of Theorem 3.3(2)
is formalized in `Papers.arxiv_2104_04193.ThirdCosetLeaderModTwo`.)

## Main declarations

- `Papers.arxiv_2104_04193.five_mul_delta3ModFourZero`,
  `Papers.arxiv_2104_04193.delta3ModFourZero_pos`,
  `Papers.arxiv_2104_04193.delta3ModFourZero_lt_delta2Even`,
  `Papers.arxiv_2104_04193.cyclotomicCoset_delta3ModFourZero`,
  `Papers.arxiv_2104_04193.card_cyclotomicCoset_delta3ModFourZero`,
  `Papers.arxiv_2104_04193.absCosetLeader_delta3ModFourZero`,
  `Papers.arxiv_2104_04193.absCosetLeader_lt_delta3ModFourZero`,
  `Papers.arxiv_2104_04193.theorem_3_3_1`:
  the third largest absolute coset leader $\delta_3 = (3^m - 1)/5$ for $m \equiv 0 \pmod 4$
  ($m \ge 4$), with $C_{\delta_3} = \{\delta_3, 2\delta_3, n - 2\delta_3, n - \delta_3\}$ and
  $|C_{\delta_3}| = 4$.
- `Papers.arxiv_2104_04193.card_literal_set_thm3_3_1_eq_three`,
  `Papers.arxiv_2104_04193.literal_set_thm3_3_1_ne_cyclotomicCoset`:
  formal verification that the literal set $\{\delta_3, 2\delta_3, n - 3\delta_3, n - 2\delta_3\}$
  stated in Theorem 3.3(1) has cardinality $3$ rather than $4$ and omits $n - \delta_3$.

## Source correspondence

- `Ternary_LCD_AMC.tex`:
  - Section 3, Theorem 3.3(1) (``, lines 369–371):
    `cyclotomicCoset_delta3ModFourZero`, `card_cyclotomicCoset_delta3ModFourZero`,
    `absCosetLeader_delta3ModFourZero`, `absCosetLeader_lt_delta3ModFourZero`, `theorem_3_3_1`,
    `card_literal_set_thm3_3_1_eq_three`, `literal_set_thm3_3_1_ne_cyclotomicCoset`.

## Formalization Notes

- In Theorem 3.3(1) (``, line 371, repeated on line 381), for $m \equiv 0 \pmod 4$
  ($m \ge 4$) and $\delta_3 = (3^m - 1)/5 = n/5$, the coset $C_{\delta_3}$ is printed as
  $\{\delta_3, 2\delta_3, n - 3\delta_3, n - 2\delta_3\}$. Because $n = 5\delta_3$, we have
  $n - 3\delta_3 = 2\delta_3$, so the literal $4$-tuple has only $3$ distinct elements and omits
  $3^2 \delta_3 \bmod n = 4\delta_3 = n - \delta_3$ (even though line 381 states
  $C_{\delta_3} = C_{n - \delta_3}$). The true $4$-element coset is
  $C_{\delta_3} = \{\delta_3, 2\delta_3, n - 2\delta_3, n - \delta_3\}$
  (`cyclotomicCoset_delta3ModFourZero`, with the literal-set discrepancy recorded in
  `card_literal_set_thm3_3_1_eq_three` and `literal_set_thm3_3_1_ne_cyclotomicCoset`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2104_04193

section Theorem33Mod0

private lemma three_pow_mod_five_of_mod_four_zero {m : ℕ} (hm4 : m % 4 = 0) :
    3 ^ m % 5 = 1 := by
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hm4
  rw [ht, pow_mul]; clear ht
  induction t with | zero => decide | succ t ih => rw [pow_succ, Nat.mul_mod, ih]; decide

/-- When $4 \mid m$, $5 \delta_3 = 3^m - 1$. -/
theorem five_mul_delta3ModFourZero {m : ℕ} (hm4 : m % 4 = 0) :
    5 * delta3ModFourZero m = ternaryLen m := by
  rw [delta3ModFourZero_def, ternaryLen_def]
  have := three_pow_mod_five_of_mod_four_zero hm4
  have := Nat.one_le_pow m 3 (by decide)
  omega

/-- For $m \ge 4$ with $4 \mid m$, $0 < \delta_3$. -/
theorem delta3ModFourZero_pos {m : ℕ} (hm4 : 4 ≤ m) (hmod : m % 4 = 0) :
    0 < delta3ModFourZero m := by
  have h5 := five_mul_delta3ModFourZero hmod
  have hpow : 3 ^ 4 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm4
  have hlen : 80 ≤ ternaryLen m := by rw [ternaryLen_def]; omega
  omega

/-- For $m \ge 4$ with $4 \mid m$, $\delta_3 < \delta_2$. -/
theorem delta3ModFourZero_lt_delta2Even {m : ℕ} (hm4 : 4 ≤ m) (hmod : m % 4 = 0) :
    delta3ModFourZero m < delta2Even m := by
  have := five_mul_delta3ModFourZero hmod
  have := delta3ModFourZero_pos hm4 hmod
  have := four_mul_delta2Even (Nat.even_iff.mpr (by omega : m % 2 = 0))
  omega

private lemma natCast_delta3ModFourZero_mul_three_pow {m : ℕ} (hm4 : m % 4 = 0) :
    let δ : ZMod (ternaryLen m) := (delta3ModFourZero m : ZMod (ternaryLen m))
    δ * (3 : ZMod (ternaryLen m)) ^ 0 = δ ∧
      δ * (3 : ZMod (ternaryLen m)) ^ 1 = -(2 * δ) ∧
      δ * (3 : ZMod (ternaryLen m)) ^ 2 = -δ ∧
      δ * (3 : ZMod (ternaryLen m)) ^ 3 = 2 * δ := by
  have h5z : (5 : ZMod (ternaryLen m)) * (delta3ModFourZero m : ZMod (ternaryLen m)) = 0 := by
    have hcast : ((5 * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)) = 0 := by
      rw [five_mul_delta3ModFourZero hm4, ZMod.natCast_self]
    simpa [Nat.cast_mul] using hcast
  dsimp only; set δ : ZMod (ternaryLen m) := (delta3ModFourZero m : ZMod (ternaryLen m))
  refine ⟨by simp, ?_, ?_, ?_⟩
  · calc δ * 3 ^ 1 = 5 * δ - 2 * δ := by ring
      _ = -(2 * δ) := by rw [h5z, zero_sub]
  · calc δ * 3 ^ 2 = 2 * (5 * δ) - δ := by ring
      _ = -δ := by rw [h5z, mul_zero, zero_sub]
  · calc δ * 3 ^ 3 = 5 * (5 * δ) + 2 * δ := by ring
      _ = 2 * δ := by rw [h5z, mul_zero, zero_add]

/-- For $m \ge 4$ with $4 \mid m$ and $n = 3^m - 1$, the $3$-cyclotomic coset of $\delta_3 = n/5$
equals $\{\delta_3, 2\delta_3, n - 2\delta_3, n - \delta_3\}$. -/
theorem cyclotomicCoset_delta3ModFourZero {m : ℕ} (hm4 : 4 ≤ m) (hmod : m % 4 = 0) :
    ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourZero m : ZMod (ternaryLen m)) =
      {(delta3ModFourZero m : ZMod (ternaryLen m)),
        (2 * delta3ModFourZero m : ZMod (ternaryLen m)),
        ((ternaryLen m - 2 * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)),
        ((ternaryLen m - delta3ModFourZero m : ℕ) : ZMod (ternaryLen m))} := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have h5 := five_mul_delta3ModFourZero hmod
  have hmul := natCast_delta3ModFourZero_mul_three_pow hmod
  set δ : ZMod (ternaryLen m) := (delta3ModFourZero m : ZMod (ternaryLen m))
  have hsub1 : ((ternaryLen m - delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)) = -δ := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
  have hsub2 : ((ternaryLen m - 2 * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)) = -(2 * δ) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]; push_cast; rfl
  have h4pow : δ * (3 : ZMod (ternaryLen m)) ^ 4 = δ := by
    calc δ * 3 ^ 4 = (δ * 3 ^ 2) * 3 ^ 2 := by ring
      _ = (-δ) * 3 ^ 2 := by rw [hmul.2.2.1]
      _ = -(δ * 3 ^ 2) := by ring
      _ = δ := by rw [hmul.2.2.1, neg_neg]
  ext x; rw [ZMod.mem_cyclotomicCoset]
  simp only [Finset.mem_insert, Finset.mem_singleton, hsub1, hsub2]
  constructor
  · rintro ⟨k, hk⟩
    have hpow4 : ∀ r : ℕ, δ * ((3 : ZMod (ternaryLen m)) ^ 4) ^ r = δ := fun r ↦ by
      induction r with | zero => simp | succ r ih => rw [pow_succ, ← mul_assoc, ih, h4pow]
    have hmul_mod : δ * ((3 : ℕ) : ZMod (ternaryLen m)) ^ k =
        δ * (3 : ZMod (ternaryLen m)) ^ (k % 4) := by
      calc δ * ((3 : ℕ) : ZMod (ternaryLen m)) ^ k
          = (δ * ((3 : ZMod (ternaryLen m)) ^ 4) ^ (k / 4)) *
              (3 : ZMod (ternaryLen m)) ^ (k % 4) := by
              rw [Nat.cast_ofNat, ← Nat.div_add_mod k 4, pow_add, pow_mul, mul_assoc,
                Nat.div_add_mod]
        _ = δ * (3 : ZMod (ternaryLen m)) ^ (k % 4) := by rw [hpow4]
    rw [hk, hmul_mod]
    have hlt4 := Nat.mod_lt k (by decide : 0 < 4)
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h0 | h1 | h2 | h3
    · rw [h0, hmul.1]; exact Or.inl rfl
    · rw [h1, hmul.2.1]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [h2, hmul.2.2.1]; exact Or.inr (Or.inr (Or.inr rfl))
    · rw [h3, hmul.2.2.2]; exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, hmul.1.symm⟩
    · exact ⟨3, by simpa using hmul.2.2.2.symm⟩
    · exact ⟨1, hmul.2.1.symm⟩
    · exact ⟨2, hmul.2.2.1.symm⟩

private lemma delta3ModFourZero_mul_injOn {m : ℕ} (hm4 : 4 ≤ m) (hmod : m % 4 = 0) :
    Set.InjOn (fun a : ℕ ↦ ((a * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)))
      ({1, 2, 3, 4} : Finset ℕ) := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have h5 := five_mul_delta3ModFourZero hmod
  have hpos := delta3ModFourZero_pos hm4 hmod
  intro a ha b hb heq
  have hlt : ∀ c ∈ ({1, 2, 3, 4} : Finset ℕ), c * delta3ModFourZero m < ternaryLen m :=
    fun c hc ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl <;> omega
  have hv := congrArg ZMod.val heq
  change ((a * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)).val =
    ((b * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)).val at hv
  rw [ZMod.val_natCast_of_lt (hlt a ha), ZMod.val_natCast_of_lt (hlt b hb)] at hv
  exact Nat.eq_of_mul_eq_mul_right hpos hv

/-- For $m \ge 4$ with $4 \mid m$, $|C_{\delta_3}| = 4$. -/
@[simp, grind =]
theorem card_cyclotomicCoset_delta3ModFourZero {m : ℕ} (hm4 : 4 ≤ m) (hmod : m % 4 = 0) :
    #(ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourZero m : ZMod (ternaryLen m))) = 4 := by
  have h5 := five_mul_delta3ModFourZero hmod
  have himg : ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourZero m : ZMod (ternaryLen m)) =
      ({1, 2, 3, 4} : Finset ℕ).image
        (fun a : ℕ ↦ ((a * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m))) := by
    rw [cyclotomicCoset_delta3ModFourZero hm4 hmod]; ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    have h1 : (delta3ModFourZero m : ZMod (ternaryLen m)) =
        ((1 * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)) := by simp
    have h2 : (2 * delta3ModFourZero m : ZMod (ternaryLen m)) =
        ((2 * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)) := by push_cast; rfl
    have h3 : ((ternaryLen m - 2 * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)) =
        ((3 * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)) := by congr 1; omega
    have h4 : ((ternaryLen m - delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)) =
        ((4 * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)) := by congr 1; omega
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, Or.inl rfl, h1.symm⟩
      · exact ⟨2, Or.inr (Or.inl rfl), h2.symm⟩
      · exact ⟨3, Or.inr (Or.inr (Or.inl rfl)), h3.symm⟩
      · exact ⟨4, Or.inr (Or.inr (Or.inr rfl)), h4.symm⟩
    · rintro ⟨_, rfl | rfl | rfl | rfl, rfl⟩
      · exact Or.inl h1.symm
      · exact Or.inr (Or.inl h2.symm)
      · exact Or.inr (Or.inr (Or.inl h3.symm))
      · exact Or.inr (Or.inr (Or.inr h4.symm))
  rw [himg, Finset.card_image_of_injOn (delta3ModFourZero_mul_injOn hm4 hmod)]; decide

/-- For $m \ge 4$ with $4 \mid m$, $\mathrm{absCosetLeader}(n, 3, \delta_3) = \delta_3$. -/
@[simp, grind =]
theorem absCosetLeader_delta3ModFourZero {m : ℕ} (hm4 : 4 ≤ m) (hmod : m % 4 = 0) :
    absCosetLeader (ternaryLen m) 3 (delta3ModFourZero m : ZMod (ternaryLen m)) =
      delta3ModFourZero m := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have h5 := five_mul_delta3ModFourZero hmod
  have hpos := delta3ModFourZero_pos hm4 hmod
  refine le_antisymm ?_ ?_
  · exact (absCosetLeader_le_val (ZMod.self_mem_cyclotomicCoset _ 3 _)).trans
      (le_of_eq (ZMod.val_natCast_of_lt (by omega)))
  · rw [le_absCosetLeader_iff]; intro k hk
    rw [cyclotomicCoset_delta3ModFourZero hm4 hmod] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    have hv : ∀ a : ℕ, 1 ≤ a → a ≤ 4 →
        ((a * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)).val = a * delta3ModFourZero m :=
      fun a _ ha4 ↦ ZMod.val_natCast_of_lt (by
        calc a * delta3ModFourZero m ≤ 4 * delta3ModFourZero m := Nat.mul_le_mul_right _ ha4
          _ < ternaryLen m := by omega)
    rcases hk with rfl | rfl | rfl | rfl
    · have h1 := hv 1 (by decide) (by decide); simp only [one_mul] at h1
      rw [h1]; exact ⟨le_rfl, by omega⟩
    · have h2 := hv 2 (by decide) (by decide); push_cast at h2; rw [h2]; exact ⟨by omega, by omega⟩
    · have h3 : ((ternaryLen m - 2 * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)).val =
          3 * delta3ModFourZero m := by rw [ZMod.val_natCast_of_lt (by omega)]; omega
      rw [h3]; exact ⟨by omega, by omega⟩
    · have h4 : ((ternaryLen m - delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)).val =
          4 * delta3ModFourZero m := by rw [ZMod.val_natCast_of_lt (by omega)]; omega
      rw [h4]; exact ⟨by omega, by omega⟩

private def delta3ModFourZeroWord (m : ℕ) : ZMod m → Fin 3 :=
  fun i ↦ if i.val % 4 = 0 then 0 else if i.val % 4 = 2 then 2 else 1

private lemma delta3ModFourZeroWord_nat {m : ℕ} (hm4 : 4 ≤ m) (j : ℕ) (hj : j < m) :
    delta3ModFourZeroWord m (j : ZMod m) =
      if j % 4 = 0 then 0 else if j % 4 = 2 then 2 else 1 := by
  have hm : 0 < m := by omega
  have _ : NeZero m := ⟨hm.ne'⟩
  dsimp [delta3ModFourZeroWord]; rw [ZMod.val_natCast_of_lt hj]

private lemma evalWord_delta3ModFourZeroWord {m : ℕ} (hm4 : 4 ≤ m) (hmod : m % 4 = 0) :
    evalWord (delta3ModFourZeroWord m) = delta3ModFourZero m := by
  have hm : 0 < m := by omega
  have _ : NeZero m := ⟨hm.ne'⟩
  have hshift2 : shiftWord 2 (delta3ModFourZeroWord m) = compWord (delta3ModFourZeroWord m) := by
    ext i; rw [shiftWord_apply]; dsimp [compWord, delta3ModFourZeroWord]
    have hval2 : (i + 2 : ZMod m).val = (i.val + 2) % m := by
      conv_lhs => rw [← ZMod.natCast_zmod_val i, ← Nat.cast_two, ← Nat.cast_add, ZMod.val_natCast]
    rw [hval2, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hmod)]
    have hir := Nat.mod_lt i.val (by decide : 0 < 4)
    rcases (by omega : i.val % 4 = 0 ∨ i.val % 4 = 1 ∨ i.val % 4 = 2 ∨ i.val % 4 = 3) with
      h | h | h | h <;> simp [Nat.add_mod, h]
  have h3_0 := three_mul_evalWord hm (delta3ModFourZeroWord m)
  have h3_1 := three_mul_evalWord hm (shiftWord 1 (delta3ModFourZeroWord m))
  have hshift11 : shiftWord 1 (shiftWord 1 (delta3ModFourZeroWord m)) =
      shiftWord 2 (delta3ModFourZeroWord m) := by rw [shiftWord_add]; congr 1; ring
  have hw0 : delta3ModFourZeroWord m 0 = 0 := by simp [delta3ModFourZeroWord]
  have hw1 : shiftWord 1 (delta3ModFourZeroWord m) 0 = 1 := by
    simpa [shiftWord_apply] using delta3ModFourZeroWord_nat hm4 1 (by omega)
  rw [hw0] at h3_0; rw [hshift11, hshift2, hw1] at h3_1
  have hsum := evalWord_add_compWord (delta3ModFourZeroWord m)
  have h5 := five_mul_delta3ModFourZero hmod
  omega

private lemma eq_delta3ModFourZeroWord_of_prefix {m : ℕ} (hm4 : 4 ≤ m) (hmod : m % 4 = 0)
    {u : ZMod m → Fin 3} (hu : ForbiddenWordProps u)
    (hge : AbsLeaderGe u (delta3ModFourZero m)) (hu0 : u 0 = 0) (hu1 : u 1 = 1) :
    u = delta3ModFourZeroWord m := by
  have hm : 0 < m := by omega
  have _ : NeZero m := ⟨hm.ne'⟩
  have hstep : ∀ t : ℕ,
      u (2 * t : ZMod m) = (if t % 2 = 0 then 0 else 2) ∧ u (2 * t + 1 : ZMod m) = 1 := by
    intro t
    induction t with
    | zero => simpa using ⟨hu0, hu1⟩
    | succ t ih =>
      rcases ih with ⟨ih0, ih1⟩
      let v : ZMod m → Fin 3 := if t % 2 = 0 then shiftWord (2 * t : ZMod m) u
        else compWord (shiftWord (2 * t : ZMod m) u)
      have hv_props : ForbiddenWordProps v := by
        dsimp [v]; split_ifs <;> [exact hu.shift _; exact (hu.shift _).compWord]
      have hv_ge : AbsLeaderGe v (delta3ModFourZero m) := by
        dsimp [v]; split_ifs <;> [exact hge.shift _; exact (hge.shift _).comp]
      have hv0 : v 0 = 0 := by
        dsimp [v]; split_ifs with ht
        · simpa [shiftWord_apply, ht] using ih0
        · exact compWord_apply_eq_zero (by simpa [shiftWord_apply, ht] using ih0)
      have hv1 : v 1 = 1 := by
        dsimp [v]; split_ifs
        · simpa [shiftWord_apply, add_comm] using ih1
        · exact compWord_apply_eq_one (by simpa [shiftWord_apply, add_comm] using ih1)
      have hv2 : v 2 = 2 := by
        rcases hv_props.one_neighbors hv1 with ⟨_, h2⟩ | ⟨h2, _⟩
        · simpa [show (1 : ZMod m) + 1 = 2 by ring] using h2
        · exfalso; rw [sub_self, hv0] at h2; exact absurd h2 (by decide)
      have hv3_ne2 : v 3 ≠ 2 := fun h3 ↦
        hv_props.no_two_two 2 ⟨hv2, by simpa [show (2 : ZMod m) + 1 = 3 by ring] using h3⟩
      have hv3_ne0 : v 3 ≠ 0 := by
        intro h3
        have hlt : evalWord v < evalWord (delta3ModFourZeroWord m) := by
          refine evalWord_lt_of_prefix v (delta3ModFourZeroWord m) (by omega : 3 < m) ?_ ?_
          · intro j hj; rw [delta3ModFourZeroWord_nat hm4 j (by omega)]
            rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
              [simpa using hv0; simpa using hv1; simpa using hv2]
          · rw [delta3ModFourZeroWord_nat hm4 3 (by omega)]
            change v 3 < (1 : Fin 3); rw [h3]; decide
        rw [evalWord_delta3ModFourZeroWord hm4 hmod] at hlt
        have h0v : delta3ModFourZero m ≤ evalWord v := by
          have h00 := hv_ge.1 0
          rwa [show shiftWord 0 v = v by ext i; simp [shiftWord_apply]] at h00
        omega
      have hv3 : v 3 = 1 := by
        match h3 : v 3 with | 0 => exact (hv3_ne0 h3).elim | 1 => rfl | 2 => exact (hv3_ne2 h3).elim
      have h2e : (2 * ((t + 1 : ℕ) : ZMod m)) = 2 + 2 * (t : ZMod m) := by push_cast; ring
      have h3e : (2 + 2 * (t : ZMod m) + 1 : ZMod m) = 3 + 2 * (t : ZMod m) := by ring
      dsimp [v] at hv2 hv3; split_ifs at hv2 hv3 with ht
      · have ht1 : (t + 1) % 2 ≠ 0 := by omega
        simp only [ht1, ↓reduceIte]; rw [h2e, h3e]
        exact ⟨by simpa [shiftWord_apply] using hv2, by simpa [shiftWord_apply] using hv3⟩
      · have ht1 : (t + 1) % 2 = 0 := by omega
        simp only [ht1, ↓reduceIte]; rw [h2e, h3e]
        rw [Fin.ext_iff, compWord_apply_val] at hv2 hv3
        have ha := (u (2 + 2 * (t : ZMod m))).isLt
        have hb := (u (3 + 2 * (t : ZMod m))).isLt
        change 2 - (u (2 + 2 * (t : ZMod m))).val = 2 at hv2
        change 2 - (u (3 + 2 * (t : ZMod m))).val = 1 at hv3
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  ext i; rw [← ZMod.natCast_zmod_val i, delta3ModFourZeroWord_nat hm4 i.val i.val_lt]
  rcases Nat.even_or_odd' i.val with ⟨t, ht | ht⟩
  · have hcast : (i.val : ZMod m) = 2 * (t : ZMod m) := by rw [ht]; push_cast; rfl
    rw [hcast, (hstep t).1, ht]
    by_cases hte : t % 2 = 0
    · have h4 : 2 * t % 4 = 0 := by omega
      simp [hte, h4]
    · have h4 : 2 * t % 4 = 2 := by omega
      simp [hte, h4]
  · have hcast : (i.val : ZMod m) = 2 * (t : ZMod m) + 1 := by rw [ht]; push_cast; rfl
    rw [hcast, (hstep t).2]
    have h1 : i.val % 4 ≠ 0 := by omega
    have h2 : i.val % 4 ≠ 2 := by omega
    simp [h1, h2]

/-- For $m \ge 4$ with $4 \mid m$ and $s \notin C_{\delta_1} \cup C_{\delta_2} \cup C_{\delta_3}$,
$\mathrm{absCosetLeader}(n, 3, s) < \delta_3$. -/
theorem absCosetLeader_lt_delta3ModFourZero {m : ℕ} (hm4 : 4 ≤ m) (hmod : m % 4 = 0)
    {s : ZMod (ternaryLen m)}
    (hs1 : s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)))
    (hs2 : s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m)))
    (hs3 : s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourZero m : ZMod (ternaryLen m))) :
    absCosetLeader (ternaryLen m) 3 s < delta3ModFourZero m := by
  have hm : 0 < m := by omega
  have hme : Even m := Nat.even_iff.mpr (by omega : m % 2 = 0)
  have _ : NeZero m := ⟨hm.ne'⟩
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  by_contra! hle
  have hs0 : s ≠ 0 := by
    intro hz; subst hz
    have h0 : absCosetLeader (ternaryLen m) 3 0 = 0 := Nat.le_zero.mp
      ((absCosetLeader_le_val (ZMod.self_mem_cyclotomicCoset _ 3 _)).trans (by simp))
    have := delta3ModFourZero_pos hm4 hmod; omega
  have hs1' : s ≠ (delta1 m : ZMod (ternaryLen m)) :=
    fun h ↦ hs1 (h ▸ ZMod.self_mem_cyclotomicCoset _ 3 _)
  have hd_lt : delta3ModFourZero m < ternaryLen m := by
    have := five_mul_delta3ModFourZero hmod; have := delta3ModFourZero_pos hm4 hmod; omega
  have hge := absLeaderGe_of_le_absCosetLeader hm hle
  have hd_word := evalWord_delta3ModFourZeroWord hm4 hmod
  have hprops := forbiddenWordProps_of_prefix hm4 hs0 hs1' hge hd_word
    (by simp [delta3ModFourZeroWord]) (by simpa using delta3ModFourZeroWord_nat hm4 1 (by omega))
    (by simpa using delta3ModFourZeroWord_nat hm4 2 (by omega))
  rcases exists_one_of_forbiddenWordProps (by omega : 2 ≤ m) hme hs2 hprops with ⟨i, hi⟩
  have hword_d := wordOfZMod_eq_of_evalWord_eq hm hd_lt hd_word
  rcases hprops.one_neighbors hi with ⟨h0, _⟩ | ⟨h2, _⟩
  · have hu_eq := eq_delta3ModFourZeroWord_of_prefix hm4 hmod (hprops.shift (i - 1))
      (hge.shift (i - 1)) (by simpa [shiftWord_apply] using h0)
      (by simpa [shiftWord_apply, sub_add_cancel] using hi)
    rw [← hword_d] at hu_eq
    exact hs3 (mem_cyclotomicCoset_of_shiftWord_eq hm (i - 1) hu_eq)
  · have hu_eq := eq_delta3ModFourZeroWord_of_prefix hm4 hmod (hprops.shift (i - 1)).compWord
      (hge.shift (i - 1)).comp
      (compWord_apply_eq_zero (by simpa [shiftWord_apply] using h2))
      (compWord_apply_eq_one (by simpa [shiftWord_apply, sub_add_cancel] using hi))
    rw [← hword_d] at hu_eq
    have hmem_neg := mem_cyclotomicCoset_neg_of_comp_shiftWord_eq hm (i - 1) hu_eq
    have hneg_in : -(delta3ModFourZero m : ZMod (ternaryLen m)) ∈
        ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourZero m : ZMod (ternaryLen m)) := by
      rw [cyclotomicCoset_delta3ModFourZero hm4 hmod]
      have h5 := five_mul_delta3ModFourZero hmod
      have hsub1 : ((ternaryLen m - delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)) =
          -(delta3ModFourZero m : ZMod (ternaryLen m)) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      rw [hsub1]; simp
    rw [ZMod.cyclotomicCoset_eq_of_mem (coprime_three_ternaryLen hm) hneg_in] at hmem_neg
    exact hs3 hmem_neg

/-- For $m \ge 4$ with $4 \mid m$ and $n = 3^m - 1$, $\delta_3 = (3^m - 1)/5$ is the third largest
absolute coset leader modulo $n$, with $C_{\delta_3} = \{\delta_3, 2\delta_3, n - 2\delta_3,
n - \delta_3\}$ and $|C_{\delta_3}| = 4$. -/
theorem theorem_3_3_1 {m : ℕ} (hm4 : 4 ≤ m) (hmod : m % 4 = 0) :
    ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourZero m : ZMod (ternaryLen m)) =
        {(delta3ModFourZero m : ZMod (ternaryLen m)),
          (2 * delta3ModFourZero m : ZMod (ternaryLen m)),
          ((ternaryLen m - 2 * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)),
          ((ternaryLen m - delta3ModFourZero m : ℕ) : ZMod (ternaryLen m))} ∧
      #(ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourZero m : ZMod (ternaryLen m))) = 4 ∧
      absCosetLeader (ternaryLen m) 3 (delta3ModFourZero m : ZMod (ternaryLen m)) =
        delta3ModFourZero m ∧
      delta3ModFourZero m < delta2Even m ∧
      (∀ s : ZMod (ternaryLen m),
        s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)) →
        s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m)) →
        s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourZero m : ZMod (ternaryLen m)) →
          absCosetLeader (ternaryLen m) 3 s < delta3ModFourZero m) :=
  ⟨cyclotomicCoset_delta3ModFourZero hm4 hmod, card_cyclotomicCoset_delta3ModFourZero hm4 hmod,
    absCosetLeader_delta3ModFourZero hm4 hmod, delta3ModFourZero_lt_delta2Even hm4 hmod,
    fun _ hs1 hs2 hs3 ↦ absCosetLeader_lt_delta3ModFourZero hm4 hmod hs1 hs2 hs3⟩

/-- For $m \ge 4$ with $4 \mid m$ and $n = 3^m - 1 = 5\delta_3$, the literal four-term set
$\{\delta_3, 2\delta_3, n - 3\delta_3, n - 2\delta_3\}$ has cardinality $3$ rather than $4$
because $n - 3\delta_3 = 2\delta_3$. -/
theorem card_literal_set_thm3_3_1_eq_three {m : ℕ} (hm4 : 4 ≤ m) (hmod : m % 4 = 0) :
    #({(delta3ModFourZero m : ZMod (ternaryLen m)),
        (2 * delta3ModFourZero m : ZMod (ternaryLen m)),
        ((ternaryLen m - 3 * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)),
        ((ternaryLen m - 2 * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m))} :
        Finset (ZMod (ternaryLen m))) = 3 := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have h5 := five_mul_delta3ModFourZero hmod
  have himg :
      ({(delta3ModFourZero m : ZMod (ternaryLen m)),
        (2 * delta3ModFourZero m : ZMod (ternaryLen m)),
        ((ternaryLen m - 3 * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)),
        ((ternaryLen m - 2 * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m))} :
        Finset (ZMod (ternaryLen m))) =
      ({1, 2, 3} : Finset ℕ).image
        (fun a : ℕ ↦ ((a * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m))) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    have h1 : (delta3ModFourZero m : ZMod (ternaryLen m)) =
        ((1 * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)) := by simp
    have h2 : (2 * delta3ModFourZero m : ZMod (ternaryLen m)) =
        ((2 * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)) := by push_cast; rfl
    have h3 : ((ternaryLen m - 3 * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)) =
        ((2 * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)) := by congr 1; omega
    have h4 : ((ternaryLen m - 2 * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)) =
        ((3 * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)) := by congr 1; omega
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, Or.inl rfl, h1.symm⟩
      · exact ⟨2, Or.inr (Or.inl rfl), h2.symm⟩
      · exact ⟨2, Or.inr (Or.inl rfl), h3.symm⟩
      · exact ⟨3, Or.inr (Or.inr rfl), h4.symm⟩
    · rintro ⟨_, rfl | rfl | rfl, rfl⟩
      · exact Or.inl h1.symm
      · exact Or.inr (Or.inl h2.symm)
      · exact Or.inr (Or.inr (Or.inr h4.symm))
  rw [himg, Finset.card_image_of_injOn
    ((delta3ModFourZero_mul_injOn hm4 hmod).mono (fun _ hx ↦ by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto))]
  decide

/-- For $m \ge 4$ with $4 \mid m$, the literal set $\{\delta_3, 2\delta_3, n - 3\delta_3,
n - 2\delta_3\}$ is not equal to the $3$-cyclotomic coset $C_{\delta_3}$. -/
theorem literal_set_thm3_3_1_ne_cyclotomicCoset {m : ℕ} (hm4 : 4 ≤ m) (hmod : m % 4 = 0) :
    ({(delta3ModFourZero m : ZMod (ternaryLen m)),
        (2 * delta3ModFourZero m : ZMod (ternaryLen m)),
        ((ternaryLen m - 3 * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m)),
        ((ternaryLen m - 2 * delta3ModFourZero m : ℕ) : ZMod (ternaryLen m))} :
        Finset (ZMod (ternaryLen m))) ≠
      ZMod.cyclotomicCoset (ternaryLen m) 3 (delta3ModFourZero m : ZMod (ternaryLen m)) := by
  intro heq
  have hcard := congrArg Finset.card heq
  rw [card_literal_set_thm3_3_1_eq_three hm4 hmod,
    card_cyclotomicCoset_delta3ModFourZero hm4 hmod] at hcard
  omega

end Theorem33Mod0

end Papers.arxiv_2104_04193
