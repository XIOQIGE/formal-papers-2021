module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: António Lages, Pedro Lopes, Petr
   Vojtěchovský, "A Sufficient Condition for a Quandle to be Latin", arXiv:2104.10199,
   https://arxiv.org/abs/2104.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.CycleStructure
public import Papers.arxiv_2104_10199.Defs

/-!
# Cycle Shifts, Magma LCM Divisibility, Cycle Refinement, and Latinity Criterion

Formalization of Lemma 3.1, Lemma 3.2, Proposition 3.3, Theorem 3.4, and Corollary 3.5 from
Section 3 (``) of António Lages, Pedro Lopes, and Petr Vojtěchovský,
*A Sufficient Condition for a Quandle to be Latin* (`arXiv:2104.10199`,
`main.tex`, lines 197--261), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
- `Papers.arxiv_2104_10199.zpow_sub_of_consecutive_cycle`,
  `Papers.arxiv_2104_10199.zpow_sub_of_cycle_enum`: integer-power shift formula along a
  consecutive cycle `(k, k + 1, ..., k + l)` and its finite cycle-enumeration bridge on
  `Equiv.Perm X`.
- `Papers.arxiv_2104_10199.magma_aut_minimalPeriod_dvd_lcm`,
  `Papers.arxiv_2104_10199.magma_aut_permOrbit_card_dvd_lcm`,
  `Papers.arxiv_2104_10199.rack_act'_permOrbit_card_dvd_lcm`: LCM divisibility of minimal
  periods and cycle-orbit cardinalities under magma and rack automorphisms.
- `Papers.arxiv_2104_10199.bijective_leftTrans_of_nodup_of_forall_unique_fixedPt`,
  `Papers.arxiv_2104_10199.sameCycle_act'_of_sameCycle_leftTrans`,
  `Papers.arxiv_2104_10199.orbitsFinset_leftTrans_subset_act'`,
  `Papers.arxiv_2104_10199.leftTrans_perm_and_cycle_subset`: bijectivity of `leftTrans i₀`
  and cycle refinement into `Rack.act' i₀` when `Rack.act' i₀` has distinct cycle lengths and
  every right translation has a unique fixed point.
- `Papers.arxiv_2104_10199.isLatin_of_forall_nodup_fullCycleType`,
  `Papers.arxiv_2104_10199.isLatin_of_profile_nodup`,
  `Papers.arxiv_2104_10199.isLatin_of_finite_of_distinct_periods`,
  `Papers.arxiv_2104_10199.isLatin_of_isConnected_of_nodup_connectedProfile`: sufficient
  conditions for a finite (or finite connected) quandle to be Latin when every right translation
  has cycles of distinct lengths.

## Source correspondence
`main.tex` (``, lines 197--261):
- ``: `zpow_sub_of_consecutive_cycle`, `zpow_sub_of_cycle_enum`.
- ``: `magma_aut_minimalPeriod_dvd_lcm`, `magma_aut_permOrbit_card_dvd_lcm`,
  `rack_act'_permOrbit_card_dvd_lcm`.
- ``: `bijective_leftTrans_of_nodup_of_forall_unique_fixedPt`,
  `sameCycle_act'_of_sameCycle_leftTrans`, `orbitsFinset_leftTrans_subset_act'`,
  `leftTrans_perm_and_cycle_subset`.
- ``: `isLatin_of_forall_nodup_fullCycleType`, `isLatin_of_profile_nodup`,
  `isLatin_of_finite_of_distinct_periods`.
- ``: `isLatin_of_isConnected_of_nodup_connectedProfile`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2104_10199

open Quandle
open scoped Quandles

/-! ### Consecutive-Cycle Shift Lemma (``) -/

/-- Shifting along a consecutive cycle `(k, k + 1, ..., k + l)` of `f : Equiv.Perm ℕ`
satisfies `(f ^ ((j : ℤ) - (i : ℤ))) i = j` for all `i, j ∈ [k, k + l]`. -/
theorem zpow_sub_of_consecutive_cycle (f : Equiv.Perm ℕ) {k l : ℕ}
    (hstep : ∀ m, k ≤ m → m < k + l → f m = m + 1) (hwrap : f (k + l) = k)
    {i j : ℕ} (hki : k ≤ i) (hil : i ≤ k + l) (hkj : k ≤ j) (hjl : j ≤ k + l) :
    (f ^ ((j : ℤ) - (i : ℤ))) i = j := by
  have hpow : ∀ (a d : ℕ), k ≤ a → a + d ≤ k + l → (f ^ d) a = a + d := by
    intro a d hka had
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega),
        hstep (a + d) (by omega) (by omega)]
      omega
  rcases le_or_gt i j with hij | hji
  · have hsub : (j : ℤ) - (i : ℤ) = ((j - i : ℕ) : ℤ) := by omega
    rw [hsub, zpow_natCast, hpow i (j - i) hki (by omega)]
    omega
  · have h1 : (f ^ (k + l - i)) i = k + l :=
      (hpow i (k + l - i) hki (by omega)).trans (Nat.add_sub_of_le hil)
    have h2 : (f ^ (k + l - i + 1)) i = k := by
      rw [pow_succ', Equiv.Perm.mul_apply, h1, hwrap]
    have hwrap_pow : (f ^ (l + 1)) i = i := by
      have h3 : (f ^ (i - k)) k = i :=
        (hpow k (i - k) le_rfl (by omega)).trans (Nat.add_sub_of_le hki)
      have hsum : (i - k) + (k + l - i + 1) = l + 1 := by omega
      rw [← hsum, pow_add, Equiv.Perm.mul_apply, h2, h3]
    have h3 : (f ^ (j - k)) k = j :=
      (hpow k (j - k) le_rfl (by omega)).trans (Nat.add_sub_of_le hkj)
    have hsum : (j - k) + (k + l - i + 1) = l + 1 + j - i := by omega
    have hadd : ((j : ℤ) - (i : ℤ)) + ((l + 1 : ℕ) : ℤ) = ((l + 1 + j - i : ℕ) : ℤ) := by omega
    calc
      (f ^ ((j : ℤ) - (i : ℤ))) i
        = (f ^ ((j : ℤ) - (i : ℤ))) ((f ^ ((l + 1 : ℕ) : ℤ)) i) := by rw [zpow_natCast, hwrap_pow]
      _ = (f ^ (((j : ℤ) - (i : ℤ)) + ((l + 1 : ℕ) : ℤ))) i := by
          rw [← Equiv.Perm.mul_apply, ← zpow_add]
      _ = (f ^ (l + 1 + j - i)) i := by rw [hadd, zpow_natCast]
      _ = j := by rw [← hsum, pow_add, Equiv.Perm.mul_apply, h2, h3]

private def cyclePerm (l : ℕ) : Equiv.Perm ℕ where
  toFun m := if m < l then m + 1 else if m = l then 0 else m
  invFun m := if m = 0 then l else if m ≤ l then m - 1 else m
  left_inv m := by
    dsimp only
    rcases lt_trichotomy m l with hlt | rfl | hgt
    · have h2 : m + 1 ≤ l := by omega
      simp [hlt, h2]
    · simp
    · have h1 : ¬ m < l := by omega
      have h2 : m ≠ l := by omega
      have h3 : m ≠ 0 := by omega
      have h4 : ¬ m ≤ l := by omega
      simp [h1, h2, h3, h4]
  right_inv m := by
    dsimp only
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rcases le_or_gt m l with hle | hgt
      · have hlt : m - 1 < l := by omega
        simp [hm0, hle, hlt]; omega
      · have h1 : ¬ m < l := by omega
        have h2 : m ≠ l := by omega
        simp [hm0, hgt.not_ge, h1, h2]

/-- Shifting along a finite cycle enumeration `enum : Fin (l + 1) → X` satisfying
`f (enum m) = enum (m + 1)` yields `(f ^ ((j.val : ℤ) - (i.val : ℤ))) (enum i) = enum j`. -/
theorem zpow_sub_of_cycle_enum {X : Type*} (f : Equiv.Perm X) {l : ℕ}
    (enum : Fin (l + 1) → X) (hcycle : ∀ m : Fin (l + 1), f (enum m) = enum (m + 1))
    (i j : Fin (l + 1)) :
    (f ^ ((j.val : ℤ) - (i.val : ℤ))) (enum i) = enum j := by
  let σ : Equiv.Perm ℕ := cyclePerm l
  let φ : ℕ → X := fun m ↦ enum ⟨m % (l + 1), Nat.mod_lt m (Nat.succ_pos l)⟩
  have hφ_of_le : ∀ {m : ℕ} (hm : m ≤ l), φ m = enum ⟨m, Nat.lt_succ_of_le hm⟩ := by
    intro m hm; dsimp [φ]; congr 1
    exact Fin.ext (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hm))
  have hσ_le : ∀ {m : ℕ}, m ≤ l → σ m ≤ l := by
    intro m hm
    rcases lt_or_eq_of_le hm with hlt | hml
    · change (if m < l then m + 1 else if m = l then 0 else m) ≤ l
      simp [hlt, Nat.succ_le_of_lt hlt]
    · change (if m < l then m + 1 else if m = l then 0 else m) ≤ l
      simp [hml]
  have hσinv_le : ∀ {m : ℕ}, m ≤ l → σ⁻¹ m ≤ l := by
    intro m hm
    by_cases hm0 : m = 0
    · change (if m = 0 then l else if m ≤ l then m - 1 else m) ≤ l
      simp [hm0]
    · change (if m = 0 then l else if m ≤ l then m - 1 else m) ≤ l
      simp [hm0, hm]; omega
  have hstep_σ : ∀ m, 0 ≤ m → m < 0 + l → σ m = m + 1 := by
    intro m _ hml
    change (if m < l then m + 1 else if m = l then 0 else m) = m + 1
    have hlt : m < l := by omega
    simp [hlt]
  have hwrap_σ : σ (0 + l) = 0 := by
    change (if 0 + l < l then 0 + l + 1 else if 0 + l = l then 0 else 0 + l) = 0
    simp
  have hfwd : ∀ {m : ℕ}, m ≤ l → f (φ m) = φ (σ m) := by
    intro m hm
    rw [hφ_of_le hm, hcycle ⟨m, Nat.lt_succ_of_le hm⟩]
    dsimp [φ]; congr 1; apply Fin.ext
    change (m + (1 : Fin (l + 1)).val) % (l + 1) = (σ m) % (l + 1)
    have h1 : (1 : Fin (l + 1)).val = 1 % (l + 1) := rfl
    rw [h1, Nat.add_mod_mod]
    rcases lt_or_eq_of_le hm with hlt | hml
    · have hσm : σ m = m + 1 := by
        change (if m < l then m + 1 else if m = l then 0 else m) = m + 1
        simp [hlt]
      rw [hσm]
    · have hσl : σ m = 0 := by
        change (if m < l then m + 1 else if m = l then 0 else m) = 0
        simp [hml]
      rw [hσl, hml, Nat.mod_self, Nat.zero_mod]
  have hbwd : ∀ {m : ℕ}, m ≤ l → f⁻¹ (φ m) = φ (σ⁻¹ m) := by
    intro m hm
    have hinv_eq : f (φ (σ⁻¹ m)) = φ m := by
      rw [hfwd (hσinv_le hm), Equiv.Perm.inv_def, σ.apply_symm_apply]
    rw [← hinv_eq, Equiv.Perm.inv_def, f.symm_apply_apply]
  have hnat : ∀ (n m : ℕ), m ≤ l → (σ ^ n) m ≤ l ∧ (f ^ n) (φ m) = φ ((σ ^ n) m) := by
    intro n; induction n with
    | zero => intro m hm; exact ⟨hm, rfl⟩
    | succ n ih =>
      intro m hm; obtain ⟨hle, heq⟩ := ih m hm
      refine ⟨?_, ?_⟩
      · rw [pow_succ', Equiv.Perm.mul_apply]; exact hσ_le hle
      · rw [pow_succ', Equiv.Perm.mul_apply, heq, hfwd hle, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hneg : ∀ (n m : ℕ), m ≤ l →
      (σ⁻¹ ^ n) m ≤ l ∧ (f⁻¹ ^ n) (φ m) = φ ((σ⁻¹ ^ n) m) := by
    intro n; induction n with
    | zero => intro m hm; exact ⟨hm, rfl⟩
    | succ n ih =>
      intro m hm; obtain ⟨hle, heq⟩ := ih m hm
      refine ⟨?_, ?_⟩
      · rw [pow_succ', Equiv.Perm.mul_apply]; exact hσinv_le hle
      · rw [pow_succ', Equiv.Perm.mul_apply, heq, hbwd hle, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hzpow : ∀ (z : ℤ) {m : ℕ}, m ≤ l → (f ^ z) (φ m) = φ ((σ ^ z) m) := by
    intro z m hm; rcases z with n | n
    · exact (hnat n m hm).2
    · simp only [zpow_negSucc, ← inv_pow]; exact (hneg (n + 1) m hm).2
  have hi_le : i.val ≤ 0 + l := by rw [Nat.zero_add]; exact Nat.le_of_lt_succ i.isLt
  have hj_le : j.val ≤ 0 + l := by rw [Nat.zero_add]; exact Nat.le_of_lt_succ j.isLt
  have hshift := zpow_sub_of_consecutive_cycle σ hstep_σ hwrap_σ
    (Nat.zero_le i.val) hi_le (Nat.zero_le j.val) hj_le
  have hi := hφ_of_le (Nat.le_of_lt_succ i.isLt)
  have hj := hφ_of_le (Nat.le_of_lt_succ j.isLt)
  rw [← hi, ← hj, hzpow ((j.val : ℤ) - (i.val : ℤ)) (Nat.le_of_lt_succ i.isLt), hshift]

/-! ### Magma Automorphism LCM Divisibility (``) -/

private lemma perm_pow_preserves_op {X : Type*} (op : X → X → X) (f : Equiv.Perm X)
    (hf : ∀ a b, f (op a b) = op (f a) (f b)) (n : ℕ) (a b : X) :
    (f ^ n) (op a b) = op ((f ^ n) a) ((f ^ n) b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hf]

/-- Arbitrary-type periodic version of magma automorphism LCM divisibility: if `f : Equiv.Perm X`
preserves `op` and `op x y = z`, with `x` and `y` periodic under `f`, then `z` is periodic and
its minimal period divides `Nat.lcm (Function.minimalPeriod f x) (Function.minimalPeriod f y)`. -/
theorem magma_aut_minimalPeriod_dvd_lcm {X : Type*} (op : X → X → X) (f : Equiv.Perm X)
    (hf : ∀ a b, f (op a b) = op (f a) (f b)) {x y z : X} (hxy : op x y = z)
    (hx : 0 < Function.minimalPeriod f x) (hy : 0 < Function.minimalPeriod f y) :
    0 < Function.minimalPeriod f z ∧
      Function.minimalPeriod f z ∣
        Nat.lcm (Function.minimalPeriod f x) (Function.minimalPeriod f y) := by
  let m : ℕ := Nat.lcm (Function.minimalPeriod f x) (Function.minimalPeriod f y)
  have hm_pos : 0 < m := Nat.lcm_pos hx hy
  have hpx : Function.IsPeriodicPt f m x :=
    Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr (Nat.dvd_lcm_left _ _)
  have hpy : Function.IsPeriodicPt f m y :=
    Function.isPeriodicPt_iff_minimalPeriod_dvd.mpr (Nat.dvd_lcm_right _ _)
  have hpz : Function.IsPeriodicPt f m z := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
    rw [← hxy, perm_pow_preserves_op op f hf m x y]
    have hx' : (f ^ m) x = x := by simpa only [Equiv.Perm.coe_pow] using hpx.eq
    have hy' : (f ^ m) y = y := by simpa only [Equiv.Perm.coe_pow] using hpy.eq
    rw [hx', hy']
  have hdvd : Function.minimalPeriod f z ∣ m := hpz.minimalPeriod_dvd
  exact ⟨Nat.pos_of_dvd_of_pos hdvd hm_pos, hdvd⟩

/-- If a finite-set permutation `f : Equiv.Perm X` preserves a binary operation `op` and
`op x y = z`, then the cycle length `(f.permOrbit z).card` divides
`Nat.lcm (f.permOrbit x).card (f.permOrbit y).card`. -/
theorem magma_aut_permOrbit_card_dvd_lcm {X : Type*} [Fintype X] [DecidableEq X]
    (op : X → X → X) (f : Equiv.Perm X) (hf : ∀ a b, f (op a b) = op (f a) (f b))
    {x y z : X} (hxy : op x y = z) :
    (f.permOrbit z).card ∣ Nat.lcm (f.permOrbit x).card (f.permOrbit y).card := by
  rw [Equiv.Perm.card_permOrbit_eq_minimalPeriod, Equiv.Perm.card_permOrbit_eq_minimalPeriod,
    Equiv.Perm.card_permOrbit_eq_minimalPeriod]
  have hx : 0 < Function.minimalPeriod f x :=
    Equiv.Perm.card_permOrbit_eq_minimalPeriod f x ▸ Equiv.Perm.card_permOrbit_pos f x
  have hy : 0 < Function.minimalPeriod f y :=
    Equiv.Perm.card_permOrbit_eq_minimalPeriod f y ▸ Equiv.Perm.card_permOrbit_pos f y
  exact (magma_aut_minimalPeriod_dvd_lcm op f hf hxy hx hy).2

/-- Specialization of `magma_aut_permOrbit_card_dvd_lcm` to the rack operation `(· ◃ ·)` and
right translation `Rack.act' i₀` on a finite rack or quandle `X`. -/
theorem rack_act'_permOrbit_card_dvd_lcm {X : Type*} [Fintype X] [DecidableEq X] [Rack X]
    (i₀ x y : X) :
    (Equiv.Perm.permOrbit (Rack.act' i₀) (x ◃ y)).card ∣
      Nat.lcm (Equiv.Perm.permOrbit (Rack.act' i₀) x).card
        (Equiv.Perm.permOrbit (Rack.act' i₀) y).card :=
  magma_aut_permOrbit_card_dvd_lcm (· ◃ ·) (Rack.act' i₀)
    (fun _ _ ↦ Shelf.self_distrib) rfl

/-! ### Cycle Refinement and Bijectivity of Left Translations (``) -/

private lemma sameCycle_act'_self_act {X : Type*} [Fintype X] [DecidableEq X] [Quandle X]
    (i₀ : X) (hnodup : (Equiv.Perm.fullCycleType (Rack.act' i₀)).Nodup)
    (hfix : ∀ i : X, ∃! j : X, Rack.act' i j = j) (x : X) :
    Equiv.Perm.SameCycle (Rack.act' i₀) x (leftTrans i₀ x) := by
  let r₀ : Equiv.Perm X := Rack.act' i₀
  have hmain : ∀ n : ℕ, ∀ u : X,
      (r₀.permOrbit u).card = n → r₀.SameCycle u (leftTrans i₀ u) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u hu
      have hpos : 0 < (r₀.permOrbit u).card := Equiv.Perm.card_permOrbit_pos r₀ u
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt1
      · have hper1 : Function.minimalPeriod r₀ u = 1 := by
          rw [← Equiv.Perm.card_permOrbit_eq_minimalPeriod, ← h1]
        have hur0 : r₀ u = u := Function.minimalPeriod_eq_one_iff_isFixedPt.mp hper1
        obtain rfl : u = i₀ := (hfix i₀).unique hur0 Quandle.fix
        rw [leftTrans_apply, Quandle.fix]
      · let y : X := leftTrans i₀ u
        let ly : ℕ := (r₀.permOrbit y).card
        have hy_act : y = u ◃ i₀ := leftTrans_apply i₀ u
        have hdvd_lcm : ly ∣ Nat.lcm (r₀.permOrbit u).card (r₀.permOrbit i₀).card := by
          dsimp [ly, r₀]; rw [hy_act]; exact rack_act'_permOrbit_card_dvd_lcm i₀ u i₀
        have hi0_card : (r₀.permOrbit i₀).card = 1 := by
          rw [Equiv.Perm.card_permOrbit_eq_minimalPeriod]
          exact Function.minimalPeriod_eq_one_iff_isFixedPt.mpr Quandle.fix
        have hdvd : ly ∣ (r₀.permOrbit u).card := by
          simpa [hi0_card, Nat.lcm_one_right] using hdvd_lcm
        have hle : ly ≤ (r₀.permOrbit u).card := Nat.le_of_dvd hpos hdvd
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact Equiv.Perm.sameCycle_of_fullCycleType_nodup_of_card_permOrbit_eq hnodup heq.symm
        · exfalso
          have hsc_y : r₀.SameCycle y (leftTrans i₀ y) := ih ly (hu ▸ hlt) y rfl
          have hly_pos : 0 < ly := Equiv.Perm.card_permOrbit_pos r₀ y
          let l : ℕ := ly - 1
          have hl_succ : l + 1 = ly := Nat.succ_pred_eq_of_pos hly_pos
          have hper_y : Function.minimalPeriod r₀ y = ly :=
            (Equiv.Perm.card_permOrbit_eq_minimalPeriod r₀ y).symm
          have hr_ly_y : (r₀ ^ ly) y = y := hper_y ▸ Equiv.Perm.pow_minimalPeriod r₀ y
          let enum : Fin (l + 1) → X := fun m ↦ (r₀ ^ m.val) y
          have hcycle : ∀ m : Fin (l + 1), r₀ (enum m) = enum (m + 1) := by
            intro m; rcases lt_or_ge m.val l with hm | hm
            · have hm1 : (m + 1).val = m.val + 1 := by
                change (m.val + (1 : Fin (l + 1)).val) % (l + 1) = m.val + 1
                have h1 : (1 : Fin (l + 1)).val = 1 % (l + 1) := rfl
                rw [h1, Nat.add_mod_mod, Nat.mod_eq_of_lt (Nat.succ_lt_succ hm)]
              dsimp [enum]; rw [hm1, pow_succ', Equiv.Perm.mul_apply]
            · have hml : m.val = l := Nat.le_antisymm (Nat.le_of_lt_succ m.isLt) hm
              have hm0 : (m + 1).val = 0 := by
                change (m.val + (1 : Fin (l + 1)).val) % (l + 1) = 0
                have h1 : (1 : Fin (l + 1)).val = 1 % (l + 1) := rfl
                rw [h1, Nat.add_mod_mod, hml, Nat.mod_self]
              dsimp [enum]
              rw [hm0, pow_zero, Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
                hml, hl_succ, hr_ly_y]
          obtain ⟨m0, hm0⟩ := hsc_y.exists_nat_pow_eq
          have hpow_mul : ∀ q : ℕ, (r₀ ^ (ly * q)) y = y := by
            intro q; induction q with
            | zero => simp
            | succ q ihq =>
              rw [Nat.mul_succ, add_comm, pow_add, Equiv.Perm.mul_apply, ihq, hr_ly_y]
          have hmod_pow : (r₀ ^ (m0 % ly)) y = leftTrans i₀ y := by
            have hstep : (r₀ ^ m0) y = (r₀ ^ (m0 % ly)) ((r₀ ^ (ly * (m0 / ly))) y) := by
              rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, Nat.div_add_mod]
            rw [hpow_mul] at hstep; exact hstep.symm.trans hm0
          let j : Fin (l + 1) := ⟨m0 % ly, by rw [hl_succ]; exact Nat.mod_lt m0 hly_pos⟩
          let k : ℤ := (j.val : ℤ) - ((0 : Fin (l + 1)).val : ℤ)
          have hk : (r₀ ^ k) y = y ◃ i₀ := by
            have hshift := zpow_sub_of_cycle_enum r₀ enum hcycle ⟨0, Nat.zero_lt_succ l⟩ j
            have hi0 : enum ⟨0, Nat.zero_lt_succ l⟩ = y := rfl
            have hj0 : enum j = leftTrans i₀ y := hmod_pow
            rw [hi0, hj0, leftTrans_apply i₀ y] at hshift; exact hshift
          let f : X ≃◃ X := (Rack.innerAut y)⁻¹ * (Rack.innerAut i₀) ^ k * Rack.innerAut u
          have hpow_coe (m : ℤ) (a : X) : ((Rack.innerAut i₀) ^ m) a = (r₀ ^ m) a := by
            have hhom := (ShelfEquiv.toPermHom X).map_zpow (Rack.innerAut i₀) m
            have hact : ShelfEquiv.toPermHom X (Rack.innerAut i₀) = r₀ := by ext w; rfl
            rw [hact] at hhom
            change (ShelfEquiv.toPermHom X ((Rack.innerAut i₀) ^ m)) a = (r₀ ^ m) a; rw [hhom]
          have hf_i0 : f i₀ = i₀ := by
            change (Rack.innerAut y)⁻¹ (((Rack.innerAut i₀) ^ k) (Rack.innerAut u i₀)) = i₀
            rw [Rack.innerAut_apply, ← hy_act, hpow_coe k y, hk, Rack.innerAut_inv_apply,
              Rack.invAct_act_eq]
          have hfinv_i0 : f⁻¹ i₀ = i₀ := by
            rw [ShelfEquiv.inv_eq_symm, ShelfEquiv.symm_apply_eq]; exact hf_i0.symm
          let α : X ≃◃ X := (Rack.innerAut i₀) ^ (ly : ℤ)
          have hα_y : α y = y := by
            dsimp [α]; rw [hpow_coe (ly : ℤ) y, zpow_natCast, hr_ly_y]
          have hcomm_y : Rack.innerAut y * α * (Rack.innerAut y)⁻¹ = α := by
            have hmul : α * Rack.innerAut y = Rack.innerAut y * α :=
              eq_mul_of_mul_inv_eq (by rw [Rack.conj_innerAut, hα_y])
            rw [← hmul, mul_assoc, mul_inv_cancel, mul_one]
          have hcomm_k : ((Rack.innerAut i₀) ^ k)⁻¹ * α * (Rack.innerAut i₀) ^ k = α := by
            dsimp [α]; rw [← zpow_neg, ← zpow_add, ← zpow_add, neg_add_cancel_comm]
          have hconj_f_lhs :
              f⁻¹ * α * f = (Rack.innerAut u)⁻¹ * α * Rack.innerAut u := by
            have hfinv :
                f⁻¹ = (Rack.innerAut u)⁻¹ * ((Rack.innerAut i₀) ^ k)⁻¹ * Rack.innerAut y := by
              dsimp [f]; rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
            rw [hfinv]; dsimp [f]
            calc
              ((Rack.innerAut u)⁻¹ * ((Rack.innerAut i₀) ^ k)⁻¹ * Rack.innerAut y) * α *
                  ((Rack.innerAut y)⁻¹ * (Rack.innerAut i₀) ^ k * Rack.innerAut u)
                = (Rack.innerAut u)⁻¹ * (((Rack.innerAut i₀) ^ k)⁻¹ *
                    ((Rack.innerAut y * α * (Rack.innerAut y)⁻¹) *
                      (Rack.innerAut i₀) ^ k)) * Rack.innerAut u := by simp only [mul_assoc]
              _ = (Rack.innerAut u)⁻¹ * (((Rack.innerAut i₀) ^ k)⁻¹ * α *
                    (Rack.innerAut i₀) ^ k) * Rack.innerAut u := by
                  rw [hcomm_y, mul_assoc ((Rack.innerAut i₀) ^ k)⁻¹ α]
              _ = (Rack.innerAut u)⁻¹ * α * Rack.innerAut u := by rw [hcomm_k]
          have hconj_f_rhs : f⁻¹ * α * f = α := by
            dsimp [α]
            have hbase : f⁻¹ * Rack.innerAut i₀ * (f⁻¹)⁻¹ = Rack.innerAut i₀ := by
              rw [Rack.conj_innerAut, hfinv_i0]
            have hcz : (f⁻¹ * Rack.innerAut i₀ * (f⁻¹)⁻¹) ^ (ly : ℤ) =
                f⁻¹ * Rack.innerAut i₀ ^ (ly : ℤ) * (f⁻¹)⁻¹ := conj_zpow
            rw [hbase, inv_inv] at hcz; exact hcz.symm
          have hα_u_eq : ((Rack.innerAut u)⁻¹ * α * Rack.innerAut u) u = α u := by
            rw [← hconj_f_lhs, hconj_f_rhs]
          let z : X := (r₀ ^ ly) u
          have hz_eq : α u = z := by dsimp [α, z]; rw [hpow_coe (ly : ℤ) u, zpow_natCast]
          have hfix_z : Rack.act' u z = z := by
            have h1 : (Rack.innerAut u)⁻¹ (α (Rack.innerAut u u)) = α u := by
              simpa only [ShelfEquiv.mul_apply] using hα_u_eq
            have huu : Rack.innerAut u u = u := by rw [Rack.innerAut_apply]; exact Quandle.fix
            rw [huu, hz_eq, Rack.innerAut_inv_apply] at h1
            have h2 := congrArg (u ◃ ·) h1; rw [Rack.act_invAct_eq] at h2; exact h2.symm
          have hz_eq_u : z = u := (hfix u).unique hfix_z Quandle.fix
          have hly_lt : ly < Function.minimalPeriod r₀ u := by
            rw [← Equiv.Perm.card_permOrbit_eq_minimalPeriod]; exact hlt
          exact Equiv.Perm.pow_ne_self_of_lt_minimalPeriod r₀ u hly_pos hly_lt hz_eq_u
  exact hmain (r₀.permOrbit x).card x rfl

/-- If `Rack.act' i₀` has distinct cycle lengths (`fullCycleType.Nodup`) and every right
translation `Rack.act' i` has a unique fixed point, then left translation `leftTrans i₀` is
bijective. -/
theorem bijective_leftTrans_of_nodup_of_forall_unique_fixedPt
    {X : Type*} [Fintype X] [DecidableEq X] [Quandle X]
    (i₀ : X) (hnodup : (Equiv.Perm.fullCycleType (Rack.act' i₀)).Nodup)
    (hfix : ∀ i : X, ∃! j : X, Rack.act' i j = j) :
    Function.Bijective (leftTrans i₀) := by
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨fun x ↦ ?_, rfl⟩
  have hsc : Equiv.Perm.SameCycle (Rack.act' i₀) (leftTrans i₀ x) x :=
    (sameCycle_act'_self_act i₀ hnodup hfix x).symm
  obtain ⟨m, hm⟩ := hsc.exists_nat_pow_eq
  have hpow_act : ∀ n : ℕ, ∀ a b : X,
      ((Rack.act' i₀ ^ n : Equiv.Perm X) (a ◃ b)) =
        ((Rack.act' i₀ ^ n : Equiv.Perm X) a) ◃ ((Rack.act' i₀ ^ n : Equiv.Perm X) b) :=
    perm_pow_preserves_op (· ◃ ·) (Rack.act' i₀) (fun _ _ ↦ Shelf.self_distrib)
  have hpow_fix : ∀ n : ℕ, (Rack.act' i₀ ^ n : Equiv.Perm X) i₀ = i₀ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Rack.act'_apply, Quandle.fix]
  refine ⟨(Rack.act' i₀ ^ m : Equiv.Perm X) x, ?_⟩
  rw [leftTrans_apply]
  have hact := hpow_act m x i₀
  rw [hpow_fix m, ← leftTrans_apply i₀ x] at hact
  exact hact.symm.trans hm

/-- Under the hypotheses of `bijective_leftTrans_of_nodup_of_forall_unique_fixedPt`, any two
elements in the same cycle of `Equiv.ofBijective (leftTrans i₀) _` lie in the same cycle of
`Rack.act' i₀`. -/
theorem sameCycle_act'_of_sameCycle_leftTrans
    {X : Type*} [Fintype X] [DecidableEq X] [Quandle X]
    (i₀ : X) (hnodup : (Equiv.Perm.fullCycleType (Rack.act' i₀)).Nodup)
    (hfix : ∀ i : X, ∃! j : X, Rack.act' i j = j) {x y : X}
    (hxy : Equiv.Perm.SameCycle (Equiv.ofBijective (leftTrans i₀)
      (bijective_leftTrans_of_nodup_of_forall_unique_fixedPt i₀ hnodup hfix)) x y) :
    Equiv.Perm.SameCycle (Rack.act' i₀) x y := by
  let L : Equiv.Perm X :=
    Equiv.ofBijective (leftTrans i₀)
      (bijective_leftTrans_of_nodup_of_forall_unique_fixedPt i₀ hnodup hfix)
  have hpow : ∀ m : ℕ, Equiv.Perm.SameCycle (Rack.act' i₀) x ((L ^ m) x) := by
    intro m
    induction m with
    | zero => exact Equiv.Perm.SameCycle.refl _ _
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hstep : Equiv.Perm.SameCycle (Rack.act' i₀) ((L ^ m) x) (L ((L ^ m) x)) :=
        sameCycle_act'_self_act i₀ hnodup hfix ((L ^ m) x)
      exact ih.trans hstep
  have hxy' : L.SameCycle x y := hxy
  obtain ⟨m, hm⟩ := hxy'.exists_nat_pow_eq
  exact hm ▸ hpow m

/-- Under the hypotheses of `bijective_leftTrans_of_nodup_of_forall_unique_fixedPt`, every
cycle orbit of `Equiv.ofBijective (leftTrans i₀) _` is contained in an orbit of `Rack.act' i₀`. -/
theorem orbitsFinset_leftTrans_subset_act'
    {X : Type*} [Fintype X] [DecidableEq X] [Quandle X]
    (i₀ : X) (hnodup : (Equiv.Perm.fullCycleType (Rack.act' i₀)).Nodup)
    (hfix : ∀ i : X, ∃! j : X, Rack.act' i j = j) :
    ∀ C ∈ Equiv.Perm.orbitsFinset (Equiv.ofBijective (leftTrans i₀)
      (bijective_leftTrans_of_nodup_of_forall_unique_fixedPt i₀ hnodup hfix)),
      ∃ D ∈ Equiv.Perm.orbitsFinset (Rack.act' i₀), C ⊆ D := by
  intro C hC
  obtain ⟨x, rfl⟩ := Equiv.Perm.mem_orbitsFinset.mp hC
  refine ⟨Equiv.Perm.permOrbit (Rack.act' i₀) x, Equiv.Perm.permOrbit_mem_orbitsFinset _ x, ?_⟩
  intro y hy
  rw [Equiv.Perm.mem_permOrbit] at hy ⊢
  exact sameCycle_act'_of_sameCycle_leftTrans i₀ hnodup hfix hy

/-- Bundled form of Proposition 3.3: if `Rack.act' i₀` has distinct cycle lengths and every
`Rack.act' i` has a unique fixed point, then there is a permutation `L : Equiv.Perm X` satisfying
`∀ j, L j = leftTrans i₀ j`, refining `SameCycle` into `Rack.act' i₀`, and having every orbit
contained in an orbit of `Rack.act' i₀`. -/
theorem leftTrans_perm_and_cycle_subset
    {X : Type*} [Fintype X] [DecidableEq X] [Quandle X]
    (i₀ : X) (hnodup : (Equiv.Perm.fullCycleType (Rack.act' i₀)).Nodup)
    (hfix : ∀ i : X, ∃! j : X, Rack.act' i j = j) :
    ∃ L : Equiv.Perm X, (∀ j : X, L j = leftTrans i₀ j) ∧
      (∀ x y : X, L.SameCycle x y → Equiv.Perm.SameCycle (Rack.act' i₀) x y) ∧
      (∀ C ∈ L.orbitsFinset, ∃ D ∈ Equiv.Perm.orbitsFinset (Rack.act' i₀), C ⊆ D) :=
  ⟨Equiv.ofBijective (leftTrans i₀)
      (bijective_leftTrans_of_nodup_of_forall_unique_fixedPt i₀ hnodup hfix),
    fun _ ↦ rfl,
    fun _ _ hxy ↦ sameCycle_act'_of_sameCycle_leftTrans i₀ hnodup hfix hxy,
    orbitsFinset_leftTrans_subset_act' i₀ hnodup hfix⟩

/-! ### Sufficient Conditions for Latinity (``, ``) -/

/-- A finite quandle `X` is Latin if every right translation `Rack.act' i` has cycles of distinct
lengths (`fullCycleType.Nodup`). -/
theorem isLatin_of_forall_nodup_fullCycleType
    {X : Type*} [Fintype X] [DecidableEq X] [Quandle X]
    (hnodup : ∀ i : X, (Equiv.Perm.fullCycleType (Rack.act' i)).Nodup) :
    Shelf.IsLatin X := by
  have hfix : ∀ i : X, ∃! j : X, Rack.act' i j = j := by
    intro i
    refine ⟨i, Quandle.fix, fun j hj ↦ ?_⟩
    have hfi : Function.IsFixedPt (Rack.act' i) i := Quandle.fix
    have hfj : Function.IsFixedPt (Rack.act' i) j := hj
    have hcard :
        (Equiv.Perm.permOrbit (Rack.act' i) i).card =
          (Equiv.Perm.permOrbit (Rack.act' i) j).card := by
      rw [Equiv.Perm.card_permOrbit_eq_minimalPeriod, Equiv.Perm.card_permOrbit_eq_minimalPeriod,
        Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfi,
        Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfj]
    have hsc :=
      Equiv.Perm.sameCycle_of_fullCycleType_nodup_of_card_permOrbit_eq (hnodup i) hcard
    obtain ⟨k, rfl⟩ := hsc
    exact Function.IsFixedPt.perm_zpow (e := (Rack.act' i : Equiv.Perm X)) hfi k
  exact isLatin_iff_forall_bijective_leftTrans.mpr fun i ↦
    bijective_leftTrans_of_nodup_of_forall_unique_fixedPt i (hnodup i) hfix

/-- A finite quandle `X` is Latin if every cycle structure in `Rack.profile X` has no repeated
cycle lengths. -/
theorem isLatin_of_profile_nodup
    {X : Type*} [Fintype X] [DecidableEq X] [Quandle X]
    (hnodup : ∀ p ∈ Rack.profile X, p.Nodup) :
    Shelf.IsLatin X :=
  isLatin_of_forall_nodup_fullCycleType fun i ↦
    hnodup _ (Rack.mem_profile_iff.mpr ⟨i, rfl⟩)

/-- Minimal-period form of Theorem 3.4 requiring only `[Finite X]`: a finite quandle `X` is Latin
if for every `i : X`, any two elements with equal minimal period under `Rack.act' i` lie in the
same cycle of `Rack.act' i`. -/
theorem isLatin_of_finite_of_distinct_periods
    {X : Type*} [Finite X] [Quandle X]
    (hdist : ∀ i x y : X,
      Function.minimalPeriod (Rack.act' i) x = Function.minimalPeriod (Rack.act' i) y →
        Equiv.Perm.SameCycle (Rack.act' i) x y) :
    Shelf.IsLatin X := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  exact isLatin_of_forall_nodup_fullCycleType fun i ↦
    (Equiv.Perm.nodup_fullCycleType_iff (Rack.act' i)).mpr (hdist i)

/-- A finite connected quandle `X` is Latin if its connected profile `Rack.connectedProfile hconn`
has no repeated cycle lengths. -/
theorem isLatin_of_isConnected_of_nodup_connectedProfile
    {X : Type*} [Fintype X] [DecidableEq X] [Quandle X]
    (hconn : Rack.IsConnected X) (hnodup : (Rack.connectedProfile hconn).Nodup) :
    Shelf.IsLatin X :=
  isLatin_of_forall_nodup_fullCycleType fun i ↦ by
    rwa [← Rack.connectedProfile_eq_fullCycleType hconn i]

end Papers.arxiv_2104_10199

end
