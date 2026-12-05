module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravin Bhandari, Miguel Córdoba, Jamie
   Henderson, Scott Warrander, "On the extraordinary construction of cycle sets by Wolfgang
   Rump", arXiv:2106.05149 (v1), https://arxiv.org/abs/2106.05149. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05149.CycleGroupsLinear

/-!
# Prime-Power Cyclic Indecomposable Cycle Sets

Formalization of the construction and examples in Section 5.2 (Theorem 5.2.5 and Example 5.2.6)
of Bhandari, Córdoba Esteve, Henderson, and Warrander, *On the extraordinary construction of cycle
sets by Wolfgang Rump* (`arXiv:2106.05149v1`, `main.tex`,
lines 1559–1637) inside `namespace Papers.arxiv_2106_05149` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_05149.PrimePowerTower`, `Papers.arxiv_2106_05149.PrimePowerTower.psi`,
  `Papers.arxiv_2106_05149.cprShiftPerm`: prime-power tower parameters, partial sums $\psi_i$,
  and the full cyclic shift $\varphi$ on `Fin (p ^ k)`.
- `Papers.arxiv_2106_05149.not_literal_eq_5_4`,
  `Papers.arxiv_2106_05149.not_exists_literal_eq_5_4`,
  `Papers.arxiv_2106_05149.PrimePowerTower.IsCompatible`: disproof of the literal congruence
  $x + 2\psi_1(y) \equiv y + 2\psi_1(x) \pmod{p^k}$ and the sharp cycle-set compatibility law.
- `Papers.arxiv_2106_05149.cprCycleSet`, `Papers.arxiv_2106_05149.cprBarCycleSet`,
  `Papers.arxiv_2106_05149.iterRet_cpr_equiv_bar`,
  `Papers.arxiv_2106_05149.cpr_theorem_5_2_5_repaired`: cycle set of order $p^k$, model cycle
  sets $\bar{X}_t$, iterated retraction equivalences, and multipermutation level $n$.
- `Papers.arxiv_2106_05149.primePowerExampleTower`,
  `Papers.arxiv_2106_05149.cprPrimeTwoEquivRumpFour`,
  `Papers.arxiv_2106_05149.primePowerExample_spec`,
  `Papers.arxiv_2106_05149.example_5_2_6_literal_checks`,
  `Papers.arxiv_2106_05149.exists_indecomposable_card_four_multipermutational_level_two`:
  explicit family of cardinality $p^2$ and level $2$ for every prime $p$, and counterexample of
  cardinality $4$ and level $2$.

## Source correspondence (`main.tex`, lines 1559–1637)

- Thm 5.2.5 (lines 1561–1610): `PrimePowerTower`, `PrimePowerTower.psi`, `cprShiftPerm`,
  `not_literal_eq_5_4`, `not_exists_literal_eq_5_4`, `PrimePowerTower.IsCompatible`, `cprSigma`,
  `cprCycleSet`, `cprBarCycleSet`, `iterRet_cpr_equiv_bar`, `natCard_iterRet_cpr`,
  `isMultipermutationalOfLevel_cpr`, `cpr_theorem_5_2_5_repaired`.
- Ex 5.2.6 (lines 1616–1636): `primePowerExampleTower`, `primePowerExampleTower_isCompatible`,
  `cprPrimeTwoEquivRumpFour`, `primePowerExample_spec`, `example_5_2_6_literal_checks`,
  `exists_indecomposable_card_four_multipermutational_level_two`.

## Formalization notes

- Thm 5.2.5, eq. (5.4) (line 1573) writes the compatibility condition as $x + 2\psi_1(y) \equiv
  y + 2\psi_1(x) \pmod{p^k}$ instead of $\psi_1(y + \psi_1(x)) + \psi_1(x) \equiv \psi_1(x +
  \psi_1(y)) + \psi_1(y) \pmod{p^k}$. At $x = p^{j_1}, y = 0$ we have $\psi_1(x) = \psi_1(0)$,
  so literal (5.4) reduces to $p^{j_1} \equiv 0 \pmod{p^k}$, which is impossible since
  $j_1 < k$ (`not_literal_eq_5_4`, `not_exists_literal_eq_5_4`). Replacing (5.4) by
  `PrimePowerTower.IsCompatible` repairs Theorem 5.2.5 (`cpr_theorem_5_2_5_repaired`).
- Ex 5.2.6 (lines 1616–1636) rejects the only candidate digit maps $f_1, f_1' : \mathbb{Z}/2
  \mathbb{Z} \to \{0, 1\}$ using literal (5.4) and concludes *"Thus there is no indecomposible
  cycle set of cardinality 4 and multipermutation level 2."* Both `YangBaxter.CycleSet.rumpFour`
  and `cprCycleSet (primePowerExampleTower 2 Nat.prime_two)` refute that claim
  (`cprPrimeTwoEquivRumpFour`, `exists_indecomposable_card_four_multipermutational_level_two`),
  with the family `primePowerExampleTower p hp` extending to every prime $p$.
-/

public section

namespace Papers.arxiv_2106_05149

open YangBaxter

section PrimePowerTower

/-- Tower parameters for the prime-power cycle-set construction: prime `p`, exponent
`k = j 0 > j 1 > ... > j n = 0` (`2 ≤ n`), digit functions
`f_i : ZMod (p ^ j_{i+1}) → Fin (p ^ (j_i - j_{i+1}))` with `f_i 0 = 0`, and injectivity of
each partial sum `ψ_i` modulo `p ^ j_i` (0-indexed: `i : Fin (n - 1)` corresponds to `i + 1`). -/
structure PrimePowerTower (p k n : ℕ) where
  hp : Nat.Prime p
  hn : 2 ≤ n
  /-- Strictly decreasing chain of exponents `k = j 0 > j 1 > ... > j n = 0`. -/
  j : Fin (n + 1) → ℕ
  j_zero : j 0 = k
  j_last : j ⟨n, Nat.lt_succ_self n⟩ = 0
  j_strictAnti : StrictAnti j
  /-- Digit functions `f_i : ZMod (p ^ j_{i+1}) → Fin (p ^ (j_i - j_{i+1}))`. -/
  f : ∀ i : Fin (n - 1),
    ZMod (p ^ j ⟨i.1 + 1, by have := i.isLt; omega⟩) →
      Fin (p ^ (j ⟨i.1, by have := i.isLt; omega⟩ - j ⟨i.1 + 1, by have := i.isLt; omega⟩))
  f_zero : ∀ i : Fin (n - 1), (f i 0).val = 0
  psi_inj : ∀ i : Fin (n - 1),
    Function.Injective fun x : ZMod (p ^ j ⟨i.1 + 1, by have := i.isLt; omega⟩) ↦
      ((1 + ∑ r : Fin (n - 1),
        if i ≤ r then p ^ j ⟨r.1 + 1, by have := r.isLt; omega⟩ *
          (f r (x.val : ZMod (p ^ j ⟨r.1 + 1, by have := r.isLt; omega⟩))).val
        else 0 : ℕ) : ZMod (p ^ j ⟨i.1, by have := i.isLt; omega⟩))

namespace PrimePowerTower

variable {p k n : ℕ}

lemma p_pos (D : PrimePowerTower p k n) : 0 < p := D.hp.pos

lemma one_lt_n_succ (D : PrimePowerTower p k n) : 1 < n + 1 := by have := D.hn; omega

lemma zero_lt_n_sub_one (D : PrimePowerTower p k n) : 0 < n - 1 := Nat.sub_pos_of_lt D.hn

lemma j_pos_lt_n (D : PrimePowerTower p k n) (t : Fin (n + 1)) (ht : t.1 < n) : 0 < D.j t := by
  have hlt : D.j ⟨n, Nat.lt_succ_self n⟩ < D.j t :=
    D.j_strictAnti (Fin.mk_lt_mk.mpr ht : t < ⟨n, Nat.lt_succ_self n⟩)
  rwa [D.j_last] at hlt

lemma neZero_pow_j (D : PrimePowerTower p k n) (t : Fin (n + 1)) : NeZero (p ^ D.j t) :=
  ⟨(pow_pos D.p_pos _).ne'⟩

lemma neZero_pow_k (D : PrimePowerTower p k n) : NeZero (p ^ k) := by
  rw [← D.j_zero]; exact D.neZero_pow_j 0

lemma j_dvd_pow (D : PrimePowerTower p k n) {a b : Fin (n + 1)} (hab : a ≤ b) :
    p ^ D.j b ∣ p ^ D.j a :=
  Nat.pow_dvd_pow p (D.j_strictAnti.antitone hab)

/-- Partial sum `ψ_i(x) = 1 + ∑_{r ≥ i} p^{j_{r+1}} f_r(x)` (eq. 5.3) on `x : ℕ`. -/
def psi (D : PrimePowerTower p k n) (i : Fin (n - 1)) (x : ℕ) : ℕ :=
  1 + ∑ r : Fin (n - 1),
    if i ≤ r then p ^ D.j ⟨r.1 + 1, by have := r.isLt; omega⟩ * (D.f r x).val else 0

theorem psi_def (D : PrimePowerTower p k n) (i : Fin (n - 1)) :
    D.psi i = fun x : ℕ ↦ 1 + ∑ r : Fin (n - 1),
      if i ≤ r then p ^ D.j ⟨r.1 + 1, by have := r.isLt; omega⟩ * (D.f r x).val else 0 := by
  rfl

@[simp, grind =] theorem psi_apply (D : PrimePowerTower p k n) (i : Fin (n - 1)) (x : ℕ) :
    D.psi i x = 1 + ∑ r : Fin (n - 1),
      if i ≤ r then p ^ D.j ⟨r.1 + 1, by have := r.isLt; omega⟩ * (D.f r x).val else 0 := by
  rfl

theorem psi_zero (D : PrimePowerTower p k n) (i : Fin (n - 1)) : D.psi i 0 = 1 := by
  rw [psi_apply, Finset.sum_eq_zero (fun r _ ↦ by split_ifs <;> simp [D.f_zero r]), add_zero]

theorem psi_mod_eq (D : PrimePowerTower p k n) (i : Fin (n - 1)) (x : ℕ) :
    D.psi i (x % p ^ D.j ⟨i.1 + 1, by have := i.isLt; omega⟩) = D.psi i x := by
  simp only [psi_apply]; congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs with hir
  · have hdvd : p ^ D.j ⟨r.1 + 1, by have := r.isLt; omega⟩ ∣
        p ^ D.j ⟨i.1 + 1, by have := i.isLt; omega⟩ :=
      D.j_dvd_pow (Fin.mk_le_mk.mpr (Nat.add_le_add_right (Fin.le_def.mp hir) 1))
    have hcast : ((x % p ^ D.j ⟨i.1 + 1, by have := i.isLt; omega⟩ : ℕ) :
          ZMod (p ^ D.j ⟨r.1 + 1, by have := r.isLt; omega⟩)) =
        (x : ZMod (p ^ D.j ⟨r.1 + 1, by have := r.isLt; omega⟩)) := by
      rw [ZMod.natCast_eq_natCast_iff]; exact (Nat.mod_modEq x _).of_dvd hdvd
    rw [hcast]
  · rfl

theorem psi_congr (D : PrimePowerTower p k n) (i : Fin (n - 1)) {x y : ℕ}
    (h : x ≡ y [MOD p ^ D.j ⟨i.1 + 1, by have := i.isLt; omega⟩]) : D.psi i x = D.psi i y := by
  rw [← D.psi_mod_eq i x, ← D.psi_mod_eq i y, h]

theorem one_le_psi (D : PrimePowerTower p k n) (i : Fin (n - 1)) (x : ℕ) : 1 ≤ D.psi i x :=
  Nat.le_add_right 1 _

theorem psi_modEq_iff (D : PrimePowerTower p k n) (i : Fin (n - 1)) (x y : ℕ) :
    D.psi i x ≡ D.psi i y [MOD p ^ D.j ⟨i.1, by have := i.isLt; omega⟩] ↔
      x ≡ y [MOD p ^ D.j ⟨i.1 + 1, by have := i.isLt; omega⟩] := by
  let _ := D.neZero_pow_j ⟨i.1 + 1, by have := i.isLt; omega⟩
  have hval : ∀ z : ℕ,
      ((1 + ∑ r : Fin (n - 1), if i ≤ r then p ^ D.j ⟨r.1 + 1, by have := r.isLt; omega⟩ *
          (D.f r (((z : ZMod (p ^ D.j ⟨i.1 + 1, by have := i.isLt; omega⟩)).val : ℕ) :
            ZMod (p ^ D.j ⟨r.1 + 1, by have := r.isLt; omega⟩))).val
        else 0 : ℕ) : ZMod (p ^ D.j ⟨i.1, by have := i.isLt; omega⟩)) =
      (D.psi i z : ZMod (p ^ D.j ⟨i.1, by have := i.isLt; omega⟩)) := fun z ↦ by
    have hsum : (1 + ∑ r : Fin (n - 1), if i ≤ r then
        p ^ D.j ⟨r.1 + 1, by have := r.isLt; omega⟩ *
          (D.f r (((z : ZMod (p ^ D.j ⟨i.1 + 1, by have := i.isLt; omega⟩)).val : ℕ) :
            ZMod (p ^ D.j ⟨r.1 + 1, by have := r.isLt; omega⟩))).val else 0) =
        D.psi i (z % p ^ D.j ⟨i.1 + 1, by have := i.isLt; omega⟩) := by
      simp only [psi_apply, ZMod.val_natCast]
    rw [hsum, D.psi_mod_eq]
  rw [← ZMod.natCast_eq_natCast_iff, ← hval x, ← hval y, (D.psi_inj i).eq_iff,
    ZMod.natCast_eq_natCast_iff]

theorem psi_castSucc_succ_modEq (D : PrimePowerTower p k n) (i : Fin (n - 1))
    (hi : i.1 + 1 < n - 1) (x : ℕ) :
    D.psi i x ≡ D.psi ⟨i.1 + 1, hi⟩ x [MOD p ^ D.j ⟨i.1 + 1, by have := i.isLt; omega⟩] := by
  simp only [psi_apply]
  have hsplit : ∑ r : Fin (n - 1),
      (if i ≤ r then p ^ D.j ⟨r.1 + 1, by have := r.isLt; omega⟩ * (D.f r x).val else 0) =
      p ^ D.j ⟨i.1 + 1, by have := i.isLt; omega⟩ * (D.f i x).val + ∑ r : Fin (n - 1),
        (if ⟨i.1 + 1, hi⟩ ≤ r then
          p ^ D.j ⟨r.1 + 1, by have := r.isLt; omega⟩ * (D.f r x).val else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
    congr 1; rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ ↦ r) (fun r hr ↦ ?_) (fun _ _ _ _ h ↦ h) (fun r hr ↦ ?_)
      (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, ne_eq, true_and,
        Fin.ext_iff, Fin.le_def] at hr ⊢; omega
    · simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, ne_eq, true_and,
        Fin.ext_iff, Fin.le_def] at hr ⊢
      exact ⟨r, ⟨⟨by omega, trivial⟩, by omega⟩, rfl⟩
  rw [hsplit, Nat.ModEq, Nat.add_mod, Nat.add_mod (p ^ _ * _), Nat.mul_mod_right, zero_add,
    Nat.mod_mod, ← Nat.add_mod]

lemma psi_zero_one_modEq (D : PrimePowerTower p k n) (hn3 : 3 ≤ n) (x : ℕ) :
    D.psi ⟨0, D.zero_lt_n_sub_one⟩ x ≡
      D.psi ⟨1, by omega⟩ x [MOD p ^ D.j ⟨1, D.one_lt_n_succ⟩] :=
  D.psi_castSucc_succ_modEq ⟨0, D.zero_lt_n_sub_one⟩ (by change 0 + 1 < n - 1; omega) x

theorem psi_last_modEq_one (D : PrimePowerTower p k n) (i : Fin (n - 1)) (hi : i.1 = n - 2)
    (x : ℕ) : D.psi i x ≡ 1 [MOD p ^ D.j ⟨i.1 + 1, by have := i.isLt; omega⟩] := by
  simp only [psi_apply]
  have hsplit : ∑ r : Fin (n - 1),
      (if i ≤ r then p ^ D.j ⟨r.1 + 1, by have := r.isLt; omega⟩ * (D.f r x).val else 0) =
      p ^ D.j ⟨i.1 + 1, by have := i.isLt; omega⟩ * (D.f i x).val := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hne; rw [ite_eq_right_iff]; intro hle
      have := Fin.le_def.mp hle; have := Fin.val_ne_iff.mpr hne; have := r.isLt; omega
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  rw [hsplit]; simp [Nat.ModEq, Nat.add_mod]

end PrimePowerTower

end PrimePowerTower

section CyclicShiftAndCompatibility

/-- Cyclic shift permutation `φ = (0 1 ... m-1)` on `Fin m`. -/
def cprShiftPerm (m : ℕ) [NeZero m] : Equiv.Perm (Fin m) := Equiv.addRight (1 : Fin m)

theorem cprShiftPerm_def (m : ℕ) [NeZero m] :
    cprShiftPerm m = Equiv.addRight (1 : Fin m) := by rfl

@[simp, grind =] theorem cprShiftPerm_apply (m : ℕ) [NeZero m] (x : Fin m) :
    cprShiftPerm m x = x + 1 := by rfl

theorem cprShiftPerm_pow_apply (m : ℕ) [NeZero m] (r : ℕ) (x : Fin m) :
    ((cprShiftPerm m) ^ r) x = x + Fin.ofNat m r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, cprShiftPerm_apply, add_assoc]
    congr 1; apply Fin.ext; simp [Fin.val_add]

theorem cprShiftPerm_pow_val (m : ℕ) [NeZero m] (r : ℕ) (x : Fin m) :
    (((cprShiftPerm m) ^ r) x).val = (x.val + r) % m := by
  rw [cprShiftPerm_pow_apply, Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod]

theorem orderOf_cprShiftPerm (m : ℕ) [NeZero m] : orderOf (cprShiftPerm m) = m := by
  rw [orderOf_eq_iff (NeZero.pos m)]
  refine ⟨Equiv.ext fun x ↦ ?_, fun r hr _ h1 ↦ ?_⟩
  · rw [cprShiftPerm_pow_apply, Equiv.Perm.one_apply]; exact Fin.ext (by simp)
  · have hz := Equiv.congr_fun h1 0
    rw [cprShiftPerm_pow_apply, Equiv.Perm.one_apply, zero_add] at hz
    have hval := congrArg Fin.val hz
    simp only [Fin.val_ofNat, Fin.val_zero, Nat.mod_eq_of_lt hr] at hval; omega

theorem cprShiftPerm_pow_eq_iff (m : ℕ) [NeZero m] (a b : ℕ) :
    (cprShiftPerm m) ^ a = (cprShiftPerm m) ^ b ↔ a ≡ b [MOD m] := by
  rw [pow_eq_pow_iff_modEq, orderOf_cprShiftPerm]

/-- Disproof of the literal congruence $x + 2\psi_1(y) \equiv y + 2\psi_1(x) \pmod{p^k}$
for every `D : PrimePowerTower p k n`, evaluated at `x = p ^ D.j 1, y = 0`. -/
theorem not_literal_eq_5_4 {p k n : ℕ} (D : PrimePowerTower p k n) :
    ¬ ∀ x y : ℕ, x + 2 * D.psi ⟨0, D.zero_lt_n_sub_one⟩ y ≡
      y + 2 * D.psi ⟨0, D.zero_lt_n_sub_one⟩ x [MOD p ^ k] := by
  intro hlit
  let i0 : Fin (n - 1) := ⟨0, D.zero_lt_n_sub_one⟩
  let x : ℕ := p ^ D.j ⟨1, D.one_lt_n_succ⟩
  have hpsi : D.psi i0 x = D.psi i0 0 := D.psi_congr i0 (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
  have hmod : x + 2 * D.psi i0 0 ≡ 0 + 2 * D.psi i0 0 [MOD p ^ k] := by
    have h := hlit x 0; change x + 2 * D.psi i0 0 ≡ 0 + 2 * D.psi i0 x [MOD p ^ k] at h
    rwa [hpsi] at h
  have hmod' : x ≡ 0 [MOD p ^ k] := Nat.ModEq.add_right_cancel' (2 * D.psi i0 0) hmod
  have hlt : D.j ⟨1, D.one_lt_n_succ⟩ < k := by
    have hlt0 : D.j ⟨1, D.one_lt_n_succ⟩ < D.j 0 :=
      D.j_strictAnti (Fin.mk_lt_mk.mpr zero_lt_one : (0 : Fin (n + 1)) < ⟨1, D.one_lt_n_succ⟩)
    rwa [D.j_zero] at hlt0
  exact absurd (Nat.le_of_dvd (pow_pos D.p_pos _) (Nat.modEq_zero_iff_dvd.mp hmod'))
    (Nat.pow_lt_pow_right D.hp.one_lt hlt).not_ge

/-- No prime-power tower satisfies the literal congruence
$x + 2\psi_1(y) \equiv y + 2\psi_1(x) \pmod{p^k}$ identically. -/
theorem not_exists_literal_eq_5_4 :
    ¬ ∃ (p k n : ℕ) (D : PrimePowerTower p k n),
      ∀ x y : ℕ, x + 2 * D.psi ⟨0, Nat.sub_pos_of_lt D.hn⟩ y ≡
        y + 2 * D.psi ⟨0, Nat.sub_pos_of_lt D.hn⟩ x [MOD p ^ k] :=
  fun ⟨_, _, _, D, h⟩ ↦ not_literal_eq_5_4 D h

/-- Cycle-set compatibility condition
`ψ₁(y + ψ₁(x)) + ψ₁(x) ≡ ψ₁(x + ψ₁(y)) + ψ₁(y) [MOD p ^ k]` on `D : PrimePowerTower p k n`. -/
def PrimePowerTower.IsCompatible {p k n : ℕ} (D : PrimePowerTower p k n) : Prop :=
  ∀ x y : ℕ,
    D.psi ⟨0, Nat.sub_pos_of_lt D.hn⟩ (y + D.psi ⟨0, Nat.sub_pos_of_lt D.hn⟩ x) +
        D.psi ⟨0, Nat.sub_pos_of_lt D.hn⟩ x ≡
      D.psi ⟨0, Nat.sub_pos_of_lt D.hn⟩ (x + D.psi ⟨0, Nat.sub_pos_of_lt D.hn⟩ y) +
        D.psi ⟨0, Nat.sub_pos_of_lt D.hn⟩ y [MOD p ^ k]

theorem PrimePowerTower.isCompatible_def {p k n : ℕ} (D : PrimePowerTower p k n) :
    D.IsCompatible = (∀ x y : ℕ,
      D.psi ⟨0, Nat.sub_pos_of_lt D.hn⟩ (y + D.psi ⟨0, Nat.sub_pos_of_lt D.hn⟩ x) +
          D.psi ⟨0, Nat.sub_pos_of_lt D.hn⟩ x ≡
        D.psi ⟨0, Nat.sub_pos_of_lt D.hn⟩ (x + D.psi ⟨0, Nat.sub_pos_of_lt D.hn⟩ y) +
          D.psi ⟨0, Nat.sub_pos_of_lt D.hn⟩ y [MOD p ^ k]) := by rfl

@[simp, grind =] theorem PrimePowerTower.isCompatible_iff {p k n : ℕ} (D : PrimePowerTower p k n) :
    D.IsCompatible ↔ ∀ x y : ℕ,
      D.psi ⟨0, Nat.sub_pos_of_lt D.hn⟩ (y + D.psi ⟨0, Nat.sub_pos_of_lt D.hn⟩ x) +
          D.psi ⟨0, Nat.sub_pos_of_lt D.hn⟩ x ≡
        D.psi ⟨0, Nat.sub_pos_of_lt D.hn⟩ (x + D.psi ⟨0, Nat.sub_pos_of_lt D.hn⟩ y) +
          D.psi ⟨0, Nat.sub_pos_of_lt D.hn⟩ y [MOD p ^ k] := Iff.rfl

end CyclicShiftAndCompatibility

section RepairedTheorem525

variable {p k n : ℕ} (D : PrimePowerTower p k n)

/-- Left multiplication permutation `σ_x := φ^{ψ_1(x)}` on `Fin (p ^ k)`. -/
def cprSigma (x : Fin (p ^ k)) : Equiv.Perm (Fin (p ^ k)) :=
  let _ := D.neZero_pow_k
  (cprShiftPerm (p ^ k)) ^ D.psi ⟨0, D.zero_lt_n_sub_one⟩ x.val

theorem cprSigma_def (x : Fin (p ^ k)) :
    cprSigma D x =
      let _ := D.neZero_pow_k
      (cprShiftPerm (p ^ k)) ^ D.psi ⟨0, Nat.sub_pos_of_lt D.hn⟩ x.val := by rfl

@[simp, grind =] theorem cprSigma_apply_val (x y : Fin (p ^ k)) :
    (cprSigma D x y).val = (y.val + D.psi ⟨0, Nat.sub_pos_of_lt D.hn⟩ x.val) % (p ^ k) := by
  let _ := D.neZero_pow_k; exact cprShiftPerm_pow_val (p ^ k) _ y

theorem cprSigma_zero :
    cprSigma D ⟨0, pow_pos D.p_pos k⟩ =
      let _ := D.neZero_pow_k
      cprShiftPerm (p ^ k) := by
  let _ := D.neZero_pow_k; simp only [cprSigma_def, D.psi_zero, pow_one]

private lemma cprCycleSet_aux {m : ℕ} (D : PrimePowerTower p k n)
    (hm : m < n - 1) (hcompatm : ∀ x y : ℕ,
      D.psi ⟨m, hm⟩ (y + D.psi ⟨m, hm⟩ x) + D.psi ⟨m, hm⟩ x ≡
        D.psi ⟨m, hm⟩ (x + D.psi ⟨m, hm⟩ y) + D.psi ⟨m, hm⟩ y
          [MOD p ^ D.j ⟨m, Nat.lt_succ_of_lt (lt_of_lt_of_le hm (Nat.sub_le n 1))⟩])
    (x y z :
      Fin (p ^ D.j ⟨m, Nat.lt_succ_of_lt (lt_of_lt_of_le hm (Nat.sub_le n 1))⟩)) :
    let _ := D.neZero_pow_j ⟨m, Nat.lt_succ_of_lt (lt_of_lt_of_le hm (Nat.sub_le n 1))⟩
    let sig :
        Fin (p ^ D.j ⟨m, Nat.lt_succ_of_lt (lt_of_lt_of_le hm (Nat.sub_le n 1))⟩) →
          Equiv.Perm (Fin (p ^ D.j ⟨m, Nat.lt_succ_of_lt (lt_of_lt_of_le hm (Nat.sub_le n 1))⟩)) :=
      fun u ↦ (cprShiftPerm _) ^ D.psi ⟨m, hm⟩ u.val
    sig (sig x y) (sig x z) = sig (sig y x) (sig y z) := by
  let _ := D.neZero_pow_j ⟨m, Nat.lt_succ_of_lt (lt_of_lt_of_le hm (Nat.sub_le n 1))⟩
  have hdvd : p ^ D.j ⟨m + 1, by omega⟩ ∣
      p ^ D.j ⟨m, Nat.lt_succ_of_lt (lt_of_lt_of_le hm (Nat.sub_le n 1))⟩ :=
    D.j_dvd_pow (Fin.mk_le_mk.mpr (Nat.le_succ m))
  have hxy : D.psi ⟨m, hm⟩ ((cprShiftPerm
      (p ^ D.j ⟨m, Nat.lt_succ_of_lt (lt_of_lt_of_le hm (Nat.sub_le n 1))⟩) ^
        D.psi ⟨m, hm⟩ x.val) y).val =
      D.psi ⟨m, hm⟩ (y.val + D.psi ⟨m, hm⟩ x.val) :=
    D.psi_congr ⟨m, hm⟩ (by rw [cprShiftPerm_pow_val]; exact (Nat.mod_modEq _ _).of_dvd hdvd)
  have hyx : D.psi ⟨m, hm⟩ ((cprShiftPerm
      (p ^ D.j ⟨m, Nat.lt_succ_of_lt (lt_of_lt_of_le hm (Nat.sub_le n 1))⟩) ^
        D.psi ⟨m, hm⟩ y.val) x).val =
      D.psi ⟨m, hm⟩ (x.val + D.psi ⟨m, hm⟩ y.val) :=
    D.psi_congr ⟨m, hm⟩ (by rw [cprShiftPerm_pow_val]; exact (Nat.mod_modEq _ _).of_dvd hdvd)
  have hpow : (cprShiftPerm
      (p ^ D.j ⟨m, Nat.lt_succ_of_lt (lt_of_lt_of_le hm (Nat.sub_le n 1))⟩)) ^
      (D.psi ⟨m, hm⟩ ((cprShiftPerm _ ^ D.psi ⟨m, hm⟩ x.val) y).val + D.psi ⟨m, hm⟩ x.val) =
      (cprShiftPerm
      (p ^ D.j ⟨m, Nat.lt_succ_of_lt (lt_of_lt_of_le hm (Nat.sub_le n 1))⟩)) ^
      (D.psi ⟨m, hm⟩ ((cprShiftPerm _ ^ D.psi ⟨m, hm⟩ y.val) x).val + D.psi ⟨m, hm⟩ y.val) := by
    rw [cprShiftPerm_pow_eq_iff, hxy, hyx]; exact hcompatm x.val y.val
  simpa only [← Equiv.Perm.mul_apply, ← pow_add] using Equiv.congr_fun hpow z

/-- Cycle set on `Fin (p ^ k)` constructed from `D : PrimePowerTower p k n` under
`D.IsCompatible`. -/
@[instance_reducible]
def cprCycleSet (hcompat : D.IsCompatible) : CycleSet (Fin (p ^ k)) where
  sigma := cprSigma D
  cycle_eq x y z := by
    let _ := D.neZero_pow_k
    have hdvd : p ^ D.j ⟨1, D.one_lt_n_succ⟩ ∣ p ^ k := by
      simpa only [D.j_zero] using D.j_dvd_pow (Fin.zero_le _)
    have hxy : D.psi ⟨0, D.zero_lt_n_sub_one⟩ (cprSigma D x y).val =
        D.psi ⟨0, D.zero_lt_n_sub_one⟩ (y.val + D.psi ⟨0, D.zero_lt_n_sub_one⟩ x.val) :=
      D.psi_congr ⟨0, D.zero_lt_n_sub_one⟩
        (by rw [cprSigma_apply_val]; exact (Nat.mod_modEq _ _).of_dvd hdvd)
    have hyx : D.psi ⟨0, D.zero_lt_n_sub_one⟩ (cprSigma D y x).val =
        D.psi ⟨0, D.zero_lt_n_sub_one⟩ (x.val + D.psi ⟨0, D.zero_lt_n_sub_one⟩ y.val) :=
      D.psi_congr ⟨0, D.zero_lt_n_sub_one⟩
        (by rw [cprSigma_apply_val]; exact (Nat.mod_modEq _ _).of_dvd hdvd)
    have hpow : (cprShiftPerm (p ^ k)) ^
        (D.psi ⟨0, D.zero_lt_n_sub_one⟩ (cprSigma D x y).val +
          D.psi ⟨0, D.zero_lt_n_sub_one⟩ x.val) =
        (cprShiftPerm (p ^ k)) ^
        (D.psi ⟨0, D.zero_lt_n_sub_one⟩ (cprSigma D y x).val +
          D.psi ⟨0, D.zero_lt_n_sub_one⟩ y.val) := by
      rw [cprShiftPerm_pow_eq_iff, hxy, hyx]; exact hcompat x.val y.val
    exact Equiv.congr_fun
      (by simpa only [cprSigma_def, ← pow_add] using hpow :
        cprSigma D (cprSigma D x y) * cprSigma D x = cprSigma D (cprSigma D y x) * cprSigma D y) z

@[simp] theorem cprCycleSet_sigma_apply (hcompat : D.IsCompatible) (x : Fin (p ^ k)) :
    @CycleSet.sigma (Fin (p ^ k)) (cprCycleSet D hcompat) x = cprSigma D x := by rfl

theorem cprCycleSet_isNondegenerate (hcompat : D.IsCompatible) :
    @CycleSet.IsNondegenerate (Fin (p ^ k)) (cprCycleSet D hcompat) :=
  let _ := cprCycleSet D hcompat; CycleSet.isNondegenerate_of_finite (Fin (p ^ k))

theorem cprCycleSet_permGroup_eq (hcompat : D.IsCompatible) :
    let _ : CycleSet (Fin (p ^ k)) := cprCycleSet D hcompat
    let _ : NeZero (p ^ k) := D.neZero_pow_k
    CycleSet.permGroup (Fin (p ^ k)) = Subgroup.zpowers (cprShiftPerm (p ^ k)) := by
  intro cs _
  rw [@CycleSet.permGroup_def (Fin (p ^ k)) cs]; apply le_antisymm
  · rw [Subgroup.closure_le]; rintro _ ⟨x, rfl⟩
    change cprSigma D x ∈ Subgroup.zpowers (cprShiftPerm (p ^ k))
    rw [cprSigma_def, ← zpow_natCast]; exact Subgroup.zpow_mem_zpowers (cprShiftPerm (p ^ k)) _
  · rw [Subgroup.zpowers_le]
    have h0 : cprShiftPerm (p ^ k) =
        @CycleSet.sigma (Fin (p ^ k)) cs ⟨0, pow_pos D.p_pos k⟩ := by
      change _ = cprSigma D ⟨0, pow_pos D.p_pos k⟩; rw [cprSigma_zero]
    rw [h0]; exact Subgroup.subset_closure ⟨⟨0, pow_pos D.p_pos k⟩, rfl⟩

theorem cprCycleSet_isIndecomposable (hcompat : D.IsCompatible) :
    @CycleSet.IsIndecomposable (Fin (p ^ k)) (cprCycleSet D hcompat) := by
  let _ := cprCycleSet D hcompat; let _ := D.neZero_pow_k
  refine ⟨⟨⟨0, pow_pos D.p_pos k⟩⟩, ⟨fun x y ↦ ?_⟩⟩
  have hshift_mem : cprShiftPerm (p ^ k) ∈ CycleSet.permGroup (Fin (p ^ k)) := by
    rw [cprCycleSet_permGroup_eq D hcompat]; exact Subgroup.mem_zpowers _
  let φ : CycleSet.permGroup (Fin (p ^ k)) := ⟨cprShiftPerm (p ^ k), hshift_mem⟩
  let r : ℕ := (y.val + (p ^ k - x.val)) % (p ^ k)
  refine ⟨φ ^ r, ?_⟩
  change (((φ ^ r : CycleSet.permGroup (Fin (p ^ k))) : Equiv.Perm (Fin (p ^ k))) x) = y
  rw [show ((φ ^ r : CycleSet.permGroup (Fin (p ^ k))) : Equiv.Perm (Fin (p ^ k))) =
    (cprShiftPerm (p ^ k)) ^ r by simp [φ]]
  apply Fin.ext; rw [cprShiftPerm_pow_val, Nat.add_mod_mod]
  have hx := x.isLt; have hy := y.isLt
  rw [show x.val + (y.val + (p ^ k - x.val)) = y.val + p ^ k by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt hy]

theorem cprCycleSet_sigma_eq_iff (x y : Fin (p ^ k)) :
    cprSigma D x = cprSigma D y ↔ x.val ≡ y.val [MOD p ^ D.j ⟨1, D.one_lt_n_succ⟩] := by
  let _ := D.neZero_pow_k; rw [cprSigma_def, cprSigma_def, cprShiftPerm_pow_eq_iff]
  have h := D.psi_modEq_iff ⟨0, D.zero_lt_n_sub_one⟩ x.val y.val
  change (D.psi ⟨0, D.zero_lt_n_sub_one⟩ x.val ≡
    D.psi ⟨0, D.zero_lt_n_sub_one⟩ y.val [MOD p ^ D.j 0] ↔ _) at h
  rwa [D.j_zero] at h

private lemma tail_sum_eq {n : ℕ} (i : Fin ((n - 1) - 1)) (g : Fin (n - 1) → ℕ) :
    (∑ r : Fin ((n - 1) - 1), if i ≤ r then g ⟨r.1 + 1, by have := r.isLt; omega⟩ else 0) =
      ∑ r : Fin (n - 1), if ⟨i.1 + 1, by have := i.isLt; omega⟩ ≤ r then g r else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun r _ ↦ ⟨r.1 + 1, by have := r.isLt; omega⟩) (fun r hr ↦ ?_)
    (fun a b _ _ hab ↦ by simpa [Fin.ext_iff] using hab) (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hr ⊢; omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hr ⊢
    obtain ⟨r0, hr0⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r.1 ≠ 0)
    exact ⟨⟨r0, by have := r.isLt; omega⟩, by simp; omega, Fin.ext (by simp; omega)⟩

/-- Tail data obtained by dropping the first step `(j 0, f 0)` when `3 ≤ n`. -/
def PrimePowerTower.tail (D : PrimePowerTower p k n) (hn3 : 3 ≤ n) :
    PrimePowerTower p (D.j ⟨1, D.one_lt_n_succ⟩) (n - 1) where
  hp := D.hp
  hn := by omega
  j := fun t ↦ D.j ⟨t.1 + 1, by have := t.isLt; omega⟩
  j_zero := rfl
  j_last := by
    have heq : (⟨(n - 1 : ℕ) + 1, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ :=
      Fin.ext (Nat.sub_add_cancel (by omega))
    rw [heq, D.j_last]
  j_strictAnti := fun _ _ hab ↦ D.j_strictAnti (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hab 1))
  f := fun i ↦ D.f ⟨i.1 + 1, by have := i.isLt; omega⟩
  f_zero := fun i ↦ D.f_zero ⟨i.1 + 1, by have := i.isLt; omega⟩
  psi_inj := fun i x y hxy ↦ D.psi_inj ⟨i.1 + 1, by have := i.isLt; omega⟩ <| by
    let g : Fin (n - 1) → ℕ := fun r ↦ p ^ D.j ⟨r.1 + 1, by have := r.isLt; omega⟩ *
      (D.f r (x.val : ZMod (p ^ D.j ⟨r.1 + 1, by have := r.isLt; omega⟩))).val
    let g' : Fin (n - 1) → ℕ := fun r ↦ p ^ D.j ⟨r.1 + 1, by have := r.isLt; omega⟩ *
      (D.f r (y.val : ZMod (p ^ D.j ⟨r.1 + 1, by have := r.isLt; omega⟩))).val
    have hx := congrArg (1 + ·) (tail_sum_eq i g)
    have hy := congrArg (1 + ·) (tail_sum_eq i g')
    change ((1 + ∑ r : Fin (n - 1 - 1), if i ≤ r then
        g ⟨r.1 + 1, by have := r.isLt; omega⟩ else 0 : ℕ) :
        ZMod (p ^ D.j ⟨i.1 + 1, by have := i.isLt; omega⟩)) =
      ((1 + ∑ r : Fin (n - 1 - 1), if i ≤ r then
        g' ⟨r.1 + 1, by have := r.isLt; omega⟩ else 0 : ℕ) :
        ZMod (p ^ D.j ⟨i.1 + 1, by have := i.isLt; omega⟩)) at hxy
    rwa [hx, hy] at hxy

@[simp] lemma PrimePowerTower.tail_j (D : PrimePowerTower p k n) (hn3 : 3 ≤ n)
    (t : Fin ((n - 1) + 1)) :
    (D.tail hn3).j t = D.j ⟨t.1 + 1, by have := t.isLt; omega⟩ := by rfl

lemma PrimePowerTower.tail_psi (D : PrimePowerTower p k n) (hn3 : 3 ≤ n)
    (i : Fin ((n - 1) - 1)) (x : ℕ) :
    (D.tail hn3).psi i x = D.psi ⟨i.1 + 1, by have := i.isLt; omega⟩ x := by
  simp only [PrimePowerTower.psi_apply]
  exact congrArg (1 + ·)
    (tail_sum_eq i fun r ↦ p ^ D.j ⟨r.1 + 1, by have := r.isLt; omega⟩ * (D.f r x).val)

theorem PrimePowerTower.tail_isCompatible (D : PrimePowerTower p k n) (hn3 : 3 ≤ n)
    (hcompat : D.IsCompatible) : (D.tail hn3).IsCompatible := by
  intro x y
  let i0 : Fin (n - 1) := ⟨0, D.zero_lt_n_sub_one⟩; let i1 : Fin (n - 1) := ⟨1, by omega⟩
  have h10 : D.j ⟨1, D.one_lt_n_succ⟩ ≤ k := by
    simpa only [D.j_zero] using D.j_strictAnti.antitone (Fin.zero_le _)
  have hmodk := (hcompat x y).of_dvd (Nat.pow_dvd_pow p h10)
  have hstep : ∀ z : ℕ, D.psi i0 z ≡ D.psi i1 z [MOD p ^ D.j ⟨1, D.one_lt_n_succ⟩] :=
    D.psi_zero_one_modEq hn3
  have hdvd21 : p ^ D.j ⟨2, by omega⟩ ∣ p ^ D.j ⟨1, D.one_lt_n_succ⟩ :=
    D.j_dvd_pow (Fin.mk_le_mk.mpr (by omega : 1 ≤ 2))
  have harg1 : D.psi i1 (y + D.psi i0 x) = D.psi i1 (y + D.psi i1 x) :=
    D.psi_congr i1 (((hstep x).add_left y).of_dvd hdvd21)
  have harg2 : D.psi i1 (x + D.psi i0 y) = D.psi i1 (x + D.psi i1 y) :=
    D.psi_congr i1 (((hstep y).add_left x).of_dvd hdvd21)
  have ht : ∀ z : ℕ, (D.tail hn3).psi ⟨0, by omega⟩ z = D.psi i1 z :=
    fun z ↦ D.tail_psi hn3 ⟨0, by omega⟩ z
  rw [ht, ht, ht, ht, ← harg1, ← harg2]
  exact ((hstep _).symm.add (hstep x).symm).trans (hmodk.trans ((hstep _).add (hstep y)))

private lemma isCompatible_at (D : PrimePowerTower p k n) (hcompat : D.IsCompatible) :
    ∀ (m : ℕ) (hm : m < n - 1) (x y : ℕ),
      D.psi ⟨m, hm⟩ (y + D.psi ⟨m, hm⟩ x) + D.psi ⟨m, hm⟩ x ≡
        D.psi ⟨m, hm⟩ (x + D.psi ⟨m, hm⟩ y) + D.psi ⟨m, hm⟩ y
          [MOD p ^ D.j ⟨m, by omega⟩]
  | 0, _, x, y => by
    rw [show (⟨0, _⟩ : Fin (n + 1)) = 0 from rfl, D.j_zero]
    exact hcompat x y
  | m + 1, hm, x, y => by
    have hm0 : m < n - 1 := by omega
    have hprev := isCompatible_at D hcompat m hm0 x y
    have hle : D.j ⟨m + 1, by omega⟩ ≤ D.j ⟨m, by omega⟩ :=
      D.j_strictAnti.antitone (Fin.mk_le_mk.mpr (Nat.le_succ m))
    have hmod := hprev.of_dvd (Nat.pow_dvd_pow p hle)
    have hstep : ∀ z : ℕ,
        D.psi ⟨m, hm0⟩ z ≡ D.psi ⟨m + 1, hm⟩ z [MOD p ^ D.j ⟨m + 1, by omega⟩] :=
      D.psi_castSucc_succ_modEq ⟨m, hm0⟩ hm
    have hdvd : p ^ D.j ⟨m + 2, by omega⟩ ∣ p ^ D.j ⟨m + 1, by omega⟩ :=
      D.j_dvd_pow (Fin.mk_le_mk.mpr (Nat.le_succ (m + 1)))
    have harg1 : D.psi ⟨m + 1, hm⟩ (y + D.psi ⟨m, hm0⟩ x) =
        D.psi ⟨m + 1, hm⟩ (y + D.psi ⟨m + 1, hm⟩ x) :=
      D.psi_congr ⟨m + 1, hm⟩ (((hstep x).add_left y).of_dvd hdvd)
    have harg2 : D.psi ⟨m + 1, hm⟩ (x + D.psi ⟨m, hm0⟩ y) =
        D.psi ⟨m + 1, hm⟩ (x + D.psi ⟨m + 1, hm⟩ y) :=
      D.psi_congr ⟨m + 1, hm⟩ (((hstep y).add_left x).of_dvd hdvd)
    rw [← harg1, ← harg2]
    exact ((hstep _).symm.add (hstep x).symm).trans (hmod.trans ((hstep _).add (hstep y)))

/-- Model cycle set of cardinality `p ^ D.j ⟨t, _⟩` at tower level `t ≤ n`. -/
@[instance_reducible]
def cprBarCycleSet (hcompat : D.IsCompatible) (t : ℕ) (ht : t ≤ n) :
    CycleSet (Fin (p ^ D.j ⟨t, Nat.lt_succ_of_le ht⟩)) :=
  if ht1 : t < n - 1 then
    let _ := D.neZero_pow_j ⟨t, Nat.lt_succ_of_le ht⟩
    { sigma := fun x ↦ (cprShiftPerm _) ^ D.psi ⟨t, ht1⟩ x.val
      cycle_eq := fun x y z ↦ cprCycleSet_aux D ht1 (isCompatible_at D hcompat t ht1) x y z }
  else if _ : t = n - 1 then
    let _ := D.neZero_pow_j ⟨t, Nat.lt_succ_of_le ht⟩
    { sigma := fun _ ↦ cprShiftPerm _, cycle_eq := fun _ _ _ ↦ rfl }
  else
    CycleSet.trivial (Fin (p ^ D.j ⟨t, Nat.lt_succ_of_le ht⟩))

private lemma cprBarCycleSet_sigma_lt (hcompat : D.IsCompatible) {t : ℕ} (ht1 : t < n - 1)
    (ht : t ≤ n) (x : Fin (p ^ D.j ⟨t, Nat.lt_succ_of_le ht⟩)) :
    let _ := D.neZero_pow_j ⟨t, Nat.lt_succ_of_le ht⟩
    @CycleSet.sigma _ (cprBarCycleSet D hcompat t ht) x =
      (cprShiftPerm _) ^ D.psi ⟨t, ht1⟩ x.val := by
  intro _; rw [cprBarCycleSet, dite_eq_left_of_eq_true (eq_true ht1)]; rfl

private lemma cprBarCycleSet_sigma_last (hcompat : D.IsCompatible)
    (ht : n - 1 ≤ n) (x : Fin (p ^ D.j ⟨n - 1, Nat.lt_succ_of_le ht⟩)) :
    let _ := D.neZero_pow_j ⟨n - 1, Nat.lt_succ_of_le ht⟩
    @CycleSet.sigma _ (cprBarCycleSet D hcompat (n - 1) ht) x = cprShiftPerm _ := by
  intro _
  rw [cprBarCycleSet, dite_eq_right_of_eq_false (eq_false (lt_irrefl (n - 1))),
    dite_eq_left_of_eq_true (eq_true rfl)]
  rfl

private lemma cprBarCycleSet_sigma_eq_last (hcompat : D.IsCompatible) {s : ℕ}
    (hs : s = n - 1) (hsle : s ≤ n) (x : Fin (p ^ D.j ⟨s, Nat.lt_succ_of_le hsle⟩)) :
    let _ := D.neZero_pow_j ⟨s, Nat.lt_succ_of_le hsle⟩
    @CycleSet.sigma _ (cprBarCycleSet D hcompat s hsle) x = cprShiftPerm _ := by
  subst hs; exact cprBarCycleSet_sigma_last D hcompat hsle x

private def iterRetCongr {X Y : Type*} [CycleSet X] [CycleSet Y]
    [CycleSet.IsNondegenerate X] [CycleSet.IsNondegenerate Y] :
    ∀ (t : ℕ), CycleSetEquiv X Y → CycleSetEquiv (IterRet X t) (IterRet Y t)
  | 0, e => (iterRetZeroEquiv X).trans (e.trans (iterRetZeroEquiv Y).symm)
  | t + 1, e =>
    let _ := instIsNondegenerateIterRet X t; let _ := instIsNondegenerateIterRet Y t
    ((iterRetSuccEquiv X t).trans (retCongr (iterRetCongr t e))).trans (iterRetSuccEquiv Y t).symm

private def cprRetEquivBase (hcompat : D.IsCompatible) :
    let _ : CycleSet (Fin (p ^ k)) := cprCycleSet D hcompat
    CycleSet.Ret (Fin (p ^ k)) ≃ Fin (p ^ D.j ⟨1, D.one_lt_n_succ⟩) := by
  let _ := cprCycleSet D hcompat
  have hj1_pos : 0 < p ^ D.j ⟨1, D.one_lt_n_succ⟩ := pow_pos D.p_pos _
  have hdvd : p ^ D.j ⟨1, D.one_lt_n_succ⟩ ∣ p ^ k := by
    simpa only [D.j_zero] using D.j_dvd_pow (Fin.zero_le _)
  exact
    { toFun := Quotient.lift
        (fun x : Fin (p ^ k) ↦ ⟨x.val % p ^ D.j ⟨1, D.one_lt_n_succ⟩, Nat.mod_lt _ hj1_pos⟩)
        fun x y h ↦ by
          change CycleSet.retractSetoid (Fin (p ^ k)) x y at h
          rw [CycleSet.retractSetoid_rel, cprCycleSet_sigma_apply, cprCycleSet_sigma_apply,
            cprCycleSet_sigma_eq_iff] at h
          exact Fin.ext h
      invFun := fun u ↦
        CycleSet.retMk ⟨u.val, lt_of_lt_of_le u.isLt (Nat.le_of_dvd (pow_pos D.p_pos _) hdvd)⟩
      left_inv := Quotient.ind fun x ↦ Quotient.sound <| by
        change CycleSet.retractSetoid (Fin (p ^ k)) _ x
        rw [CycleSet.retractSetoid_rel, cprCycleSet_sigma_apply, cprCycleSet_sigma_apply,
          cprCycleSet_sigma_eq_iff]
        exact (Nat.mod_modEq x.val _ : x.val % _ ≡ x.val [MOD _])
      right_inv := fun u ↦ Fin.ext (Nat.mod_eq_of_lt u.isLt) }

private lemma cprRetEquivBase_apply (hcompat : D.IsCompatible) (x : Fin (p ^ k)) :
    let _ : CycleSet (Fin (p ^ k)) := cprCycleSet D hcompat
    (cprRetEquivBase D hcompat (CycleSet.retMk x)).val =
      x.val % p ^ D.j ⟨1, D.one_lt_n_succ⟩ := rfl

private def cprRetEquivStepTwo (hn2 : n = 2) (hcompat : D.IsCompatible) :
    let _ : CycleSet (Fin (p ^ k)) := cprCycleSet D hcompat
    let _ : CycleSet (Fin (p ^ D.j ⟨1, D.one_lt_n_succ⟩)) :=
      cprBarCycleSet D hcompat 1 (by have := D.hn; omega)
    CycleSetEquiv (CycleSet.Ret (Fin (p ^ k))) (Fin (p ^ D.j ⟨1, D.one_lt_n_succ⟩)) := by
  intro cs1 csbar; let _ := D.neZero_pow_j ⟨1, D.one_lt_n_succ⟩
  have hdvd : p ^ D.j ⟨1, D.one_lt_n_succ⟩ ∣ p ^ k := by
    simpa only [D.j_zero] using D.j_dvd_pow (Fin.zero_le _)
  refine { toEquiv := cprRetEquivBase D hcompat, map_sigma' := Quotient.ind₂ fun x y ↦ ?_ }
  change (cprRetEquivBase D hcompat) (@CycleSet.retMk _ cs1 (cprSigma D x y)) =
    @CycleSet.sigma _ csbar (cprRetEquivBase D hcompat (@CycleSet.retMk _ cs1 x))
      (cprRetEquivBase D hcompat (@CycleSet.retMk _ cs1 y))
  have hbar : @CycleSet.sigma _ csbar (cprRetEquivBase D hcompat (@CycleSet.retMk _ cs1 x)) =
      cprShiftPerm (p ^ D.j ⟨1, D.one_lt_n_succ⟩) := by
    subst hn2; exact cprBarCycleSet_sigma_last D hcompat (by omega) _
  rw [hbar]; apply Fin.ext
  rw [cprShiftPerm_apply, Fin.val_add, Fin.val_one', cprRetEquivBase_apply, cprRetEquivBase_apply,
    cprSigma_apply_val]
  have hpsi1 := D.psi_last_modEq_one ⟨0, D.zero_lt_n_sub_one⟩ (by omega) x.val
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, hpsi1, ← Nat.add_mod]

private def cprRetEquivStepThree (hn3 : 3 ≤ n) (hcompat : D.IsCompatible) :
    let _ : CycleSet (Fin (p ^ k)) := cprCycleSet D hcompat
    let _ : CycleSet (Fin (p ^ D.j ⟨1, D.one_lt_n_succ⟩)) :=
      cprCycleSet (D.tail hn3) (D.tail_isCompatible hn3 hcompat)
    CycleSetEquiv (CycleSet.Ret (Fin (p ^ k))) (Fin (p ^ D.j ⟨1, D.one_lt_n_succ⟩)) := by
  intro cs1 cst
  have hdvd : p ^ D.j ⟨1, D.one_lt_n_succ⟩ ∣ p ^ k := by
    simpa only [D.j_zero] using D.j_dvd_pow (Fin.zero_le _)
  refine { toEquiv := cprRetEquivBase D hcompat, map_sigma' := Quotient.ind₂ fun x y ↦ ?_ }
  change (cprRetEquivBase D hcompat) (@CycleSet.retMk _ cs1 (cprSigma D x y)) =
    cprSigma (D.tail hn3) (cprRetEquivBase D hcompat (@CycleSet.retMk _ cs1 x))
      (cprRetEquivBase D hcompat (@CycleSet.retMk _ cs1 y))
  apply Fin.ext
  rw [cprRetEquivBase_apply, cprSigma_apply_val, cprSigma_apply_val, cprRetEquivBase_apply,
    cprRetEquivBase_apply]
  have htail : (D.tail hn3).psi ⟨0, by omega⟩ (x.val % p ^ D.j ⟨1, D.one_lt_n_succ⟩) =
      D.psi ⟨1, by omega⟩ x.val := by
    rw [D.tail_psi hn3 ⟨0, by omega⟩]
    exact D.psi_congr ⟨1, by omega⟩
      ((Nat.mod_modEq x.val _).of_dvd (D.j_dvd_pow (Fin.mk_le_mk.mpr (by omega))))
  have hpsi_mod := D.psi_zero_one_modEq hn3 x.val
  rw [Nat.mod_mod_of_dvd _ hdvd, htail, Nat.add_mod, hpsi_mod, ← Nat.add_mod, Nat.mod_add_mod]

private def cprBarCycleSetTailEquiv (hcompat : D.IsCompatible) (hn3 : 3 ≤ n) (t : ℕ)
    (ht : t + 1 ≤ n) :
    let D' := D.tail hn3; let hc' := D.tail_isCompatible hn3 hcompat
    let _ := cprBarCycleSet D' hc' t (Nat.le_sub_of_add_le ht)
    let _ := cprBarCycleSet D hcompat (t + 1) ht
    CycleSetEquiv (Fin (p ^ D'.j ⟨t, Nat.lt_succ_of_le (Nat.le_sub_of_add_le ht)⟩))
      (Fin (p ^ D.j ⟨t + 1, Nat.lt_succ_of_le ht⟩)) := by
  intro D' hc' cs' cs
  have hpow : p ^ D'.j ⟨t, Nat.lt_succ_of_le (Nat.le_sub_of_add_le ht)⟩ =
      p ^ D.j ⟨t + 1, Nat.lt_succ_of_le ht⟩ :=
    congrArg (p ^ ·) (D.tail_j hn3 ⟨t, Nat.lt_succ_of_le (Nat.le_sub_of_add_le ht)⟩)
  refine { toEquiv := finCongr hpow, map_sigma' := fun x y ↦ ?_ }
  apply Fin.ext
  by_cases ht1 : t < (n - 1) - 1
  · have ht1' : t + 1 < n - 1 := by omega
    change (finCongr hpow (@CycleSet.sigma _ cs' x y)).val =
      (@CycleSet.sigma _ cs (finCongr hpow x) (finCongr hpow y)).val
    rw [show @CycleSet.sigma _ cs' x y = _ from
      Equiv.congr_fun (cprBarCycleSet_sigma_lt D' hc' ht1 _ x) y,
      show @CycleSet.sigma _ cs (finCongr hpow x) (finCongr hpow y) = _ from
        Equiv.congr_fun
          (cprBarCycleSet_sigma_lt D hcompat ht1' ht (finCongr hpow x)) (finCongr hpow y)]
    let _ := D'.neZero_pow_j ⟨t, Nat.lt_succ_of_le (Nat.le_sub_of_add_le ht)⟩
    let _ := D.neZero_pow_j ⟨t + 1, Nat.lt_succ_of_le ht⟩
    rw [finCongr_apply, Fin.val_cast, cprShiftPerm_pow_val, cprShiftPerm_pow_val,
      finCongr_apply, finCongr_apply, Fin.val_cast, Fin.val_cast, D.tail_psi hn3 ⟨t, ht1⟩]
    exact congrArg (fun m ↦ (y.val + D.psi ⟨t + 1, ht1'⟩ x.val) % m) hpow
  · by_cases ht2 : t = (n - 1) - 1
    · have ht2' : t + 1 = n - 1 := by omega
      let _ := D'.neZero_pow_j ⟨t, Nat.lt_succ_of_le (Nat.le_sub_of_add_le ht)⟩
      let _ := D.neZero_pow_j ⟨t + 1, Nat.lt_succ_of_le ht⟩
      have h1 : @CycleSet.sigma _ cs' x y = cprShiftPerm _ y :=
        Equiv.congr_fun (cprBarCycleSet_sigma_eq_last D' hc' ht2 _ x) y
      have h2 : @CycleSet.sigma _ cs (finCongr hpow x) (finCongr hpow y) =
          cprShiftPerm _ (finCongr hpow y) :=
        Equiv.congr_fun (cprBarCycleSet_sigma_eq_last D hcompat ht2' ht (finCongr hpow x))
          (finCongr hpow y)
      change (finCongr hpow (@CycleSet.sigma _ cs' x y)).val =
        (@CycleSet.sigma _ cs (finCongr hpow x) (finCongr hpow y)).val
      rw [h1, h2, cprShiftPerm_apply, cprShiftPerm_apply]
      simp only [finCongr_apply, Fin.val_cast, Fin.val_add, Fin.val_one']
      exact congrArg (fun m ↦ (y.val + 1 % m) % m) hpow
    · have htn : t = n - 1 := by omega
      have htn' : t + 1 = n := by omega
      have hj0 : D.j ⟨t + 1, Nat.lt_succ_of_le ht⟩ = 0 := by
        rw [show (⟨t + 1, Nat.lt_succ_of_le ht⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ from
          Fin.ext htn', D.j_last]
      have hsub : Subsingleton (Fin (p ^ D.j ⟨t + 1, Nat.lt_succ_of_le ht⟩)) := by
        rw [hj0, pow_zero]; exact inferInstance
      exact congrArg Fin.val (@Subsingleton.elim _ hsub _ _)

/-- For every `t ≤ n`, `IterRet (Fin (p ^ k)) t` is cycle-set isomorphic to
`cprBarCycleSet D hcompat t ht` of cardinality `p ^ D.j ⟨t, _⟩`. -/
noncomputable def iterRet_cpr_equiv_bar {p : ℕ} :
    ∀ {n k : ℕ} (D : PrimePowerTower p k n) (hcompat : D.IsCompatible) (t : ℕ) (ht : t ≤ n),
      let _ : CycleSet (Fin (p ^ k)) := cprCycleSet D hcompat
      let _ : CycleSet.IsNondegenerate (Fin (p ^ k)) := cprCycleSet_isNondegenerate D hcompat
      let _ : CycleSet (Fin (p ^ D.j ⟨t, Nat.lt_succ_of_le ht⟩)) :=
        cprBarCycleSet D hcompat t ht
      CycleSetEquiv (IterRet (Fin (p ^ k)) t) (Fin (p ^ D.j ⟨t, Nat.lt_succ_of_le ht⟩))
  | n, k, D, hcompat, 0, ht => by
    intro _ _ _
    have hpow : p ^ k = p ^ D.j ⟨0, Nat.lt_succ_of_le ht⟩ := congrArg (p ^ ·) D.j_zero.symm
    refine (iterRetZeroEquiv (Fin (p ^ k))).trans { toEquiv := finCongr hpow, map_sigma' := ?_ }
    intro x y; apply Fin.ext
    have h01 : 0 < n - 1 := D.zero_lt_n_sub_one
    change (finCongr hpow (CycleSet.sigma x y)).val =
      (@CycleSet.sigma _ (cprBarCycleSet D hcompat 0 ht) (finCongr hpow x) (finCongr hpow y)).val
    rw [Equiv.congr_fun (cprBarCycleSet_sigma_lt D hcompat h01 ht (finCongr hpow x))
      (finCongr hpow y)]
    let _ := D.neZero_pow_j ⟨0, Nat.lt_succ_of_le ht⟩
    rw [cprShiftPerm_pow_val, cprCycleSet_sigma_apply, finCongr_apply, finCongr_apply,
      finCongr_apply, Fin.val_cast, Fin.val_cast, Fin.val_cast, cprSigma_apply_val,
      show (⟨0, Nat.lt_succ_of_le ht⟩ : Fin (n + 1)) = 0 from rfl, D.j_zero]
  | n, k, D, hcompat, t + 1, ht => by
    intro _ _ csbar
    by_cases hn3 : 3 ≤ n
    · let D' := D.tail hn3; let hc' := D.tail_isCompatible hn3 hcompat
      let _ := cprCycleSet D' hc'; let _ := cprCycleSet_isNondegenerate D' hc'
      let _ := cprBarCycleSet D' hc' t (Nat.le_sub_of_add_le ht)
      exact ((iterRetRetEquiv (Fin (p ^ k)) t).symm.trans
        (iterRetCongr t (cprRetEquivStepThree D hn3 hcompat))).trans
          ((iterRet_cpr_equiv_bar D' hc' t (Nat.le_sub_of_add_le ht)).trans
            (cprBarCycleSetTailEquiv D hcompat hn3 t ht))
    · have hneq2 : n = 2 := by have := D.hn; omega
      by_cases ht0 : t = 0
      · subst ht0
        exact (iterRetSuccEquiv (Fin (p ^ k)) 0).trans (cprRetEquivStepTwo D hneq2 hcompat)
      · have ht1 : t = 1 := by omega
        subst ht1
        let cs1 : CycleSet (Fin (p ^ D.j ⟨1, D.one_lt_n_succ⟩)) :=
          cprBarCycleSet D hcompat 1 (by omega)
        let _ : CycleSet.IsNondegenerate (Fin (p ^ D.j ⟨1, D.one_lt_n_succ⟩)) :=
          @CycleSet.isNondegenerate_of_finite _ cs1 _
        have e1' : @CycleSetEquiv (IterRet (Fin (p ^ k)) 2)
            (CycleSet.Ret (Fin (p ^ D.j ⟨1, D.one_lt_n_succ⟩))) _
            (@CycleSet.instCycleSetRet _ cs1 _) :=
          ((iterRetRetEquiv (Fin (p ^ k)) 1).symm.trans
            (iterRetCongr 1 (cprRetEquivStepTwo D hneq2 hcompat))).trans
              (iterRetSuccEquiv (Fin (p ^ D.j ⟨1, D.one_lt_n_succ⟩)) 0)
        have hj2 : D.j ⟨2, by omega⟩ = 0 := by
          rw [show (⟨2, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ from Fin.ext hneq2.symm,
            D.j_last]
        have hsub : @Subsingleton (CycleSet.Ret (Fin (p ^ D.j ⟨1, D.one_lt_n_succ⟩))) := by
          let _ := cs1
          let _ := D.neZero_pow_j ⟨1, D.one_lt_n_succ⟩
          refine ⟨Quotient.ind₂ fun a b ↦ Quotient.sound ?_⟩
          change @CycleSet.retractSetoid (Fin (p ^ D.j ⟨1, D.one_lt_n_succ⟩)) cs1 a b
          rw [@CycleSet.retractSetoid_rel _ cs1]
          have h1 : @CycleSet.sigma _ cs1 a = cprShiftPerm _ := by
            subst hneq2; exact cprBarCycleSet_sigma_last D hcompat (by omega) a
          have h2 : @CycleSet.sigma _ cs1 b = cprShiftPerm _ := by
            subst hneq2; exact cprBarCycleSet_sigma_last D hcompat (by omega) b
          rw [h1, h2]
        have hsub2 : Subsingleton (Fin (p ^ D.j ⟨2, by omega⟩)) := by
          rw [hj2, pow_zero]; exact inferInstance
        refine e1'.trans
          { toFun := fun _ ↦ ⟨0, pow_pos D.p_pos _⟩
            invFun := fun _ ↦ @CycleSet.retMk _ cs1 ⟨0, pow_pos D.p_pos _⟩
            left_inv := fun _ ↦ @Subsingleton.elim _ hsub _ _
            right_inv := fun _ ↦ @Subsingleton.elim _ hsub2 _ _
            map_sigma' := fun _ _ ↦ @Subsingleton.elim _ hsub2 _ _ }

theorem natCard_iterRet_cpr (hcompat : D.IsCompatible) (i : Fin (n + 1)) :
    let _ : CycleSet (Fin (p ^ k)) := cprCycleSet D hcompat
    let _ : CycleSet.IsNondegenerate (Fin (p ^ k)) := cprCycleSet_isNondegenerate D hcompat
    Nat.card (IterRet (Fin (p ^ k)) i.1) = p ^ D.j i := by
  let _ := cprCycleSet D hcompat; let _ := cprCycleSet_isNondegenerate D hcompat
  let _ := cprBarCycleSet D hcompat i.1 (Nat.le_of_lt_succ i.isLt)
  simpa only [Fin.eta, Nat.card_fin] using
    Nat.card_congr (iterRet_cpr_equiv_bar D hcompat i.1 (Nat.le_of_lt_succ i.isLt)).toEquiv

theorem isMultipermutationalOfLevel_cpr (hcompat : D.IsCompatible) :
    let _ : CycleSet (Fin (p ^ k)) := cprCycleSet D hcompat
    let _ : CycleSet.IsNondegenerate (Fin (p ^ k)) := cprCycleSet_isNondegenerate D hcompat
    IsMultipermutationalOfLevel (Fin (p ^ k)) n := by
  let _ := cprCycleSet D hcompat; let _ := cprCycleSet_isNondegenerate D hcompat
  refine (isMultipermutationalOfLevel_iff (Fin (p ^ k)) n).mpr
    ⟨by simpa only [D.j_last, pow_zero] using
        natCard_iterRet_cpr D hcompat ⟨n, Nat.lt_succ_self n⟩, fun m hm ↦ ?_⟩
  rw [natCard_iterRet_cpr D hcompat ⟨m, Nat.lt_succ_of_lt hm⟩]
  exact (Nat.one_lt_pow (D.j_pos_lt_n ⟨m, Nat.lt_succ_of_lt hm⟩ hm).ne' D.hp.one_lt).ne'

/-- Under `D.IsCompatible`, `cprCycleSet D hcompat` is an indecomposable cycle set on
`Fin (p ^ k)` with cyclic permutation group `Subgroup.zpowers (cprShiftPerm (p ^ k))`,
multipermutational level `n`, and `i`-th iterated retraction of cardinality `p ^ D.j i`. -/
theorem cpr_theorem_5_2_5_repaired (hcompat : D.IsCompatible) :
    let _ : CycleSet (Fin (p ^ k)) := cprCycleSet D hcompat
    let _ : CycleSet.IsNondegenerate (Fin (p ^ k)) := cprCycleSet_isNondegenerate D hcompat
    let _ : NeZero (p ^ k) := D.neZero_pow_k
    CycleSet.IsIndecomposable (Fin (p ^ k)) ∧
      CycleSet.permGroup (Fin (p ^ k)) = Subgroup.zpowers (cprShiftPerm (p ^ k)) ∧
      IsMultipermutationalOfLevel (Fin (p ^ k)) n ∧
      ∀ i : Fin (n + 1), Nat.card (IterRet (Fin (p ^ k)) i.1) = p ^ D.j i :=
  ⟨cprCycleSet_isIndecomposable D hcompat, cprCycleSet_permGroup_eq D hcompat,
    isMultipermutationalOfLevel_cpr D hcompat, natCard_iterRet_cpr D hcompat⟩

end RepairedTheorem525

section ConcreteFamilyAndExample526

/-- Concrete family realizing `PrimePowerTower` for every prime `p` with `k = 2`, `n = 2`,
`j = ![2, 1, 0]`, and `f₁(x) = x.val` (recovering `YangBaxter.CycleSet.rumpFour` at `p = 2`). -/
def primePowerExampleTower (p : ℕ) (hp : Nat.Prime p) : PrimePowerTower p 2 2 where
  hp := hp
  hn := le_rfl
  j := ![2, 1, 0]
  j_zero := rfl
  j_last := rfl
  j_strictAnti := by decide
  f i x :=
    let _ : NeZero p := ⟨hp.ne_zero⟩; let _ : NeZero (p ^ 1) := NeZero.pow
    ⟨x.val, by
      have hi0 : i.1 = 0 := by have := i.isLt; omega
      have h1 : (![2, 1, 0] : Fin 3 → ℕ) ⟨i.1 + 1, by omega⟩ = 1 := by
        rw [show (⟨i.1 + 1, by omega⟩ : Fin 3) = 1 from Fin.ext (by simp)]; rfl
      have h0 : (![2, 1, 0] : Fin 3 → ℕ) ⟨i.1, by omega⟩ = 2 := by
        rw [show (⟨i.1, by omega⟩ : Fin 3) = 0 from Fin.ext hi0]; rfl
      exact lt_of_lt_of_eq (ZMod.val_lt x) (by rw [h0, h1])⟩
  f_zero _ := by let _ : NeZero p := ⟨hp.ne_zero⟩; simp
  psi_inj i := by
    let _ : NeZero p := ⟨hp.ne_zero⟩; let _ : NeZero (p ^ 1) := NeZero.pow
    have hlt : ∀ v : ℕ, v < p → 1 + p * v < p ^ 2 := fun v hv ↦ by
      rw [sq]
      calc 1 + p * v < p + p * v := Nat.add_lt_add_right hp.one_lt _
        _ = p * (v + 1) := by rw [Nat.mul_add_one, add_comm]
        _ ≤ p * p := Nat.mul_le_mul_left p hv
    have hi0 : i = 0 := Fin.ext (by have := i.isLt; omega); subst hi0
    have hterm : ∀ z : ZMod (p ^ (![2, 1, 0] ⟨(0 : Fin (2 - 1)).1 + 1, by omega⟩)),
        (∑ r : Fin (2 - 1),
          if (0 : Fin (2 - 1)) ≤ r then
            p ^ (![2, 1, 0] ⟨r.1 + 1, by omega⟩) *
              (⟨(z.val : ZMod (p ^ (![2, 1, 0] ⟨r.1 + 1, by omega⟩))).val, by
                have hr0 : r.1 = 0 := by have := r.isLt; omega
                have h1 : (![2, 1, 0] : Fin 3 → ℕ) ⟨r.1 + 1, by omega⟩ = 1 := by
                  rw [show (⟨r.1 + 1, by omega⟩ : Fin 3) = 1 from Fin.ext (by simp)]; rfl
                have h0 : (![2, 1, 0] : Fin 3 → ℕ) ⟨r.1, by omega⟩ = 2 := by
                  rw [show (⟨r.1, by omega⟩ : Fin 3) = 0 from Fin.ext hr0]; rfl
                exact lt_of_lt_of_eq (ZMod.val_lt _) (by rw [h0, h1])⟩ :
                Fin (p ^ (![2, 1, 0] ⟨r.1, by omega⟩ - ![2, 1, 0] ⟨r.1 + 1, by omega⟩))).val
          else 0) = p * z.val := fun z ↦ by
      rw [Finset.sum_eq_single (0 : Fin (2 - 1))
        (fun r _ hr ↦ absurd (Fin.ext (by have := r.isLt; omega)) hr)
        (fun h ↦ absurd (Finset.mem_univ 0) h)]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)]
      change p ^ 1 * (z.val : ZMod (p ^ 1)).val = p * z.val
      have hzlt : z.val < p := lt_of_lt_of_eq (ZMod.val_lt z) (by simp)
      rw [pow_one, ZMod.val_natCast, Nat.mod_eq_of_lt hzlt]
    intro x y hxy
    dsimp only at hxy
    rw [hterm x, hterm y, ZMod.natCast_eq_natCast_iff] at hxy
    have hx : x.val < p := lt_of_lt_of_eq (ZMod.val_lt x) (by simp)
    have hy : y.val < p := lt_of_lt_of_eq (ZMod.val_lt y) (by simp)
    have heq := hxy.eq_of_lt_of_lt (hlt x.val hx) (hlt y.val hy)
    exact ZMod.val_injective (p ^ 1) (Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_left_cancel heq))

theorem primePowerExampleTower_psi (p : ℕ) (hp : Nat.Prime p) (x : ℕ) :
    (primePowerExampleTower p hp).psi ⟨0, one_pos⟩ x = 1 + p * (x % p) := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have huniv : (Finset.univ : Finset (Fin (2 - 1))) = {0} := by
    ext r; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
    have := r.isLt; omega
  rw [PrimePowerTower.psi_apply, huniv, Finset.sum_singleton]
  change 1 + (if (0 : Fin (2 - 1)) ≤ 0 then p ^ 1 * (x : ZMod (p ^ 1)).val else 0) = _
  simp [pow_one, ZMod.val_natCast]

theorem primePowerExampleTower_isCompatible (p : ℕ) (hp : Nat.Prime p) :
    (primePowerExampleTower p hp).IsCompatible := by
  intro x y; simp only [primePowerExampleTower_psi]
  have hmodx : (y + (1 + p * (x % p))) % p = (y + 1) % p := by
    rw [← Nat.add_assoc, Nat.add_mul_mod_self_left]
  have hmody : (x + (1 + p * (y % p))) % p = (x + 1) % p := by
    rw [← Nat.add_assoc, Nat.add_mul_mod_self_left]
  rw [hmodx, hmody]
  have h1 : (y + 1) % p + x % p ≡ (x + 1) % p + y % p [MOD p] :=
    ((Nat.mod_modEq (y + 1) p).add (Nat.mod_modEq x p)).trans <|
      (by rw [(by omega : y + 1 + x = x + 1 + y)] : y + 1 + x ≡ x + 1 + y [MOD p]).trans
        ((Nat.mod_modEq (x + 1) p).add (Nat.mod_modEq y p)).symm
  have hmul : p * ((y + 1) % p + x % p) ≡ p * ((x + 1) % p + y % p) [MOD p ^ 2] := by
    rw [sq]; exact Nat.ModEq.mul_left' p h1
  rw [show 1 + p * ((y + 1) % p) + (1 + p * (x % p)) = 2 + p * ((y + 1) % p + x % p) by
    rw [Nat.mul_add]; omega,
    show 1 + p * ((x + 1) % p) + (1 + p * (y % p)) = 2 + p * ((x + 1) % p + y % p) by
    rw [Nat.mul_add]; omega]
  exact Nat.ModEq.add_left 2 hmul

/-- For `p = 2`, `cprCycleSet (primePowerExampleTower 2 Nat.prime_two)` on `Fin 4` coincides
with `YangBaxter.CycleSet.rumpFour`. -/
def cprPrimeTwoEquivRumpFour :
    @CycleSetEquiv (Fin (2 ^ 2)) (Fin 4)
      (cprCycleSet (primePowerExampleTower 2 Nat.prime_two)
        (primePowerExampleTower_isCompatible 2 Nat.prime_two))
      CycleSet.rumpFour :=
  @CycleSetEquiv.mk (Fin (2 ^ 2)) (Fin 4)
    (cprCycleSet (primePowerExampleTower 2 Nat.prime_two)
      (primePowerExampleTower_isCompatible 2 Nat.prime_two))
    CycleSet.rumpFour (Equiv.refl (Fin 4)) fun x y ↦ by
      apply Fin.ext
      change (cprSigma (primePowerExampleTower 2 Nat.prime_two) x y).val =
        (CycleSet.rumpFourSigma x y).val
      rw [cprSigma_apply_val, primePowerExampleTower_psi]; revert x y; decide

/-- The concrete family `cprCycleSet (primePowerExampleTower p hp)` gives an indecomposable cycle
set of cardinality `p ^ 2` and multipermutation level `2` for every prime `p`. -/
theorem primePowerExample_spec (p : ℕ) (hp : Nat.Prime p) :
    let D := primePowerExampleTower p hp; let hc := primePowerExampleTower_isCompatible p hp
    let _ := cprCycleSet D hc; let _ := cprCycleSet_isNondegenerate D hc
    Nat.card (Fin (p ^ 2)) = p ^ 2 ∧
      CycleSet.IsIndecomposable (Fin (p ^ 2)) ∧ IsMultipermutationalOfLevel (Fin (p ^ 2)) 2 := by
  let D := primePowerExampleTower p hp; let hc := primePowerExampleTower_isCompatible p hp
  let _ := cprCycleSet D hc; let _ := cprCycleSet_isNondegenerate D hc
  exact ⟨by simp, cprCycleSet_isIndecomposable D hc, isMultipermutationalOfLevel_cpr D hc⟩

/-- Explicit evaluation of `ψ₁(x) = 1 + 2 (x % 2)` and `ψ₁'(x) = 1 + 2 (1 - x % 2)` modulo `4`,
showing both fail `x + 2 ψ₁(y) ≡ y + 2 ψ₁(x) [MOD 4]` at `(0, 1)`. -/
theorem example_5_2_6_literal_checks :
    let psi1 : ℕ → ℕ := fun x ↦ 1 + 2 * (x % 2)
    let psi1' : ℕ → ℕ := fun x ↦ 1 + 2 * (1 - x % 2)
    (psi1 0 = 1 ∧ psi1 1 = 3 ∧ ¬ (0 + 2 * psi1 1 ≡ 1 + 2 * psi1 0 [MOD 4])) ∧
      (psi1' 0 = 3 ∧ psi1' 1 = 1 ∧ ¬ (0 + 2 * psi1' 1 ≡ 1 + 2 * psi1' 0 [MOD 4])) := by
  decide

/-- Witness of an indecomposable non-degenerate cycle set of cardinality `4` and
multipermutational level `2` (`YangBaxter.CycleSet.rumpFour`, matched by
`cprCycleSet (primePowerExampleTower 2 Nat.prime_two)`). -/
theorem exists_indecomposable_card_four_multipermutational_level_two :
    ∃ (X : Type) (inst : CycleSet X) (hnd : @CycleSet.IsNondegenerate X inst),
      Nat.card X = 4 ∧ @CycleSet.IsIndecomposable X inst ∧
        @IsMultipermutationalOfLevel X inst hnd 2 := by
  let _ : CycleSet (Fin 4) := CycleSet.rumpFour
  let _ : CycleSet.IsNondegenerate (Fin 4) := CycleSet.isNondegenerate_rumpFour
  let _ : CycleSet (ZMod 2) := CycleSet.zmod 2
  let _ : CycleSet.IsNondegenerate (ZMod 2) := CycleSet.isNondegenerate_zmod 2
  refine ⟨Fin 4, CycleSet.rumpFour, CycleSet.isNondegenerate_rumpFour, by simp,
    CycleSet.isIndecomposable_rumpFour, (isMultipermutationalOfLevel_iff (Fin 4) 2).mpr ⟨?_, ?_⟩⟩
  · have e2 : CycleSetEquiv (IterRet (Fin 4) 2) (CycleSet.Ret (ZMod 2)) :=
      ((iterRetRetEquiv (Fin 4) 1).symm.trans
        (iterRetCongr 1 CycleSet.retRumpFourEquivZModTwo)).trans
          (iterRetSuccEquiv (ZMod 2) 0)
    have hsub : Subsingleton (CycleSet.Ret (ZMod 2)) :=
      ⟨Quotient.ind₂ fun a b ↦ Quotient.sound ((CycleSet.retractSetoid_rel a b).mpr (by
        ext z; rw [CycleSet.zmod_sigma_apply, CycleSet.zmod_sigma_apply]))⟩
    rw [Nat.card_congr e2.toEquiv, Nat.card_eq_one_iff_exists]
    exact ⟨@CycleSet.retMk (ZMod 2) (CycleSet.zmod 2) 0, fun q ↦ Subsingleton.elim q _⟩
  · intro m hm; rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · rw [Nat.card_congr (iterRetZeroEquiv (Fin 4)).toEquiv]; simp
    · have e1 : CycleSetEquiv (IterRet (Fin 4) 1) (ZMod 2) :=
        (iterRetSuccEquiv (Fin 4) 0).trans CycleSet.retRumpFourEquivZModTwo
      rw [Nat.card_congr e1.toEquiv]; simp

end ConcreteFamilyAndExample526

end Papers.arxiv_2106_05149
