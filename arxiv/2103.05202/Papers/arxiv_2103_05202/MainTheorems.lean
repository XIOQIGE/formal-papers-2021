module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zequn Lv, Mei Lu, "Rainbow Independent Sets
   in Cycles", arXiv:2103.05202, https://arxiv.org/abs/2103.05202. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05202.CycleBijection
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FinCases

/-!
# Proof of Theorem 2 and Theorem 1

This module formalizes Section 2 (`main.tex:130-171`) and Theorem 1 (`main.tex:115`) of Zequn Lv
and Mei Lu, "Rainbow Independent Sets in Cycles" (`arXiv:2103.05202`):
- `claim1_part1`, `claim1_part2`, `claim1_part3`, `claim1_part4`, `claim1`: Claim 1
  (`main.tex:134-144`),
- `exists_avoiding_shift`: the pigeonhole choice of $k \in \{0, \dots, 2s\}$ (`main.tex:132`),
- `theorem2`: Theorem 2 (`main.tex:123-125`, repaired with a permutation `π : Equiv.Perm (Fin s)`
  so `x j ∈ V (π j)`), proved via Case 1 and Case 2 of Section 2,
- `theorem2_literal_counterexample`: counterexample on $C_7$ ($s = 3$) to the literal fixed-order
  subscript typo `$x_{i_j} \in V_j$` in `main.tex:125` (logged in `README.md#formalization-notes`),
- `theorem1`, `rainbowIndepNum_cycleGraph_odd`, `rainbowIndepClassNum_cycleGraph_odd`: Theorem 1
  (`main.tex:115`), establishing $f_{C_{2s+1}}(s, s) = s$,
- Non-vacuity witnesses on $C_5$ and $C_7$.
-/

namespace Papers.arxiv_2103_05202

public section

open SimpleGraph

/-- Reduce an integer modulo `2 * s + 1` into `Fin (2 * s + 1)`. -/
private def toVert (s : ℕ) (z : ℤ) : Fin (2 * s + 1) :=
  ⟨(z % (2 * s + 1 : ℤ)).toNat, by
    have hm : (0 : ℤ) < 2 * s + 1 := by omega
    have h1 : 0 ≤ z % (2 * s + 1 : ℤ) := Int.emod_nonneg z (ne_of_gt hm)
    have h2 : z % (2 * s + 1 : ℤ) < 2 * s + 1 := Int.emod_lt_of_pos z hm
    omega⟩

private lemma toVert_add_nat (s : ℕ) (z : ℤ) (j : ℕ) (hj : j < 2 * s + 1) :
    toVert s (z + j) = toVert s z + ⟨j, hj⟩ := by
  apply Fin.ext
  simp only [toVert, Fin.val_add]
  have hm : (0 : ℤ) < 2 * s + 1 := by omega
  have h1 : 0 ≤ z % (2 * s + 1 : ℤ) := Int.emod_nonneg z (ne_of_gt hm)
  have h3 : 0 ≤ (z + j) % (2 * s + 1 : ℤ) := Int.emod_nonneg _ (ne_of_gt hm)
  have hcast_eq : (((z + (j : ℤ)) % (2 * s + 1 : ℤ)).toNat : ℤ) =
      ((((z % (2 * s + 1 : ℤ)).toNat + j) % (2 * s + 1) : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg h3]
    push_cast
    rw [Int.toNat_of_nonneg h1]
    rw [Int.add_emod z (j : ℤ), Int.add_emod (z % (2 * s + 1 : ℤ)) (j : ℤ), Int.emod_emod]
  exact Int.ofNat.inj hcast_eq

private lemma toVert_add_mod (s : ℕ) (z : ℤ) :
    toVert s (z + (2 * s + 1 : ℤ)) = toVert s z := by
  apply Fin.ext
  simp only [toVert]
  rw [Int.add_emod_right]

private lemma toVert_sub_mod (s : ℕ) (z : ℤ) :
    toVert s (z - (2 * s + 1 : ℤ)) = toVert s z := by
  apply Fin.ext
  simp only [toVert]
  rw [Int.sub_emod_right]

private lemma toVert_mem_consecutiveArc_of_bounds {s : ℕ} {a z : ℤ}
    (hlo : a - 1 < z) (hhi : z < a + s) :
    toVert s z ∈ consecutiveArc s (toVert s a) := by
  rw [mem_consecutiveArc]
  let d : ℕ := (z - a).toNat
  have hd : d < s := by omega
  have hza : z = a + (d : ℤ) := by omega
  refine ⟨⟨d, hd⟩, ?_⟩
  rw [hza, toVert_add_nat]

/-- Claim 1(1) (`main.tex:134`): if $a_1 \le \dots \le a_s$, $k \not\equiv a_l - 1 - l \pmod{2s+1}$
for all $l$, and $k > a_i - 1 - i$, then $k > a_j - 1 - j$ for all $1 \le j \le i$. -/
theorem claim1_part1 {s : ℕ} {a : Fin s → ℤ} (hmono : Monotone a) {k : ℤ}
    (hnc : ∀ l : Fin s, ¬ ((2 * s + 1 : ℤ) ∣ k - (a l - 1 - (l.val + 1 : ℤ))))
    {i : Fin s} (hi : k > a i - 1 - (i.val + 1 : ℤ)) :
    ∀ j : Fin s, j ≤ i → k > a j - 1 - (j.val + 1 : ℤ) := by
  intro j hji
  have hdiff : ∀ d : ℕ, (hd : d ≤ i.val) →
      k > a ⟨i.val - d, by omega⟩ - 1 - ((i.val - d : ℕ) + 1 : ℤ) := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using hi
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hle : a ⟨i.val - (d + 1), by omega⟩ ≤ a ⟨i.val - d, by omega⟩ :=
        hmono (Fin.mk_le_mk.mpr (by omega))
      have hge : k ≥ a ⟨i.val - (d + 1), by omega⟩ - 1 -
          (((i.val - (d + 1) : ℕ) + 1 : ℤ)) := by omega
      have hne : k ≠ a ⟨i.val - (d + 1), by omega⟩ - 1 -
          (((i.val - (d + 1) : ℕ) + 1 : ℤ)) := by
        intro heq
        apply hnc ⟨i.val - (d + 1), by omega⟩
        simp [heq]
      omega
  have hres := hdiff (i.val - j.val) (by omega)
  have hidx : i.val - (i.val - j.val) = j.val := by omega
  simpa [hidx] using hres

/-- Claim 1(2) (`main.tex:136`): if $a_1 \le \dots \le a_s$, $k \not\equiv a_l + s - l \pmod{2s+1}$
for all $l$, and $k > a_i + s - i$, then $k > a_j + s - j$ for all $1 \le j \le i$. -/
theorem claim1_part2 {s : ℕ} {a : Fin s → ℤ} (hmono : Monotone a) {k : ℤ}
    (hnc : ∀ l : Fin s, ¬ ((2 * s + 1 : ℤ) ∣ k - (a l + s - (l.val + 1 : ℤ))))
    {i : Fin s} (hi : k > a i + s - (i.val + 1 : ℤ)) :
    ∀ j : Fin s, j ≤ i → k > a j + s - (j.val + 1 : ℤ) := by
  intro j hji
  have hdiff : ∀ d : ℕ, (hd : d ≤ i.val) →
      k > a ⟨i.val - d, by omega⟩ + s - ((i.val - d : ℕ) + 1 : ℤ) := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using hi
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hle : a ⟨i.val - (d + 1), by omega⟩ ≤ a ⟨i.val - d, by omega⟩ :=
        hmono (Fin.mk_le_mk.mpr (by omega))
      have hge : k ≥ a ⟨i.val - (d + 1), by omega⟩ + s -
          (((i.val - (d + 1) : ℕ) + 1 : ℤ)) := by omega
      have hne : k ≠ a ⟨i.val - (d + 1), by omega⟩ + s -
          (((i.val - (d + 1) : ℕ) + 1 : ℤ)) := by
        intro heq
        apply hnc ⟨i.val - (d + 1), by omega⟩
        simp [heq]
      omega
  have hres := hdiff (i.val - j.val) (by omega)
  have hidx : i.val - (i.val - j.val) = j.val := by omega
  simpa [hidx] using hres

/-- Claim 1(3) (`main.tex:138`): if $a_1 \le \dots \le a_s$, $k \not\equiv a_l - 1 - l \pmod{2s+1}$
for all $l$, and $k < a_i - 1 - i$, then $k < a_j - 1 - j$ for all $i \le j \le s$. -/
theorem claim1_part3 {s : ℕ} {a : Fin s → ℤ} (hmono : Monotone a) {k : ℤ}
    (hnc : ∀ l : Fin s, ¬ ((2 * s + 1 : ℤ) ∣ k - (a l - 1 - (l.val + 1 : ℤ))))
    {i : Fin s} (hi : k < a i - 1 - (i.val + 1 : ℤ)) :
    ∀ j : Fin s, i ≤ j → k < a j - 1 - (j.val + 1 : ℤ) := by
  intro j hij
  have hdiff : ∀ d : ℕ, (hd : i.val + d < s) →
      k < a ⟨i.val + d, hd⟩ - 1 - ((i.val + d : ℕ) + 1 : ℤ) := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using hi
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hle : a ⟨i.val + d, by omega⟩ ≤ a ⟨i.val + (d + 1), hd⟩ :=
        hmono (Fin.mk_le_mk.mpr (by omega))
      have hle' : k ≤ a ⟨i.val + (d + 1), hd⟩ - 1 -
          (((i.val + (d + 1) : ℕ) + 1 : ℤ)) := by omega
      have hne : k ≠ a ⟨i.val + (d + 1), hd⟩ - 1 -
          (((i.val + (d + 1) : ℕ) + 1 : ℤ)) := by
        intro heq
        apply hnc ⟨i.val + (d + 1), hd⟩
        simp [heq]
      omega
  have hres := hdiff (j.val - i.val) (by omega)
  have hidx : i.val + (j.val - i.val) = j.val := by omega
  simpa [hidx] using hres

/-- Claim 1(4) (`main.tex:140`): if $a_1 \le \dots \le a_s$, $k \not\equiv a_l + s - l \pmod{2s+1}$
for all $l$, and $k < a_i + s - i$, then $k < a_j + s - j$ for all $i \le j \le s$. -/
theorem claim1_part4 {s : ℕ} {a : Fin s → ℤ} (hmono : Monotone a) {k : ℤ}
    (hnc : ∀ l : Fin s, ¬ ((2 * s + 1 : ℤ) ∣ k - (a l + s - (l.val + 1 : ℤ))))
    {i : Fin s} (hi : k < a i + s - (i.val + 1 : ℤ)) :
    ∀ j : Fin s, i ≤ j → k < a j + s - (j.val + 1 : ℤ) := by
  intro j hij
  have hdiff : ∀ d : ℕ, (hd : i.val + d < s) →
      k < a ⟨i.val + d, hd⟩ + s - ((i.val + d : ℕ) + 1 : ℤ) := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using hi
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hle : a ⟨i.val + d, by omega⟩ ≤ a ⟨i.val + (d + 1), hd⟩ :=
        hmono (Fin.mk_le_mk.mpr (by omega))
      have hle' : k ≤ a ⟨i.val + (d + 1), hd⟩ + s -
          (((i.val + (d + 1) : ℕ) + 1 : ℤ)) := by omega
      have hne : k ≠ a ⟨i.val + (d + 1), hd⟩ + s -
          (((i.val + (d + 1) : ℕ) + 1 : ℤ)) := by
        intro heq
        apply hnc ⟨i.val + (d + 1), hd⟩
        simp [heq]
      omega
  have hres := hdiff (j.val - i.val) (by omega)
  have hidx : i.val + (j.val - i.val) = j.val := by omega
  simpa [hidx] using hres

/-- Combined statement of Claim 1 (`main.tex:134-140`). -/
theorem claim1 {s : ℕ} {a : Fin s → ℤ} (hmono : Monotone a) {k : ℤ}
    (hnc1 : ∀ l : Fin s, ¬ ((2 * s + 1 : ℤ) ∣ k - (a l - 1 - (l.val + 1 : ℤ))))
    (hnc2 : ∀ l : Fin s, ¬ ((2 * s + 1 : ℤ) ∣ k - (a l + s - (l.val + 1 : ℤ)))) :
    (∀ i j : Fin s, j ≤ i → k > a i - 1 - (i.val + 1 : ℤ) → k > a j - 1 - (j.val + 1 : ℤ)) ∧
    (∀ i j : Fin s, j ≤ i → k > a i + s - (i.val + 1 : ℤ) → k > a j + s - (j.val + 1 : ℤ)) ∧
    (∀ i j : Fin s, i ≤ j → k < a i - 1 - (i.val + 1 : ℤ) → k < a j - 1 - (j.val + 1 : ℤ)) ∧
    (∀ i j : Fin s, i ≤ j → k < a i + s - (i.val + 1 : ℤ) → k < a j + s - (j.val + 1 : ℤ)) :=
  ⟨fun _ j hji hi => claim1_part1 hmono hnc1 hi j hji,
   fun _ j hji hi => claim1_part2 hmono hnc2 hi j hji,
   fun _ j hij hi => claim1_part3 hmono hnc1 hi j hij,
   fun _ j hij hi => claim1_part4 hmono hnc2 hi j hij⟩

/-- Pigeonhole choice (`main.tex:132`): there exists $k \in \{0, 1, \dots, 2s\}$ such that
$k \not\equiv a_i - 1 - i \pmod{2s+1}$ and $k \not\equiv a_i + s - i \pmod{2s+1}$ for all $i$. -/
theorem exists_avoiding_shift {s : ℕ} (a : Fin s → ℤ) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ 2 * s ∧
      (∀ i : Fin s, ¬ ((2 * s + 1 : ℤ) ∣ k - (a i - 1 - (i.val + 1 : ℤ)))) ∧
      (∀ i : Fin s, ¬ ((2 * s + 1 : ℤ) ∣ k - (a i + s - (i.val + 1 : ℤ)))) := by
  let bad₁ : Finset (Fin (2 * s + 1)) :=
    Finset.univ.image (fun i : Fin s => toVert s (a i - 1 - (i.val + 1 : ℤ)))
  let bad₂ : Finset (Fin (2 * s + 1)) :=
    Finset.univ.image (fun i : Fin s => toVert s (a i + s - (i.val + 1 : ℤ)))
  have hcard : (bad₁ ∪ bad₂).card < (Finset.univ : Finset (Fin (2 * s + 1))).card := by
    have h1 : (bad₁ ∪ bad₂).card ≤ bad₁.card + bad₂.card := Finset.card_union_le _ _
    have h2 : bad₁.card ≤ s := by
      simpa [bad₁] using Finset.card_image_le (s := (Finset.univ : Finset (Fin s)))
        (f := fun i : Fin s => toVert s (a i - 1 - (i.val + 1 : ℤ)))
    have h3 : bad₂.card ≤ s := by
      simpa [bad₂] using Finset.card_image_le (s := (Finset.univ : Finset (Fin s)))
        (f := fun i : Fin s => toVert s (a i + s - (i.val + 1 : ℤ)))
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, _, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hnot1 : k ∉ bad₁ := fun h => hk_not (Finset.mem_union_left _ h)
  have hnot2 : k ∉ bad₂ := fun h => hk_not (Finset.mem_union_right _ h)
  have hmod_ne : ∀ z : ℤ, toVert s z ≠ k → ¬ ((2 * s + 1 : ℤ) ∣ (k.val : ℤ) - z) := by
    intro z hne hdvd
    apply hne
    apply Fin.ext
    simp only [toVert]
    have hm : (0 : ℤ) < 2 * s + 1 := by omega
    have h1 : 0 ≤ z % (2 * s + 1 : ℤ) := Int.emod_nonneg z (ne_of_gt hm)
    have h2 : (k.val : ℤ) % (2 * s + 1 : ℤ) = z % (2 * s + 1 : ℤ) :=
      (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr (Int.emod_eq_zero_of_dvd hdvd)
    have h3 : (k.val : ℤ) % (2 * s + 1 : ℤ) = (k.val : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    omega
  refine ⟨(k.val : ℤ), by omega, by omega, ?_, ?_⟩
  · intro i
    exact hmod_ne _ (fun h => hnot1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩))
  · intro i
    exact hmod_ne _ (fun h => hnot2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩))

/-- Cyclic shift permutation `j ↦ (j + r) % s` on `Fin s`. -/
private noncomputable def cyclicShiftPerm {s : ℕ} (hs : 1 ≤ s) (r : ℕ) : Equiv.Perm (Fin s) :=
  let f : Fin s → Fin s := fun j => ⟨(j.val + r) % s, Nat.mod_lt _ (by omega)⟩
  have hf : Function.Injective f := by
    intro j₁ j₂ h
    have hv := congrArg Fin.val h
    simp only [f] at hv
    have h1 := j₁.isLt
    have h2 := j₂.isLt
    have hm1 : (j₁.val + r) % s = (j₁.val + r % s) % s :=
      Nat.ModEq.add_left j₁.val (Nat.mod_modEq r s).symm
    have hm2 : (j₂.val + r) % s = (j₂.val + r % s) % s :=
      Nat.ModEq.add_left j₂.val (Nat.mod_modEq r s).symm
    have hmod : (j₁.val + r % s) % s = (j₂.val + r % s) % s := by
      rw [← hm1, ← hm2, hv]
    have hr : r % s < s := Nat.mod_lt _ (by omega)
    apply Fin.ext
    by_cases c1 : j₁.val + r % s < s <;> by_cases c2 : j₂.val + r % s < s
    · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hmod; omega
    · have m2 : (j₂.val + r % s) % s = j₂.val + r % s - s := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt c1, m2] at hmod; omega
    · have m1 : (j₁.val + r % s) % s = j₁.val + r % s - s := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [m1, Nat.mod_eq_of_lt c2] at hmod; omega
    · have m1 : (j₁.val + r % s) % s = j₁.val + r % s - s := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have m2 : (j₂.val + r % s) % s = j₂.val + r % s - s := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [m1, m2] at hmod; omega
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)

/-- Core normalized proof of Theorem 2 (`main.tex:146-170`) under the standing assumptions
$1 = a_1 \le a_2 \le \dots \le a_s \le 2s + 1$. -/
private theorem theorem2_normalized {s : ℕ} (hs : 1 ≤ s) {a : Fin s → ℤ}
    (ha1 : a ⟨0, by omega⟩ = 1) (hmono : Monotone a)
    (has : a ⟨s - 1, by omega⟩ ≤ 2 * s + 1) :
    ∃ (π : Equiv.Perm (Fin s)) (b : Fin (2 * s + 1)),
      ∀ j : Fin s, b + ⟨j.val, by omega⟩ ∈ consecutiveArc s (toVert s (a (π j))) := by
  obtain ⟨k, hk0, hk2s, hnc1, hnc2⟩ := exists_avoiding_shift a
  have hkne : k ≠ a ⟨0, by omega⟩ + s - (0 + 1 : ℤ) := by
    intro heq
    apply hnc2 ⟨0, by omega⟩
    simp [heq]
  rcases lt_or_gt_of_ne hkne with hcase1 | hcase2
  · -- Case 1: k < a_1 + s - 1 (`main.tex:148-158`)
    have hall2 : ∀ j : Fin s, k < a j + s - (j.val + 1 : ℤ) :=
      fun j => claim1_part4 hmono hnc2 hcase1 j (Fin.mk_le_mk.mpr (Nat.zero_le _))
    let S₁ : Finset (Fin s) :=
      Finset.univ.filter (fun i : Fin s => a i - 1 - (i.val + 1 : ℤ) < k)
    have h0_mem : (⟨0, by omega⟩ : Fin s) ∈ S₁ := by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hS₁_ne : S₁.Nonempty := ⟨⟨0, by omega⟩, h0_mem⟩
    let r₀ : Fin s := S₁.max' hS₁_ne
    have hr₀_mem : r₀ ∈ S₁ := Finset.max'_mem S₁ hS₁_ne
    have hr₀_gt : k > a r₀ - 1 - (r₀.val + 1 : ℤ) := by
      simpa [S₁] using hr₀_mem
    have hle_r : ∀ i : Fin s, i ≤ r₀ → k > a i - 1 - (i.val + 1 : ℤ) :=
      fun i hi => claim1_part1 hmono hnc1 hr₀_gt i hi
    have hgt_r : ∀ i : Fin s, r₀ < i → k < a i - 1 - (i.val + 1 : ℤ) := by
      intro i hi
      have hnot : i ∉ S₁ := fun hmem => not_le_of_gt hi (Finset.le_max' S₁ i hmem)
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hne : k ≠ a i - 1 - (i.val + 1 : ℤ) := by
        intro heq
        apply hnc1 i
        simp [heq]
      omega
    -- Downward induction (`main.tex:156`): a_i - 1 - (2s + 1) < k + i - s for all 1 ≤ i ≤ s
    have hdown : ∀ d : ℕ, (hd : d ≤ s - 1) →
        a ⟨s - 1 - d, by omega⟩ - 1 - (2 * s + 1 : ℤ) <
          k + ((s - 1 - d : ℕ) + 1 : ℤ) - s := by
      intro d
      induction d with
      | zero =>
        intro _
        have heq : (⟨s - 1 - 0, by omega⟩ : Fin s) = ⟨s - 1, by omega⟩ := by
          apply Fin.ext; simp
        rw [heq]
        omega
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hle_step : a ⟨s - 1 - d, by omega⟩ + s - ((s - 1 - d : ℕ) + 1 : ℤ) ≤
            k + (2 * s + 1 : ℤ) := by omega
        have hne_step : a ⟨s - 1 - d, by omega⟩ + s - ((s - 1 - d : ℕ) + 1 : ℤ) ≠
            k + (2 * s + 1 : ℤ) := by
          intro heq
          apply hnc2 ⟨s - 1 - d, by omega⟩
          refine ⟨-1, ?_⟩
          dsimp only
          omega
        have hlt_step : a ⟨s - 1 - d, by omega⟩ + s - ((s - 1 - d : ℕ) + 1 : ℤ) <
            k + (2 * s + 1 : ℤ) := by omega
        have hmono_step : a ⟨s - 1 - (d + 1), by omega⟩ ≤ a ⟨s - 1 - d, by omega⟩ :=
          hmono (Fin.mk_le_mk.mpr (by omega))
        omega
    have hlow : ∀ i : Fin s, a i - 1 - (2 * s + 1 : ℤ) < k + (i.val + 1 : ℤ) - s := by
      intro i
      have hres := hdown (s - 1 - i.val) (by omega)
      have hidx : s - 1 - (s - 1 - i.val) = i.val := by omega
      simpa [hidx] using hres
    let r : ℕ := r₀.val + 1
    let b₀ : ℤ := k + (r : ℤ) + 1 - (s : ℤ)
    refine ⟨cyclicShiftPerm hs r, toVert s b₀, ?_⟩
    intro j
    rw [← toVert_add_nat s b₀ j.val (by omega)]
    have hπval : (cyclicShiftPerm hs r j).val = (j.val + r) % s := rfl
    by_cases hbranch : j.val + r < s
    · -- i = j + r + 1 ∈ {r + 1, ..., s}, vertex = k + i - s
      have hidx : (cyclicShiftPerm hs r j).val = j.val + r := by
        rw [hπval, Nat.mod_eq_of_lt hbranch]
      have hgt : r₀ < cyclicShiftPerm hs r j := by
        rw [Fin.lt_def, hidx]
        omega
      have hhi := hgt_r (cyclicShiftPerm hs r j) hgt
      have hlo := hlow (cyclicShiftPerm hs r j)
      have heq_z : b₀ + (j.val : ℤ) =
          k + ((cyclicShiftPerm hs r j).val + 1 : ℤ) - s := by
        rw [hidx]
        dsimp [b₀, r]
        omega
      rw [heq_z, ← toVert_add_mod s (k + ((cyclicShiftPerm hs r j).val + 1 : ℤ) - s)]
      exact toVert_mem_consecutiveArc_of_bounds (by clear hπval hidx; omega)
        (by clear hπval hidx; omega)
    · -- i = j + r - s + 1 ∈ {1, ..., r}, vertex = k + i
      have hidx : (cyclicShiftPerm hs r j).val = j.val + r - s := by
        rw [hπval, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hle : cyclicShiftPerm hs r j ≤ r₀ := by
        rw [Fin.le_def, hidx]
        omega
      have hlo := hle_r (cyclicShiftPerm hs r j) hle
      have hhi := hall2 (cyclicShiftPerm hs r j)
      have heq_z : b₀ + (j.val : ℤ) =
          k + ((cyclicShiftPerm hs r j).val + 1 : ℤ) := by
        rw [hidx]
        dsimp [b₀, r]
        omega
      rw [heq_z]
      exact toVert_mem_consecutiveArc_of_bounds (by clear hπval hidx; omega)
        (by clear hπval hidx; omega)
  · -- Case 2: k > a_1 + s - 1 (`main.tex:160-170`)
    have hks : (s : ℤ) < k := by omega
    let S₂ : Finset (Fin s) :=
      Finset.univ.filter (fun i : Fin s => a i + s - (i.val + 1 : ℤ) < k)
    have h0_mem : (⟨0, by omega⟩ : Fin s) ∈ S₂ := by
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hcase2
    have hS₂_ne : S₂.Nonempty := ⟨⟨0, by omega⟩, h0_mem⟩
    let r₀ : Fin s := S₂.max' hS₂_ne
    have hr₀_mem : r₀ ∈ S₂ := Finset.max'_mem S₂ hS₂_ne
    have hr₀_gt : k > a r₀ + s - (r₀.val + 1 : ℤ) := by
      simpa [S₂] using hr₀_mem
    have hle_r : ∀ i : Fin s, i ≤ r₀ → k > a i + s - (i.val + 1 : ℤ) :=
      fun i hi => claim1_part2 hmono hnc2 hr₀_gt i hi
    have hgt_r : ∀ i : Fin s, r₀ < i → k < a i + s - (i.val + 1 : ℤ) := by
      intro i hi
      have hnot : i ∉ S₂ := fun hmem => not_le_of_gt hi (Finset.le_max' S₂ i hmem)
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      have hne : k ≠ a i + s - (i.val + 1 : ℤ) := by
        intro heq
        apply hnc2 i
        simp [heq]
      omega
    have hlast_gt : k > a ⟨s - 1, by omega⟩ - 1 - ((s - 1 : ℕ) + 1 : ℤ) := by omega
    have hall1 : ∀ i : Fin s, k > a i - 1 - (i.val + 1 : ℤ) :=
      fun i => claim1_part1 hmono hnc1 hlast_gt i (Fin.mk_le_mk.mpr (by omega))
    -- Upward induction (`main.tex:168`): k + s + i < a_i + s + (2s + 1) for all 1 ≤ i ≤ s
    have hup : ∀ (m : ℕ) (hm : m < s),
        k + s + (m + 1 : ℤ) < a ⟨m, hm⟩ + s + (2 * s + 1 : ℤ) := by
      intro m
      induction m with
      | zero =>
        intro _
        have : a ⟨0, by omega⟩ = 1 := ha1
        omega
      | succ m ih =>
        intro hm
        have hprev := ih (by omega)
        have hle_step : k - (2 * s + 1 : ℤ) ≤ a ⟨m, by omega⟩ - 1 - (m + 1 : ℤ) := by omega
        have hne_step : k - (2 * s + 1 : ℤ) ≠ a ⟨m, by omega⟩ - 1 - (m + 1 : ℤ) := by
          intro heq
          apply hnc1 ⟨m, by omega⟩
          refine ⟨1, ?_⟩
          dsimp only
          omega
        have hlt_step : k - (2 * s + 1 : ℤ) < a ⟨m, by omega⟩ - 1 - (m + 1 : ℤ) := by omega
        have hmono_step : a ⟨m, by omega⟩ ≤ a ⟨m + 1, hm⟩ :=
          hmono (Fin.mk_le_mk.mpr (by omega))
        omega
    let r : ℕ := r₀.val + 1
    let b₀ : ℤ := k + (r : ℤ) + 1
    refine ⟨cyclicShiftPerm hs r, toVert s b₀, ?_⟩
    intro j
    rw [← toVert_add_nat s b₀ j.val (by omega)]
    have hπval : (cyclicShiftPerm hs r j).val = (j.val + r) % s := rfl
    by_cases hbranch : j.val + r < s
    · -- i = j + r + 1 ∈ {r + 1, ..., s}, vertex = k + i
      have hidx : (cyclicShiftPerm hs r j).val = j.val + r := by
        rw [hπval, Nat.mod_eq_of_lt hbranch]
      have hgt : r₀ < cyclicShiftPerm hs r j := by
        rw [Fin.lt_def, hidx]
        omega
      have hlo := hall1 (cyclicShiftPerm hs r j)
      have hhi := hgt_r (cyclicShiftPerm hs r j) hgt
      have heq_z : b₀ + (j.val : ℤ) =
          k + ((cyclicShiftPerm hs r j).val + 1 : ℤ) := by
        rw [hidx]
        dsimp [b₀, r]
        omega
      rw [heq_z]
      exact toVert_mem_consecutiveArc_of_bounds (by clear hπval hidx; omega)
        (by clear hπval hidx; omega)
    · -- i = j + r - s + 1 ∈ {1, ..., r}, vertex = k + s + i
      have hidx : (cyclicShiftPerm hs r j).val = j.val + r - s := by
        rw [hπval, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hle : cyclicShiftPerm hs r j ≤ r₀ := by
        rw [Fin.le_def, hidx]
        omega
      have hlo := hle_r (cyclicShiftPerm hs r j) hle
      have hhi : k + s + ((cyclicShiftPerm hs r j).val + 1 : ℤ) <
          a (cyclicShiftPerm hs r j) + s + (2 * s + 1 : ℤ) := by
        simpa using hup (cyclicShiftPerm hs r j).val (cyclicShiftPerm hs r j).isLt
      have heq_z : b₀ + (j.val : ℤ) =
          k + s + ((cyclicShiftPerm hs r j).val + 1 : ℤ) := by
        rw [hidx]
        dsimp [b₀, r]
        omega
      rw [heq_z, ← toVert_sub_mod s (k + s + ((cyclicShiftPerm hs r j).val + 1 : ℤ))]
      exact toVert_mem_consecutiveArc_of_bounds (by clear hπval hidx; omega)
        (by clear hπval hidx; omega)

/-- Rotation of `Fin (2 * s + 1)` by an offset `t`. -/
private def rotFin (s : ℕ) (t : Fin (2 * s + 1)) : Fin (2 * s + 1) ≃ Fin (2 * s + 1) where
  toFun u := u + t
  invFun u := u - t
  left_inv u := by
    apply Fin.ext
    rw [Fin.val_sub, Fin.val_add]
    have hu := u.isLt
    have ht := t.isLt
    let m := 2 * s + 1
    have h1 : (m - t.val + (u.val + t.val) % m) % m = (m - t.val + (u.val + t.val)) % m :=
      Nat.ModEq.add_left (m - t.val) (Nat.mod_modEq _ _)
    have h2 : m - t.val + (u.val + t.val) = m + u.val := by omega
    calc (m - t.val + (u.val + t.val) % m) % m
        = (m - t.val + (u.val + t.val)) % m := h1
      _ = (m + u.val) % m := by rw [h2]
      _ = u.val % m := Nat.add_mod_left _ _
      _ = u.val := Nat.mod_eq_of_lt hu
  right_inv u := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_sub]
    have hu := u.isLt
    have ht := t.isLt
    let m := 2 * s + 1
    have h1 : ((m - t.val + u.val) % m + t.val) % m = (m - t.val + u.val + t.val) % m :=
      Nat.ModEq.add_right t.val (Nat.mod_modEq _ _)
    have h2 : m - t.val + u.val + t.val = m + u.val := by omega
    calc ((m - t.val + u.val) % m + t.val) % m
        = (m - t.val + u.val + t.val) % m := h1
      _ = (m + u.val) % m := by rw [h2]
      _ = u.val % m := Nat.add_mod_left _ _
      _ = u.val := Nat.mod_eq_of_lt hu

private lemma rotFin_add {s : ℕ} (t u v : Fin (2 * s + 1)) :
    rotFin s t (u + v) = rotFin s t u + v := by
  apply Fin.ext
  simp only [rotFin, Equiv.coe_fn_mk, Fin.val_add]
  have h1 : ((u.val + v.val) % (2 * s + 1) + t.val) % (2 * s + 1) =
      (u.val + v.val + t.val) % (2 * s + 1) :=
    Nat.ModEq.add_right t.val (Nat.mod_modEq _ _)
  have h2 : ((u.val + t.val) % (2 * s + 1) + v.val) % (2 * s + 1) =
      (u.val + t.val + v.val) % (2 * s + 1) :=
    Nat.ModEq.add_right v.val (Nat.mod_modEq _ _)
  rw [h1, h2]
  congr 1
  omega

private lemma rotFin_mem_consecutiveArc {s : ℕ} (t a v : Fin (2 * s + 1))
    (hv : v ∈ consecutiveArc s a) :
    rotFin s t v ∈ consecutiveArc s (rotFin s t a) := by
  rw [mem_consecutiveArc] at hv ⊢
  obtain ⟨j, rfl⟩ := hv
  exact ⟨j, (rotFin_add t a ⟨j.val, by omega⟩).symm⟩

/-- Theorem 2 (`main.tex:123-125`, repaired with permutation `π : Equiv.Perm (Fin s)` so
`x j ∈ V (π j)`; see `README.md#formalization-notes`): every family of `s` consecutive `s`-arcs on
`C_{2s+1}`
admits a rainbow `s`-vertex path on `C_{2s+1}`. -/
theorem theorem2 (s : ℕ) : Theorem2Statement s := by
  rw [theorem2Statement_iff]
  intro V hV
  rcases eq_or_ne s 0 with rfl | hs0
  · refine ⟨Equiv.refl (Fin 0), Function.Embedding.refl (Fin 0) |>.trans ⟨Fin.elim0, ?_⟩, ?_, ?_⟩
    · intro x; exact x.elim0
    · intro j; exact j.elim0
    · rw [isConsecutivePath_iff]; intro j; exact j.elim0
  have hs : 1 ≤ s := Nat.pos_of_ne_zero hs0
  have hV' : ∀ i, ∃ a : Fin (2 * s + 1), V i = consecutiveArc s a :=
    fun i => isConsecutiveArc_iff.mp (hV i)
  choose b₀ hb₀ using hV'
  let σ : Equiv.Perm (Fin s) := Tuple.sort b₀
  let c : Fin s → Fin (2 * s + 1) := b₀ ∘ σ
  have hc_mono : Monotone c := Tuple.monotone_sort b₀
  let c0 : Fin (2 * s + 1) := c ⟨0, by omega⟩
  let a : Fin s → ℤ := fun i => ((c i).val : ℤ) - (c0.val : ℤ) + 1
  have ha1 : a ⟨0, by omega⟩ = 1 := by simp [a, c0]
  have ha_mono : Monotone a := by
    intro i j hij
    have hcij : (c i).val ≤ (c j).val := hc_mono hij
    dsimp [a]
    omega
  have has : a ⟨s - 1, by omega⟩ ≤ 2 * s + 1 := by
    have hlt := (c ⟨s - 1, by omega⟩).isLt
    dsimp [a]
    omega
  obtain ⟨π₀, b, hb⟩ := theorem2_normalized hs ha1 ha_mono has
  let t : Fin (2 * s + 1) := ⟨(c0.val + 2 * s) % (2 * s + 1), Nat.mod_lt _ (by omega)⟩
  have hrot_a : ∀ i : Fin s, rotFin s t (toVert s (a i)) = c i := by
    intro i
    have hci0 : c0.val ≤ (c i).val := hc_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hci_lt := (c i).isLt
    have hc0_lt := c0.isLt
    apply Fin.ext
    simp only [rotFin, Equiv.coe_fn_mk, Fin.val_add, toVert, t]
    have hmod_a : (a i % (2 * s + 1 : ℤ)).toNat = ((c i).val - c0.val + 1) % (2 * s + 1) := by
      have ha_nat : a i = (((c i).val - c0.val + 1 : ℕ) : ℤ) := by dsimp [a]; omega
      rw [ha_nat]
      exact_mod_cast rfl
    rw [hmod_a]
    have hstep : (((c i).val - c0.val + 1) % (2 * s + 1) +
        (c0.val + 2 * s) % (2 * s + 1)) % (2 * s + 1) =
        (((c i).val - c0.val + 1) + (c0.val + 2 * s)) % (2 * s + 1) :=
      Nat.ModEq.add (Nat.mod_modEq _ _) (Nat.mod_modEq _ _)
    rw [hstep]
    have hsum : (c i).val - c0.val + 1 + (c0.val + 2 * s) = (2 * s + 1) + (c i).val := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hci_lt]
  let b_rot : Fin (2 * s + 1) := rotFin s t b
  obtain ⟨x, hx_path, hx_eq⟩ :=
    isConsecutiveArc_iff_exists_path.mp (isConsecutiveArc_iff.mpr ⟨b_rot, rfl⟩)
  -- Match each vertex `x j` of `consecutiveArc s b_rot` to the corresponding `b_rot + k`
  have hx_mem : ∀ j : Fin s, ∃ k : Fin s, b_rot + ⟨k.val, by omega⟩ = x j := by
    intro j
    have hm : x j ∈ consecutiveArc s b_rot := by
      rw [hx_eq]
      exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
    exact mem_consecutiveArc.mp hm
  choose k hk using hx_mem
  have hk_inj : Function.Injective k := by
    intro j₁ j₂ h
    apply x.injective
    rw [← hk j₁, ← hk j₂, h]
  let κ : Equiv.Perm (Fin s) := Equiv.ofBijective k (Finite.injective_iff_bijective.mp hk_inj)
  refine ⟨(κ.trans π₀).trans σ, x, ?_, hx_path⟩
  intro j
  have h1 : b + ⟨(κ j).val, by omega⟩ ∈ consecutiveArc s (toVert s (a (π₀ (κ j)))) := hb (κ j)
  have h2 := rotFin_mem_consecutiveArc t _ _ h1
  rw [rotFin_add, hrot_a] at h2
  have h3 : rotFin s t b + ⟨(κ j).val, by omega⟩ = x j := hk j
  rw [h3] at h2
  have hVeq : V (σ (π₀ (κ j))) = consecutiveArc s (c (π₀ (κ j))) := hb₀ (σ (π₀ (κ j)))
  simpa [Equiv.trans_apply, hVeq] using h2

/-- Counterexample (`README.md#formalization-notes`) to the literal fixed-order subscript typo
`$x_{i_j} \in V_j$`
in Theorem 2 (`main.tex:125`): on $C_7$ ($s = 3$), the three consecutive $3$-arcs
`V 0 = {0, 1, 2}`, `V 1 = {4, 5, 6}`, `V 2 = {2, 3, 4}` admit no sequence `x : Fin 3 → Fin 7`
with `x j ∈ V j` and consecutive vertices adjacent in `C_7` (even without distinctness). -/
theorem theorem2_literal_counterexample :
    ∃ V : Fin 3 → Finset (Fin 7),
      (∀ i, IsConsecutiveArc 3 (V i)) ∧
      ¬ ∃ x : Fin 3 → Fin 7,
        (∀ j, x j ∈ V j) ∧
        ∀ j : Fin 2, (cycleGraph 7).Adj (x ⟨j.val, by omega⟩) (x ⟨j.val + 1, by omega⟩) := by
  let V : Fin 3 → Finset (Fin 7) := fun i =>
    match i with
    | ⟨0, _⟩ => consecutiveArc 3 0
    | ⟨1, _⟩ => consecutiveArc 3 4
    | ⟨2, _⟩ => consecutiveArc 3 2
  refine ⟨V, ?_, ?_⟩
  · intro i
    rw [isConsecutiveArc_iff]
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨x, hx, hadj⟩
    have hx0 : x 0 ∈ consecutiveArc 3 0 := hx 0
    have hx1 : x 1 ∈ consecutiveArc 3 4 := hx 1
    have hx2 : x 2 ∈ consecutiveArc 3 2 := hx 2
    have h01 : (cycleGraph 7).Adj (x 0) (x 1) := hadj 0
    have h12 : (cycleGraph 7).Adj (x 1) (x 2) := hadj 1
    rw [mem_consecutiveArc] at hx0 hx1 hx2
    obtain ⟨j0, hj0⟩ := hx0
    obtain ⟨j1, hj1⟩ := hx1
    obtain ⟨j2, hj2⟩ := hx2
    rw [← hj0, ← hj1] at h01
    rw [← hj1, ← hj2] at h12
    fin_cases j0 <;> fin_cases j1 <;> fin_cases j2 <;>
      revert h01 h12 <;> decide

/-- Theorem 1 (`main.tex:115`, rainbow-set existence form): every family of `s` independent
`s`-sets in `C_{2s+1}` admits a rainbow independent `s`-set. -/
theorem theorem1 (s : ℕ) : Theorem1Statement s :=
  (theorem1_iff_theorem2 s).mpr (theorem2 s)

/-- Theorem 1 (`main.tex:115`, parameter form): $f_{C_{2s+1}}(s, s) = s$ for all $s$. -/
theorem rainbowIndepNum_cycleGraph_odd (s : ℕ) :
    rainbowIndepNum (cycleGraph (2 * s + 1)) s s = (s : ℕ∞) :=
  rainbowIndepNum_eq_of_hasRainbowIndepProp
    (exists_isNIndepSet_cycleGraph (by omega))
    (theorem1Statement_iff.mp (theorem1 s))

/-- Theorem 1 (`main.tex:66, 115`, graph-class parameter form):
$f_{\{C_{2s+1}\}}(s, s) = s$ for every $s \in \mathbb{N}$. -/
theorem rainbowIndepClassNum_cycleGraph_odd (s : ℕ) :
    rainbowIndepClassNum
      ({⟨Fin (2 * s + 1), cycleGraph (2 * s + 1)⟩} : Set (Σ V : Type, SimpleGraph V)) s s =
      (s : ℕ∞) := by
  rw [rainbowIndepClassNum_singleton]
  exact rainbowIndepNum_cycleGraph_odd s

/-- Non-vacuity witness for Theorem 1 on $C_5$ ($s = 2$): two concrete distinct independent
$2$-sets `{0, 2}` and `{1, 3}` in `cycleGraph 5` satisfy the hypotheses of Theorem 1 and yield a
rainbow independent $2$-set. -/
theorem nonvacuity_theorem1_c5 :
    ∃ I : Fin 2 → Finset (Fin 5),
      I 0 ≠ I 1 ∧
      (∀ i, (cycleGraph 5).IsNIndepSet 2 (I i)) ∧
      ∃ R : Finset (Fin 5), IsNRainbowIndepSet (cycleGraph 5) I 2 R := by
  let I : Fin 2 → Finset (Fin 5) := fun i =>
    match i with
    | ⟨0, _⟩ => ({0, 2} : Finset (Fin 5))
    | ⟨1, _⟩ => ({1, 3} : Finset (Fin 5))
  have hI : ∀ i, (cycleGraph 5).IsNIndepSet 2 (I i) := by
    intro i
    fin_cases i
    · refine ⟨?_, by decide⟩
      intro u hu v hv huv hadj
      fin_cases u <;> fin_cases v <;>
        simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, cycleGraph_adj'] at hu hv huv hadj <;>
        revert hu hv huv hadj <;> decide
    · refine ⟨?_, by decide⟩
      intro u hu v hv huv hadj
      fin_cases u <;> fin_cases v <;>
        simp only [I, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, cycleGraph_adj'] at hu hv huv hadj <;>
        revert hu hv huv hadj <;> decide
  exact ⟨I, by decide, hI,
    (hasRainbowIndepProp_iff.mp (theorem1Statement_iff.mp (theorem1 2))) I hI⟩

/-- Non-vacuity witness for Claim 1 on $s = 2$: concrete strictly monotone sequence `a = (1, 3)`
and avoiding shift `k = 1` jointly satisfy all hypotheses of Claim 1. -/
theorem nonvacuity_claim1_s2 :
    ∃ (a : Fin 2 → ℤ) (k : ℤ),
      Monotone a ∧ 0 ≤ k ∧ k ≤ 4 ∧
      (∀ l : Fin 2, ¬ ((5 : ℤ) ∣ k - (a l - 1 - (l.val + 1 : ℤ)))) ∧
      (∀ l : Fin 2, ¬ ((5 : ℤ) ∣ k - (a l + 2 - (l.val + 1 : ℤ)))) := by
  let a : Fin 2 → ℤ := fun i =>
    match i with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 3
  refine ⟨a, 1, ?_, by omega, by omega, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
  · intro l
    fin_cases l <;> decide
  · intro l
    fin_cases l <;> decide

end

end Papers.arxiv_2103_05202
