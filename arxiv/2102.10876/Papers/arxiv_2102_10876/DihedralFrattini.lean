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

public import Papers.arxiv_2102_10876.Dihedral
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.IndexNormal

/-!
# Involution Classes, Maximal Subgroups, and Relative Frattini Subgroups of Dihedral Groups

Formalization of the dihedral Frattini and relative Frattini subgroup analysis from
Behnam Khosravi and Cheryl E. Praeger, *Normal edge-transitive Cayley graphs and Frattini-like
subgroups* (`arXiv:2102.10876v1`), under standard Lean axioms:

1. **Conjugacy classes of involutions**: For $n \ge 3$, when $n$ is odd the $n$ involutions in
   `DihedralGroup n` form a single conjugacy class; when $n$ is even the $n$ non-central
   involutions partition into two conjugacy classes of size $n / 2$ represented by
   `DihedralGroup.sr 0` ($b$) and `DihedralGroup.sr 1` ($ba$), interchanged by `dihedralPhi n`.
2. **Maximal subgroups and classical Frattini subgroup**: Classification of coatoms of
   `Subgroup (DihedralGroup n)` ($n \ge 3$) into `TauCeti.dihedralRotations n` ($\langle a \rangle$)
   and `dihedralConjMaxSubgroup n p i` ($\langle a^p, ba^i \rangle = \varphi^i(M_p)$ for prime
   $p \mid n$ and $0 \le i < p$, specializing at $i = 0$ to $M_p = \langle a^p, b \rangle$ and at
   $(p, i) = (2, 1)$ to $M_2' = \langle a^2, ba \rangle$), yielding
   `frattini (DihedralGroup n) = dihedralRotPowSubgroup n (∏ p ∈ n.primeFactors, p)` and
   `frattini (DihedralGroup n) = ⊥ ↔ Squarefree n`.
3. **Relative Frattini subgroups for $C_1 = \{a, a^{-1}, b\}$ and $C_2 = \{b, ba\}$**: Automorphism
   setwise stabilizers $\mathrm{Aut}(D_{2n}; C_1) = \langle \tau_{n-1} \rangle \simeq Z_2$ and
   $\mathrm{Aut}(D_{2n}; C_2) = \langle \tau_{n-1}\varphi \rangle \simeq Z_2$, maximal invariant
   normal proper subgroups $\mathcal{A}_{\max}(D_{2n}; C_i)$, and exact determination of
   $\Phi(D_{2n}; C_i)$ across odd $n$, general even $n$, and $n = 2^e \ge 4$.

## Source correspondence

Corresponds to `main.tex` (Example 2.3, ``,
lines 294–330).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_10876

/-! ### 1. Conjugacy Classes of Involutions in `DihedralGroup n` -/

section InvolutionClasses

private lemma two_mul_zmod_eq_zero_of_odd {n : ℕ} (hn : Odd n) (i : ZMod n) :
    (2 : ZMod n) * i = 0 ↔ i = 0 := by
  refine ⟨fun h2 ↦ ?_, fun h0 ↦ by rw [h0, mul_zero]⟩
  obtain ⟨m, rfl⟩ := hn
  have hcast : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
  push_cast at hcast
  linear_combination i * hcast - (m : ZMod (2 * m + 1)) * h2

/-- For odd $n$, the involutions of `DihedralGroup n` are precisely the $n$ reflections. -/
theorem dihedral_involution_set_eq_of_odd {n : ℕ} (hn : Odd n) :
    {g : DihedralGroup n | g ≠ 1 ∧ g ^ 2 = 1} = dihedralAllReflections n := by
  ext g; simp only [Set.mem_ofPred_eq, mem_dihedralAllReflections_iff, sq]
  rcases g with i | i
  · simp only [DihedralGroup.r_mul_r, DihedralGroup.one_def, ne_eq, DihedralGroup.r.injEq,
      reduceCtorEq, exists_false, iff_false, not_and]
    intro hi h2; exact absurd ((two_mul_zmod_eq_zero_of_odd hn i).mp (by linear_combination h2)) hi
  · refine ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ ⟨?_, by simp⟩⟩
    intro h; cases h

/-- For odd $n$, all reflections in `DihedralGroup n` form a single conjugacy class. -/
theorem isConj_sr_of_odd {n : ℕ} (hn : Odd n) (i j : ZMod n) :
    IsConj (DihedralGroup.sr i : DihedralGroup n) (DihedralGroup.sr j) := by
  obtain ⟨m, rfl⟩ := hn
  rw [isConj_iff]
  let k : ZMod (2 * m + 1) := ((m + 1 : ℕ) : ZMod (2 * m + 1)) * (i - j)
  refine ⟨DihedralGroup.r k, ?_⟩
  rw [DihedralGroup.r_mul_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq]
  have hcast : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
  push_cast at hcast
  have h2k : (2 : ZMod (2 * m + 1)) * k = i - j := by
    dsimp only [k]; push_cast; linear_combination (i - j) * hcast
  linear_combination -h2k

/-- For even $n \ge 3$, the center of `DihedralGroup n` consists of $1$ and $a^{n/2}$. -/
theorem mem_center_dihedralGroup_iff_of_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n)
    {g : DihedralGroup n} :
    g ∈ Subgroup.center (DihedralGroup n) ↔
      g = 1 ∨ g = DihedralGroup.r ((n / 2 : ℕ) : ZMod n) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, rfl⟩ := heven
  have hhalf : (m + m) / 2 = m := by omega
  rw [Subgroup.mem_center_iff]; refine ⟨fun hcent ↦ ?_, fun hor a ↦ ?_⟩
  · rcases g with i | i
    · have hcomm := hcent (DihedralGroup.sr 0)
      simp only [DihedralGroup.sr_mul_r, DihedralGroup.r_mul_sr, zero_add, zero_sub,
        DihedralGroup.sr.injEq] at hcomm
      have h2z : ((2 * i.val : ℕ) : ZMod (m + m)) = 0 := by
        push_cast; rw [ZMod.natCast_zmod_val]; linear_combination hcomm
      obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (2 * i.val) (m + m)).mp h2z
      have hlt := ZMod.val_lt i
      have hq_lt : q < 2 := by nlinarith
      rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
      · left; rw [DihedralGroup.one_def, DihedralGroup.r.injEq, ← ZMod.natCast_zmod_val i,
          show i.val = 0 by omega, Nat.cast_zero]
      · right; rw [DihedralGroup.r.injEq, ← ZMod.natCast_zmod_val i, hhalf,
          show i.val = m by omega]
    · exfalso; have hcomm := hcent (DihedralGroup.r 1)
      simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq] at hcomm
      have h2 : (2 : ZMod (m + m)) = 0 := by linear_combination -hcomm
      have := Nat.le_of_dvd (by omega)
        ((ZMod.natCast_eq_zero_iff 2 (m + m)).mp (by exact_mod_cast h2))
      omega
  · rcases hor with rfl | rfl
    · simp
    · rcases a with j | j
      · simp [add_comm]
      · simp only [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq, hhalf]
        have hcast : ((m + m : ℕ) : ZMod (m + m)) = 0 := ZMod.natCast_self _
        push_cast at hcast; linear_combination hcast

/-- For even $n \ge 3$, the non-central involutions of `DihedralGroup n` are precisely the $n$
reflections. -/
theorem dihedral_noncentral_involution_set_eq_of_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    {g : DihedralGroup n | g ≠ 1 ∧ g ^ 2 = 1 ∧ g ∉ Subgroup.center (DihedralGroup n)} =
      dihedralAllReflections n := by
  have : NeZero n := ⟨by omega⟩
  ext g; simp only [Set.mem_ofPred_eq, mem_dihedralAllReflections_iff, sq,
    mem_center_dihedralGroup_iff_of_even hn heven, not_or]
  rcases g with i | i
  · simp only [DihedralGroup.r_mul_r, DihedralGroup.one_def, ne_eq, DihedralGroup.r.injEq,
      reduceCtorEq, exists_false, iff_false, not_and]
    intro hi h2 _ hnem
    obtain ⟨m, rfl⟩ := heven
    have h2z : ((2 * i.val : ℕ) : ZMod (m + m)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; linear_combination h2
    obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff (2 * i.val) (m + m)).mp h2z
    have hlt := ZMod.val_lt i
    have hq_lt : q < 2 := by nlinarith
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · exact hi (by rw [← ZMod.natCast_zmod_val i, show i.val = 0 by omega, Nat.cast_zero])
    · exact hnem (by
        rw [← ZMod.natCast_zmod_val i, show (m + m) / 2 = m by omega, show i.val = m by omega])
  · refine ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ ⟨?_, by simp, ?_, ?_⟩⟩
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h

/-- Reflections `sr i` with `Even i.val` (forming the conjugacy class of $b$ for even $n$). -/
def dihedralEvenRefls (n : ℕ) : Set (DihedralGroup n) :=
  {g | ∃ i : ZMod n, Even i.val ∧ DihedralGroup.sr i = g}

/-- Reflections `sr i` with `Odd i.val` (forming the conjugacy class of $ba$ for even $n$). -/
def dihedralOddRefls (n : ℕ) : Set (DihedralGroup n) :=
  {g | ∃ i : ZMod n, Odd i.val ∧ DihedralGroup.sr i = g}

theorem dihedralAllReflections_eq_union_even_odd (n : ℕ) :
    dihedralAllReflections n = dihedralEvenRefls n ∪ dihedralOddRefls n := by
  ext g; simp only [mem_dihedralAllReflections_iff, Set.mem_union, dihedralEvenRefls,
    dihedralOddRefls, Set.mem_ofPred_eq]
  exact ⟨fun ⟨i, hi⟩ ↦ (Nat.even_or_odd i.val).imp (fun h ↦ ⟨i, h, hi⟩) (fun h ↦ ⟨i, h, hi⟩),
    fun h ↦ h.elim (fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩) (fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩)⟩

theorem disjoint_dihedralEvenRefls_dihedralOddRefls (n : ℕ) :
    Disjoint (dihedralEvenRefls n) (dihedralOddRefls n) := by
  rw [Set.disjoint_left]; rintro _ ⟨i, hi, rfl⟩ ⟨j, hj, hEq⟩
  obtain rfl := DihedralGroup.sr.inj hEq; exact (Nat.not_odd_iff_even.mpr hi) hj

private lemma zmod_add_two_mul_val_even_iff {n : ℕ} [NeZero n] (heven : Even n) (i k : ZMod n) :
    Even (i + 2 * k).val ↔ Even i.val := by
  have hmod : (i + 2 * k).val = (i.val + 2 * k.val) % n := by
    rw [ZMod.val_add, ZMod.val_mul]
    by_cases hn2 : 2 < n
    · have h2 : (2 : ZMod n).val = 2 := by
        rw [show (2 : ZMod n) = ((2 : ℕ) : ZMod n) from rfl, ZMod.val_natCast,
          Nat.mod_eq_of_lt hn2]
      rw [h2, Nat.add_mod_mod]
    · obtain ⟨m, rfl⟩ := heven
      have hm0 : m + m ≠ 0 := NeZero.ne _
      obtain rfl : m = 1 := by omega
      fin_cases i <;> fin_cases k <;> decide
  have h2dvd : 2 ∣ n := heven.two_dvd
  rw [hmod, Nat.even_iff, Nat.even_iff]
  have hmod2 : (i.val + 2 * k.val) % n % 2 = (i.val + 2 * k.val) % 2 :=
    Nat.mod_mod_of_dvd _ h2dvd
  rw [hmod2]; omega

private lemma zmod_two_mul_sub_val_even_iff {n : ℕ} [NeZero n] (heven : Even n) (i k : ZMod n) :
    Even (2 * k - i).val ↔ Even i.val := by
  have heq : 2 * k - i = (-i) + 2 * k := by ring
  rw [heq, zmod_add_two_mul_val_even_iff heven]
  have h0 : (i + -i).val = 0 := by simp
  rw [ZMod.val_add] at h0
  obtain ⟨q, hq⟩ := dvd_trans heven.two_dvd (Nat.dvd_of_mod_eq_zero h0)
  rw [Nat.even_iff, Nat.even_iff]; omega

/-- For even $n \ge 3$, two reflections $\mathrm{sr}(i), \mathrm{sr}(j)$ are conjugate in
`DihedralGroup n` if and only if $i.\mathrm{val}$ and $j.\mathrm{val}$ have the same parity. -/
theorem isConj_sr_iff_even_of_even {n : ℕ} (hn : 3 ≤ n) (heven : Even n) (i j : ZMod n) :
    IsConj (DihedralGroup.sr i : DihedralGroup n) (DihedralGroup.sr j) ↔
      (Even i.val ↔ Even j.val) := by
  have : NeZero n := ⟨by omega⟩
  rw [isConj_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hpar ↦ ?_⟩
  · rcases g with k | k
    · simp only [DihedralGroup.r_mul_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r,
        DihedralGroup.sr.injEq] at hg
      rw [← hg, show i - k + -k = i + 2 * (-k) by ring]
      exact (zmod_add_two_mul_val_even_iff heven i (-k)).symm
    · simp only [DihedralGroup.sr_mul_sr, DihedralGroup.inv_sr, DihedralGroup.r_mul_sr,
        DihedralGroup.sr.injEq] at hg
      rw [← hg, show k - (i - k) = 2 * k - i by ring]
      exact (zmod_two_mul_sub_val_even_iff heven i k).symm
  · obtain ⟨m, rfl⟩ := heven
    have hdiff_even : Even ((i.val : ℤ) - (j.val : ℤ)) := by
      rcases Nat.even_or_odd i.val with hi | hi
      · have hj : Even j.val := hpar.mp hi; obtain ⟨a, ha⟩ := hi; obtain ⟨b, hb⟩ := hj
        exact ⟨(a : ℤ) - b, by omega⟩
      · have hj : Odd j.val := Nat.not_even_iff_odd.mp (mt hpar.mpr (Nat.not_even_iff_odd.mpr hi))
        obtain ⟨a, ha⟩ := hi; obtain ⟨b, hb⟩ := hj; exact ⟨(a : ℤ) - b, by omega⟩
    obtain ⟨t, ht⟩ := hdiff_even
    refine ⟨DihedralGroup.r (t : ZMod (m + m)), ?_⟩
    rw [DihedralGroup.r_mul_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq]
    have hcast : ((i.val : ℤ) : ZMod (m + m)) - ((j.val : ℤ) : ZMod (m + m)) =
        ((t + t : ℤ) : ZMod (m + m)) := by
      rw [← Int.cast_sub]; exact congrArg (Int.cast : ℤ → ZMod (m + m)) ht
    push_cast at hcast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
    linear_combination hcast

/-- For even $n \ge 3$, `dihedralEvenRefls n` is the conjugacy class of `sr 0` ($b$) and
`dihedralOddRefls n` is the conjugacy class of `sr 1` ($ba$), each of cardinality $n / 2$, and
`dihedralPhi n` interchanges them. -/
theorem even_dihedral_involution_classes_and_phi {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    dihedralEvenRefls n = {g : DihedralGroup n | IsConj (DihedralGroup.sr 0) g} ∧
      dihedralOddRefls n = {g : DihedralGroup n | IsConj (DihedralGroup.sr 1) g} ∧
      Nat.card ↥(dihedralEvenRefls n) = n / 2 ∧
      Nat.card ↥(dihedralOddRefls n) = n / 2 ∧
      (dihedralPhi n) '' dihedralEvenRefls n = dihedralOddRefls n ∧
      (dihedralPhi n) '' dihedralOddRefls n = dihedralEvenRefls n := by
  have : NeZero n := ⟨by omega⟩
  have h1val : (1 : ZMod n).val = 1 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact ZMod.val_one n
  have h0_eq : dihedralEvenRefls n = {g : DihedralGroup n | IsConj (DihedralGroup.sr 0) g} := by
    ext g; simp only [dihedralEvenRefls, Set.mem_ofPred_eq]
    rcases g with i | i
    · simp only [reduceCtorEq, and_false, exists_false, false_iff, isConj_iff]
      rintro ⟨x, hx⟩; rcases x with k | k <;> simp at hx
    · simp only [DihedralGroup.sr.injEq, exists_eq_right, isConj_sr_iff_even_of_even hn heven,
        ZMod.val_zero, Even.zero, true_iff]
  have h1_eq : dihedralOddRefls n = {g : DihedralGroup n | IsConj (DihedralGroup.sr 1) g} := by
    ext g; simp only [dihedralOddRefls, Set.mem_ofPred_eq]
    rcases g with i | i
    · simp only [reduceCtorEq, and_false, exists_false, false_iff, isConj_iff]
      rintro ⟨x, hx⟩; rcases x with k | k <;> simp at hx
    · simp only [DihedralGroup.sr.injEq, exists_eq_right, isConj_sr_iff_even_of_even hn heven,
        h1val, Nat.not_even_one, false_iff, Nat.not_even_iff_odd]
  have hphi_even : (dihedralPhi n) '' dihedralEvenRefls n = dihedralOddRefls n := by
    ext g; simp only [Set.mem_image, dihedralEvenRefls, dihedralOddRefls, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      refine ⟨i + 1, ?_, (dihedralPhi_sr n i).symm⟩
      have hstep : Even (i + 2 * (1 : ZMod n)).val ↔ Even i.val :=
        zmod_add_two_mul_val_even_iff heven i 1
      by_cases hip : Even (i + 1).val
      · exfalso
        have h1 : (i + 1 + 1).val = ((i + 1).val + 1) % n := by rw [ZMod.val_add, h1val]
        have hev2 : Even (i + 1 + 1).val := by
          have : i + 1 + 1 = i + 2 * 1 := by ring
          rw [this]; exact hstep.mpr hi
        rw [h1, Nat.even_iff] at hev2; rw [Nat.even_iff] at hip
        obtain ⟨m, rfl⟩ := heven; have hlt := ZMod.val_lt (i + 1)
        rcases lt_or_eq_of_le (show (i + 1).val + 1 ≤ m + m by omega) with hlt' | heq'
        · rw [Nat.mod_eq_of_lt hlt'] at hev2; omega
        · omega
      · exact Nat.not_even_iff_odd.mp hip
    · rintro ⟨i, hi, rfl⟩
      refine ⟨DihedralGroup.sr (i - 1), ⟨i - 1, ?_, rfl⟩, by simp [dihedralPhi_sr]⟩
      by_contra hnot
      have hodd := Nat.not_even_iff_odd.mp hnot
      have h2 : ((i - 1) + 1).val = ((i - 1).val + 1) % n := by rw [ZMod.val_add, h1val]
      rw [sub_add_cancel] at h2
      rw [h2, Nat.odd_iff] at hi; rw [Nat.odd_iff] at hodd
      obtain ⟨m, rfl⟩ := heven; have hlt := ZMod.val_lt (i - 1)
      rcases lt_or_eq_of_le (show (i - 1).val + 1 ≤ m + m by omega) with hlt' | heq'
      · rw [Nat.mod_eq_of_lt hlt'] at hi; omega
      · rw [heq', Nat.mod_self] at hi; omega
  have hphi_odd : (dihedralPhi n) '' dihedralOddRefls n = dihedralEvenRefls n := by
    rw [← hphi_even]; ext g; simp only [Set.mem_image]
    refine ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ?_, fun hg ↦ ?_⟩
    · have h2 : (dihedralPhi n * dihedralPhi n) x = g := hy
      rw [← sq, dihedralPhi_pow] at h2
      obtain ⟨i, hi, rfl⟩ := (hx : ∃ i, Even i.val ∧ DihedralGroup.sr i = x)
      refine ⟨i + 2, ?_, by simpa [dihedralAffAut_sr] using h2⟩
      have : i + 2 = i + 2 * 1 := by ring
      rw [this]; exact (zmod_add_two_mul_val_even_iff heven i 1).mpr hi
    · obtain ⟨i, hi, rfl⟩ := hg
      have hsub_ev : Even (i - 2).val := by
        have hstep := zmod_add_two_mul_val_even_iff heven (i - 2) 1
        have hsub2 : (i - 2) + 2 * 1 = i := by ring
        rw [hsub2] at hstep; exact hstep.mp hi
      refine ⟨DihedralGroup.sr (i - 1),
        ⟨DihedralGroup.sr (i - 2), ⟨i - 2, hsub_ev, rfl⟩,
          by simp only [dihedralPhi_sr, DihedralGroup.sr.injEq]; ring⟩,
        by simp [dihedralPhi_sr]⟩
  have hcard_eq : Nat.card ↥(dihedralEvenRefls n) = Nat.card ↥(dihedralOddRefls n) := by
    rw [← hphi_even]
    exact Nat.card_congr
      (Equiv.Set.image (dihedralPhi n) (dihedralEvenRefls n) (dihedralPhi n).injective)
  have hsum : Nat.card ↥(dihedralEvenRefls n) + Nat.card ↥(dihedralOddRefls n) = n := by
    have hunion := Set.ncard_union_eq (disjoint_dihedralEvenRefls_dihedralOddRefls n)
      (Set.toFinite _) (Set.toFinite _)
    rw [← dihedralAllReflections_eq_union_even_odd, ← Nat.card_coe_set_eq,
      natCard_dihedralAllReflections] at hunion
    simpa [Nat.card_coe_set_eq] using hunion.symm
  exact ⟨h0_eq, h1_eq, by omega, by omega, hphi_even, hphi_odd⟩

end InvolutionClasses

/-! ### 2. Maximal Subgroups (`IsCoatom`) and Classical Frattini Subgroup $\Phi(D_{2n})$ -/

section MaximalSubgroupsAndFrattini

/-- The shifted dihedral subgroup $\langle a^p, ba^i \rangle = \varphi^i(M_p) \le D_{2n}$. -/
def dihedralConjMaxSubgroup (n p i : ℕ) : Subgroup (DihedralGroup n) :=
  Subgroup.closure {DihedralGroup.r (p : ZMod n), DihedralGroup.sr (i : ZMod n)}

theorem dihedralConjMaxSubgroup_def (n p i : ℕ) :
    dihedralConjMaxSubgroup n p i =
      Subgroup.closure {DihedralGroup.r (p : ZMod n), DihedralGroup.sr (i : ZMod n)} := (rfl)

/-- The dihedral subgroup $M_p = \langle a^p, b \rangle \le D_{2n}$. -/
def dihedralMaxSubgroup (n p : ℕ) : Subgroup (DihedralGroup n) :=
  dihedralConjMaxSubgroup n p 0

theorem dihedralMaxSubgroup_def (n p : ℕ) :
    dihedralMaxSubgroup n p =
      Subgroup.closure {DihedralGroup.r (p : ZMod n), DihedralGroup.sr 0} := by
  simp [dihedralMaxSubgroup, dihedralConjMaxSubgroup]

/-- For even $n$, the second index-$2$ dihedral subgroup
$M_2' = \langle a^2, ba \rangle \le D_{2n}$. -/
def dihedralEvenAltMaxSubgroup (n : ℕ) : Subgroup (DihedralGroup n) :=
  dihedralConjMaxSubgroup n 2 1

theorem dihedralEvenAltMaxSubgroup_def (n : ℕ) :
    dihedralEvenAltMaxSubgroup n = Subgroup.closure {DihedralGroup.r 2, DihedralGroup.sr 1} := by
  simp [dihedralEvenAltMaxSubgroup, dihedralConjMaxSubgroup]

private def dihedralShiftedCosetSubgroup (n r i : ℕ) : Subgroup (DihedralGroup n) where
  carrier := {g | ∃ m : ℤ, g = DihedralGroup.r (m • (r : ZMod n)) ∨
    g = DihedralGroup.sr ((i : ZMod n) + m • (r : ZMod n))}
  one_mem' := ⟨0, Or.inl (by simp)⟩
  mul_mem' := by
    rintro _ _ ⟨m₁, rfl | rfl⟩ ⟨m₂, rfl | rfl⟩
    · exact ⟨m₁ + m₂, Or.inl (by rw [DihedralGroup.r_mul_r, add_smul])⟩
    · exact ⟨m₂ - m₁, Or.inr (by rw [DihedralGroup.r_mul_sr]; congr 1; rw [sub_smul]; ring)⟩
    · exact ⟨m₁ + m₂, Or.inr (by rw [DihedralGroup.sr_mul_r, add_assoc, add_smul])⟩
    · exact ⟨m₂ - m₁, Or.inl (by rw [DihedralGroup.sr_mul_sr]; congr 1; rw [sub_smul]; ring)⟩
  inv_mem' := by
    rintro _ ⟨m, rfl | rfl⟩
    · exact ⟨-m, Or.inl (by rw [DihedralGroup.inv_r, neg_smul])⟩
    · exact ⟨m, Or.inr (DihedralGroup.inv_sr _)⟩

private lemma eq_dihedralShiftedCosetSubgroup {n r i : ℕ} :
    dihedralConjMaxSubgroup n r i = dihedralShiftedCosetSubgroup n r i := by
  rw [dihedralConjMaxSubgroup_def]
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) (fun g hg ↦ ?_)
  · rintro _ (rfl | rfl)
    · exact ⟨1, Or.inl (by simp)⟩
    · exact ⟨0, Or.inr (by simp)⟩
  · have hr_mem : DihedralGroup.r (r : ZMod n) ∈
        Subgroup.closure ({DihedralGroup.r (r : ZMod n), DihedralGroup.sr (i : ZMod n)} :
          Set (DihedralGroup n)) := Subgroup.subset_closure (Or.inl rfl)
    have hsr_mem : DihedralGroup.sr (i : ZMod n) ∈
        Subgroup.closure ({DihedralGroup.r (r : ZMod n), DihedralGroup.sr (i : ZMod n)} :
          Set (DihedralGroup n)) := Subgroup.subset_closure (Or.inr rfl)
    obtain ⟨m, rfl | rfl⟩ := hg
    · rw [show DihedralGroup.r (m • (r : ZMod n)) = DihedralGroup.r (r : ZMod n) ^ m by
        rw [DihedralGroup.r_zpow, zsmul_eq_mul, mul_comm]]
      exact Subgroup.zpow_mem _ hr_mem m
    · rw [← DihedralGroup.sr_mul_r,
        show DihedralGroup.r (m • (r : ZMod n)) = DihedralGroup.r (r : ZMod n) ^ m by
          rw [DihedralGroup.r_zpow, zsmul_eq_mul, mul_comm]]
      exact Subgroup.mul_mem _ hsr_mem (Subgroup.zpow_mem _ hr_mem m)

theorem mem_dihedralConjMaxSubgroup_iff {n p i : ℕ} {g : DihedralGroup n} :
    g ∈ dihedralConjMaxSubgroup n p i ↔
      ∃ m : ℤ, g = DihedralGroup.r (m • (p : ZMod n)) ∨
        g = DihedralGroup.sr ((i : ZMod n) + m • (p : ZMod n)) := by
  rw [eq_dihedralShiftedCosetSubgroup]; rfl

theorem mem_dihedralMaxSubgroup_iff {n p : ℕ} {g : DihedralGroup n} :
    g ∈ dihedralMaxSubgroup n p ↔
      ∃ m : ℤ, g = DihedralGroup.r (m • (p : ZMod n)) ∨
        g = DihedralGroup.sr (m • (p : ZMod n)) := by
  simp [dihedralMaxSubgroup, mem_dihedralConjMaxSubgroup_iff]

theorem mem_dihedralEvenAltMaxSubgroup_iff {n : ℕ} {g : DihedralGroup n} :
    g ∈ dihedralEvenAltMaxSubgroup n ↔
      ∃ m : ℤ, g = DihedralGroup.r (m • (2 : ZMod n)) ∨
        g = DihedralGroup.sr (1 + m • (2 : ZMod n)) := by
  simp [dihedralEvenAltMaxSubgroup, mem_dihedralConjMaxSubgroup_iff]

/-- $\varphi^i(M_p) = \langle a^p, ba^i \rangle$. -/
theorem map_dihedralPhi_pow_dihedralMaxSubgroup (n p i : ℕ) :
    (dihedralMaxSubgroup n p).map (dihedralPhi n ^ i).toMonoidHom =
      dihedralConjMaxSubgroup n p i := by
  ext g; rw [Subgroup.mem_map, mem_dihedralConjMaxSubgroup_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, hx, rfl⟩
    obtain ⟨m, rfl | rfl⟩ := mem_dihedralMaxSubgroup_iff.mp hx
    · exact ⟨m, Or.inl (by simp [dihedralPhi_pow_r])⟩
    · refine ⟨m, Or.inr ?_⟩
      change (dihedralPhi n ^ i) (DihedralGroup.sr (m • (p : ZMod n))) = _
      rw [dihedralPhi_pow_sr, DihedralGroup.sr.injEq]; ring
  · rintro ⟨m, rfl | rfl⟩
    · exact ⟨DihedralGroup.r (m • (p : ZMod n)),
        mem_dihedralMaxSubgroup_iff.mpr ⟨m, Or.inl rfl⟩, by simp [dihedralPhi_pow_r]⟩
    · refine ⟨DihedralGroup.sr (m • (p : ZMod n)),
        mem_dihedralMaxSubgroup_iff.mpr ⟨m, Or.inr rfl⟩, ?_⟩
      change (dihedralPhi n ^ i) (DihedralGroup.sr (m • (p : ZMod n))) = _
      rw [dihedralPhi_pow_sr, DihedralGroup.sr.injEq]; ring

private lemma zmod_intCast_eq_iff_dvd' {n : ℕ} (a b : ℤ) :
    (a : ZMod n) = (b : ZMod n) ↔ (n : ℤ) ∣ a - b :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub a b n).trans dvd_sub_comm

/-- For $p \mid n$ ($p \ge 1$), $M_p \simeq^* \mathrm{DihedralGroup}(n / p)$. -/
noncomputable def dihedralMaxSubgroupMulEquiv {n p : ℕ} (hp1 : 1 ≤ p) (hpn : p ∣ n) :
    dihedralMaxSubgroup n p ≃* DihedralGroup (n / p) := by
  have hdvd_cast : ∀ m : ℤ, ((n / p : ℕ) : ℤ) ∣ m → (n : ℤ) ∣ m * (p : ℤ) := by
    rintro m ⟨q, rfl⟩; obtain ⟨k, rfl⟩ := hpn
    rw [Nat.mul_div_cancel_left _ (by omega)]; exact ⟨q, by push_cast; ring⟩
  have hcast_z : ∀ x : ZMod (n / p), ((ZMod.cast x : ℤ) : ZMod (n / p)) = x := fun x ↦
    ZMod.intCast_zmod_cast x
  let toSub : DihedralGroup (n / p) → dihedralMaxSubgroup n p
    | .r z => ⟨DihedralGroup.r ((ZMod.cast z : ℤ) • (p : ZMod n)),
        mem_dihedralMaxSubgroup_iff.mpr ⟨ZMod.cast z, Or.inl rfl⟩⟩
    | .sr z => ⟨DihedralGroup.sr ((ZMod.cast z : ℤ) • (p : ZMod n)),
        mem_dihedralMaxSubgroup_iff.mpr ⟨ZMod.cast z, Or.inr rfl⟩⟩
  have hrel : ∀ x y : ZMod (n / p),
      (ZMod.cast (x + y) : ℤ) • (p : ZMod n) =
        ((ZMod.cast x : ℤ) • (p : ZMod n)) + ((ZMod.cast y : ℤ) • (p : ZMod n)) := by
    intro x y; rw [← add_smul, zsmul_eq_mul, zsmul_eq_mul]
    have hmod_np : (((ZMod.cast (x + y) : ℤ) : ZMod (n / p))) =
        ((((ZMod.cast x : ℤ) + (ZMod.cast y : ℤ)) : ℤ) : ZMod (n / p)) := by
      rw [Int.cast_add, hcast_z, hcast_z, hcast_z]
    have hcast : ((ZMod.cast (x + y) : ℤ) * (p : ℤ) : ℤ) ≡
        (((ZMod.cast x : ℤ) + (ZMod.cast y : ℤ)) * (p : ℤ) : ℤ) [ZMOD n] := by
      rw [Int.modEq_iff_dvd, ← sub_mul]
      exact hdvd_cast _ ((zmod_intCast_eq_iff_dvd' (n := n / p) _ _).mp hmod_np.symm)
    have hcz := (ZMod.intCast_eq_intCast_iff _ _ n).mpr hcast
    simpa [Int.cast_mul, Int.cast_add] using hcz
  have hsub : ∀ x y : ZMod (n / p),
      (ZMod.cast (y - x) : ℤ) • (p : ZMod n) =
        ((ZMod.cast y : ℤ) • (p : ZMod n)) - ((ZMod.cast x : ℤ) • (p : ZMod n)) := by
    intro x y; rw [← sub_smul, zsmul_eq_mul, zsmul_eq_mul]
    have hmod_np : (((ZMod.cast (y - x) : ℤ) : ZMod (n / p))) =
        ((((ZMod.cast y : ℤ) - (ZMod.cast x : ℤ)) : ℤ) : ZMod (n / p)) := by
      rw [Int.cast_sub, hcast_z, hcast_z, hcast_z]
    have hcast : ((ZMod.cast (y - x) : ℤ) * (p : ℤ) : ℤ) ≡
        (((ZMod.cast y : ℤ) - (ZMod.cast x : ℤ)) * (p : ℤ) : ℤ) [ZMOD n] := by
      rw [Int.modEq_iff_dvd, ← sub_mul]
      exact hdvd_cast _ ((zmod_intCast_eq_iff_dvd' (n := n / p) _ _).mp hmod_np.symm)
    have hcz := (ZMod.intCast_eq_intCast_iff _ _ n).mpr hcast
    simpa [Int.cast_mul, Int.cast_sub] using hcz
  let f : DihedralGroup (n / p) →* dihedralMaxSubgroup n p :=
    { toFun := toSub
      map_one' := Subtype.ext (by
        change DihedralGroup.r ((ZMod.cast (0 : ZMod (n / p)) : ℤ) • (p : ZMod n)) = 1
        simp)
      map_mul' := by
        rintro (x | x) (y | y) <;> apply Subtype.ext
        · change DihedralGroup.r ((ZMod.cast (x + y) : ℤ) • (p : ZMod n)) =
            DihedralGroup.r ((ZMod.cast x : ℤ) • (p : ZMod n)) *
              DihedralGroup.r ((ZMod.cast y : ℤ) • (p : ZMod n))
          rw [DihedralGroup.r_mul_r, hrel]
        · change DihedralGroup.sr ((ZMod.cast (y - x) : ℤ) • (p : ZMod n)) =
            DihedralGroup.r ((ZMod.cast x : ℤ) • (p : ZMod n)) *
              DihedralGroup.sr ((ZMod.cast y : ℤ) • (p : ZMod n))
          rw [DihedralGroup.r_mul_sr, hsub]
        · change DihedralGroup.sr ((ZMod.cast (x + y) : ℤ) • (p : ZMod n)) =
            DihedralGroup.sr ((ZMod.cast x : ℤ) • (p : ZMod n)) *
              DihedralGroup.r ((ZMod.cast y : ℤ) • (p : ZMod n))
          rw [DihedralGroup.sr_mul_r, hrel]
        · change DihedralGroup.r ((ZMod.cast (y - x) : ℤ) • (p : ZMod n)) =
            DihedralGroup.sr ((ZMod.cast x : ℤ) • (p : ZMod n)) *
              DihedralGroup.sr ((ZMod.cast y : ℤ) • (p : ZMod n))
          rw [DihedralGroup.sr_mul_sr, hsub] }
  have hinj_z : ∀ x y : ZMod (n / p),
      ((ZMod.cast x : ℤ) • (p : ZMod n)) = ((ZMod.cast y : ℤ) • (p : ZMod n)) → x = y := by
    intro x y hval
    rw [zsmul_eq_mul, zsmul_eq_mul] at hval
    have hcast : (((ZMod.cast x : ℤ) * (p : ℤ) : ℤ) : ZMod n) =
        (((ZMod.cast y : ℤ) * (p : ℤ) : ℤ) : ZMod n) := by
      simpa [Int.cast_mul] using hval
    have hdvd_n := (zmod_intCast_eq_iff_dvd' _ _).mp hcast
    obtain ⟨k, hk⟩ := hpn
    have hkn : ((n / p : ℕ) : ℤ) = (k : ℤ) := by
      rw [hk, Nat.mul_div_cancel_left _ (by omega)]
    have hdvd_np : ((n / p : ℕ) : ℤ) ∣ (ZMod.cast x : ℤ) - (ZMod.cast y : ℤ) := by
      rw [hkn]
      obtain ⟨q, hq⟩ := hdvd_n
      refine ⟨q, mul_right_cancel₀ (Nat.cast_ne_zero.mpr (by omega : p ≠ 0)) ?_⟩
      have hnz : (n : ℤ) = ((p * k : ℕ) : ℤ) := congrArg (Nat.cast : ℕ → ℤ) hk
      have hq' : (ZMod.cast x : ℤ) * (p : ℤ) - (ZMod.cast y : ℤ) * (p : ℤ) =
          ((p * k : ℕ) : ℤ) * q := hq.trans (congrArg (· * q) hnz)
      push_cast at hq'; linear_combination hq'
    have h0 := (zmod_intCast_eq_iff_dvd' (n := n / p) _ _).mpr hdvd_np
    rwa [hcast_z, hcast_z] at h0
  have hcast_m : ∀ m : ℤ,
      ((ZMod.cast (m : ZMod (n / p)) : ℤ) • (p : ZMod n)) = (m • (p : ZMod n)) := by
    intro m; rw [zsmul_eq_mul, zsmul_eq_mul]
    have hmod_np : (m : ZMod (n / p)) = (((ZMod.cast (m : ZMod (n / p)) : ℤ)) : ZMod (n / p)) :=
      (hcast_z _).symm
    have hmod : ((ZMod.cast (m : ZMod (n / p)) : ℤ) * (p : ℤ) : ℤ) ≡
        (m * (p : ℤ) : ℤ) [ZMOD n] := by
      rw [Int.modEq_iff_dvd, ← sub_mul]
      exact hdvd_cast _ ((zmod_intCast_eq_iff_dvd' (n := n / p) _ _).mp hmod_np)
    have hcz := (ZMod.intCast_eq_intCast_iff _ _ n).mpr hmod
    simpa [Int.cast_mul] using hcz
  refine (MulEquiv.ofBijective f ⟨fun a b h ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩).symm
  · have hval := congrArg Subtype.val h
    rcases a with x | x <;> rcases b with y | y <;> dsimp only [f, MonoidHom.coe_mk, OneHom.coe_mk,
      toSub] at hval <;> try cases hval
    · rw [hinj_z x y (DihedralGroup.r.inj hval)]
    · rw [hinj_z x y (DihedralGroup.sr.inj hval)]
  · obtain ⟨m, rfl | rfl⟩ := mem_dihedralMaxSubgroup_iff.mp hg
    · exact ⟨DihedralGroup.r (m : ZMod (n / p)), Subtype.ext (by
        change DihedralGroup.r ((ZMod.cast (m : ZMod (n / p)) : ℤ) • (p : ZMod n)) = _
        rw [hcast_m])⟩
    · exact ⟨DihedralGroup.sr (m : ZMod (n / p)), Subtype.ext (by
        change DihedralGroup.sr ((ZMod.cast (m : ZMod (n / p)) : ℤ) • (p : ZMod n)) = _
        rw [hcast_m])⟩

/-- For $p \mid n$ ($p \ge 1$), $\langle a^p, ba^i \rangle \simeq^* \mathrm{DihedralGroup}(n / p)$.
-/
noncomputable def dihedralConjMaxSubgroupMulEquiv {n p i : ℕ} (hp1 : 1 ≤ p) (hpn : p ∣ n) :
    dihedralConjMaxSubgroup n p i ≃* DihedralGroup (n / p) :=
  ((MulEquiv.subgroupCongr (map_dihedralPhi_pow_dihedralMaxSubgroup n p i)).symm.trans
    (Subgroup.equivMapOfInjective _ (dihedralPhi n ^ i).toMonoidHom
      (dihedralPhi n ^ i).injective).symm).trans
    (dihedralMaxSubgroupMulEquiv hp1 hpn)

/-- For even $n$, $M_2' = \langle a^2, ba \rangle \simeq^* \mathrm{DihedralGroup}(n / 2)$. -/
noncomputable def dihedralEvenAltMaxSubgroupMulEquiv {n : ℕ} (heven : Even n) :
    dihedralEvenAltMaxSubgroup n ≃* DihedralGroup (n / 2) :=
  dihedralConjMaxSubgroupMulEquiv (by omega) heven.two_dvd

/-- For even $n \ge 3$, $M_2 = \langle a^2, b \rangle$ and $M_2' = \langle a^2, ba \rangle$ are
distinct index-$2$ normal subgroups of `DihedralGroup n` with $M_2 \cap M_2' = \langle a^2 \rangle$.
-/
theorem even_dihedral_index_two_subgroups {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    dihedralMaxSubgroup n 2 ≠ dihedralEvenAltMaxSubgroup n ∧
      (dihedralMaxSubgroup n 2).index = 2 ∧
      (dihedralEvenAltMaxSubgroup n).index = 2 ∧
      (dihedralMaxSubgroup n 2).Normal ∧
      (dihedralEvenAltMaxSubgroup n).Normal ∧
      dihedralMaxSubgroup n 2 ⊓ dihedralEvenAltMaxSubgroup n = dihedralRotPowSubgroup n 2 := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (n / 2) := ⟨by omega⟩
  have hsr1_not : DihedralGroup.sr (1 : ZMod n) ∉ dihedralMaxSubgroup n 2 := by
    rw [mem_dihedralMaxSubgroup_iff]; rintro ⟨m, hm | hm⟩
    · cases hm
    · have h1 := DihedralGroup.sr.inj hm
      have hcast : (((1 : ℤ) : ZMod n)) = (((m * 2 : ℤ) : ZMod n)) := by
        push_cast; rw [zsmul_eq_mul] at h1; exact h1
      have hdvd := (zmod_intCast_eq_iff_dvd' _ _).mp hcast
      have h2dvd : (2 : ℤ) ∣ 1 := by
        obtain ⟨k, rfl⟩ := heven; obtain ⟨q, hq⟩ := hdvd
        exact ⟨(k : ℤ) * q + m, by push_cast at hq; linear_combination hq⟩
      omega
  have hne : dihedralMaxSubgroup n 2 ≠ dihedralEvenAltMaxSubgroup n := fun heq ↦
    hsr1_not (heq ▸ mem_dihedralEvenAltMaxSubgroup_iff.mpr ⟨0, Or.inr (by simp)⟩)
  have hcard1 : Nat.card (dihedralMaxSubgroup n 2) = 2 * (n / 2) := by
    rw [Nat.card_congr (dihedralMaxSubgroupMulEquiv (by omega) heven.two_dvd).toEquiv,
      Nat.card_eq_fintype_card, DihedralGroup.card]
  have hcard2 : Nat.card (dihedralEvenAltMaxSubgroup n) = 2 * (n / 2) := by
    rw [Nat.card_congr (dihedralEvenAltMaxSubgroupMulEquiv heven).toEquiv,
      Nat.card_eq_fintype_card, DihedralGroup.card]
  have hcardG : Nat.card (DihedralGroup n) = 2 * n := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  have hidx1 : (dihedralMaxSubgroup n 2).index = 2 := by
    have hmul := Subgroup.card_mul_index (dihedralMaxSubgroup n 2)
    rw [hcard1, hcardG] at hmul
    obtain ⟨m, rfl⟩ := heven; rw [show (m + m) / 2 = m by omega] at hmul
    exact mul_left_cancel₀ (by omega : 2 * m ≠ 0) (by linarith)
  have hidx2 : (dihedralEvenAltMaxSubgroup n).index = 2 := by
    have hmul := Subgroup.card_mul_index (dihedralEvenAltMaxSubgroup n)
    rw [hcard2, hcardG] at hmul
    obtain ⟨m, rfl⟩ := heven; rw [show (m + m) / 2 = m by omega] at hmul
    exact mul_left_cancel₀ (by omega : 2 * m ≠ 0) (by linarith)
  have hinf : dihedralMaxSubgroup n 2 ⊓ dihedralEvenAltMaxSubgroup n =
      dihedralRotPowSubgroup n 2 := by
    ext g; simp only [Subgroup.mem_inf, mem_dihedralMaxSubgroup_iff,
      mem_dihedralEvenAltMaxSubgroup_iff, mem_dihedralRotPowSubgroup_iff]
    refine ⟨?_, fun ⟨m, hm⟩ ↦ ⟨⟨m, Or.inl hm.symm⟩, ⟨m, Or.inl (by simpa using hm.symm)⟩⟩⟩
    rintro ⟨⟨m₁, rfl | hm1⟩, ⟨m₂, hm2 | hm2⟩⟩
    · exact ⟨m₁, rfl⟩
    · cases hm2
    · rw [hm1] at hm2; cases hm2
    · exfalso; rw [hm1, DihedralGroup.sr.injEq] at hm2
      have hcast : (((1 : ℤ) : ZMod n)) = (((m₁ * 2 - m₂ * 2 : ℤ) : ZMod n)) := by
        push_cast; rw [zsmul_eq_mul, zsmul_eq_mul] at hm2; linear_combination -hm2
      have hdvd := (zmod_intCast_eq_iff_dvd' _ _).mp hcast
      have h2dvd : (2 : ℤ) ∣ 1 := by
        obtain ⟨k, rfl⟩ := heven; obtain ⟨q, hq⟩ := hdvd
        exact ⟨(k : ℤ) * q + m₁ - m₂, by push_cast at hq; linear_combination hq⟩
      omega
  exact ⟨hne, hidx1, hidx2, Subgroup.normal_of_index_eq_two hidx1,
    Subgroup.normal_of_index_eq_two hidx2, hinf⟩

private lemma exists_dvd_dihedralRotPowSubgroup {n : ℕ} (hn : 1 ≤ n)
    (H : Subgroup (DihedralGroup n)) (hH : H ≤ TauCeti.dihedralRotations n) :
    ∃ d : ℕ, 1 ≤ d ∧ d ∣ n ∧ H = dihedralRotPowSubgroup n d := by
  have : NeZero n := ⟨by omega⟩
  let e : TauCeti.dihedralRotations n ≃* Multiplicative (ZMod n) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (match x.1 with | .r i => i | .sr _ => 0)
      invFun := fun z ↦
        ⟨DihedralGroup.r (Multiplicative.toAdd z), TauCeti.r_mem_dihedralRotations _⟩
      left_inv := by
        rintro ⟨x, hx⟩; rcases x with i | i
        · rfl
        · exact (TauCeti.sr_notMem_dihedralRotations i hx).elim
      right_inv := fun _ ↦ rfl
      map_mul' := by
        rintro ⟨x, hx⟩ ⟨y, hy⟩; rcases x with i | i <;> rcases y with j | j
        · exact ofAdd_add i j
        · exact (TauCeti.sr_notMem_dihedralRotations j hy).elim
        · exact (TauCeti.sr_notMem_dihedralRotations i hx).elim
        · exact (TauCeti.sr_notMem_dihedralRotations i hx).elim }
  let K : Subgroup (Multiplicative (ZMod n)) := (H.subgroupOf (TauCeti.dihedralRotations n)).map e
  have hex : ∃ m : ℕ, 1 ≤ m ∧ Multiplicative.ofAdd (m : ZMod n) ∈ K :=
    ⟨n, hn, by rw [ZMod.natCast_self, ofAdd_zero]; exact K.one_mem⟩
  classical
  let d : ℕ := Nat.find hex
  have hd_spec := Nat.find_spec hex
  have hd_min : ∀ m : ℕ, 1 ≤ m → Multiplicative.ofAdd (m : ZMod n) ∈ K → d ≤ m :=
    fun m hm1 hm ↦ Nat.find_min' hex ⟨hm1, hm⟩
  have hmemK : ∀ k : ℤ, Multiplicative.ofAdd (k : ZMod n) ∈ K ↔ (d : ℤ) ∣ k := by
    intro k; refine ⟨fun hk ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · have hpow_d : Multiplicative.ofAdd (((d : ℤ) * (k / (d : ℤ)) : ℤ) : ZMod n) ∈ K := by
        have h1 : (Multiplicative.ofAdd (d : ZMod n)) ^ (k / (d : ℤ)) ∈ K :=
          K.zpow_mem hd_spec.2 _
        convert h1 using 1; apply Multiplicative.toAdd.injective; simp [zsmul_eq_mul, mul_comm]
      have hrem : Multiplicative.ofAdd ((k % (d : ℤ) : ℤ) : ZMod n) ∈ K := by
        have h1 := K.mul_mem (K.inv_mem hpow_d) hk
        convert h1 using 1; apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd, toAdd_mul, toAdd_inv]
        have heq_int : (k % (d : ℤ)) = -((d : ℤ) * (k / (d : ℤ))) + k := by
          have := Int.mul_ediv_add_emod k d; omega
        have hcast := congrArg (Int.cast : ℤ → ZMod n) heq_int
        simpa [Int.cast_add, Int.cast_neg, Int.cast_mul] using hcast
      have hnn : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k (by omega)
      have hlt : k % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos k (by omega)
      set m : ℕ := (k % (d : ℤ)).toNat
      have hm_cast : (m : ℤ) = k % (d : ℤ) := Int.toNat_of_nonneg hnn
      by_cases hm0 : m = 0
      · exact Int.dvd_of_emod_eq_zero (by rw [← hm_cast, hm0, Nat.cast_zero])
      · have hm_mem : Multiplicative.ofAdd (m : ZMod n) ∈ K := by
          rwa [← hm_cast, Int.cast_natCast] at hrem
        have := hd_min m (by omega) hm_mem; omega
    · have h1 : (Multiplicative.ofAdd (d : ZMod n)) ^ q ∈ K := K.zpow_mem hd_spec.2 q
      convert h1 using 1; apply Multiplicative.toAdd.injective; simp [hq, zsmul_eq_mul, mul_comm]
  have hdn : d ∣ n := Int.ofNat_dvd.mp ((hmemK n).mp (by
    rw [Int.cast_natCast, ZMod.natCast_self, ofAdd_zero]; exact K.one_mem))
  refine ⟨d, hd_spec.1, hdn, ?_⟩
  ext g; rw [mem_dihedralRotPowSubgroup_iff]; refine ⟨fun hg ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · rcases g with i | i
    · have hiK : Multiplicative.ofAdd i ∈ K :=
        Subgroup.mem_map.mpr ⟨⟨DihedralGroup.r i, hH hg⟩, hg, rfl⟩
      have hi_cast : Multiplicative.ofAdd ((i.val : ℤ) : ZMod n) ∈ K := by
        simpa [ZMod.natCast_zmod_val] using hiK
      obtain ⟨m, hm⟩ := (hmemK i.val).mp hi_cast
      refine ⟨m, ?_⟩
      rw [DihedralGroup.r.injEq, ← ZMod.natCast_zmod_val i]
      have hcast : (((m * (d : ℤ) : ℤ) : ZMod n)) = (((i.val : ℤ) : ZMod n)) :=
        congrArg (Int.cast : ℤ → ZMod n) (by linarith)
      push_cast at hcast; rwa [zsmul_eq_mul]
    · exact (TauCeti.sr_notMem_dihedralRotations i (hH hg)).elim
  · rw [← hm]
    have hmK : Multiplicative.ofAdd (m • (d : ZMod n)) ∈ K := by
      simpa [zsmul_eq_mul, mul_comm] using (hmemK ((d : ℤ) * m)).mpr ⟨m, rfl⟩
    obtain ⟨⟨x, hxR⟩, hxH, hxe⟩ := Subgroup.mem_map.mp hmK
    rcases x with i | i
    · exact (Multiplicative.ofAdd.injective hxe) ▸ hxH
    · exact (TauCeti.sr_notMem_dihedralRotations i hxR).elim

private lemma exists_dvd_subgroup_dihedralGroup {n : ℕ} (hn : 1 ≤ n)
    (K : Subgroup (DihedralGroup n)) :
    (∃ d : ℕ, 1 ≤ d ∧ d ∣ n ∧ K = dihedralRotPowSubgroup n d) ∨
      (∃ d i : ℕ, 1 ≤ d ∧ d ∣ n ∧ i < d ∧ K = dihedralConjMaxSubgroup n d i) := by
  have : NeZero n := ⟨by omega⟩
  by_cases hleR : K ≤ TauCeti.dihedralRotations n
  · exact Or.inl (exists_dvd_dihedralRotPowSubgroup hn K hleR)
  · right
    have hex_sr : ∃ i₀ : ZMod n, DihedralGroup.sr i₀ ∈ K := by
      by_contra! hno; apply hleR; intro g hg
      rcases g with i | i
      · exact TauCeti.r_mem_dihedralRotations i
      · exact (hno i hg).elim
    obtain ⟨i₀, hi₀⟩ := hex_sr
    obtain ⟨d, hd1, hdn, hd_eq⟩ := exists_dvd_dihedralRotPowSubgroup hn
      (K ⊓ TauCeti.dihedralRotations n) inf_le_right
    refine ⟨d, i₀.val % d, hd1, hdn, Nat.mod_lt _ (by omega), ?_⟩
    have hsr_mod : DihedralGroup.sr ((i₀.val % d : ℕ) : ZMod n) ∈ K := by
      have hdiv : i₀ = ((i₀.val % d : ℕ) : ZMod n) +
          ((i₀.val / d : ℕ) : ZMod n) * (d : ZMod n) := by
        have := congrArg (Nat.cast : ℕ → ZMod n) (Nat.mod_add_div' i₀.val d).symm
        simpa using this
      have hr_mem : DihedralGroup.r (((i₀.val / d : ℕ) : ZMod n) * (d : ZMod n)) ∈ K := by
        have hmem_rot : DihedralGroup.r (((i₀.val / d : ℕ) : ℤ) • (d : ZMod n)) ∈
            K ⊓ TauCeti.dihedralRotations n :=
          hd_eq.symm ▸ mem_dihedralRotPowSubgroup_iff.mpr ⟨(i₀.val / d : ℕ), rfl⟩
        have h1 := hmem_rot.1
        rw [zsmul_eq_mul, Int.cast_natCast] at h1; exact h1
      have hmul := K.mul_mem hi₀ (K.inv_mem hr_mem)
      rw [DihedralGroup.inv_r, DihedralGroup.sr_mul_r] at hmul
      convert hmul using 2; linear_combination -hdiv
    have hr_d : DihedralGroup.r (d : ZMod n) ∈ K :=
      (hd_eq.symm ▸ mem_dihedralRotPowSubgroup_iff.mpr ⟨1, by simp⟩).1
    refine le_antisymm (fun g hg ↦ ?_) ((Subgroup.closure_le _).mpr ?_)
    · rw [eq_dihedralShiftedCosetSubgroup]
      rcases g with j | j
      · have hj_mem : DihedralGroup.r j ∈ dihedralRotPowSubgroup n d := by
          rw [← hd_eq]; exact ⟨hg, TauCeti.r_mem_dihedralRotations j⟩
        obtain ⟨m, hm⟩ := mem_dihedralRotPowSubgroup_iff.mp hj_mem
        exact ⟨m, Or.inl hm.symm⟩
      · have hr_diff : DihedralGroup.r (j - ((i₀.val % d : ℕ) : ZMod n)) ∈
            dihedralRotPowSubgroup n d := by
          rw [← hd_eq]
          exact ⟨by simpa [DihedralGroup.inv_sr] using K.mul_mem (K.inv_mem hsr_mod) hg,
            TauCeti.r_mem_dihedralRotations _⟩
        obtain ⟨m, hm⟩ := mem_dihedralRotPowSubgroup_iff.mp hr_diff
        refine ⟨m, Or.inr ?_⟩
        rw [DihedralGroup.sr.injEq]; have := DihedralGroup.r.inj hm; linear_combination -this
    · rintro _ (rfl | rfl)
      exacts [hr_d, hsr_mod]

private lemma dihedralRotPowSubgroup_le_dihedralRotations (n d : ℕ) :
    dihedralRotPowSubgroup n d ≤ TauCeti.dihedralRotations n := by
  rw [dihedralRotPowSubgroup_def]; exact Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations _)

private lemma isCoatom_map_mulAut {G : Type*} [Group G] (σ : MulAut G) {K : Subgroup G}
    (hK : IsCoatom K) : IsCoatom (K.map σ.toMonoidHom) := by
  refine ⟨fun htop ↦ hK.1 (eq_top_iff.mpr fun x _ ↦ ?_), fun L hlt ↦ ?_⟩
  · obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp (htop ▸ Subgroup.mem_top (σ x))
    exact σ.injective hyx ▸ hy
  · have hle' : K ≤ L.map σ⁻¹.toMonoidHom := fun x hx ↦
      Subgroup.mem_map.mpr ⟨σ x, hlt.le (Subgroup.mem_map_of_mem _ hx), by simp⟩
    have hne' : K ≠ L.map σ⁻¹.toMonoidHom := fun heq ↦ hlt.ne (by
      ext y; rw [heq, Subgroup.mem_map]
      refine ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzy⟩ ↦ ?_, fun hy ↦ ⟨σ⁻¹ y, ⟨y, hy, rfl⟩, by simp⟩⟩
      have hEq : z = y := by simpa using hzy
      exact hEq ▸ hz)
    have htop' := hK.2 _ (lt_of_le_of_ne hle' hne')
    rw [eq_top_iff]; intro y _
    obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp (htop' ▸ Subgroup.mem_top (σ⁻¹ y))
    exact (σ⁻¹.injective (hxy.trans rfl)).symm ▸ hx

/-- Complete classification of maximal proper subgroups (`IsCoatom`) of `DihedralGroup n` for
$n \ge 3$: $K$ is maximal if and only if $K = \langle a \rangle$ or
$K = \langle a^p, ba^i \rangle = \varphi^i(M_p)$ for some prime $p \mid n$ and $0 \le i < p$. -/
theorem isCoatom_subgroup_dihedralGroup_iff {n : ℕ} (hn : 3 ≤ n)
    {K : Subgroup (DihedralGroup n)} :
    IsCoatom K ↔
      K = TauCeti.dihedralRotations n ∨
        ∃ p i : ℕ, p.Prime ∧ p ∣ n ∧ i < p ∧ K = dihedralConjMaxSubgroup n p i := by
  have : NeZero n := ⟨by omega⟩
  have hrot_coatom : IsCoatom (TauCeti.dihedralRotations n) := by
    refine ⟨fun htop ↦ TauCeti.sr_notMem_dihedralRotations 0 (htop ▸ Subgroup.mem_top _),
      fun L hlt ↦ ?_⟩
    rw [eq_top_iff]; intro g _
    obtain ⟨x, hxL, hxR⟩ := (IsConcreteLE.lt_iff_le_and_exists.mp hlt).2
    rcases x with i | i
    · exact (hxR (TauCeti.r_mem_dihedralRotations i)).elim
    · rcases g with j | j
      · have hsr : DihedralGroup.sr (i + j) ∈ L := by
          rw [← DihedralGroup.sr_mul_r]
          exact L.mul_mem hxL (hlt.le (TauCeti.r_mem_dihedralRotations j))
        simpa [DihedralGroup.inv_sr] using L.mul_mem (L.inv_mem hxL) hsr
      · have : DihedralGroup.sr i * DihedralGroup.r (j - i) = DihedralGroup.sr j := by
          rw [DihedralGroup.sr_mul_r]; ring_nf
        exact this ▸ L.mul_mem hxL (hlt.le (TauCeti.r_mem_dihedralRotations (j - i)))
  have hmp_coatom : ∀ p : ℕ, p.Prime → p ∣ n → IsCoatom (dihedralMaxSubgroup n p) := by
    intro p hp hpn
    refine ⟨fun htop ↦ ?_, fun L hlt ↦ ?_⟩
    · obtain ⟨m, hm | hm⟩ :=
        mem_dihedralMaxSubgroup_iff.mp (htop ▸ Subgroup.mem_top (DihedralGroup.r 1))
      · have h1 := DihedralGroup.r.inj hm
        have hcast : (((m * (p : ℤ) : ℤ) : ZMod n)) = (((1 : ℤ) : ZMod n)) := by
          push_cast; rw [zsmul_eq_mul] at h1; exact h1.symm
        have hdvd := dvd_trans (Int.ofNat_dvd.mpr hpn) ((zmod_intCast_eq_iff_dvd' _ _).mp hcast)
        exact hp.ne_one (Nat.dvd_one.mp (Int.ofNat_dvd.mp
          (by have : ((1 : ℕ) : ℤ) = (p : ℤ) * m - (m * (p : ℤ) - 1) := by norm_num; ring
              rw [this]; exact dvd_sub (dvd_mul_right _ _) hdvd)))
      · cases hm
    · obtain ⟨d, hd1, hdn, hd_eq⟩ | ⟨d, i, hd1, hdn, hid, hd_eq⟩ :=
        exists_dvd_subgroup_dihedralGroup (by omega) L
      · exfalso; have hsr0 : DihedralGroup.sr 0 ∈ L :=
          hlt.le (mem_dihedralMaxSubgroup_iff.mpr ⟨0, Or.inr (by simp)⟩)
        rw [hd_eq, mem_dihedralRotPowSubgroup_iff] at hsr0; obtain ⟨_, h⟩ := hsr0; cases h
      · have hrd : DihedralGroup.r (p : ZMod n) ∈ L :=
          hlt.le (mem_dihedralMaxSubgroup_iff.mpr ⟨1, Or.inl (by simp)⟩)
        rw [hd_eq, mem_dihedralConjMaxSubgroup_iff] at hrd
        obtain ⟨m, hm | hm⟩ := hrd
        · have h1 := DihedralGroup.r.inj hm
          have hcast : (((p : ℤ) : ZMod n)) = (((m * (d : ℤ) : ℤ) : ZMod n)) := by
            push_cast; rw [zsmul_eq_mul] at h1; exact h1
          have hdvd_n := (zmod_intCast_eq_iff_dvd' _ _).mp hcast
          have hdp : d ∣ p := Int.ofNat_dvd.mp (by
            have hsub := dvd_trans (Int.ofNat_dvd.mpr hdn) hdvd_n
            have : (p : ℤ) = ((p : ℤ) - m * (d : ℤ)) + (d : ℤ) * m := by ring
            rw [this]; exact dvd_add hsub (dvd_mul_right _ _))
          rcases hp.eq_one_or_self_of_dvd d hdp with rfl | hd_eq_p
          · obtain rfl : i = 0 := by omega
            rw [eq_top_iff]; intro g _; rw [hd_eq, mem_dihedralConjMaxSubgroup_iff]
            rcases g with z | z
            · exact ⟨(z.val : ℤ), Or.inl (by simp)⟩
            · exact ⟨(z.val : ℤ), Or.inr (by simp)⟩
          · subst hd_eq_p; exfalso
            have hsr0 : DihedralGroup.sr 0 ∈ L :=
              hlt.le (mem_dihedralMaxSubgroup_iff.mpr ⟨0, Or.inr (by simp)⟩)
            rw [hd_eq, mem_dihedralConjMaxSubgroup_iff] at hsr0
            obtain ⟨m', hm' | hm'⟩ := hsr0
            · cases hm'
            · have hi0 : i = 0 := by
                have h1 := DihedralGroup.sr.inj hm'
                have hcast' : (((i : ℤ) + m' * (d : ℤ) : ℤ) : ZMod n) = (((0 : ℤ) : ZMod n)) := by
                  push_cast; rw [zsmul_eq_mul] at h1; exact h1.symm
                have hdvd' :=
                  dvd_trans (Int.ofNat_dvd.mpr hpn) ((zmod_intCast_eq_iff_dvd' _ _).mp hcast')
                have hp_dvd_i : d ∣ i := Int.ofNat_dvd.mp (by
                  have : (i : ℤ) = ((i : ℤ) + m' * (d : ℤ) - 0) - (d : ℤ) * m' := by ring
                  rw [this]; exact dvd_sub hdvd' (dvd_mul_right _ _))
                exact Nat.eq_zero_of_dvd_of_lt hp_dvd_i hid
              subst hi0; exact hlt.ne' hd_eq
        · cases hm
  have hconj_coatom : ∀ p i : ℕ, p.Prime → p ∣ n → IsCoatom (dihedralConjMaxSubgroup n p i) := by
    intro p i hp hpn
    rw [← map_dihedralPhi_pow_dihedralMaxSubgroup n p i]
    exact isCoatom_map_mulAut (dihedralPhi n ^ i) (hmp_coatom p hp hpn)
  refine ⟨fun hK ↦ ?_, fun hor ↦ ?_⟩
  · obtain ⟨d, hd1, hdn, rfl⟩ | ⟨d, i, hd1, hdn, hid, rfl⟩ :=
      exists_dvd_subgroup_dihedralGroup (by omega) K
    · left; by_contra hneR
      have hlt : dihedralRotPowSubgroup n d < TauCeti.dihedralRotations n :=
        lt_of_le_of_ne (dihedralRotPowSubgroup_le_dihedralRotations n d) hneR
      exact TauCeti.sr_notMem_dihedralRotations 0 ((hK.2 _ hlt) ▸ Subgroup.mem_top _)
    · right
      let p : ℕ := d.minFac
      have hp : p.Prime := Nat.minFac_prime (by
        rintro rfl; obtain rfl : i = 0 := by omega
        apply hK.1; rw [eq_top_iff]; intro g _; rw [mem_dihedralConjMaxSubgroup_iff]
        rcases g with z | z
        · exact ⟨(z.val : ℤ), Or.inl (by simp)⟩
        · exact ⟨(z.val : ℤ), Or.inr (by simp)⟩)
      have hpd : p ∣ d := Nat.minFac_dvd d
      have hpn : p ∣ n := dvd_trans hpd hdn
      refine ⟨p, i % p, hp, hpn, Nat.mod_lt _ hp.pos, ?_⟩
      have hle : dihedralConjMaxSubgroup n d i ≤ dihedralConjMaxSubgroup n p (i % p) := by
        rw [dihedralConjMaxSubgroup_def, Subgroup.closure_le]; rintro _ (rfl | rfl)
        · obtain ⟨q, hq⟩ := hpd
          exact mem_dihedralConjMaxSubgroup_iff.mpr ⟨(q : ℤ), Or.inl (by
            rw [DihedralGroup.r.injEq, hq, zsmul_eq_mul, Int.cast_natCast]; push_cast; ring)⟩
        · refine mem_dihedralConjMaxSubgroup_iff.mpr ⟨(i / p : ℕ), Or.inr ?_⟩
          rw [DihedralGroup.sr.injEq, zsmul_eq_mul, Int.cast_natCast]
          have hdiv := congrArg (Nat.cast : ℕ → ZMod n) (Nat.mod_add_div' i p).symm
          push_cast at hdiv; linear_combination hdiv
      by_contra hne
      exact (hconj_coatom p (i % p) hp hpn).1 (hK.2 _ (lt_of_le_of_ne hle hne))
  · rcases hor with rfl | ⟨p, i, hp, hpn, _, rfl⟩
    · exact hrot_coatom
    · exact hconj_coatom p i hp hpn

theorem isCoatom_dihedralMaxSubgroup {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime) (hpn : p ∣ n) :
    IsCoatom (dihedralMaxSubgroup n p) :=
  (isCoatom_subgroup_dihedralGroup_iff hn).mpr (Or.inr ⟨p, 0, hp, hpn, hp.pos, rfl⟩)

theorem isCoatom_dihedralEvenAltMaxSubgroup {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    IsCoatom (dihedralEvenAltMaxSubgroup n) :=
  (isCoatom_subgroup_dihedralGroup_iff hn).mpr
    (Or.inr ⟨2, 1, Nat.prime_two, heven.two_dvd, by omega, rfl⟩)

private lemma mem_dihedralRotPowSubgroup_r_iff_dvd_val {n r : ℕ} [NeZero n] (hrn : r ∣ n)
    (z : ZMod n) : DihedralGroup.r z ∈ dihedralRotPowSubgroup n r ↔ r ∣ z.val := by
  rw [mem_dihedralRotPowSubgroup_iff]; refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · have hz := DihedralGroup.r.inj hm
    have hcast : (((z.val : ℤ) : ZMod n)) = (((m * (r : ℤ) : ℤ) : ZMod n)) := by
      push_cast; rw [ZMod.natCast_zmod_val, ← hz, zsmul_eq_mul]
    have h1 := dvd_trans (Int.ofNat_dvd.mpr hrn) ((zmod_intCast_eq_iff_dvd' _ _).mp hcast)
    exact Int.ofNat_dvd.mp (by
      have : (z.val : ℤ) = ((z.val : ℤ) - m * (r : ℤ)) + (r : ℤ) * m := by ring
      rw [this]; exact dvd_add h1 (dvd_mul_right _ _))
  · refine ⟨(q : ℤ), ?_⟩
    rw [DihedralGroup.r.injEq, ← ZMod.natCast_zmod_val z, hq, zsmul_eq_mul, Int.cast_natCast]
    push_cast; ring

/-- For $n \ge 3$, the classical Frattini subgroup of `DihedralGroup n` is
$\Phi(D_{2n}) = \langle a^{\prod_{p \in \mathrm{primeFactors}(n)} p} \rangle$. -/
theorem frattini_dihedralGroup_eq {n : ℕ} (hn : 3 ≤ n) :
    frattini (DihedralGroup n) = dihedralRotPowSubgroup n (∏ p ∈ n.primeFactors, p) := by
  have : NeZero n := ⟨by omega⟩
  have hrad_dvd : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
  ext g; simp only [frattini, Order.radical, Subgroup.mem_iInf, Set.mem_ofPred_eq,
    isCoatom_subgroup_dihedralGroup_iff hn, mem_dihedralRotPowSubgroup_iff]
  rcases g with z | z
  · refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ K hK ↦ ?_⟩
    · by_cases hz0 : z.val = 0
      · exact ⟨0, by rw [DihedralGroup.r.injEq, ← ZMod.natCast_zmod_val z, hz0]; simp⟩
      · suffices hdvd : (∏ p ∈ n.primeFactors, p) ∣ z.val from
          mem_dihedralRotPowSubgroup_iff.mp
            ((mem_dihedralRotPowSubgroup_r_iff_dvd_val hrad_dvd z).mpr hdvd)
        rw [Nat.prod_primeFactors_dvd_iff hz0]; intro p hp_mem
        obtain ⟨hp, hpn, _⟩ := Nat.mem_primeFactors.mp hp_mem
        have hmem_mp : DihedralGroup.r z ∈ dihedralMaxSubgroup n p :=
          h (dihedralMaxSubgroup n p) (Or.inr ⟨p, 0, hp, hpn, hp.pos, rfl⟩)
        obtain ⟨m, hm | hm⟩ := mem_dihedralMaxSubgroup_iff.mp hmem_mp
        · exact Nat.mem_primeFactors.mpr ⟨hp,
            (mem_dihedralRotPowSubgroup_r_iff_dvd_val hpn z).mp
              (mem_dihedralRotPowSubgroup_iff.mpr ⟨m, hm.symm⟩), hz0⟩
        · cases hm
    · rcases hK with rfl | ⟨p, i, hp, hpn, _, rfl⟩
      · exact TauCeti.r_mem_dihedralRotations z
      · have hp_dvd : p ∣ ∏ q ∈ n.primeFactors, q :=
          Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩)
        obtain ⟨q, hq⟩ := hp_dvd
        exact mem_dihedralConjMaxSubgroup_iff.mpr ⟨m * (q : ℤ), Or.inl (by
          rw [← hm, DihedralGroup.r.injEq, hq, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul,
            Int.cast_natCast]; push_cast; ring)⟩
  · refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ by cases h⟩
    exfalso; exact TauCeti.sr_notMem_dihedralRotations z
      (h (TauCeti.dihedralRotations n) (Or.inl rfl))

/-- For $n \ge 3$, $\Phi(D_{2n}) = \bot$ if and only if $n$ is squarefree. -/
theorem frattini_dihedralGroup_eq_bot_iff_squarefree {n : ℕ} (hn : 3 ≤ n) :
    frattini (DihedralGroup n) = ⊥ ↔ Squarefree n := by
  have : NeZero n := ⟨by omega⟩
  rw [frattini_dihedralGroup_eq hn]
  refine ⟨fun hbot ↦ ?_, fun hsq ↦ ?_⟩
  · have hmem : DihedralGroup.r ((∏ p ∈ n.primeFactors, p : ℕ) : ZMod n) ∈
        (⊥ : Subgroup (DihedralGroup n)) :=
      hbot ▸ mem_dihedralRotPowSubgroup_iff.mpr ⟨1, by simp⟩
    rw [Subgroup.mem_bot, DihedralGroup.one_def, DihedralGroup.r.injEq] at hmem
    have hdvd : n ∣ ∏ p ∈ n.primeFactors, p := (ZMod.natCast_eq_zero_iff _ n).mp hmem
    exact Nat.dvd_antisymm hdvd (Nat.prod_primeFactors_dvd n) ▸ Nat.squarefree_prod_primeFactors n
  · rw [Nat.prod_primeFactors_of_squarefree hsq]; ext g
    rw [mem_dihedralRotPowSubgroup_iff, Subgroup.mem_bot]
    refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun hg ↦ ⟨0, by rw [hg, zero_smul]; rfl⟩⟩
    rw [← hm, ZMod.natCast_self, smul_zero]; rfl

private lemma frattini_lt_dihedralRotations {n : ℕ} (hn : 3 ≤ n) :
    frattini (DihedralGroup n) < TauCeti.dihedralRotations n := by
  have : NeZero n := ⟨by omega⟩
  rw [frattini_dihedralGroup_eq hn]
  refine lt_of_le_of_ne (dihedralRotPowSubgroup_le_dihedralRotations _ _) (fun heq ↦ ?_)
  have hmem : DihedralGroup.r 1 ∈ dihedralRotPowSubgroup n (∏ p ∈ n.primeFactors, p) :=
    heq.symm ▸ TauCeti.r_mem_dihedralRotations 1
  have h1val : (1 : ZMod n).val = 1 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact ZMod.val_one n
  have hdvd1 : (∏ p ∈ n.primeFactors, p) ∣ 1 := by
    have := (mem_dihedralRotPowSubgroup_r_iff_dvd_val (Nat.prod_primeFactors_dvd n) 1).mp hmem
    rwa [h1val] at this
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hp_dvd : p ∣ ∏ q ∈ n.primeFactors, q :=
    Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩)
  exact hp.ne_one (Nat.dvd_one.mp (dvd_trans hp_dvd hdvd1))

end MaximalSubgroupsAndFrattini

/-! ### 3. Relative Frattini Subgroups $\Phi(D_{2n}; C_1)$ and $\Phi(D_{2n}; C_2)$ -/

section RelativeFrattiniDihedral

/-- The inverse-closed generating set $C_1 = \{a, a^{-1}, b\}$ of `DihedralGroup n`. -/
def dihedralGenSetC1 (n : ℕ) : Set (DihedralGroup n) :=
  {DihedralGroup.r 1, DihedralGroup.r (-1), DihedralGroup.sr 0}

theorem dihedralGenSetC1_def (n : ℕ) :
    dihedralGenSetC1 n = {DihedralGroup.r 1, DihedralGroup.r (-1), DihedralGroup.sr 0} := (rfl)

@[simp, grind =] theorem mem_dihedralGenSetC1_iff {n : ℕ} {x : DihedralGroup n} :
    x ∈ dihedralGenSetC1 n ↔
      x = DihedralGroup.r 1 ∨ x = DihedralGroup.r (-1) ∨ x = DihedralGroup.sr 0 := Iff.rfl

/-- For $n \ge 2$, $C_1 = \{a, a^{-1}, b\}$ is an inverse-closed generating set for
`DihedralGroup n`. -/
theorem isInvClosedGenSet_dihedralGenSetC1 {n : ℕ} (hn : 2 ≤ n) :
    IsInvClosedGenSet (dihedralGenSetC1 n) := by
  have h10 : (1 : ZMod n) ≠ 0 := fun h ↦ absurd (ZMod.one_eq_zero_iff.mp h) (by omega)
  refine ⟨⟨⟨DihedralGroup.r 1, Or.inl rfl⟩, ?_, ?_⟩, ?_⟩
  · rintro (h | h | h)
    · exact h10 (DihedralGroup.r.inj h).symm
    · exact h10 (neg_eq_zero.mp (DihedralGroup.r.inj h).symm)
    · cases h
  · rintro c (rfl | rfl | rfl)
    · exact Or.inr (Or.inl (DihedralGroup.inv_r 1))
    · exact Or.inl (by rw [DihedralGroup.inv_r, neg_neg])
    · exact Or.inr (Or.inr (DihedralGroup.inv_sr 0))
  · rw [eq_top_iff]; rintro (i | i) _
    · have hi : (DihedralGroup.r i : DihedralGroup n) =
          (DihedralGroup.r 1 : DihedralGroup n) ^ (ZMod.cast i : ℤ) := by
        rw [DihedralGroup.r_one_zpow, ZMod.intCast_zmod_cast]
      exact hi ▸ Subgroup.zpow_mem _ (Subgroup.subset_closure (Or.inl rfl)) _
    · have hsr : (DihedralGroup.sr i : DihedralGroup n) =
          DihedralGroup.sr 0 * (DihedralGroup.r 1 : DihedralGroup n) ^ (ZMod.cast i : ℤ) := by
        rw [DihedralGroup.r_one_zpow, ZMod.intCast_zmod_cast, DihedralGroup.sr_mul_r, zero_add]
      exact hsr ▸ Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inr (Or.inr rfl)))
        (Subgroup.zpow_mem _ (Subgroup.subset_closure (Or.inl rfl)) _)

/-- For $n \ge 3$, $\mathrm{Aut}(D_{2n}; C_1) = \langle \tau_{n-1} \rangle$. -/
theorem autSetStab_dihedralGenSetC1 {n : ℕ} (hn : 3 ≤ n) :
    autSetStab (DihedralGroup n) (dihedralGenSetC1 n) =
      Subgroup.zpowers (dihedralTauUnit n (-1)) := by
  have : NeZero n := ⟨by omega⟩
  set τ := dihedralTauUnit n (-1)
  have hτ_mem : τ ∈ autSetStab (DihedralGroup n) (dihedralGenSetC1 n) := by
    rw [mem_autSetStab_iff]; ext x
    simp only [Set.mem_image, mem_dihedralGenSetC1_iff, exists_eq_or_imp, exists_eq_left,
      τ, dihedralTauUnit_r, dihedralTauUnit_sr, Units.val_neg, Units.val_one, neg_mul, one_mul,
      neg_neg, mul_zero]; tauto
  refine le_antisymm (fun σ hσ ↦ ?_) (Subgroup.zpowers_le.mpr hτ_mem)
  obtain ⟨u, j, rfl⟩ := exists_dihedralAffAut hn σ
  have hsr0 : DihedralGroup.sr j ∈ dihedralGenSetC1 n := by
    simpa using apply_mem_of_mem_autSetStab hσ (Or.inr (Or.inr rfl) : DihedralGroup.sr 0 ∈ _)
  obtain rfl : j = 0 := by
    rcases mem_dihedralGenSetC1_iff.mp hsr0 with h | h | h <;> cases h; rfl
  have hr1 : DihedralGroup.r (u : ZMod n) ∈ dihedralGenSetC1 n := by
    simpa using apply_mem_of_mem_autSetStab hσ (Or.inl rfl : DihedralGroup.r 1 ∈ _)
  rcases mem_dihedralGenSetC1_iff.mp hr1 with hu1 | hum1 | hsr
  · obtain rfl : u = 1 := Units.ext (DihedralGroup.r.inj hu1)
    rw [dihedralAffAut_one]; exact (Subgroup.zpowers τ).one_mem
  · obtain rfl : u = -1 := Units.ext (DihedralGroup.r.inj hum1)
    rw [← dihedralTauUnit_def]; exact Subgroup.mem_zpowers τ
  · cases hsr

/-- For $n \ge 3$,
$\mathrm{Aut}(D_{2n}; C_1) \simeq^* \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
noncomputable def autSetStabDihedralGenSetC1MulEquiv {n : ℕ} (hn : 3 ≤ n) :
    autSetStab (DihedralGroup n) (dihedralGenSetC1 n) ≃* Multiplicative (ZMod 2) := by
  set τ := dihedralTauUnit n (-1)
  have hne : τ ≠ 1 := by
    intro h1
    have hτ1 : τ (DihedralGroup.r 1) = DihedralGroup.r (-1) := by simp [τ]
    have hm1 : (-1 : ZMod n) = 1 := DihedralGroup.r.inj
      (hτ1.symm.trans (congrArg (fun σ ↦ σ (DihedralGroup.r 1)) h1))
    have h2 : (2 : ZMod n) = 0 := by linear_combination -hm1
    have := Nat.le_of_dvd (by omega)
      ((ZMod.natCast_eq_zero_iff 2 n).mp (by exact_mod_cast h2))
    omega
  have hsq : τ ^ 2 = 1 := by simp [τ, sq]
  have hord : orderOf τ = 2 := orderOf_eq_prime hsq hne
  let f : Multiplicative (ZMod 2) →* Subgroup.zpowers τ :=
    { toFun := fun x ↦ ⟨τ ^ x.toAdd.val, ⟨(x.toAdd.val : ℤ), zpow_natCast τ _⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by
        change τ ^ (x.toAdd + y.toAdd).val = τ ^ x.toAdd.val * τ ^ y.toAdd.val
        calc τ ^ (x.toAdd + y.toAdd).val
            = τ ^ ((x.toAdd.val + y.toAdd.val) % 2) := by rw [ZMod.val_add]
          _ = τ ^ ((x.toAdd.val + y.toAdd.val) % orderOf τ) := by rw [hord]
          _ = τ ^ (x.toAdd.val + y.toAdd.val) := pow_mod_orderOf _ _
          _ = τ ^ x.toAdd.val * τ ^ y.toAdd.val := pow_add _ _ _) }
  refine (MulEquiv.subgroupCongr (autSetStab_dihedralGenSetC1 hn)).trans
    (MulEquiv.ofBijective f ⟨fun x y h ↦ ?_, fun ⟨g, k, hk⟩ ↦ ?_⟩).symm
  · have hpow : τ ^ x.toAdd.val = τ ^ y.toAdd.val := congrArg Subtype.val h
    have hx := ZMod.val_lt x.toAdd; have hy := ZMod.val_lt y.toAdd
    have hval : x.toAdd.val = y.toAdd.val := by
      by_contra hne_val
      rcases (by omega : (x.toAdd.val = 0 ∧ y.toAdd.val = 1) ∨
        (x.toAdd.val = 1 ∧ y.toAdd.val = 0)) with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · rw [h0, h1, pow_zero, pow_one] at hpow; exact hne hpow.symm
      · rw [h0, h1, pow_zero, pow_one] at hpow; exact hne hpow
    exact Multiplicative.toAdd.injective (ZMod.val_injective 2 hval)
  · refine ⟨Multiplicative.ofAdd ((k % (2 : ℤ)).toNat : ZMod 2), Subtype.ext ?_⟩
    simp only [f, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    have hnn : 0 ≤ k % (2 : ℤ) := Int.emod_nonneg k (by omega)
    have hlt : k % (2 : ℤ) < 2 := Int.emod_lt_of_pos k (by omega)
    have hnat_lt : (k % (2 : ℤ)).toNat < 2 := by omega
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hnat_lt, ← zpow_natCast, Int.toNat_of_nonneg hnn, ← hk]
    have hmod_eq : k = 2 * (k / 2) + k % 2 := (Int.mul_ediv_add_emod k 2).symm
    conv_rhs => dsimp only; rw [hmod_eq, zpow_add, zpow_mul, zpow_ofNat, hsq, one_zpow, one_mul]

/-- For $n \ge 3$ and every subset $C \subseteq D_{2n}$, the rotation subgroup $\langle a \rangle$
belongs to $\mathcal{A}_{\max}(D_{2n}; C)$. -/
theorem dihedralRotations_mem_maxInvNormalProperSubgroups {n : ℕ} (hn : 3 ≤ n)
    (C : Set (DihedralGroup n)) :
    TauCeti.dihedralRotations n ∈ maxInvNormalProperSubgroups (DihedralGroup n) C := by
  have hcoatom : IsCoatom (TauCeti.dihedralRotations n) :=
    (isCoatom_subgroup_dihedralGroup_iff hn).mpr (Or.inl rfl)
  rw [mem_maxInvNormalProperSubgroups_iff_forall_eq]
  refine ⟨⟨inferInstance, hcoatom.1,
    @IsAutSetStabInvariant.of_characteristic _ _ C _
      (DihedralGroup.characteristic_dihedralRotations (by omega) (by omega))⟩,
    fun M hM hle ↦ le_antisymm (by
      by_contra hnot
      exact hM.2.1 (hcoatom.2 M (lt_of_le_of_ne hle (fun h ↦ hnot h.ge)))) hle⟩

private lemma not_normal_le_dihedralConjMaxSubgroup_of_odd_prime {n p i : ℕ} (hn : 3 ≤ n)
    (hp : p.Prime) (hp_odd : Odd p) (hpn : p ∣ n) {N : Subgroup (DihedralGroup n)}
    (hNorm : N.Normal) (hle : N ≤ dihedralConjMaxSubgroup n p i) :
    N ≤ dihedralRotPowSubgroup n p := by
  have : NeZero n := ⟨by omega⟩
  intro g hgN
  obtain ⟨m, rfl | rfl⟩ := mem_dihedralConjMaxSubgroup_iff.mp (hle hgN)
  · exact mem_dihedralRotPowSubgroup_iff.mpr ⟨m, rfl⟩
  · exfalso
    have hconj : DihedralGroup.r (-1) * DihedralGroup.sr ((i : ZMod n) + m • (p : ZMod n)) *
        (DihedralGroup.r (-1))⁻¹ ∈ N := hNorm.conj_mem _ hgN (DihedralGroup.r (-1))
    have hr2 : DihedralGroup.r 2 ∈ N := by
      have hmul := N.mul_mem hgN hconj
      rw [DihedralGroup.r_mul_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr] at hmul
      convert hmul using 2; ring
    obtain ⟨m₂, hm₂ | hm₂⟩ := mem_dihedralConjMaxSubgroup_iff.mp (hle hr2)
    · have h1 := DihedralGroup.r.inj hm₂
      have hcast : (((2 : ℤ) : ZMod n)) = (((m₂ * (p : ℤ) : ℤ) : ZMod n)) := by
        push_cast; rw [zsmul_eq_mul] at h1; exact h1
      have hdvd_n := (zmod_intCast_eq_iff_dvd' _ _).mp hcast
      have hp_dvd_2 : p ∣ 2 := Int.ofNat_dvd.mp (by
        have hsub := dvd_trans (Int.ofNat_dvd.mpr hpn) hdvd_n
        have hsum : ((2 : ℕ) : ℤ) = ((2 : ℤ) - m₂ * (p : ℤ)) + (p : ℤ) * m₂ := by norm_num; ring
        rw [hsum]; exact dvd_add hsub (dvd_mul_right _ _))
      rcases (Nat.prime_two.eq_one_or_self_of_dvd p hp_dvd_2) with rfl | rfl
      · exact hp.ne_one rfl
      · exact (Nat.not_even_iff_odd.mpr hp_odd) ⟨1, rfl⟩
    · cases hm₂

/-- For odd $n \ge 3$ and any subset $C \subseteq D_{2n}$,
$\mathcal{A}_{\max}(D_{2n}; C) = \{\langle a \rangle\}$ and
$\Phi(D_{2n}; C) = \langle a \rangle > \Phi(D_{2n})$. -/
theorem odd_dihedral_relFrattini {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n)
    (C : Set (DihedralGroup n)) :
    maxInvNormalProperSubgroups (DihedralGroup n) C = {TauCeti.dihedralRotations n} ∧
      relFrattini (DihedralGroup n) C = TauCeti.dihedralRotations n ∧
      frattini (DihedralGroup n) < relFrattini (DihedralGroup n) C := by
  have : NeZero n := ⟨by omega⟩
  have hmax : maxInvNormalProperSubgroups (DihedralGroup n) C = {TauCeti.dihedralRotations n} := by
    ext N; rw [Set.mem_singleton_iff]
    refine ⟨fun hN ↦ ?_, fun h ↦ h ▸ dihedralRotations_mem_maxInvNormalProperSubgroups hn C⟩
    by_cases hleR : N ≤ TauCeti.dihedralRotations n
    · exact ((mem_maxInvNormalProperSubgroups_iff_forall_eq.mp hN).2
        (dihedralRotations_mem_maxInvNormalProperSubgroups hn C).prop hleR).symm
    · exfalso
      obtain ⟨M, hM_coatom, hNM⟩ := (eq_top_or_exists_le_coatom N).resolve_left hN.prop.2.1
      rcases (isCoatom_subgroup_dihedralGroup_iff hn).mp hM_coatom with
        rfl | ⟨p, i, hp, hpn, _, rfl⟩
      · exact hleR hNM
      · exact hleR (le_trans
          (not_normal_le_dihedralConjMaxSubgroup_of_odd_prime hn hp
            (hodd.of_dvd_nat hpn) hpn hN.prop.1 hNM)
          (dihedralRotPowSubgroup_le_dihedralRotations n p))
  have hrel : relFrattini (DihedralGroup n) C = TauCeti.dihedralRotations n := by
    rw [relFrattini_def, hmax]; simp
  exact ⟨hmax, hrel, hrel.symm ▸ frattini_lt_dihedralRotations hn⟩

private lemma dihedralTauUnit_zpow (n : ℕ) (u : (ZMod n)ˣ) (k : ℤ) :
    dihedralTauUnit n u ^ k = dihedralTauUnit n (u ^ k) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih => rw [zpow_add, zpow_one, ih, dihedralTauUnit_mul, zpow_add, zpow_one]
  | pred m ih =>
    rw [zpow_sub, zpow_one, ih, dihedralTauUnit_inv, dihedralTauUnit_mul, zpow_sub, zpow_one]

/-- For even $n \ge 3$ and $C_1 = \{a, a^{-1}, b\}$,
$\mathcal{A}_{\max}(D_{2n}; C_1) = \{\langle a \rangle, M_2, M_2'\}$,
$\Phi(D_{2n}; C_1) = \langle a^2 \rangle > \bot$, $\Phi(D_{2n}) \le \Phi(D_{2n}; C_1)$, and
$\Phi(D_{2n}) = \Phi(D_{2n}; C_1)$ if and only if $n = 2^e$ for some $e \ge 2$. -/
theorem even_dihedral_relFrattini_C1 {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    maxInvNormalProperSubgroups (DihedralGroup n) (dihedralGenSetC1 n) =
      {TauCeti.dihedralRotations n, dihedralMaxSubgroup n 2, dihedralEvenAltMaxSubgroup n} ∧
      relFrattini (DihedralGroup n) (dihedralGenSetC1 n) = dihedralRotPowSubgroup n 2 ∧
      ⊥ < relFrattini (DihedralGroup n) (dihedralGenSetC1 n) ∧
      frattini (DihedralGroup n) ≤ relFrattini (DihedralGroup n) (dihedralGenSetC1 n) ∧
      (frattini (DihedralGroup n) = relFrattini (DihedralGroup n) (dihedralGenSetC1 n) ↔
        ∃ e : ℕ, 2 ≤ e ∧ n = 2 ^ e) := by
  have : NeZero n := ⟨by omega⟩
  have hidx2 := even_dihedral_index_two_subgroups hn heven
  have hM2_inv : IsAutSetStabInvariant (dihedralGenSetC1 n) (dihedralMaxSubgroup n 2) := by
    rw [isAutSetStabInvariant_iff_forall_imp, autSetStab_dihedralGenSetC1 hn]
    rintro σ hσ g hg
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
    rw [dihedralTauUnit_zpow]
    obtain ⟨m, rfl | rfl⟩ := mem_dihedralMaxSubgroup_iff.mp hg
    · rw [dihedralTauUnit_r, mem_dihedralMaxSubgroup_iff]
      exact ⟨(((-1 : (ZMod n)ˣ) ^ k : (ZMod n)ˣ) : ZMod n).val * m, Or.inl (by
        rw [DihedralGroup.r.injEq, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
          ZMod.natCast_zmod_val]; ring)⟩
    · rw [dihedralTauUnit_sr, mem_dihedralMaxSubgroup_iff]
      exact ⟨(((-1 : (ZMod n)ˣ) ^ k : (ZMod n)ˣ) : ZMod n).val * m, Or.inr (by
        rw [DihedralGroup.sr.injEq, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
          ZMod.natCast_zmod_val]; ring)⟩
  have hM2'_inv : IsAutSetStabInvariant (dihedralGenSetC1 n) (dihedralEvenAltMaxSubgroup n) := by
    rw [isAutSetStabInvariant_iff_forall_imp, autSetStab_dihedralGenSetC1 hn]
    rintro σ hσ g hg
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσ
    rw [dihedralTauUnit_zpow]
    obtain ⟨m, rfl | rfl⟩ := mem_dihedralEvenAltMaxSubgroup_iff.mp hg
    · rw [dihedralTauUnit_r, mem_dihedralEvenAltMaxSubgroup_iff]
      exact ⟨(((-1 : (ZMod n)ˣ) ^ k : (ZMod n)ˣ) : ZMod n).val * m, Or.inl (by
        rw [DihedralGroup.r.injEq, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
          ZMod.natCast_zmod_val]; ring)⟩
    · rw [dihedralTauUnit_sr, mem_dihedralEvenAltMaxSubgroup_iff]
      have hpar : ((((-1 : (ZMod n)ˣ) ^ k : (ZMod n)ˣ) : ZMod n)) = 1 ∨
          ((((-1 : (ZMod n)ˣ) ^ k : (ZMod n)ˣ) : ZMod n)) = -1 := by
        rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · left; rw [← two_mul, zpow_mul, zpow_ofNat]; simp
        · right; rw [zpow_add, zpow_mul, zpow_ofNat, zpow_one]; simp
      rcases hpar with hu | hu
      · rw [hu]; exact ⟨m, Or.inr (by rw [DihedralGroup.sr.injEq]; ring)⟩
      · rw [hu]; exact ⟨-m - 1, Or.inr (by
          rw [DihedralGroup.sr.injEq, sub_smul, neg_smul, one_smul]; ring)⟩
  have hM2_max : dihedralMaxSubgroup n 2 ∈
      maxInvNormalProperSubgroups (DihedralGroup n) (dihedralGenSetC1 n) := by
    have hc := isCoatom_dihedralMaxSubgroup hn Nat.prime_two heven.two_dvd
    rw [mem_maxInvNormalProperSubgroups_iff_forall_eq]
    exact ⟨⟨hidx2.2.2.2.1, hc.1, hM2_inv⟩, fun M hM hle ↦
      le_antisymm (by
        by_contra hnot; exact hM.2.1 (hc.2 M (lt_of_le_of_ne hle (fun h ↦ hnot h.ge)))) hle⟩
  have hM2'_max : dihedralEvenAltMaxSubgroup n ∈
      maxInvNormalProperSubgroups (DihedralGroup n) (dihedralGenSetC1 n) := by
    have hc := isCoatom_dihedralEvenAltMaxSubgroup hn heven
    rw [mem_maxInvNormalProperSubgroups_iff_forall_eq]
    exact ⟨⟨hidx2.2.2.2.2.1, hc.1, hM2'_inv⟩, fun M hM hle ↦
      le_antisymm (by
        by_contra hnot; exact hM.2.1 (hc.2 M (lt_of_le_of_ne hle (fun h ↦ hnot h.ge)))) hle⟩
  have hmax : maxInvNormalProperSubgroups (DihedralGroup n) (dihedralGenSetC1 n) =
      {TauCeti.dihedralRotations n, dihedralMaxSubgroup n 2, dihedralEvenAltMaxSubgroup n} := by
    ext N; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hN ↦ ?_, ?_⟩
    · by_cases hleR : N ≤ TauCeti.dihedralRotations n
      · exact Or.inl ((mem_maxInvNormalProperSubgroups_iff_forall_eq.mp hN).2
          (dihedralRotations_mem_maxInvNormalProperSubgroups hn _).prop hleR).symm
      · obtain ⟨M, hM_coatom, hNM⟩ := (eq_top_or_exists_le_coatom N).resolve_left hN.prop.2.1
        rcases (isCoatom_subgroup_dihedralGroup_iff hn).mp hM_coatom with
          rfl | ⟨p, i, hp, hpn, hip, rfl⟩
        · exact (hleR hNM).elim
        · rcases hp.eq_two_or_odd' with rfl | hp_odd
          · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
            · exact Or.inr (Or.inl ((mem_maxInvNormalProperSubgroups_iff_forall_eq.mp hN).2
                hM2_max.prop hNM).symm)
            · exact Or.inr (Or.inr ((mem_maxInvNormalProperSubgroups_iff_forall_eq.mp hN).2
                hM2'_max.prop hNM).symm)
          · exact (hleR (le_trans
              (not_normal_le_dihedralConjMaxSubgroup_of_odd_prime hn hp hp_odd hpn hN.prop.1 hNM)
              (dihedralRotPowSubgroup_le_dihedralRotations n p))).elim
    · rintro (rfl | rfl | rfl)
      exacts [dihedralRotations_mem_maxInvNormalProperSubgroups hn _, hM2_max, hM2'_max]
  have hrel : relFrattini (DihedralGroup n) (dihedralGenSetC1 n) = dihedralRotPowSubgroup n 2 := by
    rw [relFrattini_def, hmax]; ext g
    simp only [Subgroup.mem_iInf, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun hg N hN ↦ ?_⟩
    · have hmem_inf : g ∈ dihedralMaxSubgroup n 2 ⊓ dihedralEvenAltMaxSubgroup n :=
        ⟨h _ (Or.inr (Or.inl rfl)), h _ (Or.inr (Or.inr rfl))⟩
      rwa [hidx2.2.2.2.2.2] at hmem_inf
    · obtain ⟨m, rfl⟩ := mem_dihedralRotPowSubgroup_iff.mp hg
      rcases hN with rfl | rfl | rfl
      · exact TauCeti.r_mem_dihedralRotations _
      · exact mem_dihedralMaxSubgroup_iff.mpr ⟨m, Or.inl rfl⟩
      · exact mem_dihedralEvenAltMaxSubgroup_iff.mpr ⟨m, Or.inl (by simp)⟩
  have h2val : (2 : ZMod n).val = 2 := by
    rw [show (2 : ZMod n) = ((2 : ℕ) : ZMod n) from rfl, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega)]
  have hbot_lt : ⊥ < relFrattini (DihedralGroup n) (dihedralGenSetC1 n) := by
    rw [hrel, bot_lt_iff_ne_bot]; intro hbot
    have hmem : DihedralGroup.r (2 : ZMod n) ∈ (⊥ : Subgroup (DihedralGroup n)) :=
      hbot ▸ mem_dihedralRotPowSubgroup_iff.mpr ⟨1, by simp⟩
    rw [Subgroup.mem_bot, DihedralGroup.one_def, DihedralGroup.r.injEq] at hmem
    have hval0 : (2 : ZMod n).val = 0 := by rw [hmem, ZMod.val_zero]
    omega
  have hle_frat : frattini (DihedralGroup n) ≤
      relFrattini (DihedralGroup n) (dihedralGenSetC1 n) :=
    frattini_le_relFrattini (dihedralGenSetC1 n)
  refine ⟨hmax, hrel, hbot_lt, hle_frat, ?_⟩
  rw [hrel, frattini_dihedralGroup_eq hn]
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hmem_rad : DihedralGroup.r 2 ∈ dihedralRotPowSubgroup n (∏ p ∈ n.primeFactors, p) :=
      heq ▸ mem_dihedralRotPowSubgroup_iff.mpr ⟨1, by simp⟩
    have hdvd2 : (∏ p ∈ n.primeFactors, p) ∣ 2 := by
      have := (mem_dihedralRotPowSubgroup_r_iff_dvd_val (Nat.prod_primeFactors_dvd n) 2).mp hmem_rad
      rwa [h2val] at this
    have hprime_factors : n.primeFactors = {2} := by
      ext p; simp only [Nat.mem_primeFactors, ne_eq, Finset.mem_singleton]
      refine ⟨fun ⟨hp, hpn, _⟩ ↦ ?_,
        fun hp2 ↦ by subst hp2; exact ⟨Nat.prime_two, heven.two_dvd, by omega⟩⟩
      have hp_dvd_rad : p ∣ ∏ q ∈ n.primeFactors, q :=
        Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩)
      exact (Nat.prime_two.eq_one_or_self_of_dvd p (dvd_trans hp_dvd_rad hdvd2)).resolve_left
        hp.ne_one
    have hpow2 : n = 2 ^ n.factorization 2 := by
      have hmul := Nat.ordProj_mul_ordCompl_eq_self n 2
      have hcompl : n / 2 ^ n.factorization 2 = 1 := by
        by_contra hne1
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
        have hpn : p ∣ n := dvd_trans hpdvd (Nat.ordCompl_dvd n 2)
        have hp2 : p = 2 := by
          have : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
          rwa [hprime_factors, Finset.mem_singleton] at this
        subst hp2
        exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) hpdvd
      rw [hcompl, mul_one] at hmul; exact hmul.symm
    refine ⟨n.factorization 2, ?_, hpow2⟩
    by_contra he2
    rcases (by omega : n.factorization 2 = 0 ∨ n.factorization 2 = 1) with h0 | h1
    · rw [h0, pow_zero] at hpow2; omega
    · rw [h1, pow_one] at hpow2; omega
  · rintro ⟨e, he, rfl⟩
    have hpf : (2 ^ e).primeFactors = {2} := Nat.primeFactors_prime_pow (by omega) Nat.prime_two
    rw [hpf, Finset.prod_singleton]

/-- For even $n \ge 3$ and $C_2 = \{b, ba\}$,
$\mathcal{A}_{\max}(D_{2n}; C_2) = \{\langle a \rangle\}$ and
$\Phi(D_{2n}; C_2) = \langle a \rangle > \Phi(D_{2n})$. -/
theorem even_dihedral_relFrattini_C2 {n : ℕ} (hn : 3 ≤ n) (heven : Even n) :
    maxInvNormalProperSubgroups (DihedralGroup n) (dihedralGenSetC2 n) =
      {TauCeti.dihedralRotations n} ∧
      relFrattini (DihedralGroup n) (dihedralGenSetC2 n) = TauCeti.dihedralRotations n ∧
      frattini (DihedralGroup n) < relFrattini (DihedralGroup n) (dihedralGenSetC2 n) := by
  have : NeZero n := ⟨by omega⟩
  have hidx2 := even_dihedral_index_two_subgroups hn heven
  let τ := dihedralAffAut n (-1) 1
  have hτ_mem : τ ∈ autSetStab (DihedralGroup n) (dihedralGenSetC2 n) :=
    autSetStab_dihedralGenSetC2 hn ▸ Subgroup.mem_zpowers τ
  have hswap1 : (dihedralMaxSubgroup n 2).map τ.toMonoidHom = dihedralEvenAltMaxSubgroup n := by
    ext g; rw [Subgroup.mem_map, mem_dihedralEvenAltMaxSubgroup_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, hx, rfl⟩
      obtain ⟨m, rfl | rfl⟩ := mem_dihedralMaxSubgroup_iff.mp hx
      · exact ⟨-m, Or.inl (by simp [τ, dihedralAffAut_r, neg_smul])⟩
      · exact ⟨-m, Or.inr (by simp [τ, dihedralAffAut_sr, neg_smul, add_comm])⟩
    · rintro ⟨m, rfl | rfl⟩
      · exact ⟨DihedralGroup.r ((-m) • (2 : ZMod n)),
          mem_dihedralMaxSubgroup_iff.mpr ⟨-m, Or.inl (by simp)⟩,
          by simp [τ, dihedralAffAut_r, neg_smul]⟩
      · exact ⟨DihedralGroup.sr ((-m) • (2 : ZMod n)),
          mem_dihedralMaxSubgroup_iff.mpr ⟨-m, Or.inr (by simp)⟩,
          by simp [τ, dihedralAffAut_sr, neg_smul, add_comm]⟩
  have hswap2 : (dihedralEvenAltMaxSubgroup n).map τ.toMonoidHom = dihedralMaxSubgroup n 2 := by
    ext g; rw [Subgroup.mem_map, mem_dihedralMaxSubgroup_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, hx, rfl⟩
      obtain ⟨m, rfl | rfl⟩ := mem_dihedralEvenAltMaxSubgroup_iff.mp hx
      · exact ⟨-m, Or.inl (by simp [τ, dihedralAffAut_r, neg_smul])⟩
      · exact ⟨-m, Or.inr (by simp [τ, dihedralAffAut_sr, neg_smul])⟩
    · rintro ⟨m, rfl | rfl⟩
      · exact ⟨DihedralGroup.r ((-m) • (2 : ZMod n)),
          mem_dihedralEvenAltMaxSubgroup_iff.mpr ⟨-m, Or.inl rfl⟩,
          by simp [τ, dihedralAffAut_r, neg_smul]⟩
      · exact ⟨DihedralGroup.sr (1 + (-m) • (2 : ZMod n)),
          mem_dihedralEvenAltMaxSubgroup_iff.mpr ⟨-m, Or.inr rfl⟩,
          by simp [τ, dihedralAffAut_sr, neg_smul]⟩
  have hmax : maxInvNormalProperSubgroups (DihedralGroup n) (dihedralGenSetC2 n) =
      {TauCeti.dihedralRotations n} := by
    ext N; rw [Set.mem_singleton_iff]
    refine ⟨fun hN ↦ ?_, fun h ↦ h ▸ dihedralRotations_mem_maxInvNormalProperSubgroups hn _⟩
    by_cases hleR : N ≤ TauCeti.dihedralRotations n
    · exact ((mem_maxInvNormalProperSubgroups_iff_forall_eq.mp hN).2
        (dihedralRotations_mem_maxInvNormalProperSubgroups hn _).prop hleR).symm
    · exfalso
      obtain ⟨M, hM_coatom, hNM⟩ := (eq_top_or_exists_le_coatom N).resolve_left hN.prop.2.1
      rcases (isCoatom_subgroup_dihedralGroup_iff hn).mp hM_coatom with
        rfl | ⟨p, i, hp, hpn, hip, rfl⟩
      · exact hleR hNM
      · rcases hp.eq_two_or_odd' with rfl | hp_odd
        · have hle_both : N ≤ dihedralMaxSubgroup n 2 ⊓ dihedralEvenAltMaxSubgroup n := by
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
            · refine le_inf hNM ?_
              have hinv := hN.prop.2.2 τ hτ_mem
              rw [← hswap1, ← hinv]; exact Subgroup.map_mono hNM
            · refine le_inf ?_ hNM
              have hinv := hN.prop.2.2 τ hτ_mem
              rw [← hswap2, ← hinv]; exact Subgroup.map_mono hNM
          rw [hidx2.2.2.2.2.2] at hle_both
          exact hleR (le_trans hle_both (dihedralRotPowSubgroup_le_dihedralRotations n 2))
        · exact hleR (le_trans
            (not_normal_le_dihedralConjMaxSubgroup_of_odd_prime hn hp hp_odd hpn hN.prop.1 hNM)
            (dihedralRotPowSubgroup_le_dihedralRotations n p))
  have hrel : relFrattini (DihedralGroup n) (dihedralGenSetC2 n) = TauCeti.dihedralRotations n := by
    rw [relFrattini_def, hmax]; simp
  exact ⟨hmax, hrel, hrel.symm ▸ frattini_lt_dihedralRotations hn⟩

end RelativeFrattiniDihedral

end Papers.arxiv_2102_10876

end
