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

public import PaperLib.InformationTheory.Coding.BCHCode.Basic
public import PaperLib.NumberTheory.Cyclotomic.Coset

/-!
# Absolute Coset Leaders of Ternary Primitive BCH Codes

This module formalizes the definitions of cyclotomic coset leaders and absolute coset leaders
modulo $n$ together with Proposition 1, Theorem 3.1, and Theorem 3.2 of Huang, Yue, Wu, and
Shi, *Ternary primitive LCD BCH codes* (`arXiv:2104.04193v1`), establishing the largest and second
largest absolute coset leaders of $3$-cyclotomic cosets modulo $n = 3^m - 1$ in Lean with
standard axioms. (The third largest absolute coset leader, Theorem 3.3, is formalized in
`Papers.arxiv_2104_04193.ThirdCosetLeader` and
`Papers.arxiv_2104_04193.ThirdCosetLeaderModTwo`.)

## Main declarations

- `Papers.arxiv_2104_04193.cosetLeader`, `Papers.arxiv_2104_04193.absCosetValues`,
  `Papers.arxiv_2104_04193.absCosetLeader`,
  `Papers.arxiv_2104_04193.absCosetLeader_eq_inf'_min`:
  cyclotomic coset leaders (backed by `ZMod.cosetLeader`) and absolute coset leaders modulo $n$.
- `Papers.arxiv_2104_04193.absCosetLeader_le_half`,
  `Papers.arxiv_2104_04193.cyclotomicCoset_neg_ne_and_card_and_absCosetLeader`:
  general upper bound $\delta \le n / 2$ and negation-coset properties when $-s \notin C_s$.
- `Papers.arxiv_2104_04193.ternaryLen`, `Papers.arxiv_2104_04193.delta1`,
  `Papers.arxiv_2104_04193.delta2Odd`, `Papers.arxiv_2104_04193.delta2Even`,
  `Papers.arxiv_2104_04193.delta3ModFourZero`, `Papers.arxiv_2104_04193.delta3ModFourTwo`:
  the length $n = 3^m - 1$ and the first, second, and third largest absolute coset leaders.
- `Papers.arxiv_2104_04193.cyclotomicCoset_delta1`,
  `Papers.arxiv_2104_04193.card_cyclotomicCoset_delta1`,
  `Papers.arxiv_2104_04193.absCosetLeader_delta1`,
  `Papers.arxiv_2104_04193.absCosetLeader_le_delta1`,
  `Papers.arxiv_2104_04193.absCosetLeader_lt_delta1`,
  `Papers.arxiv_2104_04193.theorem_3_1`:
  the largest absolute coset leader $\delta_1 = (3^m - 1)/2$.
- `Papers.arxiv_2104_04193.cyclotomicCoset_delta2Odd_ne_neg`,
  `Papers.arxiv_2104_04193.card_cyclotomicCoset_delta2Odd`,
  `Papers.arxiv_2104_04193.absCosetLeader_delta2Odd`,
  `Papers.arxiv_2104_04193.absCosetLeader_lt_delta2Odd`,
  `Papers.arxiv_2104_04193.theorem_3_2_1`,
  `Papers.arxiv_2104_04193.cyclotomicCoset_delta2Even`,
  `Papers.arxiv_2104_04193.card_cyclotomicCoset_delta2Even`,
  `Papers.arxiv_2104_04193.absCosetLeader_delta2Even`,
  `Papers.arxiv_2104_04193.absCosetLeader_lt_delta2Even`,
  `Papers.arxiv_2104_04193.theorem_3_2_2`:
  the second largest absolute coset leader $\delta_2$ for odd $m \ge 3$ and even $m \ge 2$.

## Source correspondence

- `Ternary_LCD_AMC.tex`:
  - Section 1 (lines 121–125): `cosetLeader`, `absCosetValues`, `absCosetLeader`.
  - Section 3, Proposition 1 (lines 250–255): `absCosetLeader_le_half`,
    `two_mul_absCosetLeader_le`, `cyclotomicCoset_neg_ne_of_neg_notMem`,
    `cyclotomicCoset_neg_ne_and_card_and_absCosetLeader`.
  - Section 3, Theorem 3.1 (``, lines 257–259): `cyclotomicCoset_delta1`,
    `card_cyclotomicCoset_delta1`, `absCosetLeader_delta1`, `absCosetLeader_le_delta1`,
    `absCosetLeader_lt_delta1`, `theorem_3_1`.
  - Section 3, Theorem 3.2 (``, lines 289–294): `cyclotomicCoset_delta2Odd_ne_neg`,
    `card_cyclotomicCoset_delta2Odd`, `card_cyclotomicCoset_neg_delta2Odd`,
    `absCosetLeader_delta2Odd`, `absCosetLeader_neg_delta2Odd`, `absCosetLeader_lt_delta2Odd`,
    `theorem_3_2_1`, `cyclotomicCoset_delta2Even`, `card_cyclotomicCoset_delta2Even`,
    `absCosetLeader_delta2Even`, `absCosetLeader_lt_delta2Even`, `theorem_3_2_2`.

## Formalization Notes

- None for Proposition 1, Theorem 3.1, or Theorem 3.2. (In the proof of Theorem 3.2(1), line 306
  contains a minor typographical index slip $3^l \delta_1$ in place of $3^l \delta_2$, and line 349
  in Theorem 3.2(2) writes $n - 3^l \delta_1$ in place of $n - 3^l \delta_2$; the theorem
  statements themselves are unaffected.)
-/

public section

open scoped Finset

namespace Papers.arxiv_2104_04193

section CosetLeaders

/-- The **coset leader** of the $q$-cyclotomic coset $C_s \subseteq \mathbb{Z}/n\mathbb{Z}$,
defined via the canonical `ZMod.cosetLeader` as the smallest integer representative in
$\{k.\mathrm{val} \mid k \in C_s\}$ (and $0$ when $n = 0$). -/
def cosetLeader (n q : ℕ) (s : ZMod n) : ℕ :=
  if h : n = 0 then 0
  else
    let _ : NeZero n := ⟨h⟩
    (ZMod.cosetLeader n q s).val

/-- For nonzero $n$, `cosetLeader n q s` equals `(ZMod.cosetLeader n q s).val`. -/
lemma cosetLeader_eq_val_cosetLeader (n q : ℕ) [NeZero n] (s : ZMod n) :
    cosetLeader n q s = (ZMod.cosetLeader n q s).val := by
  simp [cosetLeader, NeZero.ne n]

/-- Definitional unfolding of `cosetLeader` for nonzero $n$ via `Finset.min'`. -/
lemma cosetLeader_def (n q : ℕ) [NeZero n] (s : ZMod n) :
    cosetLeader n q s =
      ((ZMod.cyclotomicCoset n q s).image ZMod.val).min'
        ((ZMod.cyclotomicCoset_nonempty n q s).image ZMod.val) := by
  rw [cosetLeader_eq_val_cosetLeader, ZMod.val_cosetLeader]

/-- For every $k \in C_s$, the coset leader of $C_s$ is at most $k.\mathrm{val}$. -/
theorem cosetLeader_le_val {n q : ℕ} [NeZero n] {s k : ZMod n}
    (hk : k ∈ ZMod.cyclotomicCoset n q s) :
    cosetLeader n q s ≤ k.val := by
  rw [cosetLeader_eq_val_cosetLeader]
  exact ZMod.val_cosetLeader_le hk

/-- The coset leader of $C_s$ is the `.val` of some element of $C_s$. -/
theorem exists_mem_cyclotomicCoset_val_eq_cosetLeader (n q : ℕ) [NeZero n] (s : ZMod n) :
    ∃ k ∈ ZMod.cyclotomicCoset n q s, k.val = cosetLeader n q s :=
  ⟨ZMod.cosetLeader n q s, ZMod.cosetLeader_mem_cyclotomicCoset n q s,
    (cosetLeader_eq_val_cosetLeader n q s).symm⟩

/-- The coset leader of $C_s$ is strictly less than $n$. -/
theorem cosetLeader_lt (n q : ℕ) [NeZero n] (s : ZMod n) :
    cosetLeader n q s < n := by
  rw [cosetLeader_eq_val_cosetLeader]
  exact (ZMod.cosetLeader n q s).val_lt

/-- The natural cast of `cosetLeader n q s` into `ZMod n` belongs to $C_s$. -/
theorem natCast_cosetLeader_mem_cyclotomicCoset (n q : ℕ) [NeZero n] (s : ZMod n) :
    (cosetLeader n q s : ZMod n) ∈ ZMod.cyclotomicCoset n q s := by
  rw [cosetLeader_eq_val_cosetLeader, ZMod.natCast_zmod_val]
  exact ZMod.cosetLeader_mem_cyclotomicCoset n q s

/-- When $\gcd(q, n) = 1$, any member $t \in C_s$ has the same coset leader as $s$. -/
theorem cosetLeader_eq_of_mem {n q : ℕ} [NeZero n] (hcop : q.Coprime n) {s t : ZMod n}
    (ht : t ∈ ZMod.cyclotomicCoset n q s) :
    cosetLeader n q t = cosetLeader n q s := by
  rw [cosetLeader_eq_val_cosetLeader, cosetLeader_eq_val_cosetLeader,
    ZMod.cosetLeader_eq_of_mem hcop ht]

/-- The symmetrized value set $\{k.\mathrm{val}, n - k.\mathrm{val} \mid k \in C_s\} \subseteq
\mathbb{N}$ whose minimum defines the absolute coset leader of $C_s$. -/
def absCosetValues (n q : ℕ) (s : ZMod n) : Finset ℕ :=
  ((ZMod.cyclotomicCoset n q s).image ZMod.val) ∪
    ((ZMod.cyclotomicCoset n q s).image (fun k : ZMod n ↦ n - k.val))

/-- Definitional unfolding of `absCosetValues`. -/
lemma absCosetValues_def (n q : ℕ) (s : ZMod n) :
    absCosetValues n q s =
      ((ZMod.cyclotomicCoset n q s).image ZMod.val) ∪
        ((ZMod.cyclotomicCoset n q s).image (fun k : ZMod n ↦ n - k.val)) := by
  rfl

/-- Membership characterization for `absCosetValues`. -/
@[simp, grind =]
theorem mem_absCosetValues {n q : ℕ} {s : ZMod n} {v : ℕ} :
    v ∈ absCosetValues n q s ↔
      ∃ k ∈ ZMod.cyclotomicCoset n q s, k.val = v ∨ n - k.val = v := by
  simp only [absCosetValues_def, Finset.mem_union, Finset.mem_image]
  exact ⟨fun h ↦ h.elim (fun ⟨k, hk, hv⟩ ↦ ⟨k, hk, Or.inl hv⟩)
      (fun ⟨k, hk, hv⟩ ↦ ⟨k, hk, Or.inr hv⟩),
    fun ⟨k, hk, hv⟩ ↦ hv.elim (fun h ↦ Or.inl ⟨k, hk, h⟩) (fun h ↦ Or.inr ⟨k, hk, h⟩)⟩

/-- For nonzero $n$, `absCosetValues n q s` is nonempty. -/
theorem absCosetValues_nonempty (n q : ℕ) [NeZero n] (s : ZMod n) :
    (absCosetValues n q s).Nonempty :=
  Finset.Nonempty.mono Finset.subset_union_left
    ((ZMod.cyclotomicCoset_nonempty n q s).image ZMod.val)

/-- The **absolute coset leader** of the $q$-cyclotomic coset $C_s \subseteq
\mathbb{Z}/n\mathbb{Z}$, defined as the smallest integer in
$\{k.\mathrm{val}, n - k.\mathrm{val} \mid k \in C_s\}$ (and $0$ when $n = 0$). -/
def absCosetLeader (n q : ℕ) (s : ZMod n) : ℕ :=
  if h : (absCosetValues n q s).Nonempty then
    (absCosetValues n q s).min' h
  else 0

/-- Characterization of `absCosetLeader` for nonzero $n$ via `Finset.min'` on `absCosetValues`. -/
lemma absCosetLeader_def (n q : ℕ) [NeZero n] (s : ZMod n) :
    absCosetLeader n q s = (absCosetValues n q s).min' (absCosetValues_nonempty n q s) := by
  have hne : (absCosetValues n q s).Nonempty := absCosetValues_nonempty n q s
  dsimp [absCosetLeader]
  split_ifs; rfl

/-- For every $k \in C_s$, the absolute coset leader of $C_s$ is at most $k.\mathrm{val}$. -/
theorem absCosetLeader_le_val {n q : ℕ} [NeZero n] {s k : ZMod n}
    (hk : k ∈ ZMod.cyclotomicCoset n q s) :
    absCosetLeader n q s ≤ k.val := by
  rw [absCosetLeader_def]
  exact Finset.min'_le _ _ (mem_absCosetValues.mpr ⟨k, hk, Or.inl rfl⟩)

/-- For every $k \in C_s$, the absolute coset leader of $C_s$ is at most $n - k.\mathrm{val}$. -/
theorem absCosetLeader_le_sub_val {n q : ℕ} [NeZero n] {s k : ZMod n}
    (hk : k ∈ ZMod.cyclotomicCoset n q s) :
    absCosetLeader n q s ≤ n - k.val := by
  rw [absCosetLeader_def]
  exact Finset.min'_le _ _ (mem_absCosetValues.mpr ⟨k, hk, Or.inr rfl⟩)

/-- For every $k \in C_s$, `absCosetLeader n q s ≤ min k.val (n - k.val)`. -/
theorem absCosetLeader_le_min_val {n q : ℕ} [NeZero n] {s k : ZMod n}
    (hk : k ∈ ZMod.cyclotomicCoset n q s) :
    absCosetLeader n q s ≤ min k.val (n - k.val) :=
  le_min (absCosetLeader_le_val hk) (absCosetLeader_le_sub_val hk)

/-- The absolute coset leader is attained as $k.\mathrm{val}$ or $n - k.\mathrm{val}$ for some
$k \in C_s$. -/
theorem exists_mem_cyclotomicCoset_val_eq_or_sub_eq_absCosetLeader (n q : ℕ) [NeZero n]
    (s : ZMod n) :
    ∃ k ∈ ZMod.cyclotomicCoset n q s,
      k.val = absCosetLeader n q s ∨ n - k.val = absCosetLeader n q s := by
  rw [absCosetLeader_def]
  exact mem_absCosetValues.mp (Finset.min'_mem _ _)

/-- The absolute coset leader equals the infimum of $\min(k.\mathrm{val}, n - k.\mathrm{val})$
over $k \in C_s$. -/
theorem absCosetLeader_eq_inf'_min (n q : ℕ) [NeZero n] (s : ZMod n) :
    absCosetLeader n q s =
      (ZMod.cyclotomicCoset n q s).inf' (ZMod.cyclotomicCoset_nonempty n q s)
        (fun k ↦ min k.val (n - k.val)) := by
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    exact fun k hk ↦ absCosetLeader_le_min_val hk
  · rcases exists_mem_cyclotomicCoset_val_eq_or_sub_eq_absCosetLeader n q s with
      ⟨k, hk, hval | hsub⟩
    · exact (Finset.inf'_le _ hk).trans (hval ▸ min_le_left _ _)
    · exact (Finset.inf'_le _ hk).trans (hsub ▸ min_le_right _ _)

/-- Lower-bound criterion for `absCosetLeader`: $b \le \mathrm{absCosetLeader}(n, q, s)$ if and
only if $b \le k.\mathrm{val}$ and $b \le n - k.\mathrm{val}$ for all $k \in C_s$. -/
theorem le_absCosetLeader_iff {n q : ℕ} [NeZero n] {s : ZMod n} {b : ℕ} :
    b ≤ absCosetLeader n q s ↔
      ∀ k ∈ ZMod.cyclotomicCoset n q s, b ≤ k.val ∧ b ≤ n - k.val := by
  rw [absCosetLeader_eq_inf'_min, Finset.le_inf'_iff]
  simp only [le_min_iff]

/-- The absolute coset leader of $C_s$ is at most its coset leader. -/
theorem absCosetLeader_le_cosetLeader (n q : ℕ) [NeZero n] (s : ZMod n) :
    absCosetLeader n q s ≤ cosetLeader n q s :=
  absCosetLeader_le_val (natCast_cosetLeader_mem_cyclotomicCoset n q s) |>.trans
    (by rw [ZMod.val_natCast_of_lt (cosetLeader_lt n q s)])

/-- Either `(absCosetLeader n q s : ZMod n)` or `-(absCosetLeader n q s : ZMod n)` lies in $C_s$. -/
theorem natCast_absCosetLeader_mem_or_neg_mem (n q : ℕ) [NeZero n] (s : ZMod n) :
    (absCosetLeader n q s : ZMod n) ∈ ZMod.cyclotomicCoset n q s ∨
      -(absCosetLeader n q s : ZMod n) ∈ ZMod.cyclotomicCoset n q s := by
  rcases exists_mem_cyclotomicCoset_val_eq_or_sub_eq_absCosetLeader n q s with
    ⟨k, hk, hval | hsub⟩
  · left
    simpa [← hval] using hk
  · right
    have hcast : ((n - k.val : ℕ) : ZMod n) = -k := by
      rw [Nat.cast_sub (le_of_lt k.val_lt), ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
    rw [← hsub, hcast, neg_neg]
    exact hk

/-- When $\gcd(q, n) = 1$, any member $t \in C_s$ has the same absolute coset leader as $s$. -/
theorem absCosetLeader_eq_of_mem {n q : ℕ} [NeZero n] (hcop : q.Coprime n) {s t : ZMod n}
    (ht : t ∈ ZMod.cyclotomicCoset n q s) :
    absCosetLeader n q t = absCosetLeader n q s := by
  simp only [absCosetLeader_def, absCosetValues_def, ZMod.cyclotomicCoset_eq_of_mem hcop ht]

private lemma min_val_neg (n : ℕ) [NeZero n] (k : ZMod n) :
    min (-k).val (n - (-k).val) = min k.val (n - k.val) := by
  by_cases hk : k = 0
  · subst hk; simp
  · have _ : NeZero k := ⟨hk⟩
    rw [ZMod.val_neg_of_ne_zero k]
    have hlt : k.val < n := k.val_lt
    have hsub : n - (n - k.val) = k.val := by omega
    rw [hsub, min_comm]

/-- Negating the generator preserves the absolute coset leader:
$\mathrm{absCosetLeader}(n, q, -s) = \mathrm{absCosetLeader}(n, q, s)$. -/
@[simp, grind =]
theorem absCosetLeader_neg (n q : ℕ) [NeZero n] (s : ZMod n) :
    absCosetLeader n q (-s) = absCosetLeader n q s := by
  rw [absCosetLeader_eq_inf'_min, absCosetLeader_eq_inf'_min]
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro k hk
    have hneg : -k ∈ ZMod.cyclotomicCoset n q (-s) := by
      rw [ZMod.cyclotomicCoset_neg]; exact Finset.mem_image_of_mem _ hk
    exact (Finset.inf'_le _ hneg).trans (by rw [min_val_neg])
  · rw [Finset.le_inf'_iff]
    intro k hk
    rw [ZMod.cyclotomicCoset_neg, Finset.mem_image] at hk
    rcases hk with ⟨x, hx, rfl⟩
    exact (Finset.inf'_le _ hx).trans (by rw [min_val_neg])

end CosetLeaders

section Proposition1

/-- Double-bound form of the absolute coset leader upper bound:
$2 \cdot \mathrm{absCosetLeader}(n, q, s) \le n$. -/
theorem two_mul_absCosetLeader_le (n q : ℕ) [NeZero n] (s : ZMod n) :
    2 * absCosetLeader n q s ≤ n := by
  have h1 : absCosetLeader n q s ≤ s.val :=
    absCosetLeader_le_val (ZMod.self_mem_cyclotomicCoset n q s)
  have h2 : absCosetLeader n q s ≤ n - s.val :=
    absCosetLeader_le_sub_val (ZMod.self_mem_cyclotomicCoset n q s)
  have hlt : s.val < n := s.val_lt
  omega

/-- For any $s \in \mathbb{Z}/n\mathbb{Z}$, the absolute coset leader of $C_s$ satisfies
$\mathrm{absCosetLeader}(n, q, s) \le n / 2$. -/
theorem absCosetLeader_le_half (n q : ℕ) [NeZero n] (s : ZMod n) :
    absCosetLeader n q s ≤ n / 2 := by
  have h := two_mul_absCosetLeader_le n q s
  omega

/-- When $\gcd(q, n) = 1$ and $-\delta \notin C_\delta$, the cosets $C_{-\delta}$ and $C_\delta$ are
disjoint. -/
theorem disjoint_cyclotomicCoset_neg_of_neg_notMem {n q : ℕ} [NeZero n] (hcop : q.Coprime n)
    {δ : ZMod n} (h : -δ ∉ ZMod.cyclotomicCoset n q δ) :
    Disjoint (ZMod.cyclotomicCoset n q (-δ)) (ZMod.cyclotomicCoset n q δ) := by
  rcases ZMod.cyclotomicCoset_eq_or_disjoint hcop (-δ) δ with heq | hdisj
  · exfalso; exact h ((ZMod.cyclotomicCoset_eq_iff_mem hcop).mp heq)
  · exact hdisj

/-- When $\gcd(q, n) = 1$ and $-\delta \notin C_\delta$, we have $C_{-\delta} \neq C_\delta$. -/
theorem cyclotomicCoset_neg_ne_of_neg_notMem {n q : ℕ} [NeZero n] (hcop : q.Coprime n)
    {δ : ZMod n} (h : -δ ∉ ZMod.cyclotomicCoset n q δ) :
    ZMod.cyclotomicCoset n q (-δ) ≠ ZMod.cyclotomicCoset n q δ :=
  fun heq ↦ h ((ZMod.cyclotomicCoset_eq_iff_mem hcop).mp heq)

/-- When $\gcd(q, n) = 1$ and $-\delta \notin C_\delta$, we have $C_{-\delta} \neq C_\delta$,
$|C_{-\delta}| = |C_\delta|$, and $C_{-\delta}$ has the same absolute coset leader as $C_\delta$. -/
theorem cyclotomicCoset_neg_ne_and_card_and_absCosetLeader {n q : ℕ} [NeZero n]
    (hcop : q.Coprime n) {δ : ZMod n} (h : -δ ∉ ZMod.cyclotomicCoset n q δ) :
    ZMod.cyclotomicCoset n q (-δ) ≠ ZMod.cyclotomicCoset n q δ ∧
      #(ZMod.cyclotomicCoset n q (-δ)) = #(ZMod.cyclotomicCoset n q δ) ∧
      absCosetLeader n q (-δ) = absCosetLeader n q δ :=
  ⟨cyclotomicCoset_neg_ne_of_neg_notMem hcop h,
    ZMod.card_cyclotomicCoset_neg n q δ,
    absCosetLeader_neg n q δ⟩

end Proposition1

section TernarySetup

/-- The ternary primitive BCH code length $n = 3^m - 1$. -/
def ternaryLen (m : ℕ) : ℕ := 3 ^ m - 1

/-- Definitional unfolding of `ternaryLen`. -/
lemma ternaryLen_def (m : ℕ) : ternaryLen m = 3 ^ m - 1 := by rfl

/-- The largest absolute coset leader $\delta_1 = (3^m - 1)/2$. -/
def delta1 (m : ℕ) : ℕ := (3 ^ m - 1) / 2

/-- Definitional unfolding of `delta1`. -/
lemma delta1_def (m : ℕ) : delta1 m = (3 ^ m - 1) / 2 := by rfl

/-- The second largest absolute coset leader $\delta_2 = (3^{m - 1} - 1)/4 + 3^{m - 2}$ for odd
$m \ge 3$. -/
def delta2Odd (m : ℕ) : ℕ := (3 ^ (m - 1) - 1) / 4 + 3 ^ (m - 2)

/-- Definitional unfolding of `delta2Odd`. -/
lemma delta2Odd_def (m : ℕ) : delta2Odd m = (3 ^ (m - 1) - 1) / 4 + 3 ^ (m - 2) := by rfl

/-- The second largest absolute coset leader $\delta_2 = (3^m - 1)/4$ for even $m \ge 2$. -/
def delta2Even (m : ℕ) : ℕ := (3 ^ m - 1) / 4

/-- Definitional unfolding of `delta2Even`. -/
lemma delta2Even_def (m : ℕ) : delta2Even m = (3 ^ m - 1) / 4 := by rfl

/-- The third largest absolute coset leader $\delta_3 = (3^m - 1)/5$ for $m \equiv 0 \pmod 4$
($m \ge 4$). -/
def delta3ModFourZero (m : ℕ) : ℕ := (3 ^ m - 1) / 5

/-- Definitional unfolding of `delta3ModFourZero`. -/
lemma delta3ModFourZero_def (m : ℕ) : delta3ModFourZero m = (3 ^ m - 1) / 5 := by rfl

/-- The third largest absolute coset leader
$\delta_3 = (3^{m - 6} - 1)/5 + 3^{m - 6} + 2 \cdot 3^{m - 5} + 2 \cdot 3^{m - 3} + 3^{m - 2}$
for $m \equiv 2 \pmod 4$ ($m \ge 6$). -/
def delta3ModFourTwo (m : ℕ) : ℕ :=
  (3 ^ (m - 6) - 1) / 5 + 3 ^ (m - 6) + 2 * 3 ^ (m - 5) + 2 * 3 ^ (m - 3) + 3 ^ (m - 2)

/-- Definitional unfolding of `delta3ModFourTwo`. -/
lemma delta3ModFourTwo_def (m : ℕ) :
    delta3ModFourTwo m =
      (3 ^ (m - 6) - 1) / 5 + 3 ^ (m - 6) + 2 * 3 ^ (m - 5) + 2 * 3 ^ (m - 3) + 3 ^ (m - 2) := by
  rfl

/-- For $m \ge 1$, $n = 3^m - 1 \ge 2$. -/
theorem two_le_ternaryLen {m : ℕ} (hm : 0 < m) : 2 ≤ ternaryLen m := by
  have hpow : 3 ^ 1 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm
  rw [ternaryLen_def]
  omega

/-- For $m \ge 1$, $0 < 3^m - 1$. -/
theorem ternaryLen_pos {m : ℕ} (hm : 0 < m) : 0 < ternaryLen m :=
  lt_of_lt_of_le (by decide) (two_le_ternaryLen hm)

/-- `NeZero (ternaryLen m)` instance when `[NeZero m]`. -/
instance instNeZeroTernaryLen (m : ℕ) [NeZero m] : NeZero (ternaryLen m) :=
  ⟨(ternaryLen_pos (NeZero.pos m)).ne'⟩

/-- `ternaryLen m + 1 = 3 ^ m` for every $m \in \mathbb{N}$. -/
@[simp, grind =]
theorem ternaryLen_add_one (m : ℕ) : ternaryLen m + 1 = 3 ^ m := by
  have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  rw [ternaryLen_def]
  omega

/-- `2 * delta1 m = ternaryLen m` for every $m \in \mathbb{N}$. -/
@[simp, grind =]
theorem two_mul_delta1 (m : ℕ) : 2 * delta1 m = ternaryLen m := by
  rw [delta1_def, ternaryLen_def]
  have hmod : 3 ^ m % 2 = 1 := by
    induction m with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  omega

/-- `delta1 m = ternaryLen m / 2`. -/
theorem delta1_eq_half (m : ℕ) : delta1 m = ternaryLen m / 2 := by rfl

/-- For $m \ge 1$, $0 < \delta_1$. -/
theorem delta1_pos {m : ℕ} (hm : 0 < m) : 0 < delta1 m := by
  have h1 := two_le_ternaryLen hm
  have h2 := two_mul_delta1 m
  omega

/-- For $m \ge 1$, $\delta_1 < 3^m - 1$. -/
theorem delta1_lt_ternaryLen {m : ℕ} (hm : 0 < m) : delta1 m < ternaryLen m := by
  have h1 := delta1_pos hm
  have h2 := two_mul_delta1 m
  omega

/-- $3$ is coprime to $n = 3^m - 1$ for every $m \ge 1$. -/
theorem coprime_three_ternaryLen {m : ℕ} (hm : 0 < m) : Nat.Coprime 3 (ternaryLen m) := by
  have hdvd : 3 ∣ ternaryLen m + 1 := by
    rw [ternaryLen_add_one]
    exact dvd_pow_self 3 hm.ne'
  rcases hdvd with ⟨k, hk⟩
  refine Nat.Coprime.symm (Nat.coprime_of_dvd' fun p _ h1 h2 ↦ ?_)
  have h3 : p ∣ 3 * k - ternaryLen m := Nat.dvd_sub (dvd_mul_of_dvd_left h2 k) h1
  have hsub : 3 * k - ternaryLen m = 1 := by omega
  rwa [hsub] at h3

/-- In `ZMod (ternaryLen m)`, $3^m = 1$. -/
theorem three_pow_eq_one_zmod_ternaryLen (m : ℕ) :
    (3 : ZMod (ternaryLen m)) ^ m = 1 := by
  have hcast :
      ((3 ^ m : ℕ) : ZMod (ternaryLen m)) = ((ternaryLen m + 1 : ℕ) : ZMod (ternaryLen m)) := by
    rw [ternaryLen_add_one]
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    at hcast
  exact hcast

end TernarySetup

section TentMap

/-- Symmetric residue weight $w(x) = \min(x.\mathrm{val}, n - x.\mathrm{val})$. -/
private def symVal (n : ℕ) (x : ZMod n) : ℕ := min x.val (n - x.val)

/-- The ternary tent map $T_n(w) = \min((3w) \bmod n, n - (3w) \bmod n)$ on $\{0, \dots, n/2\}$. -/
private def tent (n : ℕ) (w : ℕ) : ℕ := min ((3 * w) % n) (n - (3 * w) % n)

private lemma symVal_le_half (n : ℕ) (x : ZMod n) : symVal n x ≤ n / 2 := by
  dsimp [symVal]; omega

private lemma symVal_neg (n : ℕ) [NeZero n] (x : ZMod n) : symVal n (-x) = symVal n x :=
  min_val_neg n x

private lemma symVal_natCast_of_two_mul_le {n w : ℕ} [NeZero n] (hw : 2 * w ≤ n) :
    symVal n (w : ZMod n) = w := by
  have hpos : 0 < n := NeZero.pos n
  have hlt : w < n := by omega
  dsimp [symVal]
  rw [ZMod.val_natCast_of_lt hlt]
  omega

private lemma eq_natCast_or_neg_of_symVal_eq {n w : ℕ} [NeZero n] {x : ZMod n}
    (h : symVal n x = w) :
    x = (w : ZMod n) ∨ x = -(w : ZMod n) := by
  dsimp [symVal] at h
  have hlt : x.val < n := x.val_lt
  by_cases hle : x.val ≤ n - x.val
  · left
    have hval : x.val = w := by omega
    rw [← hval, ZMod.natCast_zmod_val]
  · right
    have hval : n - x.val = w := by omega
    rw [← hval, Nat.cast_sub (le_of_lt hlt), ZMod.natCast_self, zero_sub,
      ZMod.natCast_zmod_val, neg_neg]

private lemma val_mul_three_eq_mod (n : ℕ) (y : ZMod n) :
    (y * 3).val = (3 * y.val) % n := by
  change (y * ((3 : ℕ) : ZMod n)).val = (3 * y.val) % n
  rw [mul_comm, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]

private lemma symVal_mul_three (n : ℕ) [NeZero n] (x : ZMod n) :
    symVal n (x * 3) = tent n (symVal n x) := by
  by_cases hle : x.val ≤ n - x.val
  · have hsym : symVal n x = x.val := min_eq_left hle
    rw [hsym]
    dsimp [symVal, tent]
    rw [val_mul_three_eq_mod]
  · have hx0 : x ≠ 0 := by
      rintro rfl; simp at hle
    have _ : NeZero x := ⟨hx0⟩
    have hsym : symVal n x = (-x).val := by
      dsimp [symVal]
      rw [ZMod.val_neg_of_ne_zero x]
      exact min_eq_right (le_of_not_ge hle)
    rw [hsym, ← symVal_neg n (x * 3), ← neg_mul]
    dsimp [symVal, tent]
    rw [val_mul_three_eq_mod]

private lemma symVal_mul_three_pow (n : ℕ) [NeZero n] (x : ZMod n) (k : ℕ) :
    symVal n (x * (3 : ZMod n) ^ k) = (tent n)^[k] (symVal n x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mul_assoc, ih (x * 3), Function.iterate_succ_apply, symVal_mul_three]

private lemma iterate_tent_add_period {m : ℕ} (hm : 0 < m) (x : ZMod (ternaryLen m)) (k : ℕ) :
    (tent (ternaryLen m))^[k + m] (symVal (ternaryLen m) x) =
      (tent (ternaryLen m))^[k] (symVal (ternaryLen m) x) := by
  let _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  rw [← symVal_mul_three_pow, ← symVal_mul_three_pow, pow_add,
    three_pow_eq_one_zmod_ternaryLen, mul_one]

private lemma absCosetLeader_le_iterate_tent (n : ℕ) [NeZero n] (s : ZMod n) (k : ℕ) :
    absCosetLeader n 3 s ≤ (tent n)^[k] (symVal n s) := by
  rw [← symVal_mul_three_pow]
  exact absCosetLeader_le_min_val
    (ZMod.mul_pow_mem_cyclotomicCoset (ZMod.self_mem_cyclotomicCoset n 3 s) k)

private lemma iterate_tent_le_half (n : ℕ) [NeZero n] (s : ZMod n) (k : ℕ) :
    (tent n)^[k] (symVal n s) ≤ n / 2 := by
  rw [← symVal_mul_three_pow]
  exact symVal_le_half n _

private lemma mem_cyclotomicCoset_or_neg_of_iterate_tent_eq {m w : ℕ} (hm : 0 < m)
    {s : ZMod (ternaryLen m)} {k : ℕ}
    (hk : (tent (ternaryLen m))^[k] (symVal (ternaryLen m) s) = w) :
    s ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (w : ZMod (ternaryLen m)) ∨
      s ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 (-(w : ZMod (ternaryLen m))) := by
  let _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  rw [← symVal_mul_three_pow] at hk
  have hmem : s * (3 : ZMod (ternaryLen m)) ^ k ∈ ZMod.cyclotomicCoset (ternaryLen m) 3 s :=
    ZMod.mul_pow_mem_cyclotomicCoset (ZMod.self_mem_cyclotomicCoset _ 3 s) k
  rcases eq_natCast_or_neg_of_symVal_eq hk with hw | hw
  · left
    exact (ZMod.mem_cyclotomicCoset_comm (coprime_three_ternaryLen hm)).mp (hw ▸ hmem)
  · right
    exact (ZMod.mem_cyclotomicCoset_comm (coprime_three_ternaryLen hm)).mp (hw ▸ hmem)

private lemma tent_eq_sub_three_mul {n w : ℕ} (hw1 : n ≤ 6 * w) (hw2 : 3 * w ≤ n) :
    tent n w = n - 3 * w := by
  dsimp [tent]
  rcases eq_or_lt_of_le hw2 with heq | hlt
  · rw [heq, Nat.mod_self]; omega
  · rw [Nat.mod_eq_of_lt hlt]; omega

private lemma tent_eq_three_mul_sub {n w : ℕ} (hw1 : n ≤ 3 * w) (hw2 : 2 * w ≤ n) :
    tent n w = 3 * w - n := by
  dsimp [tent]
  by_cases hn : n = 0
  · subst hn; omega
  · have hmod : (3 * w) % n = 3 * w - n := by
      have h1 : 3 * w = (3 * w - n) + n := by omega
      have h2 : 3 * w - n < n := by omega
      calc (3 * w) % n = ((3 * w - n) + n) % n := by rw [← h1]
        _ = (3 * w - n) % n := Nat.add_mod_right _ _
        _ = 3 * w - n := Nat.mod_eq_of_lt h2
    rw [hmod]
    omega

/-- Orbit contraction above $n / 3$: if a periodic orbit of `tent (ternaryLen m)` stays strictly
above $n / 3$, then every point in the orbit equals $\delta_1 = n / 2$. -/
private lemma eq_delta1_of_forall_three_mul_gt {m : ℕ} (hm : 0 < m)
    {s : ZMod (ternaryLen m)} {j₀ : ℕ}
    (hgt : ∀ t : ℕ, ternaryLen m < 3 * (tent (ternaryLen m))^[j₀ + t] (symVal (ternaryLen m) s)) :
    (tent (ternaryLen m))^[j₀] (symVal (ternaryLen m) s) = delta1 m := by
  let _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have hstep : ∀ t : ℕ,
      delta1 m - (tent (ternaryLen m))^[j₀ + (t + 1)] (symVal (ternaryLen m) s) =
        3 * (delta1 m - (tent (ternaryLen m))^[j₀ + t] (symVal (ternaryLen m) s)) := by
    intro t
    have hw_le : (tent (ternaryLen m))^[j₀ + t] (symVal (ternaryLen m) s) ≤ delta1 m := by
      rw [delta1_eq_half]; exact iterate_tent_le_half (ternaryLen m) s (j₀ + t)
    have h2n := two_mul_delta1 m
    have h3w := hgt t
    have htent : tent (ternaryLen m) ((tent (ternaryLen m))^[j₀ + t] (symVal (ternaryLen m) s)) =
        3 * (tent (ternaryLen m))^[j₀ + t] (symVal (ternaryLen m) s) - ternaryLen m :=
      tent_eq_three_mul_sub (le_of_lt h3w) (by omega)
    have hsucc : j₀ + (t + 1) = (j₀ + t) + 1 := by omega
    rw [hsucc, Function.iterate_succ_apply', htent]
    omega
  have hpow : ∀ t : ℕ,
      delta1 m - (tent (ternaryLen m))^[j₀ + t] (symVal (ternaryLen m) s) =
        3 ^ t * (delta1 m - (tent (ternaryLen m))^[j₀] (symVal (ternaryLen m) s)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [hstep t, ih, pow_succ', mul_assoc]
  have hper := hpow m
  rw [iterate_tent_add_period hm s j₀] at hper
  have h3m : 1 < 3 ^ m := Nat.one_lt_pow hm.ne' (by decide)
  have hzero : delta1 m - (tent (ternaryLen m))^[j₀] (symVal (ternaryLen m) s) = 0 := by
    by_contra hne
    have hlt : 1 * (delta1 m - (tent (ternaryLen m))^[j₀] (symVal (ternaryLen m) s)) <
        3 ^ m * (delta1 m - (tent (ternaryLen m))^[j₀] (symVal (ternaryLen m) s)) :=
      Nat.mul_lt_mul_of_pos_right h3m (Nat.pos_of_ne_zero hne)
    omega
  have hw_le : (tent (ternaryLen m))^[j₀] (symVal (ternaryLen m) s) ≤ delta1 m := by
    rw [delta1_eq_half]; exact iterate_tent_le_half (ternaryLen m) s j₀
  omega

end TentMap

section Theorem31

/-- Negation fixes `(delta1 m : ZMod (ternaryLen m))`. -/
@[simp, grind =]
theorem neg_natCast_delta1 (m : ℕ) :
    -(delta1 m : ZMod (ternaryLen m)) = (delta1 m : ZMod (ternaryLen m)) := by
  rw [neg_eq_iff_add_eq_zero]
  have h : ((delta1 m + delta1 m : ℕ) : ZMod (ternaryLen m)) =
      ((ternaryLen m : ℕ) : ZMod (ternaryLen m)) := by
    congr 1
    have h2 := two_mul_delta1 m
    omega
  simpa using h

/-- Multiplication by $3$ fixes `(delta1 m : ZMod (ternaryLen m))`. -/
theorem natCast_delta1_mul_three (m : ℕ) :
    (delta1 m : ZMod (ternaryLen m)) * 3 = (delta1 m : ZMod (ternaryLen m)) := by
  calc (delta1 m : ZMod (ternaryLen m)) * 3
      = (delta1 m : ZMod (ternaryLen m)) + ((2 * delta1 m : ℕ) : ZMod (ternaryLen m)) := by
        push_cast; ring
    _ = (delta1 m : ZMod (ternaryLen m)) := by
        rw [two_mul_delta1, ZMod.natCast_self, add_zero]

/-- For $m \ge 1$ and $n = 3^m - 1$, $C_{\delta_1} = \{\delta_1\}$. -/
@[simp, grind =]
theorem cyclotomicCoset_delta1 {m : ℕ} (hm : 0 < m) :
    ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)) =
      {(delta1 m : ZMod (ternaryLen m))} := by
  let _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have hpow : ∀ k : ℕ,
      (delta1 m : ZMod (ternaryLen m)) * (3 : ZMod (ternaryLen m)) ^ k =
        (delta1 m : ZMod (ternaryLen m)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mul_assoc, natCast_delta1_mul_three, ih]
  ext x
  rw [ZMod.mem_cyclotomicCoset, Finset.mem_singleton]
  exact ⟨fun ⟨k, hk⟩ ↦ hk.trans (hpow k), fun hx ↦ ⟨0, by simp [hx]⟩⟩

/-- For $m \ge 1$ and $n = 3^m - 1$, $|C_{\delta_1}| = 1$. -/
@[grind =]
theorem card_cyclotomicCoset_delta1 {m : ℕ} (hm : 0 < m) :
    #(ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m))) = 1 := by
  rw [cyclotomicCoset_delta1 hm, Finset.card_singleton]

/-- For $m \ge 1$ and $n = 3^m - 1$, the absolute coset leader of $C_{\delta_1}$ is
$\delta_1 = (3^m - 1)/2$. -/
@[simp, grind =]
theorem absCosetLeader_delta1 {m : ℕ} (hm : 0 < m) :
    absCosetLeader (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)) = delta1 m := by
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  refine le_antisymm ?_ ?_
  · rw [delta1_eq_half]
    exact absCosetLeader_le_half (ternaryLen m) 3 _
  · rw [le_absCosetLeader_iff]
    intro k hk
    rw [cyclotomicCoset_delta1 hm, Finset.mem_singleton] at hk
    subst hk
    have hlt : delta1 m < ternaryLen m := delta1_lt_ternaryLen hm
    rw [ZMod.val_natCast_of_lt hlt]
    have h2 := two_mul_delta1 m
    omega

/-- For every $s \in \mathbb{Z}/(3^m - 1)\mathbb{Z}$,
$\mathrm{absCosetLeader}(3^m - 1, 3, s) \le \delta_1$. -/
theorem absCosetLeader_le_delta1 {m : ℕ} (hm : 0 < m) (s : ZMod (ternaryLen m)) :
    absCosetLeader (ternaryLen m) 3 s ≤ delta1 m := by
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  rw [delta1_eq_half]
  exact absCosetLeader_le_half (ternaryLen m) 3 s

/-- For $m \ge 1$ and $s \in \mathbb{Z}/(3^m - 1)\mathbb{Z}$ with $s \neq \delta_1$ (equivalently
$s \notin C_{\delta_1}$), $\mathrm{absCosetLeader}(3^m - 1, 3, s) < \delta_1$. -/
theorem absCosetLeader_lt_delta1 {m : ℕ} (hm : 0 < m) {s : ZMod (ternaryLen m)}
    (hs : s ≠ (delta1 m : ZMod (ternaryLen m))) :
    absCosetLeader (ternaryLen m) 3 s < delta1 m := by
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  refine lt_of_le_of_ne (absCosetLeader_le_delta1 hm s) fun heq ↦ hs ?_
  have h1 : delta1 m ≤ symVal (ternaryLen m) s :=
    heq ▸ absCosetLeader_le_iterate_tent (ternaryLen m) s 0
  have h2 : symVal (ternaryLen m) s ≤ delta1 m := by
    rw [delta1_eq_half]; exact symVal_le_half (ternaryLen m) s
  have hsym : symVal (ternaryLen m) s = delta1 m := le_antisymm h2 h1
  rcases eq_natCast_or_neg_of_symVal_eq hsym with h | h
  · exact h
  · rw [neg_natCast_delta1] at h; exact h

/-- For $q = 3$, $m \ge 1$, and $n = 3^m - 1$, $\delta_1 = (3^m - 1)/2$ is the unique largest
absolute coset leader among all $3$-cyclotomic cosets modulo $n$, with
$C_{\delta_1} = \{\delta_1\}$ and $|C_{\delta_1}| = 1$. -/
theorem theorem_3_1 {m : ℕ} (hm : 0 < m) :
    ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)) =
        {(delta1 m : ZMod (ternaryLen m))} ∧
      #(ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m))) = 1 ∧
      absCosetLeader (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)) = delta1 m ∧
      (∀ s : ZMod (ternaryLen m), absCosetLeader (ternaryLen m) 3 s ≤ delta1 m) ∧
      (∀ s : ZMod (ternaryLen m),
        s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)) →
          absCosetLeader (ternaryLen m) 3 s < delta1 m) := by
  refine ⟨cyclotomicCoset_delta1 hm, card_cyclotomicCoset_delta1 hm, absCosetLeader_delta1 hm,
    absCosetLeader_le_delta1 hm, fun s hs ↦ absCosetLeader_lt_delta1 hm ?_⟩
  rw [cyclotomicCoset_delta1 hm, Finset.mem_singleton] at hs
  exact hs

end Theorem31

section Theorem32

private lemma three_pow_mod_four_even {m : ℕ} (hm : Even m) : 3 ^ m % 4 = 1 := by
  rcases hm with ⟨k, rfl⟩
  have h9 : ∀ r : ℕ, 9 ^ r % 4 = 1 := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => rw [pow_succ, Nat.mul_mod, ih]
  have h2 : k + k = 2 * k := by omega
  rw [h2, pow_mul]
  exact h9 k

private lemma three_pow_mod_four_odd {m : ℕ} (hm : Odd m) : 3 ^ m % 4 = 3 := by
  rcases hm with ⟨k, rfl⟩
  rw [pow_add, pow_one, Nat.mul_mod, three_pow_mod_four_even (even_two_mul k)]

/-- For even $m$, `4 * delta2Even m = ternaryLen m`. -/
@[simp, grind =]
theorem four_mul_delta2Even {m : ℕ} (hm : Even m) : 4 * delta2Even m = ternaryLen m := by
  rw [delta2Even_def, ternaryLen_def]
  have hmod := three_pow_mod_four_even hm
  have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  omega

/-- `delta2Even m = ternaryLen m / 4`. -/
theorem delta2Even_eq_div_four (m : ℕ) : delta2Even m = ternaryLen m / 4 := by rfl

/-- For even $m \ge 2$, $0 < \delta_2$. -/
theorem delta2Even_pos {m : ℕ} (hm2 : 2 ≤ m) (hme : Even m) : 0 < delta2Even m := by
  have hpow : 3 ^ 2 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm2
  have h4 := four_mul_delta2Even hme
  rw [ternaryLen_def] at h4
  omega

/-- For even $m \ge 2$, $\delta_2 < \delta_1$. -/
theorem delta2Even_lt_delta1 {m : ℕ} (hm2 : 2 ≤ m) (hme : Even m) :
    delta2Even m < delta1 m := by
  have hpos := delta2Even_pos hm2 hme
  have h4 := four_mul_delta2Even hme
  have h2 := two_mul_delta1 m
  omega

/-- For even $m$, `(delta2Even m : ZMod n) * 3 = -(delta2Even m : ZMod n)`. -/
theorem natCast_delta2Even_mul_three {m : ℕ} (hme : Even m) :
    (delta2Even m : ZMod (ternaryLen m)) * 3 = -(delta2Even m : ZMod (ternaryLen m)) := by
  rw [eq_neg_iff_add_eq_zero]
  calc (delta2Even m : ZMod (ternaryLen m)) * 3 + (delta2Even m : ZMod (ternaryLen m))
      = ((4 * delta2Even m : ℕ) : ZMod (ternaryLen m)) := by push_cast; ring
    _ = 0 := by rw [four_mul_delta2Even hme, ZMod.natCast_self]

/-- For even $m \ge 2$ and $n = 3^m - 1$, $C_{\delta_2} = \{\delta_2, -\delta_2\}$
(where $-\delta_2 = n - \delta_2$). -/
theorem cyclotomicCoset_delta2Even {m : ℕ} (hm2 : 2 ≤ m) (hme : Even m) :
    ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m)) =
      {(delta2Even m : ZMod (ternaryLen m)), -(delta2Even m : ZMod (ternaryLen m))} := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have hpow : ∀ k : ℕ,
      (delta2Even m : ZMod (ternaryLen m)) * (3 : ZMod (ternaryLen m)) ^ k =
        (delta2Even m : ZMod (ternaryLen m)) ∨
      (delta2Even m : ZMod (ternaryLen m)) * (3 : ZMod (ternaryLen m)) ^ k =
        -(delta2Even m : ZMod (ternaryLen m)) := by
    intro k
    induction k with
    | zero => left; simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc]
      rcases ih with hk | hk
      · right; rw [hk, natCast_delta2Even_mul_three hme]
      · left; rw [hk, neg_mul, natCast_delta2Even_mul_three hme, neg_neg]
  ext x
  rw [ZMod.mem_cyclotomicCoset, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ hpow k, ?_⟩
  rintro (rfl | rfl)
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [natCast_delta2Even_mul_three hme]⟩

/-- For even $m \ge 2$, $(\delta_2 : \mathbb{Z}/n\mathbb{Z}) \neq
-(\delta_2 : \mathbb{Z}/n\mathbb{Z})$. -/
theorem natCast_delta2Even_ne_neg {m : ℕ} (hm2 : 2 ≤ m) (hme : Even m) :
    (delta2Even m : ZMod (ternaryLen m)) ≠ -(delta2Even m : ZMod (ternaryLen m)) := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  intro heq
  have hadd : ((2 * delta2Even m : ℕ) : ZMod (ternaryLen m)) = 0 := by
    have h1 : (delta2Even m : ZMod (ternaryLen m)) + (delta2Even m : ZMod (ternaryLen m)) = 0 :=
      add_eq_zero_iff_eq_neg.mpr heq
    calc ((2 * delta2Even m : ℕ) : ZMod (ternaryLen m))
        = (delta2Even m : ZMod (ternaryLen m)) + (delta2Even m : ZMod (ternaryLen m)) := by
          push_cast; ring
      _ = 0 := h1
  have hdvd : ternaryLen m ∣ 2 * delta2Even m := (ZMod.natCast_eq_zero_iff _ _).mp hadd
  have hpos : 0 < 2 * delta2Even m := by have := delta2Even_pos hm2 hme; omega
  have hle : ternaryLen m ≤ 2 * delta2Even m := Nat.le_of_dvd hpos hdvd
  have h4 := four_mul_delta2Even hme
  omega

/-- For even $m \ge 2$ and $n = 3^m - 1$, $|C_{\delta_2}| = 2$. -/
@[simp, grind =]
theorem card_cyclotomicCoset_delta2Even {m : ℕ} (hm2 : 2 ≤ m) (hme : Even m) :
    #(ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m))) = 2 := by
  rw [cyclotomicCoset_delta2Even hm2 hme, Finset.card_pair (natCast_delta2Even_ne_neg hm2 hme)]

/-- For even $m \ge 2$ and $n = 3^m - 1$, $\mathrm{absCosetLeader}(n, 3, \delta_2) = \delta_2$. -/
@[simp, grind =]
theorem absCosetLeader_delta2Even {m : ℕ} (hm2 : 2 ≤ m) (hme : Even m) :
    absCosetLeader (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m)) = delta2Even m := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have h4 := four_mul_delta2Even hme
  have hsym : symVal (ternaryLen m) (delta2Even m : ZMod (ternaryLen m)) = delta2Even m :=
    symVal_natCast_of_two_mul_le (by omega)
  refine le_antisymm ?_ ?_
  · exact (absCosetLeader_le_iterate_tent (ternaryLen m) _ 0).trans (le_of_eq hsym)
  · rw [le_absCosetLeader_iff]
    intro k hk
    rw [cyclotomicCoset_delta2Even hm2 hme, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact le_min_iff.mp (le_of_eq hsym.symm)
    · exact le_min_iff.mp (by rw [← symVal, symVal_neg, hsym])

/-- For even $m \ge 2$, $n = 3^m - 1$, and $s \in \mathbb{Z}/n\mathbb{Z}$ with
$s \notin C_{\delta_1}$ and $s \notin C_{\delta_2}$, $\mathrm{absCosetLeader}(n, 3, s) < \delta_2$.
-/
theorem absCosetLeader_lt_delta2Even {m : ℕ} (hm2 : 2 ≤ m) (hme : Even m)
    {s : ZMod (ternaryLen m)}
    (hs1 : s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)))
    (hs2 : s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m))) :
    absCosetLeader (ternaryLen m) 3 s < delta2Even m := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  by_contra! hge
  have h4n := four_mul_delta2Even hme
  have h2n := two_mul_delta1 m
  have hall_gt : ∀ j : ℕ, delta2Even m < (tent (ternaryLen m))^[j] (symVal (ternaryLen m) s) := by
    intro j
    have hle := hge.trans (absCosetLeader_le_iterate_tent (ternaryLen m) s j)
    refine lt_of_le_of_ne hle fun heq ↦ hs2 ?_
    rcases mem_cyclotomicCoset_or_neg_of_iterate_tent_eq hm heq.symm with h | h
    · exact h
    · have hmem : -(delta2Even m : ZMod (ternaryLen m)) ∈
          ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m)) := by
        rw [cyclotomicCoset_delta2Even hm2 hme]; simp
      rwa [ZMod.cyclotomicCoset_eq_of_mem (coprime_three_ternaryLen hm) hmem] at h
  have hall_3gt : ∀ t : ℕ,
      ternaryLen m < 3 * (tent (ternaryLen m))^[0 + t] (symVal (ternaryLen m) s) := by
    intro t
    have hw_gt : delta2Even m < (tent (ternaryLen m))^[0 + t] (symVal (ternaryLen m) s) :=
      hall_gt (0 + t)
    have hw_le : (tent (ternaryLen m))^[0 + t] (symVal (ternaryLen m) s) ≤ delta1 m := by
      rw [delta1_eq_half]; exact iterate_tent_le_half (ternaryLen m) s (0 + t)
    have hnext_gt : delta2Even m < (tent (ternaryLen m))^[0 + t + 1] (symVal (ternaryLen m) s) :=
      hall_gt (0 + t + 1)
    by_contra! h3le
    have htent : tent (ternaryLen m) ((tent (ternaryLen m))^[0 + t] (symVal (ternaryLen m) s)) =
        ternaryLen m - 3 * (tent (ternaryLen m))^[0 + t] (symVal (ternaryLen m) s) :=
      tent_eq_sub_three_mul (by omega) h3le
    rw [Function.iterate_succ_apply', htent] at hnext_gt
    omega
  have heq1 := eq_delta1_of_forall_three_mul_gt hm hall_3gt
  rcases mem_cyclotomicCoset_or_neg_of_iterate_tent_eq hm heq1 with h | h
  · exact hs1 h
  · rw [neg_natCast_delta1] at h; exact hs1 h

/-- For even $m \ge 2$ and $n = 3^m - 1$, $\delta_2 = (3^m - 1)/4$ is the second largest absolute
coset leader modulo $n$, with $C_{\delta_2} = \{\delta_2, n - \delta_2\}$ and
$|C_{\delta_2}| = 2$. -/
theorem theorem_3_2_2 {m : ℕ} (hm2 : 2 ≤ m) (hme : Even m) :
    ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m)) =
        {(delta2Even m : ZMod (ternaryLen m)),
          ((ternaryLen m - delta2Even m : ℕ) : ZMod (ternaryLen m))} ∧
      #(ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m))) = 2 ∧
      absCosetLeader (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m)) = delta2Even m ∧
      delta2Even m < delta1 m ∧
      (∀ s : ZMod (ternaryLen m),
        s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)) →
        s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Even m : ZMod (ternaryLen m)) →
          absCosetLeader (ternaryLen m) 3 s < delta2Even m) := by
  have h4 := four_mul_delta2Even hme
  have hsub : ((ternaryLen m - delta2Even m : ℕ) : ZMod (ternaryLen m)) =
      -(delta2Even m : ZMod (ternaryLen m)) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
  refine ⟨by rw [hsub, cyclotomicCoset_delta2Even hm2 hme],
    card_cyclotomicCoset_delta2Even hm2 hme,
    absCosetLeader_delta2Even hm2 hme,
    delta2Even_lt_delta1 hm2 hme,
    fun s hs1 hs2 ↦ absCosetLeader_lt_delta2Even hm2 hme hs1 hs2⟩

private lemma three_pow_eq_nine_mul_sub_two {m : ℕ} (hm2 : 2 ≤ m) :
    3 ^ m = 9 * 3 ^ (m - 2) := by
  have hm_eq : m = (m - 2) + 2 := by omega
  calc 3 ^ m = 3 ^ ((m - 2) + 2) := by rw [← hm_eq]
    _ = 3 ^ (m - 2) * 3 ^ 2 := pow_add 3 (m - 2) 2
    _ = 9 * 3 ^ (m - 2) := by ring

/-- For odd $m \ge 3$, `4 * delta2Odd m + 2 * 3 ^ (m - 2) = ternaryLen m`. -/
theorem four_mul_delta2Odd_add {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) :
    4 * delta2Odd m + 2 * 3 ^ (m - 2) = ternaryLen m := by
  rw [delta2Odd_def, ternaryLen_def]
  have hme1 : Even (m - 1) := by
    rcases hmo with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  have hmod := three_pow_mod_four_even hme1
  have hpow1 : 1 ≤ 3 ^ (m - 1) := Nat.one_le_pow (m - 1) 3 (by decide)
  have hdiv : 4 * ((3 ^ (m - 1) - 1) / 4) = 3 ^ (m - 1) - 1 := by omega
  have hm1 : 3 ^ (m - 1) = 3 * 3 ^ (m - 2) := by
    have heq : m - 1 = (m - 2) + 1 := by omega
    rw [heq, pow_succ']
  have hm0 := three_pow_eq_nine_mul_sub_two (by omega : 2 ≤ m)
  omega

/-- For odd $m \ge 3$, $\delta_2 < \delta_1$. -/
theorem delta2Odd_lt_delta1 {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) :
    delta2Odd m < delta1 m := by
  have h4 := four_mul_delta2Odd_add hm3 hmo
  have h2 := two_mul_delta1 m
  have hpow : 1 ≤ 3 ^ (m - 2) := Nat.one_le_pow (m - 2) 3 (by decide)
  omega

/-- Explicit integer representatives for the $m$ elements of $C_{\delta_2}$ when $m \ge 3$ is odd,
indexed by $j \in \{0, \dots, m - 1\}$ corresponding to $3^{j + 2} \delta_2 \bmod n$. -/
private def delta2OddOrbitVal (m j : ℕ) : ℕ :=
  if j = m - 1 then (7 * ternaryLen m - 2) / 12
  else if j % 2 = 1 then (ternaryLen m - 2 * 3 ^ j) / 4
  else (3 * ternaryLen m - 2 * 3 ^ j) / 4

private lemma ternaryLen_mod_four_odd {m : ℕ} (hmo : Odd m) : ternaryLen m % 4 = 2 := by
  rw [ternaryLen_def]
  have hmod := three_pow_mod_four_odd hmo
  have hpos : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  omega

private lemma two_mul_three_pow_lt_ternaryLen {m j : ℕ} (hj : j ≤ m - 2) (hm3 : 3 ≤ m) :
    2 * 3 ^ j < ternaryLen m := by
  have hpow : 3 ^ j ≤ 3 ^ (m - 2) := Nat.pow_le_pow_right (by decide) hj
  have hpos : 1 ≤ 3 ^ (m - 2) := Nat.one_le_pow (m - 2) 3 (by decide)
  have hm0 := three_pow_eq_nine_mul_sub_two (by omega : 2 ≤ m)
  rw [ternaryLen_def]
  omega

private lemma four_mul_delta2OddOrbitVal_even {m j : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m)
    (hj : j ≤ m - 2) (hje : j % 2 = 0) :
    4 * delta2OddOrbitVal m j + 2 * 3 ^ j = 3 * ternaryLen m := by
  have hne : j ≠ m - 1 := by omega
  have hmod_n := ternaryLen_mod_four_odd hmo
  have hjeven : Even j := Nat.even_iff.mpr hje
  have hmod_3j := three_pow_mod_four_even hjeven
  have hle := two_mul_three_pow_lt_ternaryLen hj hm3
  dsimp [delta2OddOrbitVal]
  split_ifs <;> omega

private lemma four_mul_delta2OddOrbitVal_odd {m j : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m)
    (hj : j ≤ m - 2) (hjo : j % 2 = 1) :
    4 * delta2OddOrbitVal m j + 2 * 3 ^ j = ternaryLen m := by
  have hne : j ≠ m - 1 := by omega
  have hmod_n := ternaryLen_mod_four_odd hmo
  have hjodd : Odd j := Nat.odd_iff.mpr hjo
  have hmod_3j := three_pow_mod_four_odd hjodd
  have hle := two_mul_three_pow_lt_ternaryLen hj hm3
  dsimp [delta2OddOrbitVal]
  split_ifs <;> omega

private lemma twelve_mul_delta2OddOrbitVal_last {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) :
    12 * delta2OddOrbitVal m (m - 1) = 7 * ternaryLen m - 2 := by
  have hval : delta2OddOrbitVal m (m - 1) = (7 * ternaryLen m - 2) / 12 := by
    simp [delta2OddOrbitVal]
  rw [hval]
  have hmod4 := ternaryLen_mod_four_odd hmo
  have hmod3 : (ternaryLen m + 1) % 3 = 0 := by
    rw [ternaryLen_add_one]
    exact Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 3 (by omega))
  have hn_ge : 26 ≤ ternaryLen m := by
    have hpow : 3 ^ 3 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm3
    rw [ternaryLen_def]; omega
  omega

private lemma delta2OddOrbitVal_last_eq_delta2Odd_mul_three {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) :
    delta2OddOrbitVal m (m - 1) = 3 * delta2Odd m := by
  have h12 := twelve_mul_delta2OddOrbitVal_last hm3 hmo
  have h4 := four_mul_delta2Odd_add hm3 hmo
  have hm0 : ternaryLen m + 1 = 9 * 3 ^ (m - 2) := by
    rw [ternaryLen_add_one]
    exact three_pow_eq_nine_mul_sub_two (by omega)
  have hlin : 12 * delta2OddOrbitVal m (m - 1) = 12 * (3 * delta2Odd m) := by
    have hn_ge : 26 ≤ ternaryLen m := by
      have hpow : 3 ^ 3 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm3
      rw [ternaryLen_def]; omega
    zify [show 2 ≤ 7 * ternaryLen m by omega]
    zify [show 2 ≤ 7 * ternaryLen m by omega] at h12 h4 hm0
    linarith [h12, h4, hm0]
  exact Nat.eq_of_mul_eq_mul_left (by decide) hlin

private lemma delta2OddOrbitVal_lt_ternaryLen {m j : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m)
    (hj : j < m) :
    delta2OddOrbitVal m j < ternaryLen m := by
  have hn_ge : 26 ≤ ternaryLen m := by
    have hpow : 3 ^ 3 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm3
    rw [ternaryLen_def]; omega
  by_cases hjlast : j = m - 1
  · subst hjlast
    have h12 := twelve_mul_delta2OddOrbitVal_last hm3 hmo
    omega
  · have hjle : j ≤ m - 2 := by omega
    have hpos : 0 < 3 ^ j := by positivity
    by_cases hjo : j % 2 = 1
    · have h4 := four_mul_delta2OddOrbitVal_odd hm3 hmo hjle hjo
      omega
    · have hje : j % 2 = 0 := by omega
      have h4 := four_mul_delta2OddOrbitVal_even hm3 hmo hjle hje
      omega

private lemma natCast_delta2OddOrbitVal_eq_pow {m j : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m)
    (hj : j < m) :
    (delta2OddOrbitVal m j : ZMod (ternaryLen m)) =
      (delta2Odd m : ZMod (ternaryLen m)) * (3 : ZMod (ternaryLen m)) ^ (j + 2) := by
  have hstep_last :
      (delta2OddOrbitVal m (m - 1) : ZMod (ternaryLen m)) =
        (delta2Odd m : ZMod (ternaryLen m)) * 3 := by
    rw [delta2OddOrbitVal_last_eq_delta2Odd_mul_three hm3 hmo, Nat.cast_mul, Nat.cast_ofNat,
      mul_comm]
  by_cases hjlast : j = m - 1
  · subst hjlast
    rw [show m - 1 + 2 = m + 1 by omega, pow_add, pow_one,
      three_pow_eq_one_zmod_ternaryLen, one_mul]
    exact hstep_last
  · have hjle : j ≤ m - 2 := by omega
    induction j with
    | zero =>
      have h0 : 4 * delta2OddOrbitVal m 0 + 2 = 3 * ternaryLen m := by
        simpa using four_mul_delta2OddOrbitVal_even hm3 hmo hjle rfl
      have hlast := twelve_mul_delta2OddOrbitVal_last hm3 hmo
      have hn_ge : 26 ≤ ternaryLen m := by
        have hpow : 3 ^ 3 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm3
        rw [ternaryLen_def]; omega
      have hlin : 4 * (3 * delta2OddOrbitVal m (m - 1)) =
          4 * (delta2OddOrbitVal m 0 + ternaryLen m) := by
        zify
        zify [show 2 ≤ 7 * ternaryLen m by omega] at h0 hlast
        linarith [h0, hlast]
      have hrel : 3 * delta2OddOrbitVal m (m - 1) =
          delta2OddOrbitVal m 0 + ternaryLen m :=
        Nat.eq_of_mul_eq_mul_left (by decide) hlin
      have hcast :
          ((3 * delta2OddOrbitVal m (m - 1) : ℕ) : ZMod (ternaryLen m)) =
            ((delta2OddOrbitVal m 0 + ternaryLen m : ℕ) : ZMod (ternaryLen m)) := by
        rw [hrel]
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, ZMod.natCast_self, add_zero] at hcast
      calc (delta2OddOrbitVal m 0 : ZMod (ternaryLen m))
          = 3 * (delta2OddOrbitVal m (m - 1) : ZMod (ternaryLen m)) := hcast.symm
        _ = 3 * ((delta2Odd m : ZMod (ternaryLen m)) * 3) := by rw [hstep_last]
        _ = (delta2Odd m : ZMod (ternaryLen m)) * (3 : ZMod (ternaryLen m)) ^ 2 := by ring
    | succ k ih =>
      have hkle : k ≤ m - 2 := by omega
      have hklt : k < m := by omega
      have hprev := ih hklt (by omega) hkle
      have hstep :
          (delta2OddOrbitVal m (k + 1) : ZMod (ternaryLen m)) =
            (delta2OddOrbitVal m k : ZMod (ternaryLen m)) * 3 := by
        by_cases hko : k % 2 = 1
        · have hk1e : (k + 1) % 2 = 0 := by omega
          have h1 := four_mul_delta2OddOrbitVal_odd hm3 hmo hkle hko
          have h2 := four_mul_delta2OddOrbitVal_even hm3 hmo hjle hk1e
          have hrel : 3 * delta2OddOrbitVal m k = delta2OddOrbitVal m (k + 1) := by
            rw [pow_succ'] at h2; omega
          have hcast :
              ((3 * delta2OddOrbitVal m k : ℕ) : ZMod (ternaryLen m)) =
                (delta2OddOrbitVal m (k + 1) : ZMod (ternaryLen m)) := by rw [hrel]
          rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm] at hcast
          exact hcast.symm
        · have hke : k % 2 = 0 := by omega
          have hk1o : (k + 1) % 2 = 1 := by omega
          have h1 := four_mul_delta2OddOrbitVal_even hm3 hmo hkle hke
          have h2 := four_mul_delta2OddOrbitVal_odd hm3 hmo hjle hk1o
          have hrel : 3 * delta2OddOrbitVal m k =
              delta2OddOrbitVal m (k + 1) + 2 * ternaryLen m := by
            rw [pow_succ'] at h2; omega
          have hcast :
              ((3 * delta2OddOrbitVal m k : ℕ) : ZMod (ternaryLen m)) =
                ((delta2OddOrbitVal m (k + 1) + 2 * ternaryLen m : ℕ) : ZMod (ternaryLen m)) := by
            rw [hrel]
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
            mul_zero, add_zero, mul_comm] at hcast
          exact hcast.symm
      rw [hstep, hprev, mul_assoc, ← pow_succ, show k + 2 + 1 = k + 1 + 2 by omega]

private lemma cyclotomicCoset_delta2Odd_eq_image {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) :
    ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Odd m : ZMod (ternaryLen m)) =
      (Finset.range m).image (fun j ↦ (delta2OddOrbitVal m j : ZMod (ternaryLen m))) := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  ext x
  rw [ZMod.mem_cyclotomicCoset, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    let j := (k + m - 2) % m
    have hj : j < m := Nat.mod_lt _ hm
    refine ⟨j, Finset.mem_range.mpr hj, ?_⟩
    rw [natCast_delta2OddOrbitVal_eq_pow hm3 hmo hj]
    have hmod : (j + 2) % m = k % m := by
      have h1 : j + 2 = (k + m - 2) % m + 2 := rfl
      have h2 : (k + m - 2) + 2 = k + m := by omega
      calc (j + 2) % m = ((k + m - 2) % m + 2 % m) % m := by
            conv_lhs => rw [h1, ← Nat.add_mod_mod]
        _ = ((k + m - 2) + 2) % m := (Nat.add_mod _ _ _).symm
        _ = (k + m) % m := by rw [h2]
        _ = k % m := Nat.add_mod_right k m
    have hpow_mod : ∀ a : ℕ,
        ((3 : ℕ) : ZMod (ternaryLen m)) ^ a = ((3 : ℕ) : ZMod (ternaryLen m)) ^ (a % m) := by
      intro a
      conv_lhs => rw [← Nat.mod_add_div a m]
      rw [pow_add, pow_mul, Nat.cast_ofNat, three_pow_eq_one_zmod_ternaryLen, one_pow, mul_one]
    change (delta2Odd m : ZMod (ternaryLen m)) * ((3 : ℕ) : ZMod (ternaryLen m)) ^ (j + 2) =
      (delta2Odd m : ZMod (ternaryLen m)) * ((3 : ℕ) : ZMod (ternaryLen m)) ^ k
    rw [hpow_mod (j + 2), hpow_mod k, hmod]
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j + 2, natCast_delta2OddOrbitVal_eq_pow hm3 hmo (Finset.mem_range.mp hj)⟩

private lemma delta2OddOrbitVal_last_ne_even {m k : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m)
    (hk : k ≤ m - 2) (hke : k % 2 = 0) :
    delta2OddOrbitVal m (m - 1) ≠ delta2OddOrbitVal m k := by
  intro heq
  have h12 := twelve_mul_delta2OddOrbitVal_last hm3 hmo
  have h4 := four_mul_delta2OddOrbitVal_even hm3 hmo hk hke
  have hlt := two_mul_three_pow_lt_ternaryLen hk hm3
  have h12k : 12 * delta2OddOrbitVal m k = 9 * ternaryLen m - 6 * 3 ^ k := by omega
  have hlin : (7 * ternaryLen m - 2) + 6 * 3 ^ k = 9 * ternaryLen m := by
    zify [show 2 ≤ 7 * ternaryLen m by omega, show 6 * 3 ^ k ≤ 9 * ternaryLen m by omega]
    zify [show 2 ≤ 7 * ternaryLen m by omega,
      show 6 * 3 ^ k ≤ 9 * ternaryLen m by omega] at h12 h12k
    linarith [heq, h12, h12k]
  have hpow_k : 3 * 3 ^ k = ternaryLen m + 1 := by omega
  have hpow3 : 3 ^ (k + 1) = 3 ^ m := by rw [pow_succ', hpow_k, ternaryLen_add_one]
  have hk1 : k + 1 = m := Nat.pow_right_injective (by decide) hpow3
  omega

private lemma delta2OddOrbitVal_injOn {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) :
    Set.InjOn (fun j ↦ (delta2OddOrbitVal m j : ZMod (ternaryLen m))) (Finset.range m) := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  have hvi := ZMod.val_natCast_of_lt (delta2OddOrbitVal_lt_ternaryLen hm3 hmo hi)
  have hvj := ZMod.val_natCast_of_lt (delta2OddOrbitVal_lt_ternaryLen hm3 hmo hj)
  have heq : delta2OddOrbitVal m i = delta2OddOrbitVal m j := by
    have hval : (delta2OddOrbitVal m i : ZMod (ternaryLen m)).val =
        (delta2OddOrbitVal m j : ZMod (ternaryLen m)).val := congr_arg ZMod.val hij
    rwa [hvi, hvj] at hval
  by_cases hil : i = m - 1
  · by_cases hjl : j = m - 1
    · omega
    · exfalso; subst hil
      have hjle : j ≤ m - 2 := by omega
      by_cases hjo : j % 2 = 1
      · have h12 := twelve_mul_delta2OddOrbitVal_last hm3 hmo
        have h4 := four_mul_delta2OddOrbitVal_odd hm3 hmo hjle hjo
        have hpos : 0 < 3 ^ j := by positivity
        omega
      · exact delta2OddOrbitVal_last_ne_even hm3 hmo hjle (by omega) heq
  · by_cases hjl : j = m - 1
    · exfalso; subst hjl
      have hile : i ≤ m - 2 := by omega
      by_cases hio : i % 2 = 1
      · have h12 := twelve_mul_delta2OddOrbitVal_last hm3 hmo
        have h4 := four_mul_delta2OddOrbitVal_odd hm3 hmo hile hio
        have hpos : 0 < 3 ^ i := by positivity
        omega
      · exact delta2OddOrbitVal_last_ne_even hm3 hmo hile (by omega) heq.symm
    · have hile : i ≤ m - 2 := by omega
      have hjle : j ≤ m - 2 := by omega
      by_cases hio : i % 2 = 1 <;> by_cases hjo : j % 2 = 1
      · have h4i := four_mul_delta2OddOrbitVal_odd hm3 hmo hile hio
        have h4j := four_mul_delta2OddOrbitVal_odd hm3 hmo hjle hjo
        exact Nat.pow_right_injective (by decide) (by omega : 3 ^ i = 3 ^ j)
      · have h4i := four_mul_delta2OddOrbitVal_odd hm3 hmo hile hio
        have h4j := four_mul_delta2OddOrbitVal_even hm3 hmo hjle (by omega)
        have hlt := two_mul_three_pow_lt_ternaryLen hjle hm3; omega
      · have h4i := four_mul_delta2OddOrbitVal_even hm3 hmo hile (by omega)
        have h4j := four_mul_delta2OddOrbitVal_odd hm3 hmo hjle hjo
        have hlt := two_mul_three_pow_lt_ternaryLen hile hm3; omega
      · have h4i := four_mul_delta2OddOrbitVal_even hm3 hmo hile (by omega)
        have h4j := four_mul_delta2OddOrbitVal_even hm3 hmo hjle (by omega)
        exact Nat.pow_right_injective (by decide) (by omega : 3 ^ i = 3 ^ j)

/-- For odd $m \ge 3$ and $n = 3^m - 1$, $|C_{\delta_2}| = m$. -/
@[simp, grind =]
theorem card_cyclotomicCoset_delta2Odd {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) :
    #(ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Odd m : ZMod (ternaryLen m))) = m := by
  rw [cyclotomicCoset_delta2Odd_eq_image hm3 hmo,
    Finset.card_image_of_injOn (delta2OddOrbitVal_injOn hm3 hmo), Finset.card_range]

/-- For odd $m \ge 3$ and $n = 3^m - 1$, $|C_{-\delta_2}| = m$. -/
@[simp, grind =]
theorem card_cyclotomicCoset_neg_delta2Odd {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) :
    #(ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta2Odd m : ZMod (ternaryLen m)))) = m := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  rw [ZMod.card_cyclotomicCoset_neg, card_cyclotomicCoset_delta2Odd hm3 hmo]

private lemma neg_delta2Odd_notMem {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) :
    -(delta2Odd m : ZMod (ternaryLen m)) ∉
      ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Odd m : ZMod (ternaryLen m)) := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  rw [cyclotomicCoset_delta2Odd_eq_image hm3 hmo, Finset.mem_image]
  rintro ⟨j, hj, heq⟩
  rw [Finset.mem_range] at hj
  have hadd : ((delta2OddOrbitVal m j + delta2Odd m : ℕ) : ZMod (ternaryLen m)) = 0 := by
    rw [Nat.cast_add, heq, neg_add_cancel]
  have hdvd : ternaryLen m ∣ delta2OddOrbitVal m j + delta2Odd m :=
    (ZMod.natCast_eq_zero_iff _ _).mp hadd
  have hlt1 := delta2OddOrbitVal_lt_ternaryLen hm3 hmo hj
  have h4d := four_mul_delta2Odd_add hm3 hmo
  have hm0 : ternaryLen m + 1 = 9 * 3 ^ (m - 2) := by
    rw [ternaryLen_add_one]; exact three_pow_eq_nine_mul_sub_two (by omega)
  have hd_pos : 0 < delta2Odd m := by
    have hpow : 3 ^ 3 ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) hm3
    rw [ternaryLen_def] at hm0 h4d; omega
  have hsum_eq : delta2OddOrbitVal m j + delta2Odd m = ternaryLen m := by
    rcases hdvd with ⟨c, hc⟩
    have hc1 : c = 1 := by
      by_contra hne
      rcases (by omega : c = 0 ∨ 2 ≤ c) with rfl | hc2
      · omega
      · have := Nat.mul_le_mul_left (ternaryLen m) hc2; omega
    exact hc.trans (by rw [hc1, mul_one])
  by_cases hjlast : j = m - 1
  · subst hjlast
    have h12 := twelve_mul_delta2OddOrbitVal_last hm3 hmo
    have hpow : 1 ≤ 3 ^ (m - 2) := Nat.one_le_pow (m - 2) 3 (by decide)
    omega
  · have hjle : j ≤ m - 2 := by omega
    by_cases hjo : j % 2 = 1
    · have h4j := four_mul_delta2OddOrbitVal_odd hm3 hmo hjle hjo
      have hpos : 0 < 3 ^ j := by positivity
      omega
    · have h4j := four_mul_delta2OddOrbitVal_even hm3 hmo hjle (by omega)
      have hjeq : j = m - 2 :=
        Nat.pow_right_injective (by decide) (by omega : 3 ^ j = 3 ^ (m - 2))
      rcases hmo with ⟨r, rfl⟩; omega

/-- For odd $m \ge 3$, $C_{\delta_2}$ and $C_{-\delta_2}$ are disjoint. -/
theorem disjoint_cyclotomicCoset_delta2Odd {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) :
    Disjoint
      (ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Odd m : ZMod (ternaryLen m)))
      (ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta2Odd m : ZMod (ternaryLen m)))) := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  exact (disjoint_cyclotomicCoset_neg_of_neg_notMem (coprime_three_ternaryLen hm)
    (neg_delta2Odd_notMem hm3 hmo)).symm

/-- For odd $m \ge 3$, $C_{\delta_2} \neq C_{-\delta_2}$. -/
theorem cyclotomicCoset_delta2Odd_ne_neg {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) :
    ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Odd m : ZMod (ternaryLen m)) ≠
      ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta2Odd m : ZMod (ternaryLen m))) := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  exact (cyclotomicCoset_neg_ne_of_neg_notMem (coprime_three_ternaryLen hm)
    (neg_delta2Odd_notMem hm3 hmo)).symm

/-- For odd $m \ge 3$ and $n = 3^m - 1$, $\mathrm{absCosetLeader}(n, 3, \delta_2) = \delta_2$. -/
@[simp, grind =]
theorem absCosetLeader_delta2Odd {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) :
    absCosetLeader (ternaryLen m) 3 (delta2Odd m : ZMod (ternaryLen m)) = delta2Odd m := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  have h4d := four_mul_delta2Odd_add hm3 hmo
  have hsym : symVal (ternaryLen m) (delta2Odd m : ZMod (ternaryLen m)) = delta2Odd m :=
    symVal_natCast_of_two_mul_le (by omega)
  refine le_antisymm ?_ ?_
  · exact (absCosetLeader_le_iterate_tent (ternaryLen m) _ 0).trans (le_of_eq hsym)
  · rw [le_absCosetLeader_iff]
    intro k hk
    rw [cyclotomicCoset_delta2Odd_eq_image hm3 hmo, Finset.mem_image] at hk
    rcases hk with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    rw [ZMod.val_natCast_of_lt (delta2OddOrbitVal_lt_ternaryLen hm3 hmo hj)]
    by_cases hjlast : j = m - 1
    · subst hjlast
      have h12 := twelve_mul_delta2OddOrbitVal_last hm3 hmo
      omega
    · have hjle : j ≤ m - 2 := by omega
      have hpow : 3 ^ j ≤ 3 ^ (m - 2) := Nat.pow_le_pow_right (by decide) hjle
      by_cases hjo : j % 2 = 1
      · have h4j := four_mul_delta2OddOrbitVal_odd hm3 hmo hjle hjo
        omega
      · have hje : j % 2 = 0 := by omega
        have h4j := four_mul_delta2OddOrbitVal_even hm3 hmo hjle hje
        omega

/-- For odd $m \ge 3$ and $n = 3^m - 1$, $\mathrm{absCosetLeader}(n, 3, -\delta_2) = \delta_2$. -/
@[simp, grind =]
theorem absCosetLeader_neg_delta2Odd {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) :
    absCosetLeader (ternaryLen m) 3 (-(delta2Odd m : ZMod (ternaryLen m))) = delta2Odd m := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  rw [absCosetLeader_neg, absCosetLeader_delta2Odd hm3 hmo]

/-- For odd $m \ge 3$, $n = 3^m - 1$, and $s \in \mathbb{Z}/n\mathbb{Z}$ with
$s \notin C_{\delta_1}$, $s \notin C_{\delta_2}$, and $s \notin C_{-\delta_2}$,
$\mathrm{absCosetLeader}(n, 3, s) < \delta_2$. -/
theorem absCosetLeader_lt_delta2Odd {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m)
    {s : ZMod (ternaryLen m)}
    (hs1 : s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)))
    (hs2 : s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Odd m : ZMod (ternaryLen m)))
    (hs2n : s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (-(delta2Odd m : ZMod (ternaryLen m)))) :
    absCosetLeader (ternaryLen m) 3 s < delta2Odd m := by
  have hm : 0 < m := by omega
  have _ : NeZero (ternaryLen m) := ⟨(ternaryLen_pos hm).ne'⟩
  by_contra! hge
  have h4d := four_mul_delta2Odd_add hm3 hmo
  have h2n := two_mul_delta1 m
  have hmod4 := ternaryLen_mod_four_odd hmo
  have hm0 : ternaryLen m + 1 = 9 * 3 ^ (m - 2) := by
    rw [ternaryLen_add_one]
    exact three_pow_eq_nine_mul_sub_two (by omega)
  have hpow_pos : 1 ≤ 3 ^ (m - 2) := Nat.one_le_pow (m - 2) 3 (by decide)
  have hall_gt : ∀ j : ℕ, delta2Odd m < (tent (ternaryLen m))^[j] (symVal (ternaryLen m) s) := by
    intro j
    have hle := hge.trans (absCosetLeader_le_iterate_tent (ternaryLen m) s j)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    rcases mem_cyclotomicCoset_or_neg_of_iterate_tent_eq hm heq.symm with h | h
    · exact hs2 h
    · exact hs2n h
  have hex_lt : ∃ j₀ : ℕ,
      12 * (tent (ternaryLen m))^[j₀] (symVal (ternaryLen m) s) < 5 * ternaryLen m := by
    by_contra! hall_big
    have hall_3gt : ∀ t : ℕ,
        ternaryLen m < 3 * (tent (ternaryLen m))^[0 + t] (symVal (ternaryLen m) s) := by
      intro t
      have hbig := hall_big (0 + t)
      have hn_pos := ternaryLen_pos hm
      omega
    have heq1 := eq_delta1_of_forall_three_mul_gt hm hall_3gt
    rcases mem_cyclotomicCoset_or_neg_of_iterate_tent_eq hm heq1 with h | h
    · exact hs1 h
    · rw [neg_natCast_delta1] at h; exact hs1 h
  rcases hex_lt with ⟨j₀, hj₀⟩
  have hstay_and_alt : ∀ t : ℕ,
      12 * (tent (ternaryLen m))^[j₀ + t] (symVal (ternaryLen m) s) < 5 * ternaryLen m ∧
      ((4 * (tent (ternaryLen m))^[j₀ + t] (symVal (ternaryLen m) s) < ternaryLen m ↔
        4 * (tent (ternaryLen m))^[j₀] (symVal (ternaryLen m) s) < ternaryLen m) ↔ Even t) := by
    intro t
    induction t with
    | zero => simp [hj₀]
    | succ t ih =>
      rcases ih with ⟨hlt_5n, halt⟩
      set w := (tent (ternaryLen m))^[j₀ + t] (symVal (ternaryLen m) s)
      have hw_gt : delta2Odd m < w := hall_gt (j₀ + t)
      have hsucc : j₀ + (t + 1) = (j₀ + t) + 1 := by omega
      have hw_next : (tent (ternaryLen m))^[j₀ + (t + 1)] (symVal (ternaryLen m) s) =
          tent (ternaryLen m) w := by
        rw [hsucc, Function.iterate_succ_apply']
      have h4ne : 4 * w ≠ ternaryLen m := by omega
      by_cases h4lt : 4 * w < ternaryLen m
      · have htent : tent (ternaryLen m) w = ternaryLen m - 3 * w :=
          tent_eq_sub_three_mul (by omega) (by omega)
        have hnext_lt : 12 * tent (ternaryLen m) w < 5 * ternaryLen m := by
          rw [htent]; omega
        have hnext_4gt : ¬ (4 * tent (ternaryLen m) w < ternaryLen m) := by
          rw [htent]; omega
        rw [hw_next]
        refine ⟨hnext_lt, ?_⟩
        rw [Nat.even_add_one]
        constructor
        · intro hiff
          have h0_gt : ¬ (4 * (tent (ternaryLen m))^[j₀] (symVal (ternaryLen m) s) <
              ternaryLen m) := fun h0 ↦ hnext_4gt (hiff.mpr h0)
          exact fun hev ↦ h0_gt ((halt.mpr hev).mp h4lt)
        · intro hnev
          have h0_gt : ¬ (4 * (tent (ternaryLen m))^[j₀] (symVal (ternaryLen m) s) <
              ternaryLen m) := fun h0 ↦ hnev (halt.mp ⟨fun _ ↦ h0, fun _ ↦ h4lt⟩)
          exact ⟨fun h ↦ False.elim (hnext_4gt h), fun h0 ↦ False.elim (h0_gt h0)⟩
      · have h4gt : ternaryLen m < 4 * w := by omega
        have hnext_4lt : 4 * tent (ternaryLen m) w < ternaryLen m := by
          by_cases h3le : 3 * w ≤ ternaryLen m
          · have htent := tent_eq_sub_three_mul (by omega) h3le
            rw [htent]; omega
          · have hw_le : w ≤ delta1 m := by
              rw [delta1_eq_half]; exact iterate_tent_le_half (ternaryLen m) s (j₀ + t)
            have h2w : 2 * w ≤ ternaryLen m := by omega
            have h3w : ternaryLen m ≤ 3 * w := by omega
            have htent := tent_eq_three_mul_sub h3w h2w
            rw [htent]; omega
        have hnext_lt : 12 * tent (ternaryLen m) w < 5 * ternaryLen m := by omega
        rw [hw_next]
        refine ⟨hnext_lt, ?_⟩
        rw [Nat.even_add_one]
        constructor
        · intro hiff
          have h0_lt : 4 * (tent (ternaryLen m))^[j₀] (symVal (ternaryLen m) s) < ternaryLen m :=
            hiff.mp hnext_4lt
          exact fun hev ↦ h4lt ((halt.mpr hev).mpr h0_lt)
        · intro hnev
          have h0_lt : 4 * (tent (ternaryLen m))^[j₀] (symVal (ternaryLen m) s) < ternaryLen m := by
            by_contra h0_nlt
            exact hnev (halt.mp ⟨fun h ↦ False.elim (h4lt h), fun h ↦ False.elim (h0_nlt h)⟩)
          exact ⟨fun _ ↦ h0_lt, fun _ ↦ hnext_4lt⟩
  have hper := (hstay_and_alt m).2
  rw [iterate_tent_add_period hm s j₀] at hper
  have hevm : Even m := hper.mp Iff.rfl
  exact (Nat.not_even_iff_odd.mpr hmo) hevm

/-- For odd $m \ge 3$ and $n = 3^m - 1$, $\delta_2 = (3^{m - 1} - 1)/4 + 3^{m - 2}$ is the second
largest absolute coset leader modulo $n$, with $C_{\delta_2} \neq C_{n - \delta_2}$ and
$|C_{\delta_2}| = |C_{n - \delta_2}| = m$. -/
theorem theorem_3_2_1 {m : ℕ} (hm3 : 3 ≤ m) (hmo : Odd m) :
    ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Odd m : ZMod (ternaryLen m)) ≠
        ZMod.cyclotomicCoset (ternaryLen m) 3
          ((ternaryLen m - delta2Odd m : ℕ) : ZMod (ternaryLen m)) ∧
      #(ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Odd m : ZMod (ternaryLen m))) = m ∧
      #(ZMod.cyclotomicCoset (ternaryLen m) 3
        ((ternaryLen m - delta2Odd m : ℕ) : ZMod (ternaryLen m))) = m ∧
      absCosetLeader (ternaryLen m) 3 (delta2Odd m : ZMod (ternaryLen m)) = delta2Odd m ∧
      absCosetLeader (ternaryLen m) 3
        ((ternaryLen m - delta2Odd m : ℕ) : ZMod (ternaryLen m)) = delta2Odd m ∧
      delta2Odd m < delta1 m ∧
      (∀ s : ZMod (ternaryLen m),
        s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta1 m : ZMod (ternaryLen m)) →
        s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3 (delta2Odd m : ZMod (ternaryLen m)) →
        s ∉ ZMod.cyclotomicCoset (ternaryLen m) 3
          ((ternaryLen m - delta2Odd m : ℕ) : ZMod (ternaryLen m)) →
          absCosetLeader (ternaryLen m) 3 s < delta2Odd m) := by
  have h4 := four_mul_delta2Odd_add hm3 hmo
  have hsub : ((ternaryLen m - delta2Odd m : ℕ) : ZMod (ternaryLen m)) =
      -(delta2Odd m : ZMod (ternaryLen m)) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
  rw [hsub]
  exact ⟨cyclotomicCoset_delta2Odd_ne_neg hm3 hmo,
    card_cyclotomicCoset_delta2Odd hm3 hmo,
    card_cyclotomicCoset_neg_delta2Odd hm3 hmo,
    absCosetLeader_delta2Odd hm3 hmo,
    absCosetLeader_neg_delta2Odd hm3 hmo,
    delta2Odd_lt_delta1 hm3 hmo,
    fun s hs1 hs2 hs2n ↦ absCosetLeader_lt_delta2Odd hm3 hmo hs1 hs2 hs2n⟩

end Theorem32

end Papers.arxiv_2104_04193
