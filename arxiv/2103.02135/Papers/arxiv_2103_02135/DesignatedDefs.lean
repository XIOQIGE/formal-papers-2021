module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert X.J. Hao, "Combinatorial proofs of
   the Ramanujan type congruences modulo 3", arXiv:2103.02135, https://arxiv.org/abs/2103.02135,
   DOI: https://doi.org/10.1016/j.disc.2022.112809. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02135.TwoCoreQuotient
public import Papers.arxiv_2103_02135.VRRankDefs

import Mathlib.Tactic.Ring

/-!
# Partitions with Designated Summands: Carriers and Splitting Bijections

Lean 4 (`v4.36.0-rc2`, `module` system) formalization under standard Lean axioms of the carriers,
generating-function bridge, and splitting bijections $\Delta$ and $\Psi$ from Section 3 of
Robert X. J. Hao, *Combinatorial proofs of the Ramanujan type congruences modulo 3*, Discrete
Mathematics (2022), `arXiv:2103.02135` (`main.tex`).

## Main declarations

- **Multiset helpers**: `multisetFromCounts`, `count_multisetFromCounts_of_inj`,
  `count_multisetFromCounts_id`, `count_multisetFromCounts_eq_zero`, `mem_multisetFromCounts`,
  `sum_multisetFromCounts`, `nodup_multisetFromCounts`, `parts_eq_multisetFromCounts_mul`,
  `sum_count_mul_dvd_eq_of_le`, `not_mem_parts_of_not_mem_Icc`.
- **Carriers & generating-function bridge**: `DesignatedPartition`, `DesignatedPartitionSigma`,
  `designatedPartitionEquivSigma`, `MultGeTwoPartition`, `DistinctMultThree`, `V25Tail`,
  `distinctMultThreeEquivDistincts`, `card_distinctMultThree`.
- **Bijections $\Delta$ and $\Psi$**: `pdSplitEquiv`, `multGeTwoEquiv`, and coordinate count API.

## Source correspondence

Corresponds to `main.tex`, Section 3: `\mathcal{PD}^n` (lines 122,
135, 141: `DesignatedPartition`), `V_{2,5}^n` (lines 465–469: `V25Tail`, `DistinctMultThree`),
`\Delta` (lines 472–479: `pdSplitEquiv`), `\Psi` (lines 480–487: `multGeTwoEquiv`), and
`(-q^3; q^3)_\infty` (line 524: `distinctMultThreeEquivDistincts`, `card_distinctMultThree`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_02135

/-! ### Multiset Reconstruction Helpers -/

/-- Reconstruct a multiset by summing `f a` copies of `g a` for each `a ∈ s`. -/
def multisetFromCounts (s : Finset ℕ) (g : ℕ → ℕ) (f : ℕ → ℕ) : Multiset ℕ :=
  ∑ a ∈ s, Multiset.replicate (f a) (g a)

/-- Multiplicity of `g d` in `multisetFromCounts s g f` when `g` is injective. -/
theorem count_multisetFromCounts_of_inj (s : Finset ℕ) {g : ℕ → ℕ}
    (hg : Function.Injective g) (f : ℕ → ℕ) (d : ℕ) :
    (multisetFromCounts s g f).count (g d) = if d ∈ s then f d else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multisetFromCounts]
  | insert a s ha ih =>
    rw [multisetFromCounts, Finset.sum_insert ha, Multiset.count_add, Multiset.count_replicate]
    change (if g a = g d then f a else 0) + (multisetFromCounts s g f).count (g d) = _
    rw [ih]
    by_cases had : a = d
    · subst had; simp [ha]
    · have hgad : g a ≠ g d := fun h ↦ had (hg h)
      simp [hgad, Ne.symm had]

/-- Multiplicity of `d` in `multisetFromCounts s id f`. -/
theorem count_multisetFromCounts_id (s : Finset ℕ) (f : ℕ → ℕ) (d : ℕ) :
    (multisetFromCounts s id f).count d = if d ∈ s then f d else 0 :=
  count_multisetFromCounts_of_inj s Function.injective_id f d

/-- Multiplicity in `multisetFromCounts s g f` away from the image of `s` under `g`. -/
theorem count_multisetFromCounts_eq_zero (s : Finset ℕ) (g : ℕ → ℕ) (f : ℕ → ℕ)
    {x : ℕ} (hx : ∀ a ∈ s, g a ≠ x) :
    (multisetFromCounts s g f).count x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multisetFromCounts]
  | insert a s ha ih =>
    rw [multisetFromCounts, Finset.sum_insert ha, Multiset.count_add, Multiset.count_replicate]
    have hax : g a ≠ x := hx a (Finset.mem_insert_self a s)
    change (if g a = x then f a else 0) + (multisetFromCounts s g f).count x = 0
    rw [ite_eq_right hax, zero_add]
    exact ih fun b hb ↦ hx b (Finset.mem_insert_of_mem hb)

/-- Membership characterization for `multisetFromCounts`. -/
theorem mem_multisetFromCounts {s : Finset ℕ} {g : ℕ → ℕ} {f : ℕ → ℕ} {x : ℕ} :
    x ∈ multisetFromCounts s g f ↔ ∃ a ∈ s, 0 < f a ∧ g a = x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multisetFromCounts]
  | insert a s ha ih =>
    rw [multisetFromCounts, Finset.sum_insert ha, Multiset.mem_add, Multiset.mem_replicate]
    change (f a ≠ 0 ∧ x = g a) ∨ x ∈ multisetFromCounts s g f ↔ _
    rw [ih]
    refine ⟨?_, ?_⟩
    · rintro (⟨hf, rfl⟩ | ⟨b, hb, hfb, rfl⟩)
      · exact ⟨a, Finset.mem_insert_self a s, Nat.pos_of_ne_zero hf, rfl⟩
      · exact ⟨b, Finset.mem_insert_of_mem hb, hfb, rfl⟩
    · rintro ⟨b, hb, hfb, rfl⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact Or.inl ⟨Nat.ne_of_gt hfb, rfl⟩
      · exact Or.inr ⟨b, hb, hfb, rfl⟩

/-- Sum of elements in `multisetFromCounts s g f`. -/
theorem sum_multisetFromCounts (s : Finset ℕ) (g : ℕ → ℕ) (f : ℕ → ℕ) :
    (multisetFromCounts s g f).sum = ∑ a ∈ s, f a * g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multisetFromCounts]
  | insert a s ha ih =>
    rw [multisetFromCounts, Finset.sum_insert ha, Multiset.sum_add, Multiset.sum_replicate,
      smul_eq_mul, Finset.sum_insert ha]
    change f a * g a + (multisetFromCounts s g f).sum = f a * g a + ∑ b ∈ s, f b * g b
    rw [ih]

/-- `multisetFromCounts s g f` has no duplicates when `g` is injective and `f ≤ 1` on `s`. -/
theorem nodup_multisetFromCounts {s : Finset ℕ} {g : ℕ → ℕ} (hg : Function.Injective g)
    {f : ℕ → ℕ} (hf : ∀ a ∈ s, f a ≤ 1) : (multisetFromCounts s g f).Nodup := by
  rw [Multiset.nodup_iff_count_le_one]; intro x
  by_cases hx : ∃ a ∈ s, g a = x
  · obtain ⟨a, ha, rfl⟩ := hx
    rw [count_multisetFromCounts_of_inj s hg, ite_eq_left ha]; exact hf a ha
  · push Not at hx; rw [count_multisetFromCounts_eq_zero s g f hx]; exact Nat.zero_le 1

/-- Reconstruction of a partition of `k ≤ n` whose parts are divisible by `c > 0`. -/
theorem parts_eq_multisetFromCounts_mul {k n c : ℕ} (hkn : k ≤ n) (hc : 0 < c)
    (p : Nat.Partition k) (hdvd : ∀ a ∈ p.parts, c ∣ a) :
    p.parts = multisetFromCounts (Finset.Icc 1 n) (c * ·) (fun d ↦ p.parts.count (c * d)) := by
  ext x
  by_cases hx : ∃ d ∈ Finset.Icc 1 n, c * d = x
  · obtain ⟨d, hd, rfl⟩ := hx
    rw [count_multisetFromCounts_of_inj _ (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hc h),
      ite_eq_left hd]
  · push Not at hx; rw [count_multisetFromCounts_eq_zero _ _ _ hx]
    refine Multiset.count_eq_zero.mpr fun hmem ↦ ?_
    obtain ⟨d, hd⟩ := hdvd x hmem
    have hpos := p.parts_pos hmem; have hle := (Nat.Partition.le_of_mem_parts hmem).trans hkn
    have hd1 : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hd; omega
    exact hx d (Finset.mem_Icc.mpr ⟨hd1, (Nat.le_mul_of_pos_left d hc).trans (hd ▸ hle)⟩) hd.symm

/-- Weight sum of `p : Nat.Partition k` (`k ≤ n`) with all parts divisible by `c > 0`. -/
theorem sum_count_mul_dvd_eq_of_le {k n c : ℕ} (hkn : k ≤ n) (hc : 0 < c)
    (p : Nat.Partition k) (hdvd : ∀ a ∈ p.parts, c ∣ a) :
    ∑ d ∈ Finset.Icc 1 n, p.parts.count (c * d) * (c * d) = k := by
  have hsum := congrArg Multiset.sum (parts_eq_multisetFromCounts_mul hkn hc p hdvd)
  rw [p.parts_sum, sum_multisetFromCounts] at hsum; exact hsum.symm

/-- For `k ≤ n` and `0 < c`, `c * d` cannot belong to `p.parts` when `d ∉ Finset.Icc 1 n`. -/
theorem not_mem_parts_of_not_mem_Icc {k n c d : ℕ} (hkn : k ≤ n) (hc : 0 < c)
    (p : Nat.Partition k) (hd : d ∉ Finset.Icc 1 n) : c * d ∉ p.parts := fun hmem ↦ by
  have hpos : 0 < d := Nat.pos_of_mul_pos_left (p.parts_pos hmem)
  have hle : d ≤ n :=
    (Nat.le_mul_of_pos_left d hc).trans ((Nat.Partition.le_of_mem_parts hmem).trans hkn)
  exact hd (Finset.mem_Icc.mpr ⟨hpos, hle⟩)

/-! ### Carriers for $\mathcal{PD}^n$ and $V_{2,5}^n$ -/

/-- A partition of `n` with designated summands ($\mathcal{PD}^n$): an ordinary partition
together with a zero-based index `tag d` designating one occurrence of each appearing part size `d`,
and `tag d = 0` for sizes `d` not appearing in the partition. -/
@[ext]
structure DesignatedPartition (n : ℕ) where
  /-- The underlying ordinary partition of `n`. -/
  toPartition : Nat.Partition n
  /-- Zero-based index of the designated occurrence among equal parts of size `d`. -/
  tag : ℕ → ℕ
  /-- For every appearing part `d`, `tag d` is strictly less than the multiplicity of `d`. -/
  tag_lt : ∀ d ∈ toPartition.parts, tag d < toPartition.parts.count d
  /-- For every `d` not appearing in `toPartition`, `tag d = 0`. -/
  tag_eq_zero : ∀ d ∉ toPartition.parts, tag d = 0

/-- Bounded sigma representation of `DesignatedPartition n`. -/
abbrev DesignatedPartitionSigma (n : ℕ) : Type :=
  Σ p : Nat.Partition n, ∀ d : Fin (n + 1),
    { t : Fin (n + 1) //
      (d.1 ∈ p.parts → t.1 < p.parts.count d.1) ∧ (d.1 ∉ p.parts → t.1 = 0) }

private theorem count_parts_le_sum {n : ℕ} (p : Nat.Partition n) (d : ℕ) : p.parts.count d ≤ n := by
  by_cases hd : d ∈ p.parts
  · obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp
      (Multiset.le_count_iff_replicate_le.mp (le_refl (p.parts.count d)))
    have hsum := congrArg Multiset.sum hr
    rw [p.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at hsum
    exact (Nat.le_mul_of_pos_right (p.parts.count d) (p.parts_pos hd)).trans (by omega)
  · simp [Multiset.count_eq_zero.mpr hd]

/-- Canonical equivalence between `DesignatedPartition n` and its bounded sigma representation. -/
def designatedPartitionEquivSigma (n : ℕ) :
    DesignatedPartition n ≃ DesignatedPartitionSigma n where
  toFun x :=
    ⟨x.toPartition, fun d ↦
      ⟨⟨x.tag d.1, by
        by_cases hd : d.1 ∈ x.toPartition.parts
        · exact (x.tag_lt d.1 hd).trans_le (Nat.lt_succ_of_le (count_parts_le_sum _ _)).le
        · rw [x.tag_eq_zero d.1 hd]; exact Nat.zero_lt_succ n⟩,
       fun hd ↦ x.tag_lt d.1 hd, fun hd ↦ x.tag_eq_zero d.1 hd⟩⟩
  invFun s :=
    { toPartition := s.1
      tag := fun d ↦ if h : d ≤ n then (s.2 ⟨d, Nat.lt_succ_of_le h⟩).1.1 else 0
      tag_lt := fun d hd ↦ by
        have hle := Nat.Partition.le_of_mem_parts hd; dsimp only
        rw [dite_eq_left hle]; exact (s.2 ⟨d, Nat.lt_succ_of_le hle⟩).2.1 hd
      tag_eq_zero := fun d hd ↦ by
        dsimp only; by_cases hle : d ≤ n
        · rw [dite_eq_left hle]; exact (s.2 ⟨d, Nat.lt_succ_of_le hle⟩).2.2 hd
        · rw [dite_eq_right hle] }
  left_inv x := DesignatedPartition.ext rfl (funext fun d ↦ by
    dsimp only; by_cases hle : d ≤ n
    · rw [dite_eq_left hle]
    · rw [dite_eq_right hle]
      exact (x.tag_eq_zero d fun hd ↦ hle (Nat.Partition.le_of_mem_parts hd)).symm)
  right_inv s := by
    rcases s with ⟨p, f⟩
    refine congrArg (Sigma.mk p) (funext fun d ↦ Subtype.ext (Fin.ext ?_))
    dsimp only; rw [dite_eq_left (Nat.lt_succ_iff.mp d.2)]

/-- Decidable equality on `DesignatedPartition n`. -/
instance instDecidableEqDesignatedPartition (n : ℕ) : DecidableEq (DesignatedPartition n) :=
  Equiv.decidableEq (designatedPartitionEquivSigma n)

/-- Finiteness of `DesignatedPartition n`. -/
instance instFintypeDesignatedPartition (n : ℕ) : Fintype (DesignatedPartition n) :=
  Fintype.ofEquiv (DesignatedPartitionSigma n) (designatedPartitionEquivSigma n).symm

/-- Partitions of `n` in which every appearing part occurs with multiplicity at least `2`. -/
abbrev MultGeTwoPartition (n : ℕ) : Type :=
  { p : Nat.Partition n // ∀ a ∈ p.parts, 2 ≤ p.parts.count a }

/-- Partitions of `n` into distinct parts all divisible by `3` ($\mathcal{D}_{3_{\{0\}}}^n$). -/
abbrev DistinctMultThree (n : ℕ) : Type :=
  { p : Nat.Partition n // p.parts.Nodup ∧ ∀ a ∈ p.parts, 3 ∣ a }

/-- Tail family for $V_{2,5}$: a staircase partition at index `0` and a partition into distinct
multiples of `3` at index `1`. -/
abbrev V25Tail : Fin 2 → ℕ → Type :=
  fun i w ↦ if i.1 = 0 then StaircasePartition w else DistinctMultThree w

/-- Decidable equality on `V25Tail i w`. -/
instance instDecidableEqV25Tail (i : Fin 2) (w : ℕ) : DecidableEq (V25Tail i w) := by
  rcases i with ⟨_ | _ | _, hi⟩ <;>
    [exact inferInstanceAs (DecidableEq (StaircasePartition w));
     exact inferInstanceAs (DecidableEq (DistinctMultThree w)); omega]

/-- Finiteness of `V25Tail i w`. -/
instance instFintypeV25Tail (i : Fin 2) (w : ℕ) : Fintype (V25Tail i w) := by
  rcases i with ⟨_ | _ | _, hi⟩ <;>
    [exact inferInstanceAs (Fintype (StaircasePartition w));
     exact inferInstanceAs (Fintype (DistinctMultThree w)); omega]

/-! ### Generating-Function Bridge for $\lambda^{(5)}$ -/

/-- Equivalence between partitions of `3 * m` into distinct parts divisible by `3` and partitions
of `m` into distinct parts, matching the generating function `(-q^3; q^3)_\infty`. -/
def distinctMultThreeEquivDistincts (m : ℕ) :
    DistinctMultThree (3 * m) ≃ { p : Nat.Partition m // p ∈ Nat.Partition.distincts m } where
  toFun p :=
    ⟨{ parts := p.1.parts.map (· / 3)
       parts_pos := fun hx ↦ by
         obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
         have hpos := p.1.parts_pos ha; obtain ⟨k, hk⟩ := p.2.2 a ha; omega
       parts_sum := by
         have h3 : 3 * (p.1.parts.map (· / 3)).sum = 3 * m := by
           rw [← Multiset.sum_map_mul_left]
           have hcongr : p.1.parts.map (fun a ↦ 3 * (a / 3)) = p.1.parts := by
             conv_rhs => rw [← Multiset.map_id' p.1.parts]
             exact Multiset.map_congr rfl fun a ha ↦ Nat.mul_div_cancel' (p.2.2 a ha)
           rw [hcongr, p.1.parts_sum]
         exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h3 },
     Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2.1.map_on fun a ha b hb h ↦ by
       have ha' := Nat.mul_div_cancel' (p.2.2 a ha)
       have hb' := Nat.mul_div_cancel' (p.2.2 b hb); omega⟩⟩
  invFun q :=
    ⟨{ parts := q.1.parts.map (3 * ·)
       parts_pos := fun hx ↦ by
         obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
         exact Nat.mul_pos (by decide) (q.1.parts_pos ha)
       parts_sum := by rw [Multiset.sum_map_mul_left, Multiset.map_id', q.1.parts_sum] },
     ⟨(Finset.mem_filter.mp q.2).2.map fun _ _ h ↦
        Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h,
      fun _ ha ↦ by obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; exact dvd_mul_right 3 b⟩⟩
  left_inv p := Subtype.ext <| Nat.Partition.ext <| by
    dsimp only; rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id' p.1.parts]
    exact Multiset.map_congr rfl fun a ha ↦ Nat.mul_div_cancel' (p.2.2 a ha)
  right_inv q := Subtype.ext <| Nat.Partition.ext <| by
    dsimp only; rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id' q.1.parts]
    exact Multiset.map_congr rfl fun a _ ↦ Nat.mul_div_cancel_left a (by decide)

/-- Parts of the image under `distinctMultThreeEquivDistincts` are divided by `3`. -/
@[simp, grind =]
theorem distinctMultThreeEquivDistincts_apply_parts (m : ℕ) (p : DistinctMultThree (3 * m)) :
    (distinctMultThreeEquivDistincts m p).1.parts = p.1.parts.map (· / 3) := by rfl

/-- Parts of the inverse image under `distinctMultThreeEquivDistincts` are multiplied by `3`. -/
@[simp, grind =]
theorem distinctMultThreeEquivDistincts_symm_apply_parts (m : ℕ)
    (q : { p : Nat.Partition m // p ∈ Nat.Partition.distincts m }) :
    ((distinctMultThreeEquivDistincts m).symm q).1.parts = q.1.parts.map (3 * ·) := by rfl

/-- Generating-function coefficient formula for `DistinctMultThree w`:
`(Nat.Partition.distincts (w / 3)).card` when `3 ∣ w`, and `0` otherwise. -/
theorem card_distinctMultThree (w : ℕ) :
    Fintype.card (DistinctMultThree w) =
      if 3 ∣ w then (Nat.Partition.distincts (w / 3)).card else 0 := by
  by_cases hw : 3 ∣ w
  · rw [ite_eq_left hw]
    have hmul : 3 * (w / 3) = w := Nat.mul_div_cancel' hw
    let e : DistinctMultThree w ≃ DistinctMultThree (3 * (w / 3)) :=
      { toFun := fun p ↦ ⟨⟨p.1.parts, p.1.parts_pos, p.1.parts_sum.trans hmul.symm⟩, p.2⟩
        invFun := fun p ↦ ⟨⟨p.1.parts, p.1.parts_pos, p.1.parts_sum.trans hmul⟩, p.2⟩
        left_inv := fun _ ↦ Subtype.ext (Nat.Partition.ext rfl)
        right_inv := fun _ ↦ Subtype.ext (Nat.Partition.ext rfl) }
    rw [Fintype.card_congr (e.trans (distinctMultThreeEquivDistincts (w / 3))), Fintype.card_coe]
  · rw [ite_eq_right hw]
    exact @Fintype.card_eq_zero _ _ ⟨fun p ↦ hw <| by
      rw [← p.1.parts_sum]; exact Multiset.dvd_sum p.2.2⟩

/-! ### The Splitting Bijection $\Delta$ -/

/-- Part multiplicity placed into the ordinary component $\alpha$ by $\Delta$. -/
def splitAlphaCount {n : ℕ} (x : DesignatedPartition n) (d : ℕ) : ℕ :=
  if x.tag d = 0 then x.toPartition.parts.count d
  else x.toPartition.parts.count d - (x.tag d + 1)

/-- Part multiplicity placed into the multiplicity-$\ge 2$ component $\beta$ by $\Delta$. -/
def splitBetaCount {n : ℕ} (x : DesignatedPartition n) (d : ℕ) : ℕ :=
  if x.tag d = 0 then 0 else x.tag d + 1

/-- The reconstructed multisets for $\alpha$ and $\beta$ sum back to `x.toPartition.parts`. -/
theorem splitAlpha_add_splitBeta_parts {n : ℕ} (x : DesignatedPartition n) :
    multisetFromCounts (Finset.Icc 1 n) id (splitAlphaCount x) +
        multisetFromCounts (Finset.Icc 1 n) id (splitBetaCount x) =
      x.toPartition.parts := by
  ext d; rw [Multiset.count_add, count_multisetFromCounts_id, count_multisetFromCounts_id]
  by_cases hd : d ∈ Finset.Icc 1 n
  · rw [ite_eq_left hd, ite_eq_left hd]; dsimp only [splitAlphaCount, splitBetaCount]
    by_cases htag : x.tag d = 0
    · simp [htag]
    · have hmem : d ∈ x.toPartition.parts :=
        by_contra fun hnot ↦ htag (x.tag_eq_zero d hnot)
      have hlt := x.tag_lt d hmem
      rw [ite_eq_right htag, ite_eq_right htag]; omega
  · rw [ite_eq_right hd, ite_eq_right hd, zero_add]
    exact (Multiset.count_eq_zero.mpr (by
      simpa using not_mem_parts_of_not_mem_Icc le_rfl one_pos x.toPartition hd)).symm

/-- Equality criterion in the codomain sigma type of `pdSplitEquiv`. -/
theorem pdSplit_sigma_eq {n : ℕ} {k₁ k₂ : Fin (n + 1)} (hk : k₁.1 = k₂.1)
    {a₁ : Nat.Partition k₁.1} {a₂ : Nat.Partition k₂.1}
    {b₁ : MultGeTwoPartition (n - k₁.1)} {b₂ : MultGeTwoPartition (n - k₂.1)}
    (ha : a₁.parts = a₂.parts) (hb : b₁.1.parts = b₂.1.parts) :
    (⟨k₁, (a₁, b₁)⟩ : Σ k : Fin (n + 1), Nat.Partition k.1 × MultGeTwoPartition (n - k.1)) =
      ⟨k₂, (a₂, b₂)⟩ := by
  obtain rfl : k₁ = k₂ := Fin.ext hk
  congr 1; exact Prod.ext (Nat.Partition.ext ha) (Subtype.ext (Nat.Partition.ext hb))

/-- Inverse map of $\Delta$, combining $\alpha$ and $\beta$ into a `DesignatedPartition n`. -/
def pdSplitInv {n : ℕ}
    (s : Σ k : Fin (n + 1), Nat.Partition k.1 × MultGeTwoPartition (n - k.1)) :
    DesignatedPartition n where
  toPartition :=
    { parts := s.2.1.parts + s.2.2.1.parts
      parts_pos := fun ha ↦ (Multiset.mem_add.mp ha).elim s.2.1.parts_pos s.2.2.1.parts_pos
      parts_sum := by
        rw [Multiset.sum_add, s.2.1.parts_sum, s.2.2.1.parts_sum]
        have hk := Nat.lt_succ_iff.mp s.1.2; omega }
  tag d := if s.2.2.1.parts.count d = 0 then 0 else s.2.2.1.parts.count d - 1
  tag_lt d hd := by
    by_cases hc : s.2.2.1.parts.count d = 0
    · rw [ite_eq_left hc, Multiset.count_add, hc, add_zero]
      rcases Multiset.mem_add.mp hd with hd | hd
      · exact Multiset.count_pos.mpr hd
      · have hpos := Multiset.count_pos.mpr hd; omega
    · have hge := s.2.2.2 d (Multiset.count_pos.mp (Nat.pos_of_ne_zero hc))
      rw [ite_eq_right hc, Multiset.count_add]; omega
  tag_eq_zero d hd :=
    ite_eq_left (Multiset.count_eq_zero.mpr fun hm ↦ hd (Multiset.mem_add.mpr (Or.inr hm)))

/-- The bijection $\Delta$ splitting a partition with designated summands into an ordinary
partition $\alpha$ and a partition $\beta$ whose parts each appear at least twice. -/
def pdSplitEquiv (n : ℕ) :
    DesignatedPartition n ≃
      Σ k : Fin (n + 1), Nat.Partition k.1 × MultGeTwoPartition (n - k.1) where
  toFun x :=
    let aParts := multisetFromCounts (Finset.Icc 1 n) id (splitAlphaCount x)
    let bParts := multisetFromCounts (Finset.Icc 1 n) id (splitBetaCount x)
    have hsum : aParts.sum + bParts.sum = n := by
      rw [← Multiset.sum_add, splitAlpha_add_splitBeta_parts x, x.toPartition.parts_sum]
    ⟨⟨aParts.sum, by omega⟩,
      { parts := aParts
        parts_pos := fun ha ↦ by
          obtain ⟨d, hd, _, hdeq⟩ := mem_multisetFromCounts.mp ha
          dsimp only [id_eq] at hdeq; subst hdeq; exact (Finset.mem_Icc.mp hd).1
        parts_sum := rfl },
      ⟨{ parts := bParts
         parts_pos := fun ha ↦ by
           obtain ⟨d, hd, _, hdeq⟩ := mem_multisetFromCounts.mp ha
           dsimp only [id_eq] at hdeq; subst hdeq; exact (Finset.mem_Icc.mp hd).1
         parts_sum := by dsimp only; omega },
       fun d hd ↦ by
         have hd' : d ∈ bParts := hd
         obtain ⟨a, ha, hpos, rfl⟩ := mem_multisetFromCounts.mp hd'
         dsimp only [id_eq] at hpos ⊢; rw [count_multisetFromCounts_id, ite_eq_left ha]
         dsimp only [splitBetaCount] at hpos ⊢
         by_cases htag : x.tag a = 0
         · simp [htag] at hpos
         · rw [ite_eq_right htag]; omega⟩⟩
  invFun := pdSplitInv
  left_inv x := by
    refine DesignatedPartition.ext (Nat.Partition.ext (splitAlpha_add_splitBeta_parts x))
      (funext fun d ↦ ?_)
    dsimp only [pdSplitInv]
    by_cases hd : d ∈ Finset.Icc 1 n
    · rw [count_multisetFromCounts_id, ite_eq_left hd]
      dsimp only [splitBetaCount]; by_cases htag : x.tag d = 0 <;> simp [htag]
    · have hnot : d ∉ x.toPartition.parts := by
        simpa using not_mem_parts_of_not_mem_Icc le_rfl one_pos x.toPartition hd
      have hcount0 : (multisetFromCounts (Finset.Icc 1 n) id (splitBetaCount x)).count d = 0 := by
        rw [count_multisetFromCounts_id, ite_eq_right hd]
      rw [ite_eq_left hcount0, x.tag_eq_zero d hnot]
  right_inv s := by
    rcases s with ⟨k, α, β⟩
    have hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
    let x := pdSplitInv ⟨k, α, β⟩
    have hβ : multisetFromCounts (Finset.Icc 1 n) id (splitBetaCount x) = β.1.parts := by
      ext d; rw [count_multisetFromCounts_id]
      by_cases hd : d ∈ Finset.Icc 1 n
      · rw [ite_eq_left hd]; dsimp only [splitBetaCount, x, pdSplitInv]
        by_cases hc : β.1.parts.count d = 0
        · simp [hc]
        · have hge := β.2 d (Multiset.count_pos.mp (Nat.pos_of_ne_zero hc))
          simp only [hc, ite_false]; rw [ite_eq_right (by omega)]; omega
      · rw [ite_eq_right hd]
        exact (Multiset.count_eq_zero.mpr (by
          simpa using not_mem_parts_of_not_mem_Icc (Nat.sub_le n k.1) one_pos β.1 hd)).symm
    have hα : multisetFromCounts (Finset.Icc 1 n) id (splitAlphaCount x) = α.parts := by
      ext d
      have hadd := congrArg (Multiset.count d) (splitAlpha_add_splitBeta_parts x)
      have hβd := congrArg (Multiset.count d) hβ
      rw [Multiset.count_add, hβd] at hadd
      have hxp : x.toPartition.parts = α.parts + β.1.parts := rfl
      rw [hxp, Multiset.count_add] at hadd; omega
    have hk' : (multisetFromCounts (Finset.Icc 1 n) id (splitAlphaCount x)).sum = k.1 := by
      rw [hα, α.parts_sum]
    exact pdSplit_sigma_eq hk' hα hβ

/-- Part multiplicity in the $\alpha$ component of `pdSplitEquiv`. -/
@[simp, grind =]
theorem pdSplitEquiv_alpha_count (n : ℕ) (x : DesignatedPartition n) (d : ℕ) :
    (pdSplitEquiv n x).2.1.parts.count d =
      if x.tag d = 0 then x.toPartition.parts.count d
      else x.toPartition.parts.count d - (x.tag d + 1) := by
  dsimp only [pdSplitEquiv, Equiv.coe_fn_mk]; rw [count_multisetFromCounts_id]
  by_cases hd : d ∈ Finset.Icc 1 n
  · rw [ite_eq_left hd]; rfl
  · have hnot : d ∉ x.toPartition.parts := by
      simpa using not_mem_parts_of_not_mem_Icc le_rfl one_pos x.toPartition hd
    rw [ite_eq_right hd, x.tag_eq_zero d hnot, ite_eq_left rfl, Multiset.count_eq_zero.mpr hnot]

/-- Part multiplicity in the $\beta$ component of `pdSplitEquiv`. -/
@[simp, grind =]
theorem pdSplitEquiv_beta_count (n : ℕ) (x : DesignatedPartition n) (d : ℕ) :
    (pdSplitEquiv n x).2.2.1.parts.count d = if x.tag d = 0 then 0 else x.tag d + 1 := by
  dsimp only [pdSplitEquiv, Equiv.coe_fn_mk]; rw [count_multisetFromCounts_id]
  by_cases hd : d ∈ Finset.Icc 1 n
  · rw [ite_eq_left hd]; rfl
  · have hnot : d ∉ x.toPartition.parts := by
      simpa using not_mem_parts_of_not_mem_Icc le_rfl one_pos x.toPartition hd
    rw [ite_eq_right hd, x.tag_eq_zero d hnot, ite_eq_left rfl]

/-- The parts of the two components under `pdSplitEquiv` add back to `x.toPartition.parts`. -/
theorem pdSplitEquiv_parts_add (n : ℕ) (x : DesignatedPartition n) :
    (pdSplitEquiv n x).2.1.parts + (pdSplitEquiv n x).2.2.1.parts = x.toPartition.parts :=
  splitAlpha_add_splitBeta_parts x

/-- Parts of the inverse image of `pdSplitEquiv`. -/
@[simp, grind =]
theorem pdSplitEquiv_symm_parts (n : ℕ) (k : Fin (n + 1)) (α : Nat.Partition k.1)
    (β : MultGeTwoPartition (n - k.1)) :
    ((pdSplitEquiv n).symm ⟨k, α, β⟩).toPartition.parts = α.parts + β.1.parts := by rfl

/-- Designated-summand tag of the inverse image of `pdSplitEquiv`. -/
@[simp, grind =]
theorem pdSplitEquiv_symm_tag (n : ℕ) (k : Fin (n + 1)) (α : Nat.Partition k.1)
    (β : MultGeTwoPartition (n - k.1)) (d : ℕ) :
    ((pdSplitEquiv n).symm ⟨k, α, β⟩).tag d =
      if β.1.parts.count d = 0 then 0 else β.1.parts.count d - 1 := by rfl

/-! ### The Splitting Bijection $\Psi$ on $\beta$ -/

/-- Multiplicity of `2 * d` in $\lambda^{(3)}$ for a part `d` of multiplicity `b` in $\beta$. -/
def psiEvenCount (b : ℕ) : ℕ :=
  if b % 2 = 0 then b / 2 else (b - 3) / 2

/-- Multiplicity of `3 * d` in $\lambda^{(5)}$ for a part `d` of multiplicity `b` in $\beta$. -/
def psiOddCount (b : ℕ) : ℕ :=
  if b % 2 = 0 then 0 else 1

private theorem multGeTwo_sigma_eq {n : ℕ} {k₁ k₂ : Fin (n + 1)} (hk : k₁.1 = k₂.1)
    {a₁ : MultipleParts 2 k₁.1} {a₂ : MultipleParts 2 k₂.1}
    {b₁ : DistinctMultThree (n - k₁.1)} {b₂ : DistinctMultThree (n - k₂.1)}
    (ha : a₁.1.parts = a₂.1.parts) (hb : b₁.1.parts = b₂.1.parts) :
    (⟨k₁, (a₁, b₁)⟩ : Σ k : Fin (n + 1), MultipleParts 2 k.1 × DistinctMultThree (n - k.1)) =
      ⟨k₂, (a₂, b₂)⟩ := by
  obtain rfl : k₁ = k₂ := Fin.ext hk
  congr 1; exact Prod.ext (Subtype.ext (Nat.Partition.ext ha)) (Subtype.ext (Nat.Partition.ext hb))

private theorem multisetFromCounts_eq_parts_of_mul {k n c : ℕ} (hkn : k ≤ n) (hc : 0 < c)
    (p : Nat.Partition k) (hdvd : ∀ a ∈ p.parts, c ∣ a) (f : ℕ → ℕ)
    (hf : ∀ d ∈ Finset.Icc 1 n, f d = p.parts.count (c * d)) :
    multisetFromCounts (Finset.Icc 1 n) (c * ·) f = p.parts := by
  rw [parts_eq_multisetFromCounts_mul hkn hc p hdvd]; ext x
  by_cases hx : ∃ d ∈ Finset.Icc 1 n, c * d = x
  · obtain ⟨d, hd, rfl⟩ := hx
    have hinj : Function.Injective (c * ·) := fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hc h
    rw [count_multisetFromCounts_of_inj _ hinj, count_multisetFromCounts_of_inj _ hinj,
      ite_eq_left hd, ite_eq_left hd, hf d hd]
  · push Not at hx
    rw [count_multisetFromCounts_eq_zero _ _ _ hx, count_multisetFromCounts_eq_zero _ _ _ hx]

/-- The bijection $\Psi$ splitting a partition with all multiplicities at least `2` into a
partition $\lambda^{(3)}$ with even parts and a partition $\lambda^{(5)}$ with distinct parts
divisible by `3`. -/
def multGeTwoEquiv (n : ℕ) :
    MultGeTwoPartition n ≃
      Σ k : Fin (n + 1), MultipleParts 2 k.1 × DistinctMultThree (n - k.1) where
  toFun β :=
    let p3Parts := multisetFromCounts (Finset.Icc 1 n) (2 * ·)
      (fun d ↦ psiEvenCount (β.1.parts.count d))
    let p5Parts := multisetFromCounts (Finset.Icc 1 n) (3 * ·)
      (fun d ↦ psiOddCount (β.1.parts.count d))
    have hsum : p3Parts.sum + p5Parts.sum = n := by
      dsimp only [p3Parts, p5Parts]
      rw [sum_multisetFromCounts, sum_multisetFromCounts, ← Finset.sum_add_distrib]
      have hterm (d : ℕ) : psiEvenCount (β.1.parts.count d) * (2 * d) +
          psiOddCount (β.1.parts.count d) * (3 * d) = β.1.parts.count d * d := by
        have hge : β.1.parts.count d = 0 ∨ 2 ≤ β.1.parts.count d :=
          (em (d ∈ β.1.parts)).elim (fun h ↦ Or.inr (β.2 d h))
            (fun h ↦ Or.inl (Multiset.count_eq_zero.mpr h))
        have hcoeff : 2 * psiEvenCount (β.1.parts.count d) +
            3 * psiOddCount (β.1.parts.count d) = β.1.parts.count d := by
          dsimp only [psiEvenCount, psiOddCount]; split_ifs <;> omega
        calc psiEvenCount (β.1.parts.count d) * (2 * d) +
              psiOddCount (β.1.parts.count d) * (3 * d)
            = (2 * psiEvenCount (β.1.parts.count d) +
                3 * psiOddCount (β.1.parts.count d)) * d := by ring
          _ = β.1.parts.count d * d := by rw [hcoeff]
      simp_rw [hterm]
      simpa using sum_count_mul_dvd_eq_of_le le_rfl one_pos β.1 (fun _ _ ↦ one_dvd _)
    have hp5_nodup : p5Parts.Nodup :=
      nodup_multisetFromCounts (s := Finset.Icc 1 n) (g := (3 * ·))
        (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left (by decide) h)
        (fun d _ ↦ by dsimp only [psiOddCount]; split_ifs <;> decide)
    ⟨⟨p3Parts.sum, by omega⟩,
      ⟨{ parts := p3Parts
         parts_pos := fun ha ↦ by
           obtain ⟨d, hd, _, rfl⟩ := mem_multisetFromCounts.mp ha
           have hd1 := (Finset.mem_Icc.mp hd).1; omega
         parts_sum := rfl },
       fun a ha ↦ by
         obtain ⟨d, _, _, rfl⟩ := mem_multisetFromCounts.mp (show a ∈ p3Parts from ha)
         exact dvd_mul_right 2 d⟩,
      ⟨{ parts := p5Parts
         parts_pos := fun ha ↦ by
           obtain ⟨d, hd, _, rfl⟩ := mem_multisetFromCounts.mp ha
           have hd1 := (Finset.mem_Icc.mp hd).1; omega
         parts_sum := by dsimp only; omega },
       ⟨hp5_nodup, fun a ha ↦ by
         obtain ⟨d, _, _, rfl⟩ := mem_multisetFromCounts.mp (show a ∈ p5Parts from ha)
         exact dvd_mul_right 3 d⟩⟩⟩
  invFun s :=
    let k := s.1; let p3 := s.2.1; let p5 := s.2.2
    let bParts := multisetFromCounts (Finset.Icc 1 n) id
      (fun d ↦ 2 * p3.1.parts.count (2 * d) + 3 * p5.1.parts.count (3 * d))
    ⟨{ parts := bParts
       parts_pos := fun ha ↦ by
         obtain ⟨d, hd, _, hdeq⟩ := mem_multisetFromCounts.mp ha
         dsimp only [id_eq] at hdeq; subst hdeq; exact (Finset.mem_Icc.mp hd).1
       parts_sum := by
         dsimp only [bParts]; rw [sum_multisetFromCounts]; simp only [id_eq]
         have hsplit : ∑ d ∈ Finset.Icc 1 n,
             (2 * p3.1.parts.count (2 * d) + 3 * p5.1.parts.count (3 * d)) * d =
             (∑ d ∈ Finset.Icc 1 n, p3.1.parts.count (2 * d) * (2 * d)) +
               ∑ d ∈ Finset.Icc 1 n, p5.1.parts.count (3 * d) * (3 * d) := by
           rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun d _ ↦ by ring
         have hk := Nat.lt_succ_iff.mp k.2
         rw [hsplit, sum_count_mul_dvd_eq_of_le hk (by decide) p3.1 p3.2,
           sum_count_mul_dvd_eq_of_le (Nat.sub_le n k.1) (by decide) p5.1 p5.2.2]; omega },
     fun a ha ↦ by
       obtain ⟨d, hd, hpos, rfl⟩ := mem_multisetFromCounts.mp (show a ∈ bParts from ha)
       dsimp only [id_eq] at hpos ⊢; rw [count_multisetFromCounts_id, ite_eq_left hd]; omega⟩
  left_inv β := by
    refine Subtype.ext (Nat.Partition.ext ?_); ext d; dsimp only; rw [count_multisetFromCounts_id]
    by_cases hd : d ∈ Finset.Icc 1 n
    · rw [ite_eq_left hd,
        count_multisetFromCounts_of_inj _ (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left (by decide) h),
        count_multisetFromCounts_of_inj _ (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left (by decide) h),
        ite_eq_left hd, ite_eq_left hd]
      have hge : β.1.parts.count d = 0 ∨ 2 ≤ β.1.parts.count d :=
        (em (d ∈ β.1.parts)).elim (fun h ↦ Or.inr (β.2 d h))
          (fun h ↦ Or.inl (Multiset.count_eq_zero.mpr h))
      dsimp only [id_eq, psiEvenCount, psiOddCount]; split_ifs <;> omega
    · rw [ite_eq_right hd]
      exact (Multiset.count_eq_zero.mpr (by
        simpa using not_mem_parts_of_not_mem_Icc le_rfl one_pos β.1 hd)).symm
  right_inv s := by
    rcases s with ⟨k, p3, p5⟩; have hk := Nat.lt_succ_iff.mp k.2
    let f : ℕ → ℕ := fun d ↦ 2 * p3.1.parts.count (2 * d) + 3 * p5.1.parts.count (3 * d)
    have hcount (d : ℕ) (hd : d ∈ Finset.Icc 1 n) :
        (multisetFromCounts (Finset.Icc 1 n) id f).count d = f d := by
      rw [count_multisetFromCounts_id, ite_eq_left hd]
    have h3 : multisetFromCounts (Finset.Icc 1 n) (2 * ·)
        (fun d ↦ psiEvenCount ((multisetFromCounts (Finset.Icc 1 n) id f).count d)) =
        p3.1.parts := by
      refine multisetFromCounts_eq_parts_of_mul hk (by decide) p3.1 p3.2 _ fun d hd ↦ ?_
      rw [hcount d hd]; have hc5 := Multiset.nodup_iff_count_le_one.mp p5.2.1 (3 * d)
      dsimp only [f, psiEvenCount]
      rcases (by omega : p5.1.parts.count (3 * d) = 0 ∨ p5.1.parts.count (3 * d) = 1) with hc | hc
      · rw [hc, mul_zero, add_zero, ite_eq_left (by omega)]; omega
      · rw [hc, mul_one, ite_eq_right (by omega)]; omega
    have h5 : multisetFromCounts (Finset.Icc 1 n) (3 * ·)
        (fun d ↦ psiOddCount ((multisetFromCounts (Finset.Icc 1 n) id f).count d)) =
        p5.1.parts := by
      refine multisetFromCounts_eq_parts_of_mul (Nat.sub_le n k.1) (by decide) p5.1 p5.2.2 _
        fun d hd ↦ ?_
      rw [hcount d hd]; have hc5 := Multiset.nodup_iff_count_le_one.mp p5.2.1 (3 * d)
      dsimp only [f, psiOddCount]
      rcases (by omega : p5.1.parts.count (3 * d) = 0 ∨ p5.1.parts.count (3 * d) = 1) with hc | hc
      · rw [hc, mul_zero, add_zero, ite_eq_left (by omega)]
      · rw [hc, mul_one, ite_eq_right (by omega)]
    have hk' : (multisetFromCounts (Finset.Icc 1 n) (2 * ·)
        (fun d ↦ psiEvenCount ((multisetFromCounts (Finset.Icc 1 n) id f).count d))).sum =
        k.1 := by rw [h3, p3.1.parts_sum]
    dsimp only
    exact multGeTwo_sigma_eq hk' h3 h5

/-- Multiplicity of `2 * d` in the $\lambda^{(3)}$ component of `multGeTwoEquiv`. -/
@[simp, grind =]
theorem multGeTwoEquiv_head_count (n : ℕ) (β : MultGeTwoPartition n) (d : ℕ) :
    (multGeTwoEquiv n β).2.1.1.parts.count (2 * d) =
      if β.1.parts.count d % 2 = 0 then β.1.parts.count d / 2
      else (β.1.parts.count d - 3) / 2 := by
  dsimp only [multGeTwoEquiv, Equiv.coe_fn_mk]
  rw [count_multisetFromCounts_of_inj _ (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left (by decide) h)]
  by_cases hd : d ∈ Finset.Icc 1 n
  · rw [ite_eq_left hd]; rfl
  · rw [ite_eq_right hd, Multiset.count_eq_zero.mpr (by
      simpa using not_mem_parts_of_not_mem_Icc le_rfl one_pos β.1 hd)]; simp

/-- Multiplicity of `3 * d` in the $\lambda^{(5)}$ component of `multGeTwoEquiv`. -/
@[simp, grind =]
theorem multGeTwoEquiv_tail_count (n : ℕ) (β : MultGeTwoPartition n) (d : ℕ) :
    (multGeTwoEquiv n β).2.2.1.parts.count (3 * d) =
      if β.1.parts.count d % 2 = 0 then 0 else 1 := by
  dsimp only [multGeTwoEquiv, Equiv.coe_fn_mk]
  rw [count_multisetFromCounts_of_inj _ (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left (by decide) h)]
  by_cases hd : d ∈ Finset.Icc 1 n
  · rw [ite_eq_left hd]; rfl
  · rw [ite_eq_right hd, Multiset.count_eq_zero.mpr (by
      simpa using not_mem_parts_of_not_mem_Icc le_rfl one_pos β.1 hd)]; simp

/-- Part multiplicity of the inverse image of `multGeTwoEquiv`. -/
@[simp, grind =]
theorem multGeTwoEquiv_symm_count (n : ℕ) (k : Fin (n + 1)) (p3 : MultipleParts 2 k.1)
    (p5 : DistinctMultThree (n - k.1)) (d : ℕ) :
    ((multGeTwoEquiv n).symm ⟨k, p3, p5⟩).1.parts.count d =
      2 * p3.1.parts.count (2 * d) + 3 * p5.1.parts.count (3 * d) := by
  dsimp only [multGeTwoEquiv, Equiv.coe_fn_symm_mk]; rw [count_multisetFromCounts_id]
  by_cases hd : d ∈ Finset.Icc 1 n
  · rw [ite_eq_left hd]
  · rw [ite_eq_right hd,
      Multiset.count_eq_zero.mpr (not_mem_parts_of_not_mem_Icc (Nat.lt_succ_iff.mp k.2)
        (by decide) p3.1 hd),
      Multiset.count_eq_zero.mpr (not_mem_parts_of_not_mem_Icc (Nat.sub_le n k.1)
        (by decide) p5.1 hd)]

/-- Parts not divisible by `2` do not occur in the $\lambda^{(3)}$ component of
`multGeTwoEquiv n β`. -/
theorem multGeTwoEquiv_head_count_of_not_dvd (n : ℕ) (β : MultGeTwoPartition n) {x : ℕ}
    (hx : ¬ 2 ∣ x) : (multGeTwoEquiv n β).2.1.1.parts.count x = 0 :=
  Multiset.count_eq_zero.mpr fun hm ↦ hx ((multGeTwoEquiv n β).2.1.2 x hm)

/-- Parts not divisible by `3` do not occur in the $\lambda^{(5)}$ component of
`multGeTwoEquiv n β`. -/
theorem multGeTwoEquiv_tail_count_of_not_dvd (n : ℕ) (β : MultGeTwoPartition n) {x : ℕ}
    (hx : ¬ 3 ∣ x) : (multGeTwoEquiv n β).2.2.1.parts.count x = 0 :=
  Multiset.count_eq_zero.mpr fun hm ↦ hx ((multGeTwoEquiv n β).2.2.2.2 x hm)

end Papers.arxiv_2103_02135
