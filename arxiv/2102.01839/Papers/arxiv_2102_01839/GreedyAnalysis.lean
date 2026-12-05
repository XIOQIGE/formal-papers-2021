module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reyna Hulett, Shubham Chandak, Mary
   Wootters, "On Coding for an Abstracted Nanopore Channel for DNA Storage", arXiv:2102.01839
   (v1), https://arxiv.org/abs/2102.01839. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01839.Defs
public import Papers.arxiv_2102_01839.CapacityBounds
public import Papers.arxiv_2102_01839.BlockCoding

/-!
# Section 5.2: "Greedy" Encoding Analysis and Complexity (`arXiv:2102.01839v1`)

This module formalizes the probabilistic analysis and decision/search algorithms of Section 5.2
("Greedy" Encoding, `writeup.tex:428-452`, `\label{sec:greedy}`) of *On Coding for an Abstracted
Nanopore Channel for DNA Storage* (`arXiv:2102.01839v1`):

* `hasPrefix` and `IsGreedyCompatible` (`writeup.tex:433`): every length-`ℓ` prefix
  `p ∈ {A, C, G, T}^ℓ` extends to a `k`-mer in `f⁻¹(0)` and a `k`-mer in `f⁻¹(1)`.
* **Lemma 6 Probability Bounds (`writeup.tex:435-438, 446-448`)**:
  * Uniformly random mappings (`greedyCompatible_probability_ge`): probability at least
    `1 - 4^ℓ · 2 · (1 / 2)^{4^{k - ℓ}}`.
  * Uniformly random **balanced** mappings (`prob_badPrefixEvent_balanced_le`,
    `greedyCompatible_probability_balanced_ge`): exact hypergeometric count
    `choose (4^k - 4^{k-ℓ}) (4^k / 2 - 4^{k-ℓ}) / choose (4^k) (4^k / 2) ≤ (1 / 2)^{4^{k - ℓ}}`,
    confirming `writeup.tex:448`.
* **Lemma 6(1)–(2) Executable Step-Counted Procedures (`writeup.tex:440-441, 450-452`)**:
  * `checkGreedyWithSteps`: scans all `4^ℓ` prefixes and `4^{k - ℓ}` suffixes in `4^k` window
    evaluations (`checkGreedyWithSteps_steps`).
  * `maxGreedyLenWithSteps`: iterates `ℓ ∈ {1, …, k - 1}` in `(k - 1) * 4^k ≤ k * 4^k` evaluations
    and equals `maxGreedyCompatibleLen f`.
-/

public section

namespace Papers.arxiv_2102_01839

open Filter Topology Finset

/-!
## Greedy Compatibility and Prefix Cylinders (`writeup.tex:433, 446`)
-/

/-- `hasPrefix hℓ w p` holds if the length-`k` window `w` starts with the length-`ℓ` prefix `p`
(`writeup.tex:433`). -/
def hasPrefix {k ℓ : ℕ} (hℓ : ℓ ≤ k) (w : KMer k) (p : KMer ℓ) : Prop :=
  ∀ j : Fin ℓ, w ⟨j.1, by omega⟩ = p j

@[simp]
theorem hasPrefix_iff {k ℓ : ℕ} (hℓ : ℓ ≤ k) (w : KMer k) (p : KMer ℓ) :
    hasPrefix hℓ w p ↔ ∀ j : Fin ℓ, w ⟨j.1, by omega⟩ = p j := by
  rfl

theorem hasPrefix_def {k ℓ : ℕ} (hℓ : ℓ ≤ k) (w : KMer k) (p : KMer ℓ) :
    hasPrefix hℓ w p ↔ ∀ j : Fin ℓ, w ⟨j.1, by omega⟩ = p j := by
  rfl

instance instDecidableHasPrefix {k ℓ : ℕ} (hℓ : ℓ ≤ k) (w : KMer k) (p : KMer ℓ) :
    Decidable (hasPrefix hℓ w p) :=
  decidable_of_iff _ (hasPrefix_iff hℓ w p).symm

/-- **Greedy Compatibility Condition (`writeup.tex:433`)**:
A binary current mapping `f : KMer k → Fin 2` is greedy-compatible at overlap length `ℓ ≤ k` if
for every length-`ℓ` prefix `p ∈ {A,C,G,T}^ℓ` and every target current level `β ∈ {0, 1}`, at
least one window `w ∈ f⁻¹(β)` starts with prefix `p`. -/
def IsGreedyCompatible {k : ℕ} (f : KMer k → Fin 2) (ℓ : ℕ) (hℓ : ℓ ≤ k) : Prop :=
  ∀ (p : KMer ℓ) (β : Fin 2), ∃ w : KMer k, hasPrefix hℓ w p ∧ f w = β

@[simp]
theorem isGreedyCompatible_iff {k : ℕ} (f : KMer k → Fin 2) (ℓ : ℕ) (hℓ : ℓ ≤ k) :
    IsGreedyCompatible f ℓ hℓ ↔
      ∀ (p : KMer ℓ) (β : Fin 2), ∃ w : KMer k, hasPrefix hℓ w p ∧ f w = β := by
  rfl

theorem isGreedyCompatible_def {k : ℕ} (f : KMer k → Fin 2) (ℓ : ℕ) (hℓ : ℓ ≤ k) :
    IsGreedyCompatible f ℓ hℓ ↔
      ∀ (p : KMer ℓ) (β : Fin 2), ∃ w : KMer k, hasPrefix hℓ w p ∧ f w = β := by
  rfl

instance instDecidableIsGreedyCompatible {k : ℕ} (f : KMer k → Fin 2) (ℓ : ℕ) (hℓ : ℓ ≤ k) :
    Decidable (IsGreedyCompatible f ℓ hℓ) :=
  decidable_of_iff _ (isGreedyCompatible_iff f ℓ hℓ).symm

instance instDecidableIsBalanced {k b : ℕ} (f : KMer k → Fin b) :
    Decidable (IsBalanced f) :=
  decidable_of_iff _ (isBalanced_iff f).symm

/-- Concatenates a length-`ℓ` prefix `p` and a length-`(k - ℓ)` suffix `s` into a `k`-mer. -/
def concatPrefixSuffix {k ℓ : ℕ} (hℓ : ℓ ≤ k) (p : KMer ℓ) (s : KMer (k - ℓ)) : KMer k :=
  fun i => if h : i.1 < ℓ then p ⟨i.1, h⟩ else s ⟨i.1 - ℓ, by omega⟩

@[simp]
theorem concatPrefixSuffix_apply {k ℓ : ℕ} (hℓ : ℓ ≤ k) (p : KMer ℓ) (s : KMer (k - ℓ))
    (i : Fin k) :
    concatPrefixSuffix hℓ p s i =
      if h : i.1 < ℓ then p ⟨i.1, h⟩ else s ⟨i.1 - ℓ, by omega⟩ := by
  rfl

/-- Extracts the length-`ℓ` suffix `s_{k - ℓ} ⋯ s_{k - 1}` of a `k`-mer `w` (`writeup.tex:454`). -/
def suffixPrefix {k ℓ : ℕ} (hℓ : ℓ ≤ k) (w : KMer k) : KMer ℓ :=
  fun j => w ⟨k - ℓ + j.1, by omega⟩

@[simp]
theorem suffixPrefix_apply {k ℓ : ℕ} (hℓ : ℓ ≤ k) (w : KMer k) (j : Fin ℓ) :
    suffixPrefix hℓ w j = w ⟨k - ℓ + j.1, by omega⟩ := by
  rfl

theorem hasPrefix_concatPrefixSuffix {k ℓ : ℕ} (hℓ : ℓ ≤ k) (p : KMer ℓ) (s : KMer (k - ℓ)) :
    hasPrefix hℓ (concatPrefixSuffix hℓ p s) p := by
  intro j
  simp [concatPrefixSuffix_apply, j.2]

/-- Explicit bijection between `k`-mers with fixed length-`ℓ` prefix `p` and suffixes of length
`k - ℓ`. -/
def prefixCylinderEquiv {k ℓ : ℕ} (hℓ : ℓ ≤ k) (p : KMer ℓ) :
    {w : KMer k // hasPrefix hℓ w p} ≃ KMer (k - ℓ) where
  toFun w := fun j => w.1 ⟨ℓ + j.1, by omega⟩
  invFun s := ⟨concatPrefixSuffix hℓ p s, hasPrefix_concatPrefixSuffix hℓ p s⟩
  left_inv w := by
    refine Subtype.ext (funext fun ⟨i, hi⟩ => ?_)
    dsimp [concatPrefixSuffix]
    split_ifs with h
    · exact (w.2 ⟨i, h⟩).symm
    · exact congrArg w.1 (Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt h)))
  right_inv s := by
    funext j
    dsimp [concatPrefixSuffix]
    have hnot : ¬ (ℓ + j.1 < ℓ) := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1
    exact Fin.ext (Nat.add_sub_cancel_left ℓ j.1)

@[simp]
theorem prefixCylinderEquiv_symm_val {k ℓ : ℕ} (hℓ : ℓ ≤ k) (p : KMer ℓ) (s : KMer (k - ℓ)) :
    ((prefixCylinderEquiv hℓ p).symm s).1 = concatPrefixSuffix hℓ p s := by
  rfl

/-- The number of `k`-mers starting with a given length-`ℓ` prefix `p` (`ℓ ≤ k`) is `4^{k - ℓ}`
(`writeup.tex:446`). -/
theorem card_filter_hasPrefix {k ℓ : ℕ} (hℓ : ℓ ≤ k) (p : KMer ℓ) :
    (Finset.univ.filter (fun w : KMer k => hasPrefix hℓ w p)).card = 4 ^ (k - ℓ) := by
  rw [← Fintype.card_subtype, Fintype.card_congr (prefixCylinderEquiv hℓ p), card_kmer]

/-- **Asymptotic Rate of Greedy Encoding (`writeup.tex:433, 436`)**:
Encoding `M + 1` bits into a DNA strand of length `k + M * (k - ℓ)` (for `ℓ < k`) achieves rate
`(M + 1) / (k + M * (k - ℓ)) → 1 / (k - ℓ)` as `M → ∞`. -/
theorem tendsto_greedyRate {k ℓ : ℕ} (hℓk : ℓ < k) :
    Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) / ((k + M * (k - ℓ) : ℕ) : ℝ))
      atTop (𝓝 (1 / ((k - ℓ : ℕ) : ℝ))) := by
  let d : ℝ := ((k - ℓ : ℕ) : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
  have h_inv : Tendsto (fun M : ℕ => (M : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h_num : Tendsto (fun M : ℕ => 1 + (M : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add h_inv
  have h_den : Tendsto (fun M : ℕ => d + (k : ℝ) * (M : ℝ)⁻¹) atTop (𝓝 (d + (k : ℝ) * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul h_inv)
  rw [add_zero] at h_num
  rw [mul_zero, add_zero] at h_den
  have h_div : Tendsto (fun M : ℕ => (1 + (M : ℝ)⁻¹) / (d + (k : ℝ) * (M : ℝ)⁻¹))
      atTop (𝓝 (1 / d)) := h_num.div h_den hd_pos.ne'
  refine h_div.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  dsimp [d]
  field_simp [hM_ne]
  ring

/-!
## Lemma 6 Probability Bounds: Arbitrary and Balanced Mappings (`writeup.tex:435-438, 446-448`)
-/

/-- **Bad Prefix Event (`writeup.tex:446`)**:
For a fixed prefix `p : KMer ℓ` and current level `β : Fin 2`, `badPrefixEvent hℓ p β` is the set
of all mappings `f : KMer k → Fin 2` that map every `k`-mer starting with `p` to `β` (so no
`k`-mer starting with `p` maps to `1 - β`). -/
def badPrefixEvent {k ℓ : ℕ} (hℓ : ℓ ≤ k) (p : KMer ℓ) (β : Fin 2) :
    Finset (KMer k → Fin 2) :=
  Finset.univ.filter (fun f => ∀ w : KMer k, hasPrefix hℓ w p → f w = β)

@[simp]
theorem mem_badPrefixEvent_iff {k ℓ : ℕ} (hℓ : ℓ ≤ k) (p : KMer ℓ) (β : Fin 2)
    (f : KMer k → Fin 2) :
    f ∈ badPrefixEvent hℓ p β ↔ ∀ w : KMer k, hasPrefix hℓ w p → f w = β := by
  simp [badPrefixEvent]

/-- Explicit bijection between `badPrefixEvent hℓ p β` and binary functions on the complement of
the `p`-prefix cylinder. -/
def badPrefixEventEquiv {k ℓ : ℕ} (hℓ : ℓ ≤ k) (p : KMer ℓ) (β : Fin 2) :
    {f : KMer k → Fin 2 // ∀ w : KMer k, hasPrefix hℓ w p → f w = β} ≃
      ({w : KMer k // ¬ hasPrefix hℓ w p} → Fin 2) where
  toFun f := fun w => f.1 w.1
  invFun g :=
    ⟨fun w => if h : hasPrefix hℓ w p then β else g ⟨w, h⟩, by
      intro w hw
      simp only [hw, ↓reduceDIte]⟩
  left_inv f := by
    refine Subtype.ext (funext fun w => ?_)
    dsimp
    split_ifs with h
    · exact (f.2 w h).symm
    · rfl
  right_inv g := by
    funext ⟨w, hw⟩
    simp only [hw, ↓reduceDIte]

/-- The number of mappings `f : KMer k → Fin 2` in `badPrefixEvent hℓ p β` is
`2^{4^k - 4^{k - ℓ}}` (`writeup.tex:446`). -/
theorem card_badPrefixEvent {k ℓ : ℕ} (hℓ : ℓ ≤ k) (p : KMer ℓ) (β : Fin 2) :
    (badPrefixEvent hℓ p β).card = 2 ^ (4 ^ k - 4 ^ (k - ℓ)) := by
  rw [badPrefixEvent, ← Fintype.card_subtype,
    Fintype.card_congr (badPrefixEventEquiv hℓ p β), Fintype.card_fun, Fintype.card_fin,
    Fintype.card_subtype_compl, card_kmer, Fintype.card_subtype, card_filter_hasPrefix hℓ p]

theorem card_kmer_to_fin2 (k : ℕ) :
    Fintype.card (KMer k → Fin 2) = 2 ^ (4 ^ k) := by
  rw [Fintype.card_fun, Fintype.card_fin, card_kmer]

/-- Under a uniformly random mapping `f : {A,C,G,T}^k → {0, 1}`, the probability that all
`4^{k - ℓ}` windows starting with prefix `p` belong to `f⁻¹(β)` is `(1 / 2)^{4^{k - ℓ}}`
(`writeup.tex:446`). -/
theorem prob_badPrefixEvent {k ℓ : ℕ} (hℓ : ℓ ≤ k) (p : KMer ℓ) (β : Fin 2) :
    ((badPrefixEvent hℓ p β).card : ℝ) / (Fintype.card (KMer k → Fin 2) : ℝ) =
      (1 / 2 : ℝ) ^ (4 ^ (k - ℓ)) := by
  rw [card_badPrefixEvent hℓ p β, card_kmer_to_fin2]
  have hle : 4 ^ (k - ℓ) ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le k ℓ)
  push_cast
  have hpow : (2 : ℝ) ^ (4 ^ k) =
      (2 : ℝ) ^ (4 ^ k - 4 ^ (k - ℓ)) * (2 : ℝ) ^ (4 ^ (k - ℓ)) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hne : (2 : ℝ) ^ (4 ^ k - 4 ^ (k - ℓ)) ≠ 0 := by positivity
  calc (2 : ℝ) ^ (4 ^ k - 4 ^ (k - ℓ)) / (2 : ℝ) ^ (4 ^ k)
      = (2 : ℝ) ^ (4 ^ k - 4 ^ (k - ℓ)) /
          ((2 : ℝ) ^ (4 ^ k - 4 ^ (k - ℓ)) * (2 : ℝ) ^ (4 ^ (k - ℓ))) := by rw [hpow]
    _ = 1 / (2 : ℝ) ^ (4 ^ (k - ℓ)) := by rw [div_mul_eq_div_div, div_self hne]
    _ = (1 / 2 : ℝ) ^ (4 ^ (k - ℓ)) := by rw [one_div, one_div, inv_pow]

private theorem fin2_eq_sub_of_ne (x β : Fin 2) (h : x ≠ β) : x = 1 - β := by
  fin_cases x <;> fin_cases β <;> first | contradiction | rfl

private theorem fin2_ne_one_sub (β : Fin 2) : 1 - β ≠ β := by
  fin_cases β <;> decide

/-- Any mapping `f : KMer k → Fin 2` that fails `IsGreedyCompatible f ℓ hℓ` belongs to
`badPrefixEvent hℓ p (1 - β)` for some pair `(p, β) ∈ KMer ℓ × Fin 2`. -/
theorem exists_mem_badPrefixEvent_of_not_isGreedyCompatible {k ℓ : ℕ}
    {f : KMer k → Fin 2} (hℓ : ℓ ≤ k) (hf : ¬ IsGreedyCompatible f ℓ hℓ) :
    ∃ (p : KMer ℓ) (β : Fin 2), f ∈ badPrefixEvent hℓ p (1 - β) := by
  simp only [IsGreedyCompatible, not_forall, not_exists, not_and] at hf
  rcases hf with ⟨p, β, hfail⟩
  refine ⟨p, β, (mem_badPrefixEvent_iff hℓ p (1 - β) f).mpr ?_⟩
  intro w hw
  exact fin2_eq_sub_of_ne (f w) β (hfail w hw)

/-- Union bound on the number of mappings `f : KMer k → Fin 2` that are not greedy-compatible at
overlap length `ℓ` (`writeup.tex:446-447`). -/
theorem card_not_isGreedyCompatible_le {k ℓ : ℕ} (hℓ : ℓ ≤ k) :
    (Finset.univ.filter (fun f : KMer k → Fin 2 => ¬ IsGreedyCompatible f ℓ hℓ)).card ≤
      4 ^ ℓ * 2 * 2 ^ (4 ^ k - 4 ^ (k - ℓ)) := by
  let U : Finset (KMer k → Fin 2) :=
    Finset.univ.biUnion (fun p : KMer ℓ =>
      Finset.univ.biUnion (fun β : Fin 2 => badPrefixEvent hℓ p β))
  have hsub : Finset.univ.filter (fun f : KMer k → Fin 2 => ¬ IsGreedyCompatible f ℓ hℓ) ⊆ U := by
    intro f hf
    rw [mem_filter] at hf
    rcases exists_mem_badPrefixEvent_of_not_isGreedyCompatible hℓ hf.2 with ⟨p, β, hmem⟩
    refine mem_biUnion.mpr ⟨p, mem_univ p, mem_biUnion.mpr ⟨1 - β, mem_univ _, hmem⟩⟩
  calc (Finset.univ.filter (fun f : KMer k → Fin 2 => ¬ IsGreedyCompatible f ℓ hℓ)).card
      ≤ U.card := card_le_card hsub
    _ ≤ ∑ p : KMer ℓ, (Finset.univ.biUnion (fun β : Fin 2 => badPrefixEvent hℓ p β)).card :=
        card_biUnion_le
    _ ≤ ∑ p : KMer ℓ, ∑ β : Fin 2, (badPrefixEvent hℓ p β).card :=
        Finset.sum_le_sum (fun _ _ => card_biUnion_le)
    _ = 4 ^ ℓ * 2 * 2 ^ (4 ^ k - 4 ^ (k - ℓ)) := by
        simp [card_badPrefixEvent hℓ, mul_assoc]

/-- **Lemma 6 Probability Lower Bound (`writeup.tex:435-438, 446-447`)**:
A uniformly random mapping `f : {A,C,G,T}^k → {0, 1}` is greedy-compatible at length `ℓ ≤ k`
with probability at least `1 - 4^ℓ · 2 · (1 / 2)^{4^{k - ℓ}}`. -/
theorem greedyCompatible_probability_ge {k ℓ : ℕ} (hℓ : ℓ ≤ k) :
    1 - (4 : ℝ) ^ ℓ * 2 * (1 / 2 : ℝ) ^ (4 ^ (k - ℓ)) ≤
      ((Finset.univ.filter (fun f : KMer k → Fin 2 => IsGreedyCompatible f ℓ hℓ)).card : ℝ) /
        (Fintype.card (KMer k → Fin 2) : ℝ) := by
  have hpart :
      (Finset.univ.filter (fun f : KMer k → Fin 2 => IsGreedyCompatible f ℓ hℓ)).card +
        (Finset.univ.filter (fun f : KMer k → Fin 2 => ¬ IsGreedyCompatible f ℓ hℓ)).card =
        Fintype.card (KMer k → Fin 2) :=
    Finset.card_filter_add_card_filter_not _
  have htot_pos : (0 : ℝ) < (Fintype.card (KMer k → Fin 2) : ℝ) := by
    rw [card_kmer_to_fin2]
    positivity
  have hbad_le :
      ((Finset.univ.filter (fun f : KMer k → Fin 2 => ¬ IsGreedyCompatible f ℓ hℓ)).card : ℝ) /
        (Fintype.card (KMer k → Fin 2) : ℝ) ≤
      (4 : ℝ) ^ ℓ * 2 * (1 / 2 : ℝ) ^ (4 ^ (k - ℓ)) := by
    have hcard :
        ((Finset.univ.filter (fun f : KMer k → Fin 2 => ¬ IsGreedyCompatible f ℓ hℓ)).card : ℝ) ≤
          (4 : ℝ) ^ ℓ * 2 * (2 : ℝ) ^ (4 ^ k - 4 ^ (k - ℓ)) := by
      exact_mod_cast card_not_isGreedyCompatible_le hℓ
    have hdiv := div_le_div_of_nonneg_right hcard htot_pos.le
    have hprob := prob_badPrefixEvent hℓ (fun _ => .A) 0
    rw [card_badPrefixEvent hℓ] at hprob
    push_cast at hprob
    calc ((Finset.univ.filter (fun f : KMer k → Fin 2 => ¬ IsGreedyCompatible f ℓ hℓ)).card : ℝ) /
          (Fintype.card (KMer k → Fin 2) : ℝ)
        ≤ ((4 : ℝ) ^ ℓ * 2) *
            ((2 : ℝ) ^ (4 ^ k - 4 ^ (k - ℓ)) / (Fintype.card (KMer k → Fin 2) : ℝ)) := by
          simpa [mul_div_assoc] using hdiv
      _ = (4 : ℝ) ^ ℓ * 2 * (1 / 2 : ℝ) ^ (4 ^ (k - ℓ)) := by
          rw [hprob]
  have hsum_div :
      ((Finset.univ.filter (fun f : KMer k → Fin 2 => IsGreedyCompatible f ℓ hℓ)).card : ℝ) /
          (Fintype.card (KMer k → Fin 2) : ℝ) +
        ((Finset.univ.filter (fun f : KMer k → Fin 2 => ¬ IsGreedyCompatible f ℓ hℓ)).card : ℝ) /
          (Fintype.card (KMer k → Fin 2) : ℝ) = 1 := by
    rw [← add_div, ← Nat.cast_add, hpart, div_self htot_pos.ne']
  linarith

/-- The finite set of all balanced binary mappings `f : KMer k → Fin 2` (`writeup.tex:448`). -/
def balancedBinaryMaps (k : ℕ) : Finset (KMer k → Fin 2) :=
  Finset.univ.filter IsBalanced

private theorem two_mul_four_pow_div_two {k : ℕ} (hk : 1 ≤ k) :
    2 * (4 ^ k / 2) = 4 ^ k := by
  have heven : 2 ∣ 4 ^ k := by
    have h4 : 4 ^ k = 4 * 4 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    rw [h4]
    exact ⟨2 * 4 ^ (k - 1), by ring⟩
  exact Nat.mul_div_cancel' heven

private theorem isBalanced_fin2_iff_card_fiber {k : ℕ} (hk : 1 ≤ k)
    (f : KMer k → Fin 2) (β : Fin 2) :
    IsBalanced f ↔ (Finset.univ.filter (fun w : KMer k => f w = β)).card = 4 ^ k / 2 := by
  have hsum : (Finset.univ.filter (fun w : KMer k => f w = β)).card +
      (Finset.univ.filter (fun w : KMer k => f w = 1 - β)).card = 4 ^ k := by
    have hcomp : Finset.univ.filter (fun w : KMer k => f w = 1 - β) =
        Finset.univ.filter (fun w : KMer k => ¬ (f w = β)) := by
      ext w
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h heq => fin2_ne_one_sub β (h ▸ heq), fun h => fin2_eq_sub_of_ne (f w) β h⟩
    rw [hcomp, Finset.card_filter_add_card_filter_not, Finset.card_univ, card_kmer]
  have h2 := two_mul_four_pow_div_two hk
  constructor
  · intro hf
    have hmul := hf.card_fiber_mul_eq β
    omega
  · intro hcard
    have hother : (Finset.univ.filter (fun w : KMer k => f w = 1 - β)).card = 4 ^ k / 2 := by
      omega
    rw [isBalanced_iff]
    intro i j
    fin_cases β <;> fin_cases i <;> fin_cases j <;> simp_all

/-- For `1 ≤ k`, the number of balanced binary mappings `KMer k → Fin 2` is
`Nat.choose (4 ^ k) (4 ^ k / 2)` (`writeup.tex:448`). -/
theorem card_balancedBinaryMaps {k : ℕ} (hk : 1 ≤ k) :
    (balancedBinaryMaps k).card = Nat.choose (4 ^ k) (4 ^ k / 2) := by
  have hbij : (balancedBinaryMaps k).card =
      ((Finset.univ : Finset (KMer k)).powersetCard (4 ^ k / 2)).card := by
    refine Finset.card_bij (fun f _ => Finset.univ.filter (fun w : KMer k => f w = 0)) ?_ ?_ ?_
    · intro f hf
      rw [balancedBinaryMaps, mem_filter] at hf
      rw [mem_powersetCard]
      exact ⟨subset_univ _, (isBalanced_fin2_iff_card_fiber hk f 0).mp hf.2⟩
    · intro f₁ _ f₂ _ hEq
      funext w
      have hmem : w ∈ Finset.univ.filter (fun u : KMer k => f₁ u = 0) ↔
          w ∈ Finset.univ.filter (fun u : KMer k => f₂ u = 0) := by rw [hEq]
      simp only [mem_filter, mem_univ, true_and] at hmem
      by_cases h1 : f₁ w = 0
      · rw [h1, hmem.mp h1]
      · have h2 : f₂ w ≠ 0 := fun h => h1 (hmem.mpr h)
        rw [fin2_eq_sub_of_ne (f₁ w) 0 h1, fin2_eq_sub_of_ne (f₂ w) 0 h2]
    · intro S hS
      rw [mem_powersetCard] at hS
      let f : KMer k → Fin 2 := fun w => if w ∈ S then 0 else 1
      have hfilt : Finset.univ.filter (fun w : KMer k => f w = 0) = S := by
        ext w
        simp [f]
      refine ⟨f, ?_, hfilt⟩
      rw [balancedBinaryMaps, mem_filter]
      refine ⟨mem_univ _, (isBalanced_fin2_iff_card_fiber hk f 0).mpr ?_⟩
      rw [hfilt, hS.2]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, card_kmer]

/-- Exact hypergeometric count of balanced binary mappings in `badPrefixEvent hℓ p β`
(`writeup.tex:448`). -/
theorem card_balancedBinaryMaps_badPrefixEvent {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : ℓ ≤ k)
    (p : KMer ℓ) (β : Fin 2) :
    ((balancedBinaryMaps k).filter (fun f => f ∈ badPrefixEvent hℓ p β)).card =
      if 4 ^ (k - ℓ) ≤ 4 ^ k / 2 then
        Nat.choose (4 ^ k - 4 ^ (k - ℓ)) (4 ^ k / 2 - 4 ^ (k - ℓ))
      else 0 := by
  let P : Finset (KMer k) := Finset.univ.filter (fun w : KMer k => hasPrefix hℓ w p)
  have hP_card : P.card = 4 ^ (k - ℓ) := card_filter_hasPrefix hℓ p
  split_ifs with hle
  · have hbij : ((balancedBinaryMaps k).filter (fun f => f ∈ badPrefixEvent hℓ p β)).card =
        (Pᶜ.powersetCard (4 ^ k / 2 - 4 ^ (k - ℓ))).card := by
      refine Finset.card_bij
        (fun f _ => (Finset.univ.filter (fun w : KMer k => f w = β)) \ P) ?_ ?_ ?_
      · intro f hf
        rw [mem_filter, balancedBinaryMaps, mem_filter, mem_badPrefixEvent_iff] at hf
        have hPsub : P ⊆ Finset.univ.filter (fun w : KMer k => f w = β) := by
          intro w hw
          rw [mem_filter] at hw ⊢
          exact ⟨mem_univ _, hf.2 w hw.2⟩
        rw [mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro w hw
          rw [Finset.mem_sdiff] at hw
          exact Finset.mem_compl.mpr hw.2
        · rw [Finset.card_sdiff_of_subset hPsub,
            (isBalanced_fin2_iff_card_fiber hk f β).mp hf.1.2, hP_card]
      · intro f₁ hf₁ f₂ hf₂ hEq
        rw [mem_filter, mem_badPrefixEvent_iff] at hf₁ hf₂
        funext w
        by_cases hw : w ∈ P
        · rw [mem_filter] at hw
          rw [hf₁.2 w hw.2, hf₂.2 w hw.2]
        · have hmem : w ∈ (Finset.univ.filter (fun u : KMer k => f₁ u = β)) \ P ↔
              w ∈ (Finset.univ.filter (fun u : KMer k => f₂ u = β)) \ P := by rw [hEq]
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, hw,
            not_false_eq_true, and_true] at hmem
          by_cases h1 : f₁ w = β
          · rw [h1, hmem.mp h1]
          · have h2 : f₂ w ≠ β := fun h => h1 (hmem.mpr h)
            rw [fin2_eq_sub_of_ne (f₁ w) β h1, fin2_eq_sub_of_ne (f₂ w) β h2]
      · intro T hT
        rw [mem_powersetCard] at hT
        have hdisj : Disjoint P T := Finset.disjoint_left.mpr fun w hwP hwT =>
          (Finset.mem_compl.mp (hT.1 hwT)) hwP
        let f : KMer k → Fin 2 := fun w => if w ∈ P ∪ T then β else 1 - β
        have hfilt : Finset.univ.filter (fun w : KMer k => f w = β) = P ∪ T := by
          ext w
          simp only [mem_filter, mem_univ, true_and, f]
          split_ifs with hw
          · simp [hw]
          · simp [hw, fin2_ne_one_sub β]
        refine ⟨f, ?_, ?_⟩
        · rw [mem_filter, balancedBinaryMaps, mem_filter, mem_badPrefixEvent_iff]
          refine ⟨⟨mem_univ _, (isBalanced_fin2_iff_card_fiber hk f β).mpr ?_⟩, ?_⟩
          · rw [hfilt, card_union_of_disjoint hdisj, hP_card, hT.2]
            omega
          · intro w hw
            have hwP : w ∈ P := mem_filter.mpr ⟨mem_univ _, hw⟩
            simp [f, hwP]
        · rw [hfilt]
          ext w
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hwP | hwT, hnotP⟩
            · exact (hnotP hwP).elim
            · exact hwT
          · intro hwT
            exact ⟨Or.inr hwT, fun hwP => Finset.disjoint_left.mp hdisj hwP hwT⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_compl, card_kmer, hP_card]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro f hf
    rw [mem_filter, balancedBinaryMaps, mem_filter, mem_badPrefixEvent_iff] at hf
    have hPsub : P ⊆ Finset.univ.filter (fun w : KMer k => f w = β) := by
      intro w hw
      rw [mem_filter] at hw ⊢
      exact ⟨mem_univ _, hf.2 w hw.2⟩
    have hcard_le : P.card ≤ (Finset.univ.filter (fun w : KMer k => f w = β)).card :=
      Finset.card_le_card hPsub
    rw [hP_card, (isBalanced_fin2_iff_card_fiber hk f β).mp hf.1.2] at hcard_le
    exact hle hcard_le

/-- Elementary hypergeometric inequality: for all `m ≤ h`,
`2 ^ m * choose (2 * h - m) (h - m) ≤ choose (2 * h) h`. -/
theorem two_pow_mul_choose_le (h : ℕ) :
    ∀ m : ℕ, m ≤ h → 2 ^ m * Nat.choose (2 * h - m) (h - m) ≤ Nat.choose (2 * h) h
  | 0, _ => by simp
  | m + 1, hm => by
      have ih := two_pow_mul_choose_le h m (by omega)
      set a := h - (m + 1)
      have hha : h - m = a + 1 := by omega
      have h2m : 2 * h - m = (2 * h - (m + 1)) + 1 := by omega
      have hstep : 2 * Nat.choose (2 * h - (m + 1)) a ≤
          Nat.choose (2 * h - m) (h - m) := by
        rw [h2m, hha, Nat.choose_succ_succ]
        have hcmp : Nat.choose (2 * h - (m + 1)) a ≤
            Nat.choose (2 * h - (m + 1)) (a + 1) := by
          have hmul := Nat.choose_succ_right_eq (2 * h - (m + 1)) a
          have hsub_ge : a + 1 ≤ 2 * h - (m + 1) - a := by omega
          have hprod : Nat.choose (2 * h - (m + 1)) a * (a + 1) ≤
              Nat.choose (2 * h - (m + 1)) (a + 1) * (a + 1) := by
            nlinarith [hmul, Nat.mul_le_mul_left (Nat.choose (2 * h - (m + 1)) a) hsub_ge]
          exact Nat.le_of_mul_le_mul_right hprod (Nat.succ_pos a)
        rw [Nat.succ_eq_add_one]
        omega
      calc 2 ^ (m + 1) * Nat.choose (2 * h - (m + 1)) (h - (m + 1))
          = 2 ^ m * (2 * Nat.choose (2 * h - (m + 1)) a) := by rw [pow_succ]; ring
        _ ≤ 2 ^ m * Nat.choose (2 * h - m) (h - m) := Nat.mul_le_mul_left _ hstep
        _ ≤ Nat.choose (2 * h) h := ih

/-- **Balanced Bad-Prefix Probability Upper Bound (`writeup.tex:448`)**:
Under a uniformly random **balanced** binary mapping `f : KMer k → Fin 2` (`1 ≤ k`), the
probability of `badPrefixEvent hℓ p β` is at most `(1 / 2)^{4^{k - ℓ}}` (no greater than in the
unrestricted uniform model). -/
theorem prob_badPrefixEvent_balanced_le {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : ℓ ≤ k)
    (p : KMer ℓ) (β : Fin 2) :
    (((balancedBinaryMaps k).filter (fun f => f ∈ badPrefixEvent hℓ p β)).card : ℝ) /
        ((balancedBinaryMaps k).card : ℝ) ≤
      (1 / 2 : ℝ) ^ (4 ^ (k - ℓ)) := by
  rw [card_balancedBinaryMaps_badPrefixEvent hk hℓ p β, card_balancedBinaryMaps hk]
  split_ifs with hle
  · have h2h : 2 * (4 ^ k / 2) = 4 ^ k := two_mul_four_pow_div_two hk
    have hchoose_pos_nat : 0 < Nat.choose (4 ^ k) (4 ^ k / 2) :=
      Nat.choose_pos (Nat.div_le_self _ 2)
    have hchoose_pos : (0 : ℝ) < (Nat.choose (4 ^ k) (4 ^ k / 2) : ℝ) :=
      Nat.cast_pos.mpr hchoose_pos_nat
    have hineq_nat : 2 ^ (4 ^ (k - ℓ)) *
        Nat.choose (4 ^ k - 4 ^ (k - ℓ)) (4 ^ k / 2 - 4 ^ (k - ℓ)) ≤
        Nat.choose (4 ^ k) (4 ^ k / 2) := by
      simpa [h2h] using two_pow_mul_choose_le (4 ^ k / 2) (4 ^ (k - ℓ)) hle
    have hineq : (2 : ℝ) ^ (4 ^ (k - ℓ)) *
        (Nat.choose (4 ^ k - 4 ^ (k - ℓ)) (4 ^ k / 2 - 4 ^ (k - ℓ)) : ℝ) ≤
        (Nat.choose (4 ^ k) (4 ^ k / 2) : ℝ) := by
      exact_mod_cast hineq_nat
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (4 ^ (k - ℓ)) := by positivity
    rw [one_div, inv_pow, div_le_iff₀ hchoose_pos]
    calc (Nat.choose (4 ^ k - 4 ^ (k - ℓ)) (4 ^ k / 2 - 4 ^ (k - ℓ)) : ℝ)
        = ((2 : ℝ) ^ (4 ^ (k - ℓ)))⁻¹ *
            ((2 : ℝ) ^ (4 ^ (k - ℓ)) *
              (Nat.choose (4 ^ k - 4 ^ (k - ℓ)) (4 ^ k / 2 - 4 ^ (k - ℓ)) : ℝ)) := by
          field_simp [hpow_pos.ne']
      _ ≤ ((2 : ℝ) ^ (4 ^ (k - ℓ)))⁻¹ * (Nat.choose (4 ^ k) (4 ^ k / 2) : ℝ) :=
          mul_le_mul_of_nonneg_left hineq (inv_nonneg.mpr hpow_pos.le)
  · simp only [Nat.cast_zero, zero_div]
    positivity

/-- **Lemma 6 Probability Lower Bound for Balanced Mappings (`writeup.tex:448`)**:
Restricting `f : {A,C,G,T}^k → {0, 1}` (`1 ≤ k`) to uniformly random **balanced** mappings still
achieves greedy compatibility at length `ℓ ≤ k` with probability at least
`1 - 4^ℓ · 2 · (1 / 2)^{4^{k - ℓ}}`. -/
theorem greedyCompatible_probability_balanced_ge {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : ℓ ≤ k) :
    1 - (4 : ℝ) ^ ℓ * 2 * (1 / 2 : ℝ) ^ (4 ^ (k - ℓ)) ≤
      (((balancedBinaryMaps k).filter (fun f => IsGreedyCompatible f ℓ hℓ)).card : ℝ) /
        ((balancedBinaryMaps k).card : ℝ) := by
  have hpart :
      ((balancedBinaryMaps k).filter (fun f => IsGreedyCompatible f ℓ hℓ)).card +
        ((balancedBinaryMaps k).filter (fun f => ¬ IsGreedyCompatible f ℓ hℓ)).card =
        (balancedBinaryMaps k).card :=
    Finset.card_filter_add_card_filter_not _
  have htot_pos : (0 : ℝ) < ((balancedBinaryMaps k).card : ℝ) := by
    rw [card_balancedBinaryMaps hk]
    exact Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self _ 2))
  let U : Finset (KMer k → Fin 2) :=
    Finset.univ.biUnion (fun p : KMer ℓ =>
      Finset.univ.biUnion (fun β : Fin 2 =>
        (balancedBinaryMaps k).filter (fun f => f ∈ badPrefixEvent hℓ p β)))
  have hsub : (balancedBinaryMaps k).filter (fun f => ¬ IsGreedyCompatible f ℓ hℓ) ⊆ U := by
    intro f hf
    rw [mem_filter] at hf
    rcases exists_mem_badPrefixEvent_of_not_isGreedyCompatible hℓ hf.2 with ⟨p, β, hmem⟩
    exact mem_biUnion.mpr ⟨p, mem_univ p,
      mem_biUnion.mpr ⟨1 - β, mem_univ _, mem_filter.mpr ⟨hf.1, hmem⟩⟩⟩
  have hcard_bad :
      ((balancedBinaryMaps k).filter (fun f => ¬ IsGreedyCompatible f ℓ hℓ)).card ≤
        ∑ p : KMer ℓ, ∑ β : Fin 2,
          ((balancedBinaryMaps k).filter (fun f => f ∈ badPrefixEvent hℓ p β)).card := by
    calc ((balancedBinaryMaps k).filter (fun f => ¬ IsGreedyCompatible f ℓ hℓ)).card
        ≤ U.card := card_le_card hsub
      _ ≤ ∑ p : KMer ℓ, (Finset.univ.biUnion (fun β : Fin 2 =>
            (balancedBinaryMaps k).filter (fun f => f ∈ badPrefixEvent hℓ p β))).card :=
          card_biUnion_le
      _ ≤ ∑ p : KMer ℓ, ∑ β : Fin 2,
            ((balancedBinaryMaps k).filter (fun f => f ∈ badPrefixEvent hℓ p β)).card :=
          Finset.sum_le_sum (fun _ _ => card_biUnion_le)
  have hbad_le :
      (((balancedBinaryMaps k).filter (fun f => ¬ IsGreedyCompatible f ℓ hℓ)).card : ℝ) /
        ((balancedBinaryMaps k).card : ℝ) ≤
      (4 : ℝ) ^ ℓ * 2 * (1 / 2 : ℝ) ^ (4 ^ (k - ℓ)) := by
    have hcard_real :
        (((balancedBinaryMaps k).filter (fun f => ¬ IsGreedyCompatible f ℓ hℓ)).card : ℝ) ≤
          ∑ p : KMer ℓ, ∑ β : Fin 2,
            (((balancedBinaryMaps k).filter (fun f => f ∈ badPrefixEvent hℓ p β)).card : ℝ) := by
      exact_mod_cast hcard_bad
    calc (((balancedBinaryMaps k).filter (fun f => ¬ IsGreedyCompatible f ℓ hℓ)).card : ℝ) /
          ((balancedBinaryMaps k).card : ℝ)
        ≤ (∑ p : KMer ℓ, ∑ β : Fin 2,
            (((balancedBinaryMaps k).filter (fun f => f ∈ badPrefixEvent hℓ p β)).card : ℝ)) /
          ((balancedBinaryMaps k).card : ℝ) :=
          div_le_div_of_nonneg_right hcard_real htot_pos.le
      _ = ∑ p : KMer ℓ, ∑ β : Fin 2,
            (((balancedBinaryMaps k).filter (fun f => f ∈ badPrefixEvent hℓ p β)).card : ℝ) /
            ((balancedBinaryMaps k).card : ℝ) := by
          simp only [div_eq_mul_inv, Finset.sum_mul]
      _ ≤ ∑ _p : KMer ℓ, ∑ _β : Fin 2, (1 / 2 : ℝ) ^ (4 ^ (k - ℓ)) :=
          Finset.sum_le_sum fun p _ =>
            Finset.sum_le_sum fun β _ => prob_badPrefixEvent_balanced_le hk hℓ p β
      _ = (4 : ℝ) ^ ℓ * 2 * (1 / 2 : ℝ) ^ (4 ^ (k - ℓ)) := by
          simp
          ring
  have hsum_div :
      (((balancedBinaryMaps k).filter (fun f => IsGreedyCompatible f ℓ hℓ)).card : ℝ) /
          ((balancedBinaryMaps k).card : ℝ) +
        (((balancedBinaryMaps k).filter (fun f => ¬ IsGreedyCompatible f ℓ hℓ)).card : ℝ) /
          ((balancedBinaryMaps k).card : ℝ) = 1 := by
    rw [← add_div, ← Nat.cast_add, hpart, div_self htot_pos.ne']
  linarith

/-!
## Lemma 6(1)–(2): Step-Counted Checker and Max-`ℓ` Search (`writeup.tex:440-441, 450-452`)
-/

private def checkPrefixStep {k ℓ : ℕ} (f : KMer k → Fin 2) (hℓ : ℓ ≤ k) (p : KMer ℓ)
    (acc : Bool × Bool × ℕ) (s : KMer (k - ℓ)) : Bool × Bool × ℕ :=
  let val := f (concatPrefixSuffix hℓ p s)
  (acc.1 || decide (val = 0), acc.2.1 || decide (val = 1), acc.2.2 + 1)

private theorem foldl_checkPrefixStep {k ℓ : ℕ} (f : KMer k → Fin 2) (hℓ : ℓ ≤ k) (p : KMer ℓ) :
    ∀ (L : List (KMer (k - ℓ))) (b0 b1 : Bool) (n : ℕ),
      ((L.foldl (checkPrefixStep f hℓ p) (b0, b1, n)).1 = true ↔
        b0 = true ∨ ∃ s ∈ L, f (concatPrefixSuffix hℓ p s) = 0) ∧
      ((L.foldl (checkPrefixStep f hℓ p) (b0, b1, n)).2.1 = true ↔
        b1 = true ∨ ∃ s ∈ L, f (concatPrefixSuffix hℓ p s) = 1) ∧
      (L.foldl (checkPrefixStep f hℓ p) (b0, b1, n)).2.2 = n + L.length
  | [], b0, b1, n => by simp
  | s :: ts, b0, b1, n => by
      have ih := foldl_checkPrefixStep f hℓ p ts
        (b0 || decide (f (concatPrefixSuffix hℓ p s) = 0))
        (b1 || decide (f (concatPrefixSuffix hℓ p s) = 1)) (n + 1)
      refine ⟨?_, ?_, ?_⟩
      · rw [List.foldl_cons]
        simpa [checkPrefixStep, Bool.or_eq_true, decide_eq_true_iff, or_assoc] using ih.1
      · rw [List.foldl_cons]
        simpa [checkPrefixStep, Bool.or_eq_true, decide_eq_true_iff, or_assoc] using ih.2.1
      · rw [List.foldl_cons]
        have h2 := ih.2.2
        change (ts.foldl (checkPrefixStep f hℓ p)
          (b0 || decide (f (concatPrefixSuffix hℓ p s) = 0),
            b1 || decide (f (concatPrefixSuffix hℓ p s) = 1), n + 1)).2.2 =
          n + (s :: ts).length
        rw [h2, List.length_cons]
        omega

private def checkPrefixWithSteps {k ℓ : ℕ} (f : KMer k → Fin 2) (hℓ : ℓ ≤ k) (p : KMer ℓ) :
    Bool × ℕ :=
  let res := (allStrands (k - ℓ)).foldl (checkPrefixStep f hℓ p) (false, false, 0)
  (res.1 && res.2.1, res.2.2)

private theorem checkPrefixWithSteps_spec {k ℓ : ℕ} (f : KMer k → Fin 2) (hℓ : ℓ ≤ k)
    (p : KMer ℓ) :
    ((checkPrefixWithSteps f hℓ p).1 = true ↔
      ∀ β : Fin 2, ∃ w : KMer k, hasPrefix hℓ w p ∧ f w = β) ∧
    (checkPrefixWithSteps f hℓ p).2 = 4 ^ (k - ℓ) := by
  have h := foldl_checkPrefixStep f hℓ p (allStrands (k - ℓ)) false false 0
  refine ⟨?_, ?_⟩
  · simp only [checkPrefixWithSteps, Bool.and_eq_true, h.1, h.2.1, Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨⟨s0, _, hs0⟩, ⟨s1, _, hs1⟩⟩ β
      fin_cases β
      · exact ⟨concatPrefixSuffix hℓ p s0, hasPrefix_concatPrefixSuffix hℓ p s0, hs0⟩
      · exact ⟨concatPrefixSuffix hℓ p s1, hasPrefix_concatPrefixSuffix hℓ p s1, hs1⟩
    · intro hβ
      rcases hβ 0 with ⟨w0, hw0p, hw0f⟩
      rcases hβ 1 with ⟨w1, hw1p, hw1f⟩
      refine ⟨⟨prefixCylinderEquiv hℓ p ⟨w0, hw0p⟩, mem_allStrands _, ?_⟩,
        ⟨prefixCylinderEquiv hℓ p ⟨w1, hw1p⟩, mem_allStrands _, ?_⟩⟩
      · have heq := congrArg Subtype.val ((prefixCylinderEquiv hℓ p).left_inv ⟨w0, hw0p⟩)
        simpa [prefixCylinderEquiv] using (congrArg f heq).trans hw0f
      · have heq := congrArg Subtype.val ((prefixCylinderEquiv hℓ p).left_inv ⟨w1, hw1p⟩)
        simpa [prefixCylinderEquiv] using (congrArg f heq).trans hw1f
  · simp only [checkPrefixWithSteps, h.2.2, zero_add, length_allStrands]

private def checkGreedyStep {k ℓ : ℕ} (f : KMer k → Fin 2) (hℓ : ℓ ≤ k)
    (acc : Bool × ℕ) (p : KMer ℓ) : Bool × ℕ :=
  let res := checkPrefixWithSteps f hℓ p
  (acc.1 && res.1, acc.2 + res.2)

private theorem foldl_checkGreedyStep {k ℓ : ℕ} (f : KMer k → Fin 2) (hℓ : ℓ ≤ k) :
    ∀ (L : List (KMer ℓ)) (b : Bool) (n : ℕ),
      ((L.foldl (checkGreedyStep f hℓ) (b, n)).1 = true ↔
        b = true ∧ ∀ p ∈ L, (checkPrefixWithSteps f hℓ p).1 = true) ∧
      (L.foldl (checkGreedyStep f hℓ) (b, n)).2 = n + L.length * 4 ^ (k - ℓ)
  | [], b, n => by simp
  | p :: ps, b, n => by
      have ih := foldl_checkGreedyStep f hℓ ps
        (b && (checkPrefixWithSteps f hℓ p).1) (n + (checkPrefixWithSteps f hℓ p).2)
      have hsteps := (checkPrefixWithSteps_spec f hℓ p).2
      refine ⟨?_, ?_⟩
      · rw [List.foldl_cons]
        simpa [checkGreedyStep, Bool.and_eq_true, and_assoc] using ih.1
      · rw [List.foldl_cons]
        have h2 := ih.2
        change (ps.foldl (checkGreedyStep f hℓ)
          (b && (checkPrefixWithSteps f hℓ p).1,
            n + (checkPrefixWithSteps f hℓ p).2)).2 = n + (p :: ps).length * 4 ^ (k - ℓ)
        rw [h2, hsteps, List.length_cons]
        ring

/-- **Lemma 6(1) Executable Step-Counted Compatibility Checker (`writeup.tex:440, 450`)**:
Scans every prefix `p ∈ allStrands ℓ` and every suffix `s ∈ allStrands (k - ℓ)`, evaluating `f`
on `concatPrefixSuffix hℓ p s` and counting `+ 1` per `f`-evaluation. -/
def checkGreedyWithSteps {k : ℕ} (f : KMer k → Fin 2) (ℓ : ℕ) (hℓ : ℓ ≤ k) : Bool × ℕ :=
  (allStrands ℓ).foldl (checkGreedyStep f hℓ) (true, 0)

/-- Boolean decision procedure checking whether `f : KMer k → Fin 2` is greedy-compatible at length
`ℓ ≤ k` (`writeup.tex:440, 450`). -/
def checkGreedyCompatible {k : ℕ} (f : KMer k → Fin 2) (ℓ : ℕ) (hℓ : ℓ ≤ k) : Bool :=
  (checkGreedyWithSteps f ℓ hℓ).1

/-- Soundness and completeness of `checkGreedyWithSteps` (`writeup.tex:440, 450`). -/
@[simp]
theorem checkGreedyWithSteps_eq_true_iff {k : ℕ} (f : KMer k → Fin 2) (ℓ : ℕ) (hℓ : ℓ ≤ k) :
    (checkGreedyWithSteps f ℓ hℓ).1 = true ↔ IsGreedyCompatible f ℓ hℓ := by
  have h := (foldl_checkGreedyStep f hℓ (allStrands ℓ) true 0).1
  simp only [checkGreedyWithSteps, h, true_and, isGreedyCompatible_iff]
  constructor
  · intro hall p β
    exact (checkPrefixWithSteps_spec f hℓ p).1.mp (hall p (mem_allStrands p)) β
  · intro hcompat p _
    exact (checkPrefixWithSteps_spec f hℓ p).1.mpr (hcompat p)

@[simp]
theorem checkGreedyCompatible_eq_true_iff {k : ℕ} (f : KMer k → Fin 2) (ℓ : ℕ) (hℓ : ℓ ≤ k) :
    checkGreedyCompatible f ℓ hℓ = true ↔ IsGreedyCompatible f ℓ hℓ :=
  checkGreedyWithSteps_eq_true_iff f ℓ hℓ

/-- **Lemma 6(1) Complexity (`writeup.tex:440, 450`)**:
`checkGreedyWithSteps f ℓ hℓ` performs exactly `4 ^ k` evaluations of `f`. -/
theorem checkGreedyWithSteps_steps {k : ℕ} (f : KMer k → Fin 2) (ℓ : ℕ) (hℓ : ℓ ≤ k) :
    (checkGreedyWithSteps f ℓ hℓ).2 = 4 ^ k := by
  rw [checkGreedyWithSteps, (foldl_checkGreedyStep f hℓ (allStrands ℓ) true 0).2, zero_add,
    length_allStrands, ← pow_add, Nat.add_sub_of_le hℓ]

/-- The finite set of candidate overlap lengths `ℓ ∈ {1, …, k - 1}` for which `f` is
greedy-compatible (`writeup.tex:441, 452`). -/
def compatiblePrefixLengths {k : ℕ} (f : KMer k → Fin 2) : Finset ℕ :=
  (Finset.Ico 1 k).filter (fun ℓ =>
    if hℓ : ℓ ≤ k then checkGreedyCompatible f ℓ hℓ else false)

@[simp]
theorem mem_compatiblePrefixLengths_iff {k : ℕ} (f : KMer k → Fin 2) (ℓ : ℕ) :
    ℓ ∈ compatiblePrefixLengths f ↔
      1 ≤ ℓ ∧ ℓ < k ∧ ∃ hℓ : ℓ ≤ k, IsGreedyCompatible f ℓ hℓ := by
  simp only [compatiblePrefixLengths, mem_filter, mem_Ico]
  constructor
  · rintro ⟨⟨h1, hlt⟩, hchk⟩
    have hle : ℓ ≤ k := hlt.le
    simp only [hle, ↓reduceDIte, checkGreedyCompatible_eq_true_iff] at hchk
    exact ⟨h1, hlt, hle, hchk⟩
  · rintro ⟨h1, hlt, hle, hcompat⟩
    refine ⟨⟨h1, hlt⟩, ?_⟩
    simp only [hle, ↓reduceDIte, checkGreedyCompatible_eq_true_iff]
    exact hcompat

/-- **Lemma 6(2) Maximum Compatible Prefix Length (`writeup.tex:441, 452`)**:
Returns the maximum overlap length `ℓ ∈ {1, …, k - 1}` for which `f` is greedy-compatible, or `0`
if no such `ℓ` exists. -/
def maxGreedyCompatibleLen {k : ℕ} (f : KMer k → Fin 2) : ℕ :=
  (compatiblePrefixLengths f).sup id

/-- Every compatible prefix length `ℓ` with `1 ≤ ℓ < k` satisfies `ℓ ≤ maxGreedyCompatibleLen f`. -/
theorem le_maxGreedyCompatibleLen {k : ℕ} {f : KMer k → Fin 2} {ℓ : ℕ}
    (h1 : 1 ≤ ℓ) (hℓk : ℓ < k) (hf : IsGreedyCompatible f ℓ hℓk.le) :
    ℓ ≤ maxGreedyCompatibleLen f := by
  have hmem : ℓ ∈ compatiblePrefixLengths f :=
    (mem_compatiblePrefixLengths_iff f ℓ).mpr ⟨h1, hℓk, hℓk.le, hf⟩
  exact Finset.le_sup (f := id) hmem

/-- `maxGreedyCompatibleLen f` is bounded above by `k - 1`. -/
theorem maxGreedyCompatibleLen_le {k : ℕ} (f : KMer k → Fin 2) :
    maxGreedyCompatibleLen f ≤ k - 1 := by
  rw [maxGreedyCompatibleLen, Finset.sup_le_iff]
  intro ℓ hℓ
  rcases (mem_compatiblePrefixLengths_iff f ℓ).mp hℓ with ⟨_, hlt, _⟩
  dsimp
  omega

/-- If at least one compatible overlap length `1 ≤ ℓ < k` exists, then
`maxGreedyCompatibleLen f` itself lies in `{1, …, k - 1}` and is greedy-compatible for `f`. -/
theorem isGreedyCompatible_maxGreedyCompatibleLen {k : ℕ} {f : KMer k → Fin 2}
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓk : ℓ < k) (hf : IsGreedyCompatible f ℓ hℓk.le) :
    1 ≤ maxGreedyCompatibleLen f ∧
      ∃ hmax : maxGreedyCompatibleLen f < k,
        IsGreedyCompatible f (maxGreedyCompatibleLen f) hmax.le := by
  have hne : (compatiblePrefixLengths f).Nonempty :=
    ⟨ℓ, (mem_compatiblePrefixLengths_iff f ℓ).mpr ⟨h1, hℓk, hℓk.le, hf⟩⟩
  have hmem : maxGreedyCompatibleLen f ∈ compatiblePrefixLengths f := by
    rcases (Set.mem_image id (compatiblePrefixLengths f : Set ℕ)
      (maxGreedyCompatibleLen f)).mp (Finset.sup_mem_of_nonempty (f := id) hne) with
      ⟨x, hx, rfl⟩
    exact hx
  rcases (mem_compatiblePrefixLengths_iff f (maxGreedyCompatibleLen f)).mp hmem with
    ⟨hge1, hlt, _, hcompat⟩
  exact ⟨hge1, hlt, hcompat⟩

private def maxGreedyStep {k : ℕ} (f : KMer k → Fin 2) (acc : ℕ × ℕ) (ℓ : ℕ) : ℕ × ℕ :=
  if hℓ : ℓ ≤ k then
    let res := checkGreedyWithSteps f ℓ hℓ
    (if res.1 then max acc.1 ℓ else acc.1, acc.2 + res.2)
  else
    acc

private theorem foldl_maxGreedyStep {k : ℕ} (f : KMer k → Fin 2) :
    ∀ (L : List ℕ) (m n : ℕ), (∀ ℓ ∈ L, ℓ ≤ k) →
      (L.foldl (maxGreedyStep f) (m, n)).1 =
        max m ((L.toFinset.filter (fun ℓ =>
          if hℓ : ℓ ≤ k then checkGreedyCompatible f ℓ hℓ else false)).sup id) ∧
      (L.foldl (maxGreedyStep f) (m, n)).2 = n + L.length * 4 ^ k
  | [], m, n, _ => by simp
  | ℓ :: Ls, m, n, hle => by
      have hℓ : ℓ ≤ k := hle ℓ List.mem_cons_self
      have hLs : ∀ x ∈ Ls, x ≤ k := fun x hx => hle x (List.mem_cons_of_mem _ hx)
      have ih := foldl_maxGreedyStep f Ls
        (if (checkGreedyWithSteps f ℓ hℓ).1 then max m ℓ else m)
        (n + (checkGreedyWithSteps f ℓ hℓ).2) hLs
      refine ⟨?_, ?_⟩
      · rw [List.foldl_cons]
        have hstep1 : maxGreedyStep f (m, n) ℓ =
            (if (checkGreedyWithSteps f ℓ hℓ).1 then max m ℓ else m,
              n + (checkGreedyWithSteps f ℓ hℓ).2) := by
          simp [maxGreedyStep, hℓ]
        rw [hstep1, ih.1]
        have hfilt : ((ℓ :: Ls).toFinset.filter (fun x =>
            if hx : x ≤ k then checkGreedyCompatible f x hx else false)) =
            if (checkGreedyWithSteps f ℓ hℓ).1 then
              insert ℓ (Ls.toFinset.filter (fun x =>
                if hx : x ≤ k then checkGreedyCompatible f x hx else false))
            else
              Ls.toFinset.filter (fun x =>
                if hx : x ≤ k then checkGreedyCompatible f x hx else false) := by
          ext x
          by_cases hchk : (checkGreedyWithSteps f ℓ hℓ).1 = true
          · simp only [hchk, ↓reduceIte, mem_filter, List.mem_toFinset, List.mem_cons, mem_insert]
            constructor
            · rintro ⟨rfl | hx, hcond⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hx, hcond⟩
            · rintro (rfl | ⟨hx, hcond⟩)
              · exact ⟨Or.inl rfl, by simp [hℓ, checkGreedyCompatible, hchk]⟩
              · exact ⟨Or.inr hx, hcond⟩
          · have hchkF : (checkGreedyWithSteps f ℓ hℓ).1 = false :=
              Bool.eq_false_iff.mpr hchk
            simp only [hchkF, Bool.false_eq_true, ↓reduceIte, mem_filter, List.mem_toFinset,
              List.mem_cons]
            constructor
            · rintro ⟨rfl | hx, hcond⟩
              · simp [hℓ, checkGreedyCompatible, hchkF] at hcond
              · exact ⟨hx, hcond⟩
            · rintro ⟨hx, hcond⟩
              exact ⟨Or.inr hx, hcond⟩
        rw [hfilt]
        split_ifs with hchk
        · rw [Finset.sup_insert]
          dsimp
          omega
        · rfl
      · rw [List.foldl_cons]
        have hstep1 : maxGreedyStep f (m, n) ℓ =
            (if (checkGreedyWithSteps f ℓ hℓ).1 then max m ℓ else m,
              n + (checkGreedyWithSteps f ℓ hℓ).2) := by
          simp [maxGreedyStep, hℓ]
        rw [hstep1, ih.2, checkGreedyWithSteps_steps f ℓ hℓ, List.length_cons]
        ring

/-- **Lemma 6(2) Executable Step-Counted Maximum Prefix Finder (`writeup.tex:441, 452`)**:
Iterates over `ℓ ∈ List.range' 1 (k - 1)`, calls `checkGreedyWithSteps f ℓ hℓ`, accumulates the
step counts, and returns `(maxCompatibleLen, totalWindowEvals)`. -/
def maxGreedyLenWithSteps {k : ℕ} (f : KMer k → Fin 2) : ℕ × ℕ :=
  (List.range' 1 (k - 1)).foldl (maxGreedyStep f) (0, 0)

/-- `maxGreedyLenWithSteps f` computes `maxGreedyCompatibleLen f` (`writeup.tex:441, 452`). -/
theorem maxGreedyLenWithSteps_fst {k : ℕ} (f : KMer k → Fin 2) :
    (maxGreedyLenWithSteps f).1 = maxGreedyCompatibleLen f := by
  have hle : ∀ ℓ ∈ List.range' 1 (k - 1), ℓ ≤ k := by
    intro ℓ hℓ
    rw [List.mem_range'] at hℓ
    omega
  have hset : (List.range' 1 (k - 1)).toFinset = Finset.Ico 1 k := by
    ext ℓ
    simp only [List.mem_toFinset, List.mem_range', Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      omega
    · rintro ⟨h1, hlt⟩
      exact ⟨ℓ - 1, by omega, by omega⟩
  rw [maxGreedyLenWithSteps, (foldl_maxGreedyStep f (List.range' 1 (k - 1)) 0 0 hle).1,
    hset, Nat.zero_max]
  rfl

/-- **Lemma 6(2) Complexity (`writeup.tex:441, 452`)**:
`maxGreedyLenWithSteps f` performs exactly `(k - 1) * 4 ^ k` window evaluations. -/
theorem maxGreedyLenWithSteps_steps {k : ℕ} (f : KMer k → Fin 2) :
    (maxGreedyLenWithSteps f).2 = (k - 1) * 4 ^ k := by
  have hle : ∀ ℓ ∈ List.range' 1 (k - 1), ℓ ≤ k := by
    intro ℓ hℓ
    rw [List.mem_range'] at hℓ
    omega
  rw [maxGreedyLenWithSteps, (foldl_maxGreedyStep f (List.range' 1 (k - 1)) 0 0 hle).2,
    zero_add, List.length_range']

theorem maxGreedyLenWithSteps_steps_le {k : ℕ} (f : KMer k → Fin 2) :
    (maxGreedyLenWithSteps f).2 ≤ k * 4 ^ k := by
  rw [maxGreedyLenWithSteps_steps]
  exact Nat.mul_le_mul_right (4 ^ k) (Nat.sub_le k 1)


end Papers.arxiv_2102_01839
