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

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.FinCases
public import Papers.arxiv_2102_01839.Defs

/-!
# Section 4: Bounding the Capacity (`arXiv:2102.01839v1`)

This module formalizes Section 4 ("Bounding the Capacity", Lemma 4 and Figures 2–3,
`writeup.tex:203-385`) of *On Coding for an Abstracted Nanopore Channel for DNA Storage*
(`arXiv:2102.01839v1`):

1. **Lemma 4, Part 1 (Best-Case Capacity $\max_f C_f = \min(\log_2 b, 2)$)**:
   * Upper bounds `capacity_le_logb`, `capacity_le_two`, and `capacity_le_min_logb_two`.
   * Explicit balanced mapping `bestCaseMapTwo` for $b = 2$ achieving every readout of length $m$
     (`readoutCount (bestCaseMapTwo k hk) m = 2 ^ m`) and capacity $1$ (`writeup.tex:218-224`).
   * General first-base determination criterion `capacity_eq_two_of_first_base_determined` for
     $b \ge 4$ (`writeup.tex:225-226`), explicit witness `bestCaseMapGeFour`, balanced witness
     `exists_balanced_capacity_eq_two` when $4 \le b$ and $b \mid 4^k$, and exact achievability
     `exists_capacity_eq_min_logb_two` / `iSup_capacity_eq_min_logb_two` for all $k, b \ge 1$.
2. **Lemma 4, Part 2 (Worst-Case Capacity Lower Bound $\min_f C_f \ge \frac{\log_2 b}{k}$)**:
   * Non-overlapping length-$k$ window readout lower bound
     `pow_div_le_readoutCount_of_surjective` (`b ^ ((m + (k - 1)) / k) ≤ readoutCount f m`) and
     `pow_div_le_card_achievableReadouts_of_surjective` (`b ^ (n / k) ≤ |achievableReadouts f|`,
     `writeup.tex:227`).
   * Capacity lower bounds `logb_div_le_capacity_of_surjective` and
     `logb_div_le_capacity_of_isBalanced`.
3. **Lemma 4, Part 3 (Worst-Case Capacity Upper Bound $\min_f C_f \le 1$ when $b \le 2^k$)**:
   * Base-collapsing map `collapseBase : DNABase → Bool` identifying $A \sim C$ and $G \sim T$,
     induced channel mapping `collapsedMap`, readout upper bound
     `readoutCount_collapsedMap_le_two_pow` (`\le 2^n`, `writeup.tex:229-231`), and capacity bound
     `capacity_collapsedMap_le_one`.
   * Balance preservation `isBalanced_collapsedMap` and existence of balanced (`b ∣ 2 ^ k`) and
     surjective (`b ≤ 2 ^ k`) mappings with capacity at most $1$.
4. **Boundary Regimes (Figures 2 and 3, `writeup.tex:235-380`)**:
   * $b = 1$: every mapping is balanced with capacity $0$.
   * $b = 4^k$: a mapping is balanced if and only if it is bijective, and every injective/balanced
     mapping achieves `readoutCount f m = 4 ^ (m + (k - 1))` (for $m \ge 1$) and capacity $2$.
-/

public section

namespace Papers.arxiv_2102_01839

open Filter Topology Finset

private theorem logb_two_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = (n : ℝ) := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private theorem logb_four_pow (n : ℕ) : Real.logb 2 ((4 : ℝ) ^ n) = 2 * (n : ℝ) := by
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by
    rw [pow_mul]
    norm_num
  rw [h4, logb_two_pow]
  push_cast
  ring

/-!
## Part 1: Lemma 4(1) — Best-Case Capacity $\max_f C_f = \min(\log_2 b, 2)$
-/

/-- The existence of a mapping `f : KMer k → Fin b` implies `0 < b`. -/
theorem pos_of_kmer_map {k b : ℕ} (f : KMer k → Fin b) : 0 < b :=
  (f (fun _ => .A)).pos

/-- **Lemma 4(1), First Upper Bound (`writeup.tex:216`)**:
Because the number of achievable current readouts of length `m` is at most `b ^ m`, the capacity of
any mapping `f : KMer k → Fin b` satisfies `C_f ≤ log₂ b`. -/
theorem capacity_le_logb {k b : ℕ} (f : KMer k → Fin b) :
    capacity f ≤ Real.logb 2 (b : ℝ) := by
  have h1 := capacity_le_logb_readoutCount_div f one_ne_zero
  rw [Nat.cast_one, div_one] at h1
  have hcnt_nat : readoutCount f 1 ≤ b := by
    simpa using readoutCount_le_pow f 1
  have hcnt : (readoutCount f 1 : ℝ) ≤ (b : ℝ) := by
    exact_mod_cast hcnt_nat
  have hpos : (0 : ℝ) < (readoutCount f 1 : ℝ) := by
    exact_mod_cast readoutCount_pos f 1
  exact h1.trans (Real.logb_le_logb_of_le (by norm_num) hpos hcnt)

/-- For every `m : ℕ`, `log₂ (readoutCount f m) ≤ 2 * (m + (k - 1))`. -/
theorem logb_readoutCount_le_two_mul {k b : ℕ} (f : KMer k → Fin b) (m : ℕ) :
    Real.logb 2 (readoutCount f m : ℝ) ≤ 2 * ((m : ℝ) + ((k - 1 : ℕ) : ℝ)) := by
  have hpos : (0 : ℝ) < (readoutCount f m : ℝ) := by
    exact_mod_cast readoutCount_pos f m
  have hle : (readoutCount f m : ℝ) ≤ (4 : ℝ) ^ (m + (k - 1)) := by
    exact_mod_cast readoutCount_le_four_pow f m
  calc Real.logb 2 (readoutCount f m : ℝ)
      ≤ Real.logb 2 ((4 : ℝ) ^ (m + (k - 1))) :=
        Real.logb_le_logb_of_le (by norm_num) hpos hle
    _ = 2 * ((m + (k - 1) : ℕ) : ℝ) := logb_four_pow (m + (k - 1))
    _ = 2 * ((m : ℝ) + ((k - 1 : ℕ) : ℝ)) := by push_cast; ring

/-- **Lemma 4(1), Second Upper Bound (`writeup.tex:216`)**:
Because the number of achievable current readouts generated by length-`n` DNA strands is at most the
number of DNA strands `4 ^ n`, the capacity of any mapping `f : KMer k → Fin b` satisfies
`C_f ≤ 2`. -/
theorem capacity_le_two {k b : ℕ} (f : KMer k → Fin b) :
    capacity f ≤ 2 := by
  have h_upper : Tendsto (fun m : ℕ => 2 + (2 * ((k - 1 : ℕ) : ℝ)) * ((m : ℝ)⁻¹))
      atTop (𝓝 (2 + (2 * ((k - 1 : ℕ) : ℝ)) * 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
  rw [mul_zero, add_zero] at h_upper
  refine le_of_tendsto_of_tendsto (tendsto_logb_readoutCount_div_capacity f) h_upper ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hlog := logb_readoutCount_le_two_mul f m
  calc Real.logb 2 (readoutCount f m : ℝ) / (m : ℝ)
      ≤ (2 * ((m : ℝ) + ((k - 1 : ℕ) : ℝ))) / (m : ℝ) :=
        div_le_div_of_nonneg_right hlog hm_pos.le
    _ = 2 + (2 * ((k - 1 : ℕ) : ℝ)) * ((m : ℝ)⁻¹) := by
        field_simp [hm_ne]

/-- **Lemma 4(1), Combined Upper Bound (`writeup.tex:209, 216`)**:
For every mapping `f : KMer k → Fin b`, `C_f ≤ min (log₂ b) 2`. -/
theorem capacity_le_min_logb_two {k b : ℕ} (f : KMer k → Fin b) :
    capacity f ≤ min (Real.logb 2 (b : ℝ)) 2 :=
  le_min (capacity_le_logb f) (capacity_le_two f)

/-- **Best-case mapping for $b = 2$ (`writeup.tex:218-222`)**:
$$f(s_0 \cdots s_{k-1}) = \begin{cases} 0 & \text{if } s_0 \in \{A, C\}, \\
  1 & \text{otherwise.} \end{cases}$$ -/
def bestCaseMapTwo (k : ℕ) (hk : 1 ≤ k) : KMer k → Fin 2 :=
  fun s => if s ⟨0, hk⟩ = .A ∨ s ⟨0, hk⟩ = .C then 0 else 1

@[simp]
theorem bestCaseMapTwo_apply (k : ℕ) (hk : 1 ≤ k) (s : KMer k) :
    bestCaseMapTwo k hk s = if s ⟨0, hk⟩ = .A ∨ s ⟨0, hk⟩ = .C then 0 else 1 := by
  rfl

private def swapACWithGT : DNABase ≃ DNABase where
  toFun
    | .A => .G
    | .C => .T
    | .G => .A
    | .T => .C
  invFun
    | .A => .G
    | .C => .T
    | .G => .A
    | .T => .C
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

private def swapFirstBaseEquiv (k : ℕ) (hk : 1 ≤ k) : KMer k ≃ KMer k where
  toFun s j := if j = ⟨0, hk⟩ then swapACWithGT (s j) else s j
  invFun s j := if j = ⟨0, hk⟩ then swapACWithGT (s j) else s j
  left_inv s := by
    funext j
    dsimp
    by_cases hj : j = ⟨0, hk⟩
    · subst hj
      simp only [↓reduceIte]
      exact swapACWithGT.left_inv (s ⟨0, hk⟩)
    · simp [hj]
  right_inv s := by
    funext j
    dsimp
    by_cases hj : j = ⟨0, hk⟩
    · subst hj
      simp only [↓reduceIte]
      exact swapACWithGT.left_inv (s ⟨0, hk⟩)
    · simp [hj]

private theorem bestCaseMapTwo_swapFirstBaseEquiv (k : ℕ) (hk : 1 ≤ k) (s : KMer k) :
    bestCaseMapTwo k hk (swapFirstBaseEquiv k hk s) = 0 ↔ bestCaseMapTwo k hk s = 1 := by
  have h0 : swapFirstBaseEquiv k hk s ⟨0, hk⟩ = swapACWithGT (s ⟨0, hk⟩) := by
    simp [swapFirstBaseEquiv]
  simp only [bestCaseMapTwo_apply, h0]
  cases s ⟨0, hk⟩ <;> decide

private theorem fin_two_eq_one_of_ne_zero {x : Fin 2} (h : x ≠ 0) : x = 1 := by
  rcases x with ⟨_ | _ | n, hn⟩
  · exact (h rfl).elim
  · rfl
  · omega

private theorem fin_two_eq_zero_of_ne_one {x : Fin 2} (h : x ≠ 1) : x = 0 := by
  rcases x with ⟨_ | _ | n, hn⟩
  · rfl
  · exact (h rfl).elim
  · omega

/-- The paper's explicit best-case mapping `bestCaseMapTwo` for $b = 2$ is balanced
(`|f⁻¹(0)| = |f⁻¹(1)|`). -/
theorem isBalanced_bestCaseMapTwo (k : ℕ) (hk : 1 ≤ k) :
    IsBalanced (bestCaseMapTwo k hk) := by
  have h01 :
      (Finset.univ.filter (fun w : KMer k => bestCaseMapTwo k hk w = 0)).card =
        (Finset.univ.filter (fun w : KMer k => bestCaseMapTwo k hk w = 1)).card := by
    refine Finset.card_bij (fun w _ => swapFirstBaseEquiv k hk w) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨Finset.mem_univ _, fin_two_eq_one_of_ne_zero ?_⟩
      intro h0
      have h1 := (bestCaseMapTwo_swapFirstBaseEquiv k hk w).mp h0
      rw [hw.2] at h1
      exact Fin.zero_ne_one h1
    · intro w₁ _ w₂ _ hEq
      exact (swapFirstBaseEquiv k hk).injective hEq
    · intro w hw
      rw [Finset.mem_filter] at hw
      refine ⟨(swapFirstBaseEquiv k hk).symm w, ?_, (swapFirstBaseEquiv k hk).apply_symm_apply w⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fin_two_eq_zero_of_ne_one ?_⟩
      intro h_eq1
      have h0 := (bestCaseMapTwo_swapFirstBaseEquiv k hk
        ((swapFirstBaseEquiv k hk).symm w)).mpr h_eq1
      rw [(swapFirstBaseEquiv k hk).apply_symm_apply w, hw.2] at h0
      exact Fin.zero_ne_one h0.symm
  rw [isBalanced_iff]
  intro i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact h01
  · exact h01.symm
  · rfl

/-- The paper's explicit DNA strand encoding a desired readout `c : Readout 2 m` under
`bestCaseMapTwo` (`writeup.tex:223`): replace `0` with `A` and `1` with `G`, and pad the end with
`k - 1` `A`'s. -/
def bestCaseStrandTwo (k m : ℕ) (c : Readout 2 m) : Strand (m + (k - 1)) :=
  fun idx => if h : idx.1 < m then (if c ⟨idx.1, h⟩ = 0 then .A else .G) else .A

@[simp]
theorem fevalOfLen_bestCaseStrandTwo (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (c : Readout 2 m) :
    fevalOfLen (bestCaseMapTwo k hk) m (bestCaseStrandTwo k m c) = c := by
  funext i
  simp only [fevalOfLen_apply, bestCaseMapTwo_apply, bestCaseStrandTwo, Nat.add_zero, i.2,
    ↓reduceDIte]
  by_cases h0 : c i = 0
  · simp [h0]
  · simp [fin_two_eq_one_of_ne_zero h0]

/-- Under `bestCaseMapTwo`, every current readout of length `m` is achievable
(`writeup.tex:223`). -/
@[simp]
theorem achievableReadoutsOfLen_bestCaseMapTwo (k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    achievableReadoutsOfLen (bestCaseMapTwo k hk) m = Finset.univ := by
  ext c
  simp only [mem_achievableReadoutsOfLen_iff, Finset.mem_univ, iff_true]
  exact ⟨bestCaseStrandTwo k m c, fevalOfLen_bestCaseStrandTwo k hk m c⟩

@[simp]
theorem readoutCount_bestCaseMapTwo (k : ℕ) (hk : 1 ≤ k) (m : ℕ) :
    readoutCount (bestCaseMapTwo k hk) m = 2 ^ m := by
  rw [readoutCount_def, achievableReadoutsOfLen_bestCaseMapTwo, Finset.card_univ, card_readout]

/-- The explicit balanced mapping `bestCaseMapTwo` for $b = 2$ achieves capacity
`C_f = 1 = min (log₂ 2) 2` (`writeup.tex:218-224`). -/
theorem capacity_bestCaseMapTwo (k : ℕ) (hk : 1 ≤ k) :
    capacity (bestCaseMapTwo k hk) = 1 := by
  have hle : capacity (bestCaseMapTwo k hk) ≤ Real.logb 2 (2 : ℝ) :=
    capacity_le_logb (bestCaseMapTwo k hk)
  rw [Real.logb_self_eq_one (by norm_num)] at hle
  have hge : 1 ≤ capacity (bestCaseMapTwo k hk) := by
    refine ge_of_tendsto (tendsto_logb_readoutCount_div_capacity (bestCaseMapTwo k hk)) ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [readoutCount_bestCaseMapTwo, Nat.cast_pow, Nat.cast_ofNat, logb_two_pow, div_self hm_ne]
  linarith

/-- Padding a DNA strand of length `m` with `k - 1` `A`'s at the end (`writeup.tex:225-226`). -/
def padStrandWithA (k m : ℕ) (s : Strand m) : Strand (m + (k - 1)) :=
  fun idx => if h : idx.1 < m then s ⟨idx.1, h⟩ else .A

/-- **First-Base Determination Injectivity (`writeup.tex:225-226`)**:
If `f(s₀ ⋯ s_{k-1}) = f(t₀ ⋯ t_{k-1})` implies `s₀ = t₀`, then every DNA strand of length
`m + (k - 1)` ending with `k - 1` `A`'s gives rise to a distinct current readout of length `m`. -/
theorem fevalOfLen_padStrandWithA_injective {k b : ℕ} (hk : 1 ≤ k) (f : KMer k → Fin b)
    (hf : ∀ s t : KMer k, f s = f t → s ⟨0, hk⟩ = t ⟨0, hk⟩) (m : ℕ) :
    Function.Injective (fun s : Strand m => fevalOfLen f m (padStrandWithA k m s)) := by
  intro s₁ s₂ hEq
  funext i
  have hi : fevalOfLen f m (padStrandWithA k m s₁) i =
      fevalOfLen f m (padStrandWithA k m s₂) i := congrFun hEq i
  simp only [fevalOfLen_apply] at hi
  have h0 := hf _ _ hi
  simpa [padStrandWithA, i.2] using h0

/-- Under the first-base determination condition (`writeup.tex:225-226`), at least `4 ^ m` current
readouts of length `m` are achievable. -/
theorem four_pow_le_readoutCount_of_first_base_determined {k b : ℕ} (hk : 1 ≤ k)
    (f : KMer k → Fin b) (hf : ∀ s t : KMer k, f s = f t → s ⟨0, hk⟩ = t ⟨0, hk⟩) (m : ℕ) :
    4 ^ m ≤ readoutCount f m := by
  let g : Strand m → Readout b m := fun s => fevalOfLen f m (padStrandWithA k m s)
  have hinj : Function.Injective g := fevalOfLen_padStrandWithA_injective hk f hf m
  have hsub : Finset.univ.image g ⊆ achievableReadoutsOfLen f m := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨s, _, rfl⟩
    exact (mem_achievableReadoutsOfLen_iff f m (g s)).mpr ⟨padStrandWithA k m s, rfl⟩
  rw [readoutCount_def]
  calc 4 ^ m = Fintype.card (Strand m) := (card_strand m).symm
    _ = (Finset.univ : Finset (Strand m)).card := Finset.card_univ.symm
    _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (achievableReadoutsOfLen f m).card := Finset.card_le_card hsub

/-- **Lemma 4(1), Achievability for $b \ge 4$ (`writeup.tex:225-226`)**:
If `f(s₀ ⋯ s_{k-1}) = f(t₀ ⋯ t_{k-1})` implies `s₀ = t₀`, then `C_f = 2`. -/
theorem capacity_eq_two_of_first_base_determined {k b : ℕ} (hk : 1 ≤ k)
    (f : KMer k → Fin b) (hf : ∀ s t : KMer k, f s = f t → s ⟨0, hk⟩ = t ⟨0, hk⟩) :
    capacity f = 2 := by
  refine le_antisymm (capacity_le_two f) ?_
  refine ge_of_tendsto (tendsto_logb_readoutCount_div_capacity f) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hle : ((4 : ℝ) ^ m) ≤ (readoutCount f m : ℝ) := by
    exact_mod_cast four_pow_le_readoutCount_of_first_base_determined hk f hf m
  have hlog : 2 * (m : ℝ) ≤ Real.logb 2 (readoutCount f m : ℝ) := by
    calc 2 * (m : ℝ)
        = Real.logb 2 ((4 : ℝ) ^ m) := (logb_four_pow m).symm
      _ ≤ Real.logb 2 (readoutCount f m : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hle
  calc (2 : ℝ) = (2 * (m : ℝ)) / (m : ℝ) := by field_simp [hm_ne]
    _ ≤ Real.logb 2 (readoutCount f m : ℝ) / (m : ℝ) :=
        div_le_div_of_nonneg_right hlog hm_pos.le

/-- Explicit mapping achieving `C_f = 2` for any `b ≥ 4` by encoding the first base `s₀` into
`{0, 1, 2, 3} ⊆ Fin b` (`writeup.tex:225-226`). -/
def bestCaseMapGeFour (k b : ℕ) (hk : 1 ≤ k) (hb : 4 ≤ b) : KMer k → Fin b :=
  fun s => ⟨(dnaBaseEquivFin4 (s ⟨0, hk⟩)).1, by omega⟩

@[simp]
theorem bestCaseMapGeFour_apply (k b : ℕ) (hk : 1 ≤ k) (hb : 4 ≤ b) (s : KMer k) :
    bestCaseMapGeFour k b hk hb s = ⟨(dnaBaseEquivFin4 (s ⟨0, hk⟩)).1, by omega⟩ := by
  rfl

theorem bestCaseMapGeFour_first_base_determined (k b : ℕ) (hk : 1 ≤ k) (hb : 4 ≤ b) :
    ∀ s t : KMer k, bestCaseMapGeFour k b hk hb s = bestCaseMapGeFour k b hk hb t →
      s ⟨0, hk⟩ = t ⟨0, hk⟩ := by
  intro s t hEq
  have hval : (bestCaseMapGeFour k b hk hb s).1 = (bestCaseMapGeFour k b hk hb t).1 :=
    congrArg Fin.val hEq
  exact dnaBaseEquivFin4.injective (Fin.ext hval)

@[simp]
theorem capacity_bestCaseMapGeFour (k b : ℕ) (hk : 1 ≤ k) (hb : 4 ≤ b) :
    capacity (bestCaseMapGeFour k b hk hb) = 2 :=
  capacity_eq_two_of_first_base_determined hk (bestCaseMapGeFour k b hk hb)
    (bestCaseMapGeFour_first_base_determined k b hk hb)

/-- Explicit mapping achieving `C_f = log₂ b` for any `1 ≤ b ≤ 4` by mapping the first base `s₀`
surjectively onto `Fin b`. -/
def bestCaseMapLeFour (k b : ℕ) (hk : 1 ≤ k) (hb1 : 1 ≤ b) : KMer k → Fin b :=
  fun s => ⟨min (dnaBaseEquivFin4 (s ⟨0, hk⟩)).1 (b - 1), by omega⟩

@[simp]
theorem bestCaseMapLeFour_apply (k b : ℕ) (hk : 1 ≤ k) (hb1 : 1 ≤ b) (s : KMer k) :
    bestCaseMapLeFour k b hk hb1 s = ⟨min (dnaBaseEquivFin4 (s ⟨0, hk⟩)).1 (b - 1), by omega⟩ := by
  rfl

/-- DNA strand of length `m + (k - 1)` encoding an arbitrary readout `c : Readout b m` when
`b ≤ 4`. -/
def bestCaseStrandLeFour (k b m : ℕ) (hb4 : b ≤ 4) (c : Readout b m) : Strand (m + (k - 1)) :=
  fun idx =>
    if h : idx.1 < m then dnaBaseEquivFin4.symm ⟨(c ⟨idx.1, h⟩).1, by omega⟩ else .A

@[simp]
theorem fevalOfLen_bestCaseStrandLeFour (k b : ℕ) (hk : 1 ≤ k) (hb1 : 1 ≤ b) (hb4 : b ≤ 4)
    (m : ℕ) (c : Readout b m) :
    fevalOfLen (bestCaseMapLeFour k b hk hb1) m (bestCaseStrandLeFour k b m hb4 c) = c := by
  funext i
  ext
  simp only [fevalOfLen_apply, bestCaseMapLeFour, bestCaseStrandLeFour, Nat.add_zero, i.2,
    ↓reduceDIte, Equiv.apply_symm_apply]
  have hi : (c i).1 ≤ b - 1 := by omega
  exact Nat.min_eq_left hi

@[simp]
theorem achievableReadoutsOfLen_bestCaseMapLeFour (k b : ℕ) (hk : 1 ≤ k) (hb1 : 1 ≤ b)
    (hb4 : b ≤ 4) (m : ℕ) :
    achievableReadoutsOfLen (bestCaseMapLeFour k b hk hb1) m = Finset.univ := by
  ext c
  simp only [mem_achievableReadoutsOfLen_iff, Finset.mem_univ, iff_true]
  exact ⟨bestCaseStrandLeFour k b m hb4 c,
    fevalOfLen_bestCaseStrandLeFour k b hk hb1 hb4 m c⟩

@[simp]
theorem readoutCount_bestCaseMapLeFour (k b : ℕ) (hk : 1 ≤ k) (hb1 : 1 ≤ b) (hb4 : b ≤ 4)
    (m : ℕ) :
    readoutCount (bestCaseMapLeFour k b hk hb1) m = b ^ m := by
  rw [readoutCount_def, achievableReadoutsOfLen_bestCaseMapLeFour k b hk hb1 hb4, Finset.card_univ,
    card_readout]

@[simp]
theorem capacity_bestCaseMapLeFour (k b : ℕ) (hk : 1 ≤ k) (hb1 : 1 ≤ b) (hb4 : b ≤ 4) :
    capacity (bestCaseMapLeFour k b hk hb1) = Real.logb 2 (b : ℝ) := by
  refine le_antisymm (capacity_le_logb _) ?_
  refine ge_of_tendsto (tendsto_logb_readoutCount_div_capacity _) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [readoutCount_bestCaseMapLeFour k b hk hb1 hb4 m, Nat.cast_pow, Real.logb_pow,
    mul_div_cancel_left₀ _ hm_ne]

/-- **Lemma 4(1), Best-Case Capacity Achievability (`writeup.tex:209, 218-226`)**:
For all `1 ≤ k` and `1 ≤ b`, there exists a mapping `f : KMer k → Fin b` achieving the upper bound
`C_f = min (log₂ b) 2`. -/
theorem exists_capacity_eq_min_logb_two {k b : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) :
    ∃ f : KMer k → Fin b, capacity f = min (Real.logb 2 (b : ℝ)) 2 := by
  have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
    simpa using logb_four_pow 1
  by_cases hb4 : b ≤ 4
  · refine ⟨bestCaseMapLeFour k b hk hb, ?_⟩
    rw [capacity_bestCaseMapLeFour k b hk hb hb4]
    symm
    apply min_eq_left
    calc Real.logb 2 (b : ℝ)
        ≤ Real.logb 2 (4 : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast hb4)
      _ = 2 := hlog4
  · have hb_ge4 : 4 ≤ b := by omega
    refine ⟨bestCaseMapGeFour k b hk hb_ge4, ?_⟩
    rw [capacity_bestCaseMapGeFour k b hk hb_ge4]
    symm
    apply min_eq_right
    calc (2 : ℝ)
        = Real.logb 2 (4 : ℝ) := hlog4.symm
      _ ≤ Real.logb 2 (b : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hb_ge4)

/-- **Lemma 4(1), Supremum Form (`writeup.tex:209`)**:
For all `1 ≤ k` and `1 ≤ b`, `⨆ f : KMer k → Fin b, C_f = min (log₂ b) 2`. -/
theorem iSup_capacity_eq_min_logb_two {k b : ℕ} (hk : 1 ≤ k) (hb : 1 ≤ b) :
    (⨆ f : KMer k → Fin b, capacity f) = min (Real.logb 2 (b : ℝ)) 2 := by
  rcases exists_capacity_eq_min_logb_two hk hb with ⟨f₀, hf₀⟩
  have : Nonempty (KMer k → Fin b) := ⟨f₀⟩
  have hbdd : BddAbove (Set.range (fun f : KMer k → Fin b => capacity f)) := by
    refine ⟨min (Real.logb 2 (b : ℝ)) 2, ?_⟩
    rintro _ ⟨f, rfl⟩
    exact capacity_le_min_logb_two f
  refine le_antisymm (ciSup_le capacity_le_min_logb_two) ?_
  rw [← hf₀]
  exact le_ciSup hbdd f₀

/-- General balance criterion from a product equivalence: if `e : α ≃ Fin b × Fin q`, then the
first projection `a ↦ (e a).1` has every fiber of cardinality `q`. -/
private theorem card_filter_fst_equiv {α : Type*} [Fintype α] {b q : ℕ}
    (e : α ≃ Fin b × Fin q) (i : Fin b) :
    (Finset.univ.filter (fun a : α => (e a).1 = i)).card = q := by
  classical
  have hbij : (Finset.univ : Finset (Fin q)).card =
      (Finset.univ.filter (fun a : α => (e a).1 = i)).card := by
    refine Finset.card_bij (fun y _ => e.symm (i, y)) ?_ ?_ ?_
    · intro y _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp⟩
    · intro y₁ _ y₂ _ hEq
      exact (Prod.ext_iff.mp (e.symm.injective hEq)).2
    · intro a ha
      rw [Finset.mem_filter] at ha
      refine ⟨(e a).2, Finset.mem_univ _, ?_⟩
      rw [← ha.2, Prod.mk.eta, e.symm_apply_apply]
  rw [← hbij, Finset.card_univ, Fintype.card_fin]

/-- Splits a `k`-mer (for `1 ≤ k`) into its first base `s₀` and its remaining `(k - 1)`-mer. -/
private def kmerSplitFirst {k : ℕ} (hk : 1 ≤ k) : KMer k ≃ DNABase × KMer (k - 1) where
  toFun s := (s ⟨0, hk⟩, fun j => s ⟨j.1 + 1, by omega⟩)
  invFun p i := if h0 : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
  left_inv s := by
    funext ⟨i, hi⟩
    dsimp
    split_ifs with h0
    · subst h0
      rfl
    · congr 1
      ext
      dsimp
      omega
  right_inv p := by
    rcases p with ⟨b₀, tail⟩
    ext
    · rfl
    · simp

/-- When `1 ≤ k`, `4 ≤ b`, and `b ∣ 4 ^ k`, there exists a **balanced** mapping
`f : KMer k → Fin b` satisfying `C_f = 2`. -/
theorem exists_balanced_capacity_eq_two {k b : ℕ} (hk : 1 ≤ k) (hb : 4 ≤ b)
    (hdvd : b ∣ 4 ^ k) :
    ∃ f : KMer k → Fin b, IsBalanced f ∧ capacity f = 2 := by
  have h2pow : 4 ^ k = 2 ^ (2 * k) := by
    rw [pow_mul]
    norm_num
  have hdvd2 : b ∣ 2 ^ (2 * k) := h2pow ▸ hdvd
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2 with ⟨i, hi_le, rfl⟩
  have hi2 : 2 ≤ i := by
    by_contra hlt
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> omega
  let d := 2 ^ (i - 2)
  let q := 2 ^ (2 * k - i)
  have hb_eq : 4 * d = 2 ^ i := by
    dsimp [d]
    have : 4 = 2 ^ 2 := by norm_num
    rw [this, ← pow_add, Nat.add_sub_of_le hi2]
  have hdq : d * q = 4 ^ (k - 1) := by
    dsimp [d, q]
    have h4k1 : 4 ^ (k - 1) = 2 ^ (2 * (k - 1)) := by
      rw [pow_mul]
      norm_num
    rw [h4k1, ← pow_add]
    congr 1
    omega
  let eTail : KMer (k - 1) ≃ Fin d × Fin q :=
    (Fintype.equivFin (KMer (k - 1))).trans
      ((finCongr (by rw [card_kmer, hdq])).trans finProdFinEquiv.symm)
  let eAll : KMer k ≃ Fin (2 ^ i) × Fin q :=
    calc KMer k
        ≃ DNABase × KMer (k - 1) := kmerSplitFirst hk
      _ ≃ Fin 4 × (Fin d × Fin q) := Equiv.prodCongr dnaBaseEquivFin4 eTail
      _ ≃ (Fin 4 × Fin d) × Fin q := (Equiv.prodAssoc _ _ _).symm
      _ ≃ Fin (2 ^ i) × Fin q :=
          Equiv.prodCongr (finProdFinEquiv.trans (finCongr hb_eq)) (Equiv.refl _)
  let f : KMer k → Fin (2 ^ i) := fun s => (eAll s).1
  refine ⟨f, ?_, ?_⟩
  · rw [isBalanced_iff]
    intro x y
    rw [card_filter_fst_equiv eAll x, card_filter_fst_equiv eAll y]
  · refine capacity_eq_two_of_first_base_determined hk f ?_
    intro s t hEq
    have hEq' :
        (finProdFinEquiv.trans (finCongr hb_eq))
          (dnaBaseEquivFin4 (s ⟨0, hk⟩), (eTail (fun j => s ⟨j.1 + 1, by omega⟩)).1) =
        (finProdFinEquiv.trans (finCongr hb_eq))
          (dnaBaseEquivFin4 (t ⟨0, hk⟩), (eTail (fun j => t ⟨j.1 + 1, by omega⟩)).1) := hEq
    have hProd := (finProdFinEquiv.trans (finCongr hb_eq)).injective hEq'
    exact dnaBaseEquivFin4.injective (congrArg Prod.fst hProd)

/-!
## Part 2: Lemma 4(2) — Worst-Case Capacity Lower Bound $\min_f C_f \ge \frac{\log_2 b}{k}$
-/

/-- Given a surjective mapping `f : KMer k → Fin b` and a desired tuple `w` of
`q = (m + (k - 1)) / k` current readings at the non-overlapping window indices
`0, k, 2k, …, (q - 1)k`, `nonOverlappingStrand` concatenates chosen preimage `k`-mers `f⁻¹(w r)`
into a DNA strand of length `m + (k - 1)` (`writeup.tex:227`). -/
noncomputable def nonOverlappingStrand {k b : ℕ} (hk : 1 ≤ k) {f : KMer k → Fin b}
    (hf : Function.Surjective f) (m : ℕ) (w : Fin ((m + (k - 1)) / k) → Fin b) :
    Strand (m + (k - 1)) :=
  fun idx =>
    if hr : idx.1 / k < (m + (k - 1)) / k then
      Function.surjInv hf (w ⟨idx.1 / k, hr⟩) ⟨idx.1 % k, Nat.mod_lt _ hk⟩
    else
      .A

theorem mul_lt_of_lt_div_add_pred {k m r : ℕ} (hk : 1 ≤ k)
    (hr : r < (m + (k - 1)) / k) :
    r * k < m := by
  have h1 : r + 1 ≤ (m + (k - 1)) / k := Nat.succ_le_of_lt hr
  have h2 : (r + 1) * k ≤ m + (k - 1) := (Nat.le_div_iff_mul_le hk).mp h1
  have h3 : r * k + k ≤ m + (k - 1) := by
    simpa [Nat.add_one_mul] using h2
  omega

theorem fevalOfLen_nonOverlappingStrand {k b : ℕ} (hk : 1 ≤ k) {f : KMer k → Fin b}
    (hf : Function.Surjective f) (m : ℕ) (w : Fin ((m + (k - 1)) / k) → Fin b)
    (r : Fin ((m + (k - 1)) / k)) :
    fevalOfLen f m (nonOverlappingStrand hk hf m w)
      ⟨r.1 * k, mul_lt_of_lt_div_add_pred hk r.2⟩ = w r := by
  have hrk : r.1 * k < m := mul_lt_of_lt_div_add_pred hk r.2
  rw [fevalOfLen_apply]
  have hwin :
      (fun j : Fin k =>
        nonOverlappingStrand hk hf m w ⟨r.1 * k + j.1, by omega⟩) =
      Function.surjInv hf (w r) := by
    funext j
    simp only [nonOverlappingStrand]
    have hdiv : (r.1 * k + j.1) / k = r.1 := by
      rw [Nat.mul_comm r.1 k, Nat.mul_add_div hk, Nat.div_eq_zero_iff.mpr (Or.inr j.2), add_zero]
    have hmod : (r.1 * k + j.1) % k = j.1 := by
      rw [Nat.mul_comm r.1 k, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    have hr' : (r.1 * k + j.1) / k < (m + (k - 1)) / k := by
      rw [hdiv]
      exact r.2
    simp only [hr', ↓reduceDIte]
    have hq_idx : (⟨(r.1 * k + j.1) / k, hr'⟩ : Fin ((m + (k - 1)) / k)) = r :=
      Fin.ext hdiv
    have hrem_idx : (⟨(r.1 * k + j.1) % k, Nat.mod_lt _ hk⟩ : Fin k) = j :=
      Fin.ext hmod
    rw [hq_idx, hrem_idx]
  rw [hwin, Function.surjInv_eq hf]

/-- **Lemma 4(2), Non-Overlapping Window Readout Bound (`writeup.tex:227`)**:
For `1 ≤ k` and any surjective mapping `f : KMer k → Fin b`, at least
`b ^ ((m + (k - 1)) / k)` distinct current readouts of length `m` are achievable. -/
theorem pow_div_le_readoutCount_of_surjective {k b : ℕ} (hk : 1 ≤ k) {f : KMer k → Fin b}
    (hf : Function.Surjective f) (m : ℕ) :
    b ^ ((m + (k - 1)) / k) ≤ readoutCount f m := by
  let g : (Fin ((m + (k - 1)) / k) → Fin b) → Readout b m :=
    fun w => fevalOfLen f m (nonOverlappingStrand hk hf m w)
  have hinj : Function.Injective g := by
    intro w₁ w₂ hEq
    funext r
    have hr := congrFun hEq ⟨r.1 * k, mul_lt_of_lt_div_add_pred hk r.2⟩
    dsimp [g] at hr
    rw [fevalOfLen_nonOverlappingStrand, fevalOfLen_nonOverlappingStrand] at hr
    exact hr
  have hsub : Finset.univ.image g ⊆ achievableReadoutsOfLen f m := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨w, _, rfl⟩
    exact (mem_achievableReadoutsOfLen_iff f m (g w)).mpr ⟨nonOverlappingStrand hk hf m w, rfl⟩
  rw [readoutCount_def]
  calc b ^ ((m + (k - 1)) / k)
      = (Finset.univ : Finset (Fin ((m + (k - 1)) / k) → Fin b)).card := by simp
    _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (achievableReadoutsOfLen f m).card := Finset.card_le_card hsub

/-- **Lemma 4(2), Strand-Length Form of the Non-Overlapping Window Bound (`writeup.tex:227`)**:
For `1 ≤ k ≤ n` and any surjective mapping `f : KMer k → Fin b`, DNA strands of length `n`
generate at least `b ^ (n / k)` distinct current readouts. -/
theorem pow_div_le_card_achievableReadouts_of_surjective {k b n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {f : KMer k → Fin b} (hf : Function.Surjective f) :
    b ^ (n / k) ≤ (achievableReadouts f hkn).card := by
  rw [card_achievableReadouts_eq_readoutCount f hk hkn]
  have hlen : (n - k + 1) + (k - 1) = n := by omega
  simpa [hlen] using pow_div_le_readoutCount_of_surjective hk hf (n - k + 1)

/-- **Lemma 4(2), Worst-Case Capacity Lower Bound for Surjective Mappings
(`writeup.tex:210, 227`)**:
For `1 ≤ k` and any surjective mapping `f : KMer k → Fin b`, `(log₂ b) / k ≤ C_f`. -/
theorem logb_div_le_capacity_of_surjective {k b : ℕ} (hk : 1 ≤ k) {f : KMer k → Fin b}
    (hf : Function.Surjective f) :
    Real.logb 2 (b : ℝ) / (k : ℝ) ≤ capacity f := by
  have hb_pos : 0 < b := pos_of_kmer_map f
  have hb1 : 1 ≤ b := hb_pos
  have hmul_atTop : Tendsto (fun q : ℕ => q * k) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨M, fun q hq => ?_⟩
    calc M ≤ q * 1 := by omega
      _ ≤ q * k := Nat.mul_le_mul_left q hk
  have hsubseq :
      Tendsto (fun q : ℕ => Real.logb 2 (readoutCount f (q * k) : ℝ) / ((q * k : ℕ) : ℝ))
        atTop (𝓝 (capacity f)) :=
    (tendsto_logb_readoutCount_div_capacity f).comp hmul_atTop
  refine ge_of_tendsto hsubseq ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hqk_pos : (0 : ℝ) < ((q * k : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact mul_pos hq_pos hk_pos
  have hq_le : q ≤ (q * k + (k - 1)) / k := by
    rw [Nat.le_div_iff_mul_le hk]
    omega
  have hpow_le : b ^ q ≤ readoutCount f (q * k) :=
    (Nat.pow_le_pow_right hb1 hq_le).trans (pow_div_le_readoutCount_of_surjective hk hf (q * k))
  have hpow_real : ((b : ℝ) ^ q) ≤ (readoutCount f (q * k) : ℝ) := by
    exact_mod_cast hpow_le
  have hlog : (q : ℝ) * Real.logb 2 (b : ℝ) ≤ Real.logb 2 (readoutCount f (q * k) : ℝ) := by
    rw [← Real.logb_pow]
    exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_real
  calc Real.logb 2 (b : ℝ) / (k : ℝ)
      = ((q : ℝ) * Real.logb 2 (b : ℝ)) / ((q * k : ℕ) : ℝ) := by
        rw [Nat.cast_mul, mul_div_mul_left _ _ hq_pos.ne']
    _ ≤ Real.logb 2 (readoutCount f (q * k) : ℝ) / ((q * k : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hlog hqk_pos.le

/-- **Lemma 4(2), Worst-Case Capacity Lower Bound for Balanced Mappings (`writeup.tex:210, 227`)**:
For `1 ≤ k` and any balanced mapping `f : KMer k → Fin b`, `(log₂ b) / k ≤ C_f`. -/
theorem logb_div_le_capacity_of_isBalanced {k b : ℕ} (hk : 1 ≤ k) {f : KMer k → Fin b}
    (hf : IsBalanced f) :
    Real.logb 2 (b : ℝ) / (k : ℝ) ≤ capacity f :=
  logb_div_le_capacity_of_surjective hk hf.surjective

/-!
## Part 3: Lemma 4(3) — Worst-Case Capacity Upper Bound $\min_f C_f \le 1$ when $b \le 2^k$
-/

/-- Collapses the four DNA bases `{A, C, G, T}` into two equivalence classes by making `A` and `C`
indistinguishable (`false`) and `G` and `T` indistinguishable (`true`) (`writeup.tex:229`). -/
def collapseBase : DNABase → Bool
  | .A => false
  | .C => false
  | .G => true
  | .T => true

/-- Equivalence `DNABase ≃ Bool × Bool` whose first projection is `collapseBase`. -/
def dnaBaseEquivBoolProdBool : DNABase ≃ Bool × Bool where
  toFun
    | .A => (false, false)
    | .C => (false, true)
    | .G => (true, false)
    | .T => (true, true)
  invFun
    | (false, false) => .A
    | (false, true) => .C
    | (true, false) => .G
    | (true, true) => .T
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨_ | _, _ | _⟩ <;> rfl

@[simp]
theorem dnaBaseEquivBoolProdBool_fst (x : DNABase) :
    (dnaBaseEquivBoolProdBool x).1 = collapseBase x := by
  cases x <;> rfl

@[simp]
private theorem dnaBaseEquivBoolProdBool_symm_collapseBase (x : DNABase) :
    dnaBaseEquivBoolProdBool.symm (collapseBase x, (dnaBaseEquivBoolProdBool x).2) = x := by
  cases x <;> rfl

/-- Given a binary window mapping `f' : (Fin k → Bool) → Fin b`, `collapsedMap f'` is the `k`-mer
mapping `f(s) = f'(s')` obtained by collapsing `A, C ↦ false` and `G, T ↦ true`
(`writeup.tex:229-231`). -/
def collapsedMap {k b : ℕ} (f' : (Fin k → Bool) → Fin b) : KMer k → Fin b :=
  fun s => f' (fun j => collapseBase (s j))

@[simp]
theorem collapsedMap_apply {k b : ℕ} (f' : (Fin k → Bool) → Fin b) (s : KMer k) :
    collapsedMap f' s = f' (fun j => collapseBase (s j)) := by
  rfl

/-- Binary sliding-window evaluation map through which `fevalOfLen (collapsedMap f') m` factors. -/
def collapsedFevalOfLen {k b : ℕ} (f' : (Fin k → Bool) → Fin b) (m : ℕ)
    (w : Fin (m + (k - 1)) → Bool) : Readout b m :=
  fun i => f' (fun j => w ⟨i.1 + j.1, by omega⟩)

theorem fevalOfLen_collapsedMap {k b : ℕ} (f' : (Fin k → Bool) → Fin b) (m : ℕ)
    (s : Strand (m + (k - 1))) :
    fevalOfLen (collapsedMap f') m s =
      collapsedFevalOfLen f' m (fun idx => collapseBase (s idx)) := by
  funext i
  simp [fevalOfLen_apply, collapsedMap_apply, collapsedFevalOfLen]

/-- **Lemma 4(3), Readout Count Bound for Collapsed Mappings (`writeup.tex:231`)**:
For any `f' : (Fin k → Bool) → Fin b` and readout length `m`, the number of achievable current
readouts under `collapsedMap f'` is at most `2 ^ (m + (k - 1))`. -/
theorem readoutCount_collapsedMap_le_two_pow {k b : ℕ} (f' : (Fin k → Bool) → Fin b) (m : ℕ) :
    readoutCount (collapsedMap f') m ≤ 2 ^ (m + (k - 1)) := by
  have hsub : achievableReadoutsOfLen (collapsedMap f') m ⊆
      Finset.univ.image (collapsedFevalOfLen f' m) := by
    intro c hc
    rcases (mem_achievableReadoutsOfLen_iff (collapsedMap f') m c).mp hc with ⟨s, rfl⟩
    exact Finset.mem_image.mpr
      ⟨fun idx => collapseBase (s idx), Finset.mem_univ _, (fevalOfLen_collapsedMap f' m s).symm⟩
  rw [readoutCount_def]
  calc (achievableReadoutsOfLen (collapsedMap f') m).card
      ≤ (Finset.univ.image (collapsedFevalOfLen f' m)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (m + (k - 1)) → Bool)).card := Finset.card_image_le
    _ = 2 ^ (m + (k - 1)) := by simp

/-- Strand-length form of the collapsed readout bound (`writeup.tex:231`): for `1 ≤ k ≤ n`,
`(achievableReadouts (collapsedMap f') hkn).card ≤ 2 ^ n`. -/
theorem card_achievableReadouts_collapsedMap_le_two_pow {k b n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (f' : (Fin k → Bool) → Fin b) :
    (achievableReadouts (collapsedMap f') hkn).card ≤ 2 ^ n := by
  rw [card_achievableReadouts_eq_readoutCount (collapsedMap f') hk hkn]
  have hlen : (n - k + 1) + (k - 1) = n := by omega
  simpa [hlen] using readoutCount_collapsedMap_le_two_pow f' (n - k + 1)

/-- **Lemma 4(3), Capacity Upper Bound for Collapsed Mappings (`writeup.tex:231`)**:
For any `f' : (Fin k → Bool) → Fin b`, `C_{collapsedMap f'} ≤ 1`. -/
theorem capacity_collapsedMap_le_one {k b : ℕ} (f' : (Fin k → Bool) → Fin b) :
    capacity (collapsedMap f') ≤ 1 := by
  have h_upper : Tendsto (fun m : ℕ => 1 + ((k - 1 : ℕ) : ℝ) * ((m : ℝ)⁻¹))
      atTop (𝓝 (1 + ((k - 1 : ℕ) : ℝ) * 0)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
  rw [mul_zero, add_zero] at h_upper
  refine le_of_tendsto_of_tendsto
    (tendsto_logb_readoutCount_div_capacity (collapsedMap f')) h_upper ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hpos : (0 : ℝ) < (readoutCount (collapsedMap f') m : ℝ) := by
    exact_mod_cast readoutCount_pos (collapsedMap f') m
  have hle : (readoutCount (collapsedMap f') m : ℝ) ≤ (2 : ℝ) ^ (m + (k - 1)) := by
    exact_mod_cast readoutCount_collapsedMap_le_two_pow f' m
  have hlog : Real.logb 2 (readoutCount (collapsedMap f') m : ℝ) ≤
      (m : ℝ) + ((k - 1 : ℕ) : ℝ) := by
    calc Real.logb 2 (readoutCount (collapsedMap f') m : ℝ)
        ≤ Real.logb 2 ((2 : ℝ) ^ (m + (k - 1))) :=
          Real.logb_le_logb_of_le (by norm_num) hpos hle
      _ = ((m + (k - 1) : ℕ) : ℝ) := logb_two_pow (m + (k - 1))
      _ = (m : ℝ) + ((k - 1 : ℕ) : ℝ) := by push_cast; ring
  calc Real.logb 2 (readoutCount (collapsedMap f') m : ℝ) / (m : ℝ)
      ≤ ((m : ℝ) + ((k - 1 : ℕ) : ℝ)) / (m : ℝ) :=
        div_le_div_of_nonneg_right hlog hm_pos.le
    _ = 1 + ((k - 1 : ℕ) : ℝ) * ((m : ℝ)⁻¹) := by
        field_simp [hm_ne]

/-- Product decomposition of `KMer k` into the collapsed binary `k`-tuple and the intra-pair
choice bits. -/
private def kmerEquivCollapsedProd (k : ℕ) : KMer k ≃ (Fin k → Bool) × (Fin k → Bool) where
  toFun s :=
    (fun j => (dnaBaseEquivBoolProdBool (s j)).1, fun j => (dnaBaseEquivBoolProdBool (s j)).2)
  invFun p j := dnaBaseEquivBoolProdBool.symm (p.1 j, p.2 j)
  left_inv s := by
    funext j
    simp
  right_inv p := by
    rcases p with ⟨w₁, w₂⟩
    ext j <;> simp

/-- Every fiber of `collapsedMap f'` has cardinality `2 ^ k` times the corresponding fiber of `f'`.
-/
theorem card_fiber_collapsedMap {k b : ℕ} (f' : (Fin k → Bool) → Fin b) (i : Fin b) :
    (Finset.univ.filter (fun s : KMer k => collapsedMap f' s = i)).card =
      (Finset.univ.filter (fun w : Fin k → Bool => f' w = i)).card * 2 ^ k := by
  let S : Finset ((Fin k → Bool) × (Fin k → Bool)) :=
    (Finset.univ.filter (fun w : Fin k → Bool => f' w = i)) ×ˢ
      (Finset.univ : Finset (Fin k → Bool))
  have hbij :
      (Finset.univ.filter (fun s : KMer k => collapsedMap f' s = i)).card = S.card := by
    refine Finset.card_bij (fun s _ => kmerEquivCollapsedProd k s) ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter] at hs
      rw [Finset.mem_product, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
      simpa [kmerEquivCollapsedProd, collapsedMap] using hs.2
    · intro s₁ _ s₂ _ hEq
      exact (kmerEquivCollapsedProd k).injective hEq
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter] at hp
      refine ⟨(kmerEquivCollapsedProd k).symm p, ?_,
        (kmerEquivCollapsedProd k).apply_symm_apply p⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hfst : (kmerEquivCollapsedProd k ((kmerEquivCollapsedProd k).symm p)).1 = p.1 := by
        rw [(kmerEquivCollapsedProd k).apply_symm_apply]
      have hcoll :
          (fun j => collapseBase ((kmerEquivCollapsedProd k).symm p j)) = p.1 := by
        simpa [kmerEquivCollapsedProd] using hfst
      rw [collapsedMap_apply, hcoll, hp.1.2]
  rw [hbij, Finset.card_product, Finset.card_univ]
  simp

/-- If `f' : (Fin k → Bool) → Fin b` is balanced (`writeup.tex:229-231`), then `collapsedMap f'` is
a balanced mapping on `KMer k`. -/
theorem isBalanced_collapsedMap {k b : ℕ} {f' : (Fin k → Bool) → Fin b}
    (hf' : ∀ i j : Fin b,
      (Finset.univ.filter (fun w : Fin k → Bool => f' w = i)).card =
        (Finset.univ.filter (fun w : Fin k → Bool => f' w = j)).card) :
    IsBalanced (collapsedMap f') := by
  rw [isBalanced_iff]
  intro i j
  rw [card_fiber_collapsedMap, card_fiber_collapsedMap, hf' i j]

/-- **Lemma 4(3), Balanced Achievability of $C_f \le 1$ when $b \mid 2^k$
(`writeup.tex:211, 229-232`)**:
Whenever `b ∣ 2 ^ k` (so `b ≤ 2 ^ k` and `2 ^ k / b` is an integer as in `writeup.tex:230`), there
exists a balanced mapping `f : KMer k → Fin b` with `C_f ≤ 1`. -/
theorem exists_balanced_capacity_le_one {k b : ℕ} (hdvd : b ∣ 2 ^ k) :
    ∃ f : KMer k → Fin b, IsBalanced f ∧ capacity f ≤ 1 := by
  let q := 2 ^ k / b
  have hbq : b * q = 2 ^ k := Nat.mul_div_cancel' hdvd
  let e : (Fin k → Bool) ≃ Fin b × Fin q :=
    (Fintype.equivFin (Fin k → Bool)).trans
      ((finCongr (by simp [hbq])).trans finProdFinEquiv.symm)
  let f' : (Fin k → Bool) → Fin b := fun w => (e w).1
  refine ⟨collapsedMap f', ?_, capacity_collapsedMap_le_one f'⟩
  apply isBalanced_collapsedMap
  intro i j
  rw [card_filter_fst_equiv e i, card_filter_fst_equiv e j]

/-- **Lemma 4(3), Surjective Achievability of $C_f \le 1$ for all $1 \le b \le 2^k$
(`writeup.tex:211, 229-232`)**:
For every `1 ≤ b ≤ 2 ^ k`, there exists a surjective mapping `f : KMer k → Fin b` with
`C_f ≤ 1`. -/
theorem exists_surjective_capacity_le_one {k b : ℕ} (hb1 : 1 ≤ b) (hbk : b ≤ 2 ^ k) :
    ∃ f : KMer k → Fin b, Function.Surjective f ∧ capacity f ≤ 1 := by
  let e : (Fin k → Bool) ≃ Fin (2 ^ k) :=
    (Fintype.equivFin (Fin k → Bool)).trans (finCongr (by simp))
  let f' : (Fin k → Bool) → Fin b := fun w => ⟨min (e w).1 (b - 1), by omega⟩
  refine ⟨collapsedMap f', ?_, capacity_collapsedMap_le_one f'⟩
  intro i
  let w : Fin k → Bool := e.symm ⟨i.1, by omega⟩
  let s : KMer k := fun j => if w j then .G else .A
  refine ⟨s, ?_⟩
  have hcoll : (fun j => collapseBase (s j)) = w := by
    funext j
    dsimp [s]
    cases w j <;> rfl
  ext
  simp only [collapsedMap_apply, hcoll, f', w, Equiv.apply_symm_apply]
  exact Nat.min_eq_left (by omega)

/-!
## Part 4: Boundary Regimes from Figures 2 and 3 ($b = 1$ and $b = 4^k$, `writeup.tex:235-380`)
-/

/-- For `b = 1`, every mapping `f : KMer k → Fin 1` is balanced. -/
theorem isBalanced_fin_one {k : ℕ} (f : KMer k → Fin 1) :
    IsBalanced f := by
  rw [isBalanced_iff]
  intro i j
  rw [Subsingleton.elim i j]

@[simp]
theorem readoutCount_fin_one {k : ℕ} (f : KMer k → Fin 1) (m : ℕ) :
    readoutCount f m = 1 := by
  have hle := readoutCount_le_pow f m
  have hpos := one_le_readoutCount f m
  rw [one_pow] at hle
  omega

/-- At the left boundary `b = 1` of Figures 2 and 3 (`writeup.tex:268, 278, 327`), every mapping
`f : KMer k → Fin 1` has capacity `C_f = 0`. -/
@[simp]
theorem capacity_fin_one {k : ℕ} (f : KMer k → Fin 1) :
    capacity f = 0 := by
  refine le_antisymm ?_ (capacity_nonneg f)
  simpa using capacity_le_logb f

/-- At the right boundary `b = 4 ^ k` of Figures 2 and 3 (`writeup.tex:258, 268, 327`), a mapping
`f : KMer k → Fin (4 ^ k)` is balanced if and only if it is bijective. -/
theorem isBalanced_four_pow_iff_bijective {k : ℕ} (f : KMer k → Fin (4 ^ k)) :
    IsBalanced f ↔ Function.Bijective f := by
  constructor
  · intro hf
    exact (Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨hf.surjective, by simp⟩
  · intro hf
    rw [isBalanced_iff]
    intro i j
    have hcard : ∀ y : Fin (4 ^ k),
        (Finset.univ.filter (fun w : KMer k => f w = y)).card = 1 := by
      intro y
      rcases hf.2 y with ⟨w, rfl⟩
      rw [Finset.card_eq_one]
      refine ⟨w, ?_⟩
      ext w'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hf.1 h, fun h => congrArg f h⟩
    rw [hcard i, hcard j]

/-- If `1 ≤ k`, `1 ≤ m`, and `f : KMer k → Fin b` is injective, then `fevalOfLen f m` is injective
on DNA strands of length `m + (k - 1)`. -/
theorem fevalOfLen_injective_of_injective {k b : ℕ} (hk : 1 ≤ k) {f : KMer k → Fin b}
    (hf : Function.Injective f) {m : ℕ} (hm : 1 ≤ m) :
    Function.Injective (fevalOfLen f m) := by
  intro s₁ s₂ hEq
  funext idx
  by_cases hlt : idx.1 < m
  · have hEq_i := congrFun hEq ⟨idx.1, hlt⟩
    simp only [fevalOfLen_apply] at hEq_i
    have hwin := hf hEq_i
    have h0 := congrFun hwin ⟨0, hk⟩
    simpa using h0
  · have hEq_last := congrFun hEq ⟨m - 1, by omega⟩
    simp only [fevalOfLen_apply] at hEq_last
    have hwin := hf hEq_last
    have hj := congrFun hwin ⟨idx.1 - (m - 1), by omega⟩
    have hidx : (m - 1) + (idx.1 - (m - 1)) = idx.1 := by omega
    simpa [hidx] using hj

/-- If `1 ≤ k`, `1 ≤ m`, and `f : KMer k → Fin b` is injective, then
`readoutCount f m = 4 ^ (m + (k - 1))`. -/
theorem readoutCount_eq_four_pow_of_injective {k b : ℕ} (hk : 1 ≤ k) {f : KMer k → Fin b}
    (hf : Function.Injective f) {m : ℕ} (hm : 1 ≤ m) :
    readoutCount f m = 4 ^ (m + (k - 1)) := by
  have hsub : achievableReadoutsOfLen f m = Finset.univ.image (fevalOfLen f m) := by
    ext c
    simp [mem_achievableReadoutsOfLen_iff]
  rw [readoutCount_def, hsub,
    Finset.card_image_of_injective _ (fevalOfLen_injective_of_injective hk hf hm),
    Finset.card_univ, card_strand]

/-- At `b = 4 ^ k`, every balanced mapping `f : KMer k → Fin (4 ^ k)` has
`readoutCount f m = 4 ^ (m + (k - 1))` for all `1 ≤ m` and capacity `C_f = 2`. -/
theorem capacity_eq_two_of_isBalanced_four_pow {k : ℕ} (hk : 1 ≤ k)
    {f : KMer k → Fin (4 ^ k)} (hf : IsBalanced f) :
    capacity f = 2 := by
  have hbij := (isBalanced_four_pow_iff_bijective f).mp hf
  exact capacity_eq_two_of_first_base_determined hk f (fun _ _ h => by rw [hbij.1 h])

/-- **Lemma 4(1), Balanced Best-Case Achievability (`writeup.tex:209, 218-226`)**:
For all `1 ≤ k` and `b ∣ 4 ^ k`, there exists a balanced mapping `f : KMer k → Fin b` achieving
the upper bound `C_f = min (log₂ b) 2`. -/
theorem exists_balanced_capacity_eq_min_logb_two {k b : ℕ} (hk : 1 ≤ k) (hdvd : b ∣ 4 ^ k) :
    ∃ f : KMer k → Fin b, IsBalanced f ∧ capacity f = min (Real.logb 2 (b : ℝ)) 2 := by
  have h2pow : 4 ^ k = 2 ^ (2 * k) := by
    rw [pow_mul]
    norm_num
  rcases (Nat.dvd_prime_pow Nat.prime_two).mp (h2pow ▸ hdvd) with ⟨i, hi_le, rfl⟩
  match i with
  | 0 =>
      refine ⟨fun _ => 0, isBalanced_fin_one _, ?_⟩
      simp
  | 1 =>
      refine ⟨bestCaseMapTwo k hk, isBalanced_bestCaseMapTwo k hk, ?_⟩
      rw [capacity_bestCaseMapTwo k hk]
      have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
      norm_num [hlog2]
  | j + 2 =>
      have hb4 : 4 ≤ 2 ^ (j + 2) := by
        have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have hpow : 2 ^ (j + 2) = 2 ^ j * 4 := by rw [pow_add]; norm_num
        omega
      have hdvd' : 2 ^ (j + 2) ∣ 4 ^ k := by
        rw [h2pow]
        exact Nat.pow_dvd_pow 2 hi_le
      rcases exists_balanced_capacity_eq_two hk hb4 hdvd' with ⟨f, hf_bal, hf_cap⟩
      refine ⟨f, hf_bal, ?_⟩
      rw [hf_cap]
      symm
      apply min_eq_right
      have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by simpa using logb_four_pow 1
      calc (2 : ℝ) = Real.logb 2 (4 : ℝ) := hlog4.symm
        _ ≤ Real.logb 2 ((2 ^ (j + 2) : ℕ) : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hb4)

/-- **Lemma 4(1), Unified Balanced Supremum Form (`writeup.tex:209`)**:
For all `1 ≤ k` and `b ∣ 4 ^ k`, the supremum of `C_f` over all balanced mappings
`f : KMer k → Fin b` equals `min (log₂ b) 2`. -/
theorem iSup_balanced_capacity_eq_min_logb_two {k b : ℕ} (hk : 1 ≤ k) (hdvd : b ∣ 4 ^ k) :
    (⨆ (f : {f : KMer k → Fin b // IsBalanced f}), capacity f.1) =
      min (Real.logb 2 (b : ℝ)) 2 := by
  rcases exists_balanced_capacity_eq_min_logb_two hk hdvd with ⟨f₀, hf₀_bal, hf₀_cap⟩
  have : Nonempty {f : KMer k → Fin b // IsBalanced f} := ⟨⟨f₀, hf₀_bal⟩⟩
  have hbdd : BddAbove (Set.range fun f : {f : KMer k → Fin b // IsBalanced f} => capacity f.1) :=
    ⟨min (Real.logb 2 (b : ℝ)) 2, by rintro _ ⟨f, rfl⟩; exact capacity_le_min_logb_two f.1⟩
  refine le_antisymm (ciSup_le fun f => capacity_le_min_logb_two f.1) ?_
  rw [← hf₀_cap]
  exact le_ciSup hbdd ⟨f₀, hf₀_bal⟩

/-- **Lemma 4(2), Unified Balanced Infimum Lower Bound (`writeup.tex:210`)**:
For all `1 ≤ k` and `b ∣ 4 ^ k`, `(log₂ b) / k ≤ ⨅ f, C_f` over balanced mappings
`f : KMer k → Fin b`. -/
theorem logb_div_le_iInf_balanced_capacity {k b : ℕ} (hk : 1 ≤ k) (hdvd : b ∣ 4 ^ k) :
    Real.logb 2 (b : ℝ) / (k : ℝ) ≤
      ⨅ (f : {f : KMer k → Fin b // IsBalanced f}), capacity f.1 := by
  rcases exists_balanced_capacity_eq_min_logb_two hk hdvd with ⟨f₀, hf₀_bal, _⟩
  have : Nonempty {f : KMer k → Fin b // IsBalanced f} := ⟨⟨f₀, hf₀_bal⟩⟩
  exact le_ciInf fun f => logb_div_le_capacity_of_isBalanced hk f.2

/-- **Lemma 4(3), Unified Balanced Infimum Upper Bound (`writeup.tex:211`)**:
Whenever `b ∣ 2 ^ k`, the infimum of `C_f` over balanced mappings `f : KMer k → Fin b` is at most
`1`. -/
theorem iInf_balanced_capacity_le_one {k b : ℕ} (hdvd : b ∣ 2 ^ k) :
    (⨅ (f : {f : KMer k → Fin b // IsBalanced f}), capacity f.1) ≤ 1 := by
  rcases exists_balanced_capacity_le_one hdvd with ⟨f₀, hf₀_bal, hf₀_cap⟩
  have hbdd : BddBelow (Set.range fun f : {f : KMer k → Fin b // IsBalanced f} => capacity f.1) :=
    ⟨0, by rintro _ ⟨f, rfl⟩; exact capacity_nonneg f.1⟩
  exact (ciInf_le hbdd ⟨f₀, hf₀_bal⟩).trans hf₀_cap

end Papers.arxiv_2102_01839
