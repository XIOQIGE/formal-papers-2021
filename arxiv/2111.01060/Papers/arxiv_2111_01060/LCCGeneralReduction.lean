module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Blocki, Kuan Cheng, Elena
   Grigorescu, Xin Li, Yu Zheng, Minshen Zhu, "Exponential Lower Bounds for Locally Decodable
   and Correctable Codes for Insertions and Deletions", arXiv:2111.01060,
   https://arxiv.org/abs/2111.01060. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.Code.Hadamard
public import Papers.arxiv_2111_01060.Defs

import Papers.arxiv_2111_01060.DudleyVC
import Papers.arxiv_2111_01060.LCCLinearReduction

/-!
# General Insdel LCC-to-LDC Reduction via Hadamard Concatenation and VC-Dimension

This module formalizes Lemma 5 and Theorem 4 of Blocki, Cheng, Grigorescu, Li, Zheng, and Zhu,
*Exponential Lower Bounds for Locally Decodable and Correctable Codes for Insertions and
Deletions* (`arXiv:2111.01060`), under standard Lean axioms:

1. **Lemma 5 (`\label{lem:lcc_hamming}`, `LCCreduction.tex:24-34`)**:
   Any two distinct codewords $c \neq c'$ of a $(q, \delta, \varepsilon)$-insdel LCC of length $m$
   with $\varepsilon > 0$ satisfy $d_{\mathrm{Ham}}(c, c') > 2 \delta m$, and any nontrivial
   injective $(q, \delta, \varepsilon)$-insdel LCC satisfies $\delta < 1/2$.
2. **Theorem 4 (`\label{thm:LCCtoLDCreduction}`, `intro.tex:188-191`, `LCCreduction.tex:51-65`)**:
   Assuming injectivity of $C$ (see `Papers/arxiv_2111_01060/README.md`), concatenating an injective
   $(q, \delta, \varepsilon)$-insdel LCC $C : \{0,1\}^k \to \Sigma^m$ with a binary Hadamard code
   and applying Dudley's VC-dimension bound (`DudleyVC.lean`) yields a
   $(q, \delta, \varepsilon)$-insdel LDC $C' : \{0,1\}^{k'} \to \Sigma^m$ with
   $k' \ge \frac{1}{18} \frac{k}{\ln(1/\delta)}$ (preserving non-adaptivity when $C$ is
   non-adaptive).

## Main declarations

* `Papers.arxiv_2111_01060.hammingDist_gt_of_isSetInsdelLCC`,
  `Papers.arxiv_2111_01060.hammingDist_gt_of_isNonAdaptiveSetInsdelLCC`,
  `Papers.arxiv_2111_01060.hammingDist_gt_of_isInsdelLCC`,
  `Papers.arxiv_2111_01060.IsInsdelLCC.delta_lt_half`:
  Minimum Hamming distance $> 2\delta m$ and $\delta < 1/2$ for insdel LCCs (`lem:lcc_hamming`).
* `Papers.arxiv_2111_01060.hadamardInnerCode`,
  `Papers.arxiv_2111_01060.concatHadamardCode`,
  `Papers.arxiv_2111_01060.lcc_to_ldc_reduction`,
  `Papers.arxiv_2111_01060.nonAdaptive_lcc_to_ldc_reduction`:
  General LCC-to-LDC reduction via binary Hadamard concatenation and Dudley's VC-dimension bound
  (`thm:LCCtoLDCreduction`).

## Source correspondence

* Lemma 5 (`\label{lem:lcc_hamming}`, `LCCreduction.tex:24-34`) ↔
  `hammingDist_gt_of_isSetInsdelLCC`, `hammingDist_gt_of_isNonAdaptiveSetInsdelLCC`,
  `hammingDist_gt_of_isInsdelLCC`, `IsInsdelLCC.delta_lt_half`.
* Theorem 4 (`\label{thm:LCCtoLDCreduction}`, `intro.tex:188-191`, `LCCreduction.tex:51-65`) ↔
  `hadamardInnerCode`, `concatHadamardCode`, `lcc_to_ldc_reduction`,
  `nonAdaptive_lcc_to_ldc_reduction`.

-/

public section

namespace Papers.arxiv_2111_01060

open scoped List

/-! ### Lemma 5: Minimum Hamming distance of insdel LCCs -/

private theorem length_filter_add_length_filter_not {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x ↦ !p x)).length = l.length
  | [] => rfl
  | a :: l => by
    have ih := length_filter_add_length_filter_not p l
    cases hpa : p a <;> simp [hpa] <;> omega

/-- **Lemma 5 (`\label{lem:lcc_hamming}`, `LCCreduction.tex:24-34`)**:
If `S ⊆ (Fin m → α)` is a `(q, δ, ε)`-insdel LCC with `0 < ε`, then any two distinct codewords
`c ≠ c'` in `S` have Hamming distance strictly greater than `2 δ m`. -/
theorem hammingDist_gt_of_isSetInsdelLCC {q m : ℕ} {δ ε : ℝ} {α : Type*} [DecidableEq α]
    {S : Set (Fin m → α)} (hε : 0 < ε) (hS : IsSetInsdelLCC q δ ε S)
    {c c' : Fin m → α} (hc : c ∈ S) (hc' : c' ∈ S) (hne : c ≠ c') :
    2 * δ * (m : ℝ) < (hammingDist c c' : ℝ) := by
  rw [isSetInsdelLCC_def] at hS
  obtain ⟨Dec, hDec⟩ := hS
  by_contra hle
  push Not at hle
  let keep : List (Fin m) := (List.finRange m).filter (fun j ↦ decide (c j = c' j))
  let y : List α := keep.map c
  have hkeep_sub : keep <+ List.finRange m := List.filter_sublist
  have hy_sub₁ : y <+ List.ofFn c := by
    rw [List.ofFn_eq_map]
    exact hkeep_sub.map c
  have hy_eq : y = keep.map c' := by
    refine List.map_congr_left fun j hj ↦ ?_
    simpa [keep] using (List.mem_filter.mp hj).2
  have hy_sub₂ : y <+ List.ofFn c' := by
    rw [List.ofFn_eq_map, hy_eq]
    exact hkeep_sub.map c'
  have hnodup : ((List.finRange m).filter (fun j ↦ !decide (c j = c' j))).Nodup :=
    (List.nodup_finRange m).filter _
  have hham_len :
      ((List.finRange m).filter (fun j ↦ !decide (c j = c' j))).length = hammingDist c c' := by
    rw [← List.toFinset_card_of_nodup hnodup, hammingDist]
    congr 1
    ext j
    simp
  have hlen_sum := length_filter_add_length_filter_not (fun j : Fin m ↦ decide (c j = c' j))
    (List.finRange m)
  rw [List.length_finRange, hham_len] at hlen_sum
  have hy_len : y.length = m - hammingDist c c' := by
    simp only [y, List.length_map]
    exact Nat.eq_sub_of_add_eq hlen_sum
  have hdist_le_m : hammingDist c c' ≤ m := by
    simpa using (hammingDist_le_card_fintype (x := c) (y := c'))
  let yVec : Fin y.length → α := fun r ↦ y[r.1]
  have hy_ofFn : List.ofFn yVec = y := List.ext_getElem (by simp) fun i _ _ ↦ by simp [yVec]
  have hlen_sub : (List.ofFn c).length - (List.ofFn yVec).length = hammingDist c c' := by
    rw [List.length_ofFn, List.length_ofFn, hy_len, Nat.sub_sub_self hdist_le_m]
  have hseq₁ : HasInsdelSeq (List.ofFn c) (List.ofFn yVec) (hammingDist c c') :=
    hlen_sub ▸ HasInsdelSeq.of_sublist (hy_ofFn.symm ▸ hy_sub₁)
  have hlen_sub' : (List.ofFn c').length - (List.ofFn yVec).length = hammingDist c c' := by
    rw [List.length_ofFn, List.length_ofFn, hy_len, Nat.sub_sub_self hdist_le_m]
  have hseq₂ : HasInsdelSeq (List.ofFn c') (List.ofFn yVec) (hammingDist c c') :=
    hlen_sub' ▸ HasInsdelSeq.of_sublist (hy_ofFn.symm ▸ hy_sub₂)
  have hd₁ : (insdelDist (List.ofFn c) (List.ofFn yVec) : ℝ) ≤ δ * (2 * (m : ℝ)) := by
    have hnat : (insdelDist (List.ofFn c) (List.ofFn yVec) : ℝ) ≤ (hammingDist c c' : ℝ) :=
      by exact_mod_cast hseq₁.insdelDist_le
    linarith
  have hd₂ : (insdelDist (List.ofFn c') (List.ofFn yVec) : ℝ) ≤ δ * (2 * (m : ℝ)) := by
    have hnat : (insdelDist (List.ofFn c') (List.ofFn yVec) : ℝ) ≤ (hammingDist c c' : ℝ) :=
      by exact_mod_cast hseq₂.insdelDist_le
    linarith
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hp₁ := hDec c hc yVec hd₁ i
  have hp₂ := hDec c' hc' yVec hd₂ i
  have hsum := treeDecProb_add_le_one_of_ne (Dec y.length i) yVec hi
  linarith

/-- Non-adaptive subset-based form of Lemma 5 (`lem:lcc_hamming`). -/
theorem hammingDist_gt_of_isNonAdaptiveSetInsdelLCC {q m : ℕ} {δ ε : ℝ} {α : Type*}
    [DecidableEq α] {S : Set (Fin m → α)} (hε : 0 < ε)
    (hS : IsNonAdaptiveSetInsdelLCC q δ ε S) {c c' : Fin m → α} (hc : c ∈ S) (hc' : c' ∈ S)
    (hne : c ≠ c') :
    2 * δ * (m : ℝ) < (hammingDist c c' : ℝ) :=
  hammingDist_gt_of_isSetInsdelLCC hε hS.isSetInsdelLCC hc hc' hne

/-- Function-encoding form of Lemma 5 (`lem:lcc_hamming`): for an injective `(q, δ, ε)`-insdel
LCC `C` with `0 < ε`, distinct messages `x ≠ x'` satisfy `2 δ m < hammingDist (C x) (C x')`. -/
theorem hammingDist_gt_of_isInsdelLCC {q n m : ℕ} {δ ε : ℝ} {α : Type*} [DecidableEq α]
    {C : (Fin n → Bool) → (Fin m → α)} (hε : 0 < ε) (hC_inj : Function.Injective C)
    (hC : IsInsdelLCC q δ ε C) {x x' : Fin n → Bool} (hne : x ≠ x') :
    2 * δ * (m : ℝ) < (hammingDist (C x) (C x') : ℝ) :=
  hammingDist_gt_of_isSetInsdelLCC hε ((isSetInsdelLCC_range_iff C).mpr hC)
    (Set.mem_range_self x) (Set.mem_range_self x') (fun h ↦ hne (hC_inj h))

/-- Every injective `(q, δ, ε)`-insdel LCC with `1 ≤ n` and `0 < ε` necessarily satisfies
`δ < 1 / 2`. -/
theorem IsInsdelLCC.delta_lt_half {q n m : ℕ} {δ ε : ℝ} {α : Type*} [DecidableEq α]
    {C : (Fin n → Bool) → (Fin m → α)} (hn : 1 ≤ n) (hε : 0 < ε)
    (hC_inj : Function.Injective C) (hC : IsInsdelLCC q δ ε C) :
    δ < 1 / 2 := by
  rw [isInsdelLCC_def] at hC
  obtain ⟨Dec, hDec⟩ := hC
  by_contra hge
  have hδ : 1 / 2 ≤ δ := le_of_not_gt hge
  let x₀ : Fin n → Bool := fun _ ↦ false
  let x₁ : Fin n → Bool := fun _ ↦ true
  have hx_ne : x₀ ≠ x₁ := fun h ↦ by
    have h0 := congrFun h ⟨0, hn⟩
    simp [x₀, x₁] at h0
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (fun h ↦ hx_ne (hC_inj h))
  let y₀ : Fin 0 → α := Fin.elim0
  have hd (x : Fin n → Bool) :
      (insdelDist (List.ofFn (C x)) (List.ofFn y₀) : ℝ) ≤ δ * (2 * (m : ℝ)) := by
    have hnil : List.ofFn y₀ = ([] : List α) := List.ofFn_zero
    rw [hnil, insdelDist_nil_right, List.length_ofFn]
    nlinarith
  have hp₀ := hDec x₀ y₀ (hd x₀) i₀
  have hp₁ := hDec x₁ y₀ (hd x₁) i₀
  have hsum := treeDecProb_add_le_one_of_ne (Dec 0 i₀) y₀ hi₀
  linarith

/-! ### Theorem 4: General LCC-to-LDC reduction via Hadamard concatenation and VC-dimension -/

/-- Explicit binary Hadamard inner code $C^0 : \{0, 1\}^s \to \{0, 1\}^{2^s}$ built from
`Cslib.BitString.hadamardCode` and `Cslib.BitString.equivFin`. -/
def hadamardInnerCode (s : ℕ) (u : Fin s → Bool) : Fin (2 ^ s) → Bool :=
  fun r ↦ Cslib.BitString.hadamardCode u ((Cslib.BitString.equivFin s).symm r)

theorem hadamardInnerCode_apply (s : ℕ) (u : Fin s → Bool) (r : Fin (2 ^ s)) :
    hadamardInnerCode s u r =
      Cslib.BitString.hadamardCode u ((Cslib.BitString.equivFin s).symm r) := by
  rfl

/-- Any two distinct vectors `u ≠ v` in `Fin s → Bool` have exact Hamming distance `2 ^ (s - 1)`
under `hadamardInnerCode s`. -/
theorem hammingDist_hadamardInnerCode {s : ℕ} {u v : Fin s → Bool} (hne : u ≠ v) :
    hammingDist (hadamardInnerCode s u) (hadamardInnerCode s v) = 2 ^ (s - 1) := by
  have hs_pos : 1 ≤ s := by
    obtain ⟨i, _⟩ := Function.ne_iff.mp hne
    have := i.2
    omega
  have hequiv :
      hammingDist (hadamardInnerCode s u) (hadamardInnerCode s v) =
        hammingDist (Cslib.BitString.hadamardCode u) (Cslib.BitString.hadamardCode v) := by
    refine Finset.card_equiv (Cslib.BitString.equivFin s).symm ?_
    intro r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hadamardInnerCode_apply]
  have h2 := Cslib.BitString.two_mul_hammingDist_hadamardCode hne
  rw [Fintype.card_fin] at h2
  have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
    cases s with
    | zero => omega
    | succ s' => simp [pow_succ']
  rw [hequiv]
  omega

/-- Concatenation $C^1 : \{0, 1\}^k \to \{0, 1\}^{m 2^s}$ of an outer code `C` with the binary
Hadamard inner code `hadamardInnerCode s` via an embedding `embed : α ↪ (Fin s → Bool)`. -/
def concatHadamardCode {k m s : ℕ} {α : Type*} (C : (Fin k → Bool) → (Fin m → α))
    (embed : α ↪ (Fin s → Bool)) (x : Fin k → Bool) : Fin (m * 2 ^ s) → Bool :=
  fun idx ↦
    let p := finProdFinEquiv.symm idx
    hadamardInnerCode s (embed (C x p.1)) p.2

theorem concatHadamardCode_def {k m s : ℕ} {α : Type*} (C : (Fin k → Bool) → (Fin m → α))
    (embed : α ↪ (Fin s → Bool)) (x : Fin k → Bool) :
    concatHadamardCode C embed x = fun idx ↦
      let p := finProdFinEquiv.symm idx
      hadamardInnerCode s (embed (C x p.1)) p.2 := by
  rfl

@[simp, grind =]
theorem concatHadamardCode_apply {k m s : ℕ} {α : Type*} (C : (Fin k → Bool) → (Fin m → α))
    (embed : α ↪ (Fin s → Bool)) (x : Fin k → Bool) (idx : Fin (m * 2 ^ s)) :
    concatHadamardCode C embed x idx =
      hadamardInnerCode s (embed (C x (finProdFinEquiv.symm idx).1))
        (finProdFinEquiv.symm idx).2 := by
  rfl

/-- Exact Hamming distance of concatenated codewords:
`hammingDist (C¹ x) (C¹ x') = hammingDist (C x) (C x') * 2 ^ (s - 1)`. -/
theorem hammingDist_concatHadamardCode {k m s : ℕ} {α : Type*} [DecidableEq α]
    (C : (Fin k → Bool) → (Fin m → α)) (embed : α ↪ (Fin s → Bool))
    (x x' : Fin k → Bool) :
    hammingDist (concatHadamardCode C embed x) (concatHadamardCode C embed x') =
      hammingDist (C x) (C x') * 2 ^ (s - 1) := by
  have heq : hammingDist (concatHadamardCode C embed x) (concatHadamardCode C embed x') =
      (Finset.univ.filter fun p : Fin m × Fin (2 ^ s) ↦
        hadamardInnerCode s (embed (C x p.1)) p.2 ≠
          hadamardInnerCode s (embed (C x' p.1)) p.2).card := by
    refine Finset.card_equiv finProdFinEquiv.symm ?_
    intro idx
    simp [concatHadamardCode_apply]
  rw [heq, Finset.card_filter, Fintype.sum_prod_type]
  have hblock (j : Fin m) :
      (∑ r : Fin (2 ^ s),
        if hadamardInnerCode s (embed (C x j)) r ≠ hadamardInnerCode s (embed (C x' j)) r
        then 1 else 0) =
      if C x j ≠ C x' j then 2 ^ (s - 1) else 0 := by
    by_cases hj : C x j = C x' j
    · simp [hj]
    · have hne : embed (C x j) ≠ embed (C x' j) := fun h ↦ hj (embed.injective h)
      have hhd := hammingDist_hadamardInnerCode hne
      simp only [hj, ne_eq, not_false_eq_true, ↓reduceIte]
      simpa [hammingDist, Finset.card_filter] using hhd
  simp_rw [hblock]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  rfl

/-- Concatenating an injective outer code `C` with `hadamardInnerCode s` preserves
injectivity. -/
theorem concatHadamardCode_injective {k m s : ℕ} {α : Type*}
    {C : (Fin k → Bool) → (Fin m → α)} (embed : α ↪ (Fin s → Bool))
    (hC_inj : Function.Injective C) :
    Function.Injective (concatHadamardCode C embed) := by
  classical
  intro x x' h
  by_contra hne
  have hhd := hammingDist_concatHadamardCode C embed x x'
  have hc_pos : 0 < hammingDist (C x) (C x') := hammingDist_pos.mpr (fun hC ↦ hne (hC_inj hC))
  have h2_pos : 0 < 2 ^ (s - 1) := Nat.two_pow_pos _
  have h_pos : 0 < hammingDist (concatHadamardCode C embed x) (concatHadamardCode C embed x') := by
    rw [hhd]
    exact Nat.mul_pos hc_pos h2_pos
  rw [h, hammingDist_self] at h_pos
  exact Nat.lt_irrefl 0 h_pos

private theorem one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  linarith

private theorem exists_shattered_reencoding {q k m : ℕ} {δ ε : ℝ} {α : Type*}
    [Finite α] [DecidableEq α] (hk : 1 ≤ k) (hδ : 0 < δ) (hε : 0 < ε)
    {C : (Fin k → Bool) → (Fin m → α)} (hC_inj : Function.Injective C)
    (hC : IsInsdelLCC q δ ε C) :
    ∃ (k' : ℕ) (C' : (Fin k' → Bool) → (Fin m → α))
      (zOf : (Fin k' → Bool) → (Fin k → Bool))
      (coord : Fin k' → Fin m) (post : Fin k' → α → Bool),
      1 ≤ k' ∧ (1 / 18 : ℝ) * ((k : ℝ) / Real.log (1 / δ)) ≤ (k' : ℝ) ∧
        (∀ x, C' x = C (zOf x)) ∧ ∀ x i, post i (C' x (coord i)) = x i := by
  have _ : Fintype α := Fintype.ofFinite α
  let s : ℕ := Nat.clog 2 (Fintype.card α) + 1
  have hs_ge : 1 ≤ s := Nat.le_add_left 1 _
  have hcard_le : Fintype.card α ≤ 2 ^ s :=
    (Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card α)).trans
      (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ _))
  let embed : α ↪ (Fin s → Bool) :=
    (Fintype.equivFin α).toEmbedding.trans
      ((Fin.castLEEmb hcard_le).trans (Cslib.BitString.equivFin s).symm.toEmbedding)
  let C1 := concatHadamardCode C embed
  have hC1_inj : Function.Injective C1 := concatHadamardCode_injective embed hC_inj
  let A : Finset (Fin (m * 2 ^ s) → Bool) := Finset.univ.image C1
  have hA_card : A.card = 2 ^ k := by
    rw [Finset.card_image_of_injective _ hC1_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
  have hA_ne : A.Nonempty := ⟨C1 (fun _ ↦ false), Finset.mem_image_of_mem C1 (Finset.mem_univ _)⟩
  have hδ_lt : δ < 1 / 2 := IsInsdelLCC.delta_lt_half hk hε hC_inj hC
  have hsqrt_pos : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hsqrt_le : Real.sqrt δ ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hdist : ∀ u ∈ A, ∀ v ∈ A, u ≠ v →
      (hammingDist u v : ℝ) ≥ (Real.sqrt δ) ^ 2 * ((m * 2 ^ s : ℕ) : ℝ) := by
    intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨x', _, rfl⟩
    have hx_ne : x ≠ x' := fun h ↦ huv (congrArg C1 h)
    have hgt : 2 * δ * (m : ℝ) < (hammingDist (C x) (C x') : ℝ) :=
      hammingDist_gt_of_isInsdelLCC hε hC_inj hC hx_ne
    have hpow : 2 * 2 ^ (s - 1) = 2 ^ s := by
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hs_ge
      rw [ht, Nat.add_sub_cancel, pow_succ']
    have hcast : (hammingDist (C1 x) (C1 x') : ℝ) =
        (hammingDist (C x) (C x') : ℝ) * ((2 ^ (s - 1) : ℕ) : ℝ) := by
      exact_mod_cast hammingDist_concatHadamardCode C embed x x'
    have hpowR : (2 : ℝ) * ((2 ^ (s - 1) : ℕ) : ℝ) = ((2 ^ s : ℕ) : ℝ) := by exact_mod_cast hpow
    rw [ge_iff_le, Real.sq_sqrt hδ.le, hcast, Nat.cast_mul]
    calc
      δ * ((m : ℝ) * ((2 ^ s : ℕ) : ℝ))
        = δ * (m : ℝ) * (2 * ((2 ^ (s - 1) : ℕ) : ℝ)) := by rw [hpowR]; ring
      _ = (2 * δ * (m : ℝ)) * ((2 ^ (s - 1) : ℕ) : ℝ) := by ring
      _ ≤ (hammingDist (C x) (C x') : ℝ) * ((2 ^ (s - 1) : ℕ) : ℝ) := by gcongr
  have hvc := vcDimBool_ge_of_hammingDist_ge A hsqrt_pos hsqrt_le hdist
  let k' : ℕ := vcDimBool A
  have hlog2_lt : Real.log 2 < Real.log (1 / δ) :=
    Real.log_lt_log (by norm_num) (by rw [lt_div_iff₀ hδ]; linarith)
  have hlog_pos : 0 < Real.log (1 / δ) :=
    (one_half_le_log_two.trans_lt hlog2_lt).trans' (by norm_num)
  have hlog_num : Real.log (A.card : ℝ) = (k : ℝ) * Real.log 2 := by
    rw [hA_card, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog_den_eq : Real.log (2 / Real.sqrt δ) = Real.log 2 + (1 / 2 : ℝ) * Real.log (1 / δ) := by
    rw [Real.log_div (by norm_num) hsqrt_pos.ne', Real.log_sqrt hδ.le,
      Real.log_div (by norm_num) hδ.ne', Real.log_one]
    ring
  have hlog_den_le : Real.log (2 / Real.sqrt δ) ≤ (3 / 2 : ℝ) * Real.log (1 / δ) := by
    rw [hlog_den_eq]
    linarith
  have hlog_den_pos : 0 < Real.log (2 / Real.sqrt δ) := by
    rw [hlog_den_eq]
    linarith [one_half_le_log_two]
  have hk'_ge : (1 / 18 : ℝ) * ((k : ℝ) / Real.log (1 / δ)) ≤ (k' : ℝ) := by
    have hk_pos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hfrac1 : (1 / 2 : ℝ) * (k : ℝ) / ((3 / 2 : ℝ) * Real.log (1 / δ)) ≤
        (k : ℝ) * Real.log 2 / Real.log (2 / Real.sqrt δ) := by
      calc
        (1 / 2 : ℝ) * (k : ℝ) / ((3 / 2 : ℝ) * Real.log (1 / δ))
          = (k : ℝ) * (1 / 2 : ℝ) / ((3 / 2 : ℝ) * Real.log (1 / δ)) := by ring
        _ ≤ (k : ℝ) * Real.log 2 / ((3 / 2 : ℝ) * Real.log (1 / δ)) := by
            gcongr
            exact one_half_le_log_two
        _ ≤ (k : ℝ) * Real.log 2 / Real.log (2 / Real.sqrt δ) := by gcongr
    have hconst : (1 / 18 : ℝ) * ((k : ℝ) / Real.log (1 / δ)) =
        (1 / 6 : ℝ) * ((1 / 2 : ℝ) * (k : ℝ) / ((3 / 2 : ℝ) * Real.log (1 / δ))) := by ring
    rw [hconst]
    have hvc' : (1 / 6 : ℝ) * ((k : ℝ) * Real.log 2 / Real.log (2 / Real.sqrt δ)) ≤ (k' : ℝ) := by
      simpa [k', hlog_num] using hvc
    linarith
  have hk'_pos : 1 ≤ k' := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpos : (0 : ℝ) < (1 / 18 : ℝ) * ((k : ℝ) / Real.log (1 / δ)) := by positivity
    have hk'R : (0 : ℝ) < (k' : ℝ) := hpos.trans_le hk'_ge
    exact Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hk'R)
  obtain ⟨I, hI_card, hI_shat⟩ := exists_shattersCoords_card_eq_vcDimBool hA_ne
  let eI : Fin k' ≃ I := (Fintype.equivFinOfCardEq (by simp [k', hI_card])).symm
  have hex : ∀ x : Fin k' → Bool,
      ∃ z : Fin k → Bool, restrictCoords I (C1 z) = fun t ↦ x (eI.symm t) := fun x ↦ by
    obtain ⟨w, hwA, hw⟩ := (shattersCoords_def A I).mp hI_shat (fun t ↦ x (eI.symm t))
    rcases Finset.mem_image.mp hwA with ⟨z, _, rfl⟩
    exact ⟨z, hw⟩
  let zOf : (Fin k' → Bool) → (Fin k → Bool) := fun x ↦ Classical.choose (hex x)
  let C' : (Fin k' → Bool) → (Fin m → α) := fun x ↦ C (zOf x)
  let coord : Fin k' → Fin m := fun i ↦ (finProdFinEquiv.symm (eI i).1).1
  let post : Fin k' → α → Bool :=
    fun i a ↦ hadamardInnerCode s (embed a) (finProdFinEquiv.symm (eI i).1).2
  refine ⟨k', C', zOf, coord, post, hk'_pos, hk'_ge, fun _ ↦ rfl, fun x i ↦ ?_⟩
  have hspec := Classical.choose_spec (hex x)
  have hpt := congrFun hspec (eI i)
  simpa [C', coord, post, C1, concatHadamardCode_apply, restrictCoords_apply] using hpt

/-- **Theorem 4 (`\label{thm:LCCtoLDCreduction}`, `intro.tex:188-191`, `LCCreduction.tex:51-65`,
with explicit injectivity hypothesis)**:
Every injective `(q, δ, ε)`-insdel LCC `C : (Fin k → Bool) → (Fin m → α)` (`1 ≤ k`, `0 < δ`,
`0 < ε`, finite alphabet `α`) yields a `(q, δ, ε)`-insdel LDC `C' : (Fin k' → Bool) → (Fin m → α)`
with `1 ≤ k'` and `k' ≥ (1 / 18) * (k / log (1 / δ))`. -/
theorem lcc_to_ldc_reduction {q k m : ℕ} {δ ε : ℝ} {α : Type*} [Finite α] [DecidableEq α]
    (hk : 1 ≤ k) (hδ : 0 < δ) (hε : 0 < ε)
    {C : (Fin k → Bool) → (Fin m → α)} (hC_inj : Function.Injective C)
    (hC : IsInsdelLCC q δ ε C) :
    ∃ (k' : ℕ) (C' : (Fin k' → Bool) → (Fin m → α)),
      1 ≤ k' ∧ (1 / 18 : ℝ) * ((k : ℝ) / Real.log (1 / δ)) ≤ (k' : ℝ) ∧
        IsInsdelLDC q δ ε C' := by
  obtain ⟨k', C', zOf, coord, post, hk'_pos, hk'_ge, hC'_eq, hrec⟩ :=
    exists_shattered_reencoding hk hδ hε hC_inj hC
  have hS : IsSetInsdelLCC q δ ε (Set.range C) := (isSetInsdelLCC_range_iff C).mpr hC
  have hmem : ∀ x, C' x ∈ Set.range C := fun x ↦ ⟨zOf x, (hC'_eq x).symm⟩
  obtain ⟨Dec, hDec⟩ := adaptive_ldc_of_set_lcc_systematic hS C' hmem coord post hrec
  exact ⟨k', C', hk'_pos, hk'_ge, (isInsdelLDC_def q δ ε C').mpr ⟨Dec, hDec⟩⟩

/-- **Theorem 4 (non-adaptive form, `intro.tex:188-191`, `LCCreduction.tex:51-65`, with explicit
injectivity hypothesis)**:
Every injective non-adaptive `(q, δ, ε)`-insdel LCC `C : (Fin k → Bool) → (Fin m → α)` yields a
non-adaptive `(q, δ, ε)`-insdel LDC `C' : (Fin k' → Bool) → (Fin m → α)` with `1 ≤ k'` and
`k' ≥ (1 / 18) * (k / log (1 / δ))`. -/
theorem nonAdaptive_lcc_to_ldc_reduction {q k m : ℕ} {δ ε : ℝ} {α : Type*} [Finite α]
    [DecidableEq α] (hk : 1 ≤ k) (hδ : 0 < δ) (hε : 0 < ε)
    {C : (Fin k → Bool) → (Fin m → α)} (hC_inj : Function.Injective C)
    (hC : IsNonAdaptiveInsdelLCC q δ ε C) :
    ∃ (k' : ℕ) (C' : (Fin k' → Bool) → (Fin m → α)),
      1 ≤ k' ∧ (1 / 18 : ℝ) * ((k : ℝ) / Real.log (1 / δ)) ≤ (k' : ℝ) ∧
        IsNonAdaptiveInsdelLDC q δ ε C' := by
  obtain ⟨k', C', zOf, coord, post, hk'_pos, hk'_ge, hC'_eq, hrec⟩ :=
    exists_shattered_reencoding hk hδ hε hC_inj hC.isInsdelLCC
  have hS : IsNonAdaptiveSetInsdelLCC q δ ε (Set.range C) :=
    (isNonAdaptiveSetInsdelLCC_range_iff C).mpr hC
  have hmem : ∀ x, C' x ∈ Set.range C := fun x ↦ ⟨zOf x, (hC'_eq x).symm⟩
  obtain ⟨Dec, hDec⟩ := nonAdaptive_ldc_of_set_lcc_systematic hS C' hmem coord post hrec
  exact ⟨k', C', hk'_pos, hk'_ge, (isNonAdaptiveInsdelLDC_def q δ ε C').mpr ⟨Dec, hDec⟩⟩

end Papers.arxiv_2111_01060
