module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongyang Chen, Tomasz Kania, Yingbin Ruan,
   "Quantifying properties ($K$) and ($\mu^{s}$)", arXiv:2102.00857,
   https://arxiv.org/abs/2102.00857. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00857.DefectAPIs

/-!
# Boundedness, Extraction, and Nonnegativity APIs for Space Invariants

Provides generic nonnegativity, upper-bound, lower-bound, and witness-extraction APIs for
`K1`, `K2`, `K3`, `GQuant`, `RQuant`, `muSQuant`, `bsSetQuant`, `bsQuant`, and `gammaQuant`.

## Source correspondence

- `main.tex:183`: `gammaQuant`.
- `main.tex:203-205`: `bsSetQuant`.
- `main.tex:252-263`: `K1`, `K2`, `K3`.
- `main.tex:375-377`: `GQuant`.
- `main.tex:432-434`: `RQuant`.
- `main.tex:571-575` (Definition 5.1): `muSQuant`.
- `main.tex:596-598` (Definition 5.3): `bsQuant`.
-/

public section

noncomputable section

open Bornology Filter Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2102_00857

section InvariantBounds

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma limsup_nonneg_of_nonneg {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) :
    0 ≤ Filter.limsup u atTop := by
  by_cases hbdd : IsBoundedUnder (· ≤ ·) atTop u
  · exact Filter.le_limsup_of_frequently_le (Frequently.of_forall hu) hbdd
  · rw [Filter.limsup_eq, show {a : ℝ | ∀ᶠ n in atTop, u n ≤ a} = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ hbdd ⟨a, ha⟩, Real.sInf_empty]

private lemma le_sup_inf_of_witness {α : Type*} (P : (ℕ → α) → Prop)
    (R : (ℕ → α) → (ℕ → α) → Prop) (φ : (ℕ → α) → ℝ) {c : ℝ}
    (hbddAbove : BddAbove { r : ℝ | ∃ x : ℕ → α, P x ∧
      r = sInf { s : ℝ | ∃ y : ℕ → α, R x y ∧ s = φ y } })
    {x : ℕ → α} (hx : P x) (hrefl : R x x)
    (hc : ∀ y, R x y → c ≤ φ y) :
    c ≤ sSup { r : ℝ | ∃ x : ℕ → α, P x ∧
      r = sInf { s : ℝ | ∃ y : ℕ → α, R x y ∧ s = φ y } } := by
  have h1 : c ≤ sInf { s : ℝ | ∃ y : ℕ → α, R x y ∧ s = φ y } := by
    refine le_csInf ⟨φ x, x, hrefl, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hc y hy
  exact h1.trans (le_csSup hbddAbove ⟨x, hx, rfl⟩)

private lemma bddAbove_sup_inf_nonneg {α : Type*} (P : (ℕ → α) → Prop)
    (R : (ℕ → α) → (ℕ → α) → Prop) (φ : (ℕ → α) → ℝ) {M : ℝ}
    (hrefl : ∀ x, R x x) (hnonneg : ∀ y, 0 ≤ φ y) (hbound : ∀ x, P x → φ x ≤ M) :
    BddAbove { r : ℝ | ∃ x : ℕ → α, P x ∧
      r = sInf { s : ℝ | ∃ y : ℕ → α, R x y ∧ s = φ y } } := by
  refine ⟨M, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hbdd : BddBelow { s : ℝ | ∃ y : ℕ → α, R x y ∧ s = φ y } :=
    ⟨0, fun _ ⟨_, _, hs⟩ ↦ hs ▸ hnonneg _⟩
  exact (csInf_le hbdd ⟨x, hrefl x, rfl⟩).trans (hbound x hx)

private lemma exists_witness_of_lt_sup_inf {α : Type*} (P : (ℕ → α) → Prop)
    (R : (ℕ → α) → (ℕ → α) → Prop) (φ : (ℕ → α) → ℝ) {M c : ℝ}
    (x₀ : ℕ → α) (hx₀ : P x₀) (hrefl : ∀ x, R x x) (hnonneg : ∀ y, 0 ≤ φ y)
    (hbound : ∀ x, P x → φ x ≤ M)
    (hc : c < sSup { r : ℝ | ∃ x : ℕ → α, P x ∧
      r = sInf { s : ℝ | ∃ y : ℕ → α, R x y ∧ s = φ y } }) :
    ∃ x : ℕ → α, P x ∧ ∀ y : ℕ → α, R x y → c < φ y := by
  have hne : { r : ℝ | ∃ x : ℕ → α, P x ∧
      r = sInf { s : ℝ | ∃ y : ℕ → α, R x y ∧ s = φ y } }.Nonempty :=
    ⟨_, x₀, hx₀, rfl⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ :=
    (lt_csSup_iff (bddAbove_sup_inf_nonneg P R φ hrefl hnonneg hbound) hne).mp hc
  have hbdd : BddBelow { s : ℝ | ∃ y : ℕ → α, R x y ∧ s = φ y } :=
    ⟨0, fun _ ⟨_, _, hs⟩ ↦ hs ▸ hnonneg _⟩
  exact ⟨x, hx, fun y hy ↦ hlt.trans_le (csInf_le hbdd ⟨y, hy, rfl⟩)⟩

private lemma sup_inf_le_of_forall {α : Type*} (P : (ℕ → α) → Prop)
    (R : (ℕ → α) → (ℕ → α) → Prop) (φ : (ℕ → α) → ℝ) {c : ℝ}
    (x₀ : ℕ → α) (hx₀ : P x₀) (hnonneg : ∀ y, 0 ≤ φ y)
    (h : ∀ x : ℕ → α, P x → ∃ y : ℕ → α, R x y ∧ φ y ≤ c) :
    sSup { r : ℝ | ∃ x : ℕ → α, P x ∧
      r = sInf { s : ℝ | ∃ y : ℕ → α, R x y ∧ s = φ y } } ≤ c := by
  refine csSup_le ⟨_, x₀, hx₀, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hyc⟩ := h x hx
  have hbdd : BddBelow { s : ℝ | ∃ y : ℕ → α, R x y ∧ s = φ y } :=
    ⟨0, fun _ ⟨_, _, hs⟩ ↦ hs ▸ hnonneg _⟩
  exact (csInf_le hbdd ⟨y, hy, rfl⟩).trans hyc

private lemma bddAbove_sup_inf2_nonneg {α : Type*} (P₁ P₂ : (ℕ → α) → Prop)
    (R : (ℕ → α) → (ℕ → α) → Prop) (φ : (ℕ → α) → ℝ) {M : ℝ}
    (hrefl : ∀ x, R x x) (hnonneg : ∀ y, 0 ≤ φ y) (hbound : ∀ x, P₁ x → P₂ x → φ x ≤ M) :
    BddAbove { r : ℝ | ∃ x : ℕ → α, P₁ x ∧ P₂ x ∧
      r = sInf { s : ℝ | ∃ y : ℕ → α, R x y ∧ s = φ y } } := by
  refine ⟨M, ?_⟩
  rintro _ ⟨x, hx₁, hx₂, rfl⟩
  have hbdd : BddBelow { s : ℝ | ∃ y : ℕ → α, R x y ∧ s = φ y } :=
    ⟨0, fun _ ⟨_, _, hs⟩ ↦ hs ▸ hnonneg _⟩
  exact (csInf_le hbdd ⟨x, hrefl x, rfl⟩).trans (hbound x hx₁ hx₂)

private lemma le_sup_inf2_of_witness {α : Type*} (P₁ P₂ : (ℕ → α) → Prop)
    (R : (ℕ → α) → (ℕ → α) → Prop) (φ : (ℕ → α) → ℝ) {c : ℝ}
    (hbddAbove : BddAbove { r : ℝ | ∃ x : ℕ → α, P₁ x ∧ P₂ x ∧
      r = sInf { s : ℝ | ∃ y : ℕ → α, R x y ∧ s = φ y } })
    {x : ℕ → α} (hx₁ : P₁ x) (hx₂ : P₂ x) (hrefl : R x x)
    (hc : ∀ y, R x y → c ≤ φ y) :
    c ≤ sSup { r : ℝ | ∃ x : ℕ → α, P₁ x ∧ P₂ x ∧
      r = sInf { s : ℝ | ∃ y : ℕ → α, R x y ∧ s = φ y } } := by
  have h1 : c ≤ sInf { s : ℝ | ∃ y : ℕ → α, R x y ∧ s = φ y } := by
    refine le_csInf ⟨φ x, x, hrefl, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hc y hy
  exact h1.trans (le_csSup hbddAbove ⟨x, hx₁, hx₂, rfl⟩)

private lemma exists_witness_of_lt_sup_inf2 {α : Type*} (P₁ P₂ : (ℕ → α) → Prop)
    (R : (ℕ → α) → (ℕ → α) → Prop) (φ : (ℕ → α) → ℝ) {M c : ℝ}
    (x₀ : ℕ → α) (hx₀₁ : P₁ x₀) (hx₀₂ : P₂ x₀) (hrefl : ∀ x, R x x)
    (hnonneg : ∀ y, 0 ≤ φ y) (hbound : ∀ x, P₁ x → P₂ x → φ x ≤ M)
    (hc : c < sSup { r : ℝ | ∃ x : ℕ → α, P₁ x ∧ P₂ x ∧
      r = sInf { s : ℝ | ∃ y : ℕ → α, R x y ∧ s = φ y } }) :
    ∃ x : ℕ → α, P₁ x ∧ P₂ x ∧ ∀ y : ℕ → α, R x y → c < φ y := by
  have hne : { r : ℝ | ∃ x : ℕ → α, P₁ x ∧ P₂ x ∧
      r = sInf { s : ℝ | ∃ y : ℕ → α, R x y ∧ s = φ y } }.Nonempty :=
    ⟨_, x₀, hx₀₁, hx₀₂, rfl⟩
  obtain ⟨_, ⟨x, hx₁, hx₂, rfl⟩, hlt⟩ :=
    (lt_csSup_iff (bddAbove_sup_inf2_nonneg P₁ P₂ R φ hrefl hnonneg hbound) hne).mp hc
  have hbdd : BddBelow { s : ℝ | ∃ y : ℕ → α, R x y ∧ s = φ y } :=
    ⟨0, fun _ ⟨_, _, hs⟩ ↦ hs ▸ hnonneg _⟩
  exact ⟨x, hx₁, hx₂, fun y hy ↦ hlt.trans_le (csInf_le hbdd ⟨y, hy, rfl⟩)⟩

private lemma sup_inf2_le_of_forall {α : Type*} (P₁ P₂ : (ℕ → α) → Prop)
    (R : (ℕ → α) → (ℕ → α) → Prop) (φ : (ℕ → α) → ℝ) {c : ℝ}
    (x₀ : ℕ → α) (hx₀₁ : P₁ x₀) (hx₀₂ : P₂ x₀)
    (hnonneg : ∀ y, 0 ≤ φ y)
    (h : ∀ x : ℕ → α, P₁ x → P₂ x → ∃ y : ℕ → α, R x y ∧ φ y ≤ c) :
    sSup { r : ℝ | ∃ x : ℕ → α, P₁ x ∧ P₂ x ∧
      r = sInf { s : ℝ | ∃ y : ℕ → α, R x y ∧ s = φ y } } ≤ c := by
  refine csSup_le ⟨_, x₀, hx₀₁, hx₀₂, rfl⟩ ?_
  rintro _ ⟨x, hx₁, hx₂, rfl⟩
  obtain ⟨y, hy, hyc⟩ := h x hx₁ hx₂
  have hbdd : BddBelow { s : ℝ | ∃ y : ℕ → α, R x y ∧ s = φ y } :=
    ⟨0, fun _ ⟨_, _, hs⟩ ↦ hs ▸ hnonneg _⟩
  exact (csInf_le hbdd ⟨y, hy, rfl⟩).trans hyc

/-- `K1 𝕜 X` is nonnegative. -/
theorem K1_nonneg : 0 ≤ K1 𝕜 X := by
  rw [K1_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ Real.sInf_nonneg fun _ ⟨_, _, hs⟩ ↦
    hs ▸ alpha_nonneg _

/-- `K1 𝕜 X ≤ 1`. -/
theorem K1_le_one : K1 𝕜 X ≤ 1 := by
  rw [K1_def]
  exact sup_inf2_le_of_forall
    (fun f : ℕ → StrongDual 𝕜 X ↦ ∀ n, ‖f n‖ ≤ 1) (IsWeakStarNull 𝕜)
    (ConvexBlockSubseq 𝕜) (alpha 𝕜) (fun _ ↦ 0) (fun _ ↦ by simp) isWeakStarNull_zero
    alpha_nonneg fun f hf _ ↦ ⟨f, ConvexBlockSubseq.refl f, alpha_le hf⟩

/-- Upper bound `K1 𝕜 X ≤ c`. -/
theorem K1_le_of_forall {c : ℝ}
    (h : ∀ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) → IsWeakStarNull 𝕜 f →
      ∃ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g ∧ alpha 𝕜 g ≤ c) : K1 𝕜 X ≤ c := by
  rw [K1_def]
  exact sup_inf2_le_of_forall
    (fun f : ℕ → StrongDual 𝕜 X ↦ ∀ n, ‖f n‖ ≤ 1) (IsWeakStarNull 𝕜)
    (ConvexBlockSubseq 𝕜) (alpha 𝕜) (fun _ ↦ 0) (fun _ ↦ by simp) isWeakStarNull_zero
    alpha_nonneg h

/-- Lower bound `c ≤ K1 𝕜 X` from a witness sequence. -/
theorem le_K1_of_witness {c : ℝ} {f : ℕ → StrongDual 𝕜 X} (hf : ∀ n, ‖f n‖ ≤ 1)
    (hfw : IsWeakStarNull 𝕜 f)
    (hc : ∀ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g → c ≤ alpha 𝕜 g) : c ≤ K1 𝕜 X := by
  rw [K1_def]
  exact le_sup_inf2_of_witness
    (fun f : ℕ → StrongDual 𝕜 X ↦ ∀ n, ‖f n‖ ≤ 1) (IsWeakStarNull 𝕜)
    (ConvexBlockSubseq 𝕜) (alpha 𝕜)
    (bddAbove_sup_inf2_nonneg
      (fun f : ℕ → StrongDual 𝕜 X ↦ ∀ n, ‖f n‖ ≤ 1) (IsWeakStarNull 𝕜)
      (ConvexBlockSubseq 𝕜) (alpha 𝕜) ConvexBlockSubseq.refl alpha_nonneg
      fun _ h _ ↦ alpha_le h)
    hf hfw (ConvexBlockSubseq.refl f) hc

/-- Witness extraction from `c < K1 𝕜 X`. -/
theorem exists_seq_of_lt_K1 {c : ℝ} (hc : c < K1 𝕜 X) :
    ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧ IsWeakStarNull 𝕜 f ∧
      ∀ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g → c < alpha 𝕜 g := by
  rw [K1_def] at hc
  exact exists_witness_of_lt_sup_inf2
    (fun f : ℕ → StrongDual 𝕜 X ↦ ∀ n, ‖f n‖ ≤ 1) (IsWeakStarNull 𝕜)
    (ConvexBlockSubseq 𝕜) (alpha 𝕜) (fun _ ↦ 0)
    (fun _ ↦ by simp) isWeakStarNull_zero ConvexBlockSubseq.refl alpha_nonneg
    (fun _ h _ ↦ alpha_le h) hc

/-- `K2 𝕜 X` is nonnegative. -/
theorem K2_nonneg : 0 ≤ K2 𝕜 X := by
  rw [K2_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ Real.sInf_nonneg fun _ ⟨_, _, hs⟩ ↦
    hs ▸ beta_nonneg _

/-- `K2 𝕜 X ≤ 1`. -/
theorem K2_le_one : K2 𝕜 X ≤ 1 := by
  rw [K2_def]
  exact sup_inf2_le_of_forall
    (fun f : ℕ → StrongDual 𝕜 X ↦ ∀ n, ‖f n‖ ≤ 1) (IsWeakStarNull 𝕜)
    (ConvexBlockSubseq 𝕜) (beta 𝕜) (fun _ ↦ 0) (fun _ ↦ by simp) isWeakStarNull_zero
    beta_nonneg fun f hf _ ↦ ⟨f, ConvexBlockSubseq.refl f, beta_le hf⟩

/-- Upper bound `K2 𝕜 X ≤ c`. -/
theorem K2_le_of_forall {c : ℝ}
    (h : ∀ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) → IsWeakStarNull 𝕜 f →
      ∃ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g ∧ beta 𝕜 g ≤ c) : K2 𝕜 X ≤ c := by
  rw [K2_def]
  exact sup_inf2_le_of_forall
    (fun f : ℕ → StrongDual 𝕜 X ↦ ∀ n, ‖f n‖ ≤ 1) (IsWeakStarNull 𝕜)
    (ConvexBlockSubseq 𝕜) (beta 𝕜) (fun _ ↦ 0) (fun _ ↦ by simp) isWeakStarNull_zero
    beta_nonneg h

/-- Lower bound `c ≤ K2 𝕜 X` from a witness sequence. -/
theorem le_K2_of_witness {c : ℝ} {f : ℕ → StrongDual 𝕜 X} (hf : ∀ n, ‖f n‖ ≤ 1)
    (hfw : IsWeakStarNull 𝕜 f)
    (hc : ∀ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g → c ≤ beta 𝕜 g) : c ≤ K2 𝕜 X := by
  rw [K2_def]
  exact le_sup_inf2_of_witness
    (fun f : ℕ → StrongDual 𝕜 X ↦ ∀ n, ‖f n‖ ≤ 1) (IsWeakStarNull 𝕜)
    (ConvexBlockSubseq 𝕜) (beta 𝕜)
    (bddAbove_sup_inf2_nonneg
      (fun f : ℕ → StrongDual 𝕜 X ↦ ∀ n, ‖f n‖ ≤ 1) (IsWeakStarNull 𝕜)
      (ConvexBlockSubseq 𝕜) (beta 𝕜) ConvexBlockSubseq.refl beta_nonneg
      fun _ h _ ↦ beta_le h)
    hf hfw (ConvexBlockSubseq.refl f) hc

/-- Witness extraction from `c < K2 𝕜 X`. -/
theorem exists_seq_of_lt_K2 {c : ℝ} (hc : c < K2 𝕜 X) :
    ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧ IsWeakStarNull 𝕜 f ∧
      ∀ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g → c < beta 𝕜 g := by
  rw [K2_def] at hc
  exact exists_witness_of_lt_sup_inf2
    (fun f : ℕ → StrongDual 𝕜 X ↦ ∀ n, ‖f n‖ ≤ 1) (IsWeakStarNull 𝕜)
    (ConvexBlockSubseq 𝕜) (beta 𝕜) (fun _ ↦ 0)
    (fun _ ↦ by simp) isWeakStarNull_zero ConvexBlockSubseq.refl beta_nonneg
    (fun _ h _ ↦ beta_le h) hc

/-- `K3 𝕜 X` is nonnegative. -/
theorem K3_nonneg : 0 ≤ K3 𝕜 X := by
  rw [K3_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ Real.sInf_nonneg fun _ ⟨_, _, hs⟩ ↦
    hs ▸ caRhoStar_nonneg _

/-- `K3 𝕜 X ≤ 2`. -/
theorem K3_le_two : K3 𝕜 X ≤ 2 := by
  rw [K3_def]
  exact sup_inf2_le_of_forall (c := (2 : ℝ))
    (fun f : ℕ → StrongDual 𝕜 X ↦ ∀ n, ‖f n‖ ≤ 1) (IsWeakStarCauchy 𝕜)
    (ConvexBlockSubseq 𝕜) (caRhoStar 𝕜) (fun _ ↦ 0) (fun _ ↦ by simp) isWeakStarCauchy_zero
    caRhoStar_nonneg fun f hf _ ↦
      ⟨f, ConvexBlockSubseq.refl f, (caRhoStar_le_two_mul hf).trans (by norm_num)⟩

/-- Upper bound `K3 𝕜 X ≤ c`. -/
theorem K3_le_of_forall {c : ℝ}
    (h : ∀ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) → IsWeakStarCauchy 𝕜 f →
      ∃ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g ∧ caRhoStar 𝕜 g ≤ c) : K3 𝕜 X ≤ c := by
  rw [K3_def]
  exact sup_inf2_le_of_forall
    (fun f : ℕ → StrongDual 𝕜 X ↦ ∀ n, ‖f n‖ ≤ 1) (IsWeakStarCauchy 𝕜)
    (ConvexBlockSubseq 𝕜) (caRhoStar 𝕜) (fun _ ↦ 0) (fun _ ↦ by simp) isWeakStarCauchy_zero
    caRhoStar_nonneg h

/-- Lower bound `c ≤ K3 𝕜 X` from a witness sequence. -/
theorem le_K3_of_witness {c : ℝ} {f : ℕ → StrongDual 𝕜 X} (hf : ∀ n, ‖f n‖ ≤ 1)
    (hfw : IsWeakStarCauchy 𝕜 f)
    (hc : ∀ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g → c ≤ caRhoStar 𝕜 g) :
    c ≤ K3 𝕜 X := by
  rw [K3_def]
  exact le_sup_inf2_of_witness
    (fun f : ℕ → StrongDual 𝕜 X ↦ ∀ n, ‖f n‖ ≤ 1) (IsWeakStarCauchy 𝕜)
    (ConvexBlockSubseq 𝕜) (caRhoStar 𝕜)
    (bddAbove_sup_inf2_nonneg
      (fun f : ℕ → StrongDual 𝕜 X ↦ ∀ n, ‖f n‖ ≤ 1) (IsWeakStarCauchy 𝕜)
      (ConvexBlockSubseq 𝕜) (caRhoStar 𝕜) ConvexBlockSubseq.refl caRhoStar_nonneg
      fun _ h _ ↦ caRhoStar_le_two_mul h)
    hf hfw (ConvexBlockSubseq.refl f) hc

/-- Witness extraction from `c < K3 𝕜 X`. -/
theorem exists_seq_of_lt_K3 {c : ℝ} (hc : c < K3 𝕜 X) :
    ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧ IsWeakStarCauchy 𝕜 f ∧
      ∀ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g → c < caRhoStar 𝕜 g := by
  rw [K3_def] at hc
  exact exists_witness_of_lt_sup_inf2
    (fun f : ℕ → StrongDual 𝕜 X ↦ ∀ n, ‖f n‖ ≤ 1) (IsWeakStarCauchy 𝕜)
    (ConvexBlockSubseq 𝕜) (caRhoStar 𝕜) (fun _ ↦ 0)
    (fun _ ↦ by simp) isWeakStarCauchy_zero ConvexBlockSubseq.refl caRhoStar_nonneg
    (fun _ h _ ↦ caRhoStar_le_two_mul h) hc

private lemma limsup_norm_le_one {E : Type*} [SeminormedAddCommGroup E] {x : ℕ → E}
    (hx : ∀ n, ‖x n‖ ≤ 1) : Filter.limsup (fun n ↦ ‖x n‖) atTop ≤ 1 :=
  Filter.limsup_le_of_le (isCoboundedUnder_le_of_eventually_le atTop
    (Eventually.of_forall fun _ ↦ norm_nonneg _)) (Eventually.of_forall hx)

/-- `GQuant 𝕜 X` is nonnegative. -/
theorem GQuant_nonneg : 0 ≤ GQuant 𝕜 X := by
  rw [GQuant_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ Real.sInf_nonneg fun _ ⟨_, _, hs⟩ ↦
    hs ▸ limsup_nonneg_of_nonneg fun _ ↦ norm_nonneg _

/-- `GQuant 𝕜 X ≤ 1`. -/
theorem GQuant_le_one : GQuant 𝕜 X ≤ 1 := by
  rw [GQuant_def]
  exact sup_inf2_le_of_forall
    (fun f : ℕ → StrongDual 𝕜 X ↦ ∀ n, ‖f n‖ ≤ 1) (IsWeakStarNull 𝕜)
    (ConvexBlockSubseq 𝕜) (fun g ↦ Filter.limsup (fun n ↦ ‖g n‖) atTop)
    (fun _ ↦ 0) (fun _ ↦ by simp) isWeakStarNull_zero
    (fun _ ↦ limsup_nonneg_of_nonneg fun _ ↦ norm_nonneg _)
    fun f hf _ ↦ ⟨f, ConvexBlockSubseq.refl f, limsup_norm_le_one hf⟩

/-- Upper bound `GQuant 𝕜 X ≤ c`. -/
theorem GQuant_le_of_forall {c : ℝ}
    (h : ∀ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) → IsWeakStarNull 𝕜 f →
      ∃ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g ∧
        Filter.limsup (fun n ↦ ‖g n‖) atTop ≤ c) : GQuant 𝕜 X ≤ c := by
  rw [GQuant_def]
  exact sup_inf2_le_of_forall
    (fun f : ℕ → StrongDual 𝕜 X ↦ ∀ n, ‖f n‖ ≤ 1) (IsWeakStarNull 𝕜)
    (ConvexBlockSubseq 𝕜) (fun g ↦ Filter.limsup (fun n ↦ ‖g n‖) atTop)
    (fun _ ↦ 0) (fun _ ↦ by simp) isWeakStarNull_zero
    (fun _ ↦ limsup_nonneg_of_nonneg fun _ ↦ norm_nonneg _) h

/-- Lower bound `c ≤ GQuant 𝕜 X` from a witness sequence. -/
theorem le_GQuant_of_witness {c : ℝ} {f : ℕ → StrongDual 𝕜 X} (hf : ∀ n, ‖f n‖ ≤ 1)
    (hfw : IsWeakStarNull 𝕜 f)
    (hc : ∀ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g →
      c ≤ Filter.limsup (fun n ↦ ‖g n‖) atTop) : c ≤ GQuant 𝕜 X := by
  rw [GQuant_def]
  exact le_sup_inf2_of_witness
    (fun f : ℕ → StrongDual 𝕜 X ↦ ∀ n, ‖f n‖ ≤ 1) (IsWeakStarNull 𝕜)
    (ConvexBlockSubseq 𝕜) (fun g ↦ Filter.limsup (fun n ↦ ‖g n‖) atTop)
    (bddAbove_sup_inf2_nonneg
      (fun f : ℕ → StrongDual 𝕜 X ↦ ∀ n, ‖f n‖ ≤ 1) (IsWeakStarNull 𝕜)
      (ConvexBlockSubseq 𝕜) (fun g ↦ Filter.limsup (fun n ↦ ‖g n‖) atTop)
      ConvexBlockSubseq.refl
      (fun _ ↦ limsup_nonneg_of_nonneg fun _ ↦ norm_nonneg _)
      fun _ h _ ↦ limsup_norm_le_one h)
    hf hfw (ConvexBlockSubseq.refl f) hc

/-- Witness extraction from `c < GQuant 𝕜 X`. -/
theorem exists_seq_of_lt_GQuant {c : ℝ} (hc : c < GQuant 𝕜 X) :
    ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧ IsWeakStarNull 𝕜 f ∧
      ∀ g : ℕ → StrongDual 𝕜 X, ConvexBlockSubseq 𝕜 f g →
        c < Filter.limsup (fun n ↦ ‖g n‖) atTop := by
  rw [GQuant_def] at hc
  exact exists_witness_of_lt_sup_inf2
    (fun f : ℕ → StrongDual 𝕜 X ↦ ∀ n, ‖f n‖ ≤ 1) (IsWeakStarNull 𝕜)
    (ConvexBlockSubseq 𝕜) (fun g ↦ Filter.limsup (fun n ↦ ‖g n‖) atTop)
    (fun _ ↦ 0) (fun _ ↦ by simp) isWeakStarNull_zero ConvexBlockSubseq.refl
    (fun _ ↦ limsup_nonneg_of_nonneg fun _ ↦ norm_nonneg _)
    (fun _ h _ ↦ limsup_norm_le_one h) hc

/-- `RQuant 𝕜 X` is nonnegative. -/
theorem RQuant_nonneg : 0 ≤ RQuant 𝕜 X := by
  rw [RQuant_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ Real.sInf_nonneg fun _ ⟨_, _, hs⟩ ↦
    hs ▸ ca_nonneg _

/-- `RQuant 𝕜 X ≤ 2`. -/
theorem RQuant_le_two : RQuant 𝕜 X ≤ 2 := by
  rw [RQuant_def]
  exact sup_inf_le_of_forall (fun x : ℕ → X ↦ ∀ n, ‖x n‖ ≤ 1) (ConvexBlockSubseq 𝕜) ca
    (fun _ ↦ 0) (fun _ ↦ by simp) ca_nonneg
    fun x hx ↦ ⟨x, ConvexBlockSubseq.refl x, (ca_le_two_mul hx).trans (by norm_num)⟩

/-- Upper bound `RQuant 𝕜 X ≤ c`. -/
theorem RQuant_le_of_forall {c : ℝ}
    (h : ∀ x : ℕ → X, (∀ n, ‖x n‖ ≤ 1) →
      ∃ z : ℕ → X, ConvexBlockSubseq 𝕜 x z ∧ ca z ≤ c) : RQuant 𝕜 X ≤ c := by
  rw [RQuant_def]
  exact sup_inf_le_of_forall (fun x : ℕ → X ↦ ∀ n, ‖x n‖ ≤ 1) (ConvexBlockSubseq 𝕜) ca
    (fun _ ↦ 0) (fun _ ↦ by simp) ca_nonneg h

/-- Lower bound `c ≤ RQuant 𝕜 X` from a witness sequence. -/
theorem le_RQuant_of_witness {c : ℝ} {x : ℕ → X} (hx : ∀ n, ‖x n‖ ≤ 1)
    (hc : ∀ z : ℕ → X, ConvexBlockSubseq 𝕜 x z → c ≤ ca z) : c ≤ RQuant 𝕜 X := by
  rw [RQuant_def]
  exact le_sup_inf_of_witness (fun x : ℕ → X ↦ ∀ n, ‖x n‖ ≤ 1) (ConvexBlockSubseq 𝕜) ca
    (bddAbove_sup_inf_nonneg (fun x : ℕ → X ↦ ∀ n, ‖x n‖ ≤ 1) (ConvexBlockSubseq 𝕜) ca
      ConvexBlockSubseq.refl ca_nonneg fun _ h ↦ ca_le_two_mul h)
    hx (ConvexBlockSubseq.refl x) hc

/-- Witness extraction from `c < RQuant 𝕜 X`. -/
theorem exists_seq_of_lt_RQuant {c : ℝ} (hc : c < RQuant 𝕜 X) :
    ∃ x : ℕ → X, (∀ n, ‖x n‖ ≤ 1) ∧
      ∀ z : ℕ → X, ConvexBlockSubseq 𝕜 x z → c < ca z := by
  rw [RQuant_def] at hc
  exact exists_witness_of_lt_sup_inf (fun x : ℕ → X ↦ ∀ n, ‖x n‖ ≤ 1) (ConvexBlockSubseq 𝕜) ca
    (fun _ ↦ 0) (fun _ ↦ by simp) ConvexBlockSubseq.refl ca_nonneg
    (fun _ h ↦ ca_le_two_mul h) hc

private lemma bddAbove_subseq_cAlpha {g : ℕ → StrongDual 𝕜 X} (hg : ∀ n, ‖g n‖ ≤ 1) :
    BddAbove { t : ℝ | ∃ h : ℕ → StrongDual 𝕜 X, Subseq g h ∧ t = cAlpha 𝕜 h } := by
  refine ⟨1, ?_⟩
  rintro _ ⟨h, hgh, rfl⟩
  exact cAlpha_le fun n ↦ hgh.norm_le hg n

private lemma bddBelow_subseq_sup_cAlpha (f : ℕ → StrongDual 𝕜 X) :
    BddBelow { s : ℝ | ∃ g : ℕ → StrongDual 𝕜 X, Subseq f g ∧
      s = sSup { t : ℝ | ∃ h : ℕ → StrongDual 𝕜 X, Subseq g h ∧ t = cAlpha 𝕜 h } } :=
  ⟨0, fun _ ⟨_, _, hs⟩ ↦ hs ▸ Real.sSup_nonneg fun _ ⟨_, _, ht⟩ ↦ ht ▸ cAlpha_nonneg _⟩

/-- `muSQuant 𝕜 X` is nonnegative. -/
theorem muSQuant_nonneg : 0 ≤ muSQuant 𝕜 X := by
  rw [muSQuant_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ Real.sInf_nonneg fun _ ⟨_, _, hs⟩ ↦
    hs ▸ Real.sSup_nonneg fun _ ⟨_, _, ht⟩ ↦ ht ▸ cAlpha_nonneg _

/-- `muSQuant 𝕜 X ≤ 1`. -/
theorem muSQuant_le_one : muSQuant 𝕜 X ≤ 1 := by
  rw [muSQuant_def]
  refine csSup_le ⟨_, fun _ ↦ 0, fun _ ↦ by simp, isWeakStarNull_zero, rfl⟩ ?_
  rintro _ ⟨f, hf, _, rfl⟩
  refine (csInf_le (bddBelow_subseq_sup_cAlpha f) ⟨f, Subseq.refl f, rfl⟩).trans ?_
  refine csSup_le ⟨_, f, Subseq.refl f, rfl⟩ ?_
  rintro _ ⟨h, hfh, rfl⟩
  exact cAlpha_le fun n ↦ hfh.norm_le hf n

/-- Upper bound `muSQuant 𝕜 X ≤ c`. -/
theorem muSQuant_le_of_forall {c : ℝ}
    (h : ∀ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) → IsWeakStarNull 𝕜 f →
      ∃ g : ℕ → StrongDual 𝕜 X, Subseq f g ∧
        ∀ h' : ℕ → StrongDual 𝕜 X, Subseq g h' → cAlpha 𝕜 h' ≤ c) : muSQuant 𝕜 X ≤ c := by
  rw [muSQuant_def]
  refine csSup_le ⟨_, fun _ ↦ 0, fun _ ↦ by simp, isWeakStarNull_zero, rfl⟩ ?_
  rintro _ ⟨f, hf, hfw, rfl⟩
  obtain ⟨g, hfg, hgc⟩ := h f hf hfw
  refine (csInf_le (bddBelow_subseq_sup_cAlpha f) ⟨g, hfg, rfl⟩).trans ?_
  exact csSup_le ⟨_, g, Subseq.refl g, rfl⟩ fun _ ⟨h', hgh', ht⟩ ↦ ht ▸ hgc h' hgh'

/-- Lower bound `c ≤ muSQuant 𝕜 X` from a witness sequence. -/
theorem le_muSQuant_of_witness {c : ℝ} {f : ℕ → StrongDual 𝕜 X} (hf : ∀ n, ‖f n‖ ≤ 1)
    (hfw : IsWeakStarNull 𝕜 f)
    (hc : ∀ g : ℕ → StrongDual 𝕜 X, Subseq f g →
      ∃ h : ℕ → StrongDual 𝕜 X, Subseq g h ∧ c ≤ cAlpha 𝕜 h) : c ≤ muSQuant 𝕜 X := by
  rw [muSQuant_def]
  have hbdd_outer : BddAbove { r : ℝ | ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧
      IsWeakStarNull 𝕜 f ∧ r = sInf { s : ℝ | ∃ g : ℕ → StrongDual 𝕜 X, Subseq f g ∧
        s = sSup { t : ℝ | ∃ h : ℕ → StrongDual 𝕜 X, Subseq g h ∧ t = cAlpha 𝕜 h } } } := by
    refine ⟨1, ?_⟩
    rintro _ ⟨f', hf', _, rfl⟩
    refine (csInf_le (bddBelow_subseq_sup_cAlpha f') ⟨f', Subseq.refl f', rfl⟩).trans ?_
    exact csSup_le ⟨_, f', Subseq.refl f', rfl⟩ fun _ ⟨h, hfh, ht⟩ ↦
      ht ▸ cAlpha_le fun n ↦ hfh.norm_le hf' n
  have hinf : c ≤ sInf { s : ℝ | ∃ g : ℕ → StrongDual 𝕜 X, Subseq f g ∧
      s = sSup { t : ℝ | ∃ h : ℕ → StrongDual 𝕜 X, Subseq g h ∧ t = cAlpha 𝕜 h } } := by
    refine le_csInf ⟨_, f, Subseq.refl f, rfl⟩ ?_
    rintro _ ⟨g, hfg, rfl⟩
    obtain ⟨h, hgh, hch⟩ := hc g hfg
    exact hch.trans (le_csSup (bddAbove_subseq_cAlpha fun n ↦ hfg.norm_le hf n) ⟨h, hgh, rfl⟩)
  exact hinf.trans (le_csSup hbdd_outer ⟨f, hf, hfw, rfl⟩)

/-- Witness extraction from `c < muSQuant 𝕜 X`. -/
theorem exists_seq_of_lt_muSQuant {c : ℝ} (hc : c < muSQuant 𝕜 X) :
    ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧ IsWeakStarNull 𝕜 f ∧
      ∀ g : ℕ → StrongDual 𝕜 X, Subseq f g →
        ∃ h : ℕ → StrongDual 𝕜 X, Subseq g h ∧ c < cAlpha 𝕜 h := by
  rw [muSQuant_def] at hc
  have hbdd_outer : BddAbove { r : ℝ | ∃ f : ℕ → StrongDual 𝕜 X, (∀ n, ‖f n‖ ≤ 1) ∧
      IsWeakStarNull 𝕜 f ∧ r = sInf { s : ℝ | ∃ g : ℕ → StrongDual 𝕜 X, Subseq f g ∧
        s = sSup { t : ℝ | ∃ h : ℕ → StrongDual 𝕜 X, Subseq g h ∧ t = cAlpha 𝕜 h } } } := by
    refine ⟨1, ?_⟩
    rintro _ ⟨f', hf', _, rfl⟩
    refine (csInf_le (bddBelow_subseq_sup_cAlpha f') ⟨f', Subseq.refl f', rfl⟩).trans ?_
    exact csSup_le ⟨_, f', Subseq.refl f', rfl⟩ fun _ ⟨h, hfh, ht⟩ ↦
      ht ▸ cAlpha_le fun n ↦ hfh.norm_le hf' n
  obtain ⟨_, ⟨f, hf, hfw, rfl⟩, hlt⟩ :=
    (lt_csSup_iff hbdd_outer ⟨_, fun _ ↦ 0, fun _ ↦ by simp, isWeakStarNull_zero, rfl⟩).mp hc
  refine ⟨f, hf, hfw, fun g hfg ↦ ?_⟩
  have hlt_s : c < sSup { t : ℝ | ∃ h : ℕ → StrongDual 𝕜 X, Subseq g h ∧ t = cAlpha 𝕜 h } :=
    hlt.trans_le (csInf_le (bddBelow_subseq_sup_cAlpha f) ⟨g, hfg, rfl⟩)
  obtain ⟨_, ⟨h, hgh, rfl⟩, hch⟩ :=
    (lt_csSup_iff (bddAbove_subseq_cAlpha fun n ↦ hfg.norm_le hf n)
      ⟨_, g, Subseq.refl g, rfl⟩).mp hlt_s
  exact ⟨h, hgh, hch⟩

/-- `bsSetQuant 𝕜 A` is always nonnegative. -/
theorem bsSetQuant_nonneg {A : Set X} : 0 ≤ bsSetQuant 𝕜 A := by
  rw [bsSetQuant_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ Real.sInf_nonneg fun _ ⟨_, _, hs⟩ ↦
    hs ▸ cca_nonneg _

/-- Upper bound `bsSetQuant 𝕜 A ≤ 2 * M` when `∀ x ∈ A, ‖x‖ ≤ M` and `0 ≤ M`. -/
theorem bsSetQuant_le_two_mul {A : Set X} {M : ℝ} (hM : 0 ≤ M) (hA : ∀ x ∈ A, ‖x‖ ≤ M) :
    bsSetQuant 𝕜 A ≤ 2 * M := by
  rw [bsSetQuant_def]
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp [show (0 : ℝ) ≤ 2 * M by positivity]
  · exact sup_inf_le_of_forall (fun x : ℕ → X ↦ ∀ n, x n ∈ A) Subseq (cca 𝕜)
      (fun _ ↦ x₀) (fun _ ↦ hx₀) (cca_nonneg (𝕜 := 𝕜))
      fun x hx ↦ ⟨x, Subseq.refl x, cca_le_two_mul fun n ↦ hA (x n) (hx n)⟩

private lemma bddAbove_subseq_cca {y : ℕ → X} (hy : ∀ n, ‖y n‖ ≤ 1) :
    BddAbove { t : ℝ | ∃ z : ℕ → X, Subseq y z ∧ t = cca 𝕜 z } := by
  refine ⟨2, ?_⟩
  rintro _ ⟨z, hyz, rfl⟩
  exact (cca_le_two_mul fun n ↦ hyz.norm_le hy n).trans (by norm_num)

private lemma bddBelow_subseq_sup_cca (x : ℕ → X) :
    BddBelow { s : ℝ | ∃ y : ℕ → X, Subseq x y ∧
      s = sSup { t : ℝ | ∃ z : ℕ → X, Subseq y z ∧ t = cca 𝕜 z } } :=
  ⟨0, fun _ ⟨_, _, hs⟩ ↦ hs ▸ Real.sSup_nonneg fun _ ⟨_, _, ht⟩ ↦ ht ▸ cca_nonneg _⟩

/-- `bsQuant 𝕜 X` is nonnegative. -/
theorem bsQuant_nonneg : 0 ≤ bsQuant 𝕜 X := by
  rw [bsQuant_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ Real.sInf_nonneg fun _ ⟨_, _, hs⟩ ↦
    hs ▸ Real.sSup_nonneg fun _ ⟨_, _, ht⟩ ↦ ht ▸ cca_nonneg _

/-- `bsQuant 𝕜 X ≤ 2`. -/
theorem bsQuant_le_two : bsQuant 𝕜 X ≤ 2 := by
  rw [bsQuant_def]
  refine csSup_le ⟨_, fun _ ↦ 0, fun _ ↦ by simp, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  refine (csInf_le (bddBelow_subseq_sup_cca x) ⟨x, Subseq.refl x, rfl⟩).trans ?_
  exact csSup_le ⟨_, x, Subseq.refl x, rfl⟩ fun _ ⟨z, hxz, ht⟩ ↦
    ht ▸ (cca_le_two_mul fun n ↦ hxz.norm_le hx n).trans (by norm_num)

/-- `bsSetQuant 𝕜 (closedBall 0 1) ≤ bsQuant 𝕜 X`. -/
theorem bsSetQuant_closedBall_le_bsQuant :
    bsSetQuant 𝕜 (Metric.closedBall (0 : X) 1) ≤ bsQuant 𝕜 X := by
  rw [bsSetQuant_def, bsQuant_def]
  have hbdd : BddAbove { r : ℝ | ∃ x : ℕ → X, (∀ n, ‖x n‖ ≤ 1) ∧
      r = sInf { s : ℝ | ∃ y : ℕ → X, Subseq x y ∧
        s = sSup { t : ℝ | ∃ z : ℕ → X, Subseq y z ∧ t = cca 𝕜 z } } } := by
    refine ⟨2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine (csInf_le (bddBelow_subseq_sup_cca x) ⟨x, Subseq.refl x, rfl⟩).trans ?_
    exact csSup_le ⟨_, x, Subseq.refl x, rfl⟩ fun _ ⟨z, hxz, ht⟩ ↦
      ht ▸ (cca_le_two_mul fun n ↦ hxz.norm_le hx n).trans (by norm_num)
  refine csSup_le ⟨_, fun _ ↦ 0, fun _ ↦ by simp, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx' : ∀ n, ‖x n‖ ≤ 1 := fun n ↦ mem_closedBall_zero_iff.mp (hx n)
  have hbdd_set : BddBelow { s : ℝ | ∃ y : ℕ → X, Subseq x y ∧ s = cca 𝕜 y } :=
    ⟨0, fun _ ⟨_, _, hs⟩ ↦ hs ▸ cca_nonneg _⟩
  have hinf : sInf { s : ℝ | ∃ y : ℕ → X, Subseq x y ∧ s = cca 𝕜 y } ≤
      sInf { s : ℝ | ∃ y : ℕ → X, Subseq x y ∧
        s = sSup { t : ℝ | ∃ z : ℕ → X, Subseq y z ∧ t = cca 𝕜 z } } := by
    refine le_csInf ⟨_, x, Subseq.refl x, rfl⟩ ?_
    rintro _ ⟨y, hxy, rfl⟩
    exact (csInf_le hbdd_set ⟨y, hxy, rfl⟩).trans
      (le_csSup (bddAbove_subseq_cca fun n ↦ hxy.norm_le hx' n) ⟨y, Subseq.refl y, rfl⟩)
  exact hinf.trans (le_csSup hbdd ⟨x, hx', rfl⟩)

/-- Upper bound `bsQuant 𝕜 X ≤ c`. -/
theorem bsQuant_le_of_forall {c : ℝ}
    (h : ∀ x : ℕ → X, (∀ n, ‖x n‖ ≤ 1) →
      ∃ y : ℕ → X, Subseq x y ∧ ∀ z : ℕ → X, Subseq y z → cca 𝕜 z ≤ c) : bsQuant 𝕜 X ≤ c := by
  rw [bsQuant_def]
  refine csSup_le ⟨_, fun _ ↦ 0, fun _ ↦ by simp, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hxy, hyc⟩ := h x hx
  refine (csInf_le (bddBelow_subseq_sup_cca x) ⟨y, hxy, rfl⟩).trans ?_
  exact csSup_le ⟨_, y, Subseq.refl y, rfl⟩ fun _ ⟨z, hyz, ht⟩ ↦ ht ▸ hyc z hyz

/-- Lower bound `c ≤ bsQuant 𝕜 X` from a witness sequence. -/
theorem le_bsQuant_of_witness {c : ℝ} {x : ℕ → X} (hx : ∀ n, ‖x n‖ ≤ 1)
    (hc : ∀ y : ℕ → X, Subseq x y →
      ∃ z : ℕ → X, Subseq y z ∧ c ≤ cca 𝕜 z) : c ≤ bsQuant 𝕜 X := by
  rw [bsQuant_def]
  have hbdd_outer : BddAbove { r : ℝ | ∃ x : ℕ → X, (∀ n, ‖x n‖ ≤ 1) ∧
      r = sInf { s : ℝ | ∃ y : ℕ → X, Subseq x y ∧
        s = sSup { t : ℝ | ∃ z : ℕ → X, Subseq y z ∧ t = cca 𝕜 z } } } := by
    refine ⟨2, ?_⟩
    rintro _ ⟨x', hx', rfl⟩
    refine (csInf_le (bddBelow_subseq_sup_cca x') ⟨x', Subseq.refl x', rfl⟩).trans ?_
    exact csSup_le ⟨_, x', Subseq.refl x', rfl⟩ fun _ ⟨z, hxz, ht⟩ ↦
      ht ▸ (cca_le_two_mul fun n ↦ hxz.norm_le hx' n).trans (by norm_num)
  have hinf : c ≤ sInf { s : ℝ | ∃ y : ℕ → X, Subseq x y ∧
      s = sSup { t : ℝ | ∃ z : ℕ → X, Subseq y z ∧ t = cca 𝕜 z } } := by
    refine le_csInf ⟨_, x, Subseq.refl x, rfl⟩ ?_
    rintro _ ⟨y, hxy, rfl⟩
    obtain ⟨z, hyz, hcz⟩ := hc y hxy
    exact hcz.trans (le_csSup (bddAbove_subseq_cca fun n ↦ hxy.norm_le hx n) ⟨z, hyz, rfl⟩)
  exact hinf.trans (le_csSup hbdd_outer ⟨x, hx, rfl⟩)

/-- Witness extraction from `c < bsQuant 𝕜 X`. -/
theorem exists_seq_of_lt_bsQuant {c : ℝ} (hc : c < bsQuant 𝕜 X) :
    ∃ x : ℕ → X, (∀ n, ‖x n‖ ≤ 1) ∧
      ∀ y : ℕ → X, Subseq x y → ∃ z : ℕ → X, Subseq y z ∧ c < cca 𝕜 z := by
  rw [bsQuant_def] at hc
  have hbdd_outer : BddAbove { r : ℝ | ∃ x : ℕ → X, (∀ n, ‖x n‖ ≤ 1) ∧
      r = sInf { s : ℝ | ∃ y : ℕ → X, Subseq x y ∧
        s = sSup { t : ℝ | ∃ z : ℕ → X, Subseq y z ∧ t = cca 𝕜 z } } } := by
    refine ⟨2, ?_⟩
    rintro _ ⟨x', hx', rfl⟩
    refine (csInf_le (bddBelow_subseq_sup_cca x') ⟨x', Subseq.refl x', rfl⟩).trans ?_
    exact csSup_le ⟨_, x', Subseq.refl x', rfl⟩ fun _ ⟨z, hxz, ht⟩ ↦
      ht ▸ (cca_le_two_mul fun n ↦ hxz.norm_le hx' n).trans (by norm_num)
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ :=
    (lt_csSup_iff hbdd_outer ⟨_, fun _ ↦ 0, fun _ ↦ by simp, rfl⟩).mp hc
  refine ⟨x, hx, fun y hxy ↦ ?_⟩
  have hlt_s : c < sSup { t : ℝ | ∃ z : ℕ → X, Subseq y z ∧ t = cca 𝕜 z } :=
    hlt.trans_le (csInf_le (bddBelow_subseq_sup_cca x) ⟨y, hxy, rfl⟩)
  obtain ⟨_, ⟨z, hyz, rfl⟩, hcz⟩ :=
    (lt_csSup_iff (bddAbove_subseq_cca fun n ↦ hxy.norm_le hx n)
      ⟨_, y, Subseq.refl y, rfl⟩).mp hlt_s
  exact ⟨z, hyz, hcz⟩

/-- `gammaQuant 𝕜 X A` is always nonnegative. -/
theorem gammaQuant_nonneg {A : Set X} : 0 ≤ gammaQuant 𝕜 X A := by
  rw [gammaQuant_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, _, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- Upper bound `gammaQuant 𝕜 X A ≤ 2 * M` when `∀ x ∈ A, ‖x‖ ≤ M` and `0 ≤ M`. -/
theorem gammaQuant_le_two_mul {A : Set X} {M : ℝ} (hM : 0 ≤ M) (hA : ∀ x ∈ A, ‖x‖ ≤ M) :
    gammaQuant 𝕜 X A ≤ 2 * M := by
  rw [gammaQuant_def]
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp [show (0 : ℝ) ≤ 2 * M by positivity]
  refine csSup_le ⟨0, fun _ ↦ x₀, fun _ ↦ 0, 0, 0, fun _ ↦ hx₀, fun _ ↦ by simp,
    ⟨fun _ ↦ 0, fun _ ↦ by simp, tendsto_const_nhds⟩,
    ⟨fun _ ↦ 0, fun _ ↦ by simp, tendsto_const_nhds⟩, by simp⟩ ?_
  rintro _ ⟨x, f, a, b, hxA, hf, ⟨l, hl1, hl2⟩, ⟨k, hk1, hk2⟩, rfl⟩
  have hle (n m : ℕ) : ‖f m (x n)‖ ≤ M :=
    ((f m).le_opNorm (x n)).trans
      ((mul_le_mul_of_nonneg_left (hA (x n) (hxA n)) (norm_nonneg (f m))).trans
        (by simpa using mul_le_of_le_one_left hM (hf m)))
  have hln (n : ℕ) : ‖l n‖ ≤ M :=
    le_of_tendsto (hl1 n).norm (Eventually.of_forall fun m ↦ hle n m)
  have ha : ‖a‖ ≤ M := le_of_tendsto hl2.norm (Eventually.of_forall hln)
  have hkm (m : ℕ) : ‖k m‖ ≤ M :=
    le_of_tendsto (hk1 m).norm (Eventually.of_forall fun n ↦ hle n m)
  have hb : ‖b‖ ≤ M := le_of_tendsto hk2.norm (Eventually.of_forall hkm)
  exact (norm_sub_le a b).trans (by linarith)

end InvariantBounds

end Papers.arxiv_2102_00857
