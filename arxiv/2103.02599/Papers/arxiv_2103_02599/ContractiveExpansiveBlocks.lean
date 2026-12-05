module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edita Pelantová, Tomáš Vávra, "On
   positional representation of integer vectors", arXiv:2103.02599,
   https://arxiv.org/abs/2103.02599, DOI: https://doi.org/10.1016/j.laa.2021.10.018. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Jordan.RealJordan.Blocks
public import Papers.arxiv_2103_02599.Defs

/-!
# Contractive and Expansive Real Jordan Blocks

Formalization of Sections 3.2 and 3.3 of Pelantová and Vávra, *On positional representation of
integer vectors* (`arXiv:2103.02599`), covering real Jordan blocks whose eigenvalues lie strictly
inside or strictly outside the unit circle:

1. **Contractive blocks (Section 3.2)**: using the adapted Euclidean norm from
   `Matrix.exists_adapted_contractive_norm_of_modulus_lt_one`, every contractive block
   (`spec.modulus < 1`) admits a radius `γ > 0` such that `y = spec.matrix *ᵥ x + ε`
   (`ε ∈ perturbationSet spec.dim`) contracts `N x` by at least `1 / 2` outside `γ` and maps
   the closed ball `{x | N x ≤ γ}` into `{y | N y ≤ γ - 1 / 2}`. Consequently every perturbed
   orbit eventually stays strictly inside `{x | N x < γ}` (and uniformly bounded in `‖·‖`).
2. **Expansive blocks (Section 3.3)**: every `spec : RealJordanBlockSpec` satisfies the
   supremum-norm operator bound `‖spec.matrix *ᵥ x‖ ≤ (2 * spec.modulus + 1) * ‖x‖`. When
   `1 < spec.modulus`, coordinatewise nearest-integer rounding produces an explicit finite
   digit set `expansiveDigitSet spec` and feedback selector
   `expansiveDigitSelector spec` keeping `‖spec.matrix *ᵥ x - intCastVec d + ε‖ < 1`
   from any `‖x‖ ≤ 1` across all `ε ∈ perturbationSet spec.dim`.

## Main declarations

* `exists_adaptedNorm_contractive_step`: one-step contraction / trapping lemma.
* `contractiveRealJordanBlock_eventually_lt_of_step`,
  `contractiveRealJordanBlock_eventually_lt`: eventual strict trapping in `N (·) < γ`
  and `‖·‖ < C`.
* `norm_realJordanBlockSpec_mulVec_le`: supremum-norm operator bound
  `‖spec.matrix *ᵥ x‖ ≤ (2 * spec.modulus + 1) * ‖x‖`.
* `expansiveDigitSet`, `mem_expansiveDigitSet_iff`,
  `expansiveDigitSelector`, `exists_digitSet_expansiveRealJordanBlock`,
  `exists_digitSelector_expansiveRealJordanBlock`: explicit finite digit set and
  feedback selector.
* `expansiveRealJordanBlock_eventually_lt_of_step`,
  `expansiveRealJordanBlock_eventually_lt`,
  `expansiveRealJordanBlock_forall_exists_eventually_lt`: repaired trapping corollaries.
* `not_expandCoro_without_norm_le_one`, `not_expandCoro_exists_forall`:
  explicit counterexamples demonstrating both hypotheses needed in the expansive corollary.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2103.02599`), Sections 3.2–3.3
(lines 579–657):
* Section 3.2, Lemma 10 (lines 580–617):
  `exists_adaptedNorm_contractive_step`.
* Section 3.2, Corollary 11 (lines 620–626):
  `contractiveRealJordanBlock_eventually_lt`.
* Section 3.3, Lemma 12 (lines 633–644):
  `norm_realJordanBlockSpec_mulVec_le`, `exists_digitSet_expansiveRealJordanBlock`,
  `exists_digitSelector_expansiveRealJordanBlock`.
* Section 3.3, Corollary 13 (lines 646–657): repaired statements
  `expansiveRealJordanBlock_eventually_lt`,
  `expansiveRealJordanBlock_forall_exists_eventually_lt`.

## Formalization notes

Two statement discrepancies occur in Corollary 13
(`main.tex`, lines 646–657, `arXiv:2103.02599`), both witnessed
here on `RealJordanBlockSpec.real 2 1`:
1. The source omits the initial-norm hypothesis `‖x‖ ≤ 1`; for the fixed digit set `D` of
   Lemma 12, starting at `x = fun _ ↦ 10` with `ε_seq = 0` prevents `‖x_k‖ < 1`
   for any digit sequence in `D` (`not_expandCoro_without_norm_le_one`).
2. Even when `‖x‖ ≤ 1` (e.g. `x = 0`), the source places `∃ (d_seq)` before `∀ (ε_seq)`,
   whereas a fixed digit sequence cannot uniformly accommodate both `ε_seq = 0` and
   `ε'_seq = fun _ _ ↦ 1 / 4` (`not_expandCoro_exists_forall`). The repaired
   statements either use a state-feedback selector `d_map : (Fin spec.dim → ℝ) → D` or place
   `∀ (ε_seq)` before `∃ (d_seq)`.
-/

@[expose] public section

open Filter

namespace Papers.arxiv_2103_02599

open Matrix PaperLib.Matrix

/-! ### 1. Contractive real Jordan blocks (Section 3.2) -/

section ContractiveBlocks

/-- One-step contraction and trapping in an adapted norm `N` for a real Jordan block
specification with `spec.modulus < 1` under perturbations from `perturbationSet`. -/
theorem exists_adaptedNorm_contractive_step {spec : RealJordanBlockSpec}
    (hspec : spec.modulus < 1) :
    ∃ (N : (Fin spec.dim → ℝ) → ℝ) (γ : ℝ),
      (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 ↔ x = 0) ∧
      (∀ c x, N (c • x) = |c| * N x) ∧ (∀ x y, N (x + y) ≤ N x + N y) ∧
      (∃ c₁ > 0, ∃ c₂ > 0, ∀ x, c₁ * ‖x‖ ≤ N x ∧ N x ≤ c₂ * ‖x‖) ∧
      0 < γ ∧
      ∀ (x ε : Fin spec.dim → ℝ), ε ∈ perturbationSet spec.dim →
        let y := spec.matrix *ᵥ x + ε
        (N x ≤ γ → N y ≤ γ - 1 / 2) ∧ (γ ≤ N x → N y ≤ N x - 1 / 2) := by
  obtain ⟨N, hN_nn, hN_eq0, hN_smul, hN_add, ⟨c₁, hc₁, c₂, hc₂, hN_equiv⟩, hN_mul⟩ :=
    exists_adapted_contractive_norm_of_modulus_lt_one hspec
  let β : ℝ := (1 + spec.modulus) / 2
  let E : ℝ := c₂ / 3
  let γ : ℝ := (1 / 2 + E) / (1 - β)
  have hmod_nn : 0 ≤ spec.modulus := spec.modulus_nonneg
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have h1subβ : 0 < 1 - β := by dsimp only [β]; linarith
  have hE_pos : 0 < E := by dsimp only [E]; positivity
  have hγ_pos : 0 < γ := div_pos (by linarith) h1subβ
  have hγ_bal : (1 - β) * γ = 1 / 2 + E := by
    dsimp only [γ]
    field_simp [h1subβ.ne']
  refine ⟨N, γ, hN_nn, hN_eq0, hN_smul, hN_add, ⟨c₁, hc₁, c₂, hc₂, hN_equiv⟩, hγ_pos, ?_⟩
  intro x ε hε
  have hε_norm : ‖ε‖ < 1 / 3 := (mem_perturbationSet_iff).mp hε
  have hNε : N ε ≤ E := by
    calc N ε ≤ c₂ * ‖ε‖ := (hN_equiv ε).2
      _ ≤ c₂ * (1 / 3) := mul_le_mul_of_nonneg_left hε_norm.le hc₂.le
      _ = E := by dsimp only [E]; ring
  have hNy : N (spec.matrix *ᵥ x + ε) ≤ β * N x + E := by
    calc N (spec.matrix *ᵥ x + ε) ≤ N (spec.matrix *ᵥ x) + N ε := hN_add _ _
      _ ≤ β * N x + E := add_le_add (hN_mul x) hNε
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hmul : β * N x ≤ β * γ := mul_le_mul_of_nonneg_left hx hβ_pos.le
    linarith [hNy, hmul, hγ_bal]
  · have hmul : (1 - β) * γ ≤ (1 - β) * N x :=
      mul_le_mul_of_nonneg_left hx h1subβ.le
    linarith [hNy, hmul, hγ_bal]

/-- General recurrence form of eventual strict trapping for a contractive real Jordan block
(`spec.modulus < 1`): any sequence `seq` satisfying `seq (n + 1) = spec.matrix *ᵥ seq n + ε_seq n`
with `ε_seq n ∈ perturbationSet spec.dim` eventually satisfies `N (seq k) < γ` and
`‖seq k‖ < C` for uniform `N`, `γ > 0`, and `C > 0`. -/
theorem contractiveRealJordanBlock_eventually_lt_of_step {spec : RealJordanBlockSpec}
    (hspec : spec.modulus < 1) :
    ∃ (N : (Fin spec.dim → ℝ) → ℝ) (γ C : ℝ),
      (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 ↔ x = 0) ∧
      (∀ c x, N (c • x) = |c| * N x) ∧ (∀ x y, N (x + y) ≤ N x + N y) ∧
      (∃ c₁ > 0, ∃ c₂ > 0, ∀ x, c₁ * ‖x‖ ≤ N x ∧ N x ≤ c₂ * ‖x‖) ∧
      0 < γ ∧ 0 < C ∧ (∀ x, N x < γ → ‖x‖ < C) ∧
      ∀ (seq ε_seq : ℕ → Fin spec.dim → ℝ),
        (∀ n, ε_seq n ∈ perturbationSet spec.dim) →
        (∀ n, seq (n + 1) = spec.matrix *ᵥ seq n + ε_seq n) →
        (∀ᶠ k in atTop, N (seq k) < γ) ∧ (∀ᶠ k in atTop, ‖seq k‖ < C) := by
  obtain ⟨N, γ, hN_nn, hN_eq0, hN_smul, hN_add, ⟨c₁, hc₁, c₂, hc₂, hN_equiv⟩,
    hγ_pos, hstep⟩ := exists_adaptedNorm_contractive_step hspec
  let C : ℝ := γ / c₁
  have hC_pos : 0 < C := div_pos hγ_pos hc₁
  have hlt_C : ∀ x : Fin spec.dim → ℝ, N x < γ → ‖x‖ < C := fun x hx ↦
    (lt_div_iff₀' hc₁).mpr ((hN_equiv x).1.trans_lt hx)
  refine ⟨N, γ, C, hN_nn, hN_eq0, hN_smul, hN_add, ⟨c₁, hc₁, c₂, hc₂, hN_equiv⟩,
    hγ_pos, hC_pos, hlt_C, ?_⟩
  intro seq ε_seq hε hrec
  have htrap : ∀ n, N (seq n) ≤ γ → ∀ m, N (seq (n + 1 + m)) ≤ γ - 1 / 2 := by
    intro n hn m
    induction m with
    | zero =>
      rw [add_zero, hrec n]
      exact (hstep (seq n) (ε_seq n) (hε n)).1 hn
    | succ m ih =>
      rw [← add_assoc, hrec (n + 1 + m)]
      exact (hstep _ (ε_seq (n + 1 + m)) (hε (n + 1 + m))).1 (by linarith)
  have hreach : ∀ (m n : ℕ), N (seq n) ≤ γ + (m : ℝ) / 2 →
      ∃ K, n ≤ K ∧ N (seq K) ≤ γ := by
    intro m
    induction m with
    | zero =>
      intro n hn
      exact ⟨n, le_rfl, by simpa using hn⟩
    | succ m ih =>
      intro n hn
      by_cases hle : N (seq n) ≤ γ
      · exact ⟨n, le_rfl, hle⟩
      · have hge : γ ≤ N (seq n) := le_of_not_ge hle
        have hdrop : N (seq (n + 1)) ≤ N (seq n) - 1 / 2 := by
          rw [hrec n]
          exact (hstep (seq n) (ε_seq n) (hε n)).2 hge
        have hn1 : N (seq (n + 1)) ≤ γ + (m : ℝ) / 2 := by
          push_cast at hn
          linarith
        obtain ⟨K, hK_ge, hK_le⟩ := ih (n + 1) hn1
        exact ⟨K, Nat.le_of_succ_le hK_ge, hK_le⟩
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * (N (seq 0) - γ))
  have hm0 : N (seq 0) ≤ γ + (m : ℝ) / 2 := by linarith
  obtain ⟨K, _, hK⟩ := hreach m 0 hm0
  have hev_N : ∀ᶠ k in atTop, N (seq k) < γ := by
    refine eventually_atTop.mpr ⟨K + 1, fun k hk ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hle := htrap K hK j
    linarith
  exact ⟨hev_N, hev_N.mono fun _ hk ↦ hlt_C _ hk⟩

/-- Eventual strict trapping in the adapted norm ball `{x | N x < γ}` (and uniform supremum-norm
ball `{x | ‖x‖ < C}`) for any recursively defined perturbed orbit of a contractive real Jordan
block (`spec.modulus < 1`). -/
theorem contractiveRealJordanBlock_eventually_lt {spec : RealJordanBlockSpec}
    (hspec : spec.modulus < 1) :
    ∃ (N : (Fin spec.dim → ℝ) → ℝ) (γ C : ℝ),
      (∀ x, 0 ≤ N x) ∧ (∀ x, N x = 0 ↔ x = 0) ∧
      (∀ c x, N (c • x) = |c| * N x) ∧ (∀ x y, N (x + y) ≤ N x + N y) ∧
      (∃ c₁ > 0, ∃ c₂ > 0, ∀ x, c₁ * ‖x‖ ≤ N x ∧ N x ≤ c₂ * ‖x‖) ∧
      0 < γ ∧ 0 < C ∧ (∀ x, N x < γ → ‖x‖ < C) ∧
      ∀ (x : Fin spec.dim → ℝ) (ε_seq : ℕ → Fin spec.dim → ℝ),
        (∀ n, ε_seq n ∈ perturbationSet spec.dim) →
        let seq : ℕ → Fin spec.dim → ℝ :=
          Nat.rec x (fun n cur ↦ spec.matrix *ᵥ cur + ε_seq n)
        (∀ᶠ k in atTop, N (seq k) < γ) ∧ (∀ᶠ k in atTop, ‖seq k‖ < C) := by
  obtain ⟨N, γ, C, h1, h2, h3, h4, h5, hγ, hC, hlt, hstep⟩ :=
    contractiveRealJordanBlock_eventually_lt_of_step hspec
  refine ⟨N, γ, C, h1, h2, h3, h4, h5, hγ, hC, hlt, fun x ε_seq hε ↦ ?_⟩
  exact hstep (Nat.rec x (fun n cur ↦ spec.matrix *ᵥ cur + ε_seq n)) ε_seq hε (fun _ ↦ rfl)

end ContractiveBlocks

/-! ### 2. Expansive real Jordan blocks (Section 3.3) -/

section ExpansiveBlocks

private lemma norm_realJordanBlockOne_mulVec_le (lam : ℝ) (n : ℕ) (x : Fin n → ℝ) :
    ‖realJordanBlockOne lam n *ᵥ x‖ ≤ (2 * |lam| + 1) * ‖x‖ := by
  have hrhs_nn : 0 ≤ (2 * |lam| + 1) * ‖x‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, realJordanBlockOne_mulVec_apply]
  have hxi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
  have hnext : (if h : i.1 + 1 < n then |x ⟨i.1 + 1, h⟩| else 0) ≤ ‖x‖ := by
    split_ifs with h
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm x ⟨i.1 + 1, h⟩
    · exact norm_nonneg x
  calc |lam * x i + if h : i.1 + 1 < n then x ⟨i.1 + 1, h⟩ else 0|
      ≤ |lam * x i| + |if h : i.1 + 1 < n then x ⟨i.1 + 1, h⟩ else 0| := abs_add_le _ _
    _ = |lam| * |x i| + if h : i.1 + 1 < n then |x ⟨i.1 + 1, h⟩| else 0 := by
        rw [abs_mul]; split_ifs <;> simp
    _ ≤ |lam| * ‖x‖ + ‖x‖ := add_le_add (mul_le_mul_of_nonneg_left hxi (abs_nonneg lam)) hnext
    _ ≤ (2 * |lam| + 1) * ‖x‖ := by nlinarith [abs_nonneg lam, norm_nonneg x]

private lemma abs_realBlockTwo_mulVec_le (a b M : ℝ) (u : Fin 2 → ℝ) (hu : ∀ c, |u c| ≤ M)
    (r : Fin 2) :
    |(realBlockTwo a b *ᵥ u) r| ≤ (|a| + |b|) * M := by
  fin_cases r
  · change |(realBlockTwo a b *ᵥ u) 0| ≤ (|a| + |b|) * M
    rw [realBlockTwo_mulVec_zero]
    calc |a * u 0 + b * u 1|
        ≤ |a| * |u 0| + |b| * |u 1| := by
          simpa [abs_mul] using abs_add_le (a * u 0) (b * u 1)
      _ ≤ |a| * M + |b| * M :=
          add_le_add (mul_le_mul_of_nonneg_left (hu 0) (abs_nonneg a))
            (mul_le_mul_of_nonneg_left (hu 1) (abs_nonneg b))
      _ = (|a| + |b|) * M := by ring
  · change |(realBlockTwo a b *ᵥ u) 1| ≤ (|a| + |b|) * M
    rw [realBlockTwo_mulVec_one]
    calc |-b * u 0 + a * u 1|
        ≤ |b| * |u 0| + |a| * |u 1| := by
          simpa [abs_mul, abs_neg] using abs_add_le (-b * u 0) (a * u 1)
      _ ≤ |b| * M + |a| * M :=
          add_le_add (mul_le_mul_of_nonneg_left (hu 0) (abs_nonneg b))
            (mul_le_mul_of_nonneg_left (hu 1) (abs_nonneg a))
      _ = (|a| + |b|) * M := by ring

private lemma norm_realJordanBlockTwo_mulVec_le (a b : ℝ) (l : ℕ) (x : Fin (2 * l) → ℝ) :
    ‖realJordanBlockTwo a b l *ᵥ x‖ ≤ (2 * Real.sqrt (a ^ 2 + b ^ 2) + 1) * ‖x‖ := by
  have hrhs_nn : 0 ≤ (2 * Real.sqrt (a ^ 2 + b ^ 2) + 1) * ‖x‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg hrhs_nn).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  let p : Fin l := ⟨i.1 / 2, by have := i.isLt; omega⟩
  let r : Fin 2 := ⟨i.1 % 2, Nat.mod_lt i.1 (by decide)⟩
  have hi : (⟨2 * p.1 + r.1, by omega⟩ : Fin (2 * l)) = i := by
    ext; dsimp only [p, r]; omega
  have hslice : (realJordanBlockTwo a b l *ᵥ x) i =
      pairSlice l (realJordanBlockTwo a b l *ᵥ x) p r := by
    rw [pairSlice_apply, hi]
  rw [hslice, realJordanBlockTwo_mulVec_pair, Pi.add_apply]
  have ha : |a| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg b))
  have hb : |b| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg a))
  have hpair : ∀ c : Fin 2, |pairSlice l x p c| ≤ ‖x‖ := fun c ↦ by
    rw [pairSlice_apply]; simpa [Real.norm_eq_abs] using norm_le_pi_norm x _
  have hblk : |(realBlockTwo a b *ᵥ pairSlice l x p) r| ≤ (|a| + |b|) * ‖x‖ :=
    abs_realBlockTwo_mulVec_le a b ‖x‖ (pairSlice l x p) hpair r
  have hnext : |(if h : p.1 + 1 < l then pairSlice l x ⟨p.1 + 1, h⟩ else 0) r| ≤ ‖x‖ := by
    split_ifs with h
    · rw [pairSlice_apply]; simpa [Real.norm_eq_abs] using norm_le_pi_norm x _
    · simp [norm_nonneg x]
  calc |(realBlockTwo a b *ᵥ pairSlice l x p) r +
          (if h : p.1 + 1 < l then pairSlice l x ⟨p.1 + 1, h⟩ else 0) r|
      ≤ |(realBlockTwo a b *ᵥ pairSlice l x p) r| +
          |(if h : p.1 + 1 < l then pairSlice l x ⟨p.1 + 1, h⟩ else 0) r| := abs_add_le _ _
    _ ≤ (|a| + |b|) * ‖x‖ + ‖x‖ := add_le_add hblk hnext
    _ ≤ (2 * Real.sqrt (a ^ 2 + b ^ 2) + 1) * ‖x‖ := by
        have hab : |a| + |b| ≤ 2 * Real.sqrt (a ^ 2 + b ^ 2) := by linarith
        nlinarith [norm_nonneg x]

/-- Entrywise supremum-norm operator bound `‖spec.matrix *ᵥ x‖ ≤ (2 * spec.modulus + 1) * ‖x‖`
holding for every `spec : RealJordanBlockSpec`. -/
theorem norm_realJordanBlockSpec_mulVec_le (spec : RealJordanBlockSpec)
    (x : Fin spec.dim → ℝ) :
    ‖spec.matrix *ᵥ x‖ ≤ (2 * spec.modulus + 1) * ‖x‖ := by
  cases spec with
  | real lam n =>
    rw [RealJordanBlockSpec.matrix_real, RealJordanBlockSpec.modulus_real]
    exact norm_realJordanBlockOne_mulVec_le lam n x
  | complex a b l =>
    rw [RealJordanBlockSpec.matrix_complex, RealJordanBlockSpec.modulus_complex]
    exact norm_realJordanBlockTwo_mulVec_le a b l x

/-- Explicit finite integer digit set for a real Jordan block specification `spec`, consisting
of all integer vectors `d : Fin spec.dim → ℤ` satisfying `|d i| ≤ ⌈2 * spec.modulus + 3⌉₊`. -/
noncomputable def expansiveDigitSet (spec : RealJordanBlockSpec) : Finset (Fin spec.dim → ℤ) :=
  Fintype.piFinset fun _ ↦
    Finset.Icc (-(Nat.ceil (2 * spec.modulus + 3) : ℤ)) (Nat.ceil (2 * spec.modulus + 3) : ℤ)

theorem expansiveDigitSet_def (spec : RealJordanBlockSpec) :
    expansiveDigitSet spec =
      Fintype.piFinset fun _ ↦
        Finset.Icc (-(Nat.ceil (2 * spec.modulus + 3) : ℤ)) (Nat.ceil (2 * spec.modulus + 3) : ℤ) :=
  rfl

@[simp, grind =]
theorem mem_expansiveDigitSet_iff (spec : RealJordanBlockSpec) (d : Fin spec.dim → ℤ) :
    d ∈ expansiveDigitSet spec ↔ ∀ i, |d i| ≤ (Nat.ceil (2 * spec.modulus + 3) : ℤ) := by
  rw [expansiveDigitSet_def, Fintype.mem_piFinset]
  simp only [Finset.mem_Icc, abs_le]

/-- Zero lies in `expansiveDigitSet spec` for every `spec : RealJordanBlockSpec`. -/
theorem zero_mem_expansiveDigitSet (spec : RealJordanBlockSpec) :
    (0 : Fin spec.dim → ℤ) ∈ expansiveDigitSet spec := by
  rw [mem_expansiveDigitSet_iff]
  intro i
  simp only [Pi.zero_apply, abs_zero, Int.natCast_nonneg]

/-- Feedback digit selector associated to `spec : RealJordanBlockSpec`, rounding
`spec.matrix *ᵥ x` coordinatewise when `‖x‖ ≤ 1` and returning `0` otherwise. -/
noncomputable def expansiveDigitSelector (spec : RealJordanBlockSpec)
    (x : Fin spec.dim → ℝ) : Fin spec.dim → ℤ :=
  if ‖x‖ ≤ 1 then fun i ↦ round ((spec.matrix *ᵥ x) i) else 0

theorem expansiveDigitSelector_def (spec : RealJordanBlockSpec) (x : Fin spec.dim → ℝ) :
    expansiveDigitSelector spec x =
      if ‖x‖ ≤ 1 then fun i ↦ round ((spec.matrix *ᵥ x) i) else 0 := rfl

@[simp, grind =]
theorem expansiveDigitSelector_apply (spec : RealJordanBlockSpec) (x : Fin spec.dim → ℝ)
    (i : Fin spec.dim) :
    expansiveDigitSelector spec x i =
      if ‖x‖ ≤ 1 then round ((spec.matrix *ᵥ x) i) else 0 := by
  rw [expansiveDigitSelector_def]
  split_ifs <;> rfl

private lemma abs_round_mulVec_le (spec : RealJordanBlockSpec) (hmod : 0 ≤ spec.modulus)
    {x : Fin spec.dim → ℝ} (hx : ‖x‖ ≤ 1) (i : Fin spec.dim) :
    |(round ((spec.matrix *ᵥ x) i) : ℝ)| ≤ 2 * spec.modulus + 3 / 2 := by
  have hmul : ‖spec.matrix *ᵥ x‖ ≤ 2 * spec.modulus + 1 :=
    (norm_realJordanBlockSpec_mulVec_le spec x).trans
      (mul_le_of_le_one_right (by linarith) hx)
  have hi : |(spec.matrix *ᵥ x) i| ≤ 2 * spec.modulus + 1 := by
    have hnorm := norm_le_pi_norm (spec.matrix *ᵥ x) i
    rw [Real.norm_eq_abs] at hnorm
    exact hnorm.trans hmul
  have hround : |(spec.matrix *ᵥ x) i - (round ((spec.matrix *ᵥ x) i) : ℝ)| ≤ 1 / 2 :=
    abs_sub_round _
  calc |(round ((spec.matrix *ᵥ x) i) : ℝ)|
      = |(spec.matrix *ᵥ x) i - ((spec.matrix *ᵥ x) i - (round ((spec.matrix *ᵥ x) i) : ℝ))| := by
        ring_nf
    _ ≤ |(spec.matrix *ᵥ x) i| + |(spec.matrix *ᵥ x) i - (round ((spec.matrix *ᵥ x) i) : ℝ)| :=
        abs_sub _ _
    _ ≤ (2 * spec.modulus + 1) + 1 / 2 := add_le_add hi hround
    _ = 2 * spec.modulus + 3 / 2 := by ring

private lemma expansiveDigitSelector_mem_of_nonneg (spec : RealJordanBlockSpec)
    (hmod : 0 ≤ spec.modulus) (x : Fin spec.dim → ℝ) :
    expansiveDigitSelector spec x ∈ expansiveDigitSet spec := by
  rw [expansiveDigitSelector_def]
  split_ifs with hx
  · rw [mem_expansiveDigitSet_iff]
    intro i
    have hreal : |(round ((spec.matrix *ᵥ x) i) : ℝ)| ≤
        ((Nat.ceil (2 * spec.modulus + 3) : ℤ) : ℝ) := by
      calc |(round ((spec.matrix *ᵥ x) i) : ℝ)|
          ≤ 2 * spec.modulus + 3 / 2 := abs_round_mulVec_le spec hmod hx i
        _ ≤ 2 * spec.modulus + 3 := by linarith
        _ ≤ (Nat.ceil (2 * spec.modulus + 3) : ℝ) := Nat.le_ceil _
        _ = ((Nat.ceil (2 * spec.modulus + 3) : ℤ) : ℝ) := by norm_cast
    exact_mod_cast hreal
  · exact zero_mem_expansiveDigitSet spec

/-- `expansiveDigitSelector spec` takes values in `expansiveDigitSet spec` on all
vectors `x : Fin spec.dim → ℝ`. -/
theorem expansiveDigitSelector_mem_expansiveDigitSet (spec : RealJordanBlockSpec)
    (x : Fin spec.dim → ℝ) :
    expansiveDigitSelector spec x ∈ expansiveDigitSet spec :=
  expansiveDigitSelector_mem_of_nonneg spec spec.modulus_nonneg x

/-- Whenever `‖x‖ ≤ 1`, the rounded digit vector `expansiveDigitSelector spec x` also satisfies
the explicit source norm bound `‖intCastVec d‖ ≤ 2 * spec.modulus + 2 + 1 / 3`. -/
theorem norm_intCastVec_expansiveDigitSelector_le (spec : RealJordanBlockSpec)
    {x : Fin spec.dim → ℝ} (hx : ‖x‖ ≤ 1) :
    ‖intCastVec (expansiveDigitSelector spec x)‖ ≤ 2 * spec.modulus + 2 + 1 / 3 := by
  have hrhs : 0 ≤ 2 * spec.modulus + 2 + 1 / 3 := by linarith [spec.modulus_nonneg]
  refine (pi_norm_le_iff_of_nonneg hrhs).mpr fun i ↦ ?_
  rw [intCastVec_apply, Real.norm_eq_abs, expansiveDigitSelector_def, ite_eq_left hx]
  exact (abs_round_mulVec_le spec spec.modulus_nonneg hx i).trans (by linarith)

/-- One-step contraction into the open unit supremum ball `{y | ‖y‖ < 1}` under
`expansiveDigitSelector spec` for any `‖x‖ ≤ 1` and `ε ∈ perturbationSet`. -/
theorem norm_mulVec_sub_expansiveDigitSelector_add_lt (spec : RealJordanBlockSpec)
    {x : Fin spec.dim → ℝ} (hx : ‖x‖ ≤ 1) {ε : Fin spec.dim → ℝ}
    (hε : ε ∈ perturbationSet spec.dim) :
    ‖spec.matrix *ᵥ x - intCastVec (expansiveDigitSelector spec x) + ε‖ < 1 := by
  refine (pi_norm_lt_iff zero_lt_one).mpr fun i ↦ ?_
  rw [Pi.add_apply, Pi.sub_apply, intCastVec_apply, Real.norm_eq_abs,
    expansiveDigitSelector_def, ite_eq_left hx]
  have hround : |(spec.matrix *ᵥ x) i - (round ((spec.matrix *ᵥ x) i) : ℝ)| ≤ 1 / 2 :=
    abs_sub_round _
  have hεi : |ε i| < 1 / 3 := abs_apply_lt_of_mem_perturbationSet hε i
  calc |(spec.matrix *ᵥ x) i - (round ((spec.matrix *ᵥ x) i) : ℝ) + ε i|
      ≤ |(spec.matrix *ᵥ x) i - (round ((spec.matrix *ᵥ x) i) : ℝ)| + |ε i| := abs_add_le _ _
    _ < 1 / 2 + 1 / 3 := add_lt_add_of_le_of_lt hround hεi
    _ < 1 := by norm_num

/-- Existence of a finite integer digit set `D` for an expansive real Jordan block
(`1 < spec.modulus`) keeping `‖spec.matrix *ᵥ x - intCastVec d + ε‖ < 1` uniformly over
`ε ∈ perturbationSet spec.dim` whenever `‖x‖ ≤ 1`. -/
theorem exists_digitSet_expansiveRealJordanBlock (spec : RealJordanBlockSpec)
    (hspec : 1 < spec.modulus) :
    ∃ D : Finset (Fin spec.dim → ℤ),
      (∀ d, d ∈ D ↔ ∀ i, |d i| ≤ (Nat.ceil (2 * spec.modulus + 3) : ℤ)) ∧
      ∀ x : Fin spec.dim → ℝ, ‖x‖ ≤ 1 →
        ∃ d ∈ D, ∀ ε ∈ perturbationSet spec.dim,
          ‖spec.matrix *ᵥ x - intCastVec d + ε‖ < 1 :=
  ⟨expansiveDigitSet spec, mem_expansiveDigitSet_iff spec, fun x hx ↦
    ⟨expansiveDigitSelector spec x,
      expansiveDigitSelector_mem_of_nonneg spec (zero_lt_one.trans hspec).le x,
      fun _ hε ↦ norm_mulVec_sub_expansiveDigitSelector_add_lt spec hx hε⟩⟩

/-- Feedback-selector version of `exists_digitSet_expansiveRealJordanBlock`, providing a
map `d_map : (Fin spec.dim → ℝ) → (Fin spec.dim → ℤ)` taking values in `D`. -/
theorem exists_digitSelector_expansiveRealJordanBlock (spec : RealJordanBlockSpec)
    (hspec : 1 < spec.modulus) :
    ∃ D : Finset (Fin spec.dim → ℤ),
      (∀ d, d ∈ D ↔ ∀ i, |d i| ≤ (Nat.ceil (2 * spec.modulus + 3) : ℤ)) ∧
      ∃ d_map : (Fin spec.dim → ℝ) → (Fin spec.dim → ℤ),
        (∀ y, d_map y ∈ D) ∧
        ∀ x : Fin spec.dim → ℝ, ‖x‖ ≤ 1 →
          ∀ ε ∈ perturbationSet spec.dim,
            ‖spec.matrix *ᵥ x - intCastVec (d_map x) + ε‖ < 1 :=
  ⟨expansiveDigitSet spec, mem_expansiveDigitSet_iff spec, expansiveDigitSelector spec,
    expansiveDigitSelector_mem_of_nonneg spec (zero_lt_one.trans hspec).le,
    fun _ hx _ hε ↦ norm_mulVec_sub_expansiveDigitSelector_add_lt spec hx hε⟩

/-- General recurrence form of the repaired expansive corollary: any sequence `seq` satisfying
`‖seq 0‖ ≤ 1` and
`seq (n + 1) = spec.matrix *ᵥ seq n - intCastVec (expansiveDigitSelector spec (seq n)) + ε_seq n`
with `ε_seq n ∈ perturbationSet spec.dim` stays strictly inside `{y | ‖y‖ < 1}` for all
`k ≥ 1`. -/
theorem expansiveRealJordanBlock_eventually_lt_of_step (spec : RealJordanBlockSpec)
    {seq ε_seq : ℕ → Fin spec.dim → ℝ} (h0 : ‖seq 0‖ ≤ 1)
    (hε : ∀ n, ε_seq n ∈ perturbationSet spec.dim)
    (hrec : ∀ n,
      seq (n + 1) =
        spec.matrix *ᵥ seq n - intCastVec (expansiveDigitSelector spec (seq n)) + ε_seq n) :
    (∀ k ≥ 1, ‖seq k‖ < 1) ∧ (∀ᶠ k in atTop, ‖seq k‖ < 1) := by
  have hle : ∀ n : ℕ, ‖seq n‖ ≤ 1 := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [hrec n]
      exact (norm_mulVec_sub_expansiveDigitSelector_add_lt spec ih (hε n)).le
  have hge1 : ∀ k ≥ 1, ‖seq k‖ < 1 := by
    intro k hk
    cases k with
    | zero => omega
    | succ n =>
      rw [hrec n]
      exact norm_mulVec_sub_expansiveDigitSelector_add_lt spec (hle n) (hε n)
  exact ⟨hge1, eventually_atTop.mpr ⟨1, hge1⟩⟩

/-- Repaired expansive corollary (feedback-selector form): taking `D = expansiveDigitSet spec`,
there exists a feedback digit selector `d_map` taking values in `D` such that for every `x`
with `‖x‖ ≤ 1` and every `ε_seq` in `perturbationSet spec.dim`, the trajectory
`x_0 = x, x_{n+1} = spec.matrix *ᵥ x_n - intCastVec (d_map x_n) + ε_seq n` satisfies `‖x_k‖ < 1`
for all `k ≥ 1` (and hence eventually). -/
theorem expansiveRealJordanBlock_eventually_lt (spec : RealJordanBlockSpec)
    (hspec : 1 < spec.modulus) :
    ∃ d_map : (Fin spec.dim → ℝ) → (Fin spec.dim → ℤ),
      (∀ y, d_map y ∈ expansiveDigitSet spec) ∧
      ∀ (x : Fin spec.dim → ℝ), ‖x‖ ≤ 1 →
      ∀ (ε_seq : ℕ → Fin spec.dim → ℝ), (∀ n, ε_seq n ∈ perturbationSet spec.dim) →
        let seq : ℕ → Fin spec.dim → ℝ :=
          Nat.rec x (fun n cur ↦ spec.matrix *ᵥ cur - intCastVec (d_map cur) + ε_seq n)
        (∀ k ≥ 1, ‖seq k‖ < 1) ∧ (∀ᶠ k in atTop, ‖seq k‖ < 1) :=
  ⟨expansiveDigitSelector spec,
    expansiveDigitSelector_mem_of_nonneg spec (zero_lt_one.trans hspec).le,
    fun _ hx _ hε ↦ expansiveRealJordanBlock_eventually_lt_of_step spec hx hε (fun _ ↦ rfl)⟩

/-- Repaired expansive corollary (`∀ ε_seq, ∃ d_seq` quantifier order): for every `x` with
`‖x‖ ≤ 1` and every perturbation sequence `ε_seq` in `perturbationSet spec.dim`, there exists a
digit sequence `d_seq` in `expansiveDigitSet spec` keeping `‖x_k‖ < 1` for all `k ≥ 1`. -/
theorem expansiveRealJordanBlock_forall_exists_eventually_lt (spec : RealJordanBlockSpec)
    (hspec : 1 < spec.modulus) :
    ∀ (x : Fin spec.dim → ℝ), ‖x‖ ≤ 1 →
    ∀ (ε_seq : ℕ → Fin spec.dim → ℝ), (∀ n, ε_seq n ∈ perturbationSet spec.dim) →
      ∃ d_seq : ℕ → Fin spec.dim → ℤ,
        (∀ n, d_seq n ∈ expansiveDigitSet spec) ∧
        let seq : ℕ → Fin spec.dim → ℝ :=
          Nat.rec x (fun n cur ↦ spec.matrix *ᵥ cur - intCastVec (d_seq n) + ε_seq n)
        (∀ k ≥ 1, ‖seq k‖ < 1) ∧ (∀ᶠ k in atTop, ‖seq k‖ < 1) := by
  obtain ⟨d_map, hd_mem, htrap⟩ := expansiveRealJordanBlock_eventually_lt spec hspec
  intro x hx ε_seq hε
  let seq0 : ℕ → Fin spec.dim → ℝ :=
    Nat.rec x (fun n cur ↦ spec.matrix *ᵥ cur - intCastVec (d_map cur) + ε_seq n)
  let d_seq : ℕ → Fin spec.dim → ℤ := fun n ↦ d_map (seq0 n)
  have hseq : ∀ n,
      Nat.rec x (fun n cur ↦ spec.matrix *ᵥ cur - intCastVec (d_seq n) + ε_seq n) n =
        seq0 n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      change spec.matrix *ᵥ
          Nat.rec x (fun n cur ↦ spec.matrix *ᵥ cur - intCastVec (d_seq n) + ε_seq n) n -
          intCastVec (d_seq n) + ε_seq n =
          spec.matrix *ᵥ seq0 n - intCastVec (d_map (seq0 n)) + ε_seq n
      rw [ih]
  obtain ⟨hge1, hev⟩ := htrap x hx ε_seq hε
  refine ⟨d_seq, fun n ↦ hd_mem (seq0 n),
    fun k hk ↦ by dsimp only; rw [hseq k]; exact hge1 k hk, ?_⟩
  exact hev.mono fun k hk ↦ by dsimp only; rw [hseq k]; exact hk

private lemma realTwoOne_mulVec_zero (v : Fin 1 → ℝ) :
    (realJordanBlockOne (2 : ℝ) 1 *ᵥ v) 0 = 2 * v 0 := by
  rw [realJordanBlockOne_mulVec_apply]
  simp

/-- Failure of eventual norm contraction without the initial bound `‖x‖ ≤ 1`: on
`RealJordanBlockSpec.real 2 1` with the digit set
`D = {d | ‖intCastVec d‖ ≤ 2 * spec.modulus + 2 + 1 / 3}`, starting at `x = fun _ ↦ 10`
(`‖x‖ > 1`) with `ε_seq = 0` precludes `∀ᶠ k, ‖x_k‖ < 1` for every digit sequence `d_seq` in
`D`. -/
theorem not_expandCoro_without_norm_le_one :
    let spec := RealJordanBlockSpec.real 2 1
    let J : Matrix (Fin 1) (Fin 1) ℝ := spec.matrix
    let D : Set (Fin 1 → ℤ) :=
      {d : Fin 1 → ℤ | ‖intCastVec d‖ ≤ 2 * spec.modulus + 2 + 1 / 3}
    let x : Fin 1 → ℝ := fun _ ↦ 10
    let ε_seq : ℕ → Fin 1 → ℝ := 0
    spec.IsWellFormed ∧ 1 < spec.modulus ∧ (∀ n, ε_seq n ∈ perturbationSet 1) ∧
      ¬ ∃ d_seq : ℕ → Fin 1 → ℤ, (∀ n, d_seq n ∈ D) ∧
        let seq : ℕ → Fin 1 → ℝ :=
          Nat.rec x (fun n cur ↦ J *ᵥ cur - intCastVec (d_seq n) + ε_seq n)
        ∀ᶠ k in atTop, ‖seq k‖ < 1 := by
  intro spec J D x ε_seq
  refine ⟨by rw [RealJordanBlockSpec.isWellFormed_real_iff]; exact zero_lt_one,
    by rw [RealJordanBlockSpec.modulus_real]; norm_num, fun _ ↦ zero_mem_perturbationSet 1, ?_⟩
  rintro ⟨d_seq, hd_mem, hev⟩
  have hJ : J = realJordanBlockOne (2 : ℝ) 1 := RealJordanBlockSpec.matrix_real 2 1
  let seq : ℕ → Fin 1 → ℝ :=
    Nat.rec x (fun n cur ↦ J *ᵥ cur - intCastVec (d_seq n) + ε_seq n)
  have hd_le : ∀ n, (d_seq n 0 : ℝ) ≤ 7 := fun n ↦ by
    have hdn : ‖intCastVec (d_seq n)‖ ≤ 2 * spec.modulus + 2 + 1 / 3 := hd_mem n
    dsimp only [spec] at hdn
    rw [RealJordanBlockSpec.modulus_real] at hdn
    have h0 : |(d_seq n 0 : ℝ)| ≤ ‖intCastVec (d_seq n)‖ := by
      simpa [intCastVec_apply, Real.norm_eq_abs] using norm_le_pi_norm (intCastVec (d_seq n)) 0
    have h1 : |(d_seq n 0 : ℝ)| ≤ 2 * |(2 : ℝ)| + 2 + 1 / 3 := h0.trans hdn
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1
    linarith [(le_abs_self (d_seq n 0 : ℝ)).trans h1]
  have hge10 : ∀ k : ℕ, 10 ≤ seq k 0 := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      change (J *ᵥ seq k - intCastVec (d_seq k) + ε_seq k) 0 ≥ 10
      rw [Pi.add_apply, Pi.sub_apply, hJ, realTwoOne_mulVec_zero, intCastVec_apply]
      simp only [ε_seq, Pi.zero_apply, add_zero]
      linarith [hd_le k]
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev
  have hlt1 : ‖seq K‖ < 1 := hK K le_rfl
  have h0lt : |seq K 0| < 1 := by
    have hnorm := (norm_le_pi_norm (seq K) 0).trans_lt hlt1
    rwa [Real.norm_eq_abs] at hnorm
  linarith [hge10 K, (abs_lt.mp h0lt).2]

/-- Failure of the `∃ d_seq, ∀ ε_seq` quantifier order for perturbed expansive orbits: on
`RealJordanBlockSpec.real 2 1` at `x = 0` (`‖x‖ ≤ 1`), no fixed digit sequence `d_seq` can
keep `∀ᶠ k, ‖x_k‖ < 1` uniformly across both `ε_seq = 0` and `ε'_seq = fun _ _ ↦ 1 / 4` in
`perturbationSet 1`. -/
theorem not_expandCoro_exists_forall :
    let spec := RealJordanBlockSpec.real 2 1
    let J : Matrix (Fin 1) (Fin 1) ℝ := spec.matrix
    let x : Fin 1 → ℝ := 0
    spec.IsWellFormed ∧ 1 < spec.modulus ∧ ‖x‖ ≤ 1 ∧
      ¬ ∃ d_seq : ℕ → Fin 1 → ℤ,
        ∀ ε_seq : ℕ → Fin 1 → ℝ, (∀ n, ε_seq n ∈ perturbationSet 1) →
          let seq : ℕ → Fin 1 → ℝ :=
            Nat.rec x (fun n cur ↦ J *ᵥ cur - intCastVec (d_seq n) + ε_seq n)
          ∀ᶠ k in atTop, ‖seq k‖ < 1 := by
  intro spec J x
  refine ⟨by rw [RealJordanBlockSpec.isWellFormed_real_iff]; exact zero_lt_one,
    by rw [RealJordanBlockSpec.modulus_real]; norm_num, by rw [norm_zero]; exact zero_le_one, ?_⟩
  rintro ⟨d_seq, hd⟩
  have hJ : J = realJordanBlockOne (2 : ℝ) 1 := RealJordanBlockSpec.matrix_real 2 1
  let ε0 : ℕ → Fin 1 → ℝ := 0
  let ε1 : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1 / 4
  have hε0 : ∀ n, ε0 n ∈ perturbationSet 1 := fun _ ↦ zero_mem_perturbationSet 1
  have hε1 : ∀ n, ε1 n ∈ perturbationSet 1 := fun _ ↦ by
    rw [mem_perturbationSet_iff]
    refine (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1 / 3)).mpr fun _ ↦ ?_
    norm_num [ε1]
  let seq0 : ℕ → Fin 1 → ℝ :=
    Nat.rec x (fun n cur ↦ J *ᵥ cur - intCastVec (d_seq n) + ε0 n)
  let seq1 : ℕ → Fin 1 → ℝ :=
    Nat.rec x (fun n cur ↦ J *ᵥ cur - intCastVec (d_seq n) + ε1 n)
  have hdiff_step : ∀ n, seq1 (n + 1) 0 - seq0 (n + 1) 0 = 2 * (seq1 n 0 - seq0 n 0) + 1 / 4 :=
    fun n ↦ by
      change (J *ᵥ seq1 n - intCastVec (d_seq n) + ε1 n) 0 -
          (J *ᵥ seq0 n - intCastVec (d_seq n) + ε0 n) 0 =
        2 * (seq1 n 0 - seq0 n 0) + 1 / 4
      simp only [Pi.add_apply, Pi.sub_apply, intCastVec_apply, ε0, ε1, Pi.zero_apply, hJ,
        realTwoOne_mulVec_zero]
      ring
  have hdiff0 : seq1 0 0 - seq0 0 0 = 0 := by simp [seq0, seq1, x]
  have hdiff4 : seq1 4 0 - seq0 4 0 = 15 / 4 := by
    have h1 := hdiff_step 0
    have h2 := hdiff_step 1
    have h3 := hdiff_step 2
    have h4 := hdiff_step 3
    linarith
  have hdiff_ge : ∀ k ≥ 4, 2 ≤ seq1 k 0 - seq0 k 0 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => linarith [hdiff4]
    | succ k _ ih => linarith [hdiff_step k]
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((hd ε0 hε0).and (hd ε1 hε1))
  have hK4 := hdiff_ge (max K 4) (le_max_right K 4)
  have hbounds := hK (max K 4) (le_max_left K 4)
  have h0lt : |seq0 (max K 4) 0| < 1 := by
    have hnorm := (norm_le_pi_norm (seq0 (max K 4)) 0).trans_lt hbounds.1
    rwa [Real.norm_eq_abs] at hnorm
  have h1lt : |seq1 (max K 4) 0| < 1 := by
    have hnorm := (norm_le_pi_norm (seq1 (max K 4)) 0).trans_lt hbounds.2
    rwa [Real.norm_eq_abs] at hnorm
  linarith [abs_lt.mp h0lt, abs_lt.mp h1lt]

end ExpansiveBlocks

end Papers.arxiv_2103_02599
