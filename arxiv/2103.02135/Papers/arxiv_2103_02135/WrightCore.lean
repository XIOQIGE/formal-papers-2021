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

public import Papers.arxiv_2103_02135.WrightTopRows

import TauCeti.Data.Fin.StrictAnti

/-!
# Unified Wright Core Bijection via Top-Row Prepending and Frobenius Symbols

Formalizes the unified core Wright bijection (`coreWrightEquiv`) between pairs of strictly
antitone sequences `(l₁, a)` and `(l₂, b)` and pairs `(m, γ) : ℤ × YoungDiagram`, together
with its explicit signed formula (`coreWrightEquiv_of_le`, `coreWrightEquiv_of_lt`,
`coreWrightEquiv_fst`) and triangular-number weight identity (`coreWrightEquiv_weight`) under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_02135.wrightFrobenius`, `Papers.arxiv_2103_02135.wrightTopRows`,
  `Papers.arxiv_2103_02135.wrightDiagram`,
  `Papers.arxiv_2103_02135.card_wrightDiagram_add_choose`: Frobenius-symbol diagram with `m₀`
  prepended rows and its exact cell-count identity.
- `Papers.arxiv_2103_02135.combineTopArm`, `Papers.arxiv_2103_02135.wrightDiagramEquiv`:
  fixed-`m₀` equivalence onto `YoungDiagram` inverting top-row peeling and Frobenius extraction.
- `Papers.arxiv_2103_02135.signedStrictAntiSplitEquiv`,
  `Papers.arxiv_2103_02135.coreWrightEquiv`, `Papers.arxiv_2103_02135.intTriangular`,
  `Papers.arxiv_2103_02135.coreWrightEquiv_weight`: unified signed core Wright bijection
  and its exact weight preservation identity.

## Source correspondence

Source file: `main.tex` (Section 5, lines 656–727 and 840):
- Frobenius-symbol plus top-row core correspondence underlying the modified Wright bijection
  `\varphi_m` (``) and the standard Wright bijection `\Phi_W` (`\eqref{o-3}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_02135

open scoped BigOperators

/-! ### Unified Core Wright Bijection -/

/-- Frobenius diagram built from the tail of `a : Fin (m₀ + l) → ℕ` and `b : Fin l → ℕ`. -/
def wrightFrobenius (m₀ l : ℕ) (a : Fin (m₀ + l) → ℕ) (b : Fin l → ℕ)
    (ha : StrictAnti a) (hb : StrictAnti b) : YoungDiagram :=
  YoungDiagram.ofFrobenius (fun i : Fin l ↦ a ⟨m₀ + i.1, by omega⟩) b
    (fun _ _ h ↦ ha (Fin.mk_lt_mk.mpr (by omega))) hb

/-- Definitional expansion of `wrightFrobenius` as `YoungDiagram.ofFrobenius`. -/
theorem wrightFrobenius_def (m₀ l : ℕ) (a : Fin (m₀ + l) → ℕ) (b : Fin l → ℕ)
    (ha : StrictAnti a) (hb : StrictAnti b) :
    wrightFrobenius m₀ l a b ha hb = YoungDiagram.ofFrobenius
      (fun i : Fin l ↦ a ⟨m₀ + i.1, by omega⟩) b
      (fun _ _ h ↦ ha (Fin.mk_lt_mk.mpr (by omega))) hb := by rfl

/-- Top `m₀` row lengths `(a_0 - (m₀ - 1), a_1 - (m₀ - 2), ..., a_{m₀ - 1})`. -/
def wrightTopRows (m₀ l : ℕ) (a : Fin (m₀ + l) → ℕ) (i : Fin m₀) : ℕ :=
  a ⟨i.1, by omega⟩ - (m₀ - 1 - i.1)

/-- Unapplied definitional expansion of `wrightTopRows`. -/
theorem wrightTopRows_def (m₀ l : ℕ) (a : Fin (m₀ + l) → ℕ) :
    wrightTopRows m₀ l a = fun i : Fin m₀ ↦ a ⟨i.1, by omega⟩ - (m₀ - 1 - i.1) := by rfl

/-- Evaluation of `wrightTopRows` at index `i : Fin m₀`. -/
@[simp] theorem wrightTopRows_apply (m₀ l : ℕ) (a : Fin (m₀ + l) → ℕ) (i : Fin m₀) :
    wrightTopRows m₀ l a i = a ⟨i.1, by omega⟩ - (m₀ - 1 - i.1) := by rfl

private theorem wrightTopRows_sub_le {m₀ l : ℕ} {a : Fin (m₀ + l) → ℕ} (ha : StrictAnti a)
    (i : Fin m₀) : m₀ - 1 - i.1 ≤ a ⟨i.1, by omega⟩ := by
  have hi := i.isLt; have hle := ha.add_sub_le_nat
    (i := ⟨i.1, by omega⟩) (j := ⟨m₀ - 1, by omega⟩) (Fin.mk_le_mk.mpr (by omega))
  dsimp at hle; omega

/-- Weak monotonicity of the top `m₀` Wright row lengths `wrightTopRows m₀ l a`. -/
theorem wrightTopRows_anti (m₀ l : ℕ) {a : Fin (m₀ + l) → ℕ} (ha : StrictAnti a) :
    Antitone (wrightTopRows m₀ l a) := by
  intro i j hij; rw [wrightTopRows_apply, wrightTopRows_apply]; have := j.isLt
  have hle := ha.add_sub_le_nat
    (i := ⟨i.1, by omega⟩) (j := ⟨j.1, by omega⟩) (Fin.mk_le_mk.mpr hij)
  have hsub := wrightTopRows_sub_le ha j; dsimp at hle; omega

/-- Every prepended row in `wrightTopRows` is at least as long as row `0` of `wrightFrobenius`. -/
theorem wrightTopRows_fit (m₀ l : ℕ) {a : Fin (m₀ + l) → ℕ} {b : Fin l → ℕ}
    (ha : StrictAnti a) (hb : StrictAnti b) (i : Fin m₀) :
    (wrightFrobenius m₀ l a b ha hb).rowLen 0 ≤ wrightTopRows m₀ l a i := by
  have hi := i.isLt; rcases Nat.eq_zero_or_pos l with rfl | hl
  · have hbot : wrightFrobenius m₀ 0 a b ha hb = ⊥ :=
      YoungDiagram.durfeeLen_eq_zero_iff.mp (YoungDiagram.durfeeLen_ofFrobenius _ _ _ _)
    rw [hbot, YoungDiagram.rowLen_bot]; exact Nat.zero_le _
  · have hr := YoungDiagram.rowLen_ofFrobenius_of_lt
      (fun j : Fin l ↦ a ⟨m₀ + j.1, by omega⟩) b
      (fun _ _ h ↦ ha (Fin.mk_lt_mk.mpr (by omega))) hb ⟨0, hl⟩
    change (wrightFrobenius m₀ l a b ha hb).rowLen 0 = a ⟨m₀ + 0, by omega⟩ + 0 + 1 at hr
    have hlt := ha (show (⟨m₀ - 1, by omega⟩ : Fin (m₀ + l)) < ⟨m₀ + 0, by omega⟩ from
      Fin.mk_lt_mk.mpr (by omega))
    have hle := ha.add_sub_le_nat
      (i := ⟨i.1, by omega⟩) (j := ⟨m₀ - 1, by omega⟩) (Fin.mk_le_mk.mpr (by omega))
    have hsub := wrightTopRows_sub_le ha i; dsimp at hle; rw [hr, wrightTopRows_apply]; omega

/-- Combined Young diagram obtained by prepending `wrightTopRows` above `wrightFrobenius`. -/
def wrightDiagram (m₀ l : ℕ) (a : Fin (m₀ + l) → ℕ) (b : Fin l → ℕ)
    (ha : StrictAnti a) (hb : StrictAnti b) : YoungDiagram :=
  prependTopRows (wrightTopRows m₀ l a) (wrightTopRows_anti m₀ l ha)
    (wrightFrobenius m₀ l a b ha hb) (wrightTopRows_fit m₀ l ha hb)

/-- Definitional expansion of `wrightDiagram` via `prependTopRows`. -/
theorem wrightDiagram_def (m₀ l : ℕ) (a : Fin (m₀ + l) → ℕ) (b : Fin l → ℕ)
    (ha : StrictAnti a) (hb : StrictAnti b) :
    wrightDiagram m₀ l a b ha hb = prependTopRows (wrightTopRows m₀ l a)
      (wrightTopRows_anti m₀ l ha) (wrightFrobenius m₀ l a b ha hb)
      (wrightTopRows_fit m₀ l ha hb) := by rfl

private theorem sum_wrightTopRows_add_choose (m₀ l : ℕ) {a : Fin (m₀ + l) → ℕ}
    (ha : StrictAnti a) :
    (∑ i : Fin m₀, wrightTopRows m₀ l a i) + m₀.choose 2 =
      ∑ i : Fin m₀, a ⟨i.1, by omega⟩ := by
  have hsum : (∑ i : Fin m₀, wrightTopRows m₀ l a i) + ∑ i : Fin m₀, (m₀ - 1 - i.1) =
      ∑ i : Fin m₀, a ⟨i.1, by omega⟩ := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by
      have := wrightTopRows_sub_le ha i; rw [wrightTopRows_apply]; omega
  have hch : ∑ i : Fin m₀, (m₀ - 1 - i.1) = m₀.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ m₀ - 1 - i), Finset.sum_range_reflect (fun i ↦ i) m₀,
      Finset.sum_range_id, ← Nat.choose_two_right]
  omega

/-- Exact cell-count identity for `wrightDiagram`: `γ.card + m₀.choose 2 = ∑ a + ∑ b + l`. -/
theorem card_wrightDiagram_add_choose (m₀ l : ℕ) (a : Fin (m₀ + l) → ℕ) (b : Fin l → ℕ)
    (ha : StrictAnti a) (hb : StrictAnti b) :
    (wrightDiagram m₀ l a b ha hb).card + m₀.choose 2 =
      (∑ i : Fin (m₀ + l), a i) + (∑ j : Fin l, b j) + l := by
  rw [wrightDiagram, card_prependTopRows]
  set μ := wrightFrobenius m₀ l a b ha hb
  have hd : μ.durfeeLen = l := YoungDiagram.durfeeLen_ofFrobenius _ _ _ _
  have hμ : μ.card = l + ∑ j : Fin l, (a ⟨m₀ + j.1, by omega⟩ + b j) := by
    have hc := YoungDiagram.card_eq_durfeeLen_add_sum_frobArm_add_frobLeg μ
    have hsum1 : ∑ i : Fin μ.durfeeLen, (μ.frobArm i + μ.frobLeg i) =
        ∑ i : Fin μ.durfeeLen, (a ⟨m₀ + (i.cast hd).1, by omega⟩ + b (i.cast hd)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        have harm := YoungDiagram.frobArm_ofFrobenius
          (fun r : Fin l ↦ a ⟨m₀ + r.1, by omega⟩) b
          (fun _ _ h ↦ ha (Fin.mk_lt_mk.mpr (by omega))) hb i
        have hleg := YoungDiagram.frobLeg_ofFrobenius
          (fun r : Fin l ↦ a ⟨m₀ + r.1, by omega⟩) b
          (fun _ _ h ↦ ha (Fin.mk_lt_mk.mpr (by omega))) hb i
        change μ.frobArm i = a ⟨m₀ + (i.cast hd).1, _⟩ at harm
        change μ.frobLeg i = b (i.cast hd) at hleg; rw [harm, hleg]
    rw [hc, hsum1,
      Fin.sum_congr' (fun j : Fin l ↦ a ⟨m₀ + j.1, by omega⟩ + b j) hd, hd]
  have htop := sum_wrightTopRows_add_choose m₀ l ha
  have hsplit : ∑ i : Fin (m₀ + l), a i =
      (∑ i : Fin m₀, a ⟨i.1, by omega⟩) + ∑ j : Fin l, a ⟨m₀ + j.1, by omega⟩ := by
    rw [Fin.sum_univ_add]; rfl
  rw [hμ, Finset.sum_add_distrib] at *; omega

/-- Recombines the top `m₀` row lengths and Frobenius arm sequence into `Fin (m₀ + l) → ℕ`. -/
def combineTopArm (m₀ l : ℕ) (f : Fin m₀ → ℕ) (arm : Fin l → ℕ) (k : Fin (m₀ + l)) : ℕ :=
  if hk : k.1 < m₀ then f ⟨k.1, hk⟩ + (m₀ - 1 - k.1) else arm ⟨k.1 - m₀, by omega⟩

/-- Unapplied definitional expansion of `combineTopArm`. -/
theorem combineTopArm_def (m₀ l : ℕ) (f : Fin m₀ → ℕ) (arm : Fin l → ℕ) :
    combineTopArm m₀ l f arm = fun k : Fin (m₀ + l) ↦
      if hk : k.1 < m₀ then f ⟨k.1, hk⟩ + (m₀ - 1 - k.1) else arm ⟨k.1 - m₀, by omega⟩ := by rfl

/-- Evaluation of `combineTopArm` at index `k : Fin (m₀ + l)`. -/
@[simp] theorem combineTopArm_apply (m₀ l : ℕ) (f : Fin m₀ → ℕ) (arm : Fin l → ℕ)
    (k : Fin (m₀ + l)) : combineTopArm m₀ l f arm k =
      if hk : k.1 < m₀ then f ⟨k.1, hk⟩ + (m₀ - 1 - k.1)
      else arm ⟨k.1 - m₀, by omega⟩ := by rfl

/-- Strict antitonicity of `combineTopArm` from `Antitone f` and `μ.rowLen 0 ≤ f i`. -/
theorem strictAnti_combineTopArm {m₀ : ℕ} {f : Fin m₀ → ℕ} (hf : Antitone f)
    {μ : YoungDiagram} (hfit : ∀ i : Fin m₀, μ.rowLen 0 ≤ f i) :
    StrictAnti (combineTopArm m₀ μ.durfeeLen f μ.frobArm) := by
  intro i j hij; rw [combineTopArm_apply, combineTopArm_apply]
  by_cases hi : i.1 < m₀ <;> by_cases hj : j.1 < m₀ <;> simp only [hi, hj, ↓reduceDIte]
  · have hle := hf
      (show (⟨i.1, hi⟩ : Fin m₀) ≤ ⟨j.1, hj⟩ from Fin.mk_le_mk.mpr (le_of_lt hij))
    have : m₀ - 1 - j.1 < m₀ - 1 - i.1 := by omega
    omega
  · have hl : 0 < μ.durfeeLen := by omega
    have harm_le : μ.frobArm ⟨j.1 - m₀, by omega⟩ ≤ μ.frobArm ⟨0, hl⟩ := by
      rcases Nat.eq_zero_or_pos (j.1 - m₀) with h0 | hpos
      · rw [show (⟨j.1 - m₀, _⟩ : Fin μ.durfeeLen) = ⟨0, hl⟩ from Fin.ext h0]
      · exact (μ.strictAnti_frobArm (Fin.mk_lt_mk.mpr hpos)).le
    have h0_eq : μ.frobArm ⟨0, hl⟩ = μ.rowLen 0 - 1 := by rw [YoungDiagram.frobArm_apply]
    have hr0 : 0 < μ.rowLen 0 := YoungDiagram.lt_durfeeLen_iff_lt_rowLen.mp hl
    have := hfit ⟨i.1, hi⟩; omega
  · omega
  · exact μ.strictAnti_frobArm (Fin.mk_lt_mk.mpr (by omega))

private theorem sigma_strictAnti_pair_ext {m₀ l d : ℕ}
    {a : Fin (m₀ + l) → ℕ} {b : Fin l → ℕ} {u : Fin (m₀ + d) → ℕ} {v : Fin d → ℕ}
    (ha : StrictAnti a) (hb : StrictAnti b) (hu : StrictAnti u) (hv : StrictAnti v)
    (hd : d = l) (h1 : ∀ i : Fin (m₀ + d), u i = a ⟨i.1, by omega⟩)
    (h2 : ∀ j : Fin d, v j = b ⟨j.1, by omega⟩) :
    (⟨d, ⟨(u, v), hu, hv⟩⟩ :
      Σ k : ℕ, { p : (Fin (m₀ + k) → ℕ) × (Fin k → ℕ) // StrictAnti p.1 ∧ StrictAnti p.2 }) =
    ⟨l, ⟨(a, b), ha, hb⟩⟩ := by
  subst hd; exact congrArg (Sigma.mk d) (Subtype.ext (Prod.ext (funext h1) (funext h2)))

private theorem wrightDiagramEquiv_left_inv_aux {m₀ : ℕ}
    {s₁ s₂ : { x : (Fin m₀ → ℕ) × YoungDiagram //
      Antitone x.1 ∧ ∀ i : Fin m₀, x.2.rowLen 0 ≤ x.1 i }} (hs : s₁ = s₂) :
    (⟨s₁.1.2.durfeeLen, ⟨(combineTopArm m₀ s₁.1.2.durfeeLen s₁.1.1 s₁.1.2.frobArm,
        s₁.1.2.frobLeg), strictAnti_combineTopArm s₁.2.1 s₁.2.2,
        s₁.1.2.strictAnti_frobLeg⟩⟩ :
      Σ k : ℕ, { p : (Fin (m₀ + k) → ℕ) × (Fin k → ℕ) // StrictAnti p.1 ∧ StrictAnti p.2 }) =
    ⟨s₂.1.2.durfeeLen, ⟨(combineTopArm m₀ s₂.1.2.durfeeLen s₂.1.1 s₂.1.2.frobArm,
        s₂.1.2.frobLeg), strictAnti_combineTopArm s₂.2.1 s₂.2.2,
        s₂.1.2.strictAnti_frobLeg⟩⟩ := by
  subst hs; rfl

/-- For any fixed `m₀ : ℕ`, `wrightDiagram m₀` defines an equivalence onto `YoungDiagram`. -/
def wrightDiagramEquiv (m₀ : ℕ) : (Σ l : ℕ, { p : (Fin (m₀ + l) → ℕ) × (Fin l → ℕ) //
      StrictAnti p.1 ∧ StrictAnti p.2 }) ≃ YoungDiagram where
  toFun x := wrightDiagram m₀ x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2
  invFun γ :=
    let s := (prependSplitEquiv m₀).symm γ
    ⟨s.1.2.durfeeLen, ⟨(combineTopArm m₀ s.1.2.durfeeLen s.1.1 s.1.2.frobArm, s.1.2.frobLeg),
      strictAnti_combineTopArm s.2.1 s.2.2, s.1.2.strictAnti_frobLeg⟩⟩
  left_inv x := by
    rcases x with ⟨l, ⟨⟨a, b⟩, ha, hb⟩⟩; dsimp only at ha hb ⊢
    set μ := wrightFrobenius m₀ l a b ha hb
    have hs : (prependSplitEquiv m₀).symm (wrightDiagram m₀ l a b ha hb) =
        ⟨(wrightTopRows m₀ l a, μ), wrightTopRows_anti m₀ l ha,
          wrightTopRows_fit m₀ l ha hb⟩ := by
      simpa [wrightDiagram, prependSplitEquiv_apply] using
        (prependSplitEquiv m₀).symm_apply_apply
          ⟨(wrightTopRows m₀ l a, μ), wrightTopRows_anti m₀ l ha, wrightTopRows_fit m₀ l ha hb⟩
    rw [wrightDiagramEquiv_left_inv_aux hs]
    have hd : μ.durfeeLen = l := YoungDiagram.durfeeLen_ofFrobenius _ _ _ _
    refine sigma_strictAnti_pair_ext ha hb
      (strictAnti_combineTopArm (wrightTopRows_anti m₀ l ha) (wrightTopRows_fit m₀ l ha hb))
      μ.strictAnti_frobLeg hd (fun i ↦ ?_) (fun j ↦ ?_)
    · rw [combineTopArm_apply]; split_ifs with hi
      · rw [wrightTopRows_apply]; have hsub := wrightTopRows_sub_le ha ⟨i.1, hi⟩
        change m₀ - 1 - i.1 ≤ a ⟨i.1, by omega⟩ at hsub
        change a ⟨i.1, by omega⟩ - (m₀ - 1 - i.1) + (m₀ - 1 - i.1) =
          a ⟨i.1, by omega⟩; omega
      · have him : i.1 - m₀ < μ.durfeeLen := by
          have := i.isLt; dsimp only [μ] at *; omega
        have harm := YoungDiagram.frobArm_ofFrobenius
          (fun r : Fin l ↦ a ⟨m₀ + r.1, by omega⟩) b
          (fun _ _ h ↦ ha (Fin.mk_lt_mk.mpr (by omega))) hb
          (⟨i.1 - m₀, him⟩ : Fin μ.durfeeLen)
        change μ.frobArm ⟨i.1 - m₀, him⟩ = a ⟨m₀ + (i.1 - m₀), by omega⟩ at harm
        rw [harm]; congr 1; exact Fin.ext (by dsimp only; omega)
    · have hleg := YoungDiagram.frobLeg_ofFrobenius
        (fun r : Fin l ↦ a ⟨m₀ + r.1, by omega⟩) b
        (fun _ _ h ↦ ha (Fin.mk_lt_mk.mpr (by omega))) hb j
      change μ.frobLeg j = b ⟨j.1, _⟩ at hleg; exact hleg
  right_inv γ := by
    dsimp only; set s := (prependSplitEquiv m₀).symm γ; set μ := s.1.2
    have hμ_eq : wrightFrobenius m₀ μ.durfeeLen
        (combineTopArm m₀ μ.durfeeLen s.1.1 μ.frobArm) μ.frobLeg
        (strictAnti_combineTopArm s.2.1 s.2.2) μ.strictAnti_frobLeg = μ := by
      have h1 : (fun i : Fin μ.durfeeLen ↦
          combineTopArm m₀ μ.durfeeLen s.1.1 μ.frobArm ⟨m₀ + i.1, by omega⟩) = μ.frobArm :=
        funext fun i ↦ by
          rw [combineTopArm_apply, dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right m₀ i.1))]
          exact congrArg μ.frobArm (Fin.ext (Nat.add_sub_cancel_left m₀ i.1))
      rw [wrightFrobenius]; simp_rw [h1]; exact μ.ofFrobenius_frobArm_frobLeg
    have hf_eq :
        wrightTopRows m₀ μ.durfeeLen (combineTopArm m₀ μ.durfeeLen s.1.1 μ.frobArm) =
          s.1.1 := funext fun i ↦ by
      rw [wrightTopRows_apply, combineTopArm_apply, dite_eq_left i.isLt]
      exact Nat.add_sub_cancel _ _
    refine YoungDiagram.rowLen_injective (funext fun k ↦ ?_)
    have hback := congrArg (fun ν : YoungDiagram ↦ ν.rowLen k)
      ((prependSplitEquiv m₀).apply_symm_apply γ)
    rw [wrightDiagram, rowLen_prependTopRows, hμ_eq, hf_eq, ← hback,
      prependSplitEquiv_apply, rowLen_prependTopRows]

/-- Forward evaluation of `wrightDiagramEquiv m₀`. -/
@[simp] theorem wrightDiagramEquiv_apply (m₀ : ℕ)
    (x : Σ l : ℕ, { p : (Fin (m₀ + l) → ℕ) × (Fin l → ℕ) //
      StrictAnti p.1 ∧ StrictAnti p.2 }) :
    wrightDiagramEquiv m₀ x = wrightDiagram m₀ x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2 := by rfl

private theorem sigma_int_nat_pair_ext {m₁ m₂ : ℤ} {l₁ l₂ : ℕ}
    {u₁ : Fin (m₁.natAbs + l₁) → ℕ} {v₁ : Fin l₁ → ℕ}
    {u₂ : Fin (m₂.natAbs + l₂) → ℕ} {v₂ : Fin l₂ → ℕ}
    (hu₁ : StrictAnti u₁) (hv₁ : StrictAnti v₁) (hu₂ : StrictAnti u₂) (hv₂ : StrictAnti v₂)
    (hm : m₁ = m₂) (hl : l₁ = l₂)
    (h1 : ∀ i : Fin (m₁.natAbs + l₁),
      u₁ i = u₂ ⟨i.1, by subst hm; subst hl; exact i.isLt⟩)
    (h2 : ∀ j : Fin l₁, v₁ j = v₂ ⟨j.1, hl ▸ j.isLt⟩) :
    (⟨m₁, ⟨l₁, ⟨(u₁, v₁), hu₁, hv₁⟩⟩⟩ :
      Σ m : ℤ, Σ l : ℕ,
        { p : (Fin (m.natAbs + l) → ℕ) × (Fin l → ℕ) // StrictAnti p.1 ∧ StrictAnti p.2 }) =
    ⟨m₂, ⟨l₂, ⟨(u₂, v₂), hu₂, hv₂⟩⟩⟩ := by
  subst hm; subst hl
  exact congrArg (Sigma.mk m₁) (congrArg (Sigma.mk l₁)
    (Subtype.ext (Prod.ext (funext h1) (funext h2))))

/-- Reorders a pair of strictly antitone sequences `(l₁, a)` and `(l₂, b)` by `m = l₁ - l₂`. -/
def signedStrictAntiSplitEquiv :
    (Σ l₁ : ℕ, { a : Fin l₁ → ℕ // StrictAnti a }) ×
      (Σ l₂ : ℕ, { b : Fin l₂ → ℕ // StrictAnti b }) ≃ Σ m : ℤ, Σ l : ℕ,
      { p : (Fin (m.natAbs + l) → ℕ) × (Fin l → ℕ) // StrictAnti p.1 ∧ StrictAnti p.2 } where
  toFun
    | (⟨l₁, ⟨a, ha⟩⟩, ⟨l₂, ⟨b, hb⟩⟩) =>
      let m : ℤ := (l₁ : ℤ) - (l₂ : ℤ)
      if h : l₂ ≤ l₁ then
        ⟨m, ⟨l₂, ⟨(fun i ↦ a ⟨i.1, by omega⟩, b),
          fun _ _ hij ↦ ha (Fin.mk_lt_mk.mpr hij), hb⟩⟩⟩
      else
        ⟨m, ⟨l₁, ⟨(fun i ↦ b ⟨i.1, by omega⟩, a),
          fun _ _ hij ↦ hb (Fin.mk_lt_mk.mpr hij), ha⟩⟩⟩
  invFun
    | ⟨m, ⟨l, ⟨(u, v), hu, hv⟩⟩⟩ =>
      if hm : 0 ≤ m then (⟨m.natAbs + l, ⟨u, hu⟩⟩, ⟨l, ⟨v, hv⟩⟩)
      else (⟨l, ⟨v, hv⟩⟩, ⟨m.natAbs + l, ⟨u, hu⟩⟩)
  left_inv := fun (⟨l₁, ⟨a, ha⟩⟩, ⟨l₂, ⟨b, hb⟩⟩) ↦ by
    dsimp only; by_cases h : l₂ ≤ l₁
    · rw [dite_eq_left h]; dsimp only; rw [dite_eq_left (by omega)]
      refine Prod.ext (sigma_fin_subtype_ext ?_ fun _ ↦ rfl) rfl; dsimp only; omega
    · rw [dite_eq_right h]; dsimp only; rw [dite_eq_right (by omega)]
      refine Prod.ext rfl (sigma_fin_subtype_ext ?_ fun _ ↦ rfl); dsimp only; omega
  right_inv := fun ⟨m, ⟨l, ⟨(u, v), hu, hv⟩⟩⟩ ↦ by
    dsimp only at hu hv ⊢; by_cases hm : 0 ≤ m
    · rw [dite_eq_left hm]; dsimp only; rw [dite_eq_left (Nat.le_add_left l m.natAbs)]
      exact sigma_int_nat_pair_ext (fun _ _ hij ↦ hu (Fin.mk_lt_mk.mpr hij)) hv hu hv
        (by omega) rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
    · rw [dite_eq_right hm]; dsimp only; rw [dite_eq_right (by omega)]
      exact sigma_int_nat_pair_ext (fun _ _ hij ↦ hu (Fin.mk_lt_mk.mpr hij)) hv hu hv
        (by omega) rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Unified Wright core bijection between pairs of strictly antitone tuples `(l₁, a)` and
`(l₂, b)` and pairs `(m, γ) : ℤ × YoungDiagram`, combining `wrightDiagramEquiv m.natAbs`
with diagram transposition when `m < 0`. -/
def coreWrightEquiv :
    (Σ l₁ : ℕ, { a : Fin l₁ → ℕ // StrictAnti a }) ×
      (Σ l₂ : ℕ, { b : Fin l₂ → ℕ // StrictAnti b }) ≃ ℤ × YoungDiagram :=
  (signedStrictAntiSplitEquiv.trans
    (Equiv.sigmaCongrRight fun m ↦ wrightDiagramEquiv m.natAbs)).trans
    ⟨fun ⟨m, γ⟩ ↦ (m, if 0 ≤ m then γ else γ.transpose),
     fun (m, γ) ↦ ⟨m, if 0 ≤ m then γ else γ.transpose⟩,
     fun ⟨m, γ⟩ ↦ by dsimp; split_ifs <;> simp,
     fun (m, γ) ↦ by dsimp; split_ifs <;> simp⟩

/-- Explicit formula for `coreWrightEquiv` when `l₂ ≤ l₁`. -/
theorem coreWrightEquiv_of_le {l₁ l₂ : ℕ} (h : l₂ ≤ l₁)
    (a : Fin l₁ → ℕ) (ha : StrictAnti a) (b : Fin l₂ → ℕ) (hb : StrictAnti b) :
    coreWrightEquiv (⟨l₁, ⟨a, ha⟩⟩, ⟨l₂, ⟨b, hb⟩⟩) =
      ((l₁ : ℤ) - (l₂ : ℤ),
        wrightDiagram ((l₁ : ℤ) - (l₂ : ℤ)).natAbs l₂ (fun i ↦ a ⟨i.1, by omega⟩) b
          (fun _ _ hij ↦ ha (Fin.mk_lt_mk.mpr hij)) hb) := by
  dsimp [coreWrightEquiv, signedStrictAntiSplitEquiv]
  rw [dite_eq_left h, Equiv.sigmaCongrRight_apply, wrightDiagramEquiv_apply]
  exact Prod.ext rfl (ite_eq_left (by omega : 0 ≤ (l₁ : ℤ) - (l₂ : ℤ)))

/-- Explicit formula for `coreWrightEquiv` when `l₁ < l₂` (transposed diagram). -/
theorem coreWrightEquiv_of_lt {l₁ l₂ : ℕ} (h : l₁ < l₂)
    (a : Fin l₁ → ℕ) (ha : StrictAnti a) (b : Fin l₂ → ℕ) (hb : StrictAnti b) :
    coreWrightEquiv (⟨l₁, ⟨a, ha⟩⟩, ⟨l₂, ⟨b, hb⟩⟩) =
      ((l₁ : ℤ) - (l₂ : ℤ),
        (wrightDiagram ((l₁ : ℤ) - (l₂ : ℤ)).natAbs l₁ (fun i ↦ b ⟨i.1, by omega⟩) a
          (fun _ _ hij ↦ hb (Fin.mk_lt_mk.mpr hij)) ha).transpose) := by
  dsimp [coreWrightEquiv, signedStrictAntiSplitEquiv]
  rw [dite_eq_right (Nat.not_le.mpr h), Equiv.sigmaCongrRight_apply, wrightDiagramEquiv_apply]
  exact Prod.ext rfl (ite_eq_right (by omega : ¬ 0 ≤ (l₁ : ℤ) - (l₂ : ℤ)))

/-- The integer component of `coreWrightEquiv` equals the length difference `l₁ - l₂`. -/
theorem coreWrightEquiv_fst (x : (Σ l₁ : ℕ, { a : Fin l₁ → ℕ // StrictAnti a }) ×
      (Σ l₂ : ℕ, { b : Fin l₂ → ℕ // StrictAnti b })) :
    (coreWrightEquiv x).1 = (x.1.1 : ℤ) - (x.2.1 : ℤ) := by
  rcases x with ⟨⟨l₁, ⟨a, ha⟩⟩, ⟨l₂, ⟨b, hb⟩⟩⟩
  by_cases h : l₂ ≤ l₁
  · rw [coreWrightEquiv_of_le h]
  · rw [coreWrightEquiv_of_lt (Nat.lt_of_not_le h)]

/-- Triangular integer weight `m * (m + 1) / 2` expressed via `Nat.choose`. -/
def intTriangular (m : ℤ) : ℕ :=
  if 0 ≤ m then (m.natAbs + 1).choose 2 else m.natAbs.choose 2

/-- Definitional expansion of `intTriangular`. -/
theorem intTriangular_def (m : ℤ) :
    intTriangular m = if 0 ≤ m then (m.natAbs + 1).choose 2 else m.natAbs.choose 2 := by rfl

/-- Identity `2 * intTriangular m = m * (m + 1)` over `ℤ`. -/
theorem two_mul_intTriangular (m : ℤ) : 2 * (intTriangular m : ℤ) = m * (m + 1) := by
  rw [intTriangular_def]; split_ifs with hm
  · have h2 := Nat.choose_two_right (m.natAbs + 1); rw [Nat.add_sub_cancel] at h2
    have hmul : 2 * (m.natAbs + 1).choose 2 = (m.natAbs + 1) * m.natAbs := by
      rcases (Nat.even_mul_pred_self (m.natAbs + 1)).two_dvd with ⟨k, hk⟩
      rw [Nat.add_sub_cancel] at hk; rw [h2, hk]; omega
    zify at hmul; rw [abs_of_nonneg hm] at hmul; linarith
  · have h2 := Nat.choose_two_right m.natAbs
    have hmul : 2 * m.natAbs.choose 2 = m.natAbs * (m.natAbs - 1) := by
      rcases (Nat.even_mul_pred_self m.natAbs).two_dvd with ⟨k, hk⟩; rw [h2, hk]; omega
    zify [show 1 ≤ m.natAbs by omega] at hmul; rw [abs_of_neg (not_le.mp hm)] at hmul; linarith

/-- Core weight identity for `coreWrightEquiv`: `γ.card + intTriangular m = ∑ a + ∑ b + l₁`. -/
theorem coreWrightEquiv_weight (x : (Σ l₁ : ℕ, { a : Fin l₁ → ℕ // StrictAnti a }) ×
      (Σ l₂ : ℕ, { b : Fin l₂ → ℕ // StrictAnti b })) :
    ((coreWrightEquiv x).2.card : ℤ) + (intTriangular (coreWrightEquiv x).1 : ℤ) =
      (∑ i : Fin x.1.1, (x.1.2.1 i : ℤ)) + (∑ j : Fin x.2.1, (x.2.2.1 j : ℤ)) + (x.1.1 : ℤ) := by
  rcases x with ⟨⟨l₁, ⟨a, ha⟩⟩, ⟨l₂, ⟨b, hb⟩⟩⟩
  set m : ℤ := (l₁ : ℤ) - (l₂ : ℤ); rw [coreWrightEquiv_fst]; dsimp only
  by_cases h : l₂ ≤ l₁
  · have hm0 : 0 ≤ m := by omega
    have hcard : (coreWrightEquiv (⟨l₁, ⟨a, ha⟩⟩, ⟨l₂, ⟨b, hb⟩⟩)).2.card =
        (wrightDiagram m.natAbs l₂ (fun i ↦ a ⟨i.1, by omega⟩) b
          (fun _ _ hij ↦ ha (Fin.mk_lt_mk.mpr hij)) hb).card := by rw [coreWrightEquiv_of_le h]
    have hwd := card_wrightDiagram_add_choose m.natAbs l₂ (fun i ↦ a ⟨i.1, by omega⟩) b
      (fun _ _ hij ↦ ha (Fin.mk_lt_mk.mpr hij)) hb
    have hsum_a : ∑ i : Fin (m.natAbs + l₂), a ⟨i.1, by omega⟩ = ∑ i : Fin l₁, a i :=
      Fin.sum_congr' a (by omega)
    rw [hsum_a] at hwd
    have hch : (m.natAbs + 1).choose 2 = m.natAbs + m.natAbs.choose 2 := by
      simpa using Nat.choose_succ_succ m.natAbs 1
    have htri : intTriangular m = m.natAbs.choose 2 + m.natAbs := by
      rw [intTriangular_def, ite_eq_left hm0, hch]; omega
    have hwd_z : ((wrightDiagram m.natAbs l₂ (fun i ↦ a ⟨i.1, by omega⟩) b
          (fun _ _ hij ↦ ha (Fin.mk_lt_mk.mpr hij)) hb).card : ℤ) + (m.natAbs.choose 2 : ℤ) =
        (∑ i : Fin l₁, (a i : ℤ)) + (∑ j : Fin l₂, (b j : ℤ)) + (l₂ : ℤ) := by
      simp only [← Nat.cast_sum, ← Nat.cast_add, hwd]
    zify at htri; rw [abs_of_nonneg hm0] at htri; rw [hcard, htri]; omega
  · have hlt : l₁ < l₂ := Nat.lt_of_not_le h; have hm0 : ¬ 0 ≤ m := by omega
    have hcard : (coreWrightEquiv (⟨l₁, ⟨a, ha⟩⟩, ⟨l₂, ⟨b, hb⟩⟩)).2.card =
        (wrightDiagram m.natAbs l₁ (fun i ↦ b ⟨i.1, by omega⟩) a
          (fun _ _ hij ↦ hb (Fin.mk_lt_mk.mpr hij)) ha).card := by
      rw [coreWrightEquiv_of_lt hlt, YoungDiagram.card_transpose]
    have hwd := card_wrightDiagram_add_choose m.natAbs l₁ (fun i ↦ b ⟨i.1, by omega⟩) a
      (fun _ _ hij ↦ hb (Fin.mk_lt_mk.mpr hij)) ha
    have hsum_b : ∑ i : Fin (m.natAbs + l₁), b ⟨i.1, by omega⟩ = ∑ i : Fin l₂, b i :=
      Fin.sum_congr' b (by omega)
    rw [hsum_b] at hwd
    have htri : intTriangular m = m.natAbs.choose 2 := by
      rw [intTriangular_def, ite_eq_right hm0]
    have hwd_z : ((wrightDiagram m.natAbs l₁ (fun i ↦ b ⟨i.1, by omega⟩) a
          (fun _ _ hij ↦ hb (Fin.mk_lt_mk.mpr hij)) ha).card : ℤ) + (m.natAbs.choose 2 : ℤ) =
        (∑ i : Fin l₂, (b i : ℤ)) + (∑ j : Fin l₁, (a j : ℤ)) + (l₁ : ℤ) := by
      simp only [← Nat.cast_sum, ← Nat.cast_add, hwd]
    zify at htri; rw [hcard, htri]; omega

end Papers.arxiv_2103_02135
