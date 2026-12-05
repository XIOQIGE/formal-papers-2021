module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koshiro Yamaguchi, Hiromi Yasuda, Kosei
   Tsujikawa, Takahiro Kunimine, and Jinkyu Yang, "Graph-theoretic estimation of reconfigurability
   in origami-based metamaterials", arXiv:2107.05139 (v1), https://arxiv.org/abs/2107.05139.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2107_05139.TessellationGraph

/-!
# Three-State Reconfigurability Counts, Table 1 Verification, and Heterogeneity

This module formalizes the three-state reconfigurability theory, exact Table 1 enumerations, and
highly heterogeneous `4 × 4` tessellation witnesses for Tachi–Miura Polyhedron (TMP) origami
metamaterials from Sections 3.1–3.2, Figure 6b, Figure 8, and Table 1 of `arXiv:2107.05139v1`.

## Main declarations

* `Papers.arxiv_2107_05139.threeStateValidConfigs`,
  `Papers.arxiv_2107_05139.card_threeStateValidConfigs_eq`,
  `Papers.arxiv_2107_05139.card_threeStateValidConfigs_lt_card_validConfigs`: Three-state valid
  configurations omitting an arbitrary phase `s₀`, Klein four-group invariance across all four
  three-state restrictions, and strict growth from three states to four states.
* `Papers.arxiv_2107_05139.card_threeStateValidConfigs_x_two`,
  `Papers.arxiv_2107_05139.card_threeStateValidConfigs_two_y`: Exact closed forms
  `2 ^ (X + 1) + 5` on `X × 2` and `Nat.fib (2 * Y + 3)` on `2 × Y` tessellations.
* `Papers.arxiv_2107_05139.threeStateCountDP`,
  `Papers.arxiv_2107_05139.card_threeStateValidConfigs_eq_dp`,
  `Papers.arxiv_2107_05139.roundedIncreasePct`, and `table1_*` / errata theorems:
  Computable DP characterization and verification of all 14 rows of Table 1 (`2 × 2` through
  `7 × 7`), including the `5 × 5` four-state (`16384 ≠ 16383`) and `2 × 3` three-state
  (`34 ≠ 32`, `276%` vs `300%`) discrepancies.
* `Papers.arxiv_2107_05139.phaseCount`,
  `Papers.arxiv_2107_05139.IsFullyHeterogeneous`,
  `Papers.arxiv_2107_05139.anomalous4x4A`–`anomalous4x4D`,
  `Papers.arxiv_2107_05139.anomalous4x4A_tmp_groups_separated`: Phase multiplicity, full
  heterogeneity, explicit Figure 8(a)–(d) `4 × 4` witnesses, and separation of the two three-cell
  `.tmp` groups in Figure 8(a).

## Source correspondence

* `main.tex`, Sections 3.1 ("Estimation and growth of
  reconfigurability") and 3.2 ("Highly heterogeneous configurations"), Figures 6b and 8a–d
  (``, ``), and Table 1
  (``) in `arXiv:2107.05139v1`.

## Formalization Notes

* In `main.tex` Table 1 (``), the `5`-by-`5` four-state entry lists
  `16383` instead of `2 ^ 14 = 16384` (`card_validConfigs_five_five_ne_16383`), and the `2`-by-`3`
  three-state entry lists `32` (`300%` increase) instead of `Nat.fib 9 = 34` (`276%` rounded
  increase, `card_threeStateValidConfigs_two_three_ne_32`).
-/

public section

namespace Papers.arxiv_2107_05139

open scoped Finset

/-! ### 1. Three-state valid configurations, Klein-four invariance, and strict growth -/

/-- Valid `X × Y` tessellation configurations that omit unit-cell phase `s₀`. -/
noncomputable def threeStateValidConfigs (P : TMPParams) (s₀ : CellPhase) (X Y : ℕ) :
    Finset (TessConfig X Y) :=
  (validConfigs P X Y).filter fun cfg ↦ ∀ x y, cfg x y ≠ s₀

/-- Definitional expansion of `threeStateValidConfigs`. -/
theorem threeStateValidConfigs_def (P : TMPParams) (s₀ : CellPhase) (X Y : ℕ) :
    threeStateValidConfigs P s₀ X Y =
      (validConfigs P X Y).filter fun cfg ↦ ∀ x y, cfg x y ≠ s₀ := by
  unfold threeStateValidConfigs
  rfl

/-- Membership characterization for `threeStateValidConfigs`. -/
@[simp]
theorem mem_threeStateValidConfigs_iff (P : TMPParams) (s₀ : CellPhase) {X Y : ℕ}
    (cfg : TessConfig X Y) :
    cfg ∈ threeStateValidConfigs P s₀ X Y ↔
      IsFaceBoundaryValid P cfg ∧ ∀ x y, cfg x y ≠ s₀ := by
  simp [threeStateValidConfigs_def]

/-- Klein-four invariance: all four choices of omitted unit-cell phase `s₀` yield the exact same
number of three-state valid configurations on any `X × Y` tessellation. -/
theorem card_threeStateValidConfigs_eq (P : TMPParams) (s₁ s₂ : CellPhase) (X Y : ℕ) :
    #(threeStateValidConfigs P s₁ X Y) = #(threeStateValidConfigs P s₂ X Y) := by
  let fb := bne s₁.blueOpen s₂.blueOpen
  let fg := bne s₁.greenOpen s₂.greenOpen
  have hflip_s₁ : CellPhase.flipCreases fb fg s₁ = s₂ := CellPhase.flipCreases_bne s₁ s₂
  have hflip_s₂ : CellPhase.flipCreases fb fg s₂ = s₁ := by
    rw [← hflip_s₁, CellPhase.flipCreases_involutive]
  refine Finset.card_bij (fun cfg _ ↦ flipTessConfig fb fg cfg) ?_ ?_ ?_
  · intro cfg hcfg
    rw [mem_threeStateValidConfigs_iff] at hcfg ⊢
    refine ⟨(isFaceBoundaryValid_flipTessConfig_iff P fb fg cfg).mpr hcfg.1, fun x y h ↦ ?_⟩
    apply hcfg.2 x y
    have h' := congrArg (CellPhase.flipCreases fb fg) h
    simpa [flipTessConfig_apply, hflip_s₂] using h'
  · intro c₁ _ c₂ _ h
    have h' := congrArg (flipTessConfig fb fg) h
    simpa [flipTessConfig_involutive] using h'
  · intro cfg hcfg
    refine ⟨flipTessConfig fb fg cfg, ?_, flipTessConfig_involutive fb fg cfg⟩
    rw [mem_threeStateValidConfigs_iff] at hcfg ⊢
    refine ⟨(isFaceBoundaryValid_flipTessConfig_iff P fb fg cfg).mpr hcfg.1, fun x y h ↦ ?_⟩
    apply hcfg.2 x y
    have h' := congrArg (CellPhase.flipCreases fb fg) h
    simpa [flipTessConfig_apply, hflip_s₁] using h'

/-- Strict growth from 3 states to 4 states: on any non-empty `X × Y` tessellation, allowing all
four unit-cell phases strictly increases the number of valid configurations. -/
theorem card_threeStateValidConfigs_lt_card_validConfigs (P : TMPParams) (s₀ : CellPhase)
    {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) :
    #(threeStateValidConfigs P s₀ X Y) < #(validConfigs P X Y) := by
  refine Finset.card_lt_card ?_
  rw [threeStateValidConfigs_def, Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  refine ⟨fun _ _ ↦ s₀, ?_, ?_⟩
  · rw [mem_validConfigs_iff, isFaceBoundaryValid_iff_isCreaseConsistent]
    exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  · simp only [Finset.mem_filter, mem_validConfigs_iff, not_and, not_forall, not_not]
    intro _
    exact ⟨⟨0, hX⟩, ⟨0, hY⟩, trivial⟩

/-! ### 2. Computable DP formula and equivalence with `threeStateValidConfigs` -/

private def dpSumBoolVecs : (n : ℕ) → ((Fin n → Bool) → ℕ) → ℕ
  | 0, f => f Fin.elim0
  | n + 1, f =>
      dpSumBoolVecs n (fun g ↦ f (Fin.cons false g)) +
      dpSumBoolVecs n (fun g ↦ f (Fin.cons true g))

private lemma dpSumBoolVecs_eq_sum (n : ℕ) (f : (Fin n → Bool) → ℕ) :
    dpSumBoolVecs n f = ∑ g : Fin n → Bool, f g := by
  induction n with
  | zero =>
    have huniq : ∀ g : Fin 0 → Bool, g = Fin.elim0 := fun g ↦ funext fun i ↦ i.elim0
    rw [dpSumBoolVecs, Fintype.sum_unique]
    exact congrArg f (huniq _).symm
  | succ n ih =>
    rw [dpSumBoolVecs, ih, ih,
      ← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) ↦ Bool)
        (fun p : Bool × (Fin n → Bool) ↦ f (Fin.cons p.1 p.2)) f (fun _ ↦ rfl),
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

private def dpAnyCovered (X : ℕ) : (n : ℕ) → (Fin n → Bool) → ℕ → Bool
  | 0, _, _ => false
  | n + 1, g, d =>
      ((!g 0) && decide (d < X)) ||
        (decide (0 < d) && dpAnyCovered X n (fun y ↦ g y.succ) (d - 1))

private lemma dpAnyCovered_eq_true_iff (X : ℕ) :
    ∀ (n : ℕ) (g : Fin n → Bool) (d : ℕ),
      dpAnyCovered X n g d = true ↔
        ∃ y : Fin n, g y = false ∧ (y : ℕ) ≤ d ∧ d < (y : ℕ) + X := by
  intro n
  induction n with
  | zero =>
    intro g d
    simp [dpAnyCovered]
  | succ n ih =>
    intro g d
    rw [dpAnyCovered, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq, decide_eq_true_eq, ih]
    rw [Fin.exists_fin_succ]
    constructor
    · rintro (⟨hg0, hdX⟩ | ⟨hd0, y, hgy, hy1, hy2⟩)
      · exact Or.inl ⟨hg0, Nat.zero_le d, by simpa using hdX⟩
      · exact Or.inr ⟨y, hgy, by simp; omega, by simp; omega⟩
    · rintro (⟨hg0, _, hdX⟩ | ⟨y, hgy, hy1, hy2⟩)
      · exact Or.inl ⟨hg0, by simpa using hdX⟩
      · simp only [Fin.val_succ] at hy1 hy2
        exact Or.inr ⟨by omega, y, hgy, by omega, by omega⟩

private def dpFreeCountAux (X : ℕ) {Y : ℕ} (g : Fin Y → Bool) : ℕ → ℕ
  | 0 => 0
  | d + 1 => dpFreeCountAux X g d + if dpAnyCovered X Y g d then 0 else 1

private lemma dpFreeCountAux_eq_card (X Y : ℕ) (g : Fin Y → Bool) (D : ℕ) :
    dpFreeCountAux X g D =
      #(Finset.univ.filter fun d : Fin D ↦ dpAnyCovered X Y g (d : ℕ) = false) := by
  induction D with
  | zero =>
    simp [dpFreeCountAux]
  | succ D ih =>
    rw [dpFreeCountAux, ih, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    congr 1
    by_cases h : dpAnyCovered X Y g D <;> simp [h]

private def dpFreeCount (X Y : ℕ) (g : Fin Y → Bool) : ℕ :=
  dpFreeCountAux X g (X + Y - 1)

/-- Computable dynamic programming count of three-state valid configurations on an `X × Y`
tessellation: sums `2 ^ freeCount` over all `2 ^ Y` row green-openness vectors `g : Fin Y → Bool`,
where `freeCount` counts anti-diagonals `d : Fin (X + Y - 1)` not covered by any interval
`[y, y + X - 1]` with `g y = false`. -/
def threeStateCountDP (X Y : ℕ) : ℕ :=
  dpSumBoolVecs Y fun g ↦ 2 ^ dpFreeCount X Y g

/-- Closed Finset-sum characterization of `threeStateCountDP` for `0 < X`. -/
theorem threeStateCountDP_eq_sum {X : ℕ} (hX : 0 < X) (Y : ℕ) :
    threeStateCountDP X Y =
      ∑ g : Fin Y → Bool,
        2 ^ #(Finset.univ.filter fun d : Fin (X + Y - 1) ↦
          ∀ y : Fin Y, g y = false → ¬((y : ℕ) ≤ (d : ℕ) ∧ (d : ℕ) ≤ (y : ℕ) + X - 1)) := by
  rw [threeStateCountDP, dpSumBoolVecs_eq_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [dpFreeCount, dpFreeCountAux_eq_card]
  congr 2
  ext d
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← Bool.not_eq_true, dpAnyCovered_eq_true_iff]
  push Not
  refine forall₂_congr fun y _ ↦ ?_
  omega

private lemma card_validConfigs_eq_pow (P : TMPParams) {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) :
    #(validConfigs P X Y) = 2 ^ (X + 2 * Y - 1) := by
  rw [validConfigs_eq_consistentConfigs, ← Fintype.card_coe]
  let e1 : {cfg : TessConfig X Y // cfg ∈ consistentConfigs X Y} ≃
      {cfg : TessConfig X Y // IsCreaseConsistent cfg} :=
    Equiv.subtypeEquivRight mem_consistentConfigs_iff
  rw [Fintype.card_congr (e1.trans (creaseConsistentEquivBits hX hY)),
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_fin, ← pow_add]
  congr 1
  omega

/-- Equivalence between `threeStateValidConfigs P s₀ X Y` and `threeStateCountDP X Y` for
positive dimensions `0 < X` and `0 < Y`. -/
theorem card_threeStateValidConfigs_eq_dp (P : TMPParams) (s₀ : CellPhase) {X Y : ℕ}
    (hX : 0 < X) (hY : 0 < Y) :
    #(threeStateValidConfigs P s₀ X Y) = threeStateCountDP X Y := by
  rw [card_threeStateValidConfigs_eq P s₀ .defect X Y, ← Fintype.card_coe]
  let e1 : {cfg : TessConfig X Y // cfg ∈ threeStateValidConfigs P .defect X Y} ≃
      {cfg : TessConfig X Y // IsFaceBoundaryValid P cfg ∧ ∀ x y, cfg x y ≠ .defect} :=
    Equiv.subtypeEquivRight (mem_threeStateValidConfigs_iff P .defect)
  let e2 : {cfg : TessConfig X Y // IsFaceBoundaryValid P cfg ∧ ∀ x y, cfg x y ≠ .defect} ≃
      {c : {cfg : TessConfig X Y // IsFaceBoundaryValid P cfg} // ∀ x y, c.1 x y ≠ .defect} :=
    ⟨fun ⟨c, h1, h2⟩ ↦ ⟨⟨c, h1⟩, h2⟩, fun ⟨⟨c, h1⟩, h2⟩ ↦ ⟨c, h1, h2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e3 : {c : {cfg : TessConfig X Y // IsFaceBoundaryValid P cfg} // ∀ x y, c.1 x y ≠ .defect} ≃
      {p : (Fin Y → Bool) × (Fin (X + Y - 1) → Bool) //
        ∀ d : Fin (X + Y - 1), dpAnyCovered X Y p.1 (d : ℕ) = true → p.2 d = true} :=
    Equiv.subtypeEquiv (validConfigsEquivBits P hX hY) fun c ↦ by
      have hcons : IsCreaseConsistent c.1 :=
        (isFaceBoundaryValid_iff_isCreaseConsistent P c.1).mp c.2
      have hsub : ∀ x y,
          c.1 x y ≠ .defect ↔
            ((validConfigsEquivBits P hX hY c).1 y = false →
              (validConfigsEquivBits P hX hY c).2 (antiDiagIdx x y) = true) := by
        intro x y
        rw [validConfigsEquivBits_apply_fst, validConfigsEquivBits_apply_snd_antiDiagIdx,
          hcons.1 ⟨0, hX⟩ x y]
        cases c.1 x y <;> simp
      simp_rw [hsub, dpAnyCovered_eq_true_iff]
      constructor
      · intro h d ⟨y, hgy, hy1, hy2⟩
        let x : Fin X := ⟨(d : ℕ) - (y : ℕ), by omega⟩
        have hidx : antiDiagIdx x y = d := Fin.ext (by simp [x]; omega)
        simpa [hidx] using h x y hgy
      · intro h x y hgy
        exact h (antiDiagIdx x y) ⟨y, hgy, by simp, by have := x.isLt; simp; omega⟩
  let e4 : {p : (Fin Y → Bool) × (Fin (X + Y - 1) → Bool) //
      ∀ d : Fin (X + Y - 1), dpAnyCovered X Y p.1 (d : ℕ) = true → p.2 d = true} ≃
      Σ g : Fin Y → Bool,
        {b : Fin (X + Y - 1) → Bool //
          ∀ d : Fin (X + Y - 1), dpAnyCovered X Y g (d : ℕ) = true → b d = true} :=
    Equiv.subtypeProdEquivSigmaSubtype
      (fun (g : Fin Y → Bool) (b : Fin (X + Y - 1) → Bool) ↦
        ∀ d : Fin (X + Y - 1), dpAnyCovered X Y g (d : ℕ) = true → b d = true)
  rw [Fintype.card_congr (e1.trans (e2.trans (e3.trans e4))), Fintype.card_sigma,
    threeStateCountDP, dpSumBoolVecs_eq_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  let e5 : {b : Fin (X + Y - 1) → Bool //
      ∀ d : Fin (X + Y - 1), dpAnyCovered X Y g (d : ℕ) = true → b d = true} ≃
      ({d : Fin (X + Y - 1) // dpAnyCovered X Y g (d : ℕ) = false} → Bool) :=
    { toFun := fun b d ↦ b.1 d.1
      invFun := fun f ↦
        ⟨fun d ↦ if hd : dpAnyCovered X Y g (d : ℕ) = false then f ⟨d, hd⟩ else true,
         fun d hd ↦ by simp [hd]⟩
      left_inv := fun ⟨b, hb⟩ ↦ by
        ext d
        dsimp only
        split_ifs with hd
        · rfl
        · have hdt : dpAnyCovered X Y g (d : ℕ) = true := by
            cases h : dpAnyCovered X Y g (d : ℕ) <;> simp_all
          exact (hb d hdt).symm
      right_inv := fun f ↦ by
        ext ⟨d, hd⟩
        simp [hd] }
  rw [Fintype.card_congr e5, Fintype.card_fun, Fintype.card_bool, dpFreeCount,
    dpFreeCountAux_eq_card, Fintype.card_subtype]

/-! ### 3. Exact closed forms for `X × 2` and `2 × Y` three-state tessellations -/

/-- Exact closed form for three-state `X × 2` tessellations: `2 ^ (X + 1) + 5` for `0 < X`. -/
theorem card_threeStateValidConfigs_x_two (P : TMPParams) (s₀ : CellPhase) {X : ℕ}
    (hX : 0 < X) :
    #(threeStateValidConfigs P s₀ X 2) = 2 ^ (X + 1) + 5 := by
  let freeCnt : (Fin 2 → Bool) → ℕ := fun g ↦
    #(Finset.univ.filter fun d : Fin (X + 2 - 1) ↦
      ∀ y : Fin 2, g y = false →
        ¬((y : ℕ) ≤ (d : ℕ) ∧ (d : ℕ) ≤ (y : ℕ) + X - 1))
  rw [card_threeStateValidConfigs_eq_dp P s₀ hX (by decide),
    threeStateCountDP_eq_sum hX 2]
  change (∑ g : Fin 2 → Bool, 2 ^ freeCnt g) = 2 ^ (X + 1) + 5
  have hsum2 : (∑ g : Fin 2 → Bool, 2 ^ freeCnt g) =
      2 ^ freeCnt ![true, true] + 2 ^ freeCnt ![true, false] +
        2 ^ freeCnt ![false, true] + 2 ^ freeCnt ![false, false] := by
    let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun g ↦ (g 0, g 1)
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun g ↦ funext fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨a, b⟩ ↦ rfl }
    rw [Fintype.sum_equiv e2 (fun g ↦ 2 ^ freeCnt g)
      (fun p : Bool × Bool ↦ 2 ^ freeCnt ![p.1, p.2]) (fun g ↦ by
        congr 2
        ext i
        fin_cases i <;> rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    ring
  have hTT : freeCnt ![true, true] = X + 1 := by
    have hfilt : (Finset.univ.filter fun d : Fin (X + 2 - 1) ↦
        ∀ y : Fin 2, (![true, true] : Fin 2 → Bool) y = false →
          ¬((y : ℕ) ≤ (d : ℕ) ∧ (d : ℕ) ≤ (y : ℕ) + X - 1)) = Finset.univ := by
      ext d
      simp [Fin.forall_fin_two]
    dsimp only [freeCnt]
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
    omega
  have hFT : freeCnt ![true, false] = 1 := by
    have hfilt : (Finset.univ.filter fun d : Fin (X + 2 - 1) ↦
        ∀ y : Fin 2, (![true, false] : Fin 2 → Bool) y = false →
          ¬((y : ℕ) ≤ (d : ℕ) ∧ (d : ℕ) ≤ (y : ℕ) + X - 1)) = {⟨0, by omega⟩} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_two,
        Finset.mem_singleton, Fin.ext_iff]
      change ((true = false → _) ∧ (false = false → _)) ↔ (d : ℕ) = 0
      have hd := d.isLt
      simp only [Bool.true_eq_false, false_implies, true_and, forall_const]
      omega
    dsimp only [freeCnt]
    rw [hfilt, Finset.card_singleton]
  have hTF : freeCnt ![false, true] = 1 := by
    have hfilt : (Finset.univ.filter fun d : Fin (X + 2 - 1) ↦
        ∀ y : Fin 2, (![false, true] : Fin 2 → Bool) y = false →
          ¬((y : ℕ) ≤ (d : ℕ) ∧ (d : ℕ) ≤ (y : ℕ) + X - 1)) = {⟨X, by omega⟩} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_two,
        Finset.mem_singleton, Fin.ext_iff]
      change ((false = false → _) ∧ (true = false → _)) ↔ (d : ℕ) = X
      have hd := d.isLt
      simp only [Bool.true_eq_false, false_implies, and_true, forall_const]
      omega
    dsimp only [freeCnt]
    rw [hfilt, Finset.card_singleton]
  have hFF : freeCnt ![false, false] = 0 := by
    have hfilt : (Finset.univ.filter fun d : Fin (X + 2 - 1) ↦
        ∀ y : Fin 2, (![false, false] : Fin 2 → Bool) y = false →
          ¬((y : ℕ) ≤ (d : ℕ) ∧ (d : ℕ) ≤ (y : ℕ) + X - 1)) = ∅ := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_two,
        Finset.notMem_empty, iff_false]
      change ¬((false = false → _) ∧ (false = false → _))
      have hd := d.isLt
      simp only [forall_const]
      omega
    dsimp only [freeCnt]
    rw [hfilt, Finset.card_empty]
  rw [hsum2, hTT, hFT, hTF, hFF]
  ring

private def twoRowFreeSet (n : ℕ) (g : Fin n → Bool) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun d ↦
    ∀ y : Fin n, g y = false → (d : ℕ) ≠ (y : ℕ) ∧ (d : ℕ) ≠ (y : ℕ) + 1

private lemma twoRowFreeSet_cons_true (n : ℕ) (g : Fin n → Bool) :
    twoRowFreeSet (n + 1) (Fin.cons true g) =
      insert 0 ((twoRowFreeSet n g).map (Fin.succEmb (n + 1))) := by
  ext d
  simp only [twoRowFreeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_map]
  refine Fin.cases ?_ (fun k ↦ ?_) d
  · simp [Fin.forall_fin_succ]
  · simp only [Fin.val_succ, Fin.forall_fin_succ, Fin.cons_zero, Bool.true_eq_false,
      false_implies, Fin.cons_succ, true_and, Fin.succ_ne_zero, false_or]
    constructor
    · intro h
      refine ⟨k, fun y hy ↦ ?_, rfl⟩
      have hy' := h y hy
      omega
    · rintro ⟨y, hy, hyk⟩ z hz
      have hzk : y = k := Fin.succ_injective _ hyk
      subst hzk
      have hz' := hy z hz
      omega

private lemma twoRowFreeSet_cons_false (n : ℕ) (g : Fin n → Bool) :
    twoRowFreeSet (n + 1) (Fin.cons false g) =
      ((twoRowFreeSet n g).erase 0).map (Fin.succEmb (n + 1)) := by
  ext d
  simp only [twoRowFreeSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    Finset.mem_erase]
  refine Fin.cases ?_ (fun k ↦ ?_) d
  · refine iff_of_false (fun h ↦ (h 0 rfl).1 rfl) ?_
    rintro ⟨_, _, hk⟩
    exact Fin.succ_ne_zero _ hk
  · simp only [Fin.val_succ, Fin.forall_fin_succ, Fin.cons_zero, Fin.val_zero,
      forall_const, Fin.cons_succ]
    constructor
    · rintro ⟨hk0, h⟩
      refine ⟨k, ⟨fun h0 ↦ hk0.2 (by simp [h0]), fun y hy ↦ ?_⟩, rfl⟩
      have hy' := h y hy
      omega
    · rintro ⟨k', ⟨hk0, hk⟩, hkk'⟩
      have hk_eq : k' = k := Fin.succ_injective _ hkk'
      subst hk_eq
      refine ⟨⟨by omega, fun h1 ↦ hk0 (Fin.ext (by simp only [Fin.val_zero]; omega))⟩,
        fun y hy ↦ ?_⟩
      have hy' := hk y hy
      omega

private def twoRowSum (n : ℕ) : ℕ :=
  ∑ g : Fin n → Bool, 2 ^ #(twoRowFreeSet n g)

private def twoRowErasedSum (n : ℕ) : ℕ :=
  ∑ g : Fin n → Bool, 2 ^ #((twoRowFreeSet n g).erase 0)

private lemma twoRowSum_and_erased_eq_fib (n : ℕ) :
    twoRowErasedSum n = Nat.fib (2 * n + 2) ∧ twoRowSum n = Nat.fib (2 * n + 3) := by
  induction n with
  | zero =>
    have h00 : ∀ g : Fin 0 → Bool, twoRowFreeSet 0 g = Finset.univ := fun g ↦ by
      ext d
      simp [twoRowFreeSet]
    have h01 : ∀ g : Fin 0 → Bool, (twoRowFreeSet 0 g).erase 0 = ∅ := fun g ↦ by
      ext d
      fin_cases d
      simp
    have hE0 : twoRowErasedSum 0 = 1 := by
      rw [twoRowErasedSum, Fintype.sum_unique, h01]
      decide
    have hS0 : twoRowSum 0 = 2 := by
      rw [twoRowSum, Fintype.sum_unique, h00]
      decide
    rw [hE0, hS0]
    decide
  | succ n ih =>
    have hS : twoRowSum (n + 1) = twoRowErasedSum n + 2 * twoRowSum n := by
      rw [twoRowSum, ← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) ↦ Bool)
        (fun p : Bool × (Fin n → Bool) ↦
          2 ^ #(twoRowFreeSet (n + 1) (Fin.cons p.1 p.2))) _ (fun _ ↦ rfl),
        Fintype.sum_prod_type, Fintype.sum_bool]
      have hT : ∀ g : Fin n → Bool,
          #(twoRowFreeSet (n + 1) (Fin.cons true g)) = #(twoRowFreeSet n g) + 1 := by
        intro g
        rw [twoRowFreeSet_cons_true, Finset.card_insert_of_notMem, Finset.card_map]
        simp
      have hF : ∀ g : Fin n → Bool,
          #(twoRowFreeSet (n + 1) (Fin.cons false g)) = #((twoRowFreeSet n g).erase 0) := by
        intro g
        rw [twoRowFreeSet_cons_false, Finset.card_map]
      simp_rw [hT, hF, pow_add, pow_one, mul_comm _ 2, ← Finset.mul_sum]
      exact add_comm _ _
    have hE : twoRowErasedSum (n + 1) = twoRowErasedSum n + twoRowSum n := by
      rw [twoRowErasedSum, ← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) ↦ Bool)
        (fun p : Bool × (Fin n → Bool) ↦
          2 ^ #((twoRowFreeSet (n + 1) (Fin.cons p.1 p.2)).erase 0)) _ (fun _ ↦ rfl),
        Fintype.sum_prod_type, Fintype.sum_bool]
      have hT : ∀ g : Fin n → Bool,
          #((twoRowFreeSet (n + 1) (Fin.cons true g)).erase 0) = #(twoRowFreeSet n g) := by
        intro g
        rw [twoRowFreeSet_cons_true, Finset.erase_insert, Finset.card_map]
        simp
      have hF : ∀ g : Fin n → Bool,
          #((twoRowFreeSet (n + 1) (Fin.cons false g)).erase 0) =
            #((twoRowFreeSet n g).erase 0) := by
        intro g
        rw [twoRowFreeSet_cons_false, Finset.erase_eq_of_notMem, Finset.card_map]
        simp
      simp_rw [hT, hF]
      exact add_comm _ _
    have hfibE : twoRowErasedSum (n + 1) = Nat.fib (2 * (n + 1) + 2) := by
      rw [hE, ih.1, ih.2]
      simpa [Nat.mul_add, Nat.add_assoc] using (Nat.fib_add_two (n := 2 * n + 2)).symm
    have hfibS : twoRowSum (n + 1) = Nat.fib (2 * (n + 1) + 3) := by
      rw [hS, two_mul, ← add_assoc, ← hE, hfibE, ih.2, add_comm]
      simpa [Nat.mul_add, Nat.add_assoc] using (Nat.fib_add_two (n := 2 * n + 3)).symm
    exact ⟨hfibE, hfibS⟩

/-- Exact Fibonacci closed form for three-state `2 × Y` tessellations: `Nat.fib (2 * Y + 3)` for
`0 < Y`. -/
theorem card_threeStateValidConfigs_two_y (P : TMPParams) (s₀ : CellPhase) {Y : ℕ}
    (hY : 0 < Y) :
    #(threeStateValidConfigs P s₀ 2 Y) = Nat.fib (2 * Y + 3) := by
  rw [card_threeStateValidConfigs_eq_dp P s₀ (by decide) hY,
    threeStateCountDP_eq_sum (by decide) Y]
  have hsum : ∀ (m : ℕ) (hm : m = Y + 1),
      (∑ g : Fin Y → Bool, 2 ^ #(Finset.univ.filter fun d : Fin m ↦
        ∀ y : Fin Y, g y = false → ¬((y : ℕ) ≤ (d : ℕ) ∧ (d : ℕ) ≤ (y : ℕ) + 2 - 1))) =
      twoRowSum Y := by
    rintro m rfl
    rw [twoRowSum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    congr 2
    ext d
    simp only [twoRowFreeSet, Finset.mem_filter, Finset.mem_univ, true_and]
    refine forall₂_congr fun y _ ↦ ?_
    omega
  rw [hsum (2 + Y - 1) (by omega)]
  exact (twoRowSum_and_erased_eq_fib Y).2

/-! ### 4. All 14 Table 1 configurations, rounded percentage increases, and errata -/

/-- Standard half-up rounded percentage increase `round(100 * (n4 - n3) / n3)` from three-state
count `n3` to four-state count `n4`. -/
@[expose] def roundedIncreasePct (n4 n3 : ℕ) : ℕ :=
  (2 * (n4 - n3) * 100 + n3) / (2 * n3)

/-- Definitional expansion of `roundedIncreasePct`. -/
theorem roundedIncreasePct_def (n4 n3 : ℕ) :
    roundedIncreasePct n4 n3 = (2 * (n4 - n3) * 100 + n3) / (2 * n3) :=
  rfl

/-- Nearest-integer specification of `roundedIncreasePct`: for `0 < n3 ≤ n4`, the value
`roundedIncreasePct n4 n3` lies within `1 / 2` of the exact percentage `100 * (n4 - n3) / n3`. -/
theorem abs_pct_sub_roundedIncreasePct_le (n4 n3 : ℕ) (h3 : 0 < n3) (hle : n3 ≤ n4) :
    |(100 * ((n4 : ℝ) - (n3 : ℝ)) / (n3 : ℝ)) - (roundedIncreasePct n4 n3 : ℝ)| ≤ 1 / 2 := by
  let k := roundedIncreasePct n4 n3
  have hk_le : 2 * n3 * k ≤ 2 * (n4 - n3) * 100 + n3 := by
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _
  have hk_lt : 2 * (n4 - n3) * 100 + n3 < 2 * n3 * (k + 1) := by
    simpa [mul_comm, k, roundedIncreasePct] using
      Nat.lt_mul_div_succ (2 * (n4 - n3) * 100 + n3) (by omega : 0 < 2 * n3)
  have h3R : (0 : ℝ) < n3 := Nat.cast_pos.mpr h3
  have hleR : (n3 : ℝ) ≤ n4 := Nat.cast_le.mpr hle
  have hk_leR : (2 * (n3 : ℝ) * (k : ℝ)) ≤ 2 * ((n4 : ℝ) - n3) * 100 + n3 := by
    exact_mod_cast hk_le
  have hk_ltR : 2 * ((n4 : ℝ) - n3) * 100 + n3 ≤ 2 * (n3 : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast hk_lt.le
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ h3R]
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ h3R]
    linarith

private lemma table1_row_of_dp (P : TMPParams) (s₀ : CellPhase) {X Y n4 n3 pct : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (h4 : 2 ^ (X + 2 * Y - 1) = n4) (h3 : threeStateCountDP X Y = n3)
    (hpct : roundedIncreasePct n4 n3 = pct) :
    #(validConfigs P X Y) = n4 ∧ #(threeStateValidConfigs P s₀ X Y) = n3 ∧
      roundedIncreasePct #(validConfigs P X Y) #(threeStateValidConfigs P s₀ X Y) = pct := by
  have hc4 : #(validConfigs P X Y) = n4 := (card_validConfigs_eq_pow P hX hY).trans h4
  have hc3 : #(threeStateValidConfigs P s₀ X Y) = n3 :=
    (card_threeStateValidConfigs_eq_dp P s₀ hX hY).trans h3
  exact ⟨hc4, hc3, by rw [hc4, hc3, hpct]⟩

/-- Table 1 row for `2 × 2`: `32` four-state, `13` three-state, `146%` increase. -/
theorem table1_2x2 (P : TMPParams) (s₀ : CellPhase) :
    #(validConfigs P 2 2) = 32 ∧ #(threeStateValidConfigs P s₀ 2 2) = 13 ∧
      roundedIncreasePct #(validConfigs P 2 2) #(threeStateValidConfigs P s₀ 2 2) = 146 :=
  table1_row_of_dp P s₀ (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table 1 row for `3 × 2`: `64` four-state, `21` three-state, `205%` increase. -/
theorem table1_3x2 (P : TMPParams) (s₀ : CellPhase) :
    #(validConfigs P 3 2) = 64 ∧ #(threeStateValidConfigs P s₀ 3 2) = 21 ∧
      roundedIncreasePct #(validConfigs P 3 2) #(threeStateValidConfigs P s₀ 3 2) = 205 :=
  table1_row_of_dp P s₀ (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table 1 row for `2 × 3`: `128` four-state, `34` three-state, `276%` increase. -/
theorem table1_2x3 (P : TMPParams) (s₀ : CellPhase) :
    #(validConfigs P 2 3) = 128 ∧ #(threeStateValidConfigs P s₀ 2 3) = 34 ∧
      roundedIncreasePct #(validConfigs P 2 3) #(threeStateValidConfigs P s₀ 2 3) = 276 :=
  table1_row_of_dp P s₀ (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table 1 row for `4 × 2`: `128` four-state, `37` three-state, `246%` increase. -/
theorem table1_4x2 (P : TMPParams) (s₀ : CellPhase) :
    #(validConfigs P 4 2) = 128 ∧ #(threeStateValidConfigs P s₀ 4 2) = 37 ∧
      roundedIncreasePct #(validConfigs P 4 2) #(threeStateValidConfigs P s₀ 4 2) = 246 :=
  table1_row_of_dp P s₀ (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table 1 row for `2 × 4`: `512` four-state, `89` three-state, `475%` increase. -/
theorem table1_2x4 (P : TMPParams) (s₀ : CellPhase) :
    #(validConfigs P 2 4) = 512 ∧ #(threeStateValidConfigs P s₀ 2 4) = 89 ∧
      roundedIncreasePct #(validConfigs P 2 4) #(threeStateValidConfigs P s₀ 2 4) = 475 :=
  table1_row_of_dp P s₀ (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table 1 row for `3 × 3`: `256` four-state, `50` three-state, `412%` increase. -/
theorem table1_3x3 (P : TMPParams) (s₀ : CellPhase) :
    #(validConfigs P 3 3) = 256 ∧ #(threeStateValidConfigs P s₀ 3 3) = 50 ∧
      roundedIncreasePct #(validConfigs P 3 3) #(threeStateValidConfigs P s₀ 3 3) = 412 :=
  table1_row_of_dp P s₀ (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table 1 row for `4 × 3`: `512` four-state, `82` three-state, `524%` increase. -/
theorem table1_4x3 (P : TMPParams) (s₀ : CellPhase) :
    #(validConfigs P 4 3) = 512 ∧ #(threeStateValidConfigs P s₀ 4 3) = 82 ∧
      roundedIncreasePct #(validConfigs P 4 3) #(threeStateValidConfigs P s₀ 4 3) = 524 :=
  table1_row_of_dp P s₀ (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table 1 row for `3 × 4`: `1024` four-state, `120` three-state, `753%` increase. -/
theorem table1_3x4 (P : TMPParams) (s₀ : CellPhase) :
    #(validConfigs P 3 4) = 1024 ∧ #(threeStateValidConfigs P s₀ 3 4) = 120 ∧
      roundedIncreasePct #(validConfigs P 3 4) #(threeStateValidConfigs P s₀ 3 4) = 753 :=
  table1_row_of_dp P s₀ (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table 1 row for `4 × 4`: `2048` four-state, `184` three-state, `1013%` increase. -/
theorem table1_4x4 (P : TMPParams) (s₀ : CellPhase) :
    #(validConfigs P 4 4) = 2048 ∧ #(threeStateValidConfigs P s₀ 4 4) = 184 ∧
      roundedIncreasePct #(validConfigs P 4 4) #(threeStateValidConfigs P s₀ 4 4) = 1013 :=
  table1_row_of_dp P s₀ (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table 1 row for `8 × 2`: `2048` four-state, `517` three-state, `296%` increase. -/
theorem table1_8x2 (P : TMPParams) (s₀ : CellPhase) :
    #(validConfigs P 8 2) = 2048 ∧ #(threeStateValidConfigs P s₀ 8 2) = 517 ∧
      roundedIncreasePct #(validConfigs P 8 2) #(threeStateValidConfigs P s₀ 8 2) = 296 :=
  table1_row_of_dp P s₀ (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table 1 row for `2 × 8`: `131072` four-state, `4181` three-state, `3035%` increase. -/
theorem table1_2x8 (P : TMPParams) (s₀ : CellPhase) :
    #(validConfigs P 2 8) = 131072 ∧ #(threeStateValidConfigs P s₀ 2 8) = 4181 ∧
      roundedIncreasePct #(validConfigs P 2 8) #(threeStateValidConfigs P s₀ 2 8) = 3035 := by
  have hc4 : #(validConfigs P 2 8) = 131072 := by
    rw [card_validConfigs_eq_pow P (by decide) (by decide)]
    decide
  have hc3 : #(threeStateValidConfigs P s₀ 2 8) = 4181 := by
    rw [card_threeStateValidConfigs_two_y P s₀ (by decide), Nat.fib_eq_fastFib]
    decide
  exact ⟨hc4, hc3, by rw [hc4, hc3]; decide⟩

/-- Table 1 row for `5 × 5`: `16384` four-state, `672` three-state, `2338%` increase. -/
theorem table1_5x5 (P : TMPParams) (s₀ : CellPhase) :
    #(validConfigs P 5 5) = 16384 ∧ #(threeStateValidConfigs P s₀ 5 5) = 672 ∧
      roundedIncreasePct #(validConfigs P 5 5) #(threeStateValidConfigs P s₀ 5 5) = 2338 :=
  table1_row_of_dp P s₀ (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table 1 row for `6 × 6`: `131072` four-state, `2480` three-state, `5185%` increase. -/
theorem table1_6x6 (P : TMPParams) (s₀ : CellPhase) :
    #(validConfigs P 6 6) = 131072 ∧ #(threeStateValidConfigs P s₀ 6 6) = 2480 ∧
      roundedIncreasePct #(validConfigs P 6 6) #(threeStateValidConfigs P s₀ 6 6) = 5185 :=
  table1_row_of_dp P s₀ (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table 1 row for `7 × 7`: `1048576` four-state, `9312` three-state, `11160%` increase. -/
theorem table1_7x7 (P : TMPParams) (s₀ : CellPhase) :
    #(validConfigs P 7 7) = 1048576 ∧ #(threeStateValidConfigs P s₀ 7 7) = 9312 ∧
      roundedIncreasePct #(validConfigs P 7 7) #(threeStateValidConfigs P s₀ 7 7) = 11160 :=
  table1_row_of_dp P s₀ (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table 1 erratum (`5 × 5` four-state): the exact count is `2 ^ 14 = 16384`, not `16383`. -/
theorem card_validConfigs_five_five_ne_16383 (P : TMPParams) :
    #(validConfigs P 5 5) = 16384 ∧ #(validConfigs P 5 5) ≠ 16383 := by
  have h := (table1_5x5 P .defect).1
  exact ⟨h, by omega⟩

/-- Table 1 erratum (`2 × 3` three-state): the exact count is `Nat.fib 9 = 34`, not `32` (so the
rounded percentage increase is `276%`, not `300%`). -/
theorem card_threeStateValidConfigs_two_three_ne_32 (P : TMPParams) (s₀ : CellPhase) :
    #(threeStateValidConfigs P s₀ 2 3) = 34 ∧ #(threeStateValidConfigs P s₀ 2 3) ≠ 32 := by
  have h := (table1_2x3 P s₀).2.1
  exact ⟨h, by omega⟩

/-- Table 1 erratum (`2 × 3` rounded percentage increase): `276%`, not `300%`. -/
theorem roundedIncreasePct_two_three_ne_300 (P : TMPParams) (s₀ : CellPhase) :
    roundedIncreasePct #(validConfigs P 2 3) #(threeStateValidConfigs P s₀ 2 3) = 276 ∧
      roundedIncreasePct #(validConfigs P 2 3) #(threeStateValidConfigs P s₀ 2 3) ≠ 300 := by
  have h := (table1_2x3 P s₀).2.2
  exact ⟨h, by omega⟩

/-! ### 5. Highly heterogeneous `4 × 4` configurations (`main.tex` §3.2, Fig. 8a–d) -/

/-- Number of cells of `cfg : TessConfig X Y` in phase `s`. -/
@[expose] def phaseCount {X Y : ℕ} (cfg : TessConfig X Y) (s : CellPhase) : ℕ :=
  #(Finset.univ.filter fun p : Fin X × Fin Y ↦ cfg p.1 p.2 = s)

/-- Definitional expansion of `phaseCount`. -/
theorem phaseCount_def {X Y : ℕ} (cfg : TessConfig X Y) (s : CellPhase) :
    phaseCount cfg s = #(Finset.univ.filter fun p : Fin X × Fin Y ↦ cfg p.1 p.2 = s) :=
  rfl

/-- Every phase count of an `X × Y` tessellation is at most `X * Y`. -/
theorem phaseCount_le {X Y : ℕ} (cfg : TessConfig X Y) (s : CellPhase) :
    phaseCount cfg s ≤ X * Y := by
  simpa [phaseCount_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin X × Fin Y)) fun p ↦ cfg p.1 p.2 = s

/-- The counts of all four phases in an `X × Y` tessellation sum to `X * Y`. -/
theorem sum_phaseCount {X Y : ℕ} (cfg : TessConfig X Y) :
    ∑ s : CellPhase, phaseCount cfg s = X * Y := by
  simp_rw [phaseCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  have h1 : ∀ p : Fin X × Fin Y,
      (∑ s : CellPhase, if cfg p.1 p.2 = s then 1 else 0) = 1 := fun p ↦ by
    simp
  simp [h1]

/-- A tessellation configuration is fully heterogeneous if every one of the four unit-cell phases
occurs at least once. -/
def IsFullyHeterogeneous {X Y : ℕ} (cfg : TessConfig X Y) : Prop :=
  ∀ s : CellPhase, 0 < phaseCount cfg s

/-- Unfolding iff for `IsFullyHeterogeneous`. -/
theorem isFullyHeterogeneous_iff {X Y : ℕ} (cfg : TessConfig X Y) :
    IsFullyHeterogeneous cfg ↔ ∀ s : CellPhase, 0 < phaseCount cfg s :=
  Iff.rfl

/-- Decidability of `IsFullyHeterogeneous`. -/
instance instDecidablePredIsFullyHeterogeneous {X Y : ℕ} :
    DecidablePred (@IsFullyHeterogeneous X Y) :=
  fun cfg ↦ inferInstanceAs (Decidable (∀ s : CellPhase, 0 < phaseCount cfg s))

/-- Figure 8(a) heterogeneous `4 × 4` witness (`6` TMP, `2` OT+, `6` OT-, `2` defect). -/
@[expose] def anomalous4x4A : TessConfig 4 4 :=
  let g : Fin 4 → Bool := ![false, true, true, false]
  let b : Fin 7 → Bool := ![true, true, true, false, true, true, true]
  fun x y ↦ CellPhase.ofCreases (b (antiDiagIdx x y)) (g y)

/-- Figure 8(b) heterogeneous `4 × 4` witness (`2` TMP, `2` OT+, `5` OT-, `7` defect). -/
@[expose] def anomalous4x4B : TessConfig 4 4 :=
  let g : Fin 4 → Bool := ![false, true, false, false]
  let b : Fin 7 → Bool := ![true, false, true, false, true, false, false]
  fun x y ↦ CellPhase.ofCreases (b (antiDiagIdx x y)) (g y)

/-- Figure 8(c) heterogeneous `4 × 4` witness (`5` TMP, `3` OT+, `5` OT-, `3` defect). -/
@[expose] def anomalous4x4C : TessConfig 4 4 :=
  let g : Fin 4 → Bool := ![false, true, true, false]
  let b : Fin 7 → Bool := ![true, true, false, true, true, false, false]
  fun x y ↦ CellPhase.ofCreases (b (antiDiagIdx x y)) (g y)

/-- Figure 8(d) heterogeneous `4 × 4` witness (`1` TMP, `3` OT+, `5` OT-, `7` defect). -/
@[expose] def anomalous4x4D : TessConfig 4 4 :=
  let g : Fin 4 → Bool := ![false, false, true, false]
  let b : Fin 7 → Bool := ![true, true, false, false, false, true, true]
  fun x y ↦ CellPhase.ofCreases (b (antiDiagIdx x y)) (g y)

/-- Figure 8(a) validity, exact `(6, 2, 6, 2)` phase counts, and full heterogeneity. -/
theorem anomalous4x4A_spec (P : TMPParams) :
    anomalous4x4A ∈ validConfigs P 4 4 ∧
      phaseCount anomalous4x4A .tmp = 6 ∧ phaseCount anomalous4x4A .otPlus = 2 ∧
      phaseCount anomalous4x4A .otMinus = 6 ∧ phaseCount anomalous4x4A .defect = 2 ∧
      IsFullyHeterogeneous anomalous4x4A := by
  rw [mem_validConfigs_iff, isFaceBoundaryValid_iff_isCreaseConsistent]
  decide

/-- Figure 8(b) validity, exact `(2, 2, 5, 7)` phase counts, and full heterogeneity. -/
theorem anomalous4x4B_spec (P : TMPParams) :
    anomalous4x4B ∈ validConfigs P 4 4 ∧
      phaseCount anomalous4x4B .tmp = 2 ∧ phaseCount anomalous4x4B .otPlus = 2 ∧
      phaseCount anomalous4x4B .otMinus = 5 ∧ phaseCount anomalous4x4B .defect = 7 ∧
      IsFullyHeterogeneous anomalous4x4B := by
  rw [mem_validConfigs_iff, isFaceBoundaryValid_iff_isCreaseConsistent]
  decide

/-- Figure 8(c) validity, exact `(5, 3, 5, 3)` phase counts, and full heterogeneity. -/
theorem anomalous4x4C_spec (P : TMPParams) :
    anomalous4x4C ∈ validConfigs P 4 4 ∧
      phaseCount anomalous4x4C .tmp = 5 ∧ phaseCount anomalous4x4C .otPlus = 3 ∧
      phaseCount anomalous4x4C .otMinus = 5 ∧ phaseCount anomalous4x4C .defect = 3 ∧
      IsFullyHeterogeneous anomalous4x4C := by
  rw [mem_validConfigs_iff, isFaceBoundaryValid_iff_isCreaseConsistent]
  decide

/-- Figure 8(d) validity, exact `(1, 3, 5, 7)` phase counts, and full heterogeneity. -/
theorem anomalous4x4D_spec (P : TMPParams) :
    anomalous4x4D ∈ validConfigs P 4 4 ∧
      phaseCount anomalous4x4D .tmp = 1 ∧ phaseCount anomalous4x4D .otPlus = 3 ∧
      phaseCount anomalous4x4D .otMinus = 5 ∧ phaseCount anomalous4x4D .defect = 7 ∧
      IsFullyHeterogeneous anomalous4x4D := by
  rw [mem_validConfigs_iff, isFaceBoundaryValid_iff_isCreaseConsistent]
  decide

/-- In `anomalous4x4A` (Figure 8a), the six `.tmp` cells split into two disjoint three-cell
groups `{(0, 1), (1, 1), (0, 2)}` and `{(3, 1), (2, 2), (3, 2)}` with no horizontal/vertical
adjacency, anti-diagonal contact, or `interconnectGraph 4 4` edge between them. -/
theorem anomalous4x4A_tmp_groups_separated :
    let g1 : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 1), (0, 2)}
    let g2 : Finset (Fin 4 × Fin 4) := {(3, 1), (2, 2), (3, 2)}
    (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ anomalous4x4A p.1 p.2 = .tmp) = g1 ∪ g2 ∧
      Disjoint g1 g2 ∧ g1.card = 3 ∧ g2.card = 3 ∧
      ∀ p ∈ g1, ∀ q ∈ g2,
        1 < Int.natAbs ((p.1 : ℤ) - (q.1 : ℤ)) + Int.natAbs ((p.2 : ℤ) - (q.2 : ℤ)) ∧
        ¬((p.1 : ℕ) + 1 = (q.1 : ℕ) ∧ (q.2 : ℕ) + 1 = (p.2 : ℕ)) ∧
        ¬((q.1 : ℕ) + 1 = (p.1 : ℕ) ∧ (p.2 : ℕ) + 1 = (q.2 : ℕ)) ∧
        ∀ f1 f2 : FaceIdx, ¬(interconnectGraph 4 4).Adj (p.1, p.2, f1) (q.1, q.2, f2) := by
  decide

end Papers.arxiv_2107_05139
