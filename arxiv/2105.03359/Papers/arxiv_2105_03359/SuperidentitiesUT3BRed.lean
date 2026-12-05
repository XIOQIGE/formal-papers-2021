module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Ismael Quispe Urure, Tatiana
   Aparecida Gouveia, "Superidentities for the algebras $UT_2$ and $UT_3$ on a finite field",
   arXiv:2105.03359 (v1), https://arxiv.org/abs/2105.03359. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03359.SuperidentitiesUT3B

/-!
# Grading $(\mathcal{B}^{(0)}, \mathcal{B}^{(1)})$ on $UT_3$: Degree-2 Reduction Modulo $N$

This module establishes the $Z$-degree-$2$ commutator reduction modulo the $T_2$-ideal
$N = \langle w_1 z_1, z_1 w_1, w_1 w_2 \mid w_i \in \Omega_i \rangle_{T_2}$, including both the
source-discrepancy counterexample and the sharp repaired statement, under standard Lean axioms:

1. **Counterexample to single-bracket reduction**: `not_single_zYIterComm_z_mod_idealN` and
   `not_single_zYIterComm_z_mod_idealN_zmod2`.
2. **Sharp repaired $Z$-degree-$2$ commutator reduction modulo $N$**:
   `varCommutator_zDeg_two_mod_idealN`.

## Main declarations

- `Papers.arxiv_2105_03359.not_single_zYIterComm_z_mod_idealN`
- `Papers.arxiv_2105_03359.not_single_zYIterComm_z_mod_idealN_zmod2`
- `Papers.arxiv_2105_03359.varCommutator_zDeg_two_mod_idealN`

## Source correspondence

- Section 4 (`Superidentities of UT_3 with the grading (B^(0), B^(1))`, lines 730–746 of
  `artigoversaofinalarkiv.tex`): Corollary 4.3 `\label{coro one variable B}`.

## Formalization Notes

- In `arXiv:2105.03359v1`, Corollary 4.3 (`\label{coro one variable B}`, lines 730–736) states that
  every $Z$-degree-$2$ commutator $p$ reduces modulo $N$ to a single signed bracket
  $\pm [z_j, y_1^{(s_1)}, \ldots, y_m^{(s_m)}, z_k] + g$; however, Jacobi straightening produces a
  linear combination of such brackets rather than a single term, as witnessed by
  $p = [z_1, z_2, y_1] = [z_1, y_1, z_2] - [z_2, y_1, z_1]$
  (`not_single_zYIterComm_z_mod_idealN`). Replacing the single bracket with an $F$-linear
  combination of brackets $[z_j, y_1^{(s_1)}, \ldots, y_m^{(s_m)}, z_k]$ repairs the corollary
  (`varCommutator_zDeg_two_mod_idealN`).
-/

@[expose] public section

namespace Papers.arxiv_2105_03359

/-! ### Degree-2 commutator reduction modulo $N$: counterexample and sharp repair -/

section DegreeTwoReductionModN

private def valCor43 (F : Type*) [CommRing F] (b c : F) : SuperVar → UT 3 F
  | .y 0 => b • elemMat F 1 1 le_rfl + (b + c) • elemMat F 2 2 le_rfl
  | .y (_ + 1) => 0
  | .z 0 => elemMat F 0 1 (by decide)
  | .z 1 => elemMat F 1 2 (by decide)
  | .z (_ + 2) => 0

private theorem isSuperValuation_valCor43 {F : Type*} [CommRing F] (b c : F) :
    IsSuperValuation (ut3GradingB F) (valCor43 F b c) :=
  ⟨fun i ↦ by
    cases i with
    | zero => exact mem_ut3GradingB_zero_iff.mpr ⟨0, b, b + c, 0, by simp [valCor43]⟩
    | succ _ => exact (ut3GradingB F 0).zero_mem,
   fun l ↦ by
    rcases l with _ | _ | _
    · exact mem_ut3GradingB_one_iff.mpr ⟨1, 0, by simp [valCor43]⟩
    · exact mem_ut3GradingB_one_iff.mpr ⟨0, 1, by simp [valCor43]⟩
    · exact (ut3GradingB F 1).zero_mem⟩

private theorem ut3_lower_zero' {F : Type*} [CommRing F] (A : UT 3 F) :
    (A : Matrix (Fin 3) (Fin 3) F) 1 0 = 0 ∧
    (A : Matrix (Fin 3) (Fin 3) F) 2 0 = 0 ∧
    (A : Matrix (Fin 3) (Fin 3) F) 2 1 = 0 :=
  ⟨(mem_UT_iff.mp A.2) (by decide : (0 : Fin 3) < 1),
    (mem_UT_iff.mp A.2) (by decide : (0 : Fin 3) < 2),
    (mem_UT_iff.mp A.2) (by decide : (1 : Fin 3) < 2)⟩

private theorem eval_valCor43_commProd_eq_zero {F : Type*} [CommRing F] [NoZeroDivisors F]
    {b c : F} (hbc : b * c = 0) {g : NonUnitalFreeAlgebra F SuperVar}
    (hg : g ∈ Submodule.span F
      {q : NonUnitalFreeAlgebra F SuperVar |
        ∃ cs : List (NonUnitalFreeAlgebra F SuperVar),
          2 ≤ cs.length ∧ (∀ d ∈ cs, IsVarCommutator F d) ∧ q = neProd cs}) :
    NonUnitalFreeAlgebra.eval (valCor43 F b c) g = 0 := by
  let Sb0 : NonUnitalSubalgebra F (UT 3 F) :=
    { carrier := {M : UT 3 F |
        (M : Matrix (Fin 3) (Fin 3) F) 0 0 = 0 ∧ (M : Matrix (Fin 3) (Fin 3) F) 1 1 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun ⟨a0, a1⟩ ⟨b0, b1⟩ ↦ ⟨by simp [a0, b0], by simp [a1, b1]⟩
      smul_mem' := fun r _ ⟨a0, a1⟩ ↦ ⟨by simp [a0], by simp [a1]⟩
      mul_mem' := fun {M N} ⟨m0, m1⟩ ⟨n0, n1⟩ ↦ by
        obtain ⟨m10, _, _⟩ := ut3_lower_zero' M
        obtain ⟨n10, n20, n21⟩ := ut3_lower_zero' N
        refine ⟨?_, ?_⟩ <;>
          (simp only [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
           simp [m0, m1, n0, n1, m10, n10, n20, n21]) }
  let Sc0 : NonUnitalSubalgebra F (UT 3 F) :=
    { carrier := {M : UT 3 F |
        (M : Matrix (Fin 3) (Fin 3) F) 0 0 = 0 ∧
        (M : Matrix (Fin 3) (Fin 3) F) 1 1 = (M : Matrix (Fin 3) (Fin 3) F) 2 2}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun ⟨a0, a12⟩ ⟨b0, b12⟩ ↦ ⟨by simp [a0, b0], by simp [a12, b12]⟩
      smul_mem' := fun r _ ⟨a0, a12⟩ ↦ ⟨by simp [a0], by simp [a12]⟩
      mul_mem' := fun {M N} ⟨m0, m12⟩ ⟨n0, n12⟩ ↦ by
        obtain ⟨m10, m20, m21⟩ := ut3_lower_zero' M
        obtain ⟨n10, n20, n21⟩ := ut3_lower_zero' N
        refine ⟨?_, ?_⟩
        · simp only [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
          simp [m0, n0, n10, n20]
        · simp only [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
          simp [m12, n12, m10, m20, m21, n21] }
  have hmem_Sb0 : b = 0 → ∀ t : NonUnitalFreeAlgebra F SuperVar,
      NonUnitalFreeAlgebra.eval (valCor43 F b c) t ∈ Sb0 := fun hb0 t ↦ by
    induction t using MonoidAlgebra.induction_linear with
    | zero => exact Sb0.zero_mem
    | add x y hx hy => rw [map_add]; exact Sb0.add_mem hx hy
    | single wd r =>
      rw [NonUnitalFreeAlgebra.eval_single]; refine Sb0.smul_mem r ?_
      induction wd using FreeSemigroup.recOnMul with
      | ih1 x =>
        rw [FreeSemigroup.lift_of]
        change (valCor43 F b c x : Matrix (Fin 3) (Fin 3) F) 0 0 = 0 ∧
          (valCor43 F b c x : Matrix (Fin 3) (Fin 3) F) 1 1 = 0
        cases x with
        | y i => cases i <;> simp [valCor43, hb0, Matrix.single]
        | z l => rcases l with _ | _ | _ <;> simp [valCor43, Matrix.single]
      | ih2 x wd' _ ih =>
        rw [map_mul, FreeSemigroup.lift_of]
        have hx : valCor43 F b c x ∈ Sb0 := by
          change (valCor43 F b c x : Matrix (Fin 3) (Fin 3) F) 0 0 = 0 ∧
            (valCor43 F b c x : Matrix (Fin 3) (Fin 3) F) 1 1 = 0
          cases x with
          | y i => cases i <;> simp [valCor43, hb0, Matrix.single]
          | z l => rcases l with _ | _ | _ <;> simp [valCor43, Matrix.single]
        exact Sb0.mul_mem hx ih
  have hmem_Sc0 : c = 0 → ∀ t : NonUnitalFreeAlgebra F SuperVar,
      NonUnitalFreeAlgebra.eval (valCor43 F b c) t ∈ Sc0 := fun hc0 t ↦ by
    induction t using MonoidAlgebra.induction_linear with
    | zero => exact Sc0.zero_mem
    | add x y hx hy => rw [map_add]; exact Sc0.add_mem hx hy
    | single wd r =>
      rw [NonUnitalFreeAlgebra.eval_single]; refine Sc0.smul_mem r ?_
      induction wd using FreeSemigroup.recOnMul with
      | ih1 x =>
        rw [FreeSemigroup.lift_of]
        change (valCor43 F b c x : Matrix (Fin 3) (Fin 3) F) 0 0 = 0 ∧
          (valCor43 F b c x : Matrix (Fin 3) (Fin 3) F) 1 1 =
            (valCor43 F b c x : Matrix (Fin 3) (Fin 3) F) 2 2
        cases x with
        | y i => cases i <;> simp [valCor43, hc0, Matrix.single]
        | z l => rcases l with _ | _ | _ <;> simp [valCor43, Matrix.single]
      | ih2 x wd' _ ih =>
        rw [map_mul, FreeSemigroup.lift_of]
        have hx : valCor43 F b c x ∈ Sc0 := by
          change (valCor43 F b c x : Matrix (Fin 3) (Fin 3) F) 0 0 = 0 ∧
            (valCor43 F b c x : Matrix (Fin 3) (Fin 3) F) 1 1 =
              (valCor43 F b c x : Matrix (Fin 3) (Fin 3) F) 2 2
          cases x with
          | y i => cases i <;> simp [valCor43, hc0, Matrix.single]
          | z l => rcases l with _ | _ | _ <;> simp [valCor43, Matrix.single]
        exact Sc0.mul_mem hx ih
  have hcomm_entry : ∀ {q : NonUnitalFreeAlgebra F SuperVar}, IsVarCommutator F q →
      (NonUnitalFreeAlgebra.eval (valCor43 F b c) q : Matrix (Fin 3) (Fin 3) F) 0 0 = 0 ∧
      (NonUnitalFreeAlgebra.eval (valCor43 F b c) q : Matrix (Fin 3) (Fin 3) F) 1 1 = 0 ∧
      (NonUnitalFreeAlgebra.eval (valCor43 F b c) q : Matrix (Fin 3) (Fin 3) F) 2 2 = 0 ∧
      (b = 0 →
        (NonUnitalFreeAlgebra.eval (valCor43 F b c) q : Matrix (Fin 3) (Fin 3) F) 0 1 = 0) ∧
      (c = 0 →
        (NonUnitalFreeAlgebra.eval (valCor43 F b c) q : Matrix (Fin 3) (Fin 3) F) 1 2 = 0) := by
    intro q hq
    obtain ⟨u, w, rfl⟩ := hq.exists_lieBracket
    rw [map_lieBracket]
    let U := NonUnitalFreeAlgebra.eval (valCor43 F b c) u
    let W := NonUnitalFreeAlgebra.eval (valCor43 F b c) w
    obtain ⟨u10, u20, u21⟩ := ut3_lower_zero' U
    obtain ⟨w10, w20, w21⟩ := ut3_lower_zero' W
    refine ⟨?_, ?_, ?_, fun hb0 ↦ ?_, fun hc0 ↦ ?_⟩
    · simp only [lieBracket_def, Subalgebra.coe_sub, Subalgebra.coe_mul, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_three]
      simp [U, W, u10, u20, w10, w20]; ring
    · simp only [lieBracket_def, Subalgebra.coe_sub, Subalgebra.coe_mul, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_three]
      simp [U, W, u10, u21, w10, w21]; ring
    · simp only [lieBracket_def, Subalgebra.coe_sub, Subalgebra.coe_mul, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_three]
      simp [U, W, u20, u21, w20, w21]; ring
    · obtain ⟨hu00, hu11⟩ := hmem_Sb0 hb0 u
      obtain ⟨hw00, hw11⟩ := hmem_Sb0 hb0 w
      simp only [lieBracket_def, Subalgebra.coe_sub, Subalgebra.coe_mul, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_three]
      simp [U, W, hu00, hu11, hw00, hw11, u21, w21]
    · obtain ⟨_, hu12⟩ := hmem_Sc0 hc0 u
      obtain ⟨_, hw12⟩ := hmem_Sc0 hc0 w
      simp only [lieBracket_def, Subalgebra.coe_sub, Subalgebra.coe_mul, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_three]
      simp only [U, W, u10, w10, zero_mul, zero_add, hu12, hw12]; ring
  induction hg using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]
  | mem q hq =>
    obtain ⟨cs, hlen, hcs, rfl⟩ := hq
    rcases cs with _ | ⟨c₁, _ | ⟨c₂, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · obtain ⟨d10, d11, d12, hb1, _⟩ := hcomm_entry (hcs c₁ List.mem_cons_self)
      obtain ⟨d20, d21, d22, _, hc2⟩ := hcomm_entry
        (hcs c₂ (List.mem_cons_of_mem _ List.mem_cons_self))
      have h12 : NonUnitalFreeAlgebra.eval (valCor43 F b c) (c₁ * c₂) = 0 := by
        rw [map_mul]
        obtain ⟨h10, h20, h21⟩ := ut3_lower_zero' (NonUnitalFreeAlgebra.eval (valCor43 F b c) c₁)
        obtain ⟨k10, k20, k21⟩ := ut3_lower_zero' (NonUnitalFreeAlgebra.eval (valCor43 F b c) c₂)
        ext r s
        simp only [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, ZeroMemClass.coe_zero,
          Matrix.zero_apply]
        rcases mul_eq_zero.mp hbc with hb0 | hc0
        · have hb1' := hb1 hb0
          fin_cases r <;> fin_cases s <;>
            simp [d10, d11, d12, d20, d21, d22, h10, h20, h21, k10, k20, k21, hb1']
        · have hc2' := hc2 hc0
          fin_cases r <;> fin_cases s <;>
            simp [d10, d11, d12, d20, d21, d22, h10, h20, h21, k10, k20, k21, hc2']
      cases rest with
      | nil => simpa [neProd_cons_cons] using h12
      | cons c₃ tl =>
        have hsplit : c₁ :: c₂ :: c₃ :: tl = [c₁, c₂] ++ (c₃ :: tl) := rfl
        rw [hsplit, neProd_append_of_ne_nil (by simp) (by simp), map_mul, neProd_cons_cons,
          neProd_singleton, h12, zero_mul]

private theorem iterCommutatorSeq_valCor43_tail {F : Type*} [CommRing F] (u : UT 3 F)
    (ys : List (ℕ × ℕ)) (b c : F) (hge : ∀ p ∈ ys, 1 ≤ p.1) :
    iterCommutatorSeq u (ys.map fun p ↦ (valCor43 F b c (.y p.1), p.2)) =
      if ∀ p ∈ ys, p.2 = 0 then u else 0 := by
  have hiter_zero : ∀ (M : UT 3 F) (s : ℕ),
      iterCommutator M (0 : UT 3 F) s = if s = 0 then M else 0 := fun M s ↦ by
    cases s <;> simp [iterCommutator_succ]
  induction ys generalizing u with
  | nil => simp
  | cons hd tl ih =>
    have hhd : 1 ≤ hd.1 := hge hd List.mem_cons_self
    have hval0 : valCor43 F b c (.y hd.1) = 0 := by
      obtain ⟨n, h⟩ := Nat.exists_eq_add_of_le' hhd; rw [h]; rfl
    simp only [List.map_cons, iterCommutatorSeq_cons, hval0, hiter_zero]
    by_cases h0 : hd.2 = 0
    · simp only [h0, ↓reduceIte, ih u (fun p hp ↦ hge p (List.mem_cons_of_mem _ hp))]
      by_cases htl : ∀ p ∈ tl, p.2 = 0
      · have hall : ∀ p ∈ hd :: tl, p.2 = 0 := fun p hp ↦
          (List.mem_cons.mp hp).elim (fun h ↦ h ▸ h0) (htl p)
        rw [ite_eq_left htl, ite_eq_left hall]
      · have hnot : ¬ ∀ p ∈ hd :: tl, p.2 = 0 := fun hall ↦
          htl fun p hp ↦ hall p (List.mem_cons_of_mem _ hp)
        rw [ite_eq_right htl, ite_eq_right hnot]
    · have hnot : ¬ ∀ p ∈ hd :: tl, p.2 = 0 := fun hall ↦ h0 (hall hd List.mem_cons_self)
      simp only [h0, ↓reduceIte, iterCommutatorSeq_zero_left, hnot]

private theorem iterCommutator_e01_valCor43 {F : Type*} [CommRing F] (b c : F) (s : ℕ) :
    iterCommutator (elemMat F (0 : Fin 3) 1 (by decide)) (valCor43 F b c (.y 0)) s =
      b ^ s • elemMat F 0 1 (by decide) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [iterCommutator_succ, ih, lieBracket_smul_left]
    have h1 : lieBracket (elemMat F (0 : Fin 3) 1 (by decide)) (valCor43 F b c (.y 0)) =
        b • elemMat F 0 1 (by decide) := by
      rw [lieBracket_def]; dsimp [valCor43]
      ext r t; fin_cases r <;> fin_cases t <;> simp [Matrix.mul_apply, Matrix.single]
    rw [h1, smul_smul, pow_succ]

private theorem iterCommutator_e12_valCor43 {F : Type*} [CommRing F] (b c : F) (s : ℕ) :
    iterCommutator (elemMat F (1 : Fin 3) 2 (by decide)) (valCor43 F b c (.y 0)) s =
      c ^ s • elemMat F 1 2 (by decide) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [iterCommutator_succ, ih, lieBracket_smul_left]
    have h1 : lieBracket (elemMat F (1 : Fin 3) 2 (by decide)) (valCor43 F b c (.y 0)) =
        c • elemMat F 1 2 (by decide) := by
      rw [lieBracket_def]; dsimp [valCor43]
      ext r t; fin_cases r <;> fin_cases t <;> simp [Matrix.mul_apply, Matrix.single]
    rw [h1, smul_smul, pow_succ]

/-- **Counterexample to the single-bracket claim for $Z$-degree-$2$ commutators modulo $N$**:
for `p = varCommutator F [.z 0, .z 1, .y 0]`, over every finite field `F`, no scalar `α : F`,
indices `j, k, m : ℕ`, exponents `ss : List ℕ` (`ss.length = m`, `∀ s ∈ ss, s < |F|`), and
`g` in the `F`-span of products of at least two variable commutators make
`p - (α • lieBracket (zYIterComm F j ((List.range m).zip ss)) (of (.z k)) + g)` belong to
`superId F (ut3GradingB F)` (nor to `idealN F`). -/
theorem not_single_zYIterComm_z_mod_idealN {F : Type*} [Field F] [Fintype F]
    (α : F) (j k m : ℕ) {ss : List ℕ}
    (_hss_len : ss.length = m) (_hss_lt : ∀ s ∈ ss, s < Fintype.card F)
    {g : NonUnitalFreeAlgebra F SuperVar}
    (hg : g ∈ Submodule.span F
      {q : NonUnitalFreeAlgebra F SuperVar |
        ∃ cs : List (NonUnitalFreeAlgebra F SuperVar),
          2 ≤ cs.length ∧ (∀ c ∈ cs, IsVarCommutator F c) ∧ q = neProd cs}) :
    varCommutator F [.z 0, .z 1, .y 0] -
        (α • lieBracket (zYIterComm F j ((List.range m).zip ss)) (NonUnitalFreeAlgebra.of (.z k)) +
          g) ∉ superId F (ut3GradingB F) ∧
    varCommutator F [.z 0, .z 1, .y 0] -
        (α • lieBracket (zYIterComm F j ((List.range m).zip ss)) (NonUnitalFreeAlgebra.of (.z k)) +
          g) ∉ idealN F := by
  classical
  suffices hnot_id : varCommutator F [.z 0, .z 1, .y 0] -
      (α • lieBracket (zYIterComm F j ((List.range m).zip ss)) (NonUnitalFreeAlgebra.of (.z k)) +
        g) ∉ superId F (ut3GradingB F) from
    ⟨hnot_id, fun hN ↦ hnot_id (idealN_le_superId F hN)⟩
  intro hid
  have hp_eval : ∀ b c : F,
      NonUnitalFreeAlgebra.eval (valCor43 F b c) (varCommutator F [.z 0, .z 1, .y 0]) =
        (b + c) • elemMat F 0 2 (by decide) := fun b c ↦ by
    simp only [varCommutator_def, List.foldl_cons, List.foldl_nil, map_sub, map_mul,
      NonUnitalFreeAlgebra.eval_of, valCor43]
    ext r s
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
    fin_cases r <;> fin_cases s <;> simp [Matrix.single]
  let ys := (List.range m).zip ss
  have htail_ge1 : ∀ p ∈ ys.tail, 1 ≤ p.1 := by
    cases m with
    | zero => simp [ys]
    | succ m' =>
      cases ss with
      | nil => simp [ys]
      | cons s₀ ss' =>
        simp only [ys, List.range_eq_range', List.range'_succ, List.zip_cons_cons, List.tail_cons]
        intro p hp
        have hp1 := (List.of_mem_zip hp).1
        rw [List.mem_range'] at hp1; omega
  have heval_eq : ∀ b c : F, b * c = 0 →
      (b + c) • elemMat F 0 2 (by decide) =
        α • lieBracket (NonUnitalFreeAlgebra.eval (valCor43 F b c) (zYIterComm F j ys))
          (valCor43 F b c (.z k)) := fun b c hbc ↦ by
    have h0 := hid (valCor43 F b c) (isSuperValuation_valCor43 b c)
    rw [map_sub, map_add, map_smul, map_lieBracket, NonUnitalFreeAlgebra.eval_of,
      hp_eval, eval_valCor43_commProd_eq_zero hbc hg, add_zero] at h0
    exact sub_eq_zero.mp h0
  have h00 := heval_eq 0 0 (mul_zero 0)
  have h10 := heval_eq 1 0 (mul_zero 1)
  have h01 := heval_eq 0 1 (zero_mul 1)
  have h02_ne : ∀ (x : F), x • elemMat F (0 : Fin 3) 2 (by decide) = 0 → x = 0 := fun x hx ↦ by
    simpa [Matrix.single] using congrArg (fun M : UT 3 F ↦ M.1 0 2) hx
  have h10_nz : α • lieBracket (NonUnitalFreeAlgebra.eval (valCor43 F 1 0) (zYIterComm F j ys))
      (valCor43 F 1 0 (.z k)) ≠ 0 := by
    rw [← h10, add_zero, one_smul]
    intro hz; exact one_ne_zero (h02_ne 1 (by simpa using hz))
  have h01_nz : α • lieBracket (NonUnitalFreeAlgebra.eval (valCor43 F 0 1) (zYIterComm F j ys))
      (valCor43 F 0 1 (.z k)) ≠ 0 := by
    rw [← h01, zero_add, one_smul]
    intro hz; exact one_ne_zero (h02_ne 1 (by simpa using hz))
  have hzy_form : ∀ b c : F,
      NonUnitalFreeAlgebra.eval (valCor43 F b c) (zYIterComm F j ys) =
        iterCommutatorSeq (valCor43 F b c (.z j))
          (ys.map fun p ↦ (valCor43 F b c (.y p.1), p.2)) := by
    intro b c; rw [zYIterComm_def, map_iterCommutatorSeq, NonUnitalFreeAlgebra.eval_of]
    simp [List.map_map, Function.comp_def]
  have hys_eval : ∀ (b c : F) (u : UT 3 F),
      (u = elemMat F 0 1 (by decide) ∨ u = elemMat F 1 2 (by decide)) →
      iterCommutatorSeq u (ys.map fun p ↦ (valCor43 F b c (.y p.1), p.2)) =
        match ys with
        | [] => u
        | (_, s₀) :: tl =>
          if ∀ p ∈ tl, p.2 = 0 then
            (if u = elemMat F 0 1 (by decide) then b ^ s₀ else c ^ s₀) • u
          else 0 := by
    intro b c u hu
    cases hys_eq : ys with
    | nil => simp
    | cons hd tl =>
      have hhd0 : hd.1 = 0 := by
        cases m with
        | zero => simp [ys] at hys_eq
        | succ m' =>
          cases ss with
          | nil => simp [ys] at hys_eq
          | cons s₀ ss' =>
            simp only [ys, List.range_eq_range', List.range'_succ, List.zip_cons_cons,
              List.cons.injEq] at hys_eq
            rw [← hys_eq.1]
      have htl_ge1 : ∀ p ∈ tl, 1 ≤ p.1 := fun p hp ↦ htail_ge1 p (by rw [hys_eq]; exact hp)
      simp only [List.map_cons, iterCommutatorSeq_cons, hhd0]
      rcases hu with rfl | rfl
      · rw [iterCommutator_e01_valCor43, iterCommutatorSeq_valCor43_tail _ tl b c htl_ge1]; simp
      · rw [iterCommutator_e12_valCor43, iterCommutatorSeq_valCor43_tail _ tl b c htl_ge1]
        have hne : elemMat F (1 : Fin 3) 2 (by decide) ≠ elemMat F 0 1 (by decide) := fun h ↦ by
          have h12 := congrArg (fun M : UT 3 F ↦ M.1 1 2) h; simp [Matrix.single] at h12
        simp [hne]
  have hjk_cases : (j = 0 ∧ k = 1) ∨ (j = 1 ∧ k = 0) := by
    rcases j with _ | _ | j'
    · rcases k with _ | _ | k'
      · exfalso; apply h10_nz
        rw [hzy_form, show valCor43 F 1 0 (.z 0) = elemMat F 0 1 (by decide) from rfl,
          hys_eval 1 0 _ (Or.inl rfl)]
        cases hys_eq : ys with
        | nil => rw [lieBracket_self, smul_zero]
        | cons hd tl =>
          dsimp only
          by_cases htl : ∀ p ∈ tl, p.2 = 0
          · rw [ite_eq_left htl, lieBracket_smul_left, lieBracket_self, smul_zero, smul_zero]
          · rw [ite_eq_right htl, lieBracket_zero_left, smul_zero]
      · exact Or.inl ⟨rfl, rfl⟩
      · exfalso; apply h10_nz; simp [valCor43]
    · rcases k with _ | _ | k'
      · exact Or.inr ⟨rfl, rfl⟩
      · exfalso; apply h10_nz
        rw [hzy_form, show valCor43 F 1 0 (.z 1) = elemMat F 1 2 (by decide) from rfl,
          hys_eval 1 0 _ (Or.inr rfl)]
        cases hys_eq : ys with
        | nil => rw [lieBracket_self, smul_zero]
        | cons hd tl =>
          dsimp only
          by_cases htl : ∀ p ∈ tl, p.2 = 0
          · rw [ite_eq_left htl, lieBracket_smul_left, lieBracket_self, smul_zero, smul_zero]
          · rw [ite_eq_right htl, lieBracket_zero_left, smul_zero]
      · exfalso; apply h10_nz; simp [valCor43]
    · exfalso; apply h10_nz; rw [hzy_form]; simp [valCor43]
  have hbrk01 : lieBracket (elemMat F (0 : Fin 3) 1 (by decide)) (elemMat F 1 2 (by decide)) =
      elemMat F 0 2 (by decide) := by
    rw [lieBracket_def, elemMat_mul_elemMat, elemMat_mul_elemMat]; simp
  have hbrk10 : lieBracket (elemMat F (1 : Fin 3) 2 (by decide)) (elemMat F 0 1 (by decide)) =
      -elemMat F 0 2 (by decide) := by rw [lieBracket_anticomm, hbrk01]
  rcases hjk_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hzy_form, show valCor43 F 0 1 (.z 0) = elemMat F 0 1 (by decide) from rfl,
      hys_eval 0 1 _ (Or.inl rfl)] at h01_nz
    rw [hzy_form, show valCor43 F 0 0 (.z 0) = elemMat F 0 1 (by decide) from rfl,
      hys_eval 0 0 _ (Or.inl rfl)] at h00
    cases hys_eq : ys with
    | nil =>
      rw [hys_eq] at h00; dsimp only at h00
      rw [show valCor43 F 0 0 (.z 1) = elemMat F 1 2 (by decide) from rfl,
        hbrk01, add_zero, zero_smul] at h00
      have hα0 : α = 0 := h02_ne α h00.symm
      rw [hα0, zero_smul] at h10_nz; exact h10_nz rfl
    | cons hd tl =>
      rw [hys_eq] at h01_nz h00; dsimp only at h01_nz h00
      by_cases htl : ∀ p ∈ tl, p.2 = 0
      · rw [ite_eq_left htl] at h01_nz h00
        cases hhd2 : hd.2 with
        | zero =>
          simp only [hhd2, ite_true, pow_zero, one_smul, show valCor43 F 0 0 (.z 1) =
            elemMat F 1 2 (by decide) from rfl, hbrk01, add_zero, zero_smul] at h00
          have hα0 : α = 0 := h02_ne α h00.symm
          rw [hα0, zero_smul] at h10_nz; exact h10_nz rfl
        | succ n =>
          simp only [hhd2, ite_true, zero_pow (Nat.succ_ne_zero n), zero_smul,
            lieBracket_zero_left, smul_zero] at h01_nz
          exact h01_nz rfl
      · rw [ite_eq_right htl, lieBracket_zero_left, smul_zero] at h01_nz; exact h01_nz rfl
  · rw [hzy_form, show valCor43 F 1 0 (.z 1) = elemMat F 1 2 (by decide) from rfl,
      hys_eval 1 0 _ (Or.inr rfl)] at h10_nz
    rw [hzy_form, show valCor43 F 0 0 (.z 1) = elemMat F 1 2 (by decide) from rfl,
      hys_eval 0 0 _ (Or.inr rfl)] at h00
    have hne : elemMat F (1 : Fin 3) 2 (by decide) ≠ elemMat F 0 1 (by decide) := fun h ↦ by
      have h12 := congrArg (fun M : UT 3 F ↦ M.1 1 2) h; simp [Matrix.single] at h12
    cases hys_eq : ys with
    | nil =>
      rw [hys_eq] at h00; dsimp only at h00
      rw [show valCor43 F 0 0 (.z 0) = elemMat F 0 1 (by decide) from rfl,
        hbrk10, smul_neg, add_zero, zero_smul] at h00
      have hα0 : α = 0 := neg_eq_zero.mp (h02_ne (-α) (by simpa using h00.symm))
      rw [hα0, zero_smul] at h01_nz; exact h01_nz rfl
    | cons hd tl =>
      rw [hys_eq] at h10_nz h00; dsimp only at h10_nz h00
      simp only [hne, ↓reduceIte] at h10_nz h00
      by_cases htl : ∀ p ∈ tl, p.2 = 0
      · rw [ite_eq_left htl] at h10_nz h00
        cases hhd2 : hd.2 with
        | zero =>
          simp only [hhd2, pow_zero, one_smul, show valCor43 F 0 0 (.z 0) =
            elemMat F 0 1 (by decide) from rfl, hbrk10, smul_neg, add_zero, zero_smul] at h00
          have hα0 : α = 0 := neg_eq_zero.mp (h02_ne (-α) (by simpa using h00.symm))
          rw [hα0, zero_smul] at h01_nz; exact h01_nz rfl
        | succ n =>
          simp only [hhd2, zero_pow (Nat.succ_ne_zero n), zero_smul, lieBracket_zero_left,
            smul_zero] at h10_nz
          exact h10_nz rfl
      · rw [ite_eq_right htl, lieBracket_zero_left, smul_zero] at h10_nz; exact h10_nz rfl

/-- Concrete `ZMod 2` specialization of `not_single_zYIterComm_z_mod_idealN`. -/
theorem not_single_zYIterComm_z_mod_idealN_zmod2 (α : ZMod 2) (j k m : ℕ) {ss : List ℕ}
    (hss_len : ss.length = m) (hss_lt : ∀ s ∈ ss, s < Fintype.card (ZMod 2))
    {g : NonUnitalFreeAlgebra (ZMod 2) SuperVar}
    (hg : g ∈ Submodule.span (ZMod 2)
      {q : NonUnitalFreeAlgebra (ZMod 2) SuperVar |
        ∃ cs : List (NonUnitalFreeAlgebra (ZMod 2) SuperVar),
          2 ≤ cs.length ∧ (∀ c ∈ cs, IsVarCommutator (ZMod 2) c) ∧ q = neProd cs}) :
    varCommutator (ZMod 2) [.z 0, .z 1, .y 0] -
        (α • lieBracket (zYIterComm (ZMod 2) j ((List.range m).zip ss))
            (NonUnitalFreeAlgebra.of (.z k)) + g) ∉ idealN (ZMod 2) :=
  (not_single_zYIterComm_z_mod_idealN α j k m hss_len hss_lt hg).2

private noncomputable def filterZDegOne (F : Type*) [CommRing F] :
    NonUnitalFreeAlgebra F SuperVar →ₗ[F] NonUnitalFreeAlgebra F SuperVar :=
  (MonoidAlgebra.coeffLinearEquiv F).symm.toLinearMap.comp
    ((Finsupp.llift (FreeSemigroup SuperVar →₀ F) F F (FreeSemigroup SuperVar)
      fun w : FreeSemigroup SuperVar ↦
        if zDegSemigroup w = 1 then Finsupp.single w (1 : F) else 0).comp
      (MonoidAlgebra.coeffLinearEquiv F).toLinearMap)

private theorem filterZDegOne_hom {F : Type*} [CommRing F]
    {f : NonUnitalFreeAlgebra F SuperVar} {d : ℕ}
    (hf : ∀ w, f.coeff w ≠ 0 → zDegSemigroup w = d) :
    filterZDegOne F f = if d = 1 then f else 0 := by
  have hsingle : ∀ (w : FreeSemigroup SuperVar) (r : F),
      filterZDegOne F (MonoidAlgebra.single w r) =
        if zDegSemigroup w = 1 then MonoidAlgebra.single w r else 0 := fun w r ↦ by
    have hs : (MonoidAlgebra.coeffLinearEquiv F) (MonoidAlgebra.single w r) =
        Finsupp.single w r := by ext x; simp [MonoidAlgebra.coeff_single]
    rw [filterZDegOne, LinearMap.comp_apply,
      LinearMap.comp_apply (g := (MonoidAlgebra.coeffLinearEquiv F).toLinearMap),
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_coe, hs, Finsupp.llift_apply,
      Finsupp.lift_apply, Finsupp.sum_single_index (by simp)]
    split_ifs <;> simp [Finsupp.smul_single]
  have hsum : f = ∑ w ∈ f.coeff.support, MonoidAlgebra.single w (f.coeff w) := by
    ext x; rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hx : x ∈ f.coeff.support
    · rw [Finset.sum_eq_single x (fun y _ hyx ↦ by simp [MonoidAlgebra.coeff_single, hyx])
        (fun h ↦ absurd hx h)]; simp
    · rw [Finset.sum_eq_zero fun y hy ↦ by
        have hyx : y ≠ x := fun h ↦ hx (h ▸ hy); simp [MonoidAlgebra.coeff_single, hyx]]
      exact Finsupp.notMem_support_iff.mp hx
  conv_lhs => rw [hsum]
  rw [map_sum]
  split_ifs with hd
  · subst hd; conv_rhs => rw [hsum]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [hsingle, ite_eq_left (hf w (Finsupp.mem_support_iff.mp hw))]
  · refine Finset.sum_eq_zero fun w hw ↦ ?_
    rw [hsingle, ite_eq_right (by rw [hf w (Finsupp.mem_support_iff.mp hw)]; exact hd)]

private theorem exists_varCommList_of_ordered {F : Type*} [CommRing F] :
    ∀ cs : List (NonUnitalFreeAlgebra F SuperVar), (∀ c ∈ cs, IsOrderedVarCommutator F c) →
      ∃ ls : List (List SuperVar),
        ls.length = cs.length ∧ (∀ l ∈ ls, 2 ≤ l.length) ∧ ls.map (varCommutator F) = cs
  | [], _ => ⟨[], rfl, by simp, rfl⟩
  | c :: rest, hcs => by
    obtain ⟨l, hl, rfl⟩ := (hcs c List.mem_cons_self).isVarCommutator
    obtain ⟨ls', hlen', h2', hmap'⟩ :=
      exists_varCommList_of_ordered rest (fun x hx ↦ hcs x (List.mem_cons_of_mem _ hx))
    exact ⟨l :: ls', by simp [hlen'], fun x hx ↦ (List.mem_cons.mp hx).elim
      (fun h ↦ h ▸ hl) (h2' x), by simp [hmap']⟩

private theorem lieBracket_neProd_list_mem_zDeg_two {F : Type*} [CommRing F]
    (ls : List (List SuperVar)) (hlen : 2 ≤ ls.length) (h2 : ∀ l ∈ ls, 2 ≤ l.length)
    (hcnt : ls.flatten.countP SuperVar.isZ = 1) (k : ℕ) :
    lieBracket (neProd (ls.map (varCommutator F))) (NonUnitalFreeAlgebra.of (.z k)) ∈
      Submodule.span F
        {q : NonUnitalFreeAlgebra F SuperVar |
          ∃ cs : List (NonUnitalFreeAlgebra F SuperVar),
            2 ≤ cs.length ∧ (∀ c ∈ cs, IsVarCommutator F c) ∧
            (∀ w, q.coeff w ≠ 0 → zDegSemigroup w = 2) ∧ q = neProd cs} := by
  let S₂ : Submodule F (NonUnitalFreeAlgebra F SuperVar) :=
    Submodule.span F
      {q : NonUnitalFreeAlgebra F SuperVar |
        ∃ cs : List (NonUnitalFreeAlgebra F SuperVar),
          2 ≤ cs.length ∧ (∀ c ∈ cs, IsVarCommutator F c) ∧
          (∀ w, q.coeff w ≠ 0 → zDegSemigroup w = 2) ∧ q = neProd cs}
  change _ ∈ S₂
  have hgen : ∀ (es : List (List SuperVar)), es ≠ [] → (∀ l ∈ es, 2 ≤ l.length) →
      ∃ terms : List (List (List SuperVar)),
        (∀ t ∈ terms, t.length = es.length ∧ (∀ l ∈ t, 2 ≤ l.length) ∧
          t.flatten.countP SuperVar.isZ = es.flatten.countP SuperVar.isZ + 1) ∧
        lieBracket (neProd (es.map (varCommutator F))) (NonUnitalFreeAlgebra.of (.z k)) =
          (terms.map fun t ↦ neProd (t.map (varCommutator F))).sum := by
    intro es; induction es with
    | nil => intro h; contradiction
    | cons l₁ rest ih =>
      intro _ hall
      have hl₁ : 2 ≤ l₁.length := hall l₁ List.mem_cons_self
      have hl₁_ne : l₁ ≠ [] := fun h ↦ by simp [h] at hl₁
      have hbr1 : lieBracket (varCommutator F l₁) (NonUnitalFreeAlgebra.of (.z k)) =
          varCommutator F (l₁ ++ [.z k]) := by
        rw [varCommutator_append_singleton F hl₁_ne (.z k), lieBracket_def]
      cases rest with
      | nil =>
        refine ⟨[[l₁ ++ [.z k]]], fun t ht ↦ ?_, by simp [hbr1]⟩
        rw [List.mem_singleton.mp ht]
        refine ⟨rfl, fun l hl ↦ ?_, by simp [List.countP_append]⟩
        rw [List.mem_singleton.mp hl]; simp; omega
      | cons l₂ tl =>
        obtain ⟨terms', hterms', hsum'⟩ := ih (List.cons_ne_nil _ _)
          (fun l hl ↦ hall l (List.mem_cons_of_mem _ hl))
        refine ⟨((l₁ ++ [.z k]) :: l₂ :: tl) :: terms'.map (l₁ :: ·), fun t ht ↦ ?_, ?_⟩
        · rcases List.mem_cons.mp ht with rfl | ht'
          · refine ⟨rfl, fun l hl ↦ ?_, ?_⟩
            · rcases List.mem_cons.mp hl with rfl | hl'
              · simp; omega
              · exact hall l (List.mem_cons_of_mem _ hl')
            · simp only [List.flatten_cons, List.countP_append, List.countP_cons,
                List.countP_nil, SuperVar.isZ_z, ↓reduceIte]; omega
          · obtain ⟨t', ht'_mem, rfl⟩ := List.mem_map.mp ht'
            obtain ⟨htlen, ht2, htcnt⟩ := hterms' t' ht'_mem
            refine ⟨by simp [htlen], fun l hl ↦ ?_, ?_⟩
            · rcases List.mem_cons.mp hl with rfl | hl'
              · exact hl₁
              · exact ht2 l hl'
            · simp only [List.flatten_cons, List.countP_append, htcnt]; omega
        · rw [List.map_cons, List.map_cons, neProd_cons_cons, ← List.map_cons,
            lieBracket_mul_left, hbr1, hsum']
          simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
            neProd_cons_cons]
          have hmul_sum : ∀ ts : List (List (List SuperVar)),
              (∀ t ∈ ts, t ≠ []) →
              varCommutator F l₁ * (ts.map fun t ↦ neProd (t.map (varCommutator F))).sum =
                (ts.map fun t ↦ neProd (varCommutator F l₁ :: t.map (varCommutator F))).sum := by
            intro ts; induction ts with
            | nil => intro _; simp
            | cons t ts' iht =>
              intro hne
              cases t with
              | nil => exact absurd rfl (hne [] List.mem_cons_self)
              | cons a as =>
                simp only [List.map_cons, List.sum_cons, mul_add, neProd_cons_cons]
                rw [iht fun u hu ↦ hne u (List.mem_cons_of_mem _ hu)]
          rw [hmul_sum terms' (fun t ht hnil ↦ by
            have := (hterms' t ht).1; simp [hnil] at this), add_comm]
  obtain ⟨terms, hterms, heq⟩ := hgen ls (fun h ↦ by simp [h] at hlen) h2
  rw [heq]
  have hsum_mem : ∀ ts : List (List (List SuperVar)),
      (∀ t ∈ ts, t.length = ls.length ∧ (∀ l ∈ t, 2 ≤ l.length) ∧
        t.flatten.countP SuperVar.isZ = ls.flatten.countP SuperVar.isZ + 1) →
      (ts.map fun t ↦ neProd (t.map (varCommutator F))).sum ∈ S₂ := by
    intro ts; induction ts with
    | nil => intro _; exact Submodule.zero_mem _
    | cons t ts' iht =>
      intro hts
      obtain ⟨htlen, ht2, htcnt⟩ := hts t List.mem_cons_self
      rw [List.map_cons, List.sum_cons]
      refine add_mem ?_ (iht fun u hu ↦ hts u (List.mem_cons_of_mem _ hu))
      refine Submodule.subset_span ⟨t.map (varCommutator F), by simp [htlen, hlen], ?_, ?_, rfl⟩
      · intro c hc; obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc; exact ⟨l, ht2 l hl, rfl⟩
      · intro w hw; rw [coeff_neProd_varComm_zDeg t hw, htcnt, hcnt]
  exact hsum_mem terms hterms

private theorem lieBracket_zDeg_one_span_mem {F : Type*} [CommRing F]
    {g : NonUnitalFreeAlgebra F SuperVar}
    (hg : g ∈ Submodule.span F
      {q : NonUnitalFreeAlgebra F SuperVar |
        ∃ cs : List (NonUnitalFreeAlgebra F SuperVar),
          2 ≤ cs.length ∧ (∀ c ∈ cs, IsOrderedVarCommutator F c) ∧ q = neProd cs})
    (hdeg : ∀ w, g.coeff w ≠ 0 → zDegSemigroup w = 1) (k : ℕ) :
    lieBracket g (NonUnitalFreeAlgebra.of (.z k)) ∈
      Submodule.span F
        {q : NonUnitalFreeAlgebra F SuperVar |
          ∃ cs : List (NonUnitalFreeAlgebra F SuperVar),
            2 ≤ cs.length ∧ (∀ c ∈ cs, IsVarCommutator F c) ∧
            (∀ w, q.coeff w ≠ 0 → zDegSemigroup w = 2) ∧ q = neProd cs} := by
  have hfg : filterZDegOne F g = g := by simpa using filterZDegOne_hom hdeg
  rw [← hfg]; clear hdeg hfg
  induction hg using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, lieBracket_add_left]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul, lieBracket_smul_left]; exact Submodule.smul_mem _ r ha
  | mem q hq =>
    obtain ⟨cs, hlen, hcs, rfl⟩ := hq
    obtain ⟨ls, hls_len, hls_2, hls_map⟩ := exists_varCommList_of_ordered cs hcs
    rw [← hls_map, filterZDegOne_hom (fun _ hw ↦ coeff_neProd_varComm_zDeg ls hw)]
    split_ifs with hcnt
    · exact lieBracket_neProd_list_mem_zDeg_two ls (hls_len ▸ hlen) hls_2 hcnt k
    · simp

/-- Every variable commutator `varCommutator F l` (`2 ≤ l.length`) of $Z$-degree `2` belongs to the
sum of:
(1) the `F`-span of brackets `[z_j, y_0^(s_0), ..., y_{m-1}^(s_{m-1}), z_k]` with `ss.length = m`
and `∀ s ∈ ss, s < |F|`,
(2) the `F`-span of products of at least two variable commutators of total $Z$-degree `2`, and
(3) `idealN F`. -/
theorem varCommutator_zDeg_two_mod_idealN {F : Type*} [Field F] [Fintype F]
    {l : List SuperVar} (hl : 2 ≤ l.length) (hz : l.countP SuperVar.isZ = 2) :
    varCommutator F l ∈
      Submodule.span F
        {u : NonUnitalFreeAlgebra F SuperVar |
          ∃ (j k m : ℕ) (ss : List ℕ),
            ss.length = m ∧ (∀ s ∈ ss, s < Fintype.card F) ∧
            u = lieBracket (zYIterComm F j ((List.range m).zip ss))
              (NonUnitalFreeAlgebra.of (.z k))} ⊔
      Submodule.span F
        {q : NonUnitalFreeAlgebra F SuperVar |
          ∃ cs : List (NonUnitalFreeAlgebra F SuperVar),
            2 ≤ cs.length ∧ (∀ c ∈ cs, IsVarCommutator F c) ∧
            (∀ w : FreeSemigroup SuperVar, q.coeff w ≠ 0 → zDegSemigroup w = 2) ∧
            q = neProd cs} ⊔
      idealN F := by
  let S₁ : Submodule F (NonUnitalFreeAlgebra F SuperVar) :=
    Submodule.span F
      {u : NonUnitalFreeAlgebra F SuperVar |
        ∃ (j k m : ℕ) (ss : List ℕ),
          ss.length = m ∧ (∀ s ∈ ss, s < Fintype.card F) ∧
          u = lieBracket (zYIterComm F j ((List.range m).zip ss))
            (NonUnitalFreeAlgebra.of (.z k))}
  let S₂ : Submodule F (NonUnitalFreeAlgebra F SuperVar) :=
    Submodule.span F
      {q : NonUnitalFreeAlgebra F SuperVar |
        ∃ cs : List (NonUnitalFreeAlgebra F SuperVar),
          2 ≤ cs.length ∧ (∀ c ∈ cs, IsVarCommutator F c) ∧
          (∀ w : FreeSemigroup SuperVar, q.coeff w ≠ 0 → zDegSemigroup w = 2) ∧
          q = neProd cs}
  change varCommutator F l ∈ S₁ ⊔ S₂ ⊔ idealN F
  obtain ⟨v, v', hv, hv', heq⟩ := varCommutator_eq_ordered_add_prod F hl
  rw [heq]; clear heq
  have hv'_mem : v' ∈ S₂ := by
    induction hv' using Submodule.span_induction with
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha => exact Submodule.smul_mem _ r ha
    | mem p hp =>
      obtain ⟨k, m, hk, hm_perm, ⟨ls, rfl, hord, rfl, rfl⟩⟩ := hp
      refine Submodule.subset_span ⟨ls.map (varCommutator F), by simp [hk], ?_, ?_, rfl⟩
      · intro c hc; obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hc
        exact ⟨l', (hord l' hl').two_le_length, rfl⟩
      · intro w hw
        rw [coeff_neProd_varComm_zDeg ls hw, hm_perm.countP_eq SuperVar.isZ, hz]
  refine add_mem ?_ (Submodule.mem_sup_left (Submodule.mem_sup_right hv'_mem))
  clear hv' hv'_mem
  induction hv using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha => exact Submodule.smul_mem _ r ha
  | mem p hp =>
    obtain ⟨l', hl'_perm, hl'_ord, rfl⟩ := hp
    have hl'_cnt : l'.countP SuperVar.isZ = 2 := by
      rw [hl'_perm.countP_eq SuperVar.isZ, hz]
    rcases l' with _ | ⟨x₁, _ | ⟨x₂, rest⟩⟩
    · cases hl'_ord
    · cases hl'_ord
    · obtain ⟨_, hpair⟩ := hl'_ord
      cases rest with
      | nil =>
        rcases x₁ with _ | j <;> rcases x₂ with _ | k
        · exfalso; simp at hl'_cnt
        · exfalso; simp [List.countP_cons] at hl'_cnt
        · exfalso; simp [List.countP_cons] at hl'_cnt
        · have hmem : varCommutator F [SuperVar.z j, .z k] ∈ S₁ := by
            refine Submodule.subset_span ⟨j, k, 0, [], rfl, by simp, ?_⟩
            rw [varCommutator_pair, zYIterComm_def, List.range_zero, List.zip_nil_left,
              List.map_nil, iterCommutatorSeq_nil, lieBracket_def]
          exact Submodule.mem_sup_left (Submodule.mem_sup_left hmem)
      | cons x₃ rest' =>
        rcases hrev : (x₂ :: x₃ :: rest').reverse with _ | ⟨last, rev₀⟩
        · have := List.reverse_eq_nil_iff.mp hrev; simp at this
        · have htail_eq : x₂ :: x₃ :: rest' = rev₀.reverse ++ [last] := by
            simpa using congrArg List.reverse hrev
          have hinit_ne : x₁ :: rev₀.reverse ≠ [] := List.cons_ne_nil _ _
          have hrev_ne : rev₀.reverse ≠ [] := fun h ↦ by
            rw [h, List.nil_append] at htail_eq; cases htail_eq
          have hinit_len : 2 ≤ (x₁ :: rev₀.reverse).length := by
            cases hrr : rev₀.reverse with
            | nil => exact absurd hrr hrev_ne
            | cons _ _ => simp
          have hlast_z : ∃ k : ℕ, last = .z k := by
            have hle_last : ∀ u ∈ x₂ :: x₃ :: rest', u ≤ last := by
              rw [htail_eq, List.pairwise_append] at hpair
              intro u hu; rw [htail_eq, List.mem_append] at hu
              rcases hu with hu1 | hu2
              · exact hpair.2.2 u hu1 last List.mem_cons_self
              · rw [List.mem_singleton.mp hu2]
            have hge1 : 1 ≤ (x₂ :: x₃ :: rest').countP SuperVar.isZ := by
              rw [List.countP_cons] at hl'_cnt
              cases x₁ <;> simp at hl'_cnt <;> omega
            obtain ⟨u, hu, huz⟩ := List.countP_pos_iff.mp
              (by omega : 0 < (x₂ :: x₃ :: rest').countP SuperVar.isZ)
            cases u with
            | y _ => simp at huz
            | z m =>
              cases last with
              | y a => exact absurd (hle_last (.z m) hu) (SuperVar.not_z_le_y m a)
              | z k => exact ⟨k, rfl⟩
          obtain ⟨k, rfl⟩ := hlast_z
          have hfull_eq : x₁ :: x₂ :: x₃ :: rest' = (x₁ :: rev₀.reverse) ++ [.z k] := by
            simp [htail_eq]
          have hinit_cnt : (x₁ :: rev₀.reverse).countP SuperVar.isZ = 1 := by
            rw [hfull_eq, List.countP_append, List.countP_singleton] at hl'_cnt
            simp only [SuperVar.isZ_z, ↓reduceIte] at hl'_cnt; omega
          obtain ⟨u, hu_mem, huz⟩ := List.countP_pos_iff.mp
            (by omega : 0 < (x₁ :: rev₀.reverse).countP SuperVar.isZ)
          have hzu : ∃ j : ℕ, u = .z j := by
            cases u with | y _ => simp at huz | z j => exact ⟨j, rfl⟩
          obtain ⟨j, rfl⟩ := hzu
          obtain ⟨α, m, ss, g, _, _, hss_len, hss_lt, hg_span, hg_deg, hmodN⟩ :=
            varCommutator_zDeg_one_mod_idealN (F := F) hinit_len j hinit_cnt hu_mem
          rw [hfull_eq, varCommutator_append_singleton F hinit_ne (.z k), ← lieBracket_def]
          have hbr_N : lieBracket
              (varCommutator F (x₁ :: rev₀.reverse) -
                (α • zYIterComm F j ((List.range m).zip ss) + g))
              (NonUnitalFreeAlgebra.of (.z k)) ∈ idealN F := by
            rw [lieBracket_def]
            exact (idealN F).sub_mem ((isT2Ideal_idealN F).2.1 _ hmodN _)
              ((isT2Ideal_idealN F).1 _ _ hmodN)
          rw [lieBracket_sub_left, lieBracket_add_left, lieBracket_smul_left] at hbr_N
          have h1 : α • lieBracket (zYIterComm F j ((List.range m).zip ss))
              (NonUnitalFreeAlgebra.of (.z k)) ∈ S₁ :=
            Submodule.smul_mem _ α (Submodule.subset_span ⟨j, k, m, ss, hss_len, hss_lt, rfl⟩)
          have h2 : lieBracket g (NonUnitalFreeAlgebra.of (.z k)) ∈ S₂ :=
            lieBracket_zDeg_one_span_mem hg_span hg_deg k
          have htot := add_mem (add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left h1))
            (Submodule.mem_sup_left (Submodule.mem_sup_right h2))) (Submodule.mem_sup_right hbr_N)
          have heq_add :
              α • lieBracket (zYIterComm F j ((List.range m).zip ss))
                  (NonUnitalFreeAlgebra.of (.z k)) +
                lieBracket g (NonUnitalFreeAlgebra.of (.z k)) +
                (lieBracket (varCommutator F (x₁ :: rev₀.reverse))
                    (NonUnitalFreeAlgebra.of (.z k)) -
                  (α • lieBracket (zYIterComm F j ((List.range m).zip ss))
                      (NonUnitalFreeAlgebra.of (.z k)) +
                    lieBracket g (NonUnitalFreeAlgebra.of (.z k)))) =
              lieBracket (varCommutator F (x₁ :: rev₀.reverse))
                (NonUnitalFreeAlgebra.of (.z k)) := by abel
          rwa [heq_add] at htot

end DegreeTwoReductionModN

end Papers.arxiv_2105_03359
