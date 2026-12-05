module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillaume Boisseau, Paweł Sobociński,
   "String Diagrammatic Electrical Circuit Theory", arXiv:2106.07763,
   https://arxiv.org/abs/2106.07763, DOI: https://doi.org/10.4204/EPTCS.372.13. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07763.Circuits

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Impedance Calculus, Closed-Circuit Basics, and Figure 1 Sign Note

This module formalizes Section 3 and Sections 4.0–4.1 of Guillaume Boisseau and Paweł Sobociński,
*String Diagrammatic Electrical Circuit Theory* (`arXiv:2106.07763`, `main.tex:363-797`):

- Impedance representations of basic circuit elements (`main.tex:377-385`).
- **Lemma** (`lem:impedanceProperties`, `main.tex:395-422`): series, parallel, reversal/bend,
  and closed impedance box identities (plus closed-loop impedance).
- **Corollary** (`main.tex:429-464`): directionlessness of resistors, inductors, and capacitors;
  polarity reversal of voltage and current sources.
- **Proposition** (`main.tex:471-489`): series resistors, parallel resistors (graphical formula and
  scalar value), current-source/resistor transformation, and parallel voltage sources.
- **Observation** (`main.tex:614-625`): left and right breaching of generalized impedance boxes,
  ignored-meter identities (`main.tex:724-728`), zeroed controlled-source identities
  (`main.tex:793-797`), and the battery-resistor-ammeter example (`main.tex:647-703`).
- Compiling counterexamples for the literal `i₁ + i₂ + i₃ = 0` Figure 1 sign slip
  (`main.tex:337,343`).
-/

namespace Papers.arxiv_2106_07763

public section

section ImpedanceCalculus

/-! ### Section 3: Impedance representations of basic components (`main.tex:377-385`) -/

/-- A plain wire is represented by the zero impedance `bcounit ; wunit` (`main.tex:378`). -/
theorem wire_semEq_impedance :
    SemEq EECirc.wire (.impedanceBox (.comp .bcounit .wunit)) := by
  ext ⟨u, v⟩
  rw [mem_eval_wire, mem_eval_impedanceBox, mem_eval_comp]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h1, Fin.elim0, mem_eval_bcounit.mpr trivial, mem_eval_wunit.mpr (by simp [h0])⟩
  · rintro ⟨h1, _, _, h0⟩
    rw [mem_eval_wunit] at h0
    exact ⟨(sub_eq_zero.mp h0).symm, h1⟩

/-- A voltage source is represented by `bcounit ; const V` (`main.tex:379`). -/
theorem vsource_semEq_impedance (V : ℝ) :
    SemEq (.vsource V) (.impedanceBox (.comp .bcounit (.const (RatFunc.C V)))) := by
  ext ⟨u, v⟩
  rw [mem_eval_vsource, mem_eval_impedanceBox, mem_eval_comp]
  constructor
  · rintro ⟨hi, hv⟩
    exact ⟨hi, Fin.elim0, mem_eval_bcounit.mpr trivial, mem_eval_const.mpr hv⟩
  · rintro ⟨hi, _, _, hv⟩
    exact ⟨hi, mem_eval_const.mp hv⟩

/-- A current source is represented by `shift1 (-I) ; wcounit ; bunit` (`main.tex:380`). -/
theorem csource_semEq_impedance (I : ℝ) :
    SemEq (.csource I)
      (.impedanceBox (.comp (GAA.shift1 (-RatFunc.C I)) (.comp .wcounit .bunit))) := by
  ext ⟨u, v⟩
  rw [mem_eval_csource, mem_eval_impedanceBox, mem_eval_comp]
  constructor
  · rintro ⟨hi, hI⟩
    refine ⟨hi, vec1 0, ?_, ?_⟩
    · rw [GAA.mem_eval_shift1]; simp [hI]
    · rw [mem_eval_comp]
      exact ⟨Fin.elim0, mem_eval_wcounit.mpr rfl, mem_eval_bunit.mpr trivial⟩
  · rintro ⟨hi, w, hw1, hw2⟩
    rw [GAA.mem_eval_shift1] at hw1
    rw [mem_eval_comp] at hw2
    rcases hw2 with ⟨_, hz1, _⟩
    rw [mem_eval_wcounit] at hz1
    have h0 : u 1 + -RatFunc.C I = 0 := by simpa [hz1] using hw1.symm
    exact ⟨hi, by linear_combination h0⟩

/-- A resistor is represented by `scalar R` (`main.tex:382`). -/
theorem resistor_semEq_impedance (R : NNReal) :
    SemEq (.resistor R) (.impedanceBox (.scalar (RatFunc.C (R : ℝ)))) := by
  ext ⟨u, v⟩
  rw [mem_eval_resistor, mem_eval_impedanceBox, mem_eval_scalar]
  rfl

/-- An inductor is represented by `scalar (L * X)` (`main.tex:383`). -/
theorem inductor_semEq_impedance (L : NNReal) :
    SemEq (.inductor L) (.impedanceBox (.scalar (RatFunc.C (L : ℝ) * RatFunc.X))) := by
  ext ⟨u, v⟩
  rw [mem_eval_inductor, mem_eval_impedanceBox, mem_eval_scalar]
  rfl

/-- A capacitor is represented by `coscalar (C * X)` (`main.tex:384`). -/
theorem capacitor_semEq_impedance (C : NNReal) :
    SemEq (.capacitor C) (.impedanceBox (.coscalar (RatFunc.C (C : ℝ) * RatFunc.X))) := by
  ext ⟨u, v⟩
  rw [mem_eval_capacitor, mem_eval_impedanceBox, mem_eval_coscalar]
  rfl

/-! ### Lemma `lem:impedanceProperties` (`main.tex:395-422`) -/

/-- **Lemma `lem:impedanceProperties` (i)** (`main.tex:397-400`): series composition of impedance
boxes corresponds to `bcomult ; (c₁ ⊕ c₂) ; wmult`. -/
theorem impedance_series (c₁ c₂ : GAA (RatFunc ℝ) 1 1) :
    SemEq (.comp (.impedanceBox c₁) (.impedanceBox c₂))
      (.impedanceBox (.comp .bcomult (.comp (.tensor c₁ c₂) .wmult))) := by
  ext ⟨u, v⟩
  rw [mem_eval_circ_comp, mem_eval_impedanceBox]
  simp only [mem_eval_comp, mem_eval_bcomult]
  constructor
  · rintro ⟨w, hw₁, hw₂⟩
    rw [mem_eval_impedanceBox] at hw₁ hw₂
    obtain ⟨hi₁, hc₁⟩ := hw₁
    obtain ⟨hi₂, hc₂⟩ := hw₂
    refine ⟨hi₁.trans hi₂, vec2 (u 1) (u 1), ⟨rfl, rfl⟩, vec2 (w 0 - u 0) (v 0 - w 0), ?_, ?_⟩
    · rw [mem_eval_tensor (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)]
      exact ⟨by simpa [vecLeft_vec2] using hc₁, by simpa [vecRight_vec2, hi₁] using hc₂⟩
    · rw [mem_eval_wmult]
      simp only [vec1_apply, vec2_zero, vec2_one]; ring
  · rintro ⟨hi, z₁, ⟨hz10, hz11⟩, z₂, ht, hsum⟩
    rw [mem_eval_tensor (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)] at ht
    rw [mem_eval_wmult] at hsum
    obtain ⟨hc₁, hc₂⟩ := ht
    refine ⟨vec2 (u 0 + z₂ 0) (u 1), ?_, ?_⟩
    · rw [mem_eval_impedanceBox]
      simp only [vec2_zero, vec2_one]
      refine ⟨trivial, ?_⟩
      have h1 : vecLeft (m := 1) (n := 1) z₁ = vec1 (u 1) := by ext i; fin_cases i; exact hz10
      have h2 : vecLeft (m := 1) (n := 1) z₂ = vec1 (u 0 + z₂ 0 - u 0) := by
        ext i; fin_cases i; simp [vecLeft_apply]
      rw [← h1, ← h2]
      exact hc₁
    · rw [mem_eval_impedanceBox]
      simp only [vec2_zero, vec2_one]
      refine ⟨hi, ?_⟩
      have h1 : vecRight (m := 1) (n := 1) z₁ = vec1 (u 1) := by ext i; fin_cases i; exact hz11
      have h2 : vecRight (m := 1) (n := 1) z₂ = vec1 (v 0 - (u 0 + z₂ 0)) := by
        ext i; fin_cases i
        have hsum' : v 0 - u 0 = z₂ 0 + z₂ 1 := hsum
        dsimp [vecRight_apply, vec1_apply]
        linear_combination -hsum'
      rw [← h1, ← h2]
      exact hc₂

/-- **Lemma `lem:impedanceProperties` (ii)** (`main.tex:402-405`): parallel composition of
impedance boxes corresponds to `wcomult ; (c₁ ⊕ c₂) ; bmult`. -/
theorem impedance_parallel (c₁ c₂ : GAA (RatFunc ℝ) 1 1) :
    SemEq (.par (.impedanceBox c₁) (.impedanceBox c₂))
      (.impedanceBox (.comp .wcomult (.comp (.tensor c₁ c₂) .bmult))) := by
  ext ⟨u, v⟩
  rw [mem_eval_par, mem_eval_impedanceBox]
  simp only [mem_eval_comp, mem_eval_wcomult]
  constructor
  · rintro ⟨i₁, i₂, j₁, j₂, hu, hv, h1, h2⟩
    rw [mem_eval_impedanceBox] at h1 h2
    simp only [vec2_zero, vec2_one] at h1 h2
    obtain ⟨hj1, hc1⟩ := h1
    obtain ⟨hj2, hc2⟩ := h2
    have hi : u 1 = v 1 := by rw [hu, hv, ← hj1, ← hj2]
    refine ⟨hi, vec2 i₁ i₂, hu, vec2 (v 0 - u 0) (v 0 - u 0), ?_, ?_⟩
    · rw [mem_eval_tensor (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)]
      exact ⟨by simpa [vecLeft_vec2] using hc1, by simpa [vecRight_vec2] using hc2⟩
    · rw [mem_eval_bmult]
      exact ⟨rfl, rfl⟩
  · rintro ⟨hi, z₁, hz1, z₂, ht, hbm⟩
    rw [mem_eval_tensor (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1)] at ht
    rw [mem_eval_bmult] at hbm
    obtain ⟨hc1, hc2⟩ := ht
    obtain ⟨hz20, hz21⟩ := hbm
    refine ⟨z₁ 0, z₁ 1, z₁ 0, z₁ 1, hz1, hi.symm.trans hz1, ?_, ?_⟩
    · rw [mem_eval_impedanceBox]
      simp only [vec2_zero, vec2_one]
      refine ⟨trivial, ?_⟩
      have hL1 : vecLeft (m := 1) (n := 1) z₁ = vec1 (z₁ 0) := by ext i; fin_cases i; rfl
      have hL2 : vecLeft (m := 1) (n := 1) z₂ = vec1 (v 0 - u 0) := by
        ext i; fin_cases i; exact hz20
      rw [← hL1, ← hL2]
      exact hc1
    · rw [mem_eval_impedanceBox]
      simp only [vec2_zero, vec2_one]
      refine ⟨trivial, ?_⟩
      have hR1 : vecRight (m := 1) (n := 1) z₁ = vec1 (z₁ 1) := by ext i; fin_cases i; rfl
      have hR2 : vecRight (m := 1) (n := 1) z₂ = vec1 (v 0 - u 0) := by
        ext i; fin_cases i; exact hz21
      rw [← hR1, ← hR2]
      exact hc2

/-- **Lemma `lem:impedanceProperties` (iii)** (`main.tex:407-410`): reversing an impedance box
conjugates its inner `GAA` diagram by the antipode `-1`. -/
theorem impedance_bend (c : GAA (RatFunc ℝ) 1 1) :
    SemEq (.bend (.impedanceBox c))
      (.impedanceBox (.comp .antipode (.comp c .antipode))) := by
  ext ⟨u, v⟩
  rw [mem_eval_bend, mem_eval_impedanceBox, mem_eval_impedanceBox]
  simp only [vec2_zero, vec2_one, mem_eval_comp, mem_eval_antipode]
  constructor
  · rintro ⟨hi, hc⟩
    have hi' : u 1 = v 1 := (neg_inj.mp hi).symm
    refine ⟨hi', vec1 (-u 1), rfl, vec1 (u 0 - v 0), ?_, by simp⟩
    simpa [hi'] using hc
  · rintro ⟨hi, z₁, hz₁, z₂, hc, hz₂⟩
    refine ⟨by simp [hi], ?_⟩
    have h1 : z₁ = vec1 (-v 1) := by
      ext i; fin_cases i
      change z₁ 0 = -v 1
      have hz₁' : z₁ 0 = -u 1 := hz₁
      rw [hz₁', hi]
    have h2 : z₂ = vec1 (u 0 - v 0) := by
      ext i; fin_cases i
      change z₂ 0 = u 0 - v 0
      have hz₂' : v 0 - u 0 = -z₂ 0 := hz₂
      linear_combination hz₂'
    rw [← h1, ← h2]
    exact hc

/-- **Lemma `lem:impedanceProperties` (iv)** (`main.tex:412-415`): closing an impedance box with
`circunit` and `circcounit` evaluates to `wunit ; c ; bcounit`. -/
theorem impedance_closed (c : GAA (RatFunc ℝ) 1 1) :
    (EECirc.closed (.impedanceBox c)).eval =
      (GAA.comp .wunit (.comp c .bcounit)).eval := by
  ext ⟨u, v⟩
  rw [mem_eval_closed]
  simp only [mem_eval_comp, mem_eval_wunit, mem_eval_bcounit, and_true]
  constructor
  · rintro ⟨φ₁, φ₂, h⟩
    rw [mem_eval_impedanceBox] at h
    simp only [vec2_zero, vec2_one] at h
    exact ⟨vec1 0, rfl, vec1 (φ₂ - φ₁), h.2⟩
  · rintro ⟨z₁, hz₁, z₂, hc⟩
    refine ⟨0, z₂ 0, mem_eval_impedanceBox c |>.mpr ?_⟩
    simp only [vec2_zero, vec2_one]
    refine ⟨trivial, ?_⟩
    have h1 : z₁ = vec1 0 := by ext i; fin_cases i; exact hz₁
    have h2 : z₂ = vec1 (z₂ 0 - 0) := by ext i; fin_cases i; simp
    rw [← h1, ← h2]
    exact hc

/-- Closing an impedance box in a wire loop (`cup ; (wire ⊕ imp c) ; cap`) evaluates to
`bunit ; c ; wcounit` (`main.tex:418-420`, `main.tex:698-702`). -/
theorem impedance_loop (c : GAA (RatFunc ℝ) 1 1) :
    (EECirc.loop (.impedanceBox c)).eval =
      (GAA.comp .bunit (.comp c .wcounit)).eval := by
  ext ⟨u, v⟩
  rw [mem_eval_loop]
  simp only [mem_eval_comp, mem_eval_bunit, mem_eval_wcounit, true_and]
  constructor
  · rintro ⟨φ, i, h⟩
    rw [mem_eval_impedanceBox] at h
    simp only [vec2_zero, vec2_one] at h
    refine ⟨vec1 i, vec1 0, ?_, rfl⟩
    simpa using h.2
  · rintro ⟨z₁, z₂, hc, hz₂⟩
    refine ⟨0, z₁ 0, mem_eval_impedanceBox c |>.mpr ?_⟩
    simp only [vec2_zero, vec2_one]
    refine ⟨trivial, ?_⟩
    have h1 : z₁ = vec1 (z₁ 0) := by ext j; fin_cases j; rfl
    have h2 : z₂ = vec1 (0 - 0) := by ext j; fin_cases j; simpa using hz₂
    rw [← h1, ← h2]
    exact hc

/-! ### Corollary (`main.tex:429-464`): Symmetries of Basic Circuit Elements -/

/-- **Corollary (i)** (`main.tex:431-435`): resistors are directionless. -/
theorem bend_resistor (R : NNReal) : SemEq (.bend (.resistor R)) (.resistor R) := by
  ext ⟨u, v⟩
  rw [mem_eval_bend, mem_eval_resistor, mem_eval_resistor]
  simp only [vec2_zero, vec2_one]
  constructor
  · rintro ⟨hi, hphi⟩
    have hi' : u 1 = v 1 := (neg_inj.mp hi).symm
    exact ⟨hi', by rw [← hi'] at hphi; linear_combination -hphi⟩
  · rintro ⟨hi, hphi⟩
    exact ⟨by simp [hi], by rw [← hi]; linear_combination -hphi⟩

/-- **Corollary (i)** (`main.tex:437-439`): inductors are directionless. -/
theorem bend_inductor (L : NNReal) : SemEq (.bend (.inductor L)) (.inductor L) := by
  ext ⟨u, v⟩
  rw [mem_eval_bend, mem_eval_inductor, mem_eval_inductor]
  simp only [vec2_zero, vec2_one]
  constructor
  · rintro ⟨hi, hphi⟩
    have hi' : u 1 = v 1 := (neg_inj.mp hi).symm
    exact ⟨hi', by rw [← hi'] at hphi; linear_combination -hphi⟩
  · rintro ⟨hi, hphi⟩
    exact ⟨by simp [hi], by rw [← hi]; linear_combination -hphi⟩

/-- **Corollary (i)** (`main.tex:441-443`): capacitors are directionless. -/
theorem bend_capacitor (C : NNReal) : SemEq (.bend (.capacitor C)) (.capacitor C) := by
  ext ⟨u, v⟩
  rw [mem_eval_bend, mem_eval_capacitor, mem_eval_capacitor]
  constructor
  · rintro ⟨hi, hphi⟩
    have hi' : u 1 = v 1 := (neg_inj.mp hi).symm
    exact ⟨hi', by dsimp at hphi; rw [← hi'] at hphi; linear_combination -hphi⟩
  · rintro ⟨hi, hphi⟩
    exact ⟨by simp [hi], by dsimp; rw [← hi]; linear_combination -hphi⟩

/-- **Corollary (ii)** (`main.tex:445-455`): reversing a voltage source flips its polarity. -/
theorem bend_vsource (V : ℝ) : SemEq (.bend (.vsource V)) (.vsource (-V)) := by
  ext ⟨u, v⟩
  rw [mem_eval_bend, mem_eval_vsource, mem_eval_vsource]
  constructor
  · rintro ⟨hi, hphi⟩
    exact ⟨(neg_inj.mp hi).symm, by dsimp at hphi; rw [map_neg]; linear_combination -hphi⟩
  · rintro ⟨hi, hphi⟩
    exact ⟨by simp [hi], by dsimp; rw [map_neg] at hphi; linear_combination -hphi⟩

/-- **Corollary (ii)** (`main.tex:457-461`): reversing a current source flips its polarity. -/
theorem bend_csource (I : ℝ) : SemEq (.bend (.csource I)) (.csource (-I)) := by
  ext ⟨u, v⟩
  rw [mem_eval_bend, mem_eval_csource, mem_eval_csource]
  constructor
  · rintro ⟨hi, hI⟩
    have hi' : u 1 = v 1 := (neg_inj.mp hi).symm
    exact ⟨hi', by dsimp at hI; rw [← hi'] at hI; rw [map_neg]; linear_combination -hI⟩
  · rintro ⟨hi, hI⟩
    exact ⟨by simp [hi], by dsimp; rw [← hi, map_neg] at *; linear_combination -hI⟩

/-! ### Proposition (`main.tex:471-489`): Textbook Circuit Equivalences -/

/-- Graphical series-resistor identity in `GAA` (`main.tex:475-477`):
`bcomult ; (scalar R₁ ⊕ scalar R₂) ; wmult = scalar (R₁ + R₂)`. -/
theorem gla_series_resistors (R₁ R₂ : NNReal) :
    (GAA.comp .bcomult
      (.comp (.tensor (.scalar (RatFunc.C (R₁ : ℝ))) (.scalar (RatFunc.C (R₂ : ℝ)))) .wmult)).eval =
      (GAA.scalar (RatFunc.C ((R₁ + R₂ : NNReal) : ℝ))).eval := by
  ext ⟨u, v⟩
  simp only [mem_eval_comp, mem_eval_bcomult, mem_eval_scalar]
  constructor
  · rintro ⟨z₁, ⟨hz10, hz11⟩, z₂, ht, hsum⟩
    rw [mem_eval_tensor (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1),
      mem_eval_scalar, mem_eval_scalar] at ht
    rw [mem_eval_wmult] at hsum
    have h1' : z₂ 0 = RatFunc.C (R₁ : ℝ) * u 0 := by simpa [vecLeft_apply, hz10] using ht.1
    have h2' : z₂ 1 = RatFunc.C (R₂ : ℝ) * u 0 := by simpa [vecRight_apply, hz11] using ht.2
    rw [hsum, h1', h2', NNReal.coe_add, map_add, add_mul]
  · intro hv
    refine ⟨vec2 (u 0) (u 0), ⟨rfl, rfl⟩,
      vec2 (RatFunc.C (R₁ : ℝ) * u 0) (RatFunc.C (R₂ : ℝ) * u 0), ?_, ?_⟩
    · rw [mem_eval_tensor (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1),
        mem_eval_scalar, mem_eval_scalar]
      exact ⟨rfl, rfl⟩
    · rw [mem_eval_wmult, hv, NNReal.coe_add, map_add, add_mul]
      rfl

/-- **Proposition (i)** (`main.tex:473-477`): two resistors `R₁, R₂` in series equal a single
resistor `R₁ + R₂`. -/
theorem resistors_series (R₁ R₂ : NNReal) :
    SemEq (.comp (.resistor R₁) (.resistor R₂)) (.resistor (R₁ + R₂)) := by
  have h1 := impedance_series (.scalar (RatFunc.C (R₁ : ℝ))) (.scalar (RatFunc.C (R₂ : ℝ)))
  refine semEq_trans (semEq_comp_congr (resistor_semEq_impedance R₁) (resistor_semEq_impedance R₂))
    (semEq_trans h1 ?_)
  ext ⟨u, v⟩
  rw [mem_eval_impedanceBox, mem_eval_resistor, gla_series_resistors, mem_eval_scalar]
  rfl

/-- Graphical parallel-resistor factorization in `GAA` (`main.tex:520-528`):
`wcomult ; (scalar R₁ ⊕ scalar R₂) ; bmult = scalar R₁ ; coscalar (R₁ + R₂) ; scalar R₂`
for ALL `R₁, R₂ : NNReal` (including `R₁ = 0` or `R₂ = 0`). -/
theorem gla_parallel_resistors_factor (R₁ R₂ : NNReal) :
    (GAA.comp .wcomult
      (.comp (.tensor (.scalar (RatFunc.C (R₁ : ℝ))) (.scalar (RatFunc.C (R₂ : ℝ)))) .bmult)).eval =
      (GAA.comp (.scalar (RatFunc.C (R₁ : ℝ)))
        (.comp (.coscalar (RatFunc.C ((R₁ + R₂ : NNReal) : ℝ)))
          (.scalar (RatFunc.C (R₂ : ℝ))))).eval := by
  ext ⟨u, v⟩
  simp only [mem_eval_comp, mem_eval_wcomult, mem_eval_scalar, mem_eval_coscalar]
  constructor
  · rintro ⟨z₁, hz1, z₂, ht, hbm⟩
    rw [mem_eval_tensor (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1),
      mem_eval_scalar, mem_eval_scalar] at ht
    rw [mem_eval_bmult] at hbm
    have h1' : v 0 = RatFunc.C (R₁ : ℝ) * z₁ 0 := by simpa [vecLeft_apply, hbm.1] using ht.1
    have h2' : v 0 = RatFunc.C (R₂ : ℝ) * z₁ 1 := by simpa [vecRight_apply, hbm.2] using ht.2
    refine ⟨vec1 (RatFunc.C (R₁ : ℝ) * u 0), rfl, vec1 (z₁ 1), ?_, h2'⟩
    change RatFunc.C (R₁ : ℝ) * u 0 = RatFunc.C ((R₁ + R₂ : NNReal) : ℝ) * z₁ 1
    rw [hz1, NNReal.coe_add, map_add]
    have hcross : RatFunc.C (R₁ : ℝ) * z₁ 0 = RatFunc.C (R₂ : ℝ) * z₁ 1 := h1'.symm.trans h2'
    linear_combination hcross
  · rintro ⟨w₁, hw1, w₂, hw2, hv⟩
    by_cases hsum : (R₁ + R₂ : NNReal) = 0
    · obtain ⟨hR1, hR2⟩ := add_eq_zero.mp hsum
      subst hR1; subst hR2
      have hv0 : v 0 = 0 := by simpa using hv
      refine ⟨vec2 (u 0) 0, by simp, vec2 0 0, ?_, ?_⟩
      · rw [mem_eval_tensor (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1),
          mem_eval_scalar, mem_eval_scalar]
        exact ⟨by simp [vecLeft_apply], by simp [vecRight_apply]⟩
      · rw [mem_eval_bmult]
        exact ⟨by simp [hv0], by simp [hv0]⟩
    · refine ⟨vec2 (u 0 - w₂ 0) (w₂ 0), by simp, vec2 (v 0) (v 0), ?_, ?_⟩
      · rw [mem_eval_tensor (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 1),
          mem_eval_scalar, mem_eval_scalar]
        refine ⟨?_, hv⟩
        change v 0 = RatFunc.C (R₁ : ℝ) * (u 0 - w₂ 0)
        have hcross : RatFunc.C (R₁ : ℝ) * u 0 =
            (RatFunc.C (R₁ : ℝ) + RatFunc.C (R₂ : ℝ)) * w₂ 0 := by
          rw [← hw1, hw2, NNReal.coe_add, map_add]
        linear_combination hv - hcross
      · rw [mem_eval_bmult]
        exact ⟨rfl, rfl⟩

/-- Effective parallel resistance `R₁ R₂ / (R₁ + R₂)` in `NNReal` (equals `0` when
`R₁ = R₂ = 0`). -/
noncomputable def parallelResistance (R₁ R₂ : NNReal) : NNReal :=
  R₁ * R₂ / (R₁ + R₂)

/-- Graphical parallel-resistor formula equals the scalar `parallelResistance R₁ R₂`
(`main.tex:529-533`). -/
theorem gla_parallel_resistors_scalar (R₁ R₂ : NNReal) :
    (GAA.comp (.scalar (RatFunc.C (R₁ : ℝ)))
      (.comp (.coscalar (RatFunc.C ((R₁ + R₂ : NNReal) : ℝ)))
        (.scalar (RatFunc.C (R₂ : ℝ))))).eval =
      (GAA.scalar (RatFunc.C ((parallelResistance R₁ R₂ : NNReal) : ℝ))).eval := by
  ext ⟨u, v⟩
  simp only [mem_eval_comp, mem_eval_scalar, mem_eval_coscalar]
  by_cases hsum : (R₁ + R₂ : NNReal) = 0
  · obtain ⟨hR1, hR2⟩ := add_eq_zero.mp hsum
    subst hR1; subst hR2
    simp only [parallelResistance, zero_mul, add_zero, zero_div, NNReal.coe_zero, map_zero,
      zero_mul]
    constructor
    · rintro ⟨_, _, _, _, hv⟩; exact hv
    · intro hv; exact ⟨vec1 0, rfl, vec1 0, rfl, hv⟩
  · have hsum_ne : ((R₁ + R₂ : NNReal) : ℝ) ≠ 0 := by
      intro h0; exact hsum (NNReal.coe_injective h0)
    have hCsum_ne : RatFunc.C ((R₁ + R₂ : NNReal) : ℝ) ≠ 0 := by
      intro h0; exact hsum_ne (RatFunc.C_injective (by simpa using h0))
    have hpar : RatFunc.C ((parallelResistance R₁ R₂ : NNReal) : ℝ) =
        RatFunc.C (R₁ : ℝ) * RatFunc.C (R₂ : ℝ) / RatFunc.C ((R₁ + R₂ : NNReal) : ℝ) := by
      simp [parallelResistance, map_div₀, map_mul]
    rw [hpar]
    constructor
    · rintro ⟨w₁, hw1, w₂, hw2, hv⟩
      have hw2' : w₂ 0 = RatFunc.C (R₁ : ℝ) * u 0 / RatFunc.C ((R₁ + R₂ : NNReal) : ℝ) := by
        apply eq_div_of_mul_eq hCsum_ne
        rw [mul_comm, ← hw2, hw1]
      rw [hv, hw2']
      ring
    · intro hv
      refine ⟨vec1 (RatFunc.C (R₁ : ℝ) * u 0), rfl,
        vec1 (RatFunc.C (R₁ : ℝ) * u 0 / RatFunc.C ((R₁ + R₂ : NNReal) : ℝ)), ?_, ?_⟩
      · change RatFunc.C (R₁ : ℝ) * u 0 =
          RatFunc.C ((R₁ + R₂ : NNReal) : ℝ) *
            (RatFunc.C (R₁ : ℝ) * u 0 / RatFunc.C ((R₁ + R₂ : NNReal) : ℝ))
        exact (mul_div_cancel₀ _ hCsum_ne).symm
      · change v 0 = RatFunc.C (R₂ : ℝ) *
          (RatFunc.C (R₁ : ℝ) * u 0 / RatFunc.C ((R₁ + R₂ : NNReal) : ℝ))
        rw [hv]
        ring

/-- **Proposition (ii)** (`main.tex:478-482`): two resistors `R₁, R₂` in parallel equal a single
resistor `R₁ R₂ / (R₁ + R₂)` (uniformly valid including `R₁ = R₂ = 0`). -/
theorem resistors_parallel (R₁ R₂ : NNReal) :
    SemEq (.par (.resistor R₁) (.resistor R₂)) (.resistor (parallelResistance R₁ R₂)) := by
  have h1 := impedance_parallel (.scalar (RatFunc.C (R₁ : ℝ))) (.scalar (RatFunc.C (R₂ : ℝ)))
  refine semEq_trans (semEq_par_congr (resistor_semEq_impedance R₁) (resistor_semEq_impedance R₂))
    (semEq_trans h1 ?_)
  ext ⟨u, v⟩
  rw [mem_eval_impedanceBox, mem_eval_resistor,
    gla_parallel_resistors_factor, gla_parallel_resistors_scalar, mem_eval_scalar]
  rfl

/-- **Proposition (iii)** (`main.tex:483-484`, Norton–Thévenin source transformation):
a current source `I` in parallel with a resistor `R` equals a voltage source `-R * I` in series
with `R`. -/
theorem csource_par_resistor (I : ℝ) (R : NNReal) :
    SemEq (.par (.csource I) (.resistor R))
      (.comp (.vsource (-(R : ℝ) * I)) (.resistor R)) := by
  ext ⟨u, v⟩
  rw [mem_eval_par, mem_eval_circ_comp]
  constructor
  · rintro ⟨i₁, i₂, j₁, j₂, hu, hv, hc, hr⟩
    rw [mem_eval_csource] at hc
    rw [mem_eval_resistor] at hr
    simp only [vec2_zero, vec2_one] at hc hr
    obtain ⟨hj1, hi1⟩ := hc
    obtain ⟨hj2, hphi⟩ := hr
    have hi : u 1 = v 1 := by rw [hu, hv, ← hj1, ← hj2]
    refine ⟨vec2 (u 0 + RatFunc.C (-(R : ℝ) * I)) (u 1), ?_, ?_⟩
    · rw [mem_eval_vsource]
      exact ⟨rfl, by simp⟩
    · rw [mem_eval_resistor]
      refine ⟨hi, ?_⟩
      change v 0 - (u 0 + RatFunc.C (-(R : ℝ) * I)) = RatFunc.C (R : ℝ) * u 1
      have hphi' : v 0 - u 0 = RatFunc.C (R : ℝ) * i₂ := hphi
      rw [hu, hi1, map_mul, map_neg]
      linear_combination hphi'
  · rintro ⟨w, hw1, hw2⟩
    rw [mem_eval_vsource] at hw1
    rw [mem_eval_resistor] at hw2
    obtain ⟨hi1, hphi1⟩ := hw1
    obtain ⟨hi2, hphi2⟩ := hw2
    refine ⟨RatFunc.C I, u 1 - RatFunc.C I, RatFunc.C I, u 1 - RatFunc.C I,
      by ring, by rw [← hi2, ← hi1]; ring, ?_, ?_⟩
    · rw [mem_eval_csource]; exact ⟨rfl, rfl⟩
    · rw [mem_eval_resistor]
      refine ⟨rfl, ?_⟩
      change v 0 - u 0 = RatFunc.C (R : ℝ) * (u 1 - RatFunc.C I)
      rw [map_mul, map_neg] at hphi1
      linear_combination hphi1 + hphi2 - RatFunc.C (R : ℝ) * hi1

/-- **Proposition (iii), opposite current orientation** (`main.tex:483-484`):
a reversed current source `bend (csource I)` in parallel with a resistor `R` equals
`vsource (R * I) ; resistor R`. -/
theorem bend_csource_par_resistor (I : ℝ) (R : NNReal) :
    SemEq (.par (.bend (.csource I)) (.resistor R))
      (.comp (.vsource ((R : ℝ) * I)) (.resistor R)) := by
  have h1 : SemEq (.par (.bend (.csource I)) (.resistor R))
      (.par (.csource (-I)) (.resistor R)) :=
    semEq_par_congr (bend_csource I) (semEq_refl _)
  refine semEq_trans h1 ?_
  have h2 := csource_par_resistor (-I) R
  have hneg : -(R : ℝ) * -I = (R : ℝ) * I := by ring
  simpa [hneg] using h2

/-- **Proposition (iv), equal case** (`main.tex:485-486`): two voltage sources of equal voltage `V`
in parallel equal a single voltage source `V`. -/
theorem vsources_parallel_eq (V : ℝ) :
    SemEq (.par (.vsource V) (.vsource V)) (.vsource V) := by
  ext ⟨u, v⟩
  rw [mem_eval_par, mem_eval_vsource]
  constructor
  · rintro ⟨i₁, i₂, j₁, j₂, hu, hv, h1, h2⟩
    rw [mem_eval_vsource] at h1 h2
    simp only [vec2_zero, vec2_one] at h1 h2
    exact ⟨by rw [hu, hv, ← h1.1, ← h2.1], h1.2⟩
  · rintro ⟨hi, hphi⟩
    refine ⟨u 1, 0, u 1, 0, by ring, by rw [← hi]; ring,
      mem_eval_vsource V |>.mpr ⟨rfl, hphi⟩, mem_eval_vsource V |>.mpr ⟨rfl, hphi⟩⟩

/-- **Proposition (iv), unequal case** (`main.tex:485-487`): two voltage sources with `V₁ ≠ V₂` in
parallel denote the empty relation `⊥`. -/
theorem vsources_parallel_ne {V₁ V₂ : ℝ} (hne : V₁ ≠ V₂) :
    (EECirc.par (.vsource V₁) (.vsource V₂)).eval = ⊥ := by
  ext ⟨u, v⟩
  rw [mem_eval_par]
  simp only [AffineSubspace.notMem_bot, iff_false, not_exists, not_and]
  intro i₁ i₂ j₁ j₂ _ _ h1 h2
  rw [mem_eval_vsource] at h1 h2
  have hC : RatFunc.C V₁ = RatFunc.C V₂ := h1.2.symm.trans h2.2
  exact hne (RatFunc.C_injective hC)

end ImpedanceCalculus

section ClosedCircuitBasics

/-! ### Section 4.0–4.1: Breaching Observation, Meters, Controlled Sources & Example -/

private theorem semObj_rep_info_elec (m : ℕ) :
    semObj (List.replicate m .info ++ [.elec]) = m + 2 := by
  rw [semObj_append, semObj_replicate_info]
  rfl

/-- **Observation (left breach)** (`main.tex:614-619`): `GAA` diagrams on the left information
wires breach the wall of a generalized impedance box. -/
theorem genImpedance_breach_left {m m' n : ℕ} (d : GAA (RatFunc ℝ) m m')
    (c : GAA (RatFunc ℝ) (m' + 1) (n + 1)) :
    SemEq (.comp (.tensor (.ofGAA d) .wire) (.genImpedance c))
      (.genImpedance (.comp (.tensor d (.id 1)) c)) := by
  ext ⟨u, v⟩
  rw [mem_eval_circ_comp, mem_eval_genImpedance]
  simp only [mem_eval_comp, mem_eval_tensor, mem_eval_id]
  constructor
  · rintro ⟨w, hw1, hw2⟩
    rw [mem_eval_circ_tensor, mem_eval_ofGAA, mem_eval_wire] at hw1
    rw [mem_eval_genImpedance] at hw2
    obtain ⟨hd, hphi, hi⟩ := hw1
    obtain ⟨hi2, hc⟩ := hw2
    have hu1 : vecCast (semObj_rep_info_elec m) u (Fin.natAdd m 1) =
        vecCast (semObj_rep_info_elec m') w (Fin.natAdd m' 1) :=
      (vec_congr u (by simp)).trans (hi.trans (vec_congr w (by simp)))
    have hphi' : vecCast (semObj_rep_info_elec m) u (Fin.natAdd m 0) =
        vecCast (semObj_rep_info_elec m') w (Fin.natAdd m' 0) :=
      (vec_congr u (by simp)).trans (hphi.trans (vec_congr w (by simp)))
    refine ⟨hu1.trans hi2,
      vecAppend (vecLeft (n := 2) (vecCast (semObj_rep_info_elec m') w))
        (vec1 (vecCast (semObj_rep_info_elec m') w (Fin.natAdd m' 1))), ⟨?_, ?_⟩, ?_⟩
    · rw [vecLeft_vecAppend, vecLeft_vecAppend]
      convert hd using 2 <;> (ext i; exact vec_congr _ (by simp))
    · rw [vecRight_vecAppend, vecRight_vecAppend]
      ext i; fin_cases i; exact hu1
    · simpa [hphi'] using hc
  · rintro ⟨hi, z, ⟨hzL, hzR⟩, hc⟩
    rw [vecLeft_vecAppend] at hzL
    rw [vecRight_vecAppend] at hzR
    let w : Fin (semObj (List.replicate m' .info ++ [.elec])) → RatFunc ℝ :=
      vecCast (semObj_rep_info_elec m').symm (vecAppend (vecLeft (n := 1) z)
        (vec2 (vecCast (semObj_rep_info_elec m) u (Fin.natAdd m 0))
          (vecCast (semObj_rep_info_elec m) u (Fin.natAdd m 1))))
    refine ⟨w, ?_, ?_⟩
    · rw [mem_eval_circ_tensor, mem_eval_ofGAA, mem_eval_wire]
      refine ⟨?_, ?_, ?_⟩
      · convert hzL using 2
        · ext i; exact vec_congr u (by simp)
        · ext j
          dsimp only [w, vecLeft_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp)]
          exact vec_congr z (by simp)
      · dsimp only [w, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        refine Eq.trans (vec_congr u (by simp) :
            _ = vecCast (semObj_rep_info_elec m) u (Fin.natAdd m 0)) ?_
        exact vec_congr (vec2 _ _) (by simp : (0 : Fin 2).1 = _)
      · dsimp only [w, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        refine Eq.trans (vec_congr u (by simp) :
            _ = vecCast (semObj_rep_info_elec m) u (Fin.natAdd m 1)) ?_
        exact vec_congr (vec2 _ _) (by simp : (1 : Fin 2).1 = _)
    · rw [mem_eval_genImpedance]
      have hw0 : vecCast (semObj_rep_info_elec m') w (Fin.natAdd m' 0) =
          vecCast (semObj_rep_info_elec m) u (Fin.natAdd m 0) := by
        dsimp only [w, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        exact vec_congr (vec2 _ _) (by simp : _ = (0 : Fin 2).1)
      have hw1 : vecCast (semObj_rep_info_elec m') w (Fin.natAdd m' 1) =
          vecCast (semObj_rep_info_elec m) u (Fin.natAdd m 1) := by
        dsimp only [w, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        exact vec_congr (vec2 _ _) (by simp : _ = (1 : Fin 2).1)
      refine ⟨hw1.trans hi, ?_⟩
      have harg : vecAppend (vecLeft (n := 2) (vecCast (semObj_rep_info_elec m') w))
          (vec1 (vecCast (semObj_rep_info_elec m') w (Fin.natAdd m' 1))) = z := by
        ext i
        by_cases hlt : i.1 < m'
        · rw [vecAppend_apply_lt _ _ _ hlt]
          dsimp only [w, vecLeft_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp [hlt])]
          exact vec_congr z (by simp)
        · have hmi : i.1 = m' := by omega
          rw [vecAppend_apply_ge _ _ _ (by omega), vec1_apply, hw1]
          have hzr : vecCast (semObj_rep_info_elec m) u (Fin.natAdd m 1) = z (Fin.natAdd m' 0) :=
            congrFun hzR 0
          rw [hzr]
          exact vec_congr z (by simp [hmi])
      rw [harg, hw0]
      exact hc

/-- **Observation (right breach)** (`main.tex:620-624`): `GAA` diagrams on the right information
wires breach the wall of a generalized impedance box. -/
theorem genImpedance_breach_right {m n n' : ℕ} (c : GAA (RatFunc ℝ) (m + 1) (n + 1))
    (e : GAA (RatFunc ℝ) n n') :
    SemEq (.comp (.genImpedance c) (.tensor (.ofGAA e) .wire))
      (.genImpedance (.comp c (.tensor e (.id 1)))) := by
  ext ⟨u, v⟩
  rw [mem_eval_circ_comp, mem_eval_genImpedance]
  simp only [mem_eval_comp, mem_eval_tensor, mem_eval_id]
  constructor
  · rintro ⟨w, hw1, hw2⟩
    rw [mem_eval_genImpedance] at hw1
    rw [mem_eval_circ_tensor, mem_eval_ofGAA, mem_eval_wire] at hw2
    obtain ⟨hi1, hc⟩ := hw1
    obtain ⟨he, hphi, hi2⟩ := hw2
    have hphi' : vecCast (semObj_rep_info_elec n) w (Fin.natAdd n 0) =
        vecCast (semObj_rep_info_elec n') v (Fin.natAdd n' 0) :=
      (vec_congr w (by simp)).trans (hphi.trans (vec_congr v (by simp)))
    have hi2' : vecCast (semObj_rep_info_elec n) w (Fin.natAdd n 1) =
        vecCast (semObj_rep_info_elec n') v (Fin.natAdd n' 1) :=
      (vec_congr w (by simp)).trans (hi2.trans (vec_congr v (by simp)))
    refine ⟨hi1.trans hi2', vecAppend (vecLeft (n := 2) (vecCast (semObj_rep_info_elec n) w))
      (vec1 (vecCast (semObj_rep_info_elec n) w (Fin.natAdd n 0) -
        vecCast (semObj_rep_info_elec m) u (Fin.natAdd m 0))),
      hc, ?_, ?_⟩
    · rw [vecLeft_vecAppend, vecLeft_vecAppend]
      convert he using 2 <;> (ext i; exact vec_congr _ (by simp))
    · rw [vecRight_vecAppend, vecRight_vecAppend]
      ext i; fin_cases i; simp [hphi']
  · rintro ⟨hi, z, hc, hzL, hzR⟩
    rw [vecLeft_vecAppend] at hzL
    rw [vecRight_vecAppend] at hzR
    let w : Fin (semObj (List.replicate n .info ++ [.elec])) → RatFunc ℝ :=
      vecCast (semObj_rep_info_elec n).symm (vecAppend (vecLeft (n := 1) z)
        (vec2 (vecCast (semObj_rep_info_elec n') v (Fin.natAdd n' 0))
          (vecCast (semObj_rep_info_elec n') v (Fin.natAdd n' 1))))
    refine ⟨w, ?_, ?_⟩
    · rw [mem_eval_genImpedance]
      have hw0 : vecCast (semObj_rep_info_elec n) w (Fin.natAdd n 0) =
          vecCast (semObj_rep_info_elec n') v (Fin.natAdd n' 0) := by
        dsimp only [w, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        exact vec_congr (vec2 _ _) (by simp : _ = (0 : Fin 2).1)
      have hw1 : vecCast (semObj_rep_info_elec n) w (Fin.natAdd n 1) =
          vecCast (semObj_rep_info_elec n') v (Fin.natAdd n' 1) := by
        dsimp only [w, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        exact vec_congr (vec2 _ _) (by simp : _ = (1 : Fin 2).1)
      refine ⟨hi.trans hw1.symm, ?_⟩
      have harg : vecAppend (vecLeft (n := 2) (vecCast (semObj_rep_info_elec n) w))
          (vec1 (vecCast (semObj_rep_info_elec n) w (Fin.natAdd n 0) -
            vecCast (semObj_rep_info_elec m) u (Fin.natAdd m 0))) = z := by
        ext i
        by_cases hlt : i.1 < n
        · rw [vecAppend_apply_lt _ _ _ hlt]
          dsimp only [w, vecLeft_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp [hlt])]
          exact vec_congr z (by simp)
        · have hni : i.1 = n := by omega
          rw [vecAppend_apply_ge _ _ _ (by omega), vec1_apply, hw0]
          have hzr : z (Fin.natAdd n 0) =
              vecCast (semObj_rep_info_elec n') v (Fin.natAdd n' 0) -
                vecCast (semObj_rep_info_elec m) u (Fin.natAdd m 0) :=
            congrFun hzR 0
          rw [← hzr]
          exact vec_congr z (by simp [hni])
      rw [harg]
      exact hc
    · rw [mem_eval_circ_tensor, mem_eval_ofGAA, mem_eval_wire]
      refine ⟨?_, ?_, ?_⟩
      · convert hzL using 2
        · ext i
          dsimp only [w, vecLeft_apply, vecCast_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp)]
          exact vec_congr z (by simp)
        · ext j; exact vec_congr v (by simp)
      · dsimp only [w, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        refine (vec_congr (vec2 _ _) (by simp : _ = (0 : Fin 2).1)).trans ?_
        exact vec_congr v (by simp)
      · dsimp only [w, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        refine (vec_congr (vec2 _ _) (by simp : _ = (1 : Fin 2).1)).trans ?_
        exact vec_congr v (by simp)

/-- Voltmeter as a generalized impedance box (`main.tex:674`). -/
theorem voltmeter_semEq_genImpedance :
    SemEq EECirc.voltmeter (.genImpedance (m := 0) (n := 1)
      (.comp .wcounit (.comp .bunit .bcomult))) := by
  ext ⟨u, v⟩
  rw [mem_eval_voltmeter, mem_eval_genImpedance]
  simp only [mem_eval_comp]
  constructor
  · rintro ⟨hu1, hv2, hdiff⟩
    refine ⟨hu1.trans hv2.symm, Fin.elim0, ?_, vec1 (v 0), mem_eval_bunit.mpr trivial, ?_⟩
    · rw [mem_eval_wcounit, vecAppend_apply_ge _ _ _ (by omega)]
      exact hu1
    · rw [mem_eval_bcomult, vecAppend_apply_lt _ _ _ (by decide),
        vecAppend_apply_ge _ _ _ (by decide)]
      exact ⟨rfl, hdiff.symm⟩
  · rintro ⟨hi, _, h0, z, _, hbc⟩
    rw [mem_eval_wcounit, vecAppend_apply_ge _ _ _ (by omega)] at h0
    rw [mem_eval_bcomult, vecAppend_apply_lt _ _ _ (by decide),
      vecAppend_apply_ge _ _ _ (by decide)] at hbc
    exact ⟨h0, hi.symm.trans h0, hbc.1.trans hbc.2.symm⟩

/-- Ammeter as a generalized impedance box (`main.tex:676`). -/
theorem ampmeter_semEq_genImpedance :
    SemEq EECirc.ampmeter (.genImpedance (m := 0) (n := 1)
      (GAA.castHom (by omega) rfl (.tensor (.id 1) .wunit))) := by
  ext ⟨u, v⟩
  rw [mem_eval_ampmeter, mem_eval_genImpedance]
  dsimp only
  rw [mem_eval_castHom, mem_eval_tensor (m₁ := 1) (m₂ := 0) (n₁ := 1) (n₂ := 1)]
  simp only [mem_eval_id, mem_eval_wunit]
  constructor
  · rintro ⟨hi, h0, h1⟩
    refine ⟨hi, ?_, ?_⟩
    · ext i; fin_cases i
      dsimp only [vecLeft_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by omega), vecAppend_apply_lt _ _ _ (by decide)]
      exact h0.symm
    · dsimp only [vecRight_apply, vecCast_apply]
      rw [vecAppend_apply_ge _ _ _ (by decide)]
      exact sub_eq_zero.mpr h1
  · rintro ⟨hi, hL, hR⟩
    have h0 : u 1 = v 0 := by
      have h := congrFun hL 0
      dsimp only [vecLeft_apply, vecCast_apply] at h
      rw [vecAppend_apply_ge _ _ _ (by omega), vecAppend_apply_lt _ _ _ (by decide)] at h
      exact h
    have h1 : v 1 - u 0 = 0 := by
      dsimp only [vecRight_apply, vecCast_apply] at hR
      rw [vecAppend_apply_ge _ _ _ (by decide)] at hR
      exact hR
    exact ⟨hi, h0.symm, sub_eq_zero.mp h1⟩

/-- Controlled current source as a generalized impedance box (`main.tex:678`). -/
theorem ccsource_semEq_genImpedance :
    SemEq EECirc.ccsource (.genImpedance (m := 1) (n := 0)
      (.comp (.comp .bmult .bcounit) .bunit)) := by
  ext ⟨u, v⟩
  rw [mem_eval_ccsource, mem_eval_genImpedance]
  simp only [mem_eval_comp]
  constructor
  · rintro ⟨hi, ha⟩
    refine ⟨hi, Fin.elim0, ⟨vec1 (u 0), ?_, mem_eval_bcounit.mpr trivial⟩,
      mem_eval_bunit.mpr trivial⟩
    rw [mem_eval_bmult, vecAppend_apply_lt _ _ _ (by decide), vecAppend_apply_ge _ _ _ (by decide)]
    exact ⟨rfl, ha⟩
  · rintro ⟨hi, _, ⟨_, hbm, _⟩, _⟩
    rw [mem_eval_bmult, vecAppend_apply_lt _ _ _ (by decide),
      vecAppend_apply_ge _ _ _ (by decide)] at hbm
    exact ⟨hi, hbm.2.trans hbm.1.symm⟩

/-- Controlled voltage source as a generalized impedance box (`main.tex:680`). -/
theorem cvsource_semEq_genImpedance :
    SemEq EECirc.cvsource (.genImpedance (m := 1) (n := 0)
      (GAA.castHom rfl (by omega) (.tensor (.id 1) .bcounit))) := by
  ext ⟨u, v⟩
  rw [mem_eval_cvsource, mem_eval_genImpedance]
  dsimp only
  rw [mem_eval_castHom, mem_eval_tensor (m₁ := 1) (m₂ := 1) (n₁ := 1) (n₂ := 0)]
  simp only [mem_eval_id, mem_eval_bcounit, and_true]
  constructor
  · rintro ⟨hi, h0⟩
    refine ⟨hi, ?_⟩
    ext i; fin_cases i
    dsimp only [vecLeft_apply, vecCast_apply]
    rw [vecAppend_apply_lt _ _ _ (by decide), vecAppend_apply_ge _ _ _ (by omega)]
    exact h0.symm
  · rintro ⟨hi, hL⟩
    have h0 : u 0 = v 0 - u 1 := by
      have h := congrFun hL 0
      dsimp only [vecLeft_apply, vecCast_apply] at h
      rw [vecAppend_apply_lt _ _ _ (by decide), vecAppend_apply_ge _ _ _ (by omega)] at h
      exact h
    exact ⟨hi, h0.symm⟩

/-- Discarding an ammeter's info wire (`ampmeter ; (bcounit ⊕ wire)`) yields a plain wire
(`main.tex:724`). -/
theorem ignored_ampmeter_semEq_wire :
    SemEq (.comp .ampmeter (.tensor (.ofGAA .bcounit) .wire)) .wire := by
  ext ⟨u, v⟩
  rw [mem_eval_circ_comp, mem_eval_wire]
  constructor
  · rintro ⟨w, hw1, hw2⟩
    rw [mem_eval_ampmeter] at hw1
    rw [mem_eval_circ_tensor, mem_eval_ofGAA, mem_eval_bcounit, mem_eval_wire] at hw2
    exact ⟨hw1.2.2.symm.trans hw2.2.1, hw1.1.trans hw2.2.2⟩
  · rintro ⟨h0, h1⟩
    refine ⟨![u 1, u 0, u 1], mem_eval_ampmeter.mpr ⟨rfl, rfl, rfl⟩, ?_⟩
    rw [mem_eval_circ_tensor, mem_eval_ofGAA, mem_eval_bcounit, mem_eval_wire]
    exact ⟨trivial, h0, h1⟩

/-- Discarding a voltmeter's info wire (`voltmeter ; (bcounit ⊕ wire)`) yields an open circuit
(`main.tex:726`). -/
theorem ignored_voltmeter_semEq_openCircuit :
    SemEq (.comp .voltmeter (.tensor (.ofGAA .bcounit) .wire)) .openCircuit := by
  ext ⟨u, v⟩
  let u' : Fin 2 → RatFunc ℝ := u
  let v' : Fin 2 → RatFunc ℝ := v
  rw [mem_eval_circ_comp, mem_eval_openCircuit (u := u') (v := v')]
  constructor
  · rintro ⟨w, hw1, hw2⟩
    let w' : Fin 3 → RatFunc ℝ := w
    have hw1' := (mem_eval_voltmeter (u := u') (v := w')).mp hw1
    rw [mem_eval_circ_tensor, mem_eval_ofGAA, mem_eval_bcounit, mem_eval_wire] at hw2
    exact ⟨hw1'.1, hw2.2.2.symm.trans hw1'.2.1⟩
  · rintro ⟨h1, h2⟩
    refine ⟨![v' 0 - u' 0, v' 0, 0], mem_eval_voltmeter.mpr ⟨h1, rfl, rfl⟩, ?_⟩
    rw [mem_eval_circ_tensor, mem_eval_ofGAA, mem_eval_bcounit, mem_eval_wire]
    exact ⟨trivial, rfl, h2.symm⟩

/-- Plugging zero (`wunit`) into a controlled current source yields an open circuit
(`main.tex:793`). -/
theorem zero_ccsource_semEq_openCircuit :
    SemEq (.comp (.tensor (.ofGAA .wunit) .wire) .ccsource) .openCircuit := by
  ext ⟨u, v⟩
  let u' : Fin 2 → RatFunc ℝ := u
  let v' : Fin 2 → RatFunc ℝ := v
  rw [mem_eval_circ_comp, mem_eval_openCircuit (u := u') (v := v')]
  constructor
  · rintro ⟨w, hw1, hw2⟩
    let w' : Fin 3 → RatFunc ℝ := w
    rw [mem_eval_circ_tensor, mem_eval_ofGAA, mem_eval_wunit, mem_eval_wire] at hw1
    have hw2' := (mem_eval_ccsource (u := w') (v := v')).mp hw2
    have hw0 : w' 0 = 0 := hw1.1
    have hu1 : u' 1 = w' 2 := hw1.2.2
    exact ⟨hu1.trans (hw2'.2.trans hw0), hw2'.1.symm.trans (hw2'.2.trans hw0)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨![0, u' 0, 0], ?_, mem_eval_ccsource.mpr ⟨h2.symm, rfl⟩⟩
    rw [mem_eval_circ_tensor, mem_eval_ofGAA, mem_eval_wunit, mem_eval_wire]
    exact ⟨rfl, rfl, h1⟩

/-- Plugging zero (`wunit`) into a controlled voltage source yields a plain wire
(`main.tex:795`). -/
theorem zero_cvsource_semEq_wire :
    SemEq (.comp (.tensor (.ofGAA .wunit) .wire) .cvsource) .wire := by
  ext ⟨u, v⟩
  let u' : Fin 2 → RatFunc ℝ := u
  let v' : Fin 2 → RatFunc ℝ := v
  rw [mem_eval_circ_comp, mem_eval_wire (u := u') (v := v')]
  constructor
  · rintro ⟨w, hw1, hw2⟩
    let w' : Fin 3 → RatFunc ℝ := w
    rw [mem_eval_circ_tensor, mem_eval_ofGAA, mem_eval_wunit, mem_eval_wire] at hw1
    have hw2' := (mem_eval_cvsource (u := w') (v := v')).mp hw2
    have hw0 : w' 0 = 0 := hw1.1
    have hphi : v' 0 - u' 0 = 0 := by
      have h : u' 0 = w' 1 := hw1.2.1
      rw [h, hw2'.2, hw0]
    exact ⟨(sub_eq_zero.mp hphi).symm, hw1.2.2.trans hw2'.1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨![0, u' 0, u' 1], ?_,
      mem_eval_cvsource.mpr ⟨h1, by change v' 0 - u' 0 = 0; rw [h0]; ring⟩⟩
    rw [mem_eval_circ_tensor, mem_eval_ofGAA, mem_eval_wunit, mem_eval_wire]
    exact ⟨rfl, rfl, rfl⟩

/-- Closed circuit example (`main.tex:647-703`): a battery `V`, resistor `R` (`R ≠ 0`), and
ammeter connected in a loop yield current `-V / R` (or `V / R` with reversed battery). -/
theorem battery_resistor_ammeter_eval (V : ℝ) (R : NNReal) (hR : R ≠ 0) :
    let C : EECirc [] [.info] :=
      .comp .cup (.comp (.tensor .wire (.comp (.vsource V) (.comp (.resistor R) .ampmeter)))
        (.comp (.castHom
            (rfl : ([WireType.elec] ++ [WireType.info]) ++ [WireType.elec] =
              [WireType.elec] ++ [WireType.info, WireType.elec])
            (rfl : ([WireType.info] ++ [WireType.elec]) ++ [WireType.elec] =
              [WireType.info] ++ [WireType.elec, WireType.elec])
            (.tensor (.swap [.elec] [.info]) .wire))
          (.tensor (.id [.info]) .cap)))
    C.eval = (GAA.const (RatFunc.C (-V / (R : ℝ)))).eval := by
  intro C
  ext ⟨u, v⟩
  rw [mem_eval_const]
  have hR_real : (R : ℝ) ≠ 0 := by intro h0; exact hR (NNReal.coe_injective h0)
  have hCR_ne : RatFunc.C (R : ℝ) ≠ 0 := by
    intro h0; exact hR_real (RatFunc.C_injective (by simpa using h0))
  dsimp only [C]
  simp only [EECirc.eval_comp, AffRel.mem_comp_iff]
  constructor
  · rintro ⟨w₁, hcup, w₂, hmid, w₅, hsw, hcap⟩
    let w₁' : Fin 4 → RatFunc ℝ := w₁
    let w₂' : Fin 5 → RatFunc ℝ := w₂
    let w₅' : Fin 5 → RatFunc ℝ := w₅
    have hcup' := (mem_eval_cup (u := u) (v := w₁')).mp hcup
    have ⟨hW, hbra⟩ := mem_eval_circ_tensor.mp hmid
    have hW' := mem_eval_wire.mp hW
    simp only [EECirc.eval_comp, AffRel.mem_comp_iff] at hbra
    rcases hbra with ⟨w₃, hv, w₄, hr, ha⟩
    have hv' := mem_eval_vsource V |>.mp hv
    have hr' := mem_eval_resistor R |>.mp hr
    have ha' := mem_eval_ampmeter.mp ha
    have hsw' := mem_eval_circ_castHom _ _ _ |>.mp hsw
    have ⟨hs, hW5⟩ := mem_eval_circ_tensor.mp hsw'
    have hs' := mem_eval_circ_swap.mp hs
    have hW5' := mem_eval_wire.mp hW5
    have ⟨hid, hcap'⟩ := mem_eval_circ_tensor.mp hcap
    have hid' := mem_eval_circ_id.mp hid
    have hcap'' := mem_eval_cap.mp hcap'
    have h_out : v 0 = w₄ 1 := by
      have h1 : w₅' 0 = v 0 := congrFun hid' 0
      have h2 : w₂' 2 = w₅' 0 := congrFun hs'.2 0
      exact h1.symm.trans (h2.symm.trans ha'.2.1)
    have h_cur : w₃ 1 = w₄ 1 := hr'.1
    have h_v : w₂' 3 = w₁' 2 := by
      have h1 : w₂' 0 = w₅' 1 := congrFun hs'.1 0
      have h2 : w₂' 3 = w₅' 3 := hW5'.1
      have h3 : w₅' 1 = w₅' 3 := hcap''.1
      exact h2.trans (h3.symm.trans (h1.symm.trans (hW'.1.symm.trans hcup'.1)))
    have h_eq : RatFunc.C V + RatFunc.C (R : ℝ) * w₄ 1 = 0 := by
      have h1 : w₃ 0 - w₁' 2 = RatFunc.C V := hv'.2
      have h2 : w₄ 0 - w₃ 0 = RatFunc.C (R : ℝ) * w₃ 1 := hr'.2
      have h3 : w₂' 3 = w₄ 0 := ha'.2.2
      rw [← h_cur]
      linear_combination -h1 - h2 - h3 + h_v
    rw [h_out, map_div₀, map_neg]
    apply eq_div_of_mul_eq hCR_ne
    linear_combination h_eq
  · intro hv0
    let i : RatFunc ℝ := RatFunc.C (-V / (R : ℝ))
    have hRi : RatFunc.C (R : ℝ) * i = -RatFunc.C V := by
      dsimp only [i]
      rw [← map_mul, mul_div_cancel₀ _ hR_real, map_neg]
    let w₁ : Fin 4 → RatFunc ℝ := ![0, -i, 0, i]
    let w₃ : Fin 2 → RatFunc ℝ := ![RatFunc.C V, i]
    let w₄ : Fin 2 → RatFunc ℝ := ![0, i]
    let w₂ : Fin 5 → RatFunc ℝ := ![0, -i, i, 0, i]
    let w₅ : Fin 5 → RatFunc ℝ := ![i, 0, -i, 0, i]
    refine ⟨w₁, (mem_eval_cup (u := u) (v := w₁)).mpr ⟨rfl, by simp [w₁]⟩, w₂, ?_, w₅, ?_, ?_⟩
    · refine mem_eval_circ_tensor.mpr ⟨mem_eval_wire.mpr ⟨rfl, rfl⟩, ?_⟩
      simp only [EECirc.eval_comp, AffRel.mem_comp_iff]
      refine ⟨w₃, mem_eval_vsource V |>.mpr ⟨rfl, by change RatFunc.C V - 0 = RatFunc.C V; ring⟩,
        w₄, mem_eval_resistor R |>.mpr ⟨rfl, by simp [w₃, w₄, hRi]⟩,
        mem_eval_ampmeter.mpr ⟨rfl, rfl, rfl⟩⟩
    · refine (mem_eval_circ_castHom _ _ _).mpr
        (mem_eval_circ_tensor.mpr ⟨mem_eval_circ_swap.mpr ⟨?_, ?_⟩, mem_eval_wire.mpr ⟨rfl, rfl⟩⟩)
      · ext j; fin_cases j <;> rfl
      · ext j; fin_cases j; rfl
    · refine mem_eval_circ_tensor.mpr ⟨mem_eval_circ_id.mpr ?_,
        mem_eval_cap.mpr ⟨rfl, by change -i + i = 0; ring⟩⟩
      ext j; fin_cases j; exact hv0.symm

end ClosedCircuitBasics

section FigureOneNote

/-! ### Formalization Note on Figure 1 (`main.tex:337,343`)

Figure 1 of `arXiv:2106.07763` (`main.tex:337,343`) prints the set-builder constraint
`i₁ + i₂ + i₃ = 0` for both `junction` and `cojunction`, whereas the `GAA` translations
(`bcomult ⊕ wcomult` and `bmult ⊕ wmult`) and the rest of the paper (current conservation in
Proposition `prop:conservationCurrents` and parallel resistor composition in Proposition at
`main.tex:478`) require oriented Kirchhoff current conservation `i₁ = i₂ + i₃`.
The theorems below formally witness that the literal `i₁ + i₂ + i₃ = 0` relation violates
current conservation and yields negative parallel resistance. -/

/-- Literal Figure 1 set-builder relation for `junction` (`main.tex:337`): `i₁ + i₂ + i₃ = 0`. -/
noncomputable def junctionLiteralRel : AffRel (RatFunc ℝ) 2 4 :=
  LinRel.toAffRel
    ({ carrier := {q : (Fin 2 → RatFunc ℝ) × (Fin 4 → RatFunc ℝ) |
         q.2 0 = q.1 0 ∧ q.2 2 = q.1 0 ∧ q.1 1 + q.2 1 + q.2 3 = 0}
       add_mem' := by
         rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
         dsimp at h1 h2 h3 h4 h5 h6 ⊢
         exact ⟨by rw [h1, h4], by rw [h2, h5], by linear_combination h3 + h6⟩
       zero_mem' := by simp
       smul_mem' := by
         rintro c ⟨u, v⟩ ⟨h1, h2, h3⟩
         dsimp at h1 h2 h3 ⊢
         exact ⟨by rw [h1], by rw [h2], by linear_combination c * h3⟩ } : LinRel (RatFunc ℝ) 2 4)

/-- Literal Figure 1 set-builder relation for `cojunction` (`main.tex:343`): `i₁ + i₂ + i₃ = 0`. -/
noncomputable def cojunctionLiteralRel : AffRel (RatFunc ℝ) 4 2 :=
  LinRel.toAffRel
    ({ carrier := {q : (Fin 4 → RatFunc ℝ) × (Fin 2 → RatFunc ℝ) |
         q.1 0 = q.2 0 ∧ q.1 2 = q.2 0 ∧ q.2 1 + q.1 1 + q.1 3 = 0}
       add_mem' := by
         rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
         dsimp at h1 h2 h3 h4 h5 h6 ⊢
         exact ⟨by rw [h1, h4], by rw [h2, h5], by linear_combination h3 + h6⟩
       zero_mem' := by simp
       smul_mem' := by
         rintro c ⟨u, v⟩ ⟨h1, h2, h3⟩
         dsimp at h1 h2 h3 ⊢
         exact ⟨by rw [h1], by rw [h2], by linear_combination c * h3⟩ } : LinRel (RatFunc ℝ) 4 2)

/-- The literal `i₁ + i₂ + i₃ = 0` junction violates current conservation
(`prop:conservationCurrents`, `main.tex:882`): input current `1` gives outgoing sum `-1`. -/
theorem junctionLiteralRel_not_conserves_current :
    ∃ (u : Fin 2 → RatFunc ℝ) (v : Fin 4 → RatFunc ℝ),
      (u, v) ∈ junctionLiteralRel ∧ u 1 ≠ v 1 + v 3 := by
  refine ⟨vec2 0 1, ![0, -1, 0, 0], ?_, ?_⟩
  · rw [junctionLiteralRel, LinRel.mem_toAffRel_iff]
    exact ⟨rfl, rfl, by simp⟩
  · simp only [vec2_one, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, add_zero]
    intro h
    have h2 : (2 : RatFunc ℝ) = 0 := by linear_combination h
    norm_num at h2

/-- Composing two `1 Ω` resistors in parallel with the literal `i₁ + i₂ + i₃ = 0` junction and
cojunction produces voltage difference `-1/2` at unit current (negative resistance `-1/2 Ω`)
instead of `+1/2 Ω`. -/
theorem junctionLiteralRel_parallel_resistors_negative :
    let parLit : AffRel (RatFunc ℝ) 2 2 :=
      AffRel.comp junctionLiteralRel
        (AffRel.comp (AffRel.tensor (EECirc.resistor 1).eval (EECirc.resistor 1).eval)
          cojunctionLiteralRel)
    (vec2 0 1, vec2 (-(1 / 2 : RatFunc ℝ)) 1) ∈ parLit ∧
    (vec2 0 1, vec2 (-(1 / 2 : RatFunc ℝ)) 1) ∉
      (EECirc.resistor (parallelResistance 1 1)).eval := by
  intro parLit
  constructor
  · dsimp only [parLit]
    rw [AffRel.mem_comp_iff]
    refine ⟨![0, -(1 / 2 : RatFunc ℝ), 0, -(1 / 2 : RatFunc ℝ)], ?_, ?_⟩
    · rw [junctionLiteralRel, LinRel.mem_toAffRel_iff]
      exact ⟨rfl, rfl, by change (1 : RatFunc ℝ) + -(1 / 2) + -(1 / 2) = 0; ring⟩
    · rw [AffRel.mem_comp_iff]
      refine ⟨![-(1 / 2 : RatFunc ℝ), -(1 / 2 : RatFunc ℝ),
          -(1 / 2 : RatFunc ℝ), -(1 / 2 : RatFunc ℝ)], ?_, ?_⟩
      · rw [AffRel.mem_tensor_iff]
        refine ⟨?_, ?_⟩
        · rw [mem_eval_resistor]
          exact ⟨rfl, by change -(1 / 2 : RatFunc ℝ) - 0 = RatFunc.C 1 * -(1 / 2); simp⟩
        · rw [mem_eval_resistor]
          exact ⟨rfl, by change -(1 / 2 : RatFunc ℝ) - 0 = RatFunc.C 1 * -(1 / 2); simp⟩
      · rw [cojunctionLiteralRel, LinRel.mem_toAffRel_iff]
        exact ⟨rfl, rfl, by change (1 : RatFunc ℝ) + -(1 / 2) + -(1 / 2) = 0; ring⟩
  · rw [mem_eval_resistor]
    rintro ⟨_, hphi⟩
    simp only [vec2_zero, vec2_one, sub_zero, mul_one, parallelResistance] at hphi
    have hsum : (1 : RatFunc ℝ) = 0 := by
      have h12 : RatFunc.C ((((1 : NNReal) / (1 + 1)) : NNReal) : ℝ) =
          (1 / 2 : RatFunc ℝ) := by
        have hval : (((1 : NNReal) / (1 + 1) : NNReal) : ℝ) = (1 / 2 : ℝ) := by norm_num
        rw [hval, map_div₀, map_one, map_ofNat]
      rw [h12] at hphi
      linear_combination -hphi
    exact one_ne_zero hsum

end FigureOneNote

end

end Papers.arxiv_2106_07763
