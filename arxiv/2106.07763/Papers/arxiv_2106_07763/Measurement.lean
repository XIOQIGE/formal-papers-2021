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

public import Papers.arxiv_2106_07763.ImpedanceCalculus

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Independent Measurement and Superposition Theorems

This module formalizes Sections 4.2 and 4.3 of Guillaume Boisseau and Paweł Sobociński,
*String Diagrammatic Electrical Circuit Theory* (`arXiv:2106.07763`, `main.tex:710-849`):

- **Theorem `thm:im` (Independent Measurement Theorem, `main.tex:730-751`)**: for any closed
  circuit `C : EECirc (List.replicate m .info) (List.replicate n .info)` with `n` meter outputs,
  simultaneous measurement is semantically contained in the independent combination of single-meter
  measurements (`C ≤ᴵ independentMeasurementsCirc C`), with equality whenever `0 < n` and each
  individual measurement is a function (`AffRel.IsFunction`).
- **Sharpness example (`main.tex:764-775`)**: a short-circuited controlled voltage source with two
  ammeters witnessing strict inclusion `C.eval < (independentMeasurementsCirc C).eval`.
- **Theorem `thm:superposition` (Superposition Theorem, `main.tex:805-835`)**: proved via
  `LinRel.transpose` duality (color-swap + horizontal reflection) from the Independent Measurement
  Theorem for any source-free closed circuit `C : EECirc (List.replicate m .info)
  (List.replicate n .info)`: `superpositionCirc C ≤ᴵ C`, with equality whenever `0 < m` and the
  outputs are a function of each individually activated source.
- **Extension to circuits with independent sources (`main.tex:838-848`)**: combining the zero-input
  response of independent sources with single-source activations of controlled sources.
-/

namespace Papers.arxiv_2106_07763

public section

universe u

section RelationalMeasurementAndSuperposition

variable {k : Type u} [Field k]

/-! ### Relational Independent Measurement on `AffRel` and `LinRel` -/

/-- Projecting a single output wire `j : Fin n` from an affine relation `R : AffRel k m n`
by discarding all other outputs (`bcounit`). -/
def AffRel.projectOutput {m n : ℕ} (R : AffRel k m n) (j : Fin n) : AffRel k m 1 where
  carrier := {q | ∃ v : Fin n → k, (q.1, v) ∈ R ∧ v j = q.2 0}
  smul_vsub_vadd_mem' := by
    rintro c ⟨u₁, y₁⟩ ⟨u₂, y₂⟩ ⟨u₃, y₃⟩ ⟨v₁, hR₁, hv₁⟩ ⟨v₂, hR₂, hv₂⟩ ⟨v₃, hR₃, hv₃⟩
    refine ⟨c • (v₁ - v₂) + v₃, R.smul_vsub_vadd_mem c hR₁ hR₂ hR₃, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hv₁, hv₂, hv₃]
    rfl

theorem AffRel.mem_projectOutput_iff {m n : ℕ} {R : AffRel k m n} {j : Fin n}
    {u : Fin m → k} {y : Fin 1 → k} :
    (u, y) ∈ R.projectOutput j ↔ ∃ v : Fin n → k, (u, v) ∈ R ∧ v j = y 0 :=
  Iff.rfl

/-- Combining the `n` single-output measurements of `R : AffRel k m n` independently
(`main.tex:736-745`). -/
def AffRel.independentMeasurements {m n : ℕ} (R : AffRel k m n) : AffRel k m n where
  carrier := {q | ∀ j : Fin n, (q.1, vec1 (q.2 j)) ∈ R.projectOutput j}
  smul_vsub_vadd_mem' := by
    rintro c ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ⟨u₃, v₃⟩ h₁ h₂ h₃ j
    have h := (R.projectOutput j).smul_vsub_vadd_mem c (h₁ j) (h₂ j) (h₃ j)
    convert h using 2
    ext i; fin_cases i
    simp

theorem AffRel.mem_independentMeasurements_iff {m n : ℕ} {R : AffRel k m n}
    {u : Fin m → k} {v : Fin n → k} :
    (u, v) ∈ R.independentMeasurements ↔ ∀ j : Fin n, (u, vec1 (v j)) ∈ R.projectOutput j :=
  Iff.rfl

/-- **Relational Independent Measurement Inclusion** (`thm:im`, `main.tex:730-745`):
`R ≤ R.independentMeasurements`. -/
theorem AffRel.le_independentMeasurements {m n : ℕ} (R : AffRel k m n) :
    R ≤ R.independentMeasurements := by
  rintro ⟨u, v⟩ huv j
  exact ⟨v, huv, rfl⟩

/-- **Relational Independent Measurement Equality** (`thm:im`, `main.tex:749-750`):
if `0 < n` and every individual measurement `R.projectOutput j` is a function, then
`R = R.independentMeasurements`. -/
theorem AffRel.independentMeasurements_eq_of_isFunction {m n : ℕ} (hn : 0 < n)
    (R : AffRel k m n) (hfun : ∀ j : Fin n, (R.projectOutput j).IsFunction) :
    R = R.independentMeasurements := by
  apply le_antisymm R.le_independentMeasurements
  rintro ⟨u, v⟩ hv
  obtain ⟨w₀, hw₀, _⟩ := hv ⟨0, hn⟩
  have hvw : v = w₀ := by
    ext j
    have hj_w : (u, vec1 (w₀ j)) ∈ R.projectOutput j := ⟨w₀, hw₀, rfl⟩
    have hj_v : (u, vec1 (v j)) ∈ R.projectOutput j := hv j
    have huniq := (hfun j u).unique hj_v hj_w
    exact congrFun huniq 0
  rw [hvw]
  exact hw₀

/-! ### Linear Projections, Single-Source Injections, and Transpose Duality (`main.tex:829-835`) -/

/-- Linear projection `n → 1` selecting wire `j : Fin n` (all other wires discarded with
`bcounit`). -/
def projOutLin {n : ℕ} (j : Fin n) : LinRel k n 1 where
  carrier := {q | q.2 0 = q.1 j}
  add_mem' := by
    rintro ⟨v₁, y₁⟩ ⟨v₂, y₂⟩ h₁ h₂
    dsimp at h₁ h₂ ⊢
    rw [h₁, h₂]
  zero_mem' := rfl
  smul_mem' := by
    rintro c ⟨v, y⟩ h
    dsimp at h ⊢
    rw [h]

theorem mem_projOutLin_iff {n : ℕ} {j : Fin n} {v : Fin n → k} {y : Fin 1 → k} :
    (v, y) ∈ (projOutLin (k := k) j) ↔ y 0 = v j :=
  Iff.rfl

/-- Linear injection `1 → m` placing the single input on wire `i : Fin m` and `0` (`wunit`)
on all other wires. -/
def injectInLin {m : ℕ} (i : Fin m) : LinRel k 1 m where
  carrier := {q | q.2 = Pi.single i (q.1 0)}
  add_mem' := by
    rintro ⟨x₁, u₁⟩ ⟨x₂, u₂⟩ h₁ h₂
    dsimp at h₁ h₂ ⊢
    rw [h₁, h₂, Pi.single_add]
  zero_mem' := by
    change (0 : Fin m → k) = Pi.single i 0
    simp
  smul_mem' := by
    rintro c ⟨x, u⟩ h
    dsimp at h ⊢
    rw [h, ← Pi.single_smul, smul_eq_mul]

theorem mem_injectInLin_iff {m : ℕ} {i : Fin m} {x : Fin 1 → k} {u : Fin m → k} :
    (x, u) ∈ (injectInLin (k := k) i) ↔ u = Pi.single i (x 0) :=
  Iff.rfl

/-- Transpose duality between `injectInLin i` and `projOutLin i`. -/
theorem transpose_injectInLin {m : ℕ} (i : Fin m) :
    (injectInLin (k := k) i).transpose = projOutLin i := by
  ext ⟨u', x'⟩
  rw [LinRel.mem_transpose_iff, mem_projOutLin_iff]
  constructor
  · intro h
    have h1 := h (vec1 1) (Pi.single i 1) (by simp [mem_injectInLin_iff])
    simp only [vecDot_eq_sum, Fin.sum_univ_one, vec1_apply, mul_one, Pi.single_apply, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
    exact h1
  · intro h x u hu
    rw [mem_injectInLin_iff] at hu
    subst hu
    simp only [vecDot_eq_sum, Fin.sum_univ_one, Pi.single_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h]

/-- Transpose duality between `projOutLin j` and `injectInLin j`. -/
theorem transpose_projOutLin {n : ℕ} (j : Fin n) :
    (projOutLin (k := k) j).transpose = injectInLin j := by
  rw [← transpose_injectInLin (k := k) j, LinRel.transpose_transpose]

/-- Linear single-output projection `L ; projOutLin j`. -/
def LinRel.projectOutput {m n : ℕ} (L : LinRel k m n) (j : Fin n) : LinRel k m 1 :=
  L.comp (projOutLin j)

theorem LinRel.mem_projectOutput_iff {m n : ℕ} {L : LinRel k m n} {j : Fin n}
    {u : Fin m → k} {y : Fin 1 → k} :
    (u, y) ∈ L.projectOutput j ↔ ∃ v : Fin n → k, (u, v) ∈ L ∧ v j = y 0 := by
  simp only [LinRel.projectOutput, LinRel.mem_comp_iff, mem_projOutLin_iff, eq_comm]

theorem LinRel.projectOutput_toAffRel {m n : ℕ} (L : LinRel k m n) (j : Fin n) :
    (L.projectOutput j).toAffRel = L.toAffRel.projectOutput j := by
  ext ⟨u, y⟩
  simp only [LinRel.mem_toAffRel_iff, LinRel.mem_projectOutput_iff, AffRel.mem_projectOutput_iff]

/-- Linear single-source restriction `injectInLin i ; L` (turning on only source `i`). -/
def LinRel.singleSource {m n : ℕ} (L : LinRel k m n) (i : Fin m) : LinRel k 1 n :=
  (injectInLin i).comp L

theorem LinRel.mem_singleSource_iff {m n : ℕ} {L : LinRel k m n} {i : Fin m}
    {x : Fin 1 → k} {v : Fin n → k} :
    (x, v) ∈ L.singleSource i ↔ (Pi.single i (x 0), v) ∈ L := by
  simp only [LinRel.singleSource, LinRel.mem_comp_iff, mem_injectInLin_iff]
  exact ⟨fun ⟨u, hu, hL⟩ ↦ hu ▸ hL, fun hL ↦ ⟨Pi.single i (x 0), rfl, hL⟩⟩

/-- Key duality identity: transposing single-source restriction gives single-output projection. -/
theorem LinRel.transpose_singleSource {m n : ℕ} (L : LinRel k m n) (i : Fin m) :
    (L.singleSource i).transpose = L.transpose.projectOutput i := by
  rw [LinRel.singleSource, LinRel.transpose_comp, transpose_injectInLin, LinRel.projectOutput]

/-- Linear independent measurements relation on `LinRel k m n`. -/
def LinRel.independentMeasurements {m n : ℕ} (L : LinRel k m n) : LinRel k m n where
  carrier := {q | ∀ j : Fin n, (q.1, vec1 (q.2 j)) ∈ L.projectOutput j}
  add_mem' := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h₁ h₂ j
    have h := (L.projectOutput j).add_mem (h₁ j) (h₂ j)
    convert h using 2
    ext i; fin_cases i; rfl
  zero_mem' := fun j ↦ by
    rw [LinRel.mem_projectOutput_iff]
    exact ⟨0, L.zero_mem, rfl⟩
  smul_mem' := by
    rintro c ⟨u, v⟩ h j
    have hs := (L.projectOutput j).smul_mem c (h j)
    convert hs using 2
    ext i; fin_cases i; rfl

theorem LinRel.independentMeasurements_toAffRel {m n : ℕ} (L : LinRel k m n) :
    L.independentMeasurements.toAffRel = L.toAffRel.independentMeasurements := by
  ext ⟨u, v⟩
  simp only [LinRel.mem_toAffRel_iff, AffRel.mem_independentMeasurements_iff,
    ← LinRel.projectOutput_toAffRel]
  rfl

theorem LinRel.le_independentMeasurements {m n : ℕ} (L : LinRel k m n) :
    L ≤ L.independentMeasurements := by
  rw [← LinRel.toAffRel_le_iff, LinRel.independentMeasurements_toAffRel]
  exact L.toAffRel.le_independentMeasurements

theorem LinRel.isFunction_toAffRel_iff {m n : ℕ} (L : LinRel k m n) :
    L.toAffRel.IsFunction ↔ L.IsFunction :=
  forall_congr' fun _ ↦ existsUnique_congr fun _ ↦ LinRel.mem_toAffRel_iff

theorem LinRel.independentMeasurements_eq_of_isFunction {m n : ℕ} (hn : 0 < n)
    (L : LinRel k m n) (hfun : ∀ j : Fin n, (L.projectOutput j).IsFunction) :
    L = L.independentMeasurements := by
  rw [← LinRel.toAffRel_inj, LinRel.independentMeasurements_toAffRel]
  exact L.toAffRel.independentMeasurements_eq_of_isFunction hn
    (fun j ↦ by rw [← LinRel.projectOutput_toAffRel, LinRel.isFunction_toAffRel_iff]; exact hfun j)

/-- Superposition sum of single-source behaviors of a linear relation `L : LinRel k m n`
(`main.tex:808-820`). -/
def LinRel.superpositionSum {m n : ℕ} (L : LinRel k m n) : LinRel k m n where
  carrier := {q | ∃ vs : Fin m → (Fin n → k),
    (∀ i : Fin m, (vec1 (q.1 i), vs i) ∈ L.singleSource i) ∧ q.2 = ∑ i : Fin m, vs i}
  add_mem' := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ⟨vs₁, h₁, hv₁⟩ ⟨vs₂, h₂, hv₂⟩
    dsimp only at hv₁ hv₂
    refine ⟨fun i ↦ vs₁ i + vs₂ i, fun i ↦ ?_, ?_⟩
    · have ha := (L.singleSource i).add_mem (h₁ i) (h₂ i)
      convert ha using 2
      ext j; fin_cases j; rfl
    · change v₁ + v₂ = ∑ i : Fin m, (vs₁ i + vs₂ i)
      rw [Finset.sum_add_distrib, hv₁, hv₂]
  zero_mem' := by
    refine ⟨fun _ ↦ 0, fun i ↦ ?_, by simp⟩
    have hz : ((0 : Fin 1 → k), (0 : Fin n → k)) ∈ L.singleSource i := (L.singleSource i).zero_mem
    convert hz using 2
    ext j; fin_cases j; rfl
  smul_mem' := by
    rintro c ⟨u, v⟩ ⟨vs, h, hv⟩
    dsimp only at hv
    refine ⟨fun i ↦ c • vs i, fun i ↦ ?_, ?_⟩
    · have hs := (L.singleSource i).smul_mem c (h i)
      convert hs using 2
      ext j; fin_cases j; rfl
    · change c • v = ∑ i : Fin m, c • vs i
      rw [← Finset.smul_sum, hv]

theorem LinRel.mem_superpositionSum_iff {m n : ℕ} {L : LinRel k m n}
    {u : Fin m → k} {v : Fin n → k} :
    (u, v) ∈ L.superpositionSum ↔
      ∃ vs : Fin m → (Fin n → k),
        (∀ i : Fin m, (Pi.single i (u i), vs i) ∈ L) ∧ v = ∑ i : Fin m, vs i := by
  change (∃ vs : Fin m → (Fin n → k),
    (∀ i : Fin m, (vec1 (u i), vs i) ∈ L.singleSource i) ∧ v = ∑ i : Fin m, vs i) ↔ _
  simp only [LinRel.mem_singleSource_iff, vec1_apply]

/-- **Duality Identity (`main.tex:799-835`)**: transposing `L.superpositionSum` gives
`L.transpose.independentMeasurements`. -/
theorem LinRel.transpose_superpositionSum {m n : ℕ} (L : LinRel k m n) :
    L.superpositionSum.transpose = L.transpose.independentMeasurements := by
  ext ⟨v', u'⟩
  rw [LinRel.mem_transpose_iff]
  change (∀ u v, (u, v) ∈ L.superpositionSum → vecDot u' u = vecDot v' v) ↔
    ∀ i : Fin m, (v', vec1 (u' i)) ∈ L.transpose.projectOutput i
  simp only [← LinRel.transpose_singleSource, LinRel.mem_transpose_iff, LinRel.mem_singleSource_iff]
  constructor
  · intro h i x w hw
    let u : Fin m → k := Pi.single i (x 0)
    let vs : Fin m → (Fin n → k) := fun j ↦ if j = i then w else 0
    have hmem : (u, w) ∈ L.superpositionSum := by
      rw [LinRel.mem_superpositionSum_iff]
      refine ⟨vs, fun j ↦ ?_, ?_⟩
      · by_cases hji : j = i
        · subst hji; simpa [u, vs] using hw
        · simp only [u, vs, hji, ↓reduceIte, Pi.single_eq_of_ne hji, Pi.single_zero]
          exact L.zero_mem
      · simp [vs]
    have heq := h u w hmem
    simp only [vecDot_eq_sum, Fin.sum_univ_one, vec1_apply] at heq ⊢
    have hlhs : ∑ j : Fin m, u' j * u j = u' i * x 0 := by
      simp [u, Pi.single_apply]
    rw [hlhs] at heq
    exact heq
  · intro h u v hsup
    rw [LinRel.mem_superpositionSum_iff] at hsup
    obtain ⟨vs, hvs, rfl⟩ := hsup
    have hterm : ∀ i : Fin m, u' i * u i = vecDot v' (vs i) := fun i ↦ by
      have hi := h i (vec1 (u i)) (vs i) (hvs i)
      simpa [vecDot_eq_sum] using hi
    calc vecDot u' u
        = ∑ i : Fin m, u' i * u i := vecDot_eq_sum u' u
      _ = ∑ i : Fin m, vecDot v' (vs i) := Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = ∑ i : Fin m, ∑ j : Fin n, v' j * vs i j :=
          Finset.sum_congr rfl fun i _ ↦ vecDot_eq_sum v' (vs i)
      _ = ∑ j : Fin n, ∑ i : Fin m, v' j * vs i j := Finset.sum_comm
      _ = ∑ j : Fin n, v' j * (∑ i : Fin m, vs i) j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_apply, Finset.mul_sum]
      _ = vecDot v' (∑ i : Fin m, vs i) := (vecDot_eq_sum v' _).symm

/-- **Relational Superposition Inclusion** (`thm:superposition`, `main.tex:805-835`),
proved by transpose duality from `LinRel.le_independentMeasurements`. -/
theorem LinRel.superpositionSum_le {m n : ℕ} (L : LinRel k m n) :
    L.superpositionSum ≤ L := by
  rw [← LinRel.transpose_le_transpose_iff, LinRel.transpose_superpositionSum]
  exact L.transpose.le_independentMeasurements

/-- **Relational Superposition Equality** (`thm:superposition`, `main.tex:824-835`),
proved by transpose duality from `LinRel.independentMeasurements_eq_of_isFunction`. -/
theorem LinRel.superpositionSum_eq_of_isFunction {m n : ℕ} (hm : 0 < m)
    (L : LinRel k m n) (hfun : ∀ i : Fin m, (L.singleSource i).IsFunction) :
    L.superpositionSum = L := by
  have hfun' : ∀ i : Fin m, (L.transpose.projectOutput i).IsFunction := fun i ↦ by
    rw [← LinRel.transpose_singleSource, LinRel.isFunction_transpose_iff]
    exact hfun i
  have hT : L.transpose = L.superpositionSum.transpose := by
    rw [LinRel.transpose_superpositionSum]
    exact L.transpose.independentMeasurements_eq_of_isFunction hm hfun'
  have := congrArg LinRel.transpose hT
  simpa only [LinRel.transpose_transpose] using this.symm

end RelationalMeasurementAndSuperposition

section DiagrammaticCombinators

variable {k : Type u} [Field k]

/-! ### `GAA` Wiring Combinators for Independent Measurement and Superposition -/

/-- Discard `n` information wires via `bcounit^n`. -/
def bcounitVec : (n : ℕ) → GAA k n 0
  | 0 => .id 0
  | n + 1 => GAA.castHom rfl (by omega) (.tensor (bcounitVec n) .bcounit)

omit [Field k] in
theorem isLinear_bcounitVec (n : ℕ) : (bcounitVec (k := k) n).IsLinear := by
  induction n with
  | zero => exact .id 0
  | succ n ih => exact GAA.isLinear_castHom _ _ (.tensor ih .bcounit)

@[simp]
theorem mem_eval_bcounitVec {n : ℕ} {u : Fin n → k} {v : Fin 0 → k} :
    (u, v) ∈ (bcounitVec (k := k) n).eval ↔ True := by
  induction n generalizing v with
  | zero =>
    simp only [bcounitVec, mem_eval_id, iff_true]
    exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [bcounitVec, mem_eval_castHom, mem_eval_tensor, ih, mem_eval_bcounit, and_self]

/-- Produce `n` zero information wires via `wunit^n`. -/
def wunitVec : (n : ℕ) → GAA k 0 n
  | 0 => .id 0
  | n + 1 => GAA.castHom (by omega) rfl (.tensor (wunitVec n) .wunit)

omit [Field k] in
theorem isLinear_wunitVec (n : ℕ) : (wunitVec (k := k) n).IsLinear := by
  induction n with
  | zero => exact .id 0
  | succ n ih => exact GAA.isLinear_castHom _ _ (.tensor ih .wunit)

theorem mem_eval_wunitVec {n : ℕ} {u : Fin 0 → k} {v : Fin n → k} :
    (u, v) ∈ (wunitVec (k := k) n).eval ↔ v = 0 := by
  induction n generalizing u with
  | zero =>
    simp only [wunitVec, mem_eval_id]
    exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
  | succ n ih =>
    simp only [wunitVec, mem_eval_castHom, mem_eval_tensor, ih, mem_eval_wunit]
    constructor
    · rintro ⟨hL, hR⟩
      ext i
      by_cases hlt : i.1 < n
      · have := congrFun hL ⟨i.1, hlt⟩
        simpa [vecLeft_apply, vecCast_apply] using this
      · have hni : i.1 = n := by omega
        have hi : i = Fin.natAdd n 0 := Fin.ext (by simp [hni])
        rw [hi]; exact hR
    · rintro rfl
      exact ⟨by ext i; rfl, rfl⟩

/-- `GAA` diagram `n → 1` selecting wire `j : Fin n` and discarding all other wires with
`bcounit`. -/
def projOutGAA {n : ℕ} (j : Fin n) : GAA k n 1 :=
  GAA.castHom (by omega) (by omega)
    (.tensor (.tensor (bcounitVec j.1) (.id 1)) (bcounitVec (n - 1 - j.1)))

omit [Field k] in
theorem isLinear_projOutGAA {n : ℕ} (j : Fin n) : (projOutGAA (k := k) j).IsLinear :=
  GAA.isLinear_castHom _ _
    (.tensor (.tensor (isLinear_bcounitVec j.1) (.id 1)) (isLinear_bcounitVec (n - 1 - j.1)))

theorem mem_eval_projOutGAA {n : ℕ} (j : Fin n) {v : Fin n → k} {y : Fin 1 → k} :
    (v, y) ∈ (projOutGAA (k := k) j).eval ↔ y 0 = v j := by
  unfold projOutGAA
  simp only [mem_eval_castHom, mem_eval_tensor, mem_eval_bcounitVec, mem_eval_id, true_and,
    and_true]
  constructor
  · intro h
    have h0 := congrFun h 0
    dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at h0
    exact (vec_congr y (by simp)).trans (h0.symm.trans (vec_congr v (by simp)))
  · intro h
    ext i; fin_cases i
    dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply]
    exact (vec_congr v (by simp)).trans (h.symm.trans (vec_congr y (by simp)))

/-- `GAA` diagram `1 → m` injecting a single wire at position `i : Fin m` and plugging `wunit`
into all other `m - 1` wires. -/
def injectInGAA {m : ℕ} (i : Fin m) : GAA k 1 m :=
  GAA.castHom (by omega) (by omega)
    (.tensor (.tensor (wunitVec i.1) (.id 1)) (wunitVec (m - 1 - i.1)))

omit [Field k] in
theorem isLinear_injectInGAA {m : ℕ} (i : Fin m) : (injectInGAA (k := k) i).IsLinear :=
  GAA.isLinear_castHom _ _
    (.tensor (.tensor (isLinear_wunitVec i.1) (.id 1)) (isLinear_wunitVec (m - 1 - i.1)))

theorem mem_eval_injectInGAA {m : ℕ} (i : Fin m) {x : Fin 1 → k} {u : Fin m → k} :
    (x, u) ∈ (injectInGAA (k := k) i).eval ↔ u = Pi.single i (x 0) := by
  unfold injectInGAA
  simp only [mem_eval_castHom, mem_eval_tensor, mem_eval_wunitVec, mem_eval_id]
  constructor
  · rintro ⟨⟨hL, hM⟩, hR⟩
    ext r
    by_cases hlt : r.1 < i.1
    · have hrne : r ≠ i := fun h ↦ by omega
      rw [Pi.single_eq_of_ne hrne]
      have := congrFun hL ⟨r.1, hlt⟩
      dsimp only [vecLeft_apply, vecCast_apply] at this
      exact (vec_congr u (by simp)).trans this
    · by_cases heq : r.1 = i.1
      · have hri : r = i := Fin.ext heq
        rw [hri, Pi.single_eq_same]
        have := congrFun hM 0
        dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at this
        exact (vec_congr u (by simp)).trans (this.symm.trans (vec_congr x (by simp)))
      · have hrne : r ≠ i := fun h ↦ heq (congrArg Fin.val h)
        rw [Pi.single_eq_of_ne hrne]
        have hgt : r.1 - (i.1 + 1) < m - 1 - i.1 := by omega
        have := congrFun hR ⟨r.1 - (i.1 + 1), hgt⟩
        dsimp only [vecRight_apply, vecCast_apply] at this
        exact (vec_congr u (by simp; omega)).trans this
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · ext r
      dsimp only [vecLeft_apply, vecCast_apply, Pi.zero_apply]
      have hne : (Fin.cast (by omega : i.1 + 1 + (m - 1 - i.1) = m)
          (Fin.castAdd (m - 1 - i.1) (Fin.castAdd 1 r))) ≠ i := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      exact Pi.single_eq_of_ne hne _
    · ext r; fin_cases r
      dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply]
      have hidx : (Fin.cast (by omega : i.1 + 1 + (m - 1 - i.1) = m)
          (Fin.castAdd (m - 1 - i.1) (Fin.natAdd i.1 ⟨0, Nat.zero_lt_one⟩))) = i :=
        Fin.ext (by simp)
      rw [hidx, Pi.single_eq_same]
      exact vec_congr x (by simp)
    · ext r
      dsimp only [vecRight_apply, vecCast_apply, Pi.zero_apply]
      have hne : (Fin.cast (by omega : i.1 + 1 + (m - 1 - i.1) = m)
          (Fin.natAdd (i.1 + 1) r)) ≠ i := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      exact Pi.single_eq_of_ne hne _

/-- Duplicate `m` wires into two copies (`m → m + m`) using `bcomult` and swaps. -/
def copyVecGAA : (m : ℕ) → GAA k m (m + m)
  | 0 => .id 0
  | m + 1 =>
    GAA.castHom rfl (by omega : m + (1 + m + 1) = (m + 1) + (m + 1))
      (.comp (.tensor (copyVecGAA m) .bcomult)
        (GAA.castHom (by omega : m + (m + 1 + 1) = (m + m) + 2) rfl
          (.tensor (.id m) (.tensor (.swap m 1) (.id 1)))))

omit [Field k] in
theorem isLinear_copyVecGAA (m : ℕ) : (copyVecGAA (k := k) m).IsLinear := by
  induction m with
  | zero => exact .id 0
  | succ m ih =>
    exact GAA.isLinear_castHom _ _ (.comp (.tensor ih .bcomult)
      (GAA.isLinear_castHom _ _ (.tensor (.id m) (.tensor (.swap m 1) (.id 1)))))

theorem mem_eval_copyVecGAA {m : ℕ} {u : Fin m → k} {v : Fin (m + m) → k} :
    (u, v) ∈ (copyVecGAA (k := k) m).eval ↔ vecLeft v = u ∧ vecRight v = u := by
  induction m with
  | zero =>
    simp only [copyVecGAA, mem_eval_id]
    exact ⟨fun _ ↦ ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun _ ↦ Subsingleton.elim _ _⟩
  | succ m ih =>
    simp only [copyVecGAA, mem_eval_castHom, mem_eval_comp, mem_eval_tensor, ih,
      mem_eval_bcomult, mem_eval_id, mem_eval_swap]
    constructor
    · rintro ⟨w, ⟨⟨hwL, hwR⟩, hwb0, hwb1⟩, h1, ⟨h2a, h2b⟩, h3⟩
      constructor
      · ext i
        by_cases hlt : i.1 < m
        · have h1i := congrFun h1 ⟨i.1, hlt⟩
          have hLi := congrFun hwL ⟨i.1, hlt⟩
          dsimp only [vecLeft_apply, vecCast_apply] at h1i hLi ⊢
          exact (vec_congr v (by simp)).trans
            (h1i.symm.trans ((vec_congr w (by simp)).trans (hLi.trans (vec_congr u (by simp)))))
        · have hmi : i.1 = m := by omega
          have h20 := congrFun h2b 0
          dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at h20 hwb0 ⊢
          exact (vec_congr v (by simp [hmi])).trans
            (h20.symm.trans
              ((vec_congr w (by simp)).trans (hwb0.trans (vec_congr u (by simp [hmi])))))
      · ext i
        by_cases hlt : i.1 < m
        · have h2i := congrFun h2a ⟨i.1, hlt⟩
          have hRi := congrFun hwR ⟨i.1, hlt⟩
          dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply] at h2i hRi ⊢
          exact (vec_congr v (by simp; omega)).trans
            (h2i.symm.trans
              ((vec_congr w (by simp; omega)).trans (hRi.trans (vec_congr u (by simp)))))
        · have hmi : i.1 = m := by omega
          have h30 := congrFun h3 0
          dsimp only [vecRight_apply, vecCast_apply] at h30 hwb1 ⊢
          exact (vec_congr v (by simp; omega)).trans
            (h30.symm.trans
              ((vec_congr w (by simp; omega)).trans (hwb1.trans (vec_congr u (by simp [hmi])))))
    · rintro ⟨hL, hR⟩
      let w : Fin (m + m + 2) → k :=
        vecAppend (vecAppend (vecLeft (n := 1) u) (vecLeft (n := 1) u))
          (vec2 (u (Fin.natAdd m 0)) (u (Fin.natAdd m 0)))
      refine ⟨w, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
      · ext i; dsimp only [w, vecLeft_apply, vecCast_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp; omega), vecAppend_apply_lt _ _ _ (by simp)]
        exact vec_congr u (by simp)
      · ext i; dsimp only [w, vecLeft_apply, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
        exact vec_congr u (by simp)
      · dsimp only [w, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        exact (vec_congr (vec2 _ _) (by simp : _ = (0 : Fin 2).1)).trans rfl
      · dsimp only [w, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        exact (vec_congr (vec2 _ _) (by simp : _ = (1 : Fin 2).1)).trans rfl
      · ext i; dsimp only [w, vecLeft_apply, vecCast_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp; omega), vecAppend_apply_lt _ _ _ (by simp)]
        have hi := congrFun hL ⟨i.1, by omega⟩
        dsimp only [vecLeft_apply] at hi
        exact (vec_congr u (by simp)).trans (hi.symm.trans (vec_congr v (by simp)))
      · ext i; dsimp only [w, vecLeft_apply, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
        have hi := congrFun hR ⟨i.1, by omega⟩
        dsimp only [vecRight_apply] at hi
        exact (vec_congr u (by simp)).trans (hi.symm.trans (vec_congr v (by simp; omega)))
      · ext i; fin_cases i
        dsimp only [w, vecLeft_apply, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        have h0 := congrFun hL (Fin.natAdd m 0)
        dsimp only [vecLeft_apply] at h0
        exact (vec_congr (vec2 _ _) (by simp : _ = (0 : Fin 2).1)).trans
          (h0.symm.trans (vec_congr v (by simp)))
      · ext i; fin_cases i
        dsimp only [w, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        have h0 := congrFun hR (Fin.natAdd m 0)
        dsimp only [vecRight_apply] at h0
        exact (vec_congr (vec2 _ _) (by simp; omega : _ = (1 : Fin 2).1)).trans
          (h0.symm.trans (vec_congr v (by simp; omega)))

/-- Add two `n`-wire bundles (`n + n → n`) pointwise using `wmult` and swaps. -/
def addVecGAA : (n : ℕ) → GAA k (n + n) n
  | 0 => .id 0
  | n + 1 =>
    GAA.castHom (by omega : n + (1 + n + 1) = (n + 1) + (n + 1)) rfl
      (.comp (GAA.castHom rfl (by omega : n + (n + 1 + 1) = (n + n) + 2)
          (.tensor (.id n) (.tensor (.swap 1 n) (.id 1))))
        (.tensor (addVecGAA n) .wmult))

omit [Field k] in
theorem isLinear_addVecGAA (n : ℕ) : (addVecGAA (k := k) n).IsLinear := by
  induction n with
  | zero => exact .id 0
  | succ n ih =>
    exact GAA.isLinear_castHom _ _
      (.comp (GAA.isLinear_castHom _ _ (.tensor (.id n) (.tensor (.swap 1 n) (.id 1))))
        (.tensor ih .wmult))

theorem mem_eval_addVecGAA {n : ℕ} {u : Fin (n + n) → k} {v : Fin n → k} :
    (u, v) ∈ (addVecGAA (k := k) n).eval ↔ v = vecLeft u + vecRight u := by
  induction n with
  | zero =>
    simp only [addVecGAA, mem_eval_id]
    exact ⟨fun _ ↦ by ext i; exact i.elim0, fun _ ↦ by ext i; exact i.elim0⟩
  | succ n ih =>
    simp only [addVecGAA, mem_eval_castHom, mem_eval_comp, mem_eval_tensor, ih,
      mem_eval_wmult, mem_eval_id, mem_eval_swap]
    constructor
    · rintro ⟨w, ⟨h1, ⟨h2a, h2b⟩, h3⟩, hwL, hwR⟩
      ext i
      by_cases hlt : i.1 < n
      · have hvi := congrFun hwL ⟨i.1, hlt⟩
        have h1i := congrFun h1 ⟨i.1, hlt⟩
        have h2i := congrFun h2b ⟨i.1, hlt⟩
        dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply, Pi.add_apply] at hvi h1i h2i ⊢
        have hv1 : v i = w (Fin.castAdd 2 (Fin.castAdd n ⟨i.1, hlt⟩)) +
            w (Fin.castAdd 2 (Fin.natAdd n ⟨i.1, hlt⟩)) :=
          (vec_congr v (by simp)).trans hvi
        have hw1 : w (Fin.castAdd 2 (Fin.castAdd n ⟨i.1, hlt⟩)) = u (Fin.castAdd (n + 1) i) :=
          (vec_congr w (by simp)).trans (h1i.symm.trans (vec_congr u (by simp)))
        have hw2 : w (Fin.castAdd 2 (Fin.natAdd n ⟨i.1, hlt⟩)) = u (Fin.natAdd (n + 1) i) :=
          (vec_congr w (by simp; omega)).trans (h2i.symm.trans (vec_congr u (by simp; omega)))
        rw [hv1, hw1, hw2]
      · have hni : i.1 = n := by omega
        have h20 := congrFun h2a 0
        have h30 := congrFun h3 0
        dsimp only [vecLeft_apply, vecRight_apply, vecCast_apply, Pi.add_apply] at hwR h20 h30 ⊢
        have hv1 : v i = w (Fin.natAdd (n + n) 0) + w (Fin.natAdd (n + n) 1) :=
          (vec_congr v (by simp [hni])).trans hwR
        have hw1 : w (Fin.natAdd (n + n) 0) = u (Fin.castAdd (n + 1) i) :=
          (vec_congr w (by simp)).trans (h20.symm.trans (vec_congr u (by simp [hni])))
        have hw2 : w (Fin.natAdd (n + n) 1) = u (Fin.natAdd (n + 1) i) :=
          (vec_congr w (by simp; omega)).trans (h30.symm.trans (vec_congr u (by simp; omega)))
        rw [hv1, hw1, hw2]
    · rintro rfl
      let u₁ : Fin (n + 1) → k := vecLeft (m := n + 1) (n := n + 1) u
      let u₂ : Fin (n + 1) → k := vecRight (m := n + 1) (n := n + 1) u
      let w : Fin (n + n + 2) → k :=
        vecAppend (vecAppend (vecLeft (n := 1) u₁) (vecLeft (n := 1) u₂))
          (vec2 (u₁ (Fin.natAdd n 0)) (u₂ (Fin.natAdd n 0)))
      refine ⟨w, ⟨?_, ⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
      · ext i; dsimp only [w, u₁, vecLeft_apply, vecCast_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp; omega), vecAppend_apply_lt _ _ _ (by simp)]
        exact vec_congr u (by simp)
      · ext i; fin_cases i
        dsimp only [w, u₁, vecLeft_apply, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        exact (vec_congr u (by simp)).trans
          (vec_congr (vec2 _ _) (by simp : (0 : Fin 2).1 = _))
      · ext i; dsimp only [w, u₂, vecLeft_apply, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
        exact vec_congr u (by simp; omega)
      · ext i; fin_cases i
        dsimp only [w, u₂, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        exact (vec_congr u (by simp; omega)).trans
          (vec_congr (vec2 _ _) (by simp; omega : (1 : Fin 2).1 = _))
      · ext i; dsimp only [w, u₁, u₂, vecLeft_apply, vecRight_apply, vecCast_apply, Pi.add_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp; omega), vecAppend_apply_lt _ _ _ (by simp),
          vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
        congr 1
        exact vec_congr u (by simp)
      · dsimp only [w, u₁, u₂, vecLeft_apply, vecRight_apply, vecCast_apply, Pi.add_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
        have h0 : vec2 (u (Fin.castAdd (n + 1) (Fin.natAdd n 0)))
            (u (Fin.natAdd (n + 1) (Fin.natAdd n 0)))
              ⟨(Fin.natAdd (n + n) (0 : Fin 2)).1 - (n + n), by simp⟩ =
            u (Fin.castAdd (n + 1) (Fin.natAdd n 0)) :=
          vec_congr (vec2 _ _) (by simp : _ = (0 : Fin 2).1)
        have h1 : vec2 (u (Fin.castAdd (n + 1) (Fin.natAdd n 0)))
            (u (Fin.natAdd (n + 1) (Fin.natAdd n 0)))
              ⟨(Fin.natAdd (n + n) (1 : Fin 2)).1 - (n + n), by simp⟩ =
            u (Fin.natAdd (n + 1) (Fin.natAdd n 0)) :=
          vec_congr (vec2 _ _) (by simp : _ = (1 : Fin 2).1)
        rw [h0, h1]
        congr 1

end DiagrammaticCombinators

section CircuitTheorems

/-! ### Circuit-Level Single Measurement, Independent Measurement, Single Source & Superposition -/

/-- Single-meter circuit obtained by plugging `bcounit` into every meter output except `j`
(`main.tex:721-728`). -/
def singleMeasurementCirc {m n : ℕ}
    (C : EECirc (List.replicate m .info) (List.replicate n .info)) (j : Fin n) :
    EECirc (List.replicate m .info) [.info] :=
  .comp C (.ofGAA (projOutGAA j))

theorem mem_eval_singleMeasurementCirc {m n : ℕ}
    (C : EECirc (List.replicate m .info) (List.replicate n .info)) (j : Fin n)
    {u : Fin (semObj (List.replicate m .info)) → RatFunc ℝ} {y : Fin 1 → RatFunc ℝ} :
    (u, y) ∈ (singleMeasurementCirc C j).eval ↔
      ∃ v : Fin (semObj (List.replicate n .info)) → RatFunc ℝ,
        (u, v) ∈ C.eval ∧ vecCast (semObj_replicate_info n) v j = y 0 := by
  dsimp only [singleMeasurementCirc]
  rw [mem_eval_circ_comp]
  constructor
  · rintro ⟨v, hC, hp⟩
    rw [mem_eval_ofGAA, mem_eval_projOutGAA] at hp
    exact ⟨v, hC, hp.symm⟩
  · rintro ⟨v, hC, hv⟩
    refine ⟨v, hC, ?_⟩
    rw [mem_eval_ofGAA, mem_eval_projOutGAA]
    exact hv.symm

/-- Combine `r` single-output closed circuits `fs : Fin r → EECirc (info^m) [info]` by copying
inputs and running each circuit in parallel (`main.tex:744`). -/
def combineMeasurementsCirc {m : ℕ} :
    {r : ℕ} → (Fin r → EECirc (List.replicate m .info) [.info]) →
      EECirc (List.replicate m .info) (List.replicate r .info)
  | 0, _ => .ofGAA (bcounitVec m)
  | r + 1, fs =>
    have hrep : List.replicate r WireType.info ++ [WireType.info] =
        List.replicate (r + 1) WireType.info := by
      rw [List.replicate_succ']
    have hrep2 : List.replicate m WireType.info ++ List.replicate m WireType.info =
        List.replicate (m + m) WireType.info := by
      rw [List.replicate_add]
    .comp (.ofGAA (copyVecGAA m))
      (.comp (.castHom hrep2 hrep
        (.tensor (combineMeasurementsCirc (fun j ↦ fs j.castSucc)) (fs (Fin.last r))))
        (.id _))

theorem mem_eval_combineMeasurementsCirc {m r : ℕ}
    (fs : Fin r → EECirc (List.replicate m .info) [.info])
    {u : Fin (semObj (List.replicate m .info)) → RatFunc ℝ}
    {v : Fin (semObj (List.replicate r .info)) → RatFunc ℝ} :
    (u, v) ∈ (combineMeasurementsCirc fs).eval ↔
      ∀ j : Fin r, (u, vec1 (vecCast (semObj_replicate_info r) v j)) ∈ (fs j).eval := by
  induction r with
  | zero =>
    simp only [combineMeasurementsCirc, mem_eval_ofGAA, mem_eval_bcounitVec, IsEmpty.forall_iff]
  | succ r ih =>
    dsimp only [combineMeasurementsCirc]
    simp only [mem_eval_circ_comp, mem_eval_circ_id, exists_eq_right, mem_eval_ofGAA,
      mem_eval_copyVecGAA, mem_eval_circ_castHom, mem_eval_circ_tensor]
    constructor
    · rintro ⟨w, ⟨hwL, hwR⟩, hprev, hlast⟩ j
      refine Fin.lastCases ?_ ?_ j
      · have harg : vecRight (vecCast (semObj_append (List.replicate m .info)
            (List.replicate m .info))
            (vecCast (congrArg semObj (List.replicate_add m m WireType.info)) w)) = u := by
          ext i
          have h := congrFun hwR (Fin.cast (semObj_replicate_info m) i)
          dsimp only [vecRight_apply, vecCast_apply] at h ⊢
          exact (vec_congr w (by simp)).trans (h.trans (vec_congr u (by simp)))
        have hout : vecRight (vecCast (semObj_append (List.replicate r .info) [.info])
            (vecCast (congrArg semObj (List.replicate_succ' (n := r) (a := WireType.info))) v)) =
            vec1 (vecCast (semObj_replicate_info (r + 1)) v (Fin.last r)) := by
          ext i; fin_cases i
          exact vec_congr v (by simp)
        rw [harg, hout] at hlast
        exact hlast
      · intro j'
        have harg : vecLeft (vecCast (semObj_append (List.replicate m .info)
            (List.replicate m .info))
            (vecCast (congrArg semObj (List.replicate_add m m WireType.info)) w)) = u := by
          ext i
          have h := congrFun hwL (Fin.cast (semObj_replicate_info m) i)
          dsimp only [vecLeft_apply, vecCast_apply] at h ⊢
          exact (vec_congr w (by simp)).trans (h.trans (vec_congr u (by simp)))
        rw [harg, ih] at hprev
        have hprev' := hprev j'
        convert hprev' using 2
        ext i; fin_cases i
        exact vec_congr v (by simp)
    · intro hall
      let w : Fin (semObj (List.replicate (m + m) .info)) → RatFunc ℝ :=
        vecCast (semObj_replicate_info (m + m)).symm
          (vecAppend (vecCast (semObj_replicate_info m) u) (vecCast (semObj_replicate_info m) u))
      refine ⟨w, ⟨?_, ?_⟩, ?_, ?_⟩
      · ext i; dsimp only [w, vecLeft_apply, vecCast_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp)]
        exact vec_congr u (by simp)
      · ext i; dsimp only [w, vecRight_apply, vecCast_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp)]
        exact vec_congr u (by simp)
      · have harg : vecLeft (vecCast (semObj_append (List.replicate m .info)
            (List.replicate m .info))
            (vecCast (congrArg semObj (List.replicate_add m m WireType.info)) w)) = u := by
          ext i; dsimp only [w, vecLeft_apply, vecCast_apply]
          have hi : i.1 < m := by simpa [semObj_replicate_info] using i.2
          rw [vecAppend_apply_lt _ _ _ (by simp [hi])]
          exact vec_congr u (by simp)
        rw [harg, ih]
        intro j'
        convert hall j'.castSucc using 2
        ext i; fin_cases i
        exact vec_congr v (by simp)
      · have harg : vecRight (vecCast (semObj_append (List.replicate m .info)
            (List.replicate m .info))
            (vecCast (congrArg semObj (List.replicate_add m m WireType.info)) w)) = u := by
          ext i; dsimp only [w, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp [semObj_replicate_info])]
          exact vec_congr u (by simp)
        have hout : vecRight (vecCast (semObj_append (List.replicate r .info) [.info])
            (vecCast (congrArg semObj (List.replicate_succ' (n := r) (a := WireType.info))) v)) =
            vec1 (vecCast (semObj_replicate_info (r + 1)) v (Fin.last r)) := by
          ext i; fin_cases i
          exact vec_congr v (by simp)
        rw [harg, hout]
        exact hall (Fin.last r)

/-- The independent-measurement circuit on the right-hand side of **Theorem `thm:im`**
(`main.tex:744`). -/
def independentMeasurementsCirc {m n : ℕ}
    (C : EECirc (List.replicate m .info) (List.replicate n .info)) :
    EECirc (List.replicate m .info) (List.replicate n .info) :=
  combineMeasurementsCirc (singleMeasurementCirc C)

theorem mem_eval_independentMeasurementsCirc {m n : ℕ}
    (C : EECirc (List.replicate m .info) (List.replicate n .info))
    {u : Fin (semObj (List.replicate m .info)) → RatFunc ℝ}
    {v : Fin (semObj (List.replicate n .info)) → RatFunc ℝ} :
    (u, v) ∈ (independentMeasurementsCirc C).eval ↔
      ∀ j : Fin n,
        (u, vec1 (vecCast (semObj_replicate_info n) v j)) ∈ (singleMeasurementCirc C j).eval :=
  mem_eval_combineMeasurementsCirc (singleMeasurementCirc C)

/-- **Theorem `thm:im` (Independent Measurement Theorem, inclusion; `main.tex:730-745`)**:
the simultaneous behavior of `n` measurements is contained in the independent combination of
measuring one meter at a time (`C ≤ᴵ independentMeasurementsCirc C`). -/
theorem independent_measurement_le {m n : ℕ}
    (C : EECirc (List.replicate m .info) (List.replicate n .info)) :
    SemLe C (independentMeasurementsCirc C) := by
  rintro ⟨u, v⟩ huv
  rw [independentMeasurementsCirc, mem_eval_combineMeasurementsCirc]
  intro j
  rw [mem_eval_singleMeasurementCirc]
  exact ⟨v, huv, rfl⟩

/-- **Theorem `thm:im` (Independent Measurement Theorem, equality; `main.tex:749-750`)**:
when `0 < n` and every individual measurement `singleMeasurementCirc C j` is a function of the
inputs (`AffRel.IsFunction`), simultaneous measurement equals independent measurement
(`C ≃ᴵ independentMeasurementsCirc C`). -/
theorem independent_measurement_eq {m n : ℕ} (hn : 0 < n)
    (C : EECirc (List.replicate m .info) (List.replicate n .info))
    (hfun : ∀ j : Fin n, (singleMeasurementCirc C j).eval.IsFunction) :
    SemEq C (independentMeasurementsCirc C) := by
  apply le_antisymm (independent_measurement_le C)
  rintro ⟨u, v⟩ hv
  rw [independentMeasurementsCirc, mem_eval_combineMeasurementsCirc] at hv
  have h0 := (mem_eval_singleMeasurementCirc C ⟨0, hn⟩).mp (hv ⟨0, hn⟩)
  obtain ⟨w₀, hw₀, _⟩ := h0
  have hvw : v = w₀ := by
    ext idx
    let j : Fin n := Fin.cast (semObj_replicate_info n) idx
    have hj_v : (u, vec1 (vecCast (semObj_replicate_info n) v j)) ∈
        (singleMeasurementCirc C j).eval := hv j
    have hj_w : (u, vec1 (vecCast (semObj_replicate_info n) w₀ j)) ∈
        (singleMeasurementCirc C j).eval :=
      (mem_eval_singleMeasurementCirc C j).mpr ⟨w₀, hw₀, rfl⟩
    have huniq := congrFun ((hfun j u).unique hj_v hj_w) 0
    exact (vec_congr v (by simp [j])).trans (huniq.trans (vec_congr w₀ (by simp [j])))
  rw [hvw]
  exact hw₀

/-! ### Sharpness Example (`main.tex:764-775`): Short-Circuited Controlled Voltage Source -/

/-- A closed circuit with a short-circuited controlled voltage source and two series ammeters
(`main.tex:764-775`). The simultaneous behavior requires `v_in = 0` and `a₁ = a₂`, whereas
measuring each ammeter separately allows arbitrary `a₁, a₂`, yielding strict inclusion. -/
def shortCircuitedTwoAmmeterCirc :
    EECirc (List.replicate 1 .info) (List.replicate 2 .info) :=
  let body : EECirc [.info, .elec] [.info, .info, .elec] :=
    .comp .cvsource
      (.comp .ampmeter (.tensor (.id [.info]) .ampmeter))
  .comp (.castHom (rfl : [WireType.info] ++ [] = [WireType.info]) rfl
      (.tensor (.id [.info]) .cup))
    (.comp (.castHom
        (rfl : ([WireType.info] ++ [WireType.elec]) ++ [WireType.elec] =
          [WireType.info] ++ [WireType.elec, WireType.elec])
        (rfl : ([WireType.info, WireType.info] ++ [WireType.elec]) ++ [WireType.elec] =
          [WireType.info, WireType.info] ++ [WireType.elec, WireType.elec])
        (.tensor body .wire))
      (.tensor (.id [.info, .info]) .cap))

theorem mem_eval_shortCircuitedTwoAmmeterCirc {u : Fin 1 → RatFunc ℝ} {v : Fin 2 → RatFunc ℝ} :
    (u, v) ∈ shortCircuitedTwoAmmeterCirc.eval ↔ u 0 = 0 ∧ v 0 = v 1 := by
  dsimp only [shortCircuitedTwoAmmeterCirc]
  simp only [EECirc.eval_comp, AffRel.mem_comp_iff]
  constructor
  · rintro ⟨w₁, h1, w₂, h2, h3⟩
    let w₁' : Fin 5 → RatFunc ℝ := w₁
    let w₂' : Fin 6 → RatFunc ℝ := w₂
    have ⟨h1id, h1cup⟩ := mem_eval_circ_tensor.mp ((mem_eval_circ_castHom _ _ _).mp h1)
    have h1id' := mem_eval_circ_id.mp h1id
    have h1cup' := mem_eval_cup.mp h1cup
    have ⟨hbody, hW⟩ := mem_eval_circ_tensor.mp ((mem_eval_circ_castHom _ _ _).mp h2)
    have hW' := mem_eval_wire.mp hW
    simp only [EECirc.eval_comp, AffRel.mem_comp_iff] at hbody
    rcases hbody with ⟨z₁, hcv, z₂, ha1, ha2t⟩
    have hcv' := mem_eval_cvsource.mp hcv
    have ha1' := mem_eval_ampmeter.mp ha1
    have ⟨hid2, ha2⟩ := mem_eval_circ_tensor.mp ha2t
    have hid2' := mem_eval_circ_id.mp hid2
    have ha2' := mem_eval_ampmeter.mp ha2
    have ⟨h3id, h3cap⟩ := mem_eval_circ_tensor.mp h3
    have h3id' := mem_eval_circ_id.mp h3id
    have h3cap' := mem_eval_cap.mp h3cap
    have hu0 : u 0 = w₁' 0 := congrFun h1id' 0
    have hv0 : w₂' 0 = v 0 := congrFun h3id' 0
    have hv1 : w₂' 1 = v 1 := congrFun h3id' 1
    have hphi_loop : w₂' 2 = w₁' 1 := by
      have hc1 : w₁' 1 = w₁' 3 := h1cup'.1
      have hw : w₁' 3 = w₂' 4 := hW'.1
      have hc2 : w₂' 2 = w₂' 4 := h3cap'.1
      exact hc2.trans (hw.symm.trans hc1.symm)
    have hphi_z1 : z₁ 0 - w₁' 1 = w₁' 0 := hcv'.2
    have hphi_z2 : z₂ 1 = z₁ 0 := ha1'.2.2
    have hphi_w2 : w₂' 2 = z₂ 1 := ha2'.2.2
    have hu_zero : u 0 = 0 := by
      rw [hu0]
      linear_combination -hphi_z1 + hphi_loop - hphi_w2 - hphi_z2
    have ha_eq : v 0 = v 1 := by
      have ha1_out : z₂ 0 = z₁ 1 := ha1'.2.1
      have ha1_i : z₁ 1 = z₂ 2 := ha1'.1
      have ha2_out : w₂' 1 = z₂ 2 := ha2'.2.1
      have hpass : z₂ 0 = w₂' 0 := congrFun hid2' 0
      rw [← hv0, ← hv1, ← hpass, ha1_out, ha1_i, ha2_out]
    exact ⟨hu_zero, ha_eq⟩
  · rintro ⟨hu0, hv01⟩
    let i : RatFunc ℝ := v 0
    let w₁ : Fin 5 → RatFunc ℝ := ![0, 0, i, 0, -i]
    let z₁ : Fin 2 → RatFunc ℝ := ![0, i]
    let z₂ : Fin 3 → RatFunc ℝ := ![i, 0, i]
    let w₂ : Fin 6 → RatFunc ℝ := ![i, i, 0, i, 0, -i]
    refine ⟨w₁, ?_, w₂, ?_, ?_⟩
    · refine (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr ⟨?_, ?_⟩)
      · exact mem_eval_circ_id.mpr (by ext j; fin_cases j; exact hu0)
      · exact mem_eval_cup.mpr ⟨rfl, by change i + -i = 0; ring⟩
    · refine (mem_eval_circ_castHom _ _ _).mpr (mem_eval_circ_tensor.mpr ⟨?_, ?_⟩)
      · simp only [EECirc.eval_comp, AffRel.mem_comp_iff]
        refine ⟨z₁, mem_eval_cvsource.mpr ⟨rfl, by change (0 : RatFunc ℝ) - 0 = 0; ring⟩, z₂,
          mem_eval_ampmeter.mpr ⟨rfl, rfl, rfl⟩,
          mem_eval_circ_tensor.mpr ⟨mem_eval_circ_id.mpr (by ext j; fin_cases j; rfl),
            mem_eval_ampmeter.mpr ⟨rfl, rfl, rfl⟩⟩⟩
      · exact mem_eval_wire.mpr ⟨rfl, rfl⟩
    · refine mem_eval_circ_tensor.mpr ⟨mem_eval_circ_id.mpr ?_,
        mem_eval_cap.mpr ⟨rfl, by change i + -i = 0; ring⟩⟩
      ext j; fin_cases j
      · rfl
      · exact hv01

/-- Sharpness witness for **Theorem `thm:im`** (`main.tex:764-775`):
the short-circuited controlled voltage source with two ammeters has strictly smaller simultaneous
behavior than independent-measurement behavior (`shortCircuitedTwoAmmeterCirc.eval <
(independentMeasurementsCirc shortCircuitedTwoAmmeterCirc).eval`). -/
theorem independent_measurement_strict_example :
    shortCircuitedTwoAmmeterCirc.eval <
      (independentMeasurementsCirc shortCircuitedTwoAmmeterCirc).eval := by
  refine lt_of_le_of_ne (independent_measurement_le shortCircuitedTwoAmmeterCirc) ?_
  intro heq
  have hmem : (vec1 0, vec2 0 1) ∈
      (independentMeasurementsCirc shortCircuitedTwoAmmeterCirc).eval := by
    rw [independentMeasurementsCirc, mem_eval_combineMeasurementsCirc]
    intro j
    rw [mem_eval_singleMeasurementCirc]
    fin_cases j
    · exact ⟨vec2 0 0, mem_eval_shortCircuitedTwoAmmeterCirc.mpr ⟨rfl, rfl⟩, rfl⟩
    · exact ⟨vec2 1 1, mem_eval_shortCircuitedTwoAmmeterCirc.mpr ⟨rfl, rfl⟩, rfl⟩
  rw [← heq] at hmem
  have h01 := (mem_eval_shortCircuitedTwoAmmeterCirc.mp hmem).2
  exact zero_ne_one h01

/-! ### Superposition Theorem (`thm:superposition`, `main.tex:805-848`) -/

/-- Single-source circuit obtained by plugging `wunit` (zero) into every source input except `i`
(`main.tex:788-797`). -/
def singleSourceCirc {m n : ℕ}
    (C : EECirc (List.replicate m .info) (List.replicate n .info)) (i : Fin m) :
    EECirc [.info] (List.replicate n .info) :=
  .comp (.ofGAA (injectInGAA i)) C

theorem mem_eval_singleSourceCirc {m n : ℕ}
    (C : EECirc (List.replicate m .info) (List.replicate n .info)) (i : Fin m)
    {x : Fin 1 → RatFunc ℝ} {v : Fin (semObj (List.replicate n .info)) → RatFunc ℝ} :
    (x, v) ∈ (singleSourceCirc C i).eval ↔
      (vecCast (semObj_replicate_info m).symm (Pi.single i (x 0)), v) ∈ C.eval := by
  dsimp only [singleSourceCirc]
  rw [mem_eval_circ_comp]
  constructor
  · rintro ⟨u, hinj, hC⟩
    rw [mem_eval_ofGAA, mem_eval_injectInGAA] at hinj
    have hu : u = vecCast (semObj_replicate_info m).symm (Pi.single i (x 0)) := by
      ext r
      have h := congrFun hinj (Fin.cast (semObj_replicate_info m) r)
      dsimp only [vecCast_apply] at h ⊢
      exact (vec_congr u (by simp)).trans h
    rw [← hu]
    exact hC
  · intro hC
    refine ⟨vecCast (semObj_replicate_info m).symm (Pi.single i (x 0)), ?_, hC⟩
    rw [mem_eval_ofGAA, mem_eval_injectInGAA]
    ext r
    simp [vecCast_apply]

/-- Combine `r` single-input closed circuits `gs : Fin r → EECirc [info] (info^n)` by running
them in parallel and summing their outputs (`main.tex:811`). -/
def combineSourcesCirc {n : ℕ} :
    {r : ℕ} → (Fin r → EECirc [.info] (List.replicate n .info)) →
      EECirc (List.replicate r .info) (List.replicate n .info)
  | 0, _ => .ofGAA (wunitVec n)
  | r + 1, gs =>
    have hrep : List.replicate r WireType.info ++ [WireType.info] =
        List.replicate (r + 1) WireType.info := by
      rw [List.replicate_succ']
    have hrep2 : List.replicate n WireType.info ++ List.replicate n WireType.info =
        List.replicate (n + n) WireType.info := by
      rw [List.replicate_add]
    .comp (.castHom hrep hrep2
        (.tensor (combineSourcesCirc (fun i ↦ gs i.castSucc)) (gs (Fin.last r))))
      (.ofGAA (addVecGAA n))

theorem mem_eval_combineSourcesCirc {r n : ℕ}
    (gs : Fin r → EECirc [.info] (List.replicate n .info))
    {u : Fin (semObj (List.replicate r .info)) → RatFunc ℝ}
    {v : Fin (semObj (List.replicate n .info)) → RatFunc ℝ} :
    (u, v) ∈ (combineSourcesCirc gs).eval ↔
      ∃ vs : Fin r → (Fin n → RatFunc ℝ),
        (∀ i : Fin r,
          (vec1 (vecCast (semObj_replicate_info r) u i),
            vecCast (semObj_replicate_info n).symm (vs i)) ∈ (gs i).eval) ∧
        vecCast (semObj_replicate_info n) v = ∑ i : Fin r, vs i := by
  induction r generalizing v with
  | zero =>
    simp only [combineSourcesCirc, mem_eval_ofGAA, mem_eval_wunitVec]
    constructor
    · intro h; exact ⟨Fin.elim0, fun i ↦ i.elim0, by simpa using h⟩
    · rintro ⟨_, _, h⟩; simpa using h
  | succ r ih =>
    dsimp only [combineSourcesCirc]
    rw [mem_eval_circ_comp]
    simp only [mem_eval_circ_castHom, mem_eval_circ_tensor, mem_eval_ofGAA, mem_eval_addVecGAA, ih]
    constructor
    · rintro ⟨w, ⟨⟨vs_prev, hprev, hwL⟩, hlast⟩, hwsum⟩
      let v_last : Fin n → RatFunc ℝ :=
        vecCast (semObj_replicate_info n)
          (vecRight (vecCast (semObj_append (List.replicate n .info) (List.replicate n .info))
            (vecCast (congrArg semObj (List.replicate_add n n WireType.info)) w)))
      refine ⟨Fin.snoc vs_prev v_last, fun i ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ ?_ i
        · simp only [Fin.snoc_last]
          convert hlast using 2
          · ext a; fin_cases a; exact vec_congr u (by simp)
          · ext a; exact vec_congr w (by simp)
        · intro i'
          simp only [Fin.snoc_castSucc]
          convert hprev i' using 2
          ext a; fin_cases a; exact vec_congr u (by simp)
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        rw [hwsum]
        ext j
        dsimp only [v_last, Pi.add_apply, vecLeft_apply, vecRight_apply, vecCast_apply]
        have hL := congrFun hwL j
        dsimp only [vecLeft_apply, vecCast_apply] at hL
        rw [← hL]
        congr 1
        exact vec_congr w (by simp)
    · rintro ⟨vs, hvs, hvsum⟩
      let wL : Fin n → RatFunc ℝ := ∑ i : Fin r, vs i.castSucc
      let wR : Fin n → RatFunc ℝ := vs (Fin.last r)
      let w : Fin (semObj (List.replicate (n + n) .info)) → RatFunc ℝ :=
        vecCast (semObj_replicate_info (n + n)).symm (vecAppend wL wR)
      refine ⟨w, ⟨⟨fun i ↦ vs i.castSucc, fun i ↦ ?_, ?_⟩, ?_⟩, ?_⟩
      · convert hvs i.castSucc using 2
        ext a; fin_cases a; exact vec_congr u (by simp)
      · ext j; dsimp only [w, wL, vecLeft_apply, vecCast_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp)]
        exact vec_congr (∑ i : Fin r, vs i.castSucc) (by simp)
      · convert hvs (Fin.last r) using 2
        · ext a; fin_cases a; exact vec_congr u (by simp)
        · ext j; dsimp only [w, wR, vecRight_apply, vecCast_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp [semObj_replicate_info])]
          exact vec_congr wR (by simp)
      · rw [hvsum, Fin.sum_univ_castSucc]
        ext j; dsimp only [w, wL, wR, vecLeft_apply, vecRight_apply, vecCast_apply, Pi.add_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp), vecAppend_apply_ge _ _ _ (by simp)]
        congr 1
        exact vec_congr wR (by simp)

/-- The superposition circuit on the left-hand side of **Theorem `thm:superposition`**
(`main.tex:811`). -/
def superpositionCirc {m n : ℕ}
    (C : EECirc (List.replicate m .info) (List.replicate n .info)) :
    EECirc (List.replicate m .info) (List.replicate n .info) :=
  combineSourcesCirc (singleSourceCirc C)

theorem mem_eval_superpositionCirc {m n : ℕ}
    (C : EECirc (List.replicate m .info) (List.replicate n .info))
    {u : Fin (semObj (List.replicate m .info)) → RatFunc ℝ}
    {v : Fin (semObj (List.replicate n .info)) → RatFunc ℝ} :
    (u, v) ∈ (superpositionCirc C).eval ↔
      ∃ vs : Fin m → (Fin n → RatFunc ℝ),
        (∀ i : Fin m,
          (vec1 (vecCast (semObj_replicate_info m) u i),
            vecCast (semObj_replicate_info n).symm (vs i)) ∈ (singleSourceCirc C i).eval) ∧
        vecCast (semObj_replicate_info n) v = ∑ i : Fin m, vs i :=
  mem_eval_combineSourcesCirc (singleSourceCirc C)

private theorem eval_superpositionCirc_eq {m n : ℕ}
    (C : EECirc (List.replicate m .info) (List.replicate n .info))
    {L : LinRel (RatFunc ℝ) m n}
    (hL : ∀ u v, (u, v) ∈ C.eval ↔
      (vecCast (semObj_replicate_info m) u, vecCast (semObj_replicate_info n) v) ∈ L) :
    ∀ u v, (u, v) ∈ (superpositionCirc C).eval ↔
      (vecCast (semObj_replicate_info m) u, vecCast (semObj_replicate_info n) v) ∈
        L.superpositionSum := by
  intro u v
  rw [superpositionCirc, mem_eval_combineSourcesCirc, LinRel.mem_superpositionSum_iff]
  constructor
  · rintro ⟨vs, hvs, hvsum⟩
    refine ⟨vs, fun i ↦ ?_, hvsum⟩
    have hi := (mem_eval_singleSourceCirc C i).mp (hvs i)
    have hmem := (hL _ _).mp hi
    convert hmem using 2
    · ext a; simp [vecCast_apply]
    · ext a; simp [vecCast_apply]
  · rintro ⟨vs, hvs, hvsum⟩
    refine ⟨vs, fun i ↦ ?_, hvsum⟩
    rw [mem_eval_singleSourceCirc, hL]
    convert hvs i using 2
    · ext a; simp [vecCast_apply]
    · ext a; simp [vecCast_apply]

/-- **Theorem `thm:superposition` (Superposition Theorem, inclusion; `main.tex:805-835`)**:
for any source-free closed circuit `C : EECirc (info^m) (info^n)`, the sum of single-source
behaviors is contained in the full circuit behavior (`superpositionCirc C ≤ᴵ C`). Proved via
`LinRel.transpose` duality from the Independent Measurement Theorem. -/
theorem superposition_le {m n : ℕ}
    (C : EECirc (List.replicate m .info) (List.replicate n .info))
    (hlin : C.IsSourceFree) :
    SemLe (superpositionCirc C) C := by
  obtain ⟨L₀, hL₀⟩ := EECirc.exists_linRel_of_isSourceFree hlin
  let L : LinRel (RatFunc ℝ) m n :=
    { carrier := {q | (vecCast (semObj_replicate_info m).symm q.1,
          vecCast (semObj_replicate_info n).symm q.2) ∈ L₀}
      add_mem' := fun {x y} hx hy ↦ by
        have h := L₀.add_mem hx hy
        exact h
      zero_mem' := L₀.zero_mem
      smul_mem' := fun c {x} hx ↦ L₀.smul_mem c hx }
  have hL : ∀ u v, (u, v) ∈ C.eval ↔
      (vecCast (semObj_replicate_info m) u, vecCast (semObj_replicate_info n) v) ∈ L := by
    intro u v
    rw [hL₀, LinRel.mem_toAffRel_iff]
    change (u, v) ∈ L₀ ↔
      (vecCast (semObj_replicate_info m).symm (vecCast (semObj_replicate_info m) u),
        vecCast (semObj_replicate_info n).symm (vecCast (semObj_replicate_info n) v)) ∈ L₀
    simp
  rintro ⟨u, v⟩ huv
  rw [eval_superpositionCirc_eq C hL] at huv
  exact (hL u v).mpr (L.superpositionSum_le huv)

/-- **Theorem `thm:superposition` (Superposition Theorem, equality; `main.tex:824-835`)**:
if `0 < m` and the outputs are a function (`AffRel.IsFunction`) of each individually activated
source, then the superposition sum equals the circuit behavior (`superpositionCirc C ≃ᴵ C`).
Proved via `LinRel.transpose` duality from `independentMeasurements_eq_of_isFunction`. -/
theorem superposition_eq {m n : ℕ} (hm : 0 < m)
    (C : EECirc (List.replicate m .info) (List.replicate n .info))
    (hlin : C.IsSourceFree)
    (hfun : ∀ i : Fin m, (singleSourceCirc C i).eval.IsFunction) :
    SemEq (superpositionCirc C) C := by
  obtain ⟨L₀, hL₀⟩ := EECirc.exists_linRel_of_isSourceFree hlin
  let L : LinRel (RatFunc ℝ) m n :=
    { carrier := {q | (vecCast (semObj_replicate_info m).symm q.1,
          vecCast (semObj_replicate_info n).symm q.2) ∈ L₀}
      add_mem' := fun {x y} hx hy ↦ L₀.add_mem hx hy
      zero_mem' := L₀.zero_mem
      smul_mem' := fun c {x} hx ↦ L₀.smul_mem c hx }
  have hL : ∀ u v, (u, v) ∈ C.eval ↔
      (vecCast (semObj_replicate_info m) u, vecCast (semObj_replicate_info n) v) ∈ L := by
    intro u v
    rw [hL₀, LinRel.mem_toAffRel_iff]
    change (u, v) ∈ L₀ ↔
      (vecCast (semObj_replicate_info m).symm (vecCast (semObj_replicate_info m) u),
        vecCast (semObj_replicate_info n).symm (vecCast (semObj_replicate_info n) v)) ∈ L₀
    simp
  have hfunL : ∀ i : Fin m, (L.singleSource i).IsFunction := by
    intro i x
    obtain ⟨v, hv, hvuniq⟩ := hfun i x
    refine ⟨vecCast (semObj_replicate_info n) v, ?_, ?_⟩
    · dsimp only
      rw [LinRel.mem_singleSource_iff]
      have h1 := (mem_eval_singleSourceCirc C i).mp hv
      have h2 := (hL _ _).mp h1
      convert h2 using 2
      ext a; simp [vecCast_apply]
    · intro w hw
      rw [LinRel.mem_singleSource_iff] at hw
      have hw' : (x, vecCast (semObj_replicate_info n).symm w) ∈ (singleSourceCirc C i).eval := by
        rw [mem_eval_singleSourceCirc, hL]
        convert hw using 2 <;> (ext a; simp [vecCast_apply])
      have heq := hvuniq _ hw'
      have hcongr := congrArg (vecCast (semObj_replicate_info n)) heq
      simpa [vecCast_apply] using hcongr
  have hEqL : L.superpositionSum = L := L.superpositionSum_eq_of_isFunction hm hfunL
  ext ⟨u, v⟩
  rw [eval_superpositionCirc_eq C hL, hEqL, hL]

/-! ### Superposition Extension for Circuits with Independent Sources (`main.tex:838-848`) -/

/-- Superposition for circuits with independent sources (`main.tex:838-848`):
if a closed circuit `C : EECirc (info^m) (info^n)` is obtained from a source-free circuit
`Ctilde : EECirc (info^(m + k)) (info^n)` by fixing the `k` independent source values `c : Fin k →
RatFunc ℝ`, and `Czero` is `Ctilde` with all independent sources turned off (`0`), then:
- (inclusion) adding any zero-input response `v₀` of `C` to single-source responses `vs i` of
  `Czero` yields a valid response of `C`;
- (equality) if `C` has a unique zero-input response and every single-source activation of `Czero`
  is a function, then every response of `C` decomposes uniquely in this way. -/
theorem superposition_with_independent_sources {m k n : ℕ}
    (Ctilde : EECirc (List.replicate (m + k) .info) (List.replicate n .info))
    (hlin : Ctilde.IsSourceFree) (c : Fin k → RatFunc ℝ)
    (C Czero : EECirc (List.replicate m .info) (List.replicate n .info))
    (hC : ∀ u v, (u, v) ∈ C.eval ↔
      (vecCast (semObj_replicate_info (m + k)).symm
        (vecAppend (vecCast (semObj_replicate_info m) u) c), v) ∈ Ctilde.eval)
    (hCzero : ∀ u v, (u, v) ∈ Czero.eval ↔
      (vecCast (semObj_replicate_info (m + k)).symm
        (vecAppend (vecCast (semObj_replicate_info m) u) 0), v) ∈ Ctilde.eval) :
    (∀ u v₀ (vs : Fin m → Fin (semObj (List.replicate n .info)) → RatFunc ℝ),
      (0, v₀) ∈ C.eval →
      (∀ i : Fin m, (vec1 (vecCast (semObj_replicate_info m) u i), vs i) ∈
        (singleSourceCirc Czero i).eval) →
      (u, v₀ + ∑ i : Fin m, vs i) ∈ C.eval) ∧
    ((∃! v₀, (0, v₀) ∈ C.eval) →
      (∀ i : Fin m, (singleSourceCirc Czero i).eval.IsFunction) →
      ∀ u v, (u, v) ∈ C.eval ↔
        ∃ (v₀ : Fin (semObj (List.replicate n .info)) → RatFunc ℝ)
          (vs : Fin m → Fin (semObj (List.replicate n .info)) → RatFunc ℝ),
          (0, v₀) ∈ C.eval ∧
          (∀ i : Fin m, (vec1 (vecCast (semObj_replicate_info m) u i), vs i) ∈
            (singleSourceCirc Czero i).eval) ∧
          v = v₀ + ∑ i : Fin m, vs i) := by
  obtain ⟨L₀, hL₀⟩ := EECirc.exists_linRel_of_isSourceFree hlin
  have hCt : ∀ x y, (x, y) ∈ Ctilde.eval ↔ (x, y) ∈ L₀ := fun x y ↦ by
    rw [hL₀, LinRel.mem_toAffRel_iff]
  have hsum_vec : ∀ (u : Fin m → RatFunc ℝ),
      vecAppend u c = vecAppend (0 : Fin m → RatFunc ℝ) c +
        ∑ i : Fin m, vecAppend (Pi.single i (u i)) (0 : Fin k → RatFunc ℝ) := by
    intro u
    ext r
    by_cases hr : r.1 < m
    · rw [vecAppend_apply_lt _ _ _ hr, Pi.add_apply, vecAppend_apply_lt _ _ _ hr,
        Pi.zero_apply, zero_add, Finset.sum_apply]
      have hterm : ∀ i : Fin m,
          vecAppend (Pi.single i (u i)) (0 : Fin k → RatFunc ℝ) r =
            if ⟨r.1, hr⟩ = i then u i else 0 := fun i ↦ by
        rw [vecAppend_apply_lt _ _ _ hr, Pi.single_apply]
      simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · rw [vecAppend_apply_ge _ _ _ (by omega), Pi.add_apply,
        vecAppend_apply_ge _ _ _ (by omega), Finset.sum_apply]
      have hterm : ∀ i : Fin m,
          vecAppend (Pi.single i (u i)) (0 : Fin k → RatFunc ℝ) r = 0 := fun i ↦ by
        rw [vecAppend_apply_ge _ _ _ (by omega)]; rfl
      simp [hterm]
  have hincl : ∀ u v₀ (vs : Fin m → Fin (semObj (List.replicate n .info)) → RatFunc ℝ),
      (0, v₀) ∈ C.eval →
      (∀ i : Fin m, (vec1 (vecCast (semObj_replicate_info m) u i), vs i) ∈
        (singleSourceCirc Czero i).eval) →
      (u, v₀ + ∑ i : Fin m, vs i) ∈ C.eval := by
    intro u v₀ vs hv₀ hvs
    rw [hC, hCt]
    have hv₀' : (vecCast (semObj_replicate_info (m + k)).symm (vecAppend 0 c), v₀) ∈ L₀ := by
      have h := (hCt _ _).mp ((hC 0 v₀).mp hv₀)
      exact h
    have hvs' : ∀ i : Fin m,
        (vecCast (semObj_replicate_info (m + k)).symm
          (vecAppend (Pi.single i (vecCast (semObj_replicate_info m) u i)) 0), vs i) ∈ L₀ := by
      intro i
      have h1 := (mem_eval_singleSourceCirc Czero i).mp (hvs i)
      have h2 := (hCt _ _).mp ((hCzero _ _).mp h1)
      convert h2 using 2
      ext r; simp [vecCast_apply]
    have hsumL : (∑ i : Fin m,
        (vecCast (semObj_replicate_info (m + k)).symm
          (vecAppend (Pi.single i (vecCast (semObj_replicate_info m) u i)) 0), vs i)) ∈ L₀ :=
      L₀.sum_mem fun i _ ↦ hvs' i
    have hadd := L₀.add_mem hv₀' hsumL
    convert hadd using 2
    · ext r
      rw [Prod.fst_add, Prod.fst_sum]
      dsimp only [vecCast_apply, Pi.add_apply]
      rw [hsum_vec (vecCast (semObj_replicate_info m) u), Pi.add_apply, Finset.sum_apply,
        Finset.sum_apply]
      congr 1
    · rw [Prod.snd_add, Prod.snd_sum]
  refine ⟨hincl, fun huniq0 hfun u v ↦ ⟨fun huv ↦ ?_, ?_⟩⟩
  · obtain ⟨v₀, hv₀, hv₀_uniq⟩ := huniq0
    let vs : Fin m → Fin (semObj (List.replicate n .info)) → RatFunc ℝ :=
      fun i ↦ (hfun i (vec1 (vecCast (semObj_replicate_info m) u i))).choose
    have hvs : ∀ i : Fin m,
        (vec1 (vecCast (semObj_replicate_info m) u i), vs i) ∈
          (singleSourceCirc Czero i).eval :=
      fun i ↦ (hfun i (vec1 (vecCast (semObj_replicate_info m) u i))).choose_spec.1
    have hsum_mem : (u, v₀ + ∑ i : Fin m, vs i) ∈ C.eval := hincl u v₀ vs hv₀ hvs
    have hsub_zero : (0, v - (v₀ + ∑ i : Fin m, vs i)) ∈ Czero.eval := by
      rw [hCzero, hCt]
      have h1 := (hCt _ _).mp ((hC u v).mp huv)
      have h2 := (hCt _ _).mp ((hC u (v₀ + ∑ i : Fin m, vs i)).mp hsum_mem)
      have hsub := L₀.sub_mem h1 h2
      convert hsub using 2
      rw [Prod.fst_sub, sub_self]
      ext r
      by_cases hr : r.1 < m
      · dsimp only [vecCast_apply, Pi.zero_apply]
        rw [vecAppend_apply_lt _ _ _ (by simp [hr])]
        rfl
      · dsimp only [vecCast_apply, Pi.zero_apply]
        rw [vecAppend_apply_ge _ _ _ (by simp; omega)]
        rfl
    have hzero_eq : v - (v₀ + ∑ i : Fin m, vs i) = 0 := by
      have h_add : (0, v₀ + (v - (v₀ + ∑ i : Fin m, vs i))) ∈ C.eval := by
        rw [hC, hCt]
        have h1 := (hCt _ _).mp ((hC 0 v₀).mp hv₀)
        have h2 := (hCt _ _).mp ((hCzero 0 _).mp hsub_zero)
        have ha := L₀.add_mem h1 h2
        convert ha using 2
        rw [Prod.fst_add]
        ext r
        by_cases hr : r.1 < m
        · dsimp only [vecCast_apply, Pi.add_apply]
          rw [vecAppend_apply_lt _ _ _ (by simp [hr]), vecAppend_apply_lt _ _ _ (by simp [hr])]
          simp [vecCast_apply]
        · dsimp only [vecCast_apply, Pi.add_apply]
          rw [vecAppend_apply_ge _ _ _ (by simp; omega),
            vecAppend_apply_ge _ _ _ (by simp; omega)]
          simp
      have heq := hv₀_uniq _ h_add
      have : v₀ + (v - (v₀ + ∑ i : Fin m, vs i)) = v₀ + 0 := by simpa using heq
      exact add_left_cancel this
    exact ⟨v₀, vs, hv₀, hvs, sub_eq_zero.mp hzero_eq⟩
  · rintro ⟨v₀, vs, hv₀, hvs, rfl⟩
    exact hincl u v₀ vs hv₀ hvs

end CircuitTheorems

end

end Papers.arxiv_2106_07763
