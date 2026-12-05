module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul-Aymeric McRae, Prasanna Parthasarathi,
   Mahmoud Assran, Sarath Chandar, "Memory Augmented Optimizers for Deep Learning",
   arXiv:2106.10708 (v1), https://arxiv.org/abs/2106.10708. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Critical Gradient Memory Buffer

Fixed-capacity priority buffer, proxy-norm decay, buffer rollout, and `mean` / `sum` aggregation
operators for memory-augmented optimizers.

## Main declarations

- `Papers.arxiv_2106_10708.PriorityGradient`: `(proxyNorm, grad)` buffer entry.
- `Papers.arxiv_2106_10708.minProxyNorm`, `Papers.arxiv_2106_10708.removeFirstMin`,
  `Papers.arxiv_2106_10708.replaceFirstMin`: minimum priority lookup and first-minimum entry
  removal and tail replacement.
- `Papers.arxiv_2106_10708.bufferInsert`, `Papers.arxiv_2106_10708.bufferDecay`,
  `Papers.arxiv_2106_10708.bufferStep`, `Papers.arxiv_2106_10708.bufferGrads`,
  `Papers.arxiv_2106_10708.bufferRollout`: buffer update rules, invariants, and `d = 0`
  moving-window rollout theorems (`bufferRollout_zero_decay_proxyNorm`,
  `bufferRollout_zero_decay_grads_eq`).
- `Papers.arxiv_2106_10708.aggrMean`, `Papers.arxiv_2106_10708.aggrSum`:
  critical gradient aggregation functions, linear-combination expansions, `[0, 1]` weight bounds,
  norm bounds, and `d = 0` moving-window aggregation theorems (`aggrMean_rollout_zero_decay`,
  `aggrSum_rollout_zero_decay`).

## Source correspondence

- `arXiv:2106.10708v1`, Section 2 (`Sections/MemoryAugmentedOptimizers.tex`, lines 16--43):
  `(‖g_t‖_2, g_t)` entries, decay `d ∈ [0, 1)` on proxy norms only, `mean` and `sum`.
- `arXiv:2106.10708v1`, Appendix A (`Appendix-Sections/Algorithm.tex`, lines 6--34,
  Algorithm ``): buffer insertion, minimum removal + tail append, and decay.
- `arXiv:2106.10708v1`, Section 6 (`Sections/Analysis.tex`, lines 54, 58): `d = 0` priority
  reset and moving-window behavior, and `C = 0` reduction to base algorithms.

## Formalization notes

None in buffer or aggregation definitions (`C = 0` is explicitly guarded to return `[]`).
-/

public section

namespace Papers.arxiv_2106_10708

/-- Priority-buffer entry pairing a scalar priority (`proxyNorm`) with a gradient (`grad`). -/
@[ext]
structure PriorityGradient (E : Type*) where
  /-- Current scalar priority (decayed norm) determining retention in the buffer. -/
  proxyNorm : ℝ
  /-- Stored gradient vector (left unchanged by proxy-norm decay). -/
  grad : E

section MinimumAndReplacement

variable {E : Type*}

/-- Minimum `proxyNorm` among entries of `buf`, defaulting to `0` on the empty list. -/
def minProxyNorm : List (PriorityGradient E) → ℝ
  | [] => 0
  | [e] => e.proxyNorm
  | e₁ :: e₂ :: rest => min e₁.proxyNorm (minProxyNorm (e₂ :: rest))

@[simp] theorem minProxyNorm_nil : minProxyNorm ([] : List (PriorityGradient E)) = 0 := by rfl

@[simp] theorem minProxyNorm_singleton (e : PriorityGradient E) :
    minProxyNorm [e] = e.proxyNorm := by rfl

@[simp] theorem minProxyNorm_cons_cons (e₁ e₂ : PriorityGradient E)
    (rest : List (PriorityGradient E)) :
    minProxyNorm (e₁ :: e₂ :: rest) = min e₁.proxyNorm (minProxyNorm (e₂ :: rest)) := by rfl

/-- The minimum proxy norm does not exceed the proxy norm of any buffer entry. -/
theorem minProxyNorm_le_of_mem {buf : List (PriorityGradient E)} {e : PriorityGradient E}
    (he : e ∈ buf) : minProxyNorm buf ≤ e.proxyNorm := by
  induction buf with
  | nil => simp at he
  | cons x rest ih =>
    cases rest with
    | nil => simp only [List.mem_singleton] at he; subst he; simp
    | cons y rest' =>
      simp only [minProxyNorm_cons_cons]
      rcases List.mem_cons.mp he with rfl | hmem
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih hmem)

/-- A nonempty buffer attains `minProxyNorm` at some stored entry. -/
theorem exists_mem_minProxyNorm_of_ne_nil {buf : List (PriorityGradient E)} (h : buf ≠ []) :
    ∃ e ∈ buf, e.proxyNorm = minProxyNorm buf := by
  induction buf with
  | nil => exact absurd rfl h
  | cons x rest ih =>
    cases rest with
    | nil => exact ⟨x, List.mem_singleton_self x, by simp⟩
    | cons y rest' =>
      rcases le_total x.proxyNorm (minProxyNorm (y :: rest')) with hle | hle
      · exact ⟨x, List.mem_cons_self, by simp [min_eq_left hle]⟩
      · rcases ih (List.cons_ne_nil y rest') with ⟨e, he, hmin⟩
        exact ⟨e, List.mem_cons_of_mem x he, by simp [min_eq_right hle, hmin]⟩

/-- If every entry of `buf` has nonnegative proxy norm, then `minProxyNorm buf ≥ 0`. -/
theorem minProxyNorm_nonneg {buf : List (PriorityGradient E)}
    (hbuf : ∀ e ∈ buf, 0 ≤ e.proxyNorm) : 0 ≤ minProxyNorm buf := by
  cases buf with
  | nil => simp
  | cons x rest =>
    rcases exists_mem_minProxyNorm_of_ne_nil (List.cons_ne_nil x rest) with ⟨e, he, hmin⟩
    rw [← hmin]; exact hbuf e he

/-- Remove the first entry in `buf` whose `proxyNorm` equals `m`. -/
noncomputable def removeFirstMin (m : ℝ) :
    List (PriorityGradient E) → List (PriorityGradient E)
  | [] => []
  | e :: rest =>
    @ite _ (e.proxyNorm = m) (Classical.propDecidable _)
      rest (e :: removeFirstMin m rest)

theorem removeFirstMin_def (m : ℝ) (e : PriorityGradient E)
    (rest : List (PriorityGradient E)) :
    removeFirstMin m (e :: rest) =
      @ite _ (e.proxyNorm = m) (Classical.propDecidable _)
        rest (e :: removeFirstMin m rest) := by rfl

@[simp] theorem removeFirstMin_nil (m : ℝ) :
    removeFirstMin m ([] : List (PriorityGradient E)) = [] := by rfl

@[simp] theorem removeFirstMin_cons_of_eq {m : ℝ} {e : PriorityGradient E}
    (rest : List (PriorityGradient E)) (h : e.proxyNorm = m) :
    removeFirstMin m (e :: rest) = rest := by simp [removeFirstMin_def, h]

@[simp] theorem removeFirstMin_cons_of_ne {m : ℝ} {e : PriorityGradient E}
    (rest : List (PriorityGradient E)) (h : e.proxyNorm ≠ m) :
    removeFirstMin m (e :: rest) = e :: removeFirstMin m rest := by simp [removeFirstMin_def, h]

private theorem removeFirstMin_length {m : ℝ} {buf : List (PriorityGradient E)}
    (h : ∃ e ∈ buf, e.proxyNorm = m) : (removeFirstMin m buf).length + 1 = buf.length := by
  induction buf with
  | nil => simp at h
  | cons e rest ih =>
    by_cases he : e.proxyNorm = m
    · simp [he]
    · rcases h with ⟨e', he', hm⟩
      rcases List.mem_cons.mp he' with rfl | hrest
      · exact absurd hm he
      · simp [he, ih ⟨e', hrest, hm⟩]

private theorem mem_removeFirstMin {m : ℝ} {x : PriorityGradient E}
    {buf : List (PriorityGradient E)} (hx : x ∈ removeFirstMin m buf) : x ∈ buf := by
  induction buf with
  | nil => simp at hx
  | cons e rest ih =>
    by_cases he : e.proxyNorm = m
    · simp only [removeFirstMin_cons_of_eq rest he] at hx
      exact List.mem_cons_of_mem e hx
    · simp only [removeFirstMin_cons_of_ne rest he, List.mem_cons] at hx
      exact hx.elim (fun h ↦ h ▸ List.mem_cons_self) (fun h ↦ List.mem_cons_of_mem e (ih h))

/-- Remove the first entry in `buf` whose `proxyNorm` equals `m` and append `entry` at the end. -/
noncomputable def replaceFirstMin (m : ℝ) (entry : PriorityGradient E)
    (buf : List (PriorityGradient E)) : List (PriorityGradient E) :=
  removeFirstMin m buf ++ [entry]

theorem replaceFirstMin_def (m : ℝ) (entry : PriorityGradient E)
    (buf : List (PriorityGradient E)) :
    replaceFirstMin m entry buf = removeFirstMin m buf ++ [entry] := by rfl

@[simp] theorem replaceFirstMin_nil (m : ℝ) (entry : PriorityGradient E) :
    replaceFirstMin m entry ([] : List (PriorityGradient E)) = [entry] := by rfl

@[simp] theorem replaceFirstMin_cons_of_eq {m : ℝ} {entry e : PriorityGradient E}
    (rest : List (PriorityGradient E)) (h : e.proxyNorm = m) :
    replaceFirstMin m entry (e :: rest) = rest ++ [entry] := by
  simp [replaceFirstMin_def, h]

@[simp] theorem replaceFirstMin_cons_of_ne {m : ℝ} {entry e : PriorityGradient E}
    (rest : List (PriorityGradient E)) (h : e.proxyNorm ≠ m) :
    replaceFirstMin m entry (e :: rest) = e :: replaceFirstMin m entry rest := by
  simp [replaceFirstMin_def, h]

theorem replaceFirstMin_length (m : ℝ) (entry : PriorityGradient E)
    (buf : List (PriorityGradient E)) (h : ∃ e ∈ buf, e.proxyNorm = m) :
    (replaceFirstMin m entry buf).length = buf.length := by
  simp [replaceFirstMin_def, removeFirstMin_length h]

/-- Any entry in `replaceFirstMin m entry buf` is either `entry` or an original entry of `buf`. -/
theorem mem_replaceFirstMin {m : ℝ} {entry x : PriorityGradient E}
    {buf : List (PriorityGradient E)} (hx : x ∈ replaceFirstMin m entry buf) :
    x = entry ∨ x ∈ buf := by
  simp only [replaceFirstMin_def, List.mem_append, List.mem_singleton] at hx
  exact hx.elim (fun h ↦ Or.inr (mem_removeFirstMin h)) Or.inl

/-- If some entry of `buf` has `proxyNorm = m`, then `entry` belongs to `replaceFirstMin`. -/
theorem entry_mem_replaceFirstMin {m : ℝ} {entry : PriorityGradient E}
    {buf : List (PriorityGradient E)} (h : ∃ e ∈ buf, e.proxyNorm = m) :
    entry ∈ replaceFirstMin m entry buf := by
  classical
  induction buf with
  | nil => simp at h
  | cons e rest ih =>
    by_cases he : e.proxyNorm = m
    · simp [he]
    · rcases h with ⟨e', he', hm⟩
      rcases List.mem_cons.mp he' with rfl | hrest
      · exact absurd hm he
      · simp [he, ih ⟨e', hrest, hm⟩]

end MinimumAndReplacement

section BufferOperations

variable {E : Type*}

/-- Insert gradient `g` into a critical gradient buffer of capacity `C`: return `[]` if `C = 0`,
append `(‖g‖, g)` if `buf.length < C`, or replace the first minimum-priority entry whenever
`minProxyNorm buf < ‖g‖`. -/
noncomputable def bufferInsert [Norm E] (C : ℕ) (buf : List (PriorityGradient E)) (g : E) :
    List (PriorityGradient E) :=
  if C = 0 then []
  else if buf.length < C then buf ++ [⟨‖g‖, g⟩]
  else @ite _ (minProxyNorm buf < ‖g‖) (Classical.propDecidable _)
    (replaceFirstMin (minProxyNorm buf) ⟨‖g‖, g⟩ buf) buf

theorem bufferInsert_def [Norm E] :
    (bufferInsert (E := E)) = fun C buf g ↦
      if C = 0 then []
      else if buf.length < C then buf ++ [⟨‖g‖, g⟩]
      else @ite _ (minProxyNorm buf < ‖g‖) (Classical.propDecidable _)
        (replaceFirstMin (minProxyNorm buf) ⟨‖g‖, g⟩ buf) buf := by rfl

@[simp] theorem bufferInsert_apply [Norm E] (C : ℕ) (buf : List (PriorityGradient E)) (g : E) :
    bufferInsert C buf g =
      if C = 0 then []
      else if buf.length < C then buf ++ [⟨‖g‖, g⟩]
      else @ite _ (minProxyNorm buf < ‖g‖) (Classical.propDecidable _)
        (replaceFirstMin (minProxyNorm buf) ⟨‖g‖, g⟩ buf) buf := by rfl

/-- Insertion into a zero-capacity buffer yields the empty buffer. -/
theorem bufferInsert_zero [Norm E] (buf : List (PriorityGradient E)) (g : E) :
    bufferInsert 0 buf g = [] := by simp

/-- When `buf.length < C`, insertion appends `(‖g‖, g)`. -/
theorem bufferInsert_of_lt [Norm E] {C : ℕ} {buf : List (PriorityGradient E)}
    (h : buf.length < C) (g : E) : bufferInsert C buf g = buf ++ [⟨‖g‖, g⟩] := by
  simp [show C ≠ 0 by omega, h]

/-- When full (`C ≤ buf.length`) and `minProxyNorm buf < ‖g‖`, insertion replaces the first min. -/
theorem bufferInsert_of_le_of_lt [Norm E] {C : ℕ} {buf : List (PriorityGradient E)}
    (hC : C ≠ 0) (hle : C ≤ buf.length) {g : E} (hlt : minProxyNorm buf < ‖g‖) :
    bufferInsert C buf g = replaceFirstMin (minProxyNorm buf) ⟨‖g‖, g⟩ buf := by
  simp [hC, show ¬ buf.length < C by omega, hlt]

/-- When full (`C ≤ buf.length`) and `‖g‖ ≤ minProxyNorm buf`, insertion leaves `buf` unchanged. -/
theorem bufferInsert_of_le_of_le [Norm E] {C : ℕ} {buf : List (PriorityGradient E)}
    (hC : C ≠ 0) (hle : C ≤ buf.length) {g : E} (hle_norm : ‖g‖ ≤ minProxyNorm buf) :
    bufferInsert C buf g = buf := by
  simp [hC, show ¬ buf.length < C by omega, not_lt_of_ge hle_norm]

/-- Scale every entry's `proxyNorm` by `d` while leaving stored `grad` vectors untouched. -/
def bufferDecay (d : ℝ) (buf : List (PriorityGradient E)) : List (PriorityGradient E) :=
  buf.map fun e ↦ ⟨d * e.proxyNorm, e.grad⟩

theorem bufferDecay_def :
    (bufferDecay (E := E)) = fun d buf ↦ buf.map fun e ↦ ⟨d * e.proxyNorm, e.grad⟩ := by rfl

@[simp] theorem bufferDecay_apply (d : ℝ) (buf : List (PriorityGradient E)) :
    bufferDecay d buf = buf.map fun e ↦ ⟨d * e.proxyNorm, e.grad⟩ := by rfl

/-- One buffer step: insert `g` under capacity `C`, then decay all proxy norms by `d`. -/
noncomputable def bufferStep [Norm E] (C : ℕ) (d : ℝ) (buf : List (PriorityGradient E))
    (g : E) : List (PriorityGradient E) := bufferDecay d (bufferInsert C buf g)

theorem bufferStep_def [Norm E] :
    (bufferStep (E := E)) = fun C d buf g ↦ bufferDecay d (bufferInsert C buf g) := by rfl

@[simp] theorem bufferStep_apply [Norm E] (C : ℕ) (d : ℝ) (buf : List (PriorityGradient E))
    (g : E) : bufferStep C d buf g = bufferDecay d (bufferInsert C buf g) := by rfl

/-- Extract the list of stored gradient vectors from a priority buffer. -/
def bufferGrads (buf : List (PriorityGradient E)) : List E := buf.map PriorityGradient.grad

theorem bufferGrads_def :
    (bufferGrads (E := E)) = fun buf ↦ buf.map PriorityGradient.grad := by rfl

@[simp] theorem bufferGrads_apply (buf : List (PriorityGradient E)) :
    bufferGrads buf = buf.map PriorityGradient.grad := by rfl

/-- Buffer state after `t` steps of `bufferStep C d` starting from `[]` on gradient stream `gs`. -/
noncomputable def bufferRollout [Norm E] (C : ℕ) (d : ℝ) (gs : ℕ → E) :
    ℕ → List (PriorityGradient E)
  | 0 => []
  | t + 1 => bufferStep C d (bufferRollout C d gs t) (gs t)

@[simp] theorem bufferRollout_zero [Norm E] (C : ℕ) (d : ℝ) (gs : ℕ → E) :
    bufferRollout C d gs 0 = [] := by rfl

@[simp] theorem bufferRollout_succ [Norm E] (C : ℕ) (d : ℝ) (gs : ℕ → E) (t : ℕ) :
    bufferRollout C d gs (t + 1) = bufferStep C d (bufferRollout C d gs t) (gs t) := by rfl

theorem bufferRollout_apply [Norm E] (C : ℕ) (d : ℝ) (gs : ℕ → E) (t : ℕ) :
    bufferRollout C d gs t = match t with
      | 0 => [] | k + 1 => bufferStep C d (bufferRollout C d gs k) (gs k) := by
  cases t <;> rfl

end BufferOperations

section BufferInvariants

variable {E : Type*}

/-- Exact length formula for `bufferInsert` whenever `buf.length ≤ C`. -/
theorem bufferInsert_length_eq_min [Norm E] {C : ℕ} {buf : List (PriorityGradient E)}
    (hbuf : buf.length ≤ C) (g : E) :
    (bufferInsert C buf g).length = min (buf.length + 1) C := by
  classical
  simp only [bufferInsert_apply]
  split_ifs with hC hlt
  · subst hC; simp
  · simp only [List.length_append, List.length_singleton]; omega
  · have hne : buf ≠ [] := by intro h; subst h; simp at hlt; omega
    rw [replaceFirstMin_length _ _ _ (exists_mem_minProxyNorm_of_ne_nil hne)]
    omega
  · omega

/-- Insertion preserves the capacity bound `buf.length ≤ C`. -/
theorem bufferInsert_length_le [Norm E] {C : ℕ} {buf : List (PriorityGradient E)}
    (hbuf : buf.length ≤ C) (g : E) : (bufferInsert C buf g).length ≤ C :=
  (bufferInsert_length_eq_min hbuf g) ▸ min_le_right _ C

/-- Priority decay leaves buffer length unchanged. -/
theorem bufferDecay_length (d : ℝ) (buf : List (PriorityGradient E)) :
    (bufferDecay d buf).length = buf.length := by simp

/-- A full buffer step preserves the capacity bound `buf.length ≤ C`. -/
theorem bufferStep_length_le [Norm E] {C : ℕ} (d : ℝ) {buf : List (PriorityGradient E)}
    (hbuf : buf.length ≤ C) (g : E) : (bufferStep C d buf g).length ≤ C := by
  simpa using bufferInsert_length_le hbuf g

/-- At step `t`, the buffer rollout has length `min t C`. -/
theorem bufferRollout_length_eq_min [Norm E] (C : ℕ) (d : ℝ) (gs : ℕ → E) (t : ℕ) :
    (bufferRollout C d gs t).length = min t C := by
  induction t with
  | zero => simp
  | succ k ih =>
    have hle : (bufferRollout C d gs k).length ≤ C := ih ▸ min_le_right k C
    simp only [bufferRollout_succ, bufferStep_apply, bufferDecay_apply, List.length_map,
      bufferInsert_length_eq_min hle, ih]
    omega

/-- At every time step `t`, the buffer rollout respects the capacity bound `C`. -/
theorem bufferRollout_length_le [Norm E] (C : ℕ) (d : ℝ) (gs : ℕ → E) (t : ℕ) :
    (bufferRollout C d gs t).length ≤ C := by
  rw [bufferRollout_length_eq_min]; exact min_le_right t C

/-- With capacity `C = 0`, the buffer remains empty at all iterations. -/
theorem bufferRollout_zero_eq_nil [Norm E] (d : ℝ) (gs : ℕ → E) (t : ℕ) :
    bufferRollout 0 d gs t = [] := by cases t <;> simp

/-- Decay does not alter the stored gradient vectors. -/
theorem bufferDecay_grads (d : ℝ) (buf : List (PriorityGradient E)) :
    bufferGrads (bufferDecay d buf) = bufferGrads buf := by
  simp [List.map_map, Function.comp_def]

/-- `bufferGrads` of a `bufferStep` equals `bufferGrads` after insertion. -/
theorem bufferStep_grads [Norm E] (C : ℕ) (d : ℝ) (buf : List (PriorityGradient E)) (g : E) :
    bufferGrads (bufferStep C d buf g) = bufferGrads (bufferInsert C buf g) := by
  simp [List.map_map, Function.comp_def]

/-- Any entry in `bufferInsert C buf g` is either `⟨‖g‖, g⟩` or an existing entry of `buf`. -/
theorem mem_bufferInsert [Norm E] (C : ℕ) (buf : List (PriorityGradient E)) (g : E)
    {e : PriorityGradient E} (he : e ∈ bufferInsert C buf g) : e = ⟨‖g‖, g⟩ ∨ e ∈ buf := by
  classical
  simp only [bufferInsert_apply] at he
  split_ifs at he
  · simp at he
  · simp only [List.mem_append, List.mem_singleton] at he; exact he.symm
  · exact mem_replaceFirstMin he
  · exact Or.inr he

/-- Insertion preserves nonnegativity of proxy norms in any seminormed additive group. -/
theorem bufferInsert_proxyNorm_nonneg [SeminormedAddGroup E] (C : ℕ)
    {buf : List (PriorityGradient E)} (hbuf : ∀ e ∈ buf, 0 ≤ e.proxyNorm) (g : E) :
    ∀ e ∈ bufferInsert C buf g, 0 ≤ e.proxyNorm := fun e he ↦
  (mem_bufferInsert C buf g he).elim (fun h ↦ h ▸ norm_nonneg g) (fun h ↦ hbuf e h)

/-- Nonnegative decay preserves nonnegativity of proxy norms. -/
theorem bufferDecay_proxyNorm_nonneg {d : ℝ} (hd : 0 ≤ d) {buf : List (PriorityGradient E)}
    (hbuf : ∀ e ∈ buf, 0 ≤ e.proxyNorm) : ∀ e ∈ bufferDecay d buf, 0 ≤ e.proxyNorm := by
  intro e he; simp only [bufferDecay_apply, List.mem_map] at he
  rcases he with ⟨e₀, he₀, rfl⟩; exact mul_nonneg hd (hbuf e₀ he₀)

/-- A buffer step with `0 ≤ d` preserves nonnegativity of proxy norms. -/
theorem bufferStep_proxyNorm_nonneg [SeminormedAddGroup E] (C : ℕ) {d : ℝ} (hd : 0 ≤ d)
    {buf : List (PriorityGradient E)} (hbuf : ∀ e ∈ buf, 0 ≤ e.proxyNorm) (g : E) :
    ∀ e ∈ bufferStep C d buf g, 0 ≤ e.proxyNorm := by
  rw [bufferStep_apply]
  exact bufferDecay_proxyNorm_nonneg hd (bufferInsert_proxyNorm_nonneg C hbuf g)

/-- Along any rollout with `0 ≤ d`, every stored entry has nonnegative proxy norm. -/
theorem bufferRollout_proxyNorm_nonneg [SeminormedAddGroup E] (C : ℕ) {d : ℝ} (hd : 0 ≤ d)
    (gs : ℕ → E) (t : ℕ) : ∀ e ∈ bufferRollout C d gs t, 0 ≤ e.proxyNorm := by
  induction t with
  | zero => simp
  | succ k ih => exact bufferStep_proxyNorm_nonneg C hd ih (gs k)

/-- Setting decay `d = 0` resets all proxy norms in the buffer to `0`. -/
theorem bufferDecay_zero_proxyNorm (buf : List (PriorityGradient E)) :
    ∀ e ∈ bufferDecay 0 buf, e.proxyNorm = 0 := by
  intro e he; simp only [bufferDecay_apply, List.mem_map] at he
  rcases he with ⟨e₀, _, rfl⟩; simp

/-- Repeated `k`-step decay scales `proxyNorm` by `d ^ k` while leaving `grad` unchanged. -/
theorem bufferDecay_iter_proxyNorm (d : ℝ) (k : ℕ) (buf : List (PriorityGradient E)) :
    (bufferDecay d)^[k] buf = buf.map fun e ↦ ⟨d ^ k * e.proxyNorm, e.grad⟩ := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
    exact (List.map_id' buf).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [bufferDecay_apply, List.map_map]
    exact List.map_congr_left fun e _ ↦ by simp [pow_succ', mul_assoc]

/-- Nonnegative decay commutes with `minProxyNorm`. -/
theorem minProxyNorm_bufferDecay {d : ℝ} (hd : 0 ≤ d) (buf : List (PriorityGradient E)) :
    minProxyNorm (bufferDecay d buf) = d * minProxyNorm buf := by
  induction buf with
  | nil => simp
  | cons x rest ih =>
    cases rest with
    | nil => simp
    | cons y rest' =>
      have ih' : minProxyNorm (bufferDecay d (y :: rest')) = d * minProxyNorm (y :: rest') := ih
      simp only [bufferDecay_apply, List.map_cons, minProxyNorm_cons_cons] at ih' ⊢
      rw [ih', mul_min_of_nonneg _ _ hd]

/-- Insertion into a full nonempty buffer never decreases `minProxyNorm`. -/
theorem minProxyNorm_le_bufferInsert [Norm E] {C : ℕ} (hC : 0 < C)
    {buf : List (PriorityGradient E)} (hfull : buf.length = C) (g : E) :
    minProxyNorm buf ≤ minProxyNorm (bufferInsert C buf g) := by
  classical
  have hne : buf ≠ [] := by intro h; subst h; simp at hfull; omega
  have hne_ins : bufferInsert C buf g ≠ [] := by
    simp only [bufferInsert_apply, hC.ne', ↓reduceIte, hfull, lt_self_iff_false]
    split_ifs
    · intro h
      have hlen : (replaceFirstMin (minProxyNorm buf) ⟨‖g‖, g⟩ buf).length = 0 := by simp [h]
      rw [replaceFirstMin_length _ _ _ (exists_mem_minProxyNorm_of_ne_nil hne), hfull] at hlen
      omega
    · exact hne
  rcases exists_mem_minProxyNorm_of_ne_nil hne_ins with ⟨e, he, hmin⟩
  rw [← hmin]
  simp only [bufferInsert_apply, hC.ne', ↓reduceIte, hfull, lt_self_iff_false] at he
  split_ifs at he with hlt
  · exact (mem_replaceFirstMin he).elim (fun h ↦ h ▸ hlt.le) minProxyNorm_le_of_mem
  · exact minProxyNorm_le_of_mem he

/-- Every entry in the rollout at step `t` came from an earlier gradient `gs k` (`k < t`) with
proxy norm `d ^ (t - k) * ‖gs k‖`. -/
theorem bufferRollout_mem_spec [Norm E] (C : ℕ) (d : ℝ) (gs : ℕ → E) (t : ℕ) :
    ∀ e ∈ bufferRollout C d gs t,
      ∃ k < t, e.grad = gs k ∧ e.proxyNorm = d ^ (t - k) * ‖gs k‖ := by
  induction t with
  | zero => simp
  | succ m ih =>
    intro e he
    simp only [bufferRollout_succ, bufferStep_apply, bufferDecay_apply, List.mem_map] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    rcases mem_bufferInsert C (bufferRollout C d gs m) (gs m) he₀ with rfl | he_prev
    · exact ⟨m, Nat.lt_succ_self m, rfl, by simp⟩
    · rcases ih e₀ he_prev with ⟨k, hk, hgrad, hnorm⟩
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      exact ⟨k, Nat.lt_succ_of_lt hk, hgrad, by simp [hnorm, hsub, pow_succ', mul_assoc]⟩

/-- Along a zero-decay rollout (`d = 0`), every entry stored in the buffer has `proxyNorm = 0`. -/
theorem bufferRollout_zero_decay_proxyNorm [Norm E] (C : ℕ) (gs : ℕ → E) (t : ℕ) :
    ∀ e ∈ bufferRollout C 0 gs t, e.proxyNorm = 0 := by
  cases t with
  | zero => simp
  | succ k =>
    rw [bufferRollout_succ, bufferStep_apply]
    exact bufferDecay_zero_proxyNorm _

private theorem minProxyNorm_eq_zero {buf : List (PriorityGradient E)}
    (hbuf : ∀ e ∈ buf, e.proxyNorm = 0) : minProxyNorm buf = 0 := by
  cases buf with
  | nil => simp
  | cons e rest =>
    rcases exists_mem_minProxyNorm_of_ne_nil (List.cons_ne_nil e rest) with ⟨x, hx, hmin⟩
    rw [← hmin, hbuf x hx]

private theorem bufferGrads_step_zero_of_lt [Norm E] {C : ℕ}
    {buf : List (PriorityGradient E)} (hlt : buf.length < C) (g : E) :
    bufferGrads (bufferStep C 0 buf g) = bufferGrads buf ++ [g] := by
  rw [bufferStep_grads, bufferInsert_of_lt hlt g]
  simp

private theorem bufferGrads_step_zero_of_le [Norm E] {C : ℕ} (hC : C ≠ 0)
    {e₀ : PriorityGradient E} {rest : List (PriorityGradient E)}
    (hle : C ≤ (e₀ :: rest).length)
    (hbuf : ∀ e ∈ e₀ :: rest, e.proxyNorm = 0) {g : E} (hg : 0 < ‖g‖) :
    bufferGrads (bufferStep C 0 (e₀ :: rest) g) =
      rest.map PriorityGradient.grad ++ [g] := by
  have hmin : minProxyNorm (e₀ :: rest) = 0 := minProxyNorm_eq_zero hbuf
  have he₀ : e₀.proxyNorm = 0 := hbuf e₀ List.mem_cons_self
  rw [bufferStep_grads, bufferInsert_of_le_of_lt hC hle (hmin ▸ hg), hmin,
    replaceFirstMin_cons_of_eq rest he₀]
  simp

/-- When `d = 0` and all prior gradients have positive norm (`0 < ‖gs k‖` for `k < t`),
`bufferRollout C 0 gs t` holds the exact moving window of the most recent `min t C` gradients
(`Sections/Analysis.tex:54`). -/
theorem bufferRollout_zero_decay_grads_eq [Norm E] (C : ℕ) {gs : ℕ → E} {t : ℕ}
    (hpos : ∀ k < t, 0 < ‖gs k‖) :
    bufferGrads (bufferRollout C 0 gs t) =
      (List.range (min t C)).map fun i ↦ gs (t - min t C + i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ih' := ih fun k hk ↦ hpos k (Nat.lt_succ_of_lt hk)
    have hg : 0 < ‖gs t‖ := hpos t (Nat.lt_succ_self t)
    rcases Nat.eq_zero_or_pos C with rfl | hC
    · simp [bufferRollout_zero_eq_nil]
    · have hlen : (bufferRollout C 0 gs t).length = min t C :=
        bufferRollout_length_eq_min C 0 gs t
      have hbuf : ∀ e ∈ bufferRollout C 0 gs t, e.proxyNorm = 0 :=
        bufferRollout_zero_decay_proxyNorm C gs t
      by_cases hlt : t < C
      · have hmin_t : min t C = t := Nat.min_eq_left hlt.le
        have hmin_s : min (t + 1) C = t + 1 := Nat.min_eq_left hlt
        have hbuf_lt : (bufferRollout C 0 gs t).length < C := by omega
        rw [bufferRollout_succ, bufferGrads_step_zero_of_lt hbuf_lt (gs t), ih', hmin_t,
          hmin_s, Nat.sub_self, Nat.sub_self]
        simp [List.range_succ]
      · have hle : C ≤ t := Nat.le_of_not_lt hlt
        have hmin_t : min t C = C := Nat.min_eq_right hle
        have hmin_s : min (t + 1) C = C := Nat.min_eq_right (Nat.le_succ_of_le hle)
        cases hbuf_eq : bufferRollout C 0 gs t with
        | nil => rw [hbuf_eq, List.length_nil] at hlen; omega
        | cons e₀ rest =>
          have hle_len : C ≤ (e₀ :: rest).length := by rw [← hbuf_eq, hlen, hmin_t]
          have hbuf' : ∀ e ∈ e₀ :: rest, e.proxyNorm = 0 := hbuf_eq ▸ hbuf
          rw [bufferRollout_succ, hbuf_eq,
            bufferGrads_step_zero_of_le hC.ne' hle_len hbuf' hg]
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hC.ne'
          have ih_cons := ih'
          rw [hbuf_eq, hmin_t, bufferGrads_apply, List.map_cons, List.range_succ_eq_map,
            List.map_cons, List.map_map] at ih_cons
          have hrest : rest.map PriorityGradient.grad =
              (List.range m).map fun i ↦ gs (t + 1 - (m + 1) + i) := by
            have htail := (List.cons.inj ih_cons).2
            refine htail.trans (List.map_congr_left fun i _ ↦ ?_)
            have hidx : t - (m + 1) + (i + 1) = t + 1 - (m + 1) + i := by omega
            rw [Function.comp_apply, Nat.succ_eq_add_one, hidx]
          have hlast : t = t + 1 - (m + 1) + m := by omega
          rw [hrest, hmin_s, List.range_succ, List.map_append, List.map_singleton, ← hlast]

end BufferInvariants

section Aggregation

/-- Every scalar weight used by `aggrMean` lies in `[0, 1]`. -/
theorem aggrMean_weight_mem_Icc (C : ℕ) : ((C : ℝ) + 1)⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  rw [inv_le_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) C]

/-- Every buffer-gradient scalar weight used by `aggrSum` lies in `[0, 1]` when `0 < C`. -/
theorem aggrSum_weight_mem_Icc {C : ℕ} (hC : 0 < C) : (C : ℝ)⁻¹ ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  rw [inv_le_one_iff₀]; right; exact_mod_cast hC

/-- When `gc.length ≤ C`, the sum of weights in `aggrMean` is at most `1`. -/
theorem aggrMean_weights_sum_le_one {E : Type*} {C : ℕ} {gc : List E} (hle : gc.length ≤ C) :
    ((C : ℝ) + 1)⁻¹ + (gc.length : ℝ) * ((C : ℝ) + 1)⁻¹ ≤ 1 := by
  have hpos : (0 : ℝ) < (C : ℝ) + 1 := by positivity
  have hlen : (gc.length : ℝ) ≤ (C : ℝ) := by exact_mod_cast hle
  calc ((C : ℝ) + 1)⁻¹ + (gc.length : ℝ) * ((C : ℝ) + 1)⁻¹
      = (1 + (gc.length : ℝ)) * ((C : ℝ) + 1)⁻¹ := by ring
    _ ≤ (1 + (C : ℝ)) * ((C : ℝ) + 1)⁻¹ := by gcongr
    _ = 1 := by rw [add_comm 1 (C : ℝ), mul_inv_cancel₀ hpos.ne']

section Module

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Mean aggregation of `g` and `gc` for capacity `C`: `((C : ℝ) + 1)⁻¹ • (g + gc.sum)`. -/
noncomputable def aggrMean (C : ℕ) (g : E) (gc : List E) : E :=
  ((C : ℝ) + 1)⁻¹ • (g + gc.sum)

theorem aggrMean_def :
    (aggrMean (E := E)) = fun (C : ℕ) (g : E) (gc : List E) ↦
      ((C : ℝ) + 1)⁻¹ • (g + gc.sum) := by rfl

@[simp] theorem aggrMean_apply (C : ℕ) (g : E) (gc : List E) :
    aggrMean C g gc = ((C : ℝ) + 1)⁻¹ • (g + gc.sum) := by rfl

/-- Sum-average aggregation of `g` and `gc` for capacity `C`: `g + (C : ℝ)⁻¹ • gc.sum`. -/
noncomputable def aggrSum (C : ℕ) (g : E) (gc : List E) : E := g + (C : ℝ)⁻¹ • gc.sum

theorem aggrSum_def :
    (aggrSum (E := E)) = fun (C : ℕ) (g : E) (gc : List E) ↦ g + (C : ℝ)⁻¹ • gc.sum := by rfl

@[simp] theorem aggrSum_apply (C : ℕ) (g : E) (gc : List E) :
    aggrSum C g gc = g + (C : ℝ)⁻¹ • gc.sum := by rfl

/-- With capacity `C = 0` and an empty buffer, `aggrMean` reduces to `g`. -/
theorem aggrMean_nil_zero (g : E) : aggrMean 0 g [] = g := by simp

/-- With an empty buffer, `aggrSum` reduces to `g` for every capacity `C`. -/
theorem aggrSum_nil (C : ℕ) (g : E) : aggrSum C g [] = g := by simp

private theorem list_sum_map_smul (c : ℝ) (gc : List E) :
    (gc.map fun v ↦ c • v).sum = c • gc.sum := by
  induction gc with
  | nil => simp
  | cons v vs ih => simp [smul_add, ih]

/-- Linear-combination expansion of `aggrMean` into weighted summands. -/
theorem aggrMean_eq_linearCombo (C : ℕ) (g : E) (gc : List E) :
    aggrMean C g gc =
      ((C : ℝ) + 1)⁻¹ • g + (gc.map fun v ↦ ((C : ℝ) + 1)⁻¹ • v).sum := by
  simp [smul_add, list_sum_map_smul]

/-- Linear-combination expansion of `aggrSum` into weighted summands. -/
theorem aggrSum_eq_linearCombo (C : ℕ) (g : E) (gc : List E) :
    aggrSum C g gc = (1 : ℝ) • g + (gc.map fun v ↦ (C : ℝ)⁻¹ • v).sum := by
  simp [one_smul, list_sum_map_smul]

/-- With capacity `C = 0`, `aggrMean` along a buffer rollout reduces to `gs t`. -/
theorem aggrMean_rollout_zero [Norm E] (d : ℝ) (gs : ℕ → E) (t : ℕ) :
    aggrMean 0 (gs t) (bufferGrads (bufferRollout 0 d gs t)) = gs t := by
  rw [bufferRollout_zero_eq_nil]; simp

/-- With capacity `C = 0`, `aggrSum` along a buffer rollout reduces to `gs t`. -/
theorem aggrSum_rollout_zero [Norm E] (d : ℝ) (gs : ℕ → E) (t : ℕ) :
    aggrSum 0 (gs t) (bufferGrads (bufferRollout 0 d gs t)) = gs t := by
  rw [bufferRollout_zero_eq_nil]; simp

/-- When `d = 0` and all prior gradients have positive norm, `aggrMean` along a buffer rollout
equals `aggrMean` over the moving window of the last `min t C` gradients
(`Sections/Analysis.tex:54`). -/
theorem aggrMean_rollout_zero_decay [Norm E] (C : ℕ) {gs : ℕ → E} {t : ℕ}
    (hpos : ∀ k < t, 0 < ‖gs k‖) :
    aggrMean C (gs t) (bufferGrads (bufferRollout C 0 gs t)) =
      aggrMean C (gs t) ((List.range (min t C)).map fun i ↦ gs (t - min t C + i)) := by
  rw [bufferRollout_zero_decay_grads_eq C hpos]

/-- When `d = 0` and all prior gradients have positive norm, `aggrSum` along a buffer rollout
equals `aggrSum` over the moving window of the last `min t C` gradients
(`Sections/Analysis.tex:54`). -/
theorem aggrSum_rollout_zero_decay [Norm E] (C : ℕ) {gs : ℕ → E} {t : ℕ}
    (hpos : ∀ k < t, 0 < ‖gs k‖) :
    aggrSum C (gs t) (bufferGrads (bufferRollout C 0 gs t)) =
      aggrSum C (gs t) ((List.range (min t C)).map fun i ↦ gs (t - min t C + i)) := by
  rw [bufferRollout_zero_decay_grads_eq C hpos]

end Module

section NormBounds

variable {E : Type*} [SeminormedAddCommGroup E]

private theorem norm_list_sum_le (gc : List E) : ‖gc.sum‖ ≤ (gc.map norm).sum := by
  induction gc with
  | nil => simp
  | cons v vs ih =>
    simp only [List.sum_cons, List.map_cons]
    exact (norm_add_le v vs.sum).trans (add_le_add le_rfl ih)

private theorem norm_list_sum_le_length_mul {gc : List E} {B : ℝ}
    (hgc : ∀ v ∈ gc, ‖v‖ ≤ B) : (gc.map norm).sum ≤ (gc.length : ℝ) * B := by
  induction gc with
  | nil => simp
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hv := hgc v List.mem_cons_self
    have hvs := ih fun w hw ↦ hgc w (List.mem_cons_of_mem v hw)
    linarith

variable [NormedSpace ℝ E]

/-- Triangle-inequality norm bound for `aggrMean`. -/
theorem aggrMean_norm_le (C : ℕ) (g : E) (gc : List E) :
    ‖aggrMean C g gc‖ ≤ ((C : ℝ) + 1)⁻¹ * (‖g‖ + (gc.map norm).sum) := by
  have hw : 0 ≤ ((C : ℝ) + 1)⁻¹ := (aggrMean_weight_mem_Icc C).1
  simp only [aggrMean_apply, norm_smul, Real.norm_of_nonneg hw]
  gcongr
  exact (norm_add_le g gc.sum).trans (add_le_add le_rfl (norm_list_sum_le gc))

/-- If `gc.length ≤ C` and `‖g‖ ≤ B` and `∀ v ∈ gc, ‖v‖ ≤ B`, then `‖aggrMean C g gc‖ ≤ B`. -/
theorem aggrMean_norm_le_of_le {C : ℕ} {g : E} {gc : List E} {B : ℝ}
    (hle : gc.length ≤ C) (hg : ‖g‖ ≤ B) (hgc : ∀ v ∈ gc, ‖v‖ ≤ B) :
    ‖aggrMean C g gc‖ ≤ B := by
  have hB : 0 ≤ B := (norm_nonneg g).trans hg
  have hsum := norm_list_sum_le_length_mul hgc
  have hw : 0 ≤ ((C : ℝ) + 1)⁻¹ := (aggrMean_weight_mem_Icc C).1
  calc ‖aggrMean C g gc‖ ≤ ((C : ℝ) + 1)⁻¹ * (‖g‖ + (gc.map norm).sum) := aggrMean_norm_le C g gc
    _ ≤ (((C : ℝ) + 1)⁻¹ + (gc.length : ℝ) * ((C : ℝ) + 1)⁻¹) * B := by
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add hg hsum) hw]
    _ ≤ 1 * B := by gcongr; exact aggrMean_weights_sum_le_one hle
    _ = B := one_mul B

/-- Triangle-inequality norm bound for `aggrSum` when `0 < C`. -/
theorem aggrSum_norm_le {C : ℕ} (hC : 0 < C) (g : E) (gc : List E) :
    ‖aggrSum C g gc‖ ≤ ‖g‖ + (C : ℝ)⁻¹ * (gc.map norm).sum := by
  have hw : 0 ≤ (C : ℝ)⁻¹ := (aggrSum_weight_mem_Icc hC).1
  simp only [aggrSum_apply]
  refine (norm_add_le g ((C : ℝ)⁻¹ • gc.sum)).trans ?_
  gcongr; rw [norm_smul, Real.norm_of_nonneg hw]; gcongr; exact norm_list_sum_le gc

/-- If `gc.length ≤ C`, `‖g‖ ≤ B`, and `∀ v ∈ gc, ‖v‖ ≤ B`, then `‖aggrSum C g gc‖ ≤ 2 * B`. -/
theorem aggrSum_norm_le_of_le {C : ℕ} {g : E} {gc : List E} {B : ℝ}
    (hle : gc.length ≤ C) (hg : ‖g‖ ≤ B) (hgc : ∀ v ∈ gc, ‖v‖ ≤ B) :
    ‖aggrSum C g gc‖ ≤ 2 * B := by
  have hB : 0 ≤ B := (norm_nonneg g).trans hg
  rcases Nat.eq_zero_or_pos C with rfl | hC
  · have hnil : gc = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hle)
    subst hnil; rw [aggrSum_nil]; linarith
  · have hsum := norm_list_sum_le_length_mul hgc
    have hw : 0 ≤ (C : ℝ)⁻¹ := (aggrSum_weight_mem_Icc hC).1
    have hlen : (gc.length : ℝ) ≤ (C : ℝ) := by exact_mod_cast hle
    have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
    have hprod : (C : ℝ)⁻¹ * ((gc.length : ℝ) * B) ≤ B := by
      calc (C : ℝ)⁻¹ * ((gc.length : ℝ) * B) ≤ (C : ℝ)⁻¹ * ((C : ℝ) * B) := by gcongr
        _ = B := by rw [← mul_assoc, inv_mul_cancel₀ hCpos.ne', one_mul]
    linarith [aggrSum_norm_le hC g gc, mul_le_mul_of_nonneg_left hsum hw]

end NormBounds

end Aggregation

end Papers.arxiv_2106_10708
