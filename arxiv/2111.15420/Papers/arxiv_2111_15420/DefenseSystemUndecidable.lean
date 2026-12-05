module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vesa Halava, "Undecidability in Finite
   Transducers, Defense Systems and Finite Substitutions", arXiv:2111.15420,
   https://arxiv.org/abs/2111.15420. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.RE
public import Papers.arxiv_2111_15420.DefenseSystem
public import Papers.arxiv_2111_15420.ZTransducer
import CslibFrontier.Computability.PostCorrespondence.Undecidable
import Mathlib.Computability.Reduce
import Papers.arxiv_2111_15420.ZTransducerUndecidable

/-!
# Undecidability of Unreliability for Nondeterministic Defense Systems

This module formalizes Theorem 3.1 (`\label{thm:1}`, `main.tex:605-765`) of Vesa Halava,
*Undecidability in Finite Transducers, Defense Systems and Finite Substitutions*
(`arXiv:2111.15420`), originally due to Lisovik (1991):

- Halava–Lisovik's primitive-recursive reduction `ndsOfZTransducers` from deterministic and
  complete nondeterministic `Z`-transducers `(C, D)` to a rational NDS `B` (`main.tex:615-666`).
- Proof that `B.IsUnreliable ↔ ¬(O(C) ⊆ O(D))` whenever `C.init ≠ C.final` and `D.init ≠ D.final`
  (`main.tex:668-756`).
- **Theorem 3.1**: undecidability of both unreliability (`not_computablePred_nds_unreliable`) and
  reliability (`not_computablePred_nds_reliable`) of NDS (`main.tex:605-609, 763-764`).

## Main definitions

- `Papers.arxiv_2111_15420.ndsDPrime`: auxiliary `Z`-transducer `D'` on `K₁ ⊕ K₂`.
- `Papers.arxiv_2111_15420.ndsOfZTransducers`: NDS reduction from `(C, D)`.

## Main results

- `Papers.arxiv_2111_15420.ndsOfZTransducers_unreliable_iff`: `B.IsUnreliable ↔ ¬(O(C) ⊆ O(D))`.
- `Papers.arxiv_2111_15420.not_computablePred_nds_unreliable` and
  `Papers.arxiv_2111_15420.not_computablePred_nds_reliable`: Theorem 3.1.
-/

public section

namespace Papers.arxiv_2111_15420

/-! ### Halava–Lisovik reduction from `Z`-transducers to NDS (`main.tex:615-761`) -/

/-- Output-length difference shift `z = |b₂| - |b₁| ∈ {-1, 0, 1}` (`main.tex:639-644`). -/
def shiftOfOutputs : ZOutput → ZOutput → Shift
  | ZOutput.two, ZOutput.one => Shift.left
  | ZOutput.one, ZOutput.two => Shift.right
  | _, _ => Shift.stay

/-- `(shiftOfOutputs b₁ b₂).toInt = b₂.len - b₁.len`. -/
theorem shiftOfOutputs_toInt (b₁ b₂ : ZOutput) :
    (shiftOfOutputs b₁ b₂).toInt = (b₂.len : ℤ) - (b₁.len : ℤ) := by
  cases b₁ <;> cases b₂ <;> simp [shiftOfOutputs]

/-- Swap `0` and `initIdx`, leaving all other indices fixed. -/
def swapZero (initIdx x : ℕ) : ℕ :=
  if x = 0 then initIdx else if x = initIdx then 0 else x

private theorem swapZero_involutive (initIdx x : ℕ) :
    swapZero initIdx (swapZero initIdx x) = x := by
  dsimp only [swapZero]
  split_ifs <;> omega

private theorem swapZero_lt {s initIdx x : ℕ} (hi : initIdx < s) (hx : x < s) :
    swapZero initIdx x < s := by
  dsimp only [swapZero]
  split_ifs <;> omega

/-- Transitions `H₃` of the auxiliary `Z`-transducer `D'` on disjoint union state set
`K₃ = {0..n₁-1} ∪ {n₁..n₁+n₂-1}` (`main.tex:617-624`). -/
def ndsH3 (T_C T_D : ZTransducer) : List (ℕ × Bool × ZOutput × ℕ) :=
  T_C.transitions ++
  (T_D.transitions.map fun t => (T_C.numStates + t.1, t.2.1, t.2.2.1, T_C.numStates + t.2.2.2)) ++
  ((T_C.transitions.filter fun t => t.1 == T_C.init).map
    fun t => (T_C.numStates + T_D.init, t.2.1, t.2.2.1, t.2.2.2))

/-- Auxiliary `Z`-transducer `D'` on `K₃ = K₁ ⊕ K₂` (`main.tex:617-624`). -/
def ndsDPrime (T_C T_D : ZTransducer) : ZTransducer where
  numStates := T_C.numStates + T_D.numStates
  init := T_C.numStates + T_D.init
  final := T_C.numStates + T_D.final
  transitions := ndsH3 T_C T_D

/-- Line index for pair `(q, f) ∈ K₁ × K₃`, mapping `(q₀, n₁ + g₀)` to line `0`
(`main.tex:627-629`). -/
def ndsLineOf (T_C T_D : ZTransducer) (q f : ℕ) : ℕ :=
  let n₃ := T_C.numStates + T_D.numStates
  let initRaw := T_C.init * n₃ + (T_C.numStates + T_D.init)
  swapZero initRaw (q * n₃ + f)

/-- Inverse of `ndsLineOf`: recover `(q, f) ∈ K₁ × K₃` from line index `k`. -/
def ndsPairOf (T_C T_D : ZTransducer) (k : ℕ) : ℕ × ℕ :=
  let n₃ := T_C.numStates + T_D.numStates
  let initRaw := T_C.init * n₃ + (T_C.numStates + T_D.init)
  let raw := swapZero initRaw k
  (raw / n₃, raw % n₃)

/-- Target triples `(dstLine, shift)` from line `k` on symbol `a` in Halava–Lisovik's NDS
(`main.tex:634-653`). Rule `(3.2)` applies at `(q_f, n₁ + g_f)`, rule `(3.3)` applies at all
other pairs touching `{q_f, n₁ + g_f}`, and rule `(3.1)` pairs transitions of `C` and `D'`. -/
def ndsTargets (T_C T_D : ZTransducer) (a : Bool) (k : ℕ) : List (ℕ × Shift) :=
  let p := ndsPairOf T_C T_D k
  let q := p.1
  let f := p.2
  let qf := T_C.final
  let gf := T_C.numStates + T_D.final
  if q = qf ∧ f = gf then
    [(k, Shift.stay)]
  else if q = qf ∨ f = qf ∨ f = gf then
    [(ndsLineOf T_C T_D qf qf, Shift.right)]
  else
    let trC := T_C.transitions.filter fun t => t.1 == q && t.2.1 == a
    let trD' := (ndsH3 T_C T_D).filter fun t => t.1 == f && t.2.1 == a
    trC.flatMap fun t₁ =>
      trD'.map fun t₂ =>
        (ndsLineOf T_C T_D t₁.2.2.2 t₂.2.2.2, shiftOfOutputs t₁.2.2.1 t₂.2.2.1)

/-- Raw rational NDS constructed from a pair of `Z`-transducers `(T_C, T_D)`
(`main.tex:655-665`). -/
def ndsRawOfZTransducers (T_C T_D : ZTransducer) : DefenseSystemRaw :=
  let s := T_C.numStates * (T_C.numStates + T_D.numStates)
  { numLines := s
    rules :=
      ([false, true] : List Bool).flatMap fun a =>
        (List.range s).flatMap fun k =>
          let tgs := ndsTargets T_C T_D a k
          tgs.map fun tg => ⟨k, a, tg.1, tg.2, 1, tgs.length⟩ }

private theorem nds_numLines_pos (C : DetZTransducer) (D : CompleteZTransducer) :
    0 < C.toZTransducer.numStates * (C.toZTransducer.numStates + D.toZTransducer.numStates) := by
  have hC := ((ZTransducer.isDeterministic_iff _).mp C.deterministic).1
  have hD := ((ZTransducer.isComplete_iff _).mp D.complete).1
  have h1 : 0 < C.toZTransducer.numStates := by
    have := ((ZTransducer.isWellFormed_iff _).mp hC).1; omega
  have h2 : 0 < D.toZTransducer.numStates := by
    have := ((ZTransducer.isWellFormed_iff _).mp hD).1; omega
  exact Nat.mul_pos h1 (by omega)

private theorem ndsLineOf_lt (C : DetZTransducer) (D : CompleteZTransducer)
    {q f : ℕ} (hq : q < C.toZTransducer.numStates)
    (hf : f < C.toZTransducer.numStates + D.toZTransducer.numStates) :
    ndsLineOf C.toZTransducer D.toZTransducer q f <
      C.toZTransducer.numStates * (C.toZTransducer.numStates + D.toZTransducer.numStates) := by
  set n₁ := C.toZTransducer.numStates
  set n₂ := D.toZTransducer.numStates
  set n₃ := n₁ + n₂
  have hCwf := (ZTransducer.isWellFormed_iff _).mp
    ((ZTransducer.isDeterministic_iff _).mp C.deterministic).1
  have hDwf := (ZTransducer.isWellFormed_iff _).mp
    ((ZTransducer.isComplete_iff _).mp D.complete).1
  have hmul : ∀ a b, a < n₁ → b < n₃ → a * n₃ + b < n₁ * n₃ := by
    intro a b ha hb
    have : (a + 1) * n₃ ≤ n₁ * n₃ := Nat.mul_le_mul_right n₃ ha
    rw [Nat.add_mul, one_mul] at this
    omega
  exact swapZero_lt (hmul C.toZTransducer.init (n₁ + D.toZTransducer.init) hCwf.1 (by omega))
    (hmul q f hq hf)

private theorem ndsPairOf_ndsLineOf (C : DetZTransducer) (D : CompleteZTransducer)
    {q f : ℕ}
    (hf : f < C.toZTransducer.numStates + D.toZTransducer.numStates) :
    ndsPairOf C.toZTransducer D.toZTransducer (ndsLineOf C.toZTransducer D.toZTransducer q f) =
      (q, f) := by
  simp only [ndsPairOf, ndsLineOf, swapZero_involutive]
  have hn₃ : 0 < C.toZTransducer.numStates + D.toZTransducer.numStates := by omega
  ext
  · rw [Nat.mul_comm, Nat.mul_add_div hn₃, Nat.div_eq_of_lt hf, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hf]

private theorem ndsLineOf_ndsPairOf (C : DetZTransducer) (D : CompleteZTransducer)
    {k : ℕ} (hk : k < C.toZTransducer.numStates *
      (C.toZTransducer.numStates + D.toZTransducer.numStates)) :
    let p := ndsPairOf C.toZTransducer D.toZTransducer k
    p.1 < C.toZTransducer.numStates ∧
    p.2 < C.toZTransducer.numStates + D.toZTransducer.numStates ∧
    ndsLineOf C.toZTransducer D.toZTransducer p.1 p.2 = k := by
  set n₁ := C.toZTransducer.numStates
  set n₂ := D.toZTransducer.numStates
  set n₃ := n₁ + n₂
  have hCwf := (ZTransducer.isWellFormed_iff _).mp
    ((ZTransducer.isDeterministic_iff _).mp C.deterministic).1
  have hDwf := (ZTransducer.isWellFormed_iff _).mp
    ((ZTransducer.isComplete_iff _).mp D.complete).1
  have hn₃ : 0 < n₃ := by omega
  have hinitRaw : C.toZTransducer.init * n₃ + (n₁ + D.toZTransducer.init) < n₁ * n₃ := by
    have : (C.toZTransducer.init + 1) * n₃ ≤ n₁ * n₃ := Nat.mul_le_mul_right n₃ hCwf.1
    rw [Nat.add_mul, one_mul] at this; omega
  have hraw : swapZero (C.toZTransducer.init * n₃ + (n₁ + D.toZTransducer.init)) k < n₁ * n₃ :=
    swapZero_lt hinitRaw hk
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [ndsPairOf]
    exact Nat.div_lt_of_lt_mul (Nat.mul_comm n₁ n₃ ▸ hraw)
  · dsimp only [ndsPairOf]
    exact Nat.mod_lt _ hn₃
  · dsimp only [ndsLineOf, ndsPairOf]
    rw [Nat.mul_comm (swapZero _ k / n₃), Nat.div_add_mod, swapZero_involutive]

private theorem ndsLineOf_init (T_C T_D : ZTransducer) :
    ndsLineOf T_C T_D T_C.init (T_C.numStates + T_D.init) = 0 := by
  dsimp only [ndsLineOf, swapZero]
  split_ifs with h1 h2
  · exact h1
  · rfl
  · exact absurd rfl h2

private theorem ndsTargets_nonempty (C : DetZTransducer) (D : CompleteZTransducer)
    (a : Bool) {k : ℕ}
    (hk : k < C.toZTransducer.numStates *
      (C.toZTransducer.numStates + D.toZTransducer.numStates)) :
    0 < (ndsTargets C.toZTransducer D.toZTransducer a k).length ∧
    ∀ tg ∈ ndsTargets C.toZTransducer D.toZTransducer a k,
      tg.1 < C.toZTransducer.numStates *
        (C.toZTransducer.numStates + D.toZTransducer.numStates) := by
  have hp := ndsLineOf_ndsPairOf C D hk
  dsimp only at hp
  have hCdet := (ZTransducer.isDeterministic_iff _).mp C.deterministic
  have hCwf := (ZTransducer.isWellFormed_iff _).mp hCdet.1
  have hDcomp := (ZTransducer.isComplete_iff _).mp D.complete
  have hDwf := (ZTransducer.isWellFormed_iff _).mp hDcomp.1
  dsimp only [ndsTargets]
  generalize ndsPairOf C.toZTransducer D.toZTransducer k = p at hp ⊢
  split_ifs with h1 h2
  · exact ⟨by simp, fun tg htg => by simp only [List.mem_singleton] at htg; rw [htg]; exact hk⟩
  · refine ⟨by simp, fun tg htg => ?_⟩
    simp only [List.mem_singleton] at htg; rw [htg]
    exact ndsLineOf_lt C D hCwf.2.1 (by omega)
  · push Not at h2
    rcases h2 with ⟨hqne, hfne1, hfne2⟩
    rcases hCdet.2 p.1 hp.1 hqne a with ⟨t₁, ht₁, h1q, h1a, -⟩
    have ht₁mem : t₁ ∈ C.toZTransducer.transitions.filter fun t => t.1 == p.1 && t.2.1 == a := by
      simp [ht₁, h1q, h1a]
    have ht₂ex : ∃ t₂ ∈ (ndsH3 C.toZTransducer D.toZTransducer).filter
        (fun t => t.1 == p.2 && t.2.1 == a), True := by
      by_cases hfl : p.2 < C.toZTransducer.numStates
      · rcases hCdet.2 p.2 hfl hfne1 a with ⟨t₂, ht₂, h2f, h2a, -⟩
        refine ⟨t₂, ?_, trivial⟩
        simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, ndsH3, List.mem_append]
        exact ⟨Or.inl (Or.inl ht₂), h2f, h2a⟩
      · have hflt : p.2 - C.toZTransducer.numStates < D.toZTransducer.numStates := by
          have := hp.2.1; omega
        have hfneD : p.2 - C.toZTransducer.numStates ≠ D.toZTransducer.final := by omega
        rcases hDcomp.2 _ hflt hfneD a with ⟨t₂, ht₂, h2f, h2a⟩
        refine ⟨(C.toZTransducer.numStates + t₂.1, t₂.2.1, t₂.2.2.1,
            C.toZTransducer.numStates + t₂.2.2.2), ?_, trivial⟩
        simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, ndsH3, List.mem_append,
          List.mem_map]
        refine ⟨Or.inl (Or.inr ⟨t₂, ht₂, rfl⟩), by omega, h2a⟩
    rcases ht₂ex with ⟨t₂, ht₂mem, -⟩
    constructor
    · apply List.length_pos_of_mem (a := (ndsLineOf C.toZTransducer D.toZTransducer
        t₁.2.2.2 t₂.2.2.2, shiftOfOutputs t₁.2.2.1 t₂.2.2.1))
      exact List.mem_flatMap.mpr ⟨t₁, ht₁mem, List.mem_map.mpr ⟨t₂, ht₂mem, rfl⟩⟩
    · intro tg htg
      rcases List.mem_flatMap.mp htg with ⟨u₁, hu₁, htg'⟩
      rcases List.mem_map.mp htg' with ⟨u₂, hu₂, rfl⟩
      simp only [List.mem_filter] at hu₁ hu₂
      have hu₁lt := (hCwf.2.2 u₁ hu₁.1).2.2
      have hu₂lt : u₂.2.2.2 < C.toZTransducer.numStates + D.toZTransducer.numStates := by
        simp only [ndsH3, List.mem_append, List.mem_map, List.mem_filter] at hu₂
        rcases hu₂.1 with (h | ⟨v, hv, rfl⟩) | ⟨v, ⟨hv, -⟩, rfl⟩
        · have := (hCwf.2.2 u₂ h).2.2; omega
        · dsimp only; have := (hDwf.2.2 v hv).2.2; omega
        · dsimp only; have := (hCwf.2.2 v hv).2.2; omega
      exact ndsLineOf_lt C D hu₁lt hu₂lt

private theorem ndsRawOfZTransducers_isValid (C : DetZTransducer) (D : CompleteZTransducer) :
    (ndsRawOfZTransducers C.toZTransducer D.toZTransducer).IsValid := by
  set T_C := C.toZTransducer
  set T_D := D.toZTransducer
  set s := T_C.numStates * (T_C.numStates + T_D.numStates)
  have hspos : 0 < s := nds_numLines_pos C D
  rw [DefenseSystemRaw.isValid_iff]
  refine ⟨hspos, ?_, ?_⟩
  · intro r hr
    simp only [ndsRawOfZTransducers, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_range, List.mem_map] at hr
    rcases hr with ⟨a, -, k, hk, tg, htg, rfl⟩
    obtain ⟨hpos, hlt⟩ := ndsTargets_nonempty C D a hk
    exact ⟨hk, hlt tg htg, hpos⟩
  · intro a k hk
    have hklt : k < s := List.mem_range.mp hk
    have hfilt : (ndsRawOfZTransducers T_C T_D).rulesFor a k =
        (ndsTargets T_C T_D a k).map
          fun tg => ⟨k, a, tg.1, tg.2, 1, (ndsTargets T_C T_D a k).length⟩ := by
      have hpart : ∀ (bs : List Bool), bs.Nodup → a ∈ bs →
          (bs.flatMap (fun b => (List.range s).flatMap fun j =>
            (ndsTargets T_C T_D b j).map
              fun tg => (⟨j, b, tg.1, tg.2, 1, (ndsTargets T_C T_D b j).length⟩ :
                DefenseRule))).filter (fun r => r.sym == a && r.src == k) =
          (ndsTargets T_C T_D a k).map
            fun tg => ⟨k, a, tg.1, tg.2, 1, (ndsTargets T_C T_D a k).length⟩ := by
        intro bs hnd ha
        have hinner : ∀ (b : Bool) (js : List ℕ), js.Nodup →
            (js.flatMap fun j => (ndsTargets T_C T_D b j).map
              fun tg => (⟨j, b, tg.1, tg.2, 1, (ndsTargets T_C T_D b j).length⟩ :
                DefenseRule)).filter (fun r => r.sym == a && r.src == k) =
            if b = a ∧ k ∈ js then
              (ndsTargets T_C T_D a k).map
                fun tg => ⟨k, a, tg.1, tg.2, 1, (ndsTargets T_C T_D a k).length⟩
            else [] := by
          intro b js hjs
          induction js with
          | nil => simp
          | cons j js ih =>
            rcases List.nodup_cons.mp hjs with ⟨hjnot, hjs'⟩
            rw [List.flatMap_cons, List.filter_append, ih hjs']
            by_cases hba : b = a
            · subst hba
              by_cases hjk : j = k
              · subst hjk
                have h1 : ((ndsTargets T_C T_D b j).map fun tg =>
                    (⟨j, b, tg.1, tg.2, 1, (ndsTargets T_C T_D b j).length⟩ :
                      DefenseRule)).filter (fun r => r.sym == b && r.src == j) =
                    (ndsTargets T_C T_D b j).map fun tg =>
                      ⟨j, b, tg.1, tg.2, 1, (ndsTargets T_C T_D b j).length⟩ := by
                  rw [List.filter_eq_self]; intro r hr
                  rcases List.mem_map.mp hr with ⟨tg, _, rfl⟩; simp
                simp [h1, hjnot]
              · have h0 : ((ndsTargets T_C T_D b j).map fun tg =>
                    (⟨j, b, tg.1, tg.2, 1, (ndsTargets T_C T_D b j).length⟩ :
                      DefenseRule)).filter (fun r => r.sym == b && r.src == k) = [] := by
                  rw [List.filter_eq_nil_iff]; intro r hr
                  rcases List.mem_map.mp hr with ⟨tg, _, rfl⟩; simp [hjk]
                simp [h0, Ne.symm hjk]
            · have h0 : ((ndsTargets T_C T_D b j).map fun tg =>
                  (⟨j, b, tg.1, tg.2, 1, (ndsTargets T_C T_D b j).length⟩ :
                    DefenseRule)).filter (fun r => r.sym == a && r.src == k) = [] := by
                rw [List.filter_eq_nil_iff]; intro r hr
                rcases List.mem_map.mp hr with ⟨tg, _, rfl⟩; simp [hba]
              simp [h0, hba]
        induction bs with
        | nil => cases ha
        | cons b bs ih =>
          rcases List.nodup_cons.mp hnd with ⟨hbnot, hbs'⟩
          rw [List.flatMap_cons, List.filter_append, hinner b (List.range s) List.nodup_range]
          rcases List.mem_cons.mp ha with rfl | habs
          · have hrest : (bs.flatMap (fun b' => (List.range s).flatMap fun j =>
                (ndsTargets T_C T_D b' j).map
                  fun tg => (⟨j, b', tg.1, tg.2, 1, (ndsTargets T_C T_D b' j).length⟩ :
                    DefenseRule))).filter (fun r => r.sym == a && r.src == k) = [] := by
              rw [List.filter_eq_nil_iff]; intro r hr
              simp only [List.mem_flatMap, List.mem_map] at hr
              rcases hr with ⟨b', hb', _, _, _, _, rfl⟩
              have hne : b' ≠ a := fun h => hbnot (h ▸ hb')
              simp [hne]
            rw [hrest]
            simp [hklt]
          · have hne : b ≠ a := fun h => hbnot (h ▸ habs)
            simp [hne, ih hbs' habs]
      rw [DefenseSystemRaw.rulesFor_eq_filter]
      exact hpart [false, true] (by decide) (by cases a <;> simp)
    rw [hfilt]
    obtain ⟨hpos, -⟩ := ndsTargets_nonempty C D a hklt
    have hden : ∀ p ∈ ((ndsTargets T_C T_D a k).map fun tg =>
        (⟨k, a, tg.1, tg.2, 1, (ndsTargets T_C T_D a k).length⟩ : DefenseRule)).map
          (fun r => (r.probNum, r.probDen)), 0 < p.2 := by
      intro p hp
      simp only [List.map_map, List.mem_map] at hp
      rcases hp with ⟨_, _, rfl⟩
      exact hpos
    rw [ratSumList_eq_one_iff hden]
    simp only [List.map_map, Function.comp_def, Nat.cast_one]
    rw [List.map_const', List.sum_replicate, nsmul_eq_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (ne_of_gt hpos))]

/-- Halava–Lisovik's NDS `B` associated to a deterministic `Z`-transducer `C` and a complete
nondeterministic `Z`-transducer `D` (`main.tex:615-666`). -/
def ndsOfZTransducers (C : DetZTransducer) (D : CompleteZTransducer) : DefenseSystem :=
  ⟨ndsRawOfZTransducers C.toZTransducer D.toZTransducer, ndsRawOfZTransducers_isValid C D⟩

/-! ### Correctness of `ndsOfZTransducers`: `B.IsUnreliable ↔ ¬(O(C) ⊆ O(D))` -/

private theorem ndsOfZTransducers_numLines (C : DetZTransducer) (D : CompleteZTransducer) :
    (ndsOfZTransducers C D).toReal.numLines =
      C.toZTransducer.numStates * (C.toZTransducer.numStates + D.toZTransducer.numStates) := by
  rw [DefenseSystem.toReal_numLines, ndsOfZTransducers, DefenseSystem.numLines_mk]
  rfl

private theorem ndsLineOf_lt_toReal (C : DetZTransducer) (D : CompleteZTransducer)
    {q f : ℕ} (hq : q < C.toZTransducer.numStates)
    (hf : f < C.toZTransducer.numStates + D.toZTransducer.numStates) :
    ndsLineOf C.toZTransducer D.toZTransducer q f < (ndsOfZTransducers C D).toReal.numLines := by
  rw [ndsOfZTransducers_numLines]
  exact ndsLineOf_lt C D hq hf

private theorem ndsOfZTransducers_prob_pos_iff (C : DetZTransducer) (D : CompleteZTransducer)
    (a : Bool) (k j : Fin (ndsOfZTransducers C D).toReal.numLines) (z : Shift) :
    0 < (ndsOfZTransducers C D).toReal.prob a k j z ↔
      (j.val, z) ∈ ndsTargets C.toZTransducer D.toZTransducer a k.val := by
  rw [DefenseSystem.toReal_prob_pos_iff]
  dsimp only [ndsOfZTransducers]
  rw [DefenseSystem.rules_mk]
  simp only [ndsRawOfZTransducers, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_range, List.mem_map]
  constructor
  · rintro ⟨r, ⟨b, -, k', -, tg, htg, rfl⟩, hsym, hsrc, hdst, hsh, -⟩
    dsimp only at hsym hsrc hdst hsh
    subst hsym; subst hsrc
    have : tg = (j.val, z) := Prod.ext hdst hsh
    rwa [← this]
  · intro htg
    have hklt : k.val < C.toZTransducer.numStates *
        (C.toZTransducer.numStates + D.toZTransducer.numStates) :=
      ndsOfZTransducers_numLines C D ▸ k.isLt
    refine ⟨⟨k.val, a, j.val, z, 1,
        (ndsTargets C.toZTransducer D.toZTransducer a k.val).length⟩,
      ⟨a, by cases a <;> simp, k.val, hklt, (j.val, z), htg, rfl⟩,
      rfl, rfl, rfl, rfl, Nat.zero_lt_one⟩

private theorem ndsDPrime_run_inD_iff (C : DetZTransducer) (D : CompleteZTransducer) :
    ∀ (w : List Bool) (g₁ g₂ m : ℕ), g₁ < D.toZTransducer.numStates →
      g₂ < D.toZTransducer.numStates →
      ((ndsDPrime C.toZTransducer D.toZTransducer).Run
          (C.toZTransducer.numStates + g₁) w m (C.toZTransducer.numStates + g₂) ↔
        D.toZTransducer.Run g₁ w m g₂) := by
  have hCwf := (ZTransducer.isWellFormed_iff _).mp
    ((ZTransducer.isDeterministic_iff _).mp C.deterministic).1
  have hDwf := (ZTransducer.isWellFormed_iff _).mp
    ((ZTransducer.isComplete_iff _).mp D.complete).1
  have hStayC : ∀ {q₁ q₂ m : ℕ} {w : List Bool},
      (ndsDPrime C.toZTransducer D.toZTransducer).Run q₁ w m q₂ →
      q₁ < C.toZTransducer.numStates → q₂ < C.toZTransducer.numStates := by
    intro q₁ q₂ m w hr
    induction hr with
    | nil _ => exact id
    | cons htr _ ih =>
      intro hq1
      simp only [ndsDPrime, ndsH3, List.mem_append, List.mem_map, List.mem_filter,
        Prod.mk.injEq] at htr
      rcases htr with (h | ⟨v, _, h⟩) | ⟨v, _, h⟩
      · exact ih (hCwf.2.2 _ h).2.2
      · omega
      · omega
  intro w g₁ g₂ m hg₁ hg₂
  constructor
  · intro hr
    generalize hq1 : C.toZTransducer.numStates + g₁ = q₁ at hr
    generalize hq2 : C.toZTransducer.numStates + g₂ = q₂ at hr
    induction hr generalizing g₁ g₂ with
    | nil _ =>
      have : g₁ = g₂ := by omega
      subst this; exact ZTransducer.Run.nil g₁
    | @cons _ s _ a b w' m' htr hrest ih =>
      subst hq1; subst hq2
      simp only [ndsDPrime, ndsH3, List.mem_append, List.mem_map, List.mem_filter,
        Prod.mk.injEq] at htr
      rcases htr with (h | ⟨v, hv, h1, h2, h3, h4⟩) | ⟨v, ⟨hv, -⟩, -, -, -, h4⟩
      · have := (hCwf.2.2 _ h).1; omega
      · have hvg : v.1 = g₁ := by omega
        have hvlt : v.2.2.2 < D.toZTransducer.numStates := (hDwf.2.2 v hv).2.2
        have htrD : (g₁, a, b, v.2.2.2) ∈ D.toZTransducer.transitions := by
          rcases v with ⟨v1, v2, v3, v4⟩
          dsimp only at hvg h2 h3 h4
          subst hvg; subst h2; subst h3
          exact hv
        exact ZTransducer.Run.cons htrD (ih v.2.2.2 g₂ hvlt hg₂ h4 rfl)
      · have hs : s < C.toZTransducer.numStates := by
          have := (hCwf.2.2 v hv).2.2; omega
        have := hStayC hrest hs
        omega
  · intro hr
    induction hr with
    | nil g => exact ZTransducer.Run.nil _
    | @cons qcur qnext _ a b _ _ htr _ ih =>
      have htr' : (C.toZTransducer.numStates + qcur, a, b, C.toZTransducer.numStates + qnext) ∈
          (ndsDPrime C.toZTransducer D.toZTransducer).transitions := by
        simp only [ndsDPrime, ndsH3, List.mem_append, List.mem_map]
        exact Or.inl (Or.inr ⟨(qcur, a, b, qnext), htr, rfl⟩)
      exact ZTransducer.Run.cons htr' (ih (hDwf.2.2 _ htr).2.2 hg₂)

private theorem ndsDPrime_run_of_C (C : DetZTransducer) (D : CompleteZTransducer)
    {q₁ q₂ m : ℕ} {w : List Bool} (h : C.toZTransducer.Run q₁ w m q₂) :
    (ndsDPrime C.toZTransducer D.toZTransducer).Run q₁ w m q₂ := by
  induction h with
  | nil q => exact ZTransducer.Run.nil q
  | cons htr _ ih =>
    exact ZTransducer.Run.cons (by simp [ndsDPrime, ndsH3, htr]) ih

private theorem ndsDPrime_run_copy_from_init (C : DetZTransducer) (D : CompleteZTransducer)
    {q m : ℕ} {w : List Bool} (hw : w ≠ []) (h : C.toZTransducer.Run C.toZTransducer.init w m q) :
    (ndsDPrime C.toZTransducer D.toZTransducer).Run
      (C.toZTransducer.numStates + D.toZTransducer.init) w m q := by
  cases h with
  | nil => exact absurd rfl hw
  | @cons _ q₁ _ a b _ _ htr hrest =>
    have htr' : (C.toZTransducer.numStates + D.toZTransducer.init, a, b, q₁) ∈
        (ndsDPrime C.toZTransducer D.toZTransducer).transitions := by
      simp only [ndsDPrime, ndsH3, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq]
      exact Or.inr ⟨(C.toZTransducer.init, a, b, q₁), ⟨htr, rfl⟩, rfl⟩
    exact ZTransducer.Run.cons htr' (ndsDPrime_run_of_C C D hrest)

private theorem nds_path_of_parallel_runs (C : DetZTransducer) (D : CompleteZTransducer)
    (hDne : D.toZTransducer.init ≠ D.toZTransducer.final)
    {q₁ q₂ f₁ f₂ m₁ m₂ : ℕ} {w : List Bool}
    (hq₁ : q₁ < C.toZTransducer.numStates)
    (hf₁ : f₁ < C.toZTransducer.numStates + D.toZTransducer.numStates)
    (hC : C.toZTransducer.Run q₁ w m₁ q₂)
    (hD' : (ndsDPrime C.toZTransducer D.toZTransducer).Run f₁ w m₂ f₂) :
    ∃ (hq₂ : q₂ < C.toZTransducer.numStates)
      (hf₂ : f₂ < C.toZTransducer.numStates + D.toZTransducer.numStates),
      (ndsOfZTransducers C D).toReal.Path
        0 ⟨ndsLineOf C.toZTransducer D.toZTransducer q₁ f₁, ndsLineOf_lt_toReal C D hq₁ hf₁⟩
        w ((m₂ : ℤ) - (m₁ : ℤ))
        ⟨ndsLineOf C.toZTransducer D.toZTransducer q₂ f₂, ndsLineOf_lt_toReal C D hq₂ hf₂⟩ := by
  have hCwf := (ZTransducer.isWellFormed_iff _).mp
    ((ZTransducer.isDeterministic_iff _).mp C.deterministic).1
  have hDwf := (ZTransducer.isWellFormed_iff _).mp
    ((ZTransducer.isComplete_iff _).mp D.complete).1
  induction hC generalizing f₁ m₂ with
  | nil q =>
    cases hD'
    exact ⟨hq₁, hf₁, RealDefenseSystem.Path.nil 0 _⟩
  | @cons qcur q' _ a b₁ w' m₁' htr₁ hrest₁ ih =>
    cases hD' with
    | @cons _ f' _ _ b₂ _ m₂' htr₂ hrest₂ =>
      have hq₁ne : qcur ≠ C.toZTransducer.final := (hCwf.2.2 _ htr₁).2.1
      have hq'lt : q' < C.toZTransducer.numStates := (hCwf.2.2 _ htr₁).2.2
      have hf₁ne : f₁ ≠ C.toZTransducer.final ∧
          f₁ ≠ C.toZTransducer.numStates + D.toZTransducer.final ∧
          f' < C.toZTransducer.numStates + D.toZTransducer.numStates := by
        simp only [ndsDPrime, ndsH3, List.mem_append, List.mem_map, List.mem_filter,
          Prod.mk.injEq] at htr₂
        rcases htr₂ with (h | ⟨v, hv, h1, -, -, h4⟩) | ⟨v, ⟨hv, -⟩, h1, -, -, h4⟩
        · have hv := hCwf.2.2 _ h
          dsimp only at hv
          exact ⟨hv.2.1, by omega, by omega⟩
        · have hv' := hDwf.2.2 v hv
          exact ⟨by omega, by omega, by omega⟩
        · have hv' := hCwf.2.2 v hv
          exact ⟨by omega, by omega, by omega⟩
      rcases ih hq'lt hf₁ne.2.2 hrest₂ with ⟨hq₂, hf₂, htail⟩
      refine ⟨hq₂, hf₂, ?_⟩
      have hprob : 0 < (ndsOfZTransducers C D).toReal.prob a
          ⟨ndsLineOf C.toZTransducer D.toZTransducer qcur f₁, ndsLineOf_lt_toReal C D hq₁ hf₁⟩
          ⟨ndsLineOf C.toZTransducer D.toZTransducer q' f',
            ndsLineOf_lt_toReal C D hq'lt hf₁ne.2.2⟩
          (shiftOfOutputs b₁ b₂) := by
        rw [ndsOfZTransducers_prob_pos_iff]
        dsimp only [ndsTargets]
        rw [ndsPairOf_ndsLineOf C D hf₁]
        have hnot1 : ¬(qcur = C.toZTransducer.final ∧
            f₁ = C.toZTransducer.numStates + D.toZTransducer.final) := fun h => hq₁ne h.1
        have hnot2 : ¬(qcur = C.toZTransducer.final ∨ f₁ = C.toZTransducer.final ∨
            f₁ = C.toZTransducer.numStates + D.toZTransducer.final) := by
          push Not; exact ⟨hq₁ne, hf₁ne.1, hf₁ne.2.1⟩
        simp only [hnot1, hnot2, ↓reduceIte, List.mem_flatMap, List.mem_map, List.mem_filter,
          Bool.and_eq_true, beq_iff_eq]
        exact ⟨(qcur, a, b₁, q'), ⟨htr₁, rfl, rfl⟩, (f₁, a, b₂, f'), ⟨htr₂, rfl, rfl⟩, rfl⟩
      have hshift := htail.shiftNode (shiftOfOutputs b₁ b₂).toInt
      have hstep := RealDefenseSystem.Path.cons (i₁ := 0) hprob
        (by simpa [zero_add] using hshift)
      have hnode : ((m₂' : ℤ) - (m₁' : ℤ)) + (shiftOfOutputs b₁ b₂).toInt =
          ((b₂.len + m₂' : ℕ) : ℤ) - ((b₁.len + m₁' : ℕ) : ℤ) := by
        rw [shiftOfOutputs_toInt]; push_cast; omega
      rwa [hnode] at hstep

private theorem nds_path_stay_final (C : DetZTransducer) (D : CompleteZTransducer)
    (i : ℤ) (v : List Bool) :
    let hCwf := (ZTransducer.isWellFormed_iff _).mp
      ((ZTransducer.isDeterministic_iff _).mp C.deterministic).1
    let hDwf := (ZTransducer.isWellFormed_iff _).mp
      ((ZTransducer.isComplete_iff _).mp D.complete).1
    let kfin : Fin (ndsOfZTransducers C D).toReal.numLines :=
      ⟨ndsLineOf C.toZTransducer D.toZTransducer C.toZTransducer.final
        (C.toZTransducer.numStates + D.toZTransducer.final),
       ndsLineOf_lt_toReal C D hCwf.2.1 (Nat.add_lt_add_left hDwf.2.1 _)⟩
    (ndsOfZTransducers C D).toReal.Path i kfin v i kfin := by
  intro hCwf hDwf kfin
  induction v with
  | nil => exact RealDefenseSystem.Path.nil i kfin
  | cons a v ih =>
    have hprob : 0 < (ndsOfZTransducers C D).toReal.prob a kfin kfin Shift.stay := by
      rw [ndsOfZTransducers_prob_pos_iff]
      dsimp only [ndsTargets, kfin]
      rw [ndsPairOf_ndsLineOf C D (Nat.add_lt_add_left hDwf.2.1 _)]
      simp
    exact RealDefenseSystem.Path.cons hprob (by simpa using ih)

private theorem run_length_bounds {T : ZTransducer} {q₁ q₂ m : ℕ} {w : List Bool}
    (h : T.Run q₁ w m q₂) :
    w.length ≤ m ∧ m ≤ 2 * w.length := by
  induction h with
  | nil _ => simp
  | @cons _ _ _ _ b _ _ _ _ ih =>
    have h1 := b.len_pos
    have h2 := b.len_le_two
    simp only [List.length_cons]
    omega

private theorem nds_path_classify (C : DetZTransducer) (D : CompleteZTransducer) :
    ∀ (w : List Bool) (i : ℤ) (k : Fin (ndsOfZTransducers C D).toReal.numLines),
      (ndsOfZTransducers C D).toReal.Path 0 ⟨0, (ndsOfZTransducers C D).toReal.numLines_pos⟩
        w i k →
      let p := ndsPairOf C.toZTransducer D.toZTransducer k.val
      (∃ m₁ m₂, C.toZTransducer.Run C.toZTransducer.init w m₁ p.1 ∧
        (ndsDPrime C.toZTransducer D.toZTransducer).Run
          (C.toZTransducer.numStates + D.toZTransducer.init) w m₂ p.2 ∧
        i = (m₂ : ℤ) - (m₁ : ℤ)) ∨
      (∃ u v m₁ m₂, u ++ v = w ∧
        C.toZTransducer.Run C.toZTransducer.init u m₁ C.toZTransducer.final ∧
        D.toZTransducer.Run D.toZTransducer.init u m₂ D.toZTransducer.final ∧
        p.1 = C.toZTransducer.final ∧
        p.2 = C.toZTransducer.numStates + D.toZTransducer.final ∧
        i = (m₂ : ℤ) - (m₁ : ℤ)) ∨
      (∃ u v q' f' m₁ m₂, ∃ a : Bool, u ++ a :: v = w ∧
        C.toZTransducer.Run C.toZTransducer.init u m₁ q' ∧
        (ndsDPrime C.toZTransducer D.toZTransducer).Run
          (C.toZTransducer.numStates + D.toZTransducer.init) u m₂ f' ∧
        p.1 = C.toZTransducer.final ∧ p.2 = C.toZTransducer.final ∧
        i = ((m₂ : ℤ) - (m₁ : ℤ)) + 1 + (v.length : ℤ)) := by
  have hCwf := (ZTransducer.isWellFormed_iff _).mp
    ((ZTransducer.isDeterministic_iff _).mp C.deterministic).1
  have hDwf := (ZTransducer.isWellFormed_iff _).mp
    ((ZTransducer.isComplete_iff _).mp D.complete).1
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro i k hpath
    cases hpath
    left
    have hp0 : ndsPairOf C.toZTransducer D.toZTransducer 0 =
        (C.toZTransducer.init, C.toZTransducer.numStates + D.toZTransducer.init) := by
      rw [← ndsLineOf_init C.toZTransducer D.toZTransducer,
        ndsPairOf_ndsLineOf C D (by omega)]
    refine ⟨0, 0, ?_, ?_, by simp⟩
    · rw [hp0]; exact ZTransducer.Run.nil _
    · rw [hp0]; exact ZTransducer.Run.nil _
  | append_singleton w b ih =>
    intro i k hpath
    rcases hpath.split with ⟨i', k', hpre, hlast⟩
    cases hlast with
    | cons hp hnil =>
      cases hnil
      rename_i z
      rw [ndsOfZTransducers_prob_pos_iff] at hp
      have hk'lt : k'.val < C.toZTransducer.numStates *
          (C.toZTransducer.numStates + D.toZTransducer.numStates) :=
        ndsOfZTransducers_numLines C D ▸ k'.isLt
      have hpair' := ndsLineOf_ndsPairOf C D hk'lt
      set p' := ndsPairOf C.toZTransducer D.toZTransducer k'.val
      have hprev := ih i' k' hpre
      dsimp only [ndsTargets] at hp
      split_ifs at hp with hfin hflike
      · -- Rule (3.2) at `(q_f, n₁ + g_f)`
        simp only [List.mem_singleton, Prod.mk.injEq] at hp
        rcases hp with ⟨hk_eq, hz_eq⟩
        subst hz_eq
        have hk'eq : k = k' := Fin.ext hk_eq
        subst hk'eq
        right; left
        rcases hprev with ⟨m₁, m₂, hC, hD', hi'⟩ |
            ⟨u, v, m₁, m₂, huv, hC, hD, -, -, hi'⟩ |
            ⟨-, -, -, -, -, -, -, -, -, -, -, hfqf, -⟩
        · have hD : D.toZTransducer.Run D.toZTransducer.init w m₂ D.toZTransducer.final :=
            (ndsDPrime_run_inD_iff C D w _ _ _ hDwf.1 hDwf.2.1).mp (hfin.2 ▸ hD')
          exact ⟨w, [b], m₁, m₂, rfl, hfin.1 ▸ hC, hD, hfin.1, hfin.2, by simpa using hi'⟩
        · exact ⟨u, v ++ [b], m₁, m₂, by rw [← List.append_assoc, huv], hC, hD,
            hfin.1, hfin.2, by simpa using hi'⟩
        · have := hCwf.2.1; omega
      · -- Rule (3.3) at final-like pair ≠ `(q_f, n₁ + g_f)`
        simp only [List.mem_singleton, Prod.mk.injEq] at hp
        rcases hp with ⟨hk_eq, hz_eq⟩
        subst hz_eq
        have hp_eq : ndsPairOf C.toZTransducer D.toZTransducer k.val =
            (C.toZTransducer.final, C.toZTransducer.final) := by
          rw [hk_eq, ndsPairOf_ndsLineOf C D (by omega)]
        right; right
        rcases hprev with ⟨m₁, m₂, hC, hD', hi'⟩ |
            ⟨_, _, _, _, _, _, _, hq', hf', _⟩ |
            ⟨u, v, q', f', m₁, m₂, a, huv, hC, hD', -, -, hi'⟩
        · exact ⟨w, [], p'.1, p'.2, m₁, m₂, b, rfl, hC, hD',
            congrArg Prod.fst hp_eq, congrArg Prod.snd hp_eq, by simp [hi']⟩
        · exact absurd ⟨hq', hf'⟩ hfin
        · refine ⟨u, v ++ [b], q', f', m₁, m₂, a,
            by rw [← List.cons_append, ← List.append_assoc, huv],
            hC, hD', congrArg Prod.fst hp_eq, congrArg Prod.snd hp_eq, ?_⟩
          simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
            Shift.toInt_right, hi']
          omega
      · -- Rule (3.1) at non-final-like pair
        simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
          beq_iff_eq, Prod.mk.injEq] at hp
        rcases hp with ⟨t₁, ⟨ht₁, h1q, h1b⟩, t₂, ⟨ht₂, h2f, h2b⟩, hk_eq, hz_eq⟩
        subst hz_eq
        rcases hprev with ⟨m₁, m₂, hC, hD', hi'⟩ |
            ⟨_, _, _, _, _, _, _, hq', _, _⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, hq', _, _⟩
        · have ht₁lt : t₁.2.2.2 < C.toZTransducer.numStates := (hCwf.2.2 t₁ ht₁).2.2
          have ht₂lt : t₂.2.2.2 < C.toZTransducer.numStates + D.toZTransducer.numStates := by
            simp only [ndsH3, List.mem_append, List.mem_map, List.mem_filter] at ht₂
            rcases ht₂ with (h | ⟨v, hv, rfl⟩) | ⟨v, ⟨hv, -⟩, rfl⟩
            · have := (hCwf.2.2 t₂ h).2.2; omega
            · dsimp only; have := (hDwf.2.2 v hv).2.2; omega
            · dsimp only; have := (hCwf.2.2 v hv).2.2; omega
          have hp_eq : ndsPairOf C.toZTransducer D.toZTransducer k.val = (t₁.2.2.2, t₂.2.2.2) := by
            rw [← hk_eq, ndsPairOf_ndsLineOf C D ht₂lt]
          left
          refine ⟨m₁ + t₁.2.2.1.len, m₂ + t₂.2.2.1.len, ?_, ?_, ?_⟩
          · rw [hp_eq]
            have hstep : C.toZTransducer.Run p'.1 [b] t₁.2.2.1.len t₁.2.2.2 := by
              have ht₁' : (p'.1, b, t₁.2.2.1, t₁.2.2.2) ∈ C.toZTransducer.transitions := by
                rcases t₁ with ⟨s1, s2, s3, s4⟩; dsimp only at h1q h1b ⊢
                subst h1q; subst h1b; exact ht₁
              simpa using ZTransducer.Run.cons ht₁' (ZTransducer.Run.nil _)
            exact hC.append hstep
          · rw [hp_eq]
            have hstep : (ndsDPrime C.toZTransducer D.toZTransducer).Run
                p'.2 [b] t₂.2.2.1.len t₂.2.2.2 := by
              have ht₂' : (p'.2, b, t₂.2.2.1, t₂.2.2.2) ∈
                  (ndsDPrime C.toZTransducer D.toZTransducer).transitions := by
                rcases t₂ with ⟨s1, s2, s3, s4⟩; dsimp only at h2f h2b ⊢
                subst h2f; subst h2b; exact ht₂
              simpa using ZTransducer.Run.cons ht₂' (ZTransducer.Run.nil _)
            exact hD'.append hstep
          · rw [hi', shiftOfOutputs_toInt]; push_cast; omega
        · exact absurd (Or.inl hq') hflike
        · exact absurd (Or.inl hq') hflike

/-- **Core reduction equivalence** (`main.tex:668-756`): for any deterministic `Z`-transducer `C`
and complete nondeterministic `Z`-transducer `D` with `D.init ≠ D.final`, the defense system
`ndsOfZTransducers C D` is unreliable if and only if `O(C) ⊈ O(D)`. -/
theorem ndsOfZTransducers_unreliable_iff (C : DetZTransducer) (D : CompleteZTransducer)
    (hDne : D.toZTransducer.init ≠ D.toZTransducer.final) :
    (ndsOfZTransducers C D).IsUnreliable ↔
      ¬ (C.toZTransducer.relation ⊆ D.toZTransducer.relation) := by
  have hCwf := ((ZTransducer.isDeterministic_iff _).mp C.deterministic).1
  have hCwf' := (ZTransducer.isWellFormed_iff _).mp hCwf
  have hDwf := ((ZTransducer.isComplete_iff _).mp D.complete).1
  have hDwf' := (ZTransducer.isWellFormed_iff _).mp hDwf
  constructor
  · -- If B is unreliable, then O(C) ⊈ O(D) (`main.tex:738-755`).
    rw [DefenseSystem.isUnreliable_iff]
    rintro ⟨w, hcrit⟩ hsub
    rw [DefenseSystem.isCritical_iff, RealDefenseSystem.isCritical_iff_no_path] at hcrit
    rcases ZTransducer.exists_run_or_prefix_final C.deterministic C.toZTransducer.init hCwf'.1 w
      with ⟨m, q, hq, hrunC⟩ | ⟨u, v, m, huv, hv, hrunC⟩
    · -- Case 1: C has a full run on w → self-simulation keeps node 0 defended.
      cases w with
      | nil =>
        exact hcrit ⟨0, (ndsOfZTransducers C D).toReal.numLines_pos⟩
          (RealDefenseSystem.Path.nil 0 ⟨0, (ndsOfZTransducers C D).toReal.numLines_pos⟩)
      | cons a w' =>
        have hD' := ndsDPrime_run_copy_from_init C D (List.cons_ne_nil _ _) hrunC
        rcases nds_path_of_parallel_runs C D hDne hCwf'.1 (by omega) hrunC hD' with
          ⟨hq', hf', hpath⟩
        have hstart : (⟨ndsLineOf C.toZTransducer D.toZTransducer C.toZTransducer.init
            (C.toZTransducer.numStates + D.toZTransducer.init),
            ndsLineOf_lt_toReal C D hCwf'.1 (by omega)⟩ :
            Fin (ndsOfZTransducers C D).toReal.numLines) =
            ⟨0, (ndsOfZTransducers C D).toReal.numLines_pos⟩ :=
          Fin.ext (ndsLineOf_init _ _)
        rw [hstart, sub_self] at hpath
        exact hcrit _ hpath
    · -- Case 2: C accepts a prefix u of w → since O(C) ⊆ O(D), D also accepts (u, c^m),
      -- reaching `(q_f, g_f)` at node 0 and staying there on v via rule (3.2).
      have hmemC : (u, List.replicate m ()) ∈ C.toZTransducer.relation := by
        rw [ZTransducer.mem_relation_iff]; simpa using hrunC
      have hmemD : (u, List.replicate m ()) ∈ D.toZTransducer.relation := hsub hmemC
      rw [ZTransducer.mem_relation_iff] at hmemD
      have hrunD : D.toZTransducer.Run D.toZTransducer.init u m D.toZTransducer.final := by
        simpa using hmemD
      have hD' : (ndsDPrime C.toZTransducer D.toZTransducer).Run
          (C.toZTransducer.numStates + D.toZTransducer.init) u m
          (C.toZTransducer.numStates + D.toZTransducer.final) :=
        (ndsDPrime_run_inD_iff C D u _ _ _ hDwf'.1 hDwf'.2.1).mpr hrunD
      rcases nds_path_of_parallel_runs C D hDne hCwf'.1 (by omega) hrunC hD' with
        ⟨hq', hf', hpathU⟩
      have hstart : (⟨ndsLineOf C.toZTransducer D.toZTransducer C.toZTransducer.init
          (C.toZTransducer.numStates + D.toZTransducer.init),
          ndsLineOf_lt_toReal C D hCwf'.1 (by omega)⟩ :
          Fin (ndsOfZTransducers C D).toReal.numLines) =
          ⟨0, (ndsOfZTransducers C D).toReal.numLines_pos⟩ :=
        Fin.ext (ndsLineOf_init _ _)
      rw [hstart, sub_self] at hpathU
      have hstay := nds_path_stay_final C D 0 v
      have hfull := hpathU.append hstay
      rw [huv] at hfull
      exact hcrit _ hfull
  · -- If O(C) ⊈ O(D), then w ++ 0^{|w|+1} is critical for B (`main.tex:689-735`).
    intro hnsub
    have hex : ∃ p, p ∈ C.toZTransducer.relation ∧ p ∉ D.toZTransducer.relation := by
      by_contra h
      push Not at h
      exact hnsub h
    rcases hex with ⟨⟨w, y⟩, hmemC, hnotD⟩
    rw [ZTransducer.mem_relation_iff] at hmemC
    let v : List Bool := List.replicate (w.length + 1) false
    rw [DefenseSystem.isUnreliable_iff]
    refine ⟨w ++ v, ?_⟩
    rw [DefenseSystem.isCritical_iff, RealDefenseSystem.isCritical_iff_no_path]
    intro k hpath
    rcases nds_path_classify C D (w ++ v) 0 k hpath with
      ⟨m₁, m₂, hrunC, -, -⟩ |
      ⟨u, v', m₁, m₂, huv, hrunCu, hrunDu, -, -, h0⟩ |
      ⟨u, v', q', f', m₁, m₂, a, huv, hrunCu, hrunD'u, -, -, h0⟩
    · -- Case (a): impossible since C accepts w and v ≠ [].
      rcases hrunC.split with ⟨qmid, m₁', m₁'', hpre, hsuf, -⟩
      obtain ⟨-, rfl⟩ := hmemC.unique_of_deterministic C.deterministic hpre
      have hv_nil := (hsuf.of_final hCwf).1
      have : v.length = 0 := by simp [hv_nil]
      simp [v] at this
    · -- Case (b): prefix u accepted by C must equal w, giving (w, y) ∈ O(D).
      have hu_eq : u = w := by
        rcases lt_trichotomy u.length w.length with hlt | heq | hgt
        · have hpre : ∃ r, u ++ r = w ∧ r ≠ [] := by
            refine ⟨(w.drop u.length), ?_, ?_⟩
            · have htake : (u ++ v').take w.length = w := by rw [huv]; simp
              have hu_take : u = w.take u.length := by
                have := congrArg (List.take u.length) huv
                simp only [List.take_left, List.take_append_of_le_length (le_of_lt hlt)] at this
                exact this
              conv_rhs => rw [← List.take_append_drop u.length w, ← hu_take]
            · intro hnil
              have := congrArg List.length hnil
              simp only [List.length_drop, List.length_nil] at this; omega
          rcases hpre with ⟨r, hr, hrne⟩
          have hmemW : u ++ r ∈ C.toZTransducer.acceptedLanguage :=
            ZTransducer.mem_acceptedLanguage_iff.mpr
              ⟨y, by rw [ZTransducer.mem_relation_iff]; exact hr ▸ hmemC⟩
          have hmemU : u ∈ C.toZTransducer.acceptedLanguage :=
            ZTransducer.mem_acceptedLanguage_iff.mpr
              ⟨List.replicate m₁ (), by rw [ZTransducer.mem_relation_iff]; simpa using hrunCu⟩
          exact absurd hmemW
            (ZTransducer.not_mem_acceptedLanguage_append C.deterministic hrne hmemU)
        · have := congrArg (List.take u.length) huv
          simpa [heq] using this
        · have hpre : ∃ r, w ++ r = u ∧ r ≠ [] := by
            refine ⟨u.drop w.length, ?_, ?_⟩
            · have hw_take : w = u.take w.length := by
                have := congrArg (List.take w.length) huv
                simp only [List.take_append_of_le_length (le_of_lt hgt), List.take_left] at this
                exact this.symm
              conv_rhs => rw [← List.take_append_drop w.length u, ← hw_take]
            · intro hnil
              have := congrArg List.length hnil
              simp only [List.length_drop, List.length_nil] at this; omega
          rcases hpre with ⟨r, hr, hrne⟩
          have hmemU : w ++ r ∈ C.toZTransducer.acceptedLanguage :=
            ZTransducer.mem_acceptedLanguage_iff.mpr
              ⟨List.replicate m₁ (), by rw [ZTransducer.mem_relation_iff]; simpa using hr ▸ hrunCu⟩
          have hmemW : w ∈ C.toZTransducer.acceptedLanguage :=
            ZTransducer.mem_acceptedLanguage_iff.mpr
              ⟨y, by rw [ZTransducer.mem_relation_iff]; exact hmemC⟩
          exact absurd hmemU
            (ZTransducer.not_mem_acceptedLanguage_append C.deterministic hrne hmemW)
      subst hu_eq
      obtain ⟨hm1, -⟩ := hrunCu.unique_of_deterministic C.deterministic hmemC
      have hm2 : m₂ = y.length := by omega
      subst hm2
      apply hnotD
      rw [ZTransducer.mem_relation_iff]
      exact hrunDu
    · -- Case (c): u has length ≤ |w|, so |v'| ≥ |u| and node ≥ 1 > 0.
      have hulen : u.length ≤ w.length := by
        by_contra hgt
        push Not at hgt
        have hw_take : w = u.take w.length := by
          have := congrArg (List.take w.length) huv
          simp only [List.take_append_of_le_length (le_of_lt hgt), List.take_left] at this
          exact this.symm
        have hu_split : w ++ u.drop w.length = u := by
          conv_rhs => rw [← List.take_append_drop w.length u, ← hw_take]
        have hrne : u.drop w.length ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          simp only [List.length_drop, List.length_nil] at this; omega
        rw [← hu_split] at hrunCu
        rcases hrunCu.split with ⟨qmid, m₁', m₁'', hpre, hsuf, -⟩
        obtain ⟨-, hqmid⟩ := hmemC.unique_of_deterministic C.deterministic hpre
        rw [← hqmid] at hsuf
        exact hrne (hsuf.of_final hCwf).1
      have hlen_eq := congrArg List.length huv
      simp only [List.length_append, List.length_cons, v, List.length_replicate] at hlen_eq
      have hbC := (run_length_bounds hrunCu).2
      have hbD := (run_length_bounds hrunD'u).1
      omega

/-! ### Primitive recursiveness of `ndsOfZTransducers` and Theorem 3.1 -/

private theorem primrec_ndsH3 :
    Primrec fun p : ZTransducer × ZTransducer => ndsH3 p.1 p.2 := by
  have h1 : Primrec fun p : ZTransducer × ZTransducer => p.1.transitions :=
    ZTransducer.primrec_transitions.comp Primrec.fst
  have hn1 : Primrec fun p : ZTransducer × ZTransducer => p.1.numStates :=
    ZTransducer.primrec_numStates.comp Primrec.fst
  have h2 : Primrec fun p : ZTransducer × ZTransducer =>
      p.2.transitions.map fun t => (p.1.numStates + t.1, t.2.1, t.2.2.1, p.1.numStates + t.2.2.2) :=
    Primrec.list_map (ZTransducer.primrec_transitions.comp Primrec.snd)
      ((Primrec.nat_add.comp (hn1.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
          ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair
            (Primrec.nat_add.comp (hn1.comp Primrec.fst)
              (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))).to₂
  have hfilt : Primrec fun T : ZTransducer => T.transitions.filter fun t => t.1 == T.init := by
    have hpred : PrimrecRel fun (t : ℕ × Bool × ZOutput × ℕ) (T : ZTransducer) => t.1 = T.init :=
      Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (ZTransducer.primrec_init.comp Primrec.snd)
    exact ((PrimrecRel.listFilter hpred).comp ZTransducer.primrec_transitions Primrec.id).of_eq
      fun T => by apply List.filter_congr; intro t _; cases h : (t.1 == T.init) <;> simp_all
  have hg0 : Primrec fun p : ZTransducer × ZTransducer => p.1.numStates + p.2.init :=
    Primrec.nat_add.comp hn1 (ZTransducer.primrec_init.comp Primrec.snd)
  have h3 : Primrec fun p : ZTransducer × ZTransducer =>
      (p.1.transitions.filter fun t => t.1 == p.1.init).map
        fun t => (p.1.numStates + p.2.init, t.2.1, t.2.2.1, t.2.2.2) :=
    Primrec.list_map (hfilt.comp Primrec.fst)
      ((hg0.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.list_append.comp (Primrec.list_append.comp h1 h2) h3

private theorem primrec_swapZero : Primrec₂ swapZero :=
  Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) Primrec.fst
    (Primrec.ite (Primrec.eq.comp Primrec.snd Primrec.fst) (Primrec.const 0) Primrec.snd)

private theorem primrec_ndsLineOf :
    Primrec fun x : (ZTransducer × ZTransducer) × (ℕ × ℕ) => ndsLineOf x.1.1 x.1.2 x.2.1 x.2.2 := by
  have hn1 : Primrec fun x : (ZTransducer × ZTransducer) × (ℕ × ℕ) => x.1.1.numStates :=
    ZTransducer.primrec_numStates.comp (Primrec.fst.comp Primrec.fst)
  have hn3 : Primrec fun x : (ZTransducer × ZTransducer) × (ℕ × ℕ) =>
      x.1.1.numStates + x.1.2.numStates :=
    Primrec.nat_add.comp hn1 (ZTransducer.primrec_numStates.comp (Primrec.snd.comp Primrec.fst))
  have hinitRaw : Primrec fun x : (ZTransducer × ZTransducer) × (ℕ × ℕ) =>
      x.1.1.init * (x.1.1.numStates + x.1.2.numStates) + (x.1.1.numStates + x.1.2.init) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (ZTransducer.primrec_init.comp (Primrec.fst.comp Primrec.fst)) hn3)
      (Primrec.nat_add.comp hn1 (ZTransducer.primrec_init.comp (Primrec.snd.comp Primrec.fst)))
  have hraw : Primrec fun x : (ZTransducer × ZTransducer) × (ℕ × ℕ) =>
      x.2.1 * (x.1.1.numStates + x.1.2.numStates) + x.2.2 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) hn3)
      (Primrec.snd.comp Primrec.snd)
  exact primrec_swapZero.comp hinitRaw hraw

private theorem primrec_ndsPairOf :
    Primrec fun x : (ZTransducer × ZTransducer) × ℕ => ndsPairOf x.1.1 x.1.2 x.2 := by
  have hn1 : Primrec fun x : (ZTransducer × ZTransducer) × ℕ => x.1.1.numStates :=
    ZTransducer.primrec_numStates.comp (Primrec.fst.comp Primrec.fst)
  have hn3 : Primrec fun x : (ZTransducer × ZTransducer) × ℕ =>
      x.1.1.numStates + x.1.2.numStates :=
    Primrec.nat_add.comp hn1 (ZTransducer.primrec_numStates.comp (Primrec.snd.comp Primrec.fst))
  have hinitRaw : Primrec fun x : (ZTransducer × ZTransducer) × ℕ =>
      x.1.1.init * (x.1.1.numStates + x.1.2.numStates) + (x.1.1.numStates + x.1.2.init) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (ZTransducer.primrec_init.comp (Primrec.fst.comp Primrec.fst)) hn3)
      (Primrec.nat_add.comp hn1 (ZTransducer.primrec_init.comp (Primrec.snd.comp Primrec.fst)))
  have hraw := primrec_swapZero.comp hinitRaw Primrec.snd
  exact (Primrec.nat_div.comp hraw hn3).pair (Primrec.nat_mod.comp hraw hn3)

private theorem primrec_ndsTargets_pair :
    Primrec fun z : (ZTransducer × ZTransducer) ×
        ((ℕ × Bool × ZOutput × ℕ) × (ℕ × Bool × ZOutput × ℕ)) =>
      (ndsLineOf z.1.1 z.1.2 z.2.1.2.2.2 z.2.2.2.2.2,
        shiftOfOutputs z.2.1.2.2.1 z.2.2.2.2.1) := by
  have hsh : Primrec fun p : ZOutput × ZOutput => shiftOfOutputs p.1 p.2 := by
    have h1 : PrimrecPred fun p : ZOutput × ZOutput => p.1 = ZOutput.two ∧ p.2 = ZOutput.one :=
      (Primrec.eq.comp Primrec.fst (Primrec.const ZOutput.two)).and
        (Primrec.eq.comp Primrec.snd (Primrec.const ZOutput.one))
    have h2 : PrimrecPred fun p : ZOutput × ZOutput => p.1 = ZOutput.one ∧ p.2 = ZOutput.two :=
      (Primrec.eq.comp Primrec.fst (Primrec.const ZOutput.one)).and
        (Primrec.eq.comp Primrec.snd (Primrec.const ZOutput.two))
    exact (Primrec.ite h1 (Primrec.const Shift.left)
      (Primrec.ite h2 (Primrec.const Shift.right) (Primrec.const Shift.stay))).of_eq fun p => by
        rcases p with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> rfl
  have ht1 : Primrec fun z : (ZTransducer × ZTransducer) ×
      ((ℕ × Bool × ZOutput × ℕ) × (ℕ × Bool × ZOutput × ℕ)) => z.2.1 :=
    Primrec.fst.comp Primrec.snd
  have ht2 : Primrec fun z : (ZTransducer × ZTransducer) ×
      ((ℕ × Bool × ZOutput × ℕ) × (ℕ × Bool × ZOutput × ℕ)) => z.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hq1 : Primrec fun z : (ZTransducer × ZTransducer) ×
      ((ℕ × Bool × ZOutput × ℕ) × (ℕ × Bool × ZOutput × ℕ)) => z.2.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ht1))
  have hq2 : Primrec fun z : (ZTransducer × ZTransducer) ×
      ((ℕ × Bool × ZOutput × ℕ) × (ℕ × Bool × ZOutput × ℕ)) => z.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp ht2))
  have hb1 : Primrec fun z : (ZTransducer × ZTransducer) ×
      ((ℕ × Bool × ZOutput × ℕ) × (ℕ × Bool × ZOutput × ℕ)) => z.2.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ht1))
  have hb2 : Primrec fun z : (ZTransducer × ZTransducer) ×
      ((ℕ × Bool × ZOutput × ℕ) × (ℕ × Bool × ZOutput × ℕ)) => z.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp ht2))
  exact (primrec_ndsLineOf.comp (Primrec.fst.pair (hq1.pair hq2))).pair
    (hsh.comp (hb1.pair hb2))

private def ndsTargetsRule31 (T_C T_D : ZTransducer) (a : Bool) (q f : ℕ) : List (ℕ × Shift) :=
  let trC := T_C.transitions.filter fun t => t.1 == q && t.2.1 == a
  let trD' := (ndsH3 T_C T_D).filter fun t => t.1 == f && t.2.1 == a
  trC.flatMap fun t₁ =>
    trD'.map fun t₂ =>
      (ndsLineOf T_C T_D t₁.2.2.2 t₂.2.2.2, shiftOfOutputs t₁.2.2.1 t₂.2.2.1)

private theorem primrec_filtTr :
    Primrec fun p : (List (ℕ × Bool × ZOutput × ℕ) × ℕ) × Bool =>
      p.1.1.filter fun t => t.1 == p.1.2 && t.2.1 == p.2 := by
  have hpred : PrimrecRel fun (t : ℕ × Bool × ZOutput × ℕ)
      (p : (List (ℕ × Bool × ZOutput × ℕ) × ℕ) × Bool) =>
      t.1 = p.1.2 ∧ t.2.1 = p.2 :=
    (Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))).and
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))
  exact ((PrimrecRel.listFilter hpred).comp
    (Primrec.fst.comp Primrec.fst) Primrec.id).of_eq fun p => by
      apply List.filter_congr; intro t _
      cases h1 : (t.1 == p.1.2) <;> cases h2 : (t.2.1 == p.2) <;> simp_all

private theorem primrec_pairTransitions :
    Primrec fun x : (ZTransducer × ZTransducer) ×
        (List (ℕ × Bool × ZOutput × ℕ) × List (ℕ × Bool × ZOutput × ℕ)) =>
      x.2.1.flatMap fun t₁ =>
        x.2.2.map fun t₂ =>
          (ndsLineOf x.1.1 x.1.2 t₁.2.2.2 t₂.2.2.2, shiftOfOutputs t₁.2.2.1 t₂.2.2.1) := by
  have hmap : Primrec fun y : ((ZTransducer × ZTransducer) ×
      (List (ℕ × Bool × ZOutput × ℕ) × List (ℕ × Bool × ZOutput × ℕ))) ×
      (ℕ × Bool × ZOutput × ℕ) =>
      y.1.2.2.map fun t₂ =>
        (ndsLineOf y.1.1.1 y.1.1.2 y.2.2.2.2 t₂.2.2.2, shiftOfOutputs y.2.2.2.1 t₂.2.2.1) := by
    have hlist : Primrec fun y : ((ZTransducer × ZTransducer) ×
        (List (ℕ × Bool × ZOutput × ℕ) × List (ℕ × Bool × ZOutput × ℕ))) ×
        (ℕ × Bool × ZOutput × ℕ) => y.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have harg : Primrec fun z : (((ZTransducer × ZTransducer) ×
        (List (ℕ × Bool × ZOutput × ℕ) × List (ℕ × Bool × ZOutput × ℕ))) ×
        (ℕ × Bool × ZOutput × ℕ)) × (ℕ × Bool × ZOutput × ℕ) =>
        (z.1.1.1, (z.1.2, z.2)) :=
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
    exact Primrec.list_map hlist (primrec_ndsTargets_pair.comp harg).to₂
  exact Primrec.list_flatMap (Primrec.fst.comp Primrec.snd) hmap.to₂

private theorem primrec_trC_filter :
    Primrec fun x : ((ZTransducer × ZTransducer) × Bool) × (ℕ × ℕ) =>
      x.1.1.1.transitions.filter fun t => t.1 == x.2.1 && t.2.1 == x.1.2 :=
  (primrec_filtTr.comp
    (((ZTransducer.primrec_transitions.comp
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
      (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.snd.comp Primrec.fst))).of_eq fun _ => rfl

private theorem primrec_trD'_filter :
    Primrec fun x : ((ZTransducer × ZTransducer) × Bool) × (ℕ × ℕ) =>
      (ndsH3 x.1.1.1 x.1.1.2).filter fun t => t.1 == x.2.2 && t.2.1 == x.1.2 :=
  (primrec_filtTr.comp
    (((primrec_ndsH3.comp (Primrec.fst.comp Primrec.fst)).pair
      (Primrec.snd.comp Primrec.snd)).pair
      (Primrec.snd.comp Primrec.fst))).of_eq fun _ => rfl

private theorem primrec_ndsTargetsRule31 :
    Primrec fun x : ((ZTransducer × ZTransducer) × Bool) × (ℕ × ℕ) =>
      ndsTargetsRule31 x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2 :=
  (primrec_pairTransitions.comp
    ((Primrec.fst.comp Primrec.fst).pair (primrec_trC_filter.pair primrec_trD'_filter))).of_eq
    fun _ => rfl

private theorem primrec_ndsTargets_c1 :
    PrimrecPred fun x : ((ZTransducer × ZTransducer) × Bool) × ℕ =>
      (ndsPairOf x.1.1.1 x.1.1.2 x.2).1 = x.1.1.1.final ∧
      (ndsPairOf x.1.1.1 x.1.1.2 x.2).2 = x.1.1.1.numStates + x.1.1.2.final := by
  have hCD : Primrec fun x : ((ZTransducer × ZTransducer) × Bool) × ℕ => x.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hp : Primrec fun x : ((ZTransducer × ZTransducer) × Bool) × ℕ =>
      ndsPairOf x.1.1.1 x.1.1.2 x.2 :=
    (primrec_ndsPairOf.comp (hCD.pair Primrec.snd)).of_eq fun _ => rfl
  exact ((Primrec.eq.comp (Primrec.fst.comp hp)
      (ZTransducer.primrec_final.comp (Primrec.fst.comp hCD))).and
    (Primrec.eq.comp (Primrec.snd.comp hp)
      (Primrec.nat_add.comp (ZTransducer.primrec_numStates.comp (Primrec.fst.comp hCD))
        (ZTransducer.primrec_final.comp (Primrec.snd.comp hCD))))).of_eq fun _ => Iff.rfl

private theorem primrec_ndsTargets_c2 :
    PrimrecPred fun x : ((ZTransducer × ZTransducer) × Bool) × ℕ =>
      (ndsPairOf x.1.1.1 x.1.1.2 x.2).1 = x.1.1.1.final ∨
      (ndsPairOf x.1.1.1 x.1.1.2 x.2).2 = x.1.1.1.final ∨
      (ndsPairOf x.1.1.1 x.1.1.2 x.2).2 = x.1.1.1.numStates + x.1.1.2.final := by
  have hCD : Primrec fun x : ((ZTransducer × ZTransducer) × Bool) × ℕ => x.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hp : Primrec fun x : ((ZTransducer × ZTransducer) × Bool) × ℕ =>
      ndsPairOf x.1.1.1 x.1.1.2 x.2 :=
    (primrec_ndsPairOf.comp (hCD.pair Primrec.snd)).of_eq fun _ => rfl
  have hqf : Primrec fun x : ((ZTransducer × ZTransducer) × Bool) × ℕ => x.1.1.1.final :=
    ZTransducer.primrec_final.comp (Primrec.fst.comp hCD)
  have hgf : Primrec fun x : ((ZTransducer × ZTransducer) × Bool) × ℕ =>
      x.1.1.1.numStates + x.1.1.2.final :=
    Primrec.nat_add.comp (ZTransducer.primrec_numStates.comp (Primrec.fst.comp hCD))
      (ZTransducer.primrec_final.comp (Primrec.snd.comp hCD))
  exact ((Primrec.eq.comp (Primrec.fst.comp hp) hqf).or
    ((Primrec.eq.comp (Primrec.snd.comp hp) hqf).or
      (Primrec.eq.comp (Primrec.snd.comp hp) hgf))).of_eq fun _ => Iff.rfl

private theorem primrec_ndsTargets_b1 :
    Primrec fun x : ((ZTransducer × ZTransducer) × Bool) × ℕ => [(x.2, Shift.stay)] :=
  Primrec.list_cons.comp (Primrec.snd.pair (Primrec.const Shift.stay)) (Primrec.const [])

private theorem primrec_ndsTargets_b2 :
    Primrec fun x : ((ZTransducer × ZTransducer) × Bool) × ℕ =>
      [(ndsLineOf x.1.1.1 x.1.1.2 x.1.1.1.final x.1.1.1.final, Shift.right)] := by
  have hCD : Primrec fun x : ((ZTransducer × ZTransducer) × Bool) × ℕ => x.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hqf : Primrec fun x : ((ZTransducer × ZTransducer) × Bool) × ℕ => x.1.1.1.final :=
    ZTransducer.primrec_final.comp (Primrec.fst.comp hCD)
  exact Primrec.list_cons.comp
    ((primrec_ndsLineOf.comp (hCD.pair (hqf.pair hqf))).pair (Primrec.const Shift.right))
    (Primrec.const [])

private theorem primrec_ndsTargets_b3 :
    Primrec fun x : ((ZTransducer × ZTransducer) × Bool) × ℕ =>
      ndsTargetsRule31 x.1.1.1 x.1.1.2 x.1.2
        (ndsPairOf x.1.1.1 x.1.1.2 x.2).1 (ndsPairOf x.1.1.1 x.1.1.2 x.2).2 :=
  (primrec_ndsTargetsRule31.comp
    (Primrec.fst.pair
      (primrec_ndsPairOf.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)))).of_eq
    fun _ => rfl

private theorem primrec_ndsTargets :
    Primrec fun x : ((ZTransducer × ZTransducer) × Bool) × ℕ =>
      ndsTargets x.1.1.1 x.1.1.2 x.1.2 x.2 :=
  (Primrec.ite primrec_ndsTargets_c1 primrec_ndsTargets_b1
    (Primrec.ite primrec_ndsTargets_c2 primrec_ndsTargets_b2 primrec_ndsTargets_b3)).of_eq
    fun _ => rfl

private theorem primrec_ndsRawOfZTransducers :
    Primrec fun p : ZTransducer × ZTransducer => ndsRawOfZTransducers p.1 p.2 := by
  have hs : Primrec fun p : ZTransducer × ZTransducer =>
      p.1.numStates * (p.1.numStates + p.2.numStates) :=
    Primrec.nat_mul.comp (ZTransducer.primrec_numStates.comp Primrec.fst)
      (Primrec.nat_add.comp (ZTransducer.primrec_numStates.comp Primrec.fst)
        (ZTransducer.primrec_numStates.comp Primrec.snd))
  have hrules : Primrec fun p : ZTransducer × ZTransducer =>
      ([false, true] : List Bool).flatMap fun a =>
        (List.range (p.1.numStates * (p.1.numStates + p.2.numStates))).flatMap fun k =>
          let tgs := ndsTargets p.1 p.2 a k
          tgs.map fun tg => (⟨k, a, tg.1, tg.2, 1, tgs.length⟩ : DefenseRule) := by
    refine Primrec.list_flatMap (Primrec.const ([false, true] : List Bool)) ?_
    have hbyA : Primrec fun q : (ZTransducer × ZTransducer) × Bool =>
        (List.range (q.1.1.numStates * (q.1.1.numStates + q.1.2.numStates))).flatMap fun k =>
          let tgs := ndsTargets q.1.1 q.1.2 q.2 k
          tgs.map fun tg => (⟨k, q.2, tg.1, tg.2, 1, tgs.length⟩ : DefenseRule) := by
      refine Primrec.list_flatMap (Primrec.list_range.comp (hs.comp Primrec.fst)) ?_
      have hbyK : Primrec fun x : ((ZTransducer × ZTransducer) × Bool) × ℕ =>
          let tgs := ndsTargets x.1.1.1 x.1.1.2 x.1.2 x.2
          tgs.map fun tg => (⟨x.2, x.1.2, tg.1, tg.2, 1, tgs.length⟩ : DefenseRule) := by
        refine Primrec.list_map primrec_ndsTargets ?_
        have hr := DefenseRule.primrec_mk
          (Primrec.snd.comp Primrec.fst)
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.snd)
          (Primrec.const 1)
          (Primrec.list_length.comp (primrec_ndsTargets.comp Primrec.fst))
        exact hr.to₂
      exact hbyK.to₂
    exact hbyA.to₂
  exact DefenseSystemRaw.primrec_mk hs hrules

/-- `ndsOfZTransducers` is primitive recursive. -/
theorem primrec_ndsOfZTransducers :
    Primrec fun p : DetZTransducer × CompleteZTransducer => ndsOfZTransducers p.1 p.2 :=
  DefenseSystem.primrec_mk
    (primrec_ndsRawOfZTransducers.comp
      ((DetZTransducer.primrec_toZTransducer.comp Primrec.fst).pair
        (CompleteZTransducer.primrec_toZTransducer.comp Primrec.snd)))
    (fun p => ndsRawOfZTransducers_isValid p.1 p.2)

/-- **Theorem 3.1** (`main.tex:605-609`): the unreliability problem for
nondeterministic defense systems is undecidable. -/
theorem not_computablePred_nds_unreliable :
    ¬ ComputablePred DefenseSystem.IsUnreliable := by
  intro h
  have hred : (fun P : List (Cslib.PostCorrespondence.Domino Bool) =>
      Cslib.PostCorrespondence.Solvable P) ≤₀ DefenseSystem.IsUnreliable := by
    refine ⟨fun P => ndsOfZTransducers (detZOfPCP P) (nondetZOfPCP P),
      (primrec_ndsOfZTransducers.comp (primrec_detZOfPCP.pair primrec_nondetZOfPCP)).to_comp,
      fun P => ?_⟩
    dsimp only
    obtain ⟨-, hDne⟩ := pcpToZTransducers_init_ne_final P
    rw [ndsOfZTransducers_unreliable_iff _ _ hDne, pcpToZTransducers_subset_iff, not_not]
  exact Cslib.PostCorrespondence.not_computablePred_solvable_bool
    (ComputablePred.computable_of_manyOneReducible hred h)

/-- **Theorem 3.1 (complement)** (`main.tex:763-764`): the reliability problem for
nondeterministic defense systems is undecidable. -/
theorem not_computablePred_nds_reliable :
    ¬ ComputablePred DefenseSystem.IsReliable := by
  intro h
  exact not_computablePred_nds_unreliable
    (h.not.of_eq fun V => by rw [DefenseSystem.isReliable_iff_not_isUnreliable, not_not])


end Papers.arxiv_2111_15420
