module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aya Bernstine, Yehonatan Mizrahi,
   "Efficiently Enumerating Scaled Copies of Point Set Patterns", arXiv:2112.14980v1,
   https://arxiv.org/abs/2112.14980. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.Signed.Encoding
public import Papers.arxiv_2112_14980.WordRAM.RadixMatch

import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Tactic.Realize

/-!
# Signed-Word Arithmetic, Ordering, Identity Initialization, and Slice Helpers

## Main definitions

* `signedLe`, `signedLt`: total linear order on `ℕ` agreeing with `≤` and `<` on `Signed.encode`.
* `signedNegProg`, `signedAddProg`, `signedSubProg`, `signedScaleProg`: certified signed-word
  arithmetic programs on `Signed.encode`.
* `initIotaProg`: initializes `arr[i] = i` for `i < n`.
* `memSlice`: contiguous memory slice `mem[base + lo .. base + hi)` as a `List ℕ`.

## Main results

* `signedLe_encode_iff`, `signedLt_encode_iff`: order agreement with `ℤ`.
* `signedNegProg_spec`, `signedAddProg_spec`, `signedSubProg_spec`, `signedScaleProg_spec`,
  `initIotaProg_spec` and their `RealizesBounded` certificates.
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Total Linear Order on Signed-Encoded Words -/

/-- Total linear order on unsigned words matching `≤` on `Signed.encode`: odd words (negative)
precede even words (nonnegative), odd words are ordered descending, and even words ascending. -/
@[expose] def signedLe (a b : ℕ) : Prop :=
  (a % 2 = 1 ∧ (b % 2 = 0 ∨ b ≤ a)) ∨ (a % 2 = 0 ∧ b % 2 = 0 ∧ a ≤ b)

/-- Strict total order associated with `signedLe`. -/
@[expose] def signedLt (a b : ℕ) : Prop :=
  signedLe a b ∧ a ≠ b

instance : DecidableRel signedLe := fun a b ↦ by
  unfold signedLe; infer_instance

instance : DecidableRel signedLt := fun a b ↦ by
  unfold signedLt; infer_instance

theorem signedLe_refl (a : ℕ) : signedLe a a := by
  unfold signedLe; omega

theorem signedLe_antisymm {a b : ℕ} (h₁ : signedLe a b) (h₂ : signedLe b a) : a = b := by
  unfold signedLe at h₁ h₂; omega

theorem signedLe_trans {a b c : ℕ} (h₁ : signedLe a b) (h₂ : signedLe b c) : signedLe a c := by
  unfold signedLe at h₁ h₂ ⊢; omega

theorem signedLe_total (a b : ℕ) : signedLe a b ∨ signedLe b a := by
  unfold signedLe; omega

theorem signedLe_encode_iff (x y : ℤ) :
    signedLe (Signed.encode x) (Signed.encode y) ↔ x ≤ y := by
  unfold signedLe Signed.encode
  split_ifs <;> omega

theorem signedLt_encode_iff (x y : ℤ) :
    signedLt (Signed.encode x) (Signed.encode y) ↔ x < y := by
  unfold signedLt
  rw [signedLe_encode_iff]
  constructor
  · rintro ⟨hle, hne⟩
    exact lt_of_le_of_ne hle (fun h ↦ hne (congrArg Signed.encode h))
  · intro hlt
    exact ⟨le_of_lt hlt, fun h ↦ ne_of_lt hlt (Signed.encode_injective h)⟩

theorem signedLt_of_not_signedLe {a b : ℕ} (h : ¬ signedLe a b) : signedLt b a := by
  unfold signedLt
  unfold signedLe at h ⊢
  omega

theorem signedLe_of_not_signedLe {a b : ℕ} (h : ¬ signedLe a b) : signedLe b a :=
  (signedLt_of_not_signedLe h).1

/-! ### Certified Signed-Word Arithmetic -/

/-- Negate a `Signed.encode`-encoded integer word. -/
def signedNegProg (a : ℕ) : Memory.Prog ℕ :=
  if a = 0 then pure 0
  else if a % 2 = 1 then pure (a - 1)
  else pure (a + 1)

theorem signedNegProg_spec {w : ℕ} (x : ℤ) (s : Memory.State) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (signedNegProg (Signed.encode x))) ∧
    (Memory.spec 0).clientState s (signedNegProg (Signed.encode x)) = s ∧
    (Memory.spec 0).clientResult s (signedNegProg (Signed.encode x)) = Signed.encode (-x) ∧
    memoryCost (signedNegProg (Signed.encode x)) s = 0 := by
  unfold signedNegProg Signed.encode
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hnx : ¬ (-x < 0) := by omega
    have hna : (-x).natAbs = x.natAbs := Int.natAbs_neg x
    have hne : 2 * x.natAbs + 1 ≠ 0 := by omega
    have hodd : (2 * x.natAbs + 1) % 2 = 1 := by omega
    simp only [hx, hnx, hne, hodd, ↓reduceIte, hna, Nat.add_zero]
    exact ⟨validHistory_pure w s _, rfl, by simp [StateTransitionSpec.clientResult_pure], rfl⟩
  · simp only [lt_irrefl, ↓reduceIte, Int.natAbs_zero, mul_zero, add_zero, neg_zero]
    exact ⟨validHistory_pure w s _, rfl, rfl, rfl⟩
  · have hnx : -x < 0 := by omega
    have hnot : ¬ (x < 0) := by omega
    have hna : (-x).natAbs = x.natAbs := Int.natAbs_neg x
    have hpos : 0 < x.natAbs := Int.natAbs_pos.mpr (ne_of_gt hx)
    have hne : 2 * x.natAbs ≠ 0 := by omega
    have heven : ¬ ((2 * x.natAbs) % 2 = 1) := by omega
    simp only [hnot, hnx, ↓reduceIte, Nat.add_zero, hne, heven, hna]
    exact ⟨validHistory_pure w s _, rfl, rfl, rfl⟩

theorem signedNegProg_realizesBounded :
    RealizesBounded .exact signedNegProg WordEncoding.encode WordEncoding.encode
      (fun w a _ ↦ Fits w (a + 1) ∧ Fits w 2) (fun _ _ ↦ 0) := by
  unfold signedNegProg
  realize
  all_goals first | exact h.1.of_le (by omega) | omega

/-- Add two `Signed.encode`-encoded integer words. -/
def signedAddProg (ab : ℕ × ℕ) : Memory.Prog ℕ :=
  let a := ab.1
  let b := ab.2
  if a % 2 = b % 2 then
    if a / 2 + b / 2 = 0 then pure 0
    else pure (2 * (a / 2 + b / 2) + a % 2)
  else if a / 2 = b / 2 then pure 0
  else if b / 2 < a / 2 then pure (2 * (a / 2 - b / 2) + a % 2)
  else pure (2 * (b / 2 - a / 2) + b % 2)

theorem signedAddProg_spec {w : ℕ} (x y : ℤ) (s : Memory.State) :
    let ab := (Signed.encode x, Signed.encode y)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (signedAddProg ab)) ∧
    (Memory.spec 0).clientState s (signedAddProg ab) = s ∧
    (Memory.spec 0).clientResult s (signedAddProg ab) = Signed.encode (x + y) ∧
    memoryCost (signedAddProg ab) s = 0 := by
  unfold signedAddProg Signed.encode
  dsimp only
  split_ifs <;> refine ⟨validHistory_pure w s _, rfl, ?_, rfl⟩ <;>
    simp only [StateTransitionSpec.clientResult_pure] <;> omega

theorem signedAddProg_realizesBounded :
    RealizesBounded .exact signedAddProg WordEncoding.encode WordEncoding.encode
      (fun w ab _ ↦ Fits w (ab.1 + ab.2 + 2) ∧ Fits w 2) (fun _ _ ↦ 0) := by
  unfold signedAddProg
  realize
  all_goals first | exact h.1.of_le (by omega) | omega

/-- Subtract two `Signed.encode`-encoded integer words (`a - b`). -/
def signedSubProg (ab : ℕ × ℕ) : Memory.Prog ℕ := do
  let nb ← signedNegProg ab.2
  signedAddProg (ab.1, nb)

theorem signedSubProg_spec {w : ℕ} (x y : ℤ) (s : Memory.State) :
    let ab := (Signed.encode x, Signed.encode y)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (signedSubProg ab)) ∧
    (Memory.spec 0).clientState s (signedSubProg ab) = s ∧
    (Memory.spec 0).clientResult s (signedSubProg ab) = Signed.encode (x - y) ∧
    memoryCost (signedSubProg ab) s = 0 := by
  obtain ⟨hv1, hs1, hr1, hc1⟩ := signedNegProg_spec (w := w) y s
  obtain ⟨hv2, hs2, hr2, hc2⟩ := signedAddProg_spec (w := w) x (-y) s
  unfold signedSubProg
  dsimp only
  refine ⟨validHistory_bind_step hv1
      (by rw [clientState_width, hs1, clientResult_width, hr1]; exact hv2),
    by rw [StateTransitionSpec.clientState_bind, hs1, hr1]; exact hs2,
    by rw [StateTransitionSpec.clientResult_bind, hs1, hr1, hr2]; rw [sub_eq_add_neg],
    by rw [memoryCost_bind', hs1, hr1, hc1, hc2]⟩

theorem signedSubProg_realizesBounded :
    RealizesBounded .exact signedSubProg WordEncoding.encode WordEncoding.encode
      (fun w ab _ ↦ Fits w (ab.1 + ab.2 + 3) ∧ Fits w 2) (fun _ _ ↦ 0) := by
  have hn := signedNegProg_realizesBounded
  have ha := signedAddProg_realizesBounded
  unfold signedSubProg
  realize
  · exact h.1.of_le (by omega)
  · exact h.2
  · have hle : (Memory.spec 0).clientResult s (signedNegProg d.2) ≤ d.2 + 1 := by
      unfold signedNegProg
      split_ifs <;> simp only [StateTransitionSpec.clientResult_pure] <;> omega
    exact h.1.of_le (by omega)

/-- Arguments `(coeffMag, coeffNeg, val)` for multiplying `Signed.encode x` by `±coeffMag`. -/
structure SignedScaleArgs where
  /-- Magnitude `c.natAbs`. -/
  mag : ℕ
  /-- Sign bit: `1` if `c < 0`, `0` if `0 ≤ c`. -/
  neg : ℕ
  /-- Encoded operand `Signed.encode x`. -/
  val : ℕ

/-- Word-encoding equivalence for `SignedScaleArgs`. -/
@[expose] def SignedScaleArgs.equiv : SignedScaleArgs ≃ (ℕ × ℕ) × ℕ where
  toFun a := ((a.mag, a.neg), a.val)
  invFun := fun ((m, n), v) ↦ ⟨m, n, v⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding SignedScaleArgs := .ofEquiv SignedScaleArgs.equiv

/-- Multiply a `Signed.encode`-encoded word by `(-1)^neg * mag`. -/
def signedScaleProg (args : SignedScaleArgs) : Memory.Prog ℕ :=
  if args.mag * (args.val / 2) = 0 then pure 0
  else if args.val % 2 = args.neg then pure (2 * (args.mag * (args.val / 2)))
  else pure (2 * (args.mag * (args.val / 2)) + 1)

theorem signedScaleProg_spec {w : ℕ} (c x : ℤ) (s : Memory.State) :
    let args : SignedScaleArgs := ⟨c.natAbs, if c < 0 then 1 else 0, Signed.encode x⟩
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (signedScaleProg args)) ∧
    (Memory.spec 0).clientState s (signedScaleProg args) = s ∧
    (Memory.spec 0).clientResult s (signedScaleProg args) = Signed.encode (c * x) ∧
    memoryCost (signedScaleProg args) s = 0 := by
  intro args
  unfold signedScaleProg
  have hnatAbs : (c * x).natAbs = c.natAbs * x.natAbs := Int.natAbs_mul c x
  dsimp only [args]
  rw [Signed.encode_div_two, Signed.encode_mod_two]
  by_cases h0 : c.natAbs * x.natAbs = 0
  · simp only [h0, ↓reduceIte]
    refine ⟨validHistory_pure w s _, rfl, ?_, rfl⟩
    have hcx0 : c * x = 0 := Int.natAbs_eq_zero.mp (by rw [hnatAbs]; exact h0)
    simp [StateTransitionSpec.clientResult_pure, Signed.encode, hcx0]
  · have hc0 : c ≠ 0 := fun h ↦ by simp [h] at h0
    have hx0 : x ≠ 0 := fun h ↦ by simp [h] at h0
    simp only [h0, ↓reduceIte]
    by_cases hc : c < 0 <;> by_cases hx : x < 0
    · have hnn : ¬ c * x < 0 :=
        not_lt.mpr (mul_nonneg_of_nonpos_of_nonpos (le_of_lt hc) (le_of_lt hx))
      simp only [hc, hx, ↓reduceIte]
      exact ⟨validHistory_pure w s _, rfl,
        by simp [StateTransitionSpec.clientResult_pure, Signed.encode, hnatAbs, hnn], rfl⟩
    · have hng : c * x < 0 := mul_neg_of_neg_of_pos hc (lt_of_le_of_ne (not_lt.mp hx) hx0.symm)
      simp only [hc, hx, ↓reduceIte, zero_ne_one]
      exact ⟨validHistory_pure w s _, rfl,
        by simp [StateTransitionSpec.clientResult_pure, Signed.encode, hnatAbs, hng], rfl⟩
    · have hng : c * x < 0 := mul_neg_of_pos_of_neg (lt_of_le_of_ne (not_lt.mp hc) hc0.symm) hx
      simp only [hc, hx, ↓reduceIte, one_ne_zero]
      exact ⟨validHistory_pure w s _, rfl,
        by simp [StateTransitionSpec.clientResult_pure, Signed.encode, hnatAbs, hng], rfl⟩
    · have hnn : ¬ c * x < 0 := not_lt.mpr (mul_nonneg (not_lt.mp hc) (not_lt.mp hx))
      simp only [hc, hx, ↓reduceIte]
      exact ⟨validHistory_pure w s _, rfl,
        by simp [StateTransitionSpec.clientResult_pure, Signed.encode, hnatAbs, hnn], rfl⟩

theorem signedScaleProg_realizesBounded :
    RealizesBounded .exact signedScaleProg WordEncoding.encode WordEncoding.encode
      (fun w args _ ↦ Fits w (2 * (args.mag * (args.val / 2)) + 1) ∧ Fits w 2)
      (fun _ _ ↦ 0) := by
  unfold signedScaleProg
  realize
  all_goals first | exact h.1.of_le (by omega) | exact h.2 | omega

/-! ### Identity Permutation Initialization (`initIotaProg`) -/

private def initIotaStep (env : ZeroRangeArgs × ℕ) : Memory.Prog ℕ := do
  Memory.write (env.1.base + env.2) env.2
  pure (env.2 + 1)

/-- Fill `args.base[i] = i` for `0 ≤ i < args.len` in `args.len` memory operations. -/
def initIotaProg (args : ZeroRangeArgs) : Memory.Prog Unit := do
  let _ ← iterate initIotaStep args args.len 0
  pure ()

theorem initIotaProg_spec {w : ℕ} (args : ZeroRangeArgs) {s : Memory.State}
    (hb : args.base + args.len ≤ s.frontier) (hlen_fit : Fits w args.len) :
    let s' := (Memory.spec 0).clientState s (initIotaProg args)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (initIotaProg args)) ∧
    ModifiesRange args.base args.len s s' ∧
    (∀ i < args.len, s'.mem (args.base + i) = i) ∧
    memoryCost (initIotaProg args) s ≤ args.len := by
  have hloop : ∀ k i₀ t, i₀ + k = args.len →
      ModifiesRange args.base args.len s t →
      (∀ j < i₀, t.mem (args.base + j) = j) →
      let t' := (Memory.spec 0).clientState t (iterate initIotaStep args k i₀)
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate initIotaStep args k i₀)) ∧
      ModifiesRange args.base args.len s t' ∧
      (∀ i < args.len, t'.mem (args.base + i) = i) ∧
      memoryCost (iterate initIotaStep args k i₀) t ≤ k := by
    intro k
    induction k with
    | zero =>
      intro i₀ t hik hmod hiota
      exact ⟨validHistory_pure w t _, hmod, fun i hi ↦ hiota i (by omega), by simp [iterate]⟩
    | succ k ih =>
      intro i₀ t hik hmod hiota
      have hw : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (initIotaStep (args, i₀))) := by
        unfold initIotaStep
        exact validHistory_write_bind (by dsimp only; rw [hmod.1]; omega)
          (hlen_fit.of_le (by omega)) (validHistory_pure w _ _)
      let t₁ : Memory.State := ⟨Function.update t.mem (args.base + i₀) i₀, t.frontier⟩
      have hst1 : (Memory.spec 0).clientState t (initIotaStep (args, i₀)) = t₁ := rfl
      have hres1 : (Memory.spec 0).clientResult t (initIotaStep (args, i₀)) = i₀ + 1 := rfl
      have hmod1 : ModifiesRange args.base args.len s t₁ :=
        hmod.trans (ModifiesRange.write (by omega) (by omega))
      have hiota1 : ∀ j < i₀ + 1, t₁.mem (args.base + j) = j := by
        intro j hj
        by_cases heq : j = i₀
        · subst heq; simp [t₁]
        · simp only [t₁, Function.update_of_ne (by omega : args.base + j ≠ args.base + i₀)]
          exact hiota j (by omega)
      obtain ⟨hv2, hm2, hi2, hc2⟩ := ih (i₀ + 1) t₁ (by omega) hmod1 hiota1
      refine ⟨(validHistory_bind w _ _ t).mpr
          ⟨hw, by rw [clientResult_width, clientState_width, hres1, hst1]; exact hv2⟩,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hm2,
        by rw [clientState_iterate_succ, hres1, hst1]; exact hi2, ?_⟩
      rw [show iterate initIotaStep args (k + 1) i₀ =
          (initIotaStep (args, i₀)).bind (iterate initIotaStep args k) from rfl,
        memoryCost_bind, hres1, hst1]
      have hcw : memoryCost (initIotaStep (args, i₀)) t = 1 := by
        unfold initIotaStep; rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
      omega
  obtain ⟨hv, hmod, hiota, hcost⟩ :=
    hloop args.len 0 s (by omega) (ModifiesRange.refl _ _ _) (fun _ h ↦ by omega)
  unfold initIotaProg
  refine ⟨validHistory_bind_step hv (validHistory_pure w _ _),
    by rw [StateTransitionSpec.clientState_bind]; exact hmod,
    by rw [StateTransitionSpec.clientState_bind]; exact hiota,
    by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hcost⟩

theorem initIotaProg_realizesBounded :
    RealizesBounded .exact initIotaProg WordEncoding.encode WordEncoding.encode
      (fun w args _ ↦ Fits w (args.base + args.len) ∧ Fits w 1) (fun _ _ ↦ 0) := by
  unfold initIotaProg
  realize
  obtain ⟨hfit, _⟩ := h
  refine iterationSafe_of_stepInv _ _ w _
    (fun (j : ℕ) (i : ℕ) (_ : Memory.State) ↦ i + j = d.len)
    (fun j i _ hij ↦ ?_) (by omega)
  dsimp only [initIotaStep]
  exact ⟨⟨hfit.of_le (by omega), hfit.of_le (by omega)⟩,
    by rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure]; omega⟩

/-! ### Bottom-Up Iterative Merge Sort (`mergeRunProg`, `mergeSortProg`) -/

/-- Slice list `mem[base + lo .. base + hi)` of length `hi - lo`. -/
@[expose] def memSlice (mem : ℕ → ℕ) (base lo hi : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin (hi - lo) ↦ mem (base + (lo + i.1)))

theorem memSlice_length (mem : ℕ → ℕ) (base lo hi : ℕ) :
    (memSlice mem base lo hi).length = hi - lo := by
  simp [memSlice]

theorem memSlice_empty (mem : ℕ → ℕ) (base a : ℕ) :
    memSlice mem base a a = [] := by
  simp [memSlice]

theorem memSlice_getElem (mem : ℕ → ℕ) (base lo hi k : ℕ) (hk : k < hi - lo) :
    (memSlice mem base lo hi)[k]'(by rw [memSlice_length]; exact hk) = mem (base + (lo + k)) := by
  simp [memSlice]

theorem memSlice_eq_of_agree {m₁ m₂ : ℕ → ℕ} {base lo hi : ℕ}
    (h : ∀ x, lo ≤ x → x < hi → m₁ (base + x) = m₂ (base + x)) :
    memSlice m₁ base lo hi = memSlice m₂ base lo hi := by
  apply List.ext_getElem (by simp [memSlice])
  intro k hk1 _
  rw [memSlice_length] at hk1
  simp only [memSlice, List.getElem_ofFn]
  exact h (lo + k) (by omega) (by omega)

theorem memSlice_cons (mem : ℕ → ℕ) (base lo hi : ℕ) (h : lo < hi) :
    memSlice mem base lo hi = mem (base + lo) :: memSlice mem base (lo + 1) hi := by
  apply List.ext_getElem
  · simp only [memSlice_length, List.length_cons]; omega
  · intro k hk1 _
    rw [memSlice_length] at hk1
    cases k with
    | zero => simp [memSlice]
    | succ k =>
      simp only [memSlice, List.getElem_ofFn, List.getElem_cons_succ]
      congr 1; omega

theorem memSlice_concat (mem : ℕ → ℕ) (base lo hi : ℕ) (h : lo ≤ hi) :
    memSlice mem base lo (hi + 1) = memSlice mem base lo hi ++ [mem (base + hi)] := by
  apply List.ext_getElem
  · simp only [memSlice_length, List.length_append, List.length_singleton]; omega
  · intro k hk1 _
    rw [memSlice_length] at hk1
    by_cases hlt : k < hi - lo
    · rw [List.getElem_append_left (by rw [memSlice_length]; exact hlt)]
      simp [memSlice]
    · have hk_eq : k = hi - lo := by omega
      rw [List.getElem_append_right (by rw [memSlice_length]; omega)]
      simp only [memSlice, List.getElem_ofFn, List.getElem_singleton]
      congr 1; omega

theorem memSlice_append (mem : ℕ → ℕ) (base lo mid hi : ℕ)
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    memSlice mem base lo hi = memSlice mem base lo mid ++ memSlice mem base mid hi := by
  apply List.ext_getElem
  · simp only [memSlice_length, List.length_append]; omega
  · intro k hk1 _
    rw [memSlice_length] at hk1
    by_cases hlt : k < mid - lo
    · rw [List.getElem_append_left (by rw [memSlice_length]; exact hlt)]
      simp [memSlice]
    · rw [List.getElem_append_right (by rw [memSlice_length]; omega)]
      simp only [memSlice, List.getElem_ofFn, List.length_ofFn]
      congr 1; omega


end Papers.arxiv_2112_14980
