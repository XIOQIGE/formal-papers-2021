module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11607.OneDimRCA
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Section 5.3: Strobed Synchronization (Lemmas 17 & 18)

This module formalizes **Lemma 17 (`lem:strobe-automaton`)** and **Lemma 18 (`lem:strobe`)** of
David Eppstein, *The Complexity of Iterated Reversible Computation* (`arXiv:2112.11607`):

* `strobeRCA` / `strobePattern` / `lem_strobe_automaton` (**Lemma 17**): 6-track reversible strobe
  cellular automaton (radius 2) whose spatially repeating period-`k` pattern `strobePattern k t`
  flashes (`isTopLit = true`) on every cell at step `n` iff `n % t = 0`, for all `k ≥ 1` and
  `1 < t ≤ 3 * k`.
* `computableInPolyTime_strobePattern`: constructs `strobePattern k t` in polynomial time in unary
  `(k, t)` using the computable partial-table firing-squad stepper `fsStepList`.
* `strobePCA` / `lem_strobe_pca` (**Lemma 18**, partitioning form): unconditionally reversible 1D
  RCA combining any two partitioning automata `mkPCA F₁` and `mkPCA F₂` on a strobe schedule.
* `strobeRuleFwd` / `strobeRuleInv` / `lem_strobe` (**Lemma 18**, general RCA form): Eppstein's
  strobed combination of arbitrary `OneDimRCA S` rules `R₁` and `R₂` (exact mutual inverses on all
  strobe-uniform configurations, simulating `R₁` every `t`th step and `R₂` otherwise), together with
  a compiling non-uniformity witness `strobeRuleFwd_not_injective_nonuniform`.
-/

public section

namespace Papers.arxiv_2112_11607

open Turing.MultiTapeTM

/-! ### Part 1: The 6-Track Reversible Strobe Automaton (`lem:strobe-automaton`) -/

/-- Non-quiescent 3-track firing squad state. -/
abbrev FSStateNQ := Sig5 × CellNQ × Sig5

/-- 6-track strobe cell: top 3 tracks (forward firing squad) and bottom 3 tracks (reverse). -/
abbrev StrobeCell := FSStateNQ × FSStateNQ

/-- Default inactive strobe cell. -/
@[expose] def strobeDefault : StrobeCell :=
  ((.dot, .S, .dot), (.dot, .S, .dot))

/-- A strobe cell is top-lit (firing) iff its top center is firing and bottom center is active. -/
@[expose] def StrobeCell.isTopLit (s : StrobeCell) : Bool :=
  s.1.2.1.isFiring && !s.2.2.1.isFiring

/-- A strobe cell is bottom-lit iff its top center is active and bottom center is firing. -/
@[expose] def StrobeCell.isBotLit (s : StrobeCell) : Bool :=
  !s.1.2.1.isFiring && s.2.2.1.isFiring

/-- Partial cellwise bijection of the 6-track strobe automaton: swaps top/bottom on top-lit cells,
and applies `(fsPermNQ, fsPermNQ.symm)` whenever neither input is top-lit nor output bottom-lit. -/
@[expose] noncomputable def strobePartialFwd (x : StrobeCell) : Option StrobeCell :=
  if x.isTopLit then
    some (x.2, x.1)
  else
    let y : StrobeCell := (fsPermNQ x.1, fsPermNQ.symm x.2)
    if y.isBotLit then none else some y

/-- Exact partial inverse of `strobePartialFwd`. -/
@[expose] noncomputable def strobePartialInv (y : StrobeCell) : Option StrobeCell :=
  if y.isBotLit then
    some (y.2, y.1)
  else
    let x : StrobeCell := (fsPermNQ.symm y.1, fsPermNQ y.2)
    if x.isTopLit then none else some x

private theorem isBotLit_swap (x : StrobeCell) :
    StrobeCell.isBotLit (x.2, x.1) = x.isTopLit := by
  unfold StrobeCell.isBotLit StrobeCell.isTopLit
  cases x.1.2.1.isFiring <;> cases x.2.2.1.isFiring <;> rfl

private theorem isTopLit_swap (y : StrobeCell) :
    StrobeCell.isTopLit (y.2, y.1) = y.isBotLit := by
  unfold StrobeCell.isBotLit StrobeCell.isTopLit
  cases y.1.2.1.isFiring <;> cases y.2.2.1.isFiring <;> rfl

private theorem strobePartial_iff_inv (x y : StrobeCell) :
    strobePartialFwd x = some y ↔ strobePartialInv y = some x := by
  constructor
  · intro h
    unfold strobePartialFwd at h
    by_cases htl : x.isTopLit = true
    · simp only [htl, ↓reduceIte, Option.some.injEq] at h
      subst h
      unfold strobePartialInv
      rw [isBotLit_swap, htl]
      simp
    · have htlf : x.isTopLit = false := Bool.eq_false_iff.mpr htl
      simp only [htlf, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h with hbl
      simp only [Option.some.injEq] at h
      subst h
      unfold strobePartialInv
      simp only [hbl, ↓reduceIte, Equiv.symm_apply_apply, Equiv.apply_symm_apply, htlf,
        Bool.false_eq_true]
  · intro h
    unfold strobePartialInv at h
    by_cases hbl : y.isBotLit = true
    · simp only [hbl, ↓reduceIte, Option.some.injEq] at h
      subst h
      unfold strobePartialFwd
      rw [isTopLit_swap, hbl]
      simp
    · have hblf : y.isBotLit = false := Bool.eq_false_iff.mpr hbl
      simp only [hblf, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h with htl
      simp only [Option.some.injEq] at h
      subst h
      unfold strobePartialFwd
      simp only [htl, ↓reduceIte, Equiv.apply_symm_apply, Equiv.symm_apply_apply, hblf,
        Bool.false_eq_true]

/-- Total cellwise bijection `G` of the 6-track strobe automaton. -/
noncomputable def strobeG : Equiv.Perm StrobeCell :=
  extendPartialPerm strobePartialFwd strobePartialInv strobePartial_iff_inv

theorem strobeG_of_topLit {x : StrobeCell} (h : x.isTopLit = true) :
    strobeG x = (x.2, x.1) := by
  apply extendPartialPerm_of_some strobePartial_iff_inv
  unfold strobePartialFwd; simp [h]

theorem strobeG_of_normal {x : StrobeCell} (htl : x.isTopLit = false)
    (hbl : StrobeCell.isBotLit (fsPermNQ x.1, fsPermNQ.symm x.2) = false) :
    strobeG x = (fsPermNQ x.1, fsPermNQ.symm x.2) := by
  apply extendPartialPerm_of_some strobePartial_iff_inv
  unfold strobePartialFwd; simp [htl, hbl]

/-- Top-track partitioning neighbor exchange. -/
@[expose] def strobeTopSwap (c : ℤ → StrobeCell) : ℤ → StrobeCell :=
  fun i => (pcaSwap (fun j => (c j).1) i, (c i).2)

/-- Bottom-track partitioning neighbor exchange. -/
@[expose] def strobeBotSwap (c : ℤ → StrobeCell) : ℤ → StrobeCell :=
  fun i => ((c i).1, pcaSwap (fun j => (c j).2) i)

theorem strobeTopSwap_involutive (c : ℤ → StrobeCell) :
    strobeTopSwap (strobeTopSwap c) = c := by
  funext i; unfold strobeTopSwap; simp only [pcaSwap_def]
  rw [show i - 1 + 1 = i by omega, show i + 1 - 1 = i by omega]

theorem strobeBotSwap_involutive (c : ℤ → StrobeCell) :
    strobeBotSwap (strobeBotSwap c) = c := by
  funext i; unfold strobeBotSwap; simp only [pcaSwap_def]
  rw [show i - 1 + 1 = i by omega, show i + 1 - 1 = i by omega]

/-- Forward local transition rule (radius 2) of the 6-track strobe automaton:
`botSwap ∘ map strobeG ∘ topSwap`. -/
@[expose] noncomputable def strobeLoc (nb : Fin 5 → StrobeCell) : StrobeCell :=
  let g0 := strobeG (((nb 0).1.2.2, (nb 1).1.2.1, (nb 2).1.1), (nb 1).2)
  let g1 := strobeG (((nb 1).1.2.2, (nb 2).1.2.1, (nb 3).1.1), (nb 2).2)
  let g2 := strobeG (((nb 2).1.2.2, (nb 3).1.2.1, (nb 4).1.1), (nb 3).2)
  (g1.1, (g0.2.2.2, g1.2.2.1, g2.2.1))

/-- Inverse local transition rule (radius 2) of the 6-track strobe automaton:
`topSwap ∘ map strobeG.symm ∘ botSwap`. -/
@[expose] noncomputable def strobeInvLoc (nb : Fin 5 → StrobeCell) : StrobeCell :=
  let g0 := strobeG.symm ((nb 1).1, ((nb 0).2.2.2, (nb 1).2.2.1, (nb 2).2.1))
  let g1 := strobeG.symm ((nb 2).1, ((nb 1).2.2.2, (nb 2).2.2.1, (nb 3).2.1))
  let g2 := strobeG.symm ((nb 3).1, ((nb 2).2.2.2, (nb 3).2.2.1, (nb 4).2.1))
  ((g0.1.2.2, g1.1.2.1, g2.1.1), g1.2)

private theorem strobeLoc_eq (c : ℤ → StrobeCell) (i : ℤ) :
    strobeLoc (fun j => c (i + j.val - 2)) =
      strobeBotSwap (fun k => strobeG (strobeTopSwap c k)) i := by
  unfold strobeLoc strobeBotSwap strobeTopSwap; simp only [pcaSwap_def]
  have h0 : i + ((0 : Fin 5).val : ℤ) - 2 = i - 2 := by
    change i + (0 : ℕ) - 2 = i - 2; omega
  have h1 : i + ((1 : Fin 5).val : ℤ) - 2 = i - 1 := by
    change i + (1 : ℕ) - 2 = i - 1; omega
  have h2 : i + ((2 : Fin 5).val : ℤ) - 2 = i := by
    change i + (2 : ℕ) - 2 = i; omega
  have h3 : i + ((3 : Fin 5).val : ℤ) - 2 = i + 1 := by
    change i + (3 : ℕ) - 2 = i + 1; omega
  have h4 : i + ((4 : Fin 5).val : ℤ) - 2 = i + 2 := by
    change i + (4 : ℕ) - 2 = i + 2; omega
  have ha : i - 1 - 1 = i - 2 := by omega
  have hb : i - 1 + 1 = i := by omega
  have hc : i + 1 - 1 = i := by omega
  have hd : i + 1 + 1 = i + 2 := by omega
  simp only [Fin.isValue, h0, h1, h2, h3, h4, ha, hb, hc, hd]

private theorem strobeInvLoc_eq (c : ℤ → StrobeCell) (i : ℤ) :
    strobeInvLoc (fun j => c (i + j.val - 2)) =
      strobeTopSwap (fun k => strobeG.symm (strobeBotSwap c k)) i := by
  unfold strobeInvLoc strobeTopSwap strobeBotSwap; simp only [pcaSwap_def]
  have h0 : i + ((0 : Fin 5).val : ℤ) - 2 = i - 2 := by
    change i + (0 : ℕ) - 2 = i - 2; omega
  have h1 : i + ((1 : Fin 5).val : ℤ) - 2 = i - 1 := by
    change i + (1 : ℕ) - 2 = i - 1; omega
  have h2 : i + ((2 : Fin 5).val : ℤ) - 2 = i := by
    change i + (2 : ℕ) - 2 = i; omega
  have h3 : i + ((3 : Fin 5).val : ℤ) - 2 = i + 1 := by
    change i + (3 : ℕ) - 2 = i + 1; omega
  have h4 : i + ((4 : Fin 5).val : ℤ) - 2 = i + 2 := by
    change i + (4 : ℕ) - 2 = i + 2; omega
  have ha : i - 1 - 1 = i - 2 := by omega
  have hb : i - 1 + 1 = i := by omega
  have hc : i + 1 - 1 = i := by omega
  have hd : i + 1 + 1 = i + 2 := by omega
  simp only [Fin.isValue, h0, h1, h2, h3, h4, ha, hb, hc, hd]

/-- The 6-track reversible strobe cellular automaton of Lemma 17 (radius 2). -/
noncomputable def strobeRCA : OneDimRCA StrobeCell where
  radius := 2
  loc := strobeLoc
  invLoc := strobeInvLoc
  left_inv c i := by
    simp only [Nat.cast_ofNat]
    have h1 : (fun j : Fin 5 =>
        strobeLoc (fun k : Fin 5 => c (i + j.val - 2 + k.val - 2))) =
        (fun j : Fin 5 => strobeBotSwap (fun m => strobeG (strobeTopSwap c m)) (i + j.val - 2)) :=
      funext fun j => strobeLoc_eq c (i + j.val - 2)
    rw [h1, strobeInvLoc_eq, strobeBotSwap_involutive]
    have h2 : (fun k => strobeG.symm (strobeG (strobeTopSwap c k))) = strobeTopSwap c :=
      funext fun k => strobeG.symm_apply_apply _
    rw [h2, strobeTopSwap_involutive]
  right_inv c i := by
    simp only [Nat.cast_ofNat]
    have h1 : (fun j : Fin 5 =>
        strobeInvLoc (fun k : Fin 5 => c (i + j.val - 2 + k.val - 2))) =
        (fun j : Fin 5 =>
          strobeTopSwap (fun m => strobeG.symm (strobeBotSwap c m)) (i + j.val - 2)) :=
      funext fun j => strobeInvLoc_eq c (i + j.val - 2)
    rw [h1, strobeLoc_eq, strobeTopSwap_involutive]
    have h2 : (fun k => strobeG (strobeG.symm (strobeBotSwap c k))) = strobeBotSwap c :=
      funext fun k => strobeG.apply_symm_apply _
    rw [h2, strobeBotSwap_involutive]

theorem strobeRCA_step (c : ℤ → StrobeCell) :
    strobeRCA.step c = strobeBotSwap (fun k => strobeG (strobeTopSwap c k)) :=
  funext fun i => strobeLoc_eq c i

theorem strobeRCA_invStep (c : ℤ → StrobeCell) :
    strobeRCA.invStep c = strobeTopSwap (fun k => strobeG.symm (strobeBotSwap c k)) :=
  funext fun i => strobeInvLoc_eq c i

/-- Computable length-`k` periodic strobe pattern with strobe period `t` (`1 < t ≤ 3 * k`). -/
@[expose] def strobePattern (k t : ℕ) : List StrobeCell :=
  List.zip (fsStepList^[3 * k] (fsPatternNQ k)) (fsStepList^[3 * k - (t - 1)] (fsPatternNQ k))

theorem length_fsStepList_iter (L : List FSStateNQ) (n : ℕ) :
    (fsStepList^[n] L).length = L.length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', length_fsStepList, ih]

theorem length_strobePattern (k t : ℕ) : (strobePattern k t).length = k := by
  unfold strobePattern
  rw [List.length_zip, length_fsStepList_iter, length_fsStepList_iter, length_fsPatternNQ, min_self]

private theorem fsRCANQ_step_eq (c : ℤ → FSStateNQ) (j : ℤ) :
    fsRCANQ.step c j = fsPermNQ (pcaSwap c j) := by
  have h := segRun_eq_fsRCANQ j j c 1 j (le_refl _) (le_refl _)
  simpa only [Function.iterate_one, Function.iterate_zero_apply, segRun_zero, segRun_succ,
    segStep_def, le_refl,
    and_self, ↓reduceIte, pcaSwap_def] using h

private theorem fsRCANQ_invStep_eq (c : ℤ → FSStateNQ) (j : ℤ) :
    fsRCANQ.invStep c j = pcaSwap (fun m => fsPermNQ.symm (c m)) j := by
  have h : fsRCANQ.step (fun m => pcaSwap (fun p => fsPermNQ.symm (c p)) m) = c := by
    funext m
    rw [fsRCANQ_step_eq]
    have hpca : pcaSwap (fun m => pcaSwap (fun p => fsPermNQ.symm (c p)) m) m =
        fsPermNQ.symm (c m) := by
      simp only [pcaSwap_def]
      rw [show m - 1 + 1 = m by omega, show m + 1 - 1 = m by omega]
    rw [hpca, Equiv.apply_symm_apply]
  have h2 := congrFun (congrArg fsRCANQ.invStep h) j
  rw [fsRCANQ.invStep_step] at h2
  exact h2.symm

/-- Exact trajectory of `strobeRCA` on `repeatPat (strobePattern k t) strobeDefault` for one full
strobe cycle `0 ≤ r ≤ t`. -/
theorem strobeRCA_cycle {k t : ℕ} (hk : 1 ≤ k) (ht1 : 1 < t) (ht2 : t ≤ 3 * k) :
    let c₀ := repeatPat (fsPatternNQ k) (.dot, .S, .dot)
    let s₀ := repeatPat (strobePattern k t) strobeDefault
    (∀ r ≤ t, ∀ i : ℤ,
      strobeRCA.step^[r] s₀ i =
        if r = 0 then (fsRCANQ.step^[3 * k] c₀ i, fsRCANQ.step^[3 * k - (t - 1)] c₀ i)
        else (fsRCANQ.step^[3 * k - t + r] c₀ i, fsRCANQ.step^[3 * k + 1 - r] c₀ i)) ∧
    strobeRCA.step^[t] s₀ = s₀ := by
  intro c₀ s₀
  have hper := fsPeriodic_spec hk
  have hrep : ∀ n : ℕ, SpatiallyRepeating k (fsRCANQ.step^[n] c₀) := fun n => by
    have h0 : SpatiallyRepeating k c₀ := by
      simpa [length_fsPatternNQ] using repeatPat_spatiallyRepeating (fsPatternNQ k) (.dot, .S, .dot)
    exact fsRCANQ.iterate_spatiallyRepeating h0 n
  have hrep_mod : ∀ n : ℕ, ∀ i : ℤ, fsRCANQ.step^[n] c₀ i = fsRCANQ.step^[n] c₀ (i % k) := by
    intro n i
    have hdiv : i = i % (k : ℤ) + (i / (k : ℤ)) * (k : ℤ) := by
      linarith [Int.emod_add_mul_ediv i k]
    conv_lhs => rw [hdiv]
    generalize i / (k : ℤ) = m
    induction m using Int.induction_on with
    | zero => simp
    | succ q ih =>
      rw [show i % (k : ℤ) + ((q : ℤ) + 1) * (k : ℤ) =
          (i % (k : ℤ) + (q : ℤ) * (k : ℤ)) + k by ring, hrep n, ih]
    | pred q ih =>
      have h1 := hrep n (i % (k : ℤ) + (-(q : ℤ) - 1) * (k : ℤ))
      rw [show i % (k : ℤ) + (-(q : ℤ) - 1) * (k : ℤ) + (k : ℤ) =
          i % (k : ℤ) + (-(q : ℤ)) * (k : ℤ) by ring] at h1
      rw [← h1, ih]
  have hs0 : ∀ i : ℤ, s₀ i = (fsRCANQ.step^[3 * k] c₀ i, fsRCANQ.step^[3 * k - (t - 1)] c₀ i) := by
    intro i
    have hlen : (strobePattern k t).length = k := length_strobePattern k t
    set j : ℕ := (i % (k : ℤ)).toNat
    have hj : j < k := by
      have h1 := Int.emod_nonneg i (by omega : (k : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos i (by omega : (0 : ℤ) < k)
      omega
    have hj_eq : (j : ℤ) = i % (k : ℤ) := by
      have h1 := Int.emod_nonneg i (by omega : (k : ℤ) ≠ 0); omega
    have hs1 := fsStepList_eq_fsRCANQ hk (3 * k) (le_refl _)
    have hs2 := fsStepList_eq_fsRCANQ hk (3 * k - (t - 1)) (by omega)
    have hlt1 : j < (fsStepList^[3 * k] (fsPatternNQ k)).length := by rw [hs1.1]; exact hj
    have hlt2 : j < (fsStepList^[3 * k - (t - 1)] (fsPatternNQ k)).length := by
      rw [hs2.1]; exact hj
    simp only [s₀, repeatPat_def, hlen, show k ≠ 0 by omega, ↓reduceIte]
    change (strobePattern k t).getD j strobeDefault = _
    unfold strobePattern
    have hlt_p : j < ((fsStepList^[3 * k] (fsPatternNQ k)).zip
        (fsStepList^[3 * k - (t - 1)] (fsPatternNQ k))).length := by
      rw [List.length_zip, hs1.1, hs2.1, min_self]; exact hj
    rw [List.getD, List.getElem?_eq_getElem hlt_p, Option.getD_some, List.getElem_zip]
    have e1 := hs1.2 j hj
    have e2 := hs2.2 j hj
    rw [List.getD, List.getElem?_eq_getElem hlt1, Option.getD_some] at e1
    rw [List.getD, List.getElem?_eq_getElem hlt2, Option.getD_some] at e2
    rw [e1, e2, hj_eq, ← hrep_mod (3 * k) i, ← hrep_mod (3 * k - (t - 1)) i]
  have hpca_fire : pcaSwap (fsRCANQ.step^[3 * k] c₀) = fsRCANQ.step^[3 * k] c₀ := by
    funext i; simp only [pcaSwap_def]
    have h1 := hper.2 (i - 1); have h2 := hper.2 i; have h3 := hper.2 (i + 1)
    refine Prod.ext (by rw [h1.2.2, h2.1]) (Prod.ext rfl (by rw [h3.1, h2.2.2]))
  have hmain : ∀ r ≤ t, ∀ i : ℤ,
      strobeRCA.step^[r] s₀ i =
        if r = 0 then (fsRCANQ.step^[3 * k] c₀ i, fsRCANQ.step^[3 * k - (t - 1)] c₀ i)
        else (fsRCANQ.step^[3 * k - t + r] c₀ i, fsRCANQ.step^[3 * k + 1 - r] c₀ i) := by
    intro r hr
    induction r with
    | zero => intro i; simp [hs0 i]
    | succ r ih =>
      have hprev := ih (by omega)
      by_cases hr0 : r = 0
      · subst hr0
        intro i
        rw [Function.iterate_one, strobeRCA_step]
        have hts : strobeTopSwap s₀ = s₀ := by
          funext j; unfold strobeTopSwap
          have htop : (fun m => (s₀ m).1) = fsRCANQ.step^[3 * k] c₀ := funext fun m => by
            rw [hs0 m]
          rw [htop, hpca_fire, hs0 j]
        have hg : (fun j => strobeG (strobeTopSwap s₀ j)) =
            fun j => (fsRCANQ.step^[3 * k - (t - 1)] c₀ j, fsRCANQ.step^[3 * k] c₀ j) := by
          funext j; rw [hts, hs0 j]
          apply strobeG_of_topLit
          unfold StrobeCell.isTopLit
          rw [(hper.2 j).2.1, (hper.1 (3 * k - (t - 1)) (by omega) j).1]; rfl
        rw [hg]
        unfold strobeBotSwap
        have hbot : (fun m => (fsRCANQ.step^[3 * k - (t - 1)] c₀ m,
            fsRCANQ.step^[3 * k] c₀ m).2) = fsRCANQ.step^[3 * k] c₀ := rfl
        rw [hbot, hpca_fire]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        exact Prod.ext (congrArg (fun m => fsRCANQ.step^[m] c₀ i) (by omega))
          (congrArg (fun m => fsRCANQ.step^[m] c₀ i) (by omega))
      · have hr_pos : 1 ≤ r := by omega
        intro i
        rw [Function.iterate_succ_apply', strobeRCA_step]
        have hcfg : strobeRCA.step^[r] s₀ =
            fun j => (fsRCANQ.step^[3 * k - t + r] c₀ j, fsRCANQ.step^[3 * k + 1 - r] c₀ j) :=
          funext fun j => by rw [hprev j]; simp [hr0]
        rw [hcfg]
        have hg : (fun j => strobeG (strobeTopSwap
            (fun m => (fsRCANQ.step^[3 * k - t + r] c₀ m, fsRCANQ.step^[3 * k + 1 - r] c₀ m)) j)) =
            fun j => (fsRCANQ.step^[3 * k - t + r + 1] c₀ j,
                      fsPermNQ.symm (fsRCANQ.step^[3 * k + 1 - r] c₀ j)) := by
          funext j
          unfold strobeTopSwap
          have htop_step : fsPermNQ (pcaSwap (fsRCANQ.step^[3 * k - t + r] c₀) j) =
              fsRCANQ.step^[3 * k - t + r + 1] c₀ j := by
            rw [Function.iterate_succ_apply', fsRCANQ_step_eq]
          have hbot_inv : (fsPermNQ.symm (fsRCANQ.step^[3 * k + 1 - r] c₀ j)).2.1 =
              (fsRCANQ.step^[3 * k - r] c₀ j).2.1 := by
            have hinv : fsRCANQ.invStep (fsRCANQ.step^[3 * k + 1 - r] c₀) j =
                fsRCANQ.step^[3 * k - r] c₀ j := by
              rw [show 3 * k + 1 - r = (3 * k - r) + 1 by omega, Function.iterate_succ_apply',
                  fsRCANQ.invStep_step]
            rw [← hinv, fsRCANQ_invStep_eq]; rfl
          have htl : StrobeCell.isTopLit
              (pcaSwap (fsRCANQ.step^[3 * k - t + r] c₀) j,
               fsRCANQ.step^[3 * k + 1 - r] c₀ j) = false := by
            unfold StrobeCell.isTopLit; simp only [pcaSwap_def]
            rw [(hper.1 (3 * k - t + r) (by omega) j).1]; rfl
          have hbl : StrobeCell.isBotLit
              (fsPermNQ (pcaSwap (fsRCANQ.step^[3 * k - t + r] c₀) j),
               fsPermNQ.symm (fsRCANQ.step^[3 * k + 1 - r] c₀ j)) = false := by
            unfold StrobeCell.isBotLit
            rw [hbot_inv, (hper.1 (3 * k - r) (by omega) j).1]; simp
          rw [strobeG_of_normal htl hbl, htop_step]
        rw [hg]
        unfold strobeBotSwap
        have hbot_step : pcaSwap (fun m => fsPermNQ.symm (fsRCANQ.step^[3 * k + 1 - r] c₀ m)) i =
            fsRCANQ.step^[3 * k - r] c₀ i := by
          have hinv : fsRCANQ.invStep (fsRCANQ.step^[3 * k + 1 - r] c₀) i =
              fsRCANQ.step^[3 * k - r] c₀ i := by
            rw [show 3 * k + 1 - r = (3 * k - r) + 1 by omega, Function.iterate_succ_apply',
                fsRCANQ.invStep_step]
          rw [← hinv, fsRCANQ_invStep_eq]
        rw [hbot_step]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rw [show 3 * k - t + (r + 1) = 3 * k - t + r + 1 by omega,
            show 3 * k + 1 - (r + 1) = 3 * k - r by omega]
  refine ⟨hmain, funext fun i => ?_⟩
  rw [hmain t (le_refl _) i, hs0 i]
  simp only [show t ≠ 0 by omega, ↓reduceIte]
  rw [show 3 * k - t + t = 3 * k by omega,
      show 3 * k + 1 - t = 3 * k - (t - 1) by omega]

/-- **Lemma 17 (`lem:strobe-automaton`)**: The 6-track reversible cellular automaton `strobeRCA`
has states partitioned into firing (`isTopLit = true`) and active (`isTopLit = false`) such that
for every `k ≥ 1` and `1 < t ≤ 3 * k`, the repeating length-`k` pattern `strobePattern k t`
has every cell firing at step `n` iff `n % t = 0`, and repeats temporally with period `t`. -/
theorem lem_strobe_automaton {k t : ℕ} (hk : 1 ≤ k) (ht1 : 1 < t) (ht2 : t ≤ 3 * k) :
    let s₀ := repeatPat (strobePattern k t) strobeDefault
    (strobePattern k t).length = k ∧
    (∀ n : ℕ, strobeRCA.step^[n + t] s₀ = strobeRCA.step^[n] s₀) ∧
    (∀ n : ℕ, ∀ i : ℤ, (strobeRCA.step^[n] s₀ i).isTopLit = decide (n % t = 0)) := by
  intro s₀
  have hcyc := strobeRCA_cycle hk ht1 ht2
  have hper := fsPeriodic_spec hk
  have hmod_step : ∀ n : ℕ, strobeRCA.step^[n] s₀ = strobeRCA.step^[n % t] s₀ := by
    intro n
    have hdiv : n = n % t + t * (n / t) := (Nat.mod_add_div n t).symm
    conv_lhs => rw [hdiv]
    generalize n / t = q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show n % t + t * (q + 1) = (n % t + t * q) + t by ring,
          Function.iterate_add_apply, hcyc.2, ih]
  refine ⟨length_strobePattern k t, fun n => ?_, fun n i => ?_⟩
  · rw [Function.iterate_add_apply, hcyc.2]
  · rw [hmod_step n]
    have hlt : n % t < t := Nat.mod_lt n (by omega)
    rw [hcyc.1 (n % t) (le_of_lt hlt) i]
    by_cases h0 : n % t = 0
    · simp only [h0, ↓reduceIte, decide_true]
      unfold StrobeCell.isTopLit
      rw [(hper.2 i).2.1, (hper.1 (3 * k - (t - 1)) (by omega) i).1]; rfl
    · simp only [h0, ↓reduceIte, decide_false]
      unfold StrobeCell.isTopLit
      rw [(hper.1 (3 * k - t + n % t) (by omega) i).1]; rfl

/-! ### Part 2: Polynomial-Time Constructibility of `strobePattern k t` -/

private theorem length_encList_encFinite_le {α : Type} [Finite α] (L : List α) :
    (encList (encFinite α) L).length ≤ (2 * Nat.card α + 2) * L.length + 2 := by
  have h := length_encList_le (encFinite α) L (b := Nat.card α)
    (fun a _ => le_of_lt (length_encFinite_lt a))
  nlinarith

/-- Single computable firing-squad periodic step `fsStepList` is polynomial-time computable. -/
theorem computableInPolyTime_fsStepList :
    ComputableInPolyTime fsStepList
      (encList (encFinite FSStateNQ)) (encList (encFinite FSStateNQ)) := by
  let encS := encFinite FSStateNQ
  let encL := encList encS
  have hlen : ComputableInPolyTime (fun L : List FSStateNQ => L.length) encL encUnary :=
    ComputableInPolyTime.length_list encS
  have his0 : ComputableInPolyTime (fun L : List FSStateNQ => decide (L.length = 0)) encL encBool :=
    ComputableInPolyTime.decide_eq' hlen (ComputableInPolyTime.const 0)
  have hrng : ComputableInPolyTime (fun L : List FSStateNQ => List.range L.length)
      encL (encList encUnary) :=
    ComputableInPolyTime.range.comp hlen
  let encQ := encPair encL encUnary
  have hL : ComputableInPolyTime (fun q : List FSStateNQ × ℕ => q.1) encQ encL :=
    ComputableInPolyTime.fst encL encUnary
  have hj : ComputableInPolyTime (fun q : List FSStateNQ × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd encL encUnary
  have hk : ComputableInPolyTime (fun q : List FSStateNQ × ℕ => q.1.length) encQ encUnary :=
    hlen.comp hL
  have hprevIdx : ComputableInPolyTime (fun q : List FSStateNQ × ℕ => (q.2 +
    q.1.length - 1) % q.1.length)
      encQ encUnary :=
    ComputableInPolyTime.unary_mod.comp
      ((ComputableInPolyTime.unary_sub.comp
        ((ComputableInPolyTime.unary_add.comp (hj.prod hk)).prod
          (ComputableInPolyTime.const 1))).prod hk)
  have hnextIdx : ComputableInPolyTime (fun q : List FSStateNQ × ℕ => (q.2 + 1) % q.1.length)
      encQ encUnary :=
    ComputableInPolyTime.unary_mod.comp
      ((ComputableInPolyTime.unary_add.comp (hj.prod (ComputableInPolyTime.const 1))).prod hk)
  have hgetL : ComputableInPolyTime
      (fun q : List FSStateNQ × ℕ => q.1.getD ((q.2 +
        q.1.length - 1) % q.1.length) (.dot, .S, .dot))
      encQ encS :=
    ComputableInPolyTime.listGetDWithInput hL hprevIdx (.dot, .S, .dot)
  have hgetC : ComputableInPolyTime
      (fun q : List FSStateNQ × ℕ => q.1.getD q.2 (.dot, .S, .dot)) encQ encS :=
    ComputableInPolyTime.listGetDWithInput hL hj (.dot, .S, .dot)
  have hgetR : ComputableInPolyTime
      (fun q : List FSStateNQ × ℕ => q.1.getD ((q.2 + 1) % q.1.length) (.dot, .S, .dot))
      encQ encS :=
    ComputableInPolyTime.listGetDWithInput hL hnextIdx (.dot, .S, .dot)
  let comb (t : FSStateNQ × FSStateNQ × FSStateNQ) : FSStateNQ :=
    let inp := (t.1.2.2, t.2.1.2.1, t.2.2.1)
    (fsPartialNQ inp).getD inp
  have hcomb : ComputableInPolyTime comb (encPair encS (encPair encS encS)) encS :=
    ComputableInPolyTime.of_finite comb
  have hbody : ComputableInPolyTime
      (fun q : List FSStateNQ × ℕ =>
        let l := (q.1.getD ((q.2 + q.1.length - 1) % q.1.length) (.dot, .S, .dot)).2.2
        let c := (q.1.getD q.2 (.dot, .S, .dot)).2.1
        let r := (q.1.getD ((q.2 + 1) % q.1.length) (.dot, .S, .dot)).1
        (fsPartialNQ (l, c, r)).getD (l, c, r))
      encQ encS :=
    (hcomb.comp (hgetL.prod (hgetC.prod hgetR))).of_enc_eq fun _ => by
      simp only [Function.comp_apply, comb]
  have hmap : ComputableInPolyTime
      (fun L : List FSStateNQ =>
        (List.range L.length).map fun j =>
          let l := (L.getD ((j + L.length - 1) % L.length) (.dot, .S, .dot)).2.2
          let c := (L.getD j (.dot, .S, .dot)).2.1
          let r := (L.getD ((j + 1) % L.length) (.dot, .S, .dot)).1
          (fsPartialNQ (l, c, r)).getD (l, c, r))
      encL encL :=
    ComputableInPolyTime.mapWithInput hrng hbody
  exact (ComputableInPolyTime.ite his0 (ComputableInPolyTime.const []) hmap).of_enc_eq fun L =>
    congrArg encL (by
      simp only [fsStepList_def]
      by_cases h : L.length = 0 <;> simp [h])

/-- `strobePattern k t` is computable in polynomial time in unary `(k, t)`. -/
theorem computableInPolyTime_strobePattern :
    ComputableInPolyTime (fun p : ℕ × ℕ => strobePattern p.1 p.2)
      (encPair encUnary encUnary) (encList (encFinite StrobeCell)) := by
  let encP := encPair encUnary encUnary
  let encS := encFinite FSStateNQ
  let encL := encList encS
  have hk : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encP encUnary :=
    ComputableInPolyTime.fst encUnary encUnary
  have ht : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encP encUnary :=
    ComputableInPolyTime.snd encUnary encUnary
  have h3k : ComputableInPolyTime (fun p : ℕ × ℕ => 3 * p.1) encP encUnary :=
    ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 3).prod hk)
  have hsub : ComputableInPolyTime (fun p : ℕ × ℕ => 3 * p.1 - (p.2 - 1)) encP encUnary :=
    ComputableInPolyTime.unary_sub.comp
      (h3k.prod (ComputableInPolyTime.unary_sub.comp (ht.prod (ComputableInPolyTime.const 1))))
  have hinit : ComputableInPolyTime (fun p : ℕ × ℕ => fsPatternNQ p.1) encP encL :=
    computableInPolyTime_fsPatternNQ.comp hk
  let C : ℕ := 2 * Nat.card FSStateNQ + 2
  have hbound : PolyBounded (fun p : ℕ × ℕ => (encP p).length) (fun p => C * p.1 + 2) := by
    have hp1 : PolyBounded (fun p : ℕ × ℕ => (encP p).length) (fun p => p.1) := by
      refine PolyBounded.of_forall_le 1 1 fun p => ?_
      simp only [encP, length_encPair, encUnary_apply, List.length_replicate, pow_one, one_mul]
      omega
    exact ((PolyBounded.const C).mul hp1).add (PolyBounded.const 2)
  have hstates : ∀ p : ℕ × ℕ, ∀ i, (encL (fsStepList^[i] (fsPatternNQ p.1))).length ≤
    C * p.1 + 2 := by
    intro p i
    calc (encL (fsStepList^[i] (fsPatternNQ p.1))).length
        ≤ C * (fsStepList^[i] (fsPatternNQ p.1)).length + 2 := length_encList_encFinite_le _
      _ = C * p.1 + 2 := by rw [length_fsStepList_iter, length_fsPatternNQ]
  have htop : ComputableInPolyTime (fun p : ℕ × ℕ => fsStepList^[3 * p.1] (fsPatternNQ p.1))
      encP encL :=
    ComputableInPolyTime.iterate h3k hinit computableInPolyTime_fsStepList hbound
      (fun p i _ => hstates p i)
  have hbot : ComputableInPolyTime
      (fun p : ℕ × ℕ => fsStepList^[3 * p.1 - (p.2 - 1)] (fsPatternNQ p.1)) encP encL :=
    ComputableInPolyTime.iterate hsub hinit computableInPolyTime_fsStepList hbound
      (fun p i _ => hstates p i)
  have hzipPair : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        List.zip (fsStepList^[3 * p.1] (fsPatternNQ p.1))
          (fsStepList^[3 * p.1 - (p.2 - 1)] (fsPatternNQ p.1)))
      encP (encList (encPair encS encS)) :=
    (ComputableInPolyTime.zip encS encS).comp (htop.prod hbot)
  have hconv : ComputableInPolyTime (fun x : StrobeCell => x)
      (encPair encS encS) (encFinite StrobeCell) :=
    ComputableInPolyTime.of_finite id
  exact ((ComputableInPolyTime.map hconv).comp hzipPair).of_enc_eq fun p => by
    simp [strobePattern]

/-! ### Part 3: Strobed Rule Composition (`lem:strobe`) -/

/-- Forward local rule (radius 3) of `strobePCA F₁ F₂`. -/
@[expose] noncomputable def strobePCALoc {S C : Type}
    (F₁ F₂ : Equiv.Perm (S × C × S)) (nb : Fin 7 → (S × C × S) × StrobeCell) :
    (S × C × S) × StrobeCell :=
  let x := ((nb 2).1.2.2, (nb 3).1.2.1, (nb 4).1.1)
  let x' := if (nb 3).2.isTopLit then F₁ x else F₂ x
  let st' := strobeLoc (fun j : Fin 5 => (nb ⟨j.val + 1, by omega⟩).2)
  (x', st')

/-- Inverse local rule (radius 3) of `strobePCA F₁ F₂`. -/
@[expose] noncomputable def strobePCAInvLoc {S C : Type}
    (F₁ F₂ : Equiv.Perm (S × C × S)) (nb : Fin 7 → (S × C × S) × StrobeCell) :
    (S × C × S) × StrobeCell :=
  let stL := strobeInvLoc (fun k : Fin 5 => (nb ⟨k.val, by omega⟩).2)
  let stC := strobeInvLoc (fun k : Fin 5 => (nb ⟨k.val + 1, by omega⟩).2)
  let stR := strobeInvLoc (fun k : Fin 5 => (nb ⟨k.val + 2, by omega⟩).2)
  let uL := if stL.isTopLit then F₁.symm (nb 2).1 else F₂.symm (nb 2).1
  let uC := if stC.isTopLit then F₁.symm (nb 3).1 else F₂.symm (nb 3).1
  let uR := if stR.isTopLit then F₁.symm (nb 4).1 else F₂.symm (nb 4).1
  ((uL.2.2, uC.2.1, uR.1), stC)

private theorem strobePCALoc_eq {S C : Type} (F₁ F₂ : Equiv.Perm (S × C × S))
    (c : ℤ → (S × C × S) × StrobeCell) (i : ℤ) :
    strobePCALoc F₁ F₂ (fun j => c (i + j.val - 3)) =
      (if (c i).2.isTopLit then F₁ (pcaSwap (fun k => (c k).1) i)
        else F₂ (pcaSwap (fun k => (c k).1) i),
       strobeRCA.step (fun k => (c k).2) i) := by
  unfold strobePCALoc strobeRCA; simp only [pcaSwap_def, OneDimRCA.step_def]
  have h2 : i + ((2 : Fin 7).val : ℤ) - 3 = i - 1 := by
    change i + (2 : ℕ) - 3 = i - 1; omega
  have h3 : i + ((3 : Fin 7).val : ℤ) - 3 = i := by
    change i + (3 : ℕ) - 3 = i; omega
  have h4 : i + ((4 : Fin 7).val : ℤ) - 3 = i + 1 := by
    change i + (4 : ℕ) - 3 = i + 1; omega
  simp only [h2, h3, h4]
  congr 1; congr 1; funext j; congr 2; omega

private theorem strobePCAInvLoc_eq {S C : Type} (F₁ F₂ : Equiv.Perm (S × C × S))
    (c : ℤ → (S × C × S) × StrobeCell) (i : ℤ) :
    strobePCAInvLoc F₁ F₂ (fun j => c (i + j.val - 3)) =
      let st0 := strobeRCA.invStep (fun k => (c k).2)
      let u := fun k => if (st0 k).isTopLit then F₁.symm (c k).1 else F₂.symm (c k).1
      (pcaSwap u i, st0 i) := by
  unfold strobePCAInvLoc strobeRCA; simp only [pcaSwap_def, OneDimRCA.invStep_def]
  have h2 : i + ((2 : Fin 7).val : ℤ) - 3 = i - 1 := by
    change i + (2 : ℕ) - 3 = i - 1; omega
  have h3 : i + ((3 : Fin 7).val : ℤ) - 3 = i := by
    change i + (3 : ℕ) - 3 = i; omega
  have h4 : i + ((4 : Fin 7).val : ℤ) - 3 = i + 1 := by
    change i + (4 : ℕ) - 3 = i + 1; omega
  have hL : (fun k : Fin 5 => (c (i + (k.val : ℕ) - 3)).2) =
      fun k : Fin 5 => (c (i - 1 + (k.val : ℕ) - 2)).2 := funext fun k => by congr 2; omega
  have hC : (fun k : Fin 5 => (c (i + ((k.val + 1 : ℕ) : ℤ) - 3)).2) =
      fun k : Fin 5 => (c (i + (k.val : ℕ) - 2)).2 := funext fun k => by congr 2; omega
  have hR : (fun k : Fin 5 => (c (i + ((k.val + 2 : ℕ) : ℤ) - 3)).2) =
      fun k : Fin 5 => (c (i + 1 + (k.val : ℕ) - 2)).2 := funext fun k => by congr 2; omega
  rw [h2, h3, h4, hL, hC, hR]
  simp only [Nat.cast_ofNat]; rfl

/-- Unconditionally reversible 1D cellular automaton combining any two partitioning automata
`mkPCA F₁` and `mkPCA F₂` using the 6-track strobe automaton (radius 3). -/
noncomputable def strobePCA {S C : Type}
    (F₁ F₂ : Equiv.Perm (S × C × S)) : OneDimRCA ((S × C × S) × StrobeCell) where
  radius := 3
  loc := strobePCALoc F₁ F₂
  invLoc := strobePCAInvLoc F₁ F₂
  left_inv c i := by
    simp only [Nat.cast_ofNat]
    let c' : ℤ → (S × C × S) × StrobeCell := fun m =>
      (if (c m).2.isTopLit then F₁ (pcaSwap (fun p => (c p).1) m)
        else F₂ (pcaSwap (fun p => (c p).1) m),
       strobeRCA.step (fun p => (c p).2) m)
    have h1 : (fun j : Fin 7 =>
        strobePCALoc F₁ F₂ (fun k : Fin 7 => c (i + j.val - 3 + k.val - 3))) =
        fun j : Fin 7 => c' (i + j.val - 3) :=
      funext fun j => strobePCALoc_eq F₁ F₂ c (i + j.val - 3)
    rw [h1, strobePCAInvLoc_eq]
    dsimp only [c']
    have hst : strobeRCA.invStep (strobeRCA.step (fun m => (c m).2)) = fun m => (c m).2 :=
      strobeRCA.invStep_step _
    rw [hst]
    have hu : (fun k =>
        if (c k).2.isTopLit
        then F₁.symm (if (c k).2.isTopLit then F₁ (pcaSwap (fun m => (c m).1) k)
          else F₂ (pcaSwap (fun m => (c m).1) k))
        else F₂.symm (if (c k).2.isTopLit then F₁ (pcaSwap (fun m => (c m).1) k)
          else F₂ (pcaSwap (fun m => (c m).1) k))) = pcaSwap (fun m => (c m).1) := by
      funext k
      cases (c k).2.isTopLit <;> simp
    rw [hu]
    have hpca : pcaSwap (pcaSwap (fun m => (c m).1)) i = (c i).1 := by
      simp only [pcaSwap_def]
      rw [show i - 1 + 1 = i by omega, show i + 1 - 1 = i by omega]
    rw [hpca]
  right_inv c i := by
    simp only [Nat.cast_ofNat]
    let st0 := strobeRCA.invStep (fun m => (c m).2)
    let u := fun m => if (st0 m).isTopLit then F₁.symm (c m).1 else F₂.symm (c m).1
    let c' : ℤ → (S × C × S) × StrobeCell := fun m => (pcaSwap u m, st0 m)
    have h1 : (fun j : Fin 7 =>
        strobePCAInvLoc F₁ F₂ (fun k : Fin 7 => c (i + j.val - 3 + k.val - 3))) =
        fun j : Fin 7 => c' (i + j.val - 3) :=
      funext fun j => strobePCAInvLoc_eq F₁ F₂ c (i + j.val - 3)
    rw [h1, strobePCALoc_eq]
    dsimp only [c', st0, u]
    have hst : strobeRCA.step (strobeRCA.invStep (fun m => (c m).2)) = fun m => (c m).2 :=
      strobeRCA.step_invStep _
    rw [hst]
    have hpca : pcaSwap (pcaSwap (fun m =>
        if (strobeRCA.invStep (fun m => (c m).2) m).isTopLit
        then F₁.symm (c m).1 else F₂.symm (c m).1)) i =
        if (strobeRCA.invStep (fun m => (c m).2) i).isTopLit
        then F₁.symm (c i).1 else F₂.symm (c i).1 := by
      simp only [pcaSwap_def]
      rw [show i - 1 + 1 = i by omega, show i + 1 - 1 = i by omega]
    rw [hpca]
    cases (strobeRCA.invStep (fun m => (c m).2) i).isTopLit <;> simp

theorem strobePCA_step {S C : Type} (F₁ F₂ : Equiv.Perm (S × C × S))
    (c : ℤ → (S × C × S) × StrobeCell) (i : ℤ) :
    (strobePCA F₁ F₂).step c i =
      (if (c i).2.isTopLit then F₁ (pcaSwap (fun k => (c k).1) i)
        else F₂ (pcaSwap (fun k => (c k).1) i),
       strobeRCA.step (fun k => (c k).2) i) := by
  change strobePCALoc F₁ F₂ (fun j => c (i + j.val - (3 : ℕ))) = _
  simpa only [Nat.cast_ofNat] using strobePCALoc_eq F₁ F₂ c i

/-- Exact alternating schedule of two global step functions `f₁` (at steps `n % t = 0`) and `f₂`
(at all other steps). -/
@[expose] def strobeSchedule {α : Type} (f₁ f₂ : α → α) (t : ℕ) : ℕ → α → α
  | 0, x => x
  | n + 1, x =>
    let y := strobeSchedule f₁ f₂ t n x
    if n % t = 0 then f₁ y else f₂ y

/-- **Lemma 18 (`lem:strobe`, partitioning form)**: Any two partitioning 1D reversible cellular
automata `mkPCA F₁` and `mkPCA F₂` over `S × C × S` are combined into a single unconditionally
reversible 1D cellular automaton `strobePCA F₁ F₂` (with `O(|S|²|C|)` states) simulating `mkPCA F₁`
on every `t`th step (`n % t = 0`) and `mkPCA F₂` on all other steps, preserving spatial periodicity
of any period `k` with `1 < t ≤ 3 * k`. -/
theorem lem_strobe_pca {S C : Type} (F₁ F₂ : Equiv.Perm (S × C × S))
    {k t : ℕ} (hk : 1 ≤ k) (ht1 : 1 < t) (ht2 : t ≤ 3 * k) (x₀ : ℤ → S × C × S) :
    let s₀ := repeatPat (strobePattern k t) strobeDefault
    let c₀ : ℤ → (S × C × S) × StrobeCell := fun i => (x₀ i, s₀ i)
    (∀ n : ℕ, ∀ i : ℤ,
      ((strobePCA F₁ F₂).step^[n] c₀ i).1 =
        strobeSchedule (mkPCA F₁).step (mkPCA F₂).step t n x₀ i) ∧
    (SpatiallyRepeating k x₀ → ∀ n : ℕ, SpatiallyRepeating k ((strobePCA F₁ F₂).step^[n] c₀)) := by
  intro s₀ c₀
  have hst := lem_strobe_automaton hk ht1 ht2
  have hmain : ∀ n : ℕ,
      (fun i => ((strobePCA F₁ F₂).step^[n] c₀ i).1) =
        strobeSchedule (mkPCA F₁).step (mkPCA F₂).step t n x₀ ∧
      (fun i => ((strobePCA F₁ F₂).step^[n] c₀ i).2) = strobeRCA.step^[n] s₀ := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      have hstep : ∀ i : ℤ, (strobePCA F₁ F₂).step ((strobePCA F₁ F₂).step^[n] c₀) i =
          (if (strobeRCA.step^[n] s₀ i).isTopLit
            then F₁ (pcaSwap (strobeSchedule (mkPCA F₁).step (mkPCA F₂).step t n x₀) i)
            else F₂ (pcaSwap (strobeSchedule (mkPCA F₁).step (mkPCA F₂).step t n x₀) i),
           strobeRCA.step (strobeRCA.step^[n] s₀) i) := by
        intro i
        rw [strobePCA_step]
        have h1 : (fun m => ((strobePCA F₁ F₂).step^[n] c₀ m).1) =
            strobeSchedule (mkPCA F₁).step (mkPCA F₂).step t n x₀ := ih.1
        have h2 : (fun m => ((strobePCA F₁ F₂).step^[n] c₀ m).2) = strobeRCA.step^[n] s₀ := ih.2
        have hi2 : ((strobePCA F₁ F₂).step^[n] c₀ i).2 = strobeRCA.step^[n] s₀ i :=
          congrFun ih.2 i
        rw [h1, h2, hi2]
      refine ⟨funext fun i => ?_, funext fun i => ?_⟩
      · rw [Function.iterate_succ_apply', hstep i]
        dsimp only [strobeSchedule]
        rw [hst.2.2 n i]
        by_cases h0 : n % t = 0
        · simp [h0, mkPCA_step]
        · simp [h0, mkPCA_step]
      · rw [Function.iterate_succ_apply', hstep i, Function.iterate_succ_apply']
  refine ⟨fun n i => congrFun (hmain n).1 i, fun hx n => ?_⟩
  apply (strobePCA F₁ F₂).iterate_spatiallyRepeating
  intro i
  have hs_per : SpatiallyRepeating k s₀ := by
    simpa [length_strobePattern] using
      repeatPat_spatiallyRepeating (strobePattern k t) strobeDefault
  exact Prod.ext (hx i) (hs_per i)

/-- Eppstein's strobed forward rule for arbitrary `OneDimRCA S` rules `R₁, R₂`: applies `R₁` on
top-lit strobe cells and `R₂` on non-top-lit strobe cells, while advancing the strobe track. -/
@[expose] noncomputable def strobeRuleFwd {S : Type} (R₁ R₂ : OneDimRCA S)
    (c : ℤ → S × StrobeCell) : ℤ → S × StrobeCell :=
  fun i =>
    (if (c i).2.isTopLit then R₁.step (fun j => (c j).1) i else R₂.step (fun j => (c j).1) i,
     strobeRCA.step (fun j => (c j).2) i)

/-- Reverse strobed rule paired with `strobeRuleFwd`: rewinds the strobe track via
`strobeRCA.invStep`, then applies `R₁.invStep` if the rewound strobe state was top-lit and
`R₂.invStep` otherwise. -/
@[expose] noncomputable def strobeRuleInv {S : Type} (R₁ R₂ : OneDimRCA S)
    (c : ℤ → S × StrobeCell) : ℤ → S × StrobeCell :=
  let st0 := strobeRCA.invStep (fun j => (c j).2)
  fun i =>
    (if (st0 i).isTopLit then R₁.invStep (fun j => (c j).1) i else R₂.invStep (fun j => (c j).1) i,
     st0 i)

/-- A configuration is strobe-uniform if all cells share the same `isTopLit` bit. -/
@[expose] def StrobeUniform {S : Type} (c : ℤ → S × StrobeCell) : Prop :=
  ∃ b : Bool, ∀ i : ℤ, (c i).2.isTopLit = b

/-- **Lemma 18 (`lem:strobe`, general `OneDimRCA` form)**: For any two reversible 1D cellular
automata `R₁, R₂` over `S`, `strobeRuleFwd R₁ R₂` and `strobeRuleInv R₁ R₂` are exact mutual
inverses on all strobe-uniform configurations, and for every `k ≥ 1`, `1 < t ≤ 3 * k`, starting
from `(x₀, repeatPat (strobePattern k t) strobeDefault)` simulates `R₁.step` on every `t`th step
(`n % t = 0`) and `R₂.step` on all other steps, preserving spatial periodicity of period `k`. -/
theorem lem_strobe {S : Type} (R₁ R₂ : OneDimRCA S) :
    (∀ c : ℤ → S × StrobeCell, StrobeUniform c →
      strobeRuleInv R₁ R₂ (strobeRuleFwd R₁ R₂ c) = c) ∧
    (∀ c : ℤ → S × StrobeCell,
      (∃ b : Bool, ∀ i : ℤ, (strobeRCA.invStep (fun j => (c j).2) i).isTopLit = b) →
      strobeRuleFwd R₁ R₂ (strobeRuleInv R₁ R₂ c) = c) ∧
    (∀ {k t : ℕ}, 1 ≤ k → 1 < t → t ≤ 3 * k → ∀ x₀ : ℤ → S,
      let s₀ := repeatPat (strobePattern k t) strobeDefault
      let c₀ : ℤ → S × StrobeCell := fun i => (x₀ i, s₀ i)
      (∀ n : ℕ, StrobeUniform ((strobeRuleFwd R₁ R₂)^[n] c₀)) ∧
      (∀ n : ℕ, ∀ i : ℤ,
        ((strobeRuleFwd R₁ R₂)^[n] c₀ i).1 = strobeSchedule R₁.step R₂.step t n x₀ i) ∧
      (SpatiallyRepeating k x₀ →
        ∀ n : ℕ, SpatiallyRepeating k ((strobeRuleFwd R₁ R₂)^[n] c₀))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c ⟨b, hb⟩
    funext i
    unfold strobeRuleInv strobeRuleFwd
    dsimp only
    have hst : strobeRCA.invStep (strobeRCA.step (fun j => (c j).2)) = fun j => (c j).2 :=
      strobeRCA.invStep_step _
    rw [hst, hb i]
    have hdata : (fun j => if (c j).2.isTopLit then R₁.step (fun k => (c k).1) j
        else R₂.step (fun k => (c k).1) j) =
        if b then R₁.step (fun k => (c k).1) else R₂.step (fun k => (c k).1) :=
      funext fun j => by rw [hb j]; cases b <;> rfl
    rw [hdata]
    cases b <;> simp [R₁.invStep_step, R₂.invStep_step]
  · intro c ⟨b, hb⟩
    funext i
    unfold strobeRuleFwd strobeRuleInv
    dsimp only
    have hst : strobeRCA.step (strobeRCA.invStep (fun j => (c j).2)) = fun j => (c j).2 :=
      strobeRCA.step_invStep _
    rw [hst, hb i]
    have hdata : (fun j =>
        if (strobeRCA.invStep (fun k => (c k).2) j).isTopLit then R₁.invStep (fun k => (c k).1) j
        else R₂.invStep (fun k => (c k).1) j) =
        if b then R₁.invStep (fun k => (c k).1) else R₂.invStep (fun k => (c k).1) :=
      funext fun j => by rw [hb j]; cases b <;> rfl
    rw [hdata]
    cases b <;> simp [R₁.step_invStep, R₂.step_invStep]
  · intro k t hk ht1 ht2 x₀ s₀ c₀
    have hst := lem_strobe_automaton hk ht1 ht2
    have hmain : ∀ n : ℕ,
        (fun i => ((strobeRuleFwd R₁ R₂)^[n] c₀ i).1) =
          strobeSchedule R₁.step R₂.step t n x₀ ∧
        (fun i => ((strobeRuleFwd R₁ R₂)^[n] c₀ i).2) = strobeRCA.step^[n] s₀ := by
      intro n
      induction n with
      | zero => exact ⟨rfl, rfl⟩
      | succ n ih =>
        refine ⟨funext fun i => ?_, funext fun i => ?_⟩
        · rw [Function.iterate_succ_apply']
          set cn := (strobeRuleFwd R₁ R₂)^[n] c₀
          unfold strobeRuleFwd
          dsimp only [strobeSchedule]
          rw [ih.1, congrFun ih.2 i, hst.2.2 n i]
          by_cases h0 : n % t = 0 <;> simp [h0]
        · rw [Function.iterate_succ_apply']
          set cn := (strobeRuleFwd R₁ R₂)^[n] c₀
          unfold strobeRuleFwd
          dsimp only
          rw [ih.2, Function.iterate_succ_apply']
    refine ⟨fun n => ⟨decide (n % t = 0), fun i => ?_⟩,
            fun n i => congrFun (hmain n).1 i,
            fun hx n => ?_⟩
    · rw [congrFun (hmain n).2 i, hst.2.2 n i]
    · intro i
      have hs_per : SpatiallyRepeating k s₀ := by
        simpa [length_strobePattern] using
          repeatPat_spatiallyRepeating (strobePattern k t) strobeDefault
      have hdata_per : ∀ m : ℕ, SpatiallyRepeating k (strobeSchedule R₁.step R₂.step t m x₀) := by
        intro m
        induction m with
        | zero => exact hx
        | succ m ihm =>
          dsimp only [strobeSchedule]
          split_ifs
          · exact R₁.step_spatiallyRepeating ihm
          · exact R₂.step_spatiallyRepeating ihm
      exact Prod.ext
        (by rw [congrFun (hmain n).1 (i + k), congrFun (hmain n).1 i, hdata_per n i])
        (by rw [congrFun (hmain n).2 (i + k), congrFun (hmain n).2 i,
                strobeRCA.iterate_spatiallyRepeating hs_per n i])

/-- Witness showing that naively applying `R₁` on top-lit cells and `R₂` on non-top-lit cells
(`strobeRuleFwd`) is NOT globally injective on non-uniform strobe configurations for arbitrary
`OneDimRCA` rules (here `R₁ = shiftRight`, `R₂ = id` on `Bool`). -/
theorem strobeRuleFwd_not_injective_nonuniform :
    ∃ (R₁ R₂ : OneDimRCA Bool) (c₁ c₂ : ℤ → Bool × StrobeCell),
      c₁ ≠ c₂ ∧ strobeRuleFwd R₁ R₂ c₁ = strobeRuleFwd R₁ R₂ c₂ := by
  let shiftR : OneDimRCA Bool := {
    radius := 1
    loc := fun nb => nb 0
    invLoc := fun nb => nb 2
    left_inv := fun c i => by
      have h0 : ((0 : Fin 3).val : ℤ) = 0 := rfl
      have h2 : ((2 : Fin 3).val : ℤ) = 2 := rfl
      dsimp only [Fin.isValue]
      rw [h0, h2]; congr 1; omega
    right_inv := fun c i => by
      have h0 : ((0 : Fin 3).val : ℤ) = 0 := rfl
      have h2 : ((2 : Fin 3).val : ℤ) = 2 := rfl
      dsimp only [Fin.isValue]
      rw [h0, h2]; congr 1; omega
  }
  let idRCA : OneDimRCA Bool := {
    radius := 0
    loc := fun nb => nb 0
    invLoc := fun nb => nb 0
    left_inv := fun _ _ => by simp
    right_inv := fun _ _ => by simp
  }
  let lit : StrobeCell := ((.dot, .FSolo, .dot), (.dot, .S, .dot))
  let dark : StrobeCell := strobeDefault
  let st : ℤ → StrobeCell := fun i => if i = 1 then dark else lit
  let c₁ : ℤ → Bool × StrobeCell := fun i => (false, st i)
  let c₂ : ℤ → Bool × StrobeCell := fun i => (decide (i = 0), st i)
  refine ⟨shiftR, idRCA, c₁, c₂, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun f => (f 0).1) h
    simp [c₁, c₂] at h0
  · funext i
    unfold strobeRuleFwd; simp only [OneDimRCA.step_def]
    dsimp only [shiftR, idRCA, c₁, c₂, st, lit, dark, strobeDefault, StrobeCell.isTopLit]
    refine Prod.ext ?_ rfl
    by_cases hi1 : i = 1
    · subst hi1; simp [CellNQ.isFiring_S]
    · simp [hi1, CellNQ.isFiring_FSolo, CellNQ.isFiring_S]; omega

end Papers.arxiv_2112_11607
