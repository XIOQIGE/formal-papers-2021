module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandra Caraceni, Michael Fuchs,
   Guan-Ru Yu, "Bijections for Ranked Tree-Child Networks", arXiv:2105.10137 (v2),
   https://arxiv.org/abs/2105.10137 (Discrete Mathematics 345(9), 112944, 2022,
   https://doi.org/10.1016/j.disc.2022.112944). Original paper copyright (c) 2021-2022 the
   authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors or licensors is implied.
-/

public import PaperLib.Combinatorics.PhylogeneticTree.FringePattern
public import Papers.arxiv_2105_10137.RankedNetwork

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Isomorphism-Invariant Forward-History Correspondence for `RtcnCoords`

This module constructs the inductive forward-history realization `RtcnCoords.toForwardPair` and the
inverse coordinate extraction `forwardPairToRtcnCoords` (`arXiv:2105.10137v2`, `Section 1` and
`Section 3`), and proves both the left-inverse identity `forwardPairToRtcnCoords_toForwardPair` and
invariance of `forwardPairToRtcnCoords` under ranked leaf-labeled network isomorphism
`PhylogeneticTree.RankedNetworkIso` and orientation flips `PhylogeneticTree.flipAction`.

All definitions and theorems are proved unconditionally in Lean 4 under standard Lean axioms.

## Main declarations

- `predAboveGap`, `extendPermAvoid`, `contractPermAvoid`: gap-insertion and contraction
  permutation helpers on `Fin`.
- `RtcnCoords.toForwardPair`, `RtcnCoords.toCanonicalRtcn`: inductive realization of a bottom-up
  lineage coordinate `N : RtcnCoords ℓ` (`2 ≤ ℓ`) as a leaf-labeled forward evolutionary history
  and its ranked leaf-labeled network isomorphism class.
- `branchStepCoords`, `reticStepCoords`, `forwardPairToRtcnCoords`: inverse map extracting
  canonical bottom-up planar lineage coordinates from a leaf-labeled forward history.
- `forwardPairToRtcnCoords_toForwardPair`: left-inverse property for `RtcnCoords.toForwardPair`.
- `forwardPairToRtcnCoords_eq_of_rankedNetworkIso`, `forwardPairToRtcnCoords_flipAction`:
  ranked-isomorphism and orientation-flip invariance of `forwardPairToRtcnCoords`.
-/

@[expose] public section

namespace Papers.arxiv_2105_10137

open MeasureTheory PhylogeneticTree
open scoped Finset

/-! ### 0. Local Unfolding Lemmas for `ForwardHistory` Internals -/

private theorem srcRaw_eq (n : ℕ) (l : Lineage) :
    ForwardHistory.srcRaw n l =
      if hl : l.1 < n - 1 then
        match l.2 with
        | .b0 | .b1 => some (.branchNode ⟨l.1, hl⟩)
        | .o0 => some (.reticLeft ⟨l.1, hl⟩)
        | .o1 => some (.reticRight ⟨l.1, hl⟩)
        | .mid => some (.reticMid ⟨l.1, hl⟩)
      else none := rfl

private theorem valid_branchNode {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1)) :
    h.isValidVertex (.branchNode e) = (h.events e).isBranch := rfl

private theorem valid_reticLeft {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1)) :
    h.isValidVertex (.reticLeft e) = (h.events e).isRetic := rfl

private theorem valid_reticRight {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1)) :
    h.isValidVertex (.reticRight e) = (h.events e).isRetic := rfl

private theorem valid_reticMid {n : ℕ} (h : ForwardHistory n) (e : Fin (n - 1)) :
    h.isValidVertex (.reticMid e) = (h.events e).isRetic := rfl

private theorem rawEdge_root {n : ℕ} (h : ForwardHistory n) (u : ForwardHistory.RawVertex n) :
    h.rawEdge u .root = False := rfl

private theorem rawEdge_leaf {n : ℕ} (h : ForwardHistory n) (u : ForwardHistory.RawVertex n)
    (i : Fin n) :
    h.rawEdge u (.leaf i) = (ForwardHistory.srcRaw n (h.extLineages i) = some u) := rfl

private theorem rawEdge_branchNode {n : ℕ} (h : ForwardHistory n) (u : ForwardHistory.RawVertex n)
    (e : Fin (n - 1)) :
    h.rawEdge u (.branchNode e) =
      match h.events e with
      | .initBranch => u = .root
      | .branch p => ForwardHistory.srcRaw n p = some u
      | .retic _ _ => False := rfl

private theorem rawEdge_reticLeft {n : ℕ} (h : ForwardHistory n) (u : ForwardHistory.RawVertex n)
    (e : Fin (n - 1)) :
    h.rawEdge u (.reticLeft e) =
      match h.events e with
      | .retic p1 _ => ForwardHistory.srcRaw n p1 = some u
      | _ => False := rfl

private theorem rawEdge_reticRight {n : ℕ} (h : ForwardHistory n) (u : ForwardHistory.RawVertex n)
    (e : Fin (n - 1)) :
    h.rawEdge u (.reticRight e) =
      match h.events e with
      | .retic _ p2 => ForwardHistory.srcRaw n p2 = some u
      | _ => False := rfl

private theorem rawEdge_reticMid {n : ℕ} (h : ForwardHistory n) (u : ForwardHistory.RawVertex n)
    (e : Fin (n - 1)) :
    h.rawEdge u (.reticMid e) =
      ((h.events e).isRetic = true ∧ (u = .reticLeft e ∨ u = .reticRight e)) := rfl

private theorem rawVertexRank_root (n : ℕ) :
    ForwardHistory.rawVertexRank n .root = 0 := rfl

private theorem rawVertexRank_branchNode (n : ℕ) (e : Fin (n - 1)) :
    ForwardHistory.rawVertexRank n (.branchNode e) = 3 * e.val + 1 := rfl

private theorem rawVertexRank_reticLeft (n : ℕ) (e : Fin (n - 1)) :
    ForwardHistory.rawVertexRank n (.reticLeft e) = 3 * e.val + 1 := rfl

private theorem rawVertexRank_reticRight (n : ℕ) (e : Fin (n - 1)) :
    ForwardHistory.rawVertexRank n (.reticRight e) = 3 * e.val + 1 := rfl

private theorem rawVertexRank_reticMid (n : ℕ) (e : Fin (n - 1)) :
    ForwardHistory.rawVertexRank n (.reticMid e) = 3 * e.val + 2 := rfl

/-! ### 1. Auxiliary Gap-Insertion and Contraction Permutations on `Fin` -/

private theorem succAbove_cast_lt {k : ℕ} {a b : Fin (k + 1)} (hab : a < b) :
    b.succAbove ⟨a.val, by omega⟩ = a :=
  Fin.ext (by
    have hlt : (⟨a.val, by omega⟩ : Fin k).castSucc < b := hab
    rw [Fin.succAbove_of_castSucc_lt b ⟨a.val, by omega⟩ hlt]; rfl)

/-- Inverse of `b.succAbove : Fin k → Fin (k + 1)` on elements distinct from `b`. -/
def predAboveGap {k : ℕ} (b y : Fin (k + 1)) (hy : y ≠ b) : Fin k :=
  ⟨if y.val < b.val then y.val else y.val - 1, by
    have hyval : y.val ≠ b.val := fun h ↦ hy (Fin.ext h)
    have hyLt : y.val < k + 1 := y.isLt
    have hbLt : b.val < k + 1 := b.isLt
    split_ifs <;> omega⟩

private theorem predAboveGap_succAbove {k : ℕ} (b : Fin (k + 1)) (x : Fin k) :
    predAboveGap b (b.succAbove x) (b.succAbove_ne x) = x := by
  ext
  dsimp only [predAboveGap]
  by_cases hxb : x.val < b.val
  · have hlt : x.castSucc < b := hxb
    rw [Fin.succAbove_of_castSucc_lt b x hlt]
    simp [hxb]
  · have hlt : b ≤ x.castSucc := not_lt.mp hxb
    have hlt2 : ¬ x.val + 1 < b.val := by omega
    rw [Fin.succAbove_of_le_castSucc b x hlt]
    simp [hlt2]

private theorem succAbove_predAboveGap {k : ℕ} {b y : Fin (k + 1)} (hy : y ≠ b) :
    b.succAbove (predAboveGap b y hy) = y := by
  have hyval : y.val ≠ b.val := fun h ↦ hy (Fin.ext h)
  ext
  by_cases hyb : y.val < b.val
  · have hlt : (predAboveGap b y hy).castSucc < b := by
      rw [Fin.lt_def]; simp [predAboveGap, hyb]
    rw [Fin.succAbove_of_castSucc_lt b _ hlt]
    simp [predAboveGap, hyb]
  · have hlt : b ≤ (predAboveGap b y hy).castSucc := by
      simp only [predAboveGap, hyb, ↓reduceIte, Fin.le_def, Fin.val_castSucc]; omega
    rw [Fin.succAbove_of_le_castSucc b _ hlt]
    simp only [predAboveGap, hyb, ↓reduceIte, Fin.val_succ]; omega

private theorem succAbove_injective {k : ℕ} (b : Fin (k + 1)) :
    Function.Injective (b.succAbove : Fin k → Fin (k + 1)) :=
  (Fin.succAboveEmb b).injective

/-- Extend `π : Equiv.Perm (Fin k)` to `Equiv.Perm (Fin (k + 1))` by sending `Fin.last k` to `b`
and `Fin.castSucc x` to `b.succAbove (π x)`. -/
def extendPermAvoid {k : ℕ} (b : Fin (k + 1)) (π : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.lastCases b fun x ↦ b.succAbove (π x)
  invFun y := if hy : y = b then Fin.last k else Fin.castSucc (π.symm (predAboveGap b y hy))
  left_inv x := by
    refine Fin.lastCases ?_ (fun m ↦ ?_) x
    · simp
    · simp [Fin.succAbove_ne, predAboveGap_succAbove]
  right_inv y := by
    by_cases hy : y = b <;> simp [hy, succAbove_predAboveGap]

@[simp]
private theorem extendPermAvoid_last {k : ℕ} (b : Fin (k + 1)) (π : Equiv.Perm (Fin k)) :
    extendPermAvoid b π (Fin.last k) = b := by
  simp [extendPermAvoid]

@[simp]
private theorem extendPermAvoid_castSucc {k : ℕ} (b : Fin (k + 1)) (π : Equiv.Perm (Fin k))
    (x : Fin k) :
    extendPermAvoid b π (Fin.castSucc x) = b.succAbove (π x) := by
  simp [extendPermAvoid]

/-- Contract an injective map `f : Fin k → Fin (k + 1)` avoiding `b` to `Equiv.Perm (Fin k)`. -/
noncomputable def contractPermAvoid {k : ℕ} (b : Fin (k + 1)) (f : Fin k → Fin (k + 1))
    (havoid : ∀ x, f x ≠ b) (hinj : Function.Injective f) : Equiv.Perm (Fin k) :=
  Equiv.ofBijective (fun x ↦ predAboveGap b (f x) (havoid x))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x y hxy ↦ hinj (by
        have hx := succAbove_predAboveGap (havoid x)
        have hy := succAbove_predAboveGap (havoid y)
        dsimp only at hxy
        rw [← hx, ← hy, hxy]), rfl⟩)

private theorem succAbove_contractPermAvoid {k : ℕ} (b : Fin (k + 1))
    (f : Fin k → Fin (k + 1)) (havoid : ∀ x, f x ≠ b) (hinj : Function.Injective f)
    (x : Fin k) :
    b.succAbove (contractPermAvoid b f havoid hinj x) = f x := by
  change b.succAbove (Equiv.ofBijective (fun y ↦ predAboveGap b (f y) (havoid y)) _ x) = f x
  rw [Equiv.ofBijective_apply]
  exact succAbove_predAboveGap (havoid x)

private theorem contractPermAvoid_eq_of_succAbove {k : ℕ} (b : Fin (k + 1))
    (f : Fin k → Fin (k + 1)) (havoid : ∀ x, f x ≠ b) (hinj : Function.Injective f)
    (π : Equiv.Perm (Fin k)) (hπ : ∀ x, b.succAbove (π x) = f x) :
    contractPermAvoid b f havoid hinj = π := by
  ext x
  exact congrArg Fin.val
    (succAbove_injective b ((succAbove_contractPermAvoid b f havoid hinj x).trans (hπ x).symm))

/-! ### 2. Forward-History Realization of `RtcnCoords` -/

namespace RtcnCoords

/-- Realize a bottom-up planar lineage coordinate `N : RtcnCoords ℓ` (`2 ≤ ℓ`) inductively as a
leaf-labeled forward evolutionary history `(h, π)` with `h : ForwardHistory ℓ` and leaf taxon
permutation `π : Equiv.Perm (Fin ℓ)`. -/
def toForwardPair :
    {ℓ : ℕ} → (hℓ : 2 ≤ ℓ) → RtcnCoords ℓ → ForwardHistory ℓ × Equiv.Perm (Fin ℓ)
  | 0, hℓ, _ => absurd hℓ (by decide)
  | 1, hℓ, _ => absurd hℓ (by decide)
  | 2, _, _ => (.init, 1)
  | m + 3, _, .step ev upper =>
    let res := upper.toForwardPair (by omega)
    match ev with
    | .branching a b _ =>
      let i : Fin (m + 2) := res.2.symm ⟨a.val, by omega⟩
      (.step res.1 (i, i), extendPermAvoid b res.2)
    | .reticulation a b c _ hca hcb =>
      let i : Fin (m + 2) := res.2.symm (predAboveGap c a hca.symm)
      let j : Fin (m + 2) := res.2.symm (predAboveGap c b hcb.symm)
      (.step res.1 (i, j), extendPermAvoid c res.2)

/-- Base evaluation of `toForwardPair` on `2` leaves. -/
@[simp, grind =]
theorem toForwardPair_two (h2 : 2 ≤ 2) (N : RtcnCoords 2) :
    N.toForwardPair h2 = (.init, 1) := by
  rw [@Unique.eq_default (RtcnCoords 2) _ N]
  rfl

/-- Step evaluation of `toForwardPair` on a bottom branching event. -/
theorem toForwardPair_step_branching {m : ℕ} (h : 2 ≤ m + 3) (a b : Fin (m + 3)) (hab : a < b)
    (upper : RtcnCoords (m + 2)) :
    (step (.branching a b hab) upper).toForwardPair h =
      let res := upper.toForwardPair (by omega)
      let i : Fin (m + 2) := res.2.symm ⟨a.val, by omega⟩
      (.step res.1 (i, i), extendPermAvoid b res.2) := rfl

/-- Step evaluation of `toForwardPair` on a bottom reticulation event. -/
theorem toForwardPair_step_reticulation {m : ℕ} (h : 2 ≤ m + 3) (a b c : Fin (m + 3))
    (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b) (upper : RtcnCoords (m + 2)) :
    (step (.reticulation a b c hab hca hcb) upper).toForwardPair h =
      let res := upper.toForwardPair (by omega)
      let i : Fin (m + 2) := res.2.symm (predAboveGap c a hca.symm)
      let j : Fin (m + 2) := res.2.symm (predAboveGap c b hcb.symm)
      (.step res.1 (i, j), extendPermAvoid c res.2) := rfl

/-- Canonical realization of `N : RtcnCoords ℓ` (`2 ≤ ℓ`) as a ranked tree-child phylogenetic
network in `RankedTreeChildNetwork ℓ`. -/
def toCanonicalRtcn {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (N : RtcnCoords ℓ) : RankedTreeChildNetwork ℓ :=
  Quotient.mk (rankedNetworkSetoid ℓ) (N.toForwardPair hℓ)

/-- Unfolding characterization of `RtcnCoords.toCanonicalRtcn`. -/
theorem toCanonicalRtcn_def {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (N : RtcnCoords ℓ) :
    N.toCanonicalRtcn hℓ = Quotient.mk (rankedNetworkSetoid ℓ) (N.toForwardPair hℓ) := rfl

end RtcnCoords

/-! ### 3. Inverse Coordinate Extraction and Left-Inverse Property -/

/-- One-step bottom-up coordinate extraction for a branching step `i = j`. -/
noncomputable def branchStepCoords {k : ℕ} (h : ForwardHistory k)
    (π : Equiv.Perm (Fin (k + 1))) (i : Fin k)
    (ih : Equiv.Perm (Fin k) → RtcnCoords k) : RtcnCoords (k + 1) :=
  have hk := h.two_le
  match k, h, π, i, ih with
  | 0, _, _, _, _ => absurd hk (by decide)
  | m + 1, _, π, i, ih =>
    let u := π (Fin.castSucc i)
    let c := π (Fin.last (m + 1))
    have huc : u ≠ c := fun hEq ↦ Fin.castSucc_ne_last i (π.injective hEq)
    let a := min u c
    let b := max u c
    have hab : a < b := lt_of_le_of_ne min_le_max (by
      rcases lt_trichotomy u c with hlt | heq | hgt
      · simp [a, b, le_of_lt hlt, huc]
      · exact absurd heq huc
      · simp [a, b, le_of_lt hgt, huc.symm])
    let f : Fin (m + 1) → Fin (m + 2) := fun x ↦ if x = i then a else π (Fin.castSucc x)
    have havoid : ∀ x, f x ≠ b := fun x ↦ by
      dsimp only [f]
      split_ifs with hxi
      · exact ne_of_lt hab
      · intro hEq
        have hne1 : π (Fin.castSucc x) ≠ u := fun h1 ↦ hxi (Fin.castSucc_inj.mp (π.injective h1))
        have hne2 : π (Fin.castSucc x) ≠ c := fun h2 ↦ Fin.castSucc_ne_last x (π.injective h2)
        rcases le_total u c with hle | hle
        · have hb' : b = c := max_eq_right hle
          rw [hb'] at hEq; exact hne2 hEq
        · have hb' : b = u := max_eq_left hle
          rw [hb'] at hEq; exact hne1 hEq
    have hinj : Function.Injective f := fun x y hxy ↦ by
      dsimp only [f] at hxy
      split_ifs at hxy with hxi hyi
      · exact hxi.trans hyi.symm
      · exfalso
        have hne1 : π (Fin.castSucc y) ≠ u := fun h1 ↦ hyi (Fin.castSucc_inj.mp (π.injective h1))
        have hne2 : π (Fin.castSucc y) ≠ c := fun h2 ↦ Fin.castSucc_ne_last y (π.injective h2)
        rcases le_total u c with hle | hle
        · have ha' : a = u := min_eq_left hle
          rw [ha'] at hxy; exact hne1 hxy.symm
        · have ha' : a = c := min_eq_right hle
          rw [ha'] at hxy; exact hne2 hxy.symm
      · exfalso
        have hne1 : π (Fin.castSucc x) ≠ u := fun h1 ↦ hxi (Fin.castSucc_inj.mp (π.injective h1))
        have hne2 : π (Fin.castSucc x) ≠ c := fun h2 ↦ Fin.castSucc_ne_last x (π.injective h2)
        rcases le_total u c with hle | hle
        · have ha' : a = u := min_eq_left hle
          rw [ha'] at hxy; exact hne1 hxy
        · have ha' : a = c := min_eq_right hle
          rw [ha'] at hxy; exact hne2 hxy
      · exact Fin.castSucc_inj.mp (π.injective hxy)
    .step (.branching a b hab) (ih (contractPermAvoid b f havoid hinj))

/-- One-step bottom-up coordinate extraction for a reticulation step `i ≠ j`. -/
noncomputable def reticStepCoords {k : ℕ} (h : ForwardHistory k)
    (π : Equiv.Perm (Fin (k + 1))) (i j : Fin k) (hij : i ≠ j)
    (ih : Equiv.Perm (Fin k) → RtcnCoords k) : RtcnCoords (k + 1) :=
  have hk := h.two_le
  match k, h, π, i, j, hij, ih with
  | 0, _, _, _, _, _, _ => absurd hk (by decide)
  | m + 1, _, π, i, j, hij, ih =>
    let u := π (Fin.castSucc i)
    let v := π (Fin.castSucc j)
    let c := π (Fin.last (m + 1))
    have huv : u ≠ v := fun hEq ↦ hij (Fin.castSucc_inj.mp (π.injective hEq))
    have huc : u ≠ c := fun hEq ↦ Fin.castSucc_ne_last i (π.injective hEq)
    have hvc : v ≠ c := fun hEq ↦ Fin.castSucc_ne_last j (π.injective hEq)
    let a := min u v
    let b := max u v
    have hab : a < b := lt_of_le_of_ne min_le_max (by
      rcases lt_trichotomy u v with hlt | heq | hgt
      · simp [a, b, le_of_lt hlt, huv]
      · exact absurd heq huv
      · simp [a, b, le_of_lt hgt, huv.symm])
    have hca : c ≠ a := by
      rcases le_total u v with hle | hle
      · simp [a, min_eq_left hle, huc.symm]
      · simp [a, min_eq_right hle, hvc.symm]
    have hcb : c ≠ b := by
      rcases le_total u v with hle | hle
      · simp [b, max_eq_right hle, hvc.symm]
      · simp [b, max_eq_left hle, huc.symm]
    let f : Fin (m + 1) → Fin (m + 2) := fun x ↦ π (Fin.castSucc x)
    have havoid : ∀ x, f x ≠ c := fun x hEq ↦ Fin.castSucc_ne_last x (π.injective hEq)
    have hinj : Function.Injective f := fun x y hEq ↦ Fin.castSucc_inj.mp (π.injective hEq)
    .step (.reticulation a b c hab hca hcb) (ih (contractPermAvoid c f havoid hinj))

theorem branchStepCoords_numReticulations {m : ℕ} (h : ForwardHistory (m + 1))
    (π : Equiv.Perm (Fin (m + 2))) (i : Fin (m + 1))
    (ih : Equiv.Perm (Fin (m + 1)) → RtcnCoords (m + 1))
    {c : ℕ} (hih : ∀ π₀, (ih π₀).numReticulations = c) :
    (branchStepCoords h π i ih).numReticulations = c := by
  dsimp only [branchStepCoords]
  simp [hih]

theorem reticStepCoords_numReticulations {m : ℕ} (h : ForwardHistory (m + 1))
    (π : Equiv.Perm (Fin (m + 2))) (i j : Fin (m + 1)) (hij : i ≠ j)
    (ih : Equiv.Perm (Fin (m + 1)) → RtcnCoords (m + 1))
    {c : ℕ} (hih : ∀ π₀, (ih π₀).numReticulations = c) :
    (reticStepCoords h π i j hij ih).numReticulations = 1 + c := by
  dsimp only [reticStepCoords]
  simp [hih]

/-- Extract the canonical bottom-up planar lineage coordinate `RtcnCoords ℓ` from a leaf-labeled
forward evolutionary history `(h, π)`. -/
noncomputable def forwardPairToRtcnCoords :
    {ℓ : ℕ} → ForwardHistory ℓ × Equiv.Perm (Fin ℓ) → RtcnCoords ℓ
  | _, (.init, _) => (default : RtcnCoords 2)
  | _, (.step h (i, j), π) =>
    if hij : i = j then
      branchStepCoords h π i fun π₀ ↦ forwardPairToRtcnCoords (h, π₀)
    else
      reticStepCoords h π i j hij fun π₀ ↦ forwardPairToRtcnCoords (h, π₀)

@[simp]
theorem forwardPairToRtcnCoords_init (π : Equiv.Perm (Fin 2)) :
    forwardPairToRtcnCoords (ForwardHistory.init, π) = (default : RtcnCoords 2) := rfl

theorem forwardPairToRtcnCoords_step_eq {k : ℕ} (h : ForwardHistory k) (i : Fin k)
    (π : Equiv.Perm (Fin (k + 1))) :
    forwardPairToRtcnCoords (.step h (i, i), π) =
      branchStepCoords h π i fun π₀ ↦ forwardPairToRtcnCoords (h, π₀) := by
  change (if hij : i = i then _ else _) = _
  simp only [↓reduceDIte]

theorem forwardPairToRtcnCoords_step_ne {k : ℕ} (h : ForwardHistory k) {i j : Fin k}
    (hij : i ≠ j) (π : Equiv.Perm (Fin (k + 1))) :
    forwardPairToRtcnCoords (.step h (i, j), π) =
      reticStepCoords h π i j hij fun π₀ ↦ forwardPairToRtcnCoords (h, π₀) := by
  change (if h' : i = j then _ else _) = _
  split_ifs with h'
  · exact absurd h' hij
  · rfl

private theorem branchStepCoords_toForwardPair {m : ℕ}
    (h : ForwardHistory (m + 2)) (π : Equiv.Perm (Fin (m + 2)))
    (a b : Fin (m + 3)) (hab : a < b)
    (ih : Equiv.Perm (Fin (m + 2)) → RtcnCoords (m + 2)) :
    let i : Fin (m + 2) := π.symm ⟨a.val, by omega⟩
    branchStepCoords h (extendPermAvoid b π) i ih = .step (.branching a b hab) (ih π) := by
  intro i
  dsimp only [branchStepCoords]
  have hu : extendPermAvoid b π (Fin.castSucc i) = a := by
    rw [extendPermAvoid_castSucc]
    simp only [i, Equiv.apply_symm_apply]
    exact succAbove_cast_lt hab
  have hc : extendPermAvoid b π (Fin.last (m + 2)) = b := extendPermAvoid_last b π
  have hmin : min (extendPermAvoid b π (Fin.castSucc i))
      (extendPermAvoid b π (Fin.last (m + 2))) = a := by rw [hu, hc, min_eq_left (le_of_lt hab)]
  have hmax : max (extendPermAvoid b π (Fin.castSucc i))
      (extendPermAvoid b π (Fin.last (m + 2))) = b := by rw [hu, hc, max_eq_right (le_of_lt hab)]
  congr 1
  · simp only [hmin, hmax]
  · congr 1
    apply contractPermAvoid_eq_of_succAbove
    intro x
    rw [hmax]
    by_cases hxi : x = i
    · subst hxi
      simp only [↓reduceIte, hmin]
      rw [← extendPermAvoid_castSucc b π i, hu]
    · simp only [hxi, ↓reduceIte, extendPermAvoid_castSucc]

private theorem reticStepCoords_toForwardPair {m : ℕ}
    (h : ForwardHistory (m + 2)) (π : Equiv.Perm (Fin (m + 2)))
    (a b c : Fin (m + 3)) (hab : a < b) (hca : c ≠ a) (hcb : c ≠ b)
    (ih : Equiv.Perm (Fin (m + 2)) → RtcnCoords (m + 2)) :
    let i : Fin (m + 2) := π.symm (predAboveGap c a hca.symm)
    let j : Fin (m + 2) := π.symm (predAboveGap c b hcb.symm)
    have hij : i ≠ j := by
      intro hEq
      have ha' := succAbove_predAboveGap hca.symm
      have hb' := succAbove_predAboveGap hcb.symm
      rw [← ha', ← hb', π.symm.injective hEq] at hab
      exact lt_irrefl _ hab
    reticStepCoords h (extendPermAvoid c π) i j hij ih =
      .step (.reticulation a b c hab hca hcb) (ih π) := by
  intro i j hij
  dsimp only [reticStepCoords]
  have hu : extendPermAvoid c π (Fin.castSucc i) = a := by
    rw [extendPermAvoid_castSucc]; simp only [i, Equiv.apply_symm_apply]
    exact succAbove_predAboveGap hca.symm
  have hv : extendPermAvoid c π (Fin.castSucc j) = b := by
    rw [extendPermAvoid_castSucc]; simp only [j, Equiv.apply_symm_apply]
    exact succAbove_predAboveGap hcb.symm
  have hc : extendPermAvoid c π (Fin.last (m + 2)) = c := extendPermAvoid_last c π
  have hmin : min (extendPermAvoid c π (Fin.castSucc i))
      (extendPermAvoid c π (Fin.castSucc j)) = a := by rw [hu, hv, min_eq_left (le_of_lt hab)]
  have hmax : max (extendPermAvoid c π (Fin.castSucc i))
      (extendPermAvoid c π (Fin.castSucc j)) = b := by rw [hu, hv, max_eq_right (le_of_lt hab)]
  congr 1
  · simp only [hmin, hmax, hc]
  · congr 1
    apply contractPermAvoid_eq_of_succAbove
    intro x
    rw [hc, extendPermAvoid_castSucc]

/-- `forwardPairToRtcnCoords` is a left inverse to `RtcnCoords.toForwardPair`. -/
theorem forwardPairToRtcnCoords_toForwardPair {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (N : RtcnCoords ℓ) :
    forwardPairToRtcnCoords (N.toForwardPair hℓ) = N := by
  revert N
  refine Nat.le_induction ?_ ?_ ℓ hℓ
  · intro N
    rw [RtcnCoords.toForwardPair_two, forwardPairToRtcnCoords_init, Unique.eq_default N]
  · intro m hm ih N
    obtain _ | _ | k := m
    · omega
    · omega
    · cases N with
      | step ev upper =>
        cases ev with
        | branching a b hab =>
          rw [RtcnCoords.toForwardPair_step_branching, forwardPairToRtcnCoords_step_eq]
          rw [branchStepCoords_toForwardPair _ _ a b hab
            (fun π₀ ↦ forwardPairToRtcnCoords ((upper.toForwardPair hm).1, π₀))]
          exact congrArg (RtcnCoords.step (.branching a b hab)) (ih upper)
        | reticulation a b c hab hca hcb =>
          rw [RtcnCoords.toForwardPair_step_reticulation]
          set res := upper.toForwardPair hm
          set i : Fin (k + 2) := res.2.symm (predAboveGap c a hca.symm)
          set j : Fin (k + 2) := res.2.symm (predAboveGap c b hcb.symm)
          have hij : i ≠ j := by
            intro hEq
            have ha' := succAbove_predAboveGap hca.symm
            have hb' := succAbove_predAboveGap hcb.symm
            rw [← ha', ← hb', res.2.symm.injective hEq] at hab
            exact lt_irrefl _ hab
          rw [forwardPairToRtcnCoords_step_ne res.1 hij (extendPermAvoid c res.2)]
          rw [reticStepCoords_toForwardPair res.1 res.2 a b c hab hca hcb
            (fun π₀ ↦ forwardPairToRtcnCoords (res.1, π₀))]
          exact congrArg (RtcnCoords.step (.reticulation a b c hab hca hcb)) (ih upper)

/-! ### 4. Ranked-Isomorphism and Orientation-Flip Invariance -/

private def embedRaw {k : ℕ} (hk : 2 ≤ k) (i j : Fin k) :
    ForwardHistory.RawVertex k → ForwardHistory.RawVertex (k + 1)
  | .root => .root
  | .leaf m =>
    if i = j then if m = i then .branchNode ⟨k - 1, by omega⟩ else .leaf m.castSucc
    else if m = i then .reticLeft ⟨k - 1, by omega⟩
    else if m = j then .reticRight ⟨k - 1, by omega⟩
    else .leaf m.castSucc
  | .branchNode e => .branchNode ⟨e.val, by omega⟩
  | .reticLeft e => .reticLeft ⟨e.val, by omega⟩
  | .reticRight e => .reticRight ⟨e.val, by omega⟩
  | .reticMid e => .reticMid ⟨e.val, by omega⟩

private theorem embedRaw_leaf_cases {k : ℕ} (hk : 2 ≤ k) (i j m : Fin k) :
    (i = j ∧ m = i ∧ embedRaw hk i j (.leaf m) = .branchNode ⟨k - 1, by omega⟩) ∨
    (i ≠ j ∧ m = i ∧ embedRaw hk i j (.leaf m) = .reticLeft ⟨k - 1, by omega⟩) ∨
    (i ≠ j ∧ m ≠ i ∧ m = j ∧ embedRaw hk i j (.leaf m) = .reticRight ⟨k - 1, by omega⟩) ∨
    ((i = j → m ≠ i) ∧ (i ≠ j → m ≠ i ∧ m ≠ j) ∧
      embedRaw hk i j (.leaf m) = .leaf (Fin.castSucc m)) := by
  by_cases hij : i = j
  · rcases hij with rfl
    by_cases hmi : m = i <;> simp [embedRaw, hmi]
  · by_cases hmi : m = i
    · simp [embedRaw, hij, hmi]
    · by_cases hmj : m = j <;> simp [embedRaw, hij, Ne.symm hij, hmi, hmj]

private theorem embedRaw_valid {k : ℕ} (h : ForwardHistory k) (i j : Fin k)
    (v : ForwardHistory.ForwardVertex h) :
    (ForwardHistory.step h (i, j)).isValidVertex (embedRaw h.two_le i j v.1) = true := by
  have hk := h.two_le
  rcases v with ⟨vr, hvr⟩
  cases vr with
  | root => rfl
  | leaf m =>
    rcases embedRaw_leaf_cases hk i j m with
      ⟨rfl, rfl, hE⟩ | ⟨hij, rfl, hE⟩ | ⟨hij, _, rfl, hE⟩ | ⟨_, _, hE⟩
    · rw [hE, valid_branchNode]; simp
    · rw [hE, valid_reticLeft]; simp [hij]
    · rw [hE, valid_reticRight]; simp [hij]
    · rw [hE]; rfl
  | branchNode e =>
    dsimp only [embedRaw]; rw [valid_branchNode] at hvr ⊢
    rwa [ForwardHistory.events_step_lt h i j _ e.isLt]
  | reticLeft e =>
    dsimp only [embedRaw]; rw [valid_reticLeft] at hvr ⊢
    rwa [ForwardHistory.events_step_lt h i j _ e.isLt]
  | reticRight e =>
    dsimp only [embedRaw]; rw [valid_reticRight] at hvr ⊢
    rwa [ForwardHistory.events_step_lt h i j _ e.isLt]
  | reticMid e =>
    dsimp only [embedRaw]; rw [valid_reticMid] at hvr ⊢
    rwa [ForwardHistory.events_step_lt h i j _ e.isLt]

private def embedFV {k : ℕ} (h : ForwardHistory k) (i j : Fin k)
    (v : ForwardHistory.ForwardVertex h) :
    ForwardHistory.ForwardVertex (ForwardHistory.step h (i, j)) :=
  ⟨embedRaw h.two_le i j v.1, embedRaw_valid h i j v⟩

private theorem embedRaw_leaf_ne_old {k : ℕ} (hk : 2 ≤ k) (i j m : Fin k)
    {vr : ForwardHistory.RawVertex k} (hvr : ∀ m', vr ≠ .leaf m') :
    embedRaw hk i j (.leaf m) ≠ embedRaw hk i j vr := by
  rcases embedRaw_leaf_cases hk i j m with
    ⟨_, _, hE⟩ | ⟨_, _, hE⟩ | ⟨_, _, _, hE⟩ | ⟨_, _, hE⟩ <;> rw [hE]
  all_goals cases vr with
    | leaf m' => exact absurd rfl (hvr m')
    | root => simp [embedRaw]
    | branchNode e | reticLeft e | reticRight e | reticMid e =>
      simp [embedRaw, Fin.ext_iff, show k - 1 ≠ e.val by omega]

private theorem embedRaw_inj {k : ℕ} (hk : 2 ≤ k) (i j : Fin k) :
    Function.Injective (embedRaw hk i j) := by
  intro ur vr huv
  cases ur with
  | leaf m₁ =>
    cases vr with
    | leaf m₂ =>
      apply congrArg ForwardHistory.RawVertex.leaf
      rcases embedRaw_leaf_cases hk i j m₁ with
        ⟨_, hm₁, hE₁⟩ | ⟨_, hm₁, hE₁⟩ | ⟨_, _, hm₁, hE₁⟩ | ⟨_, _, hE₁⟩ <;>
      rcases embedRaw_leaf_cases hk i j m₂ with
        ⟨_, hm₂, hE₂⟩ | ⟨_, hm₂, hE₂⟩ | ⟨_, _, hm₂, hE₂⟩ | ⟨_, _, hE₂⟩ <;>
      rw [hE₁, hE₂] at huv <;> first
        | exact hm₁.trans hm₂.symm
        | exact Fin.castSucc_inj.mp (ForwardHistory.RawVertex.leaf.inj huv)
        | cases huv
    | root | branchNode _ | reticLeft _ | reticRight _ | reticMid _ =>
      exact absurd huv (embedRaw_leaf_ne_old hk i j m₁ fun _ hc ↦ by cases hc)
  | root =>
    cases vr with
    | root => rfl
    | leaf m₂ => exact absurd huv.symm (embedRaw_leaf_ne_old hk i j m₂ fun _ hc ↦ by cases hc)
    | branchNode _ | reticLeft _ | reticRight _ | reticMid _ => simp [embedRaw] at huv
  | branchNode _ | reticLeft _ | reticRight _ | reticMid _ =>
    cases vr with
    | leaf m₂ => exact absurd huv.symm (embedRaw_leaf_ne_old hk i j m₂ fun _ hc ↦ by cases hc)
    | root => simp only [embedRaw] at huv; cases huv
    | branchNode _ | reticLeft _ | reticRight _ | reticMid _ =>
      simp only [embedRaw, ForwardHistory.RawVertex.branchNode.injEq,
        ForwardHistory.RawVertex.reticLeft.injEq, ForwardHistory.RawVertex.reticRight.injEq,
        ForwardHistory.RawVertex.reticMid.injEq, Fin.ext_iff] at huv
      first | exact congrArg _ (Fin.ext huv) | cases huv

private theorem embedFV_inj {k : ℕ} (h : ForwardHistory k) (i j : Fin k) :
    Function.Injective (embedFV h i j) :=
  fun _ _ hEq ↦ Subtype.ext (embedRaw_inj h.two_le i j (congrArg Subtype.val hEq))

private theorem srcRaw_old_ne_top {k : ℕ} (h : ForwardHistory k) (m : Fin k)
    {u : ForwardHistory.RawVertex (k + 1)}
    (hu : (∃ e, u = .branchNode e ∧ e.val = k - 1) ∨
          (∃ e, u = .reticLeft e ∧ e.val = k - 1) ∨
          (∃ e, u = .reticRight e ∧ e.val = k - 1) ∨
          (∃ e, u = .reticMid e ∧ e.val = k - 1)) :
    ForwardHistory.srcRaw (k + 1) (h.extLineages m) ≠ some u := by
  have hk := h.two_le
  have hlt := h.extLineages_fst_lt m
  intro hc
  rw [srcRaw_eq] at hc
  split_ifs at hc with hr
  rcases hu with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;>
    cases hs : (h.extLineages m).2 <;> simp [hs, Fin.ext_iff] at hc <;> omega

private theorem srcRaw_embedFV_iff {k : ℕ} (h : ForwardHistory k) (i j : Fin k)
    {l : Lineage} (hl : l.1 < k - 1) (u : ForwardHistory.ForwardVertex h) :
    ForwardHistory.srcRaw (k + 1) l = some (embedFV h i j u).1 ↔
      ForwardHistory.srcRaw k l = some u.1 := by
  have hk := h.two_le
  have hl1 : l.1 < k + 1 - 1 := by omega
  have hne : l.1 ≠ k - 1 := by omega
  rw [srcRaw_eq, srcRaw_eq]
  dsimp only [embedFV]
  simp only [hl1, hl, ↓reduceDIte]
  rcases u with ⟨ur, _⟩
  cases ur with
  | root => cases l.2 <;> simp [embedRaw]
  | leaf m =>
    change _ = some (embedRaw hk i j (.leaf m)) ↔ _
    rcases embedRaw_leaf_cases hk i j m with
      ⟨_, _, hE⟩ | ⟨_, _, hE⟩ | ⟨_, _, _, hE⟩ | ⟨_, _, hE⟩ <;>
      rw [hE] <;> cases l.2 <;> simp [Fin.ext_iff, hne]
  | branchNode _ | reticLeft _ | reticRight _ | reticMid _ =>
    cases l.2 <;> simp [embedRaw, Fin.ext_iff]

private theorem embedFV_rawEdge {k : ℕ} (h : ForwardHistory k) (i j : Fin k)
    (u v : ForwardHistory.ForwardVertex h) :
    (ForwardHistory.step h (i, j)).rawEdge (embedFV h i j u).1 (embedFV h i j v).1 ↔
      h.rawEdge u.1 v.1 := by
  have hk := h.two_le
  rcases v with ⟨vr, hvr⟩
  have hp : ∀ (e : Fin (k - 1)) {l : Lineage}, l ∈ (h.events e).parents →
      (ForwardHistory.srcRaw (k + 1) l = some (embedFV h i j u).1 ↔
        ForwardHistory.srcRaw k l = some u.1) :=
    fun e {l} hl ↦ srcRaw_embedFV_iff h i j (Nat.lt_trans (h.event_parent_lt e hl) e.isLt) u
  cases vr with
  | root => rfl
  | leaf m =>
    have hstep :
        (ForwardHistory.step h (i, j)).rawEdge (embedFV h i j u).1
          (embedRaw hk i j (.leaf m)) ↔
        ForwardHistory.srcRaw (k + 1) (h.extLineages m) = some (embedFV h i j u).1 := by
      rcases embedRaw_leaf_cases hk i j m with
        ⟨rfl, rfl, hE⟩ | ⟨hij, rfl, hE⟩ | ⟨hij, _, rfl, hE⟩ | ⟨h1, h2, hE⟩ <;> rw [hE]
      · simp [rawEdge_branchNode]
      · simp [rawEdge_reticLeft, hij]
      · simp [rawEdge_reticRight, hij]
      · rw [rawEdge_leaf]
        by_cases hij : i = j
        · rcases hij with rfl; simp [h1 rfl]
        · simp [hij, (h2 hij).1, (h2 hij).2]
    exact hstep.trans ((srcRaw_embedFV_iff h i j (h.extLineages_fst_lt m) u).trans
      (rawEdge_leaf h u.1 m).symm.to_iff)
  | branchNode e =>
    dsimp only [embedFV, embedRaw]
    rw [rawEdge_branchNode, rawEdge_branchNode, ForwardHistory.events_step_lt h i j _ e.isLt]
    cases hev : h.events e with
    | initBranch =>
      rcases u with ⟨ur, _⟩
      cases ur with
      | root => simp
      | leaf m =>
        change embedRaw hk i j (.leaf m) = .root ↔ _
        rcases embedRaw_leaf_cases hk i j m with
          ⟨_, _, hE⟩ | ⟨_, _, hE⟩ | ⟨_, _, _, hE⟩ | ⟨_, _, hE⟩ <;> rw [hE] <;> simp
      | branchNode _ | reticLeft _ | reticRight _ | reticMid _ => simp
    | branch p => exact hp e (hev ▸ List.mem_singleton_self p)
    | retic _ _ => rfl
  | reticLeft e =>
    dsimp only [embedFV, embedRaw]
    rw [rawEdge_reticLeft, rawEdge_reticLeft, ForwardHistory.events_step_lt h i j _ e.isLt]
    cases hev : h.events e with
    | initBranch | branch _ => rfl
    | retic p1 _ => exact hp e (hev ▸ List.mem_cons_self)
  | reticRight e =>
    dsimp only [embedFV, embedRaw]
    rw [rawEdge_reticRight, rawEdge_reticRight, ForwardHistory.events_step_lt h i j _ e.isLt]
    cases hev : h.events e with
    | initBranch | branch _ => rfl
    | retic _ p2 => exact hp e (hev ▸ List.mem_cons_of_mem _ (List.mem_singleton_self _))
  | reticMid e =>
    change (ForwardHistory.step h (i, j)).rawEdge (embedRaw hk i j u.1)
        (.reticMid ⟨e.val, by omega⟩) ↔
      h.rawEdge u.1 (.reticMid e)
    rw [rawEdge_reticMid, rawEdge_reticMid, ForwardHistory.events_step_lt h i j _ e.isLt]
    have hne : k - 1 ≠ e.val := by omega
    suffices hlr :
        (embedRaw hk i j u.1 = .reticLeft ⟨e.val, by omega⟩ ∨
          embedRaw hk i j u.1 = .reticRight ⟨e.val, by omega⟩) ↔
        (u.1 = .reticLeft e ∨ u.1 = .reticRight e) by
      exact and_congr_right fun _ ↦ hlr
    rcases u with ⟨ur, _⟩
    cases ur with
    | root | branchNode _ | reticMid _ => simp [embedRaw]
    | reticLeft _ | reticRight _ => simp [embedRaw, Fin.ext_iff]
    | leaf m =>
      rcases embedRaw_leaf_cases hk i j m with
        ⟨_, _, hE⟩ | ⟨_, _, hE⟩ | ⟨_, _, _, hE⟩ | ⟨_, _, hE⟩ <;>
        rw [hE] <;> simp [Fin.ext_iff, hne]

private theorem exists_embedFV_of_rank_lt {k : ℕ} (h : ForwardHistory k) (i j : Fin k)
    (e : Fin (k - 1)) (z : ForwardHistory.ForwardVertex (ForwardHistory.step h (i, j)))
    (hz : ForwardHistory.vertexEventRank z = some ⟨e.val, by have := h.two_le; omega⟩) :
    ∃ u : ForwardHistory.ForwardVertex h,
      ForwardHistory.vertexEventRank u = some e ∧ embedFV h i j u = z := by
  rcases z with ⟨zr, hzr⟩
  have hv : ∀ e' : Fin k, e'.val = e.val → (ForwardHistory.step h (i, j)).events e' = h.events e :=
    fun e' hq ↦ by
      rw [ForwardHistory.events_step_lt h i j e' (hq ▸ e.isLt),
        show (⟨e'.val, hq ▸ e.isLt⟩ : Fin (k - 1)) = e from Fin.ext hq]
  cases zr with
  | root => rw [ForwardHistory.vertexEventRank_root] at hz; cases hz
  | leaf _ => rw [ForwardHistory.vertexEventRank_leaf] at hz; cases hz
  | branchNode e' =>
    rw [ForwardHistory.vertexEventRank_branchNode] at hz
    have hq := congrArg Fin.val (Option.some.inj hz)
    refine ⟨⟨.branchNode e, ?_⟩, rfl, Subtype.ext (by simp [embedFV, embedRaw, Fin.ext_iff, hq])⟩
    rw [valid_branchNode] at hzr ⊢; rwa [← hv e' hq]
  | reticLeft e' =>
    rw [ForwardHistory.vertexEventRank_reticLeft] at hz
    have hq := congrArg Fin.val (Option.some.inj hz)
    refine ⟨⟨.reticLeft e, ?_⟩, rfl, Subtype.ext (by simp [embedFV, embedRaw, Fin.ext_iff, hq])⟩
    rw [valid_reticLeft] at hzr ⊢; rwa [← hv e' hq]
  | reticRight e' =>
    rw [ForwardHistory.vertexEventRank_reticRight] at hz
    have hq := congrArg Fin.val (Option.some.inj hz)
    refine ⟨⟨.reticRight e, ?_⟩, rfl, Subtype.ext (by simp [embedFV, embedRaw, Fin.ext_iff, hq])⟩
    rw [valid_reticRight] at hzr ⊢; rwa [← hv e' hq]
  | reticMid e' =>
    rw [ForwardHistory.vertexEventRank_reticMid] at hz
    have hq := congrArg Fin.val (Option.some.inj hz)
    refine ⟨⟨.reticMid e, ?_⟩, rfl, Subtype.ext (by simp [embedFV, embedRaw, Fin.ext_iff, hq])⟩
    rw [valid_reticMid] at hzr ⊢; rwa [← hv e' hq]

private theorem pullBackStepIso_of_embed {k : ℕ} (h₁ h₂ : ForwardHistory k) (i₁ j₁ i₂ j₂ : Fin k)
    (π₁₀ π₂₀ : Equiv.Perm (Fin k))
    (φ : (ForwardHistory.step h₁ (i₁, j₁)).toPhylogeneticNetwork.digraph.Iso
      (ForwardHistory.step h₂ (i₂, j₂)).toPhylogeneticNetwork.digraph)
    (hrank : ∀ v, ForwardHistory.vertexEventRank (φ v) = ForwardHistory.vertexEventRank v)
    (hleaf_emb : ∀ m : Fin k,
      φ (embedFV h₁ i₁ j₁ ⟨.leaf m, rfl⟩) =
        embedFV h₂ i₂ j₂ ⟨.leaf (π₂₀.symm (π₁₀ m)), rfl⟩) :
    RankedNetworkIso (h₁, π₁₀) (h₂, π₂₀) := by
  classical
  have hk := h₁.two_le
  have hroot : φ ⟨.root, rfl⟩ = ⟨.root, rfl⟩ := by
    have h0 : 0 < k := by omega
    have h0' : 0 < k - 1 := by omega
    have hv0 : (ForwardHistory.step h₁ (i₁, j₁)).isValidVertex (.branchNode ⟨0, h0⟩) = true := by
      rw [valid_branchNode, ForwardHistory.events_step_lt h₁ i₁ j₁ ⟨0, h0⟩ h0',
        (h₁.events_eq_initBranch_iff ⟨0, h0'⟩).mpr rfl]; rfl
    have hadj1 : (ForwardHistory.step h₁ (i₁, j₁)).toPhylogeneticNetwork.digraph.Adj
        ⟨.root, rfl⟩ ⟨.branchNode ⟨0, h0⟩, hv0⟩ := by
      rw [ForwardHistory.toPhylogeneticNetwork_adj, rawEdge_branchNode,
        ForwardHistory.events_step_lt h₁ i₁ j₁ ⟨0, h0⟩ h0',
        (h₁.events_eq_initBranch_iff ⟨0, h0'⟩).mpr rfl]
    have hadj : (ForwardHistory.step h₂ (i₂, j₂)).rawEdge
        (φ ⟨.root, rfl⟩).1 (φ ⟨.branchNode ⟨0, h0⟩, hv0⟩).1 :=
      (ForwardHistory.toPhylogeneticNetwork_adj _ _ _).mp
        ((φ.map_rel_iff (a := ⟨.root, rfl⟩) (b := ⟨.branchNode ⟨0, h0⟩, hv0⟩)).mpr hadj1)
    have hr0 : ForwardHistory.vertexEventRank (φ ⟨.branchNode ⟨0, h0⟩, hv0⟩) =
        some ⟨0, h0⟩ := hrank _
    rcases hφb : φ ⟨.branchNode ⟨0, h0⟩, hv0⟩ with ⟨br, hbr⟩
    rw [hφb] at hr0 hadj
    cases br with
    | root => rw [ForwardHistory.vertexEventRank_root] at hr0; cases hr0
    | leaf _ => rw [ForwardHistory.vertexEventRank_leaf] at hr0; cases hr0
    | branchNode _ =>
      rw [ForwardHistory.vertexEventRank_branchNode] at hr0
      obtain rfl := Option.some.inj hr0
      rw [rawEdge_branchNode, ForwardHistory.events_step_lt h₂ i₂ j₂ ⟨0, h0⟩ h0',
        (h₂.events_eq_initBranch_iff ⟨0, h0'⟩).mpr rfl] at hadj
      exact Subtype.ext hadj
    | reticLeft _ =>
      rw [ForwardHistory.vertexEventRank_reticLeft] at hr0
      obtain rfl := Option.some.inj hr0
      rw [valid_reticLeft, ForwardHistory.events_step_lt h₂ i₂ j₂ ⟨0, h0⟩ h0',
        (h₂.events_eq_initBranch_iff ⟨0, h0'⟩).mpr rfl] at hbr
      cases hbr
    | reticRight _ =>
      rw [ForwardHistory.vertexEventRank_reticRight] at hr0
      obtain rfl := Option.some.inj hr0
      rw [valid_reticRight, ForwardHistory.events_step_lt h₂ i₂ j₂ ⟨0, h0⟩ h0',
        (h₂.events_eq_initBranch_iff ⟨0, h0'⟩).mpr rfl] at hbr
      cases hbr
    | reticMid _ =>
      rw [ForwardHistory.vertexEventRank_reticMid] at hr0
      obtain rfl := Option.some.inj hr0
      rw [valid_reticMid, ForwardHistory.events_step_lt h₂ i₂ j₂ ⟨0, h0⟩ h0',
        (h₂.events_eq_initBranch_iff ⟨0, h0'⟩).mpr rfl] at hbr
      cases hbr
  have h_fwd : ∀ u : ForwardHistory.ForwardVertex h₁, ∃ w : ForwardHistory.ForwardVertex h₂,
      φ (embedFV h₁ i₁ j₁ u) = embedFV h₂ i₂ j₂ w ∧
      ForwardHistory.vertexEventRank w = ForwardHistory.vertexEventRank u := fun ⟨ur, hur⟩ ↦ by
    cases ur with
    | root => exact ⟨⟨.root, rfl⟩, by simpa [embedFV, embedRaw] using hroot, rfl⟩
    | leaf m => exact ⟨⟨.leaf (π₂₀.symm (π₁₀ m)), rfl⟩, hleaf_emb m, rfl⟩
    | branchNode e | reticLeft e | reticRight e | reticMid e =>
      have hev : ForwardHistory.vertexEventRank (φ (embedFV h₁ i₁ j₁ ⟨_, hur⟩)) =
          some ⟨e.val, by omega⟩ := by rw [hrank]; rfl
      obtain ⟨w, hwr, hwe⟩ := exists_embedFV_of_rank_lt h₂ i₂ j₂ e _ hev
      exact ⟨w, hwe.symm, hwr⟩
  have h_bwd : ∀ w : ForwardHistory.ForwardVertex h₂, ∃ u : ForwardHistory.ForwardVertex h₁,
      φ (embedFV h₁ i₁ j₁ u) = embedFV h₂ i₂ j₂ w := fun ⟨wr, hwr⟩ ↦ by
    cases wr with
    | root => exact ⟨⟨.root, rfl⟩, by simpa [embedFV, embedRaw] using hroot⟩
    | leaf m₂ =>
      exact ⟨⟨.leaf (π₁₀.symm (π₂₀ m₂)), rfl⟩, by simpa using hleaf_emb (π₁₀.symm (π₂₀ m₂))⟩
    | branchNode e | reticLeft e | reticRight e | reticMid e =>
      let z := φ.symm (embedFV h₂ i₂ j₂ ⟨_, hwr⟩)
      have hz : ForwardHistory.vertexEventRank z = some ⟨e.val, by omega⟩ := by
        have h' := (hrank z).symm; rw [show φ z = _ from φ.apply_symm_apply _] at h'; rw [h']; rfl
      obtain ⟨u, _, hue⟩ := exists_embedFV_of_rank_lt h₁ i₁ j₁ e z hz
      exact ⟨u, by rw [hue]; simp [z]⟩
  let toF : ForwardHistory.ForwardVertex h₁ → ForwardHistory.ForwardVertex h₂ :=
    fun u ↦ (h_fwd u).choose
  have htoF : ∀ u, embedFV h₂ i₂ j₂ (toF u) = φ (embedFV h₁ i₁ j₁ u) :=
    fun u ↦ (h_fwd u).choose_spec.1.symm
  let eIso := Equiv.ofBijective toF
    ⟨fun u₁ u₂ hEq ↦ embedFV_inj h₁ i₁ j₁ (φ.injective
      ((htoF u₁).symm.trans ((congrArg (embedFV h₂ i₂ j₂) hEq).trans (htoF u₂)))),
     fun w ↦ let ⟨u, hu⟩ := h_bwd w; ⟨u, embedFV_inj h₂ i₂ j₂ ((htoF u).trans hu)⟩⟩
  refine ⟨⟨eIso, fun {u v} ↦ ?_⟩, fun i ↦ ?_, fun u ↦ (h_fwd u).choose_spec.2⟩
  · simp only [ForwardHistory.toPhylogeneticNetwork_adj]
    rw [← embedFV_rawEdge h₂ i₂ j₂ (eIso u) (eIso v), ← embedFV_rawEdge h₁ i₁ j₁ u v]
    change (ForwardHistory.step h₂ (i₂, j₂)).rawEdge (embedFV h₂ i₂ j₂ (toF u)).1
      (embedFV h₂ i₂ j₂ (toF v)).1 ↔ _
    rw [htoF u, htoF v]
    simpa only [ForwardHistory.toPhylogeneticNetwork_adj] using
      φ.map_rel_iff (a := embedFV h₁ i₁ j₁ u) (b := embedFV h₁ i₁ j₁ v)
  · apply embedFV_inj h₂ i₂ j₂
    change embedFV h₂ i₂ j₂ (toF ⟨.leaf (π₁₀.symm i), rfl⟩) = _
    rw [htoF, hleaf_emb]; simp

private theorem step_branch_leaf_adj {k : ℕ} (h : ForwardHistory k) (i : Fin k) (x : Fin (k + 1)) :
    (ForwardHistory.step h (i, i)).rawEdge
      (.branchNode ⟨k - 1, by have := h.two_le; omega⟩) (.leaf x) ↔
      x = Fin.castSucc i ∨ x = Fin.last k := by
  have hk := h.two_le
  rw [rawEdge_leaf]
  refine Fin.lastCases ?_ (fun m ↦ ?_) x
  · rw [ForwardHistory.extLineages_step_last, srcRaw_eq]
    simp [show k - 1 < k by omega, (Fin.castSucc_ne_last i).symm]
  · by_cases hmi : m = i
    · subst hmi
      rw [ForwardHistory.extLineages_step_castSucc, srcRaw_eq]
      simp [show k - 1 < k by omega]
    · rw [ForwardHistory.extLineages_step_castSucc]
      simp only [↓reduceIte, hmi, Fin.castSucc_inj, Fin.castSucc_ne_last, or_false, iff_false]
      exact srcRaw_old_ne_top h m (Or.inl ⟨⟨k - 1, by omega⟩, rfl, rfl⟩)

private theorem step_retic_leaf_adj {k : ℕ} (h : ForwardHistory k) {i j : Fin k} (hij : i ≠ j)
    (isRight : Bool) (x : Fin (k + 1)) :
    (ForwardHistory.step h (i, j)).rawEdge
      (if isRight then .reticRight ⟨k - 1, by have := h.two_le; omega⟩
       else .reticLeft ⟨k - 1, by have := h.two_le; omega⟩) (.leaf x) ↔
      x = Fin.castSucc (if isRight then j else i) := by
  have hk := h.two_le
  rw [rawEdge_leaf]
  refine Fin.lastCases ?_ (fun m ↦ ?_) x
  · rw [ForwardHistory.extLineages_step_last, srcRaw_eq]
    cases isRight <;>
      simp [hij, show k - 1 < k by omega, (Fin.castSucc_ne_last _).symm]
  · by_cases hmi : m = i
    · subst hmi
      rw [ForwardHistory.extLineages_step_castSucc, srcRaw_eq]
      cases isRight <;> simp [hij, show k - 1 < k by omega]
    · by_cases hmj : m = j
      · subst hmj
        rw [ForwardHistory.extLineages_step_castSucc, srcRaw_eq]
        cases isRight <;>
          simp [hij, Ne.symm hij, show k - 1 < k by omega]
      · rw [ForwardHistory.extLineages_step_castSucc]
        cases isRight <;>
          simp only [Bool.false_eq_true, ↓reduceIte, hij, hmi, hmj, Fin.castSucc_inj, iff_false] <;>
          exact srcRaw_old_ne_top h m
            (by first
              | exact Or.inr (Or.inl ⟨⟨k - 1, by omega⟩, rfl, rfl⟩)
              | exact Or.inr (Or.inr (Or.inl ⟨⟨k - 1, by omega⟩, rfl, rfl⟩)))

private theorem step_reticMid_leaf_adj {k : ℕ} (h : ForwardHistory k) {i j : Fin k} (hij : i ≠ j)
    (z : ForwardHistory.ForwardVertex (ForwardHistory.step h (i, j))) :
    (ForwardHistory.step h (i, j)).rawEdge
      (.reticMid ⟨k - 1, by have := h.two_le; omega⟩) z.1 ↔
      z = ⟨.leaf (Fin.last k), rfl⟩ := by
  have hk := h.two_le
  refine ⟨fun hadj ↦ ?_, fun hEq ↦ by
    rw [hEq, rawEdge_leaf, ForwardHistory.extLineages_step_last, srcRaw_eq]
    simp [hij, show k - 1 < k by omega]⟩
  have hrk := (ForwardHistory.step h (i, j)).rawEdge_rank_lt hadj
  rcases z with ⟨zr, _⟩
  cases zr with
  | root => rw [rawVertexRank_reticMid, rawVertexRank_root] at hrk; omega
  | branchNode e' =>
    have := e'.isLt
    rw [rawVertexRank_reticMid, rawVertexRank_branchNode] at hrk
    dsimp only at hrk; omega
  | reticLeft e' =>
    have := e'.isLt
    rw [rawVertexRank_reticMid, rawVertexRank_reticLeft] at hrk
    dsimp only at hrk; omega
  | reticRight e' =>
    have := e'.isLt
    rw [rawVertexRank_reticMid, rawVertexRank_reticRight] at hrk
    dsimp only at hrk; omega
  | reticMid e' =>
    have := e'.isLt
    rw [rawVertexRank_reticMid, rawVertexRank_reticMid] at hrk
    dsimp only at hrk; omega
  | leaf x =>
    apply Subtype.ext; apply congrArg ForwardHistory.RawVertex.leaf
    rw [rawEdge_leaf] at hadj
    refine Fin.lastCases (fun _ ↦ rfl) (fun m hm ↦ ?_) x hadj
    simp only [ForwardHistory.extLineages_step_castSucc, hij, ↓reduceIte] at hm
    by_cases hmi : m = i
    · rw [hmi, srcRaw_eq] at hm; simp [show k - 1 < k by omega] at hm
    by_cases hmj : m = j
    · rw [hmj, srcRaw_eq] at hm; simp [Ne.symm hij, show k - 1 < k by omega] at hm
    simp only [hmi, hmj, ↓reduceIte] at hm
    exact absurd hm (srcRaw_old_ne_top h m
      (Or.inr (Or.inr (Or.inr ⟨⟨k - 1, by omega⟩, rfl, rfl⟩))))

private theorem top_branchNode_val {m : ℕ} (h : ForwardHistory (m + 1)) (i : Fin (m + 1))
    (v : ForwardHistory.ForwardVertex (ForwardHistory.step h (i, i)))
    (hrv : ForwardHistory.vertexEventRank v = some (⟨m, by omega⟩ : Fin (m + 1))) :
    v.1 = .branchNode ⟨m, by omega⟩ := by
  have hk := h.two_le
  have hev : (ForwardHistory.step h (i, i)).events ⟨m, by omega⟩ = .branch (h.extLineages i) := by
    have h' : (⟨m, by omega⟩ : Fin (m + 1)) = ⟨(m + 1) - 1, by omega⟩ := rfl
    rw [h', ForwardHistory.events_step_last]; simp
  rcases v with ⟨vr, hvr⟩
  cases vr with
  | root => rw [ForwardHistory.vertexEventRank_root] at hrv; cases hrv
  | leaf _ => rw [ForwardHistory.vertexEventRank_leaf] at hrv; cases hrv
  | branchNode _ =>
    rw [ForwardHistory.vertexEventRank_branchNode] at hrv
    obtain rfl := Option.some.inj hrv; rfl
  | reticLeft _ =>
    rw [ForwardHistory.vertexEventRank_reticLeft] at hrv
    obtain rfl := Option.some.inj hrv
    rw [valid_reticLeft, hev] at hvr; cases hvr
  | reticRight _ =>
    rw [ForwardHistory.vertexEventRank_reticRight] at hrv
    obtain rfl := Option.some.inj hrv
    rw [valid_reticRight, hev] at hvr; cases hvr
  | reticMid _ =>
    rw [ForwardHistory.vertexEventRank_reticMid] at hrv
    obtain rfl := Option.some.inj hrv
    rw [valid_reticMid, hev] at hvr; cases hvr

private theorem step_branchStepCoords_iso {m : ℕ}
    (h₁ h₂ : ForwardHistory (m + 1)) (i₁ i₂ : Fin (m + 1))
    (π₁ π₂ : Equiv.Perm (Fin (m + 2)))
    (φ : (ForwardHistory.step h₁ (i₁, i₁)).toPhylogeneticNetwork.digraph.Iso
      (ForwardHistory.step h₂ (i₂, i₂)).toPhylogeneticNetwork.digraph)
    (hleaf_i : ∀ i : Fin (m + 2),
      φ ⟨.leaf (π₁.symm i), rfl⟩ = ⟨.leaf (π₂.symm i), rfl⟩)
    (hrank : ∀ v, ForwardHistory.vertexEventRank (φ v) = ForwardHistory.vertexEventRank v)
    (ih : ∀ π₁₀ π₂₀, RankedNetworkIso (h₁, π₁₀) (h₂, π₂₀) →
      forwardPairToRtcnCoords (h₁, π₁₀) = forwardPairToRtcnCoords (h₂, π₂₀)) :
    branchStepCoords h₁ π₁ i₁ (fun π₀ ↦ forwardPairToRtcnCoords (h₁, π₀)) =
      branchStepCoords h₂ π₂ i₂ (fun π₀ ↦ forwardPairToRtcnCoords (h₂, π₀)) := by
  have hk := h₁.two_le
  let τ : Equiv.Perm (Fin (m + 2)) := π₁.trans π₂.symm
  have hleaf : ∀ x : Fin (m + 2), φ ⟨.leaf x, rfl⟩ = ⟨.leaf (τ x), rfl⟩ := fun x ↦ by
    simpa [τ] using hleaf_i (π₁ x)
  have hπ_rel : ∀ x : Fin (m + 2), π₂ (τ x) = π₁ x := fun x ↦ by simp [τ]
  have hv1 : (ForwardHistory.step h₁ (i₁, i₁)).isValidVertex (.branchNode ⟨m, by omega⟩) =
    true := by
    rw [valid_branchNode]
    have h' : (⟨m, by omega⟩ : Fin (m + 1)) = ⟨(m + 1) - 1, by omega⟩ := rfl
    rw [h', ForwardHistory.events_step_last]; simp
  have hv2 : (ForwardHistory.step h₂ (i₂, i₂)).isValidVertex (.branchNode ⟨m, by omega⟩) =
    true := by
    rw [valid_branchNode]
    have h' : (⟨m, by omega⟩ : Fin (m + 1)) = ⟨(m + 1) - 1, by omega⟩ := rfl
    rw [h', ForwardHistory.events_step_last]; simp
  let vBr₁ : ForwardHistory.ForwardVertex (ForwardHistory.step h₁ (i₁, i₁)) :=
    ⟨.branchNode ⟨m, by omega⟩, hv1⟩
  have hφ_br : φ vBr₁ = ⟨.branchNode ⟨m, by omega⟩, hv2⟩ :=
    Subtype.ext (top_branchNode_val h₂ i₂ (φ vBr₁) (hrank vBr₁))
  have hchild_iff : ∀ x : Fin (m + 2),
      (x = Fin.castSucc i₁ ∨ x = Fin.last (m + 1)) ↔
      (τ x = Fin.castSucc i₂ ∨ τ x = Fin.last (m + 1)) := fun x ↦ by
    rw [← step_branch_leaf_adj h₁ i₁ x, ← step_branch_leaf_adj h₂ i₂ (τ x)]
    have hadj := φ.map_rel_iff (a := vBr₁) (b := ⟨.leaf x, rfl⟩)
    have h1' : (ForwardHistory.step h₂ (i₂, i₂)).rawEdge (.branchNode ⟨m, by omega⟩) (.leaf (τ x)) ↔
        (ForwardHistory.step h₁ (i₁, i₁)).rawEdge (.branchNode ⟨m, by omega⟩) (.leaf x) := by
      simpa only [ForwardHistory.toPhylogeneticNetwork_adj, hφ_br, hleaf x] using hadj
    exact h1'.symm
  have hlast := (hchild_iff (Fin.last (m + 1))).mp (Or.inr rfl)
  have hi₁ := (hchild_iff (Fin.castSucc i₁)).mp (Or.inl rfl)
  have hpair :
      (min (π₁ (Fin.castSucc i₁)) (π₁ (Fin.last (m + 1))),
       max (π₁ (Fin.castSucc i₁)) (π₁ (Fin.last (m + 1)))) =
      (min (π₂ (Fin.castSucc i₂)) (π₂ (Fin.last (m + 1))),
       max (π₂ (Fin.castSucc i₂)) (π₂ (Fin.last (m + 1)))) := by
    rw [← hπ_rel (Fin.castSucc i₁), ← hπ_rel (Fin.last (m + 1))]
    rcases hlast with hl | hl
    · have hi' : τ (Fin.castSucc i₁) = Fin.last (m + 1) :=
        hi₁.resolve_left fun hc ↦ Fin.castSucc_ne_last i₁ (τ.injective (hc.trans hl.symm))
      simp [hl, hi', min_comm, max_comm]
    · have hi' : τ (Fin.castSucc i₁) = Fin.castSucc i₂ :=
        hi₁.resolve_right fun hc ↦ Fin.castSucc_ne_last i₁ (τ.injective (hc.trans hl.symm))
      simp [hl, hi']
  have ha : min (π₁ (Fin.castSucc i₁)) (π₁ (Fin.last (m + 1))) =
      min (π₂ (Fin.castSucc i₂)) (π₂ (Fin.last (m + 1))) := congrArg Prod.fst hpair
  have hb : max (π₁ (Fin.castSucc i₁)) (π₁ (Fin.last (m + 1))) =
      max (π₂ (Fin.castSucc i₂)) (π₂ (Fin.last (m + 1))) := congrArg Prod.snd hpair
  have hbr_helper : ∀ (π : Equiv.Perm (Fin (m + 2))) (i : Fin (m + 1)),
      let u := π (Fin.castSucc i)
      let c := π (Fin.last (m + 1))
      let a := min u c
      let b := max u c
      let f : Fin (m + 1) → Fin (m + 2) := fun x ↦ if x = i then a else π (Fin.castSucc x)
      (∀ x, f x ≠ b) ∧ Function.Injective f := fun π i ↦ by
    have huc : π (Fin.castSucc i) ≠ π (Fin.last (m + 1)) :=
      fun hEq ↦ Fin.castSucc_ne_last i (π.injective hEq)
    have hab : min (π (Fin.castSucc i)) (π (Fin.last (m + 1))) <
        max (π (Fin.castSucc i)) (π (Fin.last (m + 1))) :=
      min_lt_max.mpr huc
    refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · dsimp only
      split_ifs with hxi
      · exact ne_of_lt hab
      · intro hEq
        have hne1 : π (Fin.castSucc x) ≠ π (Fin.castSucc i) :=
          fun h1 ↦ hxi (Fin.castSucc_inj.mp (π.injective h1))
        have hne2 : π (Fin.castSucc x) ≠ π (Fin.last (m + 1)) :=
          fun h2 ↦ Fin.castSucc_ne_last x (π.injective h2)
        rcases le_total (π (Fin.castSucc i)) (π (Fin.last (m + 1))) with hle | hle
        · rw [max_eq_right hle] at hEq; exact hne2 hEq
        · rw [max_eq_left hle] at hEq; exact hne1 hEq
    · dsimp only at hxy
      split_ifs at hxy with hxi hyi
      · exact hxi.trans hyi.symm
      · exfalso
        have hne1 : π (Fin.castSucc y) ≠ π (Fin.castSucc i) :=
          fun h1 ↦ hyi (Fin.castSucc_inj.mp (π.injective h1))
        have hne2 : π (Fin.castSucc y) ≠ π (Fin.last (m + 1)) :=
          fun h2 ↦ Fin.castSucc_ne_last y (π.injective h2)
        rcases le_total (π (Fin.castSucc i)) (π (Fin.last (m + 1))) with hle | hle
        · rw [min_eq_left hle] at hxy; exact hne1 hxy.symm
        · rw [min_eq_right hle] at hxy; exact hne2 hxy.symm
      · exfalso
        have hne1 : π (Fin.castSucc x) ≠ π (Fin.castSucc i) :=
          fun h1 ↦ hxi (Fin.castSucc_inj.mp (π.injective h1))
        have hne2 : π (Fin.castSucc x) ≠ π (Fin.last (m + 1)) :=
          fun h2 ↦ Fin.castSucc_ne_last x (π.injective h2)
        rcases le_total (π (Fin.castSucc i)) (π (Fin.last (m + 1))) with hle | hle
        · rw [min_eq_left hle] at hxy; exact hne1 hxy
        · rw [min_eq_right hle] at hxy; exact hne2 hxy
      · exact Fin.castSucc_inj.mp (π.injective hxy)
  let f₁ : Fin (m + 1) → Fin (m + 2) := fun x ↦
    if x = i₁ then min (π₁ (Fin.castSucc i₁)) (π₁ (Fin.last (m + 1))) else π₁ (Fin.castSucc x)
  let f₂ : Fin (m + 1) → Fin (m + 2) := fun x ↦
    if x = i₂ then min (π₂ (Fin.castSucc i₂)) (π₂ (Fin.last (m + 1))) else π₂ (Fin.castSucc x)
  let π₁₀ := contractPermAvoid (max (π₁ (Fin.castSucc i₁)) (π₁ (Fin.last (m + 1)))) f₁
    (hbr_helper π₁ i₁).1 (hbr_helper π₁ i₁).2
  let π₂₀ := contractPermAvoid (max (π₂ (Fin.castSucc i₂)) (π₂ (Fin.last (m + 1)))) f₂
    (hbr_helper π₂ i₂).1 (hbr_helper π₂ i₂).2
  dsimp only [branchStepCoords]
  congr 1
  · simp only [ha, hb]
  · change forwardPairToRtcnCoords (h₁, π₁₀) = forwardPairToRtcnCoords (h₂, π₂₀)
    let τ' : Equiv.Perm (Fin (m + 1)) := π₁₀.trans π₂₀.symm
    have hτ'_rel : ∀ x : Fin (m + 1), f₂ (τ' x) = f₁ x := fun x ↦ by
      have h1 := succAbove_contractPermAvoid
        (max (π₂ (Fin.castSucc i₂)) (π₂ (Fin.last (m + 1)))) f₂
        (hbr_helper π₂ i₂).1 (hbr_helper π₂ i₂).2 (τ' x)
      have h2 := succAbove_contractPermAvoid
        (max (π₁ (Fin.castSucc i₁)) (π₁ (Fin.last (m + 1)))) f₁
        (hbr_helper π₁ i₁).1 (hbr_helper π₁ i₁).2 x
      have hπ20 : π₂₀ (τ' x) = π₁₀ x := by simp [τ']
      change (max (π₂ (Fin.castSucc i₂)) (π₂ (Fin.last (m + 1)))).succAbove (π₂₀ (τ' x)) = _ at h1
      rw [hπ20, ← hb] at h1
      exact h1.symm.trans h2
    have hτ'i : τ' i₁ = i₂ := by
      by_contra hne
      have hr := hτ'_rel i₁
      dsimp only [f₁, f₂] at hr
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hne),
        ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc)] at hr
      have hne1 : π₂ (Fin.castSucc (τ' i₁)) ≠ π₂ (Fin.castSucc i₂) :=
        fun h1 ↦ hne (Fin.castSucc_inj.mp (π₂.injective h1))
      have hne2 : π₂ (Fin.castSucc (τ' i₁)) ≠ π₂ (Fin.last (m + 1)) :=
        fun h2 ↦ Fin.castSucc_ne_last (τ' i₁) (π₂.injective h2)
      rcases le_total (π₁ (Fin.castSucc i₁)) (π₁ (Fin.last (m + 1))) with hle | hle
      · rw [min_eq_left hle, ← hπ_rel (Fin.castSucc i₁)] at hr
        rcases hi₁ with hi' | hi'
        · rw [hi'] at hr; exact hne1 hr
        · rw [hi'] at hr; exact hne2 hr
      · rw [min_eq_right hle, ← hπ_rel (Fin.last (m + 1))] at hr
        rcases hlast with hl | hl
        · rw [hl] at hr; exact hne1 hr
        · rw [hl] at hr; exact hne2 hr
    refine ih π₁₀ π₂₀ (pullBackStepIso_of_embed h₁ h₂ i₁ i₁ i₂ i₂ π₁₀ π₂₀ φ hrank fun x ↦ ?_)
    change φ (embedFV h₁ i₁ i₁ ⟨.leaf x, rfl⟩) = embedFV h₂ i₂ i₂ ⟨.leaf (τ' x), rfl⟩
    by_cases hxi : x = i₁
    · subst hxi; rw [hτ'i]; simpa [embedFV, embedRaw, vBr₁] using hφ_br
    · have hτ'x : τ' x ≠ i₂ := fun hc ↦ hxi (τ'.injective (hc.trans hτ'i.symm))
      have hr := hτ'_rel x
      dsimp only [f₁, f₂] at hr
      rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc hτ'x),
        ite_eq_right_iff.mpr (fun hc ↦ absurd hc hxi), ← hπ_rel (Fin.castSucc x)] at hr
      have hcs : Fin.castSucc (τ' x) = τ (Fin.castSucc x) := π₂.injective hr
      simp [embedFV, embedRaw, hxi, hτ'x, hleaf x.castSucc, hcs]

private theorem step_reticStepCoords_iso {m : ℕ}
    (h₁ h₂ : ForwardHistory (m + 1)) {i₁ j₁ i₂ j₂ : Fin (m + 1)}
    (hij₁ : i₁ ≠ j₁) (hij₂ : i₂ ≠ j₂)
    (π₁ π₂ : Equiv.Perm (Fin (m + 2)))
    (φ : (ForwardHistory.step h₁ (i₁, j₁)).toPhylogeneticNetwork.digraph.Iso
      (ForwardHistory.step h₂ (i₂, j₂)).toPhylogeneticNetwork.digraph)
    (hleaf_i : ∀ i : Fin (m + 2),
      φ ⟨.leaf (π₁.symm i), rfl⟩ = ⟨.leaf (π₂.symm i), rfl⟩)
    (hrank : ∀ v, ForwardHistory.vertexEventRank (φ v) = ForwardHistory.vertexEventRank v)
    (ih : ∀ π₁₀ π₂₀, RankedNetworkIso (h₁, π₁₀) (h₂, π₂₀) →
      forwardPairToRtcnCoords (h₁, π₁₀) = forwardPairToRtcnCoords (h₂, π₂₀)) :
    reticStepCoords h₁ π₁ i₁ j₁ hij₁ (fun π₀ ↦ forwardPairToRtcnCoords (h₁, π₀)) =
      reticStepCoords h₂ π₂ i₂ j₂ hij₂ (fun π₀ ↦ forwardPairToRtcnCoords (h₂, π₀)) := by
  have hk := h₁.two_le
  let τ : Equiv.Perm (Fin (m + 2)) := π₁.trans π₂.symm
  have hleaf : ∀ x : Fin (m + 2), φ ⟨.leaf x, rfl⟩ = ⟨.leaf (τ x), rfl⟩ := fun x ↦ by
    simpa [τ] using hleaf_i (π₁ x)
  have hπ_rel : ∀ x : Fin (m + 2), π₂ (τ x) = π₁ x := fun x ↦ by simp [τ]
  let etop : Fin (m + 1) := ⟨m, by omega⟩
  have hr1 : ((ForwardHistory.step h₁ (i₁, j₁)).events etop).isRetic = true := by
    have h' : etop = ⟨(m + 1) - 1, by omega⟩ := rfl
    rw [h', ForwardHistory.events_step_last]; simp [hij₁]
  have hr2 : ((ForwardHistory.step h₂ (i₂, j₂)).events etop).isRetic = true := by
    have h' : etop = ⟨(m + 1) - 1, by omega⟩ := rfl
    rw [h', ForwardHistory.events_step_last]; simp [hij₂]
  let vL₁ : ForwardHistory.ForwardVertex (ForwardHistory.step h₁ (i₁, j₁)) := ⟨.reticLeft etop, hr1⟩
  let vR₁ : ForwardHistory.ForwardVertex (ForwardHistory.step h₁ (i₁, j₁)) :=
    ⟨.reticRight etop, hr1⟩
  let vM₁ : ForwardHistory.ForwardVertex (ForwardHistory.step h₁ (i₁, j₁)) := ⟨.reticMid etop, hr1⟩
  let vL₂ : ForwardHistory.ForwardVertex (ForwardHistory.step h₂ (i₂, j₂)) := ⟨.reticLeft etop, hr2⟩
  let vR₂ : ForwardHistory.ForwardVertex (ForwardHistory.step h₂ (i₂, j₂)) :=
    ⟨.reticRight etop, hr2⟩
  let vM₂ : ForwardHistory.ForwardVertex (ForwardHistory.step h₂ (i₂, j₂)) := ⟨.reticMid etop, hr2⟩
  have h_top₂ : ∀ w : ForwardHistory.ForwardVertex (ForwardHistory.step h₂ (i₂, j₂)),
      ForwardHistory.vertexEventRank w = some etop → w = vL₂ ∨ w = vR₂ ∨ w = vM₂ :=
    fun ⟨wr, hwr⟩ hrw ↦ by
      cases wr with
      | root => rw [ForwardHistory.vertexEventRank_root] at hrw; cases hrw
      | leaf _ => rw [ForwardHistory.vertexEventRank_leaf] at hrw; cases hrw
      | branchNode _ =>
        rw [ForwardHistory.vertexEventRank_branchNode] at hrw
        obtain rfl := Option.some.inj hrw
        rw [valid_branchNode] at hwr
        have h' : etop = ⟨(m + 1) - 1, by omega⟩ := rfl
        rw [h', ForwardHistory.events_step_last] at hwr
        simp [hij₂] at hwr
      | reticLeft _ =>
        rw [ForwardHistory.vertexEventRank_reticLeft] at hrw
        obtain rfl := Option.some.inj hrw
        exact Or.inl rfl
      | reticRight _ =>
        rw [ForwardHistory.vertexEventRank_reticRight] at hrw
        obtain rfl := Option.some.inj hrw
        exact Or.inr (Or.inl rfl)
      | reticMid _ =>
        rw [ForwardHistory.vertexEventRank_reticMid] at hrw
        obtain rfl := Option.some.inj hrw
        exact Or.inr (Or.inr rfl)
  have hφM : φ vM₁ = vM₂ := by
    have hadj₁ : (ForwardHistory.step h₁ (i₁, j₁)).toPhylogeneticNetwork.digraph.Adj vL₁ vM₁ := by
      rw [ForwardHistory.toPhylogeneticNetwork_adj, rawEdge_reticMid]; exact ⟨hr1, Or.inl rfl⟩
    have hrk := (ForwardHistory.step h₂ (i₂, j₂)).rawEdge_rank_lt
      ((ForwardHistory.toPhylogeneticNetwork_adj _ _ _).mp
        ((φ.map_rel_iff (a := vL₁) (b := vM₁)).mpr hadj₁))
    rcases h_top₂ (φ vL₁) (hrank vL₁) with hL | hL | hL <;>
      rcases h_top₂ (φ vM₁) (hrank vM₁) with hM | hM | hM <;> first
      | exact hM
      | (rw [hL, hM] at hrk
         dsimp only [vL₂, vR₂, vM₂] at hrk
         simp only [rawVertexRank_reticLeft, rawVertexRank_reticRight, rawVertexRank_reticMid]
           at hrk
         omega)
  have hτ_last : τ (Fin.last (m + 1)) = Fin.last (m + 1) := by
    have hadj1 : (ForwardHistory.step h₁ (i₁, j₁)).toPhylogeneticNetwork.digraph.Adj
        vM₁ ⟨.leaf (Fin.last (m + 1)), rfl⟩ :=
      (ForwardHistory.toPhylogeneticNetwork_adj _ _ _).mpr
        ((step_reticMid_leaf_adj h₁ hij₁ ⟨.leaf (Fin.last (m + 1)), rfl⟩).mpr rfl)
    have hadj₂ : (ForwardHistory.step h₂ (i₂, j₂)).rawEdge
        vM₂.1 (.leaf (τ (Fin.last (m + 1)))) := by
      have h1 := (φ.map_rel_iff (a := vM₁) (b := ⟨.leaf (Fin.last (m + 1)), rfl⟩)).mpr hadj1
      rw [hφM, hleaf (Fin.last (m + 1))] at h1
      exact (ForwardHistory.toPhylogeneticNetwork_adj _ _ _).mp h1
    exact ForwardHistory.RawVertex.leaf.inj
      (congrArg Subtype.val
        ((step_reticMid_leaf_adj h₂ hij₂ ⟨.leaf (τ (Fin.last (m + 1))), rfl⟩).mp hadj₂))
  have hc : π₁ (Fin.last (m + 1)) = π₂ (Fin.last (m + 1)) := by
    rw [← hπ_rel (Fin.last (m + 1)), hτ_last]
  have hφ_neM : ∀ v : ForwardHistory.ForwardVertex (ForwardHistory.step h₁ (i₁, j₁)),
      v ≠ vM₁ → ForwardHistory.vertexEventRank (φ v) = some etop → φ v = vL₂ ∨ φ v = vR₂ :=
    fun v hne hrv ↦ (h_top₂ (φ v) hrv).imp_right fun h ↦
      h.resolve_right fun hM ↦ hne (φ.injective (hM.trans hφM.symm))
  have hφL_cases := hφ_neM vL₁ (by simp [vL₁, vM₁, Subtype.ext_iff]) (hrank vL₁)
  have hφR_cases := hφ_neM vR₁ (by simp [vR₁, vM₁, Subtype.ext_iff]) (hrank vR₁)
  have hLR₁_ne : vL₁ ≠ vR₁ := by simp [vL₁, vR₁, Subtype.ext_iff]
  have hadj1L : (ForwardHistory.step h₁ (i₁, j₁)).toPhylogeneticNetwork.digraph.Adj
      vL₁ ⟨.leaf i₁.castSucc, rfl⟩ := by
    rw [ForwardHistory.toPhylogeneticNetwork_adj]
    exact (step_retic_leaf_adj h₁ hij₁ false i₁.castSucc).mpr rfl
  have hadj1R : (ForwardHistory.step h₁ (i₁, j₁)).toPhylogeneticNetwork.digraph.Adj
      vR₁ ⟨.leaf j₁.castSucc, rfl⟩ := by
    rw [ForwardHistory.toPhylogeneticNetwork_adj]
    exact (step_retic_leaf_adj h₁ hij₁ true j₁.castSucc).mpr rfl
  have h_ij :
      (τ (Fin.castSucc i₁) = Fin.castSucc i₂ ∧ τ (Fin.castSucc j₁) = Fin.castSucc j₂) ∨
      (τ (Fin.castSucc i₁) = Fin.castSucc j₂ ∧ τ (Fin.castSucc j₁) = Fin.castSucc i₂) := by
    rcases hφL_cases with hφL | hφL
    · have hφR : φ vR₁ = vR₂ :=
        hφR_cases.resolve_left fun hc' ↦ hLR₁_ne (φ.injective (hφL.trans hc'.symm))
      have hadjL : (ForwardHistory.step h₂ (i₂, j₂)).rawEdge vL₂.1 (.leaf (τ i₁.castSucc)) := by
        have h1 := (φ.map_rel_iff (a := vL₁) (b := ⟨.leaf i₁.castSucc, rfl⟩)).mpr hadj1L
        rw [hφL, hleaf] at h1; exact (ForwardHistory.toPhylogeneticNetwork_adj _ _ _).mp h1
      have hadjR : (ForwardHistory.step h₂ (i₂, j₂)).rawEdge vR₂.1 (.leaf (τ j₁.castSucc)) := by
        have h1 := (φ.map_rel_iff (a := vR₁) (b := ⟨.leaf j₁.castSucc, rfl⟩)).mpr hadj1R
        rw [hφR, hleaf] at h1; exact (ForwardHistory.toPhylogeneticNetwork_adj _ _ _).mp h1
      exact Or.inl ⟨(step_retic_leaf_adj h₂ hij₂ false (τ i₁.castSucc)).mp hadjL,
        (step_retic_leaf_adj h₂ hij₂ true (τ j₁.castSucc)).mp hadjR⟩
    · have hφR : φ vR₁ = vL₂ :=
        hφR_cases.resolve_right fun hc' ↦ hLR₁_ne (φ.injective (hφL.trans hc'.symm))
      have hadjL : (ForwardHistory.step h₂ (i₂, j₂)).rawEdge vR₂.1 (.leaf (τ i₁.castSucc)) := by
        have h1 := (φ.map_rel_iff (a := vL₁) (b := ⟨.leaf i₁.castSucc, rfl⟩)).mpr hadj1L
        rw [hφL, hleaf] at h1; exact (ForwardHistory.toPhylogeneticNetwork_adj _ _ _).mp h1
      have hadjR : (ForwardHistory.step h₂ (i₂, j₂)).rawEdge vL₂.1 (.leaf (τ j₁.castSucc)) := by
        have h1 := (φ.map_rel_iff (a := vR₁) (b := ⟨.leaf j₁.castSucc, rfl⟩)).mpr hadj1R
        rw [hφR, hleaf] at h1; exact (ForwardHistory.toPhylogeneticNetwork_adj _ _ _).mp h1
      exact Or.inr ⟨(step_retic_leaf_adj h₂ hij₂ true (τ i₁.castSucc)).mp hadjL,
        (step_retic_leaf_adj h₂ hij₂ false (τ j₁.castSucc)).mp hadjR⟩
  have hp_ij :
      (min (π₁ (Fin.castSucc i₁)) (π₁ (Fin.castSucc j₁)),
       max (π₁ (Fin.castSucc i₁)) (π₁ (Fin.castSucc j₁))) =
      (min (π₂ (Fin.castSucc i₂)) (π₂ (Fin.castSucc j₂)),
       max (π₂ (Fin.castSucc i₂)) (π₂ (Fin.castSucc j₂))) := by
    rw [← hπ_rel (Fin.castSucc i₁), ← hπ_rel (Fin.castSucc j₁)]
    rcases h_ij with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, min_comm, max_comm]
  have ha : min (π₁ (Fin.castSucc i₁)) (π₁ (Fin.castSucc j₁)) =
      min (π₂ (Fin.castSucc i₂)) (π₂ (Fin.castSucc j₂)) := congrArg Prod.fst hp_ij
  have hb : max (π₁ (Fin.castSucc i₁)) (π₁ (Fin.castSucc j₁)) =
      max (π₂ (Fin.castSucc i₂)) (π₂ (Fin.castSucc j₂)) := congrArg Prod.snd hp_ij
  have havoid₁ : ∀ x : Fin (m + 1), π₁ (Fin.castSucc x) ≠ π₁ (Fin.last (m + 1)) :=
    fun x hEq ↦ Fin.castSucc_ne_last x (π₁.injective hEq)
  have hinj₁ : Function.Injective (fun x : Fin (m + 1) ↦ π₁ (Fin.castSucc x)) :=
    fun _ _ hEq ↦ Fin.castSucc_inj.mp (π₁.injective hEq)
  have havoid₂ : ∀ x : Fin (m + 1), π₂ (Fin.castSucc x) ≠ π₂ (Fin.last (m + 1)) :=
    fun x hEq ↦ Fin.castSucc_ne_last x (π₂.injective hEq)
  have hinj₂ : Function.Injective (fun x : Fin (m + 1) ↦ π₂ (Fin.castSucc x)) :=
    fun _ _ hEq ↦ Fin.castSucc_inj.mp (π₂.injective hEq)
  let π₁₀ := contractPermAvoid (π₁ (Fin.last (m + 1))) (fun x ↦ π₁ (Fin.castSucc x))
    havoid₁ hinj₁
  let π₂₀ := contractPermAvoid (π₂ (Fin.last (m + 1))) (fun x ↦ π₂ (Fin.castSucc x))
    havoid₂ hinj₂
  dsimp only [reticStepCoords]
  congr 1
  · simp only [ha, hb, hc]
  · change forwardPairToRtcnCoords (h₁, π₁₀) = forwardPairToRtcnCoords (h₂, π₂₀)
    let τ' : Equiv.Perm (Fin (m + 1)) := π₁₀.trans π₂₀.symm
    have hτ'_cs : ∀ x : Fin (m + 1), Fin.castSucc (τ' x) = τ (Fin.castSucc x) := fun x ↦ by
      have h1 := succAbove_contractPermAvoid (π₂ (Fin.last (m + 1)))
        (fun y ↦ π₂ (Fin.castSucc y)) havoid₂ hinj₂ (τ' x)
      have h2 := succAbove_contractPermAvoid (π₁ (Fin.last (m + 1)))
        (fun y ↦ π₁ (Fin.castSucc y)) havoid₁ hinj₁ x
      have hπ20 : π₂₀ (τ' x) = π₁₀ x := by simp [τ']
      change (π₂ (Fin.last (m + 1))).succAbove (π₂₀ (τ' x)) = _ at h1
      rw [hπ20, ← hc] at h1
      have hπ2_eq : π₂ (Fin.castSucc (τ' x)) = π₁ (Fin.castSucc x) := h1.symm.trans h2
      rw [← hπ_rel (Fin.castSucc x)] at hπ2_eq
      have hcs_eq := π₂.injective hπ2_eq
      have hne_last : τ (Fin.castSucc x) ≠ Fin.last (m + 1) := by
        intro hEq; rw [← hτ_last] at hEq
        exact Fin.castSucc_ne_last x (τ.injective hEq)
      rcases Fin.exists_castSucc_eq.mpr hne_last with ⟨y, hy⟩
      rw [← hy] at hcs_eq ⊢
      exact congrArg Fin.castSucc (Fin.castSucc_inj.mp hcs_eq)
    refine ih π₁₀ π₂₀ (pullBackStepIso_of_embed h₁ h₂ i₁ j₁ i₂ j₂ π₁₀ π₂₀ φ hrank fun x ↦ ?_)
    change φ (embedFV h₁ i₁ j₁ ⟨.leaf x, rfl⟩) = embedFV h₂ i₂ j₂ ⟨.leaf (τ' x), rfl⟩
    rcases hφL_cases with hφL | hφL
    · have hφR : φ vR₁ = vR₂ :=
        hφR_cases.resolve_left fun hc' ↦ hLR₁_ne (φ.injective (hφL.trans hc'.symm))
      have h1_cs : τ i₁.castSucc = i₂.castSucc := by
        have h1' := (φ.map_rel_iff (a := vL₁) (b := ⟨.leaf i₁.castSucc, rfl⟩)).mpr hadj1L
        rw [hφL, hleaf] at h1'
        exact (step_retic_leaf_adj h₂ hij₂ false (τ i₁.castSucc)).mp
          ((ForwardHistory.toPhylogeneticNetwork_adj _ _ _).mp h1')
      have h2_cs : τ j₁.castSucc = j₂.castSucc := by
        have h1' := (φ.map_rel_iff (a := vR₁) (b := ⟨.leaf j₁.castSucc, rfl⟩)).mpr hadj1R
        rw [hφR, hleaf] at h1'
        exact (step_retic_leaf_adj h₂ hij₂ true (τ j₁.castSucc)).mp
          ((ForwardHistory.toPhylogeneticNetwork_adj _ _ _).mp h1')
      have h1 : τ' i₁ = i₂ := Fin.castSucc_inj.mp ((hτ'_cs i₁).trans h1_cs)
      have h2 : τ' j₁ = j₂ := Fin.castSucc_inj.mp ((hτ'_cs j₁).trans h2_cs)
      by_cases hxi : x = i₁
      · rw [hxi, h1]; simpa [embedFV, embedRaw, hij₁, hij₂, vL₁, vL₂] using hφL
      · by_cases hxj : x = j₁
        · rw [hxj, h2]
          change φ (embedFV h₁ i₁ j₁ ⟨.leaf j₁, rfl⟩) = embedFV h₂ i₂ j₂ ⟨.leaf j₂, rfl⟩
          simpa [embedFV, embedRaw, hij₁, hij₂, Ne.symm hij₁, Ne.symm hij₂, vR₁, vR₂] using hφR
        · have hτ'i : τ' x ≠ i₂ := fun hc' ↦ hxi (τ'.injective (hc'.trans h1.symm))
          have hτ'j : τ' x ≠ j₂ := fun hc' ↦ hxj (τ'.injective (hc'.trans h2.symm))
          simp [embedFV, embedRaw, hij₁, hij₂, hxi, hxj, hτ'i, hτ'j, hleaf x.castSucc, hτ'_cs x]
    · have hφR : φ vR₁ = vL₂ :=
        hφR_cases.resolve_right fun hc' ↦ hLR₁_ne (φ.injective (hφL.trans hc'.symm))
      have h1_cs : τ i₁.castSucc = j₂.castSucc := by
        have h1' := (φ.map_rel_iff (a := vL₁) (b := ⟨.leaf i₁.castSucc, rfl⟩)).mpr hadj1L
        rw [hφL, hleaf] at h1'
        exact (step_retic_leaf_adj h₂ hij₂ true (τ i₁.castSucc)).mp
          ((ForwardHistory.toPhylogeneticNetwork_adj _ _ _).mp h1')
      have h2_cs : τ j₁.castSucc = i₂.castSucc := by
        have h1' := (φ.map_rel_iff (a := vR₁) (b := ⟨.leaf j₁.castSucc, rfl⟩)).mpr hadj1R
        rw [hφR, hleaf] at h1'
        exact (step_retic_leaf_adj h₂ hij₂ false (τ j₁.castSucc)).mp
          ((ForwardHistory.toPhylogeneticNetwork_adj _ _ _).mp h1')
      have h1 : τ' i₁ = j₂ := Fin.castSucc_inj.mp ((hτ'_cs i₁).trans h1_cs)
      have h2 : τ' j₁ = i₂ := Fin.castSucc_inj.mp ((hτ'_cs j₁).trans h2_cs)
      by_cases hxi : x = i₁
      · rw [hxi, h1]
        simpa [embedFV, embedRaw, hij₁, hij₂, Ne.symm hij₂, vL₁, vR₂] using hφL
      · by_cases hxj : x = j₁
        · rw [hxj, h2]
          change φ (embedFV h₁ i₁ j₁ ⟨.leaf j₁, rfl⟩) = embedFV h₂ i₂ j₂ ⟨.leaf i₂, rfl⟩
          simpa [embedFV, embedRaw, hij₁, hij₂, Ne.symm hij₁, vR₁, vL₂] using hφR
        · have hτ'i : τ' x ≠ i₂ := fun hc' ↦ hxj (τ'.injective (hc'.trans h2.symm))
          have hτ'j : τ' x ≠ j₂ := fun hc' ↦ hxi (τ'.injective (hc'.trans h1.symm))
          simp [embedFV, embedRaw, hij₁, hij₂, hxi, hxj, hτ'i, hτ'j, hleaf x.castSucc, hτ'_cs x]

private theorem forwardPairToRtcnCoords_eq_of_rankedNetworkIso_aux :
    ∀ {ℓ : ℕ} (h₁ h₂ : ForwardHistory ℓ) (π₁ π₂ : Equiv.Perm (Fin ℓ)),
      RankedNetworkIso (h₁, π₁) (h₂, π₂) →
      forwardPairToRtcnCoords (h₁, π₁) = forwardPairToRtcnCoords (h₂, π₂)
  | 0, h₁, _, _, _, _ => absurd h₁.two_le (by decide)
  | 1, h₁, _, _, _, _ => absurd h₁.two_le (by decide)
  | 2, .init, .init, _, _, _ => rfl
  | 2, .init, .step h' _, _, _, _ => absurd h'.two_le (by omega)
  | 2, .step h₁ _, .init, _, _, _ => absurd h₁.two_le (by omega)
  | 2, .step h₁ _, .step _ _, _, _, _ => absurd h₁.two_le (by omega)
  | m + 3, .step h₁ (i₁, j₁), .step h₂ (i₂, j₂), π₁, π₂, hxy => by
    rcases hxy with ⟨φ, hleaf_i, hrank⟩
    have hij_iff : i₁ = j₁ ↔ i₂ = j₂ := by
      let etop : Fin (m + 2) := ⟨m + 1, by omega⟩
      have het0 : ∀ (h : ForwardHistory (m + 2)) (i' j' : Fin (m + 2)), i' ≠ j' →
          (ForwardHistory.step h (i', j')).isValidVertex (.reticLeft etop) = true ∧
          (ForwardHistory.step h (i', j')).isValidVertex (.reticRight etop) = true :=
        fun h i' j' hn ↦ by
          rw [valid_reticLeft, valid_reticRight]
          have het' : etop = ⟨(m + 2) - 1, by omega⟩ := rfl
          rw [het', ForwardHistory.events_step_last]; simp [hn]
      constructor <;> rintro rfl <;> by_contra hn
      · have hL := top_branchNode_val h₁ i₁ (φ.symm ⟨.reticLeft etop, (het0 h₂ i₂ j₂ hn).1⟩)
          (by
            have h' := (hrank (φ.symm ⟨.reticLeft etop, (het0 h₂ i₂ j₂ hn).1⟩)).symm
            rw [φ.apply_symm_apply, ForwardHistory.vertexEventRank_reticLeft] at h'
            exact h')
        have hR := top_branchNode_val h₁ i₁ (φ.symm ⟨.reticRight etop, (het0 h₂ i₂ j₂ hn).2⟩)
          (by
            have h' := (hrank (φ.symm ⟨.reticRight etop, (het0 h₂ i₂ j₂ hn).2⟩)).symm
            rw [φ.apply_symm_apply, ForwardHistory.vertexEventRank_reticRight] at h'
            exact h')
        cases congrArg Subtype.val (φ.symm.injective (Subtype.ext (hL.trans hR.symm)))
      · have hL := top_branchNode_val h₂ i₂ (φ ⟨.reticLeft etop, (het0 h₁ i₁ j₁ hn).1⟩) (hrank _)
        have hR := top_branchNode_val h₂ i₂ (φ ⟨.reticRight etop, (het0 h₁ i₁ j₁ hn).2⟩) (hrank _)
        cases congrArg Subtype.val (φ.injective (Subtype.ext (hL.trans hR.symm)))
    by_cases hij₁ : i₁ = j₁
    · have hij₂ : i₂ = j₂ := hij_iff.mp hij₁
      subst hij₁; subst hij₂
      rw [forwardPairToRtcnCoords_step_eq, forwardPairToRtcnCoords_step_eq]
      exact step_branchStepCoords_iso h₁ h₂ i₁ i₂ π₁ π₂ φ hleaf_i hrank
        (fun π₁₀ π₂₀ hIso ↦
          forwardPairToRtcnCoords_eq_of_rankedNetworkIso_aux h₁ h₂ π₁₀ π₂₀ hIso)
    · have hij₂ : i₂ ≠ j₂ := fun hc ↦ hij₁ (hij_iff.mpr hc)
      rw [forwardPairToRtcnCoords_step_ne _ hij₁, forwardPairToRtcnCoords_step_ne _ hij₂]
      exact step_reticStepCoords_iso h₁ h₂ hij₁ hij₂ π₁ π₂ φ hleaf_i hrank
        (fun π₁₀ π₂₀ hIso ↦
          forwardPairToRtcnCoords_eq_of_rankedNetworkIso_aux h₁ h₂ π₁₀ π₂₀ hIso)
termination_by ℓ => ℓ

/-- `forwardPairToRtcnCoords` depends only on the ranked leaf-labeled network isomorphism class
`RankedNetworkIso x y`. -/
theorem forwardPairToRtcnCoords_eq_of_rankedNetworkIso {ℓ : ℕ}
    {x y : ForwardHistory ℓ × Equiv.Perm (Fin ℓ)} (hxy : RankedNetworkIso x y) :
    forwardPairToRtcnCoords x = forwardPairToRtcnCoords y :=
  forwardPairToRtcnCoords_eq_of_rankedNetworkIso_aux x.1 y.1 x.2 y.2 hxy

/-- `forwardPairToRtcnCoords` is invariant under the `(Fin (ℓ - 1) → Bool)` orientation-flip
action `flipAction`. -/
theorem forwardPairToRtcnCoords_flipAction {ℓ : ℕ} (σ : Fin (ℓ - 1) → Bool)
    (x : ForwardHistory ℓ × Equiv.Perm (Fin ℓ)) :
    forwardPairToRtcnCoords (flipAction σ x) = forwardPairToRtcnCoords x :=
  forwardPairToRtcnCoords_eq_of_rankedNetworkIso (rankedNetworkIso_flipAction σ x).symm

end Papers.arxiv_2105_10137
