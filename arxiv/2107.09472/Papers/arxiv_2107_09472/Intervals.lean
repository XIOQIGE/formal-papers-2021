module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Franceschino, David Pichardie,
   Jean-Pierre Talpin, "Verified Functional Programming of an Abstract Interpreter",
   arXiv:2107.09472, https://arxiv.org/abs/2107.09472, DOI:
   https://doi.org/10.1007/978-3-030-88806-0_6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Basic
public import Papers.arxiv_2107_09472.AbstractDomain

/-!
# Interval Abstract Domain: Forward, Backward, and Widening Operators

Formalizes Section 5 and Section 6.1.1 of Lucas Franceschino, David Pichardie, and Jean-Pierre
Talpin, *Verified Functional Programming of an Abstract Interpreter* (`arXiv:2107.09472`,
`main.tex:712-1100, 1178-1190`).

## Main definitions

* `Papers.arxiv_2107_09472.Itv'` and `Itv`: Nonempty and bottom-lifted closed intervals over
  `IntM M`, directly reusing Mathlib's `NonemptyInterval` and `Interval`.
* `Papers.arxiv_2107_09472.instAbsLatticeItv` and `instAdomItv`: Lattice, threshold widening
  `itvWiden`, cardinality measure `itvMeasure`, and abstract domain instances (`main.tex:771-817`).
* `Papers.arxiv_2107_09472.itvAdd`, `itvInv`, `itvSub`, `itvMul`, `itvEq`, `itvLt`, `itvAnd`,
  `itvOr`, `itvDiff`: Forward interval operators (`main.tex:845-977, 1040`).
* `Papers.arxiv_2107_09472.backwardAdd`, `backwardSub`, `backwardMul`, `backwardEq`,
  `backwardAnd`, `backwardOr`, `backwardLt`: Backward interval operators (`main.tex:1034-1098`).
* `Papers.arxiv_2107_09472.instNumAdomItv`: `NumAdom` instance for `Itv M`
  (`main.tex:1185-1190`).

## Main results

* `Papers.arxiv_2107_09472.lemma_min` and `lemma_mul`: Corner-product bounds for integer
  interval multiplication (`main.tex:933-941`).
* Soundness theorems for all forward operators (`itvAdd_sound`, `itvInv_sound`, `itvSub_sound`,
  `itvMul_sound`, `itvEq_sound`, `itvLt_sound`, `itvAnd_sound`, `itvOr_sound`, `itvDiff_sound`)
  and all backward operators (`backwardAdd_sound`, `backwardSub_sound`, `backwardMul_sound`,
  `backwardEq_sound`, `backwardAnd_sound`, `backwardOr_sound`, `backwardLt_sound`).
-/

public section

namespace Papers.arxiv_2107_09472

/-- Nonempty interval of machine integers (`itv'`, `main.tex:729`), reusing Mathlib's
`NonemptyInterval`. -/
abbrev Itv' (M : ℕ) : Type :=
  NonemptyInterval (IntM M)

/-- Bottom-lifted interval of machine integers (`itv`, `main.tex:729`), reusing Mathlib's
`Interval`. -/
abbrev Itv (M : ℕ) : Type :=
  Interval (IntM M)

/-- Decidable equality on `Itv M`. -/
instance instDecidableEqItv (M : ℕ) : DecidableEq (Itv M) :=
  inferInstanceAs (DecidableEq (Option (Itv' M)))

/-- Decidable order on `Itv M`. -/
instance instDecidableLEItv (M : ℕ) : DecidableLE (Itv M) :=
  fun x y ↦
    match x, y with
    | ⊥, _ => isTrue _root_.bot_le
    | some s, ⊥ => isFalse (WithBot.not_coe_le_bot s)
    | some s, some t =>
        decidable_of_iff (s ≤ t) Interval.coe_le_coe.symm

/-- Construct an interval `[x, y]` from unbounded integers, returning `⊥` if out of machine
bounds or if `x > y` (`mk`, `main.tex:751-752`). -/
def mkItv (M : ℕ) (x y : ℤ) : Itv M :=
  if hx : IntM.inbounds M x then
    if hy : IntM.inbounds M y then
      if hxy : x ≤ y then
        some ⟨⟨IntM.ofInbounds x hx, IntM.ofInbounds y hy⟩, by
          rw [IntM.le_iff, IntM.val_ofInbounds, IntM.val_ofInbounds]; exact hxy⟩
      else ⊥
    else ⊥
  else ⊥

theorem mkItv_eq_some {M : ℕ} {x y : ℤ} (hx : IntM.inbounds M x) (hy : IntM.inbounds M y)
    (hxy : x ≤ y) :
    mkItv M x y =
      (⟨⟨IntM.ofInbounds x hx, IntM.ofInbounds y hy⟩, by
        rw [IntM.le_iff, IntM.val_ofInbounds, IntM.val_ofInbounds]; exact hxy⟩ : Itv' M) := by
  simp [mkItv, hx, hy, hxy]
  rfl

theorem mem_mkItv {M : ℕ} {x y : ℤ} {z : IntM M} :
    z ∈ (mkItv M x y : Set (IntM M)) ↔
      IntM.inbounds M x ∧ IntM.inbounds M y ∧ x ≤ z.val ∧ z.val ≤ y := by
  by_cases hx : IntM.inbounds M x
  · by_cases hy : IntM.inbounds M y
    · by_cases hxy : x ≤ y
      · rw [mkItv_eq_some hx hy hxy]
        change IntM.ofInbounds x hx ≤ z ∧ z ≤ IntM.ofInbounds y hy ↔ _
        rw [IntM.le_iff, IntM.le_iff, IntM.val_ofInbounds, IntM.val_ofInbounds]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hx, hy, h1, h2⟩, fun ⟨_, _, h1, h2⟩ ↦ ⟨h1, h2⟩⟩
      · have hbot : mkItv M x y = ⊥ := by simp [mkItv, hx, hy, hxy]
        rw [hbot]
        simp only [Interval.coe_bot, Set.mem_empty_iff_false, false_iff]
        rintro ⟨_, _, h1, h2⟩
        exact hxy (h1.trans h2)
    · have hbot : mkItv M x y = ⊥ := by simp [mkItv, hx, hy]
      rw [hbot]
      simp [hy]
  · have hbot : mkItv M x y = ⊥ := by simp [mkItv, hx]
    rw [hbot]
    simp [hx]

/-- Cardinality of an interval (`itv_card`, `main.tex:753`). -/
def itvCard {M : ℕ} : Itv M → ℕ
  | ⊥ => 0
  | some s => (s.snd.val - s.fst.val + 1).toNat

theorem itvCard_strictMono {M : ℕ} : ∀ ⦃i j : Itv M⦄, i ≤ j → i ≠ j → itvCard i < itvCard j
  | ⊥, ⊥, _, hne => absurd rfl hne
  | ⊥, (s : Itv' M), _, _ => by
    change 0 < (s.snd.val - s.fst.val + 1).toNat
    have hle : s.fst.val ≤ s.snd.val := s.fst_le_snd
    omega
  | (s : Itv' M), ⊥, hle, _ => absurd hle (WithBot.not_coe_le_bot s)
  | (s : Itv' M), (t : Itv' M), hle, hne => by
    change (s.snd.val - s.fst.val + 1).toNat < (t.snd.val - t.fst.val + 1).toNat
    rw [Interval.coe_le_coe, NonemptyInterval.le_def] at hle
    have h1 : t.fst.val ≤ s.fst.val := hle.1
    have h2 : s.snd.val ≤ t.snd.val := hle.2
    have hs : s.fst.val ≤ s.snd.val := s.fst_le_snd
    have ht : t.fst.val ≤ t.snd.val := t.fst_le_snd
    have hneq : s.fst.val ≠ t.fst.val ∨ s.snd.val ≠ t.snd.val := by
      by_contra h
      push Not at h
      apply hne
      congr 1
      ext
      · exact h.1
      · exact h.2
    omega

theorem itvCard_lt_sizeIntM {M : ℕ} (i : Itv M) : itvCard i < IntM.sizeIntM M := by
  rw [IntM.sizeIntM_eq]
  cases i with
  | none =>
    change 0 < 2 * M + 2
    omega
  | some s =>
    change (s.snd.val - s.fst.val + 1).toNat < 2 * M + 2
    have h1 := s.fst.lower_le
    have h2 := s.snd.le_upper
    have hs : s.fst.val ≤ s.snd.val := s.fst_le_snd
    omega

/-- Order measure on intervals using interval cardinality (`main.tex:817`). -/
def itvMeasure (M : ℕ) : OrderMeasure (Itv M) where
  rank := itvCard
  maxRank := IntM.sizeIntM M
  rank_strictMono := itvCard_strictMono
  rank_lt_max := itvCard_lt_sizeIntM

/-- Lattice instance for intervals (`lat_itv`, `main.tex:771-778`), reusing Mathlib's
`Interval.lattice` and `Interval.boundedOrder`. -/
instance instAbsLatticeItv (M : ℕ) : AbsLattice (Itv M) where
  join := (· ⊔ ·)
  meet := (· ⊓ ·)
  bot := ⊥
  top := ⊤
  le_join_left := fun _ _ ↦ _root_.le_sup_left
  le_join_right := fun _ _ ↦ _root_.le_sup_right
  meet_le_left := fun _ _ ↦ _root_.inf_le_left
  meet_le_right := fun _ _ ↦ _root_.inf_le_right
  bot_le := fun _ ↦ _root_.bot_le
  le_top := fun _ ↦ _root_.le_top

@[simp]
theorem absLattice_join_itv {M : ℕ} (x y : Itv M) : AbsLattice.join x y = x ⊔ y := by
  rfl

@[simp]
theorem absLattice_meet_itv {M : ℕ} (x y : Itv M) : AbsLattice.meet x y = x ⊓ y := by
  rfl

@[simp]
theorem absLattice_bot_itv (M : ℕ) : (AbsLattice.bot : Itv M) = ⊥ := by
  rfl

@[simp]
theorem absLattice_top_itv (M : ℕ) : (AbsLattice.top : Itv M) = ⊤ := by
  rfl

/-- Widening thresholds for `IntM M`, always containing `minIntM M` at the front and
`maxIntM M` at the end (`thresholds`, `main.tex:789`). -/
def thresholds (M : ℕ) : List (IntM M) :=
  let mids : List ℤ := [-64, -32, -16, -8, -4, 4, 8, 16, 32, 64]
  let validMids : List (IntM M) :=
    mids.filterMap (fun z ↦ if h : IntM.inbounds M z then some (IntM.ofInbounds z h) else none)
  IntM.minIntM M :: (validMids ++ [IntM.maxIntM M])

private def findFirstOr {M : ℕ} (p : IntM M → Bool) (fallback : IntM M) :
    List (IntM M) → IntM M
  | [] => fallback
  | x :: xs => if p x then x else findFirstOr p fallback xs

private theorem findFirstOr_spec {M : ℕ} (p : IntM M → Bool) (fallback : IntM M)
    (l : List (IntM M)) (hex : ∃ y ∈ l, p y = true) :
    p (findFirstOr p fallback l) = true := by
  induction l with
  | nil =>
    rcases hex with ⟨_, hy, _⟩
    cases hy
  | cons x xs ih =>
    unfold findFirstOr
    split_ifs with hx
    · exact hx
    · apply ih
      rcases hex with ⟨y, hy, hpy⟩
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact absurd hpy hx
      · exact ⟨y, hmem, hpy⟩

/-- Right widening bound jumping to the next threshold strictly above `b`
(`widen_bound_r`, `main.tex:790-791`). -/
def widenBoundR {M : ℕ} (b : IntM M) : IntM M :=
  if b = IntM.maxIntM M then b
  else findFirstOr (fun u ↦ decide (b < u)) (IntM.maxIntM M) (thresholds M)

theorem widenBoundR_spec {M : ℕ} (b : IntM M) :
    b < widenBoundR b ∨ b = IntM.maxIntM M := by
  unfold widenBoundR
  split_ifs with h
  · exact Or.inr h
  · left
    have hlt : b < IntM.maxIntM M :=
      lt_of_le_of_ne (by rw [IntM.le_iff, IntM.val_maxIntM]; exact b.le_upper) h
    have hmem : IntM.maxIntM M ∈ thresholds M := by
      unfold thresholds
      simp
    have hfound := findFirstOr_spec (fun u ↦ decide (b < u)) (IntM.maxIntM M) (thresholds M)
      ⟨IntM.maxIntM M, hmem, decide_eq_true hlt⟩
    exact of_decide_eq_true hfound

theorem le_widenBoundR {M : ℕ} (b : IntM M) : b ≤ widenBoundR b := by
  rcases widenBoundR_spec b with h | h
  · exact le_of_lt h
  · simp [widenBoundR, h]

/-- Left widening bound jumping to the next threshold strictly below `b`
(`widen_bound_l`, `main.tex:792-793`). -/
def widenBoundL {M : ℕ} (b : IntM M) : IntM M :=
  if b = IntM.minIntM M then b
  else findFirstOr (fun u ↦ decide (u < b)) (IntM.minIntM M) (thresholds M).reverse

theorem widenBoundL_spec {M : ℕ} (b : IntM M) :
    widenBoundL b < b ∨ b = IntM.minIntM M := by
  unfold widenBoundL
  split_ifs with h
  · exact Or.inr h
  · left
    have hlt : IntM.minIntM M < b :=
      lt_of_le_of_ne (by rw [IntM.le_iff, IntM.val_minIntM]; exact b.lower_le) (Ne.symm h)
    have hmem : IntM.minIntM M ∈ (thresholds M).reverse := by
      rw [List.mem_reverse]
      unfold thresholds
      simp
    have hfound := findFirstOr_spec (fun u ↦ decide (u < b)) (IntM.minIntM M)
      (thresholds M).reverse ⟨IntM.minIntM M, hmem, decide_eq_true hlt⟩
    exact of_decide_eq_true hfound

theorem widenBoundL_le {M : ℕ} (b : IntM M) : widenBoundL b ≤ b := by
  rcases widenBoundL_spec b with h | h
  · exact le_of_lt h
  · simp [widenBoundL, h]

/-- Widening with thresholds on intervals (`widen`, `main.tex:794-797`). -/
def itvWiden {M : ℕ} (i j : Itv M) : Itv M :=
  match i, j with
  | none, x => x
  | x, none => x
  | some s, some t =>
      let lo := if s.fst ≤ t.fst then s.fst else widenBoundL t.fst
      let hi := if t.snd ≤ s.snd then s.snd else widenBoundR t.snd
      have hlo : lo ≤ s.fst := by
        dsimp only [lo]
        split_ifs with h
        · exact le_rfl
        · exact (widenBoundL_le t.fst).trans (le_of_not_ge h)
      have hhi : s.snd ≤ hi := by
        dsimp only [hi]
        split_ifs with h
        · exact le_rfl
        · exact (le_of_not_ge h).trans (le_widenBoundR t.snd)
      some ⟨⟨lo, hi⟩, hlo.trans (s.fst_le_snd.trans hhi)⟩

theorem le_itvWiden_left {M : ℕ} (i j : Itv M) : i ≤ itvWiden i j := by
  cases i with
  | none => exact bot_le
  | some s =>
    cases j with
    | none => exact le_rfl
    | some t =>
      change (s : Itv M) ≤ (⟨⟨_, _⟩, _⟩ : Itv' M)
      rw [Interval.coe_le_coe, NonemptyInterval.le_def]
      constructor
      · dsimp only
        split_ifs with h
        · exact le_rfl
        · exact (widenBoundL_le t.fst).trans (le_of_not_ge h)
      · dsimp only
        split_ifs with h
        · exact le_rfl
        · exact (le_of_not_ge h).trans (le_widenBoundR t.snd)

theorem le_itvWiden_right {M : ℕ} (i j : Itv M) : j ≤ itvWiden i j := by
  cases i with
  | none => exact le_rfl
  | some s =>
    cases j with
    | none => exact bot_le
    | some t =>
      change (t : Itv M) ≤ (⟨⟨_, _⟩, _⟩ : Itv' M)
      rw [Interval.coe_le_coe, NonemptyInterval.le_def]
      constructor
      · dsimp only
        split_ifs with h
        · exact h
        · exact widenBoundL_le t.fst
      · dsimp only
        split_ifs with h
        · exact h
        · exact le_widenBoundR t.snd

/-- Concretization of an interval as a set of machine integers (`itv_gamma`, `main.tex:814`). -/
abbrev itvGamma {M : ℕ} (i : Itv M) : Set (IntM M) :=
  (i : Set (IntM M))

/-- Abstract domain instance for intervals (`itv_adom`, `main.tex:815-817`). -/
instance instAdomItv (M : ℕ) : Adom (Itv M) (IntM M) where
  gamma := itvGamma
  gamma_mono := fun _ _ h ↦ Interval.coe_subset_coe.mpr h
  widen := itvWiden
  le_widen_left := le_itvWiden_left
  le_widen_right := le_itvWiden_right
  orderMeasure := itvMeasure M
  meet_law := fun x y ↦ by
    rw [absLattice_meet_itv]
    change (x : Set (IntM M)) ∩ (y : Set (IntM M)) ⊆ ((x ⊓ y : Itv M) : Set (IntM M))
    rw [Interval.coe_inf]
  bot_law := fun x ↦ by
    rw [absLattice_bot_itv]
    change x ∉ ((⊥ : Itv M) : Set (IntM M))
    simp
  top_law := fun x ↦ by
    rw [absLattice_top_itv]
    change x ∈ ((⊤ : Itv M) : Set (IntM M))
    simp

@[simp]
theorem adom_gamma_itv {M : ℕ} (i : Itv M) : Adom.gamma i = (i : Set (IntM M)) := by
  rfl

/-- Singleton interval constructor (`beta`, `main.tex:968`). -/
abbrev itvBeta {M : ℕ} (x : IntM M) : Itv M :=
  Interval.pure x

theorem mem_itvBeta {M : ℕ} (x : IntM M) : x ∈ Adom.gamma (itvBeta x) := by
  simp [itvBeta]

/-- Computable membership test for intervals (`itv_cgamma`, `main.tex:970`). -/
def itvCgamma {M : ℕ} (i : Itv M) (x : IntM M) : Bool :=
  match i with
  | none => false
  | some s => decide (s.fst ≤ x ∧ x ≤ s.snd)

theorem itvCgamma_iff {M : ℕ} (i : Itv M) (x : IntM M) :
    itvCgamma i x = true ↔ x ∈ Adom.gamma i := by
  cases i with
  | none =>
    change false = true ↔ x ∈ ((⊥ : Itv M) : Set (IntM M))
    simp
  | some s =>
    change decide (s.fst ≤ x ∧ x ≤ s.snd) = true ↔ x ∈ ((s : Itv M) : Set (IntM M))
    simp only [decide_eq_true_eq, Interval.coe_coe]
    rfl

private theorem itv_binop_sound_of_nonempty {M : ℕ} (op : IntM M → IntM M → IntM M)
    (f : Itv M → Itv M → Itv M)
    (h : ∀ (s t : Itv' M) (vx vy : IntM M),
      s.fst ≤ vx ∧ vx ≤ s.snd → t.fst ≤ vy ∧ vy ≤ t.snd →
      op vx vy ∈ Adom.gamma (f (some s) (some t))) :
    ∀ x y : Itv M, liftBinOp op (Adom.gamma x) (Adom.gamma y) ⊆ Adom.gamma (f x y) := by
  intro x y r hr
  rcases hr with ⟨vx, hvx, vy, hvy, rfl⟩
  cases x with
  | none =>
    change vx ∈ ((⊥ : Itv M) : Set (IntM M)) at hvx
    simp at hvx
  | some s =>
    cases y with
    | none =>
      change vy ∈ ((⊥ : Itv M) : Set (IntM M)) at hvy
      simp at hvy
    | some t => exact h s t vx vy hvx hvy

/-- Forward interval addition with overflow fallback to `⊤` (`itv_add`, `main.tex:845-848`). -/
def itvAdd {M : ℕ} (x y : Itv M) : Itv M :=
  match x, y with
  | some s, some t =>
      if IntM.addOverflows s.fst t.fst || IntM.addOverflows s.snd t.snd then
        ⊤
      else
        mkItv M (s.fst.val + t.fst.val) (s.snd.val + t.snd.val)
  | _, _ => ⊥

theorem itvAdd_sound {M : ℕ} (x y : Itv M) :
    liftBinOp IntM.nAdd (Adom.gamma x) (Adom.gamma y) ⊆ Adom.gamma (itvAdd x y) := by
  refine itv_binop_sound_of_nonempty IntM.nAdd itvAdd (fun s t vx vy hvx hvy ↦ ?_) x y
  dsimp only [itvAdd]
  split_ifs with hov
  · simp
  · simp only [Bool.or_eq_true, not_or, IntM.addOverflows_iff, not_not] at hov
    have hlo_in : IntM.inbounds M (s.fst.val + t.fst.val) := by
      rw [← IntM.wrapVal_eq_iff_inbounds, ← IntM.val_nAdd]
      exact hov.1.symm
    have hhi_in : IntM.inbounds M (s.snd.val + t.snd.val) := by
      rw [← IntM.wrapVal_eq_iff_inbounds, ← IntM.val_nAdd]
      exact hov.2.symm
    have hvx' : s.fst.val ≤ vx.val ∧ vx.val ≤ s.snd.val := hvx
    have hvy' : t.fst.val ≤ vy.val ∧ vy.val ≤ t.snd.val := hvy
    have hsum_in : IntM.inbounds M (vx.val + vy.val) := by
      rw [IntM.inbounds_iff] at hlo_in hhi_in ⊢
      omega
    have hval : (IntM.nAdd vx vy).val = vx.val + vy.val := by
      rw [IntM.val_nAdd]
      exact IntM.wrapVal_eq_self hsum_in
    rw [adom_gamma_itv, mem_mkItv]
    refine ⟨hlo_in, hhi_in, ?_, ?_⟩ <;> omega

/-- Interval negation (`itv_inv`, `main.tex:911-912`). -/
def itvInv {M : ℕ} : Itv M → Itv M
  | none => ⊥
  | some s =>
      some ⟨⟨IntM.negM s.snd, IntM.negM s.fst⟩, by
        rw [IntM.le_iff, IntM.val_negM, IntM.val_negM]
        have hle : s.fst.val ≤ s.snd.val := IntM.le_iff.mp s.fst_le_snd
        omega⟩

theorem itvInv_sound {M : ℕ} (i : Itv M) :
    setInverse (Adom.gamma i) ⊆ Adom.gamma (itvInv i) := by
  intro x hx
  cases i with
  | none =>
    rw [mem_setInverse] at hx
    change IntM.negM x ∈ ((⊥ : Itv M) : Set (IntM M)) at hx
    simp at hx
  | some s =>
    rw [mem_setInverse] at hx
    change s.fst.val ≤ (IntM.negM x).val ∧ (IntM.negM x).val ≤ s.snd.val at hx
    rw [IntM.val_negM] at hx
    change (IntM.negM s.snd).val ≤ x.val ∧ x.val ≤ (IntM.negM s.fst).val
    rw [IntM.val_negM, IntM.val_negM]
    omega

/-- Forward interval subtraction via `itvAdd` and `itvInv` (`itv_sub`, `main.tex:913`). -/
def itvSub {M : ℕ} (x y : Itv M) : Itv M :=
  itvAdd x (itvInv y)

theorem itvSub_sound {M : ℕ} (x y : Itv M) :
    liftBinOp IntM.nSub (Adom.gamma x) (Adom.gamma y) ⊆ Adom.gamma (itvSub x y) := by
  calc
    liftBinOp IntM.nSub (Adom.gamma x) (Adom.gamma y)
        ⊆ liftBinOp IntM.nAdd (Adom.gamma x) (setInverse (Adom.gamma y)) :=
          lemma_inv (Adom.gamma x) (Adom.gamma y)
    _ ⊆ liftBinOp IntM.nAdd (Adom.gamma x) (Adom.gamma (itvInv y)) :=
          Set.image2_subset_left (itvInv_sound y)
    _ ⊆ Adom.gamma (itvAdd x (itvInv y)) :=
          itvAdd_sound x (itvInv y)

/-- Lower corner-product bound (`lemma_min`, `main.tex:933-934`). -/
theorem lemma_min (a b c d x y : ℤ) (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    x * y ≥ a * c ∨ x * y ≥ a * d ∨ x * y ≥ b * c ∨ x * y ≥ b * d := by
  by_cases hyn : 0 ≤ y
  · have h1 : a * y ≤ x * y := Int.mul_le_mul_of_nonneg_right hx.1 hyn
    by_cases han : 0 ≤ a
    · exact Or.inl ((Int.mul_le_mul_of_nonneg_left hy.1 han).trans h1)
    · have ha' : 0 ≤ -a := by omega
      have h2 : (-a) * y ≤ (-a) * d := Int.mul_le_mul_of_nonneg_left hy.2 ha'
      have h3 : a * d ≤ a * y := by
        have := Int.neg_le_neg h2
        simpa [Int.neg_mul] using this
      exact Or.inr (Or.inl (h3.trans h1))
  · have hy' : 0 ≤ -y := by omega
    have h1 : x * (-y) ≤ b * (-y) := Int.mul_le_mul_of_nonneg_right hx.2 hy'
    have h1' : b * y ≤ x * y := by
      have := Int.neg_le_neg h1
      simpa [Int.mul_neg] using this
    by_cases hbn : 0 ≤ b
    · exact Or.inr (Or.inr (Or.inl ((Int.mul_le_mul_of_nonneg_left hy.1 hbn).trans h1')))
    · have hb' : 0 ≤ -b := by omega
      have h2 : (-b) * y ≤ (-b) * d := Int.mul_le_mul_of_nonneg_left hy.2 hb'
      have h3 : b * d ≤ b * y := by
        have := Int.neg_le_neg h2
        simpa [Int.neg_mul] using this
      exact Or.inr (Or.inr (Or.inr (h3.trans h1')))

/-- Both-sided corner-product bounds for interval multiplication (`lemma_mul`,
`main.tex:936-941`). -/
theorem lemma_mul (a b c d x y : ℤ) (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (min (a * c) (a * d)) (b * c)) (b * d) ≤ x * y ∧
      x * y ≤ max (max (max (a * c) (a * d)) (b * c)) (b * d) := by
  constructor
  · rcases lemma_min a b c d x y hx hy with h | h | h | h
    · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) h))
    · exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) h))
    · exact le_trans (min_le_left _ _) (le_trans (min_le_right _ _) h)
    · exact le_trans (min_le_right _ _) h
  · have hneg := lemma_min (-b) (-a) c d (-x) y ⟨by omega, by omega⟩ hy
    simp only [Int.neg_mul, ge_iff_le, Int.neg_le_neg_iff] at hneg
    rcases hneg with h | h | h | h
    · exact le_trans h (le_trans (le_max_right _ _) (le_max_left _ _))
    · exact le_trans h (le_max_right _ _)
    · exact le_trans h (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    · exact le_trans h (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))

/-- Forward interval multiplication with overflow fallback to `⊤` (`itv_mul`,
`main.tex:949-957`). -/
def itvMul {M : ℕ} (x y : Itv M) : Itv M :=
  match x, y with
  | some s, some t =>
      if IntM.mulOverflows s.fst t.fst || IntM.mulOverflows s.fst t.snd ||
          IntM.mulOverflows s.snd t.fst || IntM.mulOverflows s.snd t.snd then
        ⊤
      else
        let p1 := s.fst.val * t.fst.val
        let p2 := s.fst.val * t.snd.val
        let p3 := s.snd.val * t.fst.val
        let p4 := s.snd.val * t.snd.val
        mkItv M (min (min (min p1 p2) p3) p4) (max (max (max p1 p2) p3) p4)
  | _, _ => ⊥

theorem itvMul_sound {M : ℕ} (x y : Itv M) :
    liftBinOp IntM.nMul (Adom.gamma x) (Adom.gamma y) ⊆ Adom.gamma (itvMul x y) := by
  refine itv_binop_sound_of_nonempty IntM.nMul itvMul (fun s t vx vy hvx hvy ↦ ?_) x y
  dsimp only [itvMul]
  split_ifs with hov
  · simp
  · simp only [Bool.or_eq_true, not_or, IntM.mulOverflows_iff, not_not] at hov
    rcases hov with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hvx' : s.fst.val ≤ vx.val ∧ vx.val ≤ s.snd.val := hvx
    have hvy' : t.fst.val ≤ vy.val ∧ vy.val ≤ t.snd.val := hvy
    have hmul := lemma_mul s.fst.val s.snd.val t.fst.val t.snd.val vx.val vy.val hvx' hvy'
    let l := min (min (min (s.fst.val * t.fst.val) (s.fst.val * t.snd.val))
      (s.snd.val * t.fst.val)) (s.snd.val * t.snd.val)
    let u := max (max (max (s.fst.val * t.fst.val) (s.fst.val * t.snd.val))
      (s.snd.val * t.fst.val)) (s.snd.val * t.snd.val)
    have hl_in : IntM.inbounds M l := by
      rw [IntM.inbounds_iff] at h1 h2 h3 h4 ⊢
      omega
    have hu_in : IntM.inbounds M u := by
      rw [IntM.inbounds_iff] at h1 h2 h3 h4 ⊢
      omega
    have hprod_in : IntM.inbounds M (vx.val * vy.val) := by
      rw [IntM.inbounds_iff] at hl_in hu_in ⊢
      omega
    have hval : (IntM.nMul vx vy).val = vx.val * vy.val := by
      rw [IntM.val_nMul]
      exact IntM.wrapVal_eq_self hprod_in
    rw [adom_gamma_itv, mem_mkItv]
    refine ⟨hl_in, hu_in, ?_, ?_⟩ <;> omega

/-- Three-valued abstract boolean (`ubool`, `main.tex:971`). -/
inductive UBool : Type where
  | unk : UBool
  | tt : UBool
  | ff : UBool
  deriving DecidableEq

/-- Abstract truth-value classification of an interval (`itv_as_bool`, `main.tex:971-972`). -/
def itvAsBool {M : ℕ} (x : Itv M) : UBool :=
  if x = itvBeta 0 ∨ x = ⊥ then .ff
  else if itvCgamma x 0 then .unk
  else .tt

theorem eq_zero_of_itvAsBool_ff {M : ℕ} {x : Itv M} (hx : itvAsBool x = .ff)
    {v : IntM M} (hv : v ∈ Adom.gamma x) : v = 0 := by
  unfold itvAsBool at hx
  split_ifs at hx with h1 h2
  rcases h1 with rfl | rfl
  · simpa [itvBeta] using hv
  · change v ∈ ((⊥ : Itv M) : Set (IntM M)) at hv
    simp at hv

theorem ne_zero_of_itvAsBool_tt {M : ℕ} {x : Itv M} (hx : itvAsBool x = .tt)
    {v : IntM M} (hv : v ∈ Adom.gamma x) : v ≠ 0 := by
  unfold itvAsBool at hx
  split_ifs at hx with h1 h2
  intro hv0
  subst hv0
  exact h2 ((itvCgamma_iff x 0).mpr hv)

/-- Forward interval equality (`itv_eq`, `main.tex:969`). -/
def itvEq {M : ℕ} [NeZero M] (x y : Itv M) : Itv M :=
  match x, y with
  | some s, some t =>
      if s.fst = s.snd ∧ t.fst = t.snd ∧ s.fst = t.fst then itvBeta 1
      else if s.snd < t.fst ∨ t.snd < s.fst then itvBeta 0
      else mkItv M 0 1
  | _, _ => ⊥

theorem itvEq_sound {M : ℕ} [NeZero M] (x y : Itv M) :
    liftBinOp IntM.eqM (Adom.gamma x) (Adom.gamma y) ⊆ Adom.gamma (itvEq x y) := by
  refine itv_binop_sound_of_nonempty IntM.eqM itvEq (fun s t vx vy hvx hvy ↦ ?_) x y
  dsimp only [itvEq]
  split_ifs with h1 h2
  · have hvxy : vx = vy := by
      have hx : vx = s.fst := le_antisymm (h1.1 ▸ hvx.2) hvx.1
      have hy : vy = t.fst := le_antisymm (h1.2.1 ▸ hvy.2) hvy.1
      rw [hx, hy, h1.2.2]
    rw [IntM.eqM_of_eq hvxy]
    exact mem_itvBeta 1
  · have hne : vx ≠ vy := by
      intro heq
      subst heq
      rcases h2 with h2 | h2
      · exact not_lt_of_ge (hvy.1.trans hvx.2) h2
      · exact not_lt_of_ge (hvx.1.trans hvy.2) h2
    rw [IntM.eqM_of_ne hne]
    exact mem_itvBeta 0
  · rw [adom_gamma_itv, mem_mkItv]
    exact ⟨IntM.inbounds_zero M, IntM.inbounds_one M,
      (IntM.eqM_val_bounds vx vy).1, (IntM.eqM_val_bounds vx vy).2⟩

/-- Forward interval strict less-than (`itv_lt`, `main.tex:969`). -/
def itvLt {M : ℕ} [NeZero M] (x y : Itv M) : Itv M :=
  match x, y with
  | some s, some t =>
      if s.snd < t.fst then itvBeta 1
      else if t.snd ≤ s.fst then itvBeta 0
      else mkItv M 0 1
  | _, _ => ⊥

theorem itvLt_sound {M : ℕ} [NeZero M] (x y : Itv M) :
    liftBinOp IntM.ltM (Adom.gamma x) (Adom.gamma y) ⊆ Adom.gamma (itvLt x y) := by
  refine itv_binop_sound_of_nonempty IntM.ltM itvLt (fun s t vx vy hvx hvy ↦ ?_) x y
  dsimp only [itvLt]
  split_ifs with h1 h2
  · have hlt : vx < vy := lt_of_le_of_lt hvx.2 (lt_of_lt_of_le h1 hvy.1)
    rw [IntM.ltM_of_lt hlt]
    exact mem_itvBeta 1
  · have hnlt : ¬ vx < vy := not_lt_of_ge (hvy.2.trans (h2.trans hvx.1))
    rw [IntM.ltM_of_not_lt hnlt]
    exact mem_itvBeta 0
  · rw [adom_gamma_itv, mem_mkItv]
    exact ⟨IntM.inbounds_zero M, IntM.inbounds_one M,
      (IntM.ltM_val_bounds vx vy).1, (IntM.ltM_val_bounds vx vy).2⟩

/-- Forward interval logical conjunction (`itv_andi`, `main.tex:973-975`). -/
def itvAnd {M : ℕ} [NeZero M] (x y : Itv M) : Itv M :=
  match itvAsBool x, itvAsBool y with
  | .tt, .tt => itvBeta 1
  | .ff, _ => itvBeta 0
  | _, .ff => itvBeta 0
  | _, _ => mkItv M 0 1

theorem itvAnd_sound {M : ℕ} [NeZero M] (x y : Itv M) :
    liftBinOp IntM.andM (Adom.gamma x) (Adom.gamma y) ⊆ Adom.gamma (itvAnd x y) := by
  rintro r ⟨vx, hvx, vy, hvy, rfl⟩
  unfold itvAnd
  have h01 : IntM.andM vx vy ∈ Adom.gamma (mkItv M 0 1) := by
    rw [adom_gamma_itv, mem_mkItv]
    exact ⟨IntM.inbounds_zero M, IntM.inbounds_one M,
      (IntM.andM_val_bounds vx vy).1, (IntM.andM_val_bounds vx vy).2⟩
  cases hx : itvAsBool x <;> cases hy : itvAsBool y
  · exact h01
  · exact h01
  · have hvy0 : vy = 0 := eq_zero_of_itvAsBool_ff hy hvy
    rw [IntM.andM_eq_zero_iff.mpr (Or.inr hvy0)]
    exact mem_itvBeta 0
  · exact h01
  · have hvx0 : vx ≠ 0 := ne_zero_of_itvAsBool_tt hx hvx
    have hvy0 : vy ≠ 0 := ne_zero_of_itvAsBool_tt hy hvy
    rw [IntM.andM_of_ne_zero hvx0 hvy0]
    exact mem_itvBeta 1
  · have hvy0 : vy = 0 := eq_zero_of_itvAsBool_ff hy hvy
    rw [IntM.andM_eq_zero_iff.mpr (Or.inr hvy0)]
    exact mem_itvBeta 0
  · have hvx0 : vx = 0 := eq_zero_of_itvAsBool_ff hx hvx
    rw [IntM.andM_eq_zero_iff.mpr (Or.inl hvx0)]
    exact mem_itvBeta 0
  · have hvx0 : vx = 0 := eq_zero_of_itvAsBool_ff hx hvx
    rw [IntM.andM_eq_zero_iff.mpr (Or.inl hvx0)]
    exact mem_itvBeta 0
  · have hvx0 : vx = 0 := eq_zero_of_itvAsBool_ff hx hvx
    rw [IntM.andM_eq_zero_iff.mpr (Or.inl hvx0)]
    exact mem_itvBeta 0

/-- Forward interval logical disjunction (`itv_ori`, `main.tex:976`). -/
def itvOr {M : ℕ} [NeZero M] (x y : Itv M) : Itv M :=
  match itvAsBool x, itvAsBool y with
  | .tt, _ => itvBeta 1
  | _, .tt => itvBeta 1
  | .ff, .ff => itvBeta 0
  | _, _ => mkItv M 0 1

theorem itvOr_sound {M : ℕ} [NeZero M] (x y : Itv M) :
    liftBinOp IntM.orM (Adom.gamma x) (Adom.gamma y) ⊆ Adom.gamma (itvOr x y) := by
  rintro r ⟨vx, hvx, vy, hvy, rfl⟩
  unfold itvOr
  have h01 : IntM.orM vx vy ∈ Adom.gamma (mkItv M 0 1) := by
    rw [adom_gamma_itv, mem_mkItv]
    exact ⟨IntM.inbounds_zero M, IntM.inbounds_one M,
      (IntM.orM_val_bounds vx vy).1, (IntM.orM_val_bounds vx vy).2⟩
  cases hx : itvAsBool x <;> cases hy : itvAsBool y
  · exact h01
  · rw [IntM.orM_of_ne_zero_right (ne_zero_of_itvAsBool_tt hy hvy)]
    exact mem_itvBeta 1
  · exact h01
  · rw [IntM.orM_of_ne_zero_left (ne_zero_of_itvAsBool_tt hx hvx)]
    exact mem_itvBeta 1
  · rw [IntM.orM_of_ne_zero_left (ne_zero_of_itvAsBool_tt hx hvx)]
    exact mem_itvBeta 1
  · rw [IntM.orM_of_ne_zero_left (ne_zero_of_itvAsBool_tt hx hvx)]
    exact mem_itvBeta 1
  · exact h01
  · rw [IntM.orM_of_ne_zero_right (ne_zero_of_itvAsBool_tt hy hvy)]
    exact mem_itvBeta 1
  · rw [IntM.orM_eq_zero_iff.mpr
      ⟨eq_zero_of_itvAsBool_ff hx hvx, eq_zero_of_itvAsBool_ff hy hvy⟩]
    exact mem_itvBeta 0

/-- Interval set difference (`∖`, `main.tex:1040`). -/
def itvDiff {M : ℕ} (x y : Itv M) : Itv M :=
  match x, y with
  | none, _ => ⊥
  | i, none => i
  | some s, some t =>
      if t.fst ≤ s.fst ∧ s.snd ≤ t.snd then ⊥
      else if t.fst ≤ s.fst ∧ s.fst ≤ t.snd then mkItv M (t.snd.val + 1) s.snd.val
      else if t.fst ≤ s.snd ∧ s.snd ≤ t.snd then mkItv M s.fst.val (t.fst.val - 1)
      else (s : Itv M)

theorem itvDiff_sound {M : ℕ} (x y : Itv M) :
    Adom.gamma x \ Adom.gamma y ⊆ Adom.gamma (itvDiff x y) := by
  intro v ⟨hvx, hvy⟩
  cases x with
  | none =>
    change v ∈ ((⊥ : Itv M) : Set (IntM M)) at hvx
    simp at hvx
  | some s =>
    cases y with
    | none => exact hvx
    | some t =>
      change s.fst.val ≤ v.val ∧ v.val ≤ s.snd.val at hvx
      change ¬ (t.fst.val ≤ v.val ∧ v.val ≤ t.snd.val) at hvy
      dsimp only [itvDiff]
      split_ifs with h1 h2 h3
      · exfalso
        have h1a : t.fst.val ≤ s.fst.val := h1.1
        have h1b : s.snd.val ≤ t.snd.val := h1.2
        exact hvy ⟨by omega, by omega⟩
      · rw [adom_gamma_itv, mem_mkItv]
        have h2a : t.fst.val ≤ s.fst.val := h2.1
        have hvgt : t.snd.val < v.val := by omega
        have ht1 := t.snd.lower_le
        have hs2 := s.snd.le_upper
        refine ⟨IntM.inbounds_iff.mpr ⟨by omega, by omega⟩, s.snd.val_inbounds, by omega, hvx.2⟩
      · rw [adom_gamma_itv, mem_mkItv]
        have h3b : s.snd.val ≤ t.snd.val := h3.2
        have hvlt : v.val < t.fst.val := by omega
        have hs1 := s.fst.lower_le
        have ht2 := t.fst.le_upper
        refine ⟨s.fst.val_inbounds, IntM.inbounds_iff.mpr ⟨by omega, by omega⟩, hvx.1, by omega⟩
      · exact hvx

/-- Backward interval addition (`backward_add`, `main.tex:1034`). -/
def backwardAdd {M : ℕ} (x y r : Itv M) : Itv M × Itv M :=
  (x ⊓ itvSub r y, y ⊓ itvSub r x)

theorem backwardAdd_sound {M : ℕ} :
    IsSoundBackwardOp (IntM.nAdd (M := M)) (backwardAdd (M := M)) := by
  rw [isSoundBackwardOp_iff]
  intro xAbs yAbs rAbs x y hx hy hr
  have hx' : x ∈ Adom.gamma (itvSub rAbs yAbs) := by
    apply itvSub_sound rAbs yAbs
    exact ⟨IntM.nAdd x y, hr, y, hy, IntM.nSub_nAdd_cancel x y⟩
  have hy' : y ∈ Adom.gamma (itvSub rAbs xAbs) := by
    apply itvSub_sound rAbs xAbs
    refine ⟨IntM.nAdd x y, hr, x, hx, ?_⟩
    rw [IntM.nAdd_comm x y]
    exact IntM.nSub_nAdd_cancel y x
  exact ⟨Adom.meet_law xAbs (itvSub rAbs yAbs) ⟨hx, hx'⟩,
    Adom.meet_law yAbs (itvSub rAbs xAbs) ⟨hy, hy'⟩⟩

/-- Backward interval subtraction (`backward_sub`, `main.tex:1035`). -/
def backwardSub {M : ℕ} (x y r : Itv M) : Itv M × Itv M :=
  (x ⊓ itvAdd r y, y ⊓ itvSub x r)

theorem backwardSub_sound {M : ℕ} :
    IsSoundBackwardOp (IntM.nSub (M := M)) (backwardSub (M := M)) := by
  rw [isSoundBackwardOp_iff]
  intro xAbs yAbs rAbs x y hx hy hr
  have hx' : x ∈ Adom.gamma (itvAdd rAbs yAbs) := by
    apply itvAdd_sound rAbs yAbs
    exact ⟨IntM.nSub x y, hr, y, hy, IntM.nAdd_nSub_cancel x y⟩
  have hy' : y ∈ Adom.gamma (itvSub xAbs rAbs) := by
    apply itvSub_sound xAbs rAbs
    exact ⟨x, hx, IntM.nSub x y, hr, IntM.nSub_self_nSub x y⟩
  exact ⟨Adom.meet_law xAbs (itvAdd rAbs yAbs) ⟨hx, hx'⟩,
    Adom.meet_law yAbs (itvSub xAbs rAbs) ⟨hy, hy'⟩⟩

/-- Backward interval multiplication (`backward_mul`, `main.tex:1036-1037`). -/
def backwardMul {M : ℕ} [NeZero M] (x y r : Itv M) : Itv M × Itv M :=
  let h (i j : Itv M) : Itv M := if j = itvBeta 1 then i ⊓ r else i
  (h x y, h y x)

theorem backwardMul_sound {M : ℕ} [NeZero M] :
    IsSoundBackwardOp (IntM.nMul (M := M)) (backwardMul (M := M)) := by
  rw [isSoundBackwardOp_iff]
  intro xAbs yAbs rAbs x y hx hy hr
  unfold backwardMul
  constructor
  · dsimp only
    split_ifs with h1
    · subst h1
      have hy1 : y = 1 := by simpa [itvBeta] using hy
      subst hy1
      rw [IntM.nMul_one] at hr
      exact Adom.meet_law xAbs rAbs ⟨hx, hr⟩
    · exact hx
  · dsimp only
    split_ifs with h1
    · subst h1
      have hx1 : x = 1 := by simpa [itvBeta] using hx
      subst hx1
      rw [IntM.one_nMul] at hr
      exact Adom.meet_law yAbs rAbs ⟨hy, hr⟩
    · exact hy

/-- Backward interval equality (`backward_eq`, `main.tex:1038-1039`). -/
def backwardEq {M : ℕ} (x y r : Itv M) : Itv M × Itv M :=
  match itvAsBool r with
  | .tt => (x ⊓ y, x ⊓ y)
  | _ => (x, y)

theorem backwardEq_sound {M : ℕ} [NeZero M] :
    IsSoundBackwardOp (IntM.eqM (M := M)) (backwardEq (M := M)) := by
  rw [isSoundBackwardOp_iff]
  intro xAbs yAbs rAbs x y hx hy hr
  unfold backwardEq
  cases hrb : itvAsBool rAbs
  · exact ⟨hx, hy⟩
  · have hne : IntM.eqM x y ≠ 0 := ne_zero_of_itvAsBool_tt hrb hr
    have hxy : x = y := by
      by_contra h
      exact hne (IntM.eqM_eq_zero_iff.mpr h)
    subst hxy
    exact ⟨Adom.meet_law xAbs yAbs ⟨hx, hy⟩, Adom.meet_law xAbs yAbs ⟨hx, hy⟩⟩
  · exact ⟨hx, hy⟩

/-- Backward interval conjunction (`backward_and`, `main.tex:1041-1044`). -/
def backwardAnd {M : ℕ} (x y r : Itv M) : Itv M × Itv M :=
  match itvAsBool r, itvAsBool x, itvAsBool y with
  | .ff, .tt, _ => (x, y ⊓ itvBeta 0)
  | .ff, _, .tt => (x ⊓ itvBeta 0, y)
  | .tt, _, _ => (itvDiff x (itvBeta 0), itvDiff y (itvBeta 0))
  | _, _, _ => (x, y)

theorem backwardAnd_sound {M : ℕ} [NeZero M] :
    IsSoundBackwardOp (IntM.andM (M := M)) (backwardAnd (M := M)) := by
  rw [isSoundBackwardOp_iff]
  intro xAbs yAbs rAbs x y hx hy hr
  unfold backwardAnd
  cases hrb : itvAsBool rAbs
  · exact ⟨hx, hy⟩
  · have hne : IntM.andM x y ≠ 0 := ne_zero_of_itvAsBool_tt hrb hr
    have hxy : x ≠ 0 ∧ y ≠ 0 := by
      by_contra h
      have h0 : x = 0 ∨ y = 0 := by
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · by_cases hy0 : y = 0
          · exact Or.inr hy0
          · exact absurd ⟨hx0, hy0⟩ h
      exact hne (IntM.andM_eq_zero_iff.mpr h0)
    have hxn0 : x ∉ Adom.gamma (itvBeta (0 : IntM M)) := by simpa [itvBeta] using hxy.1
    have hyn0 : y ∉ Adom.gamma (itvBeta (0 : IntM M)) := by simpa [itvBeta] using hxy.2
    exact ⟨itvDiff_sound xAbs (itvBeta 0) ⟨hx, hxn0⟩,
      itvDiff_sound yAbs (itvBeta 0) ⟨hy, hyn0⟩⟩
  · have h0 : IntM.andM x y = 0 := eq_zero_of_itvAsBool_ff hrb hr
    have hxy : x = 0 ∨ y = 0 := IntM.andM_eq_zero_iff.mp h0
    cases hxb : itvAsBool xAbs <;> cases hyb : itvAsBool yAbs
    · exact ⟨hx, hy⟩
    · have hyn : y ≠ 0 := ne_zero_of_itvAsBool_tt hyb hy
      have hx0 : x = 0 := hxy.resolve_right hyn
      exact ⟨Adom.meet_law xAbs (itvBeta 0) ⟨hx, by rw [hx0]; exact mem_itvBeta 0⟩, hy⟩
    · exact ⟨hx, hy⟩
    · have hxn : x ≠ 0 := ne_zero_of_itvAsBool_tt hxb hx
      have hy0 : y = 0 := hxy.resolve_left hxn
      exact ⟨hx, Adom.meet_law yAbs (itvBeta 0) ⟨hy, by rw [hy0]; exact mem_itvBeta 0⟩⟩
    · have hxn : x ≠ 0 := ne_zero_of_itvAsBool_tt hxb hx
      have hy0 : y = 0 := hxy.resolve_left hxn
      exact ⟨hx, Adom.meet_law yAbs (itvBeta 0) ⟨hy, by rw [hy0]; exact mem_itvBeta 0⟩⟩
    · have hxn : x ≠ 0 := ne_zero_of_itvAsBool_tt hxb hx
      have hy0 : y = 0 := hxy.resolve_left hxn
      exact ⟨hx, Adom.meet_law yAbs (itvBeta 0) ⟨hy, by rw [hy0]; exact mem_itvBeta 0⟩⟩
    · exact ⟨hx, hy⟩
    · have hyn : y ≠ 0 := ne_zero_of_itvAsBool_tt hyb hy
      have hx0 : x = 0 := hxy.resolve_right hyn
      exact ⟨Adom.meet_law xAbs (itvBeta 0) ⟨hx, by rw [hx0]; exact mem_itvBeta 0⟩, hy⟩
    · exact ⟨hx, hy⟩

/-- Backward interval disjunction (`backward_or`, `main.tex:1045-1048`). -/
def backwardOr {M : ℕ} (x y r : Itv M) : Itv M × Itv M :=
  match itvAsBool r, itvAsBool x, itvAsBool y with
  | .tt, .ff, .unk => (x, itvDiff y (itvBeta 0))
  | .tt, .ff, .ff => (x, itvDiff y (itvBeta 0))
  | .tt, .unk, .ff => (itvDiff x (itvBeta 0), y)
  | .ff, _, .tt => (x ⊓ itvBeta 0, y ⊓ itvBeta 0)
  | .ff, .tt, _ => (x ⊓ itvBeta 0, y ⊓ itvBeta 0)
  | _, _, _ => (x, y)

theorem backwardOr_sound {M : ℕ} [NeZero M] :
    IsSoundBackwardOp (IntM.orM (M := M)) (backwardOr (M := M)) := by
  rw [isSoundBackwardOp_iff]
  intro xAbs yAbs rAbs x y hx hy hr
  unfold backwardOr
  cases hrb : itvAsBool rAbs
  · exact ⟨hx, hy⟩
  · have hne : IntM.orM x y ≠ 0 := ne_zero_of_itvAsBool_tt hrb hr
    have hxy : x ≠ 0 ∨ y ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (IntM.orM_eq_zero_iff.mpr h)
    cases hxb : itvAsBool xAbs <;> cases hyb : itvAsBool yAbs
    · exact ⟨hx, hy⟩
    · exact ⟨hx, hy⟩
    · have hy0 : y = 0 := eq_zero_of_itvAsBool_ff hyb hy
      have hxn : x ≠ 0 := hxy.resolve_right (not_not.mpr hy0)
      have hxn0 : x ∉ Adom.gamma (itvBeta (0 : IntM M)) := by simpa [itvBeta] using hxn
      exact ⟨itvDiff_sound xAbs (itvBeta 0) ⟨hx, hxn0⟩, hy⟩
    · exact ⟨hx, hy⟩
    · exact ⟨hx, hy⟩
    · exact ⟨hx, hy⟩
    · have hx0 : x = 0 := eq_zero_of_itvAsBool_ff hxb hx
      have hyn : y ≠ 0 := hxy.resolve_left (not_not.mpr hx0)
      have hyn0 : y ∉ Adom.gamma (itvBeta (0 : IntM M)) := by simpa [itvBeta] using hyn
      exact ⟨hx, itvDiff_sound yAbs (itvBeta 0) ⟨hy, hyn0⟩⟩
    · exact ⟨hx, hy⟩
    · have hx0 : x = 0 := eq_zero_of_itvAsBool_ff hxb hx
      have hyn : y ≠ 0 := hxy.resolve_left (not_not.mpr hx0)
      have hyn0 : y ∉ Adom.gamma (itvBeta (0 : IntM M)) := by simpa [itvBeta] using hyn
      exact ⟨hx, itvDiff_sound yAbs (itvBeta 0) ⟨hy, hyn0⟩⟩
  · have h0 : IntM.orM x y = 0 := eq_zero_of_itvAsBool_ff hrb hr
    have hxy : x = 0 ∧ y = 0 := IntM.orM_eq_zero_iff.mp h0
    have hboth : x ∈ Adom.gamma (xAbs ⊓ itvBeta 0) ∧ y ∈ Adom.gamma (yAbs ⊓ itvBeta 0) :=
      ⟨Adom.meet_law xAbs (itvBeta 0) ⟨hx, by rw [hxy.1]; exact mem_itvBeta 0⟩,
       Adom.meet_law yAbs (itvBeta 0) ⟨hy, by rw [hxy.2]; exact mem_itvBeta 0⟩⟩
    cases hxb : itvAsBool xAbs <;> cases hyb : itvAsBool yAbs
    · exact ⟨hx, hy⟩
    · exact hboth
    · exact ⟨hx, hy⟩
    · exact hboth
    · exact hboth
    · exact hboth
    · exact ⟨hx, hy⟩
    · exact hboth
    · exact ⟨hx, hy⟩

/-- Backward helper for `x < y` known to be true (`backward_lt_true`, `main.tex:1086-1088`). -/
def backwardLtTrue {M : ℕ} (x y : Itv M) : Itv M × Itv M :=
  match x, y with
  | none, _ => (x, y)
  | _, none => (x, y)
  | some s, some t =>
      (mkItv M s.fst.val (min s.snd.val (t.snd.val - 1)),
       mkItv M (max (s.fst.val + 1) t.fst.val) t.snd.val)

theorem backwardLtTrue_sound {M : ℕ} {xAbs yAbs : Itv M} {x y : IntM M}
    (hx : x ∈ Adom.gamma xAbs) (hy : y ∈ Adom.gamma yAbs) (hxy : x < y) :
    x ∈ Adom.gamma (backwardLtTrue xAbs yAbs).1 ∧
      y ∈ Adom.gamma (backwardLtTrue xAbs yAbs).2 := by
  cases xAbs with
  | none =>
    change x ∈ ((⊥ : Itv M) : Set (IntM M)) at hx
    simp at hx
  | some s =>
    cases yAbs with
    | none =>
      change y ∈ ((⊥ : Itv M) : Set (IntM M)) at hy
      simp at hy
    | some t =>
      change s.fst.val ≤ x.val ∧ x.val ≤ s.snd.val at hx
      change t.fst.val ≤ y.val ∧ y.val ≤ t.snd.val at hy
      rw [IntM.lt_iff] at hxy
      dsimp only [backwardLtTrue]
      constructor
      · rw [adom_gamma_itv, mem_mkItv]
        have hs2 := s.snd.le_upper
        have hx1 := x.lower_le
        refine ⟨s.fst.val_inbounds, IntM.inbounds_iff.mpr ⟨by omega, by omega⟩, hx.1, by omega⟩
      · rw [adom_gamma_itv, mem_mkItv]
        have ht1 := t.fst.lower_le
        have hy2 := y.le_upper
        refine ⟨IntM.inbounds_iff.mpr ⟨by omega, by omega⟩, t.snd.val_inbounds, by omega, hy.2⟩

/-- Check whether every element of `i` can be decremented by `1` without underflow
(`decrementable`, `main.tex:1089`). -/
def decrementable {M : ℕ} (i : Itv M) : Bool :=
  match i with
  | none => false
  | some s => decide (IntM.minIntM M < s.fst)

/-- Check whether every element of `i` can be incremented by `1` without overflow
(`incrementable`, `main.tex:1089`). -/
def incrementable {M : ℕ} (i : Itv M) : Bool :=
  match i with
  | none => false
  | some s => decide (s.snd < IntM.maxIntM M)

/-- Backward interval strict less-than (`backward_lt`, `main.tex:1090-1098`). -/
def backwardLt {M : ℕ} [NeZero M] (x y r : Itv M) : Itv M × Itv M :=
  match itvAsBool r with
  | .tt => backwardLtTrue x y
  | .ff =>
      if incrementable x then
        let (ry, rx) := backwardLtTrue y (itvAdd x (itvBeta 1))
        (itvSub rx (itvBeta 1), ry)
      else if decrementable y then
        let (ry, rx) := backwardLtTrue (itvSub y (itvBeta 1)) x
        (rx, itvAdd ry (itvBeta 1))
      else (x, y)
  | .unk => (x, y)

theorem backwardLt_sound {M : ℕ} [NeZero M] :
    IsSoundBackwardOp (IntM.ltM (M := M)) (backwardLt (M := M)) := by
  rw [isSoundBackwardOp_iff]
  intro xAbs yAbs rAbs x y hx hy hr
  unfold backwardLt
  cases hrb : itvAsBool rAbs
  · exact ⟨hx, hy⟩
  · have hne : IntM.ltM x y ≠ 0 := ne_zero_of_itvAsBool_tt hrb hr
    have hlt : x < y := by
      by_contra h
      exact hne (IntM.ltM_eq_zero_iff.mpr h)
    exact backwardLtTrue_sound hx hy hlt
  · have h0 : IntM.ltM x y = 0 := eq_zero_of_itvAsBool_ff hrb hr
    have hle : y ≤ x := le_of_not_gt (IntM.ltM_eq_zero_iff.mp h0)
    split_ifs with hinc hdec
    · cases xAbs with
      | none =>
        change x ∈ ((⊥ : Itv M) : Set (IntM M)) at hx
        simp at hx
      | some s =>
        have hs : s.snd.val < (M : ℤ) := by
          unfold incrementable at hinc
          simpa [IntM.lt_iff, IntM.val_maxIntM] using of_decide_eq_true hinc
        change s.fst.val ≤ x.val ∧ x.val ≤ s.snd.val at hx
        have hx1_in : IntM.inbounds M (x.val + 1) := by
          have := x.lower_le
          rw [IntM.inbounds_iff]
          omega
        have hx1_val : (IntM.nAdd x 1).val = x.val + 1 := by
          rw [IntM.val_nAdd, IntM.val_one]
          exact IntM.wrapVal_eq_self hx1_in
        have hx1_mem : IntM.nAdd x 1 ∈ Adom.gamma (itvAdd (s : Itv' M) (itvBeta 1)) :=
          itvAdd_sound (s : Itv' M) (itvBeta 1) ⟨x, hx, 1, mem_itvBeta 1, rfl⟩
        have hlt : y < IntM.nAdd x 1 := by
          rw [IntM.lt_iff, hx1_val]
          have : y.val ≤ x.val := hle
          omega
        have hback := backwardLtTrue_sound hy hx1_mem hlt
        refine ⟨?_, hback.1⟩
        exact itvSub_sound (backwardLtTrue yAbs (itvAdd (s : Itv' M) (itvBeta 1))).2 (itvBeta 1)
          ⟨IntM.nAdd x 1, hback.2, 1, mem_itvBeta 1, IntM.nSub_nAdd_cancel x 1⟩
    · cases yAbs with
      | none =>
        change y ∈ ((⊥ : Itv M) : Set (IntM M)) at hy
        simp at hy
      | some t =>
        have ht : -(M : ℤ) < t.fst.val := by
          unfold decrementable at hdec
          simpa [IntM.lt_iff, IntM.val_minIntM] using of_decide_eq_true hdec
        change t.fst.val ≤ y.val ∧ y.val ≤ t.snd.val at hy
        have hy1_in : IntM.inbounds M (y.val - 1) := by
          have := y.le_upper
          rw [IntM.inbounds_iff]
          omega
        have hy1_val : (IntM.nSub y 1).val = y.val - 1 := by
          rw [IntM.val_nSub, IntM.val_one]
          exact IntM.wrapVal_eq_self hy1_in
        have hy1_mem : IntM.nSub y 1 ∈ Adom.gamma (itvSub (t : Itv' M) (itvBeta 1)) :=
          itvSub_sound (t : Itv' M) (itvBeta 1) ⟨y, hy, 1, mem_itvBeta 1, rfl⟩
        have hlt : IntM.nSub y 1 < x := by
          rw [IntM.lt_iff, hy1_val]
          have : y.val ≤ x.val := hle
          omega
        have hback := backwardLtTrue_sound hy1_mem hx hlt
        refine ⟨hback.2, ?_⟩
        exact itvAdd_sound (backwardLtTrue (itvSub (t : Itv' M) (itvBeta 1)) xAbs).1 (itvBeta 1)
          ⟨IntM.nSub y 1, hback.1, 1, mem_itvBeta 1, IntM.nAdd_nSub_cancel y 1⟩
    · exact ⟨hx, hy⟩

/-- Worked example from Section 5.2 (`main.tex:1056-1065`): for every machine bound `M ≥ 15`,
refining `x = [0, M]` and `y = [5, 15]` under `x < y = false` (`r = [0, 0]`) yields
`([5, M], [5, 15])`. -/
theorem backwardLt_worked_example (M : ℕ) [NeZero M] (hM : 15 ≤ M) :
    backwardLt (mkItv M 0 M) (mkItv M 5 15) (itvBeta 0) =
      (mkItv M 5 M, mkItv M 5 15) := by
  have h0_in : IntM.inbounds M 0 := IntM.inbounds_zero M
  have h4_in : IntM.inbounds M 4 := IntM.inbounds_iff.mpr ⟨by omega, by omega⟩
  have h5_in : IntM.inbounds M 5 := IntM.inbounds_iff.mpr ⟨by omega, by omega⟩
  have h14_in : IntM.inbounds M 14 := IntM.inbounds_iff.mpr ⟨by omega, by omega⟩
  have h15_in : IntM.inbounds M 15 := IntM.inbounds_iff.mpr ⟨by omega, by omega⟩
  have hM_in : IntM.inbounds M M := IntM.inbounds_iff.mpr ⟨by omega, le_rfl⟩
  have hr_ff : itvAsBool (itvBeta (0 : IntM M)) = .ff := by
    unfold itvAsBool
    simp
  have hx_eq : mkItv M 0 M =
      (⟨⟨IntM.ofInbounds 0 h0_in, IntM.ofInbounds M hM_in⟩, by
        rw [IntM.le_iff, IntM.val_ofInbounds, IntM.val_ofInbounds]; omega⟩ : Itv' M) :=
    mkItv_eq_some h0_in hM_in (by omega)
  have hy_eq : mkItv M 5 15 =
      (⟨⟨IntM.ofInbounds 5 h5_in, IntM.ofInbounds 15 h15_in⟩, by
        rw [IntM.le_iff, IntM.val_ofInbounds, IntM.val_ofInbounds]; omega⟩ : Itv' M) :=
    mkItv_eq_some h5_in h15_in (by omega)
  have hnot_inc : incrementable (mkItv M 0 M) = false := by
    rw [hx_eq]
    change decide (IntM.ofInbounds M hM_in < IntM.maxIntM M) = false
    rw [decide_eq_false_iff_not, IntM.lt_iff, IntM.val_ofInbounds, IntM.val_maxIntM]
    omega
  have hdec : decrementable (mkItv M 5 15) = true := by
    rw [hy_eq]
    change decide (IntM.minIntM M < IntM.ofInbounds 5 h5_in) = true
    rw [decide_eq_true_eq, IntM.lt_iff, IntM.val_minIntM, IntM.val_ofInbounds]
    omega
  have hsub_y : itvSub (mkItv M 5 15) (itvBeta 1) = mkItv M 4 14 := by
    unfold itvSub
    rw [hy_eq]
    have hinv : itvInv (itvBeta (1 : IntM M)) =
        (⟨⟨IntM.negM 1, IntM.negM 1⟩, le_rfl⟩ : Itv' M) := rfl
    rw [hinv]
    change (if IntM.addOverflows (IntM.ofInbounds 5 h5_in) (IntM.negM 1) ||
        IntM.addOverflows (IntM.ofInbounds 15 h15_in) (IntM.negM 1) then ⊤
      else mkItv M ((IntM.ofInbounds 5 h5_in).val + (IntM.negM 1).val)
        ((IntM.ofInbounds 15 h15_in).val + (IntM.negM 1).val)) = mkItv M 4 14
    have hov1 : IntM.addOverflows (IntM.ofInbounds 5 h5_in) (IntM.negM 1) = false := by
      rw [Bool.eq_false_iff, ne_eq, IntM.addOverflows_iff, IntM.val_nAdd,
        IntM.val_ofInbounds, IntM.val_negM, IntM.val_one, not_not]
      exact (IntM.wrapVal_eq_self h4_in).symm
    have hov2 : IntM.addOverflows (IntM.ofInbounds 15 h15_in) (IntM.negM 1) = false := by
      rw [Bool.eq_false_iff, ne_eq, IntM.addOverflows_iff, IntM.val_nAdd,
        IntM.val_ofInbounds, IntM.val_negM, IntM.val_one, not_not]
      exact (IntM.wrapVal_eq_self h14_in).symm
    rw [hov1, hov2]
    simp [IntM.val_ofInbounds, IntM.val_negM, IntM.val_one]
  have hy4_eq : mkItv M 4 14 =
      (⟨⟨IntM.ofInbounds 4 h4_in, IntM.ofInbounds 14 h14_in⟩, by
        rw [IntM.le_iff, IntM.val_ofInbounds, IntM.val_ofInbounds]; omega⟩ : Itv' M) :=
    mkItv_eq_some h4_in h14_in (by omega)
  have hbt : backwardLtTrue (mkItv M 4 14) (mkItv M 0 M) = (mkItv M 4 14, mkItv M 5 M) := by
    conv_lhs => rw [hy4_eq, hx_eq]
    change (mkItv M (IntM.ofInbounds 4 h4_in).val
        (min (IntM.ofInbounds 14 h14_in).val ((IntM.ofInbounds M hM_in).val - 1)),
      mkItv M (max ((IntM.ofInbounds 4 h4_in).val + 1) (IntM.ofInbounds 0 h0_in).val)
        (IntM.ofInbounds M hM_in).val) = _
    simp only [IntM.val_ofInbounds]
    have hmin : min (14 : ℤ) ((M : ℤ) - 1) = 14 := by omega
    have hmax : max (4 + 1 : ℤ) 0 = 5 := by omega
    rw [hmin, hmax]
  have hadd_y : itvAdd (mkItv M 4 14) (itvBeta 1) = mkItv M 5 15 := by
    rw [hy4_eq]
    change (if IntM.addOverflows (IntM.ofInbounds 4 h4_in) 1 ||
        IntM.addOverflows (IntM.ofInbounds 14 h14_in) 1 then ⊤
      else mkItv M ((IntM.ofInbounds 4 h4_in).val + (1 : IntM M).val)
        ((IntM.ofInbounds 14 h14_in).val + (1 : IntM M).val)) = mkItv M 5 15
    have hov1 : IntM.addOverflows (IntM.ofInbounds 4 h4_in) 1 = false := by
      rw [Bool.eq_false_iff, ne_eq, IntM.addOverflows_iff, IntM.val_nAdd,
        IntM.val_ofInbounds, IntM.val_one, not_not]
      exact (IntM.wrapVal_eq_self h5_in).symm
    have hov2 : IntM.addOverflows (IntM.ofInbounds 14 h14_in) 1 = false := by
      rw [Bool.eq_false_iff, ne_eq, IntM.addOverflows_iff, IntM.val_nAdd,
        IntM.val_ofInbounds, IntM.val_one, not_not]
      exact (IntM.wrapVal_eq_self h15_in).symm
    rw [hov1, hov2]
    simp [IntM.val_ofInbounds, IntM.val_one]
  unfold backwardLt
  rw [hr_ff]
  dsimp only
  rw [hnot_inc, hdec, hsub_y, hbt, hadd_y]
  simp

/-- Numerical abstract domain instance for intervals (`itv_num_adom`, `main.tex:1185-1190`). -/
instance instNumAdomItv (M : ℕ) [NeZero M] : NumAdom M (Itv M) where
  cgamma := itvCgamma
  cgamma_iff := itvCgamma_iff
  abstractBinOp
    | .plus => itvAdd
    | .minus => itvSub
    | .mult => itvMul
    | .eq => itvEq
    | .lt => itvLt
    | .and => itvAnd
    | .or => itvOr
  abstractBinOp_sound
    | .plus => by simpa using itvAdd_sound (M := M)
    | .minus => by simpa using itvSub_sound (M := M)
    | .mult => by simpa using itvMul_sound (M := M)
    | .eq => by simpa using itvEq_sound (M := M)
    | .lt => by simpa using itvLt_sound (M := M)
    | .and => by simpa using itvAnd_sound (M := M)
    | .or => by simpa using itvOr_sound (M := M)
  backwardAbstractBinOp
    | .plus => backwardAdd
    | .minus => backwardSub
    | .mult => backwardMul
    | .eq => backwardEq
    | .lt => backwardLt
    | .and => backwardAnd
    | .or => backwardOr
  backwardAbstractBinOp_sound
    | .plus => by simpa using backwardAdd_sound (M := M)
    | .minus => by simpa using backwardSub_sound (M := M)
    | .mult => by simpa using backwardMul_sound (M := M)
    | .eq => by simpa using backwardEq_sound (M := M)
    | .lt => by simpa using backwardLt_sound (M := M)
    | .and => by simpa using backwardAnd_sound (M := M)
    | .or => by simpa using backwardOr_sound (M := M)
  gt0 := mkItv M 1 (M : ℤ)
  gt0_sound := fun x hx ↦ by
    rw [adom_gamma_itv, mem_mkItv]
    have hM := NeZero.ne M
    rw [IntM.lt_iff, IntM.val_zero] at hx
    exact ⟨IntM.inbounds_one M, IntM.inbounds_iff.mpr ⟨by omega, le_rfl⟩, by omega, x.le_upper⟩
  lt0 := mkItv M (-(M : ℤ)) (-1)
  lt0_sound := fun x hx ↦ by
    rw [adom_gamma_itv, mem_mkItv]
    have hM := NeZero.ne M
    rw [IntM.lt_iff, IntM.val_zero] at hx
    exact ⟨IntM.inbounds_iff.mpr ⟨le_rfl, by omega⟩,
      IntM.inbounds_iff.mpr ⟨by omega, by omega⟩, x.lower_le, by omega⟩
  beta := itvBeta
  beta_sound := mem_itvBeta

end Papers.arxiv_2107_09472
