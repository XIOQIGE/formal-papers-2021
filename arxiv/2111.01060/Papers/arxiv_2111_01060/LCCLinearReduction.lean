module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremiah Blocki, Kuan Cheng, Elena
   Grigorescu, Xin Li, Yu Zheng, Minshen Zhu, "Exponential Lower Bounds for Locally Decodable
   and Correctable Codes for Insertions and Deletions", arXiv:2111.01060,
   https://arxiv.org/abs/2111.01060. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Papers.arxiv_2111_01060.Defs
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Matrix

import all Papers.arxiv_2111_01060.Defs
import TauCeti.InformationTheory.Coding.InformationSet

/-!
# Linear and Affine Insdel LCC-to-LDC Reductions

This module formalizes Theorem 7 (`\label{thm:LCCtoLDCreduction_linear}`, `LCCreduction.tex:6-19`)
of Blocki, Cheng, Grigorescu, Li, Zheng, and Zhu, *Exponential Lower Bounds for Locally Decodable
and Correctable Codes for Insertions and Deletions* (`arXiv:2111.01060`), under standard Lean
axioms:

Every linear or affine $(q, \delta, \varepsilon)$-insdel LCC $C \subseteq \mathbb{F}^m$ yields
a systematic linear or affine $(q, \delta, \varepsilon)$-insdel LDC $C'$ encoding messages of
length $\dim_{\mathbb{F}}(C)$ into $m$ symbols, preserving non-adaptivity, extending to the
private-key setting, and specializing to binary (`ZMod 2` / `Bool`) encodings.

## Main declarations

* `Papers.arxiv_2111_01060.FieldPrivKeyScheme`,
  `Papers.arxiv_2111_01060.NonAdaptiveFieldPrivKeyScheme`,
  `Papers.arxiv_2111_01060.IsFieldPrivKeyInsdelLDC`,
  `Papers.arxiv_2111_01060.IsSetFieldPrivKeyInsdelLCC`:
  Private-key insdel LDCs over arbitrary alphabets and private-key set-based insdel LCCs.
* `Papers.arxiv_2111_01060.linear_lcc_to_ldc`,
  `Papers.arxiv_2111_01060.nonAdaptive_linear_lcc_to_ldc`,
  `Papers.arxiv_2111_01060.affine_lcc_to_ldc`,
  `Papers.arxiv_2111_01060.nonAdaptive_affine_lcc_to_ldc`:
  Adaptive and non-adaptive linear and affine LCC-to-LDC reductions over any field.
* `Papers.arxiv_2111_01060.privKey_linear_lcc_to_ldc`,
  `Papers.arxiv_2111_01060.nonAdaptive_privKey_linear_lcc_to_ldc`,
  `Papers.arxiv_2111_01060.privKey_affine_lcc_to_ldc`,
  `Papers.arxiv_2111_01060.nonAdaptive_privKey_affine_lcc_to_ldc`:
  Private-key linear and affine LCC-to-LDC reductions.
* `Papers.arxiv_2111_01060.bool_linear_lcc_to_ldc`,
  `Papers.arxiv_2111_01060.nonAdaptive_bool_linear_lcc_to_ldc`,
  `Papers.arxiv_2111_01060.bool_affine_lcc_to_ldc`,
  `Papers.arxiv_2111_01060.nonAdaptive_bool_affine_lcc_to_ldc`,
  `Papers.arxiv_2111_01060.privKey_bool_linear_lcc_to_ldc`,
  `Papers.arxiv_2111_01060.nonAdaptive_privKey_bool_linear_lcc_to_ldc`,
  `Papers.arxiv_2111_01060.privKey_bool_affine_lcc_to_ldc`,
  `Papers.arxiv_2111_01060.nonAdaptive_privKey_bool_affine_lcc_to_ldc`:
  Binary (`Bool` / `ZMod 2`) specializations using `IsLinearEncoding` and `IsAffineEncoding`.

## Source correspondence

* Theorem 7 (`\label{thm:LCCtoLDCreduction_linear}`, `LCCreduction.tex:6-19`) ↔
  `linear_lcc_to_ldc`, `nonAdaptive_linear_lcc_to_ldc`, `affine_lcc_to_ldc`,
  `nonAdaptive_affine_lcc_to_ldc`, `privKey_linear_lcc_to_ldc`,
  `nonAdaptive_privKey_linear_lcc_to_ldc`, `privKey_affine_lcc_to_ldc`,
  `nonAdaptive_privKey_affine_lcc_to_ldc`, and the `bool_*` / `privKey_bool_*` specializations.
-/

public section

namespace Papers.arxiv_2111_01060

/-! ### Unfolding bridges and decoder post-composition monotonicity -/

private theorem isFieldInsdelLDC_iff (q : ℕ) (δ ε : ℝ) {n m : ℕ} {F : Type*} [DecidableEq F]
    (C : (Fin n → F) → (Fin m → F)) :
    IsFieldInsdelLDC q δ ε C ↔
      ∃ Dec : AdaptiveDecoder F F n q,
        ∀ (x : Fin n → F) {m' : ℕ} (y : Fin m' → F),
          (insdelDist (List.ofFn (C x)) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
          ∀ i : Fin n, treeDecProb (Dec m' i) y (x i) ≥ 1 / 2 + ε :=
  Iff.rfl

private theorem isNonAdaptiveFieldInsdelLDC_iff (q : ℕ) (δ ε : ℝ) {n m : ℕ} {F : Type*}
    [DecidableEq F] (C : (Fin n → F) → (Fin m → F)) :
    IsNonAdaptiveFieldInsdelLDC q δ ε C ↔
      ∃ Dec : NonAdaptiveDecoder F F n q,
        ∀ (x : Fin n → F) {m' : ℕ} (y : Fin m' → F),
          (insdelDist (List.ofFn (C x)) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
          ∀ i : Fin n, nonAdaptiveDecProb (Dec m' i) y (x i) ≥ 1 / 2 + ε :=
  Iff.rfl

private theorem isNonAdaptiveSetInsdelLCC_iff (q : ℕ) (δ ε : ℝ) {m : ℕ} {α : Type*}
    [DecidableEq α] (S : Set (Fin m → α)) :
    IsNonAdaptiveSetInsdelLCC q δ ε S ↔
      ∃ Dec : NonAdaptiveDecoder α α m q,
        ∀ c ∈ S, ∀ {m' : ℕ} (y : Fin m' → α),
          (insdelDist (List.ofFn c) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
          ∀ i : Fin m, nonAdaptiveDecProb (Dec m' i) y (c i) ≥ 1 / 2 + ε :=
  Iff.rfl

/-- Every non-adaptive subset-based insdel LCC is in particular an adaptive subset-based insdel
LCC. -/
theorem IsNonAdaptiveSetInsdelLCC.isSetInsdelLCC {q : ℕ} {δ ε : ℝ} {m : ℕ} {α : Type*}
    [DecidableEq α] {S : Set (Fin m → α)} (h : IsNonAdaptiveSetInsdelLCC q δ ε S) :
    IsSetInsdelLCC q δ ε S := by
  obtain ⟨Dec, hDec⟩ := (isNonAdaptiveSetInsdelLCC_iff q δ ε S).mp h
  rw [isSetInsdelLCC_def]
  refine ⟨Dec.toAdaptive, fun c hc {m'} y hy i ↦ ?_⟩
  rw [treeDecProb_toAdaptive]
  exact hDec c hc y hy i

/-- Every non-adaptive field-alphabet insdel LDC is in particular a field-alphabet insdel LDC. -/
theorem IsNonAdaptiveFieldInsdelLDC.isFieldInsdelLDC {q : ℕ} {δ ε : ℝ} {n m : ℕ} {F : Type*}
    [DecidableEq F] {C : (Fin n → F) → (Fin m → F)}
    (h : IsNonAdaptiveFieldInsdelLDC q δ ε C) :
    IsFieldInsdelLDC q δ ε C := by
  obtain ⟨Dec, hDec⟩ := (isNonAdaptiveFieldInsdelLDC_iff q δ ε C).mp h
  rw [isFieldInsdelLDC_iff]
  refine ⟨Dec.toAdaptive, fun x {m'} y hy i ↦ ?_⟩
  rw [treeDecProb_toAdaptive]
  exact hDec x y hy i

/-- Post-composing an event function `g` with `f` does not decrease `pmfEventProb` at `f b`. -/
theorem pmfEventProb_le_comp {γ β δ : Type*} (μ : PMF γ) (g : γ → β) (f : β → δ) (b : β) :
    pmfEventProb μ g b ≤ pmfEventProb μ (fun z ↦ f (g z)) (f b) := by
  classical
  rw [pmfEventProb_eq_toReal_tsum, pmfEventProb_eq_toReal_tsum]
  have hle : (∑' z : γ, if g z = b then μ z else 0) ≤
      ∑' z : γ, if f (g z) = f b then μ z else 0 := by
    refine tsum_le_tsum fun z ↦ ?_
    by_cases hg : g z = b <;> simp [hg]
  have htop : (∑' z : γ, if f (g z) = f b then μ z else 0) ≠ ⊤ := by
    have h1 : (∑' z : γ, if f (g z) = f b then μ z else 0) ≤ ∑' z : γ, μ z := by
      refine tsum_le_tsum fun z ↦ ?_
      split_ifs <;> simp
    rw [μ.tsum_coe] at h1
    exact ne_top_of_le_ne_top ENNReal.one_ne_top h1
  exact ENNReal.toReal_mono htop hle

/-- Post-composing an adaptive `QueryTree` decoder with `f` cannot decrease the success probability
of recovering `f b` from `b`. -/
theorem treeDecProb_le_mapOut {α β γ : Type*} {m' q : ℕ} (μ : PMF (QueryTree α β m' q))
    (y : Fin m' → α) (f : β → γ) (b : β) :
    treeDecProb μ y b ≤ treeDecProb (μ.map (QueryTree.mapOut f)) y (f b) := by
  rw [treeDecProb_def, treeDecProb_def, pmfEventProb_map]
  simpa only [QueryTree.eval_mapOut] using pmfEventProb_le_comp μ (fun t ↦ t.eval y) f b

/-- Post-composing a `NonAdaptiveRule` decoder with `f` cannot decrease the success probability of
recovering `f b` from `b`. -/
theorem nonAdaptiveDecProb_le_mapOut {α β γ : Type*} {m' q : ℕ}
    (μ : PMF (NonAdaptiveRule α β m' q)) (y : Fin m' → α) (f : β → γ) (b : β) :
    nonAdaptiveDecProb μ y b ≤ nonAdaptiveDecProb (μ.map (NonAdaptiveRule.mapOut f)) y (f b) := by
  rw [nonAdaptiveDecProb_def, nonAdaptiveDecProb_def, pmfEventProb_map]
  simpa only [NonAdaptiveRule.eval_mapOut] using pmfEventProb_le_comp μ (fun r ↦ r.eval y) f b

/-! ### Private-key field insdel LDCs and set-based insdel LCCs -/

/-- A private-key `q`-query coding scheme with messages and codewords over alphabet `F`. -/
structure FieldPrivKeyScheme (Key F : Type*) (n m q : ℕ) where
  /-- Distribution of the shared secret key `R`. -/
  keyDist : PMF Key
  /-- Keyed encoder `C(x; R)`. -/
  enc : Key → (Fin n → F) → (Fin m → F)
  /-- Keyed adaptive `q`-query decoder `Dec(y, m', i; R)`. -/
  dec : Key → AdaptiveDecoder F F n q

/-- A non-adaptive private-key `q`-query coding scheme with messages and codewords over `F`. -/
structure NonAdaptiveFieldPrivKeyScheme (Key F : Type*) (n m q : ℕ) where
  /-- Distribution of the shared secret key `R`. -/
  keyDist : PMF Key
  /-- Keyed encoder `C(x; R)`. -/
  enc : Key → (Fin n → F) → (Fin m → F)
  /-- Keyed non-adaptive `q`-query decoder `Dec(y, m', i; R)`. -/
  dec : Key → NonAdaptiveDecoder F F n q

/-- View a `NonAdaptiveFieldPrivKeyScheme` as an adaptive `FieldPrivKeyScheme`. -/
noncomputable def NonAdaptiveFieldPrivKeyScheme.toFieldPrivKeyScheme {Key F : Type*}
    {n m q : ℕ} (S : NonAdaptiveFieldPrivKeyScheme Key F n m q) :
    FieldPrivKeyScheme Key F n m q where
  keyDist := S.keyDist
  enc := S.enc
  dec R := (S.dec R).toAdaptive

@[simp]
theorem NonAdaptiveFieldPrivKeyScheme.toFieldPrivKeyScheme_keyDist {Key F : Type*}
    {n m q : ℕ} (S : NonAdaptiveFieldPrivKeyScheme Key F n m q) :
    S.toFieldPrivKeyScheme.keyDist = S.keyDist := by rfl

@[simp]
theorem NonAdaptiveFieldPrivKeyScheme.toFieldPrivKeyScheme_enc {Key F : Type*}
    {n m q : ℕ} (S : NonAdaptiveFieldPrivKeyScheme Key F n m q) :
    S.toFieldPrivKeyScheme.enc = S.enc := by rfl

@[simp]
theorem NonAdaptiveFieldPrivKeyScheme.toFieldPrivKeyScheme_dec {Key F : Type*}
    {n m q : ℕ} (S : NonAdaptiveFieldPrivKeyScheme Key F n m q) (R : Key) :
    S.toFieldPrivKeyScheme.dec R = (S.dec R).toAdaptive := by rfl

/-- An adversarial channel oblivious to the secret key `R` for a code over alphabet `F`. -/
abbrev FieldPrivKeyAdversary (F : Type*) (n m : ℕ) :=
  (Fin n → F) → (Fin m → F) → PMF (Σ m' : ℕ, Fin m' → F)

/-- Fooling event for a `FieldPrivKeyScheme` at message `x`, key `R`, and corrupted word `w`. -/
def IsFieldFoolingWord {Key F : Type*} [DecidableEq F] {n m q : ℕ}
    (S : FieldPrivKeyScheme Key F n m q) (δ ε : ℝ) (x : Fin n → F) (R : Key)
    (w : Σ m' : ℕ, Fin m' → F) : Prop :=
  (insdelDist (List.ofFn (S.enc R x)) (List.ofFn w.2) : ℝ) ≤ δ * (2 * (m : ℝ)) ∧
    ∃ i : Fin n, treeDecProb (S.dec R w.1 i) w.2 (x i) < 1 / 2 + ε

theorem isFieldFoolingWord_def {Key F : Type*} [DecidableEq F] {n m q : ℕ}
    (S : FieldPrivKeyScheme Key F n m q) (δ ε : ℝ) (x : Fin n → F) (R : Key)
    (w : Σ m' : ℕ, Fin m' → F) :
    IsFieldFoolingWord S δ ε x R w ↔
      (insdelDist (List.ofFn (S.enc R x)) (List.ofFn w.2) : ℝ) ≤ δ * (2 * (m : ℝ)) ∧
        ∃ i : Fin n, treeDecProb (S.dec R w.1 i) w.2 (x i) < 1 / 2 + ε :=
  Iff.rfl

/-- Probability that a key-oblivious channel `A` produces an `ε`-fooling word within insdel
distance `2 δ m` for `S` on message `x`. -/
noncomputable def fieldPrivKeyFoolProb {Key F : Type*} [DecidableEq F] {n m q : ℕ}
    (S : FieldPrivKeyScheme Key F n m q) (δ ε : ℝ) (A : FieldPrivKeyAdversary F n m)
    (x : Fin n → F) : ℝ := by
  classical
  exact (((S.keyDist.bind fun R ↦
    (A x (S.enc R x)).map fun w ↦ decide (IsFieldFoolingWord S δ ε x R w))) true).toReal

theorem fieldPrivKeyFoolProb_def {Key F : Type*} [DecidableEq F] {n m q : ℕ}
    (S : FieldPrivKeyScheme Key F n m q) (δ ε : ℝ) (A : FieldPrivKeyAdversary F n m)
    (x : Fin n → F) :
    fieldPrivKeyFoolProb S δ ε A x = by
      classical
      exact (((S.keyDist.bind fun R ↦ (A x (S.enc R x)).map fun w ↦
        decide (IsFieldFoolingWord S δ ε x R w))) true).toReal := by rfl

/-- Quantitative `(q, δ, ε)`-private-key insdel LDC security over `F` with error `μ_err`. -/
def IsFieldPrivKeyInsdelLDCAtError {Key F : Type*} [DecidableEq F] {n m q : ℕ}
    (S : FieldPrivKeyScheme Key F n m q) (δ ε μ_err : ℝ) : Prop :=
  ∀ (A : FieldPrivKeyAdversary F n m) (x : Fin n → F), fieldPrivKeyFoolProb S δ ε A x ≤ μ_err

theorem isFieldPrivKeyInsdelLDCAtError_def {Key F : Type*} [DecidableEq F] {n m q : ℕ}
    (S : FieldPrivKeyScheme Key F n m q) (δ ε μ_err : ℝ) :
    IsFieldPrivKeyInsdelLDCAtError S δ ε μ_err ↔
      ∀ (A : FieldPrivKeyAdversary F n m) (x : Fin n → F),
        fieldPrivKeyFoolProb S δ ε A x ≤ μ_err :=
  Iff.rfl

/-- Quantitative non-adaptive `(q, δ, ε)`-private-key insdel LDC security over `F`. -/
def IsNonAdaptiveFieldPrivKeyInsdelLDCAtError {Key F : Type*} [DecidableEq F] {n m q : ℕ}
    (S : NonAdaptiveFieldPrivKeyScheme Key F n m q) (δ ε μ_err : ℝ) : Prop :=
  IsFieldPrivKeyInsdelLDCAtError S.toFieldPrivKeyScheme δ ε μ_err

theorem isNonAdaptiveFieldPrivKeyInsdelLDCAtError_def {Key F : Type*} [DecidableEq F] {n m q : ℕ}
    (S : NonAdaptiveFieldPrivKeyScheme Key F n m q) (δ ε μ_err : ℝ) :
    IsNonAdaptiveFieldPrivKeyInsdelLDCAtError S δ ε μ_err ↔
      IsFieldPrivKeyInsdelLDCAtError S.toFieldPrivKeyScheme δ ε μ_err :=
  Iff.rfl

/-- A keyed encoder `C : Key → (Fin n → F) → (Fin m → F)` with key distribution `keyDist` is a
`(q, δ, ε)`-private-key insdel LDC with error bound `μ_err`. -/
def IsFieldPrivKeyInsdelLDC (q : ℕ) (δ ε μ_err : ℝ) {Key F : Type*} [DecidableEq F] {n m : ℕ}
    (keyDist : PMF Key) (C : Key → (Fin n → F) → (Fin m → F)) : Prop :=
  ∃ dec : Key → AdaptiveDecoder F F n q,
    IsFieldPrivKeyInsdelLDCAtError ⟨keyDist, C, dec⟩ δ ε μ_err

theorem isFieldPrivKeyInsdelLDC_def (q : ℕ) (δ ε μ_err : ℝ) {Key F : Type*} [DecidableEq F]
    {n m : ℕ} (keyDist : PMF Key) (C : Key → (Fin n → F) → (Fin m → F)) :
    IsFieldPrivKeyInsdelLDC q δ ε μ_err keyDist C ↔
      ∃ dec : Key → AdaptiveDecoder F F n q,
        IsFieldPrivKeyInsdelLDCAtError ⟨keyDist, C, dec⟩ δ ε μ_err :=
  Iff.rfl

/-- Non-adaptive `(q, δ, ε)`-private-key insdel LDC predicate over `F`. -/
def IsNonAdaptiveFieldPrivKeyInsdelLDC (q : ℕ) (δ ε μ_err : ℝ) {Key F : Type*} [DecidableEq F]
    {n m : ℕ} (keyDist : PMF Key) (C : Key → (Fin n → F) → (Fin m → F)) : Prop :=
  ∃ dec : Key → NonAdaptiveDecoder F F n q,
    IsNonAdaptiveFieldPrivKeyInsdelLDCAtError ⟨keyDist, C, dec⟩ δ ε μ_err

theorem isNonAdaptiveFieldPrivKeyInsdelLDC_def (q : ℕ) (δ ε μ_err : ℝ) {Key F : Type*}
    [DecidableEq F] {n m : ℕ} (keyDist : PMF Key) (C : Key → (Fin n → F) → (Fin m → F)) :
    IsNonAdaptiveFieldPrivKeyInsdelLDC q δ ε μ_err keyDist C ↔
      ∃ dec : Key → NonAdaptiveDecoder F F n q,
        IsNonAdaptiveFieldPrivKeyInsdelLDCAtError ⟨keyDist, C, dec⟩ δ ε μ_err :=
  Iff.rfl

/-- Key-oblivious channel taking a codeword `c : Fin m → F` to a corrupted word `(m', y)`. -/
abbrev SetPrivKeyAdversary (F : Type*) (m : ℕ) :=
  (Fin m → F) → PMF (Σ m' : ℕ, Fin m' → F)

/-- Fooling event for a private-key LCC decoder at codeword `c`, key `R`, and corrupted word
`w`. -/
def IsSetLCCFoolingWord {Key F : Type*} [DecidableEq F] {m q : ℕ}
    (dec : Key → AdaptiveDecoder F F m q) (δ ε : ℝ) (c : Fin m → F) (R : Key)
    (w : Σ m' : ℕ, Fin m' → F) : Prop :=
  (insdelDist (List.ofFn c) (List.ofFn w.2) : ℝ) ≤ δ * (2 * (m : ℝ)) ∧
    ∃ i : Fin m, treeDecProb (dec R w.1 i) w.2 (c i) < 1 / 2 + ε

theorem isSetLCCFoolingWord_def {Key F : Type*} [DecidableEq F] {m q : ℕ}
    (dec : Key → AdaptiveDecoder F F m q) (δ ε : ℝ) (c : Fin m → F) (R : Key)
    (w : Σ m' : ℕ, Fin m' → F) :
    IsSetLCCFoolingWord dec δ ε c R w ↔
      (insdelDist (List.ofFn c) (List.ofFn w.2) : ℝ) ≤ δ * (2 * (m : ℝ)) ∧
        ∃ i : Fin m, treeDecProb (dec R w.1 i) w.2 (c i) < 1 / 2 + ε :=
  Iff.rfl

/-- Probability that a key-oblivious channel `A` produces an `ε`-fooling word within insdel
distance `2 δ m` for the private-key LCC decoder `dec` on codeword `c`. -/
noncomputable def setPrivKeyLCCFoolProb {Key F : Type*} [DecidableEq F] {m q : ℕ}
    (keyDist : PMF Key) (dec : Key → AdaptiveDecoder F F m q) (δ ε : ℝ)
    (A : SetPrivKeyAdversary F m) (c : Fin m → F) : ℝ := by
  classical
  exact (((keyDist.bind fun R ↦
    (A c).map fun w ↦ decide (IsSetLCCFoolingWord dec δ ε c R w))) true).toReal

theorem setPrivKeyLCCFoolProb_def {Key F : Type*} [DecidableEq F] {m q : ℕ}
    (keyDist : PMF Key) (dec : Key → AdaptiveDecoder F F m q) (δ ε : ℝ)
    (A : SetPrivKeyAdversary F m) (c : Fin m → F) :
    setPrivKeyLCCFoolProb keyDist dec δ ε A c = by
      classical
      exact (((keyDist.bind fun R ↦ (A c).map fun w ↦
        decide (IsSetLCCFoolingWord dec δ ε c R w))) true).toReal := by rfl

/-- Subset-based `(q, δ, ε)`-private-key insdel LCC predicate with error bound `μ_err` over
key distribution `keyDist`. -/
def IsSetFieldPrivKeyInsdelLCC (q : ℕ) (δ ε μ_err : ℝ) {Key F : Type*} [DecidableEq F] {m : ℕ}
    (keyDist : PMF Key) (S : Set (Fin m → F)) : Prop :=
  ∃ dec : Key → AdaptiveDecoder F F m q,
    ∀ c ∈ S, ∀ A : SetPrivKeyAdversary F m, setPrivKeyLCCFoolProb keyDist dec δ ε A c ≤ μ_err

theorem isSetFieldPrivKeyInsdelLCC_def (q : ℕ) (δ ε μ_err : ℝ) {Key F : Type*} [DecidableEq F]
    {m : ℕ} (keyDist : PMF Key) (S : Set (Fin m → F)) :
    IsSetFieldPrivKeyInsdelLCC q δ ε μ_err keyDist S ↔
      ∃ dec : Key → AdaptiveDecoder F F m q,
        ∀ c ∈ S, ∀ A : SetPrivKeyAdversary F m,
          setPrivKeyLCCFoolProb keyDist dec δ ε A c ≤ μ_err :=
  Iff.rfl

/-- Subset-based non-adaptive `(q, δ, ε)`-private-key insdel LCC predicate with error `μ_err`. -/
def IsNonAdaptiveSetFieldPrivKeyInsdelLCC (q : ℕ) (δ ε μ_err : ℝ) {Key F : Type*}
    [DecidableEq F] {m : ℕ} (keyDist : PMF Key) (S : Set (Fin m → F)) : Prop :=
  ∃ dec : Key → NonAdaptiveDecoder F F m q,
    ∀ c ∈ S, ∀ A : SetPrivKeyAdversary F m,
      setPrivKeyLCCFoolProb keyDist (fun R ↦ (dec R).toAdaptive) δ ε A c ≤ μ_err

theorem isNonAdaptiveSetFieldPrivKeyInsdelLCC_def (q : ℕ) (δ ε μ_err : ℝ) {Key F : Type*}
    [DecidableEq F] {m : ℕ} (keyDist : PMF Key) (S : Set (Fin m → F)) :
    IsNonAdaptiveSetFieldPrivKeyInsdelLCC q δ ε μ_err keyDist S ↔
      ∃ dec : Key → NonAdaptiveDecoder F F m q,
        ∀ c ∈ S, ∀ A : SetPrivKeyAdversary F m,
          setPrivKeyLCCFoolProb keyDist (fun R ↦ (dec R).toAdaptive) δ ε A c ≤ μ_err :=
  Iff.rfl

private theorem bind_map_decide_mono_toReal {Key Ω : Type*} (keyDist : PMF Key)
    (μ : Key → PMF Ω) (P Q : Key → Ω → Prop) (hPQ : ∀ R w, P R w → Q R w) :
    by
      classical
      exact ((keyDist.bind fun R ↦ (μ R).map fun w ↦ decide (P R w)) true).toReal ≤
        ((keyDist.bind fun R ↦ (μ R).map fun w ↦ decide (Q R w)) true).toReal := by
  classical
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ true) ?_
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun R ↦ ?_
  gcongr
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_le_tsum fun w ↦ ?_
  by_cases hp : P R w
  · have hq : Q R w := hPQ R w hp
    simp [hp, hq]
  · simp [hp]

/-! ### Systematic encoders and Theorem 7 (linear/affine LCC-to-LDC reductions) -/

/-- Generic adaptive LCC-to-LDC conversion whenever each message coordinate `j` can be recovered
by post-composing a single codeword coordinate `coord j` with `post j`. -/
theorem adaptive_ldc_of_set_lcc_systematic {q k m : ℕ} {δ ε : ℝ} {α β : Type*}
    [DecidableEq α] {S : Set (Fin m → α)} (hS : IsSetInsdelLCC q δ ε S)
    (C' : (Fin k → β) → (Fin m → α)) (hC'_mem : ∀ x, C' x ∈ S)
    (coord : Fin k → Fin m) (post : Fin k → α → β)
    (hrec : ∀ x j, post j (C' x (coord j)) = x j) :
    ∃ Dec : AdaptiveDecoder α β k q,
      ∀ (x : Fin k → β) {m' : ℕ} (y : Fin m' → α),
        (insdelDist (List.ofFn (C' x)) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
        ∀ j : Fin k, treeDecProb (Dec m' j) y (x j) ≥ 1 / 2 + ε := by
  rw [isSetInsdelLCC_def] at hS
  obtain ⟨Dec, hDec⟩ := hS
  refine ⟨fun m' j ↦ (Dec m' (coord j)).map (QueryTree.mapOut (post j)), ?_⟩
  intro x m' y hy j
  have h1 := hDec (C' x) (hC'_mem x) y hy (coord j)
  have h2 := treeDecProb_le_mapOut (Dec m' (coord j)) y (post j) (C' x (coord j))
  rw [hrec x j] at h2
  linarith

/-- Generic non-adaptive LCC-to-LDC conversion under systematic post-composition. -/
theorem nonAdaptive_ldc_of_set_lcc_systematic {q k m : ℕ} {δ ε : ℝ} {α β : Type*}
    [DecidableEq α] {S : Set (Fin m → α)} (hS : IsNonAdaptiveSetInsdelLCC q δ ε S)
    (C' : (Fin k → β) → (Fin m → α)) (hC'_mem : ∀ x, C' x ∈ S)
    (coord : Fin k → Fin m) (post : Fin k → α → β)
    (hrec : ∀ x j, post j (C' x (coord j)) = x j) :
    ∃ Dec : NonAdaptiveDecoder α β k q,
      ∀ (x : Fin k → β) {m' : ℕ} (y : Fin m' → α),
        (insdelDist (List.ofFn (C' x)) (List.ofFn y) : ℝ) ≤ δ * (2 * (m : ℝ)) →
        ∀ j : Fin k, nonAdaptiveDecProb (Dec m' j) y (x j) ≥ 1 / 2 + ε := by
  rw [isNonAdaptiveSetInsdelLCC_iff] at hS
  obtain ⟨Dec, hDec⟩ := hS
  refine ⟨fun m' j ↦ (Dec m' (coord j)).map (NonAdaptiveRule.mapOut (post j)), ?_⟩
  intro x m' y hy j
  have h1 := hDec (C' x) (hC'_mem x) y hy (coord j)
  have h2 := nonAdaptiveDecProb_le_mapOut (Dec m' (coord j)) y (post j) (C' x (coord j))
  rw [hrec x j] at h2
  linarith

private theorem exists_systematic_linear_encoder {F : Type*} [Field F] {m : ℕ}
    (C : TauCeti.LinearCode F (Fin m)) :
    ∃ (e : Fin (Module.finrank F C) ↪ Fin m)
      (C' : (Fin (Module.finrank F C) → F) →ₗ[F] (Fin m → F))
      (G' : Matrix (Fin (Module.finrank F C)) (Fin m) F),
      C.IsGeneratorMatrix G' ∧ LinearIndependent F G'.row ∧
        (∀ x, C' x = Matrix.vecMul x G') ∧ Function.Injective C' ∧
        Set.range C' = (C : Set (Fin m → F)) ∧ ∀ x j, C' x (e j) = x j := by
  classical
  obtain ⟨s, hs_fin, hs⟩ := TauCeti.exists_isInformationSet C
  have _ : Fintype s := hs_fin.fintype
  have hcard : Fintype.card s = Module.finrank F C := by
    rw [Set.fintypeCard_eq_ncard, hs.ncard_eq_finrank]
  let es : s ≃ Fin (Module.finrank F C) := Fintype.equivFinOfCardEq hcard
  let e : Fin (Module.finrank F C) ↪ Fin m :=
    ⟨fun j ↦ (es.symm j).1, fun _ _ h ↦ es.symm.injective (Subtype.ext h)⟩
  let C' : (Fin (Module.finrank F C) → F) →ₗ[F] (Fin m → F) :=
    C.subtype.comp ((hs.equiv.symm : (s → F) →ₗ[F] C).comp
      (LinearEquiv.funCongrLeft F F es).toLinearMap)
  let G' : Matrix (Fin (Module.finrank F C)) (Fin m) F :=
    Matrix.of fun j i ↦ C' (Pi.single j 1) i
  have hC'_mem : ∀ x, C' x ∈ C := fun x ↦ (hs.equiv.symm (x ∘ es)).2
  have hC'_sys : ∀ x j, C' x (e j) = x j := fun x j ↦ by
    change ((hs.equiv.symm (fun i : s ↦ x (es i)) : C) : Fin m → F) (es.symm j).1 = x j
    rw [hs.equiv_symm_apply]
    simp
  have hC'_inj : Function.Injective C' := fun x₁ x₂ hx ↦ by
    ext j
    rw [← hC'_sys x₁ j, ← hC'_sys x₂ j, hx]
  have hC'_range : Set.range C' = (C : Set (Fin m → F)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact hC'_mem x
    · intro hy
      refine ⟨fun j ↦ y (e j), ?_⟩
      have hsub : (⟨C' (fun j ↦ y (e j)), hC'_mem (fun j ↦ y (e j))⟩ : C) = ⟨y, hy⟩ := by
        apply hs.ext
        intro i
        have hi : e (es i) = i.1 := congrArg Subtype.val (es.symm_apply_apply i)
        have h1 := hC'_sys (fun j ↦ y (e j)) (es i)
        change (C' (fun j ↦ y (e j))) i.1 = y i.1
        rw [← hi, h1]
      exact congrArg Subtype.val hsub
  have hG'_vecMul : ∀ x, C' x = Matrix.vecMul x G' := fun x ↦ by
    ext i
    rw [Matrix.vecMul_eq_sum]
    have hx_sum : x = ∑ j : Fin (Module.finrank F C), x j • Pi.single j (1 : F) := by
      ext r
      simp [Pi.single_apply]
    conv_lhs => rw [hx_sum, map_sum]
    simp [G']
  have hG'_gen : C.IsGeneratorMatrix G' := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_iff_forall]
    refine ⟨fun y hy ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := hC'_range.ge hy
      exact ⟨x, (hG'_vecMul x).symm⟩
    · rw [← hG'_vecMul]
      exact hC'_mem x
  have hG'_li : LinearIndependent F G'.row := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have ha' : Matrix.vecMul a G' = 0 := by
      rw [Matrix.vecMul_eq_sum]
      simpa [Matrix.row_apply'] using ha
    rw [← hG'_vecMul] at ha'
    have ha0 := hC'_inj (ha'.trans (map_zero C').symm)
    exact fun j ↦ congrFun ha0 j
  exact ⟨e, C', G', hG'_gen, hG'_li, hG'_vecMul, hC'_inj, hC'_range, hC'_sys⟩

private theorem affine_encoder_of_linear {F : Type*} [Field F] {m : ℕ}
    (A : AffineSubspace F (Fin m → F)) (hAne : (A : Set (Fin m → F)).Nonempty) :
    ∃ (b : Fin m → F) (e : Fin (Module.finrank F A.direction) ↪ Fin m)
      (C' : (Fin (Module.finrank F A.direction) → F) →ᵃ[F] (Fin m → F)),
      Function.Injective C' ∧ Set.range C' = (A : Set (Fin m → F)) ∧
        ∀ x j, C' x (e j) - b (e j) = x j := by
  obtain ⟨b, hb⟩ := hAne
  obtain ⟨e, L, _, _, _, _, hinjL, hrangeL, hsysL⟩ := exists_systematic_linear_encoder A.direction
  let C' : (Fin (Module.finrank F A.direction) → F) →ᵃ[F] (Fin m → F) :=
    { toFun := fun x ↦ L x + b
      linear := L
      map_vadd' := fun v x ↦ by simp [vadd_eq_add, add_assoc] }
  have hC'_inj : Function.Injective C' := fun x₁ x₂ h ↦ hinjL (add_right_cancel h)
  have hC'_range : Set.range C' = (A : Set (Fin m → F)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hxL : L x ∈ A.direction := hrangeL.subset (Set.mem_range_self x)
      simpa [C', vadd_eq_add] using A.vadd_mem_of_mem_direction hxL hb
    · intro hy
      have hy_dir : y - b ∈ A.direction := by
        simpa [vsub_eq_sub] using A.vsub_mem_direction hy hb
      obtain ⟨x, hx⟩ := hrangeL.ge hy_dir
      refine ⟨x, ?_⟩
      change L x + b = y
      rw [hx, sub_add_cancel]
  have hrec : ∀ x j, C' x (e j) - b (e j) = x j := fun x j ↦ by
    change (L x (e j) + b (e j)) - b (e j) = x j
    rw [hsysL x j, add_sub_cancel_right]
  exact ⟨b, e, C', hC'_inj, hC'_range, hrec⟩

private theorem privKey_ldc_of_set_lcc_systematic {q k m : ℕ} {δ ε μ_err : ℝ} {Key F : Type*}
    [DecidableEq F] {keyDist : PMF Key} {S : Set (Fin m → F)}
    (hS : IsSetFieldPrivKeyInsdelLCC q δ ε μ_err keyDist S)
    (C' : (Fin k → F) → (Fin m → F)) (hC'_mem : ∀ x, C' x ∈ S)
    (coord : Fin k → Fin m) (post : Fin k → F → F)
    (hrec : ∀ x j, post j (C' x (coord j)) = x j) :
    IsFieldPrivKeyInsdelLDC q δ ε μ_err keyDist (fun _ ↦ C') := by
  rw [isSetFieldPrivKeyInsdelLCC_def] at hS
  obtain ⟨dec, hdec⟩ := hS
  let dec' : Key → AdaptiveDecoder F F k q :=
    fun R m' j ↦ (dec R m' (coord j)).map (QueryTree.mapOut (post j))
  refine ⟨dec', fun A x ↦ ?_⟩
  let A_lcc : SetPrivKeyAdversary F m := fun c ↦ A x c
  have hprob_le := bind_map_decide_mono_toReal keyDist (fun _ ↦ A x (C' x))
    (fun R w ↦ IsFieldFoolingWord ⟨keyDist, (fun _ ↦ C'), dec'⟩ δ ε x R w)
    (fun R w ↦ IsSetLCCFoolingWord dec δ ε (C' x) R w) ?_
  · calc
      fieldPrivKeyFoolProb ⟨keyDist, (fun _ ↦ C'), dec'⟩ δ ε A x
        ≤ setPrivKeyLCCFoolProb keyDist dec δ ε A_lcc (C' x) := hprob_le
      _ ≤ μ_err := hdec (C' x) (hC'_mem x) A_lcc
  · rintro R w ⟨hdist, j, hj⟩
    refine ⟨hdist, coord j, ?_⟩
    have htree := treeDecProb_le_mapOut (dec R w.1 (coord j)) w.2 (post j) (C' x (coord j))
    rw [hrec x j] at htree
    exact htree.trans_lt hj

private theorem nonAdaptive_privKey_ldc_of_set_lcc_systematic {q k m : ℕ} {δ ε μ_err : ℝ}
    {Key F : Type*} [DecidableEq F] {keyDist : PMF Key} {S : Set (Fin m → F)}
    (hS : IsNonAdaptiveSetFieldPrivKeyInsdelLCC q δ ε μ_err keyDist S)
    (C' : (Fin k → F) → (Fin m → F)) (hC'_mem : ∀ x, C' x ∈ S)
    (coord : Fin k → Fin m) (post : Fin k → F → F)
    (hrec : ∀ x j, post j (C' x (coord j)) = x j) :
    IsNonAdaptiveFieldPrivKeyInsdelLDC q δ ε μ_err keyDist (fun _ ↦ C') := by
  rw [isNonAdaptiveSetFieldPrivKeyInsdelLCC_def] at hS
  obtain ⟨dec, hdec⟩ := hS
  let dec' : Key → NonAdaptiveDecoder F F k q :=
    fun R m' j ↦ (dec R m' (coord j)).map (NonAdaptiveRule.mapOut (post j))
  refine ⟨dec', ?_⟩
  rw [isNonAdaptiveFieldPrivKeyInsdelLDCAtError_def]
  intro A x
  let A_lcc : SetPrivKeyAdversary F m := fun c ↦ A x c
  have hprob_le := bind_map_decide_mono_toReal keyDist (fun _ ↦ A x (C' x))
    (fun R w ↦ IsFieldFoolingWord
      ({ keyDist := keyDist, enc := fun _ ↦ C', dec := dec' } :
        NonAdaptiveFieldPrivKeyScheme Key F k m q).toFieldPrivKeyScheme δ ε x R w)
    (fun R w ↦ IsSetLCCFoolingWord (fun R ↦ (dec R).toAdaptive) δ ε (C' x) R w) ?_
  · calc
      fieldPrivKeyFoolProb
          ({ keyDist := keyDist, enc := fun _ ↦ C', dec := dec' } :
            NonAdaptiveFieldPrivKeyScheme Key F k m q).toFieldPrivKeyScheme δ ε A x
        ≤ setPrivKeyLCCFoolProb keyDist (fun R ↦ (dec R).toAdaptive) δ ε A_lcc (C' x) :=
          hprob_le
      _ ≤ μ_err := hdec (C' x) (hC'_mem x) A_lcc
  · rintro R w ⟨hdist, j, hj⟩
    refine ⟨hdist, coord j, ?_⟩
    have htree : treeDecProb ((dec R).toAdaptive w.1 (coord j)) w.2 (C' x (coord j)) ≤
        treeDecProb ((dec' R).toAdaptive w.1 j) w.2 (x j) := by
      rw [treeDecProb_toAdaptive, treeDecProb_toAdaptive]
      simpa only [hrec x j] using
        nonAdaptiveDecProb_le_mapOut (dec R w.1 (coord j)) w.2 (post j) (C' x (coord j))
    exact htree.trans_lt hj

/-- **Theorem 7 (linear adaptive case, `LCCreduction.tex:6-19`)**:
Any linear `(q, δ, ε)`-insdel LCC `C : TauCeti.LinearCode F (Fin m)` admits a systematic generator
matrix `G'` and linear encoder `C' : (Fin (Module.finrank F C) → F) →ₗ[F] (Fin m → F)` with
`Set.range C' = C` that is a `(q, δ, ε)`-insdel LDC. -/
theorem linear_lcc_to_ldc {q m : ℕ} {δ ε : ℝ} {F : Type*} [Field F] [DecidableEq F]
    (C : TauCeti.LinearCode F (Fin m)) (hC : IsSetInsdelLCC q δ ε (C : Set (Fin m → F))) :
    ∃ (C' : (Fin (Module.finrank F C) → F) →ₗ[F] (Fin m → F))
      (G' : Matrix (Fin (Module.finrank F C)) (Fin m) F),
      C.IsGeneratorMatrix G' ∧ LinearIndependent F G'.row ∧
        (∀ x, C' x = Matrix.vecMul x G') ∧ Function.Injective C' ∧
        Set.range C' = (C : Set (Fin m → F)) ∧ IsFieldInsdelLDC q δ ε C' := by
  obtain ⟨e, C', G', hgen, hli, hvm, hinj, hrange, hsys⟩ := exists_systematic_linear_encoder C
  have hmem : ∀ x, C' x ∈ (C : Set (Fin m → F)) := fun x ↦ hrange ▸ Set.mem_range_self x
  obtain ⟨Dec, hDec⟩ := adaptive_ldc_of_set_lcc_systematic hC C' hmem e (fun _ z ↦ z) hsys
  exact ⟨C', G', hgen, hli, hvm, hinj, hrange, (isFieldInsdelLDC_iff q δ ε C').mpr ⟨Dec, hDec⟩⟩

/-- **Theorem 7 (linear non-adaptive case, `LCCreduction.tex:6-19`)**:
If `C : TauCeti.LinearCode F (Fin m)` is a non-adaptive `(q, δ, ε)`-insdel LCC, then the
systematic linear encoder `C'` is a non-adaptive `(q, δ, ε)`-insdel LDC. -/
theorem nonAdaptive_linear_lcc_to_ldc {q m : ℕ} {δ ε : ℝ} {F : Type*} [Field F] [DecidableEq F]
    (C : TauCeti.LinearCode F (Fin m))
    (hC : IsNonAdaptiveSetInsdelLCC q δ ε (C : Set (Fin m → F))) :
    ∃ (C' : (Fin (Module.finrank F C) → F) →ₗ[F] (Fin m → F))
      (G' : Matrix (Fin (Module.finrank F C)) (Fin m) F),
      C.IsGeneratorMatrix G' ∧ LinearIndependent F G'.row ∧
        (∀ x, C' x = Matrix.vecMul x G') ∧ Function.Injective C' ∧
        Set.range C' = (C : Set (Fin m → F)) ∧ IsNonAdaptiveFieldInsdelLDC q δ ε C' := by
  obtain ⟨e, C', G', hgen, hli, hvm, hinj, hrange, hsys⟩ := exists_systematic_linear_encoder C
  have hmem : ∀ x, C' x ∈ (C : Set (Fin m → F)) := fun x ↦ hrange ▸ Set.mem_range_self x
  obtain ⟨Dec, hDec⟩ := nonAdaptive_ldc_of_set_lcc_systematic hC C' hmem e (fun _ z ↦ z) hsys
  exact ⟨C', G', hgen, hli, hvm, hinj, hrange,
    (isNonAdaptiveFieldInsdelLDC_iff q δ ε C').mpr ⟨Dec, hDec⟩⟩

/-- **Theorem 7 (affine adaptive case, `LCCreduction.tex:6-19`)**:
Any nonempty affine `(q, δ, ε)`-insdel LCC `A : AffineSubspace F (Fin m → F)` admits an injective
affine encoder `C' : (Fin (Module.finrank F A.direction) → F) →ᵃ[F] (Fin m → F)` with
`Set.range C' = A` that is a `(q, δ, ε)`-insdel LDC. -/
theorem affine_lcc_to_ldc {q m : ℕ} {δ ε : ℝ} {F : Type*} [Field F] [DecidableEq F]
    (A : AffineSubspace F (Fin m → F)) (hAne : (A : Set (Fin m → F)).Nonempty)
    (hA : IsSetInsdelLCC q δ ε (A : Set (Fin m → F))) :
    ∃ C' : (Fin (Module.finrank F A.direction) → F) →ᵃ[F] (Fin m → F),
      Function.Injective C' ∧ Set.range C' = (A : Set (Fin m → F)) ∧
        IsFieldInsdelLDC q δ ε C' := by
  obtain ⟨b, e, C', hC'_inj, hC'_range, hrec⟩ := affine_encoder_of_linear A hAne
  have hmem : ∀ x, C' x ∈ (A : Set (Fin m → F)) := fun x ↦ hC'_range ▸ Set.mem_range_self x
  obtain ⟨Dec, hDec⟩ :=
    adaptive_ldc_of_set_lcc_systematic hA C' hmem e (fun j z ↦ z - b (e j)) hrec
  exact ⟨C', hC'_inj, hC'_range, (isFieldInsdelLDC_iff q δ ε C').mpr ⟨Dec, hDec⟩⟩

/-- **Theorem 7 (affine non-adaptive case, `LCCreduction.tex:6-19`)**:
If `A : AffineSubspace F (Fin m → F)` is nonempty and is a non-adaptive `(q, δ, ε)`-insdel LCC,
then there is an injective affine encoder `C'` onto `A` that is a non-adaptive
`(q, δ, ε)`-insdel LDC. -/
theorem nonAdaptive_affine_lcc_to_ldc {q m : ℕ} {δ ε : ℝ} {F : Type*} [Field F] [DecidableEq F]
    (A : AffineSubspace F (Fin m → F)) (hAne : (A : Set (Fin m → F)).Nonempty)
    (hA : IsNonAdaptiveSetInsdelLCC q δ ε (A : Set (Fin m → F))) :
    ∃ C' : (Fin (Module.finrank F A.direction) → F) →ᵃ[F] (Fin m → F),
      Function.Injective C' ∧ Set.range C' = (A : Set (Fin m → F)) ∧
        IsNonAdaptiveFieldInsdelLDC q δ ε C' := by
  obtain ⟨b, e, C', hC'_inj, hC'_range, hrec⟩ := affine_encoder_of_linear A hAne
  have hmem : ∀ x, C' x ∈ (A : Set (Fin m → F)) := fun x ↦ hC'_range ▸ Set.mem_range_self x
  obtain ⟨Dec, hDec⟩ :=
    nonAdaptive_ldc_of_set_lcc_systematic hA C' hmem e (fun j z ↦ z - b (e j)) hrec
  exact ⟨C', hC'_inj, hC'_range,
    (isNonAdaptiveFieldInsdelLDC_iff q δ ε C').mpr ⟨Dec, hDec⟩⟩

/-- **Theorem 7 (linear private-key adaptive case, `LCCreduction.tex:17`)**:
A linear `(q, δ, ε)`-private-key insdel LCC yields a systematic linear `(q, δ, ε)`-private-key
insdel LDC with the same key distribution and error bound `μ_err`. -/
theorem privKey_linear_lcc_to_ldc {q m : ℕ} {δ ε μ_err : ℝ} {Key F : Type*} [Field F]
    [DecidableEq F] (keyDist : PMF Key) (C : TauCeti.LinearCode F (Fin m))
    (hC : IsSetFieldPrivKeyInsdelLCC q δ ε μ_err keyDist (C : Set (Fin m → F))) :
    ∃ C' : (Fin (Module.finrank F C) → F) →ₗ[F] (Fin m → F),
      Function.Injective C' ∧ Set.range C' = (C : Set (Fin m → F)) ∧
        IsFieldPrivKeyInsdelLDC q δ ε μ_err keyDist (fun _ ↦ C') := by
  obtain ⟨e, C', _, _, _, _, hinj, hrange, hsys⟩ := exists_systematic_linear_encoder C
  have hmem : ∀ x, C' x ∈ (C : Set (Fin m → F)) := fun x ↦ hrange ▸ Set.mem_range_self x
  exact ⟨C', hinj, hrange, privKey_ldc_of_set_lcc_systematic hC C' hmem e (fun _ z ↦ z) hsys⟩

/-- **Theorem 7 (linear private-key non-adaptive case, `LCCreduction.tex:17`)**:
A non-adaptive linear `(q, δ, ε)`-private-key insdel LCC yields a systematic non-adaptive linear
`(q, δ, ε)`-private-key insdel LDC. -/
theorem nonAdaptive_privKey_linear_lcc_to_ldc {q m : ℕ} {δ ε μ_err : ℝ} {Key F : Type*} [Field F]
    [DecidableEq F] (keyDist : PMF Key) (C : TauCeti.LinearCode F (Fin m))
    (hC : IsNonAdaptiveSetFieldPrivKeyInsdelLCC q δ ε μ_err keyDist (C : Set (Fin m → F))) :
    ∃ C' : (Fin (Module.finrank F C) → F) →ₗ[F] (Fin m → F),
      Function.Injective C' ∧ Set.range C' = (C : Set (Fin m → F)) ∧
        IsNonAdaptiveFieldPrivKeyInsdelLDC q δ ε μ_err keyDist (fun _ ↦ C') := by
  obtain ⟨e, C', _, _, _, _, hinj, hrange, hsys⟩ := exists_systematic_linear_encoder C
  have hmem : ∀ x, C' x ∈ (C : Set (Fin m → F)) := fun x ↦ hrange ▸ Set.mem_range_self x
  exact ⟨C', hinj, hrange,
    nonAdaptive_privKey_ldc_of_set_lcc_systematic hC C' hmem e (fun _ z ↦ z) hsys⟩

/-- **Theorem 7 (affine private-key adaptive case, `LCCreduction.tex:17`)**:
A nonempty affine `(q, δ, ε)`-private-key insdel LCC yields an injective affine
`(q, δ, ε)`-private-key insdel LDC with the same key distribution and error bound `μ_err`. -/
theorem privKey_affine_lcc_to_ldc {q m : ℕ} {δ ε μ_err : ℝ} {Key F : Type*} [Field F]
    [DecidableEq F] (keyDist : PMF Key) (A : AffineSubspace F (Fin m → F))
    (hAne : (A : Set (Fin m → F)).Nonempty)
    (hA : IsSetFieldPrivKeyInsdelLCC q δ ε μ_err keyDist (A : Set (Fin m → F))) :
    ∃ C' : (Fin (Module.finrank F A.direction) → F) →ᵃ[F] (Fin m → F),
      Function.Injective C' ∧ Set.range C' = (A : Set (Fin m → F)) ∧
        IsFieldPrivKeyInsdelLDC q δ ε μ_err keyDist (fun _ ↦ C') := by
  obtain ⟨b, e, C', hC'_inj, hC'_range, hrec⟩ := affine_encoder_of_linear A hAne
  have hmem : ∀ x, C' x ∈ (A : Set (Fin m → F)) := fun x ↦ hC'_range ▸ Set.mem_range_self x
  exact ⟨C', hC'_inj, hC'_range,
    privKey_ldc_of_set_lcc_systematic hA C' hmem e (fun j z ↦ z - b (e j)) hrec⟩

/-- **Theorem 7 (affine private-key non-adaptive case, `LCCreduction.tex:17`)**:
A nonempty non-adaptive affine `(q, δ, ε)`-private-key insdel LCC yields a non-adaptive injective
affine `(q, δ, ε)`-private-key insdel LDC. -/
theorem nonAdaptive_privKey_affine_lcc_to_ldc {q m : ℕ} {δ ε μ_err : ℝ} {Key F : Type*} [Field F]
    [DecidableEq F] (keyDist : PMF Key) (A : AffineSubspace F (Fin m → F))
    (hAne : (A : Set (Fin m → F)).Nonempty)
    (hA : IsNonAdaptiveSetFieldPrivKeyInsdelLCC q δ ε μ_err keyDist (A : Set (Fin m → F))) :
    ∃ C' : (Fin (Module.finrank F A.direction) → F) →ᵃ[F] (Fin m → F),
      Function.Injective C' ∧ Set.range C' = (A : Set (Fin m → F)) ∧
        IsNonAdaptiveFieldPrivKeyInsdelLDC q δ ε μ_err keyDist (fun _ ↦ C') := by
  obtain ⟨b, e, C', hC'_inj, hC'_range, hrec⟩ := affine_encoder_of_linear A hAne
  have hmem : ∀ x, C' x ∈ (A : Set (Fin m → F)) := fun x ↦ hC'_range ▸ Set.mem_range_self x
  exact ⟨C', hC'_inj, hC'_range,
    nonAdaptive_privKey_ldc_of_set_lcc_systematic hA C' hmem e (fun j z ↦ z - b (e j)) hrec⟩

private theorem bool_linear_systematic {m : ℕ} (C : TauCeti.LinearCode (ZMod 2) (Fin m)) :
    ∃ (e : Fin (Module.finrank (ZMod 2) C) ↪ Fin m)
      (C' : (Fin (Module.finrank (ZMod 2) C) → Bool) → (Fin m → Bool)),
      IsLinearEncoding C' ∧ Function.Injective C' ∧
        Set.range C' = vecOfZMod2 '' (C : Set (Fin m → ZMod 2)) ∧
        ∀ x j, C' x (e j) = x j := by
  obtain ⟨e, L, _, _, _, _, hinjL, hrangeL, hsysL⟩ := exists_systematic_linear_encoder C
  let C' : (Fin (Module.finrank (ZMod 2) C) → Bool) → (Fin m → Bool) :=
    fun x ↦ vecOfZMod2 (L (vecToZMod2 x))
  have hlin : IsLinearEncoding C' := ⟨L, fun x ↦ by simp [C']⟩
  have hinj : Function.Injective C' := fun x₁ x₂ h ↦ by
    have h1 := congrArg vecToZMod2 h
    simp only [C', vecToZMod2_vecOfZMod2] at h1
    simpa using congrArg vecOfZMod2 (hinjL h1)
  have hrange : Set.range C' = vecOfZMod2 '' (C : Set (Fin m → ZMod 2)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨L (vecToZMod2 x), hrangeL ▸ Set.mem_range_self _, rfl⟩
    · rintro ⟨z, hzC, rfl⟩
      obtain ⟨u, rfl⟩ := hrangeL.ge hzC
      exact ⟨vecOfZMod2 u, by simp [C']⟩
  exact ⟨e, C', hlin, hinj, hrange, fun x j ↦ by simp [C', hsysL (vecToZMod2 x) j]⟩

private theorem bool_affine_systematic {m : ℕ}
    (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (hAne : (A : Set (Fin m → ZMod 2)).Nonempty) :
    ∃ (b : Fin m → ZMod 2) (e : Fin (Module.finrank (ZMod 2) A.direction) ↪ Fin m)
      (C' : (Fin (Module.finrank (ZMod 2) A.direction) → Bool) → (Fin m → Bool)),
      IsAffineEncoding C' ∧ Function.Injective C' ∧
        Set.range C' = vecOfZMod2 '' (A : Set (Fin m → ZMod 2)) ∧
        ∀ x j, boolEquivZMod2.symm (boolEquivZMod2 (C' x (e j)) - b (e j)) = x j := by
  obtain ⟨b, e, C_aff, hC_inj, hC_range, hrec⟩ := affine_encoder_of_linear A hAne
  let C' : (Fin (Module.finrank (ZMod 2) A.direction) → Bool) → (Fin m → Bool) :=
    fun x ↦ vecOfZMod2 (C_aff (vecToZMod2 x))
  have haff : IsAffineEncoding C' := by
    refine ⟨C_aff.linear, C_aff 0, fun x ↦ ?_⟩
    have h0 :
        vecToZMod2 x +ᵥ (0 : Fin (Module.finrank (ZMod 2) A.direction) → ZMod 2) =
          vecToZMod2 x := by
      simp [vadd_eq_add]
    simp only [C', vecToZMod2_vecOfZMod2]
    conv_lhs => rw [← h0, AffineMap.map_vadd, vadd_eq_add]
  have hinj : Function.Injective C' := fun x₁ x₂ h ↦ by
    have h1 := congrArg vecToZMod2 h
    simp only [C', vecToZMod2_vecOfZMod2] at h1
    simpa using congrArg vecOfZMod2 (hC_inj h1)
  have hrange : Set.range C' = vecOfZMod2 '' (A : Set (Fin m → ZMod 2)) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨C_aff (vecToZMod2 x), hC_range ▸ Set.mem_range_self _, rfl⟩
    · rintro ⟨z, hzA, rfl⟩
      obtain ⟨u, rfl⟩ := hC_range.ge hzA
      exact ⟨vecOfZMod2 u, by simp [C']⟩
  have hsys : ∀ x j, boolEquivZMod2.symm (boolEquivZMod2 (C' x (e j)) - b (e j)) = x j := by
    intro x j
    simp only [C', vecOfZMod2_apply, Equiv.apply_symm_apply]
    rw [hrec (vecToZMod2 x) j, vecToZMod2_apply, Equiv.symm_apply_apply]
  exact ⟨b, e, C', haff, hinj, hrange, hsys⟩

private theorem privKey_bool_of_systematic {q k m : ℕ} {δ ε μ_err : ℝ} {Key : Type*}
    {keyDist : PMF Key} {S_set : Set (Fin m → Bool)}
    (hS : IsSetFieldPrivKeyInsdelLCC q δ ε μ_err keyDist S_set)
    (C' : (Fin k → Bool) → (Fin m → Bool)) (hC'_mem : ∀ x, C' x ∈ S_set)
    (coord : Fin k → Fin m) (post : Fin k → Bool → Bool)
    (hrec : ∀ x j, post j (C' x (coord j)) = x j) :
    ∃ S : PrivKeyScheme Key Bool k m q,
      S.keyDist = keyDist ∧ (∀ R, S.enc R = C') ∧ IsPrivKeyInsdelLDCAtError S δ ε μ_err := by
  rw [isSetFieldPrivKeyInsdelLCC_def] at hS
  obtain ⟨dec, hdec⟩ := hS
  let S : PrivKeyScheme Key Bool k m q :=
    { keyDist := keyDist
      enc := fun _ ↦ C'
      dec := fun R m' j ↦ (dec R m' (coord j)).map (QueryTree.mapOut (post j)) }
  refine ⟨S, rfl, fun _ ↦ rfl, ?_⟩
  rw [isPrivKeyInsdelLDCAtError_def]
  intro A x
  let A_lcc : SetPrivKeyAdversary Bool m := fun c ↦ A x c
  have hprob_le := bind_map_decide_mono_toReal keyDist (fun _ ↦ A x (C' x))
    (fun R w ↦ IsFoolingWord S δ ε x R w)
    (fun R w ↦ IsSetLCCFoolingWord dec δ ε (C' x) R w) ?_
  · have hprob_eq : privKeyFoolProb S δ ε A x ≤
        setPrivKeyLCCFoolProb keyDist dec δ ε A_lcc (C' x) := by
      rw [privKeyFoolProb_def]
      exact hprob_le
    exact hprob_eq.trans (hdec (C' x) (hC'_mem x) A_lcc)
  · rintro R w ⟨hdist, j, hj⟩
    refine ⟨hdist, coord j, ?_⟩
    have htree := treeDecProb_le_mapOut (dec R w.1 (coord j)) w.2 (post j) (C' x (coord j))
    rw [hrec x j] at htree
    exact htree.trans_lt hj

private theorem nonAdaptive_privKey_bool_of_systematic {q k m : ℕ} {δ ε μ_err : ℝ} {Key : Type*}
    {keyDist : PMF Key} {S_set : Set (Fin m → Bool)}
    (hS : IsNonAdaptiveSetFieldPrivKeyInsdelLCC q δ ε μ_err keyDist S_set)
    (C' : (Fin k → Bool) → (Fin m → Bool)) (hC'_mem : ∀ x, C' x ∈ S_set)
    (coord : Fin k → Fin m) (post : Fin k → Bool → Bool)
    (hrec : ∀ x j, post j (C' x (coord j)) = x j) :
    ∃ S : NonAdaptivePrivKeyScheme Key Bool k m q,
      S.keyDist = keyDist ∧ (∀ R, S.enc R = C') ∧
        IsNonAdaptivePrivKeyInsdelLDCAtError S δ ε μ_err := by
  rw [isNonAdaptiveSetFieldPrivKeyInsdelLCC_def] at hS
  obtain ⟨dec, hdec⟩ := hS
  let S : NonAdaptivePrivKeyScheme Key Bool k m q :=
    { keyDist := keyDist
      enc := fun _ ↦ C'
      dec := fun R m' j ↦ (dec R m' (coord j)).map (NonAdaptiveRule.mapOut (post j)) }
  refine ⟨S, rfl, fun _ ↦ rfl, ?_⟩
  rw [isNonAdaptivePrivKeyInsdelLDCAtError_def, isPrivKeyInsdelLDCAtError_def]
  intro A x
  let A_lcc : SetPrivKeyAdversary Bool m := fun c ↦ A x c
  have hprob_le := bind_map_decide_mono_toReal keyDist (fun _ ↦ A x (C' x))
    (fun R w ↦ IsFoolingWord S.toPrivKeyScheme δ ε x R w)
    (fun R w ↦ IsSetLCCFoolingWord (fun R ↦ (dec R).toAdaptive) δ ε (C' x) R w) ?_
  · have hprob_eq : privKeyFoolProb S.toPrivKeyScheme δ ε A x ≤
        setPrivKeyLCCFoolProb keyDist (fun R ↦ (dec R).toAdaptive) δ ε A_lcc (C' x) := by
      rw [privKeyFoolProb_def]
      exact hprob_le
    exact hprob_eq.trans (hdec (C' x) (hC'_mem x) A_lcc)
  · rintro R w ⟨hdist, j, hj⟩
    refine ⟨hdist, coord j, ?_⟩
    have htree : treeDecProb ((dec R).toAdaptive w.1 (coord j)) w.2 (C' x (coord j)) ≤
        treeDecProb (S.toPrivKeyScheme.dec R w.1 j) w.2 (x j) := by
      rw [NonAdaptivePrivKeyScheme.toPrivKeyScheme_dec, treeDecProb_toAdaptive,
        treeDecProb_toAdaptive]
      simpa only [hrec x j] using
        nonAdaptiveDecProb_le_mapOut (dec R w.1 (coord j)) w.2 (post j) (C' x (coord j))
    exact htree.trans_lt hj

/-- **Theorem 7 (`Bool` linear adaptive specialization, `LCCreduction.tex:6-19`)**:
Any binary linear code `C : TauCeti.LinearCode (ZMod 2) (Fin m)` whose Boolean realization
`vecOfZMod2 '' C` is a `(q, δ, ε)`-insdel LCC admits an injective `IsLinearEncoding` binary
`(q, δ, ε)`-insdel LDC. -/
theorem bool_linear_lcc_to_ldc {q m : ℕ} {δ ε : ℝ} (C : TauCeti.LinearCode (ZMod 2) (Fin m))
    (hC : IsSetInsdelLCC q δ ε (vecOfZMod2 '' (C : Set (Fin m → ZMod 2)))) :
    ∃ C' : (Fin (Module.finrank (ZMod 2) C) → Bool) → (Fin m → Bool),
      IsLinearEncoding C' ∧ Function.Injective C' ∧
        Set.range C' = vecOfZMod2 '' (C : Set (Fin m → ZMod 2)) ∧ IsInsdelLDC q δ ε C' := by
  obtain ⟨e, C', hlin, hinj, hrange, hsys⟩ := bool_linear_systematic C
  have hmem : ∀ x, C' x ∈ vecOfZMod2 '' (C : Set (Fin m → ZMod 2)) :=
    fun x ↦ hrange ▸ Set.mem_range_self x
  obtain ⟨Dec, hDec⟩ := adaptive_ldc_of_set_lcc_systematic hC C' hmem e (fun _ z ↦ z) hsys
  exact ⟨C', hlin, hinj, hrange, (isInsdelLDC_def q δ ε C').mpr ⟨Dec, hDec⟩⟩

/-- **Theorem 7 (`Bool` linear non-adaptive specialization, `LCCreduction.tex:6-19`)**:
Non-adaptive binary linear specialization of Theorem 7. -/
theorem nonAdaptive_bool_linear_lcc_to_ldc {q m : ℕ} {δ ε : ℝ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin m))
    (hC : IsNonAdaptiveSetInsdelLCC q δ ε (vecOfZMod2 '' (C : Set (Fin m → ZMod 2)))) :
    ∃ C' : (Fin (Module.finrank (ZMod 2) C) → Bool) → (Fin m → Bool),
      IsLinearEncoding C' ∧ Function.Injective C' ∧
        Set.range C' = vecOfZMod2 '' (C : Set (Fin m → ZMod 2)) ∧
        IsNonAdaptiveInsdelLDC q δ ε C' := by
  obtain ⟨e, C', hlin, hinj, hrange, hsys⟩ := bool_linear_systematic C
  have hmem : ∀ x, C' x ∈ vecOfZMod2 '' (C : Set (Fin m → ZMod 2)) :=
    fun x ↦ hrange ▸ Set.mem_range_self x
  obtain ⟨Dec, hDec⟩ := nonAdaptive_ldc_of_set_lcc_systematic hC C' hmem e (fun _ z ↦ z) hsys
  exact ⟨C', hlin, hinj, hrange, (isNonAdaptiveInsdelLDC_def q δ ε C').mpr ⟨Dec, hDec⟩⟩

/-- **Theorem 7 (`Bool` affine adaptive specialization, `LCCreduction.tex:6-19`)**:
Any nonempty binary affine subspace `A : AffineSubspace (ZMod 2) (Fin m → ZMod 2)` whose
Boolean realization `vecOfZMod2 '' A` is a `(q, δ, ε)`-insdel LCC admits an injective
`IsAffineEncoding` binary `(q, δ, ε)`-insdel LDC `C'`. -/
theorem bool_affine_lcc_to_ldc {q m : ℕ} {δ ε : ℝ}
    (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (hAne : (A : Set (Fin m → ZMod 2)).Nonempty)
    (hA : IsSetInsdelLCC q δ ε (vecOfZMod2 '' (A : Set (Fin m → ZMod 2)))) :
    ∃ C' : (Fin (Module.finrank (ZMod 2) A.direction) → Bool) → (Fin m → Bool),
      IsAffineEncoding C' ∧ Function.Injective C' ∧
        Set.range C' = vecOfZMod2 '' (A : Set (Fin m → ZMod 2)) ∧ IsInsdelLDC q δ ε C' := by
  obtain ⟨b, e, C', haff, hinj, hrange, hsys⟩ := bool_affine_systematic A hAne
  have hmem : ∀ x, C' x ∈ vecOfZMod2 '' (A : Set (Fin m → ZMod 2)) :=
    fun x ↦ hrange ▸ Set.mem_range_self x
  obtain ⟨Dec, hDec⟩ := adaptive_ldc_of_set_lcc_systematic hA C' hmem e
    (fun j z ↦ boolEquivZMod2.symm (boolEquivZMod2 z - b (e j))) hsys
  exact ⟨C', haff, hinj, hrange, (isInsdelLDC_def q δ ε C').mpr ⟨Dec, hDec⟩⟩

/-- **Theorem 7 (`Bool` affine non-adaptive specialization, `LCCreduction.tex:6-19`)**:
Non-adaptive binary affine specialization of Theorem 7. -/
theorem nonAdaptive_bool_affine_lcc_to_ldc {q m : ℕ} {δ ε : ℝ}
    (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (hAne : (A : Set (Fin m → ZMod 2)).Nonempty)
    (hA : IsNonAdaptiveSetInsdelLCC q δ ε (vecOfZMod2 '' (A : Set (Fin m → ZMod 2)))) :
    ∃ C' : (Fin (Module.finrank (ZMod 2) A.direction) → Bool) → (Fin m → Bool),
      IsAffineEncoding C' ∧ Function.Injective C' ∧
        Set.range C' = vecOfZMod2 '' (A : Set (Fin m → ZMod 2)) ∧
        IsNonAdaptiveInsdelLDC q δ ε C' := by
  obtain ⟨b, e, C', haff, hinj, hrange, hsys⟩ := bool_affine_systematic A hAne
  have hmem : ∀ x, C' x ∈ vecOfZMod2 '' (A : Set (Fin m → ZMod 2)) :=
    fun x ↦ hrange ▸ Set.mem_range_self x
  obtain ⟨Dec, hDec⟩ := nonAdaptive_ldc_of_set_lcc_systematic hA C' hmem e
    (fun j z ↦ boolEquivZMod2.symm (boolEquivZMod2 z - b (e j))) hsys
  exact ⟨C', haff, hinj, hrange, (isNonAdaptiveInsdelLDC_def q δ ε C').mpr ⟨Dec, hDec⟩⟩

/-- **Theorem 7 (`Bool` linear private-key adaptive specialization, `LCCreduction.tex:17`)**:
A binary linear private-key insdel LCC yields an injective `IsLinearEncoding` `PrivKeyScheme`
with the same key distribution and security bound `μ_err`. -/
theorem privKey_bool_linear_lcc_to_ldc {q m : ℕ} {δ ε μ_err : ℝ} {Key : Type*}
    (keyDist : PMF Key) (C : TauCeti.LinearCode (ZMod 2) (Fin m))
    (hC : IsSetFieldPrivKeyInsdelLCC q δ ε μ_err keyDist
      (vecOfZMod2 '' (C : Set (Fin m → ZMod 2)))) :
    ∃ S : PrivKeyScheme Key Bool (Module.finrank (ZMod 2) C) m q,
      S.keyDist = keyDist ∧
        (∃ C' : (Fin (Module.finrank (ZMod 2) C) → Bool) → (Fin m → Bool),
          IsLinearEncoding C' ∧ Function.Injective C' ∧
            Set.range C' = vecOfZMod2 '' (C : Set (Fin m → ZMod 2)) ∧
            (∀ R, S.enc R = C')) ∧
        IsPrivKeyInsdelLDCAtError S δ ε μ_err := by
  obtain ⟨e, C', hlin, hinj, hrange, hsys⟩ := bool_linear_systematic C
  have hmem : ∀ x, C' x ∈ vecOfZMod2 '' (C : Set (Fin m → ZMod 2)) :=
    fun x ↦ hrange ▸ Set.mem_range_self x
  obtain ⟨S, hk, henc, hsec⟩ :=
    privKey_bool_of_systematic hC C' hmem e (fun _ z ↦ z) hsys
  exact ⟨S, hk, ⟨C', hlin, hinj, hrange, henc⟩, hsec⟩

/-- **Theorem 7 (`Bool` linear private-key non-adaptive specialization, `LCCreduction.tex:17`)**:
Non-adaptive binary linear private-key specialization of Theorem 7. -/
theorem nonAdaptive_privKey_bool_linear_lcc_to_ldc {q m : ℕ} {δ ε μ_err : ℝ} {Key : Type*}
    (keyDist : PMF Key) (C : TauCeti.LinearCode (ZMod 2) (Fin m))
    (hC : IsNonAdaptiveSetFieldPrivKeyInsdelLCC q δ ε μ_err keyDist
      (vecOfZMod2 '' (C : Set (Fin m → ZMod 2)))) :
    ∃ S : NonAdaptivePrivKeyScheme Key Bool (Module.finrank (ZMod 2) C) m q,
      S.keyDist = keyDist ∧
        (∃ C' : (Fin (Module.finrank (ZMod 2) C) → Bool) → (Fin m → Bool),
          IsLinearEncoding C' ∧ Function.Injective C' ∧
            Set.range C' = vecOfZMod2 '' (C : Set (Fin m → ZMod 2)) ∧
            (∀ R, S.enc R = C')) ∧
        IsNonAdaptivePrivKeyInsdelLDCAtError S δ ε μ_err := by
  obtain ⟨e, C', hlin, hinj, hrange, hsys⟩ := bool_linear_systematic C
  have hmem : ∀ x, C' x ∈ vecOfZMod2 '' (C : Set (Fin m → ZMod 2)) :=
    fun x ↦ hrange ▸ Set.mem_range_self x
  obtain ⟨S, hk, henc, hsec⟩ :=
    nonAdaptive_privKey_bool_of_systematic hC C' hmem e (fun _ z ↦ z) hsys
  exact ⟨S, hk, ⟨C', hlin, hinj, hrange, henc⟩, hsec⟩

/-- **Theorem 7 (`Bool` affine private-key adaptive specialization, `LCCreduction.tex:17`)**:
A nonempty binary affine private-key insdel LCC yields an injective `IsAffineEncoding`
`PrivKeyScheme` with the same key distribution and security bound `μ_err`. -/
theorem privKey_bool_affine_lcc_to_ldc {q m : ℕ} {δ ε μ_err : ℝ} {Key : Type*}
    (keyDist : PMF Key) (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (hAne : (A : Set (Fin m → ZMod 2)).Nonempty)
    (hA : IsSetFieldPrivKeyInsdelLCC q δ ε μ_err keyDist
      (vecOfZMod2 '' (A : Set (Fin m → ZMod 2)))) :
    ∃ S : PrivKeyScheme Key Bool (Module.finrank (ZMod 2) A.direction) m q,
      S.keyDist = keyDist ∧
        (∃ C' : (Fin (Module.finrank (ZMod 2) A.direction) → Bool) → (Fin m → Bool),
          IsAffineEncoding C' ∧ Function.Injective C' ∧
            Set.range C' = vecOfZMod2 '' (A : Set (Fin m → ZMod 2)) ∧
            (∀ R, S.enc R = C')) ∧
        IsPrivKeyInsdelLDCAtError S δ ε μ_err := by
  obtain ⟨b, e, C', haff, hinj, hrange, hsys⟩ := bool_affine_systematic A hAne
  have hmem : ∀ x, C' x ∈ vecOfZMod2 '' (A : Set (Fin m → ZMod 2)) :=
    fun x ↦ hrange ▸ Set.mem_range_self x
  obtain ⟨S, hk, henc, hsec⟩ := privKey_bool_of_systematic hA C' hmem e
    (fun j z ↦ boolEquivZMod2.symm (boolEquivZMod2 z - b (e j))) hsys
  exact ⟨S, hk, ⟨C', haff, hinj, hrange, henc⟩, hsec⟩

/-- **Theorem 7 (`Bool` affine private-key non-adaptive specialization, `LCCreduction.tex:17`)**:
Non-adaptive binary affine private-key specialization of Theorem 7. -/
theorem nonAdaptive_privKey_bool_affine_lcc_to_ldc {q m : ℕ} {δ ε μ_err : ℝ} {Key : Type*}
    (keyDist : PMF Key) (A : AffineSubspace (ZMod 2) (Fin m → ZMod 2))
    (hAne : (A : Set (Fin m → ZMod 2)).Nonempty)
    (hA : IsNonAdaptiveSetFieldPrivKeyInsdelLCC q δ ε μ_err keyDist
      (vecOfZMod2 '' (A : Set (Fin m → ZMod 2)))) :
    ∃ S : NonAdaptivePrivKeyScheme Key Bool (Module.finrank (ZMod 2) A.direction) m q,
      S.keyDist = keyDist ∧
        (∃ C' : (Fin (Module.finrank (ZMod 2) A.direction) → Bool) → (Fin m → Bool),
          IsAffineEncoding C' ∧ Function.Injective C' ∧
            Set.range C' = vecOfZMod2 '' (A : Set (Fin m → ZMod 2)) ∧
            (∀ R, S.enc R = C')) ∧
        IsNonAdaptivePrivKeyInsdelLDCAtError S δ ε μ_err := by
  obtain ⟨b, e, C', haff, hinj, hrange, hsys⟩ := bool_affine_systematic A hAne
  have hmem : ∀ x, C' x ∈ vecOfZMod2 '' (A : Set (Fin m → ZMod 2)) :=
    fun x ↦ hrange ▸ Set.mem_range_self x
  obtain ⟨S, hk, henc, hsec⟩ := nonAdaptive_privKey_bool_of_systematic hA C' hmem e
    (fun j z ↦ boolEquivZMod2.symm (boolEquivZMod2 z - b (e j))) hsys
  exact ⟨S, hk, ⟨C', haff, hinj, hrange, henc⟩, hsec⟩

end Papers.arxiv_2111_01060
