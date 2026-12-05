module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-An Hsu, Hsu-Lin Chien, Han-Chun Chan,
   Bin-Shun Sun, Yuan-Ting Huang, "On the Refinement of Certain Statistics on Alternating
   Words", arXiv:2106.06864v1, https://arxiv.org/abs/2106.06864. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2106_06864.AlternatingPaths
import Mathlib.Tactic

/-!
# Path Connectability and Existence Criteria for Three Plates

This module formalizes the first part of Section 5 of Chia-An Hsu, Hsu-Lin Chien, Han-Chun Chan,
Bin-Shun Sun, and Yuan-Ting Huang, *"On the Refinement of Certain Statistics on Alternating
Words"* (`arXiv:2106.06864v1`), under standard Lean axioms.

Given a reflection-multiplicity vector `(a₁, a₂, a₃) ∈ ℤ³` for three parallel glass plates, we
develop path concatenation (`[P₁, P₂]`) and establish explicit linear-inequality criteria for the
existence of a path corresponding to `(a₁, a₂, a₃)` in both the even-weight and odd-weight
regimes.

## Main declarations

* `Papers.arxiv_2106_06864.pathOfWord`: the glass-plate path `P_w` associated with an
  alternating word `w`.
* `Papers.arxiv_2106_06864.Connectable`, `Papers.arxiv_2106_06864.connectPaths`:
  connectability of two paths `P₁, P₂` and their concatenated path `[P₁, P₂]`.
* `Papers.arxiv_2106_06864.path21`, `Papers.arxiv_2106_06864.path32`,
  `Papers.arxiv_2106_06864.path31`, `Papers.arxiv_2106_06864.connectable_basic_pairs`:
  the three basic length-`2` paths over `Fin 3` and connectability of their six valid ordered
  pairs.
* `Papers.arxiv_2106_06864.exists_path_three_even_iff`: triangle-inequality characterization
  of vectors `(a₁, a₂, a₃) ∈ ℤ_{\ge 0}^3` of even sum realized by a path within `3` plates.
* `Papers.arxiv_2106_06864.exists_path_three_odd_iff`: complete characterization of vectors
  `(a₁, a₂, a₃) ∈ ℤ_{\ge 0}^3` of odd sum realized by a path within `3` plates, together with
  counterexamples `exists_path_odd_counterexample_113` and
  `exists_path_odd_family_counterexample` to the unamended two-branch disjunction.

## Source correspondence

* Section 5, p. 10, initial observation (`N(x, y, z) ≠ 0`):
  `exists_correspondsToVec_iff_pathCount_ne_zero` (exported from `AlternatingPaths`).
* Section 5, Definition 5.1: `pathOfWord`, `pathOfWord_def`, `pathOfWord_plates`.
* Section 5, Definition 5.2: `Connectable`, `connectable_iff`, `connectPaths`,
  `connectPaths_def`, `connectPaths_plates`, `reflectionVec_connectPaths`.
* Section 5, Lemma 5.3: `path21`, `path32`, `path31`,
  `connectable_basic_pairs`.
* Section 5, Theorem 5.4: `exists_path_three_even_iff`.
* Section 5, Corollary 5.5: `exists_path_three_odd_iff`,
  `exists_path_odd_counterexample_113`, `exists_path_odd_family_counterexample`.

## Formalization Notes

* Section 5, Corollary 5.5 (`arXiv:2106.06864v1`, p. 11, lines 602–612): for `(a₁, a₂, a₃)` with
  `a₁, a₂, a₃ ≥ 0` and `a₁ + a₂ + a₃` odd, the source statement lists only (1) the three triangle
  inequalities and (2) `(a₁, a₂, a₃) = (α, α + 1, 0)` with `α ≥ 0`. This omits the family
  `a₁ + a₂ + 1 = a₃` realized by alternating words with the third plate at every odd position
  (`1`-indexed) and `a₁` first-plate, `a₂` second-plate reflections at the remaining positions
  (for instance `w = 31323` realizing `(1, 1, 3)`). Note that the closed form
  `b³_{2n+1} = C(n + 2, 2) + 1` in Theorem 5.6 already counts this family (`n + 1` vectors of
  total weight `2n + 1` satisfying `a₁ + a₂ = n` and `a₃ = n + 1`). We formalize the concrete
  strictly positive counterexample `(1, 1, 3)` in `exists_path_odd_counterexample_113`, the full
  two-parameter family `(α, β, α + β + 1)` in `exists_path_odd_family_counterexample`, and the
  repaired characterization in `exists_path_three_odd_iff`.
-/

public section

namespace Papers.arxiv_2106_06864

/-! ### Path Construction `P_w` and Connectability `[P₁, P₂]` -/

/-- The glass-plate path `P_w` corresponding to an alternating word `w` over `Fin n`. -/
def pathOfWord {n : ℕ} (w : List (Fin n)) (hw : IsAlternatingWord w) : GlassPath n :=
  ⟨w, hw⟩

lemma pathOfWord_def {n : ℕ} (w : List (Fin n)) (hw : IsAlternatingWord w) :
    pathOfWord w hw = ⟨w, hw⟩ := by rfl

@[simp, grind =]
lemma pathOfWord_plates {n : ℕ} (w : List (Fin n)) (hw : IsAlternatingWord w) :
    (pathOfWord w hw).plates = w := by rfl

@[simp, grind =]
lemma length_pathOfWord {n : ℕ} (w : List (Fin n)) (hw : IsAlternatingWord w) :
    (pathOfWord w hw).length = w.length := by
  rw [pathOfWord_def, GlassPath.length_mk]

/-- Two glass-plate paths `P₁` and `P₂` are connectable if the concatenation
`P₁.plates ++ P₂.plates` of their underlying words is an alternating word. -/
def Connectable {n : ℕ} (P₁ P₂ : GlassPath n) : Prop :=
  IsAlternatingWord (P₁.plates ++ P₂.plates)

lemma connectable_def {n : ℕ} (P₁ P₂ : GlassPath n) :
    Connectable P₁ P₂ ↔ IsAlternatingWord (P₁.plates ++ P₂.plates) := by rfl

@[simp, grind =]
lemma connectable_iff {n : ℕ} (P₁ P₂ : GlassPath n) :
    Connectable P₁ P₂ ↔ IsAlternatingWord (P₁.plates ++ P₂.plates) := by rfl

instance instDecidableConnectable {n : ℕ} (P₁ P₂ : GlassPath n) :
    Decidable (Connectable P₁ P₂) :=
  decidable_of_iff (IsAlternatingWord (P₁.plates ++ P₂.plates)) (connectable_iff P₁ P₂).symm

/-- The connected path `[P₁, P₂]` formed by concatenating two connectable paths `P₁` and `P₂`. -/
def connectPaths {n : ℕ} (P₁ P₂ : GlassPath n) (h : Connectable P₁ P₂) : GlassPath n :=
  ⟨P₁.plates ++ P₂.plates, h⟩

lemma connectPaths_def {n : ℕ} (P₁ P₂ : GlassPath n) (h : Connectable P₁ P₂) :
    connectPaths P₁ P₂ h = ⟨P₁.plates ++ P₂.plates, (connectable_iff P₁ P₂).mp h⟩ := by rfl

@[simp, grind =]
lemma connectPaths_plates {n : ℕ} (P₁ P₂ : GlassPath n) (h : Connectable P₁ P₂) :
    (connectPaths P₁ P₂ h).plates = P₁.plates ++ P₂.plates := by rfl

@[simp, grind =]
lemma length_connectPaths {n : ℕ} (P₁ P₂ : GlassPath n) (h : Connectable P₁ P₂) :
    (connectPaths P₁ P₂ h).length = P₁.length + P₂.length := by
  simp [GlassPath.length_def]

@[simp, grind =]
lemma reflectionVec_connectPaths {n : ℕ} (P₁ P₂ : GlassPath n) (h : Connectable P₁ P₂) :
    (connectPaths P₁ P₂ h).reflectionVec = P₁.reflectionVec + P₂.reflectionVec := by
  ext k
  simp [GlassPath.reflectionVec_apply, List.count_append, Nat.cast_add]

lemma startsAtFirstPlate_connectPaths {n : ℕ} {P₁ P₂ : GlassPath n} (h : Connectable P₁ P₂)
    (h₁ : P₁.StartsAtFirstPlate) (h₂ : P₂.StartsAtFirstPlate) :
    (connectPaths P₁ P₂ h).StartsAtFirstPlate := by
  rw [GlassPath.startsAtFirstPlate_def] at h₁ h₂ ⊢
  rw [connectPaths_plates]
  cases hp : P₁.plates with
  | nil => simpa [hp] using h₂
  | cons a rest => simpa [hp] using h₁

lemma startsAtFirstPlate_connectPaths_of_ne_nil {n : ℕ} {P₁ P₂ : GlassPath n}
    (h : Connectable P₁ P₂) (hne : P₁.plates ≠ []) (h₁ : P₁.StartsAtFirstPlate) :
    (connectPaths P₁ P₂ h).StartsAtFirstPlate := by
  rw [GlassPath.startsAtFirstPlate_def] at h₁ ⊢
  rw [connectPaths_plates, List.head?_append_of_ne_nil _ hne]
  exact h₁

lemma connectable_of_even_length {n : ℕ} {P₁ P₂ : GlassPath n} (he : Even P₁.length) :
    Connectable P₁ P₂ ↔ ∀ x ∈ P₁.plates.getLast?, ∀ y ∈ P₂.plates.head?, x < y := by
  rw [connectable_iff, isAlternatingWord_append_of_even (by rwa [← GlassPath.length_def])]
  simp [P₁.isAlternating, P₂.isAlternating]

/-! ### Basic Length-2 Paths on `Fin 3` and Connectable Pairs -/

/-- The basic length-`2` path `P_{21}` on `3` glass plates (`[1, 0]` in `0`-indexed `Fin 3`). -/
def path21 : GlassPath 3 := pathOfWord [1, 0] (by simp)

/-- The basic length-`2` path `P_{32}` on `3` glass plates (`[2, 1]` in `0`-indexed `Fin 3`). -/
def path32 : GlassPath 3 := pathOfWord [2, 1] (by simp)

/-- The basic length-`2` path `P_{31}` on `3` glass plates (`[2, 0]` in `0`-indexed `Fin 3`). -/
def path31 : GlassPath 3 := pathOfWord [2, 0] (by simp)

@[simp, grind =]
lemma path21_plates : path21.plates = [1, 0] := by rfl

@[simp, grind =]
lemma path32_plates : path32.plates = [2, 1] := by rfl

@[simp, grind =]
lemma path31_plates : path31.plates = [2, 0] := by rfl

@[simp, grind =]
lemma length_path21 : path21.length = 2 := by simp [path21]

@[simp, grind =]
lemma length_path32 : path32.length = 2 := by simp [path32]

@[simp, grind =]
lemma length_path31 : path31.length = 2 := by simp [path31]

@[simp, grind =]
lemma reflectionVec_path21 : path21.reflectionVec = ![1, 1, 0] := by
  ext k; rw [GlassPath.reflectionVec_apply, path21_plates]; fin_cases k <;> decide

@[simp, grind =]
lemma reflectionVec_path32 : path32.reflectionVec = ![0, 1, 1] := by
  ext k; rw [GlassPath.reflectionVec_apply, path32_plates]; fin_cases k <;> decide

@[simp, grind =]
lemma reflectionVec_path31 : path31.reflectionVec = ![1, 0, 1] := by
  ext k; rw [GlassPath.reflectionVec_apply, path31_plates]; fin_cases k <;> decide

lemma connectable_path21_path32 : Connectable path21 path32 := by decide
lemma connectable_path32_path31 : Connectable path32 path31 := by decide
lemma connectable_path21_path21 : Connectable path21 path21 := by decide
lemma connectable_path32_path32 : Connectable path32 path32 := by decide
lemma connectable_path31_path31 : Connectable path31 path31 := by decide
lemma connectable_path21_path31 : Connectable path21 path31 := by decide

/-- The six ordered pairs `(P_{21}, P_{32})`, `(P_{32}, P_{31})`, `(P_{21}, P_{21})`,
`(P_{32}, P_{32})`, `(P_{31}, P_{31})`, and `(P_{21}, P_{31})` of basic length-`2` paths over
`Fin 3` are all connectable. -/
theorem connectable_basic_pairs :
    Connectable path21 path32 ∧
      Connectable path32 path31 ∧
      Connectable path21 path21 ∧
      Connectable path32 path32 ∧
      Connectable path31 path31 ∧
      Connectable path21 path31 :=
  ⟨connectable_path21_path32, connectable_path32_path31, connectable_path21_path21,
    connectable_path32_path32, connectable_path31_path31, connectable_path21_path31⟩

/-! ### Iterated Concatenation and Even-Weight Existence Criterion on Three Plates -/

private lemma even_length_path21 : Even path21.length := ⟨1, by simp⟩
private lemma even_length_path32 : Even path32.length := ⟨1, by simp⟩
private lemma even_length_path31 : Even path31.length := ⟨1, by simp⟩

private lemma plates_path21_ne_nil : path21.plates ≠ [] := by simp
private lemma plates_path32_ne_nil : path32.plates ≠ [] := by simp
private lemma plates_path31_ne_nil : path31.plates ≠ [] := by simp

private lemma iterConnect_step {n : ℕ} {P Q : GlassPath n} (he : Even P.length)
    (hPP : Connectable P P) (hQ : Q = GlassPath.empty n ∨ Q.plates.head? = P.plates.head?) :
    Connectable P Q := by
  rw [connectable_of_even_length he]
  rcases hQ with rfl | hhead
  · simp
  · rw [hhead]
    exact (connectable_of_even_length he).mp hPP

private def iterConnectAux {n : ℕ} (P : GlassPath n) (he : Even P.length) (hne : P.plates ≠ [])
    (hPP : Connectable P P) :
    ℕ → {Q : GlassPath n // Q = GlassPath.empty n ∨ Q.plates.head? = P.plates.head?}
  | 0 => ⟨GlassPath.empty n, Or.inl rfl⟩
  | k + 1 =>
    let prev := iterConnectAux P he hne hPP k
    ⟨connectPaths P prev.1 (iterConnect_step he hPP prev.2),
      Or.inr (by rw [connectPaths_plates, List.head?_append_of_ne_nil _ hne])⟩

private def iterConnect {n : ℕ} (P : GlassPath n) (he : Even P.length) (hne : P.plates ≠ [])
    (hPP : Connectable P P) (k : ℕ) : GlassPath n :=
  (iterConnectAux P he hne hPP k).1

private lemma iterConnect_zero {n : ℕ} (P : GlassPath n) (he : Even P.length)
    (hne : P.plates ≠ []) (hPP : Connectable P P) :
    iterConnect P he hne hPP 0 = GlassPath.empty n := rfl

private lemma iterConnect_succ {n : ℕ} (P : GlassPath n) (he : Even P.length)
    (hne : P.plates ≠ []) (hPP : Connectable P P) (k : ℕ) :
    iterConnect P he hne hPP (k + 1) =
      connectPaths P (iterConnect P he hne hPP k)
        (iterConnect_step he hPP (iterConnectAux P he hne hPP k).2) := rfl

private lemma even_length_iterConnect {n : ℕ} (P : GlassPath n) (he : Even P.length)
    (hne : P.plates ≠ []) (hPP : Connectable P P) (k : ℕ) :
    Even (iterConnect P he hne hPP k).length := by
  induction k with
  | zero => exact ⟨0, by simp [iterConnect_zero]⟩
  | succ k ih =>
    rw [iterConnect_succ, length_connectPaths]
    exact he.add ih

private lemma reflectionVec_iterConnect {n : ℕ} (P : GlassPath n) (he : Even P.length)
    (hne : P.plates ≠ []) (hPP : Connectable P P) (k : ℕ) :
    (iterConnect P he hne hPP k).reflectionVec = (k : ℤ) • P.reflectionVec := by
  induction k with
  | zero => simp [iterConnect_zero]
  | succ k ih =>
    rw [iterConnect_succ, reflectionVec_connectPaths, ih]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

private lemma head?_iterConnect {n : ℕ} (P : GlassPath n) (he : Even P.length)
    (hne : P.plates ≠ []) (hPP : Connectable P P) (k : ℕ) :
    iterConnect P he hne hPP k = GlassPath.empty n ∨
      (iterConnect P he hne hPP k).plates.head? = P.plates.head? :=
  (iterConnectAux P he hne hPP k).2

private lemma getLast?_iterConnect {n : ℕ} (P : GlassPath n) (he : Even P.length)
    (hne : P.plates ≠ []) (hPP : Connectable P P) (k : ℕ) :
    iterConnect P he hne hPP k = GlassPath.empty n ∨
      (iterConnect P he hne hPP k).plates.getLast? = P.plates.getLast? := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    refine Or.inr ?_
    rcases ih with h0 | hlast
    · rw [iterConnect_succ, connectPaths_plates, h0, GlassPath.empty_plates, List.append_nil]
    · have hne' : (iterConnect P he hne hPP k).plates ≠ [] := fun hnil ↦ by
        rw [hnil, List.getLast?_nil] at hlast
        exact hne (List.getLast?_eq_none_iff.mp hlast.symm)
      rw [iterConnect_succ, connectPaths_plates, List.getLast?_append_of_ne_nil _ hne', hlast]

private lemma connectable_iter_path32_path31 (y z : ℕ) :
    Connectable
      (iterConnect path32 even_length_path32 plates_path32_ne_nil connectable_path32_path32 y)
      (iterConnect path31 even_length_path31 plates_path31_ne_nil connectable_path31_path31 z) := by
  rw [connectable_of_even_length (even_length_iterConnect _ _ _ _ y)]
  rcases getLast?_iterConnect path32 even_length_path32 plates_path32_ne_nil
      connectable_path32_path32 y with h0 | hy
  · simp [h0]
  · rcases head?_iterConnect path31 even_length_path31 plates_path31_ne_nil
        connectable_path31_path31 z with h0' | hz
    · simp [h0']
    · rw [hy, hz]
      exact (connectable_of_even_length even_length_path32).mp connectable_path32_path31

private lemma connectable_iter_path21_path32_path31 (x y z : ℕ) :
    Connectable
      (iterConnect path21 even_length_path21 plates_path21_ne_nil connectable_path21_path21 x)
      (connectPaths
        (iterConnect path32 even_length_path32 plates_path32_ne_nil connectable_path32_path32 y)
        (iterConnect path31 even_length_path31 plates_path31_ne_nil connectable_path31_path31 z)
        (connectable_iter_path32_path31 y z)) := by
  rw [connectable_of_even_length (even_length_iterConnect _ _ _ _ x)]
  rcases getLast?_iterConnect path21 even_length_path21 plates_path21_ne_nil
      connectable_path21_path21 x with h0 | hx
  · simp [h0]
  · rw [hx, connectPaths_plates]
    rcases head?_iterConnect path32 even_length_path32 plates_path32_ne_nil
        connectable_path32_path32 y with hy0 | hy
    · rw [hy0, GlassPath.empty_plates, List.nil_append]
      rcases head?_iterConnect path31 even_length_path31 plates_path31_ne_nil
          connectable_path31_path31 z with hz0 | hz
      · simp [hz0]
      · rw [hz]
        exact (connectable_of_even_length even_length_path21).mp connectable_path21_path31
    · have hQ2ne : (iterConnect path32 even_length_path32 plates_path32_ne_nil
          connectable_path32_path32 y).plates ≠ [] := fun hnil ↦ by
        rw [hnil, List.head?_nil] at hy
        simp at hy
      rw [List.head?_append_of_ne_nil _ hQ2ne, hy]
      exact (connectable_of_even_length even_length_path21).mp connectable_path21_path32

private def evenThreePath (x y z : ℕ) : GlassPath 3 :=
  connectPaths
    (iterConnect path21 even_length_path21 plates_path21_ne_nil connectable_path21_path21 x)
    (connectPaths
      (iterConnect path32 even_length_path32 plates_path32_ne_nil connectable_path32_path32 y)
      (iterConnect path31 even_length_path31 plates_path31_ne_nil connectable_path31_path31 z)
      (connectable_iter_path32_path31 y z))
    (connectable_iter_path21_path32_path31 x y z)

private lemma even_length_evenThreePath (x y z : ℕ) : Even (evenThreePath x y z).length := by
  rw [evenThreePath, length_connectPaths, length_connectPaths]
  exact (even_length_iterConnect _ _ _ _ x).add
    ((even_length_iterConnect _ _ _ _ y).add (even_length_iterConnect _ _ _ _ z))

private lemma reflectionVec_evenThreePath (x y z : ℕ) :
    (evenThreePath x y z).reflectionVec =
      ![(x : ℤ) + (z : ℤ), (x : ℤ) + (y : ℤ), (y : ℤ) + (z : ℤ)] := by
  rw [evenThreePath, reflectionVec_connectPaths, reflectionVec_connectPaths,
    reflectionVec_iterConnect, reflectionVec_iterConnect, reflectionVec_iterConnect,
    reflectionVec_path21, reflectionVec_path32, reflectionVec_path31]
  ext k
  fin_cases k <;> simp

private lemma even_alternatingWord_three_counts :
    ∀ (k : ℕ) (w : List (Fin 3)),
      IsAlternatingWord w → w.length = 2 * k →
      ∃ x y z : ℕ,
        w.count 0 = x + z ∧ w.count 1 = x + y ∧ w.count 2 = y + z
  | 0, w, _, hlen => by
    have hnil : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst hnil
    exact ⟨0, 0, 0, by simp, by simp, by simp⟩
  | k + 1, w, hw, hlen => by
    rcases w with _ | ⟨b₀, _ | ⟨b₁, rest⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · have happ : IsAlternatingWord ([b₀, b₁] ++ rest) := hw
      rcases (isAlternatingWord_append_of_even (w₁ := [b₀, b₁]) (w₂ := rest) ⟨1, rfl⟩).mp happ with
        ⟨hb, hrest, _⟩
      rw [isAlternatingWord_pair_iff] at hb
      have hrest_len : rest.length = 2 * k := by simp at hlen; omega
      rcases even_alternatingWord_three_counts k rest hrest hrest_len with
        ⟨x', y', z', hx0, hx1, hx2⟩
      fin_cases b₀ <;> fin_cases b₁
      · exact absurd hb (by decide)
      · exact absurd hb (by decide)
      · exact absurd hb (by decide)
      · refine ⟨x' + 1, y', z', ?_, ?_, ?_⟩ <;> simp [hx0, hx1, hx2] <;> omega
      · exact absurd hb (by decide)
      · exact absurd hb (by decide)
      · refine ⟨x', y', z' + 1, ?_, ?_, ?_⟩ <;> simp [hx0, hx1, hx2] <;> omega
      · refine ⟨x', y' + 1, z', ?_, ?_, ?_⟩ <;> simp [hx0, hx1, hx2] <;> omega
      · exact absurd hb (by decide)

/-- Expansion of a vector `v : Fin 3 → ℤ` in `![v 0, v 1, v 2]` notation. -/
lemma vec3_eq (v : Fin 3 → ℤ) : v = ![v 0, v 1, v 2] := by
  ext k; fin_cases k <;> rfl

/-- For `(a₁, a₂, a₃) ∈ ℤ³` with `a₁, a₂, a₃ ≥ 0` and `a₁ + a₂ + a₃` even, there exists a path
within `3` glass plates corresponding to `(a₁, a₂, a₃)` if and only if the triangle inequalities
`a₁ + a₂ ≥ a₃`, `a₂ + a₃ ≥ a₁`, and `a₃ + a₁ ≥ a₂` all hold. -/
theorem exists_path_three_even_iff {a₁ a₂ a₃ : ℤ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (heven : Even (a₁ + a₂ + a₃)) :
    (∃ P : GlassPath 3, P.CorrespondsToVec (![a₁, a₂, a₃] : Fin 3 → ℤ)) ↔
      (a₁ + a₂ ≥ a₃ ∧ a₂ + a₃ ≥ a₁ ∧ a₃ + a₁ ≥ a₂) := by
  constructor
  · rintro ⟨P, hP⟩
    rw [GlassPath.correspondsToVec_iff] at hP
    rcases hP with ⟨_, hv⟩
    have hc0 : (P.plates.count 0 : ℤ) = a₁ := by
      simpa [GlassPath.reflectionVec_apply] using congr_fun hv 0
    have hc1 : (P.plates.count 1 : ℤ) = a₂ := by
      simpa [GlassPath.reflectionVec_apply] using congr_fun hv 1
    have hc2 : (P.plates.count 2 : ℤ) = a₃ := by
      simpa [GlassPath.reflectionVec_apply] using congr_fun hv 2
    have hsum := P.sum_reflectionVec
    rw [hv, Fin.sum_univ_three, GlassPath.length_def] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsum
    have hev_len : Even P.plates.length := by
      have hsum_nonneg : 0 ≤ a₁ + a₂ + a₃ := add_nonneg (add_nonneg ha₁ ha₂) ha₃
      rcases heven with ⟨r, hr⟩
      have hr_nonneg : 0 ≤ r := by linarith
      have hr_cast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
      exact ⟨r.toNat, by linarith⟩
    rcases hev_len with ⟨k, hk⟩
    rcases even_alternatingWord_three_counts k P.plates P.isAlternating (by omega) with
      ⟨x, y, z, hx0, hx1, hx2⟩
    omega
  · rintro ⟨h12, h23, h31⟩
    let x : ℕ := ((a₁ + a₂ - a₃) / 2).toNat
    let y : ℕ := ((-a₁ + a₂ + a₃) / 2).toNat
    let z : ℕ := ((a₁ - a₂ + a₃) / 2).toNat
    refine ⟨evenThreePath x y z, ?_⟩
    rw [GlassPath.correspondsToVec_iff]
    refine ⟨GlassPath.startsAtFirstPlate_of_even_length (even_length_evenThreePath x y z), ?_⟩
    rw [reflectionVec_evenThreePath]
    rcases heven with ⟨r, hr⟩
    ext k
    fin_cases k <;> simp [x, y, z] <;> omega

/-! ### Odd-Weight Existence Criterion and Counterexamples on Three Plates -/

private lemma isAlternatingWord_concat_two_of_even {Q : GlassPath 3} (he : Even Q.length) :
    IsAlternatingWord (Q.plates ++ [2]) := by
  rw [isAlternatingWord_concat_iff]
  have he' : Even Q.plates.length := by rwa [← GlassPath.length_def]
  refine ⟨Q.isAlternating, fun a ha ↦ ?_⟩
  simp only [he', ↓reduceIte]
  cases hw : Q.plates with
  | nil => simp [hw] at ha
  | cons x xs =>
    have hlen2 : 2 ≤ Q.plates.length := by
      rcases he' with ⟨r, hr⟩
      have hpos : 0 < Q.plates.length := by simp [hw]
      omega
    have hlast : Q.plates.getLast? = some (Q.plates[Q.plates.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_getElem?]
      exact List.getElem?_eq_getElem (by omega)
    rw [hlast, Option.mem_def, Option.some.injEq] at ha
    subst ha
    have hev_pred : Even (Q.plates.length - 2) := by
      rcases he' with ⟨r, hr⟩
      exact ⟨r - 1, by omega⟩
    have hlt := Q.isAlternating.getElem_succ_lt_of_even (k := Q.plates.length - 2) (by omega)
      hev_pred
    have heq_el :
        Q.plates[Q.plates.length - 2 + 1]'(by omega) =
          Q.plates[Q.plates.length - 1]'(by omega) := by
      congr 1; omega
    rw [heq_el] at hlt
    rw [Fin.lt_def] at hlt ⊢
    have hub : (Q.plates[Q.plates.length - 2]'(by omega)).val < 3 := Fin.is_lt _
    change _ < 2
    omega

private lemma exists_path_three_succ_last_of_even {a₁ a₂ u₃ : ℤ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hu₃ : 0 ≤ u₃) (heven : Even (a₁ + a₂ + u₃))
    (h12 : a₁ + a₂ ≥ u₃) (h23 : a₂ + u₃ ≥ a₁) (h31 : u₃ + a₁ ≥ a₂) :
    ∃ P : GlassPath 3, P.CorrespondsToVec (![a₁, a₂, u₃ + 1] : Fin 3 → ℤ) := by
  rcases (exists_path_three_even_iff ha₁ ha₂ hu₃ heven).mpr ⟨h12, h23, h31⟩ with ⟨Q, hQ⟩
  rw [GlassPath.correspondsToVec_iff] at hQ
  rcases hQ with ⟨_, hQv⟩
  have heQ : Even Q.length := by
    have hsum := Q.sum_reflectionVec
    rw [hQv, Fin.sum_univ_three] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsum
    rcases heven with ⟨r, hr⟩
    exact ⟨r.toNat, by omega⟩
  let P : GlassPath 3 := pathOfWord (Q.plates ++ [2]) (isAlternatingWord_concat_two_of_even heQ)
  refine ⟨P, ?_⟩
  rw [GlassPath.correspondsToVec_iff]
  refine ⟨?_, ?_⟩
  · cases hw : Q.plates with
    | nil =>
      rw [GlassPath.startsAtFirstPlate_def]
      simp [P, hw]
    | cons b rest =>
      have hlenQ : 2 ≤ Q.plates.length := by
        rw [GlassPath.length_def] at heQ
        rcases heQ with ⟨r, hr⟩
        have hpos : 0 < Q.plates.length := by simp [hw]
        omega
      exact GlassPath.startsAtFirstPlate_of_two_le_length
        (by simp [P, GlassPath.length_def]; omega)
  · ext k
    have hQk := congr_fun hQv k
    rw [GlassPath.reflectionVec_apply] at hQk ⊢
    rw [show P.plates = Q.plates ++ [2] from rfl, List.count_append]
    fin_cases k <;> simp at hQk ⊢ <;> omega

/-- Realizability of the boundary odd-weight family `(m, m + 1, 0)` (`m ∈ ℕ`) on `3` glass plates
by iterating `P_{21}` `m` times and appending plate `2` (`1` in `0`-indexed `Fin 3`). -/
lemma exists_path_three_branch_two (m : ℕ) :
    ∃ P : GlassPath 3, P.CorrespondsToVec (![(m : ℤ), (m : ℤ) + 1, 0] : Fin 3 → ℤ) := by
  let Q := iterConnect path21 even_length_path21 plates_path21_ne_nil connectable_path21_path21 m
  have heQ : Even Q.plates.length := by
    rw [← GlassPath.length_def]
    exact even_length_iterConnect _ _ _ _ m
  have halt : IsAlternatingWord (Q.plates ++ [1]) := by
    rw [isAlternatingWord_concat_iff]
    refine ⟨Q.isAlternating, fun a ha ↦ ?_⟩
    simp only [heQ, ↓reduceIte]
    rcases getLast?_iterConnect path21 even_length_path21 plates_path21_ne_nil
        connectable_path21_path21 m with h0 | hlast
    · simp [Q, h0] at ha
    · dsimp [Q] at ha; rw [hlast] at ha
      simp only [path21_plates, List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq] at ha
      subst ha
      decide
  let P : GlassPath 3 := pathOfWord (Q.plates ++ [1]) halt
  refine ⟨P, ?_⟩
  rw [GlassPath.correspondsToVec_iff]
  refine ⟨?_, ?_⟩
  · cases hw : Q.plates with
    | nil =>
      rw [GlassPath.startsAtFirstPlate_def]
      simp [P, hw]
    | cons b rest =>
      have hlenQ : 2 ≤ Q.plates.length := by
        rcases heQ with ⟨r, hr⟩
        have hpos : 0 < Q.plates.length := by simp [hw]
        omega
      exact GlassPath.startsAtFirstPlate_of_two_le_length
        (by simp [P, GlassPath.length_def]; omega)
  · have hQv := reflectionVec_iterConnect path21 even_length_path21 plates_path21_ne_nil
      connectable_path21_path21 m
    rw [reflectionVec_path21] at hQv
    ext k
    have hQk := congr_fun hQv k
    rw [GlassPath.reflectionVec_apply] at hQk ⊢
    rw [show P.plates = Q.plates ++ [1] from rfl, List.count_append]
    fin_cases k <;> simp [Q] at hQk ⊢ <;> omega

private lemma count_two_eq_zero_of_concat_one :
    ∀ (k : ℕ) (w : List (Fin 3)),
      IsAlternatingWord (w ++ [1]) → w.length = 2 * k → w.count 1 = k →
      w.count 2 = 0
  | 0, w, _, hlen, _ => by
    have hnil : w = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hnil]
  | k + 1, w, hw, hlen, hc1 => by
    rcases w with _ | ⟨b₀, _ | ⟨b₁, rest⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · have happ : IsAlternatingWord ([b₀, b₁] ++ (rest ++ [1])) := hw
      rcases (isAlternatingWord_append_of_even (w₁ := [b₀, b₁]) (w₂ := rest ++ [1]) ⟨1, rfl⟩).mp
          happ with ⟨hb, hrest1, hmid⟩
      rw [isAlternatingWord_pair_iff] at hb
      have hrest_alt : IsAlternatingWord rest := ((isAlternatingWord_concat_iff rest 1).mp hrest1).1
      have hrest_len : rest.length = 2 * k := by simp at hlen; omega
      rcases even_alternatingWord_three_counts k rest hrest_alt hrest_len with
        ⟨x', y', z', hx0, hx1, hx2⟩
      have hsum_rest : rest.count 0 + rest.count 1 + rest.count 2 = rest.length := by
        simpa [Fin.sum_univ_three] using
          (by
            have h := (GlassPath.mk rest hrest_alt).sum_reflectionVec
            rw [Fin.sum_univ_three, GlassPath.length_mk] at h
            simp only [GlassPath.reflectionVec_apply] at h
            omega : rest.count 0 + rest.count 1 + rest.count 2 = rest.length)
      have hrest_c1_le : rest.count 1 ≤ k := by omega
      fin_cases b₀ <;> fin_cases b₁
      · exact absurd hb (by decide)
      · exact absurd hb (by decide)
      · exact absurd hb (by decide)
      · have hrc1 : rest.count 1 = k := by simp at hc1; omega
        have hrc2 := count_two_eq_zero_of_concat_one k rest hrest1 hrest_len hrc1
        simp [hrc2]
      · exact absurd hb (by decide)
      · exact absurd hb (by decide)
      · simp at hc1; omega
      · have hrc1 : rest.count 1 = k := by simp at hc1; omega
        have hrc2 := count_two_eq_zero_of_concat_one k rest hrest1 hrest_len hrc1
        cases hrest_eq : rest with
        | nil =>
          have hlt := hmid 1 (by simp) 1 (by simp [hrest_eq])
          exact absurd hlt (by decide)
        | cons c rs =>
          have hlt := hmid 1 (by simp) c (by simp [hrest_eq])
          have hc_eq : c = 2 := by fin_cases c <;> first | rfl | exact absurd hlt (by decide)
          rw [hrest_eq, hc_eq] at hrc2
          simp at hrc2
      · exact absurd hb (by decide)

/-- Concrete strictly positive odd-weight counterexample `(a₁, a₂, a₃) = (1, 1, 3)` (`1 + 1 + 3 = 5`
odd): the alternating word `[2, 0, 2, 1, 2]` (`31323` in `1`-indexed plates) defines a valid path
corresponding to `(1, 1, 3)`, even though `(1, 1, 3)` violates both `a₁ + a₂ ≥ a₃` and
`(a₁, a₂, a₃) = (α, α + 1, 0)`. -/
theorem exists_path_odd_counterexample_113 :
    (∃ P : GlassPath 3, P.CorrespondsToVec (![1, 1, 3] : Fin 3 → ℤ)) ∧
      ¬ (1 + 1 ≥ (3 : ℤ) ∧ 1 + 3 ≥ (1 : ℤ) ∧ 3 + 1 ≥ (1 : ℤ)) ∧
      ¬ (∃ α : ℤ, 0 ≤ α ∧ (![1, 1, 3] : Fin 3 → ℤ) = ![α, α + 1, 0]) := by
  refine ⟨⟨pathOfWord [2, 0, 2, 1, 2] (by decide), ?_⟩, by omega, ?_⟩
  · rw [GlassPath.correspondsToVec_iff]
    refine ⟨by rw [GlassPath.startsAtFirstPlate_def]; decide, ?_⟩
    ext k; rw [GlassPath.reflectionVec_apply, pathOfWord_plates]; fin_cases k <;> decide
  · rintro ⟨α, _, h⟩
    have h2 := congr_fun h 2
    simp at h2

/-- Two-parameter infinite family of odd-weight counterexamples `(α, β, α + β + 1)` (`α, β ∈ ℕ`):
every vector `![α, β, α + β + 1]` is realized by a path within `3` glass plates, yet never
satisfies either the triangle inequalities or the `(γ, γ + 1, 0)` condition. -/
theorem exists_path_odd_family_counterexample (α β : ℕ) :
    (∃ P : GlassPath 3,
      P.CorrespondsToVec (![(α : ℤ), (β : ℤ), (α : ℤ) + (β : ℤ) + 1] : Fin 3 → ℤ)) ∧
      ¬ ((α : ℤ) + (β : ℤ) ≥ (α : ℤ) + (β : ℤ) + 1 ∧
        (β : ℤ) + ((α : ℤ) + (β : ℤ) + 1) ≥ (α : ℤ) ∧
        ((α : ℤ) + (β : ℤ) + 1) + (α : ℤ) ≥ (β : ℤ)) ∧
      ¬ (∃ γ : ℤ, 0 ≤ γ ∧
        (![(α : ℤ), (β : ℤ), (α : ℤ) + (β : ℤ) + 1] : Fin 3 → ℤ) = ![γ, γ + 1, 0]) := by
  refine ⟨exists_path_three_succ_last_of_even (Int.natCast_nonneg α) (Int.natCast_nonneg β)
    (by omega) ⟨(α : ℤ) + (β : ℤ), by ring⟩ (by omega) (by omega) (by omega), by omega, ?_⟩
  rintro ⟨γ, _, h⟩
  have h2 := congr_fun h 2
  simp only [Matrix.cons_val] at h2
  omega

/-- Complete odd-weight path existence criterion on `3` glass plates: for `(a₁, a₂, a₃) ∈ ℤ³`
with `a₁, a₂, a₃ ≥ 0` and `a₁ + a₂ + a₃` odd, there exists a path corresponding to `(a₁, a₂, a₃)`
if and only if (1) the three triangle inequalities hold, (2) `(a₁, a₂, a₃) = (α, α + 1, 0)` for
some `α ≥ 0`, or (3) `a₁ + a₂ + 1 = a₃`. -/
theorem exists_path_three_odd_iff {a₁ a₂ a₃ : ℤ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (ha₃ : 0 ≤ a₃) (hodd : Odd (a₁ + a₂ + a₃)) :
    (∃ P : GlassPath 3, P.CorrespondsToVec (![a₁, a₂, a₃] : Fin 3 → ℤ)) ↔
      (a₁ + a₂ ≥ a₃ ∧ a₂ + a₃ ≥ a₁ ∧ a₃ + a₁ ≥ a₂) ∨
      (∃ α : ℤ, 0 ≤ α ∧ (![a₁, a₂, a₃] : Fin 3 → ℤ) = ![α, α + 1, 0]) ∨
      a₁ + a₂ + 1 = a₃ := by
  constructor
  · rintro ⟨P, hP⟩
    rw [GlassPath.correspondsToVec_iff] at hP
    rcases hP with ⟨hs, hv⟩
    have hc0 : (P.plates.count 0 : ℤ) = a₁ := by
      simpa [GlassPath.reflectionVec_apply] using congr_fun hv 0
    have hc1 : (P.plates.count 1 : ℤ) = a₂ := by
      simpa [GlassPath.reflectionVec_apply] using congr_fun hv 1
    have hc2 : (P.plates.count 2 : ℤ) = a₃ := by
      simpa [GlassPath.reflectionVec_apply] using congr_fun hv 2
    have hsum := P.sum_reflectionVec
    rw [hv, Fin.sum_univ_three, GlassPath.length_def] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsum
    have hodd_len : Odd P.plates.length := by
      rcases hodd with ⟨r, hr⟩
      exact ⟨r.toNat, by omega⟩
    rcases hodd_len with ⟨k, hk⟩
    have hne : P.plates ≠ [] := fun hnil ↦ by simp [hnil] at hk
    let w' := P.plates.dropLast
    let b := P.plates.getLast hne
    have hw_eq : w' ++ [b] = P.plates := List.dropLast_append_getLast hne
    have hw'_len : w'.length = 2 * k := by
      have hl := congr_arg List.length hw_eq
      simp only [List.length_append, List.length_singleton, hk] at hl
      omega
    rcases (isAlternatingWord_concat_iff w' b).mp (hw_eq.symm ▸ P.isAlternating) with
      ⟨hw'_alt, hend⟩
    let Q : GlassPath 3 := pathOfWord w' hw'_alt
    have heQ : Even Q.length := ⟨k, by simp [Q, hw'_len]; omega⟩
    let u₁ : ℤ := (w'.count 0 : ℤ)
    let u₂ : ℤ := (w'.count 1 : ℤ)
    let u₃ : ℤ := (w'.count 2 : ℤ)
    have hQvec : Q.reflectionVec = (![u₁, u₂, u₃] : Fin 3 → ℤ) := by
      ext i
      rw [GlassPath.reflectionVec_apply]
      change (w'.count i : ℤ) = (![u₁, u₂, u₃] : Fin 3 → ℤ) i
      fin_cases i <;> rfl
    have hQcorr : Q.CorrespondsToVec (![u₁, u₂, u₃] : Fin 3 → ℤ) :=
      (GlassPath.correspondsToVec_iff Q _).mpr
        ⟨GlassPath.startsAtFirstPlate_of_even_length heQ, hQvec⟩
    have hu_sum : u₁ + u₂ + u₃ = 2 * (k : ℤ) := by
      have hQs := Q.sum_reflectionVec
      rw [hQvec, Fin.sum_univ_three, length_pathOfWord, hw'_len] at hQs
      simpa using hQs
    have htri := (exists_path_three_even_iff (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (Int.natCast_nonneg _) ⟨(k : ℤ), by omega⟩).mp ⟨Q, hQcorr⟩
    rcases hb : b with ⟨bval, hblt⟩
    rw [hb] at hw_eq hend
    interval_cases bval
    · exfalso
      cases hwk : w' with
      | nil =>
        rw [GlassPath.startsAtFirstPlate_def] at hs
        have h0 := hs 0 (by rw [← hw_eq, hwk]; simp)
        simp at h0
      | cons c cs =>
        have hw'ne : w' ≠ [] := by simp [hwk]
        have hlt := hend (w'.getLast hw'ne) (List.getLast?_eq_some_getLast hw'ne)
        have hev_w' : Even w'.length := ⟨k, by omega⟩
        simp only [hev_w', ↓reduceIte] at hlt
        exact Nat.not_lt_zero _ (Fin.lt_def.mp hlt)
    · have hb1 : (⟨1, hblt⟩ : Fin 3) = 1 := rfl
      rw [hb1] at hw_eq
      have ha_rel : a₁ = u₁ ∧ a₂ = u₂ + 1 ∧ a₃ = u₃ := by
        rw [← hc0, ← hc1, ← hc2, ← hw_eq]
        simp [u₁, u₂, u₃, List.count_append]
      by_cases hu2_lt : u₂ < (k : ℤ)
      · exact Or.inl (by omega)
      · have hu2_eq : w'.count 1 = k := by omega
        have hw'_alt1 : IsAlternatingWord (w' ++ [1]) := hw_eq.symm ▸ P.isAlternating
        have hc2_zero := count_two_eq_zero_of_concat_one k w' hw'_alt1 hw'_len hu2_eq
        have hu3_zero : u₃ = 0 := by simp [u₃, hc2_zero]
        refine Or.inr (Or.inl ⟨(k : ℤ), Int.natCast_nonneg k, ?_⟩)
        ext i
        fin_cases i <;> simp <;> omega
    · have hb2 : (⟨2, hblt⟩ : Fin 3) = 2 := rfl
      rw [hb2] at hw_eq
      have ha_rel : a₁ = u₁ ∧ a₂ = u₂ ∧ a₃ = u₃ + 1 := by
        rw [← hc0, ← hc1, ← hc2, ← hw_eq]
        simp [u₁, u₂, u₃, List.count_append]
      by_cases hu3_lt : u₃ < (k : ℤ)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (by omega))
  · rintro (⟨h12, h23, h31⟩ | ⟨α, hα, hvec⟩ | h3)
    · rcases hodd with ⟨r, hr⟩
      have ha3_pos : 1 ≤ a₃ := by omega
      have hP := exists_path_three_succ_last_of_even ha₁ ha₂ (u₃ := a₃ - 1) (by omega)
        ⟨r, by omega⟩ (by omega) (by omega) (by omega)
      simpa using hP
    · have hm : (α.toNat : ℤ) = α := Int.toNat_of_nonneg hα
      rcases exists_path_three_branch_two α.toNat with ⟨P, hP⟩
      refine ⟨P, ?_⟩
      rwa [hm, ← hvec] at hP
    · have hP := exists_path_three_succ_last_of_even ha₁ ha₂ (u₃ := a₁ + a₂) (by omega)
        ⟨a₁ + a₂, by ring⟩ (by omega) (by omega) (by omega)
      have heq : (![a₁, a₂, a₁ + a₂ + 1] : Fin 3 → ℤ) = ![a₁, a₂, a₃] := by
        ext i; fin_cases i <;> simp [h3]
      rwa [heq] at hP

end Papers.arxiv_2106_06864
