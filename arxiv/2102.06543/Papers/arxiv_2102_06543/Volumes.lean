module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Simard, Clémence Magnien, Matthieu
   Latapy, "Computing Betweenness Centrality in Link Streams", arXiv:2102.06543,
   https://arxiv.org/abs/2102.06543, DOI: https://doi.org/10.7155/jgaa.00620. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2102_06543.Defs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Volume Algebra and Sliding-Set Volumes

This module formalizes the volume algebra (Definitions 1–4) and sliding sets (Section 3,
`sec:volumes`) of Frédéric Simard, Clémence Magnien, and Matthieu Latapy, *"Computing Betweenness
Centrality in Link Streams"* (`arXiv:2102.06543`).

## Main definitions

* `Volume`: a pair `(size, dim) : ℝ × ℕ`, with operations `Volume.add` (`⊞`, Definition 2),
  `Volume.mul` (`⊠`, Definition 3), `Volume.div` (`⧸`, Definition 4), `Volume.sub` (`⊟`,
  Definition 4), and finite sum `Volume.finsetSum`.
* `TimeInterval`, `IsSlidingPair`, `SlidingSet`: bounded nonempty real intervals, sliding
  sequences, and sliding sets `v₀, I₁, v₁, ..., Iₖ, vₖ`.
* `SlidingSet.iterIntegral`, `SlidingSet.dim`, `SlidingSet.size`, `SlidingSet.volume`: Definition 1
  (iterated integral volume of a sliding set).
* `pathConcat`, `SlidingSet.concat`: concatenation `S · S'` of path sets and sliding sets.

## Main results

* `SlidingSet.iterIntegral_eq_volume`: Definition 1's iterated integral equals the `l`-dimensional
  Lebesgue measure of the ordered polytope `{t ∈ ∏ I'ᵣ | Monotone t}`.
* `SlidingSet.size_pos`: every sliding set has strictly positive size.
* `SlidingSet.iterIntegral_append` and `SlidingSet.volume_concat`: Definition 3 (`def:timesvol`)
  for sliding sets separated by a cut time.
-/

public section

open scoped ENNReal
open MeasureTheory

namespace Papers.arxiv_2102_06543

/-! ### Volume algebra (Definitions 1–4) -/

/-- A path-set volume `(size, dim)` (Definition 1, line 255). -/
@[ext]
public structure Volume where
  /-- Size (Lebesgue measure in dimension `dim`, or cardinality when `dim = 0`). -/
  size : ℝ
  /-- Dimension `d ∈ ℕ`. -/
  dim : ℕ

namespace Volume

/-- Zero volume `(0, 0)` (volume of the empty set). -/
@[expose, simps]
public def zero : Volume := ⟨0, 0⟩

/-- Unit volume `(1, 0)` (volume of a single path). -/
@[expose, simps]
public def one : Volume := ⟨1, 0⟩

/-- Predicate for a genuine (nonnegative, normalized) volume: `0 ≤ size` and
`size = 0 → dim = 0`. -/
public def Valid (x : Volume) : Prop :=
  0 ≤ x.size ∧ (x.size = 0 → x.dim = 0)

/-- Volume addition `x ⊞ y` (Definition 2, `def:plusvol`, line 264). -/
public def add (x y : Volume) : Volume :=
  if x.dim = y.dim then ⟨x.size + y.size, x.dim⟩
  else if y.dim < x.dim then x
  else y

/-- Volume product `x ⊠ y` (Definition 3, `def:timesvol`, line 269), returning `(0, 0)` when either
factor has size `0` (empty set) and `(x.size * y.size, x.dim + y.dim)` otherwise. -/
public noncomputable def mul (x y : Volume) : Volume :=
  let _ : Decidable (x.size = 0 ∨ y.size = 0) := Classical.propDecidable _
  if x.size = 0 ∨ y.size = 0 then zero else ⟨x.size * y.size, x.dim + y.dim⟩

/-- Volume ratio `x ⧸ y` (Definition 4, `def:divvol`, line 274): `x.size / y.size` when
`x.dim = y.dim`, and `0` otherwise. -/
public noncomputable def div (x y : Volume) : ℝ :=
  if x.dim = y.dim then x.size / y.size else 0

/-- Volume difference `x ⊟ y = x ⊞ (-y.size, y.dim)` (Definition 4, `def:divvol`, line 274). -/
public def sub (x y : Volume) : Volume :=
  add x ⟨-y.size, y.dim⟩

/-- Addition of equal-dimension volumes adds sizes and preserves dimension. -/
public theorem add_of_eq_dim {x y : Volume} (h : x.dim = y.dim) :
    x.add y = ⟨x.size + y.size, x.dim⟩ := by
  simp [add, h]

/-- Addition keeps the strictly higher-dimensional summand on the left. -/
public theorem add_of_gt_dim {x y : Volume} (h : y.dim < x.dim) :
    x.add y = x := by
  simp [add, ne_of_gt h, h]

/-- Addition keeps the strictly higher-dimensional summand on the right. -/
public theorem add_of_lt_dim {x y : Volume} (h : x.dim < y.dim) :
    x.add y = y := by
  simp [add, ne_of_lt h, not_lt_of_gt h]

/-- Difference `x ⊟ y` equals `x ⊞ (-y.size, y.dim)`. -/
public theorem sub_eq_add (x y : Volume) : x.sub y = x.add ⟨-y.size, y.dim⟩ := by rfl

/-- Ratio of equal-dimension volumes is `x.size / y.size`. -/
public theorem div_of_eq_dim {x y : Volume} (h : x.dim = y.dim) :
    x.div y = x.size / y.size := by
  simp [div, h]

/-- Ratio of unequal-dimension volumes is `0`. -/
public theorem div_of_ne_dim {x y : Volume} (h : x.dim ≠ y.dim) :
    x.div y = 0 := by
  simp [div, h]

/-- Addition of two volumes with strictly positive sizes has strictly positive size. -/
public theorem add_size_pos {x y : Volume} (hx : 0 < x.size) (hy : 0 < y.size) :
    0 < (x.add y).size := by
  unfold add; split_ifs
  · exact add_pos hx hy
  · exact hx
  · exact hy

/-- Zero volume is valid. -/
public theorem valid_zero : Valid zero :=
  ⟨le_rfl, fun _ ↦ rfl⟩

/-- Unit volume is valid. -/
public theorem valid_one : Valid one :=
  ⟨zero_le_one, fun h ↦ absurd h one_ne_zero⟩

/-- Any volume with strictly positive size is valid. -/
public theorem valid_of_pos {s : ℝ} (hs : 0 < s) (d : ℕ) : Valid ⟨s, d⟩ :=
  ⟨le_of_lt hs, fun h ↦ absurd h (ne_of_gt hs)⟩

/-- Commutativity of `⊞`. -/
public theorem add_comm (x y : Volume) : x.add y = y.add x := by
  unfold add
  by_cases h : x.dim = y.dim
  · simp [h, _root_.add_comm]
  · by_cases hlt : y.dim < x.dim
    · have hgt : ¬ x.dim < y.dim := not_lt_of_gt hlt
      simp [h, Ne.symm h, hlt, hgt]
    · have hgt : x.dim < y.dim := lt_of_le_of_ne (not_lt.mp hlt) h
      simp [h, Ne.symm h, hlt, hgt]

/-- Associativity of `⊞`. -/
public theorem add_assoc (x y z : Volume) : (x.add y).add z = x.add (y.add z) := by
  rcases x with ⟨sx, dx⟩; rcases y with ⟨sy, dy⟩; rcases z with ⟨sz, dz⟩
  simp only [add]
  split_ifs <;> try (dsimp at *; omega)
  all_goals ext <;> simp [_root_.add_assoc]

/-- Commutativity instance for `Volume.add` (used by `Finset.fold`). -/
public instance instStdCommutativeAdd : Std.Commutative Volume.add :=
  ⟨Volume.add_comm⟩

/-- Associativity instance for `Volume.add` (used by `Finset.fold`). -/
public instance instStdAssociativeAdd : Std.Associative Volume.add :=
  ⟨Volume.add_assoc⟩

/-- Left identity `(0, 0) ⊞ x = x`. -/
@[simp]
public theorem zero_add (x : Volume) : zero.add x = x := by
  rcases x with ⟨s, d⟩
  unfold add zero
  cases d with
  | zero => simp
  | succ m => simp

/-- Right identity `x ⊞ (0, 0) = x`. -/
@[simp]
public theorem add_zero (x : Volume) : x.add zero = x := by
  rw [add_comm, zero_add]

/-- Addition preserves validity. -/
public theorem Valid.add {x y : Volume} (hx : x.Valid) (hy : y.Valid) : (x.add y).Valid := by
  unfold Volume.add
  split_ifs with heq hlt
  · refine ⟨add_nonneg hx.1 hy.1, fun hsum ↦ ?_⟩
    have hx0 : x.size = 0 := by linarith [hx.1, hy.1]
    exact hx.2 hx0
  · exact hx
  · exact hy

/-- `mul` agrees with `(x.size * y.size, x.dim + y.dim)` when both sizes are nonzero. -/
public theorem mul_of_ne_zero {x y : Volume} (hx : x.size ≠ 0) (hy : y.size ≠ 0) :
    x.mul y = ⟨x.size * y.size, x.dim + y.dim⟩ := by
  classical
  simp [mul, hx, hy]

/-- Zero absorbs on the left of `⊠`. -/
@[simp]
public theorem zero_mul (x : Volume) : zero.mul x = zero := by
  classical
  simp [mul, zero]

/-- Zero absorbs on the right of `⊠`. -/
@[simp]
public theorem mul_zero (x : Volume) : x.mul zero = zero := by
  classical
  simp [mul, zero]

/-- Left identity `(1, 0) ⊠ x = x` on valid volumes. -/
public theorem one_mul {x : Volume} (hx : x.Valid) : one.mul x = x := by
  classical
  rcases x with ⟨s, d⟩
  unfold mul one
  by_cases hs : s = 0
  · have hd : d = 0 := hx.2 hs
    subst hd; simp [hs, zero]
  · simp [hs]

/-- Right identity `x ⊠ (1, 0) = x` on valid volumes. -/
public theorem mul_one {x : Volume} (hx : x.Valid) : x.mul one = x := by
  classical
  rcases x with ⟨s, d⟩
  unfold mul one
  by_cases hs : s = 0
  · have hd : d = 0 := hx.2 hs
    subst hd; simp [hs, zero]
  · simp [hs]

/-- Commutativity of `⊠`. -/
public theorem mul_comm (x y : Volume) : x.mul y = y.mul x := by
  classical
  unfold mul
  by_cases h : x.size = 0 ∨ y.size = 0
  · have h' : y.size = 0 ∨ x.size = 0 := h.symm
    simp [h, h']
  · have h' : ¬ (y.size = 0 ∨ x.size = 0) := fun h' ↦ h h'.symm
    simp [h, h', _root_.mul_comm, _root_.add_comm]

/-- Distributivity `(x ⊞ y) ⊠ z = (x ⊠ z) ⊞ (y ⊠ z)` for valid volumes. -/
public theorem add_mul {x y z : Volume} (hx : x.Valid) (hy : y.Valid) (hz : z.Valid) :
    (x.add y).mul z = (x.mul z).add (y.mul z) := by
  classical
  by_cases hzs : z.size = 0
  · have hz0 : z = zero := Volume.ext hzs (hz.2 hzs)
    simp [hz0]
  by_cases hxs : x.size = 0
  · have hx0 : x = zero := Volume.ext hxs (hx.2 hxs)
    simp [hx0]
  by_cases hys : y.size = 0
  · have hy0 : y = zero := Volume.ext hys (hy.2 hys)
    simp [hy0]
  have hxp : 0 < x.size := lt_of_le_of_ne hx.1 (Ne.symm hxs)
  have hyp : 0 < y.size := lt_of_le_of_ne hy.1 (Ne.symm hys)
  rw [mul_of_ne_zero hxs hzs, mul_of_ne_zero hys hzs]
  unfold add
  by_cases hdim : x.dim = y.dim
  · have hsum : (⟨x.size + y.size, x.dim⟩ : Volume).size ≠ 0 := ne_of_gt (add_pos hxp hyp)
    simp only [hdim, ↓reduceIte]
    rw [mul_of_ne_zero (x := ⟨x.size + y.size, y.dim⟩) (by simpa using hsum) hzs]
    ext
    · exact _root_.add_mul x.size y.size z.size
    · rfl
  · by_cases hlt : y.dim < x.dim
    · have hdim' : x.dim + z.dim ≠ y.dim + z.dim := by omega
      have hlt' : y.dim + z.dim < x.dim + z.dim := by omega
      simp only [hdim, hlt, hdim', hlt', ↓reduceIte, mul_of_ne_zero hxs hzs]
    · have hdim' : x.dim + z.dim ≠ y.dim + z.dim := by omega
      have hlt' : ¬ (y.dim + z.dim < x.dim + z.dim) := by omega
      simp only [hdim, hlt, hdim', hlt', ↓reduceIte, mul_of_ne_zero hys hzs]

/-- Right distributivity `x ⊠ (y ⊞ z) = (x ⊠ y) ⊞ (x ⊠ z)` for valid volumes. -/
public theorem mul_add {x y z : Volume} (hx : x.Valid) (hy : y.Valid) (hz : z.Valid) :
    x.mul (y.add z) = (x.mul y).add (x.mul z) := by
  rw [mul_comm, add_mul hy hz hx, mul_comm y x, mul_comm z x]

/-- Product of valid volumes is valid. -/
public theorem Valid.mul {x y : Volume} (hx : x.Valid) (hy : y.Valid) : (x.mul y).Valid := by
  classical
  unfold Volume.mul
  split_ifs with h
  · exact valid_zero
  · push Not at h
    exact valid_of_pos (mul_pos (lt_of_le_of_ne hx.1 (Ne.symm h.1))
      (lt_of_le_of_ne hy.1 (Ne.symm h.2))) _

/-- Finite volume sum `⊞_{i ∈ s} f i` over a `Finset`. -/
public def finsetSum {ι : Type*} (s : Finset ι) (f : ι → Volume) : Volume :=
  Finset.fold Volume.add Volume.zero f s

/-- `finsetSum` over the empty finset is `(0, 0)`. -/
@[simp]
public theorem finsetSum_empty {ι : Type*} (f : ι → Volume) :
    finsetSum (∅ : Finset ι) f = Volume.zero := by
  simp [finsetSum]

/-- `finsetSum` over a singleton `{a}` is `f a`. -/
@[simp]
public theorem finsetSum_singleton {ι : Type*} (a : ι) (f : ι → Volume) :
    finsetSum ({a} : Finset ι) f = f a := by
  simp [finsetSum]

/-- `finsetSum` over `insert a s` when `a ∉ s`. -/
public theorem finsetSum_insert {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι} (ha : a ∉ s)
    (f : ι → Volume) :
    finsetSum (insert a s) f = (f a).add (finsetSum s f) :=
  Finset.fold_insert ha

/-- `finsetSum` over a disjoint union of finsets. -/
public theorem finsetSum_union {ι : Type*} [DecidableEq ι] {s t : Finset ι} (h : Disjoint s t)
    (f : ι → Volume) :
    finsetSum (s ∪ t) f = (finsetSum s f).add (finsetSum t f) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint s t := Disjoint.mono_left (Finset.subset_insert a s) h
    have hat : a ∉ t := Finset.disjoint_left.mp h (Finset.mem_insert_self a s)
    have ha' : a ∉ s ∪ t := by simp [ha, hat]
    rw [Finset.insert_union, finsetSum_insert ha', finsetSum_insert ha, ih hdisj, add_assoc]

/-- `finsetSum` of valid volumes is valid. -/
public theorem valid_finsetSum {ι : Type*} (s : Finset ι) (f : ι → Volume)
    (hf : ∀ i ∈ s, (f i).Valid) : (finsetSum s f).Valid := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [finsetSum_empty]; exact valid_zero
  | insert a s ha ih =>
    rw [finsetSum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `finsetSum` over a mapped finset via an embedding. -/
public theorem finsetSum_map {α β : Type*} (s : Finset α) (e : α ↪ β) (f : β → Volume) :
    finsetSum (s.map e) f = finsetSum s (f ∘ e) :=
  Finset.fold_map

/-- `finsetSum` over a list via `foldr`. -/
public def listSum (xs : List Volume) : Volume :=
  xs.foldr Volume.add Volume.zero

/-- `listSum` of the empty list is `(0, 0)`. -/
@[simp]
public theorem listSum_nil : listSum [] = Volume.zero := by
  rfl

/-- `listSum` of a cons list adds the head to the tail sum. -/
@[simp]
public theorem listSum_cons (x : Volume) (xs : List Volume) :
    listSum (x :: xs) = x.add (listSum xs) := by
  rfl

/-- `listSum` distributes over list append. -/
public theorem listSum_append (xs ys : List Volume) :
    listSum (xs ++ ys) = (listSum xs).add (listSum ys) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

/-- `finsetSum` distributes over `mul` on the right for valid volumes. -/
public theorem finsetSum_mul {ι : Type*} (s : Finset ι) (f : ι → Volume) (z : Volume)
    (hf : ∀ i ∈ s, (f i).Valid) (hz : z.Valid) :
    (finsetSum s f).mul z = finsetSum s (fun i ↦ (f i).mul z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [finsetSum_insert ha, finsetSum_insert ha]
    have hfa := hf a (Finset.mem_insert_self _ _)
    have hfs := valid_finsetSum s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [add_mul hfa hfs hz, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- `finsetSum` distributes over `mul` on the left for valid volumes. -/
public theorem mul_finsetSum {ι : Type*} (z : Volume) (s : Finset ι) (f : ι → Volume)
    (hz : z.Valid) (hf : ∀ i ∈ s, (f i).Valid) :
    z.mul (finsetSum s f) = finsetSum s (fun i ↦ z.mul (f i)) := by
  rw [mul_comm, finsetSum_mul s f z hf hz]
  refine Finset.fold_congr fun i _ ↦ mul_comm (f i) z

/-- `finsetSum` congruence. -/
public theorem finsetSum_congr {ι : Type*} {s t : Finset ι} (hst : s = t)
    {f g : ι → Volume} (hfg : ∀ i ∈ t, f i = g i) :
    finsetSum s f = finsetSum t g := by
  subst hst
  exact Finset.fold_congr hfg

/-- `finsetSum` over a product finset factors into an iterated `finsetSum`. -/
public theorem finsetSum_product {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (f : ι × κ → Volume) :
    finsetSum (s ×ˢ t) f = finsetSum s (fun i ↦ finsetSum t (fun j ↦ f (i, j))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hprod : insert a s ×ˢ t = ({a} ×ˢ t) ∪ (s ×ˢ t) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
      tauto
    have hdisj : Disjoint ({a} ×ˢ t) (s ×ˢ t) := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_singleton] at h1 h2
      exact ha (h1.1 ▸ h2.1)
    rw [hprod, finsetSum_union hdisj, finsetSum_insert ha, ih]
    congr 1
    clear ih hprod hdisj ha s
    induction t using Finset.induction_on with
    | empty => simp
    | insert b t hb ih =>
      have h1 : ({a} : Finset ι) ×ˢ insert b t = insert (a, b) ({a} ×ˢ t) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_insert, Prod.mk.injEq]
        tauto
      have hmem : (a, b) ∉ ({a} : Finset ι) ×ˢ t := by simp [hb]
      rw [h1, finsetSum_insert hmem, finsetSum_insert hb, ih]

end Volume

/-! ### Bounded time intervals, sliding sequences, and sliding sets -/

/-- A nonempty bounded real time interval (closed `[b, e]`, half-open `]b, e]` or `[b, e[`, open
`]b, e[`, or singleton `{b}`), matching Section 3 (line 176). -/
@[ext]
public structure TimeInterval where
  /-- Lower bound `b`. -/
  lo : ℝ
  /-- Upper bound `e`. -/
  hi : ℝ
  /-- Whether the left endpoint `b` belongs to the interval. -/
  leftClosed : Bool
  /-- Whether the right endpoint `e` belongs to the interval. -/
  rightClosed : Bool
  /-- Proof that `b ≤ e`. -/
  lo_le_hi : lo ≤ hi
  /-- Nonemptiness condition: if `b = e` then the interval is the singleton `{b}`. -/
  nonempty_cond : lo = hi → leftClosed = true ∧ rightClosed = true

namespace TimeInterval

/-- The singleton interval `{t}`. -/
@[expose, simps]
public def singleton (t : ℝ) : TimeInterval :=
  ⟨t, t, true, true, le_rfl, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- The closed interval `[b, e]` for `b ≤ e`. -/
@[expose, simps]
public def icc (b e : ℝ) (h : b ≤ e) : TimeInterval :=
  ⟨b, e, true, true, h, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- The open interval `]b, e[` for `b < e`. -/
@[expose, simps]
public def ioo (b e : ℝ) (h : b < e) : TimeInterval :=
  ⟨b, e, false, false, le_of_lt h, fun heq ↦ absurd heq (ne_of_lt h)⟩

/-- The underlying set of real numbers of a `TimeInterval`. -/
public def toSet (I : TimeInterval) : Set ℝ :=
  {t : ℝ | (if I.leftClosed then I.lo ≤ t else I.lo < t) ∧
    (if I.rightClosed then t ≤ I.hi else t < I.hi)}

/-- Predicate asserting that `I` is a singleton (`I.lo = I.hi`). -/
public def IsSingleton (I : TimeInterval) : Prop :=
  I.lo = I.hi

/-- Characterization of `IsSingleton`. -/
public theorem isSingleton_iff (I : TimeInterval) : I.IsSingleton ↔ I.lo = I.hi := Iff.rfl

/-- `singleton t` is a singleton interval. -/
public theorem isSingleton_singleton (t : ℝ) : (singleton t).IsSingleton := by rfl

/-- `icc b e h` is not a singleton when `b < e`. -/
public theorem not_isSingleton_icc {b e : ℝ} (h : b < e) : ¬ (icc b e (le_of_lt h)).IsSingleton :=
  ne_of_lt h

/-- `ioo b e h` is not a singleton. -/
public theorem not_isSingleton_ioo {b e : ℝ} (h : b < e) : ¬ (ioo b e h).IsSingleton :=
  ne_of_lt h

/-- `I.toSet` is always nonempty. -/
public theorem nonempty (I : TimeInterval) : I.toSet.Nonempty := by
  rcases eq_or_lt_of_le I.lo_le_hi with heq | hlt
  · have ⟨hl, hr⟩ := I.nonempty_cond heq
    exact ⟨I.lo, by simp [toSet, hl, hr, heq]⟩
  · refine ⟨(I.lo + I.hi) / 2, ?_⟩
    simp only [toSet, Set.mem_ofPred_eq]
    constructor
    · cases I.leftClosed <;> simp <;> linarith
    · cases I.rightClosed <;> simp <;> linarith

/-- `Set.Ioo I.lo I.hi ⊆ I.toSet`. -/
public theorem Ioo_subset (I : TimeInterval) : Set.Ioo I.lo I.hi ⊆ I.toSet := by
  intro t ⟨h1, h2⟩
  simp only [toSet, Set.mem_ofPred_eq]
  constructor
  · cases I.leftClosed <;> simp [le_of_lt h1, h1]
  · cases I.rightClosed <;> simp [le_of_lt h2, h2]

/-- `I.toSet ⊆ Set.Icc I.lo I.hi`. -/
public theorem subset_Icc (I : TimeInterval) : I.toSet ⊆ Set.Icc I.lo I.hi := by
  intro t ⟨h1, h2⟩
  constructor
  · cases hl : I.leftClosed <;> simp [hl] at h1 <;> linarith
  · cases hr : I.rightClosed <;> simp [hr] at h2 <;> linarith

/-- A singleton `TimeInterval` has `toSet = {I.lo}`. -/
public theorem toSet_eq_singleton {I : TimeInterval} (h : I.IsSingleton) :
    I.toSet = {I.lo} := by
  have ⟨hl, hr⟩ := I.nonempty_cond h
  have heq : I.lo = I.hi := h
  ext t
  simp only [toSet, hl, hr, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_singleton_iff, ← heq]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun ht ↦ ⟨le_of_eq ht.symm, le_of_eq ht⟩⟩

/-- `I.toSet` is measurable. -/
public theorem measurableSet (I : TimeInterval) : MeasurableSet I.toSet := by
  unfold toSet
  cases hl : I.leftClosed <;> cases hr : I.rightClosed
  · exact measurableSet_Ioo
  · exact measurableSet_Ioc
  · exact measurableSet_Ico
  · exact measurableSet_Icc

/-- The open interval `]b, e[` has `toSet = Set.Ioo b e`. -/
@[simp]
public theorem toSet_ioo {b e : ℝ} (h : b < e) : (ioo b e h).toSet = Set.Ioo b e := by
  ext t; simp [ioo, toSet, Set.Ioo]

/-- The singleton `{t}` has `toSet = {t}`. -/
@[simp]
public theorem toSet_singleton (t : ℝ) : (singleton t).toSet = {t} :=
  toSet_eq_singleton (I := singleton t) rfl

/-- The closed interval `[b, e]` has `toSet = Set.Icc b e`. -/
@[simp]
public theorem toSet_icc {b e : ℝ} (h : b ≤ e) : (icc b e h).toSet = Set.Icc b e := by
  ext t; simp [icc, toSet, Set.Icc]

end TimeInterval

/-- Sliding-sequence adjacency condition between consecutive intervals `I` and `J` (Section 3,
line 178): no element of `J` is strictly smaller than all elements of `I`, and no element of `I`
is strictly larger than all elements of `J`. -/
public def IsSlidingPair (I J : TimeInterval) : Prop :=
  (¬ ∃ y ∈ J.toSet, ∀ x ∈ I.toSet, y < x) ∧
  (¬ ∃ x ∈ I.toSet, ∀ y ∈ J.toSet, x > y)

/-- Reflexivity of `IsSlidingPair`: every interval forms a sliding pair with itself. -/
public theorem IsSlidingPair.refl (I : TimeInterval) : IsSlidingPair I I :=
  ⟨fun ⟨y, hy, h⟩ ↦ lt_irrefl y (h y hy), fun ⟨x, hx, h⟩ ↦ lt_irrefl x (h x hx)⟩

/-- Sliding pairs satisfy `I.lo ≤ J.lo` and `I.hi ≤ J.hi`. -/
public theorem IsSlidingPair.bounds_le {I J : TimeInterval} (h : IsSlidingPair I J) :
    I.lo ≤ J.lo ∧ I.hi ≤ J.hi := by
  constructor
  · by_contra hgt
    push Not at hgt
    apply h.1
    rcases eq_or_lt_of_le J.lo_le_hi with heq | hlt
    · have ⟨hl, hr⟩ := J.nonempty_cond heq
      refine ⟨J.lo, by simp [TimeInterval.toSet, hl, hr, heq], fun x hx ↦ ?_⟩
      exact lt_of_lt_of_le hgt (I.subset_Icc hx).1
    · let y := (J.lo + min J.hi I.lo) / 2
      have hy_lo : J.lo < y := by dsimp [y]; linarith [lt_min hlt hgt]
      have hy_hi : y < J.hi := by dsimp [y]; linarith [min_le_left J.hi I.lo, lt_min hlt hgt]
      have hy_I : y < I.lo := by dsimp [y]; linarith [min_le_right J.hi I.lo, lt_min hlt hgt]
      exact ⟨y, J.Ioo_subset ⟨hy_lo, hy_hi⟩, fun x hx ↦ lt_of_lt_of_le hy_I (I.subset_Icc hx).1⟩
  · by_contra hgt
    push Not at hgt
    apply h.2
    rcases eq_or_lt_of_le I.lo_le_hi with heq | hlt
    · have ⟨hl, hr⟩ := I.nonempty_cond heq
      refine ⟨I.hi, by simp [TimeInterval.toSet, hl, hr, heq], fun y hy ↦ ?_⟩
      exact lt_of_le_of_lt (J.subset_Icc hy).2 hgt
    · let x := (max I.lo J.hi + I.hi) / 2
      have hx_lo : I.lo < x := by dsimp [x]; linarith [le_max_left I.lo J.hi, max_lt hlt hgt]
      have hx_hi : x < I.hi := by dsimp [x]; linarith [max_lt hlt hgt]
      have hx_J : J.hi < x := by dsimp [x]; linarith [le_max_right I.lo J.hi, max_lt hlt hgt]
      exact ⟨x, I.Ioo_subset ⟨hx_lo, hx_hi⟩, fun y hy ↦ lt_of_le_of_lt (J.subset_Icc hy).2 hx_J⟩

/-- Any two identical intervals form a sliding pair. -/
public theorem isSlidingPair_refl (I : TimeInterval) : IsSlidingPair I I :=
  ⟨fun ⟨y, hy, hall⟩ ↦ lt_irrefl y (hall y hy), fun ⟨x, hx, hall⟩ ↦ lt_irrefl x (hall x hx)⟩

/-- If `I.hi ≤ J.lo`, then `(I, J)` is a sliding pair. -/
public theorem isSlidingPair_of_hi_le_lo {I J : TimeInterval} (h : I.hi ≤ J.lo) :
    IsSlidingPair I J := by
  constructor
  · rintro ⟨y, hy, hall⟩
    obtain ⟨x, hx⟩ := I.nonempty
    exact not_le_of_gt (hall x hx) ((I.subset_Icc hx).2.trans (h.trans (J.subset_Icc hy).1))
  · rintro ⟨x, hx, hall⟩
    obtain ⟨y, hy⟩ := J.nonempty
    exact not_le_of_gt (hall y hy) ((I.subset_Icc hx).2.trans (h.trans (J.subset_Icc hy).1))

/-- A sliding set `S = v₀, I₁, v₁, ..., Iₖ, vₖ` (Section 3, line 182). -/
@[ext]
public structure SlidingSet (V : Type*) where
  /-- Starting vertex `v₀`. -/
  head : V
  /-- Sequence of `(interval, nextVertex)` pairs `(I₁, v₁), ..., (Iₖ, vₖ)`. -/
  items : List (TimeInterval × V)
  /-- The interval sequence `I₁, ..., Iₖ` is a sliding sequence. -/
  sliding : (items.map Prod.fst).IsChain IsSlidingPair

namespace SlidingSet

variable {V : Type*}

/-- The set of temporal sequences belonging to a sliding set `S` (line 182). -/
public def toSet (S : SlidingSet V) : Set (TemporalSeq V) :=
  {p | p.head = S.head ∧
    ∃ hlen : p.steps.length = S.items.length,
      (∀ (r : ℕ) (hr : r < p.steps.length),
        (p.steps[r]'hr).2 = (S.items[r]'(hlen ▸ hr)).2 ∧
        (p.steps[r]'hr).1 ∈ (S.items[r]'(hlen ▸ hr)).1.toSet) ∧
      (∀ (r₁ r₂ : ℕ) (h₁ : r₁ < p.steps.length) (h₂ : r₂ < p.steps.length),
        r₁ ≤ r₂ → (p.steps[r₁]'h₁).1 ≤ (p.steps[r₂]'h₂).1)}

/-- Membership characterization for `SlidingSet.toSet`. -/
public theorem mem_toSet_iff (S : SlidingSet V) (p : TemporalSeq V) :
    p ∈ S.toSet ↔
      p.head = S.head ∧
      ∃ hlen : p.steps.length = S.items.length,
        (∀ (r : ℕ) (hr : r < p.steps.length),
          (p.steps[r]'hr).2 = (S.items[r]'(hlen ▸ hr)).2 ∧
          (p.steps[r]'hr).1 ∈ (S.items[r]'(hlen ▸ hr)).1.toSet) ∧
        (∀ (r₁ r₂ : ℕ) (h₁ : r₁ < p.steps.length) (h₂ : r₂ < p.steps.length),
          r₁ ≤ r₂ → (p.steps[r₁]'h₁).1 ≤ (p.steps[r₂]'h₂).1) := Iff.rfl

/-- Last vertex `vₖ` of a sliding set (`head` if `items = []`). -/
public def last (S : SlidingSet V) : V :=
  match S.items.getLast? with
  | none => S.head
  | some (_, v) => v

/-- Every sequence in `S.toSet` ends at `S.last`. -/
public theorem last_eq_of_mem {S : SlidingSet V} {p : TemporalSeq V} (hp : p ∈ S.toSet) :
    p.last = S.last := by
  rcases hp with ⟨hhead, hlen, hsteps, _⟩
  unfold last
  by_cases hps : p.steps = []
  · have his : S.items = [] := List.eq_nil_of_length_eq_zero (by simpa [hps] using hlen.symm)
    rw [p.last_of_steps_nil hps, his, List.getLast?_nil, hhead]
  · have hine : S.items ≠ [] := by
      intro h
      rw [h, List.length_nil, List.length_eq_zero_iff] at hlen
      exact hps hlen
    rw [p.last_of_steps_ne_nil hps, List.getLast?_eq_some_getLast hine]
    simp only [List.getLast_eq_getElem]
    have hlt : p.steps.length - 1 < p.steps.length :=
      Nat.sub_lt (List.length_pos_of_ne_nil hps) one_pos
    have h := (hsteps (p.steps.length - 1) hlt).1
    simpa [hlen] using h

/-- Subsequence of non-singleton intervals `(b'ᵢ, e'ᵢ)` of a sliding set. -/
public noncomputable def nonSingletonBounds (S : SlidingSet V) : List (ℝ × ℝ) :=
  let _ : DecidablePred TimeInterval.IsSingleton := Classical.decPred _
  ((S.items.map Prod.fst).filter fun I ↦ ¬ I.IsSingleton).map fun I ↦ (I.lo, I.hi)

/-- Dimension `dim(S)` of a sliding set: number of non-singleton intervals (Definition 1). -/
@[expose]
public noncomputable def dim (S : SlidingSet V) : ℕ :=
  S.nonSingletonBounds.length

/-- Iterated integral `∫_{t₁ = max(prev, b₁)}^{e₁} ... ∫_{tₗ = max(t_{l-1}, bₗ)}^{eₗ} 1 dtₗ ... dt₁`
defining the size of a sliding set (Definition 1, line 252). -/
public noncomputable def iterIntegral : List (ℝ × ℝ) → Option ℝ → ℝ
  | [], _ => 1
  | (b, e) :: rest, none =>
      ∫ t in b..e, iterIntegral rest (some t)
  | (b, e) :: rest, some prev =>
      ∫ t in max prev b..e, iterIntegral rest (some t)

/-- Size `size(S)` of a sliding set (Definition 1, lines 249–253). -/
public noncomputable def size (S : SlidingSet V) : ℝ :=
  iterIntegral S.nonSingletonBounds none

/-- Volume `|S| = (size(S), dim(S))` of a sliding set (Definition 1, line 255). -/
@[expose, simps]
public noncomputable def volume (S : SlidingSet V) : Volume :=
  ⟨S.size, S.dim⟩

/-- Dimension equals the length of `nonSingletonBounds`. -/
public theorem dim_eq_length_nonSingletonBounds (S : SlidingSet V) :
    S.dim = S.nonSingletonBounds.length := by rfl

/-- Explicit list representation of `nonSingletonBounds`. -/
public theorem nonSingletonBounds_eq (S : SlidingSet V) :
    let _ : DecidablePred TimeInterval.IsSingleton := Classical.decPred _
    S.nonSingletonBounds =
      ((S.items.map Prod.fst).filter fun I ↦ ¬ I.IsSingleton).map fun I ↦ (I.lo, I.hi) := by rfl

/-- `iterIntegral` of the empty list is `1`. -/
public theorem iterIntegral_nil (prev : Option ℝ) : iterIntegral [] prev = 1 := by rfl

/-- `iterIntegral` of a cons list with no lower bound. -/
public theorem iterIntegral_cons_none (b e : ℝ) (rest : List (ℝ × ℝ)) :
    iterIntegral ((b, e) :: rest) none = ∫ t in b..e, iterIntegral rest (some t) := by rfl

/-- `iterIntegral` of a cons list with lower bound `some prev`. -/
public theorem iterIntegral_cons_some (b e prev : ℝ) (rest : List (ℝ × ℝ)) :
    iterIntegral ((b, e) :: rest) (some prev) =
      ∫ t in max prev b..e, iterIntegral rest (some t) := by rfl

/-- `S.size` equals the iterated integral over `S.nonSingletonBounds`. -/
public theorem size_eq_iterIntegral (S : SlidingSet V) :
    S.size = iterIntegral S.nonSingletonBounds none := by rfl

/-- `S.dim` equals the number of non-singleton indices in `Fin S.items.length`. -/
public theorem dim_eq_card_filter_nonSingleton (S : SlidingSet V)
    [DecidablePred TimeInterval.IsSingleton] :
    S.dim =
      (Finset.univ.filter fun r : Fin S.items.length ↦ ¬ (S.items[r]).1.IsSingleton).card := by
  have h2 : (Finset.univ.filter fun r : Fin S.items.length ↦ ¬ (S.items[r]).1.IsSingleton).card =
      ((List.finRange S.items.length).filter fun r ↦ ¬ (S.items[r]).1.IsSingleton).length := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1; ext r; simp
  have h3 : S.items = (List.finRange S.items.length).map fun r ↦ S.items[r] :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [dim_eq_length_nonSingletonBounds, nonSingletonBounds_eq, List.length_map, h2,
    List.filter_map, List.length_map]
  conv_lhs => rw [h3, List.filter_map, List.length_map]
  congr 1
  exact List.filter_congr fun r _ ↦ by simp

/-- The ordered polytope `{t : Fin bs.length → ℝ | (∀ r, lb r ≤ t r ≤ e r) ∧ Monotone t}`
corresponding to `iterIntegral bs prev`. -/
public def orderedPolytope (bs : List (ℝ × ℝ)) (prev : Option ℝ) : Set (Fin bs.length → ℝ) :=
  {t | (∀ r : Fin bs.length,
      (match prev with | none => (bs[r]).1 | some p => max p (bs[r]).1) ≤ t r ∧
      t r ≤ (bs[r]).2) ∧ Monotone t}

/-- Membership characterization of `orderedPolytope`. -/
public theorem mem_orderedPolytope_iff {bs : List (ℝ × ℝ)} {prev : Option ℝ}
    {t : Fin bs.length → ℝ} :
    t ∈ orderedPolytope bs prev ↔
      (∀ r : Fin bs.length,
        (match prev with | none => (bs[r]).1 | some p => max p (bs[r]).1) ≤ t r ∧
        t r ≤ (bs[r]).2) ∧ Monotone t :=
  Iff.rfl

/-- `orderedPolytope` is a measurable set. -/
public theorem measurableSet_orderedPolytope (bs : List (ℝ × ℝ)) (prev : Option ℝ) :
    MeasurableSet (orderedPolytope bs prev) := by
  have h1 : MeasurableSet {t : Fin bs.length → ℝ |
      ∀ r : Fin bs.length,
        (match prev with | none => (bs[r]).1 | some p => max p (bs[r]).1) ≤ t r ∧
        t r ≤ (bs[r]).2} := by
    have heq : {t : Fin bs.length → ℝ |
        ∀ r : Fin bs.length,
          (match prev with | none => (bs[r]).1 | some p => max p (bs[r]).1) ≤ t r ∧
          t r ≤ (bs[r]).2} =
        ⋂ r : Fin bs.length, (fun t : Fin bs.length → ℝ ↦ t r) ⁻¹'
          Set.Icc (match prev with | none => (bs[r]).1 | some p => max p (bs[r]).1) (bs[r]).2 := by
      ext t; simp [Set.Icc]
    rw [heq]
    exact MeasurableSet.iInter fun r ↦ measurableSet_Icc.preimage (measurable_pi_apply r)
  have h2 : MeasurableSet {t : Fin bs.length → ℝ | Monotone t} := by
    have heq : {t : Fin bs.length → ℝ | Monotone t} =
        ⋂ r₁ : Fin bs.length, ⋂ r₂ : Fin bs.length,
          if r₁ ≤ r₂ then {t | t r₁ ≤ t r₂} else Set.univ := by
      ext t; simp [Monotone]
    rw [heq]
    refine MeasurableSet.iInter fun r₁ ↦ MeasurableSet.iInter fun r₂ ↦ ?_
    split_ifs
    · exact measurableSet_le (measurable_pi_apply r₁) (measurable_pi_apply r₂)
    · exact MeasurableSet.univ
  exact h1.inter h2

/-- `orderedPolytope` has finite Lebesgue measure. -/
public theorem volume_orderedPolytope_ne_top (bs : List (ℝ × ℝ)) (prev : Option ℝ) :
    MeasureTheory.volume (orderedPolytope bs prev) ≠ ⊤ := by
  have hsub : orderedPolytope bs prev ⊆
      Set.univ.pi fun r : Fin bs.length ↦ Set.Icc (bs[r]).1 (bs[r]).2 := by
    intro t ht r _
    have hr := ht.1 r
    refine ⟨?_, hr.2⟩
    cases prev with
    | none => exact hr.1
    | some p => exact (le_max_right p _).trans hr.1
  refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
  rw [MeasureTheory.volume_pi_pi]
  exact ENNReal.prod_ne_top fun r _ ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top

/-- Key bridge theorem: the iterated integral in Definition 1 equals the `l`-dimensional Lebesgue
measure of `orderedPolytope`. -/
public theorem iterIntegral_eq_volume (bs : List (ℝ × ℝ)) (prev : Option ℝ)
    (hlo : bs.IsChain fun x y ↦ x.1 ≤ y.1)
    (hhi : bs.IsChain fun x y ↦ x.2 ≤ y.2)
    (hbd : ∀ x ∈ bs, x.1 ≤ x.2)
    (hprev : ∀ p, prev = some p → ∀ x ∈ bs, p ≤ x.2) :
    iterIntegral bs prev = (MeasureTheory.volume (orderedPolytope bs prev)).toReal := by
  induction bs generalizing prev with
  | nil =>
    have huniv : orderedPolytope ([] : List (ℝ × ℝ)) prev =
        Set.univ.pi (fun _ : Fin 0 ↦ (Set.univ : Set ℝ)) := by
      ext t; simp [orderedPolytope, Monotone]
    rw [iterIntegral, huniv, MeasureTheory.volume_pi_pi]
    simp
  | cons a rest ih =>
    rcases a with ⟨b, e⟩
    have hlo_rest : rest.IsChain fun x y ↦ x.1 ≤ y.1 := hlo.tail
    have hhi_rest : rest.IsChain fun x y ↦ x.2 ≤ y.2 := hhi.tail
    have hbd_rest : ∀ x ∈ rest, x.1 ≤ x.2 := fun x hx ↦ hbd x (List.mem_cons_of_mem _ hx)
    have hbe : b ≤ e := hbd (b, e) (List.mem_cons_self ..)
    have he_le_rest : ∀ x ∈ rest, e ≤ x.2 := by
      intro x hx
      have hpw : ((b, e) :: rest).Pairwise (fun u v ↦ u.2 ≤ v.2) :=
        List.isChain_iff_pairwise.mp hhi
      exact (List.pairwise_cons.mp hpw).1 x hx
    let lb : ℝ := match prev with | none => b | some p => max p b
    have hlb_le_e : lb ≤ e := by
      cases prev with
      | none => exact hbe
      | some p => exact max_le (hprev p rfl (b, e) (List.mem_cons_self ..)) hbe
    let e₀ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (rest.length + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e₀ MeasureTheory.volume MeasureTheory.volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove _ 0
    have hmeas_poly := measurableSet_orderedPolytope ((b, e) :: rest) prev
    have himg : MeasurableSet (e₀ '' orderedPolytope ((b, e) :: rest) prev) :=
      e₀.measurableSet_image.mpr hmeas_poly
    have hvol_eq : MeasureTheory.volume (orderedPolytope ((b, e) :: rest) prev) =
        MeasureTheory.volume (e₀ '' orderedPolytope ((b, e) :: rest) prev) := by
      have hpre : e₀ ⁻¹' (e₀ '' orderedPolytope ((b, e) :: rest) prev) =
          orderedPolytope ((b, e) :: rest) prev := e₀.injective.preimage_image _
      rw [← hmp.measure_preimage himg.nullMeasurableSet, hpre]
    rw [hvol_eq]
    have hprod_eq : MeasureTheory.volume (e₀ '' orderedPolytope ((b, e) :: rest) prev) =
        ∫⁻ t : ℝ, MeasureTheory.volume (Prod.mk t ⁻¹'
          (e₀ '' orderedPolytope ((b, e) :: rest) prev)) :=
      MeasureTheory.Measure.prod_apply himg
    have hslice : ∀ t : ℝ,
        Prod.mk t ⁻¹' (e₀ '' orderedPolytope ((b, e) :: rest) prev) =
        if lb ≤ t ∧ t ≤ e then orderedPolytope rest (some t) else ∅ := by
      intro t
      ext u
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨w, hw, hew⟩
        have ht0 : w 0 = t := by
          have := congrArg Prod.fst hew; simpa [e₀] using this
        have hu : ∀ j : Fin rest.length, w j.succ = u j := by
          intro j
          have := congrArg (fun p ↦ p.2 j) hew
          simpa [e₀, Fin.tail] using this
        have h0 := hw.1 0
        have hbounds : lb ≤ t ∧ t ≤ e := by
          rw [← ht0]; cases prev <;> simpa [lb] using h0
        simp only [hbounds, and_self, ↓reduceIte]
        refine ⟨fun j ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩
        · have hj' := hw.1 j.succ
          rw [hu j] at hj'
          refine ⟨max_le ?_ ?_, hj'.2⟩
          · rw [← ht0, ← hu j]; exact hw.2 (Fin.zero_le j.succ)
          · cases prev with
            | none => exact hj'.1
            | some p => exact (le_max_right p _).trans hj'.1
        · rw [← hu j₁, ← hu j₂]
          exact hw.2 (Fin.succ_le_succ_iff.mpr hj)
      · split_ifs with hbt
        · intro hu
          refine ⟨Fin.cons t u, ?_, ?_⟩
          · refine ⟨fun r ↦ ?_, fun r₁ r₂ hr ↦ ?_⟩
            · refine Fin.cases ?_ ?_ r
              · cases prev <;> simpa [lb] using hbt
              · intro j
                have hj := hu.1 j
                simp only [Fin.cons_succ]
                refine ⟨?_, hj.2⟩
                cases prev with
                | none => exact (le_max_right t _).trans hj.1
                | some p =>
                  have hp_le_t : p ≤ t := (le_max_left p b).trans hbt.1
                  exact max_le (hp_le_t.trans ((le_max_left t _).trans hj.1))
                    ((le_max_right t _).trans hj.1)
            · refine Fin.cases ?_ ?_ r₁ hr
              · intro hr'
                refine Fin.cases (fun _ ↦ le_rfl) (fun j _ ↦ ?_) r₂ hr'
                simp only [Fin.cons_zero, Fin.cons_succ]
                exact (le_max_left t _).trans (hu.1 j).1
              · intro j₁ hr'
                refine Fin.cases (fun h ↦ absurd h (by simp)) (fun j₂ h ↦ ?_) r₂ hr'
                simp only [Fin.cons_succ]
                exact hu.2 (Fin.succ_le_succ_iff.mp h)
          · apply Prod.ext
            · simp [e₀]
            · ext j; simp [e₀]
        · intro h; cases h
    have hlint : MeasureTheory.volume (e₀ '' orderedPolytope ((b, e) :: rest) prev) =
        ∫⁻ t in Set.Ioc lb e, MeasureTheory.volume (orderedPolytope rest (some t)) := by
      rw [hprod_eq]
      have hae : (fun t ↦ MeasureTheory.volume
          (Prod.mk t ⁻¹' (e₀ '' orderedPolytope ((b, e) :: rest) prev))) =ᵐ[MeasureTheory.volume]
          Set.indicator (Set.Ioc lb e)
            (fun t ↦ MeasureTheory.volume (orderedPolytope rest (some t))) := by
        have hdiff : MeasureTheory.volume ({lb} : Set ℝ) = 0 := Real.volume_singleton
        filter_upwards [compl_mem_ae_iff.mpr hdiff] with t ht
        rw [hslice t]
        have htne : t ≠ lb := ht
        by_cases hmem : t ∈ Set.Ioc lb e
        · have hcc : lb ≤ t ∧ t ≤ e := ⟨le_of_lt hmem.1, hmem.2⟩
          simp [hmem, hcc]
        · have hnot : ¬ (lb ≤ t ∧ t ≤ e) := by
            rintro ⟨h1, h2⟩
            exact hmem ⟨lt_of_le_of_ne h1 (Ne.symm htne), h2⟩
          simp [hmem, hnot]
      rw [lintegral_congr_ae hae, lintegral_indicator measurableSet_Ioc]
    have hiter_eq : iterIntegral ((b, e) :: rest) prev =
        ∫ t in lb..e, iterIntegral rest (some t) := by
      cases prev <;> rfl
    rw [hiter_eq, intervalIntegral.integral_of_le hlb_le_e, hlint]
    have hcongr : Set.EqOn (fun t ↦ iterIntegral rest (some t))
        (fun t ↦ (MeasureTheory.volume (orderedPolytope rest (some t))).toReal) (Set.Ioc lb e) := by
      intro t ht
      exact ih (some t) hlo_rest hhi_rest hbd_rest (fun _ hp x hx ↦
        (Option.some.inj hp ▸ ht.2).trans (he_le_rest x hx))
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
    have hae_fin : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioc lb e)),
        MeasureTheory.volume (orderedPolytope rest (some t)) < ⊤ :=
      ae_of_all _ fun t ↦ lt_top_iff_ne_top.mpr (volume_orderedPolytope_ne_top rest (some t))
    have hmeas_f : AEMeasurable
        (fun t ↦ MeasureTheory.volume (orderedPolytope rest (some t)))
        (MeasureTheory.volume.restrict (Set.Ioc lb e)) := by
      have hm1 := measurable_measure_prodMk_left (ν := MeasureTheory.volume) himg
      have hae_eq : (fun t ↦ MeasureTheory.volume (orderedPolytope rest (some t)))
          =ᵐ[MeasureTheory.volume.restrict (Set.Ioc lb e)]
          (fun t ↦ MeasureTheory.volume
            (Prod.mk t ⁻¹' (e₀ '' orderedPolytope ((b, e) :: rest) prev))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [hslice t]
        have hcc : lb ≤ t ∧ t ≤ e := ⟨le_of_lt ht.1, ht.2⟩
        simp [hcc]
      exact hm1.aemeasurable.congr hae_eq.symm
    exact integral_toReal hmeas_f hae_fin

/-- Bounds of non-singleton intervals of a sliding set are nondecreasing and strictly ordered
`b < e`. -/
public theorem nonSingletonBounds_props (S : SlidingSet V) :
    (S.nonSingletonBounds.IsChain fun x y ↦ x.1 ≤ y.1) ∧
    (S.nonSingletonBounds.IsChain fun x y ↦ x.2 ≤ y.2) ∧
    (∀ x ∈ S.nonSingletonBounds, x.1 < x.2) := by
  classical
  have hpw_lo : (S.items.map Prod.fst).Pairwise (fun I J ↦ I.lo ≤ J.lo) :=
    List.isChain_iff_pairwise.mp (S.sliding.imp fun _ _ h ↦ (IsSlidingPair.bounds_le h).1)
  have hpw_hi : (S.items.map Prod.fst).Pairwise (fun I J ↦ I.hi ≤ J.hi) :=
    List.isChain_iff_pairwise.mp (S.sliding.imp fun _ _ h ↦ (IsSlidingPair.bounds_le h).2)
  refine ⟨?_, ?_, ?_⟩
  · rw [List.isChain_iff_pairwise]
    exact (hpw_lo.filter _).map _ (fun _ _ h ↦ h)
  · rw [List.isChain_iff_pairwise]
    exact (hpw_hi.filter _).map _ (fun _ _ h ↦ h)
  · intro x hx
    simp only [nonSingletonBounds, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
    rcases hx with ⟨I, ⟨_, hns⟩, rfl⟩
    exact lt_of_le_of_ne I.lo_le_hi hns

/-- Strict positivity of `SlidingSet.size`: every sliding set has `0 < S.size`. -/
public theorem size_pos (S : SlidingSet V) : 0 < S.size := by
  obtain ⟨hlo, hhi, hlt⟩ := S.nonSingletonBounds_props
  rw [size, iterIntegral_eq_volume _ none hlo hhi (fun x hx ↦ le_of_lt (hlt x hx))
    (fun _ h ↦ by cases h)]
  have hfin := volume_orderedPolytope_ne_top S.nonSingletonBounds none
  refine ENNReal.toReal_pos ?_ hfin
  suffices h : ∀ (bs : List (ℝ × ℝ)),
      (bs.IsChain fun x y ↦ x.1 ≤ y.1) →
      (bs.IsChain fun x y ↦ x.2 ≤ y.2) →
      (∀ x ∈ bs, x.1 < x.2) →
      ∃ q : Fin bs.length → ℝ, (∀ r, (bs[r]).1 < q r ∧ q r < (bs[r]).2) ∧ StrictMono q by
    obtain ⟨q, hq, hqm⟩ := h S.nonSingletonBounds hlo hhi hlt
    by_cases hn : S.nonSingletonBounds.length = 0
    · have huniv : orderedPolytope S.nonSingletonBounds none =
          Set.univ.pi (fun _ : Fin S.nonSingletonBounds.length ↦ (Set.univ : Set ℝ)) := by
        ext t
        refine ⟨fun _ _ _ ↦ trivial, fun _ ↦ ⟨fun r ↦ ?_, fun r _ _ ↦ ?_⟩⟩
        · exact absurd r.isLt (by omega)
        · exact absurd r.isLt (by omega)
      rw [huniv, MeasureTheory.volume_pi_pi]
      have hprod : (∏ i : Fin S.nonSingletonBounds.length,
          MeasureTheory.volume (Set.univ : Set ℝ)) = 1 := by
        have : IsEmpty (Fin S.nonSingletonBounds.length) := ⟨fun r ↦ absurd r.isLt (by omega)⟩
        exact Finset.prod_eq_one fun i _ ↦ (IsEmpty.false i).elim
      rw [hprod]
      exact one_ne_zero
    · let n := S.nonSingletonBounds.length
      have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      let gap (r : Fin n) : ℝ :=
        min (min (q r - (S.nonSingletonBounds[r]).1) ((S.nonSingletonBounds[r]).2 - q r))
          (if h1 : r.val + 1 < n then (q ⟨r.val + 1, h1⟩ - q r) / 2 else 1)
      have hgap_pos : ∀ r : Fin n, 0 < gap r := by
        intro r
        refine lt_min (lt_min (sub_pos.mpr (hq r).1) (sub_pos.mpr (hq r).2)) ?_
        split_ifs with h1
        · exact half_pos (sub_pos.mpr (hqm (show r < ⟨r.val + 1, h1⟩ from Nat.lt_succ_self _)))
        · exact zero_lt_one
      let δ := (Finset.univ.image gap).min' (hne.image gap)
      have hδ_pos : 0 < δ := by
        obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image gap))
        change 0 < (Finset.univ.image gap).min' (hne.image gap)
        rw [← hr]
        exact hgap_pos r
      have hδ_le : ∀ r : Fin n, δ ≤ gap r := fun r ↦
        Finset.min'_le _ _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩)
      let box : Set (Fin n → ℝ) := Set.univ.pi fun r ↦ Set.Ioo (q r - δ) (q r + δ)
      have hsub : box ⊆ orderedPolytope S.nonSingletonBounds none := by
        intro t ht
        refine ⟨fun r ↦ ?_, fun r₁ r₂ hle ↦ ?_⟩
        · have htr := ht r (Set.mem_univ r)
          have hg1 := (hδ_le r).trans (min_le_left _ _)
          have hg1a := hg1.trans (min_le_left _ _)
          have hg1b := hg1.trans (min_le_right _ _)
          exact ⟨by linarith [htr.1], by linarith [htr.2]⟩
        · rcases eq_or_lt_of_le hle with rfl | hlt'
          · exact le_rfl
          · have hr1 : r₁.val + 1 < n := lt_of_le_of_lt (Nat.succ_le_of_lt hlt') r₂.isLt
            have hstep : q ⟨r₁.val + 1, hr1⟩ ≤ q r₂ :=
              hqm.monotone (show (⟨r₁.val + 1, hr1⟩ : Fin n) ≤ r₂ from Nat.succ_le_of_lt hlt')
            have hg2 : δ ≤ (q ⟨r₁.val + 1, hr1⟩ - q r₁) / 2 := by
              have := (hδ_le r₁).trans (min_le_right _ _)
              simpa [hr1] using this
            have ht1 := ht r₁ (Set.mem_univ r₁)
            have ht2 := ht r₂ (Set.mem_univ r₂)
            linarith [ht1.2, ht2.1]
      have hbox_pos : 0 < MeasureTheory.volume box := by
        rw [MeasureTheory.volume_pi_pi, pos_iff_ne_zero]
        refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_
        rw [Real.volume_Ioo]
        exact ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith))
      exact ne_of_gt (lt_of_lt_of_le hbox_pos (measure_mono hsub))
  intro bs hlo' hhi' hlt'
  have haux : ∀ (ls : List (ℝ × ℝ)) (p : ℝ),
      (ls.IsChain fun x y ↦ x.1 ≤ y.1) →
      (ls.IsChain fun x y ↦ x.2 ≤ y.2) →
      (∀ x ∈ ls, x.1 < x.2) →
      (∀ x ∈ ls, p < x.2) →
      ∃ q : Fin ls.length → ℝ,
        (∀ r, max p (ls[r]).1 < q r ∧ q r < (ls[r]).2) ∧ StrictMono q := by
    intro ls
    induction ls with
    | nil =>
      intro p _ _ _ _
      exact ⟨Fin.elim0, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩
    | cons a rest ih =>
      intro p hlo_c hhi_c hlt_c hp
      have hpa : p < a.2 := hp a (List.mem_cons_self ..)
      have ha : a.1 < a.2 := hlt_c a (List.mem_cons_self ..)
      let q0 := (max p a.1 + a.2) / 2
      have hq0_lo : max p a.1 < q0 := by dsimp [q0]; linarith [max_lt hpa ha]
      have hq0_hi : q0 < a.2 := by dsimp [q0]; linarith [max_lt hpa ha]
      have ha_le : ∀ x ∈ rest, a.2 ≤ x.2 :=
        (List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hhi_c)).1
      obtain ⟨qrest, hqrest, hqm_rest⟩ :=
        ih q0 hlo_c.tail hhi_c.tail (fun x hx ↦ hlt_c x (List.mem_cons_of_mem _ hx))
          (fun x hx ↦ lt_of_lt_of_le hq0_hi (ha_le x hx))
      refine ⟨Fin.cons q0 qrest, fun r ↦ ?_, fun r₁ r₂ h ↦ ?_⟩
      · refine Fin.cases ⟨hq0_lo, hq0_hi⟩ (fun j ↦ ?_) r
        have hj := hqrest j
        refine ⟨?_, hj.2⟩
        have hp_lt_q0 : p < q0 := lt_of_le_of_lt (le_max_left p a.1) hq0_lo
        exact max_lt (hp_lt_q0.trans (lt_of_le_of_lt (le_max_left q0 _) hj.1))
          (lt_of_le_of_lt (le_max_right q0 _) hj.1)
      · refine Fin.cases ?_ ?_ r₁ h
        · intro h'
          refine Fin.cases (fun h'' ↦ absurd h'' (lt_irrefl _)) (fun j _ ↦ ?_) r₂ h'
          exact lt_of_le_of_lt (le_max_left q0 _) (hqrest j).1
        · intro j₁ h'
          refine Fin.cases (fun h'' ↦ absurd h'' (by simp)) (fun j₂ h'' ↦ ?_) r₂ h'
          exact hqm_rest (Fin.succ_lt_succ_iff.mp h'')
  cases bs with
  | nil => exact ⟨Fin.elim0, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩
  | cons a rest =>
    have ha_le : ∀ x ∈ (a :: rest), a.1 - 1 < x.2 := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · linarith [hlt' x (List.mem_cons_self ..)]
      · have hpw := (List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hhi')).1 x hx'
        linarith [hlt' a (List.mem_cons_self ..)]
    obtain ⟨q, hq, hqm⟩ := haux (a :: rest) (a.1 - 1) hlo' hhi' hlt' ha_le
    exact ⟨q, fun r ↦ ⟨lt_of_le_of_lt (le_max_right _ _) (hq r).1, (hq r).2⟩, hqm⟩

/-- Every sliding set volume is valid (`0 < size`). -/
public theorem volume_valid (S : SlidingSet V) : S.volume.Valid :=
  Volume.valid_of_pos S.size_pos S.dim

/-- `S.size` equals the Lebesgue measure of `orderedPolytope S.nonSingletonBounds none`. -/
public theorem size_eq_volume_orderedPolytope (S : SlidingSet V) :
    ENNReal.ofReal S.size =
      MeasureTheory.volume (orderedPolytope S.nonSingletonBounds none) := by
  obtain ⟨hlo, hhi, hlt⟩ := S.nonSingletonBounds_props
  rw [size_eq_iterIntegral,
    iterIntegral_eq_volume _ none hlo hhi (fun x hx ↦ le_of_lt (hlt x hx)) (fun _ h ↦ by cases h),
    ENNReal.ofReal_toReal (volume_orderedPolytope_ne_top _ none)]

/-- Key factorization lemma for `iterIntegral` when `bs₁` ends at or before `bs₂` starts
(Definition 3, `def:timesvol`). -/
public theorem iterIntegral_append (bs₁ bs₂ : List (ℝ × ℝ)) (prev : Option ℝ)
    (hbd₁ : ∀ x ∈ bs₁, x.1 ≤ x.2)
    (hhi₁ : bs₁.IsChain fun x y ↦ x.2 ≤ y.2)
    (hprev₁ : ∀ p, prev = some p → ∀ x ∈ bs₁, p ≤ x.2)
    (hsep : ∀ x ∈ bs₁, ∀ y ∈ bs₂, x.2 ≤ y.1)
    (hprev₂ : ∀ p, prev = some p → ∀ y ∈ bs₂, p ≤ y.1) :
    iterIntegral (bs₁ ++ bs₂) prev =
      iterIntegral bs₁ prev * iterIntegral bs₂ none := by
  induction bs₁ generalizing prev with
  | nil =>
    rw [List.nil_append, iterIntegral, one_mul]
    cases bs₂ with
    | nil => rfl
    | cons a rest =>
      cases prev with
      | none => rfl
      | some p =>
        have hp : p ≤ a.1 := hprev₂ p rfl a (List.mem_cons_self ..)
        simp [iterIntegral, max_eq_right hp]
  | cons a rest ih =>
    rcases a with ⟨b, e⟩
    have hbd_rest : ∀ x ∈ rest, x.1 ≤ x.2 := fun x hx ↦ hbd₁ x (List.mem_cons_of_mem _ hx)
    have hbe : b ≤ e := hbd₁ (b, e) (List.mem_cons_self ..)
    have hsep_rest : ∀ x ∈ rest, ∀ y ∈ bs₂, x.2 ≤ y.1 :=
      fun x hx ↦ hsep x (List.mem_cons_of_mem _ hx)
    have ha_le_rest : ∀ x ∈ rest, e ≤ x.2 :=
      (List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hhi₁)).1
    have ha_le_bs₂ : ∀ y ∈ bs₂, e ≤ y.1 := hsep (b, e) (List.mem_cons_self ..)
    let lb : ℝ := match prev with | none => b | some p => max p b
    have hlb_le_e : lb ≤ e := by
      cases prev with
      | none => exact hbe
      | some p => exact max_le (hprev₁ p rfl (b, e) (List.mem_cons_self ..)) hbe
    have h1 : iterIntegral (((b, e) :: rest) ++ bs₂) prev =
        ∫ t in lb..e, iterIntegral (rest ++ bs₂) (some t) := by
      cases prev <;> rfl
    have h2 : iterIntegral ((b, e) :: rest) prev =
        ∫ t in lb..e, iterIntegral rest (some t) := by
      cases prev <;> rfl
    rw [h1, h2, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hlb_le_e] at ht
    exact ih (some t) hbd_rest hhi₁.tail
      (fun _ hp x hx ↦ (Option.some.inj hp ▸ ht.2).trans (ha_le_rest x hx))
      hsep_rest
      (fun _ hp y hy ↦ (Option.some.inj hp ▸ ht.2).trans (ha_le_bs₂ y hy))

end SlidingSet

/-- Path-set concatenation `S · S'` (Definition 3, `def:timesvol`, line 269). -/
public def pathConcat {V : Type*} (U₁ U₂ : Set (TemporalSeq V)) : Set (TemporalSeq V) :=
  {r | ∃ p ∈ U₁, ∃ q ∈ U₂, p.last = q.head ∧ r = p.append q}

/-- Membership characterization of `pathConcat`. -/
public theorem mem_pathConcat_iff {V : Type*} {U₁ U₂ : Set (TemporalSeq V)} {r : TemporalSeq V} :
    r ∈ pathConcat U₁ U₂ ↔ ∃ p ∈ U₁, ∃ q ∈ U₂, p.last = q.head ∧ r = p.append q :=
  Iff.rfl

/-- Product of two sliding sets `S₁` and `S₂` when every interval of `S₁` precedes every interval
of `S₂` (`hi ≤ lo`). -/
public def SlidingSet.concat {V : Type*} (S₁ S₂ : SlidingSet V)
    (hsep : ∀ I ∈ S₁.items.map Prod.fst, ∀ J ∈ S₂.items.map Prod.fst, I.hi ≤ J.lo) :
    SlidingSet V where
  head := S₁.head
  items := S₁.items ++ S₂.items
  sliding := by
    rw [List.map_append]
    exact List.IsChain.append S₁.sliding S₂.sliding fun I hI J hJ ↦
      isSlidingPair_of_hi_le_lo (hsep I (List.mem_of_mem_getLast? hI) J (List.mem_of_mem_head? hJ))

/-- Definition 3 (`def:timesvol`, line 269) for two sliding sets whose endpoints match (`S₁.last =
S₂.head`) and whose intervals are separated (`I.hi ≤ J.lo`). -/
public theorem SlidingSet.volume_concat {V : Type*} (S₁ S₂ : SlidingSet V)
    (hmatch : S₁.last = S₂.head)
    (hsep : ∀ I ∈ S₁.items.map Prod.fst, ∀ J ∈ S₂.items.map Prod.fst, I.hi ≤ J.lo) :
    (S₁.concat S₂ hsep).toSet = pathConcat S₁.toSet S₂.toSet ∧
    (S₁.concat S₂ hsep).volume = S₁.volume.mul S₂.volume := by
  classical
  constructor
  · ext r
    constructor
    · rintro ⟨hhead, hlen, hsteps, hmono⟩
      have hlen_sum : r.steps.length = S₁.items.length + S₂.items.length := by
        simpa [concat] using hlen
      have hle₁ : S₁.items.length ≤ r.steps.length := by omega
      let p := r.take S₁.items.length
      let q := r.drop S₁.items.length
      have hp_len : p.steps.length = S₁.items.length := List.length_take_of_le hle₁
      have hq_len : q.steps.length = S₂.items.length := by
        simp only [q, TemporalSeq.drop_steps, List.length_drop]; omega
      have hp_mem : p ∈ S₁.toSet := by
        refine ⟨hhead, hp_len, fun i hi ↦ ?_, fun i₁ i₂ h₁ h₂ hle ↦ ?_⟩
        · have hi' : i < r.steps.length := by omega
          have h := hsteps i hi'
          have hitem : (S₁.concat S₂ hsep).items[i]'(hlen ▸ hi') = S₁.items[i]'(hp_len ▸ hi) := by
            simp [concat, List.getElem_append_left (hp_len ▸ hi)]
          simpa [p, TemporalSeq.take_steps, hitem] using h
        · have hi₁ : i₁ < r.steps.length := by omega
          have hi₂ : i₂ < r.steps.length := by omega
          simpa [p, TemporalSeq.take_steps] using hmono i₁ i₂ hi₁ hi₂ hle
      have hp_last : p.last = S₂.head := (S₁.last_eq_of_mem hp_mem).trans hmatch
      have hq_head : q.head = S₂.head := by
        have : p.last = r.vertex S₁.items.length := r.last_take hle₁
        exact (TemporalSeq.drop_head r S₁.items.length).trans (this.symm.trans hp_last)
      have hq_mem : q ∈ S₂.toSet := by
        refine ⟨hq_head, hq_len, fun i hi ↦ ?_, fun i₁ i₂ h₁ h₂ hle ↦ ?_⟩
        · have hi' : S₁.items.length + i < r.steps.length := by omega
          have h := hsteps (S₁.items.length + i) hi'
          have hitem : (S₁.concat S₂ hsep).items[S₁.items.length + i]'(hlen ▸ hi') =
              S₂.items[i]'(hq_len ▸ hi) := by
            simp [concat, List.getElem_append_right (Nat.le_add_right S₁.items.length i)]
          simpa [q, TemporalSeq.drop_steps, hitem] using h
        · have hi₁ : S₁.items.length + i₁ < r.steps.length := by omega
          have hi₂ : S₁.items.length + i₂ < r.steps.length := by omega
          simpa [q, TemporalSeq.drop_steps] using
            hmono (S₁.items.length + i₁) (S₁.items.length + i₂) hi₁ hi₂
              (Nat.add_le_add_left hle S₁.items.length)
      exact ⟨p, hp_mem, q, hq_mem, hp_last.trans hq_head.symm, (r.append_take_drop _).symm⟩
    · rintro ⟨p, hp, q, hq, _, rfl⟩
      rcases hp with ⟨hp_head, hp_len, hp_steps, hp_mono⟩
      rcases hq with ⟨hq_head, hq_len, hq_steps, hq_mono⟩
      have hlen : (p.append q).steps.length = (S₁.concat S₂ hsep).items.length := by
        simp [TemporalSeq.append_steps, concat, hp_len, hq_len]
      refine ⟨hp_head, hlen, fun i hi ↦ ?_, fun i₁ i₂ h₁ h₂ hle ↦ ?_⟩
      · have hi_sum : i < p.steps.length + q.steps.length := by
          simpa [TemporalSeq.append_steps] using hi
        by_cases hlt : i < p.steps.length
        · have hlt' : i < S₁.items.length := hp_len ▸ hlt
          simpa [TemporalSeq.append_steps, concat, List.getElem_append_left hlt,
            List.getElem_append_left hlt'] using hp_steps i hlt
        · push Not at hlt
          have hlt' : S₁.items.length ≤ i := hp_len ▸ hlt
          have hqi : i - p.steps.length < q.steps.length := by omega
          simpa [TemporalSeq.append_steps, concat, List.getElem_append_right hlt,
            List.getElem_append_right hlt', hp_len] using hq_steps (i - p.steps.length) hqi
      · have h₁' : i₁ < p.steps.length + q.steps.length := by
          simpa [TemporalSeq.append_steps] using h₁
        have h₂' : i₂ < p.steps.length + q.steps.length := by
          simpa [TemporalSeq.append_steps] using h₂
        by_cases hr₁ : i₁ < p.steps.length <;> by_cases hr₂ : i₂ < p.steps.length
        · simpa [TemporalSeq.append_steps, List.getElem_append_left hr₁,
            List.getElem_append_left hr₂] using hp_mono i₁ i₂ hr₁ hr₂ hle
        · push Not at hr₂
          have hq₂ : i₂ - p.steps.length < q.steps.length := by omega
          have hmem₁ := (hp_steps i₁ hr₁).2
          have hmem₂ := (hq_steps (i₂ - p.steps.length) hq₂).2
          have hI : (S₁.items[i₁]'(hp_len ▸ hr₁)).1 ∈ S₁.items.map Prod.fst :=
            List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
          have hJ : (S₂.items[i₂ - p.steps.length]'(hq_len ▸ hq₂)).1 ∈ S₂.items.map Prod.fst :=
            List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩
          simp only [TemporalSeq.append_steps, List.getElem_append_left hr₁,
            List.getElem_append_right hr₂]
          exact (TimeInterval.subset_Icc _ hmem₁).2.trans
            ((hsep _ hI _ hJ).trans (TimeInterval.subset_Icc _ hmem₂).1)
        · omega
        · push Not at hr₁ hr₂
          have hq₁ : i₁ - p.steps.length < q.steps.length := by omega
          have hq₂ : i₂ - p.steps.length < q.steps.length := by omega
          simpa [TemporalSeq.append_steps, List.getElem_append_right hr₁,
            List.getElem_append_right hr₂] using
            hq_mono (i₁ - p.steps.length) (i₂ - p.steps.length) hq₁ hq₂ (by omega)
  · have hns : (S₁.concat S₂ hsep).nonSingletonBounds =
        S₁.nonSingletonBounds ++ S₂.nonSingletonBounds := by
      simp [nonSingletonBounds, concat, List.map_append, List.filter_append]
    rw [Volume.mul_of_ne_zero (ne_of_gt S₁.size_pos) (ne_of_gt S₂.size_pos)]
    obtain ⟨_, hhi₁, hlt₁⟩ := S₁.nonSingletonBounds_props
    have hsep_bs : ∀ x ∈ S₁.nonSingletonBounds, ∀ y ∈ S₂.nonSingletonBounds, x.2 ≤ y.1 := by
      intro x hx y hy
      simp only [nonSingletonBounds, List.mem_map, List.mem_filter, decide_eq_true_eq] at hx hy
      rcases hx with ⟨I, ⟨hI, _⟩, rfl⟩
      rcases hy with ⟨J, ⟨hJ, _⟩, rfl⟩
      exact hsep I (List.mem_map.mpr hI) J (List.mem_map.mpr hJ)
    ext
    · simp only [volume, size, hns]
      exact iterIntegral_append S₁.nonSingletonBounds S₂.nonSingletonBounds none
        (fun x hx ↦ le_of_lt (hlt₁ x hx)) hhi₁ (fun _ h ↦ by cases h) hsep_bs (fun _ h ↦ by cases h)
    · simp [volume, dim, hns]

end Papers.arxiv_2102_06543
