module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonis Antonopoulos, Aris Pagourtzis,
   Stavros Petsalakis, Manolis Vasilakis, "Faster Algorithms for $k$-Subset Sum and Variations",
   arXiv:2112.04244, https://arxiv.org/abs/2112.04244. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Defs
public import CslibFrontier.Foundations.Algebra.DFT
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2112_04244.Defs
import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Correctness
import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Cost
import CslibFrontier.Algorithms.Lean.Query.Arith.Lemmas
import CslibFrontier.Algorithms.Lean.Query.FreeM.MOfFn
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multidimensional Fast Fourier Transform for Capped Sumsets

Formalizes Section 2.2 (`Using FFT for Subset Sum`, Lemma at `main.tex` L231–233) of
Antonopoulos, Pagourtzis, Petsalakis, and Vasilakis, *Faster Algorithms for $k$-Subset Sum
and Variations* (`arXiv:2112.04244`, `main.tex`).

We build a pipelined `d`-dimensional radix-2 Cooley–Tukey FFT directly on top of
`Cslib.Query.fft` and `Cslib.Query.ifft` (`CslibFrontier.Algorithms.Lean.Query.Arith.FFT`)
in the `FreeM (ArithQuery α)` arithmetic query model, matching the pipelining of `k`
one-dimensional FFTs described in `main.tex` L235 (`[CLRS, Ch. 30]`). Every addition,
subtraction, and multiplication is tracked mechanically by `FreeM.countQueries`.

## Main definitions

* `Grid`, `gridSize`: `d`-dimensional radix-2 index grids `∏ j, Fin (2 ^ (e j + 1))`.
* `mdFft`, `mdIfft`, `mdCyclicMul`, `mdFftMul`: pipelined `d`-dimensional FFT, inverse FFT,
  and cyclic convolution as `FreeM (ArithQuery α)` programs.
* `mdDft`, `mdCyclicConv`: exact `d`-dimensional DFT and cyclic convolution specifications.
* `complexRoot`, `fftExp`, `mdFftSumset`: complex `2 ^ (e + 1)`-th primitive roots and the
  `FreeM (ArithQuery ℂ)` program computing `cappedSumset B S T`.

## Main results

* `eval_mdFft`, `eval_mdIfft_mdDft`, `eval_mdFftMul`: exact correctness of multidimensional
  FFT, inverse FFT, and cyclic convolution over any commutative ring with `ω_j ^ (2 ^ e_j) = -1`
  and `nInv_j * 2 ^ (e_j + 1) = 1`.
* `countQueries_mdFftMul_le`: exact arithmetic query bound
  `≤ 9 * (∏ j, 2 ^ (e j + 1)) * (∑ j, (e j + 1))` for `d ≥ 1`.
* `eval_mdFftSumset`, `countQueries_mdFftSumset_le`, `lemma_multidim_fft`: Section 2.2 Lemma
  (`main.tex` L231–233) computing `S ⊕_B T` in
  `O_d((∏ j, (B j + 1)) * ∑ j, (log (B j + 1) + 2))` and `S ⊕_t T` in
  `O_k(t ^ k * (log t + 1))` arithmetic operations.
-/

public section

namespace Papers.arxiv_2112_04244

open Finset Cslib Cslib.Query Cslib.Query.ArithQuery

/-! ### Multidimensional index grids -/

/-- Recursive `d`-dimensional radix-2 grid `Fin (2 ^ (e 0 + 1)) × ... × Fin (2 ^ (e (d-1) + 1))`. -/
@[expose] def Grid : (d : ℕ) → (Fin d → ℕ) → Type
  | 0, _ => Unit
  | d + 1, e => Fin (2 ^ (e 0 + 1)) × Grid d (e ∘ Fin.succ)

/-- `Fintype` instance for `Grid d e`. -/
instance instFintypeGrid : (d : ℕ) → (e : Fin d → ℕ) → Fintype (Grid d e)
  | 0, _ => inferInstanceAs (Fintype Unit)
  | d + 1, e => @instFintypeProd _ _ _ (instFintypeGrid d (e ∘ Fin.succ))

/-- Total number of points `∏ j, 2 ^ (e j + 1)` in `Grid d e`. -/
@[expose] def gridSize (d : ℕ) (e : Fin d → ℕ) : ℕ :=
  ∏ j : Fin d, 2 ^ (e j + 1)

/-- Cardinality of `Grid d e` equals `gridSize d e`. -/
theorem card_grid (d : ℕ) (e : Fin d → ℕ) :
    Fintype.card (Grid d e) = gridSize d e := by
  induction d with
  | zero =>
    change Fintype.card Unit = ∏ j : Fin 0, 2 ^ (e j + 1)
    rw [Fintype.card_unit, Fin.prod_univ_zero]
  | succ d ih =>
    change Fintype.card (Fin (2 ^ (e 0 + 1)) × Grid d (e ∘ Fin.succ)) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih (e ∘ Fin.succ)]
    simp only [gridSize, Fin.prod_univ_succ, Function.comp_apply]

/-- `gridSize d e` is always positive. -/
theorem gridSize_pos (d : ℕ) (e : Fin d → ℕ) : 0 < gridSize d e :=
  Finset.prod_pos fun _ _ ↦ Nat.two_pow_pos _

/-- Embed a vector `v : Fin d → ℕ` into `Grid d e` modulo `2 ^ (e j + 1)` on each coordinate. -/
@[expose] def toGrid : (d : ℕ) → (e : Fin d → ℕ) → (Fin d → ℕ) → Grid d e
  | 0, _, _ => ()
  | d + 1, e, v =>
    (⟨v 0 % 2 ^ (e 0 + 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
      toGrid d (e ∘ Fin.succ) (v ∘ Fin.succ))

/-- Extract the underlying `Fin d → ℕ` vector from a `Grid d e` point. -/
@[expose] def fromGrid : (d : ℕ) → (e : Fin d → ℕ) → Grid d e → (Fin d → ℕ)
  | 0, _, _ => Fin.elim0
  | d + 1, e, (x, y) => Fin.cons x.val (fromGrid d (e ∘ Fin.succ) y)

/-- `fromGrid` coordinates lie strictly below `2 ^ (e j + 1)`. -/
theorem fromGrid_lt : (d : ℕ) → (e : Fin d → ℕ) → (g : Grid d e) → (j : Fin d) →
    fromGrid d e g j < 2 ^ (e j + 1)
  | 0, _, _, j => j.elim0
  | d + 1, e, (x, y), j => by
    refine Fin.cases ?_ ?_ j
    · simpa only [fromGrid, Fin.cons_zero] using x.isLt
    · intro i
      simpa only [fromGrid, Fin.cons_succ, Function.comp_apply] using
        fromGrid_lt d (e ∘ Fin.succ) y i

/-- `fromGrid (toGrid v) = v` when each `v j < 2 ^ (e j + 1)`. -/
theorem fromGrid_toGrid : (d : ℕ) → (e : Fin d → ℕ) → (v : Fin d → ℕ) →
    (∀ j, v j < 2 ^ (e j + 1)) → fromGrid d e (toGrid d e v) = v
  | 0, _, v, _ => by ext j; exact j.elim0
  | d + 1, e, v, hv => by
    ext j
    refine Fin.cases ?_ ?_ j
    · simp only [fromGrid, toGrid, Fin.cons_zero, Nat.mod_eq_of_lt (hv 0)]
    · intro i
      simp only [fromGrid, toGrid, Fin.cons_succ]
      have h := fromGrid_toGrid d (e ∘ Fin.succ) (v ∘ Fin.succ) (fun r ↦ hv r.succ)
      exact congr_fun h i

/-- `toGrid (fromGrid g) = g` for every grid point `g`. -/
theorem toGrid_fromGrid : (d : ℕ) → (e : Fin d → ℕ) → (g : Grid d e) →
    toGrid d e (fromGrid d e g) = g
  | 0, _, () => rfl
  | d + 1, e, (x, y) => by
    simp only [toGrid, fromGrid, Fin.cons_zero]
    refine Prod.ext (Fin.ext (Nat.mod_eq_of_lt x.isLt)) ?_
    have hcomp : (Fin.cons x.val (fromGrid d (e ∘ Fin.succ) y) ∘ Fin.succ) =
        fromGrid d (e ∘ Fin.succ) y := by
      ext i; simp only [Function.comp_apply, Fin.cons_succ]
    rw [hcomp, toGrid_fromGrid d (e ∘ Fin.succ) y]

/-- Evaluate a family of `FreeM` programs across every point of `Grid d e`. -/
def mOfGrid {F : Type → Type} {β : Type} :
    (d : ℕ) → (e : Fin d → ℕ) → (Grid d e → FreeM F β) → FreeM F (Grid d e → β)
  | 0, _, f => do
    let b ← f ()
    pure fun _ ↦ b
  | d + 1, e, f => do
    let v ← List.Vector.mOfFn fun x : Fin (2 ^ (e 0 + 1)) ↦
      mOfGrid d (e ∘ Fin.succ) fun y ↦ f (x, y)
    pure fun p ↦ v.get p.1 p.2

/-- Evaluating `mOfGrid` evaluates each program pointwise. -/
theorem eval_mOfGrid {F : Type → Type} {β : Type} (oracle : {ι : Type} → F ι → ι) :
    (d : ℕ) → (e : Fin d → ℕ) → (f : Grid d e → FreeM F β) →
      (mOfGrid d e f).eval oracle = fun g ↦ (f g).eval oracle
  | 0, _, f => by
    funext ⟨⟩
    simp only [mOfGrid, FreeM.eval_bind, FreeM.eval_pure]
  | d + 1, e, f => by
    funext ⟨x, y⟩
    simp only [mOfGrid, FreeM.eval_bind, FreeM.eval_pure, FreeM.eval_mOfFn,
      List.Vector.get_ofFn, eval_mOfGrid oracle d (e ∘ Fin.succ)]

/-- Cost of `mOfGrid` is the sum of costs over `Grid d e`. -/
theorem cost_mOfGrid {F : Type → Type} {β : Type} {T : Type*} [AddCommMonoid T]
    (oracle : {ι : Type} → F ι → ι) (w : {ι : Type} → F ι → T) :
    (d : ℕ) → (e : Fin d → ℕ) → (f : Grid d e → FreeM F β) →
      (mOfGrid d e f).cost oracle w = ∑ g : Grid d e, (f g).cost oracle w
  | 0, _, f => by
    simp only [mOfGrid, FreeM.cost_bind, FreeM.cost_pure, add_zero]
    change (f ()).cost oracle w = ∑ g : Unit, (f g).cost oracle w
    exact (Fintype.sum_unique (fun g : Unit ↦ (f g).cost oracle w)).symm
  | d + 1, e, f => by
    simp only [mOfGrid, FreeM.cost_bind, FreeM.cost_pure, add_zero, FreeM.cost_mOfFn,
      cost_mOfGrid oracle w d (e ∘ Fin.succ)]
    exact (Fintype.sum_prod_type
      (fun p : Fin (2 ^ (e 0 + 1)) × Grid d (e ∘ Fin.succ) ↦ (f p).cost oracle w)).symm

/-! ### Pipelined `d`-dimensional FFT, inverse FFT, and cyclic convolution -/

section RingFFT

variable {α : Type}

/-- Pipelined `d`-dimensional radix-2 FFT built from `Cslib.Query.fft`: transforms the last `d`
axes recursively, then transforms axis `0`. -/
def mdFft : (d : ℕ) → (e : Fin d → ℕ) → (Fin d → ℕ → α) →
    (Grid d e → α) → FreeM (ArithQuery α) (Grid d e → α)
  | 0, _, _, a => pure a
  | d + 1, e, w, a => do
    let v₁ ← List.Vector.mOfFn fun x : Fin (2 ^ (e 0 + 1)) ↦
      mdFft d (e ∘ Fin.succ) (fun j ↦ w j.succ) fun y ↦ a (x, y)
    let v₂ ← mOfGrid d (e ∘ Fin.succ) fun y ↦
      Cslib.Query.fft (e 0 + 1) (w 0) fun x ↦ v₁.get x y
    pure fun p ↦ v₂ p.2 p.1

/-- Pipelined `d`-dimensional radix-2 inverse FFT built from `Cslib.Query.ifft`: inverts axis `0`
first, then inverts the remaining `d` axes recursively (exact mirror of `mdFft`). -/
def mdIfft : (d : ℕ) → (e : Fin d → ℕ) → (Fin d → ℕ → α) → (Fin d → α) →
    (Grid d e → α) → FreeM (ArithQuery α) (Grid d e → α)
  | 0, _, _, _, a => pure a
  | d + 1, e, w, nInv, a => do
    let v₁ ← mOfGrid d (e ∘ Fin.succ) fun y ↦
      Cslib.Query.ifft (e 0 + 1) (w 0) (nInv 0) fun x ↦ a (x, y)
    let v₂ ← List.Vector.mOfFn fun x : Fin (2 ^ (e 0 + 1)) ↦
      mdIfft d (e ∘ Fin.succ) (fun j ↦ w j.succ) (nInv ∘ Fin.succ) fun y ↦ v₁ y x
    pure fun p ↦ v₂.get p.1 p.2

/-- `d`-dimensional cyclic convolution via two `mdFft`s, pointwise multiplication, and `mdIfft`. -/
def mdCyclicMul (d : ℕ) (e : Fin d → ℕ) (w : Fin d → ℕ → α) (nInv : Fin d → α)
    (a b : Grid d e → α) : FreeM (ArithQuery α) (Grid d e → α) := do
  let A ← mdFft d e w a
  let B ← mdFft d e w b
  let C ← mOfGrid d e fun g ↦ doMul (A g) (B g)
  mdIfft d e w nInv C

/-- Compute all `d` twiddle tables via `FFT.powersFrom` and run `mdCyclicMul`. -/
def mdFftMul [One α] (d : ℕ) (e : Fin d → ℕ) (ω nInv : Fin d → α)
    (a b : Grid d e → α) : FreeM (ArithQuery α) (Grid d e → α) := do
  let tables ← List.Vector.mOfFn fun j : Fin d ↦ FFT.powersFrom (ω j) (2 ^ (e j)) 1
  mdCyclicMul d e (fun j k ↦ (tables.get j).getD k 1) nInv a b

/-- Exact specification of the `d`-dimensional DFT over a commutative ring. -/
def mdDft [CommRing α] : (d : ℕ) → (e : Fin d → ℕ) → (Fin d → α) →
    (Grid d e → α) → (Grid d e → α)
  | 0, _, _, a, _ => a ()
  | d + 1, e, ω, a, (x, y) =>
    Cslib.dft (ω 0) (fun x' ↦ mdDft d (e ∘ Fin.succ) (ω ∘ Fin.succ) (fun y' ↦ a (x', y')) y) x

/-- Exact specification of the `d`-dimensional cyclic convolution over a commutative ring. -/
def mdCyclicConv [CommRing α] : (d : ℕ) → (e : Fin d → ℕ) →
    (Grid d e → α) → (Grid d e → α) → (Grid d e → α)
  | 0, _, a, b, _ => a () * b ()
  | d + 1, e, a, b, (x, y) =>
    ∑ x' : Fin (2 ^ (e 0 + 1)),
      mdCyclicConv d (e ∘ Fin.succ) (fun y' ↦ a (x', y')) (fun y' ↦ b (x - x', y')) y

/-- `mdDft` commutes with finite sums of input arrays. -/
theorem mdDft_sum [CommRing α] {ι : Type*} (s : Finset ι) :
    (d : ℕ) → (e : Fin d → ℕ) → (ω : Fin d → α) → (f : ι → Grid d e → α) → (g : Grid d e) →
      mdDft d e ω (fun h ↦ ∑ i ∈ s, f i h) g = ∑ i ∈ s, mdDft d e ω (f i) g
  | 0, _, _, _, () => rfl
  | d + 1, e, ω, f, (x, y) => by
    simp only [mdDft, Cslib.dft]
    have hinner : ∀ x' : Fin (2 ^ (e 0 + 1)),
        mdDft d (e ∘ Fin.succ) (ω ∘ Fin.succ) (fun y' ↦ ∑ i ∈ s, f i (x', y')) y =
          ∑ i ∈ s, mdDft d (e ∘ Fin.succ) (ω ∘ Fin.succ) (fun y' ↦ f i (x', y')) y :=
      fun x' ↦ mdDft_sum s d (e ∘ Fin.succ) (ω ∘ Fin.succ) (fun i y' ↦ f i (x', y')) y
    simp_rw [hinner, Finset.sum_mul]
    exact Finset.sum_comm

/-- Multidimensional convolution theorem: `mdDft` turns `mdCyclicConv` into pointwise product. -/
theorem mdDft_mdCyclicConv [CommRing α] :
    (d : ℕ) → (e : Fin d → ℕ) → (ω : Fin d → α) →
      (∀ j : Fin d, (ω j) ^ (2 ^ (e j + 1)) = 1) →
      (a b : Grid d e → α) → (g : Grid d e) →
      mdDft d e ω (mdCyclicConv d e a b) g = mdDft d e ω a g * mdDft d e ω b g
  | 0, _, _, _, _, _, () => rfl
  | d + 1, e, ω, hω, a, b, (x, y) => by
    simp only [mdDft, mdCyclicConv]
    have hsum : ∀ x' : Fin (2 ^ (e 0 + 1)),
        mdDft d (e ∘ Fin.succ) (ω ∘ Fin.succ)
          (fun y' ↦ ∑ u : Fin (2 ^ (e 0 + 1)),
            mdCyclicConv d (e ∘ Fin.succ) (fun z ↦ a (u, z)) (fun z ↦ b (x' - u, z)) y') y =
        Cslib.cyclicConv
          (fun u ↦ mdDft d (e ∘ Fin.succ) (ω ∘ Fin.succ) (fun z ↦ a (u, z)) y)
          (fun v ↦ mdDft d (e ∘ Fin.succ) (ω ∘ Fin.succ) (fun z ↦ b (v, z)) y) x' := by
      intro x'
      rw [mdDft_sum Finset.univ d (e ∘ Fin.succ) (ω ∘ Fin.succ)]
      simp only [Cslib.cyclicConv]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      exact mdDft_mdCyclicConv d (e ∘ Fin.succ) (ω ∘ Fin.succ) (fun j ↦ hω j.succ) _ _ y
    have hfun : (fun x' ↦ mdDft d (e ∘ Fin.succ) (ω ∘ Fin.succ)
          (fun y' ↦ ∑ u : Fin (2 ^ (e 0 + 1)),
            mdCyclicConv d (e ∘ Fin.succ) (fun z ↦ a (u, z)) (fun z ↦ b (x' - u, z)) y') y) =
        Cslib.cyclicConv
          (fun u ↦ mdDft d (e ∘ Fin.succ) (ω ∘ Fin.succ) (fun z ↦ a (u, z)) y)
          (fun v ↦ mdDft d (e ∘ Fin.succ) (ω ∘ Fin.succ) (fun z ↦ b (v, z)) y) :=
      funext hsum
    rw [hfun]
    exact Cslib.dft_cyclicConv (hω 0) _ _ x

/-- Evaluating `mdFft` under the honest oracle computes `mdDft`. -/
theorem eval_mdFft [CommRing α] :
    (d : ℕ) → (e : Fin d → ℕ) → (ω : Fin d → α) → (w : Fin d → ℕ → α) →
      (∀ j, ∀ k < 2 ^ (e j), w j k = (ω j) ^ k) →
      (∀ j, (ω j) ^ (2 ^ (e j)) = -1) →
      (a : Grid d e → α) →
      (mdFft d e w a).eval honest = mdDft d e ω a
  | 0, _, _, _, _, _, a => by funext ⟨⟩; rfl
  | d + 1, e, ω, w, hw, hω, a => by
    funext ⟨x, y⟩
    simp only [mdFft, FreeM.eval_bind, FreeM.eval_pure, FreeM.eval_mOfFn,
      eval_mOfGrid honest d (e ∘ Fin.succ), List.Vector.get_ofFn]
    have hih : ∀ u : Fin (2 ^ (e 0 + 1)),
        (mdFft d (e ∘ Fin.succ) (fun j ↦ w j.succ) (fun z ↦ a (u, z))).eval honest =
          mdDft d (e ∘ Fin.succ) (ω ∘ Fin.succ) (fun z ↦ a (u, z)) :=
      fun u ↦ eval_mdFft d (e ∘ Fin.succ) (ω ∘ Fin.succ) (fun j ↦ w j.succ)
        (fun j ↦ hw j.succ) (fun j ↦ hω j.succ) (fun z ↦ a (u, z))
    simp_rw [hih]
    rw [Cslib.Query.eval_fft (hw 0) (hω 0)]
    rfl

/-- Evaluating `mdIfft` on `mdDft ω a` recovers `a`. -/
theorem eval_mdIfft_mdDft [CommRing α] :
    (d : ℕ) → (e : Fin d → ℕ) → (ω : Fin d → α) → (w : Fin d → ℕ → α) →
      (nInv : Fin d → α) →
      (∀ j, ∀ k < 2 ^ (e j), w j k = (ω j) ^ k) →
      (∀ j, (ω j) ^ (2 ^ (e j)) = -1) →
      (∀ j, nInv j * (2 ^ (e j + 1) : α) = 1) →
      (a : Grid d e → α) →
      (mdIfft d e w nInv (mdDft d e ω a)).eval honest = a
  | 0, _, _, _, _, _, _, _, a => by funext ⟨⟩; rfl
  | d + 1, e, ω, w, nInv, hw, hω, hn, a => by
    funext ⟨x, y⟩
    simp only [mdIfft, FreeM.eval_bind, FreeM.eval_pure, FreeM.eval_mOfFn,
      eval_mOfGrid honest d (e ∘ Fin.succ), List.Vector.get_ofFn]
    have haxis0 : ∀ z : Grid d (e ∘ Fin.succ),
        (Cslib.Query.ifft (e 0 + 1) (w 0) (nInv 0) (fun u ↦ mdDft (d + 1) e ω a (u, z))).eval
          honest = fun u ↦ mdDft d (e ∘ Fin.succ) (ω ∘ Fin.succ) (fun y' ↦ a (u, y')) z := by
      intro z
      exact Cslib.Query.eval_ifft_dft (hw 0) (hω 0) (hn 0)
        (fun u ↦ mdDft d (e ∘ Fin.succ) (ω ∘ Fin.succ) (fun y' ↦ a (u, y')) z)
    simp_rw [haxis0]
    have hih := eval_mdIfft_mdDft d (e ∘ Fin.succ) (ω ∘ Fin.succ) (fun j ↦ w j.succ)
      (nInv ∘ Fin.succ) (fun j ↦ hw j.succ) (fun j ↦ hω j.succ) (fun j ↦ hn j.succ)
      (fun z ↦ a (x, z))
    exact congr_fun hih y

/-- Evaluating `mdCyclicMul` under the honest oracle computes `mdCyclicConv`. -/
theorem eval_mdCyclicMul [CommRing α] (d : ℕ) (e : Fin d → ℕ) (ω : Fin d → α)
    (w : Fin d → ℕ → α) (nInv : Fin d → α)
    (hw : ∀ j, ∀ k < 2 ^ (e j), w j k = (ω j) ^ k)
    (hω : ∀ j, (ω j) ^ (2 ^ (e j)) = -1)
    (hn : ∀ j, nInv j * (2 ^ (e j + 1) : α) = 1)
    (a b : Grid d e → α) :
    (mdCyclicMul d e w nInv a b).eval honest = mdCyclicConv d e a b := by
  have hω1 : ∀ j, (ω j) ^ (2 ^ (e j + 1)) = 1 :=
    fun j ↦ (IsPrincipalRoot.of_pow_two_pow_eq_neg_one (hω j)).pow_eq_one
  simp only [mdCyclicMul, FreeM.eval_bind, eval_mdFft d e ω w hw hω,
    eval_mOfGrid honest d e]
  have hprod : (fun g ↦ (doMul (mdDft d e ω a g) (mdDft d e ω b g) :
      FreeM (ArithQuery α) α).eval honest) = mdDft d e ω (mdCyclicConv d e a b) := by
    funext g
    exact (mdDft_mdCyclicConv d e ω hω1 a b g).symm
  rw [hprod]
  exact eval_mdIfft_mdDft d e ω w nInv hw hω hn (mdCyclicConv d e a b)

/-- Evaluating `mdFftMul` under the honest oracle computes `mdCyclicConv`. -/
theorem eval_mdFftMul [CommRing α] (d : ℕ) (e : Fin d → ℕ) (ω nInv : Fin d → α)
    (hω : ∀ j, (ω j) ^ (2 ^ (e j)) = -1)
    (hn : ∀ j, nInv j * (2 ^ (e j + 1) : α) = 1)
    (a b : Grid d e → α) :
    (mdFftMul d e ω nInv a b).eval honest = mdCyclicConv d e a b := by
  simp only [mdFftMul, FreeM.eval_bind, FreeM.eval_mOfFn, List.Vector.get_ofFn]
  refine eval_mdCyclicMul d e ω _ nInv (fun j k hk ↦ ?_) hω hn a b
  have hlen := FFT.length_eval_powersFrom (fun {ι} ↦ (honest : ArithQuery α ι → ι))
    (ω j) (2 ^ (e j)) 1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    FFT.getElem_eval_powersFrom, one_mul]

/-! ### Exact arithmetic query complexity of multidimensional FFT -/

/-- Exact weighted cost of `mdFft`. -/
theorem cost_mdFft (oracle : {ι : Type} → ArithQuery α ι → ι) (c_add c_mul : ℕ) :
    (d : ℕ) → (e : Fin d → ℕ) → (w : Fin d → ℕ → α) → (a : Grid d e → α) →
      (mdFft d e w a).cost oracle (weight c_add c_mul) =
        c_mul * (gridSize d e / 2 * ∑ j : Fin d, (e j + 1)) +
          c_add * (gridSize d e * ∑ j : Fin d, (e j + 1))
  | 0, _, _, _ => by
    simp only [mdFft, FreeM.cost_pure, Fin.sum_univ_zero, mul_zero, add_zero]
  | d + 1, e, w, a => by
    simp only [mdFft, FreeM.cost_bind, FreeM.cost_pure, add_zero, FreeM.cost_mOfFn,
      cost_mOfGrid oracle (weight c_add c_mul) d (e ∘ Fin.succ),
      cost_mdFft oracle c_add c_mul d (e ∘ Fin.succ), Cslib.Query.cost_fft,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, card_grid, smul_eq_mul,
      Function.comp_apply]
    have hgs : gridSize (d + 1) e = 2 ^ (e 0 + 1) * gridSize d (e ∘ Fin.succ) := by
      simp only [gridSize, Fin.prod_univ_succ, Function.comp_apply]
    have hsum : ∑ j : Fin (d + 1), (e j + 1) =
        (e 0 + 1) + ∑ j : Fin d, (e j.succ + 1) := Fin.sum_univ_succ _
    have hdiv0 : 2 ^ (e 0 + 1) / 2 = 2 ^ (e 0) := by
      rw [pow_succ', Nat.mul_div_cancel_left _ two_pos]
    have hdivgs : gridSize (d + 1) e / 2 = 2 ^ (e 0) * gridSize d (e ∘ Fin.succ) := by
      rw [hgs, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ two_pos]
    rw [hsum, hdiv0, hdivgs, hgs]
    cases d with
    | zero =>
      simp only [Fin.sum_univ_zero, mul_zero, add_zero, zero_add]
      ring
    | succ d' =>
      have heven : 2 ∣ gridSize (d' + 1) (e ∘ Fin.succ) := by
        simp only [gridSize, Fin.prod_univ_succ, Function.comp_apply, pow_succ']
        exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) _
      have hdiv_tail : 2 ^ (e 0 + 1) * (gridSize (d' + 1) (e ∘ Fin.succ) / 2) =
          2 ^ (e 0) * gridSize (d' + 1) (e ∘ Fin.succ) := by
        obtain ⟨m, hm⟩ := heven
        rw [hm, Nat.mul_div_cancel_left _ two_pos, pow_succ']
        ring
      have hstep : 2 ^ (e 0 + 1) *
            (c_mul * (gridSize (d' + 1) (e ∘ Fin.succ) / 2 *
              ∑ j : Fin (d' + 1), (e j.succ + 1)) +
              c_add * (gridSize (d' + 1) (e ∘ Fin.succ) *
                ∑ j : Fin (d' + 1), (e j.succ + 1))) =
          c_mul * (2 ^ (e 0) * gridSize (d' + 1) (e ∘ Fin.succ) *
            ∑ j : Fin (d' + 1), (e j.succ + 1)) +
          c_add * (2 ^ (e 0 + 1) * gridSize (d' + 1) (e ∘ Fin.succ) *
            ∑ j : Fin (d' + 1), (e j.succ + 1)) := by
        calc 2 ^ (e 0 + 1) *
              (c_mul * (gridSize (d' + 1) (e ∘ Fin.succ) / 2 *
                ∑ j : Fin (d' + 1), (e j.succ + 1)) +
                c_add * (gridSize (d' + 1) (e ∘ Fin.succ) *
                  ∑ j : Fin (d' + 1), (e j.succ + 1)))
            = c_mul * ((2 ^ (e 0 + 1) * (gridSize (d' + 1) (e ∘ Fin.succ) / 2)) *
                ∑ j : Fin (d' + 1), (e j.succ + 1)) +
              c_add * (2 ^ (e 0 + 1) * gridSize (d' + 1) (e ∘ Fin.succ) *
                ∑ j : Fin (d' + 1), (e j.succ + 1)) := by ring
          _ = c_mul * (2 ^ (e 0) * gridSize (d' + 1) (e ∘ Fin.succ) *
                ∑ j : Fin (d' + 1), (e j.succ + 1)) +
              c_add * (2 ^ (e 0 + 1) * gridSize (d' + 1) (e ∘ Fin.succ) *
                ∑ j : Fin (d' + 1), (e j.succ + 1)) := by rw [hdiv_tail]
      rw [hstep]
      ring

/-- Exact weighted cost of `mdIfft`. -/
theorem cost_mdIfft (oracle : {ι : Type} → ArithQuery α ι → ι) (c_add c_mul : ℕ) :
    (d : ℕ) → (e : Fin d → ℕ) → (w : Fin d → ℕ → α) → (nInv : Fin d → α) →
      (a : Grid d e → α) →
      (mdIfft d e w nInv a).cost oracle (weight c_add c_mul) =
        c_mul * (gridSize d e / 2 * ∑ j : Fin d, (e j + 1) + d * gridSize d e) +
          c_add * (gridSize d e * ∑ j : Fin d, (e j + 1))
  | 0, _, _, _, _ => by
    simp only [mdIfft, FreeM.cost_pure, Fin.sum_univ_zero, mul_zero, zero_mul, add_zero]
  | d + 1, e, w, nInv, a => by
    simp only [mdIfft, FreeM.cost_bind, FreeM.cost_pure, add_zero, FreeM.cost_mOfFn,
      cost_mOfGrid oracle (weight c_add c_mul) d (e ∘ Fin.succ),
      cost_mdIfft oracle c_add c_mul d (e ∘ Fin.succ), Cslib.Query.cost_ifft,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, card_grid, smul_eq_mul,
      Function.comp_apply]
    have hgs : gridSize (d + 1) e = 2 ^ (e 0 + 1) * gridSize d (e ∘ Fin.succ) := by
      simp only [gridSize, Fin.prod_univ_succ, Function.comp_apply]
    have hsum : ∑ j : Fin (d + 1), (e j + 1) =
        (e 0 + 1) + ∑ j : Fin d, (e j.succ + 1) := Fin.sum_univ_succ _
    have hdiv0 : 2 ^ (e 0 + 1) / 2 = 2 ^ (e 0) := by
      rw [pow_succ', Nat.mul_div_cancel_left _ two_pos]
    have hdivgs : gridSize (d + 1) e / 2 = 2 ^ (e 0) * gridSize d (e ∘ Fin.succ) := by
      rw [hgs, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ two_pos]
    rw [hsum, hdiv0, hdivgs, hgs]
    cases d with
    | zero =>
      simp only [Fin.sum_univ_zero, mul_zero, zero_mul, add_zero, zero_add]
      ring
    | succ d' =>
      have heven : 2 ∣ gridSize (d' + 1) (e ∘ Fin.succ) := by
        simp only [gridSize, Fin.prod_univ_succ, Function.comp_apply, pow_succ']
        exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) _
      have hdiv_tail : 2 ^ (e 0 + 1) * (gridSize (d' + 1) (e ∘ Fin.succ) / 2) =
          2 ^ (e 0) * gridSize (d' + 1) (e ∘ Fin.succ) := by
        obtain ⟨m, hm⟩ := heven
        rw [hm, Nat.mul_div_cancel_left _ two_pos, pow_succ']
        ring
      have hstep : 2 ^ (e 0 + 1) *
            (c_mul * (gridSize (d' + 1) (e ∘ Fin.succ) / 2 *
              ∑ j : Fin (d' + 1), (e j.succ + 1) +
              (d' + 1) * gridSize (d' + 1) (e ∘ Fin.succ)) +
              c_add * (gridSize (d' + 1) (e ∘ Fin.succ) *
                ∑ j : Fin (d' + 1), (e j.succ + 1))) =
          c_mul * (2 ^ (e 0) * gridSize (d' + 1) (e ∘ Fin.succ) *
            ∑ j : Fin (d' + 1), (e j.succ + 1) +
            (d' + 1) * (2 ^ (e 0 + 1) * gridSize (d' + 1) (e ∘ Fin.succ))) +
          c_add * (2 ^ (e 0 + 1) * gridSize (d' + 1) (e ∘ Fin.succ) *
            ∑ j : Fin (d' + 1), (e j.succ + 1)) := by
        calc 2 ^ (e 0 + 1) *
              (c_mul * (gridSize (d' + 1) (e ∘ Fin.succ) / 2 *
                ∑ j : Fin (d' + 1), (e j.succ + 1) +
                (d' + 1) * gridSize (d' + 1) (e ∘ Fin.succ)) +
                c_add * (gridSize (d' + 1) (e ∘ Fin.succ) *
                  ∑ j : Fin (d' + 1), (e j.succ + 1)))
            = c_mul * ((2 ^ (e 0 + 1) * (gridSize (d' + 1) (e ∘ Fin.succ) / 2)) *
                ∑ j : Fin (d' + 1), (e j.succ + 1) +
                (d' + 1) * (2 ^ (e 0 + 1) * gridSize (d' + 1) (e ∘ Fin.succ))) +
              c_add * (2 ^ (e 0 + 1) * gridSize (d' + 1) (e ∘ Fin.succ) *
                ∑ j : Fin (d' + 1), (e j.succ + 1)) := by ring
          _ = c_mul * (2 ^ (e 0) * gridSize (d' + 1) (e ∘ Fin.succ) *
                ∑ j : Fin (d' + 1), (e j.succ + 1) +
                (d' + 1) * (2 ^ (e 0 + 1) * gridSize (d' + 1) (e ∘ Fin.succ))) +
              c_add * (2 ^ (e 0 + 1) * gridSize (d' + 1) (e ∘ Fin.succ) *
                ∑ j : Fin (d' + 1), (e j.succ + 1)) := by rw [hdiv_tail]
      rw [hstep]
      ring

/-- Upper bound on the total arithmetic queries of `mdFftMul`:
for `d ≥ 1`, at most `9 * gridSize d e * ∑ j, (e j + 1)`. -/
theorem countQueries_mdFftMul_le [One α] (oracle : {ι : Type} → ArithQuery α ι → ι)
    {d : ℕ} (hd : 1 ≤ d) (e : Fin d → ℕ) (ω nInv : Fin d → α) (a b : Grid d e → α) :
    (mdFftMul d e ω nInv a b).countQueries oracle ≤
      9 * gridSize d e * ∑ j : Fin d, (e j + 1) := by
  rw [ArithQuery.countQueries_eq_cost_weight_one]
  simp only [mdFftMul, mdCyclicMul, FreeM.cost_bind, FreeM.cost_mOfFn,
    cost_mdFft, cost_mdIfft, cost_mOfGrid oracle (weight 1 1) d e, doMul,
    FreeM.cost_lift, weight, one_mul, Finset.sum_const, Finset.card_univ, card_grid, smul_eq_mul,
    mul_one]
  have htwiddle : ∑ j : Fin d,
      (FFT.powersFrom (ω j) (2 ^ (e j)) 1).cost oracle (weight 1 1) ≤ d * gridSize d e := by
    calc ∑ j : Fin d, (FFT.powersFrom (ω j) (2 ^ (e j)) 1).cost oracle (weight 1 1)
        = ∑ j : Fin d, (2 ^ (e j) - 1) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h1 : 2 ^ (e j) = (2 ^ (e j) - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
          conv_lhs => rw [h1]
          rw [FFT.cost_powersFrom, one_mul]
      _ ≤ ∑ _j : Fin d, gridSize d e := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hle : 2 ^ (e j) - 1 ≤ 2 ^ (e j + 1) := by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.le_succ (e j))
            omega
          have hprod : 2 ^ (e j + 1) ≤ gridSize d e := by
            simp only [gridSize]
            exact Finset.single_le_prod (f := fun i : Fin d ↦ 2 ^ (e i + 1))
              (fun _ _ ↦ Nat.one_le_two_pow) (Finset.mem_univ j)
          exact hle.trans hprod
      _ = d * gridSize d e := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hd_le_sum : d ≤ ∑ j : Fin d, (e j + 1) := by
    calc d = ∑ _j : Fin d, 1 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
      _ ≤ ∑ j : Fin d, (e j + 1) := Finset.sum_le_sum fun j _ ↦ Nat.le_add_left 1 (e j)
  have hdiv_le : gridSize d e / 2 ≤ gridSize d e := Nat.div_le_self _ _
  have hsum_pos : 1 ≤ ∑ j : Fin d, (e j + 1) := hd.trans hd_le_sum
  have h1 : gridSize d e ≤ gridSize d e * ∑ j : Fin d, (e j + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have h2 : d * gridSize d e ≤ gridSize d e * ∑ j : Fin d, (e j + 1) := by
    rw [mul_comm d]
    exact Nat.mul_le_mul_left _ hd_le_sum
  have h3 : gridSize d e / 2 * ∑ j : Fin d, (e j + 1) ≤
      gridSize d e * ∑ j : Fin d, (e j + 1) :=
    Nat.mul_le_mul_right _ hdiv_le
  have h9 : 9 * gridSize d e * ∑ j : Fin d, (e j + 1) =
      9 * (gridSize d e * ∑ j : Fin d, (e j + 1)) := by ring
  omega

end RingFFT

/-! ### Exact non-wrapping convolution on `box B` over `ℂ` -/

/-- Complex primitive `2 ^ (e + 1)`-th root of unity `exp(2 π i / 2 ^ (e + 1))`. -/
noncomputable def complexRoot (e : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (2 ^ (e + 1) : ℂ))

/-- `(complexRoot e) ^ (2 ^ e) = -1`. -/
theorem complexRoot_pow_neg_one (e : ℕ) : (complexRoot e) ^ (2 ^ e) = -1 := by
  rw [complexRoot, ← Complex.exp_nat_mul]
  have hne : (2 : ℂ) ^ e ≠ 0 := pow_ne_zero e (by norm_num)
  have harg : ((2 ^ e : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / (2 ^ (e + 1) : ℂ)) =
      ↑Real.pi * Complex.I := by
    push_cast
    rw [pow_succ']
    field_simp
  rw [harg, Complex.exp_pi_mul_I]

/-- Inverse of `2 ^ (e + 1)` in `ℂ`. -/
noncomputable def complexInv (e : ℕ) : ℂ := ((2 ^ (e + 1) : ℂ))⁻¹

/-- `complexInv e * 2 ^ (e + 1) = 1`. -/
theorem complexInv_mul_two_pow (e : ℕ) : complexInv e * (2 ^ (e + 1) : ℂ) = 1 :=
  inv_mul_cancel₀ (pow_ne_zero (e + 1) (by norm_num))

/-- Log-half-length exponent `e = ⌊log₂(2b + 1)⌋` ensuring `2b < 2 ^ (e + 1) ≤ 4(b + 1)`. -/
@[expose] def fftExp (b : ℕ) : ℕ := Nat.log 2 (2 * b + 1)

/-- Strict non-wraparound bound `2 * b < 2 ^ (fftExp b + 1)`. -/
theorem two_mul_lt_two_pow_fftExp_succ (b : ℕ) : 2 * b < 2 ^ (fftExp b + 1) := by
  have h := Nat.lt_pow_succ_log_self one_lt_two (2 * b + 1)
  exact lt_of_lt_of_le (Nat.lt_succ_self (2 * b)) h.le

/-- Size upper bound `2 ^ (fftExp b + 1) ≤ 4 * (b + 1)`. -/
theorem two_pow_fftExp_succ_le (b : ℕ) : 2 ^ (fftExp b + 1) ≤ 4 * (b + 1) := by
  have h := Nat.pow_log_le_self 2 (by omega : 2 * b + 1 ≠ 0)
  simp only [fftExp, pow_succ']
  omega

/-- Exponent upper bound `fftExp b + 1 ≤ Nat.log 2 (b + 1) + 2`. -/
theorem fftExp_succ_le (b : ℕ) : fftExp b + 1 ≤ Nat.log 2 (b + 1) + 2 := by
  have h1 : Nat.log 2 (2 * b + 1) ≤ Nat.log 2 (2 * (b + 1)) :=
    Nat.log_mono_right (by omega)
  have h2 : Nat.log 2 (2 * (b + 1)) = Nat.log 2 (b + 1) + 1 := by
    rw [mul_comm, Nat.log_mul_base one_lt_two (by omega)]
  simp only [fftExp]
  omega

/-- Indicator array on `Grid d e` for a finite set `S` restricted to `box B`. -/
@[expose] noncomputable def boxIndicator {d : ℕ} (B : Fin d → ℕ) (e : Fin d → ℕ)
    (S : Finset (Fin d → ℕ)) (g : Grid d e) : ℂ :=
  if fromGrid d e g ∈ insert 0 S ∧ ∀ j, fromGrid d e g j ≤ B j then 1 else 0

/-- `mdCyclicConv` with zero left factor vanishes. -/
private theorem mdCyclicConv_zero_left :
    (d' : ℕ) → (e' : Fin d' → ℕ) → (f : Grid d' e' → ℂ) → (g : Grid d' e') →
      mdCyclicConv d' e' 0 f g = 0
  | 0, _, _, _ => by change (0 : ℂ) * _ = 0; ring
  | d' + 1, e', f, (_, b) => by
    simp only [mdCyclicConv]
    exact Finset.sum_eq_zero fun _ _ ↦ mdCyclicConv_zero_left d' (e' ∘ Fin.succ) _ b

/-- `mdCyclicConv` with zero right factor vanishes. -/
private theorem mdCyclicConv_zero_right :
    (d' : ℕ) → (e' : Fin d' → ℕ) → (f : Grid d' e' → ℂ) → (g : Grid d' e') →
      mdCyclicConv d' e' f 0 g = 0
  | 0, _, _, _ => by change _ * (0 : ℂ) = 0; ring
  | d' + 1, e', f, (_, b) => by
    simp only [mdCyclicConv]
    exact Finset.sum_eq_zero fun _ _ ↦ mdCyclicConv_zero_right d' (e' ∘ Fin.succ) _ b

/-- Exact count formula for `mdCyclicConv` of two `boxIndicator` arrays when
`2 * B j < 2 ^ (e j + 1)`. -/
private theorem mdCyclicConv_indicator_eq_card :
    (d : ℕ) → (B e : Fin d → ℕ) → (∀ j, 2 * B j < 2 ^ (e j + 1)) →
    (A₁ A₂ : Finset (Fin d → ℕ)) →
    (v : Fin d → ℕ) → (∀ j, v j ≤ B j) →
    mdCyclicConv d e
      (fun g ↦ if fromGrid d e g ∈ A₁ ∧ ∀ j, fromGrid d e g j ≤ B j then (1 : ℂ) else 0)
      (fun g ↦ if fromGrid d e g ∈ A₂ ∧ ∀ j, fromGrid d e g j ≤ B j then (1 : ℂ) else 0)
      (toGrid d e v) =
      (((A₁.filter (fun x ↦ ∀ j, x j ≤ B j) ×ˢ A₂.filter (fun y ↦ ∀ j, y j ≤ B j)).filter
        (fun p ↦ p.1 + p.2 = v)).card : ℂ)
  | 0, B, _, _, A₁, A₂, v, _ => by
    have hv0 : v = Fin.elim0 := by ext j; exact j.elim0
    subst hv0
    simp only [mdCyclicConv, fromGrid]
    have huniq : ∀ x : Fin 0 → ℕ, x = Fin.elim0 := fun x ↦ by ext j; exact j.elim0
    by_cases h1 : Fin.elim0 ∈ A₁ <;> by_cases h2 : Fin.elim0 ∈ A₂
    · have hcard : ((A₁.filter (fun x ↦ ∀ j, x j ≤ B j) ×ˢ
          A₂.filter (fun y ↦ ∀ j, y j ≤ B j)).filter (fun p ↦ p.1 + p.2 = Fin.elim0)).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨(Fin.elim0, Fin.elim0), ?_⟩
        ext ⟨x, y⟩
        simp only [mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
        exact ⟨fun _ ↦ ⟨huniq x, huniq y⟩, fun ⟨hx, hy⟩ ↦ by
          subst hx; subst hy
          exact ⟨⟨⟨h1, fun j ↦ j.elim0⟩, ⟨h2, fun j ↦ j.elim0⟩⟩, huniq _⟩⟩
      rw [hcard]
      simp only [h1, h2, IsEmpty.forall_iff, and_self, ↓reduceIte, mul_one, Nat.cast_one]
    · have hcard : ((A₁.filter (fun x ↦ ∀ j, x j ≤ B j) ×ˢ
          A₂.filter (fun y ↦ ∀ j, y j ≤ B j)).filter (fun p ↦ p.1 + p.2 = Fin.elim0)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨x, y⟩ hxy
        exfalso
        rw [mem_product, mem_filter, mem_filter] at hxy
        exact h2 (huniq y ▸ hxy.2.1)
      rw [hcard]
      simp only [h1, h2, IsEmpty.forall_iff, and_self, false_and, ↓reduceIte, mul_zero,
        Nat.cast_zero]
    · have hcard : ((A₁.filter (fun x ↦ ∀ j, x j ≤ B j) ×ˢ
          A₂.filter (fun y ↦ ∀ j, y j ≤ B j)).filter (fun p ↦ p.1 + p.2 = Fin.elim0)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨x, y⟩ hxy
        exfalso
        rw [mem_product, mem_filter, mem_filter] at hxy
        exact h1 (huniq x ▸ hxy.1.1)
      rw [hcard]
      simp only [h1, h2, IsEmpty.forall_iff, and_self, false_and, ↓reduceIte, zero_mul,
        Nat.cast_zero]
    · have hcard : ((A₁.filter (fun x ↦ ∀ j, x j ≤ B j) ×ˢ
          A₂.filter (fun y ↦ ∀ j, y j ≤ B j)).filter (fun p ↦ p.1 + p.2 = Fin.elim0)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨x, y⟩ hxy
        exfalso
        rw [mem_product, mem_filter, mem_filter] at hxy
        exact h1 (huniq x ▸ hxy.1.1)
      rw [hcard]
      simp only [h1, h2, IsEmpty.forall_iff, false_and, ↓reduceIte, zero_mul, Nat.cast_zero]
  | d + 1, B, e, hBe, A₁, A₂, v, hvB => by
    classical
    simp only [mdCyclicConv, toGrid]
    set N₀ := 2 ^ (e 0 + 1)
    have hv0_lt : v 0 < N₀ := lt_of_le_of_lt (hvB 0) (by have := hBe 0; omega)
    set x₀ : Fin N₀ := ⟨v 0 % N₀, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    have hx₀_val : x₀.val = v 0 := Nat.mod_eq_of_lt hv0_lt
    let slice₁ (u : Fin N₀) : Finset (Fin d → ℕ) :=
      (A₁.filter fun x ↦ x 0 = u.val).image fun x ↦ x ∘ Fin.succ
    let slice₂ (w : Fin N₀) : Finset (Fin d → ℕ) :=
      (A₂.filter fun y ↦ y 0 = w.val).image fun y ↦ y ∘ Fin.succ
    have hterm : ∀ u : Fin N₀,
        mdCyclicConv d (e ∘ Fin.succ)
          (fun y' ↦ if fromGrid (d + 1) e (u, y') ∈ A₁ ∧
              ∀ j, fromGrid (d + 1) e (u, y') j ≤ B j then (1 : ℂ) else 0)
          (fun y' ↦ if fromGrid (d + 1) e (x₀ - u, y') ∈ A₂ ∧
              ∀ j, fromGrid (d + 1) e (x₀ - u, y') j ≤ B j then (1 : ℂ) else 0)
          (toGrid d (e ∘ Fin.succ) (v ∘ Fin.succ)) =
        if u.val ≤ v 0 then
          (((slice₁ u).filter (fun x ↦ ∀ j, x j ≤ B j.succ) ×ˢ
            (slice₂ (x₀ - u)).filter (fun y ↦ ∀ j, y j ≤ B j.succ)).filter
              (fun p ↦ p.1 + p.2 = v ∘ Fin.succ)).card
        else 0 := by
      intro u
      by_cases hu : u.val ≤ v 0
      · simp only [hu, ↓reduceIte]
        have huB : u.val ≤ B 0 := hu.trans (hvB 0)
        have hsub_val : (x₀ - u).val = v 0 - u.val := by
          rw [Fin.val_sub, hx₀_val]
          have : N₀ - u.val + v 0 = N₀ + (v 0 - u.val) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hsubB : (x₀ - u).val ≤ B 0 := by have := hvB 0; omega
        have hf1 : ∀ y' : Grid d (e ∘ Fin.succ),
            (fromGrid (d + 1) e (u, y') ∈ A₁ ∧ ∀ j, fromGrid (d + 1) e (u, y') j ≤ B j) ↔
            (fromGrid d (e ∘ Fin.succ) y' ∈ slice₁ u ∧
              ∀ j, fromGrid d (e ∘ Fin.succ) y' j ≤ B j.succ) := by
          intro y'
          constructor
          · rintro ⟨hmem, hle⟩
            refine ⟨mem_image.mpr ⟨fromGrid (d + 1) e (u, y'),
              mem_filter.mpr ⟨hmem, rfl⟩, ?_⟩, fun j ↦ hle j.succ⟩
            ext i; rfl
          · rintro ⟨hmem, hle⟩
            obtain ⟨x, hx, hxeq⟩ := mem_image.mp hmem
            obtain ⟨hxA, hx0⟩ := mem_filter.mp hx
            have hcons : fromGrid (d + 1) e (u, y') = x := by
              ext j
              refine Fin.cases ?_ ?_ j
              · exact hx0.symm
              · intro i; exact congr_fun hxeq.symm i
            refine ⟨hcons ▸ hxA, fun j ↦ Fin.cases ?_ ?_ j⟩
            · exact huB
            · exact hle
        have hf2 : ∀ y' : Grid d (e ∘ Fin.succ),
            (fromGrid (d + 1) e (x₀ - u, y') ∈ A₂ ∧
              ∀ j, fromGrid (d + 1) e (x₀ - u, y') j ≤ B j) ↔
            (fromGrid d (e ∘ Fin.succ) y' ∈ slice₂ (x₀ - u) ∧
              ∀ j, fromGrid d (e ∘ Fin.succ) y' j ≤ B j.succ) := by
          intro y'
          constructor
          · rintro ⟨hmem, hle⟩
            refine ⟨mem_image.mpr ⟨fromGrid (d + 1) e (x₀ - u, y'),
              mem_filter.mpr ⟨hmem, rfl⟩, ?_⟩, fun j ↦ hle j.succ⟩
            ext i; rfl
          · rintro ⟨hmem, hle⟩
            obtain ⟨x, hx, hxeq⟩ := mem_image.mp hmem
            obtain ⟨hxA, hx0⟩ := mem_filter.mp hx
            have hcons : fromGrid (d + 1) e (x₀ - u, y') = x := by
              ext j
              refine Fin.cases ?_ ?_ j
              · exact hx0.symm
              · intro i; exact congr_fun hxeq.symm i
            refine ⟨hcons ▸ hxA, fun j ↦ Fin.cases ?_ ?_ j⟩
            · exact hsubB
            · exact hle
        simp_rw [hf1, hf2]
        exact mdCyclicConv_indicator_eq_card d (B ∘ Fin.succ) (e ∘ Fin.succ)
          (fun j ↦ hBe j.succ) (slice₁ u) (slice₂ (x₀ - u)) (v ∘ Fin.succ) (fun j ↦ hvB j.succ)
      · simp only [hu, ↓reduceIte, Nat.cast_zero]
        by_cases huB : B 0 < u.val
        · have hzero : (fun y' : Grid d (e ∘ Fin.succ) ↦
              if fromGrid (d + 1) e (u, y') ∈ A₁ ∧
                ∀ j, fromGrid (d + 1) e (u, y') j ≤ B j then (1 : ℂ) else 0) = 0 := by
            funext y'
            have hnot : ¬ (∀ j, fromGrid (d + 1) e (u, y') j ≤ B j) := fun h ↦ by
              have := h 0; simp only [fromGrid, Fin.cons_zero] at this; omega
            simp only [hnot, and_false, ↓reduceIte, Pi.zero_apply]
          rw [hzero]
          exact mdCyclicConv_zero_left d (e ∘ Fin.succ) _ _
        · have hsub_gt : B 0 < (x₀ - u).val := by
            rw [Fin.val_sub, hx₀_val]
            have hlt : N₀ - u.val + v 0 < N₀ := by omega
            rw [Nat.mod_eq_of_lt hlt]
            have := hBe 0
            omega
          have hzero : (fun y' : Grid d (e ∘ Fin.succ) ↦
              if fromGrid (d + 1) e (x₀ - u, y') ∈ A₂ ∧
                ∀ j, fromGrid (d + 1) e (x₀ - u, y') j ≤ B j then (1 : ℂ) else 0) = 0 := by
            funext y'
            have hnot : ¬ (∀ j, fromGrid (d + 1) e (x₀ - u, y') j ≤ B j) := fun h ↦ by
              have := h 0; simp only [fromGrid, Fin.cons_zero] at this; omega
            simp only [hnot, and_false, ↓reduceIte, Pi.zero_apply]
          rw [hzero]
          exact mdCyclicConv_zero_right d (e ∘ Fin.succ) _ _
    simp_rw [hterm]
    rw [← Nat.cast_sum]
    congr 1
    let S := (A₁.filter (fun x ↦ ∀ j, x j ≤ B j) ×ˢ A₂.filter (fun y ↦ ∀ j, y j ≤ B j)).filter
      (fun p ↦ p.1 + p.2 = v)
    have hpart : S.card = ∑ u : Fin N₀, (S.filter fun p ↦ p.1 0 = u.val).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        constructor
        · intro hp
          have hle : p.1 0 < N₀ := by
            have hpB := (mem_filter.mp (mem_product.mp (mem_filter.mp hp).1).1).2 0
            have := hBe 0; omega
          exact ⟨⟨p.1 0, hle⟩, hp, rfl⟩
        · rintro ⟨_, hp, _⟩; exact hp
      · intro u _ w _ huw
        change Disjoint (S.filter fun p ↦ p.1 0 = u.val) (S.filter fun p ↦ p.1 0 = w.val)
        rw [Finset.disjoint_left]
        intro p hpu hpw
        rw [mem_filter] at hpu hpw
        exact huw (Fin.ext (hpu.2.symm.trans hpw.2))
    rw [hpart]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u.val ≤ v 0
    · simp only [hu, ↓reduceIte]
      have hsub_val : (x₀ - u).val = v 0 - u.val := by
        rw [Fin.val_sub, hx₀_val]
        have : N₀ - u.val + v 0 = N₀ + (v 0 - u.val) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      refine Finset.card_bij (fun p _ ↦ (Fin.cons u.val p.1, Fin.cons (v 0 - u.val) p.2))
        ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp
        simp only [S, mem_filter, mem_product] at hp ⊢
        obtain ⟨⟨⟨haS, haB⟩, ⟨hbS, hbB⟩⟩, hab⟩ := hp
        obtain ⟨x, hx, rfl⟩ := mem_image.mp haS
        obtain ⟨hxA, hx0⟩ := mem_filter.mp hx
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hbS
        obtain ⟨hyA, hy0⟩ := mem_filter.mp hy
        have hcons_x : Fin.cons u.val (x ∘ Fin.succ) = x := by
          ext j; refine Fin.cases ?_ (fun _ ↦ rfl) j; exact hx0.symm
        have hcons_y : Fin.cons (v 0 - u.val) (y ∘ Fin.succ) = y := by
          ext j; refine Fin.cases ?_ (fun _ ↦ rfl) j
          simp only [Fin.cons_zero, hy0, hsub_val]
        rw [hcons_x, hcons_y]
        refine ⟨⟨⟨⟨hxA, fun j ↦ Fin.cases (by rw [hx0]; exact hu.trans (hvB 0)) haB j⟩,
          ⟨hyA, fun j ↦ Fin.cases (by rw [hy0, hsub_val]; have := hvB 0; omega) hbB j⟩⟩,
          ?_⟩, hx0⟩
        ext j
        refine Fin.cases ?_ ?_ j
        · simp only [Pi.add_apply, hx0, hy0, hsub_val]; omega
        · intro i; exact congr_fun hab i
      · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        ext i
        · exact congr_arg (fun f ↦ f i.succ) heq.1
        · exact congr_arg (fun f ↦ f i.succ) heq.2
      · rintro ⟨x, y⟩ hp
        simp only [S, mem_filter, mem_product] at hp
        obtain ⟨⟨⟨⟨hxA, hxB⟩, ⟨hyA, hyB⟩⟩, hxy⟩, hx0⟩ := hp
        have hy0 : y 0 = (x₀ - u).val := by
          have h0 := congr_fun hxy 0
          simp only [Pi.add_apply] at h0
          omega
        refine ⟨(x ∘ Fin.succ, y ∘ Fin.succ), ?_, ?_⟩
        · simp only [mem_filter, mem_product]
          refine ⟨⟨⟨mem_image.mpr ⟨x, mem_filter.mpr ⟨hxA, hx0⟩, rfl⟩, fun j ↦ hxB j.succ⟩,
            ⟨mem_image.mpr ⟨y, mem_filter.mpr ⟨hyA, hy0⟩, rfl⟩, fun j ↦ hyB j.succ⟩⟩, ?_⟩
          ext j; exact congr_fun hxy j.succ
        · simp only [Prod.mk.injEq]
          constructor
          · ext j; refine Fin.cases (by simp only [Fin.cons_zero, hx0]) (fun _ ↦ rfl) j
          · ext j
            refine Fin.cases (by simp only [Fin.cons_zero, hy0, hsub_val]) (fun _ ↦ rfl) j
    · simp only [hu, ↓reduceIte]
      symm
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨x, y⟩ hp hx0
      simp only [S, mem_filter] at hp
      have h0 := congr_fun hp.2 0
      simp only [Pi.add_apply] at h0
      dsimp only at hx0
      omega

/-- Multidimensional FFT capped sumset program `S ⊕_B T` in `FreeM (ArithQuery ℂ)`. -/
noncomputable def mdFftSumset {d : ℕ} (B : Fin d → ℕ)
    (S T : Finset (Fin d → ℕ)) : FreeM (ArithQuery ℂ) (Finset (Fin d → ℕ)) :=
  let e : Fin d → ℕ := fun j ↦ fftExp (B j)
  do
    let conv ← mdFftMul d e (fun j ↦ complexRoot (e j)) (fun j ↦ complexInv (e j))
      (boxIndicator B e S) (boxIndicator B e T)
    pure ((box B).filter fun v ↦ conv (toGrid d e v) ≠ 0)

/-- Exact correctness of `mdFftSumset`: under the honest oracle it computes `cappedSumset B S T`
for arbitrary `S, T` with zero extra preconditions. -/
theorem eval_mdFftSumset {d : ℕ} (B : Fin d → ℕ) (S T : Finset (Fin d → ℕ)) :
    (mdFftSumset B S T).eval honest = cappedSumset B S T := by
  classical
  simp only [mdFftSumset, FreeM.eval_bind, FreeM.eval_pure]
  rw [eval_mdFftMul d (fun j ↦ fftExp (B j))
    (fun j ↦ complexRoot (fftExp (B j))) (fun j ↦ complexInv (fftExp (B j)))
    (fun j ↦ complexRoot_pow_neg_one _) (fun j ↦ complexInv_mul_two_pow _)]
  ext v
  simp only [mem_filter, mem_box, mem_cappedSumset]
  constructor
  · rintro ⟨hvB, hne⟩
    refine ⟨?_, hvB⟩
    have hconv : mdCyclicConv d (fun j ↦ fftExp (B j))
        (boxIndicator B (fun j ↦ fftExp (B j)) S)
        (boxIndicator B (fun j ↦ fftExp (B j)) T) (toGrid d (fun j ↦ fftExp (B j)) v) =
        ((((insert 0 S).filter (fun x ↦ ∀ j, x j ≤ B j) ×ˢ
          (insert 0 T).filter (fun y ↦ ∀ j, y j ≤ B j)).filter
          (fun p ↦ p.1 + p.2 = v)).card : ℂ) :=
      mdCyclicConv_indicator_eq_card d B (fun j ↦ fftExp (B j))
        (fun j ↦ two_mul_lt_two_pow_fftExp_succ (B j)) (insert 0 S) (insert 0 T) v hvB
    rw [hconv] at hne
    have hpos : 0 < (((insert 0 S).filter (fun x ↦ ∀ j, x j ≤ B j) ×ˢ
        (insert 0 T).filter (fun y ↦ ∀ j, y j ≤ B j)).filter (fun p ↦ p.1 + p.2 = v)).card := by
      by_contra h0
      push Not at h0
      have hcz : (((insert 0 S).filter (fun x ↦ ∀ j, x j ≤ B j) ×ˢ
          (insert 0 T).filter (fun y ↦ ∀ j, y j ≤ B j)).filter (fun p ↦ p.1 + p.2 = v)).card = 0 :=
        Nat.le_zero.mp h0
      rw [hcz, Nat.cast_zero] at hne
      exact hne rfl
    obtain ⟨⟨x, y⟩, hxy⟩ := Finset.card_pos.mp hpos
    simp only [mem_filter, mem_product] at hxy
    exact mem_sumset.mpr ⟨x, hxy.1.1.1, y, hxy.1.2.1, hxy.2⟩
  · rintro ⟨hvS, hvB⟩
    refine ⟨hvB, ?_⟩
    have hconv : mdCyclicConv d (fun j ↦ fftExp (B j))
        (boxIndicator B (fun j ↦ fftExp (B j)) S)
        (boxIndicator B (fun j ↦ fftExp (B j)) T) (toGrid d (fun j ↦ fftExp (B j)) v) =
        ((((insert 0 S).filter (fun x ↦ ∀ j, x j ≤ B j) ×ˢ
          (insert 0 T).filter (fun y ↦ ∀ j, y j ≤ B j)).filter
          (fun p ↦ p.1 + p.2 = v)).card : ℂ) :=
      mdCyclicConv_indicator_eq_card d B (fun j ↦ fftExp (B j))
        (fun j ↦ two_mul_lt_two_pow_fftExp_succ (B j)) (insert 0 S) (insert 0 T) v hvB
    rw [hconv]
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_sumset.mp hvS
    have hmem : (x, y) ∈ ((insert 0 S).filter (fun a ↦ ∀ j, a j ≤ B j) ×ˢ
        (insert 0 T).filter (fun b ↦ ∀ j, b j ≤ B j)).filter (fun p ↦ p.1 + p.2 = x + y) := by
      simp only [mem_filter, mem_product]
      refine ⟨⟨⟨hx, fun j ↦ ?_⟩, ⟨hy, fun j ↦ ?_⟩⟩, trivial⟩
      · have := hvB j; simp only [Pi.add_apply] at this; omega
      · have := hvB j; simp only [Pi.add_apply] at this; omega
    have hpos : 0 < (((insert 0 S).filter (fun a ↦ ∀ j, a j ≤ B j) ×ˢ
        (insert 0 T).filter (fun b ↦ ∀ j, b j ≤ B j)).filter
        (fun p ↦ p.1 + p.2 = x + y)).card := Finset.card_pos.mpr ⟨(x, y), hmem⟩
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)

/-- Exact arithmetic query bound for `mdFftSumset` on an arbitrary box `B : Fin d → ℕ`:
for `d ≥ 1`, at most `9 * 4 ^ d * (∏ j, (B j + 1)) * (∑ j, (Nat.log 2 (B j + 1) + 2))`. -/
theorem countQueries_mdFftSumset_le {d : ℕ} (hd : 1 ≤ d) (B : Fin d → ℕ)
    (S T : Finset (Fin d → ℕ)) :
    (mdFftSumset B S T).countQueries honest ≤
      9 * 4 ^ d * (∏ j : Fin d, (B j + 1)) * ∑ j : Fin d, (Nat.log 2 (B j + 1) + 2) := by
  simp only [mdFftSumset, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
  refine (countQueries_mdFftMul_le honest hd _ _ _ _ _).trans ?_
  have hgs : gridSize d (fun j ↦ fftExp (B j)) ≤ 4 ^ d * ∏ j : Fin d, (B j + 1) := by
    calc gridSize d (fun j ↦ fftExp (B j))
        = ∏ j : Fin d, 2 ^ (fftExp (B j) + 1) := rfl
      _ ≤ ∏ j : Fin d, (4 * (B j + 1)) := by
          gcongr with j
          exact two_pow_fftExp_succ_le (B j)
      _ = 4 ^ d * ∏ j : Fin d, (B j + 1) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ j : Fin d, (fftExp (B j) + 1) ≤ ∑ j : Fin d, (Nat.log 2 (B j + 1) + 2) :=
    Finset.sum_le_sum fun j _ ↦ fftExp_succ_le (B j)
  have hmul : 9 * gridSize d (fun j ↦ fftExp (B j)) ≤
      9 * 4 ^ d * ∏ j : Fin d, (B j + 1) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 9 hgs
  exact Nat.mul_le_mul hmul hsum

/-- Uniform-bound specialization of `countQueries_mdFftSumset_le`:
for `k ≥ 1`, `mdFftSumset (fun _ ↦ t)` executes at most
`9 * k * 4 ^ k * (t + 1) ^ k * (Nat.log 2 (t + 1) + 2)` arithmetic queries. -/
theorem countQueries_mdFftSumset_uniform_le {k : ℕ} (hk : 1 ≤ k) (t : ℕ)
    (S T : Finset (Fin k → ℕ)) :
    (mdFftSumset (fun _ : Fin k ↦ t) S T).countQueries honest ≤
      9 * k * 4 ^ k * (t + 1) ^ k * (Nat.log 2 (t + 1) + 2) := by
  have h := countQueries_mdFftSumset_le hk (fun _ : Fin k ↦ t) S T
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  calc (mdFftSumset (fun _ : Fin k ↦ t) S T).countQueries honest
      ≤ 9 * 4 ^ k * (t + 1) ^ k * (k * (Nat.log 2 (t + 1) + 2)) := h
    _ = 9 * k * 4 ^ k * (t + 1) ^ k * (Nat.log 2 (t + 1) + 2) := by ring

/-- Bridge from `Nat.log 2 m` to `Real.log m`: `(Nat.log 2 m : ℝ) ≤ Real.log m / Real.log 2`
for `1 ≤ m`. -/
theorem natLog_two_le_real_log {m : ℕ} (hm : 1 ≤ m) :
    (Nat.log 2 m : ℝ) ≤ Real.log (m : ℝ) / Real.log 2 := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 m) ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle : Real.log ((2 : ℝ) ^ (Nat.log 2 m)) ≤ Real.log (m : ℝ) :=
    Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hle
  exact (le_div_iff₀ hlog2).mpr hle

/-- **Section 2.2 Lemma (`main.tex` L231–233)**: given two sets `S, T ⊆ [t]^k`,
multidimensional FFT (`mdFftSumset`) computes the `t`-capped pairwise sumset `S ⊕_t T`
in `O(t^k log t)` arithmetic operations (for fixed `k ≥ 1`). -/
theorem lemma_multidim_fft {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℕ) (S T : Finset (Fin k → ℕ)),
      1 ≤ t → S ⊆ cube k t → T ⊆ cube k t →
        (mdFftSumset (fun _ : Fin k ↦ t) S T).eval honest = cappedSumsetUniform t S T ∧
        ((mdFftSumset (fun _ : Fin k ↦ t) S T).countQueries honest : ℝ) ≤
          C * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) := by
  refine ⟨9 * (k : ℝ) * 8 ^ k * (2 / Real.log 2 + 3), by positivity, fun t S T ht _ _ ↦ ?_⟩
  refine ⟨eval_mdFftSumset (fun _ : Fin k ↦ t) S T, ?_⟩
  have hq : ((mdFftSumset (fun _ : Fin k ↦ t) S T).countQueries honest : ℝ) ≤
      9 * (k : ℝ) * 4 ^ k * ((t : ℝ) + 1) ^ k * ((Nat.log 2 (t + 1) : ℝ) + 2) := by
    exact_mod_cast countQueries_mdFftSumset_uniform_le hk t S T
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have htp1 : ((t : ℝ) + 1) ^ k ≤ 2 ^ k * (t : ℝ) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have hlog : (Nat.log 2 (t + 1) : ℝ) + 2 ≤ (2 / Real.log 2 + 3) * (Real.log (t : ℝ) + 1) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hnat : (Nat.log 2 (t + 1) : ℝ) ≤ Real.log ((t + 1 : ℕ) : ℝ) / Real.log 2 :=
      natLog_two_le_real_log (by omega)
    have ht2 : ((t + 1 : ℕ) : ℝ) ≤ 2 * (t : ℝ) := by push_cast; linarith
    have hlog_le : Real.log ((t + 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log (t : ℝ) := by
      calc Real.log ((t + 1 : ℕ) : ℝ)
          ≤ Real.log (2 * (t : ℝ)) := Real.log_le_log (by positivity) ht2
        _ = Real.log 2 + Real.log (t : ℝ) := Real.log_mul (by norm_num) (by linarith)
    have hdiv : Real.log ((t + 1 : ℕ) : ℝ) / Real.log 2 ≤ 1 + Real.log (t : ℝ) / Real.log 2 := by
      rw [div_le_iff₀ hlog2]
      have : (1 + Real.log (t : ℝ) / Real.log 2) * Real.log 2 = Real.log 2 + Real.log (t : ℝ) := by
        field_simp
      linarith
    have hlogt0 : 0 ≤ Real.log (t : ℝ) := Real.log_nonneg ht1
    have hdiv1 : Real.log (t : ℝ) / Real.log 2 ≤ (2 / Real.log 2) * Real.log (t : ℝ) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) hlog2.le
    nlinarith [div_pos (show (0 : ℝ) < 2 by norm_num) hlog2]
  have hprod : 9 * (k : ℝ) * 4 ^ k * ((t : ℝ) + 1) ^ k ≤ 9 * (k : ℝ) * 8 ^ k * (t : ℝ) ^ k := by
    calc 9 * (k : ℝ) * 4 ^ k * ((t : ℝ) + 1) ^ k
        ≤ 9 * (k : ℝ) * 4 ^ k * (2 ^ k * (t : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left htp1 (by positivity)
      _ = 9 * (k : ℝ) * ((4 : ℝ) * 2) ^ k * (t : ℝ) ^ k := by rw [mul_pow]; ring
      _ = 9 * (k : ℝ) * 8 ^ k * (t : ℝ) ^ k := by norm_num
  calc ((mdFftSumset (fun _ : Fin k ↦ t) S T).countQueries honest : ℝ)
      ≤ 9 * (k : ℝ) * 4 ^ k * ((t : ℝ) + 1) ^ k * ((Nat.log 2 (t + 1) : ℝ) + 2) := hq
    _ ≤ (9 * (k : ℝ) * 8 ^ k * (t : ℝ) ^ k) *
          ((2 / Real.log 2 + 3) * (Real.log (t : ℝ) + 1)) :=
        mul_le_mul hprod hlog (by positivity) (by positivity)
    _ = 9 * (k : ℝ) * 8 ^ k * (2 / Real.log 2 + 3) * (t : ℝ) ^ k * (Real.log (t : ℝ) + 1) := by
        ring

end Papers.arxiv_2112_04244
