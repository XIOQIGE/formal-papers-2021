module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Adrian Chavez Velasco, Radhakrishna
   Tumbalam Gooty, Mohit Tawarmalani, Rakesh Agrawal, "Optimal Design of Membrane Cascades for
   Gaseous and Liquid Mixtures via MINLP", arXiv:2102.05226 (v1),
   https://arxiv.org/abs/2102.05226. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2102_05226.Defs
public import PaperLib.Optimization.Convex.McCormickEnvelope
public import PaperLib.Optimization.Convex.McCormick.Envelope
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# McCormick Convex and Concave Bilinear Envelopes on `[0, 1]^2`

Formalization under standard Lean axioms of the four-inequality McCormick bilinear relaxation on
$[0, 1]^2$, its convex lower and concave upper envelope tightness properties, exactness on binary
variables, and strict fractional relaxation gap in Jose Adrian Chavez Velasco, Radhakrishna
Tumbalam Gooty, Mohit Tawarmalani, and Rakesh Agrawal, *Optimal Design of Membrane Cascades for
Gaseous and Liquid Mixtures via MINLP* (`arXiv:2102.05226v1`, Section 5.1.2).

The unit-square carriers `mccormickLower`, `mccormickUpper`, and `IsMcCormickBilinear` are
transparent `abbrev` instantiations on $[0, 1]^2$ of the canonical `PaperLib` McCormick carriers
`Optimization.mccormickUnder`, `Optimization.mccormickOver`, and `Optimization.InBilinearMcCormick`,
and the envelope, tightness, binary-exactness, and midpoint-gap results delegate to the canonical
`PaperLib` theorems.

## Main declarations

- `Papers.«arxiv-2102.05226».mccormickLower`, `Papers.«arxiv-2102.05226».mccormickUpper`,
  `Papers.«arxiv-2102.05226».IsMcCormickBilinear`.
- `Papers.«arxiv-2102.05226».isMcCormickBilinear_iff_mem_Icc`,
  `Papers.«arxiv-2102.05226».mccormick_sandwich`,
  `Papers.«arxiv-2102.05226».isMcCormickBilinear_mul_of_mem_Icc`,
  `Papers.«arxiv-2102.05226».isMcCormickBilinear_iff_eq_mul_of_isBinary`,
  `Papers.«arxiv-2102.05226».existsUnique_isMcCormickBilinear_of_isBinary`.
- `Papers.«arxiv-2102.05226».convexOn_mccormickLower`,
  `Papers.«arxiv-2102.05226».concaveOn_mccormickUpper`,
  `Papers.«arxiv-2102.05226».le_mccormickLower_of_convexOn`,
  `Papers.«arxiv-2102.05226».mccormickUpper_le_of_concaveOn`,
  `Papers.«arxiv-2102.05226».mccormick_relaxation_gap_half`.

## Source correspondence

Source file: `main.tex` (`arXiv:2102.05226v1`):
- Section 5.1.2, line 1045 and `\label{const_comp2}` (lines 1048–1056): `mccormickLower`,
  `mccormickUpper`, `IsMcCormickBilinear`, `isMcCormickBilinear_iff_mem_Icc`, `mccormick_sandwich`,
  `isMcCormickBilinear_iff_eq_mul_of_isBinary`, `existsUnique_isMcCormickBilinear_of_isBinary`,
  `convexOn_mccormickLower`, `concaveOn_mccormickUpper`, `le_mccormickLower_of_convexOn`,
  `mccormickUpper_le_of_concaveOn`, `mccormick_relaxation_gap_half`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_05226

open PaperLib

/-! ### McCormick convex and concave envelopes on `[0, 1]^2` -/

section McCormickEnvelope

/-- McCormick convex lower envelope $\max(0, a + b - 1)$ of the bilinear product $(a, b) \mapsto
a b$ over $[0, 1]^2$, instantiated from `Optimization.mccormickUnder`. -/
noncomputable abbrev mccormickLower (a b : ℝ) : ℝ :=
  Optimization.mccormickUnder 0 1 0 1 a b

theorem mccormickLower_def (a : ℝ) : mccormickLower a = fun b ↦ max 0 (a + b - 1) := by
  ext b
  dsimp only [mccormickLower]
  rw [Optimization.mccormickUnder_def]
  simp only [zero_mul, add_zero, sub_zero, one_mul]

@[simp, grind =]
lemma mccormickLower_apply (a b : ℝ) : mccormickLower a b = max 0 (a + b - 1) := by
  dsimp only [mccormickLower]
  rw [Optimization.mccormickUnder_def]
  simp only [zero_mul, add_zero, sub_zero, one_mul]

/-- McCormick concave upper envelope $\min(a, b)$ of the bilinear product $(a, b) \mapsto a b$
over $[0, 1]^2$, instantiated from `Optimization.mccormickOver`. -/
noncomputable abbrev mccormickUpper (a b : ℝ) : ℝ :=
  Optimization.mccormickOver 0 1 0 1 a b

theorem mccormickUpper_def (a : ℝ) : mccormickUpper a = fun b ↦ min a b := by
  ext b
  dsimp only [mccormickUpper]
  rw [Optimization.mccormickOver_def]
  simp only [zero_mul, zero_add, sub_zero, one_mul, add_zero]
  exact min_comm b a

@[simp, grind =]
lemma mccormickUpper_apply (a b : ℝ) : mccormickUpper a b = min a b := by
  dsimp only [mccormickUpper]
  rw [Optimization.mccormickOver_def]
  simp only [zero_mul, zero_add, sub_zero, one_mul, add_zero]
  exact min_comm b a

/-- Four-inequality McCormick bilinear relaxation system on $[0, 1]^2$:
$h \le a$, $h \le b$, $0 \le h$, and $a + b - 1 \le h$, instantiated from
`Optimization.InBilinearMcCormick`. -/
abbrev IsMcCormickBilinear (a b h : ℝ) : Prop :=
  Optimization.InBilinearMcCormick 0 1 0 1 a b h

lemma isMcCormickBilinear_iff (a b h : ℝ) :
    IsMcCormickBilinear a b h ↔ h ≤ a ∧ h ≤ b ∧ 0 ≤ h ∧ a + b - 1 ≤ h := by
  simp only [Optimization.inBilinearMcCormick_iff, Optimization.mccormickLower₁_apply,
    Optimization.mccormickLower₂_apply, Optimization.mccormickUpper₁_apply,
    Optimization.mccormickUpper₂_apply, zero_mul, add_zero, zero_add, sub_zero, one_mul]
  rw [add_comm b a]
  tauto

lemma isMcCormickBilinear_def (a b h : ℝ) :
    IsMcCormickBilinear a b h = (h ≤ a ∧ h ≤ b ∧ 0 ≤ h ∧ a + b - 1 ≤ h) :=
  propext (isMcCormickBilinear_iff a b h)

/-- `IsMcCormickBilinear a b h` holds if and only if `h` lies between `mccormickLower a b` and
`mccormickUpper a b`. -/
theorem isMcCormickBilinear_iff_mem_Icc (a b h : ℝ) :
    IsMcCormickBilinear a b h ↔ mccormickLower a b ≤ h ∧ h ≤ mccormickUpper a b := by
  simp only [isMcCormickBilinear_iff, mccormickLower_apply, mccormickUpper_apply,
    max_le_iff, le_min_iff]
  tauto

/-- On $[0, 1]^2$, the bilinear product $a b$ is sandwiched between its McCormick lower and upper
envelopes: $\max(0, a + b - 1) \le a b \le \min(a, b)$. -/
theorem mccormick_sandwich {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    mccormickLower a b ≤ a * b ∧ a * b ≤ mccormickUpper a b :=
  ⟨Optimization.mccormickUnder_le_mul ha.1 ha.2 hb.1 hb.2,
    Optimization.mul_le_mccormickOver ha.1 ha.2 hb.1 hb.2⟩

/-- For any $(a, b) \in [0, 1]^2$, the exact product $h = a b$ satisfies
`IsMcCormickBilinear a b (a * b)`. -/
theorem isMcCormickBilinear_mul_of_mem_Icc {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    IsMcCormickBilinear a b (a * b) :=
  Optimization.inBilinearMcCormick_mul_of_mem_Icc ha.1 ha.2 hb.1 hb.2

/-- On binary inputs $a, b \in \{0, 1\}$, `IsMcCormickBilinear a b h` holds if and only if
$h = a b$. -/
theorem isMcCormickBilinear_iff_eq_mul_of_isBinary {a b h : ℝ}
    (ha : Optimization.IsBinary a) (hb : Optimization.IsBinary b) :
    IsMcCormickBilinear a b h ↔ h = a * b := by
  refine ⟨Optimization.eq_mul_of_inBilinearMcCormick_corner ha hb zero_le_one zero_le_one, ?_⟩
  rintro rfl
  exact Optimization.inBilinearMcCormick_mul_of_mem_Icc
    (ha.elim (fun h0 ↦ h0 ▸ le_rfl) (fun h1 ↦ h1 ▸ zero_le_one))
    (ha.elim (fun h0 ↦ h0 ▸ zero_le_one) (fun h1 ↦ h1 ▸ le_rfl))
    (hb.elim (fun h0 ↦ h0 ▸ le_rfl) (fun h1 ↦ h1 ▸ zero_le_one))
    (hb.elim (fun h0 ↦ h0 ▸ zero_le_one) (fun h1 ↦ h1 ▸ le_rfl))

/-- For binary inputs $a, b \in \{0, 1\}$, there is a unique real scalar $h$ satisfying
`IsMcCormickBilinear a b h` (namely $h = a b$). -/
theorem existsUnique_isMcCormickBilinear_of_isBinary {a b : ℝ}
    (ha : Optimization.IsBinary a) (hb : Optimization.IsBinary b) :
    ∃! h : ℝ, IsMcCormickBilinear a b h :=
  ⟨a * b, (isMcCormickBilinear_iff_eq_mul_of_isBinary ha hb).mpr rfl,
    fun _ hh ↦ (isMcCormickBilinear_iff_eq_mul_of_isBinary ha hb).mp hh⟩

/-- The McCormick lower envelope $(a, b) \mapsto \max(0, a + b - 1)$ is convex on $[0, 1]^2$. -/
theorem convexOn_mccormickLower :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      (fun p : ℝ × ℝ ↦ mccormickLower p.1 p.2) :=
  (Optimization.convexOn_mccormickUnder 0 1 0 1).subset (Set.subset_univ _)
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1))

/-- The McCormick upper envelope $(a, b) \mapsto \min(a, b)$ is concave on $[0, 1]^2$. -/
theorem concaveOn_mccormickUpper :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      (fun p : ℝ × ℝ ↦ mccormickUpper p.1 p.2) :=
  (Optimization.concaveOn_mccormickOver 0 1 0 1).subset (Set.subset_univ _)
    ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1))

private lemma exists_corner_combo_unitSquare {p : ℝ × ℝ} {w : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
    (hw1 : mccormickLower p.1 p.2 ≤ w) (hw2 : w ≤ mccormickUpper p.1 p.2) :
    ∃ (lam : Fin 4 → ℝ) (q : Fin 4 → ℝ × ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
      (∀ i, q i ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ∧
      (∑ i, lam i • q i = p) ∧
      (∑ i, lam i * ((q i).1 * (q i).2) = w) := by
  have hprod : Optimization.IsMcCormickProduct 0 1 0 1 p.1 p.2 w :=
    Optimization.isMcCormickProduct_iff.mpr ⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2, hw1, hw2⟩
  obtain ⟨lam, hlam0, hlam1, hsum⟩ := Optimization.exists_convex_combo_mccormickCorner hprod
  let c := Optimization.mccormickCorner (0 : ℝ) 1 0 1
  let q : Fin 4 → ℝ × ℝ := fun i ↦ ((c i).1, (c i).2.1)
  refine ⟨lam, q, hlam0, hlam1, fun i ↦ ?_, ?_, ?_⟩
  · dsimp only [q, c]
    rw [Optimization.mccormickCorner_def]
    fin_cases i <;> simp
  · refine Prod.ext ?_ ?_
    · have hfst := congrArg Prod.fst hsum
      simpa [q, c, Prod.fst_sum, Prod.smul_fst, smul_eq_mul] using hfst
    · have hsnd := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.1) hsum
      simpa [q, c, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using
        hsnd
  · have hval : ∀ i : Fin 4, (q i).1 * (q i).2 = (c i).2.2 := by
      intro i
      dsimp only [q, c]
      rw [Optimization.mccormickCorner_def]
      fin_cases i <;> simp
    have hthird := congrArg (fun x : ℝ × ℝ × ℝ ↦ x.2.2) hsum
    simp only [hval]
    simpa [c, Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using hthird

/-- Envelope tightness of `mccormickLower`: every convex function $f$ on $[0, 1]^2$ that
underestimates $(a, b) \mapsto a b$ everywhere on $[0, 1]^2$ satisfies
$f(p) \le \max(0, p_1 + p_2 - 1)$ at every $p \in [0, 1]^2$. -/
theorem le_mccormickLower_of_convexOn {f : ℝ × ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) f)
    (hle : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, f p ≤ p.1 * p.2)
    {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    f p ≤ mccormickLower p.1 p.2 := by
  obtain ⟨lam, q, hlam0, hlam1, hq_mem, hp_eq, hw_eq⟩ :=
    exists_corner_combo_unitSquare hp le_rfl
      (Optimization.mccormickUnder_le_mccormickOver hp.1.1 hp.1.2 hp.2.1 hp.2.2)
  calc
    f p = f (∑ i, lam i • q i) := by rw [hp_eq]
    _ ≤ ∑ i, lam i • f (q i) := hf.map_sum_le (fun i _ ↦ hlam0 i) hlam1 (fun i _ ↦ hq_mem i)
    _ ≤ ∑ i, lam i * ((q i).1 * (q i).2) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hle (q i) (hq_mem i)) (hlam0 i)
    _ = mccormickLower p.1 p.2 := hw_eq

/-- Envelope tightness of `mccormickUpper`: every concave function $g$ on $[0, 1]^2$ that
overestimates $(a, b) \mapsto a b$ everywhere on $[0, 1]^2$ satisfies $\min(p_1, p_2) \le g(p)$
at every $p \in [0, 1]^2$. -/
theorem mccormickUpper_le_of_concaveOn {g : ℝ × ℝ → ℝ}
    (hg : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) g)
    (hge : ∀ p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, p.1 * p.2 ≤ g p)
    {p : ℝ × ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    mccormickUpper p.1 p.2 ≤ g p := by
  obtain ⟨lam, q, hlam0, hlam1, hq_mem, hp_eq, hw_eq⟩ :=
    exists_corner_combo_unitSquare hp
      (Optimization.mccormickUnder_le_mccormickOver hp.1.1 hp.1.2 hp.2.1 hp.2.2) le_rfl
  calc
    mccormickUpper p.1 p.2
        = ∑ i, lam i * ((q i).1 * (q i).2) := hw_eq.symm
    _ ≤ ∑ i, lam i • g (q i) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hge (q i) (hq_mem i)) (hlam0 i)
    _ ≤ g (∑ i, lam i • q i) := hg.le_map_sum (fun i _ ↦ hlam0 i) hlam1 (fun i _ ↦ hq_mem i)
    _ = g p := by rw [hp_eq]

/-- Strict relaxation gap of the McCormick bilinear envelopes at the fractional midpoint
$(1/2, 1/2)$: $0 = \mathrm{mccormickLower}(1/2, 1/2) < 1/4 < 1/2 =
\mathrm{mccormickUpper}(1/2, 1/2)$, and both $h = 0$ and $h = 1/2$ satisfy
`IsMcCormickBilinear (1 / 2) (1 / 2) h`. -/
theorem mccormick_relaxation_gap_half :
    mccormickLower (1 / 2) (1 / 2) < (1 / 2 : ℝ) * (1 / 2) ∧
    (1 / 2 : ℝ) * (1 / 2) < mccormickUpper (1 / 2) (1 / 2) ∧
    IsMcCormickBilinear (1 / 2) (1 / 2) 0 ∧
    IsMcCormickBilinear (1 / 2) (1 / 2) (1 / 2) := by
  have hlo := Optimization.mccormickUnder_midpoint (0 : ℝ) 1 0 1
  have hhi := Optimization.mccormickOver_midpoint (0 : ℝ) 1 0 1
  simp only [zero_add] at hlo hhi
  dsimp only [mccormickLower, mccormickUpper]
  rw [isMcCormickBilinear_iff, isMcCormickBilinear_iff, hlo, hhi]
  norm_num

end McCormickEnvelope

end Papers.arxiv_2102_05226
