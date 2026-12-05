module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Avis, Sergio Hernández-Cuenca, "On
   the foundations and extremal structure of the holographic entropy cone", arXiv:2102.07535,
   https://arxiv.org/abs/2102.07535, DOI: https://doi.org/10.1016/j.dam.2022.11.016. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Dual.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for the Holographic Entropy Cone

Core graph-theoretic and conic definitions for Avis and Hernández-Cuenca (2021),
*On the foundations and extremal structure of the holographic entropy cone* (`arXiv:2102.07535`),
Sections 2 and 3.1:
- Terminal index sets `TermSet n`, undirected edges `Edge N` of $K_N$, edge weights `Weight N`,
  and $S$-vectors `SVec n`.
- Cuts `cutEdges`, cut weights `cutWeight`, and cut-weight submodularity.
- Minimum cuts `minCutWeight`, realized vectors `sVecOfWeight`, and valid pairs `IsValidPair`.
- The holographic entropy cone `hecSet n` / `hecCone n` ($H_n$, Definition 1), the bounded
  realizability cone `hecBoundCone` ($H_{N,n}$), and the lifted cone `liftedCone` ($P_{N,n}$,
  Definition 2).
- Subadditivity and Araki-Lieb inequalities on `hecCone n`.
-/

public section

namespace Papers.arxiv_2102_07535

open scoped BigOperators

/-! ### Terminal subsets, edges of $K_N$, weights, and $S$-vectors -/

/-- Non-empty subsets of the terminal set $[n]$ (represented via `Fin n`). -/
abbrev TermSet (n : ℕ) := { I : Finset (Fin n) // I.Nonempty }

/-- Undirected edges of the complete graph $K_N$ on vertex set `Fin N`. -/
abbrev Edge (N : ℕ) := { e : Sym2 (Fin N) // ¬ e.IsDiag }

/-- Nonnegative-intended edge-weight vector space $\mathbb{R}^{E_N}$ on $K_N$. -/
abbrev Weight (N : ℕ) := Edge N → ℝ

/-- $S$-vector space $\mathbb{R}^{2^n - 1}$ indexed by non-empty terminal subsets. -/
abbrev SVec (n : ℕ) := TermSet n → ℝ

/-- Construct an edge of $K_N$ from two distinct vertices. -/
def mkEdge {N : ℕ} {u v : Fin N} (h : u ≠ v) : Edge N :=
  ⟨s(u, v), by simpa [Sym2.mk_isDiag_iff] using h⟩

/-- Definitional unfolding of `mkEdge`. -/
@[simp] theorem mkEdge_val {N : ℕ} {u v : Fin N} (h : u ≠ v) :
    (mkEdge h).1 = s(u, v) := by rfl

/-- Symmetry of `mkEdge`. -/
theorem mkEdge_comm {N : ℕ} {u v : Fin N} (h : u ≠ v) :
    mkEdge h = mkEdge h.symm := Subtype.ext Sym2.eq_swap

/-- The number of non-empty terminal subsets of $[n]$ is $2^n - 1$. -/
theorem card_termSet (n : ℕ) : Fintype.card (TermSet n) = 2 ^ n - 1 := by
  classical
  have h1 : Fintype.card (Finset (Fin n)) = 2 ^ n := by simp
  have h2 : (Finset.univ.filter (fun I : Finset (Fin n) ↦ I.Nonempty)).card = 2 ^ n - 1 := by
    have hEq : Finset.univ.filter (fun I : Finset (Fin n) ↦ I.Nonempty) =
        (Finset.univ : Finset (Finset (Fin n))).erase ∅ := by
      ext I
      simp [Finset.nonempty_iff_ne_empty]
    rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, h1]
  rw [Fintype.card_subtype]
  exact h2

/-- The number of edges of $K_N$ is $\binom{N}{2}$. -/
theorem card_edge (N : ℕ) : Fintype.card (Edge N) = N.choose 2 := by
  classical
  simpa [Fintype.card_fin] using (Sym2.card_subtype_not_diag (α := Fin N))

/-- Standard dual pairing `q ↦ (S ↦ ∑ I, q I * S I)` on `SVec n`. -/
def dotDual {n : ℕ} (q : SVec n) : Module.Dual ℝ (SVec n) where
  toFun S := ∑ I : TermSet n, q I * S I
  map_add' S₁ S₂ := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c S := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    ring

/-- Evaluation formula for `dotDual`. -/
@[simp] theorem dotDual_apply {n : ℕ} (q S : SVec n) :
    dotDual q S = ∑ I : TermSet n, q I * S I := by rfl

/-- `dotDual` is injective: two dual functionals agree iff their coefficient vectors agree. -/
theorem dotDual_injective {n : ℕ} : Function.Injective (@dotDual n) := by
  classical
  intro q₁ q₂ h
  ext I
  have hI := congrArg (fun f : Module.Dual ℝ (SVec n) ↦ f (Pi.single I (1 : ℝ))) h
  simp only [dotDual_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hI
  exact hI

/-- `dotDual` is surjective: every linear functional on `SVec n` is represented by a vector. -/
theorem dotDual_surjective {n : ℕ} : Function.Surjective (@dotDual n) := by
  classical
  intro φ
  refine ⟨fun I ↦ φ (Pi.single I (1 : ℝ)), LinearMap.ext fun S ↦ ?_⟩
  rw [dotDual_apply]
  conv_rhs => rw [← Finset.univ_sum_single S]
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hS : Pi.single I (S I) = S I • Pi.single I (1 : ℝ) := by
    ext J
    by_cases hJI : J = I
    · subst hJI; simp
    · simp [Pi.single_eq_of_ne hJI]
  rw [hS, map_smul, smul_eq_mul, mul_comm]

/-! ### Terminals, sink, and cuts in $K_N$ -/

/-- Embedding of terminal $i \in [n]$ into $K_N$ ($n < N$). -/
def termVert {n N : ℕ} (h : n < N) (i : Fin n) : Fin N := ⟨i.1, by omega⟩

/-- Value of `termVert`. -/
@[simp] theorem termVert_val {n N : ℕ} (h : n < N) (i : Fin n) :
    (termVert h i).1 = i.1 := by rfl

/-- `termVert` is injective. -/
theorem termVert_injective {n N : ℕ} (h : n < N) : Function.Injective (termVert h) := by
  intro i j hij
  have hv := congrArg Fin.val hij
  simp only [termVert_val] at hv
  exact Fin.ext hv

/-- The sink (purifying vertex) $N$ of $K_N$ ($0 < N$), indexed as `N - 1 : Fin N`. -/
def sinkVert {N : ℕ} (h : 0 < N) : Fin N := ⟨N - 1, by omega⟩

/-- Value of `sinkVert`. -/
@[simp] theorem sinkVert_val {N : ℕ} (h : 0 < N) : (sinkVert h).1 = N - 1 := by rfl

/-- Terminals are distinct from the sink. -/
theorem termVert_ne_sinkVert {n N : ℕ} (h : n < N) (i : Fin n) :
    termVert h i ≠ sinkVert (by omega) := by
  intro heq
  have := congrArg Fin.val heq
  simp only [termVert_val, sinkVert_val] at this
  omega

/-- Embedding of extended terminals $[n; N] = [n] \cup \{N\}$ into $K_N$ ($n < N$). -/
def extTermVert {n N : ℕ} (h : n < N) (i : Fin (n + 1)) : Fin N :=
  if hi : i.1 < n then termVert h ⟨i.1, hi⟩ else sinkVert (by omega)

/-- `extTermVert` on a terminal index gives `termVert`. -/
@[simp] theorem extTermVert_castSucc {n N : ℕ} (h : n < N) (i : Fin n) :
    extTermVert h i.castSucc = termVert h i := by
  simp [extTermVert, i.2]

/-- `extTermVert` on the last index gives `sinkVert`. -/
@[simp] theorem extTermVert_last {n N : ℕ} (h : n < N) :
    extTermVert h (Fin.last n) = sinkVert (by omega) := by
  simp [extTermVert]

/-- `extTermVert` is injective. -/
theorem extTermVert_injective {n N : ℕ} (h : n < N) : Function.Injective (extTermVert h) := by
  intro i j hij
  by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
  · simp only [extTermVert, hi, hj, ↓reduceDIte] at hij
    have hv := congrArg Fin.val hij
    simp only [termVert_val] at hv
    exact Fin.ext hv
  · simp only [extTermVert, hi, hj, ↓reduceDIte] at hij
    exact False.elim (termVert_ne_sinkVert h ⟨i.1, hi⟩ hij)
  · simp only [extTermVert, hi, hj, ↓reduceDIte] at hij
    exact False.elim (termVert_ne_sinkVert h ⟨j.1, hj⟩ hij.symm)
  · exact Fin.ext (by omega)

/-- Predicate asserting that an undirected edge crosses the cut $W \subseteq [N]$. -/
def crossesCut {N : ℕ} (W : Finset (Fin N)) (e : Edge N) : Prop :=
  Sym2.lift ⟨fun u v ↦ (u ∈ W) ≠ (v ∈ W), fun _ _ ↦ propext ne_comm⟩ e.1

/-- Characterization of `crossesCut` on an explicit edge `mkEdge h`. -/
@[simp] theorem crossesCut_mkEdge {N : ℕ} (W : Finset (Fin N)) {u v : Fin N} (h : u ≠ v) :
    crossesCut W (mkEdge h) ↔ (u ∈ W) ≠ (v ∈ W) := by rfl

/-- Characterization of `crossesCut` by endpoints. -/
theorem crossesCut_iff {N : ℕ} (W : Finset (Fin N)) (e : Edge N) :
    crossesCut W e ↔ ∃ u v, e.1 = s(u, v) ∧ u ∈ W ∧ v ∉ W := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    simp only [crossesCut, Sym2.lift_mk]
    constructor
    · intro hne
      by_cases ha : a ∈ W
      · refine ⟨a, b, rfl, ha, ?_⟩
        intro hb; exact hne (propext ⟨fun _ ↦ hb, fun _ ↦ ha⟩)
      · refine ⟨b, a, Sym2.eq_swap, ?_, ha⟩
        by_contra hb; exact hne (propext ⟨fun h ↦ False.elim (ha h), fun h ↦ False.elim (hb h)⟩)
    · rintro ⟨u, v, heq, hu, hv⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · intro h; exact hv (h.mp hu)
      · intro h; exact hv (h.mpr hu)

/-- Decidability of `crossesCut`. -/
instance instDecidablePredCrossesCut {N : ℕ} (W : Finset (Fin N)) :
    DecidablePred (crossesCut W) := fun e ↦
  decidable_of_iff (∃ u v : Fin N, e.1 = s(u, v) ∧ u ∈ W ∧ v ∉ W) (crossesCut_iff W e).symm

/-- Complementing a vertex set leaves `crossesCut` unchanged. -/
@[simp] theorem crossesCut_compl {N : ℕ} (W : Finset (Fin N)) (e : Edge N) :
    crossesCut Wᶜ e ↔ crossesCut W e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    simp only [crossesCut, Sym2.lift_mk, Finset.mem_compl]
    constructor <;> intro h h' <;> apply h
    · exact propext (not_congr (iff_of_eq h'))
    · exact propext (not_iff_not.mp (iff_of_eq h'))

/-- The edge set $C(W)$ of the cut determined by $W \subseteq [N]$. -/
def cutEdges {N : ℕ} (W : Finset (Fin N)) : Finset (Edge N) :=
  Finset.univ.filter (crossesCut W)

/-- Membership in `cutEdges W`. -/
@[simp] theorem mem_cutEdges {N : ℕ} (W : Finset (Fin N)) (e : Edge N) :
    e ∈ cutEdges W ↔ crossesCut W e := by
  simp [cutEdges]

/-- Complementary vertex sets define the same cut. -/
@[simp] theorem cutEdges_compl {N : ℕ} (W : Finset (Fin N)) :
    cutEdges Wᶜ = cutEdges W := by
  ext e; simp

/-- The empty vertex set defines the empty cut. -/
@[simp] theorem cutEdges_empty {N : ℕ} : cutEdges (∅ : Finset (Fin N)) = ∅ := by
  ext e
  simp only [mem_cutEdges, Finset.notMem_empty, iff_false]
  rw [crossesCut_iff]
  rintro ⟨u, _, _, hu, _⟩
  exact Finset.notMem_empty u hu

/-- The total weight $\|C(W)\|$ of cut $C(W)$ under weight vector $w$. -/
def cutWeight {N : ℕ} (w : Weight N) (W : Finset (Fin N)) : ℝ :=
  ∑ e ∈ cutEdges W, w e

/-- Definitional unfolding of `cutWeight`. -/
theorem cutWeight_def {N : ℕ} (w : Weight N) (W : Finset (Fin N)) :
    cutWeight w W = ∑ e ∈ cutEdges W, w e := by rfl

/-- Complementary vertex sets have equal cut weight. -/
@[simp] theorem cutWeight_compl {N : ℕ} (w : Weight N) (W : Finset (Fin N)) :
    cutWeight w Wᶜ = cutWeight w W := by
  simp [cutWeight]

/-- The empty cut has weight zero. -/
@[simp] theorem cutWeight_empty {N : ℕ} (w : Weight N) : cutWeight w ∅ = 0 := by
  simp [cutWeight]

/-- The zero weight vector gives cut weight zero. -/
@[simp] theorem cutWeight_zero {N : ℕ} (W : Finset (Fin N)) :
    cutWeight (0 : Weight N) W = 0 := by
  simp [cutWeight]

/-- Additivity of `cutWeight` in the weight vector. -/
@[simp] theorem cutWeight_add {N : ℕ} (w₁ w₂ : Weight N) (W : Finset (Fin N)) :
    cutWeight (w₁ + w₂) W = cutWeight w₁ W + cutWeight w₂ W := by
  simp [cutWeight, Finset.sum_add_distrib]

/-- Scalar homogeneity of `cutWeight` in the weight vector. -/
@[simp] theorem cutWeight_smul {N : ℕ} (c : ℝ) (w : Weight N) (W : Finset (Fin N)) :
    cutWeight (c • w) W = c * cutWeight w W := by
  simp [cutWeight, Finset.mul_sum]

/-- Nonnegativity of `cutWeight` for nonnegative weights. -/
theorem cutWeight_nonneg {N : ℕ} {w : Weight N} (hw : ∀ e, 0 ≤ w e) (W : Finset (Fin N)) :
    0 ≤ cutWeight w W :=
  Finset.sum_nonneg fun e _ ↦ hw e

/-- `cutWeight` as a linear functional on `Weight N`. -/
def cutWeightLM {N : ℕ} (W : Finset (Fin N)) : Weight N →ₗ[ℝ] ℝ where
  toFun w := cutWeight w W
  map_add' w₁ w₂ := cutWeight_add w₁ w₂ W
  map_smul' c w := cutWeight_smul c w W

/-- Evaluation of `cutWeightLM`. -/
@[simp] theorem cutWeightLM_apply {N : ℕ} (W : Finset (Fin N)) (w : Weight N) :
    cutWeightLM W w = cutWeight w W := by rfl

/-- Characterization of `crossesCut` on any pair edge `⟨s(u, v), h⟩`. -/
@[simp] theorem crossesCut_mk {N : ℕ} (W : Finset (Fin N)) {u v : Fin N}
    (h : ¬ (s(u, v) : Sym2 (Fin N)).IsDiag) :
    crossesCut W ⟨s(u, v), h⟩ ↔ (u ∈ W) ≠ (v ∈ W) := by rfl

/-- Indicator-sum formula for `cutWeight`. -/
theorem cutWeight_eq_sum_indicator {N : ℕ} (w : Weight N) (W : Finset (Fin N)) :
    cutWeight w W = ∑ e : Edge N, if crossesCut W e then w e else 0 := by
  rw [cutWeight, cutEdges, Finset.sum_filter]

/-- Submodularity of the cut weight function for nonnegative weights:
$\|C(W_1 \cup W_2)\| + \|C(W_1 \cap W_2)\| \le \|C(W_1)\| + \|C(W_2)\|$. -/
theorem cutWeight_submodular {N : ℕ} {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (W₁ W₂ : Finset (Fin N)) :
    cutWeight w (W₁ ∪ W₂) + cutWeight w (W₁ ∩ W₂) ≤ cutWeight w W₁ + cutWeight w W₂ := by
  simp only [cutWeight_eq_sum_indicator, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have hwe := hw e
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    simp only [crossesCut, Sym2.lift_mk, Finset.mem_union, Finset.mem_inter]
    by_cases ha1 : a ∈ W₁ <;> by_cases hb1 : b ∈ W₁ <;>
      by_cases ha2 : a ∈ W₂ <;> by_cases hb2 : b ∈ W₂ <;>
      simp [ha1, hb1, ha2, hb2] <;> linarith

/-- Symmetric submodularity of the cut weight function for nonnegative weights:
$\|C(W_1 \setminus W_2)\| + \|C(W_2 \setminus W_1)\| \le \|C(W_1)\| + \|C(W_2)\|$. -/
theorem cutWeight_symm_submodular {N : ℕ} {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (W₁ W₂ : Finset (Fin N)) :
    cutWeight w (W₁ \ W₂) + cutWeight w (W₂ \ W₁) ≤ cutWeight w W₁ + cutWeight w W₂ := by
  have hsub := cutWeight_submodular hw W₁ W₂ᶜ
  have h1 : W₁ ∩ W₂ᶜ = W₁ \ W₂ := by ext x; simp
  have h2 : (W₁ ∪ W₂ᶜ)ᶜ = W₂ \ W₁ := by ext x; simp [and_comm]
  rw [h1, ← cutWeight_compl w (W₁ ∪ W₂ᶜ), h2, cutWeight_compl] at hsub
  linarith

/-- Triangle-type bound for set difference of cuts:
$\|C(W_1 \setminus W_2)\| \le \|C(W_1)\| + \|C(W_2)\|$. -/
theorem cutWeight_sdiff_le_add {N : ℕ} {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (W₁ W₂ : Finset (Fin N)) :
    cutWeight w (W₁ \ W₂) ≤ cutWeight w W₁ + cutWeight w W₂ := by
  have h1 := cutWeight_symm_submodular hw W₁ W₂
  have h2 := cutWeight_nonneg hw (W₂ \ W₁)
  linarith

/-- Triangle-type bound for union of cuts:
$\|C(W_1 \cup W_2)\| \le \|C(W_1)\| + \|C(W_2)\|$. -/
theorem cutWeight_union_le_add {N : ℕ} {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (W₁ W₂ : Finset (Fin N)) :
    cutWeight w (W₁ ∪ W₂) ≤ cutWeight w W₁ + cutWeight w W₂ := by
  have h1 := cutWeight_submodular hw W₁ W₂
  have h2 := cutWeight_nonneg hw (W₁ ∩ W₂)
  linarith

/-! ### Minimum cuts, realized $S$-vectors, and valid pairs -/

/-- A subset $W \subseteq [N-1]$ is a cut for terminal subset $I \subseteq [n]$ if it excludes
the sink $N$ and satisfies $W \cap [n] = I$. -/
structure IsCutFor {n N : ℕ} (h : n < N) (I : TermSet n) (W : Finset (Fin N)) : Prop where
  /-- The sink vertex $N$ is excluded from $W$. -/
  sink_notMem : sinkVert (by omega) ∉ W
  /-- Terminal $i \in [n]$ lies in $W$ if and only if $i \in I$. -/
  term_mem_iff : ∀ i : Fin n, termVert h i ∈ W ↔ i ∈ I.1

/-- Characterization of `IsCutFor`. -/
theorem isCutFor_iff {n N : ℕ} (h : n < N) (I : TermSet n) (W : Finset (Fin N)) :
    IsCutFor h I W ↔ sinkVert (by omega) ∉ W ∧ ∀ i : Fin n, termVert h i ∈ W ↔ i ∈ I.1 :=
  ⟨fun hW ↦ ⟨hW.1, hW.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Decidability of `IsCutFor`. -/
instance instDecidablePredIsCutFor {n N : ℕ} (h : n < N) (I : TermSet n) :
    DecidablePred (IsCutFor h I) := fun W ↦
  decidable_of_iff (sinkVert (by omega) ∉ W ∧ ∀ i : Fin n, termVert h i ∈ W ↔ i ∈ I.1)
    (isCutFor_iff h I W).symm

/-- The finset of all cuts $W \subseteq [N-1]$ with $W \cap [n] = I$. -/
def cutsFor {n N : ℕ} (h : n < N) (I : TermSet n) : Finset (Finset (Fin N)) :=
  Finset.univ.filter (IsCutFor h I)

/-- Membership in `cutsFor`. -/
@[simp] theorem mem_cutsFor {n N : ℕ} (h : n < N) (I : TermSet n) (W : Finset (Fin N)) :
    W ∈ cutsFor h I ↔ IsCutFor h I W := by
  simp [cutsFor]

/-- The terminal-only cut $I \subseteq [N-1]$ is always a valid cut for $I$. -/
theorem image_termVert_isCutFor {n N : ℕ} (h : n < N) (I : TermSet n) :
    IsCutFor h I (I.1.image (termVert h)) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · simp only [Finset.mem_image, not_exists, not_and]
    intro j _ hj
    exact termVert_ne_sinkVert h j hj
  · simp only [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, hij⟩
      rwa [← termVert_injective h hij]
    · intro hi
      exact ⟨i, hi, rfl⟩

/-- Every terminal subset $I$ has at least one cut $W \subseteq [N-1]$. -/
theorem cutsFor_nonempty {n N : ℕ} (h : n < N) (I : TermSet n) : (cutsFor h I).Nonempty :=
  ⟨I.1.image (termVert h), (mem_cutsFor h I _).mpr (image_termVert_isCutFor h I)⟩

/-- The minimum cut weight $S_I = \min_{W \cap [n] = I} \|C(W)\|$ (equation (2.2)). -/
def minCutWeight {n N : ℕ} (h : n < N) (w : Weight N) (I : TermSet n) : ℝ :=
  (cutsFor h I).inf' (cutsFor_nonempty h I) (cutWeight w)

/-- `minCutWeight` is at most the weight of any cut for $I$. -/
theorem minCutWeight_le {n N : ℕ} (h : n < N) (w : Weight N) {I : TermSet n}
    {W : Finset (Fin N)} (hW : IsCutFor h I W) :
    minCutWeight h w I ≤ cutWeight w W :=
  Finset.inf'_le (cutWeight w) ((mem_cutsFor h I W).mpr hW)

/-- Every `minCutWeight` is attained by some cut $W$ for $I$. -/
theorem exists_cut_eq_minCutWeight {n N : ℕ} (h : n < N) (w : Weight N) (I : TermSet n) :
    ∃ W : Finset (Fin N), IsCutFor h I W ∧ cutWeight w W = minCutWeight h w I := by
  obtain ⟨W, hWmem, hWeq⟩ := Finset.exists_mem_eq_inf' (cutsFor_nonempty h I) (cutWeight w)
  exact ⟨W, (mem_cutsFor h I W).mp hWmem, hWeq.symm⟩

/-- Lower bound characterization of `minCutWeight`. -/
theorem le_minCutWeight_iff {n N : ℕ} (h : n < N) (w : Weight N) (I : TermSet n) (r : ℝ) :
    r ≤ minCutWeight h w I ↔ ∀ W, IsCutFor h I W → r ≤ cutWeight w W := by
  simp [minCutWeight, Finset.le_inf'_iff]

/-- Nonnegativity of `minCutWeight` for nonnegative weights. -/
theorem minCutWeight_nonneg {n N : ℕ} (h : n < N) {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (I : TermSet n) : 0 ≤ minCutWeight h w I :=
  (le_minCutWeight_iff h w I 0).mpr fun W _ ↦ cutWeight_nonneg hw W

/-- Positive homogeneity of `minCutWeight`. -/
theorem minCutWeight_smul {n N : ℕ} (h : n < N) {c : ℝ} (hc : 0 ≤ c) (w : Weight N)
    (I : TermSet n) : minCutWeight h (c • w) I = c * minCutWeight h w I := by
  apply le_antisymm
  · obtain ⟨W, hW, hWeq⟩ := exists_cut_eq_minCutWeight h w I
    calc minCutWeight h (c • w) I
        ≤ cutWeight (c • w) W := minCutWeight_le h (c • w) hW
      _ = c * cutWeight w W := cutWeight_smul c w W
      _ = c * minCutWeight h w I := by rw [hWeq]
  · rw [le_minCutWeight_iff]
    intro W hW
    rw [cutWeight_smul]
    exact mul_le_mul_of_nonneg_left (minCutWeight_le h w hW) hc

/-- The $S$-vector realized by a weight vector $w$ on $K_N$. -/
def sVecOfWeight {n N : ℕ} (h : n < N) (w : Weight N) : SVec n :=
  fun I ↦ minCutWeight h w I

/-- Evaluation of `sVecOfWeight`. -/
@[simp] theorem sVecOfWeight_apply {n N : ℕ} (h : n < N) (w : Weight N) (I : TermSet n) :
    sVecOfWeight h w I = minCutWeight h w I := by rfl

/-- The zero weight vector realizes the zero $S$-vector. -/
@[simp] theorem sVecOfWeight_zero {n N : ℕ} (h : n < N) :
    sVecOfWeight h (0 : Weight N) = 0 := by
  ext I
  apply le_antisymm
  · exact (minCutWeight_le h 0 (image_termVert_isCutFor h I)).trans (by simp)
  · exact minCutWeight_nonneg h (fun _ ↦ le_refl 0) I

/-- Positive scaling of `sVecOfWeight`. -/
theorem sVecOfWeight_smul {n N : ℕ} (h : n < N) {c : ℝ} (hc : 0 ≤ c) (w : Weight N) :
    sVecOfWeight h (c • w) = c • sVecOfWeight h w := by
  ext I
  exact minCutWeight_smul h hc w I

/-- $(S, w)$ is a valid pair in $K_N$ ($w$ realizes $S$ in $K_N$). -/
structure IsValidPair {n N : ℕ} (h : n < N) (S : SVec n) (w : Weight N) : Prop where
  /-- Every edge weight is nonnegative. -/
  weight_nonneg : ∀ e, 0 ≤ w e
  /-- $S$ equals the min-cut vector realized by $w$. -/
  eq_sVecOfWeight : S = sVecOfWeight h w

/-- Characterization of `IsValidPair`. -/
theorem isValidPair_iff {n N : ℕ} (h : n < N) (S : SVec n) (w : Weight N) :
    IsValidPair h S w ↔ (∀ e, 0 ≤ w e) ∧ S = sVecOfWeight h w :=
  ⟨fun hp ↦ ⟨hp.1, hp.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- $S$ is realizable in $K_N$. -/
def IsRealizableIn {n N : ℕ} (h : n < N) (S : SVec n) : Prop :=
  ∃ w : Weight N, IsValidPair h S w

/-- Characterization of `IsRealizableIn`. -/
theorem isRealizableIn_iff {n N : ℕ} (h : n < N) (S : SVec n) :
    IsRealizableIn h S ↔ ∃ w : Weight N, IsValidPair h S w := Iff.rfl

/-- Zero is realizable in every $K_N$ ($N > n$). -/
theorem isRealizableIn_zero {n N : ℕ} (h : n < N) : IsRealizableIn h (0 : SVec n) :=
  ⟨0, fun _ ↦ le_refl 0, (sVecOfWeight_zero h).symm⟩

/-- Nonnegative scaling preserves realizability in $K_N$. -/
theorem isRealizableIn_smul {n N : ℕ} (h : n < N) {c : ℝ} (hc : 0 ≤ c) {S : SVec n}
    (hS : IsRealizableIn h S) : IsRealizableIn h (c • S) := by
  rcases hS with ⟨w, hw, rfl⟩
  refine ⟨c • w, fun e ↦ mul_nonneg hc (hw e), ?_⟩
  exact (sVecOfWeight_smul h hc w).symm

/-- Realizable $S$-vectors have nonnegative entries. -/
theorem isRealizableIn_nonneg {n N : ℕ} {h : n < N} {S : SVec n}
    (hS : IsRealizableIn h S) (I : TermSet n) : 0 ≤ S I := by
  rcases hS with ⟨w, hw, rfl⟩
  exact minCutWeight_nonneg h hw I

/-! ### Amalgamation of weighted graphs and the holographic entropy cone $H_n$ -/

private def amalgEmb1 {n N₁ N₂ : ℕ} (h₁ : n < N₁) (h₂ : n < N₂) (v : Fin N₁) :
    Fin (N₁ + N₂ - (n + 1)) :=
  if hv : v.1 = N₁ - 1 then ⟨N₁ + N₂ - (n + 1) - 1, by omega⟩
  else ⟨v.1, by omega⟩

private def amalgEmb2 {n N₁ N₂ : ℕ} (h₁ : n < N₁) (h₂ : n < N₂) (v : Fin N₂) :
    Fin (N₁ + N₂ - (n + 1)) :=
  if hv1 : v.1 < n then ⟨v.1, by omega⟩
  else if hv2 : v.1 = N₂ - 1 then ⟨N₁ + N₂ - (n + 1) - 1, by omega⟩
  else ⟨N₁ - 1 + (v.1 - n), by omega⟩

private lemma amalgEmb1_val {n N₁ N₂ : ℕ} (h₁ : n < N₁) (h₂ : n < N₂) (v : Fin N₁) :
    (amalgEmb1 h₁ h₂ v).1 =
      if v.1 = N₁ - 1 then N₁ + N₂ - (n + 1) - 1 else v.1 := by
  unfold amalgEmb1
  split_ifs <;> rfl

private lemma amalgEmb2_val {n N₁ N₂ : ℕ} (h₁ : n < N₁) (h₂ : n < N₂) (v : Fin N₂) :
    (amalgEmb2 h₁ h₂ v).1 =
      if v.1 < n then v.1
      else if v.1 = N₂ - 1 then N₁ + N₂ - (n + 1) - 1
      else N₁ - 1 + (v.1 - n) := by
  unfold amalgEmb2
  split_ifs <;> rfl

private lemma amalgEmb1_injective {n N₁ N₂ : ℕ} (h₁ : n < N₁) (h₂ : n < N₂) :
    Function.Injective (amalgEmb1 h₁ h₂) := by
  intro u v huv
  have hval := congrArg Fin.val huv
  rw [amalgEmb1_val, amalgEmb1_val] at hval
  split_ifs at hval <;> (apply Fin.ext; omega)

private lemma amalgEmb2_injective {n N₁ N₂ : ℕ} (h₁ : n < N₁) (h₂ : n < N₂) :
    Function.Injective (amalgEmb2 h₁ h₂) := by
  intro u v huv
  have hval := congrArg Fin.val huv
  rw [amalgEmb2_val, amalgEmb2_val] at hval
  split_ifs at hval <;> (apply Fin.ext; omega)

private def liftWeight1 {n N₁ N₂ : ℕ} (h₁ : n < N₁) (h₂ : n < N₂) (w₁ : Weight N₁) :
    Weight (N₁ + N₂ - (n + 1)) := fun e ↦
  ∑ e₁ : Edge N₁, if Sym2.map (amalgEmb1 h₁ h₂) e₁.1 = e.1 then w₁ e₁ else 0

private def liftWeight2 {n N₁ N₂ : ℕ} (h₁ : n < N₁) (h₂ : n < N₂) (w₂ : Weight N₂) :
    Weight (N₁ + N₂ - (n + 1)) := fun e ↦
  ∑ e₂ : Edge N₂, if Sym2.map (amalgEmb2 h₁ h₂) e₂.1 = e.1 then w₂ e₂ else 0

private lemma cutWeight_pushforward {M K : ℕ} (f : Fin M → Fin K) (hf : Function.Injective f)
    (w : Weight M) (W : Finset (Fin K)) :
    cutWeight (fun e : Edge K ↦ ∑ e₀ : Edge M, if Sym2.map f e₀.1 = e.1 then w e₀ else 0) W =
      cutWeight w (Finset.univ.filter fun v : Fin M ↦ f v ∈ W) := by
  classical
  rw [cutWeight_eq_sum_indicator, cutWeight_eq_sum_indicator]
  trans ∑ e : Edge K, ∑ e₀ : Edge M,
      if crossesCut W e ∧ Sym2.map f e₀.1 = e.1 then w e₀ else 0
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hc : crossesCut W e <;> simp [hc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
  have hnd : ¬ (Sym2.map f e₀.1).IsDiag := by
    rcases e₀ with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | _ a b =>
      simp only [Sym2.mk_isDiag_iff] at he₀
      change ¬ (s(f a, f b) : Sym2 (Fin K)).IsDiag
      rw [Sym2.mk_isDiag_iff]
      exact fun h ↦ he₀ (hf h)
  let e' : Edge K := ⟨Sym2.map f e₀.1, hnd⟩
  have hsum : (∑ e : Edge K, if crossesCut W e ∧ Sym2.map f e₀.1 = e.1 then w e₀ else 0) =
      if crossesCut W e' then w e₀ else 0 := by
    rw [Finset.sum_eq_single e']
    · simp [e']
    · intro e _ hne
      have : Sym2.map f e₀.1 ≠ e.1 := fun h ↦ hne (Subtype.ext h.symm)
      simp [this]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hsum]
  have hcross : crossesCut W e' ↔ crossesCut (Finset.univ.filter fun v ↦ f v ∈ W) e₀ := by
    rcases e₀ with ⟨e₀, he₀⟩
    induction e₀ using Sym2.ind with
    | _ a b =>
      simp [e', crossesCut]
  simp [hcross]

/-- Amalgamating two realizations $(K_{N_1}, w_1)$ of $S_1$ and $(K_{N_2}, w_2)$ of $S_2$ at the
extended terminals realizes $S_1 + S_2$ in $K_{N_1 + N_2 - (n + 1)}$. -/
theorem isRealizableIn_add_amalg {n N₁ N₂ : ℕ} (h₁ : n < N₁) (h₂ : n < N₂)
    {S₁ S₂ : SVec n} (hS₁ : IsRealizableIn h₁ S₁) (hS₂ : IsRealizableIn h₂ S₂) :
    IsRealizableIn (by omega : n < N₁ + N₂ - (n + 1)) (S₁ + S₂) := by
  rcases hS₁ with ⟨w₁, hw₁, rfl⟩
  rcases hS₂ with ⟨w₂, hw₂, rfl⟩
  let N := N₁ + N₂ - (n + 1)
  have hN : n < N := by omega
  let w : Weight N := liftWeight1 h₁ h₂ w₁ + liftWeight2 h₁ h₂ w₂
  refine ⟨w, fun e ↦ ?_, ?_⟩
  · exact add_nonneg
      (Finset.sum_nonneg fun e₁ _ ↦ by split_ifs <;> first | exact hw₁ e₁ | exact le_refl 0)
      (Finset.sum_nonneg fun e₂ _ ↦ by split_ifs <;> first | exact hw₂ e₂ | exact le_refl 0)
  ext I
  simp only [Pi.add_apply, sVecOfWeight_apply]
  apply le_antisymm
  · rw [le_minCutWeight_iff]
    intro W hW
    let W₁ : Finset (Fin N₁) := Finset.univ.filter fun v ↦ amalgEmb1 h₁ h₂ v ∈ W
    let W₂ : Finset (Fin N₂) := Finset.univ.filter fun v ↦ amalgEmb2 h₁ h₂ v ∈ W
    have hW₁ : IsCutFor h₁ I W₁ := by
      refine ⟨?_, fun i ↦ ?_⟩
      · simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and]
        have hs : amalgEmb1 h₁ h₂ (sinkVert (by omega)) = sinkVert (by omega) := by
          apply Fin.ext
          rw [amalgEmb1_val, sinkVert_val, sinkVert_val]
          simp
        rw [hs]; exact hW.1
      · simp only [W₁, Finset.mem_filter, Finset.mem_univ, true_and]
        have ht : amalgEmb1 h₁ h₂ (termVert h₁ i) = termVert hN i := by
          apply Fin.ext
          rw [amalgEmb1_val, termVert_val, termVert_val]
          have hne : i.1 ≠ N₁ - 1 := by omega
          simp [hne]
        rw [ht]; exact hW.2 i
    have hW₂ : IsCutFor h₂ I W₂ := by
      refine ⟨?_, fun i ↦ ?_⟩
      · simp only [W₂, Finset.mem_filter, Finset.mem_univ, true_and]
        have hs : amalgEmb2 h₁ h₂ (sinkVert (by omega)) = sinkVert (by omega) := by
          apply Fin.ext
          rw [amalgEmb2_val, sinkVert_val, sinkVert_val]
          have hlt : ¬ (N₂ - 1 < n) := by omega
          simp [hlt]
        rw [hs]; exact hW.1
      · simp only [W₂, Finset.mem_filter, Finset.mem_univ, true_and]
        have ht : amalgEmb2 h₁ h₂ (termVert h₂ i) = termVert hN i := by
          apply Fin.ext
          rw [amalgEmb2_val, termVert_val, termVert_val]
          simp [i.2]
        rw [ht]; exact hW.2 i
    have hcw : cutWeight w W = cutWeight w₁ W₁ + cutWeight w₂ W₂ := by
      rw [show w = liftWeight1 h₁ h₂ w₁ + liftWeight2 h₁ h₂ w₂ from rfl, cutWeight_add]
      unfold liftWeight1 liftWeight2
      rw [cutWeight_pushforward (amalgEmb1 h₁ h₂) (amalgEmb1_injective h₁ h₂) w₁ W,
        cutWeight_pushforward (amalgEmb2 h₁ h₂) (amalgEmb2_injective h₁ h₂) w₂ W]
    rw [hcw]
    exact add_le_add (minCutWeight_le h₁ w₁ hW₁) (minCutWeight_le h₂ w₂ hW₂)
  · obtain ⟨W₁, hW₁, hWeq₁⟩ := exists_cut_eq_minCutWeight h₁ w₁ I
    obtain ⟨W₂, hW₂, hWeq₂⟩ := exists_cut_eq_minCutWeight h₂ w₂ I
    let W : Finset (Fin N) :=
      W₁.image (amalgEmb1 h₁ h₂) ∪ W₂.image (amalgEmb2 h₁ h₂)
    have hpull1 : (Finset.univ.filter fun v : Fin N₁ ↦ amalgEmb1 h₁ h₂ v ∈ W) = W₁ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, W, Finset.mem_union,
        Finset.mem_image]
      constructor
      · rintro (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩)
        · rwa [← amalgEmb1_injective h₁ h₂ heq]
        · have hval := congrArg Fin.val heq
          rw [amalgEmb1_val, amalgEmb2_val] at hval
          by_cases hv : v.1 = N₁ - 1
          · simp only [hv, ↓reduceIte] at hval
            split_ifs at hval with hu1 hu2
            · omega
            · have huS : u = sinkVert (by omega) := Fin.ext (by simp [hu2])
              exact False.elim (hW₂.1 (huS ▸ hu))
            · omega
          · simp only [hv, ↓reduceIte] at hval
            split_ifs at hval with hu1 hu2
            · have hvi : v = termVert h₁ ⟨u.1, hu1⟩ := Fin.ext (by simp [hval])
              have hui : u = termVert h₂ ⟨u.1, hu1⟩ := Fin.ext (by simp)
              rw [hvi, hW₁.2, ← hW₂.2, ← hui]
              exact hu
            · omega
            · omega
      · intro hv; exact Or.inl ⟨v, hv, rfl⟩
    have hpull2 : (Finset.univ.filter fun v : Fin N₂ ↦ amalgEmb2 h₁ h₂ v ∈ W) = W₂ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, W, Finset.mem_union,
        Finset.mem_image]
      constructor
      · rintro (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩)
        · have hval := congrArg Fin.val heq
          rw [amalgEmb1_val, amalgEmb2_val] at hval
          by_cases hu1 : u.1 = N₁ - 1
          · have huS : u = sinkVert (by omega) := Fin.ext (by simp [hu1])
            exact False.elim (hW₁.1 (huS ▸ hu))
          · simp only [hu1, ↓reduceIte] at hval
            split_ifs at hval with hv1 hv2
            · have hui : u = termVert h₁ ⟨v.1, hv1⟩ := Fin.ext (by simp [hval])
              have hvi : v = termVert h₂ ⟨v.1, hv1⟩ := Fin.ext (by simp)
              rw [hvi, hW₂.2, ← hW₁.2, ← hui]
              exact hu
            · omega
            · omega
        · rwa [← amalgEmb2_injective h₁ h₂ heq]
      · intro hv; exact Or.inr ⟨v, hv, rfl⟩
    have hW : IsCutFor hN I W := by
      refine ⟨?_, fun i ↦ ?_⟩
      · simp only [W, Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
        refine ⟨fun u hu heq ↦ ?_, fun u hu heq ↦ ?_⟩
        · have hval := congrArg Fin.val heq
          rw [amalgEmb1_val, sinkVert_val] at hval
          split_ifs at hval with hu1
          · have huS : u = sinkVert (by omega) := Fin.ext (by simp [hu1])
            exact hW₁.1 (huS ▸ hu)
          · omega
        · have hval := congrArg Fin.val heq
          rw [amalgEmb2_val, sinkVert_val] at hval
          split_ifs at hval with hu1 hu2
          · omega
          · have huS : u = sinkVert (by omega) := Fin.ext (by simp [hu2])
            exact hW₂.1 (huS ▸ hu)
          · omega
      · have hi1 : amalgEmb1 h₁ h₂ (termVert h₁ i) = termVert hN i := by
          apply Fin.ext
          rw [amalgEmb1_val, termVert_val, termVert_val]
          have : i.1 ≠ N₁ - 1 := by omega
          simp [this]
        constructor
        · intro hmem
          have : termVert h₁ i ∈ Finset.univ.filter (fun v ↦ amalgEmb1 h₁ h₂ v ∈ W) := by
            simp [hi1, hmem]
          rw [hpull1] at this
          exact (hW₁.2 i).mp this
        · intro hiI
          exact Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨termVert h₁ i, (hW₁.2 i).mpr hiI, hi1⟩)
    calc minCutWeight hN w I
        ≤ cutWeight w W := minCutWeight_le hN w hW
      _ = cutWeight w₁ W₁ + cutWeight w₂ W₂ := by
          rw [show w = liftWeight1 h₁ h₂ w₁ + liftWeight2 h₁ h₂ w₂ from rfl, cutWeight_add]
          unfold liftWeight1 liftWeight2
          rw [cutWeight_pushforward (amalgEmb1 h₁ h₂) (amalgEmb1_injective h₁ h₂) w₁ W,
            cutWeight_pushforward (amalgEmb2 h₁ h₂) (amalgEmb2_injective h₁ h₂) w₂ W,
            hpull1, hpull2]
      _ = minCutWeight h₁ w₁ I + minCutWeight h₂ w₂ I := by rw [hWeq₁, hWeq₂]

/-- The holographic entropy cone $H_n$ as a subset of $\mathbb{R}^{2^n - 1}$ (Definition 1,
`def:hec`). -/
def hecSet (n : ℕ) : Set (SVec n) :=
  { S | ∃ (N : ℕ) (h : n < N), IsRealizableIn h S }

/-- Membership in `hecSet`. -/
@[simp] theorem mem_hecSet_iff {n : ℕ} {S : SVec n} :
    S ∈ hecSet n ↔ ∃ (N : ℕ) (h : n < N), IsRealizableIn h S := Iff.rfl

/-- The holographic entropy cone $H_n$ as a `PointedCone ℝ (SVec n)` (Definition 1). -/
def hecCone (n : ℕ) : PointedCone ℝ (SVec n) where
  carrier := hecSet n
  zero_mem' := ⟨n + 1, Nat.lt_succ_self n, isRealizableIn_zero (Nat.lt_succ_self n)⟩
  add_mem' := by
    rintro S₁ S₂ ⟨N₁, h₁, hS₁⟩ ⟨N₂, h₂, hS₂⟩
    exact ⟨N₁ + N₂ - (n + 1), by omega, isRealizableIn_add_amalg h₁ h₂ hS₁ hS₂⟩
  smul_mem' := by
    rintro ⟨c, hc⟩ S ⟨N, h, hS⟩
    exact ⟨N, h, isRealizableIn_smul h hc hS⟩

/-- Membership in `hecCone n` is equivalent to membership in `hecSet n`. -/
@[simp] theorem mem_hecCone_iff {n : ℕ} {S : SVec n} :
    S ∈ hecCone n ↔ ∃ (N : ℕ) (h : n < N), IsRealizableIn h S := Iff.rfl

/-- Every vector in `hecCone n` is coordinatewise nonnegative. -/
theorem hecCone_nonneg {n : ℕ} {S : SVec n} (hS : S ∈ hecCone n) (I : TermSet n) :
    0 ≤ S I := by
  rcases hS with ⟨_, _, hR⟩
  exact isRealizableIn_nonneg hR I

/-- `hecCone n` is a salient (pointed) cone: if $S \in H_n$ and $-S \in H_n$ then $S = 0$. -/
theorem hecCone_salient (n : ℕ) : ((hecCone n : PointedCone ℝ (SVec n)) :
    ConvexCone ℝ (SVec n)).Salient := by
  intro S hS hSne hnegS
  apply hSne
  ext I
  have h1 := hecCone_nonneg hS I
  have h2 := hecCone_nonneg hnegS I
  simp only [Pi.neg_apply, Pi.zero_apply] at h2 ⊢
  linarith

/-- The bounded realizability cone $H_{N, n} = \mathrm{conv}\{S \text{ realizable in } K_N\}$
(equation (2.10)). -/
def hecBoundCone {n N : ℕ} (h : n < N) : PointedCone ℝ (SVec n) :=
  PointedCone.hull ℝ { S : SVec n | IsRealizableIn h S }

/-- Definitional unfolding of `hecBoundCone`. -/
theorem hecBoundCone_def {n N : ℕ} (h : n < N) :
    hecBoundCone h = PointedCone.hull ℝ { S : SVec n | IsRealizableIn h S } := by rfl

/-- Realizability in $K_N$ implies membership in $H_{N, n}$. -/
theorem mem_hecBoundCone_of_isRealizableIn {n N : ℕ} {h : n < N} {S : SVec n}
    (hS : IsRealizableIn h S) : S ∈ hecBoundCone h :=
  PointedCone.subset_hull hS

/-- $H_{N, n} \subseteq H_n$. -/
theorem hecBoundCone_le_hecCone {n N : ℕ} (h : n < N) : hecBoundCone h ≤ hecCone n := by
  rw [hecBoundCone, Submodule.span_le]
  intro S hS
  exact ⟨N, h, hS⟩

/-- Every vector in $H_{N, n}$ is coordinatewise nonnegative. -/
theorem hecBoundCone_nonneg {n N : ℕ} {h : n < N} {S : SVec n}
    (hS : S ∈ hecBoundCone h) (I : TermSet n) : 0 ≤ S I :=
  hecCone_nonneg (hecBoundCone_le_hecCone h hS) I

/-- $H_{N, n}$ is a salient cone. -/
theorem hecBoundCone_salient {n N : ℕ} (h : n < N) :
    ((hecBoundCone h : PointedCone ℝ (SVec n)) : ConvexCone ℝ (SVec n)).Salient := by
  intro S hS hSne hnegS
  exact hecCone_salient n S (hecBoundCone_le_hecCone h hS) hSne
    (hecBoundCone_le_hecCone h hnegS)

/-! ### The lifted cone $P_{N, n}$ (Definition 2, Section 3.1) -/

/-- The lifted cone $P_{N, n}$ of pairs $(S, w)$ satisfying $S_I \le \|C(W)\|$ for all cuts $W$
of $I$ and $w(e) \ge 0$ for all $e \in E_N$ (Definition 2, system (3.1)). -/
def liftedCone {n N : ℕ} (h : n < N) : PointedCone ℝ (SVec n × Weight N) where
  carrier := { p | (∀ I : TermSet n, ∀ W : Finset (Fin N), IsCutFor h I W →
      p.1 I ≤ cutWeight p.2 W) ∧ (∀ e : Edge N, 0 ≤ p.2 e) }
  zero_mem' := ⟨fun _ W _ ↦ by simp, fun _ ↦ le_refl 0⟩
  add_mem' := by
    rintro ⟨S₁, w₁⟩ ⟨S₂, w₂⟩ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
    refine ⟨fun I W hW ↦ ?_, fun e ↦ add_nonneg (h1b e) (h2b e)⟩
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, cutWeight_add]
    exact add_le_add (h1a I W hW) (h2a I W hW)
  smul_mem' := by
    rintro ⟨c, hc⟩ ⟨S, w⟩ ⟨ha, hb⟩
    refine ⟨fun I W hW ↦ ?_, fun e ↦ mul_nonneg hc (hb e)⟩
    change c * S I ≤ cutWeight (c • w) W
    rw [cutWeight_smul]
    exact mul_le_mul_of_nonneg_left (ha I W hW) hc

/-- Membership characterization for `liftedCone`. -/
@[simp] theorem mem_liftedCone_iff {n N : ℕ} (h : n < N) (p : SVec n × Weight N) :
    p ∈ liftedCone h ↔
      (∀ I : TermSet n, ∀ W : Finset (Fin N), IsCutFor h I W → p.1 I ≤ cutWeight p.2 W) ∧
      (∀ e : Edge N, 0 ≤ p.2 e) := Iff.rfl

/-- Every valid pair $(S, w)$ in $K_N$ belongs to $P_{N, n}$. -/
theorem mem_liftedCone_of_isValidPair {n N : ℕ} {h : n < N} {S : SVec n} {w : Weight N}
    (hp : IsValidPair h S w) : (S, w) ∈ liftedCone h := by
  rcases hp with ⟨hw, rfl⟩
  exact ⟨fun I W hW ↦ minCutWeight_le h w hW, hw⟩

/-- $P_{N, n}$ is a salient (pointed) cone. -/
theorem liftedCone_salient {n N : ℕ} (h : n < N) :
    ((liftedCone h : PointedCone ℝ (SVec n × Weight N)) :
      ConvexCone ℝ (SVec n × Weight N)).Salient := by
  intro p hp hpne hnegp
  apply hpne
  have hw : p.2 = 0 := by
    ext e
    have h1 := hp.2 e
    have h2 := hnegp.2 e
    simp only [Prod.snd_neg, Pi.neg_apply, Pi.zero_apply] at h2 ⊢
    linarith
  have hS : p.1 = 0 := by
    ext I
    have hW := image_termVert_isCutFor h I
    have h1 := hp.1 I _ hW
    have h2 := hnegp.1 I _ hW
    simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, Pi.zero_apply, hw, neg_zero,
      cutWeight_zero] at h1 h2 ⊢
    linarith
  exact Prod.ext hS hw

/-! ### Subadditivity and Araki-Lieb inequalities (Section 2.2) -/

/-- Subadditivity (SA, equation (2.11)): for non-empty $I, J \subseteq [n]$ and
$S \in H_n$, $S_{I \cup J} \le S_I + S_J$. -/
theorem subadditivity_hecCone {n : ℕ} {S : SVec n} (hS : S ∈ hecCone n)
    (I J : TermSet n) :
    S ⟨I.1 ∪ J.1, I.2.mono Finset.subset_union_left⟩ ≤ S I + S J := by
  rcases hS with ⟨N, h, w, hw, rfl⟩
  obtain ⟨W₁, hW₁, hEq₁⟩ := exists_cut_eq_minCutWeight h w I
  obtain ⟨W₂, hW₂, hEq₂⟩ := exists_cut_eq_minCutWeight h w J
  have hU : IsCutFor h ⟨I.1 ∪ J.1, I.2.mono Finset.subset_union_left⟩ (W₁ ∪ W₂) := by
    refine ⟨?_, fun i ↦ ?_⟩
    · simp [hW₁.1, hW₂.1]
    · simp [Finset.mem_union, hW₁.2 i, hW₂.2 i]
  calc minCutWeight h w ⟨I.1 ∪ J.1, I.2.mono Finset.subset_union_left⟩
      ≤ cutWeight w (W₁ ∪ W₂) := minCutWeight_le h w hU
    _ ≤ cutWeight w W₁ + cutWeight w W₂ := cutWeight_union_le_add hw W₁ W₂
    _ = minCutWeight h w I + minCutWeight h w J := by rw [hEq₁, hEq₂]

/-- Araki-Lieb inequality: for disjoint non-empty $I, J \subseteq [n]$ and $S \in H_n$,
$S_I \le S_{I \cup J} + S_J$. -/
theorem arakiLieb_hecCone {n : ℕ} {S : SVec n} (hS : S ∈ hecCone n)
    {I J : TermSet n} (hdisj : Disjoint I.1 J.1) :
    S I ≤ S ⟨I.1 ∪ J.1, I.2.mono Finset.subset_union_left⟩ + S J := by
  rcases hS with ⟨N, h, w, hw, rfl⟩
  obtain ⟨W₁, hW₁, hEq₁⟩ := exists_cut_eq_minCutWeight h w
    ⟨I.1 ∪ J.1, I.2.mono Finset.subset_union_left⟩
  obtain ⟨W₂, hW₂, hEq₂⟩ := exists_cut_eq_minCutWeight h w J
  have hD : IsCutFor h I (W₁ \ W₂) := by
    refine ⟨?_, fun i ↦ ?_⟩
    · simp [hW₁.1]
    · simp only [Finset.mem_sdiff, hW₁.2 i, hW₂.2 i, Finset.mem_union]
      constructor
      · rintro ⟨hi | hj, hnj⟩
        · exact hi
        · exact False.elim (hnj hj)
      · intro hi
        exact ⟨Or.inl hi, Finset.disjoint_left.mp hdisj hi⟩
  calc minCutWeight h w I
      ≤ cutWeight w (W₁ \ W₂) := minCutWeight_le h w hD
    _ ≤ cutWeight w W₁ + cutWeight w W₂ := cutWeight_sdiff_le_add hw W₁ W₂
    _ = minCutWeight h w ⟨I.1 ∪ J.1, I.2.mono Finset.subset_union_left⟩ +
          minCutWeight h w J := by rw [hEq₁, hEq₂]

end Papers.arxiv_2102_07535
