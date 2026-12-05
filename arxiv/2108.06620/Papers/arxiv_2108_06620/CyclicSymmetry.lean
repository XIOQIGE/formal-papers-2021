module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Schulze, Cameron Millar, Arek
   Mazurek, William Baker, "States of self-stress in symmetric frameworks and applications",
   arXiv:2108.06620 (v1), https://arxiv.org/abs/2108.06620. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06620.PointGroups

/-!
# Half-Turn ($\mathcal{C}_2$) and Rotational ($\mathcal{C}_n$, $n \ge 3$) Symmetry

This module formalizes Sections 3.2 (lines 777--796) and 3.3 (lines 798--853) of Schulze, Millar,
Mazurek, and Baker (`arXiv:2108.06620v1`):

* **Section 3.2 ($\mathcal{C}_2 = \mathrm{Multiplicative}\,(\mathrm{ZMod}\,2)$)**: Mulliken
  characters $A, B$ (`c2CharA`, `c2CharB`), `isCompleteCharSystem_c2`, Equation (6)
  (``), opposite parity of $k$ and $e_2$, planar trichotomy $(v_c, e_2) \in
  \{(0,0),(0,1),(1,0)\}$, Equation (7) (``), and Observations (i)--(ii)
  (`c2_planar_no_symmetry_detectable`, `c2_obs_two_vc_one`).
* **Section 3.3 ($\mathcal{C}_n = \mathrm{Multiplicative}\,(\mathrm{ZMod}\,n)$, $n \ge 3$)**:
  complex 1D characters $A_t$ (`cnChar`), `isCompleteCharSystem_cn`, planar bar-shifting $e_g = 0$
  (`cn_fixedEdgeCount_eq_zero`), Equations (8)--(9) (``, ``),
  divisibility $n \mid (k + 3)$ and $n \mid (k + 1)$, complexified self-stress distributions, and
  Remark 3 decomposing the trivial rotation ($A_0$) and chiral translations ($A_1, A_{n-1}$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06620

open EuclideanGeometry
open scoped TensorProduct

private theorem even_card_fixed_iff_of_involutive {α : Type*} [Fintype α] [DecidableEq α]
    {f : α → α} (hf : Function.Involutive f) :
    Even (Fintype.card α) ↔ Even (Finset.univ.filter fun x : α ↦ f x = x).card := by
  let e := Fintype.equivFin α
  let f' : Fin (Fintype.card α) → Fin (Fintype.card α) := fun i ↦ e (f (e.symm i))
  have hf' : Function.Involutive f' := fun i ↦ by simp [f', hf (e.symm i)]
  have hcard : (Finset.univ.filter fun x : α ↦ f x ≠ x).card =
      (Finset.univ.filter fun i : Fin (Fintype.card α) ↦ f' i ≠ i).card :=
    Finset.card_bij (fun x _ ↦ e x)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
        (Finset.mem_filter.mp hx).2 (e.injective (by simpa [f'] using h))⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun i hi ↦ ⟨e.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦
        (Finset.mem_filter.mp hi).2 (by simpa [f'] using congr_arg e h)⟩, e.apply_symm_apply i⟩)
  let sLt := Finset.univ.filter fun i : Fin (Fintype.card α) ↦ i < f' i
  let sGt := Finset.univ.filter fun i : Fin (Fintype.card α) ↦ f' i < i
  have hunion : (Finset.univ.filter fun i : Fin (Fintype.card α) ↦ f' i ≠ i) = sLt ∪ sGt := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, sLt, sGt]
    exact ⟨fun h ↦ (lt_or_gt_of_ne h).symm,
      fun h heq ↦ h.elim (fun h1 ↦ lt_irrefl _ (heq ▸ h1)) (fun h2 ↦ lt_irrefl _ (heq ▸ h2))⟩
  have hdisj : Disjoint sLt sGt := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hbij : sLt.card = sGt.card := Finset.card_bij (fun i _ ↦ f' i)
    (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa [hf' i] using (Finset.mem_filter.mp hi).2⟩)
    (fun i₁ _ i₂ _ h ↦ by simpa [hf' i₁, hf' i₂] using congr_arg f' h)
    (fun j hj ↦ ⟨f' j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa [hf' j] using (Finset.mem_filter.mp hj).2⟩, hf' j⟩)
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
    (fun x : α ↦ f x = x)
  rw [Finset.card_univ, show (Finset.univ.filter fun x : α ↦ ¬ f x = x) =
    Finset.univ.filter (fun x : α ↦ f x ≠ x) from rfl, hcard, hunion,
    Finset.card_union_of_disjoint hdisj, ← hbij] at hpart
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨q - sLt.card, by omega⟩,
    fun ⟨q, hq⟩ ↦ ⟨q + sLt.card, by omega⟩⟩

/-! ### Section 3.2: Half-turn symmetry $\mathcal{C}_2$ -/

/-- Identity element $E \in \mathcal{C}_2 = \mathrm{Multiplicative}\,(\mathrm{ZMod}\,2)$. -/
def c2Id : Multiplicative (ZMod 2) := Multiplicative.ofAdd 0
theorem c2Id_def : c2Id = Multiplicative.ofAdd 0 := by rfl
@[simp] theorem c2Id_eq_one : c2Id = 1 := by rfl

/-- Half-turn rotation $C_2 \in \mathcal{C}_2 = \mathrm{Multiplicative}\,(\mathrm{ZMod}\,2)$. -/
def c2HalfTurn : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
theorem c2HalfTurn_def : c2HalfTurn = Multiplicative.ofAdd 1 := by rfl
@[simp] theorem c2HalfTurn_mul_self : c2HalfTurn * c2HalfTurn = 1 := by decide
@[simp] theorem c2HalfTurn_inv : c2HalfTurn⁻¹ = c2HalfTurn := by decide
theorem c2Id_ne_c2HalfTurn : c2Id ≠ c2HalfTurn := by decide

/-- Every element of $\mathcal{C}_2$ is either $E$ or $C_2$. -/
theorem eq_c2Id_or_c2HalfTurn (g : Multiplicative (ZMod 2)) : g = c2Id ∨ g = c2HalfTurn := by
  have h : Multiplicative.toAdd g = 0 ∨ Multiplicative.toAdd g = 1 := by revert g; decide
  exact h.imp (fun h0 ↦ Multiplicative.toAdd.injective h0)
    (fun h1 ↦ Multiplicative.toAdd.injective h1)

private theorem card_c2 : Fintype.card (Multiplicative (ZMod 2)) = 2 := by decide

private theorem sum_c2 {M : Type*} [AddCommMonoid M] (f : Multiplicative (ZMod 2) → M) :
    (∑ g : Multiplicative (ZMod 2), f g) = f c2Id + f c2HalfTurn := by
  have huniv : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {c2Id, c2HalfTurn} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact eq_c2Id_or_c2HalfTurn g
  rw [huniv, Finset.sum_pair c2Id_ne_c2HalfTurn]

/-- Fully-symmetric Mulliken character $A = (1, 1)$ of $\mathcal{C}_2$. -/
def c2CharA : Multiplicative (ZMod 2) → ℝ := fun _ ↦ 1
@[simp] theorem c2CharA_apply (g : Multiplicative (ZMod 2)) : c2CharA g = 1 := by rfl

/-- Anti-symmetric Mulliken character $B = (1, -1)$ of $\mathcal{C}_2$. -/
def c2CharB (g : Multiplicative (ZMod 2)) : ℝ := if g = 1 then 1 else -1
@[simp] theorem c2CharB_one : c2CharB 1 = 1 := by rfl
theorem c2CharB_c2Id : c2CharB c2Id = 1 := by rfl
@[simp] theorem c2CharB_c2HalfTurn : c2CharB c2HalfTurn = -1 := by
  rw [c2CharB, ← c2Id_eq_one]; simp only [c2Id_ne_c2HalfTurn.symm, ↓reduceIte]

@[simp] theorem charInner_c2CharA_self : charInner c2CharA c2CharA = 2 := by
  rw [charInner_def, sum_c2]; norm_num
@[simp] theorem charInner_c2CharB_self : charInner c2CharB c2CharB = 2 := by
  rw [charInner_def, sum_c2]; simp; norm_num

/-- The $A$-character projector in $\mathbb{R}[\mathcal{C}_2]$ is idempotent. -/
theorem isIdempotentElem_charProjector_c2CharA :
    IsIdempotentElem (charProjector ℝ 1 c2CharA) := by
  refine isIdempotentElem_charProjector_of_conv (by norm_num) fun h ↦ ?_
  rw [sum_c2, card_c2]; rcases eq_c2Id_or_c2HalfTurn h with rfl | rfl <;> norm_num

/-- The $B$-character projector in $\mathbb{R}[\mathcal{C}_2]$ is idempotent. -/
theorem isIdempotentElem_charProjector_c2CharB :
    IsIdempotentElem (charProjector ℝ 1 c2CharB) := by
  refine isIdempotentElem_charProjector_of_conv (by norm_num) fun h ↦ ?_
  rw [sum_c2, card_c2]; rcases eq_c2Id_or_c2HalfTurn h with rfl | rfl
  · simp; norm_num
  · rw [show (c2Id⁻¹ * c2HalfTurn)⁻¹ = c2HalfTurn by decide,
      show (c2HalfTurn⁻¹ * c2HalfTurn)⁻¹ = c2Id by decide]; simp; norm_num

/-- $(A, B)$ forms a complete orthogonal central character system for $\mathcal{C}_2$. -/
theorem isCompleteCharSystem_c2 : IsCompleteCharSystem ℝ ![1, 1] ![c2CharA, c2CharB] where
  idempotent i := by
    fin_cases i
    · exact isIdempotentElem_charProjector_c2CharA
    · exact isIdempotentElem_charProjector_c2CharB
  orthogonal i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · refine charProjector_mul_eq_zero_of_conv 1 1 fun h ↦ ?_
      rw [sum_c2]; rcases eq_c2Id_or_c2HalfTurn h with rfl | rfl
      · simp
      · rw [show (c2Id⁻¹ * c2HalfTurn)⁻¹ = c2HalfTurn by decide,
          show (c2HalfTurn⁻¹ * c2HalfTurn)⁻¹ = c2Id by decide]; simp
    · refine charProjector_mul_eq_zero_of_conv 1 1 fun h ↦ ?_
      rw [sum_c2]; rcases eq_c2Id_or_c2HalfTurn h with rfl | rfl <;> simp
    · exact absurd rfl hij
  sum_eq_one := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      charProjector_def, card_c2, sum_c2, c2Id_eq_one, inv_one, c2HalfTurn_inv, c2CharA_apply,
      c2CharB_one, c2CharB_c2HalfTurn, Nat.cast_one, Nat.cast_ofNat, smul_add,
      MonoidAlgebra.smul_single']
    rw [add_add_add_comm, ← MonoidAlgebra.single_add, ← MonoidAlgebra.single_add]
    norm_num; exact MonoidAlgebra.one_def.symm

/-- `cyclicPlaneRep 2 c2HalfTurn` acts on $\mathbb{R}^2$ as half-turn rotation `rotPlane π`. -/
theorem cyclicPlaneRep_two_c2HalfTurn : cyclicPlaneRep 2 c2HalfTurn = rotPlane Real.pi := by
  rw [c2HalfTurn_def, cyclicPlaneRep_ofAdd, dihedralAngle_def]
  congr 1; change 2 * Real.pi * ((1 : ℕ) : ℝ) / (2 : ℝ) = Real.pi; ring

section HalfTurnParityAndPlanar

variable {V : Type*} [Finite V] [MulAction (Multiplicative (ZMod 2)) V] {G : SimpleGraph V}

/-- **Parity of $k$ and $e_2$** (Section 3.2, line 783): $k$ is even if and only if $e_2$ is odd. -/
theorem c2_even_freedomNumber_iff_odd_fixedEdgeCount
    (hG : IsGraphSymmetry (Multiplicative (ZMod 2)) G) :
    Even (freedomNumber G) ↔ Odd (fixedEdgeCount hG c2HalfTurn) := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : DecidableEq G.edgeSet := Classical.decEq G.edgeSet
  have hev := even_card_fixed_iff_of_involutive (f := smulEdge hG c2HalfTurn) fun e ↦ by
    rw [← smulEdge_mul, c2HalfTurn_mul_self, smulEdge_one]
  rw [← fixedEdgeCount_eq_card_filter hG c2HalfTurn] at hev
  rw [freedomNumber_eq_fintype_card, ← Nat.not_even_iff_odd, ← hev]
  refine ⟨fun ⟨q, hq⟩ ⟨r, hr⟩ ↦ ?_, fun hne ↦ ?_⟩
  · have hr' : (Fintype.card G.edgeSet : ℤ) = (r : ℤ) + (r : ℤ) := by exact_mod_cast hr
    omega
  · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hne
    exact ⟨(Fintype.card V : ℤ) - (r : ℤ) - 2, by omega⟩

/-- **Parity of $k$ and $e_2$** (odd-$k$ form, Section 3.2, line 783). -/
theorem c2_odd_freedomNumber_iff_even_fixedEdgeCount
    (hG : IsGraphSymmetry (Multiplicative (ZMod 2)) G) :
    Odd (freedomNumber G) ↔ Even (fixedEdgeCount hG c2HalfTurn) := by
  rw [← Int.not_even_iff_odd, c2_even_freedomNumber_iff_odd_fixedEdgeCount hG, Nat.not_odd_iff_even]

/-- **Planar $(v_c, e_2)$ trichotomy** (Section 3.2, line 785): $(v_c, e_2) \in
\{(0, 0), (0, 1), (1, 0)\}$. -/
theorem c2_planar_trichotomy (hG : IsGraphSymmetry (Multiplicative (ZMod 2)) G)
    {p : V → Plane} (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (cyclicPlaneRep 2) p) :
    (fixedVertexCount V c2HalfTurn = 0 ∧ fixedEdgeCount hG c2HalfTurn = 0) ∨
      (fixedVertexCount V c2HalfTurn = 0 ∧ fixedEdgeCount hG c2HalfTurn = 1) ∨
      (fixedVertexCount V c2HalfTurn = 1 ∧ fixedEdgeCount hG c2HalfTurn = 0) := by
  have h := fixedVertexCount_add_fixedEdgeCount_halfTurn_le_one hG hpl hp
    cyclicPlaneRep_two_c2HalfTurn
  omega

/-- **Observations (i)--(ii), absence of symmetry-detectable states** (lines 791--795). -/
theorem c2_planar_no_symmetry_detectable (hG : IsGraphSymmetry (Multiplicative (ZMod 2)) G)
    {p : V → Plane} (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (cyclicPlaneRep 2) p) :
    max 0 (-((freedomNumber G - 2 * (fixedVertexCount V c2HalfTurn : ℤ) -
        (fixedEdgeCount hG c2HalfTurn : ℤ) + 1) / 2)) +
      max 0 (-((freedomNumber G + 2 * (fixedVertexCount V c2HalfTurn : ℤ) +
        (fixedEdgeCount hG c2HalfTurn : ℤ) - 1) / 2)) = max 0 (-freedomNumber G) ∧
    max 0 ((freedomNumber G - 2 * (fixedVertexCount V c2HalfTurn : ℤ) -
        (fixedEdgeCount hG c2HalfTurn : ℤ) + 1) / 2) +
      max 0 ((freedomNumber G + 2 * (fixedVertexCount V c2HalfTurn : ℤ) +
        (fixedEdgeCount hG c2HalfTurn : ℤ) - 1) / 2) = max 0 (freedomNumber G) := by
  rcases c2_planar_trichotomy hG hpl hp with ⟨hvc, he2⟩ | ⟨hvc, he2⟩ | ⟨hvc, he2⟩
  · obtain ⟨q, hq⟩ := (c2_odd_freedomNumber_iff_even_fixedEdgeCount hG).mpr (he2 ▸ Even.zero)
    rw [hvc, he2]; omega
  · obtain ⟨q, hq⟩ := (c2_even_freedomNumber_iff_odd_fixedEdgeCount hG).mpr (he2 ▸ ⟨0, by ring⟩)
    rw [hvc, he2]; omega
  · obtain ⟨q, hq⟩ := (c2_odd_freedomNumber_iff_even_fixedEdgeCount hG).mpr (he2 ▸ Even.zero)
    rw [hvc, he2]; omega

end HalfTurnParityAndPlanar

section HalfTurnMaxwell

variable {V : Type*} [Fintype V] [MulAction (Multiplicative (ZMod 2)) V] {G : SimpleGraph V}

/-- **Equation (6) (``), $A$-coefficient**: $(k - 2 v_c - e_2 + 1) / 2$. -/
theorem c2_charCoeff_c2CharA (hG : IsGraphSymmetry (Multiplicative (ZMod 2)) G)
    {p : V → Plane} (hp : IsEquivariantConfig (cyclicPlaneRep 2) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    charCoeff (fun g ↦
      (mechanismRep hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp).character g -
        (selfStressRep hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp).character g) c2CharA =
      ((freedomNumber G : ℝ) - 2 * (fixedVertexCount V c2HalfTurn : ℝ) -
        (fixedEdgeCount hG c2HalfTurn : ℝ) + 1) / 2 := by
  rw [charCoeff_def, charInner_c2CharA_self, charInner_def, sum_c2, c2Id_eq_one,
    symmetry_extended_maxwell_one hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp hspan,
    symmetry_extended_maxwell_halfTurn hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp hspan
      cyclicPlaneRep_two_c2HalfTurn]; simp; ring

/-- **Equation (6) (``), $B$-coefficient**: $(k + 2 v_c + e_2 - 1) / 2$. -/
theorem c2_charCoeff_c2CharB (hG : IsGraphSymmetry (Multiplicative (ZMod 2)) G)
    {p : V → Plane} (hp : IsEquivariantConfig (cyclicPlaneRep 2) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    charCoeff (fun g ↦
      (mechanismRep hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp).character g -
        (selfStressRep hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp).character g) c2CharB =
      ((freedomNumber G : ℝ) + 2 * (fixedVertexCount V c2HalfTurn : ℝ) +
        (fixedEdgeCount hG c2HalfTurn : ℝ) - 1) / 2 := by
  rw [charCoeff_def, charInner_c2CharB_self, charInner_def, sum_c2, c2Id_eq_one,
    symmetry_extended_maxwell_one hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp hspan,
    symmetry_extended_maxwell_halfTurn hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp hspan
      cyclicPlaneRep_two_c2HalfTurn]; simp; ring

/-- **Equation (6) (``), pointwise character identity**. -/
theorem c2_character_sub_eq (hG : IsGraphSymmetry (Multiplicative (ZMod 2)) G)
    {p : V → Plane} (hp : IsEquivariantConfig (cyclicPlaneRep 2) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) (g : Multiplicative (ZMod 2)) :
    (mechanismRep hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp).character g -
      (selfStressRep hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp).character g =
      (((freedomNumber G : ℝ) - 2 * (fixedVertexCount V c2HalfTurn : ℝ) -
          (fixedEdgeCount hG c2HalfTurn : ℝ) + 1) / 2) * c2CharA g +
        (((freedomNumber G : ℝ) + 2 * (fixedVertexCount V c2HalfTurn : ℝ) +
          (fixedEdgeCount hG c2HalfTurn : ℝ) - 1) / 2) * c2CharB g := by
  rcases eq_c2Id_or_c2HalfTurn g with rfl | rfl
  · rw [c2Id_eq_one, symmetry_extended_maxwell_one hG
      (isOrthogonalRepresentation_cyclicPlaneRep 2) hp hspan]; simp; ring
  · rw [symmetry_extended_maxwell_halfTurn hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp hspan
      cyclicPlaneRep_two_c2HalfTurn]; simp; ring

/-- **Equation (7) (``), case $v_c = e_2 = 0$**: $((k + 1)/2, (k - 1)/2)$. -/
theorem c2_charCoeff_of_vc_zero_e2_zero (hG : IsGraphSymmetry (Multiplicative (ZMod 2)) G)
    {p : V → Plane} (hp : IsEquivariantConfig (cyclicPlaneRep 2) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) (hvc : fixedVertexCount V c2HalfTurn = 0)
    (he2 : fixedEdgeCount hG c2HalfTurn = 0) :
    charCoeff (fun g ↦
        (mechanismRep hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp).character g -
          (selfStressRep hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp).character g)
        c2CharA = ((freedomNumber G : ℝ) + 1) / 2 ∧
      charCoeff (fun g ↦
        (mechanismRep hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp).character g -
          (selfStressRep hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp).character g)
        c2CharB = ((freedomNumber G : ℝ) - 1) / 2 := by
  rw [c2_charCoeff_c2CharA hG hp hspan, c2_charCoeff_c2CharB hG hp hspan, hvc, he2]; simp

/-- **Equation (7) (``), case $v_c = 0, e_2 = 1$**: $(k / 2, k / 2)$. -/
theorem c2_charCoeff_of_vc_zero_e2_one (hG : IsGraphSymmetry (Multiplicative (ZMod 2)) G)
    {p : V → Plane} (hp : IsEquivariantConfig (cyclicPlaneRep 2) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) (hvc : fixedVertexCount V c2HalfTurn = 0)
    (he2 : fixedEdgeCount hG c2HalfTurn = 1) :
    charCoeff (fun g ↦
        (mechanismRep hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp).character g -
          (selfStressRep hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp).character g)
        c2CharA = (freedomNumber G : ℝ) / 2 ∧
      charCoeff (fun g ↦
        (mechanismRep hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp).character g -
          (selfStressRep hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp).character g)
        c2CharB = (freedomNumber G : ℝ) / 2 := by
  rw [c2_charCoeff_c2CharA hG hp hspan, c2_charCoeff_c2CharB hG hp hspan, hvc, he2]; simp

/-- **Equation (7) (``), case $v_c = 1$**: $e_2 = 0$, odd $k$, and
multiplicities $((k - 1)/2, (k + 1)/2)$. -/
theorem c2_charCoeff_of_vc_one (hG : IsGraphSymmetry (Multiplicative (ZMod 2)) G)
    {p : V → Plane} (hpl : IsPlanarFramework G p)
    (hp : IsEquivariantConfig (cyclicPlaneRep 2) p) (hvc : fixedVertexCount V c2HalfTurn = 1) :
    fixedEdgeCount hG c2HalfTurn = 0 ∧ Odd (freedomNumber G) ∧
      charCoeff (fun g ↦
        (mechanismRep hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp).character g -
          (selfStressRep hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp).character g)
        c2CharA = ((freedomNumber G : ℝ) - 1) / 2 ∧
      charCoeff (fun g ↦
        (mechanismRep hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp).character g -
          (selfStressRep hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp).character g)
        c2CharB = ((freedomNumber G : ℝ) + 1) / 2 := by
  have hle := fixedVertexCount_add_fixedEdgeCount_halfTurn_le_one hG hpl hp
    cyclicPlaneRep_two_c2HalfTurn
  have he2 : fixedEdgeCount hG c2HalfTurn = 0 := by omega
  refine ⟨he2, (c2_odd_freedomNumber_iff_even_fixedEdgeCount hG).mpr (he2 ▸ Even.zero), ?_, ?_⟩
  · rw [c2_charCoeff_c2CharA hG hp hpl.affineSpan_eq_top, hvc, he2]; push_cast; ring
  · rw [c2_charCoeff_c2CharB hG hp hpl.affineSpan_eq_top, hvc, he2]; push_cast; ring

/-- **Observation (ii), self-stress distribution when $v_c = 1$** (line 794): when $v_c = 1$ and
$k = -2\ell - 1$ ($\ell \in \mathbb{N}$), $\dim(s \cap X_A) \ge \ell + 1$ and
$\dim(s \cap X_B) \ge \ell$. -/
theorem c2_obs_two_vc_one (hG : IsGraphSymmetry (Multiplicative (ZMod 2)) G)
    {p : V → Plane} (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (cyclicPlaneRep 2) p)
    (hvc : fixedVertexCount V c2HalfTurn = 1) {ℓ : ℕ}
    (hk : freedomNumber G = -2 * (ℓ : ℤ) - 1) :
    ℓ + 1 ≤ Module.finrank ℝ ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1
        c2CharA) ∧
      ℓ ≤ Module.finrank ℝ ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1
        c2CharB) := by
  obtain ⟨_, _, hA, hB⟩ := c2_charCoeff_of_vc_one hG hpl hp hvc
  rw [charCoeff_def, charInner_c2CharA_self] at hA
  rw [charCoeff_def, charInner_c2CharB_self] at hB
  refine ⟨finrank_selfStress_inf_isotypic_ge hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp
      isIdempotentElem_charProjector_c2CharA ?_,
    finrank_selfStress_inf_isotypic_ge hG (isOrthogonalRepresentation_cyclicPlaneRep 2) hp
      isIdempotentElem_charProjector_c2CharB ?_⟩
  · rw [card_c2]; push_cast; linarith [hA, show
      ((freedomNumber G : ℝ) - 1) / 2 = -(ℓ : ℝ) - 1 by rw [hk]; push_cast; ring]
  · rw [card_c2]; push_cast; linarith [hB, show
      ((freedomNumber G : ℝ) + 1) / 2 = -(ℓ : ℝ) by rw [hk]; push_cast; ring]

end HalfTurnMaxwell

/-! ### Section 3.3: Rotational symmetry $\mathcal{C}_n$ ($n \ge 3$) -/

/-- Complexification $\mathbb{C} \otimes_{\mathbb{R}} M$ of a real representation $\Phi$. -/
noncomputable def complexifyRep {Γ M : Type*} [Monoid Γ] [AddCommGroup M] [Module ℝ M]
    (Φ : Representation ℝ Γ M) : Representation ℂ Γ (ℂ ⊗[ℝ] M) where
  toFun g := (Φ g).baseChange ℂ
  map_one' := by ext x; simp
  map_mul' _ _ := by ext x; simp

@[simp] theorem complexifyRep_tmul {Γ M : Type*} [Monoid Γ] [AddCommGroup M] [Module ℝ M]
    (Φ : Representation ℝ Γ M) (g : Γ) (z : ℂ) (m : M) :
    complexifyRep Φ g (z ⊗ₜ[ℝ] m) = z ⊗ₜ[ℝ] Φ g m := by rfl

/-- Canonical generator $C_n \in \mathcal{C}_n = \mathrm{Multiplicative}\,(\mathrm{ZMod}\,n)$. -/
def cnGen (n : ℕ) : Multiplicative (ZMod n) := Multiplicative.ofAdd 1
theorem cnGen_def (n : ℕ) : cnGen n = Multiplicative.ofAdd 1 := by rfl

/-- Complex 1D character $A_t(C_n^j) = \epsilon_n^{t j}$ of $\mathcal{C}_n$ (line 800). -/
noncomputable def cnChar (n : ℕ) (t : Fin n) (g : Multiplicative (ZMod n)) : ℂ :=
  rootOfUnity n ^ (t.val * (Multiplicative.toAdd g).val)

theorem cnChar_def (n : ℕ) (t : Fin n) (g : Multiplicative (ZMod n)) :
    cnChar n t g = rootOfUnity n ^ (t.val * (Multiplicative.toAdd g).val) := by rfl

@[simp] theorem cnChar_zero_left {n : ℕ} [NeZero n] (g : Multiplicative (ZMod n)) :
    cnChar n 0 g = 1 := by simp [cnChar_def]
@[simp] theorem cnChar_one_right {n : ℕ} (t : Fin n) :
    cnChar n t 1 = 1 := by simp [cnChar_def, ZMod.val_zero]

theorem cnChar_ne_zero (n : ℕ) (t : Fin n) (g : Multiplicative (ZMod n)) :
    cnChar n t g ≠ 0 := by
  rw [cnChar_def, rootOfUnity_def]; exact pow_ne_zero _ (Complex.exp_ne_zero _)

/-- `cnChar n t` is a multiplicative homomorphism $\mathcal{C}_n \to \mathbb{C}$. -/
theorem cnChar_mul {n : ℕ} [NeZero n] (t : Fin n) (g₁ g₂ : Multiplicative (ZMod n)) :
    cnChar n t (g₁ * g₂) = cnChar n t g₁ * cnChar n t g₂ := by
  have hprim := isPrimitiveRoot_rootOfUnity (NeZero.ne n)
  let a := (Multiplicative.toAdd g₁).val; let b := (Multiplicative.toAdd g₂).val
  have hdiv : (a + b) % n + n * ((a + b) / n) = a + b := Nat.mod_add_div (a + b) n
  calc cnChar n t (g₁ * g₂)
    _ = rootOfUnity n ^ (t.val * ((a + b) % n)) *
          (rootOfUnity n ^ n) ^ (t.val * ((a + b) / n)) := by
        rw [cnChar_def, toAdd_mul, ZMod.val_add, hprim.pow_eq_one, one_pow, mul_one]
    _ = rootOfUnity n ^ (t.val * (a + b)) := by
        rw [← pow_mul, ← pow_add]; congr 1
        calc t.val * ((a + b) % n) + n * (t.val * ((a + b) / n))
          _ = t.val * (((a + b) % n) + n * ((a + b) / n)) := by ring
          _ = t.val * (a + b) := by rw [hdiv]
    _ = cnChar n t g₁ * cnChar n t g₂ := by rw [mul_add, pow_add, cnChar_def, cnChar_def]

private theorem sum_multiplicative_zmod {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M]
    (f : Multiplicative (ZMod n) → M) :
    (∑ g : Multiplicative (ZMod n), f g) =
      ∑ j ∈ Finset.range n, f (Multiplicative.ofAdd (j : ZMod n)) :=
  Finset.sum_bij (fun g _ ↦ (Multiplicative.toAdd g).val)
    (fun _ _ ↦ Finset.mem_range.mpr (ZMod.val_lt _))
    (fun _ _ _ _ h ↦ Multiplicative.toAdd.injective (ZMod.val_injective n h))
    (fun j hj ↦ ⟨Multiplicative.ofAdd (j : ZMod n), Finset.mem_univ _,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
    (fun g _ ↦ by rw [ZMod.natCast_zmod_val, ofAdd_toAdd])

/-- Character orthogonality $\langle A_{t_1}, A_{t_2} \rangle = n \delta_{t_1, t_2}$ on
$\mathcal{C}_n$. -/
theorem charInner_cnChar {n : ℕ} [NeZero n] (t₁ t₂ : Fin n) :
    charInner (cnChar n t₁) (cnChar n t₂) = if t₁ = t₂ then (n : ℂ) else 0 := by
  have hn0 : n ≠ 0 := NeZero.ne n
  have hprim := isPrimitiveRoot_rootOfUnity hn0
  by_cases h : t₁ = t₂
  · subst h; simp only [↓reduceIte, charInner_def]
    simp_rw [show ∀ g, cnChar n t₁ g * cnChar n t₁ g⁻¹ = 1 from fun g ↦ by
      rw [← cnChar_mul, mul_inv_cancel, cnChar_one_right], Finset.sum_const, Finset.card_univ,
      Fintype.card_multiplicative, ZMod.card, nsmul_eq_mul, mul_one]
  · simp only [h, ↓reduceIte, charInner_def, sum_multiplicative_zmod]
    have hterm : ∀ j ∈ Finset.range n,
        cnChar n t₁ (Multiplicative.ofAdd (j : ZMod n)) *
          cnChar n t₂ (Multiplicative.ofAdd (j : ZMod n))⁻¹ =
          rootOfUnity n ^ ((t₁.val + (n - t₂.val)) * j) := fun j hj ↦ by
      have hj_lt : j < n := Finset.mem_range.mp hj
      have hinv_j : cnChar n t₂ (Multiplicative.ofAdd (j : ZMod n))⁻¹ =
          rootOfUnity n ^ ((n - t₂.val) * j) := by
        apply mul_left_cancel₀ (cnChar_ne_zero n t₂ (Multiplicative.ofAdd (j : ZMod n)))
        rw [← cnChar_mul, mul_inv_cancel, cnChar_one_right, cnChar_def, toAdd_ofAdd,
          ZMod.val_natCast_of_lt hj_lt, ← pow_add,
          show t₂.val * j + (n - t₂.val) * j = n * j by
            calc t₂.val * j + (n - t₂.val) * j = (t₂.val + (n - t₂.val)) * j := by ring
              _ = n * j := by rw [show t₂.val + (n - t₂.val) = n by omega],
          pow_mul, hprim.pow_eq_one, one_pow]
      rw [hinv_j, cnChar_def, toAdd_ofAdd, ZMod.val_natCast_of_lt hj_lt, ← pow_add, add_mul]
    rw [Finset.sum_congr rfl hterm]
    refine sum_rootOfUnity_pow_eq_zero hn0 fun ⟨q, hq⟩ ↦ ?_
    have hne : t₁.val ≠ t₂.val := fun hv ↦ h (Fin.ext hv)
    rcases eq_or_ne q 0 with rfl | hq0
    · omega
    · rcases eq_or_ne q 1 with rfl | hq1
      · omega
      · have := Nat.mul_le_mul_left n (by omega : 2 ≤ q); omega

/-- Each character projector `charProjector ℂ 1 (cnChar n t)` is idempotent. -/
theorem isIdempotentElem_charProjector_cnChar {n : ℕ} [NeZero n] (t : Fin n) :
    IsIdempotentElem (charProjector ℂ 1 (cnChar n t)) := by
  refine isIdempotentElem_charProjector_of_conv (by norm_num) fun h ↦ ?_
  simp_rw [show ∀ g, cnChar n t g⁻¹ * cnChar n t (g⁻¹ * h)⁻¹ = cnChar n t h⁻¹ from fun g ↦ by
    rw [← cnChar_mul, mul_inv_rev, inv_inv, mul_comm g⁻¹, mul_assoc, mul_inv_cancel, mul_one],
    Finset.sum_const, Finset.card_univ, Fintype.card_multiplicative, ZMod.card, nsmul_eq_mul,
    Nat.cast_one, div_one]

/-- $(A_t)_{t \in \mathrm{Fin}\,n}$ forms a complete orthogonal character system for $\mathcal{C}_n$
over $\mathbb{C}$. -/
theorem isCompleteCharSystem_cn {n : ℕ} [NeZero n] :
    IsCompleteCharSystem ℂ (fun _ : Fin n ↦ 1) (cnChar n) where
  idempotent t := isIdempotentElem_charProjector_cnChar t
  orthogonal t₁ t₂ hne := by
    refine charProjector_mul_eq_zero_of_conv 1 1 fun h ↦ ?_
    simp_rw [show ∀ g, cnChar n t₁ g⁻¹ * cnChar n t₂ (g⁻¹ * h)⁻¹ =
      cnChar n t₂ h⁻¹ * (cnChar n t₂ g * cnChar n t₁ g⁻¹) from fun g ↦ by
        rw [mul_inv_rev, inv_inv, cnChar_mul]; ring, ← Finset.mul_sum]
    rw [← charInner_def, charInner_cnChar]; simp [hne.symm]
  sum_eq_one := by
    have hn0 : n ≠ 0 := NeZero.ne n
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    simp only [charProjector_def, Fintype.card_multiplicative, ZMod.card, Nat.cast_one,
      ← Finset.smul_sum]
    rw [Finset.sum_comm]
    have hsum_g : ∀ g : Multiplicative (ZMod n),
        (∑ t : Fin n, MonoidAlgebra.single g (cnChar n t g⁻¹)) =
          if g = 1 then MonoidAlgebra.single 1 (n : ℂ) else 0 := fun g ↦ by
      have hsingle : (∑ t : Fin n, MonoidAlgebra.single g (cnChar n t g⁻¹)) =
          MonoidAlgebra.single g (∑ t : Fin n, cnChar n t g⁻¹) := by
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.single_add, ih]
      rw [hsingle]
      by_cases hg1 : g = 1
      · subst hg1; simp [Finset.sum_const]
      · simp only [hg1, ↓reduceIte]
        have hg_ne : Multiplicative.toAdd g⁻¹ ≠ 0 := fun h0 ↦
          hg1 (inv_eq_one.mp (Multiplicative.toAdd.injective h0))
        let j := (Multiplicative.toAdd g⁻¹).val
        have hj0 : j ≠ 0 := fun h0 ↦ hg_ne ((ZMod.val_eq_zero _).mp h0)
        have hndvd : ¬ n ∣ j := fun hd ↦ by
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hd
          have := ZMod.val_lt (Multiplicative.toAdd g⁻¹); omega
        have hbij : (∑ t : Fin n, cnChar n t g⁻¹) =
            ∑ k ∈ Finset.range n, rootOfUnity n ^ (j * k) :=
          Finset.sum_bij (fun t _ ↦ t.val) (fun t _ ↦ Finset.mem_range.mpr t.2)
            (fun _ _ _ _ ↦ Fin.ext)
            (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
            (fun t _ ↦ by rw [cnChar_def, mul_comm])
        rw [hbij, sum_rootOfUnity_pow_eq_zero hn0 hndvd, MonoidAlgebra.single_zero]
    simp_rw [hsum_g]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, MonoidAlgebra.smul_single',
      one_div_mul_cancel hnC, MonoidAlgebra.one_def]

/-! ### Planar geometry, Equations (8)--(9), divisibility, and Remark 3 for $\mathcal{C}_n$ -/

private theorem dihedralAngle_half_bounds {n : ℕ} [NeZero n] {i : ZMod n} (hi : i ≠ 0) :
    0 < dihedralAngle n i / 2 ∧ dihedralAngle n i / 2 < Real.pi := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun h0 ↦ hi ((ZMod.val_eq_zero i).mp h0)
  have hpi := Real.pi_pos
  refine ⟨by rw [dihedralAngle_def]; positivity, ?_⟩
  rw [dihedralAngle_def, div_div, div_lt_iff₀ (by positivity)]
  have hltR : (i.val : ℝ) < (n : ℝ) := by exact_mod_cast ZMod.val_lt i
  nlinarith

private theorem cos_dihedralAngle_ne_one_of_ne_zero {n : ℕ} [NeZero n] {i : ZMod n} (hi : i ≠ 0) :
    Real.cos (dihedralAngle n i) ≠ 1 := by
  obtain ⟨hpos, hlt⟩ := dihedralAngle_half_bounds hi
  have hsin := Real.sin_pos_of_pos_of_lt_pi hpos hlt
  intro hcos1
  have hc2 := Real.cos_two_mul (dihedralAngle n i / 2)
  have hcs := Real.cos_sq_add_sin_sq (dihedralAngle n i / 2)
  rw [show 2 * (dihedralAngle n i / 2) = dihedralAngle n i by ring, hcos1] at hc2
  nlinarith [sq_pos_of_pos hsin]

private theorem dihedralAngle_eq_pi_of_cos_eq_neg_one {n : ℕ} [NeZero n] {i : ZMod n}
    (hi : i ≠ 0) (hcos : Real.cos (dihedralAngle n i) = -1) :
    dihedralAngle n i = Real.pi := by
  obtain ⟨hφ_pos, hφ_lt⟩ := dihedralAngle_half_bounds hi
  set φ := dihedralAngle n i / 2
  have hc2 := Real.cos_two_mul φ
  rw [show 2 * φ = dihedralAngle n i by simp [φ]; ring, hcos] at hc2
  have hcos_φ : Real.cos φ = 0 := by nlinarith [sq_nonneg (Real.cos φ)]
  rcases lt_trichotomy φ (Real.pi / 2) with hlt | heq | hgt
  · linarith [Real.cos_pos_of_mem_Ioo (x := φ) ⟨by linarith [Real.pi_pos], hlt⟩]
  · simp only [φ] at heq; linarith
  · have hpos := Real.cos_pos_of_mem_Ioo (x := Real.pi - φ) ⟨by linarith, by linarith⟩
    rw [Real.cos_pi_sub] at hpos; linarith

private theorem cos_dihedralAngle_one_ne_neg_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    Real.cos (dihedralAngle n 1) ≠ -1 := by
  have h1_ne : (1 : ZMod n) ≠ 0 := fun h0 ↦ by
    have hv := congr_arg ZMod.val h0; rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv; omega
  intro hcos
  have hpi := dihedralAngle_eq_pi_of_cos_eq_neg_one h1_ne hcos
  rw [dihedralAngle_def, ZMod.val_one'' (by omega), Nat.cast_one, mul_one,
    div_eq_iff (by positivity : (n : ℝ) ≠ 0)] at hpi
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith [Real.pi_pos]

private theorem cos_dihedralAngle_neg {m : ℕ} [NeZero m] (i : ZMod m) :
    Real.cos (dihedralAngle m (-i)) = Real.cos (dihedralAngle m i) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  obtain ⟨q, hq⟩ : (m : ℤ) ∣ (((-i).val : ℤ) + (i.val : ℤ)) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
  have hqR := congr_arg (Int.cast (R := ℝ)) hq; push_cast at hqR
  have hang : dihedralAngle m (-i) = -dihedralAngle m i + (q : ℝ) * (2 * Real.pi) := by
    simp only [dihedralAngle_def]; field_simp [hm0]; linarith
  rw [hang, Real.cos_add_int_mul_two_pi, Real.cos_neg]

private theorem sum_cos_dihedralAngle_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    (∑ j ∈ Finset.range m, (Real.cos ((j : ℝ) * (2 * Real.pi) / (m : ℝ)) : ℂ)) = 0 := by
  let θ : ℕ → ℝ := fun j ↦ (j : ℝ) * (2 * Real.pi) / (m : ℝ)
  have hre : ∀ j : ℕ, Real.cos (θ j) = (rootOfUnity m ^ (1 * j)).re := fun j ↦ by
    have hexp : rootOfUnity m ^ (1 * j) = Complex.exp ((θ j : ℂ) * Complex.I) := by
      rw [one_mul, rootOfUnity_def, ← Complex.exp_nat_mul]; congr 1; simp only [θ]; push_cast; ring
    rw [hexp, Complex.exp_ofReal_mul_I_re]
  have hsumR : ∑ j ∈ Finset.range m, Real.cos (θ j) = 0 := by
    simp_rw [hre, ← Complex.re_sum]
    rw [sum_rootOfUnity_pow_eq_zero (by omega) (fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; omega), Complex.zero_re]
  rw [← Complex.ofReal_sum]; exact congr_arg Complex.ofReal hsumR

section RotationalPlanarShift

variable {n : ℕ} [NeZero n] {V : Type*} [Finite V] [MulAction (Multiplicative (ZMod n)) V]
  {G : SimpleGraph V}

/-- **Planar bar-shifting in $\mathcal{C}_n$ ($n \ge 3$)** (Section 3.3, line 802). -/
theorem cn_fixedEdgeCount_eq_zero (hn : 3 ≤ n)
    (hG : IsGraphSymmetry (Multiplicative (ZMod n)) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (cyclicPlaneRep n) p)
    {g : Multiplicative (ZMod n)} (hg : g ≠ 1) : fixedEdgeCount hG g = 0 := by
  have hi : Multiplicative.toAdd g ≠ 0 := fun h0 ↦ hg (Multiplicative.toAdd.injective h0)
  have h1_ne : (1 : ZMod n) ≠ 0 := fun h0 ↦ by
    have hv := congr_arg ZMod.val h0; rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv; omega
  by_cases hc : Real.cos (dihedralAngle n (Multiplicative.toAdd g)) = -1
  · exact fixedEdgeCount_halfTurn_eq_zero_of_comm_rot hG hpl hp (mul_comm g (cnGen n))
      (by rw [cyclicPlaneRep_apply, dihedralAngle_eq_pi_of_cos_eq_neg_one hi hc])
      (cyclicPlaneRep_apply n (cnGen n)) (cos_dihedralAngle_ne_one_of_ne_zero h1_ne)
      (cos_dihedralAngle_one_ne_neg_one hn)
  · exact fixedEdgeCount_rotPlane_eq_zero hG hpl.injective hp (cyclicPlaneRep_apply n g)
      (cos_dihedralAngle_ne_one_of_ne_zero hi) hc

private theorem cn_fixedVertexCount_eq_cnGen (hn : 3 ≤ n) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (cyclicPlaneRep n) p)
    {g : Multiplicative (ZMod n)} (hg : g ≠ 1) :
    fixedVertexCount V g = fixedVertexCount V (cnGen n) := by
  have hi : Multiplicative.toAdd g ≠ 0 := fun h0 ↦ hg (Multiplicative.toAdd.injective h0)
  have h1_ne : (1 : ZMod n) ≠ 0 := fun h0 ↦ by
    have hv := congr_arg ZMod.val h0; rw [ZMod.val_one'' (by omega), ZMod.val_zero] at hv; omega
  exact fixedVertexCount_eq_of_rotPlane hpl.injective hp (cyclicPlaneRep_apply n g)
    (cos_dihedralAngle_ne_one_of_ne_zero hi) (cyclicPlaneRep_apply n (cnGen n))
    (cos_dihedralAngle_ne_one_of_ne_zero h1_ne)

end RotationalPlanarShift

section RotationalMaxwell

variable {n : ℕ} [NeZero n] {V : Type*} [Fintype V] [MulAction (Multiplicative (ZMod n)) V]
  {G : SimpleGraph V}

/-- **Character vector for $v_c = 0$** (Section 3.3, lines 807 & 815). -/
theorem cn_character_sub_of_vc_zero (hn : 3 ≤ n)
    (hG : IsGraphSymmetry (Multiplicative (ZMod n)) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (cyclicPlaneRep n) p)
    (hvc : fixedVertexCount V (cnGen n) = 0) (g : Multiplicative (ZMod n)) :
    (mechanismRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp).character g -
      (selfStressRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp).character g =
      (if g = 1 then (freedomNumber G : ℝ) + 3 else 0) -
        2 * Real.cos (dihedralAngle n (Multiplicative.toAdd g)) - 1 := by
  by_cases hg : g = 1
  · subst hg; rw [symmetry_extended_maxwell_one hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp
      hpl.affineSpan_eq_top]; simp [dihedralAngle_def, ZMod.val_zero]; ring
  · simp only [hg, ↓reduceIte]
    rw [symmetry_extended_maxwell_rotPlane hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp
      hpl.affineSpan_eq_top (cyclicPlaneRep_apply n g),
      cn_fixedVertexCount_eq_cnGen hn hpl hp hg, hvc,
      cn_fixedEdgeCount_eq_zero hn hG hpl hp hg]; push_cast; ring

/-- **Character vector for $v_c = 1$** (Section 3.3, lines 812 & 816). -/
theorem cn_character_sub_of_vc_one (hn : 3 ≤ n)
    (hG : IsGraphSymmetry (Multiplicative (ZMod n)) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (cyclicPlaneRep n) p)
    (hvc : fixedVertexCount V (cnGen n) = 1) (g : Multiplicative (ZMod n)) :
    (mechanismRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp).character g -
      (selfStressRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp).character g =
      (if g = 1 then (freedomNumber G : ℝ) + 1 else 0) - 1 := by
  by_cases hg : g = 1
  · subst hg; rw [symmetry_extended_maxwell_one hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp
      hpl.affineSpan_eq_top]; simp
  · simp only [hg, ↓reduceIte]
    rw [symmetry_extended_maxwell_rotPlane hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp
      hpl.affineSpan_eq_top (cyclicPlaneRep_apply n g),
      cn_fixedVertexCount_eq_cnGen hn hpl hp hg, hvc,
      cn_fixedEdgeCount_eq_zero hn hG hpl hp hg]; push_cast; ring

/-- **Equation (8) (``), character multiplicities for $v_c = 0$**. -/
theorem cn_charCoeff_of_vc_zero (hn : 3 ≤ n)
    (hG : IsGraphSymmetry (Multiplicative (ZMod n)) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (cyclicPlaneRep n) p)
    (hvc : fixedVertexCount V (cnGen n) = 0) (t : Fin n) :
    charCoeff (fun g ↦
      (repBaseChange ℂ (mechanismRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp)).character
          g -
        (repBaseChange ℂ
          (selfStressRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp)).character g)
      (cnChar n t) =
      if t.val = 0 ∨ t.val = 1 ∨ t.val = n - 1 then ((freedomNumber G : ℂ) + 3) / (n : ℂ) - 1
      else ((freedomNumber G : ℂ) + 3) / (n : ℂ) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [charCoeff_def, charInner_cnChar t t]; simp only [↓reduceIte, charInner_def]
  let f : Multiplicative (ZMod n) → ℂ := fun g ↦
    (if g = 1 then (freedomNumber G : ℂ) + 3 else 0) -
      2 * (Real.cos (dihedralAngle n (Multiplicative.toAdd g)) : ℂ) - 1
  have hchar : ∀ g : Multiplicative (ZMod n),
      (repBaseChange ℂ (mechanismRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp)).character
          g -
        (repBaseChange ℂ
          (selfStressRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp)).character g =
        f g := fun g ↦ by
    rw [repBaseChange_character, repBaseChange_character, ← map_sub,
      cn_character_sub_of_vc_zero hn hG hpl hp hvc g]
    change (((if g = 1 then (freedomNumber G : ℝ) + 3 else 0) -
      2 * Real.cos (dihedralAngle n (Multiplicative.toAdd g)) - 1 : ℝ) : ℂ) = f g
    simp only [f, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_intCast, apply_ite Complex.ofReal]
  simp_rw [hchar]
  have hinv_sum : (∑ g, f g * cnChar n t g⁻¹) = ∑ g, f g * cnChar n t g := by
    refine Fintype.sum_bijective (·⁻¹) inv_bijective _ _ fun g ↦ ?_
    have hneg : Multiplicative.toAdd g⁻¹ = -Multiplicative.toAdd g := rfl
    by_cases hg1 : g = 1
    · subst hg1; simp
    · have hgi : g⁻¹ ≠ 1 := mt inv_eq_one.mp hg1
      simp only [f, hg1, hgi, ↓reduceIte, hneg, cos_dihedralAngle_neg]
  rw [hinv_sum, sum_multiplicative_zmod]
  have hsplit : (∑ j ∈ Finset.range n, f (Multiplicative.ofAdd (j : ZMod n)) *
        cnChar n t (Multiplicative.ofAdd (j : ZMod n))) =
      ((freedomNumber G : ℂ) + 3) -
        2 * (∑ j ∈ Finset.range n,
          rootOfUnity n ^ (t.val * j) * (Real.cos ((j : ℝ) * (2 * Real.pi) / (n : ℝ)) : ℂ)) -
        ∑ j ∈ Finset.range n, rootOfUnity n ^ (t.val * j) := by
    simp_rw [f, sub_mul, Finset.sum_sub_distrib]; congr 1
    · congr 1
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro j hj hj0
          have hne1 : Multiplicative.ofAdd (j : ZMod n) ≠ 1 := fun h1 ↦ hj0 (by
            have hv := congr_arg (fun x ↦ (Multiplicative.toAdd x).val) h1
            simpa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj), ZMod.val_zero] using hv)
          simp [hne1]
        · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (by omega)))
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < n := Finset.mem_range.mp hj
        rw [toAdd_ofAdd, dihedralAngle_def, ZMod.val_natCast_of_lt hj_lt, cnChar_def, toAdd_ofAdd,
          ZMod.val_natCast_of_lt hj_lt,
          show 2 * Real.pi * (j : ℝ) / (n : ℝ) = (j : ℝ) * (2 * Real.pi) / (n : ℝ) by ring]; ring
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [one_mul, cnChar_def, toAdd_ofAdd, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)]
  rw [hsplit]
  by_cases ht0 : t.val = 0
  · simp_rw [ht0, zero_mul, pow_zero, one_mul]
    rw [sum_cos_dihedralAngle_eq_zero (by omega)]
    simp only [true_or, ↓reduceIte, mul_zero, sub_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    field_simp [hn0]
  · have ht1 : 1 ≤ t.val := Nat.pos_of_ne_zero ht0
    have hndvd : ¬ n ∣ t.val := fun hd ↦ by have := Nat.le_of_dvd ht1 hd; have := t.2; omega
    rw [sum_rootOfUnity_pow_mul_cos_eq hn ht1 (by have := t.2; omega),
      sum_rootOfUnity_pow_eq_zero (NeZero.ne n) hndvd, sub_zero]
    by_cases ht_edge : t.val = 1 ∨ t.val = n - 1
    · simp only [ht0, false_or, ht_edge, ↓reduceIte]; field_simp [hn0]
    · simp only [ht0, false_or, ht_edge, ↓reduceIte, mul_zero, sub_zero, inv_mul_eq_div]

/-- **Equation (9) (``), character multiplicities for $v_c = 1$**. -/
theorem cn_charCoeff_of_vc_one (hn : 3 ≤ n)
    (hG : IsGraphSymmetry (Multiplicative (ZMod n)) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (cyclicPlaneRep n) p)
    (hvc : fixedVertexCount V (cnGen n) = 1) (t : Fin n) :
    charCoeff (fun g ↦
      (repBaseChange ℂ (mechanismRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp)).character
          g -
        (repBaseChange ℂ
          (selfStressRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp)).character g)
      (cnChar n t) =
      if t.val = 0 then ((freedomNumber G : ℂ) + 1) / (n : ℂ) - 1
      else ((freedomNumber G : ℂ) + 1) / (n : ℂ) := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [charCoeff_def, charInner_cnChar t t]; simp only [↓reduceIte, charInner_def]
  have hchar : ∀ g : Multiplicative (ZMod n),
      (repBaseChange ℂ (mechanismRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp)).character
          g -
        (repBaseChange ℂ
          (selfStressRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp)).character g =
        ((if g = 1 then (freedomNumber G : ℂ) + 1 else 0) - 1) := fun g ↦ by
    rw [repBaseChange_character, repBaseChange_character, ← map_sub,
      cn_character_sub_of_vc_one hn hG hpl hp hvc g]
    change (((if g = 1 then (freedomNumber G : ℝ) + 1 else 0) - 1 : ℝ) : ℂ) = _
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_zero,
      Complex.ofReal_intCast, apply_ite Complex.ofReal]
  simp_rw [hchar, sub_mul, Finset.sum_sub_distrib, one_mul]
  have hdelta : (∑ g : Multiplicative (ZMod n),
      (if g = 1 then (freedomNumber G : ℂ) + 1 else 0) * cnChar n t g⁻¹) =
      (freedomNumber G : ℂ) + 1 := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro g _ hg1; simp [hg1]
    · intro h1; exact False.elim (h1 (Finset.mem_univ 1))
  have hsum_char : (∑ g : Multiplicative (ZMod n), cnChar n t g⁻¹) =
      charInner (cnChar n 0) (cnChar n t) := by rw [charInner_def]; simp
  rw [hdelta, hsum_char, charInner_cnChar]
  by_cases ht0 : t.val = 0
  · have hteq : (0 : Fin n) = t := Fin.ext (by simpa using ht0.symm)
    simp only [ht0, hteq, ↓reduceIte]; field_simp [hn0]
  · have htne : (0 : Fin n) ≠ t := fun h ↦ ht0 (by simpa using (congr_arg Fin.val h).symm)
    simp only [ht0, htne, ↓reduceIte, sub_zero, inv_mul_eq_div]

private theorem cn_finrank_sub_complex
    (hG : IsGraphSymmetry (Multiplicative (ZMod n)) G) {p : V → Plane}
    (hp : IsEquivariantConfig (cyclicPlaneRep n) p) (t : Fin n) :
    (Module.finrank ℂ (isotypicSubmodule
        (repBaseChange ℂ (mechanismRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp)) 1
        (cnChar n t)) : ℂ) -
      (Module.finrank ℂ (isotypicSubmodule
        (repBaseChange ℂ (selfStressRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp)) 1
        (cnChar n t)) : ℂ) =
      charCoeff (fun g ↦
        (repBaseChange ℂ
          (mechanismRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp)).character g -
        (repBaseChange ℂ
          (selfStressRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp)).character g)
        (cnChar n t) := by
  rw [finrank_isotypicSubmodule _ (isIdempotentElem_charProjector_cnChar t),
    finrank_isotypicSubmodule _ (isIdempotentElem_charProjector_cnChar t), ← mul_sub,
    Fintype.card_multiplicative, ZMod.card, charCoeff_def, charInner_cnChar t t]
  simp only [↓reduceIte, Nat.cast_one, one_div]; congr 1
  rw [charInner_def, charInner_def, charInner_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ (sub_mul _ _ _).symm

private theorem cn_selfStress_finrank_ge_of_charCoeff
    (hG : IsGraphSymmetry (Multiplicative (ZMod n)) G) {p : V → Plane}
    (hp : IsEquivariantConfig (cyclicPlaneRep n) p) (t : Fin n) {c : ℕ}
    (hc : charCoeff (fun g ↦
        (repBaseChange ℂ
          (mechanismRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp)).character g -
        (repBaseChange ℂ
          (selfStressRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp)).character g)
        (cnChar n t) = -(c : ℂ)) :
    c ≤ Module.finrank ℂ (isotypicSubmodule
      (repBaseChange ℂ (selfStressRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp)) 1
      (cnChar n t)) := by
  have hC := (cn_finrank_sub_complex hG hp t).trans hc
  set dm := Module.finrank ℂ (isotypicSubmodule
    (repBaseChange ℂ (mechanismRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp)) 1
    (cnChar n t))
  set ds := Module.finrank ℂ (isotypicSubmodule
    (repBaseChange ℂ (selfStressRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp)) 1
    (cnChar n t))
  have hZ : (dm : ℤ) - (ds : ℤ) = -(c : ℤ) := by exact_mod_cast hC
  omega

/-- **Observation (i), self-stress distribution when $v_c = 0$ and $k = -\ell n - 3$**
(lines 838--839). -/
theorem cn_selfStress_distribution_of_vc_zero (hn : 3 ≤ n)
    (hG : IsGraphSymmetry (Multiplicative (ZMod n)) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (cyclicPlaneRep n) p)
    (hvc : fixedVertexCount V (cnGen n) = 0) {ℓ : ℕ}
    (hk : freedomNumber G = -(ℓ : ℤ) * (n : ℤ) - 3) :
    (∀ t : Fin n,
      (if t.val = 0 ∨ t.val = 1 ∨ t.val = n - 1 then ℓ + 1 else ℓ) ≤
        Module.finrank ℂ (isotypicSubmodule
          (repBaseChange ℂ (selfStressRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp)) 1
          (cnChar n t))) ∧
      (∑ t : Fin n, if t.val = 0 ∨ t.val = 1 ∨ t.val = n - 1 then ℓ + 1 else ℓ) =
        (-freedomNumber G).toNat := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine ⟨fun t ↦ ?_, ?_⟩
  · have hcc := cn_charCoeff_of_vc_zero hn hG hpl hp hvc t
    by_cases hcond : t.val = 0 ∨ t.val = 1 ∨ t.val = n - 1 <;>
      simp only [hcond, ↓reduceIte] at hcc ⊢ <;>
      exact cn_selfStress_finrank_ge_of_charCoeff hG hp t
        (hcc.trans (by rw [hk]; push_cast; field_simp [hn0]; ring))
  · let s3 : Finset (Fin n) := {0, ⟨1, by omega⟩, ⟨n - 1, by omega⟩}
    have hcard3 : s3.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton, Fin.ext_iff]; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]; omega
    have hrew : ∀ t : Fin n,
        (if t.val = 0 ∨ t.val = 1 ∨ t.val = n - 1 then ℓ + 1 else ℓ) =
          ℓ + if t ∈ s3 then 1 else 0 := fun t ↦ by
      have hmem : t ∈ s3 ↔ (t.val = 0 ∨ t.val = 1 ∨ t.val = n - 1) := by
        simp only [s3, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
      by_cases hc : t.val = 0 ∨ t.val = 1 ∨ t.val = n - 1
      · simp only [hc, hmem.mpr hc, ↓reduceIte]
      · simp only [hc, mt hmem.mp hc, ↓reduceIte, add_zero]
    simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter, hcard3]
    rw [show -freedomNumber G = ((ℓ * n + 3 : ℕ) : ℤ) by rw [hk]; push_cast; ring,
      Int.toNat_natCast]; ring

/-- **Observation (ii), self-stress distribution when $v_c = 1$ and $k = -\ell n - 1$**
(lines 841--842). -/
theorem cn_selfStress_distribution_of_vc_one (hn : 3 ≤ n)
    (hG : IsGraphSymmetry (Multiplicative (ZMod n)) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (cyclicPlaneRep n) p)
    (hvc : fixedVertexCount V (cnGen n) = 1) {ℓ : ℕ}
    (hk : freedomNumber G = -(ℓ : ℤ) * (n : ℤ) - 1) :
    (∀ t : Fin n,
      (if t.val = 0 then ℓ + 1 else ℓ) ≤
        Module.finrank ℂ (isotypicSubmodule
          (repBaseChange ℂ (selfStressRep hG (isOrthogonalRepresentation_cyclicPlaneRep n) hp)) 1
          (cnChar n t))) ∧
      (∑ t : Fin n, if t.val = 0 then ℓ + 1 else ℓ) = (-freedomNumber G).toNat := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine ⟨fun t ↦ ?_, ?_⟩
  · have hcc := cn_charCoeff_of_vc_one hn hG hpl hp hvc t
    by_cases hcond : t.val = 0 <;>
      simp only [hcond, ↓reduceIte] at hcc ⊢ <;>
      exact cn_selfStress_finrank_ge_of_charCoeff hG hp t
        (hcc.trans (by rw [hk]; push_cast; field_simp [hn0]; ring))
  · have hrew : ∀ t : Fin n, (if t.val = 0 then ℓ + 1 else ℓ) = ℓ + if t = 0 then 1 else 0 := by
      intro t; by_cases hc : t = 0
      · subst hc; simp
      · simp only [show t.val ≠ 0 from fun hv ↦ hc (Fin.ext hv), hc, ↓reduceIte, add_zero]
    simp_rw [hrew, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    rw [show -freedomNumber G = ((ℓ * n + 1 : ℕ) : ℤ) by rw [hk]; push_cast; ring,
      Int.toNat_natCast]; ring

end RotationalMaxwell

section RotationalDivisibility

variable {n : ℕ} [NeZero n] {V : Type*} [Finite V] [MulAction (Multiplicative (ZMod n)) V]
  {G : SimpleGraph V}

private theorem int_dvd_of_nat_sub_eq_div_sub_one {a : ℤ} {dm ds : ℕ}
    (hd : (dm : ℂ) - (ds : ℂ) = (a : ℂ) / (n : ℂ) - 1) : (n : ℤ) ∣ a := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hdC : (a : ℂ) = (((n : ℤ) * ((dm : ℤ) - (ds : ℤ) + 1) : ℤ) : ℂ) := by
    push_cast; field_simp [hn0] at hd; linear_combination -hd
  exact ⟨(dm : ℤ) - (ds : ℤ) + 1, Int.cast_injective hdC⟩

/-- **Observation (i), divisibility $n \mid (k + 3)$ when $v_c = 0$** (Section 3.3, line 837). -/
theorem cn_dvd_freedomNumber_add_three_of_vc_zero (hn : 3 ≤ n)
    (hG : IsGraphSymmetry (Multiplicative (ZMod n)) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (cyclicPlaneRep n) p)
    (hvc : fixedVertexCount V (cnGen n) = 0) : (n : ℤ) ∣ (freedomNumber G + 3) := by
  let _ : Fintype V := Fintype.ofFinite V
  have hdiff := cn_finrank_sub_complex hG hp 0
  rw [cn_charCoeff_of_vc_zero hn hG hpl hp hvc 0] at hdiff
  simp only [Fin.val_zero, true_or, ↓reduceIte] at hdiff
  exact int_dvd_of_nat_sub_eq_div_sub_one (n := n) (by push_cast; exact hdiff)

/-- **Observation (ii), divisibility $n \mid (k + 1)$ when $v_c = 1$** (Section 3.3, line 841). -/
theorem cn_dvd_freedomNumber_add_one_of_vc_one (hn : 3 ≤ n)
    (hG : IsGraphSymmetry (Multiplicative (ZMod n)) G) {p : V → Plane}
    (hpl : IsPlanarFramework G p) (hp : IsEquivariantConfig (cyclicPlaneRep n) p)
    (hvc : fixedVertexCount V (cnGen n) = 1) : (n : ℤ) ∣ (freedomNumber G + 1) := by
  let _ : Fintype V := Fintype.ofFinite V
  have hdiff := cn_finrank_sub_complex hG hp 0
  rw [cn_charCoeff_of_vc_one hn hG hpl hp hvc 0] at hdiff
  simp only [Fin.val_zero, ↓reduceIte] at hdiff
  exact int_dvd_of_nat_sub_eq_div_sub_one (n := n) (by push_cast; exact hdiff)

end RotationalDivisibility

section Remark3TrivialMotions

variable {n : ℕ} [NeZero n] {V : Type*} [MulAction (Multiplicative (ZMod n)) V]

private theorem mem_isotypic_cnChar_of_eigenvector {M : Type*} [AddCommGroup M] [Module ℂ M]
    (Φ : Representation ℂ (Multiplicative (ZMod n)) M) (t : Fin n) {v : M}
    (hv : ∀ g : Multiplicative (ZMod n), Φ g v = cnChar n t g • v) :
    v ∈ isotypicSubmodule Φ 1 (cnChar n t) := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [mem_isotypicSubmodule_iff]; refine ⟨v, ?_⟩
  simp only [charProjector_def, Fintype.card_multiplicative, ZMod.card, Nat.cast_one, map_smul,
    map_sum, Representation.asAlgebraHom_single, LinearMap.smul_apply, LinearMap.sum_apply]
  simp_rw [show ∀ g, cnChar n t g⁻¹ • (Φ g v) = v from fun g ↦ by
    rw [hv g, smul_smul, ← cnChar_mul, inv_mul_cancel, cnChar_one_right, one_smul],
    Finset.sum_const, Finset.card_univ, Fintype.card_multiplicative, ZMod.card]
  rw [← Nat.cast_smul_eq_nsmul ℂ n v, smul_smul, one_div_mul_cancel hnC, one_smul]

/-- **Remark 3, $A_0$-symmetry of the trivial rotation** (line 847). -/
theorem cn_planarRotationMotion_mem_isotypic_zero {p : V → Plane}
    (hp : IsEquivariantConfig (cyclicPlaneRep n) p) :
    (1 : ℂ) ⊗ₜ[ℝ] (fun i : V ↦ planarRotationMotion (p i)) ∈
      isotypicSubmodule (complexifyRep (velocityRep V (cyclicPlaneRep n))) 1 (cnChar n 0) := by
  refine mem_isotypic_cnChar_of_eigenvector _ 0 fun g ↦ ?_
  rw [cnChar_zero_left, one_smul, complexifyRep_tmul]; congr 1; ext i c
  have hcomm : ∀ (θ : ℝ) (y : Plane),
      rotPlane θ (planarRotationMotion y) = planarRotationMotion (rotPlane θ y) := by
    intro θ y; ext d; fin_cases d <;>
      simp [planarRotationMotion_apply_zero, planarRotationMotion_apply_one] <;> ring
  have hact : cyclicPlaneRep n g (p (g⁻¹ • i)) = p i := by
    have h := (hp g (g⁻¹ • i)).symm; rwa [smul_inv_smul] at h
  rw [velocityRep_apply, cyclicPlaneRep_apply, hcomm, ← cyclicPlaneRep_apply, hact]

/-- Chiral complexified translation $(1, -i)^V \in \mathbb{C} \otimes_{\mathbb{R}} (\mathbb{R}^2)^V$
transforming under $A_1$ (Remark 3, line 847). -/
noncomputable def cnTransPlus (V₀ : Type*) : ℂ ⊗[ℝ] (V₀ → Plane) :=
  (1 : ℂ) ⊗ₜ[ℝ] (fun _ : V₀ ↦ EuclideanSpace.single 0 (1 : ℝ)) -
    Complex.I ⊗ₜ[ℝ] (fun _ : V₀ ↦ EuclideanSpace.single 1 (1 : ℝ))

/-- Chiral complexified translation $(1, i)^V \in \mathbb{C} \otimes_{\mathbb{R}} (\mathbb{R}^2)^V$
transforming under $A_{n-1}$ (Remark 3, line 847). -/
noncomputable def cnTransMinus (V₀ : Type*) : ℂ ⊗[ℝ] (V₀ → Plane) :=
  (1 : ℂ) ⊗ₜ[ℝ] (fun _ : V₀ ↦ EuclideanSpace.single 0 (1 : ℝ)) +
    Complex.I ⊗ₜ[ℝ] (fun _ : V₀ ↦ EuclideanSpace.single 1 (1 : ℝ))

private theorem chiral_translation_action (s : ℂ) (hs : s ^ 2 = -1)
    (g : Multiplicative (ZMod n)) :
    let θ := dihedralAngle n (Multiplicative.toAdd g)
    let τ₀ : V → Plane := fun _ ↦ EuclideanSpace.single 0 1
    let τ₁ : V → Plane := fun _ ↦ EuclideanSpace.single 1 1
    complexifyRep (velocityRep V (cyclicPlaneRep n)) g ((1 : ℂ) ⊗ₜ[ℝ] τ₀ + s ⊗ₜ[ℝ] τ₁) =
      ((Real.cos θ : ℂ) - s * (Real.sin θ : ℂ)) • ((1 : ℂ) ⊗ₜ[ℝ] τ₀ + s ⊗ₜ[ℝ] τ₁) := by
  intro θ τ₀ τ₁
  have hv0 : velocityRep V (cyclicPlaneRep n) g τ₀ = Real.cos θ • τ₀ + Real.sin θ • τ₁ := by
    ext i c; fin_cases c <;> simp [τ₀, τ₁, θ]
  have hv1 : velocityRep V (cyclicPlaneRep n) g τ₁ = (-Real.sin θ) • τ₀ + Real.cos θ • τ₁ := by
    ext i c; fin_cases c <;> simp [τ₀, τ₁, θ]
  have hrt : ∀ (z : ℂ) (r : ℝ) (x : V → Plane), z ⊗ₜ[ℝ] (r • x) = (z * (r : ℂ)) ⊗ₜ[ℝ] x := by
    intro z r x; rw [← TensorProduct.smul_tmul, Complex.real_smul, mul_comm]
  rw [map_add, complexifyRep_tmul, complexifyRep_tmul, hv0, hv1, TensorProduct.tmul_add,
    TensorProduct.tmul_add, hrt, hrt, hrt, hrt, smul_add, TensorProduct.smul_tmul',
    TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one]
  calc ((1 * (Real.cos θ : ℂ)) ⊗ₜ[ℝ] τ₀ + (1 * (Real.sin θ : ℂ)) ⊗ₜ[ℝ] τ₁) +
        ((s * ((-Real.sin θ : ℝ) : ℂ)) ⊗ₜ[ℝ] τ₀ + (s * (Real.cos θ : ℂ)) ⊗ₜ[ℝ] τ₁)
    _ = ((1 * (Real.cos θ : ℂ)) ⊗ₜ[ℝ] τ₀ + (s * ((-Real.sin θ : ℝ) : ℂ)) ⊗ₜ[ℝ] τ₀) +
        ((1 * (Real.sin θ : ℂ)) ⊗ₜ[ℝ] τ₁ + (s * (Real.cos θ : ℂ)) ⊗ₜ[ℝ] τ₁) :=
        add_add_add_comm _ _ _ _
    _ = ((Real.cos θ : ℂ) - s * (Real.sin θ : ℂ)) ⊗ₜ[ℝ] τ₀ +
        (((Real.cos θ : ℂ) - s * (Real.sin θ : ℂ)) * s) ⊗ₜ[ℝ] τ₁ := by
        rw [← TensorProduct.add_tmul, ← TensorProduct.add_tmul]; congr 1
        · congr 1; rw [Complex.ofReal_neg]; ring
        · congr 1; linear_combination (Real.sin θ : ℂ) * hs

omit [NeZero n] in
private theorem cos_add_I_sin_dihedralAngle (g : Multiplicative (ZMod n)) :
    (Real.cos (dihedralAngle n (Multiplicative.toAdd g)) : ℂ) +
      Complex.I * (Real.sin (dihedralAngle n (Multiplicative.toAdd g)) : ℂ) =
      rootOfUnity n ^ (Multiplicative.toAdd g).val := by
  set θ := dihedralAngle n (Multiplicative.toAdd g)
  calc (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)
    _ = Complex.cos θ + Complex.sin θ * Complex.I := by
        rw [Complex.ofReal_cos, Complex.ofReal_sin]; ring
    _ = Complex.exp ((θ : ℂ) * Complex.I) := (Complex.exp_mul_I _).symm
    _ = rootOfUnity n ^ (Multiplicative.toAdd g).val := by
        rw [rootOfUnity_def, ← Complex.exp_nat_mul]
        congr 1; simp only [θ, dihedralAngle_def]; push_cast; ring

/-- **Remark 3, $A_1$-symmetry of `cnTransPlus`** (lines 846--847). -/
theorem cnTransPlus_mem_isotypic_one (hn : 3 ≤ n) :
    cnTransPlus V ∈ isotypicSubmodule (complexifyRep (velocityRep V (cyclicPlaneRep n))) 1
      (cnChar n ⟨1, by omega⟩) := by
  have hrew : cnTransPlus V = (1 : ℂ) ⊗ₜ[ℝ] (fun _ : V ↦ EuclideanSpace.single 0 1) +
      (-Complex.I) ⊗ₜ[ℝ] (fun _ : V ↦ EuclideanSpace.single 1 1) := by
    simp [cnTransPlus, sub_eq_add_neg, TensorProduct.neg_tmul]
  rw [hrew]
  refine mem_isotypic_cnChar_of_eigenvector _ ⟨1, by omega⟩ fun g ↦ ?_
  rw [chiral_translation_action (-Complex.I) (by rw [neg_sq, Complex.I_sq]) g]
  congr 1; rw [neg_mul, sub_neg_eq_add, cos_add_I_sin_dihedralAngle, cnChar_def, one_mul]

/-- **Remark 3, $A_{n-1}$-symmetry of `cnTransMinus`** (lines 846--847). -/
theorem cnTransMinus_mem_isotypic_sub_one (hn : 3 ≤ n) :
    cnTransMinus V ∈ isotypicSubmodule (complexifyRep (velocityRep V (cyclicPlaneRep n))) 1
      (cnChar n ⟨n - 1, by omega⟩) := by
  have hprim := isPrimitiveRoot_rootOfUnity (NeZero.ne n)
  refine mem_isotypic_cnChar_of_eigenvector _ ⟨n - 1, by omega⟩ fun g ↦ ?_
  dsimp [cnTransMinus]
  rw [chiral_translation_action Complex.I Complex.I_sq g]; congr 1
  set θ := dihedralAngle n (Multiplicative.toAdd g)
  have hexp := cos_add_I_sin_dihedralAngle g
  apply mul_left_cancel₀ (show ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) ≠ 0 by
    rw [hexp, rootOfUnity_def]; exact pow_ne_zero _ (Complex.exp_ne_zero _))
  have hp1 : ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) *
      ((Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ)) = 1 := by
    calc _ = (Real.cos θ : ℂ) ^ 2 - Complex.I ^ 2 * (Real.sin θ : ℂ) ^ 2 := by ring
      _ = (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      _ = 1 := by
          rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
            Real.cos_sq_add_sin_sq, Complex.ofReal_one]
  have hp2 : ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)) *
      cnChar n ⟨n - 1, by omega⟩ g = 1 := by
    rw [hexp, cnChar_def, ← pow_add,
      show (Multiplicative.toAdd g).val + (n - 1) * (Multiplicative.toAdd g).val =
        n * (Multiplicative.toAdd g).val by
        calc _ = (1 + (n - 1)) * (Multiplicative.toAdd g).val := by ring
          _ = _ := by rw [show 1 + (n - 1) = n by omega],
      pow_mul, hprim.pow_eq_one, one_pow]
  exact hp1.trans hp2.symm

/-- **Remark 3, kernel membership and non-triviality of `cnTransPlus` and `cnTransMinus`**
(`[ST, Lemma 6.7]`, line 846). -/
theorem cnTransPlus_and_Minus_mem_ker_rigidityOp [Nonempty V] (G : SimpleGraph V)
    (p : V → Plane) :
    cnTransPlus V ≠ 0 ∧ cnTransMinus V ≠ 0 ∧
      (rigidityOp G p).baseChange ℂ (cnTransPlus V) = 0 ∧
      (rigidityOp G p).baseChange ℂ (cnTransMinus V) = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  let ev : ℂ ⊗[ℝ] (V → Plane) →ₗ[ℝ] ℂ := TensorProduct.lift
    { toFun := fun z ↦
        { toFun := fun u ↦ z * ((u i₀ 0 : ℝ) : ℂ)
          map_add' := fun _ _ ↦ by simp [mul_add]
          map_smul' := fun _ _ ↦ by simp [mul_left_comm] }
      map_add' := fun _ _ ↦ by ext; simp [add_mul]
      map_smul' := fun _ _ ↦ by ext; simp [mul_assoc] }
  have hp_ne : cnTransPlus V ≠ 0 := fun h0 ↦
    one_ne_zero ((show ev (cnTransPlus V) = 1 by simp [cnTransPlus, ev]).symm.trans
      (by rw [h0, map_zero]))
  have hm_ne : cnTransMinus V ≠ 0 := fun h0 ↦
    one_ne_zero ((show ev (cnTransMinus V) = 1 by simp [cnTransMinus, ev]).symm.trans
      (by rw [h0, map_zero]))
  have htriv_ker : trivialFlexSubmodule p ≤ LinearMap.ker (rigidityOp G p) := by
    rw [ker_rigidityOp, infinitesimalFlexSubmodule_def]
    exact trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p
  have hker (c : Fin 2) : rigidityOp G p (fun _ : V ↦ EuclideanSpace.single c (1 : ℝ)) = 0 :=
    htriv_ker (translationSubmodule_le_trivialFlexSubmodule p
      (mem_translationSubmodule_iff.mpr ⟨_, fun _ ↦ rfl⟩))
  exact ⟨hp_ne, hm_ne, by simp [cnTransPlus, hker], by simp [cnTransMinus, hker]⟩

end Remark3TrivialMotions

end Papers.arxiv_2108_06620
