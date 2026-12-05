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
# Dihedral Symmetry $\mathcal{C}_{3v}$ and $\mathcal{C}_{4v}$, Parity Laws, and Affine Invariance

Formalizes Section 3.5 (``, lines 1097--1200) and the $v_c = 1$ analysis and affine
stress invariance of Example 4 (``, lines 1796--1806) in `arXiv:2108.06620v1`:
* Conjugacy and involution parity: `fixedVertexCount_conj`, `fixedEdgeCount_conj`,
  `even_card_edgeSet_iff_even_fixedEdgeCount_of_sq_eq_one`.
* $\mathcal{C}_{3v}$ (Section 3.5.1, Table 3, Eq. (13)): `isCompleteCharSystem_c3v`,
  `c3v_character_decomp_vc_zero`, `c3v_character_decomp_vc_one`, `c3v_finrank_sub_isotypic`,
  mod-$3$ and parity criteria, `c3v_vc_zero_nonpos_regimes`, `c3v_freedomNumber_eq_zero`.
* $\mathcal{C}_{4v}$ (Section 3.5.2, Example 4): `isCompleteCharSystem_c4v`,
  `c4v_character_decomp_vc_zero`, `c4v_character_decomp_vc_one`, `c4v_finrank_sub_isotypic`,
  evenness/mod-$4$ laws, `c4v_vc_zero_neg_regimes`, `c4v_vc_one_exceeds_c2v`.
* Affine invariance: `isSelfStress_affine_iff`, `selfStressSubmodule_affine_eq`,
  `selfStressDim_affine_eq`, `mechanismDim_affine_eq`, `isPlanarFramework_affine_iff`.
-/

public section
namespace Papers.arxiv_2108_06620
open EuclideanGeometry DihedralGroup

section ConjugacyAndParity
/-- Conjugacy invariance of unshifted vertex and bar counts (Section 3.5, lines 1099--1101). -/
theorem fixedVertexCount_conj (V : Type*) [Finite V] {Γ : Type*} [Group Γ] [MulAction Γ V]
    (h g : Γ) : fixedVertexCount V (h * g * h⁻¹) = fixedVertexCount V g := by
  let _ := Fintype.ofFinite V; let _ := Classical.decEq V
  rw [fixedVertexCount_eq_card_filter, fixedVertexCount_eq_card_filter]
  refine Finset.card_bij (fun i _ ↦ h⁻¹ • i) (fun _ hi ↦ ?_)
    (fun _ _ _ _ h' ↦ MulAction.injective h⁻¹ h') fun j hj ↦ ⟨h • j, ?_, inv_smul_smul h j⟩
  · simpa [Finset.mem_filter, mul_smul] using congr_arg (h⁻¹ • ·) (Finset.mem_filter.mp hi).2
  · simpa [Finset.mem_filter, mul_smul] using congr_arg (h • ·) (Finset.mem_filter.mp hj).2
private theorem even_card_of_involution {α : Type*} (f : α → α) (hinv : ∀ x, f (f x) = x) :
    ∀ n : ℕ, ∀ s : Finset α, s.card = n → (∀ x ∈ s, f x ∈ s ∧ f x ≠ x) → Even s.card := by
  classical
  intro n; induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro s _ hs; rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩; · simp
  have := Finset.card_erase_add_one (hs x hx).1
  have := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨(hs x hx).2.symm, hx⟩)
  refine (ih ((s.erase (f x)).erase x).card (by omega) _ rfl fun z hz ↦ ?_).add ⟨1, rfl⟩
    |>.imp fun _ _ ↦ by omega
  obtain ⟨hzx, hz'⟩ := Finset.mem_erase.mp hz; obtain ⟨hzy, hzs⟩ := Finset.mem_erase.mp hz'
  exact ⟨Finset.mem_erase.mpr ⟨fun h ↦ hzy (by rw [← hinv z, h]), Finset.mem_erase.mpr
    ⟨fun h ↦ hzx (by rw [← hinv z, h, hinv x]), (hs z hzs).1⟩⟩, (hs z hzs).2⟩
section EdgeSymm
variable {Γ V : Type*} [Group Γ] [MulAction Γ V] [Finite V] {G : SimpleGraph V}
  (hG : IsGraphSymmetry Γ G)
theorem fixedEdgeCount_conj (h g : Γ) : fixedEdgeCount hG (h * g * h⁻¹) = fixedEdgeCount hG g := by
  classical
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite G.edgeSet
  rw [fixedEdgeCount_eq_card_filter, fixedEdgeCount_eq_card_filter]
  refine Finset.card_bij (fun e _ ↦ smulEdge hG h⁻¹ e) (fun _ he ↦ ?_)
    (fun _ _ _ _ h' ↦ (smulEdge_bijective hG h⁻¹).1 h') fun e he ↦
      ⟨smulEdge hG h e, ?_, by rw [← smulEdge_mul, inv_mul_cancel, smulEdge_one]⟩
  · simpa [Finset.mem_filter, ← smulEdge_mul, show h⁻¹ * (h * g * h⁻¹) = g * h⁻¹ by group] using
      congr_arg (smulEdge hG h⁻¹) (Finset.mem_filter.mp he).2
  · simpa [Finset.mem_filter, ← smulEdge_mul, show h * g * h⁻¹ * h = h * g by group] using
      congr_arg (smulEdge hG h) (Finset.mem_filter.mp he).2
/-- Under any symmetry involution $g^2 = 1$, $e$ and $e_g$ have the same parity. -/
theorem even_card_edgeSet_iff_even_fixedEdgeCount_of_sq_eq_one {g : Γ} (hg : g * g = 1) :
    Even (Nat.card G.edgeSet) ↔ Even (fixedEdgeCount hG g) := by
  classical
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite G.edgeSet
  rw [Nat.card_eq_fintype_card, fixedEdgeCount_eq_card_filter]
  have hpart := congr_arg Finset.card (show (Finset.univ.filter fun e ↦ smulEdge hG g e = e) ∪
      (Finset.univ.filter fun e ↦ smulEdge hG g e ≠ e) = Finset.univ by ext e; simp [em])
  rw [Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁),
    Finset.card_univ] at hpart
  have hinv (e) : smulEdge hG g (smulEdge hG g e) = e := by rw [← smulEdge_mul, hg, smulEdge_one]
  obtain ⟨m, _⟩ := even_card_of_involution (smulEdge hG g) hinv _
    (Finset.univ.filter fun e ↦ smulEdge hG g e ≠ e) rfl fun e he ↦ ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_filter.mp he).2 ((hinv e).symm.trans h).symm⟩,
      (Finset.mem_filter.mp he).2⟩
  generalize (Finset.univ.filter fun e ↦ smulEdge hG g e = e).card = nf at hpart ⊢
  exact ⟨fun ⟨q, _⟩ ↦ ⟨q - m, by omega⟩, fun ⟨q, _⟩ ↦ ⟨q + m, by omega⟩⟩
end EdgeSymm
/-- Isotypic self-stress subspace $s \cap X_\chi$ of $(G, p)$. -/
noncomputable abbrev selfStressBlock {Γ V : Type*} [Group Γ] [Fintype Γ] [MulAction Γ V] [Fintype V]
    {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G) (p : V → Plane) (d : ℕ) (χ : Γ → ℝ) :=
  selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) d χ
/-- Dimension of the $\chi$-isotypic self-stress block of $(G, p)$. -/
noncomputable abbrev selfStressBlockDim {Γ V : Type*} [Group Γ] [Fintype Γ] [MulAction Γ V]
    [Fintype V] {G : SimpleGraph V} (hG : IsGraphSymmetry Γ G) (p : V → Plane) (d : ℕ)
    (χ : Γ → ℝ) : ℕ := Module.finrank ℝ ↥(selfStressBlock hG p d χ)
/-- Dimension of the $\chi$-isotypic mechanism block of a $\mathcal{C}_{nv}$-framework. -/
noncomputable abbrev dihedralMechBlockDim {n : ℕ} [NeZero n] {V : Type*}
    [MulAction (DihedralGroup n) V] {G : SimpleGraph V}
    (hG : IsGraphSymmetry (DihedralGroup n) G) {p : V → Plane}
    (hp : IsEquivariantConfig (dihedralPlaneRep n) p) (d : ℕ) (χ : DihedralGroup n → ℝ) : ℕ :=
  Module.finrank ℝ (isotypicSubmodule
    (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep n) hp) d χ)
private theorem cos_dihedralAngle_three (i : ZMod 3) (hi : i ≠ 0) :
    Real.cos (dihedralAngle 3 i) = -1 / 2 := by
  rw [dihedralAngle_def]; rcases (by revert i hi; decide : i = 1 ∨ i = 2) with rfl | rfl
  · rw [show ZMod.val (1 : ZMod 3) = 1 from rfl, show 2 * Real.pi * (1 : ℕ) / (3 : ℕ) =
      Real.pi - Real.pi / 3 by push_cast; ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  · rw [show ZMod.val (2 : ZMod 3) = 2 from rfl, show 2 * Real.pi * (2 : ℕ) / (3 : ℕ) =
      Real.pi / 3 + Real.pi by push_cast; ring, Real.cos_add_pi, Real.cos_pi_div_three]; ring
private theorem cos_dihedralAngle_four_odd {i : ZMod 4} (hi : i = 1 ∨ i = 3) :
    Real.cos (dihedralAngle 4 i) = 0 := by
  rw [dihedralAngle_def]; rcases hi with rfl | rfl
  · rw [show ZMod.val (1 : ZMod 4) = 1 from rfl,
      show 2 * Real.pi * (1 : ℕ) / (4 : ℕ) = Real.pi / 2 by push_cast; ring, Real.cos_pi_div_two]
  · rw [show ZMod.val (3 : ZMod 4) = 3 from rfl, show 2 * Real.pi * (3 : ℕ) / (4 : ℕ) =
      Real.pi / 2 + Real.pi by push_cast; ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
private theorem dihedralAngle_four_two : dihedralAngle 4 2 = Real.pi := by
  rw [dihedralAngle_def, show ZMod.val (2 : ZMod 4) = 2 from rfl]; push_cast; ring
private theorem isCompleteCharSystem_of_int {Γ ι : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    [Fintype ι] (d : ι → ℕ) (χ : ι → Γ → ℝ) (χZ : ι → Γ → ℤ) (hcast : ∀ i g, χ i g = (χZ i g : ℝ))
    (hd : ∀ i, 0 < d i) (hconv : ∀ i h, (d i : ℤ) * (∑ g : Γ, χZ i g⁻¹ * χZ i (g⁻¹ * h)⁻¹) =
      (Fintype.card Γ : ℤ) * χZ i h⁻¹)
    (horth : ∀ i j, i ≠ j → ∀ h, (∑ g : Γ, χZ i g⁻¹ * χZ j (g⁻¹ * h)⁻¹) = 0)
    (hsum : ∀ g : Γ, (∑ i : ι, (d i : ℤ) * χZ i g⁻¹) = if g = 1 then (Fintype.card Γ : ℤ) else 0) :
    IsCompleteCharSystem ℝ d χ where
  idempotent i := isIdempotentElem_charProjector_of_conv (hd i) fun h ↦ by
    rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_ne_zero.mpr (hd i).ne'), mul_comm]
    simp_rw [hcast]; exact_mod_cast hconv i h
  orthogonal i j hij := charProjector_mul_eq_zero_of_conv _ _ fun h ↦ by
    simp_rw [hcast]; exact_mod_cast horth i j hij h
  sum_eq_one := by
    let sh (g : Γ) : ℝ →+ MonoidAlgebra ℝ Γ :=
      ⟨⟨MonoidAlgebra.single g, MonoidAlgebra.single_zero g⟩, MonoidAlgebra.single_add g⟩
    simp_rw [charProjector_def, Finset.smul_sum, MonoidAlgebra.smul_single']; rw [Finset.sum_comm]
    simp_rw [show ∀ g c, MonoidAlgebra.single g c = sh g c from fun _ _ ↦ rfl, ← map_sum,
      show ∀ g c, sh g c = MonoidAlgebra.single g c from fun _ _ ↦ rfl,
      div_mul_eq_mul_div, ← Finset.sum_div]
    have hval (g : Γ) : (∑ i, (d i : ℝ) * χ i g⁻¹) / Fintype.card Γ = if g = 1 then 1 else 0 := by
      have hsg := hsum g; simp_rw [hcast]
      rw [show (∑ i, (d i : ℝ) * (χZ i g⁻¹ : ℝ)) = if g = 1 then (Fintype.card Γ : ℝ) else 0 by
        split_ifs at hsg ⊢ <;> exact_mod_cast hsg]
      split_ifs <;> [exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero); exact zero_div _]
    simp_rw [hval]; rw [Finset.sum_eq_single 1 (fun g _ hg ↦ by simp [hg]) (by simp)]
    simp only [↓reduceIte, ← MonoidAlgebra.one_def]
section CharSysHelpers
variable {Γ V ι : Type*} [Group Γ] [Fintype Γ] [Fintype V] [Fintype ι] [MulAction Γ V]
  {G : SimpleGraph V} {p : V → Plane} {τ : Representation ℝ Γ Plane} (hG : IsGraphSymmetry Γ G)
  (hτ : IsOrthogonalRepresentation τ) (hp : IsEquivariantConfig τ p) {d : ι → ℕ} {χ : ι → Γ → ℝ}
  (sys : IsCompleteCharSystem ℝ d χ)
include hG hτ hp sys
private theorem finrank_sub_real_of_charCoeff (j : ι)
    (hcard : charInner (χ j) (χ j) = Fintype.card Γ) :
    (Module.finrank ℝ (isotypicSubmodule (mechanismRep hG hτ hp) (d j) (χ j)) : ℝ) -
        selfStressBlockDim hG p (d j) (χ j) = (d j : ℝ) * charCoeff (fun g ↦
        (mechanismRep hG hτ hp).character g - (selfStressRep hG hτ hp).character g) (χ j) := by
  have hblk := finrank_mechanism_sub_selfStress_isotypic hG hτ hp (sys.idempotent j)
  rw [finrank_isotypicSubmodule_selfStressRep_eq hG hτ hp (sys.idempotent j)] at hblk
  rw [hblk, charCoeff_def, hcard]; ring
private theorem sum_neg_le_selfStressDim_of_sub (γ : ι → ℤ)
    (hsub : ∀ i, (Module.finrank ℝ (isotypicSubmodule (mechanismRep hG hτ hp) (d i) (χ i)) : ℤ) -
      selfStressBlockDim hG p (d i) (χ i) = (d i : ℤ) * γ i) :
    (∑ i : ι, max (0 : ℤ) (-(d i * γ i : ℤ))) ≤ (selfStressDim G p : ℤ) :=
  sys.sum_neg_part_le_selfStressDim hG hτ hp γ fun i ↦ by
    have hblk := finrank_mechanism_sub_selfStress_isotypic hG hτ hp (sys.idempotent i)
    rw [finrank_isotypicSubmodule_selfStressRep_eq hG hτ hp (sys.idempotent i)] at hblk
    rw [← hblk]; exact_mod_cast (hsub i).symm
end CharSysHelpers
private theorem charInner_of_int {Γ ι : Type*} [Group Γ] [Fintype Γ] [DecidableEq ι]
    (χ : ι → Γ → ℝ) (χZ : ι → Γ → ℤ) (hcast : ∀ i g, χ i g = (χZ i g : ℝ)) (N : ℤ) (i j : ι)
    (hZ : (∑ g : Γ, χZ i g * χZ j g⁻¹) = if i = j then N else 0) :
    charInner (χ i) (χ j) = if i = j then (N : ℝ) else 0 := by
  rw [charInner_def]; simp_rw [hcast]; exact_mod_cast hZ
private theorem ediv_eq {c x a : ℤ} (hc : c ≠ 0) (h : a = c * x) : a / c = x := by
  rw [h, Int.mul_ediv_cancel_left _ hc]
private theorem bound_of_sub {c : ℤ} {m s : ℕ} {a q : ℤ} (h : c * ((m : ℤ) - s) = a)
    (hq : a = c * q) (hc : 0 < c) : -q ≤ s ∧ q ≤ m := by
  have hq' := Int.eq_of_mul_eq_mul_left hc.ne' (h.trans hq); omega
end ConjugacyAndParity
section DihedralC3v
/-- Irreducible character $A_1$ of $\mathcal{C}_{3v}$ (Table 3, ``). -/
def c3vCharA1 : DihedralGroup 3 → ℝ | r _ => 1 | sr _ => 1
/-- Irreducible character $A_2$ of $\mathcal{C}_{3v}$ (Table 3, ``). -/
def c3vCharA2 : DihedralGroup 3 → ℝ | r _ => 1 | sr _ => -1
/-- Irreducible character $E$ of $\mathcal{C}_{3v}$ (Table 3, ``). -/
def c3vCharE : DihedralGroup 3 → ℝ | r i => if i = 0 then 2 else -1 | sr _ => 0
@[simp] theorem c3vCharA1_r (i : ZMod 3) : c3vCharA1 (r i) = 1 := by rfl
@[simp] theorem c3vCharA1_sr (i : ZMod 3) : c3vCharA1 (sr i) = 1 := by rfl
@[simp] theorem c3vCharA1_one : c3vCharA1 1 = 1 := by rfl
@[simp] theorem c3vCharA2_r (i : ZMod 3) : c3vCharA2 (r i) = 1 := by rfl
@[simp] theorem c3vCharA2_sr (i : ZMod 3) : c3vCharA2 (sr i) = -1 := by rfl
@[simp] theorem c3vCharA2_one : c3vCharA2 1 = 1 := by rfl
@[simp] theorem c3vCharE_r (i : ZMod 3) : c3vCharE (r i) = if i = 0 then 2 else -1 := by rfl
@[simp] theorem c3vCharE_sr (i : ZMod 3) : c3vCharE (sr i) = 0 := by rfl
@[simp] theorem c3vCharE_one : c3vCharE 1 = 2 := by rfl
private def c3vCharInt : Fin 3 → DihedralGroup 3 → ℤ
  | 0, _ => 1 | 1, r _ => 1 | 1, sr _ => -1 | 2, r i => if i = 0 then 2 else -1 | 2, sr _ => 0
private theorem c3vChar_eq_intCast (i : Fin 3) (g : DihedralGroup 3) :
    (![c3vCharA1, c3vCharA2, c3vCharE] i) g = (c3vCharInt i g : ℝ) := by
  fin_cases i <;> cases g <;> simp [c3vCharInt]
private theorem charInner_c3v (i j : Fin 3) :
    charInner (![c3vCharA1, c3vCharA2, c3vCharE] i) (![c3vCharA1, c3vCharA2, c3vCharE] j) =
      if i = j then 6 else 0 :=
  charInner_of_int _ c3vCharInt c3vChar_eq_intCast 6 i j (by revert j i; decide)
theorem isCompleteCharSystem_c3v :
    IsCompleteCharSystem ℝ ![1, 1, 2] ![c3vCharA1, c3vCharA2, c3vCharE] :=
  isCompleteCharSystem_of_int _ _ c3vCharInt c3vChar_eq_intCast
    (by decide) (by decide) (by decide) (by decide)
/-- Real coefficients of $(A_1, A_2, E)$ in $\Gamma(m) - \Gamma(s)$ for $\mathcal{C}_{3v}$. -/
noncomputable def c3vRealCoeff (k eσ : ℝ) (vc : ℕ) : Fin 3 → ℝ :=
  ![(k - 2 * vc - 3 * eσ + 3) / 6, (k - 2 * vc + 3 * eσ - 3) / 6, (k + vc) / 3]
@[simp] theorem c3vRealCoeff_def (k eσ : ℝ) (vc : ℕ) : c3vRealCoeff k eσ vc =
    ![(k - 2 * vc - 3 * eσ + 3) / 6, (k - 2 * vc + 3 * eσ - 3) / 6, (k + vc) / 3] := by rfl
/-- Number of self-stresses detected by the $\mathcal{C}_{3v}$ symmetry-extended Maxwell rule. -/
def c3vDetectedSelfStress (k eσ : ℤ) (vc : ℕ) : ℤ :=
  max 0 (-((k - 2 * vc - 3 * eσ + 3) / 6)) + max 0 (-((k - 2 * vc + 3 * eσ - 3) / 6)) +
    max 0 (-(2 * ((k + vc) / 3)))
@[simp] theorem c3vDetectedSelfStress_def (k eσ : ℤ) (vc : ℕ) : c3vDetectedSelfStress k eσ vc =
    max 0 (-((k - 2 * vc - 3 * eσ + 3) / 6)) + max 0 (-((k - 2 * vc + 3 * eσ - 3) / 6)) +
      max 0 (-(2 * ((k + vc) / 3))) := by rfl
variable {V : Type*} [MulAction (DihedralGroup 3) V] {G : SimpleGraph V} {p : V → Plane}
section C3vCounts
variable [Finite V]
theorem fixedEdgeCount_c3v_sr_eq (hG : IsGraphSymmetry (DihedralGroup 3) G) (i : ZMod 3) :
    fixedEdgeCount hG (sr i) = fixedEdgeCount hG (sr 0) := by
  rw [show sr i = r i * sr 0 * (r i)⁻¹ by clear * -; revert i; decide, fixedEdgeCount_conj]
theorem fixedVertexCount_c3v_r_two :
    fixedVertexCount V (r (2 : ZMod 3)) = fixedVertexCount V (r (1 : ZMod 3)) := by
  rw [show r (2 : ZMod 3) = sr 0 * r 1 * (sr 0)⁻¹ by decide, fixedVertexCount_conj]
theorem fixedVertexCount_c3v_r_le_one (hp_inj : Function.Injective p)
    (hp : IsEquivariantConfig (dihedralPlaneRep 3) p) : fixedVertexCount V (r (1 : ZMod 3)) ≤ 1 :=
  fixedVertexCount_le_one_of_rotPlane hp_inj hp (dihedralPlaneRep_r 3 1)
    (by rw [cos_dihedralAngle_three 1 (by decide)]; norm_num)
theorem fixedEdgeCount_c3v_r_eq_zero (hG : IsGraphSymmetry (DihedralGroup 3) G)
    (hp_inj : Function.Injective p) (hp : IsEquivariantConfig (dihedralPlaneRep 3) p) {i : ZMod 3}
    (hi : i ≠ 0) : fixedEdgeCount hG (r i) = 0 :=
  have := cos_dihedralAngle_three i hi
  fixedEdgeCount_rotPlane_eq_zero hG hp_inj hp (dihedralPlaneRep_r 3 i) (by linarith) (by linarith)
theorem c3v_even_freedomNumber_iff_odd_fixedEdgeCount (hG : IsGraphSymmetry (DihedralGroup 3) G) :
    Even (freedomNumber G) ↔ Odd (fixedEdgeCount hG (sr 0)) := by
  have hpar := even_card_edgeSet_iff_even_fixedEdgeCount_of_sq_eq_one hG
    (by decide : sr (0 : ZMod 3) * sr 0 = 1)
  rw [freedomNumber_def, ← Nat.not_even_iff_odd, ← hpar]
  exact ⟨fun ⟨_, _⟩ ⟨_, _⟩ ↦ by omega, fun h ↦ by
    obtain ⟨t, _⟩ := Nat.not_even_iff_odd.mp h; exact ⟨(Nat.card V : ℤ) - t - 2, by omega⟩⟩
theorem c3v_odd_freedomNumber_iff_even_fixedEdgeCount (hG : IsGraphSymmetry (DihedralGroup 3) G) :
    Odd (freedomNumber G) ↔ Even (fixedEdgeCount hG (sr 0)) := by
  rw [← Int.not_even_iff_odd, c3v_even_freedomNumber_iff_odd_fixedEdgeCount,
    ← Nat.not_even_iff_odd, not_not]
end C3vCounts
/-- Virtual character $\Gamma(m) - \Gamma(s)$ of a $\mathcal{C}_{3v}$-symmetric framework. -/
noncomputable abbrev c3vCharDiff [Fintype V] (hG : IsGraphSymmetry (DihedralGroup 3) G)
    (hp : IsEquivariantConfig (dihedralPlaneRep 3) p) (g : DihedralGroup 3) : ℝ :=
  (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 3) hp).character g -
    (selfStressRep hG (isOrthogonalRepresentation_dihedralPlaneRep 3) hp).character g
section C3vFintype
variable [Fintype V] (hG : IsGraphSymmetry (DihedralGroup 3) G) (hp_inj : Function.Injective p)
  (hspan : affineSpan ℝ (Set.range p) = ⊤) (hp : IsEquivariantConfig (dihedralPlaneRep 3) p)
include hG hp_inj hspan hp
/-- Section 3.5.1 character decompositions, Equation (13), parity, and self-stress regimes. -/
theorem c3v_character_diff (g : DihedralGroup 3) : c3vCharDiff hG hp g = match g with
    | r i => if i = 0 then (freedomNumber G : ℝ) else -(fixedVertexCount V (r (1 : ZMod 3)) : ℝ)
    | sr _ => -(fixedEdgeCount hG (sr 0) : ℝ) + 1 := by
  let hτ := isOrthogonalRepresentation_dihedralPlaneRep 3; change _ - _ = _; rcases g with i | i
  · dsimp only; by_cases hi : i = 0
    · subst hi; simpa [← DihedralGroup.one_def] using symmetry_extended_maxwell_one hG hτ hp hspan
    · have hcos := cos_dihedralAngle_three i hi
      rw [symmetry_extended_maxwell_rotPlane hG hτ hp hspan (dihedralPlaneRep_r 3 i), hcos,
        fixedEdgeCount_c3v_r_eq_zero hG hp_inj hp hi, fixedVertexCount_eq_of_rotPlane hp_inj hp
          (dihedralPlaneRep_r 3 i) (by linarith) (dihedralPlaneRep_r 3 1)
          (by rw [cos_dihedralAngle_three 1 (by decide)]; norm_num)]
      simp only [hi, ↓reduceIte]; push_cast; ring
  · rw [symmetry_extended_maxwell_reflPlane hG hτ hp hspan (dihedralPlaneRep_sr 3 i),
      fixedEdgeCount_c3v_sr_eq]
theorem c3v_character_decomp (g : DihedralGroup 3) :
    c3vCharDiff hG hp g = ∑ i : Fin 3, c3vRealCoeff (freedomNumber G) (fixedEdgeCount hG (sr 0))
      (fixedVertexCount V (r (1 : ZMod 3))) i * (![c3vCharA1, c3vCharA2, c3vCharE] i) g := by
  rw [c3v_character_diff hG hp_inj hspan hp g, Fin.sum_univ_three, c3vRealCoeff_def]
  rcases g with i | i <;> dsimp only <;>
    (rcases (by clear * -; decide +revert : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [DihedralGroup.r_zero, (by decide : (1 : ZMod 3) ≠ 0),
        (by decide : (2 : ZMod 3) ≠ 0)] <;> ring)
theorem c3v_character_decomp_vc_zero (hvc : fixedVertexCount V (r (1 : ZMod 3)) = 0) (g) :
    let k : ℝ := freedomNumber G; let eσ : ℝ := fixedEdgeCount hG (sr 0)
    c3vCharDiff hG hp g = ((k - 3 * eσ + 3) / 6) * c3vCharA1 g +
      ((k + 3 * eσ - 3) / 6) * c3vCharA2 g + (k / 3) * c3vCharE g := by
  intro k eσ; rw [c3v_character_decomp hG hp_inj hspan hp g, Fin.sum_univ_three, c3vRealCoeff_def,
    hvc]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
theorem c3v_character_decomp_vc_one (hvc : fixedVertexCount V (r (1 : ZMod 3)) = 1) (g) :
    let k : ℝ := freedomNumber G; let eσ : ℝ := fixedEdgeCount hG (sr 0)
    c3vCharDiff hG hp g = ((k - 3 * eσ + 1) / 6) * c3vCharA1 g +
      ((k + 3 * eσ - 5) / 6) * c3vCharA2 g + ((k + 1) / 3) * c3vCharE g := by
  intro k eσ; rw [c3v_character_decomp hG hp_inj hspan hp g, Fin.sum_univ_three, c3vRealCoeff_def,
    hvc]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
theorem c3v_charCoeff (j : Fin 3) :
    charCoeff (c3vCharDiff hG hp) (![c3vCharA1, c3vCharA2, c3vCharE] j) = c3vRealCoeff
      (freedomNumber G) (fixedEdgeCount hG (sr 0)) (fixedVertexCount V (r (1 : ZMod 3))) j := by
  rw [funext (c3v_character_decomp hG hp_inj hspan hp)]; exact charCoeff_sum_smul_eq _ j
    (by rw [charInner_c3v]; simp) fun i hij ↦ by rw [charInner_c3v]; simp only [hij, ↓reduceIte]
private theorem c3v_six_mul_sub (j : Fin 3) :
    let d := ![1, 1, 2] j; let χ := ![c3vCharA1, c3vCharA2, c3vCharE] j
    let k := freedomNumber G; let vc : ℤ := fixedVertexCount V (r (1 : ZMod 3))
    let eσ : ℤ := fixedEdgeCount hG (sr 0)
    6 * ((dihedralMechBlockDim hG hp d χ : ℤ) - selfStressBlockDim hG p d χ) =
      ![k - 2 * vc - 3 * eσ + 3, k - 2 * vc + 3 * eσ - 3, 4 * (k + vc)] j := by
  have h := finrank_sub_real_of_charCoeff hG (isOrthogonalRepresentation_dihedralPlaneRep 3) hp
    isCompleteCharSystem_c3v j (by rw [charInner_c3v]; simp only [↓reduceIte]; exact_mod_cast
      (by decide : 6 = Fintype.card (DihedralGroup 3)))
  change (dihedralMechBlockDim hG hp _ _ : ℝ) - _ = _ * charCoeff (c3vCharDiff hG hp) _ at h
  rw [c3v_charCoeff hG hp_inj hspan hp j, c3vRealCoeff_def] at h; apply Int.cast_injective (α := ℝ)
  rcases (by clear * -; decide +revert : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    dsimp at h ⊢ <;> push_cast at h ⊢ <;> linarith
theorem c3v_finrank_sub_isotypic (j : Fin 3) :
    let d := ![1, 1, 2] j; let χ := ![c3vCharA1, c3vCharA2, c3vCharE] j
    let k := freedomNumber G; let vc : ℤ := fixedVertexCount V (r (1 : ZMod 3))
    let eσ : ℤ := fixedEdgeCount hG (sr 0)
    (dihedralMechBlockDim hG hp d χ : ℤ) - selfStressBlockDim hG p d χ = (d : ℤ) *
      ![(k - 2 * vc - 3 * eσ + 3) / 6, (k - 2 * vc + 3 * eσ - 3) / 6, (k + vc) / 3] j := by
  have hj := c3v_six_mul_sub hG hp_inj hspan hp j; have h2 := c3v_six_mul_sub hG hp_inj hspan hp 2
  dsimp at h2; obtain ⟨q, hq⟩ : (3 : ℤ) ∣ (freedomNumber G + fixedVertexCount V (r 1)) := by omega
  rcases (by clear * -; decide +revert : (j = 0 ∨ j = 1) ∨ j = 2) with h1 | rfl
  · rcases h1 with rfl | rfl <;> (dsimp at hj ⊢; rw [one_mul, ← ediv_eq (by decide) hj.symm])
  · dsimp [Matrix.cons_val] at hj ⊢; rw [ediv_eq (by decide) hq]; omega
theorem c3vDetectedSelfStress_le_selfStressDim :
    c3vDetectedSelfStress (freedomNumber G) (fixedEdgeCount hG (sr 0))
      (fixedVertexCount V (r (1 : ZMod 3))) ≤ (selfStressDim G p : ℤ) := by
  simpa [Fin.sum_univ_three, c3vDetectedSelfStress_def, add_assoc] using
    sum_neg_le_selfStressDim_of_sub hG (isOrthogonalRepresentation_dihedralPlaneRep 3) hp
      isCompleteCharSystem_c3v _ (c3v_finrank_sub_isotypic hG hp_inj hspan hp)
theorem c3v_finrank_selfStress_E_vc_zero (hvc : fixedVertexCount V (r (1 : ZMod 3)) = 0) :
    -2 * (freedomNumber G / 3) ≤ (selfStressBlockDim hG p 2 c3vCharE : ℤ) := by
  have h2 := c3v_six_mul_sub hG hp_inj hspan hp 2; dsimp at h2
  obtain ⟨q, hq⟩ : (3 : ℤ) ∣ (freedomNumber G + fixedVertexCount V (r (1 : ZMod 3))) := by omega
  rw [hvc, Nat.cast_zero, add_zero] at hq; rw [ediv_eq (by decide) hq]; omega
theorem c3v_freedomNumber_eq_zero (hk : freedomNumber G = 0) :
    let eσ := fixedEdgeCount hG (sr 0)
    fixedVertexCount V (r (1 : ZMod 3)) = 0 ∧ Odd eσ ∧ (∀ j, c3vRealCoeff 0 1 0 j = 0) ∧
      c3vDetectedSelfStress 0 1 0 = 0 ∧
      (3 ≤ eσ → (eσ - 1) / 2 ≤ selfStressBlockDim hG p 1 c3vCharA1 ∧
        (eσ - 1) / 2 ≤ dihedralMechBlockDim hG hp 1 c3vCharA2) := by
  dsimp only; have hvc1 := fixedVertexCount_c3v_r_le_one hp_inj hp
  have ⟨q0, hq0⟩ : (6 : ℤ) ∣ _ := ⟨_, (c3v_six_mul_sub hG hp_inj hspan hp 0).symm⟩
  have ⟨q1, hq1⟩ : (6 : ℤ) ∣ _ := ⟨_, (c3v_six_mul_sub hG hp_inj hspan hp 1).symm⟩
  dsimp at hq0 hq1; have hvc : fixedVertexCount V (r (1 : ZMod 3)) = 0 := by omega
  have hodd := (c3v_even_freedomNumber_iff_odd_fixedEdgeCount hG).mp ⟨0, hk⟩
  have hs0 := (bound_of_sub (c3v_six_mul_sub hG hp_inj hspan hp 0) hq0 (by decide)).1
  have hm1 := (bound_of_sub (c3v_six_mul_sub hG hp_inj hspan hp 1) hq1 (by decide)).2
  dsimp at hs0 hm1; rw [hk, hvc] at hq0 hq1
  refine ⟨hvc, hodd, fun j ↦ by fin_cases j <;> norm_num [c3vRealCoeff_def], by decide, fun _ ↦ ?_⟩
  obtain ⟨q, hq⟩ := hodd; set eσ := fixedEdgeCount hG (sr 0)
  generalize selfStressBlockDim hG p 1 c3vCharA1 = s0,
    dihedralMechBlockDim hG hp 1 c3vCharA2 = m1 at hs0 hm1 ⊢
  clear_value eσ; clear hk hvc hvc1; exact ⟨by omega, by omega⟩
end C3vFintype
section C3vFinite
variable [Finite V] (hG : IsGraphSymmetry (DihedralGroup 3) G) (hp_inj : Function.Injective p)
  (hspan : affineSpan ℝ (Set.range p) = ⊤) (hp : IsEquivariantConfig (dihedralPlaneRep 3) p)
include hG hp_inj hspan hp
private theorem c3v_dvd_relations :
    let k := freedomNumber G; let vc : ℤ := fixedVertexCount V (r (1 : ZMod 3))
    let eσ : ℤ := fixedEdgeCount hG (sr 0)
    vc ≤ 1 ∧ (6 : ℤ) ∣ (k - 2 * vc - 3 * eσ + 3) ∧
      (6 : ℤ) ∣ (k - 2 * vc + 3 * eσ - 3) ∧ (3 : ℤ) ∣ (k + vc) := by
  let _ := Fintype.ofFinite V; have := fixedVertexCount_c3v_r_le_one hp_inj hp
  have hd0 : (6 : ℤ) ∣ _ := ⟨_, (c3v_six_mul_sub hG hp_inj hspan hp 0).symm⟩
  have hd1 : (6 : ℤ) ∣ _ := ⟨_, (c3v_six_mul_sub hG hp_inj hspan hp 1).symm⟩
  dsimp at hd0 hd1; exact ⟨by omega, hd0, hd1, by omega⟩
theorem c3v_three_dvd_freedomNumber_iff :
    (3 : ℤ) ∣ freedomNumber G ↔ fixedVertexCount V (r (1 : ZMod 3)) = 0 := by
  obtain ⟨_, _, _, _⟩ := c3v_dvd_relations hG hp_inj hspan hp; omega
theorem c3v_three_dvd_freedomNumber_add_one_iff :
    (3 : ℤ) ∣ (freedomNumber G + 1) ↔ fixedVertexCount V (r (1 : ZMod 3)) = 1 := by
  obtain ⟨_, _, _, _⟩ := c3v_dvd_relations hG hp_inj hspan hp; omega
theorem c3v_vc_zero_nonpos_regimes (hvc : fixedVertexCount V (r (1 : ZMod 3)) = 0)
    (hk : freedomNumber G ≤ 0) : let k := freedomNumber G; let eσ : ℤ := fixedEdgeCount hG (sr 0)
    (Even k → k ≠ 0 → k ≤ -6) ∧ (k - 3 * eσ + 3) / 6 + (k + 3 * eσ - 3) / 6 + 2 * (k / 3) = k ∧
      (k - 3 * eσ + 3) / 6 ≤ 0 ∧ k / 3 ≤ 0 ∧ (3 * eσ ≤ -k + 3 → c3vDetectedSelfStress k eσ 0 = -k) ∧
      (-k + 3 < 3 * eσ → c3vDetectedSelfStress k eσ 0 = (-5 * k + 3 * eσ - 3) / 6 ∧
        -k < (-5 * k + 3 * eσ - 3) / 6 ∧
        (k ≠ 0 → max (-k) ((-k + eσ - 1) / 2) < (-5 * k + 3 * eσ - 3) / 6)) := by
  dsimp only; obtain ⟨_, hd0, hd1, hd2⟩ := c3v_dvd_relations hG hp_inj hspan hp
  rw [hvc] at hd0 hd1 hd2; have hpar := c3v_even_freedomNumber_iff_odd_fixedEdgeCount hG
  have hpar' := c3v_odd_freedomNumber_iff_even_fixedEdgeCount hG
  have heσ_nn : (0 : ℤ) ≤ fixedEdgeCount hG (sr 0) := Nat.cast_nonneg _
  set k := freedomNumber G; set eσ := (fixedEdgeCount hG (sr 0) : ℤ)
  have hk0_odd : k = 0 → 1 ≤ eσ := fun hk0 ↦ by obtain ⟨q, _⟩ := hpar.mp ⟨0, hk0⟩; omega
  rw [c3vDetectedSelfStress_def]; refine ⟨fun ⟨q, _⟩ _ ↦ by omega, by omega,
    by by_cases hk0 : k = 0 <;> [have := hk0_odd hk0; skip] <;> omega, by omega,
    fun _ ↦ by by_cases hk0 : k = 0 <;> [have := hk0_odd hk0; skip] <;> omega,
    fun _ ↦ ⟨by by_cases hk0 : k = 0 <;> [have := hk0_odd hk0; skip] <;> omega,
      by omega, fun _ ↦ ?_⟩⟩
  by_cases hev : Even k
  · obtain ⟨_, _⟩ := hpar.mp hev; obtain ⟨_, _⟩ := hev; omega
  · obtain ⟨_, _⟩ := hpar'.mp (Int.not_even_iff_odd.mp hev)
    obtain ⟨_, _⟩ := Int.not_even_iff_odd.mp hev; omega
end C3vFinite
end DihedralC3v
section DihedralC4v
/-- Irreducible character $A_1$ of $\mathcal{C}_{4v}$ (``). -/
def c4vCharA1 : DihedralGroup 4 → ℝ | r _ => 1 | sr _ => 1
/-- Irreducible character $A_2$ of $\mathcal{C}_{4v}$ (``). -/
def c4vCharA2 : DihedralGroup 4 → ℝ | r _ => 1 | sr _ => -1
/-- Irreducible character $B_1$ of $\mathcal{C}_{4v}$ (``). -/
def c4vCharB1 : DihedralGroup 4 → ℝ
  | r i => if i = 0 ∨ i = 2 then 1 else -1 | sr i => if i = 0 ∨ i = 2 then 1 else -1
/-- Irreducible character $B_2$ of $\mathcal{C}_{4v}$ (``). -/
def c4vCharB2 : DihedralGroup 4 → ℝ
  | r i => if i = 0 ∨ i = 2 then 1 else -1 | sr i => if i = 0 ∨ i = 2 then -1 else 1
/-- Irreducible character $E$ of $\mathcal{C}_{4v}$ (``). -/
def c4vCharE : DihedralGroup 4 → ℝ
  | r i => if i = 0 then 2 else if i = 2 then -2 else 0 | sr _ => 0
@[simp] theorem c4vCharA1_r (i : ZMod 4) : c4vCharA1 (r i) = 1 := by rfl
@[simp] theorem c4vCharA1_sr (i : ZMod 4) : c4vCharA1 (sr i) = 1 := by rfl
@[simp] theorem c4vCharA1_one : c4vCharA1 1 = 1 := by rfl
@[simp] theorem c4vCharA2_r (i : ZMod 4) : c4vCharA2 (r i) = 1 := by rfl
@[simp] theorem c4vCharA2_sr (i : ZMod 4) : c4vCharA2 (sr i) = -1 := by rfl
@[simp] theorem c4vCharA2_one : c4vCharA2 1 = 1 := by rfl
@[simp] theorem c4vCharB1_r (i) : c4vCharB1 (r i) = if i = 0 ∨ i = 2 then 1 else -1 := by rfl
@[simp] theorem c4vCharB1_sr (i) : c4vCharB1 (sr i) = if i = 0 ∨ i = 2 then 1 else -1 := by rfl
@[simp] theorem c4vCharB1_one : c4vCharB1 1 = 1 := by rfl
@[simp] theorem c4vCharB2_r (i) : c4vCharB2 (r i) = if i = 0 ∨ i = 2 then 1 else -1 := by rfl
@[simp] theorem c4vCharB2_sr (i) : c4vCharB2 (sr i) = if i = 0 ∨ i = 2 then -1 else 1 := by rfl
@[simp] theorem c4vCharB2_one : c4vCharB2 1 = 1 := by rfl
@[simp] theorem c4vCharE_r (i) :
    c4vCharE (r i) = if i = 0 then 2 else if i = 2 then -2 else 0 := by rfl
@[simp] theorem c4vCharE_sr (i : ZMod 4) : c4vCharE (sr i) = 0 := by rfl
@[simp] theorem c4vCharE_one : c4vCharE 1 = 2 := by rfl
private def c4vCharInt : Fin 5 → DihedralGroup 4 → ℤ
  | 0, _ => 1 | 1, r _ => 1 | 1, sr _ => -1
  | 2, r i => if i = 0 ∨ i = 2 then 1 else -1 | 2, sr i => if i = 0 ∨ i = 2 then 1 else -1
  | 3, r i => if i = 0 ∨ i = 2 then 1 else -1 | 3, sr i => if i = 0 ∨ i = 2 then -1 else 1
  | 4, r i => if i = 0 then 2 else if i = 2 then -2 else 0 | 4, sr _ => 0
private theorem c4vChar_eq_intCast (i : Fin 5) (g : DihedralGroup 4) :
    (![c4vCharA1, c4vCharA2, c4vCharB1, c4vCharB2, c4vCharE] i) g = (c4vCharInt i g : ℝ) := by
  fin_cases i <;> cases g <;> simp [c4vCharInt]
private theorem charInner_c4v (i j : Fin 5) :
    charInner (![c4vCharA1, c4vCharA2, c4vCharB1, c4vCharB2, c4vCharE] i)
      (![c4vCharA1, c4vCharA2, c4vCharB1, c4vCharB2, c4vCharE] j) = if i = j then 8 else 0 :=
  charInner_of_int _ c4vCharInt c4vChar_eq_intCast 8 i j (by revert j i; decide)
theorem isCompleteCharSystem_c4v : IsCompleteCharSystem ℝ ![1, 1, 1, 1, 2]
    ![c4vCharA1, c4vCharA2, c4vCharB1, c4vCharB2, c4vCharE] :=
  isCompleteCharSystem_of_int _ _ c4vCharInt c4vChar_eq_intCast
    (by decide) (by decide) (by decide) (by decide)
/-- Real coefficients of $(A_1, A_2, B_1, B_2, E)$ in $\Gamma(m) - \Gamma(s)$ for
$\mathcal{C}_{4v}$. -/
noncomputable def c4vRealCoeff (k ev ed : ℝ) (vc : ℕ) : Fin 5 → ℝ :=
  ![(k - 2 * vc - 2 * ev - 2 * ed + 3) / 8, (k - 2 * vc + 2 * ev + 2 * ed - 5) / 8,
    (k - 2 * vc - 2 * ev + 2 * ed + 3) / 8, (k - 2 * vc + 2 * ev - 2 * ed + 3) / 8,
    (k + 2 * vc - 1) / 4]
@[simp] theorem c4vRealCoeff_def (k ev ed : ℝ) (vc : ℕ) : c4vRealCoeff k ev ed vc =
    ![(k - 2 * vc - 2 * ev - 2 * ed + 3) / 8, (k - 2 * vc + 2 * ev + 2 * ed - 5) / 8,
      (k - 2 * vc - 2 * ev + 2 * ed + 3) / 8, (k - 2 * vc + 2 * ev - 2 * ed + 3) / 8,
      (k + 2 * vc - 1) / 4] := by rfl
/-- Number of self-stresses detected by the $\mathcal{C}_{4v}$ symmetry-extended Maxwell rule. -/
def c4vDetectedSelfStress (k ev ed : ℤ) (vc : ℕ) : ℤ :=
  max 0 (-((k - 2 * vc - 2 * ev - 2 * ed + 3) / 8)) +
    max 0 (-((k - 2 * vc + 2 * ev + 2 * ed - 5) / 8)) +
    max 0 (-((k - 2 * vc - 2 * ev + 2 * ed + 3) / 8)) +
    max 0 (-((k - 2 * vc + 2 * ev - 2 * ed + 3) / 8)) + max 0 (-(2 * ((k + 2 * vc - 1) / 4)))
@[simp] theorem c4vDetectedSelfStress_def (k ev ed : ℤ) (vc : ℕ) :
    c4vDetectedSelfStress k ev ed vc = max 0 (-((k - 2 * vc - 2 * ev - 2 * ed + 3) / 8)) +
      max 0 (-((k - 2 * vc + 2 * ev + 2 * ed - 5) / 8)) +
      max 0 (-((k - 2 * vc - 2 * ev + 2 * ed + 3) / 8)) +
      max 0 (-((k - 2 * vc + 2 * ev - 2 * ed + 3) / 8)) +
      max 0 (-(2 * ((k + 2 * vc - 1) / 4))) := by rfl
private theorem zmod4_ne : (1 : ZMod 4) ≠ 0 ∧ (1 : ZMod 4) ≠ 2 ∧ (2 : ZMod 4) ≠ 0 ∧
    (3 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 2 := by decide
variable {V : Type*} [MulAction (DihedralGroup 4) V] {G : SimpleGraph V} {p : V → Plane}
section C4vCounts
variable [Finite V]
theorem fixedEdgeCount_c4v_sr_two (hG : IsGraphSymmetry (DihedralGroup 4) G) :
    fixedEdgeCount hG (sr 2) = fixedEdgeCount hG (sr 0) := by
  rw [show sr (2 : ZMod 4) = r 1 * sr 0 * (r 1)⁻¹ by decide, fixedEdgeCount_conj]
theorem fixedEdgeCount_c4v_sr_three (hG : IsGraphSymmetry (DihedralGroup 4) G) :
    fixedEdgeCount hG (sr 3) = fixedEdgeCount hG (sr 1) := by
  rw [show sr (3 : ZMod 4) = r 1 * sr 1 * (r 1)⁻¹ by decide, fixedEdgeCount_conj]
theorem fixedVertexCount_c4v_r_eq (hp_inj : Function.Injective p)
    (hp : IsEquivariantConfig (dihedralPlaneRep 4) p) {i : ZMod 4} (hi : i ≠ 0) :
    fixedVertexCount V (r i) = fixedVertexCount V (r (1 : ZMod 4)) := by
  have h1 : Real.cos (dihedralAngle 4 1) ≠ 1 := by rw [cos_dihedralAngle_four_odd (.inl rfl)]; simp
  rcases (by clear * - hi; revert i hi; decide : i = 2 ∨ (i = 1 ∨ i = 3)) with rfl | hodd
  · exact fixedVertexCount_eq_of_rotPlane hp_inj hp (by rw [dihedralPlaneRep_r,
      dihedralAngle_four_two]) (by rw [Real.cos_pi]; norm_num) (dihedralPlaneRep_r 4 1) h1
  · exact fixedVertexCount_eq_of_rotPlane hp_inj hp (dihedralPlaneRep_r 4 i)
      (by rw [cos_dihedralAngle_four_odd hodd]; simp) (dihedralPlaneRep_r 4 1) h1
theorem fixedVertexCount_c4v_r_le_one (hp_inj : Function.Injective p)
    (hp : IsEquivariantConfig (dihedralPlaneRep 4) p) : fixedVertexCount V (r (1 : ZMod 4)) ≤ 1 :=
  fixedVertexCount_le_one_of_rotPlane hp_inj hp (dihedralPlaneRep_r 4 1)
    (by rw [cos_dihedralAngle_four_odd (.inl rfl)]; simp)
end C4vCounts
/-- Virtual character $\Gamma(m) - \Gamma(s)$ of a $\mathcal{C}_{4v}$-symmetric framework. -/
noncomputable abbrev c4vCharDiff [Fintype V] (hG : IsGraphSymmetry (DihedralGroup 4) G)
    (hp : IsEquivariantConfig (dihedralPlaneRep 4) p) (g : DihedralGroup 4) : ℝ :=
  (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 4) hp).character g -
    (selfStressRep hG (isOrthogonalRepresentation_dihedralPlaneRep 4) hp).character g
section C4vFinite1
variable [Finite V] (hG : IsGraphSymmetry (DihedralGroup 4) G) (hpl : IsPlanarFramework G p)
  (hp : IsEquivariantConfig (dihedralPlaneRep 4) p)
include hG hpl hp
theorem fixedEdgeCount_c4v_r_eq_zero {i : ZMod 4} (hi : i ≠ 0) : fixedEdgeCount hG (r i) = 0 := by
  have h0 : Real.cos (dihedralAngle 4 1) = 0 := cos_dihedralAngle_four_odd (.inl rfl)
  rcases (by clear * - hi; revert i hi; decide : i = 2 ∨ (i = 1 ∨ i = 3)) with rfl | hodd
  · exact fixedEdgeCount_halfTurn_eq_zero_of_comm_rot hG hpl hp
      (show r (2 : ZMod 4) * r 1 = r 1 * r 2 by decide) (by rw [dihedralPlaneRep_r,
        dihedralAngle_four_two]) (dihedralPlaneRep_r 4 1) (by linarith) (by linarith)
  · have := cos_dihedralAngle_four_odd hodd
    exact fixedEdgeCount_rotPlane_eq_zero hG hpl.injective hp (dihedralPlaneRep_r 4 i) (by linarith)
      (by linarith)
theorem c4v_even_fixedEdgeCount_sr (i : ZMod 4) : Even (fixedEdgeCount hG (sr i)) := by
  classical
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite G.edgeSet
  have he2 := fixedEdgeCount_c4v_r_eq_zero hG hpl hp (by decide : (2 : ZMod 4) ≠ 0)
  rw [fixedEdgeCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at he2
  rw [fixedEdgeCount_eq_card_filter]; refine even_card_of_involution (smulEdge hG (r 2))
    (fun e ↦ by rw [← smulEdge_mul, show r (2 : ZMod 4) * r 2 = 1 by decide, smulEdge_one]) _ _ rfl
    fun e he ↦ ⟨?_, he2 (Finset.mem_univ e)⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  rw [← smulEdge_mul, (by clear * -; revert i; decide : sr i * r 2 = r 2 * sr i), smulEdge_mul, he]
theorem c4v_even_card_edgeSet_and_odd_freedomNumber :
    Even (Nat.card G.edgeSet) ∧ Odd (freedomNumber G) := by
  have he2 := fixedEdgeCount_c4v_r_eq_zero hG hpl hp (by decide : (2 : ZMod 4) ≠ 0)
  obtain ⟨q, hq⟩ := (even_card_edgeSet_iff_even_fixedEdgeCount_of_sq_eq_one hG
    (by decide : r (2 : ZMod 4) * r 2 = 1)).mpr (by rw [he2]; exact ⟨0, rfl⟩)
  exact ⟨⟨q, hq⟩, ⟨(Nat.card V : ℤ) - q - 2, by rw [freedomNumber_def, hq]; omega⟩⟩
end C4vFinite1
section C4vFintype
variable [Fintype V] (hG : IsGraphSymmetry (DihedralGroup 4) G) (hpl : IsPlanarFramework G p)
  (hp : IsEquivariantConfig (dihedralPlaneRep 4) p)
include hG hpl hp
/-- Section 3.5.2 & Example 4 character decompositions, parity/mod-4 laws, and regimes. -/
theorem c4v_character_diff (g : DihedralGroup 4) : c4vCharDiff hG hp g = match g with
    | r i => if i = 0 then (freedomNumber G : ℝ)
      else if i = 2 then -2 * (fixedVertexCount V (r (1 : ZMod 4)) : ℝ) + 1 else -1
    | sr i => if i = 0 ∨ i = 2 then -(fixedEdgeCount hG (sr 0) : ℝ) + 1
      else -(fixedEdgeCount hG (sr 1) : ℝ) + 1 := by
  let hτ := isOrthogonalRepresentation_dihedralPlaneRep 4; have hspan := hpl.affineSpan_eq_top
  obtain ⟨h10, h12, h20, h30, h32⟩ := zmod4_ne; change _ - _ = _; rcases g with i | i <;> dsimp only
  · rcases (by clear * -; decide +revert : i = 0 ∨ i = 2 ∨ (i = 1 ∨ i = 3)) with rfl | rfl | hodd
    · simpa [← DihedralGroup.one_def] using symmetry_extended_maxwell_one hG hτ hp hspan
    · rw [symmetry_extended_maxwell_halfTurn hG hτ hp hspan
        (by rw [dihedralPlaneRep_r, dihedralAngle_four_two]),
        fixedEdgeCount_c4v_r_eq_zero hG hpl hp h20, fixedVertexCount_c4v_r_eq hpl.injective hp h20]
      simp only [h20, ↓reduceIte]; push_cast; ring
    · have ⟨hi0, hi2⟩ : i ≠ 0 ∧ i ≠ 2 := by rcases hodd with rfl | rfl <;> decide
      rw [symmetry_extended_maxwell_rotPlane hG hτ hp hspan (dihedralPlaneRep_r 4 i),
        cos_dihedralAngle_four_odd hodd, fixedEdgeCount_c4v_r_eq_zero hG hpl hp hi0]
      simp only [hi0, hi2, ↓reduceIte]; push_cast; ring
  · rw [symmetry_extended_maxwell_reflPlane hG hτ hp hspan (dihedralPlaneRep_sr 4 i)]
    rcases (by clear * -; decide +revert : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
      rfl | rfl | rfl | rfl <;>
      simp [fixedEdgeCount_c4v_sr_two, fixedEdgeCount_c4v_sr_three, h10, h12, h30, h32]
theorem c4v_character_decomp (g : DihedralGroup 4) :
    c4vCharDiff hG hp g = ∑ i : Fin 5, c4vRealCoeff (freedomNumber G) (fixedEdgeCount hG (sr 0))
      (fixedEdgeCount hG (sr 1)) (fixedVertexCount V (r (1 : ZMod 4))) i *
      (![c4vCharA1, c4vCharA2, c4vCharB1, c4vCharB2, c4vCharE] i) g := by
  obtain ⟨h10, h12, h20, h30, h32⟩ := zmod4_ne
  rw [c4v_character_diff hG hpl hp g, Fin.sum_univ_five, c4vRealCoeff_def]
  rcases g with i | i <;> dsimp only <;>
    (rcases (by clear * -; decide +revert : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with
      rfl | rfl | rfl | rfl <;> simp [DihedralGroup.r_zero, h10, h12, h20, h30, h32] <;> ring)
theorem c4v_character_decomp_vc_zero (hvc : fixedVertexCount V (r (1 : ZMod 4)) = 0) (g) :
    let k : ℝ := freedomNumber G; let ev : ℝ := fixedEdgeCount hG (sr 0)
    let ed : ℝ := fixedEdgeCount hG (sr 1)
    c4vCharDiff hG hp g = ((k - 2 * ev - 2 * ed + 3) / 8) * c4vCharA1 g +
      ((k + 2 * ev + 2 * ed - 5) / 8) * c4vCharA2 g +
      ((k - 2 * ev + 2 * ed + 3) / 8) * c4vCharB1 g +
      ((k + 2 * ev - 2 * ed + 3) / 8) * c4vCharB2 g + ((k - 1) / 4) * c4vCharE g := by
  intro k ev ed; rw [c4v_character_decomp hG hpl hp g, Fin.sum_univ_five, c4vRealCoeff_def, hvc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
theorem c4v_character_decomp_vc_one (hvc : fixedVertexCount V (r (1 : ZMod 4)) = 1) (g) :
    let k : ℝ := freedomNumber G; let ev : ℝ := fixedEdgeCount hG (sr 0)
    let ed : ℝ := fixedEdgeCount hG (sr 1)
    c4vCharDiff hG hp g = ((k - 2 * ev - 2 * ed + 1) / 8) * c4vCharA1 g +
      ((k + 2 * ev + 2 * ed - 7) / 8) * c4vCharA2 g +
      ((k - 2 * ev + 2 * ed + 1) / 8) * c4vCharB1 g +
      ((k + 2 * ev - 2 * ed + 1) / 8) * c4vCharB2 g + ((k + 1) / 4) * c4vCharE g := by
  intro k ev ed; rw [c4v_character_decomp hG hpl hp g, Fin.sum_univ_five, c4vRealCoeff_def, hvc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
theorem c4v_charCoeff (j : Fin 5) :
    charCoeff (c4vCharDiff hG hp) (![c4vCharA1, c4vCharA2, c4vCharB1, c4vCharB2, c4vCharE] j) =
      c4vRealCoeff (freedomNumber G) (fixedEdgeCount hG (sr 0)) (fixedEdgeCount hG (sr 1))
        (fixedVertexCount V (r (1 : ZMod 4))) j := by
  rw [funext (c4v_character_decomp hG hpl hp)]; exact charCoeff_sum_smul_eq _ j
    (by rw [charInner_c4v]; simp) fun i hij ↦ by rw [charInner_c4v]; simp only [hij, ↓reduceIte]
private theorem c4v_eight_mul_sub (j : Fin 5) :
    let d := ![1, 1, 1, 1, 2] j; let χ := ![c4vCharA1, c4vCharA2, c4vCharB1, c4vCharB2, c4vCharE] j
    let k := freedomNumber G; let vc : ℤ := fixedVertexCount V (r (1 : ZMod 4))
    let ev : ℤ := fixedEdgeCount hG (sr 0); let ed : ℤ := fixedEdgeCount hG (sr 1)
    8 * ((dihedralMechBlockDim hG hp d χ : ℤ) - selfStressBlockDim hG p d χ) =
      ![k - 2 * vc - 2 * ev - 2 * ed + 3, k - 2 * vc + 2 * ev + 2 * ed - 5,
        k - 2 * vc - 2 * ev + 2 * ed + 3, k - 2 * vc + 2 * ev - 2 * ed + 3,
        4 * (k + 2 * vc - 1)] j := by
  have h := finrank_sub_real_of_charCoeff hG (isOrthogonalRepresentation_dihedralPlaneRep 4) hp
    isCompleteCharSystem_c4v j (by rw [charInner_c4v]; simp only [↓reduceIte]; exact_mod_cast
      (by decide : 8 = Fintype.card (DihedralGroup 4)))
  change (dihedralMechBlockDim hG hp _ _ : ℝ) - _ = _ * charCoeff (c4vCharDiff hG hp) _ at h
  rw [c4v_charCoeff hG hpl hp j, c4vRealCoeff_def] at h; apply Int.cast_injective (α := ℝ)
  rcases (by clear * -; decide +revert : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
    rfl | rfl | rfl | rfl | rfl <;> dsimp at h ⊢ <;> push_cast at h ⊢ <;> linarith
private theorem c4v_bounds :
    let vcn := fixedVertexCount V (r (1 : ZMod 4)); let k := freedomNumber G; let vc : ℤ := vcn
    let ev : ℤ := fixedEdgeCount hG (sr 0); let ed : ℤ := fixedEdgeCount hG (sr 1)
    let s (d) (χ) := (selfStressBlockDim hG p d χ : ℤ)
    vc ≤ 1 ∧ ∃ qv qd q0 q1 q2 q3 q4 : ℤ, ev = qv + qv ∧ ed = qd + qd ∧
      k - 2 * vc - 2 * ev - 2 * ed + 3 = 8 * q0 ∧ k - 2 * vc + 2 * ev + 2 * ed - 5 = 8 * q1 ∧
      k - 2 * vc - 2 * ev + 2 * ed + 3 = 8 * q2 ∧ k - 2 * vc + 2 * ev - 2 * ed + 3 = 8 * q3 ∧
      k + 2 * vc - 1 = 4 * q4 ∧ c4vDetectedSelfStress k ev ed vcn =
        max 0 (-q0) + max 0 (-q1) + max 0 (-q2) + max 0 (-q3) + max 0 (-(2 * q4)) ∧
      -q0 ≤ s 1 c4vCharA1 ∧ q1 ≤ dihedralMechBlockDim hG hp 1 c4vCharA2 ∧ -q2 ≤ s 1 c4vCharB1 ∧
      -q3 ≤ s 1 c4vCharB2 ∧ -(2 * q4) ≤ s 2 c4vCharE := by
  let sub := c4v_eight_mul_sub hG hpl hp
  have ⟨q0, hq0⟩ : (8 : ℤ) ∣ _ := ⟨_, (sub 0).symm⟩
  have ⟨q1, hq1⟩ : (8 : ℤ) ∣ _ := ⟨_, (sub 1).symm⟩
  have ⟨q2, hq2⟩ : (8 : ℤ) ∣ _ := ⟨_, (sub 2).symm⟩
  have ⟨q3, hq3⟩ : (8 : ℤ) ∣ _ := ⟨_, (sub 3).symm⟩
  have h4 := sub 4; dsimp at hq0 hq1 hq2 hq3 h4
  have hvc1 := fixedVertexCount_c4v_r_le_one hpl.injective hp
  obtain ⟨qv, hqv⟩ := c4v_even_fixedEdgeCount_sr hG hpl hp 0
  obtain ⟨qd, hqd⟩ := c4v_even_fixedEdgeCount_sr hG hpl hp 1
  obtain ⟨q4, hq4⟩ : (4 : ℤ) ∣ (freedomNumber G + 2 * fixedVertexCount V (r 1) - 1) := by omega
  refine ⟨by omega, qv, qd, q0, q1, q2, q3, q4, by exact_mod_cast hqv, by exact_mod_cast hqd,
    hq0, hq1, hq2, hq3, hq4, ?_, (bound_of_sub (sub 0) hq0 (by decide)).1,
    (bound_of_sub (sub 1) hq1 (by decide)).2, (bound_of_sub (sub 2) hq2 (by decide)).1,
    (bound_of_sub (sub 3) hq3 (by decide)).1, ?_⟩
  · simp only [c4vDetectedSelfStress_def, ediv_eq (by decide) hq0, ediv_eq (by decide) hq1,
      ediv_eq (by decide) hq2, ediv_eq (by decide) hq3, ediv_eq (by decide) hq4]
  · change -(2 * q4) ≤ (selfStressBlockDim hG p 2 c4vCharE : ℤ); omega
theorem c4v_finrank_sub_isotypic (j : Fin 5) :
    let d := ![1, 1, 1, 1, 2] j; let χ := ![c4vCharA1, c4vCharA2, c4vCharB1, c4vCharB2, c4vCharE] j
    let k := freedomNumber G; let vc : ℤ := fixedVertexCount V (r (1 : ZMod 4))
    let ev : ℤ := fixedEdgeCount hG (sr 0); let ed : ℤ := fixedEdgeCount hG (sr 1)
    (dihedralMechBlockDim hG hp d χ : ℤ) - selfStressBlockDim hG p d χ =
      (d : ℤ) * ![(k - 2 * vc - 2 * ev - 2 * ed + 3) / 8, (k - 2 * vc + 2 * ev + 2 * ed - 5) / 8,
        (k - 2 * vc - 2 * ev + 2 * ed + 3) / 8, (k - 2 * vc + 2 * ev - 2 * ed + 3) / 8,
        (k + 2 * vc - 1) / 4] j := by
  have hj := c4v_eight_mul_sub hG hpl hp j
  obtain ⟨_, _, _, _, _, _, _, q, _, _, _, _, _, _, hq, _⟩ := c4v_bounds hG hpl hp
  rcases (by clear * -; decide +revert : (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) ∨ j = 4) with h1 | rfl
  · rcases h1 with rfl | rfl | rfl | rfl <;>
      (dsimp at hj ⊢; rw [one_mul, ← ediv_eq (by decide) hj.symm])
  · dsimp [Matrix.cons_val] at hj ⊢; rw [ediv_eq (by decide) hq]; omega
theorem c4vDetectedSelfStress_le_selfStressDim :
    c4vDetectedSelfStress (freedomNumber G) (fixedEdgeCount hG (sr 0)) (fixedEdgeCount hG (sr 1))
      (fixedVertexCount V (r (1 : ZMod 4))) ≤ (selfStressDim G p : ℤ) := by
  simpa [Fin.sum_univ_five, c4vDetectedSelfStress_def, add_assoc] using
    sum_neg_le_selfStressDim_of_sub hG (isOrthogonalRepresentation_dihedralPlaneRep 4) hp
      isCompleteCharSystem_c4v _ (c4v_finrank_sub_isotypic hG hpl hp)
theorem c4v_vc_zero_neg_regimes (hvc : fixedVertexCount V (r (1 : ZMod 4)) = 0)
    (hk : freedomNumber G < 0) (hle : fixedEdgeCount hG (sr 1) ≤ fixedEdgeCount hG (sr 0)) :
    let k := freedomNumber G; let ev : ℤ := fixedEdgeCount hG (sr 0)
    let ed : ℤ := fixedEdgeCount hG (sr 1); let det := c4vDetectedSelfStress k ev ed 0
    let s := selfStressBlockDim hG p;
    (k - 2 * ev - 2 * ed + 3) / 8 + (k + 2 * ev + 2 * ed - 5) / 8 +
        (k - 2 * ev + 2 * ed + 3) / 8 + (k + 2 * ev - 2 * ed + 3) / 8 + 2 * ((k - 1) / 4) = k ∧
      (k - 2 * ev - 2 * ed + 3) / 8 ≤ 0 ∧ (k - 2 * ev + 2 * ed + 3) / 8 ≤ 0 ∧ (k - 1) / 4 ≤ 0 ∧
      -(k - 1) / 2 ≤ (s 2 c4vCharE : ℤ) ∧
      (2 ≤ ed → (k + 2 * ev - 2 * ed + 3) / 8 ≤ (k + 2 * ev + 2 * ed - 5) / 8 ∧
        (2 * (ev + ed) ≤ -k + 5 → det = -k)) ∧
      (-k + 5 < 2 * (ev + ed) → -k - 3 ≤ 2 * (ev - ed) → det = (-3 * k + 2 * ev - 1) / 4 ∧
        det = max (-k) ((-3 * k + 2 * ev - 1) / 4) ∧ max (-k) ((-k + ev - 1) / 2) < det) ∧
      (-k + 5 < 2 * (ev + ed) → 2 * (ev - ed) < -k - 3 →
        det = (-7 * k + 2 * ev + 2 * ed - 5) / 8 ∧ max (-k) ((-3 * k + 2 * ev - 1) / 4) < det ∧
        1 ≤ s 1 c4vCharA1 ∧ 1 ≤ s 1 c4vCharB1 ∧ 1 ≤ s 1 c4vCharB2 ∧
        1 ≤ dihedralMechBlockDim hG hp 1 c4vCharA2) := by
  dsimp only; obtain ⟨_, qv, _, q0, q1, q2, q3, q4, hqv, _, hq0, hq1, hq2, hq3, hq4, hdet,
    hs0, hm1, hs2, hs3, hs4⟩ := c4v_bounds hG hpl hp
  dsimp only at hs0 hm1 hs2 hs3 hs4 hdet; rw [hvc] at hdet
  have : (0 : ℤ) ≤ fixedEdgeCount hG (sr 1) := Nat.cast_nonneg _
  have : (fixedEdgeCount hG (sr 1) : ℤ) ≤ fixedEdgeCount hG (sr 0) := Nat.cast_le.mpr hle
  simp only [hvc, Nat.cast_zero, mul_zero, sub_zero, add_zero] at hq0 hq1 hq2 hq3 hq4
  set k := freedomNumber G; set ev := (fixedEdgeCount hG (sr 0) : ℤ)
  set ed := (fixedEdgeCount hG (sr 1) : ℤ); generalize selfStressBlockDim hG p 1 c4vCharA1 = s0,
    dihedralMechBlockDim hG hp 1 c4vCharA2 = m1, selfStressBlockDim hG p 1 c4vCharB1 = s2,
    selfStressBlockDim hG p 1 c4vCharB2 = s3, selfStressBlockDim hG p 2 c4vCharE = s4
    at hs0 hm1 hs2 hs3 hs4 ⊢; clear_value k ev ed; clear hvc hle
  rw [max_eq_right (by omega : 0 ≤ -q0), max_eq_right (by omega : 0 ≤ -q2),
    max_eq_right (by omega : 0 ≤ -(2 * q4))] at hdet
  simp only [hdet, ediv_eq (by decide) hq0, ediv_eq (by decide) hq1, ediv_eq (by decide) hq2,
    ediv_eq (by decide) hq3, ediv_eq (by decide) hq4,
    ediv_eq (by decide) (by omega : -(k - 1) = 2 * -(2 * q4)),
    ediv_eq (by decide) (by omega : -3 * k + 2 * ev - 1 = 4 * (-q0 - q2 - 2 * q4)),
    ediv_eq (by decide) (by omega : -k + ev - 1 = 2 * (qv - 2 * q4 - 1)),
    ediv_eq (by decide) (by omega : -7 * k + 2 * ev + 2 * ed - 5 = 8 * (q1 - k))]
  clear hdet; refine ⟨by omega, by omega, by omega, by omega, hs4, fun _ ↦ ⟨by omega, fun _ ↦ by
    rw [max_eq_right (by omega), max_eq_right (by omega)]; omega⟩, fun _ _ ↦ by
    rw [max_eq_left (by omega), max_eq_left (by omega)]
    exact ⟨by omega, by rw [max_eq_right (by omega)]; omega, max_lt (by omega) (by omega)⟩,
    fun _ _ ↦ by rw [max_eq_left (by omega), max_eq_right (by omega)]; exact ⟨by omega,
      max_lt (by omega) (by omega), by omega, by omega, by omega, by omega⟩⟩
theorem c4v_vc_one_exceeds_c2v (hvc : fixedVertexCount V (r (1 : ZMod 4)) = 1)
    (hk : freedomNumber G < 0) : let k := freedomNumber G; let ev : ℤ := fixedEdgeCount hG (sr 0)
    let ed : ℤ := fixedEdgeCount hG (sr 1); let det := c4vDetectedSelfStress k ev ed 1
    let s := selfStressBlockDim hG p;
    -k + 7 < 2 * (ev + ed) → 2 * (ev - ed) < -k - 1 → 2 * (ed - ev) < -k - 1 →
      det = (-7 * k + 2 * ev + 2 * ed - 7) / 8 ∧ max (-k) ((-3 * k + 2 * ev - 3) / 4) < det ∧
        max (-k) ((-3 * k + 2 * ed - 3) / 4) < det ∧ 1 ≤ s 1 c4vCharA1 ∧ 1 ≤ s 1 c4vCharB1 ∧
        1 ≤ s 1 c4vCharB2 ∧ -(k + 1) / 2 ≤ (s 2 c4vCharE : ℤ) ∧
        1 ≤ dihedralMechBlockDim hG hp 1 c4vCharA2 := by
  dsimp only; intro hsum hdiff₁ hdiff₂
  obtain ⟨_, _, _, q0, q1, q2, q3, q4, _, _, hq0, hq1, hq2, hq3, hq4, hdet,
    hs0, hm1, hs2, hs3, hs4⟩ := c4v_bounds hG hpl hp
  dsimp only at hs0 hm1 hs2 hs3 hs4 hdet; rw [hvc] at hdet
  rw [hvc, Nat.cast_one] at hq0 hq1 hq2 hq3 hq4
  set k := freedomNumber G; set ev := (fixedEdgeCount hG (sr 0) : ℤ)
  set ed := (fixedEdgeCount hG (sr 1) : ℤ); generalize selfStressBlockDim hG p 1 c4vCharA1 = s0,
    dihedralMechBlockDim hG hp 1 c4vCharA2 = m1, selfStressBlockDim hG p 1 c4vCharB1 = s2,
    selfStressBlockDim hG p 1 c4vCharB2 = s3, selfStressBlockDim hG p 2 c4vCharE = s4
    at hs0 hm1 hs2 hs3 hs4 ⊢; clear_value k ev ed; clear hvc
  rw [max_eq_right (by omega : 0 ≤ -q0), max_eq_left (by omega : -q1 ≤ 0),
    max_eq_right (by omega : 0 ≤ -q2), max_eq_right (by omega : 0 ≤ -q3),
    max_eq_right (by omega : 0 ≤ -(2 * q4))] at hdet
  simp only [hdet, ediv_eq (by decide) (by omega : -(k + 1) = 2 * -(2 * q4)),
    ediv_eq (by decide) (by omega : -7 * k + 2 * ev + 2 * ed - 7 = 8 * (q1 - k)),
    ediv_eq (by decide) (by omega : -3 * k + 2 * ev - 3 = 4 * (-q0 - q2 - 2 * q4)),
    ediv_eq (by decide) (by omega : -3 * k + 2 * ed - 3 = 4 * (-q0 - q3 - 2 * q4))]
  clear hdet; exact ⟨by omega, max_lt (by omega) (by omega), max_lt (by omega) (by omega),
    by omega, by omega, by omega, hs4, by omega⟩
end C4vFintype
section C4vFinite2
variable [Finite V] (hG : IsGraphSymmetry (DihedralGroup 4) G) (hpl : IsPlanarFramework G p)
  (hp : IsEquivariantConfig (dihedralPlaneRep 4) p)
include hG hpl hp
theorem c4v_four_dvd_freedomNumber_sub_one_iff :
    (4 : ℤ) ∣ (freedomNumber G - 1) ↔ fixedVertexCount V (r (1 : ZMod 4)) = 0 := by
  let _ := Fintype.ofFinite V; obtain ⟨_, _⟩ := c4v_bounds hG hpl hp; omega
theorem c4v_four_dvd_freedomNumber_add_one_iff :
    (4 : ℤ) ∣ (freedomNumber G + 1) ↔ fixedVertexCount V (r (1 : ZMod 4)) = 1 := by
  let _ := Fintype.ofFinite V; obtain ⟨_, _⟩ := c4v_bounds hG hpl hp; omega
end C4vFinite2
end DihedralC4v
section AffineInvariance
variable {V : Type*}
section AffineStress
variable [Fintype V] (G : SimpleGraph V) (p : V → Plane) (L : Plane ≃ₗ[ℝ] Plane) (t₀ : Plane)
/-- Equilibrium self-stresses and planar frameworks are invariant under invertible affine maps
$p_i \mapsto L(p_i) + t_0$ on $\mathbb{R}^2$ (Example 4, lines 1804--1805). -/
theorem isSelfStress_affine_iff (ω : G.edgeSet → ℝ) :
    IsSelfStress G (fun i ↦ L (p i) + t₀) ω ↔ IsSelfStress G p ω := by
  let _ := Classical.decRel G.Adj; rw [isSelfStress_iff, isSelfStress_iff]
  refine forall_congr' fun i ↦ ?_
  have hterm (j : V) : (if h : G.Adj i j then ω ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) •
      ((L (p i) + t₀) - (L (p j) + t₀)) = L ((if h : G.Adj i j then
      ω ⟨s(i, j), G.mem_edgeSet.mpr h⟩ else 0) • (p i - p j)) := by
    rw [add_sub_add_right_eq_sub, ← map_sub, map_smul]
  simp_rw [hterm, ← map_sum, LinearEquiv.map_eq_zero_iff]
@[simp] theorem selfStressSubmodule_affine_eq :
    selfStressSubmodule G (fun i ↦ L (p i) + t₀) = selfStressSubmodule G p := by
  ext ω; rw [mem_selfStressSubmodule_iff, mem_selfStressSubmodule_iff, isSelfStress_affine_iff]
@[simp] theorem selfStressDim_affine_eq :
    selfStressDim G (fun i ↦ L (p i) + t₀) = selfStressDim G p := by
  rw [selfStressDim_def, selfStressDim_def, selfStressSubmodule_affine_eq]
end AffineStress
theorem affineSpan_affine_eq_top {p : V → Plane} (hp : affineSpan ℝ (Set.range p) = ⊤)
    (L : Plane ≃ₗ[ℝ] Plane) (t₀ : Plane) : affineSpan ℝ (Set.range fun i ↦ L (p i) + t₀) = ⊤ := by
  let φ : Plane →ᵃ[ℝ] Plane :=
    ⟨fun x ↦ L x + t₀, L.toLinearMap, fun _ _ ↦ by simp [vadd_eq_add]; abel⟩
  change affineSpan ℝ (Set.range (φ ∘ p)) = ⊤; rw [Set.range_comp, ← AffineSubspace.map_span, hp]
  exact eq_top_iff.mpr fun y _ ↦ ⟨L.symm (y - t₀), trivial, by
    change L (L.symm (y - t₀)) + t₀ = y; rw [L.apply_symm_apply, sub_add_cancel]⟩
theorem mechanismDim_affine_eq [Finite V] (G : SimpleGraph V) {p : V → Plane}
    (hp : affineSpan ℝ (Set.range p) = ⊤) (L : Plane ≃ₗ[ℝ] Plane) (t₀ : Plane) :
    mechanismDim G (fun i ↦ L (p i) + t₀) = mechanismDim G p := by
  let _ := Fintype.ofFinite V; have hm₁ := maxwell_rule G hp
  have hm₂ := maxwell_rule G (affineSpan_affine_eq_top hp L t₀)
  rw [selfStressDim_affine_eq] at hm₂; omega
private theorem isPlanarFramework_affine_of {G : SimpleGraph V} {p : V → Plane}
    (hpl : IsPlanarFramework G p) (L : Plane ≃ₗ[ℝ] Plane) (t₀ : Plane) :
    IsPlanarFramework G (fun i ↦ L (p i) + t₀) := by
  let f : Plane → Plane := fun x ↦ L x + t₀
  have hf_inj : Function.Injective f := fun _ _ h ↦ L.injective (add_right_cancel h)
  have hlin (t : ℝ) (x y : Plane) :
      f (AffineMap.lineMap x y t) = AffineMap.lineMap (f x) (f y) t := by
    ext c; simp [f, AffineMap.lineMap_apply_module, map_add, map_smul]; ring
  have hseg (x y : Plane) : openSegment ℝ (f x) (f y) = f '' openSegment ℝ x y := by
    ext z; simp only [openSegment_eq_image_lineMap, Set.mem_image, ← hlin]
    exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨_, ⟨t, ht, rfl⟩, hz⟩, fun ⟨_, ⟨t, ht, rfl⟩, hz⟩ ↦ ⟨t, ht, hz⟩⟩
  rw [isPlanarFramework_iff, isNonCrossingBars_iff] at hpl ⊢
  refine ⟨hf_inj.comp hpl.1, affineSpan_affine_eq_top hpl.2.1 L t₀,
    fun _ _ _ _ hij hij' hne ↦ ?_, fun _ _ k hij hmem ↦ ?_⟩
  · rw [hseg, hseg, Set.disjoint_image_iff hf_inj]; exact hpl.2.2.1 hij hij' hne
  · rw [hseg] at hmem; rcases hmem with ⟨w, hw, hfw⟩; exact hpl.2.2.2 k hij (hf_inj hfw ▸ hw)
theorem isPlanarFramework_affine_iff (G : SimpleGraph V) (p : V → Plane)
    (L : Plane ≃ₗ[ℝ] Plane) (t₀ : Plane) :
    IsPlanarFramework G (fun i ↦ L (p i) + t₀) ↔ IsPlanarFramework G p :=
  ⟨fun hpl ↦ by simpa [sub_eq_add_neg] using isPlanarFramework_affine_of hpl L.symm (-L.symm t₀),
   fun hpl ↦ isPlanarFramework_affine_of hpl L t₀⟩
end AffineInvariance
end Papers.arxiv_2108_06620
