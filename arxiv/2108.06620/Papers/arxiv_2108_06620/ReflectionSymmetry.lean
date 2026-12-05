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

public import Papers.arxiv_2108_06620.RationalPlanar

/-!
# Reflection Symmetry $\mathcal{C}_s$: Character Counts, Parity, and Concrete Frameworks

This module formalizes Figure 3 (``, lines 277--403) and Section 3.1
(``, lines 513--775) of Schulze, Millar, Mazurek, and Baker
(`arXiv:2108.06620v1`):

* **$\mathcal{C}_s = \mathrm{DihedralGroup}\,1$ characters and completeness**: `csId`, `csMirror`,
  Mulliken characters $A' = (1, 1)$ (`csCharAp`) and $A'' = (1, -1)$ (`csCharApp`), and
  `isCompleteCharSystem_cs`.
* **Equation (5) (``), parity, and symmetric/anti-symmetric blocks**: character
  multiplicities $(k - e_\sigma + 1)/2$ and $(k + e_\sigma - 1)/2$, opposite parity of $k$ and
  $e_\sigma$, explicit characterizations of $X_{A'}$ and $X_{A''}$, and Remark 2 / Figure 5
  (`rigidityOp_apply_eq_zero_of_mem_csCharApp_of_smulEdge_eq`).
* **Observations (i)--(iv) and concrete planar frameworks**: `cs_obs_one` through
  `cs_obs_four_ge_three`, plus certified planar realizations for Figure 3 (`fig3Graph`) and
  Example 1 / Figure 4(a, b, c) (`fig4aGraph`, `fig4bGraph`, `fig4aGraphIsoFig4b`, `fig4cGraph`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06620

open EuclideanGeometry

/-! ### Reflection group $\mathcal{C}_s$, Mulliken characters $A', A''$, and completeness -/

/-- Identity element $E \in \mathcal{C}_s = \mathrm{DihedralGroup}\,1$. -/
def csId : DihedralGroup 1 := DihedralGroup.r 0
theorem csId_def : csId = DihedralGroup.r 0 := by rfl
@[simp] theorem csId_eq_one : csId = 1 := by rfl

/-- Mirror reflection $\sigma \in \mathcal{C}_s = \mathrm{DihedralGroup}\,1$. -/
def csMirror : DihedralGroup 1 := DihedralGroup.sr 0
theorem csMirror_def : csMirror = DihedralGroup.sr 0 := by rfl
@[simp] theorem csMirror_mul_self : csMirror * csMirror = 1 := by decide
@[simp] theorem csMirror_inv : csMirror⁻¹ = csMirror := by decide
theorem csId_ne_csMirror : csId ≠ csMirror := by decide

/-- Every element of $\mathcal{C}_s = \mathrm{DihedralGroup}\,1$ is either $E$ or $\sigma$. -/
theorem eq_csId_or_csMirror (g : DihedralGroup 1) : g = csId ∨ g = csMirror := by
  cases g with
  | r i => rw [Subsingleton.elim i 0]; exact Or.inl rfl
  | sr i => rw [Subsingleton.elim i 0]; exact Or.inr rfl

private theorem card_dihedralGroup_one : Fintype.card (DihedralGroup 1) = 2 := by
  rw [DihedralGroup.card, mul_one]

private theorem sum_dihedralGroup_one {M : Type*} [AddCommMonoid M] (f : DihedralGroup 1 → M) :
    (∑ g : DihedralGroup 1, f g) = f csId + f csMirror := by
  have huniv : (Finset.univ : Finset (DihedralGroup 1)) = {csId, csMirror} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact eq_csId_or_csMirror g
  rw [huniv, Finset.sum_pair csId_ne_csMirror]

/-- Fully-symmetric Mulliken character $A' = (1, 1)$ of $\mathcal{C}_s$. -/
def csCharAp : DihedralGroup 1 → ℝ := fun _ ↦ 1
@[simp] theorem csCharAp_apply (g : DihedralGroup 1) : csCharAp g = 1 := by rfl

/-- Anti-symmetric Mulliken character $A'' = (1, -1)$ of $\mathcal{C}_s$. -/
def csCharApp : DihedralGroup 1 → ℝ
  | DihedralGroup.r _ => 1
  | DihedralGroup.sr _ => -1

@[simp] theorem csCharApp_r (i : ZMod 1) : csCharApp (DihedralGroup.r i) = 1 := by rfl
@[simp] theorem csCharApp_sr (i : ZMod 1) : csCharApp (DihedralGroup.sr i) = -1 := by rfl
@[simp] theorem csCharApp_one : csCharApp 1 = 1 := by rfl
theorem csCharApp_csId : csCharApp csId = 1 := by rfl
@[simp] theorem csCharApp_csMirror : csCharApp csMirror = -1 := by rfl

@[simp] theorem charInner_csCharAp_self : charInner csCharAp csCharAp = 2 := by
  rw [charInner_def, sum_dihedralGroup_one]; norm_num
@[simp] theorem charInner_csCharApp_self : charInner csCharApp csCharApp = 2 := by
  rw [charInner_def, sum_dihedralGroup_one]; simp; norm_num

/-- The $A'$-character projector in $\mathbb{R}[\mathcal{C}_s]$ is idempotent. -/
theorem isIdempotentElem_charProjector_csCharAp :
    IsIdempotentElem (charProjector ℝ 1 csCharAp) := by
  refine isIdempotentElem_charProjector_of_conv (by norm_num) fun h ↦ ?_
  rw [sum_dihedralGroup_one, card_dihedralGroup_one]
  rcases eq_csId_or_csMirror h with rfl | rfl <;> norm_num

/-- The $A''$-character projector in $\mathbb{R}[\mathcal{C}_s]$ is idempotent. -/
theorem isIdempotentElem_charProjector_csCharApp :
    IsIdempotentElem (charProjector ℝ 1 csCharApp) := by
  refine isIdempotentElem_charProjector_of_conv (by norm_num) fun h ↦ ?_
  rw [sum_dihedralGroup_one, card_dihedralGroup_one]
  rcases eq_csId_or_csMirror h with rfl | rfl
  · simp; norm_num
  · rw [show (csId⁻¹ * csMirror)⁻¹ = csMirror by decide,
      show (csMirror⁻¹ * csMirror)⁻¹ = csId by decide]; simp; norm_num

/-- $(A', A'')$ forms a complete orthogonal central character system for $\mathcal{C}_s$. -/
theorem isCompleteCharSystem_cs : IsCompleteCharSystem ℝ ![1, 1] ![csCharAp, csCharApp] where
  idempotent i := by
    fin_cases i
    · exact isIdempotentElem_charProjector_csCharAp
    · exact isIdempotentElem_charProjector_csCharApp
  orthogonal i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · refine charProjector_mul_eq_zero_of_conv 1 1 fun h ↦ ?_
      rw [sum_dihedralGroup_one]; rcases eq_csId_or_csMirror h with rfl | rfl
      · simp
      · rw [show (csId⁻¹ * csMirror)⁻¹ = csMirror by decide,
          show (csMirror⁻¹ * csMirror)⁻¹ = csId by decide]; simp
    · refine charProjector_mul_eq_zero_of_conv 1 1 fun h ↦ ?_
      rw [sum_dihedralGroup_one]; rcases eq_csId_or_csMirror h with rfl | rfl <;> simp
    · exact absurd rfl hij
  sum_eq_one := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      charProjector_def, card_dihedralGroup_one, sum_dihedralGroup_one, csId_eq_one, inv_one,
      csMirror_inv, csCharAp_apply, csCharApp_one, csCharApp_csMirror, Nat.cast_one,
      Nat.cast_ofNat, smul_add, MonoidAlgebra.smul_single']
    rw [add_add_add_comm, ← MonoidAlgebra.single_add, ← MonoidAlgebra.single_add]
    norm_num; exact MonoidAlgebra.one_def.symm

/-! ### Involution fixed-point parity and $k$ vs. $e_\sigma$ -/

/-- Any involution on a finite type moves an even number of elements. -/
theorem even_card_filter_ne_of_involutive {α : Type*} [Fintype α] [DecidableEq α] {f : α → α}
    (hf : Function.Involutive f) : Even (Finset.univ.filter fun x : α ↦ f x ≠ x).card := by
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
  rw [hcard, hunion, Finset.card_union_of_disjoint hdisj, ← hbij]; exact ⟨sLt.card, rfl⟩

/-- The cardinality of a finite type has the same parity as the fixed-point count of any involution
on it. -/
theorem even_card_iff_even_card_fixed_of_involutive {α : Type*} [Fintype α] [DecidableEq α]
    {f : α → α} (hf : Function.Involutive f) :
    Even (Fintype.card α) ↔ Even (Finset.univ.filter fun x : α ↦ f x = x).card := by
  obtain ⟨m, hm⟩ := even_card_filter_ne_of_involutive hf
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
    (fun x : α ↦ f x = x)
  rw [Finset.card_univ, show (Finset.univ.filter fun x : α ↦ ¬ f x = x) =
    Finset.univ.filter (fun x : α ↦ f x ≠ x) from rfl, hm] at hpart
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨q - m, by omega⟩, fun ⟨q, hq⟩ ↦ ⟨q + m, by omega⟩⟩

/-! ### Symmetric/anti-symmetric blocks and Remark 2 / Figure 5 (``) -/

section SymmetricBlocks

variable {V : Type*} [MulAction (DihedralGroup 1) V] {G : SimpleGraph V}

/-- `dihedralPlaneRep 1 csMirror` is reflection across the vertical axis (`reflPlane 0`). -/
theorem dihedralPlaneRep_one_csMirror : dihedralPlaneRep 1 csMirror = reflPlane 0 := by
  rw [csMirror_def, dihedralPlaneRep_sr, dihedralAngle_def, ZMod.val_zero]; simp

/-- **Fully-symmetric ($A'$) bar block** (line 525): $\omega \in X_{A'}$ iff mirror-image bars carry
equal stress coefficients. -/
theorem mem_isotypicSubmodule_csCharAp_iff (hG : IsGraphSymmetry (DihedralGroup 1) G)
    (ω : G.edgeSet → ℝ) :
    ω ∈ isotypicSubmodule (edgePermRep hG) 1 csCharAp ↔
      ∀ e : G.edgeSet, ω (smulEdge hG csMirror e) = ω e := by
  have proj_apply : ∀ (x : G.edgeSet → ℝ) (e : G.edgeSet),
      (edgePermRep hG).asAlgebraHom (charProjector ℝ 1 csCharAp) x e =
        (x e + x (smulEdge hG csMirror e)) / 2 := fun x e ↦ by
    simp only [charProjector_def, card_dihedralGroup_one, sum_dihedralGroup_one, map_smul, map_add,
      Representation.asAlgebraHom_single, LinearMap.smul_apply, LinearMap.add_apply,
      edgePermRep_apply, csId_eq_one, inv_one, smulEdge_one, csMirror_inv, csCharAp_apply,
      one_smul, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Nat.cast_one, Nat.cast_ofNat]; ring
  rw [mem_isotypicSubmodule_iff]
  refine ⟨fun ⟨x, hx⟩ e ↦ ?_, fun hsym ↦ ⟨ω, funext fun e ↦ by rw [proj_apply, hsym e]; ring⟩⟩
  rw [← hx, proj_apply, proj_apply, ← smulEdge_mul, csMirror_mul_self, smulEdge_one]; ring

/-- **Anti-symmetric ($A''$) bar block** (line 525): $\omega \in X_{A''}$ iff mirror-image bars
carry opposite stress coefficients. -/
theorem mem_isotypicSubmodule_csCharApp_iff (hG : IsGraphSymmetry (DihedralGroup 1) G)
    (ω : G.edgeSet → ℝ) :
    ω ∈ isotypicSubmodule (edgePermRep hG) 1 csCharApp ↔
      ∀ e : G.edgeSet, ω (smulEdge hG csMirror e) = -ω e := by
  have proj_apply : ∀ (x : G.edgeSet → ℝ) (e : G.edgeSet),
      (edgePermRep hG).asAlgebraHom (charProjector ℝ 1 csCharApp) x e =
        (x e - x (smulEdge hG csMirror e)) / 2 := fun x e ↦ by
    simp only [charProjector_def, card_dihedralGroup_one, sum_dihedralGroup_one, map_smul, map_add,
      Representation.asAlgebraHom_single, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.neg_apply, edgePermRep_apply, csId_eq_one, inv_one, smulEdge_one, csMirror_inv,
      csCharApp_one, csCharApp_csMirror, one_smul, neg_smul, Pi.smul_apply, Pi.add_apply,
      Pi.neg_apply, smul_eq_mul, Nat.cast_one, Nat.cast_ofNat]; ring
  rw [mem_isotypicSubmodule_iff]
  refine ⟨fun ⟨x, hx⟩ e ↦ ?_, fun hanti ↦ ⟨ω, funext fun e ↦ by rw [proj_apply, hanti e]; ring⟩⟩
  rw [← hx, proj_apply, proj_apply, ← smulEdge_mul, csMirror_mul_self, smulEdge_one]; ring

/-- Any $A''$-symmetric bar vector vanishes on every bar unshifted by the mirror (line 525). -/
theorem apply_eq_zero_of_mem_csCharApp_of_smulEdge_eq (hG : IsGraphSymmetry (DihedralGroup 1) G)
    {ω : G.edgeSet → ℝ} (hω : ω ∈ isotypicSubmodule (edgePermRep hG) 1 csCharApp)
    {e : G.edgeSet} (he : smulEdge hG csMirror e = e) : ω e = 0 := by
  have h := (mem_isotypicSubmodule_csCharApp_iff hG ω).mp hω e; rw [he] at h; linarith

/-- Anti-symmetric ($A''$) joint-velocity assignments are precisely those negated by
`(P_V ⊗ T)(σ)`. -/
theorem mem_isotypicSubmodule_velocityRep_csCharApp_iff (u : V → Plane) :
    u ∈ isotypicSubmodule (velocityRep V (dihedralPlaneRep 1)) 1 csCharApp ↔
      velocityRep V (dihedralPlaneRep 1) csMirror u = -u := by
  let Φ := velocityRep V (dihedralPlaneRep 1)
  have proj_eq : ∀ x : V → Plane,
      Φ.asAlgebraHom (charProjector ℝ 1 csCharApp) x = (1 / 2 : ℝ) • (x - Φ csMirror x) := by
    intro x
    simp only [charProjector_def, card_dihedralGroup_one, sum_dihedralGroup_one, map_smul, map_add,
      Representation.asAlgebraHom_single, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.neg_apply, csId_eq_one, inv_one, map_one, one_apply_eq_self, csMirror_inv,
      csCharApp_one, csCharApp_csMirror, one_smul, neg_smul, sub_eq_add_neg, Nat.cast_one,
      Nat.cast_ofNat]
  rw [mem_isotypicSubmodule_iff]
  refine ⟨?_, fun hanti ↦ ⟨u, by
    rw [proj_eq, hanti, sub_neg_eq_add, ← two_smul ℝ u, smul_smul]; norm_num⟩⟩
  rintro ⟨x, rfl⟩
  rw [proj_eq, map_smul, map_sub, ← mul_apply_eq_comp, ← map_mul, csMirror_mul_self, map_one,
    one_apply_eq_self, ← smul_neg, neg_sub]

/-- **Remark 2 & Figure 5 (``, lines 698--772)**: for any anti-symmetric ($A''$)
velocity assignment $u$ on a $\mathcal{C}_s$-equivariant framework, every bar $e$ unshifted by the
mirror experiences zero first-order strain (`rigidityOp G p u e = 0`). -/
theorem rigidityOp_apply_eq_zero_of_mem_csCharApp_of_smulEdge_eq
    (hG : IsGraphSymmetry (DihedralGroup 1) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 1) p)
    {u : V → Plane} (hu : u ∈ isotypicSubmodule (velocityRep V (dihedralPlaneRep 1)) 1 csCharApp)
    {e : G.edgeSet} (he : smulEdge hG csMirror e = e) : rigidityOp G p u e = 0 :=
  apply_eq_zero_of_mem_csCharApp_of_smulEdge_eq hG
    (map_isotypicSubmodule_rigidityOp_le hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp 1
      csCharApp ⟨u, hu, rfl⟩) he

end SymmetricBlocks

/-! ### Parity of $k$ and $e_\sigma$, Equation (5), and Observations (i)--(iv) -/

section ReflectionParity

variable {V : Type*} [Finite V] [MulAction (DihedralGroup 1) V] {G : SimpleGraph V}

/-- **Parity of $k$ and $e_\sigma$** (line 519): $k$ is even if and only if $e_\sigma$ is odd. -/
theorem cs_even_freedomNumber_iff_odd_fixedEdgeCount (hG : IsGraphSymmetry (DihedralGroup 1) G) :
    Even (freedomNumber G) ↔ Odd (fixedEdgeCount hG csMirror) := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : DecidableEq G.edgeSet := Classical.decEq G.edgeSet
  have hev := even_card_iff_even_card_fixed_of_involutive (f := smulEdge hG csMirror) fun e ↦ by
    rw [← smulEdge_mul, csMirror_mul_self, smulEdge_one]
  rw [← fixedEdgeCount_eq_card_filter hG csMirror] at hev
  rw [freedomNumber_eq_fintype_card, ← Nat.not_even_iff_odd, ← hev]
  refine ⟨fun ⟨q, hq⟩ ⟨r, hr⟩ ↦ ?_, fun hne ↦ ?_⟩
  · have hr' : (Fintype.card G.edgeSet : ℤ) = (r : ℤ) + (r : ℤ) := by exact_mod_cast hr
    omega
  · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp hne
    exact ⟨(Fintype.card V : ℤ) - (r : ℤ) - 2, by omega⟩

/-- **Parity of $k$ and $e_\sigma$** (odd-$k$ form, line 519). -/
theorem cs_odd_freedomNumber_iff_even_fixedEdgeCount (hG : IsGraphSymmetry (DihedralGroup 1) G) :
    Odd (freedomNumber G) ↔ Even (fixedEdgeCount hG csMirror) := by
  rw [← Int.not_even_iff_odd, cs_even_freedomNumber_iff_odd_fixedEdgeCount hG, Nat.not_odd_iff_even]

/-- Integrality of the $A'$-multiplicity: $2 \mid (k - e_\sigma + 1)$. -/
theorem cs_two_dvd_sub_add_one (hG : IsGraphSymmetry (DihedralGroup 1) G) :
    (2 : ℤ) ∣ (freedomNumber G - (fixedEdgeCount hG csMirror : ℤ) + 1) := by
  rcases Int.even_or_odd (freedomNumber G) with hk | hk
  · obtain ⟨r, hr⟩ := (cs_even_freedomNumber_iff_odd_fixedEdgeCount hG).mp hk
    obtain ⟨q, hq⟩ := hk; exact ⟨q - (r : ℤ), by omega⟩
  · obtain ⟨r, hr⟩ := (cs_odd_freedomNumber_iff_even_fixedEdgeCount hG).mp hk
    obtain ⟨q, hq⟩ := hk; exact ⟨q - (r : ℤ) + 1, by omega⟩

/-- Integrality of the $A''$-multiplicity: $2 \mid (k + e_\sigma - 1)$. -/
theorem cs_two_dvd_add_sub_one (hG : IsGraphSymmetry (DihedralGroup 1) G) :
    (2 : ℤ) ∣ (freedomNumber G + (fixedEdgeCount hG csMirror : ℤ) - 1) := by
  obtain ⟨m, hm⟩ := cs_two_dvd_sub_add_one hG
  exact ⟨m + (fixedEdgeCount hG csMirror : ℤ) - 1, by omega⟩

/-- **Observation (i), non-positivity of the $A'$-coefficient** (line 523): whenever $k \le 0$,
$(k - e_\sigma + 1) / 2 \le 0$ for every $e_\sigma$. -/
theorem cs_coeff_csCharAp_nonpos_of_freedomNumber_nonpos
    (hG : IsGraphSymmetry (DihedralGroup 1) G) (hk : freedomNumber G ≤ 0) :
    (freedomNumber G - (fixedEdgeCount hG csMirror : ℤ) + 1) / 2 ≤ 0 := by
  rcases eq_or_lt_of_le hk with hk0 | hk_neg
  · obtain ⟨r, hr⟩ := (cs_even_freedomNumber_iff_odd_fixedEdgeCount hG).mp (hk0 ▸ Even.zero); omega
  · omega

end ReflectionParity

section ReflectionMaxwell

variable {V : Type*} [Fintype V] [MulAction (DihedralGroup 1) V] {G : SimpleGraph V}

/-- **Equation (5) (``), $A'$-coefficient**: $(k - e_\sigma + 1) / 2$. -/
theorem cs_charCoeff_csCharAp (hG : IsGraphSymmetry (DihedralGroup 1) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 1) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    charCoeff (fun g ↦
      (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp).character g -
        (selfStressRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp).character g)
      csCharAp = ((freedomNumber G : ℝ) - (fixedEdgeCount hG csMirror : ℝ) + 1) / 2 := by
  rw [charCoeff_def, charInner_csCharAp_self, charInner_def, sum_dihedralGroup_one, csId_eq_one,
    symmetry_extended_maxwell_one hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp hspan,
    symmetry_extended_maxwell_reflPlane hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp hspan
      dihedralPlaneRep_one_csMirror]; simp; ring

/-- **Equation (5) (``), $A''$-coefficient**: $(k + e_\sigma - 1) / 2$. -/
theorem cs_charCoeff_csCharApp (hG : IsGraphSymmetry (DihedralGroup 1) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 1) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    charCoeff (fun g ↦
      (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp).character g -
        (selfStressRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp).character g)
      csCharApp = ((freedomNumber G : ℝ) + (fixedEdgeCount hG csMirror : ℝ) - 1) / 2 := by
  rw [charCoeff_def, charInner_csCharApp_self, charInner_def, sum_dihedralGroup_one, csId_eq_one,
    symmetry_extended_maxwell_one hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp hspan,
    symmetry_extended_maxwell_reflPlane hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp hspan
      dihedralPlaneRep_one_csMirror]; simp; ring

/-- **Equation (5) (``), pointwise character identity**. -/
theorem cs_character_sub_eq (hG : IsGraphSymmetry (DihedralGroup 1) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 1) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) (g : DihedralGroup 1) :
    (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp).character g -
      (selfStressRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp).character g =
      (((freedomNumber G : ℝ) - (fixedEdgeCount hG csMirror : ℝ) + 1) / 2) * csCharAp g +
        (((freedomNumber G : ℝ) + (fixedEdgeCount hG csMirror : ℝ) - 1) / 2) * csCharApp g := by
  rcases eq_csId_or_csMirror g with rfl | rfl
  · rw [csId_eq_one, symmetry_extended_maxwell_one hG
      (isOrthogonalRepresentation_dihedralPlaneRep 1) hp hspan]; simp; ring
  · rw [symmetry_extended_maxwell_reflPlane hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp
      hspan dihedralPlaneRep_one_csMirror]; simp; ring

private theorem cs_finrank_sub_int_of_half (hG : IsGraphSymmetry (DihedralGroup 1) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 1) p) {χ : DihedralGroup 1 → ℝ}
    (hidem : IsIdempotentElem (charProjector ℝ 1 χ)) (hnorm : charInner χ χ = 2) {a : ℤ}
    (hdvd : (2 : ℤ) ∣ a)
    (hcoeff : charCoeff (fun g ↦
      (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp).character g -
        (selfStressRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp).character g) χ =
      (a : ℝ) / 2) :
    (Module.finrank ℝ (isotypicSubmodule
        (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp) 1 χ) : ℤ) -
      (Module.finrank ℝ ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 χ) : ℤ) =
      a / 2 := by
  have hdiff := finrank_mechanism_sub_selfStress_isotypic hG
    (isOrthogonalRepresentation_dihedralPlaneRep 1) hp hidem
  rw [finrank_isotypicSubmodule_selfStressRep_eq hG (isOrthogonalRepresentation_dihedralPlaneRep 1)
    hp hidem, card_dihedralGroup_one] at hdiff
  rw [charCoeff_def, hnorm] at hcoeff
  obtain ⟨m, rfl⟩ := hdvd
  rw [Int.mul_ediv_cancel_left m (by decide : (2 : ℤ) ≠ 0)]
  have hreal : (Module.finrank ℝ (isotypicSubmodule
        (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp) 1 χ) : ℝ) -
      (Module.finrank ℝ ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 χ) : ℝ) =
      (m : ℝ) := by push_cast at hcoeff; linarith
  exact_mod_cast hreal

/-- Exact integer block-index identity for the $A'$-symmetric block. -/
theorem cs_finrank_sub_csCharAp_int (hG : IsGraphSymmetry (DihedralGroup 1) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 1) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    (Module.finrank ℝ (isotypicSubmodule
        (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp) 1 csCharAp) : ℤ) -
      (Module.finrank ℝ
        ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 csCharAp) : ℤ) =
      (freedomNumber G - (fixedEdgeCount hG csMirror : ℤ) + 1) / 2 :=
  cs_finrank_sub_int_of_half hG hp isIdempotentElem_charProjector_csCharAp charInner_csCharAp_self
    (cs_two_dvd_sub_add_one hG) (by push_cast; exact cs_charCoeff_csCharAp hG hp hspan)

/-- Exact integer block-index identity for the $A''$-symmetric block. -/
theorem cs_finrank_sub_csCharApp_int (hG : IsGraphSymmetry (DihedralGroup 1) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 1) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    (Module.finrank ℝ (isotypicSubmodule
        (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp) 1 csCharApp) : ℤ) -
      (Module.finrank ℝ
        ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 csCharApp) : ℤ) =
      (freedomNumber G + (fixedEdgeCount hG csMirror : ℤ) - 1) / 2 :=
  cs_finrank_sub_int_of_half hG hp isIdempotentElem_charProjector_csCharApp
    charInner_csCharApp_self (cs_two_dvd_add_sub_one hG)
    (by push_cast; exact cs_charCoeff_csCharApp hG hp hspan)

/-- **Observation (i)** (line 523): for $k \le 0$ and $e_\sigma \le -k + 1$, $(G, p)$ has at least
$(-k + e_\sigma - 1)/2$ $A'$-symmetric and $(-k - e_\sigma + 1)/2$ $A''$-symmetric self-stresses,
summing to $-k$. -/
theorem cs_obs_one (hG : IsGraphSymmetry (DihedralGroup 1) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 1) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) (hk : freedomNumber G ≤ 0)
    (he : (fixedEdgeCount hG csMirror : ℤ) ≤ -freedomNumber G + 1) :
    ((-freedomNumber G + (fixedEdgeCount hG csMirror : ℤ) - 1) / 2).toNat ≤
        Module.finrank ℝ
          ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 csCharAp) ∧
      ((-freedomNumber G - (fixedEdgeCount hG csMirror : ℤ) + 1) / 2).toNat ≤
        Module.finrank ℝ
          ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 csCharApp) ∧
      ((-freedomNumber G + (fixedEdgeCount hG csMirror : ℤ) - 1) / 2).toNat +
        ((-freedomNumber G - (fixedEdgeCount hG csMirror : ℤ) + 1) / 2).toNat =
        (-freedomNumber G).toNat := by
  have h1 := cs_finrank_sub_csCharAp_int hG hp hspan
  have h2 := cs_finrank_sub_csCharApp_int hG hp hspan
  have hle1 := cs_coeff_csCharAp_nonpos_of_freedomNumber_nonpos hG hk
  obtain ⟨m₁, hm₁⟩ := cs_two_dvd_sub_add_one hG
  obtain ⟨m₂, hm₂⟩ := cs_two_dvd_add_sub_one hG
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- **Observation (ii), threshold $e_\sigma = -k + 1$** (line 527). -/
theorem cs_obs_two_eq (hG : IsGraphSymmetry (DihedralGroup 1) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 1) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) (hk : freedomNumber G ≤ 0)
    (he : (fixedEdgeCount hG csMirror : ℤ) = -freedomNumber G + 1) :
    (-freedomNumber G).toNat ≤ Module.finrank ℝ
      ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 csCharAp) := by
  have h := (cs_obs_one hG hp hspan hk he.le).1
  obtain ⟨m₁, hm₁⟩ := cs_two_dvd_sub_add_one hG; omega

/-- **Observation (ii), symmetry-detectable regime $e_\sigma \ge -k + 3$** (line 527). -/
theorem cs_obs_two_ge_three (hG : IsGraphSymmetry (DihedralGroup 1) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 1) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) (hk : freedomNumber G ≤ 0)
    (he : -freedomNumber G + 3 ≤ (fixedEdgeCount hG csMirror : ℤ)) :
    1 ≤ ((freedomNumber G + (fixedEdgeCount hG csMirror : ℤ) - 1) / 2).toNat ∧
      ((freedomNumber G + (fixedEdgeCount hG csMirror : ℤ) - 1) / 2).toNat ≤
        Module.finrank ℝ (isotypicSubmodule
          (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp) 1 csCharApp) ∧
      (-freedomNumber G).toNat <
        ((-freedomNumber G + (fixedEdgeCount hG csMirror : ℤ) - 1) / 2).toNat ∧
      ((-freedomNumber G + (fixedEdgeCount hG csMirror : ℤ) - 1) / 2).toNat ≤
        Module.finrank ℝ
          ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 csCharAp) ∧
      (-freedomNumber G).toNat < selfStressDim G p := by
  have h1 := cs_finrank_sub_csCharAp_int hG hp hspan
  have h2 := cs_finrank_sub_csCharApp_int hG hp hspan
  obtain ⟨m₁, hm₁⟩ := cs_two_dvd_sub_add_one hG
  obtain ⟨m₂, hm₂⟩ := cs_two_dvd_add_sub_one hG
  have hsub : Module.finrank ℝ
      ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 csCharAp) ≤
      selfStressDim G p := by rw [selfStressDim_def]; exact Submodule.finrank_mono inf_le_left
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **Observation (iii), $k = 0$ and $e_\sigma = 1$** (line 529). -/
theorem cs_obs_three_eq_one (hG : IsGraphSymmetry (DihedralGroup 1) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 1) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) (hk : freedomNumber G = 0)
    (he : fixedEdgeCount hG csMirror = 1) :
    charCoeff (fun g ↦
        (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp).character g -
          (selfStressRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp).character g)
        csCharAp = 0 ∧
      charCoeff (fun g ↦
        (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp).character g -
          (selfStressRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp).character g)
        csCharApp = 0 := by
  rw [cs_charCoeff_csCharAp hG hp hspan, cs_charCoeff_csCharApp hG hp hspan, hk, he]; norm_num

/-- **Observation (iii), $k = 0$ and $e_\sigma \ge 3$** (line 529). -/
theorem cs_obs_three_ge_three (hG : IsGraphSymmetry (DihedralGroup 1) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 1) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) (hk : freedomNumber G = 0)
    (he : 3 ≤ fixedEdgeCount hG csMirror) :
    1 ≤ (fixedEdgeCount hG csMirror - 1) / 2 ∧
      (fixedEdgeCount hG csMirror - 1) / 2 ≤
        Module.finrank ℝ
          ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 csCharAp) ∧
      (fixedEdgeCount hG csMirror - 1) / 2 ≤
        Module.finrank ℝ (isotypicSubmodule
          (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp) 1 csCharApp) ∧
      ¬ IsIsostatic G p := by
  have hobs := cs_obs_two_ge_three hG hp hspan (by omega) (by omega)
  rw [show ((-freedomNumber G + (fixedEdgeCount hG csMirror : ℤ) - 1) / 2).toNat =
      (fixedEdgeCount hG csMirror - 1) / 2 by omega,
    show ((freedomNumber G + (fixedEdgeCount hG csMirror : ℤ) - 1) / 2).toNat =
      (fixedEdgeCount hG csMirror - 1) / 2 by omega] at hobs
  refine ⟨hobs.1, hobs.2.2.2.1, hobs.2.1, fun hiso ↦ ?_⟩
  rw [isIsostatic_iff] at hiso; have := hobs.2.2.2.2; omega

/-- **Observation (iv), $k > 0$ and $e_\sigma \ge k + 3$** (line 531). -/
theorem cs_obs_four_ge_three (hG : IsGraphSymmetry (DihedralGroup 1) G)
    {p : V → Plane} (hp : IsEquivariantConfig (dihedralPlaneRep 1) p)
    (hspan : affineSpan ℝ (Set.range p) = ⊤) (hk : 0 < freedomNumber G)
    (he : freedomNumber G + 3 ≤ (fixedEdgeCount hG csMirror : ℤ)) :
    0 ≤ (freedomNumber G + (fixedEdgeCount hG csMirror : ℤ) - 1) / 2 ∧
      1 ≤ ((-freedomNumber G + (fixedEdgeCount hG csMirror : ℤ) - 1) / 2).toNat ∧
      ((-freedomNumber G + (fixedEdgeCount hG csMirror : ℤ) - 1) / 2).toNat ≤
        Module.finrank ℝ
          ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 csCharAp) ∧
      ((freedomNumber G + (fixedEdgeCount hG csMirror : ℤ) - 1) / 2).toNat ≤
        Module.finrank ℝ (isotypicSubmodule
          (mechanismRep hG (isOrthogonalRepresentation_dihedralPlaneRep 1) hp) 1 csCharApp) ∧
      1 ≤ selfStressDim G p := by
  have h1 := cs_finrank_sub_csCharAp_int hG hp hspan
  have h2 := cs_finrank_sub_csCharApp_int hG hp hspan
  obtain ⟨m₁, hm₁⟩ := cs_two_dvd_sub_add_one hG
  obtain ⟨m₂, hm₂⟩ := cs_two_dvd_add_sub_one hG
  have hsub : Module.finrank ℝ
      ↥(selfStressSubmodule G p ⊓ isotypicSubmodule (edgePermRep hG) 1 csCharAp) ≤
      selfStressDim G p := by rw [selfStressDim_def]; exact Submodule.finrank_mono inf_le_left
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

end ReflectionMaxwell

/-! ### Decidable scaled-integer certificates for rational $\mathcal{C}_s$ planar frameworks -/

/-- Rational coordinate pair `(x / d, y / d)` from integer numerators `xy` and denominator `d`. -/
def scaledRat (d : ℕ) (xy : ℤ × ℤ) : ℚ × ℚ := ((xy.1 : ℚ) / d, (xy.2 : ℚ) / d)

theorem scaledRat_def (d : ℕ) (xy : ℤ × ℤ) :
    scaledRat d xy = ((xy.1 : ℚ) / d, (xy.2 : ℚ) / d) := by rfl

@[simp]
theorem scaledRat_fst (d : ℕ) (xy : ℤ × ℤ) : (scaledRat d xy).1 = (xy.1 : ℚ) / d := by rfl

@[simp]
theorem scaledRat_snd (d : ℕ) (xy : ℤ × ℤ) : (scaledRat d xy).2 = (xy.2 : ℚ) / d := by rfl

section ConcreteFrameworkHelpers

private def symAdjOfEdges {n : ℕ} (edges : List (Fin n × Fin n)) (i j : Fin n) : Bool :=
  edges.any fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)

private def mkGraphOfEdges {n : ℕ} (edges : List (Fin n × Fin n))
    (hdiag : ∀ i, symAdjOfEdges edges i i = false) : SimpleGraph (Fin n) where
  Adj i j := symAdjOfEdges edges i j = true
  symm := ⟨fun i j h ↦ by
    simp only [symAdjOfEdges, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h ⊢
    rcases h with ⟨p, hp, h1 | h2⟩
    · exact ⟨p, hp, Or.inr h1⟩
    · exact ⟨p, hp, Or.inl h2⟩⟩
  loopless := ⟨fun i h ↦ by rw [hdiag i] at h; cases h⟩

private def upperEdges {n : ℕ} (edges : List (Fin n × Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p ↦ decide (p.1 < p.2) && symAdjOfEdges edges p.1 p.2

private theorem card_and_fixed_mkGraphOfEdges {n : ℕ} (edges : List (Fin n × Fin n))
    (hdiag : ∀ i, symAdjOfEdges edges i i = false) [MulAction (DihedralGroup 1) (Fin n)]
    (hG : IsGraphSymmetry (DihedralGroup 1) (mkGraphOfEdges edges hdiag)) :
    Nat.card (mkGraphOfEdges edges hdiag).edgeSet = (upperEdges edges).card ∧
      freedomNumber (mkGraphOfEdges edges hdiag) =
        2 * (n : ℤ) - ((upperEdges edges).card : ℤ) - 3 ∧
      fixedEdgeCount hG csMirror =
        ((upperEdges edges).filter fun p ↦
          (decide (csMirror • p.1 = p.1) && decide (csMirror • p.2 = p.2)) ||
          (decide (csMirror • p.1 = p.2) && decide (csMirror • p.2 = p.1))).card := by
  let G := mkGraphOfEdges edges hdiag
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : DecidableEq G.edgeSet := Classical.decEq G.edgeSet
  let toEdge : upperEdges edges → G.edgeSet := fun p ↦ ⟨s(p.1.1, p.1.2), by
    have hp := (Finset.mem_filter.mp p.2).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp; exact G.mem_edgeSet.mpr hp.2⟩
  have hbij : Function.Bijective toEdge := by
    refine ⟨fun ⟨⟨i₁, j₁⟩, hp₁⟩ ⟨⟨i₂, j₂⟩, hp₂⟩ heq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have h1 := (Finset.mem_filter.mp hp₁).2; have h2 := (Finset.mem_filter.mp hp₂).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
      rcases Sym2.eq_iff.mp (congr_arg Subtype.val heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact False.elim (lt_asymm h1.1 h2.1)
    · induction e using Sym2.ind with
      | _ u v =>
        have hadj : G.Adj u v := G.mem_edgeSet.mp he
        rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
        · exact ⟨⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlt, hadj⟩⟩⟩, rfl⟩
        · exact ⟨⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hgt, hadj.symm⟩⟩⟩,
            Subtype.ext Sym2.eq_swap⟩
  have hcard : Nat.card G.edgeSet = (upperEdges edges).card := by
    rw [Nat.card_congr (Equiv.ofBijective _ hbij).symm, Nat.card_eq_fintype_card, Fintype.card_coe]
  refine ⟨hcard, by rw [freedomNumber_def, hcard, Nat.card_eq_fintype_card, Fintype.card_fin], ?_⟩
  rw [fixedEdgeCount_eq_card_filter, eq_comm]
  refine Finset.card_bij (fun p hp ↦ toEdge ⟨p, (Finset.mem_filter.mp hp).1⟩)
    (fun ⟨i, j⟩ hp ↦ ?_) (fun _ _ _ _ heq ↦ congr_arg Subtype.val (hbij.1 heq)) (fun e he ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    change smulEdge hG csMirror ⟨s(i, j), _⟩ = ⟨s(i, j), _⟩
    rw [smulEdge_mk, Subtype.mk.injEq, Sym2.eq_iff]
    simpa [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hp.2
  · obtain ⟨⟨⟨i, j⟩, hp_mem⟩, rfl⟩ := hbij.2 e
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨hp_mem, ?_⟩, rfl⟩
    have hfix := (Finset.mem_filter.mp he).2
    change smulEdge hG csMirror ⟨s(i, j), _⟩ = ⟨s(i, j), _⟩ at hfix
    rw [smulEdge_mk, Subtype.mk.injEq, Sym2.eq_iff] at hfix
    simpa [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using hfix

private def crossZ (a b c : ℤ × ℤ) : ℤ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)
private def dotZ (a b c d : ℤ × ℤ) : ℤ := (a.1 - b.1) * (c.1 - d.1) + (a.2 - b.2) * (c.2 - d.2)

private def sepZ (a b c d : ℤ × ℤ) : Bool :=
  let s1 := crossZ a b c; let s2 := crossZ a b d
  decide ((0 ≤ s1 ∧ 0 ≤ s2 ∧ (0 < s1 ∨ 0 < s2)) ∨ (s1 ≤ 0 ∧ s2 ≤ 0 ∧ (s1 < 0 ∨ s2 < 0)))

private def disjSegZ (a b c d : ℤ × ℤ) : Bool :=
  sepZ a b c d || sepZ c d a b || decide (crossZ a b c = 0 ∧ crossZ a b d = 0 ∧
    ((dotZ c a b a ≤ 0 ∧ dotZ d a b a ≤ 0) ∨ (0 ≤ dotZ c b b a ∧ 0 ≤ dotZ d b b a)))

private def checkPlanarInt {n : ℕ} (edges : List (Fin n × Fin n)) (z : Fin n → ℤ × ℤ)
    (i₀ i₁ i₂ : Fin n) : Bool :=
  ((List.finRange n).all fun i ↦ (List.finRange n).all fun j ↦ (i == j) || decide (z i ≠ z j)) &&
  decide (crossZ (z i₀) (z i₁) (z i₂) ≠ 0) &&
  (edges.all fun e ↦ (List.finRange n).all fun k ↦
    decide (crossZ (z e.1) (z e.2) (z k) ≠ 0 ∨ 0 ≤ dotZ (z k) (z e.1) (z k) (z e.2))) &&
  (edges.all fun e₁ ↦ edges.all fun e₂ ↦
    (e₁.1 == e₂.1 && e₁.2 == e₂.2) || (e₁.1 == e₂.2 && e₁.2 == e₂.1) ||
      disjSegZ (z e₁.1) (z e₁.2) (z e₂.1) (z e₂.2))

private noncomputable def intPoint (a : ℤ × ℤ) : Plane := ratPoint (a.1, a.2)

private theorem mem_openSeg_intPoint {a b : ℤ × ℤ} {x : Plane}
    (hx : x ∈ openSegment ℝ (intPoint a) (intPoint b)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x 0 = (1 - t) * a.1 + t * b.1 ∧ x 1 = (1 - t) * a.2 + t * b.2 := by
  rw [openSegment_eq_image_lineMap, Set.mem_image] at hx
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  exact ⟨t, ht0, ht1, by simp [intPoint, AffineMap.lineMap_apply_module],
    by simp [intPoint, AffineMap.lineMap_apply_module]⟩

private theorem sq_sum_pos_of_neZ {a b : ℤ × ℤ} (hab : a ≠ b) :
    0 < ((b.1 : ℝ) - a.1) ^ 2 + ((b.2 : ℝ) - a.2) ^ 2 := by
  by_contra hle
  have h1 : (b.1 : ℝ) - a.1 = 0 := by
    nlinarith [sq_nonneg ((b.1 : ℝ) - a.1), sq_nonneg ((b.2 : ℝ) - a.2)]
  have h2 : (b.2 : ℝ) - a.2 = 0 := by
    nlinarith [sq_nonneg ((b.1 : ℝ) - a.1), sq_nonneg ((b.2 : ℝ) - a.2)]
  exact hab (Prod.ext (Int.cast_injective (sub_eq_zero.mp h1)).symm
    (Int.cast_injective (sub_eq_zero.mp h2)).symm)

private theorem not_sepZ_of_inter {a b c d : ℤ × ℤ} {x : Plane}
    (hab : x ∈ openSegment ℝ (intPoint a) (intPoint b))
    (hcd : x ∈ openSegment ℝ (intPoint c) (intPoint d)) : sepZ a b c d = false := by
  by_contra htr
  have hs := Bool.eq_true_of_not_eq_false htr
  obtain ⟨t, _, _, htx0, htx1⟩ := mem_openSeg_intPoint hab
  obtain ⟨s, hs0, hs1, hsx0, hsx1⟩ := mem_openSeg_intPoint hcd
  have hzero : (1 - s) * (crossZ a b c : ℝ) + s * (crossZ a b d : ℝ) = 0 := by
    calc (1 - s) * (crossZ a b c : ℝ) + s * (crossZ a b d : ℝ)
      _ = ((b.1 : ℝ) - a.1) * (x 1 - a.2) - ((b.2 : ℝ) - a.2) * (x 0 - a.1) := by
          simp only [crossZ, Int.cast_sub, Int.cast_mul]; rw [hsx0, hsx1]; ring
      _ = 0 := by rw [htx0, htx1]; ring
  simp only [sepZ, decide_eq_true_eq] at hs
  rcases hs with ⟨h1, h2, hp | hp⟩ | ⟨h1, h2, hn | hn⟩
  · nlinarith [show (0 : ℝ) ≤ crossZ a b c by exact_mod_cast h1,
      show (0 : ℝ) ≤ crossZ a b d by exact_mod_cast h2,
      show (0 : ℝ) < crossZ a b c by exact_mod_cast hp]
  · nlinarith [show (0 : ℝ) ≤ crossZ a b c by exact_mod_cast h1,
      show (0 : ℝ) ≤ crossZ a b d by exact_mod_cast h2,
      show (0 : ℝ) < crossZ a b d by exact_mod_cast hp]
  · nlinarith [show (crossZ a b c : ℝ) ≤ 0 by exact_mod_cast h1,
      show (crossZ a b d : ℝ) ≤ 0 by exact_mod_cast h2,
      show (crossZ a b c : ℝ) < 0 by exact_mod_cast hn]
  · nlinarith [show (crossZ a b c : ℝ) ≤ 0 by exact_mod_cast h1,
      show (crossZ a b d : ℝ) ≤ 0 by exact_mod_cast h2,
      show (crossZ a b d : ℝ) < 0 by exact_mod_cast hn]

private theorem isPlanar_of_checkPlanarInt {n : ℕ} (edges : List (Fin n × Fin n))
    (hdiag : ∀ i, symAdjOfEdges edges i i = false) {d : ℕ} (hd : 0 < d) (z : Fin n → ℤ × ℤ)
    {i₀ i₁ i₂ : Fin n} (hchk : checkPlanarInt edges z i₀ i₁ i₂ = true) :
    IsPlanarFramework (mkGraphOfEdges edges hdiag) (fun i ↦ ratPoint (scaledRat d (z i))) := by
  simp only [checkPlanarInt, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hinj_raw, hcross⟩, hvtx⟩, hedge⟩
  have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  set p : Fin n → Plane := fun i ↦ ratPoint (scaledRat d (z i))
  set p₀ : Fin n → Plane := fun i ↦ intPoint (z i)
  have hp_smul : ∀ i : Fin n, p i = (d : ℝ)⁻¹ • p₀ i := fun i ↦ by
    ext c; rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
      simp [p, p₀, intPoint, scaledRat, div_eq_inv_mul]
  have hinjZ : ∀ i j : Fin n, i ≠ j → z i ≠ z j := fun i j hne ↦
    (hinj_raw i (List.mem_finRange i) j (List.mem_finRange j)).resolve_left hne
  have hinj : Function.Injective p := fun i j hij ↦ by
    by_contra hne
    have h0 : p₀ i = p₀ j := smul_right_injective Plane (inv_ne_zero hdR)
      (show (d : ℝ)⁻¹ • p₀ i = (d : ℝ)⁻¹ • p₀ j by rw [← hp_smul, ← hp_smul, hij])
    have hq := ratPoint_injective h0
    exact hinjZ i j hne (Prod.ext (Int.cast_injective (congr_arg Prod.fst hq))
      (Int.cast_injective (congr_arg Prod.snd hq)))
  have hspan : affineSpan ℝ (Set.range p) = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hdet : (crossZ (z i₀) (z i₁) (z i₂) : ℝ) ≠ 0 := by exact_mod_cast hcross
    set D : ℝ := (crossZ (z i₀) (z i₁) (z i₂) : ℝ)
    let w' : Plane := (d : ℝ) • w
    set α : ℝ := ((w' 0 - (z i₀).1) * ((z i₂).2 - (z i₀).2) -
      (w' 1 - (z i₀).2) * ((z i₂).1 - (z i₀).1)) / D
    set β : ℝ := (((z i₁).1 - (z i₀).1) * (w' 1 - (z i₀).2) -
      ((z i₁).2 - (z i₀).2) * (w' 0 - (z i₀).1)) / D
    let idx : Fin 3 → Fin n := ![i₀, i₁, i₂]
    let wts : Fin 3 → ℝ := ![1 - α - β, α, β]
    have hw_sum : ∑ k : Fin 3, wts k = 1 := by simp [wts, Fin.sum_univ_three]; ring
    have hw_eq : Finset.univ.affineCombination ℝ (p ∘ idx) wts = w := by
      rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum (p i₀)]
      ext c
      have hc0 : (p (idx 0) -ᵥ p i₀) c = 0 := by simp [idx]
      have hc1 : (p (idx 1) -ᵥ p i₀) c = p i₁ c - p i₀ c := rfl
      have hc2 : (p (idx 2) -ᵥ p i₀) c = p i₂ c - p i₀ c := rfl
      have hw0 : wts 0 = 1 - α - β := rfl
      have hw1 : wts 1 = α := rfl
      have hw2 : wts 2 = β := rfl
      simp only [Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three, Function.comp_apply,
        vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hc0, hc1, hc2, hw0, hw1, hw2]
      rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl
      · simp only [p, scaledRat, ratPoint_apply_zero, Rat.cast_div, Rat.cast_intCast,
          Rat.cast_natCast, α, β, w', PiLp.smul_apply, smul_eq_mul]
        field_simp [hdet, hdR]; simp only [D, crossZ, Int.cast_sub, Int.cast_mul]; ring
      · simp only [p, scaledRat, ratPoint_apply_one, Rat.cast_div, Rat.cast_intCast,
          Rat.cast_natCast, α, β, w', PiLp.smul_apply, smul_eq_mul]
        field_simp [hdet, hdR]; simp only [D, crossZ, Int.cast_sub, Int.cast_mul]; ring
    rw [← hw_eq]
    exact affineSpan_mono ℝ (Set.range_comp_subset_range idx p)
      (affineCombination_mem_affineSpan hw_sum (p ∘ idx))
  have hmem_seg : ∀ {i j : Fin n} {x : Plane},
      x ∈ openSegment ℝ (p i) (p j) → (d : ℝ) • x ∈ openSegment ℝ (p₀ i) (p₀ j) := by
    intro i j x hx; rw [hp_smul i, hp_smul j] at hx
    simp only [openSegment_eq_image_lineMap, Set.mem_image, AffineMap.lineMap_apply_module] at hx ⊢
    obtain ⟨t, ht, htx⟩ := hx
    refine ⟨t, ht, ?_⟩
    rw [← htx, smul_add, smul_comm (d : ℝ) (1 - t), smul_comm (d : ℝ) t,
      smul_inv_smul₀ hdR, smul_inv_smul₀ hdR]
  have edge_mem : ∀ {u v : Fin n}, (mkGraphOfEdges edges hdiag).Adj u v →
      ∃ e ∈ edges, e.1 ≠ e.2 ∧ (s(u, v) : Sym2 (Fin n)) = s(e.1, e.2) ∧
        openSegment ℝ (p₀ u) (p₀ v) = openSegment ℝ (p₀ e.1) (p₀ e.2) := by
    intro u v huv
    have hne : u ≠ v := huv.ne
    change symAdjOfEdges edges u v = true at huv
    simp only [symAdjOfEdges, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
      beq_iff_eq] at huv
    obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := huv
    · exact ⟨e, he, hne, rfl, rfl⟩
    · exact ⟨e, he, hne.symm, Sym2.eq_swap, openSegment_symm ℝ _ _⟩
  rw [isPlanarFramework_iff]; refine ⟨hinj, hspan, isNonCrossingBars_iff.mpr ⟨?_, ?_⟩⟩
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne_sym
    obtain ⟨e₁, he₁, hne₁, hs₁, hseg₁⟩ := edge_mem h₁
    obtain ⟨e₂, he₂, _, hs₂, hseg₂⟩ := edge_mem h₂
    have hdisjZ : disjSegZ (z e₁.1) (z e₁.2) (z e₂.1) (z e₂.2) = true := by
      have hd_edge := hedge e₁ he₁ e₂ he₂
      have hn1 : ¬ (e₁.1 = e₂.1 ∧ e₁.2 = e₂.2) := fun ⟨h1, h2⟩ ↦
        hne_sym (hs₁.trans ((by rw [h1, h2] : (s(e₁.1, e₁.2) : Sym2 (Fin n)) =
          s(e₂.1, e₂.2)).trans hs₂.symm))
      have hn2 : ¬ (e₁.1 = e₂.2 ∧ e₁.2 = e₂.1) := fun ⟨h1, h2⟩ ↦
        hne_sym (hs₁.trans ((by rw [h1, h2]; exact Sym2.eq_swap :
          (s(e₁.1, e₁.2) : Sym2 (Fin n)) = s(e₂.1, e₂.2)).trans hs₂.symm))
      exact hd_edge.resolve_left (by tauto)
    rw [Set.disjoint_left]; intro y hy1 hy2
    have hx1 : (d : ℝ) • y ∈ openSegment ℝ (p₀ e₁.1) (p₀ e₁.2) := hseg₁ ▸ hmem_seg hy1
    have hx2 : (d : ℝ) • y ∈ openSegment ℝ (p₀ e₂.1) (p₀ e₂.2) := hseg₂ ▸ hmem_seg hy2
    set x := (d : ℝ) • y
    have hf1 := not_sepZ_of_inter hx1 hx2; have hf2 := not_sepZ_of_inter hx2 hx1
    simp only [disjSegZ, hf1, hf2, Bool.false_or, decide_eq_true_eq] at hdisjZ
    obtain ⟨t, ht0, ht1, htx0, htx1⟩ := mem_openSeg_intPoint hx1
    obtain ⟨s, hs0, hs1, hsx0, hsx1⟩ := mem_openSeg_intPoint hx2
    have hsq := sq_sum_pos_of_neZ (hinjZ e₁.1 e₁.2 hne₁)
    rcases hdisjZ.2.2 with ⟨hc, hd'⟩ | ⟨hc, hd'⟩
    · have hpos : (1 - s) * (dotZ (z e₂.1) (z e₁.1) (z e₁.2) (z e₁.1) : ℝ) +
          s * (dotZ (z e₂.2) (z e₁.1) (z e₁.2) (z e₁.1) : ℝ) =
          t * (((z e₁.2).1 - (z e₁.1).1) ^ 2 + ((z e₁.2).2 - (z e₁.1).2) ^ 2) := by
        calc _ = (x 0 - (z e₁.1).1) * ((z e₁.2).1 - (z e₁.1).1) +
                (x 1 - (z e₁.1).2) * ((z e₁.2).2 - (z e₁.1).2) := by
              simp only [dotZ, Int.cast_add, Int.cast_mul, Int.cast_sub]; rw [hsx0, hsx1]; ring
          _ = _ := by rw [htx0, htx1]; ring
      nlinarith [mul_pos ht0 hsq,
        show (dotZ (z e₂.1) (z e₁.1) (z e₁.2) (z e₁.1) : ℝ) ≤ 0 by exact_mod_cast hc,
        show (dotZ (z e₂.2) (z e₁.1) (z e₁.2) (z e₁.1) : ℝ) ≤ 0 by exact_mod_cast hd']
    · have hneg : (1 - s) * (dotZ (z e₂.1) (z e₁.2) (z e₁.2) (z e₁.1) : ℝ) +
          s * (dotZ (z e₂.2) (z e₁.2) (z e₁.2) (z e₁.1) : ℝ) =
          -(1 - t) * (((z e₁.2).1 - (z e₁.1).1) ^ 2 + ((z e₁.2).2 - (z e₁.1).2) ^ 2) := by
        calc _ = (x 0 - (z e₁.2).1) * ((z e₁.2).1 - (z e₁.1).1) +
                (x 1 - (z e₁.2).2) * ((z e₁.2).2 - (z e₁.1).2) := by
              simp only [dotZ, Int.cast_add, Int.cast_mul, Int.cast_sub]; rw [hsx0, hsx1]; ring
          _ = _ := by rw [htx0, htx1]; ring
      have h1t : 0 < 1 - t := by linarith
      nlinarith [mul_pos h1t hsq,
        show (0 : ℝ) ≤ dotZ (z e₂.1) (z e₁.2) (z e₁.2) (z e₁.1) by exact_mod_cast hc,
        show (0 : ℝ) ≤ dotZ (z e₂.2) (z e₁.2) (z e₁.2) (z e₁.1) by exact_mod_cast hd']
  · intro u v k huv hmem
    obtain ⟨e, he, hne_e, _, hseg⟩ := edge_mem huv
    have hmem₀ : p₀ k ∈ openSegment ℝ (p₀ e.1) (p₀ e.2) := by
      have := hseg ▸ hmem_seg hmem
      rwa [hp_smul k, smul_inv_smul₀ hdR] at this
    obtain ⟨t, ht0, ht1, hx0, hx1⟩ := mem_openSeg_intPoint hmem₀
    simp only [p₀, intPoint, ratPoint_apply_zero, ratPoint_apply_one, Rat.cast_intCast] at hx0 hx1
    have hcr0 : crossZ (z e.1) (z e.2) (z k) = 0 := (Int.cast_eq_zero (α := ℝ)).mp (by
      simp only [crossZ, Int.cast_sub, Int.cast_mul]; rw [hx0, hx1]; ring)
    have hdot_neg : ((dotZ (z k) (z e.1) (z k) (z e.2) : ℤ) : ℝ) < 0 := by
      have heq : ((dotZ (z k) (z e.1) (z k) (z e.2) : ℤ) : ℝ) =
          -t * (1 - t) * (((z e.2).1 - (z e.1).1) ^ 2 + ((z e.2).2 - (z e.1).2) ^ 2) := by
        simp only [dotZ, Int.cast_add, Int.cast_mul, Int.cast_sub]; rw [hx0, hx1]; ring
      rw [heq]; have ht_pos : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
      nlinarith [mul_pos ht_pos (sq_sum_pos_of_neZ (hinjZ e.1 e.2 hne_e))]
    rcases hvtx e he k (List.mem_finRange k) with hne0 | hge0
    · exact hne0 hcr0
    · exact not_lt_of_ge (by exact_mod_cast hge0) hdot_neg

@[instance_reducible]
private def csMulActionOfSwap {n : ℕ} (swap : Fin n → Fin n)
    (hinv : ∀ i : Fin n, swap (swap i) = i) : MulAction (DihedralGroup 1) (Fin n) where
  smul g i := match g with | .r _ => i | .sr _ => swap i
  one_smul _ := rfl
  mul_smul g₁ g₂ i := by
    cases g₁ <;> cases g₂ <;> first | rfl | exact (hinv i).symm

private theorem isGraphSymmetry_csOfSwap {n : ℕ} (edges : List (Fin n × Fin n))
    (hdiag : ∀ i, symAdjOfEdges edges i i = false) (swap : Fin n → Fin n)
    (hinv : ∀ i : Fin n, swap (swap i) = i)
    (hswap : ((List.finRange n).all fun u ↦ (List.finRange n).all fun v ↦
      !(symAdjOfEdges edges u v) || symAdjOfEdges edges (swap u) (swap v)) = true) :
    let _ := csMulActionOfSwap swap hinv
    IsGraphSymmetry (DihedralGroup 1) (mkGraphOfEdges edges hdiag) := by
  let _ := csMulActionOfSwap swap hinv
  rw [isGraphSymmetry_iff]; intro g u v huv
  cases g with
  | r _ => exact huv
  | sr _ =>
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hswap
    exact (hswap u (List.mem_finRange u) v (List.mem_finRange v)).resolve_left
      (by rw [huv]; decide)

private theorem isEquivariant_csOfSwap {n : ℕ} (d : ℕ) (z : Fin n → ℤ × ℤ) (swap : Fin n → Fin n)
    (hinv : ∀ i : Fin n, swap (swap i) = i)
    (hz : ∀ i : Fin n, z (swap i) = (-(z i).1, (z i).2)) :
    let _ := csMulActionOfSwap swap hinv
    IsEquivariantConfig (dihedralPlaneRep 1) (fun i ↦ ratPoint (scaledRat d (z i))) := by
  let _ := csMulActionOfSwap swap hinv
  rw [isEquivariantConfig_iff]; intro g i
  have h0 : dihedralAngle 1 0 = 0 := by rw [dihedralAngle_def, ZMod.val_zero]; simp
  cases g with
  | r k => rw [Subsingleton.elim k 0, dihedralPlaneRep_r, h0, rotPlane_zero]; rfl
  | sr k =>
    rw [Subsingleton.elim k 0, dihedralPlaneRep_sr, h0]
    change ratPoint (scaledRat d (z (swap i))) = reflPlane 0 (ratPoint (scaledRat d (z i)))
    rw [hz i]; ext c
    rcases (by clear * -; decide +revert : c = 0 ∨ c = 1) with rfl | rfl <;>
      simp [scaledRat, neg_div]

end ConcreteFrameworkHelpers

/-! ### Certified planar frameworks: Figure 3 and Example 1 / Figure 4(a, b, c) -/

section Figure3

private def fig3Edges : List (Fin 6 × Fin 6) :=
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 3), (1, 4), (2, 5)]

private def fig3Int : Fin 6 → ℤ × ℤ := ![(-3, 0), (3, 0), (0, 4), (-9, -2), (9, -2), (0, 10)]

/-- Underlying 6-vertex, 9-bar Desargues prism graph of Figure 3 (``). -/
def fig3Graph : SimpleGraph (Fin 6) := mkGraphOfEdges fig3Edges (by decide)

/-- Rational joint coordinates of Figure 3:
`(-1, 0), (1, 0), (0, 4/3), (-3, -2/3), (3, -2/3), (0, 10/3)`. -/
def fig3Coords : Fin 6 → ℚ × ℚ := fun i ↦ scaledRat 3 (fig3Int i)

/-- Planar joint configuration of Figure 3 in $\mathbb{R}^2$. -/
noncomputable def fig3Config : Fin 6 → Plane := fun i ↦ ratPoint (fig3Coords i)

/-- $\mathcal{C}_s$ vertex action on Figure 3. -/
@[instance_reducible]
def fig3MulAction : MulAction (DihedralGroup 1) (Fin 6) :=
  csMulActionOfSwap ![1, 0, 2, 4, 3, 5] (by decide)

attribute [local instance] fig3MulAction

/-- Figure 3 is a valid non-crossing planar bar-joint framework. -/
theorem fig3_isPlanarFramework : IsPlanarFramework fig3Graph fig3Config :=
  isPlanar_of_checkPlanarInt fig3Edges _ (by decide) fig3Int (i₀ := 0) (i₁ := 1) (i₂ := 2)
    (by decide)

/-- Figure 3 has $\mathcal{C}_s$ graph symmetry. -/
theorem fig3_isGraphSymmetry : IsGraphSymmetry (DihedralGroup 1) fig3Graph :=
  isGraphSymmetry_csOfSwap fig3Edges _ _ _ (by decide)

/-- Figure 3 is $\mathcal{C}_s$-equivariant under `dihedralPlaneRep 1`. -/
theorem fig3_isEquivariantConfig : IsEquivariantConfig (dihedralPlaneRep 1) fig3Config :=
  isEquivariant_csOfSwap 3 fig3Int _ _ (by decide)

/-- **Figure 3 (``)**: $e = 9$, $k = 0$, $e_\sigma = 3$, at least one
$A'$-symmetric self-stress, at least one $A''$-symmetric mechanism, and non-isostaticity. -/
theorem fig3_selfStress_and_mechanism :
    Nat.card fig3Graph.edgeSet = 9 ∧ freedomNumber fig3Graph = 0 ∧
      fixedEdgeCount fig3_isGraphSymmetry csMirror = 3 ∧
      1 ≤ Module.finrank ℝ ↥(selfStressSubmodule fig3Graph fig3Config ⊓
        isotypicSubmodule (edgePermRep fig3_isGraphSymmetry) 1 csCharAp) ∧
      1 ≤ Module.finrank ℝ (isotypicSubmodule
        (mechanismRep fig3_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 1)
          fig3_isEquivariantConfig) 1 csCharApp) ∧
      ¬ IsIsostatic fig3Graph fig3Config := by
  obtain ⟨hc, hfr, hfx⟩ := card_and_fixed_mkGraphOfEdges fig3Edges _ fig3_isGraphSymmetry
  have hedge : Nat.card fig3Graph.edgeSet = 9 := hc.trans (by decide)
  have hk : freedomNumber fig3Graph = 0 := hfr.trans (by decide)
  have he : fixedEdgeCount fig3_isGraphSymmetry csMirror = 3 := hfx.trans (by decide)
  have hobs := cs_obs_three_ge_three fig3_isGraphSymmetry fig3_isEquivariantConfig
    fig3_isPlanarFramework.affineSpan_eq_top hk (by omega)
  rw [he] at hobs
  exact ⟨hedge, hk, he, hobs.2.1, hobs.2.2.1, hobs.2.2.2⟩

end Figure3

section Example1Figure4

private def fig4aEdges : List (Fin 13 × Fin 13) :=
  [(5, 1), (1, 6), (5, 9), (1, 9), (10, 1), (10, 6), (5, 3), (4, 6),
   (9, 0), (0, 10), (3, 9), (10, 4), (11, 0), (12, 0), (3, 11), (12, 4),
   (3, 7), (4, 8), (7, 11), (8, 12), (11, 2), (12, 2), (2, 7), (2, 8)]

private def fig4aInt : Fin 13 → ℤ × ℤ :=
  ![(0, 0), (0, 10), (0, -10), (-10, 0), (10, 0), (-10, 8), (10, 8),
    (-12, -11), (12, -11), (-5, 5), (5, 5), (-5, -5), (5, -5)]

/-- Underlying 13-vertex, 24-bar graph of Figure 4(a) (``). -/
def fig4aGraph : SimpleGraph (Fin 13) := mkGraphOfEdges fig4aEdges (by decide)

/-- Rational joint coordinates of Figure 4(a) (`p1..p13`, lines 542--554). -/
def fig4aCoords : Fin 13 → ℚ × ℚ := fun i ↦ scaledRat 10 (fig4aInt i)

/-- Planar joint configuration of Figure 4(a). -/
noncomputable def fig4aConfig : Fin 13 → Plane := fun i ↦ ratPoint (fig4aCoords i)

/-- $\mathcal{C}_s$ vertex action on Figure 4(a). -/
@[instance_reducible]
def fig4aMulAction : MulAction (DihedralGroup 1) (Fin 13) :=
  csMulActionOfSwap ![0, 1, 2, 4, 3, 6, 5, 8, 7, 10, 9, 12, 11] (by decide)

section Fig4aProofs

attribute [local instance] fig4aMulAction

/-- Figure 4(a) is a valid non-crossing planar framework. -/
theorem fig4a_isPlanarFramework : IsPlanarFramework fig4aGraph fig4aConfig :=
  isPlanar_of_checkPlanarInt fig4aEdges _ (by decide) fig4aInt (i₀ := 0) (i₁ := 1) (i₂ := 3)
    (by decide)

/-- Figure 4(a) has $\mathcal{C}_s$ graph symmetry. -/
theorem fig4a_isGraphSymmetry : IsGraphSymmetry (DihedralGroup 1) fig4aGraph :=
  isGraphSymmetry_csOfSwap fig4aEdges _ _ _ (by decide)

/-- Figure 4(a) has $\mathcal{C}_s$-equivariant coordinates. -/
theorem fig4a_isEquivariantConfig : IsEquivariantConfig (dihedralPlaneRep 1) fig4aConfig :=
  isEquivariant_csOfSwap 10 fig4aInt _ _ (by decide)

/-- **Example 1(a) (``, line 684)**: $e = 24$, $k = -1$, $e_\sigma = 0$, and at least
one anti-symmetric ($A''$) self-stress. -/
theorem fig4a_counts_and_bounds :
    Nat.card fig4aGraph.edgeSet = 24 ∧ freedomNumber fig4aGraph = -1 ∧
      fixedEdgeCount fig4a_isGraphSymmetry csMirror = 0 ∧
      1 ≤ Module.finrank ℝ ↥(selfStressSubmodule fig4aGraph fig4aConfig ⊓
        isotypicSubmodule (edgePermRep fig4a_isGraphSymmetry) 1 csCharApp) := by
  obtain ⟨hc, hfr, hfx⟩ := card_and_fixed_mkGraphOfEdges fig4aEdges _ fig4a_isGraphSymmetry
  have hedge : Nat.card fig4aGraph.edgeSet = 24 := hc.trans (by decide)
  have hk : freedomNumber fig4aGraph = -1 := hfr.trans (by decide)
  have he : fixedEdgeCount fig4a_isGraphSymmetry csMirror = 0 := hfx.trans (by decide)
  have hobs := cs_obs_one fig4a_isGraphSymmetry fig4a_isEquivariantConfig
    fig4a_isPlanarFramework.affineSpan_eq_top (by omega) (by omega)
  rw [hk, he] at hobs
  exact ⟨hedge, hk, he, hobs.2.1⟩

end Fig4aProofs

private def fig4bEdges : List (Fin 13 × Fin 13) :=
  [(0, 1), (1, 2), (0, 3), (3, 4), (0, 7), (0, 8), (5, 1), (1, 6), (3, 9), (3, 10),
   (2, 5), (6, 2), (5, 7), (7, 9), (4, 9), (4, 10), (8, 6), (8, 10), (11, 9), (11, 7),
   (11, 5), (12, 8), (12, 10), (12, 6)]

private def fig4bInt : Fin 13 → ℤ × ℤ :=
  ![(0, 0), (0, 8), (0, 12), (0, -5), (0, -12), (-6, 8), (6, 8),
    (-9, 0), (9, 0), (-8, -5), (8, -5), (-16, 2), (16, 2)]

/-- Underlying 13-vertex, 24-bar graph of Figure 4(b) (``). -/
def fig4bGraph : SimpleGraph (Fin 13) := mkGraphOfEdges fig4bEdges (by decide)

/-- Graph isomorphism witnessing that Figure 4(b) has the exact same underlying graph as Figure 4(a)
(Example 1, line 686). -/
def fig4aGraphIsoFig4b : fig4aGraph ≃g fig4bGraph where
  toFun := ![0, 6, 9, 5, 10, 2, 12, 11, 4, 1, 8, 7, 3]
  invFun := ![0, 9, 5, 12, 8, 3, 1, 11, 10, 2, 4, 7, 6]
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by
    intro i j
    change symAdjOfEdges fig4bEdges _ _ = true ↔ symAdjOfEdges fig4aEdges i j = true
    revert i j; decide

/-- Rational joint coordinates of Figure 4(b) (`p1..p13`, lines 591--603). -/
def fig4bCoords : Fin 13 → ℚ × ℚ := fun i ↦ scaledRat 10 (fig4bInt i)

/-- Planar joint configuration of Figure 4(b). -/
noncomputable def fig4bConfig : Fin 13 → Plane := fun i ↦ ratPoint (fig4bCoords i)

/-- $\mathcal{C}_s$ vertex action on Figure 4(b). -/
@[instance_reducible]
def fig4bMulAction : MulAction (DihedralGroup 1) (Fin 13) :=
  csMulActionOfSwap ![0, 1, 2, 3, 4, 6, 5, 8, 7, 10, 9, 12, 11] (by decide)

section Fig4bProofs

attribute [local instance] fig4bMulAction

/-- Figure 4(b) is a valid non-crossing planar framework. -/
theorem fig4b_isPlanarFramework : IsPlanarFramework fig4bGraph fig4bConfig :=
  isPlanar_of_checkPlanarInt fig4bEdges _ (by decide) fig4bInt (i₀ := 0) (i₁ := 1) (i₂ := 7)
    (by decide)

/-- Figure 4(b) has $\mathcal{C}_s$ graph symmetry. -/
theorem fig4b_isGraphSymmetry : IsGraphSymmetry (DihedralGroup 1) fig4bGraph :=
  isGraphSymmetry_csOfSwap fig4bEdges _ _ _ (by decide)

/-- Figure 4(b) has $\mathcal{C}_s$-equivariant coordinates. -/
theorem fig4b_isEquivariantConfig : IsEquivariantConfig (dihedralPlaneRep 1) fig4bConfig :=
  isEquivariant_csOfSwap 10 fig4bInt _ _ (by decide)

/-- **Example 1(b) (``, line 686)**: $e = 24$, $k = -1$, $e_\sigma = 4$, at least $2$
fully-symmetric ($A'$) self-stresses, and at least $1$ anti-symmetric ($A''$) mechanism. -/
theorem fig4b_counts_and_bounds :
    Nat.card fig4bGraph.edgeSet = 24 ∧ freedomNumber fig4bGraph = -1 ∧
      fixedEdgeCount fig4b_isGraphSymmetry csMirror = 4 ∧
      2 ≤ Module.finrank ℝ ↥(selfStressSubmodule fig4bGraph fig4bConfig ⊓
        isotypicSubmodule (edgePermRep fig4b_isGraphSymmetry) 1 csCharAp) ∧
      1 ≤ Module.finrank ℝ (isotypicSubmodule
        (mechanismRep fig4b_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 1)
          fig4b_isEquivariantConfig) 1 csCharApp) ∧
      2 ≤ selfStressDim fig4bGraph fig4bConfig := by
  obtain ⟨hc, hfr, hfx⟩ := card_and_fixed_mkGraphOfEdges fig4bEdges _ fig4b_isGraphSymmetry
  have hedge : Nat.card fig4bGraph.edgeSet = 24 := hc.trans (by decide)
  have hk : freedomNumber fig4bGraph = -1 := hfr.trans (by decide)
  have he : fixedEdgeCount fig4b_isGraphSymmetry csMirror = 4 := hfx.trans (by decide)
  have hobs := cs_obs_two_ge_three fig4b_isGraphSymmetry fig4b_isEquivariantConfig
    fig4b_isPlanarFramework.affineSpan_eq_top (by omega) (by omega)
  rw [hk, he] at hobs
  exact ⟨hedge, hk, he, hobs.2.2.2.1, hobs.2.1, by have := hobs.2.2.2.2; omega⟩

end Fig4bProofs

private def fig4cEdges : List (Fin 12 × Fin 12) :=
  [(0, 1), (1, 3), (3, 2), (2, 0), (0, 4), (0, 8), (1, 5), (1, 9), (2, 10), (2, 6),
   (3, 7), (3, 11), (4, 5), (5, 9), (11, 7), (11, 9), (7, 6), (6, 10), (10, 8), (8, 4)]

private def fig4cInt : Fin 12 → ℤ × ℤ :=
  ![(-4, 5), (4, 5), (-7, -5), (7, -5), (-8, 10), (8, 10),
    (-8, -10), (8, -10), (-15, 8), (15, 8), (-15, -8), (15, -8)]

/-- Underlying 12-vertex, 20-bar graph of Figure 4(c) (``). -/
def fig4cGraph : SimpleGraph (Fin 12) := mkGraphOfEdges fig4cEdges (by decide)

/-- Rational joint coordinates of Figure 4(c) (`p1..p12`, lines 639--650). -/
def fig4cCoords : Fin 12 → ℚ × ℚ := fun i ↦ scaledRat 10 (fig4cInt i)

/-- Planar joint configuration of Figure 4(c). -/
noncomputable def fig4cConfig : Fin 12 → Plane := fun i ↦ ratPoint (fig4cCoords i)

/-- $\mathcal{C}_s$ vertex action on Figure 4(c). -/
@[instance_reducible]
def fig4cMulAction : MulAction (DihedralGroup 1) (Fin 12) :=
  csMulActionOfSwap ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10] (by decide)

section Fig4cProofs

attribute [local instance] fig4cMulAction

/-- Figure 4(c) is a valid non-crossing planar framework. -/
theorem fig4c_isPlanarFramework : IsPlanarFramework fig4cGraph fig4cConfig :=
  isPlanar_of_checkPlanarInt fig4cEdges _ (by decide) fig4cInt (i₀ := 0) (i₁ := 1) (i₂ := 2)
    (by decide)

/-- Figure 4(c) has $\mathcal{C}_s$ graph symmetry. -/
theorem fig4c_isGraphSymmetry : IsGraphSymmetry (DihedralGroup 1) fig4cGraph :=
  isGraphSymmetry_csOfSwap fig4cEdges _ _ _ (by decide)

/-- Figure 4(c) has $\mathcal{C}_s$-equivariant coordinates. -/
theorem fig4c_isEquivariantConfig : IsEquivariantConfig (dihedralPlaneRep 1) fig4cConfig :=
  isEquivariant_csOfSwap 10 fig4cInt _ _ (by decide)

/-- **Example 1(c) (``, line 688)**: $e = 20$, $k = 1$, $e_\sigma = 4$, at least $1$
symmetry-detectable fully-symmetric ($A'$) self-stress despite $k > 0$, and at least $2$
anti-symmetric ($A''$) mechanisms. -/
theorem fig4c_counts_and_bounds :
    Nat.card fig4cGraph.edgeSet = 20 ∧ freedomNumber fig4cGraph = 1 ∧
      fixedEdgeCount fig4c_isGraphSymmetry csMirror = 4 ∧
      1 ≤ Module.finrank ℝ ↥(selfStressSubmodule fig4cGraph fig4cConfig ⊓
        isotypicSubmodule (edgePermRep fig4c_isGraphSymmetry) 1 csCharAp) ∧
      2 ≤ Module.finrank ℝ (isotypicSubmodule
        (mechanismRep fig4c_isGraphSymmetry (isOrthogonalRepresentation_dihedralPlaneRep 1)
          fig4c_isEquivariantConfig) 1 csCharApp) ∧
      1 ≤ selfStressDim fig4cGraph fig4cConfig := by
  obtain ⟨hc, hfr, hfx⟩ := card_and_fixed_mkGraphOfEdges fig4cEdges _ fig4c_isGraphSymmetry
  have hedge : Nat.card fig4cGraph.edgeSet = 20 := hc.trans (by decide)
  have hk : freedomNumber fig4cGraph = 1 := hfr.trans (by decide)
  have he : fixedEdgeCount fig4c_isGraphSymmetry csMirror = 4 := hfx.trans (by decide)
  have hobs := cs_obs_four_ge_three fig4c_isGraphSymmetry fig4c_isEquivariantConfig
    fig4c_isPlanarFramework.affineSpan_eq_top (by omega) (by omega)
  rw [hk, he] at hobs
  exact ⟨hedge, hk, he, hobs.2.2.1, hobs.2.2.2.1, hobs.2.2.2.2⟩

end Fig4cProofs

end Example1Figure4

end Papers.arxiv_2108_06620
