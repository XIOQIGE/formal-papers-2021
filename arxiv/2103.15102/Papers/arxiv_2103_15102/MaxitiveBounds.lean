module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kupper, José Miguel Zapata, "Weakly
   maxitive set functions and their possibility distributions", arXiv:2103.15102,
   https://arxiv.org/abs/2103.15102. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_15102.Defs

/-!
# Maxitive Integral Bounds and Weak Maxitivity

This module formalizes Section 3 of Michael Kupper and José Miguel Zapata, *Weakly maxitive
set functions and their possibility distributions* (`arXiv:2103.15102`). It establishes
order-topological properties of open/closed upper and lower sets, basic properties of the maxitive
integral and extended concentration, recovery of concentrations from indicators, the monotone
Varadhan-type equivalences between concentration bounds and integral bounds, properties and
neighborhood characterization of the minimal rate function, and the connections between monotone
large deviation bounds, weak maxitivity, and tightness.

## Main declarations

- Order-topological properties (`lem:basictop`): `isOpenUpper_iff_compl_isClosedLower`,
  `isClosedUpper_iff_compl_isOpenLower`, `IsIncLsc.isOpenUpper_gt`, `IsIncUsc.isClosedUpper_ge`,
  `HasBasisUpperLower.isOpenUpper_upperClosure`, `HasBasisUpperLower.isOpenLower_lowerClosure`,
  `HasBasisUpperLower.isUpperSet_closure`, and indicator regularity lemmas.
- Maxitive integral properties: `maxitiveIntegral_eq_iSup_extendedConcentration_ge`,
  `maxitiveIntegral_eq_iSup_extendedConcentration_gt`,
  `maxitiveIntegral_eq_of_isIncLsc_and_isIncUsc`, `maxitiveIntegral_const`, `maxitiveIntegral_mono`,
  `maxitiveIntegral_add_const`.
- Concentration recovery (`prop:concentration`):
  `concentration_eq_maxitiveIntegral_negInfIndicator`,
  `concentration_eq_iInf_maxitiveIntegral_constNegIndicator`.
- Monotone Varadhan bounds (`thm:mVaradhan1`): `mVaradhan_lower_iff`, `mVaradhan_upper_iff`,
  `mVaradhan_upper_compactGen_iff`.
- Minimal rate function (`lem:ratefunction1`): `le_minimalRate_of_isIncLsc`,
  `minimalRate_satisfies_L1`, `minimalRate_satisfies_LDPL`, `minimalRate_le_of_L1`,
  `minimalRate_le_of_LDPL`, `minimalRate_monotone`, `minimalRate_lowerSemicontinuous`,
  `neg_minimalRate_eq_iInf_nhds`.
- Weak maxitivity and tightness (`prop:LDPupper`, `cor:tightness`): `isWeaklyMaxitive_of_mldp`,
  `IsWeaklyMaxitive.satisfies_upper_compactGen`, `IsWeaklyMaxitive.satisfies_upper_of_isTight`.

## Source correspondence

- Paper: `arXiv:2103.15102`, Section 3 (`main.tex`, lines 199–505).
- Lemma 3.2: `isOpenUpper_iff_compl_isClosedLower` through
  `HasBasisUpperLower.isUpperSet_closure`.
- Section 3.2: `maxitiveIntegral_eq_iSup_extendedConcentration_ge` through
  `maxitiveIntegral_add_const`.
- Proposition 3.3:
  `concentration_eq_maxitiveIntegral_negInfIndicator`,
  `concentration_eq_iInf_maxitiveIntegral_constNegIndicator`.
- Theorem 3.4: `mVaradhan_lower_iff`, `mVaradhan_upper_iff`,
  `mVaradhan_upper_compactGen_iff`.
- Lemma 3.5: `neg_minimalRate_eq_iInf_nhds`.
- Proposition 3.7: `isWeaklyMaxitive_of_mldp`.
- Proposition 3.8: `IsWeaklyMaxitive.satisfies_upper_compactGen`.
- Corollary 3.10: `IsWeaklyMaxitive.satisfies_upper_of_isTight`.

## Formalization Notes

None in Section 3.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2103_15102

section OrderTopology

variable {E : Type*} [Preorder E]

/-- The upper closure of any subset of a preordered set is an upper set. -/
lemma isUpperSet_upperClosure (A : Set E) : IsUpperSet (upperClosure A : Set E) :=
  (upperClosure A).upper

/-- The lower closure of any subset of a preordered set is a lower set. -/
lemma isLowerSet_lowerClosure (A : Set E) : IsLowerSet (lowerClosure A : Set E) :=
  (lowerClosure A).lower

/-- A subset's complement is upwards closed if and only if the subset is downwards closed. -/
lemma compl_isUpperSet_iff_isLowerSet {A : Set E} : IsUpperSet Aᶜ ↔ IsLowerSet A :=
  ⟨fun h _ _ hba ha ↦ by_contra fun hb ↦ h hba hb ha,
   fun h _ _ hab ha hb ↦ ha (h hab hb)⟩

/-- A subset's complement is downwards closed if and only if the subset is upwards closed. -/
lemma compl_isLowerSet_iff_isUpperSet {A : Set E} : IsLowerSet Aᶜ ↔ IsUpperSet A :=
  ⟨fun h _ _ hab ha ↦ by_contra fun hb ↦ h hab hb ha,
   fun h _ _ hba ha hb ↦ ha (h hba hb)⟩

private lemma upperClosure_subset_upperClosure {s t : Set E} (h : s ⊆ t) :
    (upperClosure s : Set E) ⊆ upperClosure t := fun _ hx ↦
  let ⟨a, ha, hay⟩ := mem_upperClosure.mp hx
  mem_upperClosure.mpr ⟨a, h ha, hay⟩

private lemma lowerClosure_subset_lowerClosure {s t : Set E} (h : s ⊆ t) :
    (lowerClosure s : Set E) ⊆ lowerClosure t := fun _ hx ↦
  let ⟨a, ha, hya⟩ := mem_lowerClosure.mp hx
  mem_lowerClosure.mpr ⟨a, h ha, hya⟩

end OrderTopology

section BasicTopology

variable {E : Type*} [TopologicalSpace E] [Preorder E]

/-- Lemma 3.2(1): $A \in \mathcal{O}^\uparrow$ if and only if
$A^c \in \mathcal{C}^\downarrow$. -/
theorem isOpenUpper_iff_compl_isClosedLower {A : Set E} :
    IsOpenUpper A ↔ IsClosedLower Aᶜ := by
  simp only [isOpenUpper_iff, isClosedLower_iff, isClosed_compl_iff,
    compl_isLowerSet_iff_isUpperSet]

/-- Lemma 3.2(2): $A \in \mathcal{C}^\uparrow$ if and only if
$A^c \in \mathcal{O}^\downarrow$. -/
theorem isClosedUpper_iff_compl_isOpenLower {A : Set E} :
    IsClosedUpper A ↔ IsOpenLower Aᶜ := by
  simp only [isClosedUpper_iff, isOpenLower_iff, isOpen_compl_iff,
    ← compl_isLowerSet_iff_isUpperSet]

/-- Lemma 3.2(3): if $f \in L^\uparrow$, then $\{f > c\} \in
\mathcal{O}^\uparrow$ for all $c \in \mathbb{R}$. -/
theorem IsIncLsc.isOpenUpper_gt {f : E → EReal} (hf : IsIncLsc f) (c : ℝ) :
    IsOpenUpper {x : E | (c : EReal) < f x} := by
  rw [isIncLsc_iff] at hf
  rw [isOpenUpper_iff]
  exact ⟨hf.2.1.isOpen_preimage (c : EReal), fun _ _ hxy hx ↦ lt_of_lt_of_le hx (hf.1 hxy)⟩

/-- Lemma 3.2(4): if $f \in U^\uparrow$, then $\{f \ge c\} \in
\mathcal{C}^\uparrow$ for all $c \in \mathbb{R}$. -/
theorem IsIncUsc.isClosedUpper_ge {f : E → EReal} (hf : IsIncUsc f) (c : ℝ) :
    IsClosedUpper {x : E | (c : EReal) ≤ f x} := by
  rw [isIncUsc_iff] at hf
  rw [isClosedUpper_iff]
  exact ⟨hf.2.1.isClosed_preimage (c : EReal), fun _ _ hxy hx ↦ le_trans hx (hf.1 hxy)⟩

/-- Lemma 3.2(5): under Assumption 3.1, if $V \subseteq E$ is open,
then ${\uparrow}V \in \mathcal{O}^\uparrow$. -/
theorem HasBasisUpperLower.isOpenUpper_upperClosure {U : Set (Set E)}
    (hU : HasBasisUpperLower U) {V : Set E} (hV : IsOpen V) :
    IsOpenUpper (upperClosure V : Set E) := by
  rw [isOpenUpper_iff]
  refine ⟨isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_, isUpperSet_upperClosure V⟩
  rcases mem_upperClosure.mp hy with ⟨x, hxV, hxy⟩
  rcases hU.isBasis.mem_nhds_iff.mp (hV.mem_nhds hxV) with ⟨Ux, hUx, hxUx, hUxV⟩
  rcases hU.upper_compat hxy hUx hxUx with ⟨Uy, hUy, hyUy, hUyUx⟩
  exact Filter.mem_of_superset ((hU.isBasis.isOpen hUy).mem_nhds hyUy)
    (hUyUx.trans (upperClosure_subset_upperClosure hUxV))

/-- Dual of Lemma 3.2(5): under Assumption 3.1, if $V \subseteq E$ is open, then
${\downarrow}V \in \mathcal{O}^\downarrow$. -/
theorem HasBasisUpperLower.isOpenLower_lowerClosure {U : Set (Set E)}
    (hU : HasBasisUpperLower U) {V : Set E} (hV : IsOpen V) :
    IsOpenLower (lowerClosure V : Set E) := by
  rw [isOpenLower_iff]
  refine ⟨isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_, isLowerSet_lowerClosure V⟩
  rcases mem_lowerClosure.mp hx with ⟨y, hyV, hxy⟩
  rcases hU.isBasis.mem_nhds_iff.mp (hV.mem_nhds hyV) with ⟨Uy, hUy, hyUy, hUyV⟩
  rcases hU.lower_compat hxy hUy hyUy with ⟨Ux, hUx, hxUx, hUxUy⟩
  exact Filter.mem_of_superset ((hU.isBasis.isOpen hUx).mem_nhds hxUx)
    (hUxUy.trans (lowerClosure_subset_lowerClosure hUyV))

/-- Lemma 3.2(6): under Assumption 3.1, if $A \subseteq E$ is upwards
closed, then $\mathrm{cl}(A)$ is upwards closed. -/
theorem HasBasisUpperLower.isUpperSet_closure {U : Set (Set E)}
    (hU : HasBasisUpperLower U) {A : Set E} (hA : IsUpperSet A) :
    IsUpperSet (closure A) := by
  intro x y hxy hx
  rw [mem_closure_iff] at hx ⊢
  intro W hW hyW
  rcases hU.isBasis.mem_nhds_iff.mp (hW.mem_nhds hyW) with ⟨Uy, hUy, hyUy, hUyW⟩
  rcases hU.lower_compat hxy hUy hyUy with ⟨Ux, hUx, hxUx, hUxUy⟩
  rcases hx Ux (hU.isBasis.isOpen hUx) hxUx with ⟨x', hx'Ux, hx'A⟩
  rcases mem_lowerClosure.mp (hUxUy hx'Ux) with ⟨y', hy'Uy, hx'y'⟩
  exact ⟨y', hUyW hy'Uy, hA hx'y' hx'A⟩

omit [TopologicalSpace E] [Preorder E] in
private lemma setOf_lt_negInfIndicator {A : Set E} (y : EReal) :
    {x : E | y < negInfIndicator A x} = if y < 0 then A else ∅ := by
  ext x
  by_cases hx : x ∈ A <;> simp [hx]

omit [TopologicalSpace E] [Preorder E] in
private lemma setOf_le_negInfIndicator {A : Set E} (y : EReal) :
    {x : E | y ≤ negInfIndicator A x} = if y = ⊥ then Set.univ else if y ≤ 0 then A else ∅ := by
  ext x
  cases y with
  | bot => simp
  | top => simp
  | coe c =>
    by_cases hx : x ∈ A <;> simp [hx, EReal.coe_ne_bot]

/-- If $A \in \mathcal{O}^\uparrow$, then $-\infty 1_{A^c} \in L^\uparrow$. -/
theorem IsOpenUpper.isIncLsc_negInfIndicator {A : Set E} (hA : IsOpenUpper A) :
    IsIncLsc (negInfIndicator A) := by
  rw [isOpenUpper_iff] at hA
  rw [isIncLsc_iff]
  refine ⟨?_, lowerSemicontinuous_iff_isOpen_preimage.mpr fun y ↦ ?_, negInfIndicator_ne_top A⟩
  · intro x y hxy
    by_cases hx : x ∈ A
    · simp [hx, hA.2 hxy hx]
    · simp [hx]
  · change IsOpen {x : E | y < negInfIndicator A x}
    rw [setOf_lt_negInfIndicator]
    split_ifs
    · exact hA.1
    · exact isOpen_empty

/-- If $A \in \mathcal{C}^\uparrow$, then $-\infty 1_{A^c} \in U^\uparrow$. -/
theorem IsClosedUpper.isIncUsc_negInfIndicator {A : Set E} (hA : IsClosedUpper A) :
    IsIncUsc (negInfIndicator A) := by
  rw [isClosedUpper_iff] at hA
  rw [isIncUsc_iff]
  refine ⟨?_, upperSemicontinuous_iff_isClosed_preimage.mpr fun y ↦ ?_, negInfIndicator_ne_top A⟩
  · intro x y hxy
    by_cases hx : x ∈ A
    · simp [hx, hA.2 hxy hx]
    · simp [hx]
  · change IsClosed {x : E | y ≤ negInfIndicator A x}
    rw [setOf_le_negInfIndicator]
    split_ifs
    · exact isClosed_univ
    · exact hA.1
    · exact isClosed_empty

omit [TopologicalSpace E] [Preorder E] in
private lemma setOf_lt_constNegIndicator {r : ℝ} (hr : r ≤ 0) {A : Set E} (y : EReal) :
    {x : E | y < constNegIndicator r A x} =
      if y < (r : EReal) then Set.univ else if y < 0 then A else ∅ := by
  cases y with
  | bot => ext x; by_cases hx : x ∈ A <;> simp [hx, EReal.bot_lt_coe]
  | top => ext x; by_cases hx : x ∈ A <;> simp
  | coe c =>
    have h0 : ((c : EReal) < 0) ↔ c < 0 := by
      rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
    by_cases hcr : c < r
    · have hcr' : (c : EReal) < (r : EReal) := EReal.coe_lt_coe_iff.mpr hcr
      have hc0 : c < 0 := lt_of_lt_of_le hcr hr
      have hc0' : (c : EReal) < 0 := h0.mpr hc0
      ext x
      by_cases hx : x ∈ A <;> simp [hcr', hc0', hx]
    · have hcr' : ¬(c : EReal) < (r : EReal) := by rwa [EReal.coe_lt_coe_iff]
      by_cases hc0 : c < 0
      · have hc0' : (c : EReal) < 0 := h0.mpr hc0
        ext x
        by_cases hx : x ∈ A <;> simp [hcr', hc0', hx]
      · have hc0' : ¬(c : EReal) < 0 := by rwa [h0]
        ext x
        by_cases hx : x ∈ A <;> simp [hcr', hc0', hx]

omit [TopologicalSpace E] [Preorder E] in
private lemma setOf_le_constNegIndicator {r : ℝ} (hr : r ≤ 0) {A : Set E} (y : EReal) :
    {x : E | y ≤ constNegIndicator r A x} =
      if y ≤ (r : EReal) then Set.univ else if y ≤ 0 then A else ∅ := by
  cases y with
  | bot => ext x; by_cases hx : x ∈ A <;> simp
  | top => ext x; by_cases hx : x ∈ A <;> simp
  | coe c =>
    have h0 : ((c : EReal) ≤ 0) ↔ c ≤ 0 := by
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    by_cases hcr : c ≤ r
    · have hcr' : (c : EReal) ≤ (r : EReal) := EReal.coe_le_coe_iff.mpr hcr
      have hc0 : c ≤ 0 := le_trans hcr hr
      have hc0' : (c : EReal) ≤ 0 := h0.mpr hc0
      ext x
      by_cases hx : x ∈ A <;> simp [hcr', hc0', hx]
    · have hcr' : ¬(c : EReal) ≤ (r : EReal) := by rwa [EReal.coe_le_coe_iff]
      by_cases hc0 : c ≤ 0
      · have hc0' : (c : EReal) ≤ 0 := h0.mpr hc0
        ext x
        by_cases hx : x ∈ A <;> simp [hcr', hc0', hx]
      · have hc0' : ¬(c : EReal) ≤ 0 := by rwa [h0]
        ext x
        by_cases hx : x ∈ A <;> simp [hcr', hc0', hx]

/-- If $A \in \mathcal{O}^\uparrow$ and $r \le 0$, then $r 1_{A^c} \in L^\uparrow$. -/
theorem IsOpenUpper.isIncLsc_constNegIndicator {r : ℝ} (hr : r ≤ 0) {A : Set E}
    (hA : IsOpenUpper A) : IsIncLsc (constNegIndicator r A) := by
  rw [isOpenUpper_iff] at hA
  rw [isIncLsc_iff]
  refine ⟨?_, lowerSemicontinuous_iff_isOpen_preimage.mpr fun y ↦ ?_,
    constNegIndicator_ne_top r A⟩
  · intro x y hxy
    by_cases hx : x ∈ A
    · simp [hx, hA.2 hxy hx]
    · by_cases hy : y ∈ A
      · simp [hx, hy, hr]
      · simp [hx, hy]
  · change IsOpen {x : E | y < constNegIndicator r A x}
    rw [setOf_lt_constNegIndicator hr]
    split_ifs
    · exact isOpen_univ
    · exact hA.1
    · exact isOpen_empty

/-- If $A \in \mathcal{C}^\uparrow$ and $r \le 0$, then $r 1_{A^c} \in U^\uparrow$. -/
theorem IsClosedUpper.isIncUsc_constNegIndicator {r : ℝ} (hr : r ≤ 0) {A : Set E}
    (hA : IsClosedUpper A) : IsIncUsc (constNegIndicator r A) := by
  rw [isClosedUpper_iff] at hA
  rw [isIncUsc_iff]
  refine ⟨?_, upperSemicontinuous_iff_isClosed_preimage.mpr fun y ↦ ?_,
    constNegIndicator_ne_top r A⟩
  · intro x y hxy
    by_cases hx : x ∈ A
    · simp [hx, hA.2 hxy hx]
    · by_cases hy : y ∈ A
      · simp [hx, hy, hr]
      · simp [hx, hy]
  · change IsClosed {x : E | y ≤ constNegIndicator r A x}
    rw [setOf_le_constNegIndicator hr]
    split_ifs
    · exact isClosed_univ
    · exact hA.1
    · exact isClosed_empty

/-- If $C \in \mathcal{C}_c^\uparrow$, then $-\infty 1_{C^c} \in U_c^\uparrow$. -/
theorem IsCompactGenClosedUpper.isIncUscCompactGen_negInfIndicator {C : Set E}
    (hC : IsCompactGenClosedUpper C) : IsIncUscCompactGen (negInfIndicator C) := by
  rw [isIncUscCompactGen_iff]
  refine ⟨hC.isClosedUpper.isIncUsc_negInfIndicator, fun c ↦ ?_⟩
  rw [setOf_le_negInfIndicator]
  split_ifs with h1 h2
  · exact absurd h1 (EReal.coe_ne_bot c)
  · exact hC
  · rw [isCompactGenClosedUpper_iff]
    exact ⟨isClosedUpper_empty, ∅, isCompact_empty, by simp⟩

end BasicTopology

section MaxitiveIntegralProps

variable {E : Type*} [TopologicalSpace E] [Preorder E]

private lemma ereal_le_of_forall_sub_pos_add_le {c : ℝ} {a S : EReal}
    (h : ∀ ε : ℝ, 0 < ε → ((c - ε : ℝ) : EReal) + a ≤ S) :
    (c : EReal) + a ≤ S := by
  cases a with
  | bot => simp
  | top =>
    have h1 := h 1 zero_lt_one
    simp only [EReal.coe_add_top] at h1 ⊢
    exact h1
  | coe r =>
    cases S with
    | top => exact le_top
    | bot =>
      have h1 := h 1 zero_lt_one
      rw [← EReal.coe_add] at h1
      exact absurd h1 (not_le.mpr (EReal.bot_lt_coe _))
    | coe s =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      by_contra hlt
      push Not at hlt
      have h2 := h ((c + r - s) / 2) (by linarith)
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h2
      linarith

private lemma iSup_extendedConcentration_ge_eq_gt (J : Concentration E) (f : E → EReal) :
    (⨆ c : ℝ, (c : EReal) + extendedConcentration J {x : E | (c : EReal) ≤ f x}) =
      ⨆ c : ℝ, (c : EReal) + extendedConcentration J {x : E | (c : EReal) < f x} := by
  apply le_antisymm
  · refine iSup_le fun c ↦ ereal_le_of_forall_sub_pos_add_le fun ε hε ↦ ?_
    have hsub : {x : E | (c : EReal) ≤ f x} ⊆ {x : E | ((c - ε : ℝ) : EReal) < f x} :=
      fun _ hx ↦ lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (sub_lt_self c hε)) hx
    exact le_iSup_of_le (c - ε) (add_le_add_right (extendedConcentration_mono J hsub) _)
  · refine iSup_le fun c ↦ le_iSup_of_le c ?_
    have hsub : {x : E | (c : EReal) < f x} ⊆ {x : E | (c : EReal) ≤ f x} :=
      fun _ (hx : (c : EReal) < f _) ↦ le_of_lt hx
    exact add_le_add_right (extendedConcentration_mono J hsub) _

/-- Representation of $\phi_J(f)$ via extended concentration on strict superlevel sets for
$f \in LU^\uparrow$ (`main.tex:280`). -/
theorem maxitiveIntegral_eq_iSup_extendedConcentration_gt (J : Concentration E)
    {f : E → EReal} (hf : IsIncLscOrUsc f) :
    maxitiveIntegral J f =
      ⨆ c : ℝ, (c : EReal) + extendedConcentration J {x : E | (c : EReal) < f x} := by
  rw [isIncLscOrUsc_iff] at hf
  rcases hf with hL | hU
  · rw [maxitiveIntegral_of_isIncLsc J hL]
    exact iSup_congr fun c ↦ by
      rw [extendedConcentration_eq_of_mem J (hL.isOpenUpper_gt c).isOpenOrClosedUpper]
  · by_cases hL : IsIncLsc f
    · rw [maxitiveIntegral_of_isIncLsc J hL]
      exact iSup_congr fun c ↦ by
        rw [extendedConcentration_eq_of_mem J (hL.isOpenUpper_gt c).isOpenOrClosedUpper]
    · rw [maxitiveIntegral_of_not_isIncLsc J hL, ← iSup_extendedConcentration_ge_eq_gt]
      exact iSup_congr fun c ↦ by
        rw [extendedConcentration_eq_of_mem J (hU.isClosedUpper_ge c).isOpenOrClosedUpper]

/-- Representation of $\phi_J(f)$ via extended concentration on non-strict superlevel sets for
$f \in LU^\uparrow$ (`main.tex:280`). -/
theorem maxitiveIntegral_eq_iSup_extendedConcentration_ge (J : Concentration E)
    {f : E → EReal} (hf : IsIncLscOrUsc f) :
    maxitiveIntegral J f =
      ⨆ c : ℝ, (c : EReal) + extendedConcentration J {x : E | (c : EReal) ≤ f x} := by
  rw [maxitiveIntegral_eq_iSup_extendedConcentration_gt J hf,
    iSup_extendedConcentration_ge_eq_gt]

/-- Consistency of the two branches of $\phi_J(f)$ on $L^\uparrow \cap U^\uparrow$
(`main.tex:282`). -/
theorem maxitiveIntegral_eq_of_isIncLsc_and_isIncUsc (J : Concentration E) {f : E → EReal}
    (hL : IsIncLsc f) (hU : IsIncUsc f) :
    maxitiveIntegral J f = (⨆ c : ℝ, (c : EReal) + J {x : E | (c : EReal) < f x}) ∧
      maxitiveIntegral J f = ⨆ c : ℝ, (c : EReal) + J {x : E | (c : EReal) ≤ f x} := by
  refine ⟨maxitiveIntegral_of_isIncLsc J hL, ?_⟩
  rw [maxitiveIntegral_eq_iSup_extendedConcentration_ge J hL.isIncLscOrUsc]
  exact iSup_congr fun c ↦ by
    rw [extendedConcentration_eq_of_mem J (hU.isClosedUpper_ge c).isOpenOrClosedUpper]

/-- Constant preservation $\phi_J(c) = c$ for $c \in \mathbb{R}$ (`main.tex:282`). -/
theorem maxitiveIntegral_const (J : Concentration E) (c : ℝ) :
    maxitiveIntegral J (fun _ : E ↦ (c : EReal)) = (c : EReal) := by
  rw [maxitiveIntegral_of_isIncLsc J (isIncLsc_const c)]
  apply le_antisymm
  · refine iSup_le fun d ↦ ?_
    by_cases hdc : d < c
    · have hset : {x : E | (d : EReal) < (c : EReal)} = Set.univ := by ext x; simp [hdc]
      rw [hset, J.apply_univ, add_zero]
      exact EReal.coe_le_coe_iff.mpr (le_of_lt hdc)
    · have hset : {x : E | (d : EReal) < (c : EReal)} = ∅ := by ext x; simp [hdc]
      rw [hset, J.apply_empty, EReal.add_bot]
      exact bot_le
  · have h0 : (c : EReal) + 0 ≤
        ⨆ d : ℝ, (d : EReal) + J {x : E | (d : EReal) < (c : EReal)} := by
      refine ereal_le_of_forall_sub_pos_add_le fun ε hε ↦ ?_
      have hset : {x : E | ((c - ε : ℝ) : EReal) < (c : EReal)} = Set.univ := by
        ext x
        change ((c - ε : ℝ) : EReal) < (c : EReal) ↔ True
        rw [EReal.coe_lt_coe_iff]
        exact iff_true_intro (sub_lt_self c hε)
      calc ((c - ε : ℝ) : EReal) + 0 = ((c - ε : ℝ) : EReal) + J Set.univ := by simp
        _ = ((c - ε : ℝ) : EReal) + J {x : E | ((c - ε : ℝ) : EReal) < (c : EReal)} := by
          rw [hset]
        _ ≤ _ := le_iSup
            (fun d : ℝ ↦ (d : EReal) + J {x : E | (d : EReal) < (c : EReal)}) (c - ε)
    simpa using h0

/-- Monotonicity of the maxitive integral on $LU^\uparrow$ (`main.tex:282`). -/
theorem maxitiveIntegral_mono (J : Concentration E) {f g : E → EReal}
    (hf : IsIncLscOrUsc f) (hg : IsIncLscOrUsc g) (hfg : f ≤ g) :
    maxitiveIntegral J f ≤ maxitiveIntegral J g := by
  rw [maxitiveIntegral_eq_iSup_extendedConcentration_gt J hf,
    maxitiveIntegral_eq_iSup_extendedConcentration_gt J hg]
  refine iSup_le fun c ↦ le_iSup_of_le c ?_
  have hsub : {x : E | (c : EReal) < f x} ⊆ {x : E | (c : EReal) < g x} :=
    fun x hx ↦ lt_of_lt_of_le hx (hfg x)
  exact add_le_add_right (extendedConcentration_mono J hsub) _

private lemma ereal_coe_lt_add_coe_iff (d c : ℝ) (z : EReal) :
    (d : EReal) < z + (c : EReal) ↔ ((d - c : ℝ) : EReal) < z := by
  cases z with
  | bot => simp
  | top =>
    rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot c)]
    exact ⟨fun _ ↦ EReal.coe_lt_top _, fun _ ↦ EReal.coe_lt_top _⟩
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    exact ⟨fun h ↦ sub_lt_iff_lt_add.mpr h, fun h ↦ sub_lt_iff_lt_add.mp h⟩

private lemma ereal_coe_le_add_coe_iff (d c : ℝ) (z : EReal) :
    (d : EReal) ≤ z + (c : EReal) ↔ ((d - c : ℝ) : EReal) ≤ z := by
  cases z with
  | bot =>
    rw [EReal.bot_add]
    exact ⟨fun h ↦ absurd h (not_le.mpr (EReal.bot_lt_coe _)),
      fun h ↦ absurd h (not_le.mpr (EReal.bot_lt_coe _))⟩
  | top => simp
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ sub_le_iff_le_add.mpr h, fun h ↦ sub_le_iff_le_add.mp h⟩

omit [TopologicalSpace E] [Preorder E] in
private lemma ereal_add_coe_ne_top {z : EReal} (hz : z ≠ ⊤) (c : ℝ) :
    z + (c : EReal) ≠ ⊤ := by
  cases z with
  | top => exact absurd rfl hz
  | bot => simp
  | coe r => rw [← EReal.coe_add]; exact EReal.coe_ne_top _

private lemma isIncLsc_add_const {f : E → EReal} (hf : IsIncLsc f) (c : ℝ) :
    IsIncLsc (fun x ↦ f x + (c : EReal)) := by
  rw [isIncLsc_iff] at hf ⊢
  refine ⟨fun _ _ hxy ↦ add_le_add_left (hf.1 hxy) _,
    lowerSemicontinuous_iff_isOpen_preimage.mpr fun y ↦ ?_,
    fun x ↦ ereal_add_coe_ne_top (hf.2.2 x) c⟩
  change IsOpen {x : E | y < f x + (c : EReal)}
  cases y with
  | bot =>
    have hset : {x : E | (⊥ : EReal) < f x + (c : EReal)} = {x : E | (⊥ : EReal) < f x} := by
      ext x; cases f x <;> simp
    rw [hset]
    exact hf.2.1.isOpen_preimage ⊥
  | top =>
    have hset : {x : E | (⊤ : EReal) < f x + (c : EReal)} = ∅ := by ext x; simp
    rw [hset]
    exact isOpen_empty
  | coe d =>
    have hset : {x : E | (d : EReal) < f x + (c : EReal)} =
        {x : E | ((d - c : ℝ) : EReal) < f x} := by
      ext x; exact ereal_coe_lt_add_coe_iff d c (f x)
    rw [hset]
    exact hf.2.1.isOpen_preimage ((d - c : ℝ) : EReal)

private lemma isIncUsc_add_const {f : E → EReal} (hf : IsIncUsc f) (c : ℝ) :
    IsIncUsc (fun x ↦ f x + (c : EReal)) := by
  rw [isIncUsc_iff] at hf ⊢
  refine ⟨fun _ _ hxy ↦ add_le_add_left (hf.1 hxy) _,
    upperSemicontinuous_iff_isClosed_preimage.mpr fun y ↦ ?_,
    fun x ↦ ereal_add_coe_ne_top (hf.2.2 x) c⟩
  change IsClosed {x : E | y ≤ f x + (c : EReal)}
  cases y with
  | bot =>
    have hset : {x : E | (⊥ : EReal) ≤ f x + (c : EReal)} = Set.univ := by ext x; simp
    rw [hset]
    exact isClosed_univ
  | top =>
    have hset : {x : E | (⊤ : EReal) ≤ f x + (c : EReal)} = ∅ := by
      ext x
      have hnt := ereal_add_coe_ne_top (hf.2.2 x) c
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h ↦ hnt (top_le_iff.mp h)
    rw [hset]
    exact isClosed_empty
  | coe d =>
    have hset : {x : E | (d : EReal) ≤ f x + (c : EReal)} =
        {x : E | ((d - c : ℝ) : EReal) ≤ f x} := by
      ext x; exact ereal_coe_le_add_coe_iff d c (f x)
    rw [hset]
    exact hf.2.1.isClosed_preimage ((d - c : ℝ) : EReal)

private lemma isIncLscOrUsc_add_const {f : E → EReal} (hf : IsIncLscOrUsc f) (c : ℝ) :
    IsIncLscOrUsc (fun x ↦ f x + (c : EReal)) := by
  rw [isIncLscOrUsc_iff] at hf
  exact hf.elim (fun hL ↦ (isIncLsc_add_const hL c).isIncLscOrUsc)
    (fun hU ↦ (isIncUsc_add_const hU c).isIncLscOrUsc)

private lemma ereal_coe_add_iSup (c : ℝ) {ι : Type*} (g : ι → EReal) :
    (⨆ i, g i) + (c : EReal) = ⨆ i, (g i + (c : EReal)) := by
  apply le_antisymm
  · set S := ⨆ i, (g i + (c : EReal))
    have hle : ∀ i, g i ≤ S + ((-c : ℝ) : EReal) := fun i ↦ by
      have hi : g i + (c : EReal) ≤ S := le_iSup (fun j ↦ g j + (c : EReal)) i
      calc g i = g i + (c : EReal) + ((-c : ℝ) : EReal) := by
            cases g i with
            | bot => simp
            | top => simp
            | coe r => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
        _ ≤ S + ((-c : ℝ) : EReal) := add_le_add_left hi _
    calc (⨆ i, g i) + (c : EReal)
        ≤ (S + ((-c : ℝ) : EReal)) + (c : EReal) := add_le_add_left (iSup_le hle) _
      _ = S := by
        cases S with
        | bot => simp
        | top => simp
        | coe s => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  · exact iSup_le fun i ↦ add_le_add_left (le_iSup g i) _

/-- Translation equivariance $\phi_J(f + c) = \phi_J(f) + c$ on $LU^\uparrow$ for
$c \in \mathbb{R}$ (`main.tex:282`). -/
theorem maxitiveIntegral_add_const (J : Concentration E) {f : E → EReal}
    (hf : IsIncLscOrUsc f) (c : ℝ) :
    maxitiveIntegral J (fun x ↦ f x + (c : EReal)) = maxitiveIntegral J f + (c : EReal) := by
  rw [maxitiveIntegral_eq_iSup_extendedConcentration_gt J (isIncLscOrUsc_add_const hf c),
    maxitiveIntegral_eq_iSup_extendedConcentration_gt J hf, ereal_coe_add_iSup]
  apply le_antisymm
  · refine iSup_le fun d ↦ le_iSup_of_le (d - c) ?_
    have hset : {x : E | (d : EReal) < f x + (c : EReal)} =
        {x : E | ((d - c : ℝ) : EReal) < f x} := by
      ext x; exact ereal_coe_lt_add_coe_iff d c (f x)
    rw [hset]
    cases extendedConcentration J {x : E | ((d - c : ℝ) : EReal) < f x} with
    | bot => simp
    | top =>
      rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot d),
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot (d - c)),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot c)]
    | coe r =>
      rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  · refine iSup_le fun d ↦ le_iSup_of_le (d + c) ?_
    have hset : {x : E | ((d + c : ℝ) : EReal) < f x + (c : EReal)} =
        {x : E | (d : EReal) < f x} := by
      ext x
      simp only [mem_ofPred_eq, ereal_coe_lt_add_coe_iff, add_sub_cancel_right]
    rw [hset]
    cases extendedConcentration J {x : E | (d : EReal) < f x} with
    | bot => simp
    | top => simp
    | coe r =>
      rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

end MaxitiveIntegralProps

section ConcentrationRecovery

variable {E : Type*} [TopologicalSpace E] [Preorder E]

private lemma isIncLscOrUsc_negInfIndicator {A : Set E} (hA : IsOpenOrClosedUpper A) :
    IsIncLscOrUsc (negInfIndicator A) := by
  rw [isOpenOrClosedUpper_iff] at hA
  exact hA.elim (fun hO ↦ hO.isIncLsc_negInfIndicator.isIncLscOrUsc)
    (fun hC ↦ hC.isIncUsc_negInfIndicator.isIncLscOrUsc)

private lemma isIncLscOrUsc_constNegIndicator {r : ℝ} (hr : r ≤ 0) {A : Set E}
    (hA : IsOpenOrClosedUpper A) : IsIncLscOrUsc (constNegIndicator r A) := by
  rw [isOpenOrClosedUpper_iff] at hA
  exact hA.elim (fun hO ↦ (hO.isIncLsc_constNegIndicator hr).isIncLscOrUsc)
    (fun hC ↦ (hC.isIncUsc_constNegIndicator hr).isIncLscOrUsc)

/-- Proposition 3.3 (first identity): for every
$A \in \mathcal{OC}^\uparrow$, $J_A = \phi_J(-\infty 1_{A^c})$. -/
theorem concentration_eq_maxitiveIntegral_negInfIndicator (J : Concentration E)
    {A : Set E} (hA : IsOpenOrClosedUpper A) :
    J A = maxitiveIntegral J (negInfIndicator A) := by
  rw [maxitiveIntegral_eq_iSup_extendedConcentration_gt J (isIncLscOrUsc_negInfIndicator hA)]
  apply le_antisymm
  · have h0 : (0 : ℝ) + J A ≤
        ⨆ c : ℝ, (c : EReal) +
          extendedConcentration J {x : E | (c : EReal) < negInfIndicator A x} := by
      refine ereal_le_of_forall_sub_pos_add_le fun ε hε ↦ ?_
      have hc : ((-ε : ℝ) : EReal) < 0 := by
        rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
        exact neg_lt_zero.mpr hε
      have hset : {x : E | ((-ε : ℝ) : EReal) < negInfIndicator A x} = A := by
        rw [setOf_lt_negInfIndicator, ite_eq_left_iff.mpr fun h ↦ absurd hc h]
      calc (((0 - ε : ℝ) : EReal) + J A)
          = ((-ε : ℝ) : EReal) + extendedConcentration J A := by
            rw [zero_sub, extendedConcentration_eq_of_mem J hA]
        _ = ((-ε : ℝ) : EReal) +
              extendedConcentration J {x : E | ((-ε : ℝ) : EReal) < negInfIndicator A x} := by
            rw [hset]
        _ ≤ _ := le_iSup
            (fun c : ℝ ↦ (c : EReal) +
              extendedConcentration J {x : E | (c : EReal) < negInfIndicator A x}) (-ε)
    simpa using h0
  · refine iSup_le fun c ↦ ?_
    rw [setOf_lt_negInfIndicator]
    split_ifs with hc
    · rw [extendedConcentration_eq_of_mem J hA]
      calc (c : EReal) + J A ≤ (0 : EReal) + J A := add_le_add_left (le_of_lt hc) _
        _ = J A := zero_add _
    · rw [extendedConcentration_eq_of_mem J isOpenOrClosedUpper_empty, J.apply_empty,
        EReal.add_bot]
      exact bot_le

private lemma maxitiveIntegral_constNegIndicator_eq_sup (J : Concentration E)
    {A : Set E} (hA : IsOpenOrClosedUpper A) {r : ℝ} (hr : r < 0) :
    maxitiveIntegral J (constNegIndicator r A) = (r : EReal) ⊔ J A := by
  rw [maxitiveIntegral_eq_iSup_extendedConcentration_gt J
    (isIncLscOrUsc_constNegIndicator (le_of_lt hr) hA)]
  apply le_antisymm
  · refine iSup_le fun c ↦ ?_
    rw [setOf_lt_constNegIndicator (le_of_lt hr)]
    split_ifs with h1 h2
    · rw [extendedConcentration_eq_of_mem J isOpenOrClosedUpper_univ, J.apply_univ, add_zero]
      exact le_sup_of_le_left (le_of_lt h1)
    · rw [extendedConcentration_eq_of_mem J hA]
      exact le_sup_of_le_right ((add_le_add_left (le_of_lt h2) (J A)).trans (by simp))
    · rw [extendedConcentration_eq_of_mem J isOpenOrClosedUpper_empty, J.apply_empty,
        EReal.add_bot]
      exact bot_le
  · refine sup_le ?_ ?_
    · have hr0 : (r : EReal) + 0 ≤
          ⨆ c : ℝ, (c : EReal) +
            extendedConcentration J {x : E | (c : EReal) < constNegIndicator r A x} := by
        refine ereal_le_of_forall_sub_pos_add_le fun ε hε ↦ ?_
        have hlt : ((r - ε : ℝ) : EReal) < (r : EReal) :=
          EReal.coe_lt_coe_iff.mpr (sub_lt_self r hε)
        have hset : {x : E | ((r - ε : ℝ) : EReal) < constNegIndicator r A x} = Set.univ := by
          rw [setOf_lt_constNegIndicator (le_of_lt hr), ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        calc ((r - ε : ℝ) : EReal) + 0
            = ((r - ε : ℝ) : EReal) +
                extendedConcentration J
                  {x : E | ((r - ε : ℝ) : EReal) < constNegIndicator r A x} := by
              rw [hset, extendedConcentration_eq_of_mem J isOpenOrClosedUpper_univ, J.apply_univ]
          _ ≤ _ := le_iSup
              (fun c : ℝ ↦ (c : EReal) +
                extendedConcentration J {x : E | (c : EReal) < constNegIndicator r A x}) (r - ε)
      simpa using hr0
    · have hJA0 : (0 : ℝ) + J A ≤
          ⨆ c : ℝ, (c : EReal) +
            extendedConcentration J {x : E | (c : EReal) < constNegIndicator r A x} := by
        refine ereal_le_of_forall_sub_pos_add_le fun ε hε ↦ ?_
        set c := max r (-ε)
        have hrc : (r : EReal) ≤ (c : EReal) := EReal.coe_le_coe_iff.mpr (le_max_left _ _)
        have hc0 : (c : EReal) < 0 := by
          rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
          exact max_lt hr (neg_lt_zero.mpr hε)
        have hset : {x : E | (c : EReal) < constNegIndicator r A x} = A := by
          rw [setOf_lt_constNegIndicator (le_of_lt hr),
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hrc),
            ite_eq_left_iff.mpr fun h ↦ absurd hc0 h]
        calc ((0 - ε : ℝ) : EReal) + J A
            ≤ (c : EReal) + extendedConcentration J A := by
              rw [zero_sub, extendedConcentration_eq_of_mem J hA]
              exact add_le_add_left (EReal.coe_le_coe_iff.mpr (le_max_right _ _)) _
          _ = (c : EReal) +
                extendedConcentration J {x : E | (c : EReal) < constNegIndicator r A x} := by
              rw [hset]
          _ ≤ _ := le_iSup
              (fun d : ℝ ↦ (d : EReal) +
                extendedConcentration J {x : E | (d : EReal) < constNegIndicator r A x}) c
      simpa using hJA0

/-- Proposition 3.3 (second identity): for every
$A \in \mathcal{OC}^\uparrow$, $J_A = \inf_{r < 0} \phi_J(r 1_{A^c})$. -/
theorem concentration_eq_iInf_maxitiveIntegral_constNegIndicator (J : Concentration E)
    {A : Set E} (hA : IsOpenOrClosedUpper A) :
    J A = ⨅ (r : ℝ) (_ : r < 0), maxitiveIntegral J (constNegIndicator r A) := by
  apply le_antisymm
  · refine le_iInf fun r ↦ le_iInf fun hr ↦ ?_
    rw [maxitiveIntegral_constNegIndicator_eq_sup J hA hr]
    exact le_sup_right
  · set S := ⨅ (r : ℝ) (_ : r < 0), maxitiveIntegral J (constNegIndicator r A)
    cases hJA : J A with
    | top => exact le_top
    | coe a =>
      set r := min (-1 : ℝ) (a - 1)
      have hr : r < 0 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hra : r ≤ a := le_trans (min_le_right _ _) (by linarith)
      have hS : S ≤ maxitiveIntegral J (constNegIndicator r A) :=
        iInf_le_of_le r (iInf_le _ hr)
      rw [maxitiveIntegral_constNegIndicator_eq_sup J hA hr, hJA] at hS
      exact hS.trans (sup_le (EReal.coe_le_coe_iff.mpr hra) le_rfl)
    | bot =>
      have hle : ∀ r : ℝ, r < 0 → S ≤ (r : EReal) := fun r hr ↦ by
        have hS : S ≤ maxitiveIntegral J (constNegIndicator r A) :=
          iInf_le_of_le r (iInf_le _ hr)
        rwa [maxitiveIntegral_constNegIndicator_eq_sup J hA hr, hJA, sup_bot_eq] at hS
      cases hS : S with
      | bot => exact le_rfl
      | top =>
        have h1 := hle (-1) (by norm_num)
        rw [hS] at h1
        exact absurd h1 (not_le.mpr (EReal.coe_lt_top _))
      | coe s =>
        set r := min (-1 : ℝ) (s - 1)
        have hr : r < 0 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hrs : r < s := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have h1 := hle r hr
        rw [hS] at h1
        exact absurd h1 (not_le.mpr (EReal.coe_lt_coe_iff.mpr hrs))

end ConcentrationRecovery

section MVaradhan

variable {E : Type*} [TopologicalSpace E] [Preorder E]

omit [TopologicalSpace E] [Preorder E] in
private lemma ereal_neg_coe_ennreal_nonpos (a : ℝ≥0∞) :
    -((a : ℝ≥0∞) : EReal) ≤ 0 := by
  cases a with
  | top => simp
  | coe r =>
    rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_neg, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    exact neg_nonpos.mpr r.coe_nonneg

omit [TopologicalSpace E] [Preorder E] in
private lemma neg_coe_iInf_ennreal_eq_iSup (A : Set E) (I : E → ℝ≥0∞) :
    -((⨅ x ∈ A, I x : ℝ≥0∞) : EReal) = ⨆ x ∈ A, -((I x : ℝ≥0∞) : EReal) := by
  apply le_antisymm
  · set S := ⨆ x ∈ A, -((I x : ℝ≥0∞) : EReal)
    have hS0 : S ≤ 0 := iSup_le fun x ↦ iSup_le fun _ ↦ ereal_neg_coe_ennreal_nonpos (I x)
    have h0S : 0 ≤ -S := EReal.neg_nonneg.mpr hS0
    have hle : (-S).toENNReal ≤ ⨅ x ∈ A, I x := by
      refine le_iInf fun x ↦ le_iInf fun hx ↦ ?_
      have hxS : -((I x : ℝ≥0∞) : EReal) ≤ S :=
        le_iSup_of_le x (le_iSup (fun _ : x ∈ A ↦ -((I x : ℝ≥0∞) : EReal)) hx)
      have hxS' : -S ≤ ((I x : ℝ≥0∞) : EReal) := EReal.neg_le_of_neg_le hxS
      rwa [← EReal.coe_toENNReal h0S, EReal.coe_ennreal_le_coe_ennreal_iff] at hxS'
    have hle' : -S ≤ ((⨅ x ∈ A, I x : ℝ≥0∞) : EReal) := by
      rw [← EReal.coe_toENNReal h0S, EReal.coe_ennreal_le_coe_ennreal_iff]
      exact hle
    exact EReal.neg_le_of_neg_le hle'
  · refine iSup_le fun x ↦ iSup_le fun hx ↦ ?_
    exact EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
      (iInf_le_of_le x (iInf_le _ hx)))

omit [TopologicalSpace E] [Preorder E] in
private lemma iSup_negInfIndicator_sub_eq (A : Set E) (I : E → ℝ≥0∞) :
    (⨆ x : E, negInfIndicator A x - ((I x : ℝ≥0∞) : EReal)) =
      -((⨅ x ∈ A, I x : ℝ≥0∞) : EReal) := by
  rw [neg_coe_iInf_ennreal_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun x ↦ ?_
    by_cases hx : x ∈ A
    · rw [negInfIndicator_of_mem hx, zero_sub]
      exact le_iSup_of_le x (le_iSup (fun _ : x ∈ A ↦ -((I x : ℝ≥0∞) : EReal)) hx)
    · rw [negInfIndicator_of_notMem hx, sub_eq_add_neg, EReal.bot_add]
      exact bot_le
  · refine iSup_le fun x ↦ iSup_le fun hx ↦ le_iSup_of_le x ?_
    rw [negInfIndicator_of_mem hx, zero_sub]

private lemma ereal_coe_add_iSup_left (r : ℝ) {ι : Type*} (g : ι → EReal) :
    (r : EReal) + ⨆ i, g i = ⨆ i, ((r : EReal) + g i) := by
  rw [add_comm, ereal_coe_add_iSup]
  exact iSup_congr fun i ↦ add_comm _ _

private lemma ereal_sub_swap_of_ne_top {y a b : EReal} (hy : y ≠ ⊤) (h : y - a ≤ b) :
    y - b ≤ a := by
  cases y with
  | top => exact absurd rfl hy
  | bot => simp
  | coe r =>
    cases a with
    | top => simp
    | bot =>
      rw [sub_eq_add_neg, EReal.neg_bot, EReal.coe_add_top] at h
      have hb : b = ⊤ := top_le_iff.mp h
      rw [hb]
      simp
    | coe u =>
      cases b with
      | top => simp
      | bot =>
        rw [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add] at h
        exact absurd h (not_le.mpr (EReal.bot_lt_coe _))
      | coe v =>
        rw [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
        rw [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith

/-- Theorem 3.4 (first equivalence): the open-upper lower bound
\eqref{eq:LDPL} holds if and only if $\phi_J(f) \ge \sup_{x \in E}\{f(x) - I(x)\}$ for all
$f \in L^\uparrow$. -/
theorem mVaradhan_lower_iff (J : Concentration E) (I : E → ℝ≥0∞) :
    (∀ ⦃O : Set E⦄, IsOpenUpper O → -((⨅ x ∈ O, I x : ℝ≥0∞) : EReal) ≤ J O) ↔
      (∀ ⦃f : E → EReal⦄, IsIncLsc f →
        ⨆ x : E, f x - ((I x : ℝ≥0∞) : EReal) ≤ maxitiveIntegral J f) := by
  constructor
  · intro hLDPL f hf
    have hf_top : ∀ x, f x ≠ ⊤ := (isIncLsc_iff.mp hf).2.2
    refine iSup_le fun x ↦ ?_
    cases hfx : f x with
    | top => exact absurd hfx (hf_top x)
    | bot => simp
    | coe y =>
      have h0 : (y : EReal) + (-((I x : ℝ≥0∞) : EReal)) ≤ maxitiveIntegral J f := by
        refine ereal_le_of_forall_sub_pos_add_le fun ε hε ↦ ?_
        set O := {z : E | ((y - ε : ℝ) : EReal) < f z}
        have hxO : x ∈ O := by
          simp only [O, mem_ofPred_eq, hfx, EReal.coe_lt_coe_iff]
          linarith
        have hO : IsOpenUpper O := hf.isOpenUpper_gt (y - ε)
        calc ((y - ε : ℝ) : EReal) + (-((I x : ℝ≥0∞) : EReal))
            ≤ ((y - ε : ℝ) : EReal) + (⨆ z ∈ O, -((I z : ℝ≥0∞) : EReal)) :=
              add_le_add_right
                (le_iSup_of_le x (le_iSup (fun _ : x ∈ O ↦ -((I x : ℝ≥0∞) : EReal)) hxO)) _
          _ = ((y - ε : ℝ) : EReal) + (-((⨅ z ∈ O, I z : ℝ≥0∞) : EReal)) := by
              rw [neg_coe_iInf_ennreal_eq_iSup]
          _ ≤ ((y - ε : ℝ) : EReal) + J O := add_le_add_right (hLDPL hO) _
          _ ≤ ⨆ r : ℝ, (r : EReal) + J {z : E | (r : EReal) < f z} :=
              le_iSup (fun r : ℝ ↦ (r : EReal) + J {z : E | (r : EReal) < f z}) (y - ε)
          _ = maxitiveIntegral J f := (maxitiveIntegral_of_isIncLsc J hf).symm
      rwa [sub_eq_add_neg]
  · intro hL1 O hO
    rw [concentration_eq_maxitiveIntegral_negInfIndicator J hO.isOpenOrClosedUpper,
      ← iSup_negInfIndicator_sub_eq O I]
    exact hL1 hO.isIncLsc_negInfIndicator

private lemma maxitiveIntegral_le_of_upper_bound (J : Concentration E) (I : E → ℝ≥0∞)
    {P : Set E → Prop} (hbound : ∀ ⦃C : Set E⦄, P C → J C ≤ -((⨅ x ∈ C, I x : ℝ≥0∞) : EReal))
    {f : E → EReal} (hf : IsIncUsc f) (hfP : ∀ c : ℝ, P {x : E | (c : EReal) ≤ f x}) :
    maxitiveIntegral J f ≤ ⨆ x : E, f x - ((I x : ℝ≥0∞) : EReal) := by
  have hphi : maxitiveIntegral J f = ⨆ r : ℝ, (r : EReal) + J {x : E | (r : EReal) ≤ f x} := by
    by_cases hL : IsIncLsc f
    · exact (maxitiveIntegral_eq_of_isIncLsc_and_isIncUsc J hL hf).2
    · exact maxitiveIntegral_of_not_isIncLsc J hL
  rw [hphi]
  refine iSup_le fun r ↦ ?_
  calc (r : EReal) + J {x : E | (r : EReal) ≤ f x}
      ≤ (r : EReal) + (-((⨅ x ∈ {x : E | (r : EReal) ≤ f x}, I x : ℝ≥0∞) : EReal)) :=
        add_le_add_right (hbound (hfP r)) _
    _ = (r : EReal) + (⨆ x ∈ {x : E | (r : EReal) ≤ f x}, -((I x : ℝ≥0∞) : EReal)) := by
        rw [neg_coe_iInf_ennreal_eq_iSup]
    _ = ⨆ x ∈ {x : E | (r : EReal) ≤ f x}, ((r : EReal) + (-((I x : ℝ≥0∞) : EReal))) := by
        rw [ereal_coe_add_iSup_left]
        refine iSup_congr fun x ↦ ?_
        by_cases hx : (r : EReal) ≤ f x
        · have hx' : x ∈ {x : E | (r : EReal) ≤ f x} := hx
          simp [hx']
        · have hempty : (⨆ (_ : x ∈ {x : E | (r : EReal) ≤ f x}), -((I x : ℝ≥0∞) : EReal)) = ⊥ :=
            iSup_eq_bot.mpr fun h ↦ absurd h hx
          have hempty2 :
              (⨆ (_ : x ∈ {x : E | (r : EReal) ≤ f x}),
                (r : EReal) + -((I x : ℝ≥0∞) : EReal)) = ⊥ :=
            iSup_eq_bot.mpr fun h ↦ absurd h hx
          rw [hempty, hempty2, EReal.add_bot]
    _ ≤ ⨆ x : E, f x - ((I x : ℝ≥0∞) : EReal) := by
        refine iSup_le fun x ↦ iSup_le fun hx ↦ le_iSup_of_le x ?_
        rw [sub_eq_add_neg]
        exact add_le_add_left hx _

/-- Theorem 3.4 (second equivalence): the closed-upper upper bound
\eqref{eq:LDPU} holds if and only if $\phi_J(f) \le \sup_{x \in E}\{f(x) - I(x)\}$ for all
$f \in U^\uparrow$. -/
theorem mVaradhan_upper_iff (J : Concentration E) (I : E → ℝ≥0∞) :
    (∀ ⦃C : Set E⦄, IsClosedUpper C → J C ≤ -((⨅ x ∈ C, I x : ℝ≥0∞) : EReal)) ↔
      (∀ ⦃f : E → EReal⦄, IsIncUsc f →
        maxitiveIntegral J f ≤ ⨆ x : E, f x - ((I x : ℝ≥0∞) : EReal)) := by
  refine ⟨fun hLDPU f hf ↦ maxitiveIntegral_le_of_upper_bound J I hLDPU hf hf.isClosedUpper_ge,
    fun hU1 C hC ↦ ?_⟩
  rw [concentration_eq_maxitiveIntegral_negInfIndicator J hC.isOpenOrClosedUpper,
    ← iSup_negInfIndicator_sub_eq C I]
  exact hU1 hC.isIncUsc_negInfIndicator

/-- Theorem 3.4 (third equivalence): the compactly generated upper
bound \eqref{eq:LDPUc} holds if and only if $\phi_J(f) \le \sup_{x \in E}\{f(x) - I(x)\}$ for all
$f \in U_c^\uparrow$. -/
theorem mVaradhan_upper_compactGen_iff (J : Concentration E) (I : E → ℝ≥0∞) :
    (∀ ⦃C : Set E⦄, IsCompactGenClosedUpper C → J C ≤ -((⨅ x ∈ C, I x : ℝ≥0∞) : EReal)) ↔
      (∀ ⦃f : E → EReal⦄, IsIncUscCompactGen f →
        maxitiveIntegral J f ≤ ⨆ x : E, f x - ((I x : ℝ≥0∞) : EReal)) := by
  refine ⟨fun hLDPUc f hf ↦ ?_, fun hU1c C hC ↦ ?_⟩
  · rw [isIncUscCompactGen_iff] at hf
    exact maxitiveIntegral_le_of_upper_bound J I hLDPUc hf.1 hf.2
  · rw [concentration_eq_maxitiveIntegral_negInfIndicator J hC.isOpenOrClosedUpper,
      ← iSup_negInfIndicator_sub_eq C I]
    exact hU1c hC.isIncUscCompactGen_negInfIndicator

end MVaradhan

section MinimalRate

variable {E : Type*} [TopologicalSpace E] [Preorder E]

private lemma minimalRate_coe_eq_iSup (J : Concentration E) (x : E) :
    ((minimalRate J x : ℝ≥0∞) : EReal) =
      ⨆ (f : E → EReal) (_ : IsIncLsc f), f x - maxitiveIntegral J f := by
  rw [minimalRate_def, EReal.coe_toENNReal]
  have h0 : (0 : EReal) = ((0 : EReal) - maxitiveIntegral J (fun _ : E ↦ ((0 : ℝ) : EReal))) := by
    rw [maxitiveIntegral_const J 0, EReal.coe_zero, sub_zero]
  rw [h0]
  exact le_iSup_of_le (fun _ : E ↦ ((0 : ℝ) : EReal))
    (le_iSup (fun _ : IsIncLsc (fun _ : E ↦ ((0 : ℝ) : EReal)) ↦
      (0 : EReal) - maxitiveIntegral J (fun _ : E ↦ ((0 : ℝ) : EReal))) (isIncLsc_const 0))

/-- For every $f \in L^\uparrow$ and $x \in E$, $f(x) - \phi_J(f) \le I_{\min}(x)$. -/
theorem le_minimalRate_of_isIncLsc (J : Concentration E) {f : E → EReal}
    (hf : IsIncLsc f) (x : E) :
    f x - maxitiveIntegral J f ≤ ((minimalRate J x : ℝ≥0∞) : EReal) := by
  rw [minimalRate_coe_eq_iSup]
  exact le_iSup_of_le f (le_iSup (fun _ : IsIncLsc f ↦ f x - maxitiveIntegral J f) hf)

/-- The minimal rate function satisfies \eqref{eq:L1} (`main.tex:379`). -/
theorem minimalRate_satisfies_L1 (J : Concentration E) {f : E → EReal} (hf : IsIncLsc f) :
    (⨆ x : E, f x - ((minimalRate J x : ℝ≥0∞) : EReal)) ≤ maxitiveIntegral J f :=
  iSup_le fun x ↦
    ereal_sub_swap_of_ne_top ((isIncLsc_iff.mp hf).2.2 x) (le_minimalRate_of_isIncLsc J hf x)

/-- The minimal rate function satisfies \eqref{eq:LDPL} (`main.tex:379`). -/
theorem minimalRate_satisfies_LDPL (J : Concentration E) {O : Set E} (hO : IsOpenUpper O) :
    -((⨅ x ∈ O, minimalRate J x : ℝ≥0∞) : EReal) ≤ J O :=
  (mVaradhan_lower_iff J (minimalRate J)).mpr (fun _ hf ↦ minimalRate_satisfies_L1 J hf) hO

/-- Minimality of $I_{\min}$ among rate functions satisfying \eqref{eq:L1} (`main.tex:380`). -/
theorem minimalRate_le_of_L1 (J : Concentration E) {I : E → ℝ≥0∞}
    (hI : ∀ ⦃f : E → EReal⦄, IsIncLsc f →
      ⨆ x : E, f x - ((I x : ℝ≥0∞) : EReal) ≤ maxitiveIntegral J f) (x : E) :
    minimalRate J x ≤ I x := by
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, minimalRate_coe_eq_iSup]
  refine iSup_le fun f ↦ iSup_le fun hf ↦ ?_
  exact ereal_sub_swap_of_ne_top ((isIncLsc_iff.mp hf).2.2 x) ((le_iSup _ x).trans (hI hf))

/-- Minimality of $I_{\min}$ among rate functions satisfying \eqref{eq:LDPL} (`main.tex:380`). -/
theorem minimalRate_le_of_LDPL (J : Concentration E) {I : E → ℝ≥0∞}
    (hI : ∀ ⦃O : Set E⦄, IsOpenUpper O → -((⨅ x ∈ O, I x : ℝ≥0∞) : EReal) ≤ J O) (x : E) :
    minimalRate J x ≤ I x :=
  minimalRate_le_of_L1 J ((mVaradhan_lower_iff J I).mp hI) x

/-- The minimal rate function $I_{\min}$ is increasing (`main.tex:380`). -/
theorem minimalRate_monotone (J : Concentration E) : Monotone (minimalRate J) := by
  intro x y hxy
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, minimalRate_coe_eq_iSup, minimalRate_coe_eq_iSup]
  refine iSup_le fun f ↦ iSup_le fun hf ↦ le_iSup_of_le f (le_iSup_of_le hf ?_)
  exact add_le_add_left ((isIncLsc_iff.mp hf).1 hxy) _

private lemma lowerSemicontinuous_sub_const_of_isIncLsc {f : E → EReal}
    (hf : IsIncLsc f) (a : EReal) :
    LowerSemicontinuous (fun x ↦ f x - a) := by
  have hf' := isIncLsc_iff.mp hf
  cases a with
  | top =>
    have hconst : (fun x : E ↦ f x - (⊤ : EReal)) = fun _ ↦ ⊥ := by
      ext x
      cases hfx : f x with
      | top => exact absurd hfx (hf'.2.2 x)
      | bot => simp
      | coe _ => simp
    rw [hconst]
    exact lowerSemicontinuous_const
  | bot =>
    refine lowerSemicontinuous_iff_isOpen_preimage.mpr fun y ↦ ?_
    change IsOpen {x : E | y < f x - (⊥ : EReal)}
    have hset : {x : E | y < f x - (⊥ : EReal)} =
        if y < ⊤ then {x : E | (⊥ : EReal) < f x} else ∅ := by
      ext x
      cases hfx : f x with
      | top => exact absurd hfx (hf'.2.2 x)
      | bot => simp [hfx]
      | coe r =>
        have hsub : (r : EReal) - (⊥ : EReal) = ⊤ := by
          rw [sub_eq_add_neg, EReal.neg_bot, EReal.coe_add_top]
        simp only [mem_ofPred_eq, hfx]
        rw [hsub]
        split_ifs with hy
        · simp [hy, hfx, EReal.bot_lt_coe]
        · have hy' : y = ⊤ := top_le_iff.mp (not_lt.mp hy)
          simp [hy']
    rw [hset]
    split_ifs
    · exact hf'.2.1.isOpen_preimage ⊥
    · exact isOpen_empty
  | coe c =>
    have heq : (fun x : E ↦ f x - (c : EReal)) = fun x ↦ f x + ((-c : ℝ) : EReal) := by
      ext x; rw [sub_eq_add_neg, EReal.coe_neg]
    rw [heq]
    exact (isIncLsc_iff.mp (isIncLsc_add_const hf (-c))).2.1

/-- The minimal rate function $I_{\min}$ is lower semicontinuous (`main.tex:380`). -/
theorem minimalRate_lowerSemicontinuous (J : Concentration E) :
    LowerSemicontinuous (minimalRate J) := by
  have hlsc : LowerSemicontinuous (fun x : E ↦ ((minimalRate J x : ℝ≥0∞) : EReal)) := by
    let g : {f : E → EReal // IsIncLsc f} → E → EReal :=
      fun p x ↦ p.1 x - maxitiveIntegral J p.1
    have hg : ∀ p : {f : E → EReal // IsIncLsc f}, LowerSemicontinuous (g p) := fun p ↦
      lowerSemicontinuous_sub_const_of_isIncLsc p.2 (maxitiveIntegral J p.1)
    have heq : (fun x : E ↦ ((minimalRate J x : ℝ≥0∞) : EReal)) = fun x ↦ ⨆ p, g p x := by
      ext x
      rw [minimalRate_coe_eq_iSup]
      refine le_antisymm
        (iSup_le fun f ↦ iSup_le fun hf ↦ le_iSup (fun p ↦ g p x) ⟨f, hf⟩)
        (iSup_le fun p ↦ le_iSup_of_le p.1
          (le_iSup (fun _ : IsIncLsc p.1 ↦ p.1 x - maxitiveIntegral J p.1) p.2))
    rw [heq]
    exact lowerSemicontinuous_iSup hg
  refine lowerSemicontinuous_iff_isOpen_preimage.mpr fun c ↦ ?_
  change IsOpen {x : E | c < minimalRate J x}
  have hset : {x : E | c < minimalRate J x} =
      {x : E | ((c : ℝ≥0∞) : EReal) < ((minimalRate J x : ℝ≥0∞) : EReal)} := by
    ext x; simp [EReal.coe_ennreal_lt_coe_ennreal_iff]
  rw [hset]
  exact hlsc.isOpen_preimage (c : EReal)

omit [TopologicalSpace E] [Preorder E] in
private lemma ereal_coe_sub_le_neg_of_add_le {y : ℝ} {a b : EReal}
    (h : (y : EReal) + a ≤ b) : (y : EReal) - b ≤ -a := by
  cases a with
  | bot => simp
  | top =>
    rw [EReal.coe_add_top] at h
    have hb : b = ⊤ := top_le_iff.mp h
    rw [hb]
    simp
  | coe u =>
    have h' : (y : EReal) - (-u : EReal) ≤ b := by
      rw [sub_eq_add_neg, neg_neg]
      exact h
    rw [← EReal.coe_neg]
    exact ereal_sub_swap_of_ne_top (EReal.coe_ne_top y) (by rwa [EReal.coe_neg])

/-- Lemma 3.5: under Assumption 3.1, for every $x \in E$,
$-I_{\min}(x) = \inf_{U \in \mathcal{U}_x} J_{{\uparrow}U}$. -/
theorem neg_minimalRate_eq_iInf_nhds (J : Concentration E) {U : Set (Set E)}
    (hU : HasBasisUpperLower U) (x : E) :
    -((minimalRate J x : ℝ≥0∞) : EReal) = ⨅ (V ∈ U) (_ : x ∈ V), J (upperClosure V : Set E) := by
  apply le_antisymm
  · refine le_iInf fun V ↦ le_iInf fun hV ↦ le_iInf fun hxV ↦ ?_
    have hupV : IsOpenUpper (upperClosure V : Set E) :=
      hU.isOpenUpper_upperClosure (hU.isBasis.isOpen hV)
    have hle := le_minimalRate_of_isIncLsc J hupV.isIncLsc_negInfIndicator x
    rw [negInfIndicator_of_mem (subset_upperClosure hxV),
      ← concentration_eq_maxitiveIntegral_negInfIndicator J hupV.isOpenOrClosedUpper,
      zero_sub] at hle
    calc -((minimalRate J x : ℝ≥0∞) : EReal)
        ≤ -(-J (upperClosure V : Set E)) := EReal.neg_le_neg_iff.mpr hle
      _ = J (upperClosure V : Set E) := neg_neg _
  · set S := ⨅ (V ∈ U) (_ : x ∈ V), J (upperClosure V : Set E)
    suffices h : ((minimalRate J x : ℝ≥0∞) : EReal) ≤ -S from EReal.le_neg_of_le_neg h
    rw [minimalRate_coe_eq_iSup]
    refine iSup_le fun f ↦ iSup_le fun hf ↦ ?_
    have hf' := isIncLsc_iff.mp hf
    cases hfx : f x with
    | top => exact absurd hfx (hf'.2.2 x)
    | bot => simp
    | coe y =>
      have hS : (y : EReal) + S ≤ maxitiveIntegral J f := by
        refine ereal_le_of_forall_sub_pos_add_le fun ε hε ↦ ?_
        have hopen : IsOpen {z : E | ((y - ε : ℝ) : EReal) < f z} :=
          hf'.2.1.isOpen_preimage ((y - ε : ℝ) : EReal)
        have hxmem : x ∈ {z : E | ((y - ε : ℝ) : EReal) < f z} := by
          simp only [mem_ofPred_eq, hfx, EReal.coe_lt_coe_iff]
          linarith
        rcases hU.isBasis.mem_nhds_iff.mp (hopen.mem_nhds hxmem) with ⟨V, hV, hxV, hVW⟩
        have hupV : IsOpenUpper (upperClosure V : Set E) :=
          hU.isOpenUpper_upperClosure (hU.isBasis.isOpen hV)
        set g : E → EReal := fun z ↦
          negInfIndicator (upperClosure V : Set E) z + ((y - ε : ℝ) : EReal)
        have hg : IsIncLsc g := isIncLsc_add_const hupV.isIncLsc_negInfIndicator (y - ε)
        have hgf : g ≤ f := fun z ↦ by
          by_cases hz : z ∈ (upperClosure V : Set E)
          · rcases mem_upperClosure.mp hz with ⟨v, hvV, hvz⟩
            simp only [g, negInfIndicator_of_mem hz, zero_add]
            exact le_of_lt (lt_of_lt_of_le (hVW hvV) (hf'.1 hvz))
          · simp [g, negInfIndicator_of_notMem hz]
        have hJ : J (upperClosure V : Set E) + ((y - ε : ℝ) : EReal) ≤ maxitiveIntegral J f := by
          rw [concentration_eq_maxitiveIntegral_negInfIndicator J hupV.isOpenOrClosedUpper,
            ← maxitiveIntegral_add_const J hupV.isIncLsc_negInfIndicator.isIncLscOrUsc (y - ε)]
          exact maxitiveIntegral_mono J hg.isIncLscOrUsc hf.isIncLscOrUsc hgf
        calc ((y - ε : ℝ) : EReal) + S
            = S + ((y - ε : ℝ) : EReal) := add_comm _ _
          _ ≤ J (upperClosure V : Set E) + ((y - ε : ℝ) : EReal) :=
              add_le_add_left (iInf_le_of_le V (iInf_le_of_le hV (iInf_le _ hxV))) _
          _ ≤ maxitiveIntegral J f := hJ
      exact ereal_coe_sub_le_neg_of_add_le hS

end MinimalRate

section WeakMaxitivity

variable {E : Type*} [TopologicalSpace E] [Preorder E]

/-- Proposition 3.7 (set-function part, `main.tex:435`): if $J$ satisfies \eqref{eq:LDPL} and
\eqref{eq:LDPU} for some rate function $I$, then $J$ is weakly maxitive. -/
theorem SatisfiesMLDP.isWeaklyMaxitive {J : Concentration E} {I : E → ℝ≥0∞}
    (hMLDP : SatisfiesMLDP J I) : IsWeaklyMaxitive J := by
  rw [satisfiesMLDP_iff] at hMLDP
  rw [isWeaklyMaxitive_iff]
  intro n A B hA hB hAB
  calc J A
      ≤ -((⨅ x ∈ A, I x : ℝ≥0∞) : EReal) := hMLDP.2 hA
    _ = ⨆ x ∈ A, -((I x : ℝ≥0∞) : EReal) := neg_coe_iInf_ennreal_eq_iSup A I
    _ ≤ ⨆ i : Fin n, ⨆ x ∈ B i, -((I x : ℝ≥0∞) : EReal) := by
        refine iSup_le fun x ↦ iSup_le fun hxA ↦ ?_
        rcases mem_iUnion.mp (hAB hxA) with ⟨i, hxBi⟩
        exact le_iSup_of_le i
          (le_iSup_of_le x (le_iSup (fun _ : x ∈ B i ↦ -((I x : ℝ≥0∞) : EReal)) hxBi))
    _ = ⨆ i : Fin n, -((⨅ x ∈ B i, I x : ℝ≥0∞) : EReal) :=
        iSup_congr fun i ↦ (neg_coe_iInf_ennreal_eq_iSup (B i) I).symm
    _ ≤ ⨆ i : Fin n, J (B i) := iSup_mono fun i ↦ hMLDP.1 (hB i)

/-- Proposition 3.7 (functional part, `main.tex:435`): if $J$ satisfies \eqref{eq:LDPL} and
\eqref{eq:LDPU} for some rate function $I$, then $\phi_J$ is weakly maxitive. -/
theorem SatisfiesMLDP.isWeaklyMaxitiveFunctional {J : Concentration E} {I : E → ℝ≥0∞}
    (hMLDP : SatisfiesMLDP J I) : IsWeaklyMaxitiveFunctional (maxitiveIntegral J) := by
  rw [satisfiesMLDP_iff] at hMLDP
  rw [isWeaklyMaxitiveFunctional_iff]
  intro n f g hf hg hfg
  calc maxitiveIntegral J f
      ≤ ⨆ x : E, f x - ((I x : ℝ≥0∞) : EReal) :=
        (mVaradhan_upper_iff J I).mp hMLDP.2 hf
    _ ≤ ⨆ x : E, ⨆ i : Fin n, (g i x - ((I x : ℝ≥0∞) : EReal)) := by
        refine iSup_mono fun x ↦ ?_
        have hle : (⨆ i : Fin n, g i x) - ((I x : ℝ≥0∞) : EReal) ≤
            ⨆ i : Fin n, (g i x - ((I x : ℝ≥0∞) : EReal)) := by
          cases n with
          | zero => simp
          | succ m =>
            rcases Finset.exists_max_image Finset.univ (fun i : Fin (m + 1) ↦ g i x)
              Finset.univ_nonempty with ⟨i₀, _, hi₀⟩
            have hsup : (⨆ i : Fin (m + 1), g i x) ≤ g i₀ x :=
              iSup_le fun i ↦ hi₀ i (Finset.mem_univ i)
            exact (add_le_add_left hsup _).trans
              (le_iSup (fun i : Fin (m + 1) ↦ g i x - ((I x : ℝ≥0∞) : EReal)) i₀)
        exact (add_le_add_left (hfg x) _).trans hle
    _ = ⨆ i : Fin n, ⨆ x : E, (g i x - ((I x : ℝ≥0∞) : EReal)) := iSup_comm
    _ ≤ ⨆ i : Fin n, maxitiveIntegral J (g i) :=
        iSup_mono fun i ↦ (mVaradhan_lower_iff J I).mp hMLDP.1 (hg i)

/-- Proposition 3.7 (`main.tex:435`): if $J$ satisfies \eqref{eq:LDPL} and \eqref{eq:LDPU} for
some rate function $I$, then $J$ and $\phi_J$ are weakly maxitive. -/
theorem isWeaklyMaxitive_of_mldp {J : Concentration E} {I : E → ℝ≥0∞}
    (hMLDP : SatisfiesMLDP J I) :
    IsWeaklyMaxitive J ∧ IsWeaklyMaxitiveFunctional (maxitiveIntegral J) :=
  ⟨hMLDP.isWeaklyMaxitive, hMLDP.isWeaklyMaxitiveFunctional⟩

omit [TopologicalSpace E] in
private lemma iInf_upperClosure_eq_of_monotone {I : E → ℝ≥0∞} (hI : Monotone I) (K : Set E) :
    (⨅ x ∈ (upperClosure K : Set E), I x) = ⨅ x ∈ K, I x := by
  apply le_antisymm
  · refine le_iInf fun x ↦ le_iInf fun hxK ↦ ?_
    exact iInf_le_of_le x (iInf_le _ (subset_upperClosure hxK))
  · refine le_iInf fun y ↦ le_iInf fun hy ↦ ?_
    rcases mem_upperClosure.mp hy with ⟨x, hxK, hxy⟩
    exact (iInf_le_of_le x (iInf_le _ hxK)).trans (hI hxy)

private lemma lt_coe_ennreal_of_sub_inf_inv (a : ℝ≥0∞) {ε : ℝ} (hε : 0 < ε) :
    (((a : EReal) - (ε : EReal)) ⊓ ((ε⁻¹ : ℝ) : EReal)) < (a : EReal) := by
  cases a with
  | top =>
    rw [EReal.coe_ennreal_top]
    exact lt_of_le_of_lt inf_le_right (EReal.coe_lt_top _)
  | coe r =>
    rw [EReal.coe_nnreal_eq_coe_real]
    refine lt_of_le_of_lt inf_le_left ?_
    rw [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith

private lemma le_of_forall_sub_inf_inv_le {a : ℝ≥0∞} {z : EReal}
    (h : ∀ ε : ℝ, 0 < ε → (((a : EReal) - (ε : EReal)) ⊓ ((ε⁻¹ : ℝ) : EReal)) ≤ z) :
    (a : EReal) ≤ z := by
  cases a with
  | top =>
    rw [EReal.coe_ennreal_top]
    cases hz : z with
    | top => exact le_rfl
    | bot =>
      have h1 := h 1 zero_lt_one
      rw [EReal.coe_ennreal_top, hz, EReal.top_sub_coe, top_inf_eq] at h1
      exact absurd h1 (not_le.mpr (EReal.bot_lt_coe _))
    | coe s =>
      set ε := (max (|s| + 1) 1)⁻¹
      have hε : 0 < ε := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      have h1 := h ε hε
      rw [EReal.coe_ennreal_top, hz, EReal.top_sub_coe, top_inf_eq, EReal.coe_le_coe_iff] at h1
      have hinv : ε⁻¹ = max (|s| + 1) 1 := inv_inv _
      have hs : s ≤ |s| := le_abs_self s
      have hm : |s| + 1 ≤ max (|s| + 1) 1 := le_max_left _ _
      linarith
  | coe r =>
    rw [EReal.coe_nnreal_eq_coe_real]
    set x : ℝ := (r : ℝ)
    have h0 : (x : EReal) + 0 ≤ z := by
      refine ereal_le_of_forall_sub_pos_add_le fun ε hε ↦ ?_
      set δ := min ε ((|x| + 1)⁻¹)
      have hδ : 0 < δ := lt_min hε (inv_pos.mpr (by positivity))
      have hδ1 : x - δ ≤ δ⁻¹ := by
        have h1 : |x| + 1 ≤ δ⁻¹ :=
          (le_inv_comm₀ hδ (by positivity)).mp (min_le_right _ _)
        have h2 : x ≤ |x| := le_abs_self x
        linarith
      have hle : (((x : EReal) - (δ : EReal)) ⊓ ((δ⁻¹ : ℝ) : EReal)) =
          ((x - δ : ℝ) : EReal) := by
        rw [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add, ← sub_eq_add_neg, min_eq_left]
        exact EReal.coe_le_coe_iff.mpr hδ1
      have h2 := h δ hδ
      rw [EReal.coe_nnreal_eq_coe_real, hle] at h2
      calc ((x - ε : ℝ) : EReal) + 0
          ≤ ((x - δ : ℝ) : EReal) := by
            rw [add_zero, EReal.coe_le_coe_iff]
            linarith [min_le_left ε ((|x| + 1)⁻¹)]
        _ ≤ z := h2
    simpa using h0

/-- Proposition 3.8: under Assumption 3.1, if $J$ is weakly maxitive,
then $J$ satisfies the upper bound \eqref{eq:LDPUc} for the minimal rate function $I_{\min}$. -/
theorem IsWeaklyMaxitive.satisfies_upper_compactGen {J : Concentration E}
    (hJ : IsWeaklyMaxitive J) {U : Set (Set E)} (hU : HasBasisUpperLower U)
    {C : Set E} (hC : IsCompactGenClosedUpper C) :
    J C ≤ -((⨅ x ∈ C, minimalRate J x : ℝ≥0∞) : EReal) := by
  rw [isCompactGenClosedUpper_iff] at hC
  rcases hC with ⟨hC_closed, K, hK, hCK⟩
  rw [hCK, iInf_upperClosure_eq_of_monotone (minimalRate_monotone J) K, ← hCK]
  refine EReal.le_neg_of_le_neg (le_of_forall_sub_inf_inv_le fun ε hε ↦ ?_)
  have hex : ∀ x : K, ∃ Vx ∈ U, (x : E) ∈ Vx ∧
      ((((⨅ z ∈ K, minimalRate J z : ℝ≥0∞) : EReal) - (ε : EReal)) ⊓ ((ε⁻¹ : ℝ) : EReal)) ≤
        -J (upperClosure Vx : Set E) := by
    rintro ⟨x, hxK⟩
    have hlt := lt_coe_ennreal_of_sub_inf_inv (minimalRate J x) hε
    rw [← EReal.neg_lt_neg_iff, neg_minimalRate_eq_iInf_nhds J hU x] at hlt
    rcases iInf_lt_iff.mp hlt with ⟨Vx, hVx⟩
    rcases iInf_lt_iff.mp hVx with ⟨hVxU, hVx'⟩
    rcases iInf_lt_iff.mp hVx' with ⟨hxVx, hJlt⟩
    refine ⟨Vx, hVxU, hxVx, ?_⟩
    have hinf : (((⨅ z ∈ K, minimalRate J z : ℝ≥0∞) : EReal) - (ε : EReal)) ⊓
        ((ε⁻¹ : ℝ) : EReal) ≤
        (((minimalRate J x : ℝ≥0∞) : EReal) - (ε : EReal)) ⊓ ((ε⁻¹ : ℝ) : EReal) := by
      refine inf_le_inf_right _ (add_le_add_left ?_ _)
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf_le_of_le x (iInf_le _ hxK))
    exact hinf.trans (EReal.le_neg_of_le_neg (le_of_lt hJlt))
  choose V hVU hxV hJV using hex
  classical
  let W : E → Set E := fun x ↦ if hx : x ∈ K then V ⟨x, hx⟩ else ∅
  have hW_open : ∀ x ∈ K, IsOpen (W x) := fun x hx ↦ by
    have hWeq : W x = V ⟨x, hx⟩ := by
      simp only [W]
      split_ifs
      rfl
    rw [hWeq]
    exact hU.isBasis.isOpen (hVU ⟨x, hx⟩)
  have hcover : K ⊆ ⋃ x ∈ K, W x := fun x hx ↦ by
    refine mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    have hWeq : W x = V ⟨x, hx⟩ := by
      simp only [W]
      split_ifs
      rfl
    rw [hWeq]
    exact hxV ⟨x, hx⟩
  rcases hK.elim_finite_subcover_image hW_open hcover with ⟨s, hsK, hs_fin, hscover⟩
  let fset : Finset E := hs_fin.toFinset
  have hfsK : ∀ z ∈ fset, z ∈ K := fun z hz ↦ hsK (hs_fin.mem_toFinset.mp hz)
  let e : Fin fset.card ≃ fset := fset.equivFin.symm
  let B : Fin fset.card → Set E := fun i ↦
    (upperClosure (V ⟨(e i).1, hfsK (e i).1 (e i).2⟩) : Set E)
  have hB : ∀ i, IsOpenUpper (B i) := fun i ↦
    hU.isOpenUpper_upperClosure (hU.isBasis.isOpen (hVU ⟨(e i).1, hfsK (e i).1 (e i).2⟩))
  have hCB : C ⊆ ⋃ i, B i := by
    rw [hCK]
    intro y hy
    rcases mem_upperClosure.mp hy with ⟨x, hxK, hxy⟩
    rcases mem_iUnion₂.mp (hscover hxK) with ⟨z, hzs, hxz⟩
    have hz_fset : z ∈ fset := hs_fin.mem_toFinset.mpr hzs
    have hzK : z ∈ K := hfsK z hz_fset
    have hWeq : W z = V ⟨z, hzK⟩ := by
      simp only [W]
      split_ifs
      rfl
    rw [hWeq] at hxz
    refine mem_iUnion.mpr ⟨e.symm ⟨z, hz_fset⟩, ?_⟩
    have hze : (e (e.symm ⟨z, hz_fset⟩)).1 = z := by simp
    have hBeq : B (e.symm ⟨z, hz_fset⟩) = (upperClosure (V ⟨z, hzK⟩) : Set E) := by
      simp only [B, hze]
    rw [hBeq]
    exact mem_upperClosure.mpr ⟨x, hxz, hxy⟩
  have hJC : J C ≤ ⨆ i, J (B i) := (isWeaklyMaxitive_iff.mp hJ) fset.card C B hC_closed hB hCB
  have hmin : (⨅ i, -J (B i)) ≤ -J C := by
    refine EReal.le_neg_of_le_neg (hJC.trans (iSup_le fun i ↦ ?_))
    exact EReal.le_neg_of_le_neg (iInf_le (fun j ↦ -J (B j)) i)
  refine (le_iInf fun i ↦ ?_).trans hmin
  exact hJV ⟨(e i).1, hfsK (e i).1 (e i).2⟩

private lemma le_of_forall_add_sup_neg_inv {z a : EReal}
    (h : ∀ ε : ℝ, 0 < ε → z ≤ (a + (ε : EReal)) ⊔ ((-(ε⁻¹) : ℝ) : EReal)) :
    z ≤ a := by
  cases a with
  | top => exact le_top
  | bot =>
    cases hz : z with
    | bot => exact le_rfl
    | top =>
      have h1 := h 1 zero_lt_one
      rw [hz, EReal.bot_add, bot_sup_eq] at h1
      exact absurd h1 (not_le.mpr (EReal.coe_lt_top _))
    | coe s =>
      set ε := (max (|s| + 1) 1)⁻¹
      have hε : 0 < ε := inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      have h1 := h ε hε
      rw [hz, EReal.bot_add, bot_sup_eq, EReal.coe_le_coe_iff] at h1
      have hinv : ε⁻¹ = max (|s| + 1) 1 := inv_inv _
      have hs : -|s| ≤ s := neg_abs_le s
      have hm : |s| + 1 ≤ max (|s| + 1) 1 := le_max_left _ _
      linarith
  | coe r =>
    cases hz : z with
    | bot => exact bot_le
    | top =>
      set δ := (|r| + 1)⁻¹
      have hδ : 0 < δ := inv_pos.mpr (by positivity)
      have h1 := h δ hδ
      rw [hz, ← EReal.coe_add, top_le_iff] at h1
      exact absurd h1 (ne_of_lt (max_lt (EReal.coe_lt_top _) (EReal.coe_lt_top _)))
    | coe s =>
      rw [EReal.coe_le_coe_iff]
      by_contra hlt
      push Not at hlt
      set δ := min ((s - r) / 2) ((|r| + 1)⁻¹)
      have hδ : 0 < δ := lt_min (by linarith) (inv_pos.mpr (by positivity))
      have hδ1 : -(δ⁻¹) ≤ r + δ := by
        have h1 : |r| + 1 ≤ δ⁻¹ :=
          (le_inv_comm₀ hδ (by positivity)).mp (min_le_right _ _)
        have h2 : -|r| ≤ r := neg_abs_le r
        linarith
      have hsup : ((r : EReal) + (δ : EReal)) ⊔ ((-(δ⁻¹) : ℝ) : EReal) =
          ((r + δ : ℝ) : EReal) := by
        rw [← EReal.coe_add, sup_eq_left]
        exact EReal.coe_le_coe_iff.mpr hδ1
      have h2 := h δ hδ
      rw [hz, hsup, EReal.coe_le_coe_iff] at h2
      have hδ2 : δ ≤ (s - r) / 2 := min_le_left _ _
      linarith

/-- Corollary 3.10: under Assumption 3.1, if $J$ is weakly maxitive
and tight, then $J$ satisfies the upper bound \eqref{eq:LDPU} with minimal rate function
$I_{\min}$. -/
theorem IsWeaklyMaxitive.satisfies_upper_of_isTight {J : Concentration E}
    (hJ : IsWeaklyMaxitive J) {U : Set (Set E)} (hU : HasBasisUpperLower U)
    (htight : IsTight J) {C : Set E} (hC : IsClosedUpper C) :
    J C ≤ -((⨅ x ∈ C, minimalRate J x : ℝ≥0∞) : EReal) := by
  refine le_of_forall_add_sup_neg_inv fun ε hε ↦ ?_
  rcases (isTight_iff.mp htight) hC hε with ⟨K, hK, hCK_closed, hJC⟩
  have hC' := isClosedUpper_iff.mp hC
  have hCK_cg : IsCompactGenClosedUpper (upperClosure (C ∩ K) : Set E) := by
    rw [isCompactGenClosedUpper_iff]
    exact ⟨hCK_closed, C ∩ K, hK.inter_left hC'.1, rfl⟩
  have hsub : (upperClosure (C ∩ K) : Set E) ⊆ C := by
    refine (upperClosure_subset_upperClosure inter_subset_left).trans ?_
    rw [hC'.2.upperClosure]
  have hinf : (⨅ x ∈ C, minimalRate J x) ≤
      ⨅ x ∈ (upperClosure (C ∩ K) : Set E), minimalRate J x :=
    le_iInf fun x ↦ le_iInf fun hx ↦ iInf_le_of_le x (iInf_le _ (hsub hx))
  have hbound : J (upperClosure (C ∩ K) : Set E) ≤
      -((⨅ x ∈ C, minimalRate J x : ℝ≥0∞) : EReal) :=
    (hJ.satisfies_upper_compactGen hU hCK_cg).trans
      (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hinf))
  exact hJC.trans (sup_le_sup_right (add_le_add_left hbound _) _)

end WeakMaxitivity

end Papers.arxiv_2103_15102
