module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaojiao Wang, Dabin Zheng, Shenghua Li,
   "Rack-Aware MSR Codes with Multiple Erasure Tolerance", arXiv:2109.08302,
   https://arxiv.org/abs/2109.08302. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiaojiao Wang, Dabin Zheng, Shenghua Li,
"Rack-Aware MSR Codes with Multiple Erasure Tolerance", arXiv:2109.08302 (v1),
https://arxiv.org/abs/2109.08302.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ArrayCode

/-!
# Rack-Aware Distributed Storage Model and Repair Predicates

This module formalizes the Section 1 rack-aware distributed storage model of `arXiv:2109.08302v1`
(*Rack-Aware MSR Codes with Multiple Erasure Tolerance* by Jiaojiao Wang, Dabin Zheng, and
Shenghua Li):

1. **Rack-aware indexing** (`rackNodeEquiv`, `rackArrayEquiv`), identifying `n = n_bar * u`
   storage nodes organized into `n_bar` racks of size `u` via `(i, g) ↦ i * u + g`.
2. **Exact, linear, and universally error-resilient (UER) rack-aware repair**
   (`HasRackAwareRepair`, `HasRackAwareLinearRepair`, `HasRackAwareUERRepair`,
   `HasRackAwareUERLinearRepair`).
3. **Genuine coordinate-level low-access UER rack-aware repair**
   (`HasLowAccessRackAwareUERRepair` for uniform per-rack downloads independent of the helper rack
   subset, and `HasLowAccessRackAwareUERProfileRepair` for variable per-rack download profiles in
   two-stage repair schemes), where each helper node `(i, g)` reads strictly at most `a` stored
   coordinates `c (i, g) (coords i g t)`.
4. **UER `(h, d_bar)`-optimal repair and MSRR code characterizations**
   (`HasUEROptimalRepair`, `IsMSRRCode`).

## Main declarations

* `Papers.arxiv_2109_08302.rackNodeEquiv`, `Papers.arxiv_2109_08302.rackArrayEquiv`
* `Papers.arxiv_2109_08302.HasRackAwareRepair`,
  `Papers.arxiv_2109_08302.HasRackAwareLinearRepair`,
  `Papers.arxiv_2109_08302.HasRackAwareUERRepair`,
  `Papers.arxiv_2109_08302.HasRackAwareUERLinearRepair`
* `Papers.arxiv_2109_08302.HasLowAccessRackAwareUERRepair`,
  `Papers.arxiv_2109_08302.HasLowAccessRackAwareUERProfileRepair`
* `Papers.arxiv_2109_08302.HasUEROptimalRepair`, `Papers.arxiv_2109_08302.IsMSRRCode`

## Source correspondence

* `main.tex` (`arXiv:2109.08302v1`), Section 1 (lines 120–138),
  Remark 2.4 (lines 364–366), and Section 3 low-access repair (lines 514–536).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_08302

/-! ### 1. Rack-aware node and array indexing -/

/-- Canonical equivalence `Fin n_bar × Fin u ≃ Fin (n_bar * u)` indexing the `g`-th node of the
`i`-th rack as flat node `i * u + g`. -/
def rackNodeEquiv (n_bar u : ℕ) : Fin n_bar × Fin u ≃ Fin (n_bar * u) :=
  finProdFinEquiv

/-- Defining equation for `rackNodeEquiv`. -/
theorem rackNodeEquiv_def (n_bar u : ℕ) :
    rackNodeEquiv n_bar u = finProdFinEquiv := by rfl

/-- Forward evaluation of `rackNodeEquiv` on `(i, g) : Fin n_bar × Fin u`. -/
@[simp, grind =]
theorem rackNodeEquiv_apply {n_bar u : ℕ} (p : Fin n_bar × Fin u) :
    (rackNodeEquiv n_bar u p : ℕ) = p.1.1 * u + p.2.1 := by
  simp [rackNodeEquiv, finProdFinEquiv]
  ring

/-- Inverse evaluation of `rackNodeEquiv` on a flat node index `j : Fin (n_bar * u)`. -/
@[simp, grind =]
theorem rackNodeEquiv_symm_apply {n_bar u : ℕ} (j : Fin (n_bar * u)) :
    (rackNodeEquiv n_bar u).symm j = (j.divNat, j.modNat) := by rfl

/-- Linear equivalence `(Fin (n_bar * u) → α → F) ≃ₗ[F] (Fin n_bar × Fin u → α → F)` reindexing a
flat `n_bar * u`-node array code into a rack-indexed `Fin n_bar × Fin u` array code. -/
def rackArrayEquiv (F : Type*) [Semiring F] (n_bar u : ℕ) (α : Type*) :
    (Fin (n_bar * u) → α → F) ≃ₗ[F] (Fin n_bar × Fin u → α → F) :=
  TauCeti.arrayEquiv F (rackNodeEquiv n_bar u) (Equiv.refl α)

/-- Defining equation for `rackArrayEquiv`. -/
theorem rackArrayEquiv_def (F : Type*) [Semiring F] (n_bar u : ℕ) (α : Type*) :
    rackArrayEquiv F n_bar u α =
      TauCeti.arrayEquiv F (rackNodeEquiv n_bar u) (Equiv.refl α) := by rfl

/-- Forward evaluation of `rackArrayEquiv`. -/
@[simp, grind =]
theorem rackArrayEquiv_apply {F α : Type*} [Semiring F] {n_bar u : ℕ}
    (c : Fin (n_bar * u) → α → F) (p : Fin n_bar × Fin u) (a : α) :
    rackArrayEquiv F n_bar u α c p a = c (rackNodeEquiv n_bar u p) a := by rfl

/-- Inverse evaluation of `rackArrayEquiv`. -/
@[simp, grind =]
theorem rackArrayEquiv_symm_apply {F α : Type*} [Semiring F] {n_bar u : ℕ}
    (y : Fin n_bar × Fin u → α → F) (j : Fin (n_bar * u)) (a : α) :
    (rackArrayEquiv F n_bar u α).symm y j a = y ((rackNodeEquiv n_bar u).symm j) a := by rfl

/-! ### 2. Rack-aware repair, UER repair, and genuine coordinate-level low-access repair -/

/-- A rack-aware repair scheme for a failed node subset `F_fail ⊆ Fin u` inside host rack
`i_star : Fin n_bar` of an array code `C ⊆ (Fin n_bar × Fin u → α → F)` using helper rack subset
`D ⊆ Fin n_bar` with per-rack download profile `β : D → ℕ`. Each helper rack `i ∈ D` transmits
`β i` symbols computed from its `u` intra-rack nodes, and the host rack reconstructs all failed
nodes in `F_fail` from its surviving intra-rack nodes `F_failᶜ` together with the helper-rack
downloads. -/
def HasRackAwareRepair {F α : Type*} {n_bar u : ℕ}
    (C : Set (Fin n_bar × Fin u → α → F))
    (i_star : Fin n_bar) (F_fail : Set (Fin u)) (D : Set (Fin n_bar)) (β : D → ℕ) : Prop :=
  i_star ∉ D ∧
    ∃ (helper : ∀ i : D, (Fin u → α → F) → (Fin (β i) → F))
      (recover : (↥F_failᶜ → α → F) → (∀ i : D, Fin (β i) → F) → (F_fail → α → F)),
      ∀ c ∈ C,
        recover (fun g : ↥F_failᶜ ↦ c (i_star, g.1))
          (fun i : D ↦ helper i (fun g ↦ c (i.1, g))) =
          fun g : F_fail ↦ c (i_star, g.1)

/-- Defining formula for `HasRackAwareRepair`. -/
theorem hasRackAwareRepair_def {F α : Type*} {n_bar u : ℕ}
    (C : Set (Fin n_bar × Fin u → α → F))
    (i_star : Fin n_bar) (F_fail : Set (Fin u)) (D : Set (Fin n_bar)) (β : D → ℕ) :
    HasRackAwareRepair C i_star F_fail D β ↔
      i_star ∉ D ∧
        ∃ (helper : ∀ i : D, (Fin u → α → F) → (Fin (β i) → F))
          (recover : (↥F_failᶜ → α → F) → (∀ i : D, Fin (β i) → F) → (F_fail → α → F)),
          ∀ c ∈ C,
            recover (fun g : ↥F_failᶜ ↦ c (i_star, g.1))
              (fun i : D ↦ helper i (fun g ↦ c (i.1, g))) =
              fun g : F_fail ↦ c (i_star, g.1) :=
  Iff.rfl

/-- An `F`-linear rack-aware repair scheme for a failed node subset `F_fail ⊆ Fin u` inside host
rack `i_star : Fin n_bar` of a linear array code `C` from helper racks `D` with per-rack download
profile `β : D → ℕ`, where both the helper-rack compression maps and the host-rack recovery map
are `F`-linear. -/
def HasRackAwareLinearRepair {F α : Type*} [Semiring F] {n_bar u : ℕ}
    (C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α)
    (i_star : Fin n_bar) (F_fail : Set (Fin u)) (D : Set (Fin n_bar)) (β : D → ℕ) : Prop :=
  i_star ∉ D ∧
    ∃ (helper : ∀ i : D, (Fin u → α → F) →ₗ[F] (Fin (β i) → F))
      (recover : ((↥F_failᶜ → α → F) × (∀ i : D, Fin (β i) → F)) →ₗ[F] (F_fail → α → F)),
      ∀ c ∈ C,
        recover (fun g : ↥F_failᶜ ↦ c (i_star, g.1),
          fun i : D ↦ helper i (fun g ↦ c (i.1, g))) =
          fun g : F_fail ↦ c (i_star, g.1)

/-- Defining formula for `HasRackAwareLinearRepair`. -/
theorem hasRackAwareLinearRepair_def {F α : Type*} [Semiring F] {n_bar u : ℕ}
    (C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α)
    (i_star : Fin n_bar) (F_fail : Set (Fin u)) (D : Set (Fin n_bar)) (β : D → ℕ) :
    HasRackAwareLinearRepair C i_star F_fail D β ↔
      i_star ∉ D ∧
        ∃ (helper : ∀ i : D, (Fin u → α → F) →ₗ[F] (Fin (β i) → F))
          (recover : ((↥F_failᶜ → α → F) × (∀ i : D, Fin (β i) → F)) →ₗ[F] (F_fail → α → F)),
          ∀ c ∈ C,
            recover (fun g : ↥F_failᶜ ↦ c (i_star, g.1),
              fun i : D ↦ helper i (fun g ↦ c (i.1, g))) =
              fun g : F_fail ↦ c (i_star, g.1) :=
  Iff.rfl

/-- Every linear rack-aware repair scheme induces a rack-aware repair scheme on the underlying set
of codewords. -/
theorem HasRackAwareLinearRepair.hasRackAwareRepair {F α : Type*} [Semiring F] {n_bar u : ℕ}
    {C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α}
    {i_star : Fin n_bar} {F_fail : Set (Fin u)} {D : Set (Fin n_bar)} {β : D → ℕ}
    (h : HasRackAwareLinearRepair C i_star F_fail D β) :
    HasRackAwareRepair (C : Set (Fin n_bar × Fin u → α → F)) i_star F_fail D β := by
  obtain ⟨hi_star, helper, recover, hrec⟩ := h
  exact ⟨hi_star, fun i ↦ helper i, fun surv dl ↦ recover (surv, dl), hrec⟩

/-- A universally error-resilient (UER) rack-aware repair scheme for a failed node subset
`F_fail ⊆ Fin u` in host rack `i_star : Fin n_bar` from helper racks `D` tolerating up to `e_bar`
erroneous helper racks: whenever the additive error profile `err : ∀ i : D, Fin (β i) → F` affects
at most `e_bar` helper racks (`{i : D | err i ≠ 0}.ncard ≤ e_bar`), the host rack still exactly
reconstructs all failed nodes in `F_fail`. -/
def HasRackAwareUERRepair {F α : Type*} [AddZeroClass F] {n_bar u : ℕ}
    (C : Set (Fin n_bar × Fin u → α → F))
    (i_star : Fin n_bar) (F_fail : Set (Fin u)) (D : Set (Fin n_bar))
    (e_bar : ℕ) (β : D → ℕ) : Prop :=
  i_star ∉ D ∧
    ∃ (helper : ∀ i : D, (Fin u → α → F) → (Fin (β i) → F))
      (recover : (↥F_failᶜ → α → F) → (∀ i : D, Fin (β i) → F) → (F_fail → α → F)),
      ∀ c ∈ C, ∀ err : (∀ i : D, Fin (β i) → F),
        {i : D | err i ≠ 0}.ncard ≤ e_bar →
        recover (fun g : ↥F_failᶜ ↦ c (i_star, g.1))
          (fun i : D ↦ helper i (fun g ↦ c (i.1, g)) + err i) =
          fun g : F_fail ↦ c (i_star, g.1)

/-- Defining formula for `HasRackAwareUERRepair`. -/
theorem hasRackAwareUERRepair_def {F α : Type*} [AddZeroClass F] {n_bar u : ℕ}
    (C : Set (Fin n_bar × Fin u → α → F))
    (i_star : Fin n_bar) (F_fail : Set (Fin u)) (D : Set (Fin n_bar))
    (e_bar : ℕ) (β : D → ℕ) :
    HasRackAwareUERRepair C i_star F_fail D e_bar β ↔
      i_star ∉ D ∧
        ∃ (helper : ∀ i : D, (Fin u → α → F) → (Fin (β i) → F))
          (recover : (↥F_failᶜ → α → F) → (∀ i : D, Fin (β i) → F) → (F_fail → α → F)),
          ∀ c ∈ C, ∀ err : (∀ i : D, Fin (β i) → F),
            {i : D | err i ≠ 0}.ncard ≤ e_bar →
            recover (fun g : ↥F_failᶜ ↦ c (i_star, g.1))
              (fun i : D ↦ helper i (fun g ↦ c (i.1, g)) + err i) =
              fun g : F_fail ↦ c (i_star, g.1) :=
  Iff.rfl

/-- A universally error-resilient (UER) rack-aware repair scheme with `F`-linear helper-rack
compression maps `helper : ∀ i : D, (Fin u → α → F) →ₗ[F] (Fin (β i) → F)`. -/
def HasRackAwareUERLinearRepair {F α : Type*} [Semiring F] {n_bar u : ℕ}
    (C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α)
    (i_star : Fin n_bar) (F_fail : Set (Fin u)) (D : Set (Fin n_bar))
    (e_bar : ℕ) (β : D → ℕ) : Prop :=
  i_star ∉ D ∧
    ∃ (helper : ∀ i : D, (Fin u → α → F) →ₗ[F] (Fin (β i) → F))
      (recover : (↥F_failᶜ → α → F) → (∀ i : D, Fin (β i) → F) → (F_fail → α → F)),
      ∀ c ∈ C, ∀ err : (∀ i : D, Fin (β i) → F),
        {i : D | err i ≠ 0}.ncard ≤ e_bar →
        recover (fun g : ↥F_failᶜ ↦ c (i_star, g.1))
          (fun i : D ↦ helper i (fun g ↦ c (i.1, g)) + err i) =
          fun g : F_fail ↦ c (i_star, g.1)

/-- Defining formula for `HasRackAwareUERLinearRepair`. -/
theorem hasRackAwareUERLinearRepair_def {F α : Type*} [Semiring F] {n_bar u : ℕ}
    (C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α)
    (i_star : Fin n_bar) (F_fail : Set (Fin u)) (D : Set (Fin n_bar))
    (e_bar : ℕ) (β : D → ℕ) :
    HasRackAwareUERLinearRepair C i_star F_fail D e_bar β ↔
      i_star ∉ D ∧
        ∃ (helper : ∀ i : D, (Fin u → α → F) →ₗ[F] (Fin (β i) → F))
          (recover : (↥F_failᶜ → α → F) → (∀ i : D, Fin (β i) → F) → (F_fail → α → F)),
          ∀ c ∈ C, ∀ err : (∀ i : D, Fin (β i) → F),
            {i : D | err i ≠ 0}.ncard ≤ e_bar →
            recover (fun g : ↥F_failᶜ ↦ c (i_star, g.1))
              (fun i : D ↦ helper i (fun g ↦ c (i.1, g)) + err i) =
              fun g : F_fail ↦ c (i_star, g.1) :=
  Iff.rfl

/-- Every UER linear-helper rack-aware repair scheme induces a UER rack-aware repair scheme on the
underlying set of codewords. -/
theorem HasRackAwareUERLinearRepair.hasRackAwareUERRepair {F α : Type*} [Semiring F]
    {n_bar u : ℕ} {C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α}
    {i_star : Fin n_bar} {F_fail : Set (Fin u)} {D : Set (Fin n_bar)}
    {e_bar : ℕ} {β : D → ℕ}
    (h : HasRackAwareUERLinearRepair C i_star F_fail D e_bar β) :
    HasRackAwareUERRepair (C : Set (Fin n_bar × Fin u → α → F)) i_star F_fail D e_bar β := by
  obtain ⟨hi_star, helper, recover, hrec⟩ := h
  exact ⟨hi_star, fun i ↦ helper i, recover, hrec⟩

/-- Every UER rack-aware repair scheme induces an error-free rack-aware repair scheme by setting
`err = 0`. -/
theorem HasRackAwareUERRepair.hasRackAwareRepair {F α : Type*} [AddZeroClass F]
    {n_bar u : ℕ} {C : Set (Fin n_bar × Fin u → α → F)}
    {i_star : Fin n_bar} {F_fail : Set (Fin u)} {D : Set (Fin n_bar)}
    {e_bar : ℕ} {β : D → ℕ}
    (h : HasRackAwareUERRepair C i_star F_fail D e_bar β) :
    HasRackAwareRepair C i_star F_fail D β := by
  obtain ⟨hi_star, helper, recover, hrec⟩ := h
  refine ⟨hi_star, helper, recover, fun c hc ↦ ?_⟩
  have h0 := hrec c hc 0 (by simp)
  simpa using h0

/-- Any error-free rack-aware repair scheme is a UER rack-aware repair scheme for `e_bar = 0`. -/
theorem HasRackAwareRepair.hasRackAwareUERRepair_zero {F α : Type*} [AddZeroClass F]
    {n_bar u : ℕ} {C : Set (Fin n_bar × Fin u → α → F)}
    {i_star : Fin n_bar} {F_fail : Set (Fin u)} {D : Set (Fin n_bar)} {β : D → ℕ}
    (h : HasRackAwareRepair C i_star F_fail D β) :
    HasRackAwareUERRepair C i_star F_fail D 0 β := by
  obtain ⟨hi_star, helper, recover, hrec⟩ := h
  refine ⟨hi_star, helper, recover, fun c hc err herr ↦ ?_⟩
  have hsupp : {i : D | err i ≠ 0} = ∅ :=
    (Set.ncard_eq_zero (s := {i : D | err i ≠ 0})).mp (Nat.le_zero.mp herr)
  have herr0 : err = 0 := by
    ext i b
    have hi : i ∉ {i : D | err i ≠ 0} := by simp [hsupp]
    have hnot : err i = 0 := not_not.mp hi
    exact congrFun hnot b
  subst herr0
  simpa using hrec c hc

/-- For `e_bar = 0`, UER rack-aware repair coincides with standard rack-aware repair. -/
@[simp]
theorem hasRackAwareUERRepair_zero_iff {F α : Type*} [AddZeroClass F]
    {n_bar u : ℕ} (C : Set (Fin n_bar × Fin u → α → F))
    (i_star : Fin n_bar) (F_fail : Set (Fin u)) (D : Set (Fin n_bar)) (β : D → ℕ) :
    HasRackAwareUERRepair C i_star F_fail D 0 β ↔
      HasRackAwareRepair C i_star F_fail D β :=
  ⟨HasRackAwareUERRepair.hasRackAwareRepair, HasRackAwareRepair.hasRackAwareUERRepair_zero⟩

/-- Every linear rack-aware repair scheme induces a UER linear-helper rack-aware repair scheme for
`e_bar = 0`. -/
theorem HasRackAwareLinearRepair.hasRackAwareUERLinearRepair_zero {F α : Type*} [Semiring F]
    {n_bar u : ℕ} {C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α}
    {i_star : Fin n_bar} {F_fail : Set (Fin u)} {D : Set (Fin n_bar)} {β : D → ℕ}
    (h : HasRackAwareLinearRepair C i_star F_fail D β) :
    HasRackAwareUERLinearRepair C i_star F_fail D 0 β := by
  obtain ⟨hi_star, helper, recover, hrec⟩ := h
  refine ⟨hi_star, helper, fun surv dl ↦ recover (surv, dl), fun c hc err herr ↦ ?_⟩
  have hsupp : {i : D | err i ≠ 0} = ∅ :=
    (Set.ncard_eq_zero (s := {i : D | err i ≠ 0})).mp (Nat.le_zero.mp herr)
  have herr0 : err = 0 := by
    ext i b
    have hi : i ∉ {i : D | err i ≠ 0} := by simp [hsupp]
    have hnot : err i = 0 := not_not.mp hi
    exact congrFun hnot b
  subst herr0
  simpa using hrec c hc

/-- Monotonicity of `HasRackAwareUERRepair` in the error tolerance parameter `e_bar`. -/
theorem HasRackAwareUERRepair.mono_error {F α : Type*} [AddZeroClass F]
    {n_bar u : ℕ} {C : Set (Fin n_bar × Fin u → α → F)}
    {i_star : Fin n_bar} {F_fail : Set (Fin u)} {D : Set (Fin n_bar)}
    {e₁ e₂ : ℕ} {β : D → ℕ}
    (h : HasRackAwareUERRepair C i_star F_fail D e₂ β) (he : e₁ ≤ e₂) :
    HasRackAwareUERRepair C i_star F_fail D e₁ β := by
  obtain ⟨hi_star, helper, recover, hrec⟩ := h
  exact ⟨hi_star, helper, recover, fun c hc err herr ↦ hrec c hc err (herr.trans he)⟩

/-- Monotonicity of `HasRackAwareUERLinearRepair` in the error tolerance parameter `e_bar`. -/
theorem HasRackAwareUERLinearRepair.mono_error {F α : Type*} [Semiring F]
    {n_bar u : ℕ} {C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α}
    {i_star : Fin n_bar} {F_fail : Set (Fin u)} {D : Set (Fin n_bar)}
    {e₁ e₂ : ℕ} {β : D → ℕ}
    (h : HasRackAwareUERLinearRepair C i_star F_fail D e₂ β) (he : e₁ ≤ e₂) :
    HasRackAwareUERLinearRepair C i_star F_fail D e₁ β := by
  obtain ⟨hi_star, helper, recover, hrec⟩ := h
  exact ⟨hi_star, helper, recover, fun c hc err herr ↦ hrec c hc err (herr.trans he)⟩

/-- Genuine coordinate-level low-access UER rack-aware repair scheme for failed nodes
`F_fail ⊆ Fin u` in host rack `i_star : Fin n_bar` from any `d_bar` helper racks with per-node
symbol access `a` and uniform per-rack download `b`: each node `(i, g)` reads strictly at most `a`
stored coordinates `coords i g : Fin a → α`, and each rack `i` computes its `b`-symbol download via
a linear aggregation map `combine i : (Fin u → Fin a → F) →ₗ[F] (Fin b → F)` depending only on
`i_star` and `F_fail` (independent of the chosen helper rack subset `D`), such that every subset
`D` of size `d_bar` not containing `i_star` recovers `F_fail` even when up to `e_bar` helper racks
provide erroneous downloads. -/
def HasLowAccessRackAwareUERRepair {F α : Type*} [Semiring F] {n_bar u : ℕ}
    (C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α)
    (i_star : Fin n_bar) (F_fail : Set (Fin u)) (d_bar e_bar b a : ℕ) : Prop :=
  ∃ (coords : Fin n_bar → Fin u → Fin a → α)
    (combine : Fin n_bar → (Fin u → Fin a → F) →ₗ[F] (Fin b → F)),
    ∀ D : Set (Fin n_bar), i_star ∉ D → D.ncard = d_bar →
      ∃ recover : (↥F_failᶜ → α → F) → (∀ _ : D, Fin b → F) → (F_fail → α → F),
        ∀ c ∈ C, ∀ err : (∀ _ : D, Fin b → F),
          {i : D | err i ≠ 0}.ncard ≤ e_bar →
          recover (fun g : ↥F_failᶜ ↦ c (i_star, g.1))
            (fun i : D ↦ combine i.1 (fun g t ↦ c (i.1, g) (coords i.1 g t)) + err i) =
            fun g : F_fail ↦ c (i_star, g.1)

/-- Defining formula for `HasLowAccessRackAwareUERRepair`. -/
theorem hasLowAccessRackAwareUERRepair_def {F α : Type*} [Semiring F] {n_bar u : ℕ}
    (C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α)
    (i_star : Fin n_bar) (F_fail : Set (Fin u)) (d_bar e_bar b a : ℕ) :
    HasLowAccessRackAwareUERRepair C i_star F_fail d_bar e_bar b a ↔
      ∃ (coords : Fin n_bar → Fin u → Fin a → α)
        (combine : Fin n_bar → (Fin u → Fin a → F) →ₗ[F] (Fin b → F)),
        ∀ D : Set (Fin n_bar), i_star ∉ D → D.ncard = d_bar →
          ∃ recover : (↥F_failᶜ → α → F) → (∀ _ : D, Fin b → F) → (F_fail → α → F),
            ∀ c ∈ C, ∀ err : (∀ _ : D, Fin b → F),
              {i : D | err i ≠ 0}.ncard ≤ e_bar →
              recover (fun g : ↥F_failᶜ ↦ c (i_star, g.1))
                (fun i : D ↦ combine i.1 (fun g t ↦ c (i.1, g) (coords i.1 g t)) + err i) =
                fun g : F_fail ↦ c (i_star, g.1) :=
  Iff.rfl

/-- A low-access UER rack-aware repair scheme induces a UER linear-helper rack-aware repair scheme
with uniform per-rack download `b` for every helper rack subset `D` of size `d_bar` not containing
`i_star`. -/
theorem HasLowAccessRackAwareUERRepair.hasRackAwareUERLinearRepair
    {F α : Type*} [Semiring F] {n_bar u : ℕ}
    {C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α}
    {i_star : Fin n_bar} {F_fail : Set (Fin u)} {d_bar e_bar b a : ℕ}
    (h : HasLowAccessRackAwareUERRepair C i_star F_fail d_bar e_bar b a)
    {D : Set (Fin n_bar)} (hi_star : i_star ∉ D) (hD : D.ncard = d_bar) :
    HasRackAwareUERLinearRepair C i_star F_fail D e_bar (fun _ ↦ b) := by
  obtain ⟨coords, combine, hD_all⟩ := h
  obtain ⟨recover, hrec⟩ := hD_all D hi_star hD
  let readRack : Fin n_bar → (Fin u → α → F) →ₗ[F] (Fin u → Fin a → F) := fun i ↦
    { toFun := fun rackVec g t ↦ rackVec g (coords i g t)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let helper : ∀ i : D, (Fin u → α → F) →ₗ[F] (Fin b → F) := fun i ↦
    (combine i.1).comp (readRack i.1)
  exact ⟨hi_star, helper, recover, hrec⟩

/-- Genuine coordinate-level low-access UER rack-aware repair scheme for a fixed helper rack subset
`D` with per-rack download profile `β : D → ℕ` and per-node coordinate access `a`: each node
`(i, g)` reads strictly at most `a` stored coordinates `coords i g : Fin a → α`, and each helper
rack `i : D` transmits `β i` linear combinations of its `u * a` accessed symbols while tolerating
up to `e_bar` erroneous helper racks. Used for the two-stage repair schemes of Theorems 2.5 and
3.4. -/
def HasLowAccessRackAwareUERProfileRepair {F α : Type*} [Semiring F] {n_bar u : ℕ}
    (C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α)
    (i_star : Fin n_bar) (F_fail : Set (Fin u)) (D : Set (Fin n_bar))
    (e_bar a : ℕ) (β : D → ℕ) : Prop :=
  i_star ∉ D ∧
    ∃ (coords : Fin n_bar → Fin u → Fin a → α)
      (combine : ∀ i : D, (Fin u → Fin a → F) →ₗ[F] (Fin (β i) → F))
      (recover : (↥F_failᶜ → α → F) → (∀ i : D, Fin (β i) → F) → (F_fail → α → F)),
      ∀ c ∈ C, ∀ err : (∀ i : D, Fin (β i) → F),
        {i : D | err i ≠ 0}.ncard ≤ e_bar →
        recover (fun g : ↥F_failᶜ ↦ c (i_star, g.1))
          (fun i : D ↦ combine i (fun g t ↦ c (i.1, g) (coords i.1 g t)) + err i) =
          fun g : F_fail ↦ c (i_star, g.1)

/-- Defining formula for `HasLowAccessRackAwareUERProfileRepair`. -/
theorem hasLowAccessRackAwareUERProfileRepair_def {F α : Type*} [Semiring F] {n_bar u : ℕ}
    (C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α)
    (i_star : Fin n_bar) (F_fail : Set (Fin u)) (D : Set (Fin n_bar))
    (e_bar a : ℕ) (β : D → ℕ) :
    HasLowAccessRackAwareUERProfileRepair C i_star F_fail D e_bar a β ↔
      i_star ∉ D ∧
        ∃ (coords : Fin n_bar → Fin u → Fin a → α)
          (combine : ∀ i : D, (Fin u → Fin a → F) →ₗ[F] (Fin (β i) → F))
          (recover : (↥F_failᶜ → α → F) → (∀ i : D, Fin (β i) → F) → (F_fail → α → F)),
          ∀ c ∈ C, ∀ err : (∀ i : D, Fin (β i) → F),
            {i : D | err i ≠ 0}.ncard ≤ e_bar →
            recover (fun g : ↥F_failᶜ ↦ c (i_star, g.1))
              (fun i : D ↦ combine i (fun g t ↦ c (i.1, g) (coords i.1 g t)) + err i) =
              fun g : F_fail ↦ c (i_star, g.1) :=
  Iff.rfl

/-- Every low-access profile UER repair scheme induces a `HasRackAwareUERLinearRepair` scheme with
the same per-rack download profile `β`. -/
theorem HasLowAccessRackAwareUERProfileRepair.hasRackAwareUERLinearRepair
    {F α : Type*} [Semiring F] {n_bar u : ℕ}
    {C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α}
    {i_star : Fin n_bar} {F_fail : Set (Fin u)} {D : Set (Fin n_bar)}
    {e_bar a : ℕ} {β : D → ℕ}
    (h : HasLowAccessRackAwareUERProfileRepair C i_star F_fail D e_bar a β) :
    HasRackAwareUERLinearRepair C i_star F_fail D e_bar β := by
  obtain ⟨hi_star, coords, combine, recover, hrec⟩ := h
  let readRack : Fin n_bar → (Fin u → α → F) →ₗ[F] (Fin u → Fin a → F) := fun i ↦
    { toFun := fun rackVec g t ↦ rackVec g (coords i g t)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact ⟨hi_star, fun i ↦ (combine i).comp (readRack i.1), recover, hrec⟩

/-! ### 3. UER `(h, d_bar)`-optimal repair and MSRR codes -/

/-- An `(n_bar * u, k)` linear array code `C` (with `k = k_bar * u + v`, `0 ≤ v < u`) has the
**universally error-resilient (UER) `(h, d_bar)`-optimal repair property** for error tolerance
`e_bar` when `C` is `(n_bar * u, k)` MDS, `1 ≤ k_bar`, `k_bar * u ≤ k < (k_bar + 1) * u`,
`1 ≤ h ≤ u`, `k_bar + 2 * e_bar ≤ d_bar`, `d_bar + 1 ≤ n_bar`,
`(d_bar - 2 * e_bar - k_bar + 1) ∣ d_bar * h * Fintype.card α`, and every set `F_fail` of `h`
failed nodes in any host rack `i_star` can be UER-repaired from any `d_bar` helper racks `D`
using linear helper maps with total download bandwidth achieving equality in the UER cut-set bound
`(d_bar - 2 * e_bar - k_bar + 1) * ∑ᶠ i : D, β i = d_bar * h * Fintype.card α`. -/
def HasUEROptimalRepair {F α : Type*} [Field F] [Fintype α] {n_bar u : ℕ}
    (C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α)
    (k k_bar h d_bar e_bar : ℕ) : Prop :=
  TauCeti.IsMDSArrayCode C k ∧
    1 ≤ k_bar ∧ k_bar * u ≤ k ∧ k < (k_bar + 1) * u ∧
    1 ≤ h ∧ h ≤ u ∧
    k_bar + 2 * e_bar ≤ d_bar ∧ d_bar + 1 ≤ n_bar ∧
    (d_bar - 2 * e_bar - k_bar + 1) ∣ d_bar * h * Fintype.card α ∧
    ∀ (i_star : Fin n_bar) (F_fail : Set (Fin u)) (D : Set (Fin n_bar)),
      F_fail.ncard = h → i_star ∉ D → D.ncard = d_bar →
      ∃ β : D → ℕ, HasRackAwareUERLinearRepair C i_star F_fail D e_bar β ∧
        (d_bar - 2 * e_bar - k_bar + 1) * (∑ᶠ i : D, β i) = d_bar * h * Fintype.card α

/-- Defining conjunction for `HasUEROptimalRepair`. -/
theorem hasUEROptimalRepair_def {F α : Type*} [Field F] [Fintype α] {n_bar u : ℕ}
    (C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α)
    (k k_bar h d_bar e_bar : ℕ) :
    HasUEROptimalRepair C k k_bar h d_bar e_bar ↔
      TauCeti.IsMDSArrayCode C k ∧
        1 ≤ k_bar ∧ k_bar * u ≤ k ∧ k < (k_bar + 1) * u ∧
        1 ≤ h ∧ h ≤ u ∧
        k_bar + 2 * e_bar ≤ d_bar ∧ d_bar + 1 ≤ n_bar ∧
        (d_bar - 2 * e_bar - k_bar + 1) ∣ d_bar * h * Fintype.card α ∧
        ∀ (i_star : Fin n_bar) (F_fail : Set (Fin u)) (D : Set (Fin n_bar)),
          F_fail.ncard = h → i_star ∉ D → D.ncard = d_bar →
          ∃ β : D → ℕ, HasRackAwareUERLinearRepair C i_star F_fail D e_bar β ∧
            (d_bar - 2 * e_bar - k_bar + 1) * (∑ᶠ i : D, β i) = d_bar * h * Fintype.card α :=
  Iff.rfl

/-- A code with `HasUEROptimalRepair` is in particular an `(n_bar * u, k)` MDS array code. -/
theorem HasUEROptimalRepair.isMDSArrayCode {F α : Type*} [Field F] [Fintype α] {n_bar u : ℕ}
    {C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α}
    {k k_bar h d_bar e_bar : ℕ}
    (hopt : HasUEROptimalRepair C k k_bar h d_bar e_bar) :
    TauCeti.IsMDSArrayCode C k := hopt.1

/-- An `(n_bar * u, k)` linear array code `C` is a **Minimum Storage Rack-Aware Regenerating
(MSRR)** code for repairing `h` failed nodes from `d_bar` helper racks when it satisfies the
error-free (`e_bar = 0`) optimal rack-aware repair property. -/
def IsMSRRCode {F α : Type*} [Field F] [Fintype α] {n_bar u : ℕ}
    (C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α)
    (k k_bar h d_bar : ℕ) : Prop :=
  HasUEROptimalRepair C k k_bar h d_bar 0

/-- Defining equation for `IsMSRRCode`. -/
theorem isMSRRCode_def {F α : Type*} [Field F] [Fintype α] {n_bar u : ℕ}
    (C : TauCeti.LinearArrayCode F (Fin n_bar × Fin u) α)
    (k k_bar h d_bar : ℕ) :
    IsMSRRCode C k k_bar h d_bar ↔ HasUEROptimalRepair C k k_bar h d_bar 0 :=
  Iff.rfl

end Papers.arxiv_2109_08302
