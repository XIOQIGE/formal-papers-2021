module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Hu, Runhong Zong, "$U(1)$-Gauge
   Theories on $G_2$-Manifolds", arXiv:2102.05578 (v1), https://arxiv.org/abs/2102.05578.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_05578.HigherOrderCS
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens

/-!
# Čech–de Rham Cochains, Deligne–Beilinson Cocycles, and Dual Polyhedral Complexes

Formalizes the cohomological and geometric foundations of Section 5 (`main.tex` L1424–1543) of
Hu–Zong (`arXiv:2102.05578v1`):

1. **Čech–de Rham cochains on open covers (`main.tex` L1432–1450)**:
   `IsOpenCover`, `interOpen`, `restrictLocalForm`, `constOpenForm`, `LocalCechForm`, Čech
   coboundary `cechDelta`, nilpotency `cechDelta_cechDelta = 0`, commutation
   `mextDerivₗ_cechDelta`, and discrete integer Čech coboundary `intCechDelta`.
2. **Deligne–Beilinson $2$- and $3$-cocycles (`main.tex` L1464–1496)**:
   - `IsTwoPiIValued` and local constancy on preconnected opens
     (`IsTwoPiIValued.eq_constOpenForm_of_isPreconnected`).
   - `DB2Cocycle` (`\eqref{41}`–`\eqref{42}`), $U(1)$-valued transition functions
     `transitionMap C α β x = exp(-Γ_{αβ}(x))` satisfying `norm_transitionMap_eq_one` and the
     cocycle identity `transitionMap_cocycle` (`main.tex` L1473).
   - `DB3Cocycle` and its explicit partition-of-unity construction `db3CocycleOfPartitionOfUnity`
     from an integral Čech $3$-cocycle `θ` (`main.tex` L1484–1496).
3. **Dual polyhedral complex (`main.tex` L1499, L1510–1543)**:
   `DualPolyhedralComplex` encoding Stokes–Čech duality (`stokes_cech`) and integer-weighted
   $0$-chains (`zeroChain_int`, `DualPolyhedralComplex.zeroChain_const`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_05578

open Bundle FiberBundle Module TauCeti Set TopologicalSpace
open scoped ContDiff Manifold Topology

/-! ### Čech–de Rham cochains on open covers (`main.tex` L1432–1450) -/

section CechDeRhamBasic

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- Predicate that `U : ι → Opens X` covers `X` (`main.tex` L1432). -/
def IsOpenCover {ι : Type*} (U : ι → Opens X) : Prop :=
  ∀ x : X, ∃ α : ι, x ∈ U α

lemma isOpenCover_iff {ι : Type*} (U : ι → Opens X) :
    IsOpenCover U ↔ ∀ x : X, ∃ α : ι, x ∈ U α := by
  rfl

/-- Multiple intersection `U_{α₀} ∩ ⋯ ∩ U_{α_p}` indexed by `α : Fin (p + 1) → ι`. -/
def interOpen {ι : Type*} (U : ι → Opens X) {p : ℕ} (α : Fin (p + 1) → ι) : Opens X :=
  ⨅ j : Fin (p + 1), U (α j)

lemma interOpen_def {ι : Type*} (U : ι → Opens X) {p : ℕ} (α : Fin (p + 1) → ι) :
    interOpen U α = ⨅ j : Fin (p + 1), U (α j) := by
  rfl

@[simp]
lemma mem_interOpen_iff {ι : Type*} {U : ι → Opens X} {p : ℕ} {α : Fin (p + 1) → ι} {x : X} :
    x ∈ interOpen U α ↔ ∀ j : Fin (p + 1), x ∈ U (α j) := by
  constructor
  · intro hx j
    exact iInf_le (fun i ↦ U (α i)) j hx
  · intro hx
    let W : Opens X := ⟨⋂ j : Fin (p + 1), (U (α j) : Set X),
      isOpen_iInter_of_finite fun j ↦ (U (α j)).isOpen⟩
    have hW : W ≤ interOpen U α := le_iInf fun j y hy ↦ Set.mem_iInter.mp hy j
    exact hW (Set.mem_iInter.mpr hx)

lemma mem_interOpen_vecSingle {ι : Type*} {U : ι → Opens X} {a : ι} {x : X}
    (ha : x ∈ U a) : x ∈ interOpen U ![a] :=
  mem_interOpen_iff.mpr (Fin.cases ha fun i ↦ Fin.elim0 i)

lemma mem_interOpen_vecCons {ι : Type*} {U : ι → Opens X} {p : ℕ}
    {a : ι} {γ : Fin (p + 1) → ι} {x : X}
    (ha : x ∈ U a) (hγ : x ∈ interOpen U γ) :
    x ∈ interOpen U (Matrix.vecCons a γ) :=
  mem_interOpen_iff.mpr (Fin.cases ha (mem_interOpen_iff.mp hγ))

lemma interOpen_le_comp {ι : Type*} (U : ι → Opens X) {p q : ℕ}
    (α : Fin (p + 1) → ι) (f : Fin (q + 1) → Fin (p + 1)) :
    interOpen U α ≤ interOpen U (α ∘ f) :=
  le_iInf fun j ↦ iInf_le (fun i ↦ U (α i)) (f j)

lemma mem_interOpen_of_comp {ι : Type*} {U : ι → Opens X} {p q : ℕ}
    {α : Fin (p + 1) → ι} {γ : Fin (q + 1) → ι} {f : Fin (q + 1) → Fin (p + 1)}
    (h : α ∘ f = γ) {x : X} (hx : x ∈ interOpen U α) :
    x ∈ interOpen U γ :=
  h ▸ interOpen_le_comp U α f hx

lemma interOpen_le_one {ι : Type*} (U : ι → Opens X) {p : ℕ}
    (α : Fin (p + 1) → ι) (j : Fin (p + 1)) :
    interOpen U α ≤ interOpen U ![α j] := fun _ hx ↦
  mem_interOpen_vecSingle (mem_interOpen_iff.mp hx j)

lemma interOpen_le_two {ι : Type*} (U : ι → Opens X) {p : ℕ}
    (α : Fin (p + 1) → ι) (i j : Fin (p + 1)) :
    interOpen U α ≤ interOpen U ![α i, α j] := fun _ hx ↦
  mem_interOpen_vecCons (mem_interOpen_iff.mp hx i)
    (mem_interOpen_vecSingle (mem_interOpen_iff.mp hx j))

lemma interOpen_le_three {ι : Type*} (U : ι → Opens X) {p : ℕ}
    (α : Fin (p + 1) → ι) (i j l : Fin (p + 1)) :
    interOpen U α ≤ interOpen U ![α i, α j, α l] := fun _ hx ↦
  mem_interOpen_vecCons (mem_interOpen_iff.mp hx i)
    (mem_interOpen_vecCons (mem_interOpen_iff.mp hx j)
      (mem_interOpen_vecSingle (mem_interOpen_iff.mp hx l)))

/-- Pullback restriction of a complex smooth `k`-form along an inclusion `W₁ ≤ W₂` of opens. -/
def restrictOfLe {W₁ W₂ : Opens X} (h : W₁ ≤ W₂) {k : ℕ}
    (φ : SmoothForm I W₂ ℂ k) : SmoothForm I W₁ ℂ k :=
  SmoothForm.mpullback (Opens.inclusion h) (contMDiff_inclusion h) φ

@[simp]
lemma restrictOfLe_apply {W₁ W₂ : Opens X} (h : W₁ ≤ W₂) {k : ℕ}
    (φ : SmoothForm I W₂ ℂ k) (x : W₁) (v : Fin k → TangentSpace I x) :
    (restrictOfLe h φ).1 x v = φ.1 ⟨x.1, h x.2⟩ v := by
  simp only [restrictOfLe, SmoothForm.coe_mpullback, TauCeti.mpullback_inclusion_apply]
  rfl

@[simp]
lemma restrictOfLe_zero {W₁ W₂ : Opens X} (h : W₁ ≤ W₂) {k : ℕ} :
    restrictOfLe (I := I) h (0 : SmoothForm I W₂ ℂ k) = 0 :=
  map_zero _

@[simp]
lemma restrictOfLe_add {W₁ W₂ : Opens X} (h : W₁ ≤ W₂) {k : ℕ}
    (φ₁ φ₂ : SmoothForm I W₂ ℂ k) :
    restrictOfLe h (φ₁ + φ₂) = restrictOfLe h φ₁ + restrictOfLe h φ₂ :=
  map_add _ φ₁ φ₂

@[simp]
lemma restrictOfLe_neg {W₁ W₂ : Opens X} (h : W₁ ≤ W₂) {k : ℕ}
    (φ : SmoothForm I W₂ ℂ k) :
    restrictOfLe h (-φ) = -restrictOfLe h φ :=
  map_neg _ φ

@[simp]
lemma restrictOfLe_smul {W₁ W₂ : Opens X} (h : W₁ ≤ W₂) {k : ℕ} (c : ℂ)
    (φ : SmoothForm I W₂ ℂ k) :
    restrictOfLe h (c • φ) = c • restrictOfLe h φ := by
  apply Subtype.ext; funext x; ext v
  rw [restrictOfLe_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply]
  change c • (φ.1 ⟨x.1, h x.2⟩ v) = (c • restrictOfLe h φ).1 x v
  rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    restrictOfLe_apply]

lemma restrictOfLe_sum {W₁ W₂ : Opens X} (h : W₁ ≤ W₂) {k : ℕ} {κ : Type*}
    (s : Finset κ) (f : κ → SmoothForm I W₂ ℂ k) :
    restrictOfLe h (∑ i ∈ s, f i) = ∑ i ∈ s, restrictOfLe h (f i) :=
  map_sum _ f s

lemma mextDerivₗ_restrictOfLe {W₁ W₂ : Opens X} (h : W₁ ≤ W₂) {k : ℕ}
    (φ : SmoothForm I W₂ ℂ k) :
    mextDerivₗ I k (restrictOfLe h φ) = restrictOfLe h (mextDerivₗ I k φ) :=
  SmoothForm.mextDerivₗ_mpullback _ _ k φ

/-- Pullback restriction of a complex-valued smooth `k`-form from `U_{α ∘ f}` to `U_α`. -/
def restrictLocalForm {ι : Type*} (U : ι → Opens X) {p q k : ℕ}
    (α : Fin (p + 1) → ι) (f : Fin (q + 1) → Fin (p + 1))
    (φ : SmoothForm I (interOpen U (α ∘ f)) ℂ k) :
    SmoothForm I (interOpen U α) ℂ k :=
  restrictOfLe (interOpen_le_comp U α f) φ

lemma restrictLocalForm_def {ι : Type*} (U : ι → Opens X) {p q k : ℕ}
    (α : Fin (p + 1) → ι) (f : Fin (q + 1) → Fin (p + 1))
    (φ : SmoothForm I (interOpen U (α ∘ f)) ℂ k) :
    restrictLocalForm U α f φ =
      SmoothForm.mpullback (Opens.inclusion (interOpen_le_comp U α f))
        (contMDiff_inclusion _) φ := by
  rfl

@[simp]
lemma restrictLocalForm_apply {ι : Type*} (U : ι → Opens X) {p q k : ℕ}
    (α : Fin (p + 1) → ι) (f : Fin (q + 1) → Fin (p + 1))
    (φ : SmoothForm I (interOpen U (α ∘ f)) ℂ k)
    (x : interOpen U α) (v : Fin k → TangentSpace I x) :
    (restrictLocalForm U α f φ).1 x v =
      φ.1 ⟨x.1, interOpen_le_comp U α f x.2⟩ v :=
  restrictOfLe_apply (interOpen_le_comp U α f) φ x v

@[simp]
lemma restrictLocalForm_id {ι : Type*} (U : ι → Opens X) {p k : ℕ}
    (α : Fin (p + 1) → ι) (φ : SmoothForm I (interOpen U α) ℂ k) :
    restrictLocalForm U α id φ = φ := by
  apply Subtype.ext; funext x; ext v
  exact restrictLocalForm_apply U α id φ x v

lemma restrictLocalForm_comp {ι : Type*} (U : ι → Opens X) {p q r k : ℕ}
    (α : Fin (p + 1) → ι) (f : Fin (q + 1) → Fin (p + 1)) (g : Fin (r + 1) → Fin (q + 1))
    (φ : SmoothForm I (interOpen U ((α ∘ f) ∘ g)) ℂ k) :
    restrictLocalForm U α (f ∘ g) φ =
      restrictLocalForm U α f (restrictLocalForm U (α ∘ f) g φ) := by
  apply Subtype.ext; funext x; ext v
  rw [restrictLocalForm_apply, restrictLocalForm_apply]
  exact (restrictLocalForm_apply U (α ∘ f) g φ ⟨x.1, interOpen_le_comp U α f x.2⟩ v).symm

@[simp]
lemma restrictLocalForm_zero {ι : Type*} (U : ι → Opens X) {p q k : ℕ}
    (α : Fin (p + 1) → ι) (f : Fin (q + 1) → Fin (p + 1)) :
    restrictLocalForm (I := I) U α f (0 : SmoothForm I (interOpen U (α ∘ f)) ℂ k) = 0 :=
  restrictOfLe_zero _

@[simp]
lemma restrictLocalForm_add {ι : Type*} (U : ι → Opens X) {p q k : ℕ}
    (α : Fin (p + 1) → ι) (f : Fin (q + 1) → Fin (p + 1))
    (φ₁ φ₂ : SmoothForm I (interOpen U (α ∘ f)) ℂ k) :
    restrictLocalForm U α f (φ₁ + φ₂) =
      restrictLocalForm U α f φ₁ + restrictLocalForm U α f φ₂ :=
  restrictOfLe_add _ φ₁ φ₂

@[simp]
lemma restrictLocalForm_neg {ι : Type*} (U : ι → Opens X) {p q k : ℕ}
    (α : Fin (p + 1) → ι) (f : Fin (q + 1) → Fin (p + 1))
    (φ : SmoothForm I (interOpen U (α ∘ f)) ℂ k) :
    restrictLocalForm U α f (-φ) = -restrictLocalForm U α f φ :=
  restrictOfLe_neg _ φ

@[simp]
lemma restrictLocalForm_smul {ι : Type*} (U : ι → Opens X) {p q k : ℕ}
    (α : Fin (p + 1) → ι) (f : Fin (q + 1) → Fin (p + 1)) (c : ℂ)
    (φ : SmoothForm I (interOpen U (α ∘ f)) ℂ k) :
    restrictLocalForm U α f (c • φ) = c • restrictLocalForm U α f φ :=
  restrictOfLe_smul _ c φ

lemma restrictLocalForm_sum {ι : Type*} (U : ι → Opens X) {p q k : ℕ} {κ : Type*}
    (α : Fin (p + 1) → ι) (f : Fin (q + 1) → Fin (p + 1))
    (s : Finset κ) (g : κ → SmoothForm I (interOpen U (α ∘ f)) ℂ k) :
    restrictLocalForm U α f (∑ i ∈ s, g i) = ∑ i ∈ s, restrictLocalForm U α f (g i) :=
  restrictOfLe_sum _ s g

lemma mextDerivₗ_restrictLocalForm {ι : Type*} (U : ι → Opens X) {p q k : ℕ}
    (α : Fin (p + 1) → ι) (f : Fin (q + 1) → Fin (p + 1))
    (φ : SmoothForm I (interOpen U (α ∘ f)) ℂ k) :
    mextDerivₗ I k (restrictLocalForm U α f φ) =
      restrictLocalForm U α f (mextDerivₗ I k φ) :=
  mextDerivₗ_restrictOfLe _ φ

lemma restrictLocalForm_cWedge {ι : Type*} (U : ι → Opens X) {p q k l : ℕ}
    (α : Fin (p + 1) → ι) (f : Fin (q + 1) → Fin (p + 1))
    (φ : SmoothForm I (interOpen U (α ∘ f)) ℂ k)
    (η : SmoothForm I (interOpen U (α ∘ f)) ℂ l) :
    restrictLocalForm U α f (cWedge φ η) =
      cWedge (restrictLocalForm U α f φ) (restrictLocalForm U α f η) := by
  rw [cWedge_apply, cWedge_apply, restrictLocalForm_def, restrictLocalForm_def,
    restrictLocalForm_def]
  exact SmoothForm.mpullback_wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
    (Opens.inclusion (interOpen_le_comp U α f)) (contMDiff_inclusion _) φ η

/-- Restriction of a local form on `U_{α j}` to `U_α`. -/
def restrict0To {ι : Type*} (U : ι → Opens X) {p : ℕ}
    (α : Fin (p + 1) → ι) (j : Fin (p + 1)) {k : ℕ}
    (φ : SmoothForm I (interOpen U ![α j]) ℂ k) :
    SmoothForm I (interOpen U α) ℂ k :=
  restrictOfLe (interOpen_le_one U α j) φ

/-- Restriction of a local form on `U_{α i} ∩ U_{α j}` to `U_α`. -/
def restrict1To {ι : Type*} (U : ι → Opens X) {p : ℕ}
    (α : Fin (p + 1) → ι) (i j : Fin (p + 1)) {k : ℕ}
    (φ : SmoothForm I (interOpen U ![α i, α j]) ℂ k) :
    SmoothForm I (interOpen U α) ℂ k :=
  restrictOfLe (interOpen_le_two U α i j) φ

/-- Restriction of a local form on `U_{α i} ∩ U_{α j} ∩ U_{α l}` to `U_α`. -/
def restrict2To {ι : Type*} (U : ι → Opens X) {p : ℕ}
    (α : Fin (p + 1) → ι) (i j l : Fin (p + 1)) {k : ℕ}
    (φ : SmoothForm I (interOpen U ![α i, α j, α l]) ℂ k) :
    SmoothForm I (interOpen U α) ℂ k :=
  restrictOfLe (interOpen_le_three U α i j l) φ

@[simp]
lemma restrict0To_apply {ι : Type*} (U : ι → Opens X) {p k : ℕ}
    (α : Fin (p + 1) → ι) (j : Fin (p + 1))
    (φ : SmoothForm I (interOpen U ![α j]) ℂ k)
    (x : interOpen U α) (v : Fin k → TangentSpace I x) :
    (restrict0To U α j φ).1 x v =
      φ.1 ⟨x.1, interOpen_le_one U α j x.2⟩ v :=
  restrictOfLe_apply (interOpen_le_one U α j) φ x v

@[simp]
lemma restrict1To_apply {ι : Type*} (U : ι → Opens X) {p k : ℕ}
    (α : Fin (p + 1) → ι) (i j : Fin (p + 1))
    (φ : SmoothForm I (interOpen U ![α i, α j]) ℂ k)
    (x : interOpen U α) (v : Fin k → TangentSpace I x) :
    (restrict1To U α i j φ).1 x v =
      φ.1 ⟨x.1, interOpen_le_two U α i j x.2⟩ v :=
  restrictOfLe_apply (interOpen_le_two U α i j) φ x v

@[simp]
lemma restrict2To_apply {ι : Type*} (U : ι → Opens X) {p k : ℕ}
    (α : Fin (p + 1) → ι) (i j l : Fin (p + 1))
    (φ : SmoothForm I (interOpen U ![α i, α j, α l]) ℂ k)
    (x : interOpen U α) (v : Fin k → TangentSpace I x) :
    (restrict2To U α i j l φ).1 x v =
      φ.1 ⟨x.1, interOpen_le_three U α i j l x.2⟩ v :=
  restrictOfLe_apply (interOpen_le_three U α i j l) φ x v

@[simp]
lemma restrict0To_add {ι : Type*} (U : ι → Opens X) {p k : ℕ}
    (α : Fin (p + 1) → ι) (j : Fin (p + 1))
    (φ₁ φ₂ : SmoothForm I (interOpen U ![α j]) ℂ k) :
    restrict0To U α j (φ₁ + φ₂) = restrict0To U α j φ₁ + restrict0To U α j φ₂ :=
  restrictOfLe_add _ φ₁ φ₂

@[simp]
lemma restrict1To_add {ι : Type*} (U : ι → Opens X) {p k : ℕ}
    (α : Fin (p + 1) → ι) (i j : Fin (p + 1))
    (φ₁ φ₂ : SmoothForm I (interOpen U ![α i, α j]) ℂ k) :
    restrict1To U α i j (φ₁ + φ₂) = restrict1To U α i j φ₁ + restrict1To U α i j φ₂ :=
  restrictOfLe_add _ φ₁ φ₂

@[simp]
lemma restrict2To_add {ι : Type*} (U : ι → Opens X) {p k : ℕ}
    (α : Fin (p + 1) → ι) (i j l : Fin (p + 1))
    (φ₁ φ₂ : SmoothForm I (interOpen U ![α i, α j, α l]) ℂ k) :
    restrict2To U α i j l (φ₁ + φ₂) = restrict2To U α i j l φ₁ + restrict2To U α i j l φ₂ :=
  restrictOfLe_add _ φ₁ φ₂

lemma mextDerivₗ_restrict0To {ι : Type*} (U : ι → Opens X) {p k : ℕ}
    (α : Fin (p + 1) → ι) (j : Fin (p + 1))
    (φ : SmoothForm I (interOpen U ![α j]) ℂ k) :
    mextDerivₗ I k (restrict0To U α j φ) = restrict0To U α j (mextDerivₗ I k φ) :=
  mextDerivₗ_restrictOfLe _ φ

lemma mextDerivₗ_restrict1To {ι : Type*} (U : ι → Opens X) {p k : ℕ}
    (α : Fin (p + 1) → ι) (i j : Fin (p + 1))
    (φ : SmoothForm I (interOpen U ![α i, α j]) ℂ k) :
    mextDerivₗ I k (restrict1To U α i j φ) = restrict1To U α i j (mextDerivₗ I k φ) :=
  mextDerivₗ_restrictOfLe _ φ

lemma mextDerivₗ_restrict2To {ι : Type*} (U : ι → Opens X) {p k : ℕ}
    (α : Fin (p + 1) → ι) (i j l : Fin (p + 1))
    (φ : SmoothForm I (interOpen U ![α i, α j, α l]) ℂ k) :
    mextDerivₗ I k (restrict2To U α i j l φ) = restrict2To U α i j l (mextDerivₗ I k φ) :=
  mextDerivₗ_restrictOfLe _ φ

lemma restrictLocalForm_restrict0To {ι : Type*} (U : ι → Opens X) {p q k : ℕ}
    (α : Fin (p + 1) → ι) (f : Fin (q + 1) → Fin (p + 1)) (j : Fin (q + 1))
    (φ : SmoothForm I (interOpen U ![α (f j)]) ℂ k) :
    restrictLocalForm U α f (restrict0To U (α ∘ f) j φ) = restrict0To U α (f j) φ := by
  apply Subtype.ext; funext x; ext v
  rw [restrictLocalForm_apply, restrict0To_apply]
  exact restrict0To_apply U (α ∘ f) j φ ⟨x.1, interOpen_le_comp U α f x.2⟩ v

lemma restrictLocalForm_restrict1To {ι : Type*} (U : ι → Opens X) {p q k : ℕ}
    (α : Fin (p + 1) → ι) (f : Fin (q + 1) → Fin (p + 1)) (i j : Fin (q + 1))
    (φ : SmoothForm I (interOpen U ![α (f i), α (f j)]) ℂ k) :
    restrictLocalForm U α f (restrict1To U (α ∘ f) i j φ) =
      restrict1To U α (f i) (f j) φ := by
  apply Subtype.ext; funext x; ext v
  rw [restrictLocalForm_apply, restrict1To_apply]
  exact restrict1To_apply U (α ∘ f) i j φ ⟨x.1, interOpen_le_comp U α f x.2⟩ v

lemma restrictLocalForm_restrict2To {ι : Type*} (U : ι → Opens X) {p q k : ℕ}
    (α : Fin (p + 1) → ι) (f : Fin (q + 1) → Fin (p + 1)) (i j l : Fin (q + 1))
    (φ : SmoothForm I (interOpen U ![α (f i), α (f j), α (f l)]) ℂ k) :
    restrictLocalForm U α f (restrict2To U (α ∘ f) i j l φ) =
      restrict2To U α (f i) (f j) (f l) φ := by
  apply Subtype.ext; funext x; ext v
  rw [restrictLocalForm_apply, restrict2To_apply]
  exact restrict2To_apply U (α ∘ f) i j l φ ⟨x.1, interOpen_le_comp U α f x.2⟩ v

/-- Constant complex `0`-form with value `c : ℂ` on an open set `W : Opens X`. -/
def constOpenForm (W : Opens X) (c : ℂ) : SmoothForm I W ℂ 0 :=
  c • SmoothForm.mapCoeff Complex.ofRealCLM
    (SmoothForm.ofFunction (ContMDiffMap.const (1 : ℝ)))

lemma constOpenForm_def (W : Opens X) (c : ℂ) :
    constOpenForm (I := I) W c =
      c • SmoothForm.mapCoeff Complex.ofRealCLM
        (SmoothForm.ofFunction (ContMDiffMap.const (1 : ℝ))) := by
  rfl

@[simp]
lemma constOpenForm_apply (W : Opens X) (c : ℂ) (x : W) (v : Fin 0 → TangentSpace I x) :
    (constOpenForm (I := I) W c).1 x v = c := by
  rw [constOpenForm, SmoothForm.smul_toRoughForm, Pi.smul_apply,
    ContinuousAlternatingMap.smul_apply, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
  simp [ContMDiffMap.const]

lemma mextDerivₗ_constOpenForm (W : Opens X) (c : ℂ) :
    mextDerivₗ I 0 (constOpenForm (I := I) W c) = 0 := by
  dsimp only [constOpenForm]
  rw [SmoothForm.mextDerivₗ_smul, SmoothForm.mextDerivₗ_mapCoeff]
  have h1 : mextDerivₗ I 0
      (SmoothForm.ofFunction (I := I) (M := W) (ContMDiffMap.const (1 : ℝ))) = 0 := by
    apply Subtype.ext
    rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction]
    exact (TauCeti.mextDeriv_ofFunction_eq_zero_iff
      ((ContMDiffMap.const (1 : ℝ)).contMDiff.mdifferentiable (by simp))).mpr
      (IsLocallyConstant.const (1 : ℝ))
  rw [h1, map_zero, smul_zero]

lemma restrictOfLe_constOpenForm {W₁ W₂ : Opens X} (h : W₁ ≤ W₂) (c : ℂ) :
    restrictOfLe (I := I) h (constOpenForm W₂ c) = constOpenForm W₁ c := by
  apply Subtype.ext; funext x; ext v
  rw [restrictOfLe_apply]
  exact (constOpenForm_apply W₂ c ⟨x.1, h x.2⟩ v).trans (constOpenForm_apply W₁ c x v).symm

lemma restrictLocalForm_constOpenForm {ι : Type*} (U : ι → Opens X) {p q : ℕ}
    (α : Fin (p + 1) → ι) (f : Fin (q + 1) → Fin (p + 1)) (c : ℂ) :
    restrictLocalForm U α f (constOpenForm (I := I) (interOpen U (α ∘ f)) c) =
      constOpenForm (I := I) (interOpen U α) c :=
  restrictOfLe_constOpenForm (interOpen_le_comp U α f) c

lemma restrict1To_constOpenForm {ι : Type*} (U : ι → Opens X) {p : ℕ}
    (α : Fin (p + 1) → ι) (i j : Fin (p + 1)) (c : ℂ) :
    restrict1To (I := I) U α i j (constOpenForm (I := I) (interOpen U ![α i, α j]) c) =
      constOpenForm (I := I) (interOpen U α) c :=
  restrictOfLe_constOpenForm (interOpen_le_two U α i j) c

lemma restrict2To_constOpenForm {ι : Type*} (U : ι → Opens X) {p : ℕ}
    (α : Fin (p + 1) → ι) (i j l : Fin (p + 1)) (c : ℂ) :
    restrict2To (I := I) U α i j l (constOpenForm (I := I) (interOpen U ![α i, α j, α l]) c) =
      constOpenForm (I := I) (interOpen U α) c :=
  restrictOfLe_constOpenForm (interOpen_le_three U α i j l) c

end CechDeRhamBasic

/-- Čech `p`-cochain with values in complex smooth `k`-forms `Λ^k(U_{α₀⋯α_p}, ℂ)`
(`main.tex` L1437–1445). -/
abbrev LocalCechForm {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {ι : Type*}
    (I : ModelWithCorners ℝ E H) {X : Type*}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    (U : ι → Opens X) (p k : ℕ) :=
  ∀ α : Fin (p + 1) → ι, SmoothForm I (interOpen U α) ℂ k

section CechDeRhamCoboundary

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- Čech coboundary `δ : C^p(U, Λ^k) →ₗ[ℂ] C^{p+1}(U, Λ^k)` (`main.tex` L1438, L1470):
`(δω)_{α₀⋯α_{p+1}} = ∑_{i=0}^{p+1} (-1)^i ω_{α₀⋯\hat{α}_i⋯α_{p+1}}|_{U_{α₀⋯α_{p+1}}}`. -/
def cechDelta {ι : Type*} (U : ι → Opens X) {p k : ℕ} :
    LocalCechForm I U p k →ₗ[ℂ] LocalCechForm I U (p + 1) k where
  toFun φ α :=
    ∑ i : Fin (p + 2),
      ((-1 : ℂ) ^ (i : ℕ)) • restrictLocalForm U α (Fin.succAbove i) (φ (α ∘ Fin.succAbove i))
  map_add' φ₁ φ₂ := by
    funext α; simp only [Pi.add_apply, restrictLocalForm_add, smul_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    funext α
    simp only [Pi.smul_apply, restrictLocalForm_smul, RingHom.id_apply, Finset.smul_sum,
      smul_comm c]

lemma cechDelta_apply {ι : Type*} (U : ι → Opens X) {p k : ℕ}
    (φ : LocalCechForm I U p k) (α : Fin (p + 2) → ι) :
    cechDelta U φ α =
      ∑ i : Fin (p + 2),
        ((-1 : ℂ) ^ (i : ℕ)) •
          restrictLocalForm U α (Fin.succAbove i) (φ (α ∘ Fin.succAbove i)) := by
  rfl

/-- Pointwise evaluation of a finite sum of `SmoothForm`s. -/
lemma smoothForm_sum_apply {W : Opens X} {k : ℕ} {κ : Type*} (s : Finset κ)
    (f : κ → SmoothForm I W ℂ k) (x : W) (v : Fin k → TangentSpace I x) :
    (∑ i ∈ s, f i).1 x v = ∑ i ∈ s, (f i).1 x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, SmoothForm.add_toRoughForm, Pi.add_apply,
      ContinuousAlternatingMap.add_apply, ih]

/-- Pointwise evaluation of `(cechDelta U φ α).1 x v` as an alternating sum. -/
lemma cechDelta_eval_apply {ι : Type*} (U : ι → Opens X) {p k : ℕ}
    (φ : LocalCechForm I U p k) (α : Fin (p + 2) → ι)
    (x : interOpen U α) (v : Fin k → TangentSpace I x) :
    (cechDelta U φ α).1 x v =
      ∑ i : Fin (p + 2), ((-1 : ℂ) ^ (i : ℕ)) *
        (φ (α ∘ Fin.succAbove i)).1 ⟨x.1, interOpen_le_comp U α (Fin.succAbove i) x.2⟩ v := by
  rw [cechDelta_apply, smoothForm_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, restrictLocalForm_apply]

private lemma sum_alt_two (a : Fin 2 → ℂ) :
    ∑ i : Fin 2, (-1 : ℂ) ^ (i : ℕ) * a i = a 0 - a 1 := by
  rw [Fin.sum_univ_two]; norm_num; ring

private lemma sum_alt_three (a : Fin 3 → ℂ) :
    ∑ i : Fin 3, (-1 : ℂ) ^ (i : ℕ) * a i = a 0 - a 1 + a 2 := by
  rw [Fin.sum_univ_three]; norm_num; ring

private lemma sum_alt_four (a : Fin 4 → ℂ) :
    ∑ i : Fin 4, (-1 : ℂ) ^ (i : ℕ) * a i = a 0 - a 1 + a 2 - a 3 := by
  rw [Fin.sum_univ_four]; norm_num; ring

lemma sum_alt_smul_two {M : Type*} [AddCommGroup M] [Module ℂ M] (a : Fin 2 → M) :
    ∑ i : Fin 2, (-1 : ℂ) ^ (i : ℕ) • a i = a 0 - a 1 := by
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul]
  abel

lemma sum_alt_smul_three {M : Type*} [AddCommGroup M] [Module ℂ M] (a : Fin 3 → M) :
    ∑ i : Fin 3, (-1 : ℂ) ^ (i : ℕ) • a i = a 0 - a 1 + a 2 := by
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    Fin.val_two, neg_one_sq]
  abel

lemma sum_alt_smul_four {M : Type*} [AddCommGroup M] [Module ℂ M] (a : Fin 4 → M) :
    ∑ i : Fin 4, (-1 : ℂ) ^ (i : ℕ) • a i = a 0 - a 1 + a 2 - a 3 := by
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    Fin.val_two, neg_one_sq, show (3 : Fin 4).val = 3 from rfl,
    show (-1 : ℂ) ^ (3 : ℕ) = -1 by norm_num]
  abel

lemma sum_alt_smul_five {M : Type*} [AddCommGroup M] [Module ℂ M] (a : Fin 5 → M) :
    ∑ i : Fin 5, (-1 : ℂ) ^ (i : ℕ) • a i = a 0 - a 1 + a 2 - a 3 + a 4 := by
  rw [Fin.sum_univ_five]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    Fin.val_two, neg_one_sq, show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
    show (-1 : ℂ) ^ (3 : ℕ) = -1 by norm_num, show (-1 : ℂ) ^ (4 : ℕ) = 1 by norm_num]
  abel

lemma sum_alt_smul_six {M : Type*} [AddCommGroup M] [Module ℂ M] (a : Fin 6 → M) :
    ∑ i : Fin 6, (-1 : ℂ) ^ (i : ℕ) • a i = a 0 - a 1 + a 2 - a 3 + a 4 - a 5 := by
  rw [Fin.sum_univ_six]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    Fin.val_two, neg_one_sq, show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
    show (5 : Fin 6).val = 5 from rfl, show (-1 : ℂ) ^ (3 : ℕ) = -1 by norm_num,
    show (-1 : ℂ) ^ (4 : ℕ) = 1 by norm_num, show (-1 : ℂ) ^ (5 : ℕ) = -1 by norm_num]
  abel

lemma sum_alt_smul_seven {M : Type*} [AddCommGroup M] [Module ℂ M] (a : Fin 7 → M) :
    ∑ i : Fin 7, (-1 : ℂ) ^ (i : ℕ) • a i = a 0 - a 1 + a 2 - a 3 + a 4 - a 5 + a 6 := by
  rw [Fin.sum_univ_seven]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    Fin.val_two, neg_one_sq, show (3 : Fin 7).val = 3 from rfl, show (4 : Fin 7).val = 4 from rfl,
    show (5 : Fin 7).val = 5 from rfl, show (6 : Fin 7).val = 6 from rfl,
    show (-1 : ℂ) ^ (3 : ℕ) = -1 by norm_num, show (-1 : ℂ) ^ (4 : ℕ) = 1 by norm_num,
    show (-1 : ℂ) ^ (5 : ℕ) = -1 by norm_num, show (-1 : ℂ) ^ (6 : ℕ) = 1 by norm_num]
  abel

lemma sum_alt_smul_eight {M : Type*} [AddCommGroup M] [Module ℂ M] (a : Fin 8 → M) :
    ∑ i : Fin 8, (-1 : ℂ) ^ (i : ℕ) • a i =
      a 0 - a 1 + a 2 - a 3 + a 4 - a 5 + a 6 - a 7 := by
  rw [Fin.sum_univ_eight]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    Fin.val_two, neg_one_sq, show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl, show (-1 : ℂ) ^ (3 : ℕ) = -1 by norm_num,
    show (-1 : ℂ) ^ (4 : ℕ) = 1 by norm_num, show (-1 : ℂ) ^ (5 : ℕ) = -1 by norm_num,
    show (-1 : ℂ) ^ (6 : ℕ) = 1 by norm_num, show (-1 : ℂ) ^ (7 : ℕ) = -1 by norm_num]
  abel

lemma sum_alt_smul_nine {M : Type*} [AddCommGroup M] [Module ℂ M] (a : Fin 9 → M) :
    ∑ i : Fin 9, (-1 : ℂ) ^ (i : ℕ) • a i =
      a 0 - a 1 + a 2 - a 3 + a 4 - a 5 + a 6 - a 7 + a 8 := by
  rw [Fin.sum_univ_succ]
  have h8 : (∑ i : Fin 8, (-1 : ℂ) ^ (i.succ : ℕ) • a i.succ) =
      -(∑ i : Fin 8, (-1 : ℂ) ^ (i : ℕ) • a i.succ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_smul]
  rw [h8, sum_alt_smul_eight]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 8).succ = (3 : Fin 9) from rfl, show (3 : Fin 8).succ = (4 : Fin 9) from rfl,
    show (4 : Fin 8).succ = (5 : Fin 9) from rfl, show (5 : Fin 8).succ = (6 : Fin 9) from rfl,
    show (6 : Fin 8).succ = (7 : Fin 9) from rfl, show (7 : Fin 8).succ = (8 : Fin 9) from rfl]
  abel

lemma eval_succAbove_eq {ι : Type*} {U : ι → Opens X} {p k : ℕ}
    (φ : LocalCechForm I U p k) {α : Fin (p + 2) → ι} (i : Fin (p + 2))
    {γ : Fin (p + 1) → ι} (x : interOpen U α) (hx : (x : X) ∈ interOpen U γ)
    (v : Fin k → TangentSpace I x) (h : α ∘ Fin.succAbove i = γ) :
    (φ (α ∘ Fin.succAbove i)).1 ⟨x.1, interOpen_le_comp U α (Fin.succAbove i) x.2⟩ v =
      (φ γ).1 ⟨x.1, hx⟩ v := by
  subst h; rfl

lemma cechDelta_eval_two {ι : Type*} (U : ι → Opens X) {k : ℕ}
    (φ : LocalCechForm I U 0 k) (β : Fin 2 → ι)
    (x : interOpen U β) (v : Fin k → TangentSpace I x) :
    (cechDelta U φ β).1 x v =
      (φ ![β 1]).1 ⟨x.1, interOpen_le_one U β 1 x.2⟩ v -
      (φ ![β 0]).1 ⟨x.1, interOpen_le_one U β 0 x.2⟩ v := by
  rw [cechDelta_eval_apply, sum_alt_two]
  refine congrArg₂ (· - ·) ?_ ?_
  · exact eval_succAbove_eq φ 0 x _ v (by ext j; fin_cases j; rfl)
  · exact eval_succAbove_eq φ 1 x _ v (by ext j; fin_cases j; rfl)

lemma cechDelta_eval_three {ι : Type*} (U : ι → Opens X) {k : ℕ}
    (φ : LocalCechForm I U 1 k) (β : Fin 3 → ι)
    (x : interOpen U β) (v : Fin k → TangentSpace I x) :
    (cechDelta U φ β).1 x v =
      (φ ![β 1, β 2]).1 ⟨x.1, interOpen_le_two U β 1 2 x.2⟩ v -
      (φ ![β 0, β 2]).1 ⟨x.1, interOpen_le_two U β 0 2 x.2⟩ v +
      (φ ![β 0, β 1]).1 ⟨x.1, interOpen_le_two U β 0 1 x.2⟩ v := by
  rw [cechDelta_eval_apply, sum_alt_three]
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_
  · exact eval_succAbove_eq φ 0 x _ v (by ext j; fin_cases j <;> rfl)
  · exact eval_succAbove_eq φ 1 x _ v (by ext j; fin_cases j <;> rfl)
  · exact eval_succAbove_eq φ 2 x _ v (by ext j; fin_cases j <;> rfl)

lemma cechDelta_eval_four {ι : Type*} (U : ι → Opens X) {k : ℕ}
    (φ : LocalCechForm I U 2 k) (β : Fin 4 → ι)
    (x : interOpen U β) (v : Fin k → TangentSpace I x) :
    (cechDelta U φ β).1 x v =
      (φ ![β 1, β 2, β 3]).1 ⟨x.1, interOpen_le_three U β 1 2 3 x.2⟩ v -
      (φ ![β 0, β 2, β 3]).1 ⟨x.1, interOpen_le_three U β 0 2 3 x.2⟩ v +
      (φ ![β 0, β 1, β 3]).1 ⟨x.1, interOpen_le_three U β 0 1 3 x.2⟩ v -
      (φ ![β 0, β 1, β 2]).1 ⟨x.1, interOpen_le_three U β 0 1 2 x.2⟩ v := by
  rw [cechDelta_eval_apply, sum_alt_four]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_) ?_
  · exact eval_succAbove_eq φ 0 x _ v (by ext j; fin_cases j <;> rfl)
  · exact eval_succAbove_eq φ 1 x _ v (by ext j; fin_cases j <;> rfl)
  · exact eval_succAbove_eq φ 2 x _ v (by ext j; fin_cases j <;> rfl)
  · exact eval_succAbove_eq φ 3 x _ v (by ext j; fin_cases j <;> rfl)

/-- Exterior derivative commutes with the Čech coboundary: `d(δω) = δ(dω)`. -/
theorem mextDerivₗ_cechDelta {ι : Type*} (U : ι → Opens X) {p k : ℕ}
    (φ : LocalCechForm I U p k) (α : Fin (p + 2) → ι) :
    mextDerivₗ I k (cechDelta U φ α) =
      cechDelta U (fun β ↦ mextDerivₗ I k (φ β)) α := by
  simp only [cechDelta_apply, map_sum, SmoothForm.mextDerivₗ_smul, mextDerivₗ_restrictLocalForm]

/-- **Nilpotency `δ² = 0` of the Čech coboundary** on local smooth differential forms. -/
theorem cechDelta_cechDelta {ι : Type*} (U : ι → Opens X) {p k : ℕ}
    (φ : LocalCechForm I U p k) :
    cechDelta U (cechDelta U φ) = 0 := by
  funext α
  simp only [cechDelta_apply, restrictLocalForm_sum, restrictLocalForm_smul,
    ← restrictLocalForm_comp, Finset.smul_sum, smul_smul, Pi.zero_apply]
  let term : Fin (p + 2) → Fin (p + 3) → SmoothForm I (interOpen U α) ℂ k := fun j i ↦
    ((-1 : ℂ) ^ (i : ℕ) * (-1 : ℂ) ^ (j : ℕ)) •
      restrictLocalForm U α (Fin.succAbove i ∘ Fin.succAbove j)
        (φ ((α ∘ Fin.succAbove i) ∘ Fin.succAbove j))
  let S₁ := (Finset.univ : Finset (Fin (p + 2))).sigma
    (fun j ↦ Finset.univ.filter (fun i : Fin (p + 3) ↦ i ≤ j.castSucc))
  let S₂ := (Finset.univ : Finset (Fin (p + 2))).sigma
    (fun j ↦ Finset.univ.filter (fun i : Fin (p + 3) ↦ ¬ i ≤ j.castSucc))
  have hsplit :
      (∑ j : Fin (p + 2), ∑ i : Fin (p + 3), term j i) =
        (∑ x ∈ S₁, term x.1 x.2) + (∑ y ∈ S₂, term y.1 y.2) := by
    rw [← Finset.sum_sigma', ← Finset.sum_sigma', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hbij : (∑ x ∈ S₁, term x.1 x.2) = -(∑ y ∈ S₂, term y.1 y.2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun x (hx : x ∈ S₁) ↦
        (⟨⟨(x.2 : ℕ), by
            have hle : (x.2 : ℕ) ≤ (x.1 : ℕ) :=
              (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
            omega⟩,
         x.1.succ⟩ : Σ _ : Fin (p + 2), Fin (p + 3))) ?_ ?_ ?_ ?_
    · intro x hx
      have hle : (x.2 : ℕ) ≤ (x.1 : ℕ) :=
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, Fin.val_succ]; omega
    · intro x _ y _ hxy
      have h1 : (x.2 : ℕ) = (y.2 : ℕ) :=
        congrArg (fun z : Σ _ : Fin (p + 2), Fin (p + 3) ↦ (z.1 : ℕ)) hxy
      have h2 : x.1.succ = y.1.succ := congrArg Sigma.snd hxy
      have hx1 : x.1 = y.1 := Fin.succ_injective _ h2
      have hx2 : x.2 = y.2 := Fin.ext h1
      cases x; cases y; simp only at hx1 hx2; subst hx1; subst hx2; rfl
    · intro y hy
      have hgt : ¬ y.2 ≤ y.1.castSucc :=
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2).2
      simp only [Fin.le_iff_val_le_val, Fin.val_castSucc, not_le] at hgt
      obtain ⟨j', hj'⟩ :=
        Fin.exists_succ_eq_of_ne_zero (Fin.pos_iff_ne_zero.mp (by omega : 0 < (y.2 : ℕ)))
      refine ⟨⟨j', y.1.castSucc⟩, ?_, ?_⟩
      · refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simp only [Fin.le_iff_val_le_val, Fin.val_castSucc]
        have hjv : (j' : ℕ) + 1 = (y.2 : ℕ) := congrArg Fin.val hj'
        omega
      · cases y with
        | mk y1 y2 =>
          simp only [Sigma.mk.inj_iff, Fin.val_castSucc, Fin.eta, true_and]
          exact heq_of_eq hj'
    · intro x hx
      have hle : x.2 ≤ x.1.castSucc :=
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
      simp only [Fin.le_iff_val_le_val, Fin.val_castSucc] at hle
      let z : Fin (p + 2) := ⟨(x.2 : ℕ), by omega⟩
      have hface : Fin.succAbove x.2 ∘ Fin.succAbove x.1 =
          Fin.succAbove x.1.succ ∘ Fin.succAbove z := by
        funext r
        apply Fin.ext
        simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, z] at * <;> omega
      have hsign : (-1 : ℂ) ^ (x.2 : ℕ) * (-1 : ℂ) ^ (x.1 : ℕ) =
          -((-1 : ℂ) ^ (x.1.succ : ℕ) * (-1 : ℂ) ^ (z : ℕ)) := by
        simp only [z, Fin.val_succ, pow_succ]; ring
      dsimp only [term]
      rw [hsign, neg_smul]
      congr 2
      apply Subtype.ext; funext pt; ext v
      rw [restrictLocalForm_apply, restrictLocalForm_apply]
      have hcomp_α : (α ∘ Fin.succAbove x.2) ∘ Fin.succAbove x.1 =
          (α ∘ Fin.succAbove x.1.succ) ∘ Fin.succAbove z := by
        rw [Function.comp_assoc, hface, ← Function.comp_assoc]
      have hval : ∀ {γ₁ γ₂ : Fin (p + 1) → ι} (hγ : γ₁ = γ₂)
          (h1 : (pt : X) ∈ interOpen U γ₁) (h2 : (pt : X) ∈ interOpen U γ₂),
          (φ γ₁).1 ⟨pt.1, h1⟩ v = (φ γ₂).1 ⟨pt.1, h2⟩ v := by
        intro _ _ hγ _ _; subst hγ; rfl
      exact hval hcomp_α _ _
  calc
    (∑ i : Fin (p + 3), ∑ j : Fin (p + 2), term j i)
      = (∑ j : Fin (p + 2), ∑ i : Fin (p + 3), term j i) := Finset.sum_comm
    _ = (∑ x ∈ S₁, term x.1 x.2) + (∑ y ∈ S₂, term y.1 y.2) := hsplit
    _ = 0 := by rw [hbij, neg_add_cancel]

/-- Discrete integer Čech coboundary
`(δc)_{α₀⋯α_{p+1}} = ∑_{i=0}^{p+1} (-1)^i c_{α₀⋯\hat{α}_i⋯α_{p+1}}`. -/
def intCechDelta {ι : Type*} {p : ℕ} (c : (Fin (p + 1) → ι) → ℤ) (α : Fin (p + 2) → ι) : ℤ :=
  ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) * c (α ∘ Fin.succAbove i)

lemma intCechDelta_apply {ι : Type*} {p : ℕ} (c : (Fin (p + 1) → ι) → ℤ) (α : Fin (p + 2) → ι) :
    intCechDelta c α =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) * c (α ∘ Fin.succAbove i) := by
  rfl

/-- Čech coboundary of constant integer-valued `0`-forms agrees with `intCechDelta`. -/
lemma cechDelta_constOpenForm {ι : Type*} (U : ι → Opens X) {p : ℕ}
    (c : (Fin (p + 1) → ι) → ℤ) (α : Fin (p + 2) → ι) :
    cechDelta U (fun β ↦ constOpenForm (I := I) (interOpen U β) (c β : ℂ)) α =
      constOpenForm (I := I) (interOpen U α) (intCechDelta c α : ℂ) := by
  apply Subtype.ext; funext x; ext v
  rw [cechDelta_eval_apply, constOpenForm_apply, intCechDelta_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  exact constOpenForm_apply (interOpen U (α ∘ Fin.succAbove i)) (c (α ∘ Fin.succAbove i) : ℂ)
    ⟨x.1, interOpen_le_comp U α (Fin.succAbove i) x.2⟩ v

end CechDeRhamCoboundary

/-! ### Deligne–Beilinson $2$- and $3$-cocycles (`main.tex` L1464–1496) -/

section TwoPiIValued

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- Predicate that a local `0`-form takes values in `ℤ(1) = 2πi ℤ` (`main.tex` L1472). -/
def IsTwoPiIValued {W : Opens X} (φ : SmoothForm I W ℂ 0) : Prop :=
  ∀ x : W, ∃ k : ℤ, φ.1 x 0 = 2 * Real.pi * Complex.I * (k : ℂ)

lemma isTwoPiIValued_iff {W : Opens X} (φ : SmoothForm I W ℂ 0) :
    IsTwoPiIValued φ ↔ ∀ x : W, ∃ k : ℤ, φ.1 x 0 = 2 * Real.pi * Complex.I * (k : ℂ) := by
  rfl

/-- On any nonempty preconnected open set `W`, a smooth `0`-form taking values in the discrete
lattice `2πi ℤ` is globally constant (`constOpenForm W (2πi k)`). -/
theorem IsTwoPiIValued.eq_constOpenForm_of_isPreconnected {W : Opens X}
    (hconn : IsPreconnected (W : Set X)) (hne : Nonempty W)
    {φ : SmoothForm I W ℂ 0} (hval : IsTwoPiIValued φ) :
    ∃ k : ℤ, φ = constOpenForm W (2 * Real.pi * Complex.I * (k : ℂ)) := by
  have : PreconnectedSpace W := Subtype.preconnectedSpace hconn
  obtain ⟨x₀⟩ := hne
  obtain ⟨k₀, hk₀⟩ := hval x₀
  let c₀ : ℂ := 2 * Real.pi * Complex.I * (k₀ : ℂ)
  let S : Set W := {x : W | φ.1 x 0 = c₀}
  have hof : φ.1 = RoughForm.ofFunction I (fun x : W ↦ φ.1 x 0) := by
    funext x; ext v
    rw [RoughForm.ofFunction_apply, Subsingleton.elim v 0]
  have hcont : Continuous (fun x : W ↦ φ.1 x 0) :=
    (TauCeti.isSmoothForm_ofFunction_iff.mp (hof ▸ φ.isSmoothForm)).continuous
  have hS_closed : IsClosed S := isClosed_singleton.preimage hcont
  have hS_eq_ball : S = {x : W | ‖φ.1 x 0 - c₀‖ < 2 * Real.pi} := by
    ext x
    simp only [S, Set.mem_ofPred]
    constructor
    · intro hx; rw [hx, sub_self, norm_zero]; linarith [Real.pi_pos]
    · intro hlt
      obtain ⟨k, hk⟩ := hval x
      rw [hk] at hlt ⊢
      have hdiff : 2 * Real.pi * Complex.I * (k : ℂ) - c₀ =
          2 * Real.pi * Complex.I * ((k - k₀ : ℤ) : ℂ) := by
        dsimp only [c₀]; push_cast; ring
      rw [hdiff, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
        Complex.norm_intCast] at hlt
      have habs_r : (|(k - k₀ : ℤ)| : ℝ) < 1 := by
        have hpos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
        nlinarith
      have habs : |(k - k₀ : ℤ)| < 1 := by exact_mod_cast habs_r
      have hbounds : -1 < k - k₀ ∧ k - k₀ < 1 := abs_lt.mp habs
      have hk_eq : k = k₀ := by omega
      rw [hk_eq]
  have hS_open : IsOpen S := by
    rw [hS_eq_ball]
    exact isOpen_lt (hcont.sub continuous_const).norm continuous_const
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨x₀, hk₀⟩
  refine ⟨k₀, ?_⟩
  apply Subtype.ext; funext x; ext v
  have hv : v = 0 := Subsingleton.elim v 0
  subst hv
  have hxS : x ∈ S := hS_univ ▸ Set.mem_univ x
  simpa [S, c₀, constOpenForm_apply] using hxS

end TwoPiIValued

/-- Čech–Deligne–Beilinson $2$-cocycle representing an isomorphism class in
`H^2_{\mathrm{DB}}(X, \mathbb{Z}(1))` (`main.tex` L1465–1473, `\eqref{41}`–`\eqref{42}`):
`(\{\mathbb{A}_\alpha\}, \{\Gamma_{\alpha\beta}\}, \{\Upsilon_{\alpha\beta\gamma}\})`
with `\mathbb{A}_\beta - \mathbb{A}_\alpha = d\Gamma_{\alpha\beta}`,
`\Gamma_{\beta\gamma} - \Gamma_{\alpha\gamma} + \Gamma_{\alpha\beta} = \Upsilon`,
`\delta\Upsilon = 0`, and `\Upsilon_{\alpha\beta\gamma} \in 2\pi\sqrt{-1}\mathbb{Z}`. -/
structure DB2Cocycle {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {ι : Type*}
    (I : ModelWithCorners ℝ E H) {X : Type*}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] (U : ι → Opens X) where
  /-- Local connection $1$-forms `\{\mathbb{A}_\alpha\}_{\alpha \in I}` (`main.tex` L1465). -/
  conn : LocalCechForm I U 0 1
  /-- Local transition $0$-forms `\{\Gamma_{\alpha\beta}\}` (`main.tex` L1465). -/
  trans : LocalCechForm I U 1 0
  /-- Čech $2$-cocycle `\{\Upsilon_{\alpha\beta\gamma}\}` in `2πi ℤ` (`main.tex` L1465). -/
  cocyc : LocalCechForm I U 2 0
  /-- `\eqref{41}` (L1468): `\mathbb{A}_\beta - \mathbb{A}_\alpha = d\Gamma_{\alpha\beta}`. -/
  d_trans : ∀ α : Fin 2 → ι, mextDerivₗ I 0 (trans α) = cechDelta U conn α
  /-- `\eqref{42}` (`main.tex` L1469): `\delta\Gamma = \Upsilon`. -/
  delta_trans : cechDelta U trans = cocyc
  /-- `main.tex` L1470: `\delta\Upsilon = 0`. -/
  delta_cocyc : cechDelta U cocyc = 0
  /-- Integrality `\Upsilon_{\alpha\beta\gamma} \in 2\pi\sqrt{-1}\mathbb{Z}` (L1472). -/
  cocyc_integral : ∀ α : Fin 3 → ι, IsTwoPiIValued (cocyc α)

/-- Čech–Deligne–Beilinson $3$-cocycle representing
`\varphi \in H^3_{\mathrm{DB}}(X, \mathbb{Z}(1))` (`main.tex` L1484–1495):
`(\{\chi_{\alpha\beta}\}, \{\tau_{\alpha\beta\gamma}\}, \{2\pi\sqrt{-1}\theta\})`. -/
structure DB3Cocycle {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {ι : Type*}
    (I : ModelWithCorners ℝ E H) {X : Type*}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] (U : ι → Opens X) where
  /-- Local $1$-forms `\{\chi_{\alpha\beta}\}` (`main.tex` L1484). -/
  oneForm : LocalCechForm I U 1 1
  /-- Local $0$-forms `\{\tau_{\alpha\beta\gamma}\}` (`main.tex` L1484). -/
  zeroForm : LocalCechForm I U 2 0
  /-- Integral Čech $3$-cocycle `\{\theta_{\alpha\beta\gamma\eta}\}` (`main.tex` L1484–1490). -/
  intCocyc : (Fin 4 → ι) → ℤ
  /-- Čech cocycle condition `\delta\theta = 0` (`main.tex` L1488). -/
  delta_intCocyc : intCechDelta intCocyc = 0
  /-- Čech–Deligne relation `\delta\tau = -2\pi\sqrt{-1}\theta` (`main.tex` L1494). -/
  delta_zeroForm : ∀ α : Fin 4 → ι,
    cechDelta U zeroForm α =
      constOpenForm (interOpen U α) (-(2 * Real.pi * Complex.I * (intCocyc α : ℂ)))
  /-- Čech–Deligne relation `\delta\chi = -d\tau` (`main.tex` L1493). -/
  delta_oneForm : ∀ α : Fin 3 → ι,
    cechDelta U oneForm α = -mextDerivₗ I 0 (zeroForm α)

section DeligneBeilinsonCocycles

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- $U(1)$-principal bundle transition function `g_{\alpha\beta}(x) = e^{-\Gamma_{\alpha\beta}(x)}`
on `U_\alpha \cap U_\beta` (`main.tex` L1473). -/
def transitionMap {ι : Type*} {U : ι → Opens X} (C : DB2Cocycle I U) (α β : ι)
    (x : interOpen U ![α, β]) : ℂ :=
  Complex.exp (-(C.trans ![α, β]).1 x 0)

lemma transitionMap_def {ι : Type*} {U : ι → Opens X} (C : DB2Cocycle I U) (α β : ι)
    (x : interOpen U ![α, β]) :
    transitionMap C α β x = Complex.exp (-(C.trans ![α, β]).1 x 0) := by
  rfl

/-- When `\Gamma_{\alpha\beta} = -2\pi\sqrt{-1}\Lambda_{\alpha\beta}` is purely imaginary
(`main.tex` L1473), the transition function `g_{\alpha\beta}` has unit modulus
`‖g_{\alpha\beta}(x)‖ = 1`. -/
theorem norm_transitionMap_eq_one {ι : Type*} {U : ι → Opens X} (C : DB2Cocycle I U)
    (α β : ι) (x : interOpen U ![α, β]) (hre : ((C.trans ![α, β]).1 x 0).re = 0) :
    ‖transitionMap C α β x‖ = 1 := by
  rw [transitionMap, Complex.norm_exp, Complex.neg_re, hre, neg_zero, Real.exp_zero]

/-- **Transition-function cocycle condition (`main.tex` L1473)**: on
`U_\alpha \cap U_\beta \cap U_\gamma`, `g_{\alpha\beta} * g_{\beta\gamma} = g_{\alpha\gamma}`
follows from `\eqref{42}` and `e^{-2\pi\sqrt{-1} k} = 1`. -/
theorem transitionMap_cocycle {ι : Type*} {U : ι → Opens X} (C : DB2Cocycle I U)
    (α β γ : ι) (x : interOpen U ![α, β, γ]) :
    transitionMap C α β ⟨x.1, interOpen_le_two U ![α, β, γ] 0 1 x.2⟩ *
    transitionMap C β γ ⟨x.1, interOpen_le_two U ![α, β, γ] 1 2 x.2⟩ =
    transitionMap C α γ ⟨x.1, interOpen_le_two U ![α, β, γ] 0 2 x.2⟩ := by
  have h42 := congrFun (congrArg DFunLike.coe
    (congrFun (congrArg Subtype.val (congrFun C.delta_trans ![α, β, γ])) x)) 0
  rw [cechDelta_eval_three] at h42
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h42
  obtain ⟨k, hk⟩ := C.cocyc_integral ![α, β, γ] x
  rw [hk] at h42
  change (C.trans ![β, γ]).1 ⟨x.1, interOpen_le_two U ![α, β, γ] 1 2 x.2⟩ 0 -
      (C.trans ![α, γ]).1 ⟨x.1, interOpen_le_two U ![α, β, γ] 0 2 x.2⟩ 0 +
      (C.trans ![α, β]).1 ⟨x.1, interOpen_le_two U ![α, β, γ] 0 1 x.2⟩ 0 =
    2 * Real.pi * Complex.I * (k : ℂ) at h42
  dsimp only [transitionMap]
  rw [← Complex.exp_add]
  have hexp_eq :
      -(C.trans ![α, β]).1 ⟨x.1, interOpen_le_two U ![α, β, γ] 0 1 x.2⟩ 0 +
        -(C.trans ![β, γ]).1 ⟨x.1, interOpen_le_two U ![α, β, γ] 1 2 x.2⟩ 0 =
        -(C.trans ![α, γ]).1 ⟨x.1, interOpen_le_two U ![α, β, γ] 0 2 x.2⟩ 0 +
          (-k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; linear_combination -h42
  rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private def cutExtendDeriv {ι : Type*} (U : ι → Opens X)
    (ξ : ι → C^∞⟮I, X; ℝ⟯) (hξ_supp : ∀ γ : ι, _root_.tsupport (ξ γ) ⊆ (U γ : Set X))
    (τ : LocalCechForm I U 2 0) (β : Fin 2 → ι) (γ : ι) :
    SmoothForm I (interOpen U β) ℂ 1 :=
  let W := interOpen U β
  let U' := interOpen U ![β 0, β 1, γ]
  have hUW : U' ≤ W := le_iInf fun j ↦ by
    fin_cases j
    · exact iInf_le (fun i ↦ U (![β 0, β 1, γ] i)) 0
    · exact iInf_le (fun i ↦ U (![β 0, β 1, γ] i)) 1
  let g : W → ℝ := fun x ↦ ξ γ x.1
  have hg : ContMDiff I 𝓘(ℝ) ∞ g := (ξ γ).contMDiff.comp contMDiff_subtype_val
  have hzero : ∀ x : W, (x : X) ∉ U' → ∀ᶠ y in 𝓝 x, g y = 0 := by
    intro x hxU'
    have hxγ : (x : X) ∉ U γ := by
      intro hxγ
      exact hxU' (mem_interOpen_vecCons (mem_interOpen_iff.mp x.2 0)
        (mem_interOpen_vecCons (mem_interOpen_iff.mp x.2 1) (mem_interOpen_vecSingle hxγ)))
    have hxsupp : (x : X) ∉ _root_.tsupport (ξ γ) := fun hs ↦ hxγ (hξ_supp γ hs)
    have hev : ∀ᶠ z in 𝓝 (x : X), ξ γ z = 0 := by
      filter_upwards [(_root_.isClosed_tsupport (ξ γ)).isOpen_compl.mem_nhds hxsupp] with z hz
      exact _root_.image_eq_zero_of_notMem_tsupport hz
    exact continuous_subtype_val.continuousAt.tendsto.eventually hev
  ⟨RoughForm.extendByZero W
      (fun y : U' ↦ g (Opens.inclusion hUW y) • (mextDerivₗ I 0 (τ ![β 0, β 1, γ])).1 y),
    ((mextDerivₗ I 0 (τ ![β 0, β 1, γ])).isSmoothForm.extendByZero_smul
      hUW hg hzero).mem_smoothBundleForms⟩

private lemma cutExtendDeriv_apply_of_mem {ι : Type*} (U : ι → Opens X)
    (ξ : ι → C^∞⟮I, X; ℝ⟯) (hξ_supp : ∀ γ : ι, _root_.tsupport (ξ γ) ⊆ (U γ : Set X))
    (τ : LocalCechForm I U 2 0) (β : Fin 2 → ι) (γ : ι)
    (x : interOpen U β) (hxγ : (x : X) ∈ U γ)
    (v : Fin 1 → TangentSpace I x) :
    have hxU' : (x : X) ∈ interOpen U ![β 0, β 1, γ] :=
      mem_interOpen_vecCons (mem_interOpen_iff.mp x.2 0)
        (mem_interOpen_vecCons (mem_interOpen_iff.mp x.2 1) (mem_interOpen_vecSingle hxγ))
    (cutExtendDeriv U ξ hξ_supp τ β γ).1 x v =
      (ξ γ x.1 : ℂ) * (mextDerivₗ I 0 (τ ![β 0, β 1, γ])).1 ⟨x.1, hxU'⟩ v := by
  intro hxU'
  dsimp only [cutExtendDeriv]
  rw [RoughForm.extendByZero_apply_of_mem _ hxU']
  change (ξ γ x.1) • (mextDerivₗ I 0 (τ ![β 0, β 1, γ])).1 ⟨x.1, hxU'⟩ v = _
  exact Complex.real_smul

private lemma cutExtendDeriv_apply_of_notMem {ι : Type*} (U : ι → Opens X)
    (ξ : ι → C^∞⟮I, X; ℝ⟯) (hξ_supp : ∀ γ : ι, _root_.tsupport (ξ γ) ⊆ (U γ : Set X))
    (τ : LocalCechForm I U 2 0) (β : Fin 2 → ι) (γ : ι)
    (x : interOpen U β) (hxγ : (x : X) ∉ U γ)
    (v : Fin 1 → TangentSpace I x) :
    (cutExtendDeriv U ξ hξ_supp τ β γ).1 x v = 0 := by
  have hxU' : (x : X) ∉ interOpen U ![β 0, β 1, γ] := fun h ↦
    hxγ (mem_interOpen_iff.mp h 2)
  dsimp only [cutExtendDeriv]
  rw [RoughForm.extendByZero_apply_of_notMem _ hxU']
  rfl

private def tauOfPartitionOfUnity {ι : Type*} [Fintype ι] (U : ι → Opens X)
    (θ : (Fin 4 → ι) → ℤ) (ξ : ι → C^∞⟮I, X; ℝ⟯) : LocalCechForm I U 2 0 := fun δ ↦
  (2 * Real.pi * Complex.I) •
    ∑ η : ι, (θ ![δ 0, δ 1, δ 2, η] : ℂ) •
      SmoothForm.mapCoeff Complex.ofRealCLM
        (SmoothForm.ofFunction ((ξ η).comp ⟨Subtype.val, contMDiff_subtype_val⟩))

private lemma delta_tauOfPartitionOfUnity {ι : Type*} [Fintype ι] (U : ι → Opens X)
    {θ : (Fin 4 → ι) → ℤ} (hθ : intCechDelta θ = 0)
    (ξ : ι → C^∞⟮I, X; ℝ⟯) (hξ_sum : ∀ x : X, ∑ η : ι, ξ η x = 1) (α : Fin 4 → ι) :
    cechDelta U (tauOfPartitionOfUnity U θ ξ) α =
      constOpenForm (interOpen U α) (-(2 * Real.pi * Complex.I * (θ α : ℂ))) := by
  apply Subtype.ext; funext x; ext v
  have hcocyc_η : ∀ η : ι,
      (θ ![α 1, α 2, α 3, η] : ℂ) - (θ ![α 0, α 2, α 3, η] : ℂ) +
      (θ ![α 0, α 1, α 3, η] : ℂ) - (θ ![α 0, α 1, α 2, η] : ℂ) =
      -(θ ![α 0, α 1, α 2, α 3] : ℂ) := by
    intro η
    have h4 := congrFun hθ ![α 0, α 1, α 2, α 3, η]
    rw [intCechDelta_apply, Fin.sum_univ_five] at h4
    have e0 : (![α 0, α 1, α 2, α 3, η] ∘ Fin.succAbove 0) = ![α 1, α 2, α 3, η] := by
      ext j; fin_cases j <;> rfl
    have e1 : (![α 0, α 1, α 2, α 3, η] ∘ Fin.succAbove 1) = ![α 0, α 2, α 3, η] := by
      ext j; fin_cases j <;> rfl
    have e2 : (![α 0, α 1, α 2, α 3, η] ∘ Fin.succAbove 2) = ![α 0, α 1, α 3, η] := by
      ext j; fin_cases j <;> rfl
    have e3 : (![α 0, α 1, α 2, α 3, η] ∘ Fin.succAbove 3) = ![α 0, α 1, α 2, η] := by
      ext j; fin_cases j <;> rfl
    have e4 : (![α 0, α 1, α 2, α 3, η] ∘ Fin.succAbove 4) = ![α 0, α 1, α 2, α 3] := by
      ext j; fin_cases j <;> rfl
    rw [e0, e1, e2, e3, e4] at h4
    norm_num at h4
    have h4c : ((θ ![α 1, α 2, α 3, η] + -θ ![α 0, α 2, α 3, η] +
        θ ![α 0, α 1, α 3, η] + -θ ![α 0, α 1, α 2, η] +
        θ ![α 0, α 1, α 2, α 3] : ℤ) : ℂ) = 0 := by exact_mod_cast h4
    push_cast at h4c; linear_combination h4c
  rw [cechDelta_eval_four, constOpenForm_apply]
  have htau : ∀ (δ : Fin 3 → ι) (y : interOpen U δ) (w : Fin 0 → TangentSpace I y),
      (tauOfPartitionOfUnity U θ ξ δ).1 y w =
        2 * Real.pi * Complex.I * ∑ η : ι, (θ ![δ 0, δ 1, δ 2, η] : ℂ) * (ξ η y.1 : ℂ) := by
    intro δ y w
    dsimp only [tauOfPartitionOfUnity]
    rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, smoothForm_sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.coe_ofFunction,
      RoughForm.ofFunction_apply]
    rfl
  have h1 := htau ![α 1, α 2, α 3] ⟨x.1, interOpen_le_three U α 1 2 3 x.2⟩ 0
  have h2 := htau ![α 0, α 2, α 3] ⟨x.1, interOpen_le_three U α 0 2 3 x.2⟩ 0
  have h3 := htau ![α 0, α 1, α 3] ⟨x.1, interOpen_le_three U α 0 1 3 x.2⟩ 0
  have h4 := htau ![α 0, α 1, α 2] ⟨x.1, interOpen_le_three U α 0 1 2 x.2⟩ 0
  have hv0 : v = 0 := Subsingleton.elim v 0
  subst hv0
  change (tauOfPartitionOfUnity U θ ξ ![α 1, α 2, α 3]).1
        ⟨x.1, interOpen_le_three U α 1 2 3 x.2⟩ 0 -
      (tauOfPartitionOfUnity U θ ξ ![α 0, α 2, α 3]).1
        ⟨x.1, interOpen_le_three U α 0 2 3 x.2⟩ 0 +
      (tauOfPartitionOfUnity U θ ξ ![α 0, α 1, α 3]).1
        ⟨x.1, interOpen_le_three U α 0 1 3 x.2⟩ 0 -
      (tauOfPartitionOfUnity U θ ξ ![α 0, α 1, α 2]).1
        ⟨x.1, interOpen_le_three U α 0 1 2 x.2⟩ 0 = _
  rw [h1, h2, h3, h4]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsum_step :
      (2 * ↑Real.pi * Complex.I * ∑ η : ι, (θ ![α 1, α 2, α 3, η] : ℂ) * (ξ η x.1 : ℂ) -
        2 * ↑Real.pi * Complex.I * ∑ η : ι, (θ ![α 0, α 2, α 3, η] : ℂ) * (ξ η x.1 : ℂ) +
        2 * ↑Real.pi * Complex.I * ∑ η : ι, (θ ![α 0, α 1, α 3, η] : ℂ) * (ξ η x.1 : ℂ) -
        2 * ↑Real.pi * Complex.I * ∑ η : ι, (θ ![α 0, α 1, α 2, η] : ℂ) * (ξ η x.1 : ℂ)) =
      2 * ↑Real.pi * Complex.I *
        ∑ η : ι,
          ((θ ![α 1, α 2, α 3, η] : ℂ) - (θ ![α 0, α 2, α 3, η] : ℂ) +
            (θ ![α 0, α 1, α 3, η] : ℂ) - (θ ![α 0, α 1, α 2, η] : ℂ)) * (ξ η x.1 : ℂ) := by
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
  rw [hsum_step]
  simp_rw [hcocyc_η, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hxi : (∑ η : ι, (ξ η x.1 : ℂ)) = 1 := by exact_mod_cast hξ_sum x.1
  have hα : ![α 0, α 1, α 2, α 3] = α := by ext j; fin_cases j <;> rfl
  rw [hxi, hα, mul_one]; ring

/-- **Partition-of-unity construction of a Deligne–Beilinson $3$-cocycle
(`main.tex` L1493–1496)**: given an integral Čech $3$-cocycle `\theta_{\alpha\beta\gamma\eta}`
(`\delta\theta = 0`) and a smooth partition of unity `\{\xi_\alpha\}_{\alpha \in I}`
(`\sum_\alpha \xi_\alpha = 1`, `\mathrm{supp}(\xi_\alpha) \subseteq U_\alpha`), the cochains
`\tau_{\alpha\beta\gamma} = 2\pi\sqrt{-1}\sum_\eta \theta_{\alpha\beta\gamma\eta}\xi_\eta` and
`\chi_{\alpha\beta} = -\sum_\gamma (d\tau_{\alpha\beta\gamma})\xi_\gamma` satisfy
`\delta\tau = -2\pi\sqrt{-1}\theta` and `\delta\chi = -d\tau`. -/
def db3CocycleOfPartitionOfUnity {ι : Type*} [Fintype ι] (U : ι → Opens X)
    (θ : (Fin 4 → ι) → ℤ) (hθ : intCechDelta θ = 0)
    (ξ : ι → C^∞⟮I, X; ℝ⟯) (hξ_sum : ∀ x : X, ∑ η : ι, ξ η x = 1)
    (hξ_supp : ∀ γ : ι, _root_.tsupport (ξ γ) ⊆ (U γ : Set X)) :
    DB3Cocycle I U where
  oneForm β := -∑ γ : ι, cutExtendDeriv U ξ hξ_supp (tauOfPartitionOfUnity U θ ξ) β γ
  zeroForm := tauOfPartitionOfUnity U θ ξ
  intCocyc := θ
  delta_intCocyc := hθ
  delta_zeroForm := delta_tauOfPartitionOfUnity U hθ ξ hξ_sum
  delta_oneForm α := by
    let τ := tauOfPartitionOfUnity U θ ξ
    have hδτ : ∀ γ : ι,
        mextDerivₗ I 0 (cechDelta U τ ![α 0, α 1, α 2, γ]) = 0 := by
      intro γ
      rw [delta_tauOfPartitionOfUnity U hθ ξ hξ_sum, mextDerivₗ_constOpenForm]
    apply Subtype.ext; funext x; ext v
    let x12 : interOpen U ![α 1, α 2] := ⟨x.1, interOpen_le_two U α 1 2 x.2⟩
    let x02 : interOpen U ![α 0, α 2] := ⟨x.1, interOpen_le_two U α 0 2 x.2⟩
    let x01 : interOpen U ![α 0, α 1] := ⟨x.1, interOpen_le_two U α 0 1 x.2⟩
    let v12 : Fin 1 → TangentSpace I x12 := v
    let v02 : Fin 1 → TangentSpace I x02 := v
    let v01 : Fin 1 → TangentSpace I x01 := v
    have hterm_γ : ∀ γ : ι,
        ((cutExtendDeriv U ξ hξ_supp τ ![α 1, α 2] γ).1 x12 v12 -
          (cutExtendDeriv U ξ hξ_supp τ ![α 0, α 2] γ).1 x02 v02 +
          (cutExtendDeriv U ξ hξ_supp τ ![α 0, α 1] γ).1 x01 v01) =
        (ξ γ x.1 : ℂ) * (mextDerivₗ I 0 (τ α)).1 x v := by
      intro γ
      by_cases hxγ : (x : X) ∈ U γ
      · have hx4 : (x : X) ∈ interOpen U ![α 0, α 1, α 2, γ] :=
          mem_interOpen_vecCons (mem_interOpen_iff.mp x.2 0)
            (mem_interOpen_vecCons (mem_interOpen_iff.mp x.2 1)
              (mem_interOpen_vecCons (mem_interOpen_iff.mp x.2 2) (mem_interOpen_vecSingle hxγ)))
        let x4 : interOpen U ![α 0, α 1, α 2, γ] := ⟨x.1, hx4⟩
        let v4 : Fin 1 → TangentSpace I x4 := v
        have hd4 : (cechDelta U (fun β ↦ mextDerivₗ I 0 (τ β)) ![α 0, α 1, α 2, γ]).1
            x4 v4 = 0 := by
          have h0 := congrFun (congrArg DFunLike.coe
            (congrFun (congrArg Subtype.val (hδτ γ)) x4)) v4
          rw [mextDerivₗ_cechDelta] at h0
          exact h0
        rw [cechDelta_eval_four] at hd4
        have h12γ : (x : X) ∈ interOpen U ![α 1, α 2, γ] :=
          mem_interOpen_vecCons (mem_interOpen_iff.mp x.2 1)
            (mem_interOpen_vecCons (mem_interOpen_iff.mp x.2 2) (mem_interOpen_vecSingle hxγ))
        have h02γ : (x : X) ∈ interOpen U ![α 0, α 2, γ] :=
          mem_interOpen_vecCons (mem_interOpen_iff.mp x.2 0)
            (mem_interOpen_vecCons (mem_interOpen_iff.mp x.2 2) (mem_interOpen_vecSingle hxγ))
        have h01γ : (x : X) ∈ interOpen U ![α 0, α 1, γ] :=
          mem_interOpen_vecCons (mem_interOpen_iff.mp x.2 0)
            (mem_interOpen_vecCons (mem_interOpen_iff.mp x.2 1) (mem_interOpen_vecSingle hxγ))
        have hα3 : ![α 0, α 1, α 2] = α := by ext j; fin_cases j <;> rfl
        have h_eq3 :
            (mextDerivₗ I 0 (τ ![α 0, α 1, α 2])).1
              ⟨x.1, interOpen_le_three U α 0 1 2 x.2⟩ v =
            (mextDerivₗ I 0 (τ α)).1 x v := by
          have hgen : ∀ (β₁ β₂ : Fin 3 → ι) (hβ : β₁ = β₂)
              (h1 : (x : X) ∈ interOpen U β₁) (h2 : (x : X) ∈ interOpen U β₂),
              (mextDerivₗ I 0 (τ β₁)).1 ⟨x.1, h1⟩ v =
                (mextDerivₗ I 0 (τ β₂)).1 ⟨x.1, h2⟩ v := by
            intro _ _ hβ _ _; subst hβ; rfl
          exact hgen ![α 0, α 1, α 2] α hα3 _ x.2
        have hd4' :
            (mextDerivₗ I 0 (τ ![α 1, α 2, γ])).1 ⟨x.1, h12γ⟩ v -
              (mextDerivₗ I 0 (τ ![α 0, α 2, γ])).1 ⟨x.1, h02γ⟩ v +
              (mextDerivₗ I 0 (τ ![α 0, α 1, γ])).1 ⟨x.1, h01γ⟩ v -
              (mextDerivₗ I 0 (τ α)).1 x v = 0 := by
          rw [← h_eq3]; exact hd4
        rw [cutExtendDeriv_apply_of_mem U ξ hξ_supp τ ![α 1, α 2] γ x12 hxγ v12,
          cutExtendDeriv_apply_of_mem U ξ hξ_supp τ ![α 0, α 2] γ x02 hxγ v02,
          cutExtendDeriv_apply_of_mem U ξ hξ_supp τ ![α 0, α 1] γ x01 hxγ v01]
        change (ξ γ x.1 : ℂ) * (mextDerivₗ I 0 (τ ![α 1, α 2, γ])).1 ⟨x.1, h12γ⟩ v -
            (ξ γ x.1 : ℂ) * (mextDerivₗ I 0 (τ ![α 0, α 2, γ])).1 ⟨x.1, h02γ⟩ v +
            (ξ γ x.1 : ℂ) * (mextDerivₗ I 0 (τ ![α 0, α 1, γ])).1 ⟨x.1, h01γ⟩ v =
          (ξ γ x.1 : ℂ) * (mextDerivₗ I 0 (τ α)).1 x v
        linear_combination (ξ γ x.1 : ℂ) * hd4'
      · have hξ0 : ξ γ x.1 = 0 := by
          by_contra hne
          exact hxγ (hξ_supp γ (subset_tsupport _ (Function.mem_support.mpr hne)))
        rw [cutExtendDeriv_apply_of_notMem U ξ hξ_supp τ ![α 1, α 2] γ x12 hxγ v12,
          cutExtendDeriv_apply_of_notMem U ξ hξ_supp τ ![α 0, α 2] γ x02 hxγ v02,
          cutExtendDeriv_apply_of_notMem U ξ hξ_supp τ ![α 0, α 1] γ x01 hxγ v01,
          hξ0]
        simp
    rw [cechDelta_eval_three]
    change (-∑ γ : ι, cutExtendDeriv U ξ hξ_supp τ ![α 1, α 2] γ).1 x12 v12 -
        (-∑ γ : ι, cutExtendDeriv U ξ hξ_supp τ ![α 0, α 2] γ).1 x02 v02 +
        (-∑ γ : ι, cutExtendDeriv U ξ hξ_supp τ ![α 0, α 1] γ).1 x01 v01 =
      -(mextDerivₗ I 0 (τ α)).1 x v
    simp only [SmoothForm.neg_toRoughForm, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
      smoothForm_sum_apply]
    have hrearr :
        -(∑ γ : ι, (cutExtendDeriv U ξ hξ_supp τ ![α 1, α 2] γ).1 x12 v12) -
          -(∑ γ : ι, (cutExtendDeriv U ξ hξ_supp τ ![α 0, α 2] γ).1 x02 v02) +
          -(∑ γ : ι, (cutExtendDeriv U ξ hξ_supp τ ![α 0, α 1] γ).1 x01 v01) =
        -(∑ γ : ι,
          ((cutExtendDeriv U ξ hξ_supp τ ![α 1, α 2] γ).1 x12 v12 -
            (cutExtendDeriv U ξ hξ_supp τ ![α 0, α 2] γ).1 x02 v02 +
            (cutExtendDeriv U ξ hξ_supp τ ![α 0, α 1] γ).1 x01 v01)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
    rw [hrearr]
    simp_rw [hterm_γ, ← Finset.sum_mul]
    have hxi : (∑ γ : ι, (ξ γ x.1 : ℂ)) = 1 := by exact_mod_cast hξ_sum x.1
    rw [hxi, one_mul]

end DeligneBeilinsonCocycles

/-! ### Dual polyhedral complex (`main.tex` L1499, L1510–1543) -/

/-- Čech-dual polyhedral decomposition `(\{\mathfrak{P}^{(8)}_{\alpha_0}\}, \dots,
\{\mathfrak{P}^{(0)}_{\alpha_0\cdots\alpha_8}\})` subordinate to an open cover `\mathcal{U}`
on an $8$-dimensional manifold `X = M \times S^1` (`main.tex` L1499, L1510–1543), satisfying
Stokes–Čech duality (`stokes_cech`) and integer-weighted point evaluation on $0$-chains
(`zeroChain_int`). -/
structure DualPolyhedralComplex {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {ι : Type*} [Fintype ι]
    (I : ModelWithCorners ℝ E H) {X : Type*}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] (U : ι → Opens X) where
  /-- Chain integration `ω ↦ ∫_{\mathfrak{P}^{(8-p)}_{\alpha_0\cdots\alpha_p}} \omega`. -/
  chainInt : ∀ (p : ℕ) (α : Fin (p + 1) → ι), SmoothForm I (interOpen U α) ℂ (8 - p) →ₗ[ℂ] ℂ
  /-- Stokes–Čech duality (`main.tex` L1510, L1534, L1537, L1540):
  `∑ ∫_{\mathfrak{P}^{(8-p)}} d\omega = ∑ ∫_{\mathfrak{P}^{(7-p)}} (\delta\omega)`. -/
  stokes_cech : ∀ (p : ℕ) (hp : p < 8) (φ : LocalCechForm I U p (7 - p)),
    ∑ α : Fin (p + 1) → ι,
      chainInt p α
        ((by omega : 7 - p + 1 = 8 - p) ▸ mextDerivₗ I (7 - p) (φ α)) =
    ∑ β : Fin (p + 2) → ι,
      chainInt (p + 1) β
        ((by omega : 7 - p = 8 - (p + 1)) ▸ cechDelta U φ β)
  /-- Every $0$-chain `\mathfrak{P}^{(0)}_{\alpha_0\cdots\alpha_8}` is a `ℤ`-linear combination of
  oriented points, so integrating any `0`-form taking values in `ℤ • c` lies in `ℤ • c`
  (`main.tex` L1541–1543). -/
  zeroChain_int : ∀ (α : Fin 9 → ι) (c : ℂ) (φ : SmoothForm I (interOpen U α) ℂ 0),
    (∀ x : interOpen U α, ∃ k : ℤ, φ.1 x 0 = (k : ℂ) * c) →
    ∃ k : ℤ, chainInt 8 α φ = (k : ℂ) * c

section DualPolyhedralLemmas

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- Integrating a constant `0`-form `c` over a $0$-chain lies in `ℤ • c`. -/
theorem DualPolyhedralComplex.zeroChain_const {ι : Type*} [Fintype ι] {U : ι → Opens X}
    (P : DualPolyhedralComplex I U) (α : Fin 9 → ι) (c : ℂ) :
    ∃ k : ℤ, P.chainInt 8 α (constOpenForm (interOpen U α) c) = (k : ℂ) * c :=
  P.zeroChain_int α c _ fun _ ↦ ⟨1, by simp [constOpenForm_apply]⟩

end DualPolyhedralLemmas

end Papers.arxiv_2102_05578
end
end
