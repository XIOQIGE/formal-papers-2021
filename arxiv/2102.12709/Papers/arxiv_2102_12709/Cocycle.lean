module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valeriy Bardakov, Mahender Singh, "A Wells
   type exact sequence for non-degenerate unitary solutions of the Yang--Baxter equation",
   arXiv:2102.12709, https://arxiv.org/abs/2102.12709. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12709.DynamicalCocycle

import Mathlib.Tactic.Abel

/-!
# Linear Cycle Set Cocycles, Coboundaries, and Cocycle Extensions

Formalization of Section 2.1 (definitions of 2-cocycles, 2-coboundaries, normalized cohomology
$\mathrm{H}_N^2(X; A)$, normalized 1-cocycles $\mathrm{Z}_N^1(X; A)$, Lemma 2.3 on the extension
$X \oplus_{f, g} A$, and Lemma 2.4 on brace 2-cocycles) of Bardakov--Singh, *A Wells type exact
sequence for non-degenerate unitary solutions of the Yang--Baxter equation*.

## Main declarations

- `Papers.arxiv_2102_12709.IsTwoCocycle`,
  `Papers.arxiv_2102_12709.IsNormalizedTwoCocycle`: 2-cocycle and normalized 2-cocycle
  conditions for a linear cycle set $X$ with coefficients in an abelian group $A$.
- `Papers.arxiv_2102_12709.Z2N`, `Papers.arxiv_2102_12709.coboundaryF`,
  `Papers.arxiv_2102_12709.coboundaryG`, `Papers.arxiv_2102_12709.B2N`,
  `Papers.arxiv_2102_12709.H2N`: abelian group of normalized 2-cocycles, subgroup of normalized
  2-coboundaries, and normalized second cohomology group $\mathrm{H}_N^2(X; A)$.
- `Papers.arxiv_2102_12709.IsOneCocycle`, `Papers.arxiv_2102_12709.Z1N`: group of normalized
  1-cocycles $\mathrm{Z}_N^1(X; A)$.
- `Papers.arxiv_2102_12709.CocycleExt`,
  `Papers.arxiv_2102_12709.isLinearCycleSet_cocycleExt_iff`,
  `Papers.arxiv_2102_12709.CocycleExt.instLinearCycleSet`: Lemma 2.3 characterizing when
  $X \oplus_{f, g} A$ is a linear cycle set.
- `Papers.arxiv_2102_12709.braceBarF`,
  `Papers.arxiv_2102_12709.isLeftBrace_braceExt_iff`: Lemma 2.4 characterizing brace 2-cocycles
  via $(\overline{f}, g)$.

## Source correspondence

- `cohomology-extensions-cycle-sets-12July2021.tex`, Section 2.1 (lines 200--250):
  - Equations (2.1)--(2.4) and boundary identities ↔ `IsTwoCocycle`, `IsNormalizedTwoCocycle`,
    `IsTwoCocycle.f_zero_left`, `IsTwoCocycle.f_zero_right`, `IsTwoCocycle.g_zero_left`,
    `IsTwoCocycle.g_zero_right`.
  - Equations (2.5)--(2.6) and $\mathrm{Z}_N^2, \mathrm{B}_N^2, \mathrm{H}_N^2$ ↔
    `coboundaryF`, `coboundaryG`, `Z2N`, `B2N`, `H2N`.
  - Equation (2.7) $\mathrm{Z}_N^1(X; A)$ ↔ `IsOneCocycle`, `Z1N`.
  - Lemma 2.3 (``) ↔ `CocycleExt`,
    `isLinearCycleSet_cocycleExt_iff`, `CocycleExt.instLinearCycleSet`.
  - Lemma 2.4 (``) ↔ `braceBarF`, `isLeftBrace_braceExt_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_12709

attribute [local instance] BundledCentralExtension.instLinearCycleSet
section TwoCocycles

variable (X A : Type*) [LinearCycleSet X] [AddCommGroup A]

/-- A pair of maps $f, g : X \times X \to A$ is a **2-cocycle** of the linear cycle set $X$ with
coefficients in the abelian group $A$ if it satisfies equations (2.1)--(2.4). -/
structure IsTwoCocycle (f g : X × X → A) : Prop where
  /-- Symmetry $g(x, y) = g(y, x)$. -/
  g_symm : ∀ x y : X, g (x, y) = g (y, x)
  /-- Group 2-cocycle identity $g(x, y) + g(x + y, z) = g(y, z) + g(x, y + z)$. -/
  g_cocycle : ∀ x y z : X, g (x, y) + g (x + y, z) = g (y, z) + g (x, y + z)
  /-- Left additive compatibility
  $f(x + y, z) = f(x \cdot y, x \cdot z) + f(x, z)$. -/
  f_add_left : ∀ x y z : X,
    f (x + y, z) =
      f (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z) + f (x, z)
  /-- Right additive compatibility
  $f(x, y + z) - f(x, y) - f(x, z) = g(x \cdot y, x \cdot z) - g(y, z)$. -/
  f_add_right : ∀ x y z : X,
    f (x, y + z) - f (x, y) - f (x, z) =
      g (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z) - g (y, z)

/-- A 2-cocycle $(f, g)$ is **normalized** if $g(0, 0) = 0$. -/
structure IsNormalizedTwoCocycle (f g : X × X → A) : Prop extends IsTwoCocycle X A f g where
  /-- Normalization $g(0, 0) = 0$. -/
  g_zero_zero : g (0, 0) = 0

variable {X A}

namespace IsTwoCocycle

theorem f_zero_left {f g : X × X → A} (h : IsTwoCocycle X A f g) (x : X) :
    f (0, x) = 0 := by
  have h1 := h.f_add_left 0 0 x
  rw [zero_add, LinearCycleSet.sigma_zero_left, LinearCycleSet.sigma_zero_left] at h1
  exact left_eq_add.mp h1

theorem f_zero_right {f g : X × X → A} (h : IsTwoCocycle X A f g) (x : X) :
    f (x, 0) = 0 := by
  have h1 := h.f_add_right x 0 0
  rw [add_zero, LinearCycleSet.sigma_zero_right, sub_self, sub_self, zero_sub] at h1
  exact neg_eq_zero.mp h1

theorem g_zero_left {f g : X × X → A} (h : IsTwoCocycle X A f g) (x : X) :
    g (0, x) = g (0, 0) := by
  have h1 := h.g_cocycle 0 0 x
  rw [zero_add, zero_add] at h1
  exact add_right_cancel h1.symm

theorem g_zero_right {f g : X × X → A} (h : IsTwoCocycle X A f g) (x : X) :
    g (x, 0) = g (0, 0) :=
  (h.g_symm x 0).trans (h.g_zero_left x)

end IsTwoCocycle

namespace IsNormalizedTwoCocycle

theorem g_zero_left {f g : X × X → A} (h : IsNormalizedTwoCocycle X A f g) (x : X) :
    g (0, x) = 0 :=
  (h.toIsTwoCocycle.g_zero_left x).trans h.g_zero_zero

theorem g_zero_right {f g : X × X → A} (h : IsNormalizedTwoCocycle X A f g) (x : X) :
    g (x, 0) = 0 :=
  (h.toIsTwoCocycle.g_zero_right x).trans h.g_zero_zero

end IsNormalizedTwoCocycle

variable (X A)

/-- The abelian group $\mathrm{Z}_N^2(X; A)$ of normalized 2-cocycles of a linear cycle set $X$
with coefficients in $A$. -/
structure Z2N where
  /-- First cocycle component $f : X \times X \to A$. -/
  f : X × X → A
  /-- Second cocycle component $g : X \times X \to A$. -/
  g : X × X → A
  /-- Normalized 2-cocycle property for $(f, g)$. -/
  isNormalized : IsNormalizedTwoCocycle X A f g

variable {X A}

namespace Z2N

@[ext]
theorem ext {c₁ c₂ : Z2N X A} (hf : c₁.f = c₂.f) (hg : c₁.g = c₂.g) : c₁ = c₂ := by
  cases c₁
  cases c₂
  cases hf
  cases hg
  rfl

instance instAddCommGroup : AddCommGroup (Z2N X A) where
  zero :=
    { f := 0
      g := 0
      isNormalized :=
        { g_symm := fun _ _ ↦ rfl
          g_cocycle := fun _ _ _ ↦ by simp
          f_add_left := fun _ _ _ ↦ by simp
          f_add_right := fun _ _ _ ↦ by simp
          g_zero_zero := rfl } }
  add c₁ c₂ :=
    { f := c₁.f + c₂.f
      g := c₁.g + c₂.g
      isNormalized :=
        { g_symm := fun x y ↦ by
            simp only [Pi.add_apply, c₁.isNormalized.g_symm x y, c₂.isNormalized.g_symm x y]
          g_cocycle := fun x y z ↦ by
            simp only [Pi.add_apply]
            have h1 := c₁.isNormalized.g_cocycle x y z
            have h2 := c₂.isNormalized.g_cocycle x y z
            calc
              c₁.g (x, y) + c₂.g (x, y) + (c₁.g (x + y, z) + c₂.g (x + y, z)) =
                (c₁.g (x, y) + c₁.g (x + y, z)) + (c₂.g (x, y) + c₂.g (x + y, z)) := by abel
              _ = (c₁.g (y, z) + c₁.g (x, y + z)) + (c₂.g (y, z) + c₂.g (x, y + z)) := by
                rw [h1, h2]
              _ = c₁.g (y, z) + c₂.g (y, z) + (c₁.g (x, y + z) + c₂.g (x, y + z)) := by abel
          f_add_left := fun x y z ↦ by
            simp only [Pi.add_apply, c₁.isNormalized.f_add_left x y z,
              c₂.isNormalized.f_add_left x y z]
            abel
          f_add_right := fun x y z ↦ by
            simp only [Pi.add_apply]
            have h1 := c₁.isNormalized.f_add_right x y z
            have h2 := c₂.isNormalized.f_add_right x y z
            calc
              c₁.f (x, y + z) + c₂.f (x, y + z) - (c₁.f (x, y) + c₂.f (x, y)) -
                  (c₁.f (x, z) + c₂.f (x, z)) =
                (c₁.f (x, y + z) - c₁.f (x, y) - c₁.f (x, z)) +
                  (c₂.f (x, y + z) - c₂.f (x, y) - c₂.f (x, z)) := by abel
              _ = (c₁.g (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z) -
                    c₁.g (y, z)) +
                  (c₂.g (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z) -
                    c₂.g (y, z)) := by rw [h1, h2]
              _ = c₁.g (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z) +
                    c₂.g (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z) -
                    (c₁.g (y, z) + c₂.g (y, z)) := by abel
          g_zero_zero := by
            simp only [Pi.add_apply, c₁.isNormalized.g_zero_zero, c₂.isNormalized.g_zero_zero,
              add_zero] } }
  neg c :=
    { f := -c.f
      g := -c.g
      isNormalized :=
        { g_symm := fun x y ↦ by simp only [Pi.neg_apply, c.isNormalized.g_symm x y]
          g_cocycle := fun x y z ↦ by
            simp only [Pi.neg_apply]
            have h := c.isNormalized.g_cocycle x y z
            calc
              -c.g (x, y) + -c.g (x + y, z) = -(c.g (x, y) + c.g (x + y, z)) := by abel
              _ = -(c.g (y, z) + c.g (x, y + z)) := by rw [h]
              _ = -c.g (y, z) + -c.g (x, y + z) := by abel
          f_add_left := fun x y z ↦ by
            simp only [Pi.neg_apply, c.isNormalized.f_add_left x y z]
            abel
          f_add_right := fun x y z ↦ by
            simp only [Pi.neg_apply]
            have h := c.isNormalized.f_add_right x y z
            calc
              -c.f (x, y + z) - -c.f (x, y) - -c.f (x, z) =
                -(c.f (x, y + z) - c.f (x, y) - c.f (x, z)) := by abel
              _ = -(c.g (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z) -
                    c.g (y, z)) := by rw [h]
              _ = -c.g (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z) -
                    -c.g (y, z) := by abel
          g_zero_zero := by simp only [Pi.neg_apply, c.isNormalized.g_zero_zero, neg_zero] } }
  sub c₁ c₂ :=
    { f := c₁.f - c₂.f
      g := c₁.g - c₂.g
      isNormalized :=
        { g_symm := fun x y ↦ by
            simp only [Pi.sub_apply, c₁.isNormalized.g_symm x y, c₂.isNormalized.g_symm x y]
          g_cocycle := fun x y z ↦ by
            simp only [Pi.sub_apply]
            have h1 := c₁.isNormalized.g_cocycle x y z
            have h2 := c₂.isNormalized.g_cocycle x y z
            calc
              c₁.g (x, y) - c₂.g (x, y) + (c₁.g (x + y, z) - c₂.g (x + y, z)) =
                (c₁.g (x, y) + c₁.g (x + y, z)) - (c₂.g (x, y) + c₂.g (x + y, z)) := by abel
              _ = (c₁.g (y, z) + c₁.g (x, y + z)) - (c₂.g (y, z) + c₂.g (x, y + z)) := by
                rw [h1, h2]
              _ = c₁.g (y, z) - c₂.g (y, z) + (c₁.g (x, y + z) - c₂.g (x, y + z)) := by abel
          f_add_left := fun x y z ↦ by
            simp only [Pi.sub_apply, c₁.isNormalized.f_add_left x y z,
              c₂.isNormalized.f_add_left x y z]
            abel
          f_add_right := fun x y z ↦ by
            simp only [Pi.sub_apply]
            have h1 := c₁.isNormalized.f_add_right x y z
            have h2 := c₂.isNormalized.f_add_right x y z
            calc
              c₁.f (x, y + z) - c₂.f (x, y + z) - (c₁.f (x, y) - c₂.f (x, y)) -
                  (c₁.f (x, z) - c₂.f (x, z)) =
                (c₁.f (x, y + z) - c₁.f (x, y) - c₁.f (x, z)) -
                  (c₂.f (x, y + z) - c₂.f (x, y) - c₂.f (x, z)) := by abel
              _ = (c₁.g (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z) -
                    c₁.g (y, z)) -
                  (c₂.g (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z) -
                    c₂.g (y, z)) := by rw [h1, h2]
              _ = c₁.g (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z) -
                    c₂.g (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z) -
                    (c₁.g (y, z) - c₂.g (y, z)) := by abel
          g_zero_zero := by
            simp only [Pi.sub_apply, c₁.isNormalized.g_zero_zero, c₂.isNormalized.g_zero_zero,
              sub_zero] } }
  nsmul n c :=
    { f := n • c.f
      g := n • c.g
      isNormalized :=
        { g_symm := fun x y ↦ by simp only [Pi.smul_apply, c.isNormalized.g_symm x y]
          g_cocycle := fun x y z ↦ by
            simp only [Pi.smul_apply, ← smul_add, c.isNormalized.g_cocycle x y z]
          f_add_left := fun x y z ↦ by
            simp only [Pi.smul_apply, ← smul_add, c.isNormalized.f_add_left x y z]
          f_add_right := fun x y z ↦ by
            simp only [Pi.smul_apply, ← smul_sub, c.isNormalized.f_add_right x y z]
          g_zero_zero := by simp only [Pi.smul_apply, c.isNormalized.g_zero_zero, smul_zero] } }
  zsmul n c :=
    { f := n • c.f
      g := n • c.g
      isNormalized :=
        { g_symm := fun x y ↦ by simp only [Pi.smul_apply, c.isNormalized.g_symm x y]
          g_cocycle := fun x y z ↦ by
            simp only [Pi.smul_apply, ← smul_add, c.isNormalized.g_cocycle x y z]
          f_add_left := fun x y z ↦ by
            simp only [Pi.smul_apply, ← smul_add, c.isNormalized.f_add_left x y z]
          f_add_right := fun x y z ↦ by
            simp only [Pi.smul_apply, ← smul_sub, c.isNormalized.f_add_right x y z]
          g_zero_zero := by simp only [Pi.smul_apply, c.isNormalized.g_zero_zero, smul_zero] } }
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)

@[simp, grind =] theorem zero_f : (0 : Z2N X A).f = 0 := rfl
@[simp, grind =] theorem zero_g : (0 : Z2N X A).g = 0 := rfl
@[simp, grind =] theorem add_f (c₁ c₂ : Z2N X A) : (c₁ + c₂).f = c₁.f + c₂.f := rfl
@[simp, grind =] theorem add_g (c₁ c₂ : Z2N X A) : (c₁ + c₂).g = c₁.g + c₂.g := rfl
@[simp, grind =] theorem neg_f (c : Z2N X A) : (-c).f = -c.f := rfl
@[simp, grind =] theorem neg_g (c : Z2N X A) : (-c).g = -c.g := rfl
@[simp, grind =] theorem sub_f (c₁ c₂ : Z2N X A) : (c₁ - c₂).f = c₁.f - c₂.f := rfl
@[simp, grind =] theorem sub_g (c₁ c₂ : Z2N X A) : (c₁ - c₂).g = c₁.g - c₂.g := rfl

end Z2N

/-- First component of the 2-coboundary of $\lambda : X \to A$:
$(\delta^1_f \lambda)(x, y) = \lambda(x \cdot y) - \lambda(y)$. -/
def coboundaryF (lam : X → A) (p : X × X) : A :=
  lam (YangBaxter.CycleSet.sigma p.1 p.2) - lam p.2

/-- Second component of the 2-coboundary of $\lambda : X \to A$:
$(\delta^1_g \lambda)(x, y) = \lambda(x + y) - \lambda(x) - \lambda(y)$. -/
def coboundaryG (lam : X → A) (p : X × X) : A :=
  lam (p.1 + p.2) - lam p.1 - lam p.2

@[simp, grind =]
lemma coboundaryF_apply (lam : X → A) (x y : X) :
    coboundaryF lam (x, y) = lam (YangBaxter.CycleSet.sigma x y) - lam y :=
  rfl

@[simp, grind =]
lemma coboundaryG_apply (lam : X → A) (x y : X) :
    coboundaryG lam (x, y) = lam (x + y) - lam x - lam y :=
  rfl

/-- Every 2-coboundary $(\delta^1_f \lambda, \delta^1_g \lambda)$ satisfies the 2-cocycle
equations. -/
theorem coboundary_isTwoCocycle (lam : X → A) :
    IsTwoCocycle X A (coboundaryF lam) (coboundaryG lam) where
  g_symm x y := by
    simp only [coboundaryG_apply, add_comm x y]
    abel
  g_cocycle x y z := by
    simp only [coboundaryG_apply, add_assoc]
    abel
  f_add_left x y z := by
    simp only [coboundaryF_apply, LinearCycleSet.add_sigma]
    abel
  f_add_right x y z := by
    simp only [coboundaryF_apply, coboundaryG_apply, LinearCycleSet.sigma_add]
    abel

/-- If $\lambda(0) = 0$, the 2-coboundary $(\delta^1_f \lambda, \delta^1_g \lambda)$ is a
normalized 2-cocycle. -/
theorem coboundary_isNormalizedTwoCocycle (lam : X → A) (h0 : lam 0 = 0) :
    IsNormalizedTwoCocycle X A (coboundaryF lam) (coboundaryG lam) where
  toIsTwoCocycle := coboundary_isTwoCocycle lam
  g_zero_zero := by simp only [coboundaryG_apply, add_zero, h0, sub_zero]

/-- Bundle a normalized 1-cochain $\lambda : X \to A$ ($\lambda(0) = 0$) as an element of
$\mathrm{Z}_N^2(X; A)$. -/
def coboundaryZ2N (lam : X → A) (h0 : lam 0 = 0) : Z2N X A where
  f := coboundaryF lam
  g := coboundaryG lam
  isNormalized := coboundary_isNormalizedTwoCocycle lam h0

@[simp, grind =]
lemma coboundaryZ2N_f (lam : X → A) (h0 : lam 0 = 0) :
    (coboundaryZ2N lam h0).f = coboundaryF lam := rfl

@[simp, grind =]
lemma coboundaryZ2N_g (lam : X → A) (h0 : lam 0 = 0) :
    (coboundaryZ2N lam h0).g = coboundaryG lam := rfl

variable (X A)

/-- Predicate that a pair of maps $(f, g)$ is a (possibly unnormalized) 2-coboundary. -/
def IsTwoCoboundary (f g : X × X → A) : Prop :=
  ∃ lam : X → A, f = coboundaryF lam ∧ g = coboundaryG lam

/-- The subgroup $\mathrm{B}_N^2(X; A) \le \mathrm{Z}_N^2(X; A)$ of normalized
2-coboundaries. -/
def B2N : AddSubgroup (Z2N X A) where
  carrier := {c | ∃ (lam : X → A) (h0 : lam 0 = 0), coboundaryZ2N lam h0 = c}
  zero_mem' := ⟨0, rfl, Z2N.ext
    (funext fun ⟨_, _⟩ ↦ by simp [coboundaryF_apply])
    (funext fun ⟨_, _⟩ ↦ by simp [coboundaryG_apply])⟩
  add_mem' := by
    rintro _ _ ⟨lam₁, h₁, rfl⟩ ⟨lam₂, h₂, rfl⟩
    refine ⟨lam₁ + lam₂, by simp [h₁, h₂],
      Z2N.ext (funext fun ⟨x, y⟩ ↦ ?_) (funext fun ⟨x, y⟩ ↦ ?_)⟩
    · simp only [Z2N.add_f, Pi.add_apply, coboundaryZ2N_f, coboundaryF_apply]
      abel
    · simp only [Z2N.add_g, Pi.add_apply, coboundaryZ2N_g, coboundaryG_apply]
      abel
  neg_mem' := by
    rintro _ ⟨lam, h0, rfl⟩
    refine ⟨-lam, by simp [h0], Z2N.ext (funext fun ⟨x, y⟩ ↦ ?_) (funext fun ⟨x, y⟩ ↦ ?_)⟩
    · simp only [Z2N.neg_f, Pi.neg_apply, coboundaryZ2N_f, coboundaryF_apply]
      abel
    · simp only [Z2N.neg_g, Pi.neg_apply, coboundaryZ2N_g, coboundaryG_apply]
      abel

/-- The normalized second cohomology group
$\mathrm{H}_N^2(X; A) = \mathrm{Z}_N^2(X; A) / \mathrm{B}_N^2(X; A)$. -/
abbrev H2N := Z2N X A ⧸ B2N X A

end TwoCocycles

section OneCocycles

variable (X A : Type*) [LinearCycleSet X] [AddCommGroup A]

/-- A map $\lambda : X \to A$ is a **normalized 1-cocycle** of the linear cycle set $X$ with
coefficients in $A$ if $\lambda(x + y) = \lambda(x) + \lambda(y)$ and
$\lambda(x \cdot y) = \lambda(y)$ for all $x, y \in X$. -/
def IsOneCocycle (lam : X → A) : Prop :=
  (∀ x y : X, lam (x + y) = lam x + lam y) ∧
  (∀ x y : X, lam (YangBaxter.CycleSet.sigma x y) = lam y)

/-- The group $\mathrm{Z}_N^1(X; A)$ of normalized 1-cocycles of $X$ with coefficients in $A$. -/
structure Z1N where
  /-- Underlying function $X \to A$. -/
  toFun : X → A
  /-- Additivity $\lambda(x + y) = \lambda(x) + \lambda(y)$. -/
  map_add' : ∀ x y : X, toFun (x + y) = toFun x + toFun y
  /-- Invariance under left translations $\lambda(x \cdot y) = \lambda(y)$. -/
  map_sigma' : ∀ x y : X, toFun (YangBaxter.CycleSet.sigma x y) = toFun y

variable {X A}

namespace Z1N

instance instFunLike : FunLike (Z1N X A) X A where
  coe lam := lam.toFun
  coe_injective lam₁ lam₂ h := by
    cases lam₁
    cases lam₂
    congr

@[ext]
theorem ext {lam₁ lam₂ : Z1N X A} (h : ∀ x : X, lam₁ x = lam₂ x) : lam₁ = lam₂ :=
  DFunLike.ext lam₁ lam₂ h

@[simp, grind =]
theorem map_add (lam : Z1N X A) (x y : X) : lam (x + y) = lam x + lam y :=
  lam.map_add' x y

@[simp, grind =]
theorem map_zero (lam : Z1N X A) : lam 0 = 0 := by
  have h := lam.map_add 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

@[simp, grind =]
theorem map_neg (lam : Z1N X A) (x : X) : lam (-x) = -lam x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← lam.map_add, neg_add_cancel, lam.map_zero]

@[simp, grind =]
theorem map_sub (lam : Z1N X A) (x y : X) : lam (x - y) = lam x - lam y := by
  rw [sub_eq_add_neg, lam.map_add, lam.map_neg, ← sub_eq_add_neg]

@[simp, grind =]
theorem map_sigma (lam : Z1N X A) (x y : X) :
    lam (YangBaxter.CycleSet.sigma x y) = lam y :=
  lam.map_sigma' x y

@[simp, grind =]
theorem map_sigma_symm (lam : Z1N X A) (x y : X) :
    lam ((YangBaxter.CycleSet.sigma x).symm y) = lam y := by
  conv_rhs => rw [← (YangBaxter.CycleSet.sigma x).apply_symm_apply y, lam.map_sigma]

theorem isOneCocycle (lam : Z1N X A) : IsOneCocycle X A lam :=
  ⟨lam.map_add, lam.map_sigma⟩

/-- Underlying additive group homomorphism $X \to+ A$ of a 1-cocycle. -/
def toAddMonoidHom (lam : Z1N X A) : X →+ A where
  toFun := lam
  map_zero' := lam.map_zero
  map_add' := lam.map_add

@[simp, grind =]
theorem toAddMonoidHom_apply (lam : Z1N X A) (x : X) : lam.toAddMonoidHom x = lam x := rfl

instance instAddCommGroup : AddCommGroup (Z1N X A) where
  zero := { toFun := 0, map_add' := fun _ _ ↦ by simp, map_sigma' := fun _ _ ↦ rfl }
  add l₁ l₂ :=
    { toFun := l₁ + l₂
      map_add' := fun x y ↦ by simp only [Pi.add_apply, l₁.map_add, l₂.map_add]; abel
      map_sigma' := fun x y ↦ by simp only [Pi.add_apply, l₁.map_sigma, l₂.map_sigma] }
  neg l :=
    { toFun := -l
      map_add' := fun x y ↦ by simp only [Pi.neg_apply, l.map_add]; abel
      map_sigma' := fun x y ↦ by simp only [Pi.neg_apply, l.map_sigma] }
  sub l₁ l₂ :=
    { toFun := l₁ - l₂
      map_add' := fun x y ↦ by simp only [Pi.sub_apply, l₁.map_add, l₂.map_add]; abel
      map_sigma' := fun x y ↦ by simp only [Pi.sub_apply, l₁.map_sigma, l₂.map_sigma] }
  nsmul n l :=
    { toFun := n • l
      map_add' := fun x y ↦ by simp only [Pi.smul_apply, l.map_add, smul_add]
      map_sigma' := fun x y ↦ by simp only [Pi.smul_apply, l.map_sigma] }
  zsmul n l :=
    { toFun := n • l
      map_add' := fun x y ↦ by simp only [Pi.smul_apply, l.map_add, smul_add]
      map_sigma' := fun x y ↦ by simp only [Pi.smul_apply, l.map_sigma] }
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _
  nsmul_zero _ := ext fun _ ↦ zero_nsmul _
  nsmul_succ _ _ := ext fun _ ↦ succ_nsmul _ _
  zsmul_zero' _ := ext fun _ ↦ zero_zsmul _
  zsmul_succ' _ _ := ext fun _ ↦ SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := ext fun _ ↦ SubNegMonoid.zsmul_neg' _ _
  add_comm _ _ := ext fun _ ↦ add_comm _ _

@[simp, grind =] theorem zero_apply (x : X) : (0 : Z1N X A) x = 0 := rfl
@[simp, grind =] theorem add_apply (l₁ l₂ : Z1N X A) (x : X) : (l₁ + l₂) x = l₁ x + l₂ x := rfl
@[simp, grind =] theorem neg_apply (l : Z1N X A) (x : X) : (-l) x = -l x := rfl
@[simp, grind =] theorem sub_apply (l₁ l₂ : Z1N X A) (x : X) : (l₁ - l₂) x = l₁ x - l₂ x := rfl

end Z1N

end OneCocycles

section CocycleExtension

/-- Carrier type $X \oplus_{f, g} A$ of the cocycle extension of a linear cycle set $X$ by an
abelian group $A$ with respect to maps $f, g : X \times X \to A$. -/
@[ext]
structure CocycleExt (X A : Type*) (_f _g : X × X → A) where
  /-- First coordinate in $X$. -/
  fst : X
  /-- Second coordinate in $A$. -/
  snd : A

variable {X A : Type*} [LinearCycleSet X] [AddCommGroup A] {f g : X × X → A}

namespace CocycleExt

/-- Equivalence between `CocycleExt X A f g` and `X × A`. -/
def equiv {X A : Type*} {f g : X × X → A} : CocycleExt X A f g ≃ X × A where
  toFun p := (p.fst, p.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equiv_apply {X A : Type*} {f g : X × X → A} (p : CocycleExt X A f g) :
    equiv p = (p.fst, p.snd) := rfl

@[simp, grind =]
theorem equiv_symm_apply {X A : Type*} {f g : X × X → A} (p : X × A) :
    (equiv (f := f) (g := g)).symm p = ⟨p.1, p.2⟩ := rfl

/-- Raw addition $(x, a) + (y, b) = (x + y, a + b + g(x, y))$ on `CocycleExt X A f g`. -/
def rawAdd {X A : Type*} [Add X] [Add A] {f g : X × X → A}
    (p q : CocycleExt X A f g) : CocycleExt X A f g :=
  ⟨p.fst + q.fst, p.snd + q.snd + g (p.fst, q.fst)⟩

/-- Raw left multiplication $(x, a) \cdot (y, b) = (x \cdot y, b + f(x, y))$ on
`CocycleExt X A f g`. -/
def rawMul (p q : CocycleExt X A f g) : CocycleExt X A f g :=
  ⟨YangBaxter.CycleSet.sigma p.fst q.fst, q.snd + f (p.fst, q.fst)⟩

/-- Left translation permutation $\sigma_{(x, a)}(y, b) = (x \cdot y, b + f(x, y))$ on
`CocycleExt X A f g`, which is bijective for arbitrary $f, g$. -/
def rawSigma (p : CocycleExt X A f g) : Equiv.Perm (CocycleExt X A f g) where
  toFun := rawMul p
  invFun q := ⟨(YangBaxter.CycleSet.sigma p.fst).symm q.fst,
    q.snd - f (p.fst, (YangBaxter.CycleSet.sigma p.fst).symm q.fst)⟩
  left_inv q := by
    ext <;> simp [rawMul]
  right_inv q := by
    ext <;> simp [rawMul]

@[simp, grind =]
lemma rawSigma_apply (p q : CocycleExt X A f g) :
    rawSigma p q = ⟨YangBaxter.CycleSet.sigma p.fst q.fst, q.snd + f (p.fst, q.fst)⟩ :=
  rfl

@[simp, grind =]
lemma rawSigma_symm_apply (p q : CocycleExt X A f g) :
    (rawSigma p).symm q =
      ⟨(YangBaxter.CycleSet.sigma p.fst).symm q.fst,
        q.snd - f (p.fst, (YangBaxter.CycleSet.sigma p.fst).symm q.fst)⟩ :=
  rfl

/-- Construct an `AddCommGroup` on `CocycleExt X A f g` from symmetry and associativity of $g$. -/
@[instance_reducible]
def addCommGroupOfCocycle (hsymm : ∀ x y : X, g (x, y) = g (y, x))
    (hcoc : ∀ x y z : X, g (x, y) + g (x + y, z) = g (y, z) + g (x, y + z)) :
    AddCommGroup (CocycleExt X A f g) :=
  let instZero : Zero (CocycleExt X A f g) := ⟨⟨0, -g (0, 0)⟩⟩
  let instAdd : Add (CocycleExt X A f g) := ⟨rawAdd⟩
  let instNeg : Neg (CocycleExt X A f g) :=
    ⟨fun p ↦ ⟨-p.fst, -p.snd - g (p.fst, -p.fst) - g (0, 0)⟩⟩
  let instNsmul : ℕ → CocycleExt X A f g → CocycleExt X A f g :=
    @nsmulRec _ instZero instAdd
  { zero := ⟨0, -g (0, 0)⟩
    add := rawAdd
    neg := fun p ↦ ⟨-p.fst, -p.snd - g (p.fst, -p.fst) - g (0, 0)⟩
    sub := fun p q ↦ rawAdd p ⟨-q.fst, -q.snd - g (q.fst, -q.fst) - g (0, 0)⟩
    nsmul := instNsmul
    zsmul := @zsmulRec _ instZero instAdd instNeg instNsmul
    add_assoc := fun p q r ↦ by
      ext
      · exact add_assoc p.fst q.fst r.fst
      · change p.snd + q.snd + g (p.fst, q.fst) + r.snd + g (p.fst + q.fst, r.fst) =
          p.snd + (q.snd + r.snd + g (q.fst, r.fst)) + g (p.fst, q.fst + r.fst)
        have h := hcoc p.fst q.fst r.fst
        calc
          p.snd + q.snd + g (p.fst, q.fst) + r.snd + g (p.fst + q.fst, r.fst) =
            p.snd + q.snd + r.snd + (g (p.fst, q.fst) + g (p.fst + q.fst, r.fst)) := by abel
          _ = p.snd + q.snd + r.snd + (g (q.fst, r.fst) + g (p.fst, q.fst + r.fst)) := by rw [h]
          _ = p.snd + (q.snd + r.snd + g (q.fst, r.fst)) + g (p.fst, q.fst + r.fst) := by abel
    zero_add := fun p ↦ by
      have hg0 : g (0, p.fst) = g (0, 0) := by
        have h1 := hcoc 0 0 p.fst
        rw [zero_add, zero_add] at h1
        exact add_right_cancel h1.symm
      ext
      · exact zero_add p.fst
      · change -g (0, 0) + p.snd + g (0, p.fst) = p.snd
        rw [hg0]
        abel
    add_zero := fun p ↦ by
      have hg0 : g (p.fst, 0) = g (0, 0) := by
        rw [hsymm]
        have h1 := hcoc 0 0 p.fst
        rw [zero_add, zero_add] at h1
        exact add_right_cancel h1.symm
      ext
      · exact add_zero p.fst
      · change p.snd + -g (0, 0) + g (p.fst, 0) = p.snd
        rw [hg0]
        abel
    neg_add_cancel := fun p ↦ by
      ext
      · exact neg_add_cancel p.fst
      · change -p.snd - g (p.fst, -p.fst) - g (0, 0) + p.snd + g (-p.fst, p.fst) = -g (0, 0)
        rw [hsymm (-p.fst) p.fst]
        abel
    sub_eq_add_neg := fun _ _ ↦ rfl
    nsmul_zero := fun _ ↦ rfl
    nsmul_succ := fun _ _ ↦ rfl
    zsmul_zero' := fun _ ↦ rfl
    zsmul_succ' := fun _ _ ↦ rfl
    zsmul_neg' := fun _ _ ↦ rfl
    add_comm := fun p q ↦ by
      ext
      · exact add_comm p.fst q.fst
      · change p.snd + q.snd + g (p.fst, q.fst) = q.snd + p.snd + g (q.fst, p.fst)
        rw [hsymm p.fst q.fst]
        abel }

end CocycleExt

end CocycleExtension

section CocycleExtLinearCycleSet

/-- Lemma 2.3 (``): $X \oplus_{f, g} A$ with operations
$(x, a) + (y, b) = (x + y, a + b + g(x, y))$ and $(x, a) \cdot (y, b) = (x \cdot y, b + f(x, y))$
forms a linear cycle set if and only if $(f, g)$ is a 2-cocycle. -/
theorem isLinearCycleSet_cocycleExt_iff (X A : Type*) [LinearCycleSet X] [AddCommGroup A]
    (f g : X × X → A) :
    (∃ inst : LinearCycleSet (CocycleExt X A f g),
      (∀ p q : CocycleExt X A f g,
        (let _ := inst.toAddCommGroup; p + q) = CocycleExt.rawAdd p q) ∧
      (∀ p q : CocycleExt X A f g,
        @YangBaxter.CycleSet.sigma (CocycleExt X A f g) inst.toCycleSet p q =
          CocycleExt.rawMul p q)) ↔
      IsTwoCocycle X A f g := by
  refine ⟨?_, ?_⟩
  · rintro ⟨inst, hadd, hmul⟩
    let _ := inst
    refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · have hc := congrArg CocycleExt.snd
        ((hadd ⟨x, 0⟩ ⟨y, 0⟩).symm.trans ((add_comm (⟨x, 0⟩ : CocycleExt X A f g) ⟨y, 0⟩).trans
          (hadd ⟨y, 0⟩ ⟨x, 0⟩)))
      simpa only [CocycleExt.rawAdd, zero_add] using hc
    · have ha := congrArg CocycleExt.snd
        ((hadd (⟨x, 0⟩ + ⟨y, 0⟩) ⟨z, 0⟩).symm.trans
          ((add_assoc (⟨x, 0⟩ : CocycleExt X A f g) ⟨y, 0⟩ ⟨z, 0⟩).trans
            (hadd ⟨x, 0⟩ (⟨y, 0⟩ + ⟨z, 0⟩))))
      simp only [hadd, CocycleExt.rawAdd, zero_add, add_zero] at ha
      exact ha
    · have hl := congrArg CocycleExt.snd
        ((hmul (⟨x, 0⟩ + ⟨y, 0⟩) ⟨z, 0⟩).symm.trans
          ((LinearCycleSet.add_sigma (⟨x, 0⟩ : CocycleExt X A f g) ⟨y, 0⟩ ⟨z, 0⟩).trans
            (hmul (YangBaxter.CycleSet.sigma (⟨x, 0⟩ : CocycleExt X A f g) ⟨y, 0⟩)
              (YangBaxter.CycleSet.sigma (⟨x, 0⟩ : CocycleExt X A f g) ⟨z, 0⟩))))
      simp only [hadd, hmul, CocycleExt.rawAdd, CocycleExt.rawMul, zero_add] at hl
      exact hl.trans (add_comm _ _)
    · have hr := congrArg CocycleExt.snd
        ((hmul ⟨x, 0⟩ (⟨y, 0⟩ + ⟨z, 0⟩)).symm.trans
          ((LinearCycleSet.sigma_add (⟨x, 0⟩ : CocycleExt X A f g) ⟨y, 0⟩ ⟨z, 0⟩).trans
            (hadd (YangBaxter.CycleSet.sigma (⟨x, 0⟩ : CocycleExt X A f g) ⟨y, 0⟩)
              (YangBaxter.CycleSet.sigma (⟨x, 0⟩ : CocycleExt X A f g) ⟨z, 0⟩))))
      simp only [hadd, hmul, CocycleExt.rawAdd, CocycleExt.rawMul, zero_add] at hr
      calc
        f (x, y + z) - f (x, y) - f (x, z) =
          (g (y, z) + f (x, y + z)) - f (x, y) - f (x, z) - g (y, z) := by abel
        _ = (f (x, y) + f (x, z) +
              g (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z)) -
            f (x, y) - f (x, z) - g (y, z) := by rw [hr]
        _ = g (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z) - g (y, z) := by abel
  · intro hcoc
    let instAdd : AddCommGroup (CocycleExt X A f g) :=
      CocycleExt.addCommGroupOfCocycle (f := f) hcoc.g_symm hcoc.g_cocycle
    refine ⟨@LinearCycleSet.ofAddCommGroup (CocycleExt X A f g) instAdd CocycleExt.rawSigma
      (fun p q r ↦ ?_) (fun p q r ↦ ?_), fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    · ext
      · exact LinearCycleSet.sigma_add p.fst q.fst r.fst
      · change (q.snd + r.snd + g (q.fst, r.fst)) + f (p.fst, q.fst + r.fst) =
          (q.snd + f (p.fst, q.fst)) + (r.snd + f (p.fst, r.fst)) +
            g (YangBaxter.CycleSet.sigma p.fst q.fst, YangBaxter.CycleSet.sigma p.fst r.fst)
        have h := hcoc.f_add_right p.fst q.fst r.fst
        calc
          q.snd + r.snd + g (q.fst, r.fst) + f (p.fst, q.fst + r.fst) =
            q.snd + r.snd + g (q.fst, r.fst) +
              ((f (p.fst, q.fst + r.fst) - f (p.fst, q.fst) - f (p.fst, r.fst)) +
                f (p.fst, q.fst) + f (p.fst, r.fst)) := by abel
          _ = q.snd + r.snd + g (q.fst, r.fst) +
              ((g (YangBaxter.CycleSet.sigma p.fst q.fst, YangBaxter.CycleSet.sigma p.fst r.fst) -
                g (q.fst, r.fst)) + f (p.fst, q.fst) + f (p.fst, r.fst)) := by rw [h]
          _ = (q.snd + f (p.fst, q.fst)) + (r.snd + f (p.fst, r.fst)) +
              g (YangBaxter.CycleSet.sigma p.fst q.fst, YangBaxter.CycleSet.sigma p.fst r.fst) := by
            abel
    · ext
      · exact LinearCycleSet.add_sigma p.fst q.fst r.fst
      · change r.snd + f (p.fst + q.fst, r.fst) =
          (r.snd + f (p.fst, r.fst)) +
            f (YangBaxter.CycleSet.sigma p.fst q.fst, YangBaxter.CycleSet.sigma p.fst r.fst)
        rw [hcoc.f_add_left p.fst q.fst r.fst]
        abel

/-- Canonical `LinearCycleSet` instance on `CocycleExt X A f g` when `IsTwoCocycle X A f g`
holds. -/
@[instance_reducible]
def CocycleExt.instLinearCycleSet {X A : Type*} [LinearCycleSet X] [AddCommGroup A]
    {f g : X × X → A} (hcoc : IsTwoCocycle X A f g) :
    LinearCycleSet (CocycleExt X A f g) :=
  @LinearCycleSet.ofAddCommGroup (CocycleExt X A f g)
    (CocycleExt.addCommGroupOfCocycle (f := f) hcoc.g_symm hcoc.g_cocycle)
    CocycleExt.rawSigma
    (fun p q r ↦ by
      ext
      · exact LinearCycleSet.sigma_add p.fst q.fst r.fst
      · change (q.snd + r.snd + g (q.fst, r.fst)) + f (p.fst, q.fst + r.fst) =
          (q.snd + f (p.fst, q.fst)) + (r.snd + f (p.fst, r.fst)) +
            g (YangBaxter.CycleSet.sigma p.fst q.fst, YangBaxter.CycleSet.sigma p.fst r.fst)
        have h := hcoc.f_add_right p.fst q.fst r.fst
        calc
          q.snd + r.snd + g (q.fst, r.fst) + f (p.fst, q.fst + r.fst) =
            q.snd + r.snd + g (q.fst, r.fst) +
              ((f (p.fst, q.fst + r.fst) - f (p.fst, q.fst) - f (p.fst, r.fst)) +
                f (p.fst, q.fst) + f (p.fst, r.fst)) := by abel
          _ = q.snd + r.snd + g (q.fst, r.fst) +
              ((g (YangBaxter.CycleSet.sigma p.fst q.fst, YangBaxter.CycleSet.sigma p.fst r.fst) -
                g (q.fst, r.fst)) + f (p.fst, q.fst) + f (p.fst, r.fst)) := by rw [h]
          _ = (q.snd + f (p.fst, q.fst)) + (r.snd + f (p.fst, r.fst)) +
              g (YangBaxter.CycleSet.sigma p.fst q.fst, YangBaxter.CycleSet.sigma p.fst r.fst) := by
            abel)
    (fun p q r ↦ by
      ext
      · exact LinearCycleSet.add_sigma p.fst q.fst r.fst
      · change r.snd + f (p.fst + q.fst, r.fst) =
          (r.snd + f (p.fst, r.fst)) +
            f (YangBaxter.CycleSet.sigma p.fst q.fst, YangBaxter.CycleSet.sigma p.fst r.fst)
        rw [hcoc.f_add_left p.fst q.fst r.fst]
        abel)

@[simp]
theorem CocycleExt.add_fst {X A : Type*} [LinearCycleSet X] [AddCommGroup A]
    {f g : X × X → A} (hcoc : IsTwoCocycle X A f g) (p q : CocycleExt X A f g) :
    (let _ := (CocycleExt.instLinearCycleSet hcoc).toAddCommGroup; p + q).fst = p.fst + q.fst :=
  rfl

@[simp]
theorem CocycleExt.add_snd {X A : Type*} [LinearCycleSet X] [AddCommGroup A]
    {f g : X × X → A} (hcoc : IsTwoCocycle X A f g) (p q : CocycleExt X A f g) :
    (let _ := (CocycleExt.instLinearCycleSet hcoc).toAddCommGroup; p + q).snd =
      p.snd + q.snd + g (p.fst, q.fst) :=
  rfl

@[simp]
theorem CocycleExt.zero_fst {X A : Type*} [LinearCycleSet X] [AddCommGroup A]
    {f g : X × X → A} (hcoc : IsTwoCocycle X A f g) :
    (@Zero.zero (CocycleExt X A f g)
      (CocycleExt.instLinearCycleSet hcoc).toAddCommGroup.toZero).fst = 0 :=
  rfl

@[simp]
theorem CocycleExt.zero_snd {X A : Type*} [LinearCycleSet X] [AddCommGroup A]
    {f g : X × X → A} (hcoc : IsTwoCocycle X A f g) :
    (@Zero.zero (CocycleExt X A f g)
      (CocycleExt.instLinearCycleSet hcoc).toAddCommGroup.toZero).snd = -g (0, 0) :=
  rfl

@[simp]
theorem CocycleExt.sigma_fst {X A : Type*} [LinearCycleSet X] [AddCommGroup A]
    {f g : X × X → A} (hcoc : IsTwoCocycle X A f g) (p q : CocycleExt X A f g) :
    (@YangBaxter.CycleSet.sigma (CocycleExt X A f g)
      (CocycleExt.instLinearCycleSet hcoc).toCycleSet p q).fst =
      YangBaxter.CycleSet.sigma p.fst q.fst :=
  rfl

@[simp]
theorem CocycleExt.sigma_snd {X A : Type*} [LinearCycleSet X] [AddCommGroup A]
    {f g : X × X → A} (hcoc : IsTwoCocycle X A f g) (p q : CocycleExt X A f g) :
    (@YangBaxter.CycleSet.sigma (CocycleExt X A f g)
      (CocycleExt.instLinearCycleSet hcoc).toCycleSet p q).snd =
      q.snd + f (p.fst, q.fst) :=
  rfl

end CocycleExtLinearCycleSet

section BraceCocycle

/-- The transformed map $\overline{f}(x, y) = -f(x, x \cdot y) + g(x, y)$ of Lemma 2.4
(equation (2.8)), where $x \cdot y = \lambda_{x^{-1}}(y)$ in the linear cycle set associated
to a left brace $X$. -/
def braceBarF {X A : Type*} [_root_.LeftBrace X] [AddCommGroup A]
    (f g : X × X → A) (p : X × X) : A :=
  -f (p.1, _root_.LeftBrace.lambda p.1⁻¹ p.2) + g p

@[simp, grind =]
lemma braceBarF_apply {X A : Type*} [_root_.LeftBrace X] [AddCommGroup A]
    (f g : X × X → A) (x y : X) :
    braceBarF f g (x, y) = -f (x, _root_.LeftBrace.lambda x⁻¹ y) + g (x, y) :=
  rfl

/-- Lemma 2.4 (``): for a left brace $(X, \circ, +)$, an abelian
group $A$, and maps $f, g : X \times X \to A$, the set $X \times A$ with operations
$(x, a) + (y, b) = (x + y, a + b + g(x, y))$ and
$(x, a) \circ (y, b) = (x \circ y, a + b + f(x, y))$ is a left brace if and only if
$(\overline{f}, g)$ is a 2-cocycle of the associated linear cycle set $(X, \cdot, +)$. -/
theorem isLeftBrace_braceExt_iff {X A : Type*} [_root_.LeftBrace X] [AddCommGroup A]
    (f g : X × X → A) :
    (∃ inst : _root_.LeftBrace (CocycleExt X A f g),
      (∀ p q : CocycleExt X A f g,
        (let _ := inst.toAddCommGroup; p + q) = CocycleExt.rawAdd p q) ∧
      (∀ p q : CocycleExt X A f g,
        (let _ := inst; p * q) = ⟨p.fst * q.fst, p.snd + q.snd + f (p.fst, q.fst)⟩)) ↔
      @IsTwoCocycle X A (LeftBrace.toLinearCycleSet X) _ (braceBarF f g) g := by
  let instX : LinearCycleSet X := LeftBrace.toLinearCycleSet X
  let e : CocycleExt X A f g ≃ CocycleExt X A (braceBarF f g) g :=
    { toFun := fun p ↦ ⟨p.fst, p.snd⟩
      invFun := fun p ↦ ⟨p.fst, p.snd⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨?_, ?_⟩
  · rintro ⟨instB, hadd, hmul⟩
    let instLCS0 : LinearCycleSet (CocycleExt X A f g) := @LeftBrace.toLinearCycleSet _ instB
    let instAddBar : AddCommGroup (CocycleExt X A (braceBarF f g) g) :=
      { zero := e (@Zero.zero _ instLCS0.toAddCommGroup.toZero)
        add := fun p q ↦ e (let _ := instLCS0.toAddCommGroup; e.symm p + e.symm q)
        neg := fun p ↦ e (let _ := instLCS0.toAddCommGroup; -(e.symm p))
        sub := fun p q ↦ e (let _ := instLCS0.toAddCommGroup; e.symm p - e.symm q)
        nsmul := fun n p ↦ e (let _ := instLCS0.toAddCommGroup; n • e.symm p)
        zsmul := fun n p ↦ e (let _ := instLCS0.toAddCommGroup; n • e.symm p)
        add_assoc := fun p q r ↦ by
          change e (let _ := instLCS0.toAddCommGroup;
              e.symm (e (e.symm p + e.symm q)) + e.symm r) =
            e (let _ := instLCS0.toAddCommGroup;
              e.symm p + e.symm (e (e.symm q + e.symm r)))
          simp only [Equiv.symm_apply_apply]
          exact congrArg e (@add_assoc _ instLCS0.toAddCommGroup.toAddSemigroup _ _ _)
        zero_add := fun p ↦ by
          change e (let _ := instLCS0.toAddCommGroup; e.symm (e 0) + e.symm p) = p
          simp only [Equiv.symm_apply_apply, @zero_add _ instLCS0.toAddCommGroup.toAddZeroClass,
            Equiv.apply_symm_apply]
        add_zero := fun p ↦ by
          change e (let _ := instLCS0.toAddCommGroup; e.symm p + e.symm (e 0)) = p
          simp only [Equiv.symm_apply_apply, @add_zero _ instLCS0.toAddCommGroup.toAddZeroClass,
            Equiv.apply_symm_apply]
        neg_add_cancel := fun p ↦ by
          change e (let _ := instLCS0.toAddCommGroup; e.symm (e (-e.symm p)) + e.symm p) =
            e (@Zero.zero _ instLCS0.toAddCommGroup.toZero)
          simp only [Equiv.symm_apply_apply]
          exact congrArg e (@neg_add_cancel _ instLCS0.toAddCommGroup.toAddGroup (e.symm p))
        sub_eq_add_neg := fun p q ↦ by
          change e (let _ := instLCS0.toAddCommGroup; e.symm p - e.symm q) =
            e (let _ := instLCS0.toAddCommGroup; e.symm p + e.symm (e (-e.symm q)))
          simp only [Equiv.symm_apply_apply]
          exact congrArg e (@sub_eq_add_neg _ instLCS0.toAddCommGroup.toSubNegMonoid _ _)
        nsmul_zero := fun p ↦ congrArg e (@zero_nsmul _ instLCS0.toAddCommGroup.toAddMonoid _)
        nsmul_succ := fun n p ↦ by
          change e (let _ := instLCS0.toAddCommGroup; (n + 1) • e.symm p) =
            e (let _ := instLCS0.toAddCommGroup; e.symm (e (n • e.symm p)) + e.symm p)
          simp only [Equiv.symm_apply_apply]
          exact congrArg e (@succ_nsmul _ instLCS0.toAddCommGroup.toAddMonoid _ n)
        zsmul_zero' := fun p ↦ congrArg e (@zero_zsmul _ instLCS0.toAddCommGroup.toSubNegMonoid _)
        zsmul_succ' := fun n p ↦ by
          change e (let _ := instLCS0.toAddCommGroup; (Int.ofNat n.succ) • e.symm p) =
            e (let _ := instLCS0.toAddCommGroup; e.symm (e ((Int.ofNat n) • e.symm p)) + e.symm p)
          simp only [Equiv.symm_apply_apply]
          exact congrArg e (@SubNegMonoid.zsmul_succ' _ instLCS0.toAddCommGroup.toSubNegMonoid n _)
        zsmul_neg' := fun n p ↦ by
          change e (let _ := instLCS0.toAddCommGroup; (Int.negSucc n) • e.symm p) =
            e (let _ := instLCS0.toAddCommGroup; -(e.symm (e ((↑n.succ : ℤ) • e.symm p))))
          simp only [Equiv.symm_apply_apply]
          exact congrArg e (@SubNegMonoid.zsmul_neg' _ instLCS0.toAddCommGroup.toSubNegMonoid n _)
        add_comm := fun p q ↦ congrArg e
          (@add_comm _ instLCS0.toAddCommGroup.toAddCommMagma _ _) }
    let instLCSBar : LinearCycleSet (CocycleExt X A (braceBarF f g) g) :=
      @LinearCycleSet.ofAddCommGroup (CocycleExt X A (braceBarF f g) g) instAddBar
        (fun p ↦ (e.symm.trans (@YangBaxter.CycleSet.sigma _ instLCS0.toCycleSet (e.symm p))).trans
          e)
        (fun p q r ↦ by
          change e (@YangBaxter.CycleSet.sigma _ instLCS0.toCycleSet (e.symm p)
              (e.symm (e (let _ := instLCS0.toAddCommGroup; e.symm q + e.symm r)))) =
            e (let _ := instLCS0.toAddCommGroup;
              e.symm (e (@YangBaxter.CycleSet.sigma _ instLCS0.toCycleSet (e.symm p) (e.symm q))) +
              e.symm (e (@YangBaxter.CycleSet.sigma _ instLCS0.toCycleSet (e.symm p) (e.symm r))))
          simp only [Equiv.symm_apply_apply]
          exact congrArg e (@LinearCycleSet.sigma_add _ instLCS0 (e.symm p) (e.symm q) (e.symm r)))
        (fun p q r ↦ by
          change e (@YangBaxter.CycleSet.sigma _ instLCS0.toCycleSet
              (e.symm (e (let _ := instLCS0.toAddCommGroup; e.symm p + e.symm q))) (e.symm r)) =
            e (@YangBaxter.CycleSet.sigma _ instLCS0.toCycleSet
              (e.symm (e (@YangBaxter.CycleSet.sigma _ instLCS0.toCycleSet (e.symm p) (e.symm q))))
              (e.symm (e (@YangBaxter.CycleSet.sigma _ instLCS0.toCycleSet (e.symm p) (e.symm r)))))
          simp only [Equiv.symm_apply_apply]
          exact congrArg e (@LinearCycleSet.add_sigma _ instLCS0 (e.symm p) (e.symm q) (e.symm r)))
    refine (@isLinearCycleSet_cocycleExt_iff X A instX _ (braceBarF f g) g).mp
      ⟨instLCSBar, fun p q ↦ ?_, fun p q ↦ ?_⟩
    · change e (let _ := instB.toAddCommGroup; e.symm p + e.symm q) = CocycleExt.rawAdd p q
      rw [hadd]
      rfl
    · change e (@YangBaxter.CycleSet.sigma _ instLCS0.toCycleSet (e.symm p) (e.symm q)) =
        @CocycleExt.rawMul X A instX _ (braceBarF f g) g p q
      apply e.symm.injective
      rw [Equiv.symm_apply_apply]
      let p0 := e.symm p
      let q0 := e.symm q
      let r0 : CocycleExt X A f g :=
        e.symm (@CocycleExt.rawMul X A instX _ (braceBarF f g) g p q)
      have hmul_rel :
          (let _ := instB;
            p0 * (@YangBaxter.CycleSet.sigma (CocycleExt X A f g) instLCS0.toCycleSet p0 q0)) =
          (let _ := instB.toAddCommGroup; p0 + q0) := by
        change (let _ := instB; p0 * (@_root_.LeftBrace.sigmaPerm _ instB p0 q0)) =
          (let _ := instB.toAddCommGroup; p0 + q0)
        have h1 : (let _ := instB; p0 * (@_root_.LeftBrace.lambda _ instB p0⁻¹ q0)) =
            (let _ := instB.toAddCommGroup; p0 + q0) :=
          (@_root_.LeftBrace.add_eq_mul_lambda_inv _ instB p0 q0).symm
        simpa only [@_root_.LeftBrace.sigmaPerm_apply _ instB] using h1
      rw [hadd] at hmul_rel
      have hmul_target :
          (let _ := instB; p0 * r0) = CocycleExt.rawAdd p0 q0 := by
        rw [hmul]
        ext
        · change p0.fst * (_root_.LeftBrace.lambda p0.fst⁻¹ q0.fst) = p0.fst + q0.fst
          exact (_root_.LeftBrace.add_eq_mul_lambda_inv p0.fst q0.fst).symm
        · change p0.snd + (q0.snd + braceBarF f g (p0.fst, q0.fst)) +
              f (p0.fst, _root_.LeftBrace.lambda p0.fst⁻¹ q0.fst) =
            p0.snd + q0.snd + g (p0.fst, q0.fst)
          simp only [braceBarF_apply]
          abel
      have heq_prod :
          (let _ := instB;
            p0 * (@YangBaxter.CycleSet.sigma (CocycleExt X A f g) instLCS0.toCycleSet p0 q0)) =
          (let _ := instB; p0 * r0) :=
        hmul_rel.trans hmul_target.symm
      let _ := instB.toGroup
      exact mul_left_cancel heq_prod
  · intro hcoc
    let instLCS : LinearCycleSet (CocycleExt X A (braceBarF f g) g) :=
      @CocycleExt.instLinearCycleSet X A instX _ (braceBarF f g) g hcoc
    let instB0 : _root_.LeftBrace (CocycleExt X A (braceBarF f g) g) :=
      @LinearCycleSet.toLeftBrace _ instLCS
    let instB : _root_.LeftBrace (CocycleExt X A f g) :=
      { toAddCommGroup :=
          @CocycleExt.addCommGroupOfCocycle X A instX _ f g hcoc.g_symm hcoc.g_cocycle
        one := e.symm (@One.one _ instB0.toOne)
        mul := fun p q ↦ e.symm (let _ := instB0; e p * e q)
        inv := fun p ↦ e.symm (let _ := instB0; (e p)⁻¹)
        mul_assoc := fun p q r ↦ by
          change e.symm (let _ := instB0; e (e.symm (e p * e q)) * e r) =
            e.symm (let _ := instB0; e p * e (e.symm (e q * e r)))
          simp only [Equiv.apply_symm_apply]
          exact congrArg e.symm (@mul_assoc _ instB0.toSemigroup (e p) (e q) (e r))
        one_mul := fun p ↦ by
          change e.symm (let _ := instB0; e (e.symm 1) * e p) = p
          simp only [Equiv.apply_symm_apply, @one_mul _ instB0.toMulOneClass,
            Equiv.symm_apply_apply]
        mul_one := fun p ↦ by
          change e.symm (let _ := instB0; e p * e (e.symm 1)) = p
          simp only [Equiv.apply_symm_apply, @mul_one _ instB0.toMulOneClass,
            Equiv.symm_apply_apply]
        inv_mul_cancel := fun p ↦ by
          change e.symm (let _ := instB0; e (e.symm (e p)⁻¹) * e p) = e.symm 1
          simp only [Equiv.apply_symm_apply, @inv_mul_cancel _ instB0.toGroup]
        mul_add_add_self := fun p q r ↦ by
          have hadd_e : ∀ u v : CocycleExt X A f g,
              e (CocycleExt.rawAdd u v) =
                (let _ := instB0.toAddCommGroup; e u + e v) := fun _ _ ↦ rfl
          change CocycleExt.rawAdd
              (e.symm (let _ := instB0;
                e p * e (CocycleExt.rawAdd q r))) p =
            CocycleExt.rawAdd
              (e.symm (let _ := instB0; e p * e q))
              (e.symm (let _ := instB0; e p * e r))
          apply e.injective
          rw [hadd_e, hadd_e, hadd_e, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
            Equiv.apply_symm_apply]
          exact @instB0.mul_add_add_self (e p) (e q) (e r) }
    refine ⟨instB, fun _ _ ↦ rfl, fun p q ↦ ?_⟩
    change e.symm (let _ := instB0; e p * e q) = ⟨p.fst * q.fst, p.snd + q.snd + f (p.fst, q.fst)⟩
    have hmul0 : (let _ := instB0; e p * e q) =
        (let _ := instLCS.toAddCommGroup;
          e p + (@YangBaxter.CycleSet.sigma _ instLCS.toCycleSet (e p)).symm (e q)) :=
      @LinearCycleSet.toLeftBrace_mul _ instLCS (e p) (e q)
    rw [hmul0]
    ext
    · change p.fst + _root_.LeftBrace.lambda p.fst q.fst = p.fst * q.fst
      exact (_root_.LeftBrace.mul_eq_add_lambdaFun p.fst q.fst).symm
    · change p.snd + (q.snd - braceBarF f g (p.fst, _root_.LeftBrace.lambda p.fst q.fst)) +
          g (p.fst, _root_.LeftBrace.lambda p.fst q.fst) =
        p.snd + q.snd + f (p.fst, q.fst)
      have hlam :
          _root_.LeftBrace.lambda p.fst⁻¹ (_root_.LeftBrace.lambda p.fst q.fst) = q.fst := by
        rw [← _root_.LeftBrace.lambda_mul_apply, inv_mul_cancel, _root_.LeftBrace.lambda_one_apply]
      simp only [braceBarF_apply, hlam]
      abel

end BraceCocycle

end Papers.arxiv_2102_12709
