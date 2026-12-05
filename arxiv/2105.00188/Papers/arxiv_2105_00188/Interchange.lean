module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uli Fahrenberg, Christian Johnsen, Georg
   Struth, Krzysztof Ziemiański, "lr-Multisemigroups and Modal Convolution Algebras",
   arXiv:2105.00188 (v1), https://arxiv.org/abs/2105.00188. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00188.Convolution
public import Papers.arxiv_2105_00188.ModalQuantale

/-!
# Modal Concurrent Convolution Quantales and Weak Interchange Laws

Formalization of Section 10 (`\label{S:modal-chantales}`, lines 2453–2631) of
`arXiv:2105.00188v1` under standard Lean axioms:

1. Diamond-free bundled classes `InterchangeLRMultisemigroup`, `LocalInterchangeLRMultisemigroup`,
   `InterchangeQuantale`, and `ModalInterchangeQuantale`.
2. Unit inequality $1_0 \le 1_1$ and the six valid Eckmann–Hilton inequalities under $1_0 = 1_1$
   (with the repaired fifth inequality `InterchangeQuantale.mul₀_mul₁_swap_le`).
3. Convolution lifting `(Modal)InterchangeQuantale (Conv X Q)` and commutativity correspondences
   for $\ast_1$ from $\odot_1$ and $\cdot_1$.
4. Weak automorphism laws `WeakAutoX`, `WeakAutoQ`, convolution lifting `weakAutoQ_conv`, point
   $\delta$-identities for $\Dom_0$/$\Cod_0$, and correspondences `weakAutoQ_of_conv` and
   `weakAutoX_of_conv`.

## Formalization Notes
- Line 2515 prints $\alpha \cdot_0 (\beta \cdot_1 \gamma) \le \beta \cdot_0 (\alpha \cdot_1
  \gamma)$, refuted in `Errata.lean` (`fifth_eckmann_hilton_counterexample`); the valid inequality
  is $\alpha \cdot_0 (\beta \cdot_1 \gamma) \le \beta \cdot_1 (\alpha \cdot_0 \gamma)$.
- Lines 2614–2619: an arbitrary witness $(x, y, z)$ with $z \in \ell_0(x) \odot_1 \ell_0(y)$ need
  not lie in $\ell_0(x \odot_1 y)$; choosing $(\ell_1(x), x, \ell_0(x))$ via
  `lr₁.leftMap_mcomp_self` still yields `WeakAutoQ Q`.
-/

public section

namespace Papers.arxiv_2105_00188

universe u v

/-! ### 1. Interchange $\ell r$-Multisemigroups and Interchange Quantales -/

/-- Two $\ell r$-multisemigroup structures `(lr₀, lr₁)` on `X` satisfying weak interchange
`(w ⊙₁ x) ⊙₀ (y ⊙₁ z) ⊆ (w ⊙₀ y) ⊙₁ (x ⊙₀ z)` (bundled to avoid typeclass diamonds). -/
class InterchangeLRMultisemigroup (X : Type u) where
  /-- Sequential / horizontal $\ell r$-multisemigroup `(X, ⊙₀, ℓ₀, r₀)`. -/
  lr₀ : LRMultisemigroup X
  /-- Concurrent / vertical $\ell r$-multisemigroup `(X, ⊙₁, ℓ₁, r₁)`. -/
  lr₁ : LRMultisemigroup X
  /-- Weak interchange law `(w ⊙₁ x) ⊙₀ (y ⊙₁ z) ⊆ (w ⊙₀ y) ⊙₁ (x ⊙₀ z)`. -/
  interchange_mcomp : ∀ w x y z : X,
    Hyperop.hopSet lr₀.mcomp (lr₁.mcomp w x) (lr₁.mcomp y z) ⊆
      Hyperop.hopSet lr₁.mcomp (lr₀.mcomp w y) (lr₀.mcomp x z)

namespace InterchangeLRMultisemigroup

/-- Sequential source-unit set `X_{ℓ₀}`. -/
def leftUnits₀ (X : Type u) [InterchangeLRMultisemigroup X] : Set X :=
  @leftUnits X lr₀.toLRMultimagma
/-- Concurrent source-unit set `X_{ℓ₁}`. -/
def leftUnits₁ (X : Type u) [InterchangeLRMultisemigroup X] : Set X :=
  @leftUnits X lr₁.toLRMultimagma

variable {X : Type u} [InterchangeLRMultisemigroup X]

/-- Sequential multioperation `x ⊙₀ y`. -/
def mcomp₀ (x y : X) : Set X := lr₀.mcomp x y
/-- Concurrent multioperation `x ⊙₁ y`. -/
def mcomp₁ (x y : X) : Set X := lr₁.mcomp x y
/-- Sequential source map `ℓ₀ : X → X`. -/
def leftMap₀ (x : X) : X := lr₀.leftMap x
/-- Sequential target map `r₀ : X → X`. -/
def rightMap₀ (x : X) : X := lr₀.rightMap x
/-- Concurrent source map `ℓ₁ : X → X`. -/
def leftMap₁ (x : X) : X := lr₁.leftMap x
/-- Concurrent target map `r₁ : X → X`. -/
def rightMap₁ (x : X) : X := lr₁.rightMap x
lemma mcomp₀_def : (mcomp₀ (X := X)) = fun x y ↦ lr₀.mcomp x y := by rfl
lemma mcomp₁_def : (mcomp₁ (X := X)) = fun x y ↦ lr₁.mcomp x y := by rfl
lemma leftMap₀_def : (leftMap₀ (X := X)) = fun x ↦ lr₀.leftMap x := by rfl
lemma rightMap₀_def : (rightMap₀ (X := X)) = fun x ↦ lr₀.rightMap x := by rfl
lemma leftMap₁_def : (leftMap₁ (X := X)) = fun x ↦ lr₁.leftMap x := by rfl
lemma rightMap₁_def : (rightMap₁ (X := X)) = fun x ↦ lr₁.rightMap x := by rfl
@[simp] lemma mcomp₀_apply (x y : X) : mcomp₀ x y = lr₀.mcomp x y := by rfl
@[simp] lemma mcomp₁_apply (x y : X) : mcomp₁ x y = lr₁.mcomp x y := by rfl
@[simp] lemma leftMap₀_apply (x : X) : leftMap₀ x = lr₀.leftMap x := by rfl
@[simp] lemma rightMap₀_apply (x : X) : rightMap₀ x = lr₀.rightMap x := by rfl
@[simp] lemma leftMap₁_apply (x : X) : leftMap₁ x = lr₁.leftMap x := by rfl
@[simp] lemma rightMap₁_apply (x : X) : rightMap₁ x = lr₁.rightMap x := by rfl
@[simp] lemma mem_leftUnits₀_iff {x : X} : x ∈ leftUnits₀ X ↔ lr₀.leftMap x = x :=
  @mem_leftUnits_iff X lr₀.toLRMultimagma x
@[simp] lemma mem_leftUnits₁_iff {x : X} : x ∈ leftUnits₁ X ↔ lr₁.leftMap x = x :=
  @mem_leftUnits_iff X lr₁.toLRMultimagma x

end InterchangeLRMultisemigroup

/-- Local interchange $\ell r$-multisemigroup: both `lr₀` and `lr₁` are $\ell r$-local. -/
class LocalInterchangeLRMultisemigroup (X : Type u) extends InterchangeLRMultisemigroup X where
  /-- $\ell r$-locality of `(X, ⊙₀, ℓ₀, r₀)`. -/
  lr_local₀ : @IsLRLocal X lr₀.toLRMultimagma
  /-- $\ell r$-locality of `(X, ⊙₁, ℓ₁, r₁)`. -/
  lr_local₁ : @IsLRLocal X lr₁.toLRMultimagma

namespace LocalInterchangeLRMultisemigroup
/-- Sequential `LocalLRMultisemigroup X` view (helper `def`, not a global instance). -/
@[instance_reducible] def toLocalLRMultisemigroup₀ (X : Type u)
    [LocalInterchangeLRMultisemigroup X] : LocalLRMultisemigroup X where
  toLRMultisemigroup := InterchangeLRMultisemigroup.lr₀
  lr_local := lr_local₀
/-- Concurrent `LocalLRMultisemigroup X` view (helper `def`, not a global instance). -/
@[instance_reducible] def toLocalLRMultisemigroup₁ (X : Type u)
    [LocalInterchangeLRMultisemigroup X] : LocalLRMultisemigroup X where
  toLRMultisemigroup := InterchangeLRMultisemigroup.lr₁
  lr_local := lr_local₁
end LocalInterchangeLRMultisemigroup

/-- Two unital quantales `(q₀, q₁)` on `Q` satisfying weak interchange
`(a ·₁ b) ·₀ (c ·₁ d) ≤ (a ·₀ c) ·₁ (b ·₀ d)`. -/
class InterchangeQuantale (Q : Type u) [CompleteLattice Q] where
  /-- Sequential / horizontal unital quantale `(Q, ≤, ·₀, 1₀)`. -/
  q₀ : UnitalQuantale Q
  /-- Concurrent / vertical unital quantale `(Q, ≤, ·₁, 1₁)`. -/
  q₁ : UnitalQuantale Q
  /-- Weak interchange law `(a ·₁ b) ·₀ (c ·₁ d) ≤ (a ·₀ c) ·₁ (b ·₀ d)`. -/
  interchange : ∀ a b c d : Q,
    q₀.mul (q₁.mul a b) (q₁.mul c d) ≤ q₁.mul (q₀.mul a c) (q₀.mul b d)

/-- Two modal quantales `(mq₀, mq₁)` on `Q` satisfying weak interchange
`(a ·₁ b) ·₀ (c ·₁ d) ≤ (a ·₀ c) ·₁ (b ·₀ d)`. -/
class ModalInterchangeQuantale (Q : Type u) [CompleteLattice Q] where
  /-- Sequential / horizontal modal quantale. -/
  mq₀ : ModalQuantale Q
  /-- Concurrent / vertical modal quantale. -/
  mq₁ : ModalQuantale Q
  /-- Weak interchange law `(a ·₁ b) ·₀ (c ·₁ d) ≤ (a ·₀ c) ·₁ (b ·₀ d)`. -/
  interchange : ∀ a b c d : Q,
    mq₀.mul (mq₁.mul a b) (mq₁.mul c d) ≤ mq₁.mul (mq₀.mul a c) (mq₀.mul b d)

namespace ModalInterchangeQuantale
/-- View a `ModalInterchangeQuantale` as an `InterchangeQuantale` (not a global instance). -/
@[instance_reducible] def toInterchangeQuantale (Q : Type u) [CompleteLattice Q]
    [ModalInterchangeQuantale Q] : InterchangeQuantale Q where
  q₀ := mq₀.toUnitalQuantale
  q₁ := mq₁.toUnitalQuantale
  interchange := interchange
end ModalInterchangeQuantale

open InterchangeLRMultisemigroup (lr₀ lr₁)
open ModalInterchangeQuantale (mq₀ mq₁)

/-! ### 2. Unit Inequality and Eckmann–Hilton Collapse -/

private lemma uq_one_mul {Q : Type u} [CompleteLattice Q] (q : UnitalQuantale Q) (a : Q) :
    q.mul q.one a = a := @one_mul Q q.toMulOneClass a
private lemma uq_mul_one {Q : Type u} [CompleteLattice Q] (q : UnitalQuantale Q) (a : Q) :
    q.mul a q.one = a := @mul_one Q q.toMulOneClass a
private lemma uq_mul_bot {Q : Type u} [CompleteLattice Q] (q : UnitalQuantale Q) (a : Q) :
    q.mul a ⊥ = ⊥ := @NonUnitalPrequantale.mul_bot Q _ q.toPrequantale.toNonUnitalPrequantale a
private lemma uq_mul_iSup {Q : Type u} [CompleteLattice Q] (q : UnitalQuantale Q) {ι : Sort*}
    (a : Q) (f : ι → Q) : q.mul a (⨆ i, f i) = ⨆ i, q.mul a (f i) :=
  @NonUnitalPrequantale.mul_iSup_distrib Q _ q.toPrequantale.toNonUnitalPrequantale ι a f
private lemma uq_iSup_mul {Q : Type u} [CompleteLattice Q] (q : UnitalQuantale Q) {ι : Sort*}
    (f : ι → Q) (b : Q) : q.mul (⨆ i, f i) b = ⨆ i, q.mul (f i) b :=
  @NonUnitalPrequantale.iSup_mul_distrib Q _ q.toPrequantale.toNonUnitalPrequantale ι f b
private lemma mul_propVal_pos {Q : Type v} [CompleteLattice Q] (q : UnitalQuantale Q)
    {o : One Q} (ho : o = q.toOne := by rfl) (a : Q) {P : Prop} (h : P) :
    q.mul a (@Conv.propVal Q _ o P) = a := by
  subst ho; rw [@Conv.propVal_pos Q _ q.toOne P h]; exact @mul_one Q q.toMulOneClass a
private lemma mul_propVal_neg {Q : Type v} [CompleteLattice Q] (q : UnitalQuantale Q)
    (o : One Q) (a : Q) {P : Prop} (h : ¬P) : q.mul a (@Conv.propVal Q _ o P) = ⊥ := by
  rw [@Conv.propVal_neg Q _ o P h]; exact uq_mul_bot q a

namespace InterchangeQuantale

variable {Q : Type u} [CompleteLattice Q] [InterchangeQuantale Q]

/-- Unit inequality `1₀ ≤ 1₁` in any interchange quantale (`chantale.tex`, line 2508). -/
theorem one₀_le_one₁ : (q₀ (Q := Q)).one ≤ q₁.one := by
  have h := interchange (Q := Q) q₀.one q₁.one q₁.one q₀.one
  rwa [uq_mul_one q₁, uq_one_mul q₁, uq_one_mul q₀, uq_mul_one q₀, uq_one_mul q₀,
    uq_mul_one q₁] at h
/-- Eckmann–Hilton inequality `α ·₀ β ≤ α ·₁ β` when `1₀ = 1₁`. -/
theorem mul₀_le_mul₁ (h1 : (q₀ (Q := Q)).one = q₁.one) (α β : Q) :
    q₀.mul α β ≤ q₁.mul α β := by
  have h := interchange (Q := Q) α q₁.one q₁.one β
  rwa [uq_mul_one q₁, uq_one_mul q₁, ← h1, uq_mul_one q₀, uq_one_mul q₀] at h
/-- Eckmann–Hilton swap inequality `α ·₀ β ≤ β ·₁ α` when `1₀ = 1₁`. -/
theorem mul₀_le_mul₁_swap (h1 : (q₀ (Q := Q)).one = q₁.one) (α β : Q) :
    q₀.mul α β ≤ q₁.mul β α := by
  have h := interchange (Q := Q) q₁.one α β q₁.one
  rwa [uq_one_mul q₁, uq_mul_one q₁, ← h1, uq_one_mul q₀, uq_mul_one q₀] at h
/-- Eckmann–Hilton reassociation `α ·₀ (β ·₁ γ) ≤ (α ·₀ β) ·₁ γ` when `1₀ = 1₁`. -/
theorem mul₀_mul₁_le_mul₁_mul₀ (h1 : (q₀ (Q := Q)).one = q₁.one) (α β γ : Q) :
    q₀.mul α (q₁.mul β γ) ≤ q₁.mul (q₀.mul α β) γ := by
  have h := interchange (Q := Q) α q₁.one β γ
  rwa [uq_mul_one q₁, ← h1, uq_one_mul q₀] at h
/-- Eckmann–Hilton reassociation `(α ·₁ β) ·₀ γ ≤ α ·₁ (β ·₀ γ)` when `1₀ = 1₁`. -/
theorem mul₁_mul₀_le_mul₁_mul₀ (h1 : (q₀ (Q := Q)).one = q₁.one) (α β γ : Q) :
    q₀.mul (q₁.mul α β) γ ≤ q₁.mul α (q₀.mul β γ) := by
  have h := interchange (Q := Q) α β q₁.one γ
  rwa [uq_one_mul q₁, ← h1, uq_mul_one q₀] at h
/-- Repaired fifth Eckmann–Hilton inequality `α ·₀ (β ·₁ γ) ≤ β ·₁ (α ·₀ γ)` when `1₀ = 1₁`
(replacing `β ·₀ (α ·₁ γ)` at `chantale.tex` line 2515; see `Errata.lean`). -/
theorem mul₀_mul₁_swap_le (h1 : (q₀ (Q := Q)).one = q₁.one) (α β γ : Q) :
    q₀.mul α (q₁.mul β γ) ≤ q₁.mul β (q₀.mul α γ) := by
  have h := interchange (Q := Q) q₁.one α β γ
  rwa [uq_one_mul q₁, ← h1, uq_one_mul q₀] at h
/-- Sixth Eckmann–Hilton inequality `(α ·₁ β) ·₀ γ ≤ (α ·₀ γ) ·₁ β` when `1₀ = 1₁`. -/
theorem mul₁_mul₀_swap_le (h1 : (q₀ (Q := Q)).one = q₁.one) (α β γ : Q) :
    q₀.mul (q₁.mul α β) γ ≤ q₁.mul (q₀.mul α γ) β := by
  have h := interchange (Q := Q) α β γ q₁.one
  rwa [uq_mul_one q₁, ← h1, uq_mul_one q₀] at h

end InterchangeQuantale

/-! ### 3. Convolution Lifting Theorem and Commutativity -/

private lemma convMul_apply {X : Type u} {Q : Type v} [CompleteLattice Q]
    (l : LRMultisemigroup X) (q : UnitalQuantale Q) (f g : Conv X Q) (x : X) :
    (@Conv.instUnitalQuantale X Q l _ q).mul f g x =
      ⨆ (y : X) (z : X) (_ : x ∈ l.mcomp y z), q.mul (f y) (g z) :=
  @Conv.mul_apply X Q l.toMultimagma _ q.toMul f g x

private theorem conv_interchange_aux {X : Type u} {Q : Type v} [CompleteLattice Q]
    (l₀ l₁ : LRMultisemigroup X) (q₀ q₁ : UnitalQuantale Q)
    (hX : ∀ w x y z : X, Hyperop.hopSet l₀.mcomp (l₁.mcomp w x) (l₁.mcomp y z) ⊆
      Hyperop.hopSet l₁.mcomp (l₀.mcomp w y) (l₀.mcomp x z))
    (hQ : ∀ a b c d : Q, q₀.mul (q₁.mul a b) (q₁.mul c d) ≤ q₁.mul (q₀.mul a c) (q₀.mul b d))
    (f g h k : Conv X Q) :
    (@Conv.instUnitalQuantale X Q l₀ _ q₀).mul ((@Conv.instUnitalQuantale X Q l₁ _ q₁).mul f g)
        ((@Conv.instUnitalQuantale X Q l₁ _ q₁).mul h k) ≤
      (@Conv.instUnitalQuantale X Q l₁ _ q₁).mul ((@Conv.instUnitalQuantale X Q l₀ _ q₀).mul f h)
        ((@Conv.instUnitalQuantale X Q l₀ _ q₀).mul g k) := by
  let nq₁ : NonUnitalPrequantale Q := q₁.toPrequantale.toNonUnitalPrequantale
  intro x; rw [convMul_apply l₀ q₀]; refine iSup₂_le fun u v ↦ iSup_le fun hxuv ↦ ?_
  rw [convMul_apply l₁ q₁, convMul_apply l₁ q₁]; simp only [uq_iSup_mul q₀, uq_mul_iSup q₀]
  refine iSup_le fun w ↦ iSup_le fun y ↦ iSup_le fun huwy ↦
    iSup_le fun y' ↦ iSup_le fun z ↦ iSup_le fun hvz ↦ ?_
  have hx := hX w y y' z (Hyperop.mem_hopSet_iff.mpr ⟨u, huwy, v, hvz, hxuv⟩)
  rcases Hyperop.mem_hopSet_iff.mp hx with ⟨p, hwp, r, hyr, hpxr⟩
  have hp : q₀.mul (f w) (h y') ≤ (@Conv.instUnitalQuantale X Q l₀ _ q₀).mul f h p :=
    (convMul_apply l₀ q₀ f h p).symm ▸ le_iSup₂_of_le w y' (le_iSup_of_le hwp le_rfl)
  have hr : q₀.mul (g y) (k z) ≤ (@Conv.instUnitalQuantale X Q l₀ _ q₀).mul g k r :=
    (convMul_apply l₀ q₀ g k r).symm ▸ le_iSup₂_of_le y z (le_iSup_of_le hyr le_rfl)
  refine ((hQ (f w) (g y) (h y') (k z)).trans
    ((@NonUnitalPrequantale.mul_mono_left _ _ nq₁ _ _ hp _).trans
      (@NonUnitalPrequantale.mul_mono_right _ _ nq₁ _ _ _ hr))).trans ?_
  rw [convMul_apply l₁ q₁]; exact le_iSup₂_of_le p r (le_iSup_of_le hpxr le_rfl)

namespace Conv

/-- Convolution lifting of `InterchangeQuantale` over any `InterchangeLRMultisemigroup X`. -/
noncomputable instance instInterchangeQuantale {X : Type u} {Q : Type v}
    [InterchangeLRMultisemigroup X] [CompleteLattice Q] [InterchangeQuantale Q] :
    InterchangeQuantale (Conv X Q) where
  q₀ := @Conv.instUnitalQuantale X Q lr₀ _ InterchangeQuantale.q₀
  q₁ := @Conv.instUnitalQuantale X Q lr₁ _ InterchangeQuantale.q₁
  interchange := by
    exact conv_interchange_aux lr₀ lr₁ InterchangeQuantale.q₀ InterchangeQuantale.q₁
      InterchangeLRMultisemigroup.interchange_mcomp InterchangeQuantale.interchange

/-- Convolution lifting of `ModalInterchangeQuantale` over `LocalInterchangeLRMultisemigroup X`
(`chantale.tex`, Section 10 theorem, lines 2532–2536). -/
noncomputable instance instModalInterchangeQuantale {X : Type u} {Q : Type v}
    [LocalInterchangeLRMultisemigroup X] [CompleteLattice Q] [ModalInterchangeQuantale Q] :
    ModalInterchangeQuantale (Conv X Q) where
  mq₀ := @Conv.instModalQuantale X Q
    (LocalInterchangeLRMultisemigroup.toLocalLRMultisemigroup₀ X) _ mq₀
  mq₁ := @Conv.instModalQuantale X Q
    (LocalInterchangeLRMultisemigroup.toLocalLRMultisemigroup₁ X) _ mq₁
  interchange := by
    exact conv_interchange_aux lr₀ lr₁ mq₀.toUnitalQuantale mq₁.toUnitalQuantale
      InterchangeLRMultisemigroup.interchange_mcomp ModalInterchangeQuantale.interchange

@[simp] lemma conv_iq_mul₀_apply {X : Type u} {Q : Type v} [InterchangeLRMultisemigroup X]
    [CompleteLattice Q] [InterchangeQuantale Q] (f g : Conv X Q) (x : X) :
    (InterchangeQuantale.q₀ (Q := Conv X Q)).mul f g x =
      ⨆ (y : X) (z : X) (_ : x ∈ lr₀.mcomp y z), InterchangeQuantale.q₀.mul (f y) (g z) :=
  @Conv.mul_apply X Q lr₀.toMultimagma _ InterchangeQuantale.q₀.toMul f g x
@[simp] lemma conv_iq_mul₁_apply {X : Type u} {Q : Type v} [InterchangeLRMultisemigroup X]
    [CompleteLattice Q] [InterchangeQuantale Q] (f g : Conv X Q) (x : X) :
    (InterchangeQuantale.q₁ (Q := Conv X Q)).mul f g x =
      ⨆ (y : X) (z : X) (_ : x ∈ lr₁.mcomp y z), InterchangeQuantale.q₁.mul (f y) (g z) :=
  @Conv.mul_apply X Q lr₁.toMultimagma _ InterchangeQuantale.q₁.toMul f g x
@[simp] lemma conv_miq_mul₀_apply {X : Type u} {Q : Type v} [LocalInterchangeLRMultisemigroup X]
    [CompleteLattice Q] [ModalInterchangeQuantale Q] (f g : Conv X Q) (x : X) :
    (mq₀ (Q := Conv X Q)).mul f g x =
      ⨆ (y : X) (z : X) (_ : x ∈ lr₀.mcomp y z), mq₀.mul (f y) (g z) :=
  @Conv.mul_apply X Q lr₀.toMultimagma _ mq₀.toMul f g x
@[simp] lemma conv_miq_mul₁_apply {X : Type u} {Q : Type v} [LocalInterchangeLRMultisemigroup X]
    [CompleteLattice Q] [ModalInterchangeQuantale Q] (f g : Conv X Q) (x : X) :
    (mq₁ (Q := Conv X Q)).mul f g x =
      ⨆ (y : X) (z : X) (_ : x ∈ lr₁.mcomp y z), mq₁.mul (f y) (g z) :=
  @Conv.mul_apply X Q lr₁.toMultimagma _ mq₁.toMul f g x
lemma conv_miq_dom₀_apply {X : Type u} {Q : Type v} [LocalInterchangeLRMultisemigroup X]
    [CompleteLattice Q] [ModalInterchangeQuantale Q] (f : Conv X Q) (y : X) :
    (mq₀ (Q := Conv X Q)).dom f y = ⨆ (x : X) (_ : lr₀.leftMap x = y), mq₀.dom (f x) :=
  @Conv.dom_apply X Q lr₀.toLRMultimagma _ mq₀.toModalPrequantale f y
lemma conv_miq_cod₀_apply {X : Type u} {Q : Type v} [LocalInterchangeLRMultisemigroup X]
    [CompleteLattice Q] [ModalInterchangeQuantale Q] (f : Conv X Q) (y : X) :
    (mq₀ (Q := Conv X Q)).cod f y = ⨆ (x : X) (_ : lr₀.rightMap x = y), mq₀.cod (f x) :=
  @Conv.cod_apply X Q lr₀.toLRMultimagma _ mq₀.toModalPrequantale f y

/-- General commutativity of convolution when `mcomp` on `X` and `(*)` on `Q` commute. -/
theorem mul_comm_of_isComm {X : Type u} {Q : Type v} [Multimagma X] [CompleteLattice Q] [Mul Q]
    (hX : Hyperop.IsComm (Multimagma.mcomp (X := X))) (hQ : ∀ a b : Q, a * b = b * a)
    (f g : Conv X Q) : f * g = g * f := by
  have hle : ∀ a b : Conv X Q, a * b ≤ b * a := fun a b x ↦ by
    rw [mul_apply, mul_apply]; refine iSup₂_le fun y z ↦ iSup_le fun hxyz ↦ ?_
    rw [hX y z] at hxyz; rw [hQ (a y) (b z)]
    exact le_iSup₂_of_le z y (le_iSup_of_le hxyz le_rfl)
  exact le_antisymm (hle f g) (hle g f)

end Conv

private lemma conv_miq_sdelta_mul₁ {X : Type u} {Q : Type v}
    [LocalInterchangeLRMultisemigroup X] [CompleteLattice Q] [ModalInterchangeQuantale Q]
    (x y : X) (α β : Q) :
    (mq₁ (Q := Conv X Q)).mul (Conv.sdelta x α) (Conv.sdelta y β) =
      ⨆ w ∈ lr₁.mcomp x y, Conv.sdelta w (mq₁.mul α β) :=
  @Conv.sdelta_mul_sdelta X Q lr₁.toMultimagma _ mq₁.toPrequantale.toNonUnitalPrequantale x y α β

private lemma biSup_sdelta_eval {X : Type u} {Q : Type v} [CompleteLattice Q]
    (q : UnitalQuantale Q) (o : One Q) (ho : o = q.toOne := by rfl) (S : Set X) (c : Q) (z : X) :
    (⨆ w ∈ S, Conv.sdelta w c) z = q.mul c (@Conv.propVal Q _ o (z ∈ S)) := by
  simp only [Conv.iSup_apply]
  by_cases hz : z ∈ S
  · rw [mul_propVal_pos q ho _ hz]
    refine le_antisymm (iSup₂_le fun w _ ↦ ?_) (le_iSup₂_of_le z hz (by simp))
    by_cases hzw : z = w
    · subst hzw; simp
    · rw [Conv.sdelta_apply_of_ne hzw]; exact bot_le
  · rw [mul_propVal_neg q o _ hz]
    refine le_antisymm (iSup₂_le fun w hw ↦ ?_) bot_le
    rw [Conv.sdelta_apply_of_ne (fun (h : z = w) ↦ hz (h ▸ hw))]

namespace ModalInterchangeQuantale

/-- Commutativity of concurrent convolution `mq₁.mul` on `Conv X Q` whenever `lr₁.mcomp` and
`mq₁.mul` are commutative (`chantale.tex`, lines 2552–2555). -/
theorem conv_mul₁_comm {X : Type u} {Q : Type v} [LocalInterchangeLRMultisemigroup X]
    [CompleteLattice Q] [ModalInterchangeQuantale Q]
    (hX : Hyperop.IsComm (lr₁ (X := X)).mcomp)
    (hQ : ∀ a b : Q, (mq₁ (Q := Q)).mul a b = mq₁.mul b a) (f g : Conv X Q) :
    (mq₁ (Q := Conv X Q)).mul f g = mq₁.mul g f :=
  @Conv.mul_comm_of_isComm X Q lr₁.toMultimagma _ mq₁.toMul hX hQ f g

/-- Converse correspondence `X + Q^X → Q` for commutativity of `mq₁.mul` when `X` is nonempty. -/
theorem mul₁_comm_of_conv {X : Type u} {Q : Type v} [LocalInterchangeLRMultisemigroup X]
    [CompleteLattice Q] [ModalInterchangeQuantale Q] [Nonempty X]
    (hconv : ∀ f g : Conv X Q, (mq₁ (Q := Conv X Q)).mul f g = mq₁.mul g f)
    (a b : Q) : (mq₁ (Q := Q)).mul a b = mq₁.mul b a := by
  obtain ⟨x⟩ := ‹Nonempty X›
  have hx : lr₁.leftMap x ∈ lr₁.mcomp (lr₁.leftMap x) (lr₁.leftMap x) := by
    rw [@leftMap_mcomp_leftMap_self X lr₁.toLRMultimagma x]; exact Set.mem_singleton _
  have hev := congrArg (fun k : Conv X Q ↦ k (lr₁.leftMap x))
    (hconv (Conv.sdelta (lr₁.leftMap x) a) (Conv.sdelta (lr₁.leftMap x) b))
  rwa [conv_miq_sdelta_mul₁, conv_miq_sdelta_mul₁,
    biSup_sdelta_eval mq₁.toUnitalQuantale mq₁.toOne rfl _ _ (lr₁.leftMap x),
    biSup_sdelta_eval mq₁.toUnitalQuantale mq₁.toOne rfl _ _ (lr₁.leftMap x),
    mul_propVal_pos mq₁.toUnitalQuantale rfl _ hx,
    mul_propVal_pos mq₁.toUnitalQuantale rfl _ hx] at hev

/-- Converse correspondence `Q + Q^X → X` for commutativity of `lr₁.mcomp` when `mq₁.one ≠ ⊥`. -/
theorem isComm₁_of_conv {X : Type u} {Q : Type v} [LocalInterchangeLRMultisemigroup X]
    [CompleteLattice Q] [ModalInterchangeQuantale Q] (hne : (mq₁ (Q := Q)).one ≠ ⊥)
    (hconv : ∀ f g : Conv X Q, (mq₁ (Q := Conv X Q)).mul f g = mq₁.mul g f) :
    Hyperop.IsComm (lr₁ (X := X)).mcomp := by
  intro x y; ext z
  have hmem : ∀ u v : X, z ∈ lr₁.mcomp u v ↔
      (mq₁ (Q := Conv X Q)).mul (@Conv.delta X Q _ mq₁.toOne u)
        (@Conv.delta X Q _ mq₁.toOne v) z = mq₁.one := by
    intro u v
    have hd : ∀ w : X, (@Conv.delta X Q _ mq₁.toOne w) = Conv.sdelta w mq₁.one := fun w ↦ by
      change @Conv.delta X Q _ mq₁.toOne w =
        Conv.sdelta w (@OfNat.ofNat Q 1 (@One.toOfNat1 Q mq₁.toOne))
      exact (@Conv.sdelta_one X Q _ mq₁.toOne w).symm
    rw [hd u, hd v, conv_miq_sdelta_mul₁, biSup_sdelta_eval mq₁.toUnitalQuantale mq₁.toOne rfl,
      uq_one_mul mq₁.toUnitalQuantale]
    by_cases hz : z ∈ lr₁.mcomp u v
    · rw [mul_propVal_pos mq₁.toUnitalQuantale rfl _ hz]; simp [hz]
    · rw [mul_propVal_neg mq₁.toUnitalQuantale _ _ hz]; simp [hz, hne.symm]
  rw [hmem x y, hmem y x, hconv (@Conv.delta X Q _ mq₁.toOne x) (@Conv.delta X Q _ mq₁.toOne y)]

end ModalInterchangeQuantale

/-! ### 4. Weak Automorphism Laws, Lemma, and Remark Correspondences -/

/-- Weak automorphism laws in `X`: `ℓ₀(x ⊙₁ y) ⊆ ℓ₀(x) ⊙₁ ℓ₀(y)` and
`r₀(x ⊙₁ y) ⊆ r₀(x) ⊙₁ r₀(y)` (`chantale.tex`, lines 2560–2563). -/
def WeakAutoX (X : Type u) [InterchangeLRMultisemigroup X] : Prop :=
  (∀ x y : X, lr₀.leftMap '' lr₁.mcomp x y ⊆
    Hyperop.hopSet lr₁.mcomp {lr₀.leftMap x} {lr₀.leftMap y}) ∧
  (∀ x y : X, lr₀.rightMap '' lr₁.mcomp x y ⊆
    Hyperop.hopSet lr₁.mcomp {lr₀.rightMap x} {lr₀.rightMap y})

lemma weakAutoX_def (X : Type u) [InterchangeLRMultisemigroup X] : WeakAutoX X =
    ((∀ x y : X, lr₀.leftMap '' lr₁.mcomp x y ⊆
      Hyperop.hopSet lr₁.mcomp {lr₀.leftMap x} {lr₀.leftMap y}) ∧
    (∀ x y : X, lr₀.rightMap '' lr₁.mcomp x y ⊆
      Hyperop.hopSet lr₁.mcomp {lr₀.rightMap x} {lr₀.rightMap y})) := by rfl
@[simp] theorem weakAutoX_iff {X : Type u} [InterchangeLRMultisemigroup X] : WeakAutoX X ↔
    (∀ x y : X, lr₀.leftMap '' lr₁.mcomp x y ⊆
      Hyperop.hopSet lr₁.mcomp {lr₀.leftMap x} {lr₀.leftMap y}) ∧
    (∀ x y : X, lr₀.rightMap '' lr₁.mcomp x y ⊆
      Hyperop.hopSet lr₁.mcomp {lr₀.rightMap x} {lr₀.rightMap y}) := by rfl
theorem weakAutoX_iff_mcomp {X : Type u} [InterchangeLRMultisemigroup X] : WeakAutoX X ↔
    (∀ x y : X, lr₀.leftMap '' lr₁.mcomp x y ⊆ lr₁.mcomp (lr₀.leftMap x) (lr₀.leftMap y)) ∧
    (∀ x y : X, lr₀.rightMap '' lr₁.mcomp x y ⊆
      lr₁.mcomp (lr₀.rightMap x) (lr₀.rightMap y)) := by
  simp only [weakAutoX_iff, Hyperop.hopSet_singleton_singleton]

/-- Weak automorphism laws in `Q`: `dom₀(a ·₁ b) ≤ dom₀(a) ·₁ dom₀(b)` and
`cod₀(a ·₁ b) ≤ cod₀(a) ·₁ cod₀(b)` (`chantale.tex`, lines 2570–2573). -/
def WeakAutoQ (Q : Type u) [CompleteLattice Q] [ModalInterchangeQuantale Q] : Prop :=
  (∀ a b : Q, mq₀.dom (mq₁.mul a b) ≤ mq₁.mul (mq₀.dom a) (mq₀.dom b)) ∧
  (∀ a b : Q, mq₀.cod (mq₁.mul a b) ≤ mq₁.mul (mq₀.cod a) (mq₀.cod b))

lemma weakAutoQ_def (Q : Type u) [CompleteLattice Q] [ModalInterchangeQuantale Q] : WeakAutoQ Q =
    ((∀ a b : Q, mq₀.dom (mq₁.mul a b) ≤ mq₁.mul (mq₀.dom a) (mq₀.dom b)) ∧
     (∀ a b : Q, mq₀.cod (mq₁.mul a b) ≤ mq₁.mul (mq₀.cod a) (mq₀.cod b))) := by rfl
@[simp] theorem weakAutoQ_iff {Q : Type u} [CompleteLattice Q] [ModalInterchangeQuantale Q] :
    WeakAutoQ Q ↔
      (∀ a b : Q, mq₀.dom (mq₁.mul a b) ≤ mq₁.mul (mq₀.dom a) (mq₀.dom b)) ∧
      (∀ a b : Q, mq₀.cod (mq₁.mul a b) ≤ mq₁.mul (mq₀.cod a) (mq₀.cod b)) := by rfl

section WeakAutomorphismLifting

variable {X : Type u} {Q : Type v} [LocalInterchangeLRMultisemigroup X] [CompleteLattice Q]
  [ModalInterchangeQuantale Q]

private lemma weakAutoQ_conv_aux (lm : X → X) (opQ : Q → Q) (opC : Conv X Q → Conv X Q)
    (hop : ∀ f y, opC f y = ⨆ (x : X) (_ : lm x = y), opQ (f x))
    (hsupX : ∀ (f : X → Q), opQ (⨆ i, f i) = ⨆ i, opQ (f i))
    (hsupP : ∀ (P : Prop) (f : P → Q), opQ (⨆ i, f i) = ⨆ i, opQ (f i))
    (hX : ∀ x y : X, lm '' lr₁.mcomp x y ⊆ lr₁.mcomp (lm x) (lm y))
    (hQ : ∀ a b : Q, opQ (mq₁.mul a b) ≤ mq₁.mul (opQ a) (opQ b)) (f g : Conv X Q) :
    opC ((mq₁ (Q := Conv X Q)).mul f g) ≤ (mq₁ (Q := Conv X Q)).mul (opC f) (opC g) := by
  let nq₁ : NonUnitalPrequantale Q := mq₁.toPrequantale.toNonUnitalPrequantale
  intro x; rw [hop]; refine iSup₂_le fun u hu ↦ ?_
  rw [Conv.conv_miq_mul₁_apply]; simp only [hsupX, hsupP]
  refine iSup₂_le fun v w ↦ iSup_le fun huvw ↦ ?_
  have hx : x ∈ lr₁.mcomp (lm v) (lm w) := hX v w ⟨u, huvw, hu⟩
  have hfv : opQ (f v) ≤ opC f (lm v) := by rw [hop]; exact le_iSup₂_of_le v rfl le_rfl
  have hgw : opQ (g w) ≤ opC g (lm w) := by rw [hop]; exact le_iSup₂_of_le w rfl le_rfl
  refine ((hQ (f v) (g w)).trans ((@NonUnitalPrequantale.mul_mono_left Q _ nq₁ _ _ hfv _).trans
    (@NonUnitalPrequantale.mul_mono_right Q _ nq₁ _ _ _ hgw))).trans ?_
  rw [Conv.conv_miq_mul₁_apply]; exact le_iSup₂_of_le (lm v) (lm w) (le_iSup_of_le hx le_rfl)

/-- Domain half of the weak automorphism lifting lemma (`chantale.tex`, lines 2578–2600). -/
theorem weakAutoQ_conv_dom
    (hX : ∀ x y : X, lr₀.leftMap '' lr₁.mcomp x y ⊆ lr₁.mcomp (lr₀.leftMap x) (lr₀.leftMap y))
    (hQ : ∀ a b : Q, mq₀.dom (mq₁.mul a b) ≤ mq₁.mul (mq₀.dom a) (mq₀.dom b))
    (f g : Conv X Q) :
    (mq₀ (Q := Conv X Q)).dom ((mq₁ (Q := Conv X Q)).mul f g) ≤
      (mq₁ (Q := Conv X Q)).mul ((mq₀ (Q := Conv X Q)).dom f) ((mq₀ (Q := Conv X Q)).dom g) :=
  weakAutoQ_conv_aux lr₀.leftMap mq₀.dom (mq₀ (Q := Conv X Q)).dom Conv.conv_miq_dom₀_apply
    (@ModalPrequantale.dom_iSup Q _ mq₀.toModalPrequantale X)
    (fun P ↦ @ModalPrequantale.dom_iSup Q _ mq₀.toModalPrequantale P) hX hQ f g

/-- Codomain half of the weak automorphism lifting lemma (`chantale.tex`, lines 2578–2602). -/
theorem weakAutoQ_conv_cod
    (hX : ∀ x y : X, lr₀.rightMap '' lr₁.mcomp x y ⊆ lr₁.mcomp (lr₀.rightMap x) (lr₀.rightMap y))
    (hQ : ∀ a b : Q, mq₀.cod (mq₁.mul a b) ≤ mq₁.mul (mq₀.cod a) (mq₀.cod b))
    (f g : Conv X Q) :
    (mq₀ (Q := Conv X Q)).cod ((mq₁ (Q := Conv X Q)).mul f g) ≤
      (mq₁ (Q := Conv X Q)).mul ((mq₀ (Q := Conv X Q)).cod f) ((mq₀ (Q := Conv X Q)).cod g) :=
  weakAutoQ_conv_aux lr₀.rightMap mq₀.cod (mq₀ (Q := Conv X Q)).cod Conv.conv_miq_cod₀_apply
    (@ModalPrequantale.cod_iSup Q _ mq₀.toModalPrequantale X)
    (fun P ↦ @ModalPrequantale.cod_iSup Q _ mq₀.toModalPrequantale P) hX hQ f g

/-- Lemma (`chantale.tex`, lines 2578–2602): weak automorphism laws lift to `Conv X Q`. -/
theorem weakAutoQ_conv (hX : WeakAutoX X) (hQ : WeakAutoQ Q) : WeakAutoQ (Conv X Q) := by
  rw [weakAutoX_iff_mcomp] at hX; rw [weakAutoQ_iff] at hQ ⊢
  exact ⟨weakAutoQ_conv_dom hX.1 hQ.1, weakAutoQ_conv_cod hX.2 hQ.2⟩

end WeakAutomorphismLifting

private lemma convDom_sdelta_aux {X : Type u} {Q : Type v} [CompleteLattice Q]
    (lm : X → X) (opQ : Q → Q) (opC : Conv X Q → Conv X Q)
    (hop : ∀ f y, opC f y = ⨆ (x : X) (_ : lm x = y), opQ (f x)) (hbot : opQ ⊥ = ⊥)
    (x : X) (α : Q) : opC (Conv.sdelta x α) = Conv.sdelta (lm x) (opQ α) := by
  ext z; rw [hop]
  by_cases hz : z = lm x
  · subst hz; rw [Conv.sdelta_apply_self]
    refine le_antisymm (iSup₂_le fun u _ ↦ ?_)
      (le_iSup₂_of_le x rfl (by rw [Conv.sdelta_apply_self]))
    by_cases hux : u = x
    · subst hux; rw [Conv.sdelta_apply_self]
    · rw [Conv.sdelta_apply_of_ne hux, hbot]; exact bot_le
  · rw [Conv.sdelta_apply_of_ne hz]
    refine le_antisymm (iSup₂_le fun u hu ↦ ?_) bot_le
    rw [Conv.sdelta_apply_of_ne (fun h ↦ hz (hu.symm.trans (congrArg lm h))), hbot]

private lemma convDom_biSup_sdelta_aux {X : Type u} {Q : Type v} [CompleteLattice Q]
    (q₀ : ModalQuantale Q) (lm : X → X) (opQ : Q → Q) (opC : Conv X Q → Conv X Q)
    (hop : ∀ f y, opC f y = ⨆ (x : X) (_ : lm x = y), opQ (f x))
    (hsupX : ∀ (f : X → Q), opQ (⨆ i, f i) = ⨆ i, opQ (f i))
    (hsupP : ∀ (P : Prop) (f : P → Q), opQ (⨆ i, f i) = ⨆ i, opQ (f i))
    (hbot : opQ ⊥ = ⊥) (S : Set X) (c : Q) (z : X) :
    opC (⨆ w ∈ S, Conv.sdelta w c) z =
      q₀.mul (opQ c) (@Conv.propVal Q _ q₀.toOne (z ∈ lm '' S)) := by
  rw [hop]; simp only [Conv.iSup_apply, hsupX, hsupP]
  by_cases hz : z ∈ lm '' S
  · rw [mul_propVal_pos q₀.toUnitalQuantale rfl _ hz]; rcases hz with ⟨u, hu, rfl⟩
    refine le_antisymm (iSup₂_le fun u' _ ↦ iSup₂_le fun w _ ↦ ?_)
      (le_iSup₂_of_le u rfl (le_iSup₂_of_le u hu (by rw [Conv.sdelta_apply_self])))
    by_cases huw : u' = w
    · subst huw; rw [Conv.sdelta_apply_self]
    · rw [Conv.sdelta_apply_of_ne huw, hbot]; exact bot_le
  · rw [mul_propVal_neg q₀.toUnitalQuantale _ _ hz]
    refine le_antisymm (iSup₂_le fun u hu ↦ iSup₂_le fun w hw ↦ ?_) bot_le
    rw [Conv.sdelta_apply_of_ne (fun (h : u = w) ↦ hz ⟨w, hw, h ▸ hu⟩), hbot]

section RemarkDeltaIdentities

variable {X : Type u} {Q : Type v} [LocalInterchangeLRMultisemigroup X] [CompleteLattice Q]
  [ModalInterchangeQuantale Q]

/-- `Dom₀ (sdelta x α) = sdelta (ℓ₀ x) (dom₀ α)`. -/
@[simp] theorem conv_dom₀_sdelta (x : X) (α : Q) :
    (mq₀ (Q := Conv X Q)).dom (Conv.sdelta x α) = Conv.sdelta (lr₀.leftMap x) (mq₀.dom α) :=
  convDom_sdelta_aux lr₀.leftMap mq₀.dom (mq₀ (Q := Conv X Q)).dom Conv.conv_miq_dom₀_apply
    (@ModalPrequantale.dom_bot Q _ mq₀.toModalPrequantale) x α

/-- `Cod₀ (sdelta x α) = sdelta (r₀ x) (cod₀ α)`. -/
@[simp] theorem conv_cod₀_sdelta (x : X) (α : Q) :
    (mq₀ (Q := Conv X Q)).cod (Conv.sdelta x α) = Conv.sdelta (lr₀.rightMap x) (mq₀.cod α) :=
  convDom_sdelta_aux lr₀.rightMap mq₀.cod (mq₀ (Q := Conv X Q)).cod Conv.conv_miq_cod₀_apply
    (@ModalPrequantale.cod_bot Q _ mq₀.toModalPrequantale) x α

/-- First Remark delta identity (`chantale.tex`, lines 2607–2608):
`Dom₀ (δ^α_x *₁ δ^β_y)(z) = dom₀(α ·₁ β) ·₀ [z ∈ ℓ₀(x ⊙₁ y)]₀`. -/
theorem conv_dom₀_sdelta_mul₁_sdelta (α β : Q) (x y z : X) :
    (mq₀ (Q := Conv X Q)).dom ((mq₁ (Q := Conv X Q)).mul (Conv.sdelta x α) (Conv.sdelta y β)) z =
      mq₀.mul (mq₀.dom (mq₁.mul α β))
        (@Conv.propVal Q _ mq₀.toOne (z ∈ lr₀.leftMap '' lr₁.mcomp x y)) := by
  rw [conv_miq_sdelta_mul₁]
  exact convDom_biSup_sdelta_aux mq₀ lr₀.leftMap mq₀.dom (mq₀ (Q := Conv X Q)).dom
    Conv.conv_miq_dom₀_apply (@ModalPrequantale.dom_iSup Q _ mq₀.toModalPrequantale X)
    (fun P ↦ @ModalPrequantale.dom_iSup Q _ mq₀.toModalPrequantale P)
    (@ModalPrequantale.dom_bot Q _ mq₀.toModalPrequantale) _ _ z

/-- Second Remark delta identity (`chantale.tex`, lines 2609–2610):
`(Dom₀ (δ^α_x) *₁ Dom₀ (δ^β_y))(z) = dom₀(α) ·₁ dom₀(β) ·₁ [z ∈ ℓ₀(x) ⊙₁ ℓ₀(y)]₁`. -/
theorem conv_dom₀_sdelta_mul₁_dom₀_sdelta (α β : Q) (x y z : X) :
    (mq₁ (Q := Conv X Q)).mul ((mq₀ (Q := Conv X Q)).dom (Conv.sdelta x α))
        ((mq₀ (Q := Conv X Q)).dom (Conv.sdelta y β)) z =
      mq₁.mul (mq₁.mul (mq₀.dom α) (mq₀.dom β))
        (@Conv.propVal Q _ mq₁.toOne (z ∈ lr₁.mcomp (lr₀.leftMap x) (lr₀.leftMap y))) := by
  rw [conv_dom₀_sdelta, conv_dom₀_sdelta, conv_miq_sdelta_mul₁,
    biSup_sdelta_eval mq₁.toUnitalQuantale mq₁.toOne rfl]

/-- Codomain dual of first Remark delta identity (`chantale.tex`, lines 2607–2608). -/
theorem conv_cod₀_sdelta_mul₁_sdelta (α β : Q) (x y z : X) :
    (mq₀ (Q := Conv X Q)).cod ((mq₁ (Q := Conv X Q)).mul (Conv.sdelta x α) (Conv.sdelta y β)) z =
      mq₀.mul (mq₀.cod (mq₁.mul α β))
        (@Conv.propVal Q _ mq₀.toOne (z ∈ lr₀.rightMap '' lr₁.mcomp x y)) := by
  rw [conv_miq_sdelta_mul₁]
  exact convDom_biSup_sdelta_aux mq₀ lr₀.rightMap mq₀.cod (mq₀ (Q := Conv X Q)).cod
    Conv.conv_miq_cod₀_apply (@ModalPrequantale.cod_iSup Q _ mq₀.toModalPrequantale X)
    (fun P ↦ @ModalPrequantale.cod_iSup Q _ mq₀.toModalPrequantale P)
    (@ModalPrequantale.cod_bot Q _ mq₀.toModalPrequantale) _ _ z

/-- Codomain dual of second Remark delta identity (`chantale.tex`, lines 2609–2610). -/
theorem conv_cod₀_sdelta_mul₁_cod₀_sdelta (α β : Q) (x y z : X) :
    (mq₁ (Q := Conv X Q)).mul ((mq₀ (Q := Conv X Q)).cod (Conv.sdelta x α))
        ((mq₀ (Q := Conv X Q)).cod (Conv.sdelta y β)) z =
      mq₁.mul (mq₁.mul (mq₀.cod α) (mq₀.cod β))
        (@Conv.propVal Q _ mq₁.toOne (z ∈ lr₁.mcomp (lr₀.rightMap x) (lr₀.rightMap y))) := by
  rw [conv_cod₀_sdelta, conv_cod₀_sdelta, conv_miq_sdelta_mul₁,
    biSup_sdelta_eval mq₁.toUnitalQuantale mq₁.toOne rfl]

end RemarkDeltaIdentities

section RemarkCorrespondences

variable {X : Type u} {Q : Type v} [LocalInterchangeLRMultisemigroup X] [CompleteLattice Q]
  [ModalInterchangeQuantale Q]

private lemma weakAutoQ_of_mem_aux (lm : X → X) (opQ : Q → Q) (opC : Conv X Q → Conv X Q)
    (h1 : ∀ α β x y z, opC ((mq₁ (Q := Conv X Q)).mul (Conv.sdelta x α) (Conv.sdelta y β)) z =
      mq₀.mul (opQ (mq₁.mul α β)) (@Conv.propVal Q _ mq₀.toOne (z ∈ lm '' lr₁.mcomp x y)))
    (h2 : ∀ α β x y z,
      (mq₁ (Q := Conv X Q)).mul (opC (Conv.sdelta x α)) (opC (Conv.sdelta y β)) z =
        mq₁.mul (mq₁.mul (opQ α) (opQ β))
          (@Conv.propVal Q _ mq₁.toOne (z ∈ lr₁.mcomp (lm x) (lm y))))
    (hX : ∀ u v : X, lm '' lr₁.mcomp u v ⊆ lr₁.mcomp (lm u) (lm v))
    (hconv : ∀ f g : Conv X Q, opC ((mq₁ (Q := Conv X Q)).mul f g) ≤
      (mq₁ (Q := Conv X Q)).mul (opC f) (opC g))
    {x y z : X} (hz : z ∈ lm '' lr₁.mcomp x y) (α β : Q) :
    opQ (mq₁.mul α β) ≤ mq₁.mul (opQ α) (opQ β) := by
  have hineq := hconv (Conv.sdelta x α) (Conv.sdelta y β) z
  rwa [h1, h2, mul_propVal_pos mq₀.toUnitalQuantale rfl _ hz,
    mul_propVal_pos mq₁.toUnitalQuantale rfl _ (hX x y hz)] at hineq

/-- Remark correspondence `X + Q^X → Q` for `dom₀` (`chantale.tex`, lines 2613–2619). -/
theorem dom_weakAutoQ_of_conv (hX : WeakAutoX X) (hconv : WeakAutoQ (Conv X Q))
    (hne : ∃ x y z : X, z ∈ lr₁.mcomp (lr₀.leftMap x) (lr₀.leftMap y)) :
    ∀ a b : Q, mq₀.dom (mq₁.mul a b) ≤ mq₁.mul (mq₀.dom a) (mq₀.dom b) := by
  rw [weakAutoX_iff_mcomp] at hX; rw [weakAutoQ_iff] at hconv; rcases hne with ⟨x, _, _, _⟩
  have hmem : lr₀.leftMap x ∈ lr₀.leftMap '' lr₁.mcomp (lr₁.leftMap x) x :=
    ⟨x, (lr₁.leftMap_mcomp_self x).symm ▸ Set.mem_singleton x, rfl⟩
  exact weakAutoQ_of_mem_aux lr₀.leftMap mq₀.dom (mq₀ (Q := Conv X Q)).dom
    conv_dom₀_sdelta_mul₁_sdelta conv_dom₀_sdelta_mul₁_dom₀_sdelta hX.1 hconv.1 hmem

/-- Remark correspondence `X + Q^X → Q` for `cod₀` (dual of `chantale.tex`, lines 2613–2619). -/
theorem cod_weakAutoQ_of_conv (hX : WeakAutoX X) (hconv : WeakAutoQ (Conv X Q))
    (hne : ∃ x y z : X, z ∈ lr₁.mcomp (lr₀.rightMap x) (lr₀.rightMap y)) :
    ∀ a b : Q, mq₀.cod (mq₁.mul a b) ≤ mq₁.mul (mq₀.cod a) (mq₀.cod b) := by
  rw [weakAutoX_iff_mcomp] at hX; rw [weakAutoQ_iff] at hconv; rcases hne with ⟨x, _, _, _⟩
  have hmem : lr₀.rightMap x ∈ lr₀.rightMap '' lr₁.mcomp x (lr₁.rightMap x) :=
    ⟨x, (lr₁.self_mcomp_rightMap x).symm ▸ Set.mem_singleton x, rfl⟩
  exact weakAutoQ_of_mem_aux lr₀.rightMap mq₀.cod (mq₀ (Q := Conv X Q)).cod
    conv_cod₀_sdelta_mul₁_sdelta conv_cod₀_sdelta_mul₁_cod₀_sdelta hX.2 hconv.2 hmem

/-- Full Remark correspondence `X + Q^X → Q` (`chantale.tex`, lines 2613–2619). -/
theorem weakAutoQ_of_conv (hX : WeakAutoX X) (hconv : WeakAutoQ (Conv X Q))
    (hneL : ∃ x y z : X, z ∈ lr₁.mcomp (lr₀.leftMap x) (lr₀.leftMap y))
    (hneR : ∃ x y z : X, z ∈ lr₁.mcomp (lr₀.rightMap x) (lr₀.rightMap y)) : WeakAutoQ Q :=
  weakAutoQ_iff.mpr ⟨dom_weakAutoQ_of_conv hX hconv hneL, cod_weakAutoQ_of_conv hX hconv hneR⟩

private lemma weakAutoX_of_conv_aux (lm : X → X) (opQ : Q → Q) (opC : Conv X Q → Conv X Q)
    (h1 : ∀ α β x y z, opC ((mq₁ (Q := Conv X Q)).mul (Conv.sdelta x α) (Conv.sdelta y β)) z =
      mq₀.mul (opQ (mq₁.mul α β)) (@Conv.propVal Q _ mq₀.toOne (z ∈ lm '' lr₁.mcomp x y)))
    (h2 : ∀ α β x y z,
      (mq₁ (Q := Conv X Q)).mul (opC (Conv.sdelta x α)) (opC (Conv.sdelta y β)) z =
        mq₁.mul (mq₁.mul (opQ α) (opQ β))
          (@Conv.propVal Q _ mq₁.toOne (z ∈ lr₁.mcomp (lm x) (lm y))))
    (hconv : ∀ f g : Conv X Q, opC ((mq₁ (Q := Conv X Q)).mul f g) ≤
      (mq₁ (Q := Conv X Q)).mul (opC f) (opC g))
    (hne : ∃ a b : Q, opQ (mq₁.mul a b) ≠ ⊥) :
    ∀ x y : X, lm '' lr₁.mcomp x y ⊆ Hyperop.hopSet lr₁.mcomp {lm x} {lm y} := by
  rcases hne with ⟨a, b, hab⟩; intro x y z hz; rw [Hyperop.hopSet_singleton_singleton]
  by_contra hnot
  have hineq := hconv (Conv.sdelta x a) (Conv.sdelta y b) z
  rw [h1, h2, mul_propVal_pos mq₀.toUnitalQuantale rfl _ hz,
    mul_propVal_neg mq₁.toUnitalQuantale _ _ hnot] at hineq
  exact hab (le_bot_iff.mp hineq)

/-- Remark correspondence `Q + Q^X → X` for `ℓ₀` (`chantale.tex`, lines 2620–2627). -/
theorem leftMap_weakAutoX_of_conv (hconv : WeakAutoQ (Conv X Q))
    (hne : ∃ a b : Q, mq₀.dom (mq₁.mul a b) ≠ ⊥) :
    ∀ x y : X, lr₀.leftMap '' lr₁.mcomp x y ⊆
      Hyperop.hopSet lr₁.mcomp {lr₀.leftMap x} {lr₀.leftMap y} :=
  weakAutoX_of_conv_aux lr₀.leftMap mq₀.dom (mq₀ (Q := Conv X Q)).dom
    conv_dom₀_sdelta_mul₁_sdelta conv_dom₀_sdelta_mul₁_dom₀_sdelta (weakAutoQ_iff.mp hconv).1 hne

/-- Remark correspondence `Q + Q^X → X` for `r₀` (dual of `chantale.tex`, lines 2620–2627). -/
theorem rightMap_weakAutoX_of_conv (hconv : WeakAutoQ (Conv X Q))
    (hne : ∃ a b : Q, mq₀.cod (mq₁.mul a b) ≠ ⊥) :
    ∀ x y : X, lr₀.rightMap '' lr₁.mcomp x y ⊆
      Hyperop.hopSet lr₁.mcomp {lr₀.rightMap x} {lr₀.rightMap y} :=
  weakAutoX_of_conv_aux lr₀.rightMap mq₀.cod (mq₀ (Q := Conv X Q)).cod
    conv_cod₀_sdelta_mul₁_sdelta conv_cod₀_sdelta_mul₁_cod₀_sdelta (weakAutoQ_iff.mp hconv).2 hne

/-- Full Remark correspondence `Q + Q^X → X` (`chantale.tex`, lines 2620–2627). -/
theorem weakAutoX_of_conv (hconv : WeakAutoQ (Conv X Q))
    (hne : ∃ a b : Q, mq₀.dom (mq₁.mul a b) ≠ ⊥) : WeakAutoX X := by
  rcases hne with ⟨a, b, hab⟩
  have hneCod : ∃ a b : Q, mq₀.cod (mq₁.mul a b) ≠ ⊥ := ⟨a, b, fun h ↦
    hab ((@ModalPrequantale.dom_eq_bot_iff Q _ mq₀.toModalPrequantale).mpr
      ((@ModalPrequantale.cod_eq_bot_iff Q _ mq₀.toModalPrequantale).mp h))⟩
  exact weakAutoX_iff.mpr
    ⟨leftMap_weakAutoX_of_conv hconv ⟨a, b, hab⟩, rightMap_weakAutoX_of_conv hconv hneCod⟩

end RemarkCorrespondences

/-! ### 5. Non-Vacuity Witness on `(Bool, xor)` and Discrete `Bool` -/

@[instance_reducible] private def boolXorLR : LRMultisemigroup Bool where
  mcomp x y := {xor x y}; leftMap _ := false; rightMap _ := false
  defined_imp_right_eq_left _ _ _ := rfl
  leftMap_mcomp_self x := by cases x <;> rfl
  self_mcomp_rightMap x := by cases x <;> rfl
  mcomp_assoc a b c := by ext z; cases a <;> cases b <;> cases c <;> cases z <;> simp

@[instance_reducible] private def boolDiscLR : LRMultisemigroup Bool where
  mcomp x y := if x = y then {x} else ∅; leftMap := id; rightMap := id
  defined_imp_right_eq_left x y h := by
    rcases (@defined_iff Bool { mcomp := fun x y ↦ if x = y then {x} else ∅ } x y).mp h
      with ⟨z, hz⟩
    cases x <;> cases y <;> simp at hz ⊢
  leftMap_mcomp_self x := by simp
  self_mcomp_rightMap x := by simp
  mcomp_assoc a b c := by ext z; cases a <;> cases b <;> cases c <;> cases z <;> simp

@[instance_reducible] private def boolLocalInterchange : LocalInterchangeLRMultisemigroup Bool where
  lr₀ := boolXorLR; lr₁ := boolDiscLR
  interchange_mcomp w x y z u hu := by
    rw [Hyperop.mem_hopSet_iff] at hu ⊢; rcases hu with ⟨a, ha, b, hb, hab⟩
    change a ∈ (if w = x then ({w} : Set Bool) else ∅) at ha
    change b ∈ (if y = z then ({y} : Set Bool) else ∅) at hb
    change u ∈ ({xor a b} : Set Bool) at hab
    split_ifs at ha hb with hwx hyz
    · simp only [Set.mem_singleton_iff] at ha hb hab
      rcases ha with rfl; rcases hb with rfl; rcases hab with rfl
      rcases hwx with rfl; rcases hyz with rfl
      refine ⟨xor a b, Set.mem_singleton _, xor a b, Set.mem_singleton _, ?_⟩
      change xor a b ∈ (if xor a b = xor a b then ({xor a b} : Set Bool) else ∅); simp
    all_goals solve | simp at ha | simp at hb
  lr_local₀ := (@isLRLocal_iff Bool boolXorLR.toLRMultimagma).mpr fun x y _ ↦
    (@defined_iff Bool boolXorLR.toMultimagma x y).mpr ⟨xor x y, by
      change xor x y ∈ ({xor x y} : Set Bool); exact Set.mem_singleton _⟩
  lr_local₁ := (@isLRLocal_iff Bool boolDiscLR.toLRMultimagma).mpr fun x y h ↦
    (@defined_iff Bool boolDiscLR.toMultimagma x y).mpr ⟨x, by
      have hxy : x = y := h; change x ∈ (if x = y then ({x} : Set Bool) else ∅); simp [hxy]⟩

@[instance_reducible] private noncomputable def boolModalInterchange :
    ModalInterchangeQuantale BoolQuantale where
  mq₀ := BoolQuantale.instModalQuantale; mq₁ := BoolQuantale.instModalQuantale
  interchange a b c d := by
    change (a * b) * (c * d) ≤ (a * c) * (b * d)
    rcases BoolQuantale.eq_bot_or_eq_top a with rfl | rfl <;>
      rcases BoolQuantale.eq_bot_or_eq_top b with rfl | rfl <;>
      rcases BoolQuantale.eq_bot_or_eq_top c with rfl | rfl <;>
      rcases BoolQuantale.eq_bot_or_eq_top d with rfl | rfl <;> simp

private lemma conv_mq_one_apply {X : Type u} {Q : Type v} [CompleteLattice Q]
    (l : LocalLRMultisemigroup X) (q : ModalQuantale Q) (x : X) :
    (@Conv.instModalQuantale X Q l _ q).one x =
      @Conv.propVal Q _ q.toOne (x ∈ @leftUnits X l.toLRMultimagma) :=
  @Conv.one_apply X Q l.toLRMultimagma _ q.toOne x

/-- Non-degenerate witness instantiating `LocalInterchangeLRMultisemigroup Bool` (`xor` vs
discrete `Bool`), `WeakAutoX Bool`, `ModalInterchangeQuantale BoolQuantale`, `WeakAutoQ`, and the
lifted `ModalInterchangeQuantale (Conv Bool BoolQuantale)` with strict unit inequality `1₀ < 1₁`. -/
theorem exists_nontrivial_localInterchange_and_modalInterchange :
    ∃ (loc : LocalInterchangeLRMultisemigroup Bool) (miqQ : ModalInterchangeQuantale BoolQuantale),
      @WeakAutoX Bool loc.toInterchangeLRMultisemigroup ∧ @WeakAutoQ BoolQuantale _ miqQ ∧
      ((@mq₀ (Conv Bool BoolQuantale) _
          (@Conv.instModalInterchangeQuantale Bool BoolQuantale loc _ miqQ)).one <
        (@mq₁ (Conv Bool BoolQuantale) _
          (@Conv.instModalInterchangeQuantale Bool BoolQuantale loc _ miqQ)).one) ∧
      ∃ a b : BoolQuantale, miqQ.mq₀.dom (miqQ.mq₁.mul a b) ≠ ⊥ := by
  refine ⟨boolLocalInterchange, boolModalInterchange, ?_, ?_, ?_, 1, 1, BoolQuantale.one_ne_bot⟩
  · rw [@weakAutoX_iff_mcomp Bool boolLocalInterchange.toInterchangeLRMultisemigroup]
    refine ⟨fun x y z hz ↦ ?_, fun x y z hz ↦ ?_⟩ <;>
      · rcases hz with ⟨u, hu, rfl⟩
        change u ∈ (if x = y then ({x} : Set Bool) else ∅) at hu
        change false ∈ ({false} : Set Bool)
        split_ifs at hu with hxy <;> simp_all
  · rw [@weakAutoQ_iff BoolQuantale _ boolModalInterchange]
    exact ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩
  · let instC := @Conv.instModalInterchangeQuantale Bool BoolQuantale
      boolLocalInterchange _ boolModalInterchange
    have hle : (@mq₀ (Conv Bool BoolQuantale) _ instC).one ≤
        (@mq₁ (Conv Bool BoolQuantale) _ instC).one :=
      @InterchangeQuantale.one₀_le_one₁ (Conv Bool BoolQuantale) _
        (@ModalInterchangeQuantale.toInterchangeQuantale (Conv Bool BoolQuantale) _ instC)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have ht := congrArg (fun f : Conv Bool BoolQuantale ↦ f true) heq
    have h0 : (@mq₀ (Conv Bool BoolQuantale) _ instC).one true = ⊥ := by
      rw [conv_mq_one_apply
        (@LocalInterchangeLRMultisemigroup.toLocalLRMultisemigroup₀ Bool boolLocalInterchange)]
      exact Conv.propVal_neg
        (by rw [@mem_leftUnits_iff Bool boolXorLR.toLRMultimagma]; exact Bool.false_ne_true)
    have h1 : (@mq₁ (Conv Bool BoolQuantale) _ instC).one true = 1 := by
      rw [conv_mq_one_apply
        (@LocalInterchangeLRMultisemigroup.toLocalLRMultisemigroup₁ Bool boolLocalInterchange)]
      exact Conv.propVal_pos (by rw [@mem_leftUnits_iff Bool boolDiscLR.toLRMultimagma]; rfl)
    exact BoolQuantale.one_ne_bot (h1.symm.trans (ht.symm.trans h0))

end Papers.arxiv_2105_00188
