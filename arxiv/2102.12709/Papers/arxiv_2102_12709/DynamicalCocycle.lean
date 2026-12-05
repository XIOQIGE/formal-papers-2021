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

public import Papers.arxiv_2102_12709.LinearCycleSet

/-!
# Extensions of Bi-Groupoids and Dynamical Cocycles

Formalization of Section 7 (Proposition 7.1, Corollary 7.2, Rump's redundancy theorem for linear
cycle sets, and the repaired Proposition 7.3 and Corollary 7.4) of Bardakov--Singh, *A Wells type
exact sequence for non-degenerate unitary solutions of the Yang--Baxter equation*.

## Main declarations

- `Papers.arxiv_2102_12709.LinearCycleSet.ofAddCommGroup`: Rump's redundancy theorem showing
  that in an additive abelian group with bijective left multiplications, compatibility with
  addition automatically implies Rump's cycle identity.
- `Papers.arxiv_2102_12709.biGroupoidProdOp`,
  `Papers.arxiv_2102_12709.isCycleSetMul_biGroupoidProdOp_iff`: Proposition 7.1 characterizing
  when a coupled product operation $(x, s) \cdot (y, t) = (\beta_{s, t}(x, y), \alpha_{x, y}(s, t))$
  on $X \times S$ defines a cycle set.
- `Papers.arxiv_2102_12709.IsCycleSetDynamicalCocycle`,
  `Papers.arxiv_2102_12709.isCycleSetMul_dynamicalOp_iff`,
  `Papers.arxiv_2102_12709.dynamicalCycleSet`: Corollary 7.2 characterizing dynamical cocycles
  and dynamical extensions of cycle sets.
- `Papers.arxiv_2102_12709.IsLinearCycleSetProd`,
  `Papers.arxiv_2102_12709.isLinearCycleSetProd_iff`: repaired Proposition 7.3 characterizing
  when coupled operations $(\cdot, +)$ on $X \times S$ form a linear cycle set (including the
  required abelian group condition on $(X \times S, +)$).
- `Papers.arxiv_2102_12709.IsLinearCycleSetDynamicalCocycle`,
  `Papers.arxiv_2102_12709.isLinearCycleSetDynamical_iff`,
  `Papers.arxiv_2102_12709.dynamicalLinearCycleSet`: repaired Corollary 7.4 characterizing
  dynamical cocycles and dynamical extensions of linear cycle sets.
- `Papers.arxiv_2102_12709.not_isLinearCycleSetProd_zeroAdd_counterexample`: concrete witness
  showing that the abelian group condition on $(X \times S, +)$ cannot be omitted from
  Proposition 7.3 or Corollary 7.4.

## Source correspondence

- `cohomology-extensions-cycle-sets-12July2021.tex`, Section 7 (``,
  lines 641--728):
  - Proposition 7.1 ↔ `biGroupoidProdOp`, `isCycleSetMul_biGroupoidProdOp_iff`.
  - Corollary 7.2 ↔ `IsCycleSetDynamicalCocycle`, `isCycleSetMul_dynamicalOp_iff`,
    `dynamicalCycleSet`.
  - Rump redundancy remark (`[25, Section 3]`) ↔ `LinearCycleSet.ofAddCommGroup`.
  - Repaired Proposition 7.3 ↔ `IsLinearCycleSetProd`, `isLinearCycleSetProd_iff`.
  - Repaired Corollary 7.4 ↔ `IsLinearCycleSetDynamicalCocycle`, `isLinearCycleSetDynamical_iff`,
    `dynamicalLinearCycleSet`.

## Formalization Notes

- Proposition 7.3 and Corollary 7.4 in `arXiv:2102.12709` omit the requirement that the addition
  operation on $X \times S$ forms an abelian group (`AddCommGroup (X × S)`). See
  `not_isLinearCycleSetProd_zeroAdd_counterexample` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2102_12709

attribute [local instance] BundledCentralExtension.instLinearCycleSet
section RumpRedundancy

/-- Rump's redundancy theorem (`[25, Section 3]`): on an additive abelian group $X$ equipped with
bijective left translations $\sigma_x : X \simeq X$, the two linear distributivity laws
$x \cdot (y + z) = x \cdot y + x \cdot z$ and $(x + y) \cdot z = (x \cdot y) \cdot (x \cdot z)$
automatically imply Rump's cycle identity $(x \cdot y) \cdot (x \cdot z) =
(y \cdot x) \cdot (y \cdot z)$, hence define a `LinearCycleSet`. -/
@[instance_reducible]
def LinearCycleSet.ofAddCommGroup {X : Type*} [AddCommGroup X]
    (sigma : X → Equiv.Perm X)
    (sigma_add : ∀ x y z : X, sigma x (y + z) = sigma x y + sigma x z)
    (add_sigma : ∀ x y z : X, sigma (x + y) z = sigma (sigma x y) (sigma x z)) :
    LinearCycleSet X where
  sigma := sigma
  cycle_eq x y z := by
    calc
      sigma (sigma x y) (sigma x z) = sigma (x + y) z := (add_sigma x y z).symm
      _ = sigma (y + x) z := by rw [add_comm]
      _ = sigma (sigma y x) (sigma y z) := add_sigma y x z
  sigma_add := sigma_add
  add_sigma := add_sigma

@[simp]
theorem LinearCycleSet.ofAddCommGroup_sigma_apply {X : Type*} [AddCommGroup X]
    (sigma : X → Equiv.Perm X)
    (sigma_add : ∀ x y z : X, sigma x (y + z) = sigma x y + sigma x z)
    (add_sigma : ∀ x y z : X, sigma (x + y) z = sigma (sigma x y) (sigma x z))
    (x y : X) :
    @YangBaxter.CycleSet.sigma X
      (LinearCycleSet.ofAddCommGroup sigma sigma_add add_sigma).toCycleSet x y = sigma x y :=
  rfl

end RumpRedundancy

section CycleSetDynamical

variable {X S : Type*}

/-- Coupled binary operation $(x, s) \cdot (y, t) = (\beta_{s, t}(x, y), \alpha_{x, y}(s, t))$
on $X \times S$ induced by $\alpha : X \times X \to S \times S \to S$ and
$\beta : S \times S \to X \times X \to X$. -/
def biGroupoidProdOp (α : X × X → S × S → S) (β : S × S → X × X → X)
    (p q : X × S) : X × S :=
  (β (p.2, q.2) (p.1, q.1), α (p.1, q.1) (p.2, q.2))

/-- Definitional equality for `biGroupoidProdOp`. -/
lemma biGroupoidProdOp_def (α : X × X → S × S → S) (β : S × S → X × X → X)
    (p q : X × S) :
    biGroupoidProdOp α β p q = (β (p.2, q.2) (p.1, q.1), α (p.1, q.1) (p.2, q.2)) :=
  rfl

@[simp, grind =]
lemma biGroupoidProdOp_apply (α : X × X → S × S → S) (β : S × S → X × X → X)
    (x y : X) (s t : S) :
    biGroupoidProdOp α β (x, s) (y, t) = (β (s, t) (x, y), α (x, y) (s, t)) :=
  rfl

/-- Proposition 7.1: $(X \times S, \cdot)$ with
$(x, s) \cdot (y, t) = (\beta_{s, t}(x, y), \alpha_{x, y}(s, t))$ is a cycle set if and only
if every left translation is bijective and the coupled cycle identities for $\beta$ and $\alpha$
hold for all $x, y, z \in X$ and $s, t, q \in S$. -/
theorem isCycleSetMul_biGroupoidProdOp_iff
    (α : X × X → S × S → S) (β : S × S → X × X → X) :
    YangBaxter.IsCycleSetMul (biGroupoidProdOp α β) ↔
      (∀ x : X, ∀ s : S,
        Function.Bijective (fun p : X × S ↦ (β (s, p.2) (x, p.1), α (x, p.1) (s, p.2)))) ∧
      (∀ x y z : X, ∀ s t q : S,
        β (α (x, y) (s, t), α (x, z) (s, q)) (β (s, t) (x, y), β (s, q) (x, z)) =
          β (α (y, x) (t, s), α (y, z) (t, q)) (β (t, s) (y, x), β (t, q) (y, z))) ∧
      (∀ x y z : X, ∀ s t q : S,
        α (β (s, t) (x, y), β (s, q) (x, z)) (α (x, y) (s, t), α (x, z) (s, q)) =
          α (β (t, s) (y, x), β (t, q) (y, z)) (α (y, x) (t, s), α (y, z) (t, q))) := by
  rw [YangBaxter.isCycleSetMul_iff]
  refine ⟨fun ⟨hbij, hcyc⟩ ↦ ⟨fun x s ↦ hbij (x, s), ?_, ?_⟩, ?_⟩
  · intro x y z s t q
    exact congrArg Prod.fst (hcyc (x, s) (y, t) (z, q))
  · intro x y z s t q
    exact congrArg Prod.snd (hcyc (x, s) (y, t) (z, q))
  · rintro ⟨hbij, hβ, hα⟩
    refine ⟨fun ⟨x, s⟩ ↦ hbij x s, fun ⟨x, s⟩ ⟨y, t⟩ ⟨z, q⟩ ↦ ?_⟩
    exact Prod.ext (hβ x y z s t q) (hα x y z s t q)

/-- Dynamical cycle set cocycle condition on $\alpha : X \times X \to S \times S \to S$ over a
cycle set $X$:
$\alpha_{x \cdot y, x \cdot z}(\alpha_{x, y}(s, t), \alpha_{x, z}(s, q)) =
\alpha_{y \cdot x, y \cdot z}(\alpha_{y, x}(t, s), \alpha_{y, z}(t, q))$. -/
def IsCycleSetDynamicalCocycle [YangBaxter.CycleSet X] (α : X × X → S × S → S) : Prop :=
  ∀ x y z : X, ∀ s t q : S,
    α (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z)
        (α (x, y) (s, t), α (x, z) (s, q)) =
      α (YangBaxter.CycleSet.sigma y x, YangBaxter.CycleSet.sigma y z)
        (α (y, x) (t, s), α (y, z) (t, q))

/-- Definitional equality for `IsCycleSetDynamicalCocycle`. -/
lemma isCycleSetDynamicalCocycle_def [YangBaxter.CycleSet X] (α : X × X → S × S → S) :
    IsCycleSetDynamicalCocycle α =
      (∀ x y z : X, ∀ s t q : S,
        α (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z)
            (α (x, y) (s, t), α (x, z) (s, q)) =
          α (YangBaxter.CycleSet.sigma y x, YangBaxter.CycleSet.sigma y z)
            (α (y, x) (t, s), α (y, z) (t, q))) :=
  rfl

@[simp, grind =]
lemma isCycleSetDynamicalCocycle_iff [YangBaxter.CycleSet X] (α : X × X → S × S → S) :
    IsCycleSetDynamicalCocycle α ↔
      ∀ x y z : X, ∀ s t q : S,
        α (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z)
            (α (x, y) (s, t), α (x, z) (s, q)) =
          α (YangBaxter.CycleSet.sigma y x, YangBaxter.CycleSet.sigma y z)
            (α (y, x) (t, s), α (y, z) (t, q)) :=
  Iff.rfl

/-- Corollary 7.2: For a cycle set $X$ and $\alpha : X \times X \to S \times S \to S$, the
operation $(x, s) \cdot (y, t) = (x \cdot y, \alpha_{x, y}(s, t))$ makes $X \times S$ a cycle
set if and only if every left translation is bijective and $\alpha$ is a dynamical cocycle. -/
theorem isCycleSetMul_dynamicalOp_iff [YangBaxter.CycleSet X] (α : X × X → S × S → S) :
    YangBaxter.IsCycleSetMul
        (biGroupoidProdOp α (fun _ p ↦ YangBaxter.CycleSet.sigma p.1 p.2)) ↔
      (∀ x : X, ∀ s : S,
        Function.Bijective (fun p : X × S ↦
          (YangBaxter.CycleSet.sigma x p.1, α (x, p.1) (s, p.2)))) ∧
      IsCycleSetDynamicalCocycle α := by
  rw [isCycleSetMul_biGroupoidProdOp_iff]
  refine ⟨fun ⟨hbij, _, hα⟩ ↦ ⟨hbij, hα⟩, fun ⟨hbij, hα⟩ ↦ ⟨hbij, ?_, hα⟩⟩
  intro x y z _ _ _
  exact YangBaxter.CycleSet.cycle_eq x y z

/-- Dynamical extension `YangBaxter.CycleSet (X × S)` of a cycle set $X$ by a dynamical cocycle
$\alpha$ with bijective left translations. -/
@[instance_reducible]
noncomputable def dynamicalCycleSet [YangBaxter.CycleSet X] (α : X × X → S × S → S)
    (hbij : ∀ x : X, ∀ s : S,
      Function.Bijective (fun p : X × S ↦
        (YangBaxter.CycleSet.sigma x p.1, α (x, p.1) (s, p.2))))
    (hα : IsCycleSetDynamicalCocycle α) : YangBaxter.CycleSet (X × S) :=
  YangBaxter.CycleSet.ofIsCycleSetMul
    ((isCycleSetMul_dynamicalOp_iff α).mpr ⟨hbij, hα⟩)

@[simp]
lemma dynamicalCycleSet_sigma_apply [YangBaxter.CycleSet X] (α : X × X → S × S → S)
    (hbij : ∀ x : X, ∀ s : S,
      Function.Bijective (fun p : X × S ↦
        (YangBaxter.CycleSet.sigma x p.1, α (x, p.1) (s, p.2))))
    (hα : IsCycleSetDynamicalCocycle α) (x y : X) (s t : S) :
    @YangBaxter.CycleSet.sigma (X × S) (dynamicalCycleSet α hbij hα) (x, s) (y, t) =
      (YangBaxter.CycleSet.sigma x y, α (x, y) (s, t)) :=
  rfl

end CycleSetDynamical

section LinearCycleSetDynamical

variable {X S : Type*}

/-- Repaired Proposition 7.3 predicate: coupled operations
$(x, s) \cdot (y, t) = (\beta_{s, t}(x, y), \alpha_{x, y}(s, t))$ and
$(x, s) + (y, t) = (\beta'_{s, t}(x, y), \alpha'_{x, y}(s, t))$ define a `LinearCycleSet`
on $X \times S$ if and only if $(X \times S, +)$ is an abelian group, left translations are
bijective, and the four coupled compatibility identities hold. -/
def IsLinearCycleSetProd (α α' : X × X → S × S → S) (β β' : S × S → X × X → X) : Prop :=
  (∃ instAdd : AddCommGroup (X × S),
    ∀ p q : X × S, (let _ := instAdd; p + q) = biGroupoidProdOp α' β' p q) ∧
  (∀ x : X, ∀ s : S,
    Function.Bijective (fun p : X × S ↦ (β (s, p.2) (x, p.1), α (x, p.1) (s, p.2)))) ∧
  (∀ x y z : X, ∀ s t q : S,
    β (s, α' (y, z) (t, q)) (x, β' (t, q) (y, z)) =
      β' (α (x, y) (s, t), α (x, z) (s, q)) (β (s, t) (x, y), β (s, q) (x, z))) ∧
  (∀ x y z : X, ∀ s t q : S,
    α (x, β' (t, q) (y, z)) (s, α' (y, z) (t, q)) =
      α' (β (s, t) (x, y), β (s, q) (x, z)) (α (x, y) (s, t), α (x, z) (s, q))) ∧
  (∀ x y z : X, ∀ s t q : S,
    β (α' (x, y) (s, t), q) (β' (s, t) (x, y), z) =
      β (α (x, y) (s, t), α (x, z) (s, q)) (β (s, t) (x, y), β (s, q) (x, z))) ∧
  (∀ x y z : X, ∀ s t q : S,
    α (β' (s, t) (x, y), z) (α' (x, y) (s, t), q) =
      α (β (s, t) (x, y), β (s, q) (x, z)) (α (x, y) (s, t), α (x, z) (s, q)))

/-- Repaired Proposition 7.3: there exists a `LinearCycleSet (X × S)` structure whose addition is
`biGroupoidProdOp α' β'` and whose left multiplication is `biGroupoidProdOp α β` if and only if
`IsLinearCycleSetProd α α' β β'` holds. -/
theorem isLinearCycleSetProd_iff (α α' : X × X → S × S → S) (β β' : S × S → X × X → X) :
    (∃ inst : LinearCycleSet (X × S),
      (∀ p q : X × S, (let _ := inst.toAddCommGroup; p + q) = biGroupoidProdOp α' β' p q) ∧
      (∀ p q : X × S,
        @YangBaxter.CycleSet.sigma (X × S) inst.toCycleSet p q = biGroupoidProdOp α β p q)) ↔
      IsLinearCycleSetProd α α' β β' := by
  refine ⟨?_, ?_⟩
  · rintro ⟨inst, hadd, hmul⟩
    refine ⟨⟨inst.toAddCommGroup, hadd⟩, fun x s ↦ ?_, ?_, ?_, ?_, ?_⟩
    · have hb := (@YangBaxter.CycleSet.sigma (X × S) inst.toCycleSet (x, s)).bijective
      have heq : (fun p : X × S ↦ (β (s, p.2) (x, p.1), α (x, p.1) (s, p.2))) =
          @YangBaxter.CycleSet.sigma (X × S) inst.toCycleSet (x, s) := by
        funext ⟨y, t⟩
        exact (hmul (x, s) (y, t)).symm
      rw [heq]
      exact hb
    · intro x y z s t q
      have h := @LinearCycleSet.sigma_add (X × S) inst (x, s) (y, t) (z, q)
      simp only [hmul, hadd, biGroupoidProdOp_apply] at h
      exact congrArg Prod.fst h
    · intro x y z s t q
      have h := @LinearCycleSet.sigma_add (X × S) inst (x, s) (y, t) (z, q)
      simp only [hmul, hadd, biGroupoidProdOp_apply] at h
      exact congrArg Prod.snd h
    · intro x y z s t q
      have h := @LinearCycleSet.add_sigma (X × S) inst (x, s) (y, t) (z, q)
      simp only [hmul, hadd, biGroupoidProdOp_apply] at h
      exact congrArg Prod.fst h
    · intro x y z s t q
      have h := @LinearCycleSet.add_sigma (X × S) inst (x, s) (y, t) (z, q)
      simp only [hmul, hadd, biGroupoidProdOp_apply] at h
      exact congrArg Prod.snd h
  · rintro ⟨⟨instAdd, hadd⟩, hbij, h1, h2, h3, h4⟩
    let _ := instAdd
    refine ⟨LinearCycleSet.ofAddCommGroup
      (fun p ↦ Equiv.ofBijective (biGroupoidProdOp α β p) (hbij p.1 p.2))
      (fun ⟨x, s⟩ ⟨y, t⟩ ⟨z, q⟩ ↦ ?_)
      (fun ⟨x, s⟩ ⟨y, t⟩ ⟨z, q⟩ ↦ ?_), hadd, fun _ _ ↦ rfl⟩
    · simp only [hadd, biGroupoidProdOp_apply]
      exact Prod.ext (h1 x y z s t q) (h2 x y z s t q)
    · simp only [hadd, biGroupoidProdOp_apply]
      exact Prod.ext (h3 x y z s t q) (h4 x y z s t q)

/-- Linear cycle set dynamical cocycle conditions on
$\alpha, \alpha' : X \times X \to S \times S \to S$ over a linear cycle set $X$. -/
def IsLinearCycleSetDynamicalCocycle [LinearCycleSet X]
    (α α' : X × X → S × S → S) : Prop :=
  (∀ x y z : X, ∀ s t q : S,
    α (x, y + z) (s, α' (y, z) (t, q)) =
      α' (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z)
        (α (x, y) (s, t), α (x, z) (s, q))) ∧
  (∀ x y z : X, ∀ s t q : S,
    α (x + y, z) (α' (x, y) (s, t), q) =
      α (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z)
        (α (x, y) (s, t), α (x, z) (s, q)))

/-- Definitional equality for `IsLinearCycleSetDynamicalCocycle`. -/
lemma isLinearCycleSetDynamicalCocycle_def [LinearCycleSet X]
    (α α' : X × X → S × S → S) :
    IsLinearCycleSetDynamicalCocycle α α' =
      ((∀ x y z : X, ∀ s t q : S,
        α (x, y + z) (s, α' (y, z) (t, q)) =
          α' (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z)
            (α (x, y) (s, t), α (x, z) (s, q))) ∧
      (∀ x y z : X, ∀ s t q : S,
        α (x + y, z) (α' (x, y) (s, t), q) =
          α (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z)
            (α (x, y) (s, t), α (x, z) (s, q)))) :=
  rfl

@[simp, grind =]
lemma isLinearCycleSetDynamicalCocycle_iff [LinearCycleSet X]
    (α α' : X × X → S × S → S) :
    IsLinearCycleSetDynamicalCocycle α α' ↔
      (∀ x y z : X, ∀ s t q : S,
        α (x, y + z) (s, α' (y, z) (t, q)) =
          α' (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z)
            (α (x, y) (s, t), α (x, z) (s, q))) ∧
      (∀ x y z : X, ∀ s t q : S,
        α (x + y, z) (α' (x, y) (s, t), q) =
          α (YangBaxter.CycleSet.sigma x y, YangBaxter.CycleSet.sigma x z)
            (α (x, y) (s, t), α (x, z) (s, q))) :=
  Iff.rfl

/-- Repaired Corollary 7.4: for a linear cycle set $(X, \cdot, +)$ and
$\alpha, \alpha' : X \times X \to S \times S \to S$, the operations
$(x, s) \cdot (y, t) = (x \cdot y, \alpha_{x, y}(s, t))$ and
$(x, s) + (y, t) = (x + y, \alpha'_{x, y}(s, t))$ make $X \times S$ a linear cycle set if and
only if $(X \times S, +)$ is an abelian group, left translations are bijective, and
`IsLinearCycleSetDynamicalCocycle α α'` holds. -/
theorem isLinearCycleSetDynamical_iff [LinearCycleSet X] (α α' : X × X → S × S → S) :
    (∃ inst : LinearCycleSet (X × S),
      (∀ p q : X × S,
        (let _ := inst.toAddCommGroup; p + q) =
          biGroupoidProdOp α' (fun _ p' ↦ p'.1 + p'.2) p q) ∧
      (∀ p q : X × S,
        @YangBaxter.CycleSet.sigma (X × S) inst.toCycleSet p q =
          biGroupoidProdOp α (fun _ p' ↦ YangBaxter.CycleSet.sigma p'.1 p'.2) p q)) ↔
      (∃ instAdd : AddCommGroup (X × S),
        ∀ p q : X × S,
          (let _ := instAdd; p + q) = biGroupoidProdOp α' (fun _ p' ↦ p'.1 + p'.2) p q) ∧
      (∀ x : X, ∀ s : S,
        Function.Bijective (fun p : X × S ↦
          (YangBaxter.CycleSet.sigma x p.1, α (x, p.1) (s, p.2)))) ∧
      IsLinearCycleSetDynamicalCocycle α α' := by
  rw [isLinearCycleSetProd_iff]
  refine ⟨fun ⟨hadd, hbij, _, hc1, _, hc2⟩ ↦ ⟨hadd, hbij, ⟨hc1, hc2⟩⟩,
    fun ⟨hadd, hbij, ⟨hc1, hc2⟩⟩ ↦ ⟨hadd, hbij, ?_, hc1, ?_, hc2⟩⟩
  · intro x y z _ _ _
    exact LinearCycleSet.sigma_add x y z
  · intro x y z _ _ _
    exact LinearCycleSet.add_sigma x y z

/-- Dynamical extension `LinearCycleSet (X × S)` of a linear cycle set $X$ by a dynamical cocycle
$(\alpha, \alpha')$ with abelian group addition on $X \times S$ and bijective left
translations. -/
@[instance_reducible]
noncomputable def dynamicalLinearCycleSet [LinearCycleSet X]
    (α α' : X × X → S × S → S)
    (instAdd : AddCommGroup (X × S))
    (hadd : ∀ p q : X × S,
      (let _ := instAdd; p + q) = biGroupoidProdOp α' (fun _ p' ↦ p'.1 + p'.2) p q)
    (hbij : ∀ x : X, ∀ s : S,
      Function.Bijective (fun p : X × S ↦
        (YangBaxter.CycleSet.sigma x p.1, α (x, p.1) (s, p.2))))
    (hcoc : IsLinearCycleSetDynamicalCocycle α α') : LinearCycleSet (X × S) :=
  let _ := instAdd
  LinearCycleSet.ofAddCommGroup
    (fun p ↦ Equiv.ofBijective
      (biGroupoidProdOp α (fun _ p' ↦ YangBaxter.CycleSet.sigma p'.1 p'.2) p)
      (hbij p.1 p.2))
    (fun ⟨x, s⟩ ⟨y, t⟩ ⟨z, q⟩ ↦ by
      simp only [hadd, biGroupoidProdOp_apply]
      exact Prod.ext (LinearCycleSet.sigma_add x y z) (hcoc.1 x y z s t q))
    (fun ⟨x, s⟩ ⟨y, t⟩ ⟨z, q⟩ ↦ by
      simp only [hadd, biGroupoidProdOp_apply]
      exact Prod.ext (LinearCycleSet.add_sigma x y z) (hcoc.2 x y z s t q))

end LinearCycleSetDynamical

section CounterexampleAndWitnesses

/-- Counterexample showing that the abelian group condition on $(X \times S, +)$ cannot be
omitted from Proposition 7.3 or Corollary 7.4: over
$X = \mathrm{TrivialLinearCycleSet}(\mathbb{Z}/2\mathbb{Z})$ and $S = \mathbb{Z}/2\mathbb{Z}$,
taking $\alpha_{(x,y)}(s, t) = t$ and $\alpha'_{(x,y)}(s, t) = 0$ satisfies bijectivity of left
translations and all dynamical cocycle equations, yet $(X \times S, +)$ has no additive identity
element and therefore cannot carry a `LinearCycleSet` structure. -/
theorem not_isLinearCycleSetProd_zeroAdd_counterexample :
    let X := TrivialLinearCycleSet (ZMod 2)
    let S := ZMod 2
    let α : X × X → S × S → S := fun _ p ↦ p.2
    let α' : X × X → S × S → S := fun _ _ ↦ 0
    (∀ x : X, ∀ s : S,
      Function.Bijective (fun p : X × S ↦
        (YangBaxter.CycleSet.sigma x p.1, α (x, p.1) (s, p.2)))) ∧
    IsLinearCycleSetDynamicalCocycle α α' ∧
    ¬ IsLinearCycleSetProd α α'
      (fun _ p ↦ YangBaxter.CycleSet.sigma p.1 p.2) (fun _ p ↦ p.1 + p.2) := by
  intro X S α α'
  refine ⟨fun _ _ ↦ Function.bijective_id, ⟨fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ rfl⟩, ?_⟩
  rintro ⟨⟨instAdd, hadd⟩, _⟩
  have h1 := hadd (@Zero.zero (X × S) instAdd.toZero)
    (TrivialLinearCycleSet.ofAdd 0, (1 : ZMod 2))
  have h2 := @zero_add (X × S) instAdd.toAddZeroClass
    (TrivialLinearCycleSet.ofAdd 0, (1 : ZMod 2))
  have h01 : (0 : ZMod 2) = 1 := congrArg Prod.snd (h1.symm.trans h2)
  exact absurd h01 (by decide)

end CounterexampleAndWitnesses

end Papers.arxiv_2102_12709
