module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia dal Verme, Thomas Weigel,
   "Bass-Serre theory for groupoids", arXiv:2107.09576, https://arxiv.org/abs/2107.09576, DOI:
   https://doi.org/10.1016/j.jpaa.2025.108074. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09576.BassSerreForest
public import Papers.arxiv_2107_09576.DesingularizationCoherent

/-!
# Section 7 Example and Genuine-Carrier Counterexamples for Formalization Notes

This module formalizes:
1. **Section 7 Example** (`bsgroupoids.tex`, Section 7): the concrete wide graph of groupoids
   over the single-edge segment graph `sec8Graph` with pair vertex groupoids and discrete edge
   groupoid. We prove a strict `GroupoidIso` with `IntPairGpd` (`a_v ≠ a_w`, infinite-order loop
   `a_v ≫ a_w⁻¹`, pairwise distinct alternating words), bipartiteness, two vertex orbits, and
   `2`-regularity (`star _ w ≃ Bool`) of `sec8BSForest`, and construct `\sigma_1, \sigma_2,
   \sigma_e` with their stabilizers, incidence, saturation partitions, and `ConcreteTreeOfReps`.
2. **Genuine-carrier counterexamples for the four verified source discrepancies** in
   `arXiv:2107.09576v2` (documented under `## Formalization Notes` in `README.md`):
   `erratum_wide_discrete_same_fiber_card` / `erratum_wide_disconnected_obstruction`,
   `erratum_isotropy_orbit_fails_in_bsFiber`,
   `erratum_free_groupoid_without_r1_not_unique`, and
   `erratum_unsplit_parent_step_cycle` / `erratum_unoriented_edge_saturation_overlap`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2107_09576

open scoped Papers.arxiv_2107_09576

open CategoryTheory TauCeti

/-! ## 1. Small Concrete Groupoids and Segment Graph -/

/-- Pair (indiscrete) groupoid on two objects `x1` and `x2`. -/
inductive PairBool : Type | x1 | x2 deriving DecidableEq
instance instGroupoidPairBool : Groupoid.{0} PairBool where
  Hom _ _ := PUnit; id _ := PUnit.unit; comp _ _ := PUnit.unit; inv _ := PUnit.unit
/-- Discrete groupoid on two objects `z1` and `z2`. -/
inductive DiscreteBool : Type | z1 | z2 deriving DecidableEq
instance instGroupoidDiscreteBool : Groupoid.{0} DiscreteBool where
  Hom a b := PLift (a = b); id _ := ⟨rfl⟩
  comp f g := ⟨f.down.trans g.down⟩; inv f := ⟨f.down.symm⟩
/-- Trivial one-object, one-morphism groupoid. -/
inductive TrivialGpd : Type | pt deriving DecidableEq
instance instGroupoidTrivialGpd : Groupoid.{0} TrivialGpd where
  Hom _ _ := PUnit; id _ := PUnit.unit; comp _ _ := PUnit.unit; inv _ := PUnit.unit
/-- Two-object groupoid with integer-labeled morphisms (`Hom a b = ℤ`, composition `+`). -/
inductive IntPairGpd : Type | u1 | u2 deriving DecidableEq
instance instGroupoidIntPairGpd : Groupoid.{0} IntPairGpd where
  Hom _ _ := ℤ; id _ := 0; comp m n := m + n; inv m := -m
  id_comp := Int.zero_add; comp_id := Int.add_zero; assoc := Int.add_assoc
  inv_comp := Int.add_left_neg; comp_inv := Int.add_right_neg
/-- One-object groupoid whose automorphism group is `(ℤ, +)`. -/
inductive IntOneGpd : Type | pt deriving DecidableEq
instance instGroupoidIntOneGpd : Groupoid.{0} IntOneGpd where
  Hom _ _ := ℤ; id _ := 0; comp m n := m + n; inv m := -m
  id_comp := Int.zero_add; comp_id := Int.add_zero; assoc := Int.add_assoc
  inv_comp := Int.add_left_neg; comp_inv := Int.add_right_neg

/-- Canonical embedding functor `DiscreteBool ⥤ PairBool` sending `z1 ↦ x1` and `z2 ↦ x2`. -/
@[expose] def discreteToPairFunctor : DiscreteBool ⥤ PairBool where
  obj | .z1 => .x1 | .z2 => .x2
  map _ := PUnit.unit

/-- Inverse object map `PairBool → DiscreteBool` sending `x1 ↦ z1` and `x2 ↦ z2`. -/
@[expose] def pairBoolToDiscreteObj : PairBool → DiscreteBool | .x1 => .z1 | .x2 => .z2

@[simp] theorem discreteToPair_pairBoolToDiscrete (x : PairBool) :
    discreteToPairFunctor.obj (pairBoolToDiscreteObj x) = x := by cases x <;> rfl

theorem discreteToPairFunctor_obj_bijective : Function.Bijective discreteToPairFunctor.obj :=
  ⟨fun a b h ↦ (by cases a <;> cases b <;> first | rfl | cases h),
   fun y ↦ ⟨pairBoolToDiscreteObj y, discreteToPair_pairBoolToDiscrete y⟩⟩

theorem discreteToPairFunctor_totalMap_injective :
    Function.Injective (totalMap discreteToPairFunctor) :=
  (totalMap_injective_iff_obj_injective_and_faithful _).mpr
    ⟨discreteToPairFunctor_obj_bijective.1, ⟨fun {a b} f g _ ↦ by cases f; cases g; rfl⟩⟩

/-- The single-edge segment graph `Γ = ({false, true}, {false, true})` with `src false = false`,
`tgt false = true`, and `rev = not`. -/
abbrev sec8Graph : TauCeti.SerreGraph.{0, 0} where
  V := Bool; E := Bool; src b := b; rev b := !b
  rev_rev b := Bool.not_not b; rev_ne b := by cases b <;> decide

/-- `sec8Graph` is a tree. -/
theorem sec8Graph_isTree : sec8Graph.IsTree := by
  rw [SerreGraph.isTree_iff]
  refine ⟨(SerreGraph.connected_iff _).mpr ⟨⟨false⟩,
    SerreGraph.preconnected_of_forall_nonempty_path _ false fun b ↦ ?_⟩,
    (SerreGraph.isAcyclic_iff _).mpr fun u p hp ↦ ?_⟩
  · cases b
    · exact ⟨@Quiver.Path.nil sec8Graph.V sec8Graph.toQuiver false⟩
    · exact ⟨@Quiver.Hom.toPath sec8Graph.V sec8Graph.toQuiver false true ⟨false, rfl, rfl⟩⟩
  · cases p with
    | nil => rfl
    | @cons _ _ q f =>
      exfalso; cases q with
      | nil =>
        have h : f.1 = !f.1 := f.2.1.trans f.2.2.symm
        cases hf : f.1 <;> rw [hf] at h <;> cases h
      | @cons _ _ r g =>
        exact ((SerreGraph.Path.isReduced_cons_cons sec8Graph r g f).mp hp).2
          (g.2.2.trans f.2.1.symm).symm

/-- Spanning tree of `sec8Graph` containing both darts (`Set.univ`). -/
abbrev sec8Tree : sec8Graph.SpanningTree where
  darts := Set.univ; rev_mem _ _ := trivial
  isTree := by
    let ΓR := sec8Graph.restrict Set.univ (fun _ _ ↦ trivial)
    rw [SerreGraph.isTree_iff]
    refine ⟨(SerreGraph.connected_iff _).mpr ⟨⟨false⟩,
      SerreGraph.preconnected_of_forall_nonempty_path _ false fun b ↦ ?_⟩,
      (SerreGraph.isAcyclic_restrict_iff sec8Graph Set.univ (fun _ _ ↦ trivial)).mpr
        fun u p hp _ ↦ sec8Graph_isTree.eq_nil_of_isReduced sec8Graph p hp⟩
    cases b
    · exact ⟨@Quiver.Path.nil ΓR.V ΓR.toQuiver false⟩
    · exact ⟨@Quiver.Hom.toPath ΓR.V ΓR.toQuiver false true ⟨⟨false, trivial⟩, rfl, rfl⟩⟩

/-- Positive orientation `{false}` of `sec8Graph`, picking the dart `e : false → true`. -/
abbrev sec8Orient : Set sec8Graph.E := {false}

/-- Proof that `sec8Orient = {false}` is an orientation of `sec8Graph`. -/
theorem sec8Orient_isOrientation : sec8Graph.IsOrientation sec8Orient := by
  rw [SerreGraph.isOrientation_iff]; intro e; cases e <;> simp [sec8Orient]

/-! ## 2. Section 7 Example: Graph of Groupoids and Fundamental Groupoid -/

/-- The concrete graph of groupoids over `sec8Graph`: both vertex groupoids are `PairBool`, the
unique geometric edge carries `DiscreteBool`, and both boundary embeddings are
`discreteToPairFunctor`. -/
abbrev sec8GraphOfGroupoids : GraphOfGroupoids.{0, 0, 0, 0, 0, 0} sec8Graph where
  vertexGroupoid _ := PairBool; edgeGroupoid _ := DiscreteBool
  α _ := discreteToPairFunctor; α_totalMap_injective _ := discreteToPairFunctor_totalMap_injective

/-- `sec8GraphOfGroupoids` is wide. -/
theorem sec8GraphOfGroupoids_isWide : sec8GraphOfGroupoids.IsWide := fun _ ↦
  discreteToPairFunctor_obj_bijective.2

/-- `sec8GraphOfGroupoids` is rooted at `(sec8Tree, false)`. -/
theorem sec8GraphOfGroupoids_isRooted : sec8GraphOfGroupoids.IsRootedAt sec8Tree false :=
  sec8GraphOfGroupoids_isWide.isRootedAt sec8Tree false

private lemma sec8_αSrc_obj (e : Bool) (z : DiscreteBool) :
    (sec8GraphOfGroupoids.αSrc e).obj z = discreteToPairFunctor.obj z := by
  rw [GraphOfGroupoids.αSrc_obj]; simp [Equiv.cast_refl]

@[simp] theorem sec8_rootObj_eq (b : Bool) (x : PairBool) :
    sec8GraphOfGroupoids.rootObj sec8GraphOfGroupoids_isRooted b x = x := by
  cases b with
  | false => exact sec8GraphOfGroupoids.rootObj_root sec8GraphOfGroupoids_isRooted x
  | true =>
    obtain ⟨z, rfl⟩ := discreteToPairFunctor_obj_bijective.2 x
    have h := sec8GraphOfGroupoids.rootObj_α_eq_αSrc sec8GraphOfGroupoids_isRooted
      (e := false) (Set.mem_univ false) z
    change sec8GraphOfGroupoids.rootObj sec8GraphOfGroupoids_isRooted true
        (discreteToPairFunctor.obj z) =
      sec8GraphOfGroupoids.rootObj sec8GraphOfGroupoids_isRooted false
        ((sec8GraphOfGroupoids.αSrc false).obj z) at h
    rw [h, sec8_αSrc_obj, sec8GraphOfGroupoids.rootObj_root]

/-- First unit `u_1` of the Section 7 fundamental groupoid. -/
abbrev sec8U1 : Pi1Obj sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted := ⟨.x1⟩
/-- Second unit `u_2` of the Section 7 fundamental groupoid. -/
abbrev sec8U2 : Pi1Obj sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted := ⟨.x2⟩

/-- Bijection exhibiting that the Section 7 fundamental groupoid has exactly two objects. -/
def sec8Pi1ObjEquiv : Pi1Obj sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted ≃ Bool where
  toFun | ⟨.x1⟩ => false | ⟨.x2⟩ => true
  invFun | false => sec8U1 | true => sec8U2
  left_inv x := by rcases x with ⟨_ | _⟩ <;> rfl
  right_inv b := by cases b <;> rfl

/-- Generator `a_v : u_1 ⟶ u_2` coming from the first vertex groupoid `𝒢_v`. -/
noncomputable def sec8Av : sec8U1 ⟶ sec8U2 :=
  eqToHom (Pi1Obj.ext (sec8_rootObj_eq false .x1).symm) ≫
    (sec8GraphOfGroupoids.pi1Vtx sec8GraphOfGroupoids_isRooted false).map PUnit.unit ≫
    eqToHom (Pi1Obj.ext (sec8_rootObj_eq false .x2))

/-- Generator `a_w : u_1 ⟶ u_2` coming from the second vertex groupoid `𝒢_w`. -/
noncomputable def sec8Aw : sec8U1 ⟶ sec8U2 :=
  eqToHom (Pi1Obj.ext (sec8_rootObj_eq true .x1).symm) ≫
    (sec8GraphOfGroupoids.pi1Vtx sec8GraphOfGroupoids_isRooted true).map PUnit.unit ≫
    eqToHom (Pi1Obj.ext (sec8_rootObj_eq true .x2))

/-- Fundamental loop `a_v ≫ a_w⁻¹ : u_1 ⟶ u_1` in the Section 7 fundamental groupoid. -/
noncomputable def sec8Loop : sec8U1 ⟶ sec8U1 := sec8Av ≫ Groupoid.inv sec8Aw

private def gpdPow {G : Type*} [Groupoid G] {a : G} (g : a ⟶ a) : ℕ → (a ⟶ a)
  | 0 => 𝟙 a | n + 1 => gpdPow g n ≫ g

/-- Integer power of an endomorphism `g : a ⟶ a` in any groupoid. -/
def gpdZpow {G : Type*} [Groupoid G] {a : G} (g : a ⟶ a) : ℤ → (a ⟶ a)
  | .ofNat n => gpdPow g n
  | .negSucc n => gpdPow (Groupoid.inv g) (n + 1)

private lemma gpdZpow_add_one {G : Type*} [Groupoid G] {a : G} (g : a ⟶ a) (k : ℤ) :
    gpdZpow g (k + 1) = gpdZpow g k ≫ g := by
  cases k with
  | ofNat _ => rfl
  | negSucc n =>
    cases n with
    | zero => change 𝟙 a = (𝟙 a ≫ Groupoid.inv g) ≫ g; rw [Category.id_comp, Groupoid.inv_comp]
    | succ m =>
      change gpdPow (Groupoid.inv g) (m + 1) =
        (gpdPow (Groupoid.inv g) (m + 1) ≫ Groupoid.inv g) ≫ g
      rw [Category.assoc, Groupoid.inv_comp, Category.comp_id]

private lemma gpdZpow_sub_one {G : Type*} [Groupoid G] {a : G} (g : a ⟶ a) (k : ℤ) :
    gpdZpow g (k - 1) = gpdZpow g k ≫ Groupoid.inv g := by
  have h := gpdZpow_add_one g (k - 1); rw [Int.sub_add_cancel] at h
  rw [h, Category.assoc, Groupoid.comp_inv, Category.comp_id]

private lemma gpdZpow_add {G : Type*} [Groupoid G] {a : G} (g : a ⟶ a) (m n : ℤ) :
    gpdZpow g (m + n) = gpdZpow g m ≫ gpdZpow g n := by
  induction n using Int.induction_on with
  | zero => rw [Int.add_zero]; exact (Category.comp_id (gpdZpow g m)).symm
  | succ k ih => rw [← Int.add_assoc, gpdZpow_add_one, ih, gpdZpow_add_one, Category.assoc]
  | pred k ih => rw [← Int.add_sub_assoc, gpdZpow_sub_one, ih, gpdZpow_sub_one, Category.assoc]

private lemma functor_map_gpdZpow {G H : Type*} [Groupoid G] [Groupoid H] (F : G ⥤ H)
    {a : G} (g : a ⟶ a) (k : ℤ) : F.map (gpdZpow g k) = gpdZpow (F.map g) k := by
  induction k using Int.induction_on with
  | zero => exact F.map_id a
  | succ n ih => rw [gpdZpow_add_one, F.map_comp, ih, gpdZpow_add_one]
  | pred n ih =>
    rw [gpdZpow_sub_one, F.map_comp, ih, gpdZpow_sub_one, Groupoid.inv_eq_inv,
      Groupoid.inv_eq_inv, Functor.map_inv]

private def pairBoolWeight : PairBool → ℤ | .x1 => 0 | .x2 => 1
private def pairBoolToIntPairObj : PairBool → IntPairGpd | .x1 => .u1 | .x2 => .u2

private def pairBoolWeightFunctor : PairBool ⥤ IntPairGpd where
  obj := pairBoolToIntPairObj
  map {a b} _ := pairBoolWeight b - pairBoolWeight a
  map_id a := Int.sub_self (pairBoolWeight a)
  map_comp {a b c} _ _ := by
    change pairBoolWeight c - pairBoolWeight a =
      (pairBoolWeight b - pairBoolWeight a) + (pairBoolWeight c - pairBoolWeight b); omega

private lemma intPairGpd_eqToHom {a b : IntPairGpd} (h : a = b) : eqToHom h = (0 : ℤ) := by
  subst h; rfl

/-- Weight functor `\pi_1(\mathcal{G}(\Gamma)) \⥤ \mathrm{IntPairGpd}` sending `a_v \mapsto 1`
and `a_w \mapsto 0`. -/
noncomputable def sec8WeightFunctor :
    Pi1Obj sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted ⥤ IntPairGpd :=
  Pi1.lift (fun a ↦ pairBoolToIntPairObj a.obj)
    (fun b ↦ match b with
      | false => pairBoolWeightFunctor
      | true => { obj := pairBoolToIntPairObj, map _ := (0 : ℤ), map_id _ := rfl,
                  map_comp _ _ := rfl })
    (fun b x ↦ by cases b <;> simp [pairBoolWeightFunctor])
    (fun _ _ ↦ (0 : ℤ))
    (fun _ _ ↦ by rw [intPairGpd_eqToHom, intPairGpd_eqToHom]; rfl)
    (fun _ _ ↦ (intPairGpd_eqToHom _).symm)
    (fun e {z₁ z₂} ⟨heq⟩ ↦ by
      subst heq
      rw [intPairGpd_eqToHom, intPairGpd_eqToHom, intPairGpd_eqToHom, intPairGpd_eqToHom]
      cases e <;> cases z₁ <;> rfl)

private lemma sec8WeightFunctor_map_pi1Vtx (b : Bool) (x y : PairBool) :
    (sec8WeightFunctor.map
      (X := (sec8GraphOfGroupoids.pi1Vtx sec8GraphOfGroupoids_isRooted b).obj x)
      (Y := (sec8GraphOfGroupoids.pi1Vtx sec8GraphOfGroupoids_isRooted b).obj y)
      ((sec8GraphOfGroupoids.pi1Vtx sec8GraphOfGroupoids_isRooted b).map
        (PUnit.unit : x ⟶ y)) : ℤ) =
      if b = false then pairBoolWeight y - pairBoolWeight x else 0 := by
  dsimp only [sec8WeightFunctor]
  rw [Pi1.lift_map_pi1Vtx (edgeMap_r1 := fun _ _ ↦ (intPairGpd_eqToHom _).symm),
    intPairGpd_eqToHom, intPairGpd_eqToHom]
  cases b <;> dsimp only [pairBoolWeightFunctor] <;>
    exact (Int.zero_add _).trans (Int.add_zero _)

@[simp] theorem sec8WeightFunctor_map_av : sec8WeightFunctor.map sec8Av = (1 : ℤ) := by
  dsimp only [sec8Av]
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, intPairGpd_eqToHom,
    intPairGpd_eqToHom, sec8WeightFunctor_map_pi1Vtx]; rfl

@[simp] theorem sec8WeightFunctor_map_aw : sec8WeightFunctor.map sec8Aw = (0 : ℤ) := by
  dsimp only [sec8Aw]
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, intPairGpd_eqToHom,
    intPairGpd_eqToHom, sec8WeightFunctor_map_pi1Vtx]; rfl

@[simp] theorem sec8WeightFunctor_map_loop : sec8WeightFunctor.map sec8Loop = (1 : ℤ) := by
  dsimp only [sec8Loop]
  rw [Functor.map_comp, sec8WeightFunctor_map_av, Groupoid.inv_eq_inv, Functor.map_inv,
    ← Groupoid.inv_eq_inv, sec8WeightFunctor_map_aw]; rfl

private lemma sec8WeightFunctor_map_zpow (k : ℤ) :
    sec8WeightFunctor.map (gpdZpow sec8Loop k) = k := by
  rw [functor_map_gpdZpow, sec8WeightFunctor_map_loop]
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [gpdZpow_add_one]; exact congrArg (· + 1) ih
  | pred n ih => rw [gpdZpow_sub_one]; exact congrArg (· + -1) ih

private noncomputable def intPairGpdToSec8 :
    IntPairGpd ⥤ Pi1Obj sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted where
  obj | .u1 => sec8U1 | .u2 => sec8U2
  map {a b} k :=
    match a, b with
    | .u1, .u1 => gpdZpow sec8Loop k
    | .u1, .u2 => gpdZpow sec8Loop k ≫ sec8Aw
    | .u2, .u1 => Groupoid.inv sec8Aw ≫ gpdZpow sec8Loop k
    | .u2, .u2 => Groupoid.inv sec8Aw ≫ gpdZpow sec8Loop k ≫ sec8Aw
  map_id a := by
    cases a with
    | u1 => rfl
    | u2 =>
      change Groupoid.inv sec8Aw ≫ 𝟙 sec8U1 ≫ sec8Aw = 𝟙 sec8U2
      rw [Category.id_comp, Groupoid.inv_comp]
  map_comp {a b c} m n := by
    have hcomp : ∀ {x y z : IntPairGpd} (p : x ⟶ y) (q : y ⟶ z),
        (p ≫ q) = (show ℤ from p) + (show ℤ from q) := fun _ _ ↦ rfl
    have hinv : ∀ {x : Pi1Obj sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted}
        (h : sec8U1 ⟶ x), sec8Aw ≫ Groupoid.inv sec8Aw ≫ h = h := fun h ↦ by
      rw [← Category.assoc, Groupoid.comp_inv, Category.id_comp]
    cases a <;> cases b <;> cases c <;>
      dsimp only <;> rw [hcomp, gpdZpow_add] <;> simp only [Category.assoc, hinv]

/-- Strict groupoid isomorphism between the Section 7 fundamental groupoid and `IntPairGpd`. -/
noncomputable def sec8Pi1IsoIntPairGpd :
    GroupoidIso (Pi1Obj sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted) IntPairGpd where
  toFunctor := sec8WeightFunctor
  invFunctor := intPairGpdToSec8
  left_inv := by
    refine Pi1.lift_unique (fun a ↦ by rcases a with ⟨_ | _⟩ <;> rfl)
      (fun b {x y} g ↦ ?_) (fun e z ↦ ?_)
    · cases g
      let F := sec8WeightFunctor ⋙ intPairGpdToSec8
      have hconj : ∀ {u v : Pi1Obj sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted}
          (f : u ⟶ v), (F.map f = eqToHom (by rcases u with ⟨_ | _⟩ <;> rfl) ≫ f ≫
            eqToHom (by rcases v with ⟨_ | _⟩ <;> rfl)) →
          ∀ {u' v' : Pi1Obj sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted}
            (hu : u' = u) (hv : v' = v),
            eqToHom (by rcases u' with ⟨_ | _⟩ <;> rfl) ≫
              F.map (eqToHom hu ≫ f ≫ eqToHom hv.symm) ≫
              eqToHom (by rcases v' with ⟨_ | _⟩ <;> rfl) = eqToHom hu ≫ f ≫ eqToHom hv.symm := by
        intro u v f hf u' v' hu hv; subst hu hv; simp [hf]
      have hmid : (sec8GraphOfGroupoids.pi1Vtx sec8GraphOfGroupoids_isRooted b).map
            (X := x) (Y := y) PUnit.unit =
          eqToHom (Pi1Obj.ext (sec8_rootObj_eq b x)) ≫
            (eqToHom (Pi1Obj.ext (sec8_rootObj_eq b x).symm) ≫
              (sec8GraphOfGroupoids.pi1Vtx sec8GraphOfGroupoids_isRooted b).map
                (X := x) (Y := y) PUnit.unit ≫
              eqToHom (Pi1Obj.ext (sec8_rootObj_eq b y))) ≫
            eqToHom (Pi1Obj.ext (sec8_rootObj_eq b y).symm) := by simp
      rw [hmid]
      refine hconj _ ?_ (Pi1Obj.ext (sec8_rootObj_eq b x)) (Pi1Obj.ext (sec8_rootObj_eq b y))
      have hid_f : ∀ (c : Bool) (z : PairBool),
          eqToHom (Pi1Obj.ext (sec8_rootObj_eq c z).symm) ≫
            (sec8GraphOfGroupoids.pi1Vtx sec8GraphOfGroupoids_isRooted c).map
              (X := z) (Y := z) PUnit.unit ≫
            eqToHom (Pi1Obj.ext (sec8_rootObj_eq c z)) =
          𝟙 (⟨z⟩ : Pi1Obj sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted) := fun c z ↦ by
        have h1 : (sec8GraphOfGroupoids.pi1Vtx sec8GraphOfGroupoids_isRooted c).map
            (X := z) (Y := z) PUnit.unit = 𝟙 _ :=
          (sec8GraphOfGroupoids.pi1Vtx sec8GraphOfGroupoids_isRooted c).map_id z
        rw [h1]; simp
      have hF_av : F.map sec8Av = sec8Av := by
        change intPairGpdToSec8.map (sec8WeightFunctor.map sec8Av) = sec8Av
        rw [sec8WeightFunctor_map_av]
        change (𝟙 sec8U1 ≫ sec8Av ≫ Groupoid.inv sec8Aw) ≫ sec8Aw = sec8Av; simp [Category.assoc]
      have hF_aw : F.map sec8Aw = sec8Aw := by
        change intPairGpdToSec8.map (sec8WeightFunctor.map sec8Aw) = sec8Aw
        rw [sec8WeightFunctor_map_aw]; exact Category.id_comp _
      have hinv_f : ∀ (c : Bool),
          eqToHom (Pi1Obj.ext (sec8_rootObj_eq c .x2).symm) ≫
            (sec8GraphOfGroupoids.pi1Vtx sec8GraphOfGroupoids_isRooted c).map
              (X := PairBool.x2) (Y := PairBool.x1) PUnit.unit ≫
            eqToHom (Pi1Obj.ext (sec8_rootObj_eq c .x1)) =
          inv (eqToHom (Pi1Obj.ext (sec8_rootObj_eq c .x1).symm) ≫
            (sec8GraphOfGroupoids.pi1Vtx sec8GraphOfGroupoids_isRooted c).map
              (X := PairBool.x1) (Y := PairBool.x2) PUnit.unit ≫
            eqToHom (Pi1Obj.ext (sec8_rootObj_eq c .x2))) := fun c ↦ by
        refine IsIso.eq_inv_of_hom_inv_id ?_
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Category.assoc ((sec8GraphOfGroupoids.pi1Vtx _ c).map _), ← Functor.map_comp]
        exact hid_f c .x1
      cases b <;> cases x <;> cases y
      · rw [hid_f false .x1, F.map_id]; simp
      · change F.map sec8Av = 𝟙 _ ≫ sec8Av ≫ 𝟙 _; rw [hF_av, Category.id_comp, Category.comp_id]
      · rw [hinv_f false]; change F.map (inv sec8Av) = 𝟙 _ ≫ inv sec8Av ≫ 𝟙 _
        rw [F.map_inv, ← Groupoid.inv_eq_inv, hF_av, Category.id_comp, Category.comp_id]
        exact Groupoid.inv_eq_inv _
      · rw [hid_f false .x2, F.map_id]; simp
      · rw [hid_f true .x1, F.map_id]; simp
      · change F.map sec8Aw = 𝟙 _ ≫ sec8Aw ≫ 𝟙 _; rw [hF_aw, Category.id_comp, Category.comp_id]
      · rw [hinv_f true]; change F.map (inv sec8Aw) = 𝟙 _ ≫ inv sec8Aw ≫ 𝟙 _
        rw [F.map_inv, ← Groupoid.inv_eq_inv, hF_aw, Category.id_comp, Category.comp_id]
        exact Groupoid.inv_eq_inv _
      · rw [hid_f true .x2, F.map_id]; simp
    · rw [sec8GraphOfGroupoids.pi1Edge_r1 sec8GraphOfGroupoids_isRooted (Set.mem_univ e) z]
      change eqToHom _ ≫ intPairGpdToSec8.map (sec8WeightFunctor.map (eqToHom _)) ≫ eqToHom _ = _
      rw [eqToHom_map, eqToHom_map]; simp
  right_inv := by
    have hinv_aw : sec8WeightFunctor.map (Groupoid.inv sec8Aw) = (0 : ℤ) := by
      rw [Groupoid.inv_eq_inv, Functor.map_inv, ← Groupoid.inv_eq_inv, sec8WeightFunctor_map_aw]
      rfl
    refine Functor.hext (fun a ↦ by cases a <;> rfl) fun a b k ↦ heq_of_eq ?_
    cases a <;> cases b <;> dsimp only [Functor.comp_map, Functor.id_map, intPairGpdToSec8]
    · exact sec8WeightFunctor_map_zpow k
    · rw [Functor.map_comp, sec8WeightFunctor_map_zpow, sec8WeightFunctor_map_aw]
      exact Int.add_zero k
    · rw [Functor.map_comp, hinv_aw, sec8WeightFunctor_map_zpow]; exact Int.zero_add k
    · rw [Functor.map_comp, Functor.map_comp, hinv_aw, sec8WeightFunctor_map_zpow,
        sec8WeightFunctor_map_aw]; exact (Int.zero_add _).trans (Int.add_zero _)

/-- The two vertex generators `a_v` and `a_w` are distinct in the Section 7 fundamental groupoid. -/
theorem sec8Av_ne_sec8Aw : sec8Av ≠ sec8Aw := fun h ↦ by
  have h1 := congrArg sec8WeightFunctor.map h
  rw [sec8WeightFunctor_map_av, sec8WeightFunctor_map_aw] at h1
  exact Int.one_ne_zero h1

/-- Integer powers `(a_v ≫ a_w⁻¹)^k` (`k : ℤ`) are pairwise distinct (so `a_v ≫ a_w⁻¹` has
infinite order in `Aut(u_1)`). -/
theorem sec8Loop_zpow_injective : Function.Injective (gpdZpow sec8Loop) := fun m n h ↦ by
  have h1 := congrArg sec8WeightFunctor.map h
  rwa [sec8WeightFunctor_map_zpow m, sec8WeightFunctor_map_zpow n] at h1

/-- Alternating words `(a_v ≫ a_w⁻¹)^n ≫ a_v` (`n : ℕ`) of arbitrary length from `u_1` to `u_2`
are pairwise distinct. -/
theorem sec8AltWord_injective :
    Function.Injective (fun n : ℕ ↦ gpdZpow sec8Loop n ≫ sec8Av) := fun _ _ h ↦
  Int.ofNat.inj (sec8Loop_zpow_injective ((cancel_mono sec8Av).mp h))

/-! ## 3. Section 7 Bass-Serre Forest, Partial Sections, Stabilizers, and Tree of Representatives -/

/-- The Bass-Serre forest of the Section 7 graph of groupoids. -/
noncomputable abbrev sec8BSForest : TauCeti.SerreGraph.{0, 0} :=
  bassSerreForest sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted sec8Orient_isOrientation

/-- The left action of the Section 7 fundamental groupoid on `sec8BSForest`. -/
noncomputable abbrev sec8BSAction :
    GroupoidGraphAction (Pi1Obj sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted) sec8BSForest :=
  bsAction sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted sec8Orient_isOrientation

/-- `sec8BSForest` is bipartite: every dart connects a `false`-vertex (`v`-coset) and a
`true`-vertex (`w`-coset). -/
theorem sec8BSForest_bipartite (f : sec8BSForest.E) :
    (sec8BSForest.src f).1 ≠ (sec8BSForest.tgt f).1 := by
  rw [bsSrc_fst, bsTgt_fst]; cases f.1 <;> decide

/-- Vertex partial section `\sigma_b(u_i) = u_i \mathcal{G}_b[b]`. -/
noncomputable abbrev sec8SigmaV (b : Bool) :
    PartialSection sec8BSAction.vertexAction.momentum where
  dom := Set.univ
  toFun u := ⟨b, BSVertexCoset.mk u.1.obj (eqToHom (Pi1Obj.ext (sec8_rootObj_eq b u.1.obj)))⟩
  proj_apply _ := (bsAction_momentum _ _ _ _).trans (BSVertexCoset.range_mk _ _)

/-- First vertex partial section `\sigma_1(u_i) = u_i \mathcal{G}_v[v]`. -/
noncomputable abbrev sec8Sigma1 : PartialSection sec8BSAction.vertexAction.momentum :=
  sec8SigmaV false

/-- Second vertex partial section `\sigma_2(u_i) = u_i \mathcal{G}_w[w]`. -/
noncomputable abbrev sec8Sigma2 : PartialSection sec8BSAction.vertexAction.momentum :=
  sec8SigmaV true

/-- Base `v`-vertex `\sigma_1(u_1) = u_1 \mathcal{G}_v[v]` of `sec8BSForest`. -/
noncomputable abbrev sec8RedBase : sec8BSForest.V := sec8Sigma1.toFun ⟨sec8U1, trivial⟩

/-- Base `w`-vertex `\sigma_2(u_1) = u_1 \mathcal{G}_w[w]` of `sec8BSForest`. -/
noncomputable abbrev sec8BlueBase : sec8BSForest.V := sec8Sigma2.toFun ⟨sec8U1, trivial⟩

/-- The `bsAction` vertex orbits of `sec8RedBase` and `sec8BlueBase` are disjoint and cover all
vertices of `sec8BSForest` (exactly two vertex orbits). -/
theorem sec8BSAction_two_orbits :
    Disjoint (sec8BSAction.vertexAction.orbit sec8RedBase)
      (sec8BSAction.vertexAction.orbit sec8BlueBase) ∧
    sec8BSAction.vertexAction.orbit sec8RedBase ∪
      sec8BSAction.vertexAction.orbit sec8BlueBase = Set.univ := by
  constructor
  · rw [Set.disjoint_left]
    rintro w ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
    have h1 : w.1 = false := by rw [← hg₁, bsAction_smul_fst]
    have h2 : w.1 = true := by rw [← hg₂, bsAction_smul_fst]
    exact Bool.false_ne_true (h1.symm.trans h2)
  · ext w; simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨v, c⟩ := w; obtain ⟨u, y, p, rfl⟩ := BSVertexCoset.exists_rep c
    have horb : ∀ (b : Bool) (u : PairBool)
        {y : Pi1Obj sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted}
        (p : (sec8GraphOfGroupoids.pi1Vtx sec8GraphOfGroupoids_isRooted b).obj u ⟶ y),
        (⟨b, BSVertexCoset.mk u p⟩ : sec8BSForest.V) ∈
          sec8BSAction.vertexAction.orbit ((sec8SigmaV b).toFun ⟨sec8U1, trivial⟩) :=
      fun b u {y} p ↦ by
      have hm1 : sec8BSAction.vertexAction.momentum ((sec8SigmaV b).toFun ⟨sec8U1, trivial⟩) =
          sec8U1 := (sec8SigmaV b).proj_apply ⟨sec8U1, trivial⟩
      have hm2 : sec8BSAction.vertexAction.momentum ⟨b, BSVertexCoset.mk u p⟩ = y :=
        (bsAction_momentum _ _ _ _).trans (BSVertexCoset.range_mk _ _)
      let q : sec8U1 ⟶ y := eqToHom (Pi1Obj.ext (sec8_rootObj_eq b .x1)).symm ≫
        (sec8GraphOfGroupoids.pi1Vtx sec8GraphOfGroupoids_isRooted b).map
          (PUnit.unit : PairBool.x1 ⟶ u) ≫ p
      refine ⟨eqToHom hm1 ≫ q ≫ eqToHom hm2.symm, ?_⟩
      refine (sec8BSAction.vertexAction.smul_congr (g' := q) hm1 hm2
        (by simp) rfl rfl hm1).trans ?_
      refine (bsAction_smul_mk _ _ _ q b PairBool.x1 _ hm1).trans ?_
      refine Sigma.ext rfl (heq_of_eq (BSVertexCoset.mk_eq_iff.mpr ⟨rfl, PUnit.unit, ?_⟩))
      simp [q]
    cases v <;> [exact Or.inl (horb false u p); exact Or.inr (horb true u p)]

/-- Every vertex of `sec8BSForest` has star in bijection with `Bool`. -/
noncomputable def sec8BSForest_star_equiv_bool (w : sec8BSForest.V) :
    star sec8BSForest w ≃ Bool := by
  let v := w.1; let hrep := BSVertexCoset.exists_rep w.2
  let u := hrep.choose; let y := hrep.choose_spec.choose
  let p := hrep.choose_spec.choose_spec.choose
  have hp : w = ⟨v, BSVertexCoset.mk u p⟩ :=
    Sigma.ext rfl (heq_of_eq hrep.choose_spec.choose_spec.choose_spec)
  let eEq : star sec8BSForest w ≃ star sec8BSForest ⟨v, BSVertexCoset.mk u p⟩ :=
    Equiv.cast (congrArg (fun a : sec8BSForest.V ↦ (star sec8BSForest a : Type)) hp)
  let w0 : sec8BSForest.V := ⟨v, BSVertexCoset.mk u (𝟙 _)⟩
  have hwp : (⟨v, BSVertexCoset.mk u p⟩ : sec8BSForest.V) =
      sec8BSAction.vertexAction.smul p w0
        ((bsAction_momentum _ _ _ _).trans (BSVertexCoset.range_mk _ _)) :=
    bsVertex_eq_smul_id _ _ _ v u p
  let eShift : star sec8BSForest w0 ≃ star sec8BSForest ⟨v, BSVertexCoset.mk u p⟩ :=
    { toFun := fun f ↦ ⟨sec8BSAction.smulE p f.1
        ((sec8BSAction.momentum_src_eq_tgt f.1).trans
          ((congrArg sec8BSAction.vertexAction.momentum f.2).trans
            ((bsAction_momentum _ _ _ _).trans (BSVertexCoset.range_mk _ _)))), by
          change sec8BSForest.tgt _ = _; rw [sec8BSAction.tgt_smulE, hwp]
          exact sec8BSAction.vertexAction.smul_congr rfl rfl (by simp) f.2 _ _⟩
      invFun := fun f ↦ ⟨sec8BSAction.smulE (Groupoid.inv p) f.1
        ((sec8BSAction.momentum_src_eq_tgt f.1).trans
          ((congrArg sec8BSAction.vertexAction.momentum f.2).trans
            ((bsAction_momentum _ _ _ _).trans (BSVertexCoset.range_mk _ _)))), by
          change sec8BSForest.tgt _ = _; rw [sec8BSAction.tgt_smulE]
          let hm : sec8BSAction.vertexAction.momentum (sec8BSForest.tgt f.1) = y :=
            (congrArg sec8BSAction.vertexAction.momentum f.2).trans
              ((bsAction_momentum _ _ _ _).trans (BSVertexCoset.range_mk _ _))
          have h1 := congrArg (fun z ↦ sec8BSAction.vertexAction.smul (Groupoid.inv p) z.1 z.2)
            (Subtype.ext (f.2.trans hwp) :
              (⟨sec8BSForest.tgt f.1, hm⟩ : {a // sec8BSAction.vertexAction.momentum a = y}) =
              ⟨sec8BSAction.vertexAction.smul p w0
                ((bsAction_momentum _ _ _ _).trans (BSVertexCoset.range_mk _ _)),
                sec8BSAction.vertexAction.momentum_smul p w0 _⟩)
          exact h1.trans (sec8BSAction.vertexAction.groupoidInv_smul_smul p w0 _)⟩
      left_inv := fun f ↦ Subtype.ext (sec8BSAction.groupoidInv_smulE_smulE p f.1 _)
      right_inv := fun f ↦ Subtype.ext (sec8BSAction.smulE_groupoidInv_smulE p f.1 _) }
  have he_mem : (!v) ∈ star sec8Graph v := Bool.not_not v
  let eqStar := bsStarEquiv sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted
    sec8Orient_isOrientation v u
  let eBool : Bool ≃ star sec8BSForest w0 :=
    Equiv.ofBijective
      (fun b ↦ ⟨bsStarDart sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted
          sec8Orient_isOrientation v u (!v) he_mem (if b then .z2 else .z1) PUnit.unit,
        bsStarDart_mem_star _ _ _ v u (!v) he_mem _ _⟩)
      ⟨fun b₁ b₂ h ↦ by
        obtain ⟨k, _⟩ := (bsStarDart_eq_iff _ _ _ v u (!v) he_mem _ _ _ _).mp
          (congrArg Subtype.val h)
        cases b₁ <;> cases b₂ <;> first | rfl | (cases k.down),
       fun f ↦ by
        rcases hq : eqStar.symm f with ⟨⟨e, he⟩, q⟩
        have hf : eqStar ⟨⟨e, he⟩, q⟩ = f := hq ▸ eqStar.apply_symm_apply f
        obtain ⟨⟨z, g⟩, rfl⟩ := _root_.Quotient.exists_rep q
        have heq : e = !v := by have h1 : (!e) = v := he; rw [← h1, Bool.not_not]
        subst heq
        let b : Bool := match z with | .z1 => false | .z2 => true
        refine ⟨b, Subtype.ext ?_⟩
        rw [← hf, bsStarEquiv_apply_mk]; cases z <;> cases g <;> rfl⟩
  exact (eEq.trans eShift.symm).trans eBool.symm

/-- `sec8BSForest` is `2`-regular: every vertex has valence `2`. -/
theorem sec8BSForest_isRegular_two : IsRegular sec8BSForest 2 := fun w ↦ by
  rw [valence_def, Cardinal.mk_congr (sec8BSForest_star_equiv_bool w), Cardinal.mk_bool]
  exact Nat.cast_ofNat

/-- Edge partial section `\sigma_e(u_i) = u_i \mathcal{H}_e[e]` on the positive dart `e = false`. -/
noncomputable abbrev sec8SigmaE : PartialSection sec8BSAction.momentumE where
  dom := Set.univ
  toFun u :=
    ⟨false, BSEdgeCoset.mk (pairBoolToDiscreteObj u.1.obj)
      (eqToHom ((absEdgeObj_of_mem _ _ (Set.mem_singleton false) _).trans
        (Pi1Obj.ext ((sec8_rootObj_eq true _).trans (discreteToPair_pairBoolToDiscrete u.1.obj)))))⟩
  proj_apply _ :=
    (GroupoidGraphAction.momentumE_def sec8BSAction _).trans
      ((bsAction_momentum _ _ _ _).trans ((bsSrc_range _ _ _ _).trans (BSEdgeCoset.range_mk _ _)))

/-- Reversed edge partial section `\sigma_{\bar{e}}(u_i) = \bar{\sigma_e(u_i)}`. -/
noncomputable abbrev sec8SigmaERev : PartialSection sec8BSAction.momentumE where
  dom := Set.univ
  toFun u := sec8BSForest.rev (sec8SigmaE.toFun u)
  proj_apply u := (sec8BSAction.momentumE_rev _).trans (sec8SigmaE.proj_apply u)

private lemma pairBool_unit_eq_eqToHom {x y : PairBool} (h : x = y) :
    (PUnit.unit : x ⟶ y) = eqToHom h := by subst h; rfl

/-- Incidence of `\sigma_e`: the origin of `\sigma_e(u)` is `\sigma_1(u)`. -/
theorem sec8SigmaE_src (u : Pi1Obj sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted) :
    sec8BSForest.src (sec8SigmaE.toFun ⟨u, trivial⟩) = sec8Sigma1.toFun ⟨u, trivial⟩ := by
  dsimp only [sec8SigmaE, sec8Sigma1, sec8SigmaV]
  rw [bsSrc_mk_of_mem _ _ _ (Set.mem_singleton false),
    sec8GraphOfGroupoids.pi1Edge_r1 sec8GraphOfGroupoids_isRooted (Set.mem_univ false)]
  refine Sigma.ext rfl (heq_of_eq (BSVertexCoset.mk_eq_iff.mpr ⟨rfl, PUnit.unit, ?_⟩))
  have h1 : (sec8GraphOfGroupoids.αSrc false).obj (pairBoolToDiscreteObj u.obj) = u.obj :=
    (sec8_αSrc_obj false _).trans (discreteToPair_pairBoolToDiscrete u.obj)
  rw [pairBool_unit_eq_eqToHom h1, eqToHom_map]; simp

/-- Incidence of `\sigma_e`: the terminus of `\sigma_e(u)` is `\sigma_2(u)`. -/
theorem sec8SigmaE_tgt (u : Pi1Obj sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted) :
    sec8BSForest.tgt (sec8SigmaE.toFun ⟨u, trivial⟩) = sec8Sigma2.toFun ⟨u, trivial⟩ := by
  dsimp only [sec8SigmaE, sec8Sigma2, sec8SigmaV]
  rw [bsTgt_mk_of_mem _ _ _ (Set.mem_singleton false)]
  refine Sigma.ext rfl (heq_of_eq (BSVertexCoset.mk_eq_iff.mpr ⟨rfl, PUnit.unit, ?_⟩))
  have h1 : (sec8GraphOfGroupoids.α false).obj (pairBoolToDiscreteObj u.obj) = u.obj :=
    discreteToPair_pairBoolToDiscrete u.obj
  rw [pairBool_unit_eq_eqToHom h1, eqToHom_map]
  simp only [eqToHom_trans]; exact eqToHom_trans _ _

private lemma sec8SigmaV_stabilizer (b : Bool) :
    sec8BSAction.vertexAction.sectionStabilizer (sec8SigmaV b) =
      pi1VtxSubgroupoid sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted b := by
  ext a b' g
  rw [GroupoidAction.mem_sectionStabilizer_arrows_iff, pi1VtxSubgroupoid_def,
    Subgroupoid.mem_im_iff]
  constructor
  · rintro ⟨_, _, hsmul⟩
    have hsmul' := (bsAction_smul_mk _ _ _ g b a.obj
      (eqToHom (Pi1Obj.ext (sec8_rootObj_eq b a.obj)))
      ((sec8SigmaV b).proj_apply ⟨a, trivial⟩)).symm.trans hsmul
    obtain ⟨_, h, hh⟩ := BSVertexCoset.mk_eq_iff.mp (eq_of_heq (Sigma.mk.inj hsmul').2)
    refine ⟨a.obj, b'.obj, h, Pi1Obj.ext (sec8_rootObj_eq b a.obj),
      Pi1Obj.ext (sec8_rootObj_eq b b'.obj), ?_⟩
    simpa [Category.assoc] using (eqToHom (Pi1Obj.ext (sec8_rootObj_eq b a.obj)).symm ≫= hh).symm
  · rintro ⟨x, y, h, hx, hy, rfl⟩
    have hx' : x = a.obj := by have h0 := congrArg Pi1Obj.obj hx; simpa using h0
    have hy' : y = b'.obj := by have h0 := congrArg Pi1Obj.obj hy; simpa using h0
    subst hx' hy'
    refine ⟨trivial, trivial, (bsAction_smul_mk sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted
      sec8Orient_isOrientation _ b a.obj _ _).trans ?_⟩
    exact Sigma.ext rfl (heq_of_eq (BSVertexCoset.mk_eq_iff.mpr ⟨rfl, h, by simp⟩))

/-- The stabilizer of `\sigma_1` equals the vertex subgroupoid `\mathcal{G}_v`. -/
theorem sec8Sigma1_stabilizer :
    sec8BSAction.vertexAction.sectionStabilizer sec8Sigma1 =
      pi1VtxSubgroupoid sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted false :=
  sec8SigmaV_stabilizer false

/-- The stabilizer of `\sigma_2` equals the vertex subgroupoid `\mathcal{G}_w`. -/
theorem sec8Sigma2_stabilizer :
    sec8BSAction.vertexAction.sectionStabilizer sec8Sigma2 =
      pi1VtxSubgroupoid sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted true :=
  sec8SigmaV_stabilizer true

/-- The stabilizer of `\sigma_e` equals the edge subgroupoid `\mathcal{H}_e` (discrete). -/
theorem sec8SigmaE_stabilizer :
    sec8BSAction.edgeSectionStabilizer sec8SigmaE =
      pi1AbsEdgeSubgroupoid sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted
        sec8Orient false := by
  ext a b g
  rw [GroupoidGraphAction.mem_edgeSectionStabilizer_arrows_iff, pi1AbsEdgeSubgroupoid_def,
    absEdge_of_mem (Set.mem_singleton false), pi1EdgeSubgroupoid_def, Subgroupoid.mem_im_iff]
  constructor
  · rintro ⟨_, _, hsmul⟩
    have hsmul' := (bsAction_smulE_mk _ _ _ g false (pairBoolToDiscreteObj a.obj) _
      (sec8SigmaE.proj_apply ⟨a, trivial⟩)).symm.trans hsmul
    obtain ⟨_, ⟨hdz⟩, hh⟩ := BSEdgeCoset.mk_eq_iff.mp (eq_of_heq (Sigma.mk.inj hsmul').2)
    have hab : a = b := Pi1Obj.ext <| by
      rw [← discreteToPair_pairBoolToDiscrete a.obj, ← discreteToPair_pairBoolToDiscrete b.obj, hdz]
    subst hab
    have h1 : (⟨hdz⟩ : pairBoolToDiscreteObj a.obj ⟶ pairBoolToDiscreteObj a.obj) =
        𝟙 (pairBoolToDiscreteObj a.obj) := rfl
    rw [h1, absEdgeMap_id, Category.id_comp, eqToHom_refl, Category.comp_id] at hh
    have heq_obj : absEdgeObj sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted sec8Orient false
        (pairBoolToDiscreteObj a.obj) = a :=
      (absEdgeObj_of_mem _ _ (Set.mem_singleton false) _).trans
        (Pi1Obj.ext ((sec8_rootObj_eq true _).trans (discreteToPair_pairBoolToDiscrete a.obj)))
    have hg : g = 𝟙 a := by simpa [Category.assoc] using (eqToHom heq_obj.symm ≫= hh).symm
    subst hg
    refine ⟨pairBoolToDiscreteObj a.obj, pairBoolToDiscreteObj a.obj, ⟨rfl⟩,
      Pi1Obj.ext ((sec8_rootObj_eq true _).trans (discreteToPair_pairBoolToDiscrete a.obj)),
      Pi1Obj.ext ((sec8_rootObj_eq true _).trans (discreteToPair_pairBoolToDiscrete a.obj)), ?_⟩
    have hmap : (sec8GraphOfGroupoids.α false ⋙
        sec8GraphOfGroupoids.pi1Vtx sec8GraphOfGroupoids_isRooted (sec8Graph.tgt false)).map
          (⟨rfl⟩ : pairBoolToDiscreteObj a.obj ⟶ pairBoolToDiscreteObj a.obj) = 𝟙 _ :=
      (sec8GraphOfGroupoids.α false ⋙
        sec8GraphOfGroupoids.pi1Vtx sec8GraphOfGroupoids_isRooted (sec8Graph.tgt false)).map_id _
    rw [hmap]; simp
  · rintro ⟨z₁, z₂, ⟨hdz⟩, hz₁, hz₂, rfl⟩
    subst hdz
    have ha : a = b := hz₁.symm.trans hz₂; subst ha
    refine ⟨trivial, trivial, (bsAction_smulE_mk sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted
      sec8Orient_isOrientation _ false (pairBoolToDiscreteObj a.obj) _ _).trans ?_⟩
    refine Sigma.ext rfl (heq_of_eq (BSEdgeCoset.mk_eq_iff.mpr ⟨rfl, 𝟙 _, ?_⟩))
    rw [absEdgeMap_id, Category.id_comp]
    have hmap : (sec8GraphOfGroupoids.α false ⋙
        sec8GraphOfGroupoids.pi1Vtx sec8GraphOfGroupoids_isRooted (sec8Graph.tgt false)).map
          (⟨rfl⟩ : z₁ ⟶ z₁) = 𝟙 _ :=
      (sec8GraphOfGroupoids.α false ⋙
        sec8GraphOfGroupoids.pi1Vtx sec8GraphOfGroupoids_isRooted (sec8Graph.tgt false)).map_id z₁
    rw [hmap]; simp

/-- The vertex saturations of `\sigma_1` and `\sigma_2` are disjoint and partition `sec8BSForest.V`.
-/
theorem sec8Sigma1_sigma2_saturation_partition :
    Disjoint (sec8BSAction.vertexAction.saturation sec8Sigma1.range)
      (sec8BSAction.vertexAction.saturation sec8Sigma2.range) ∧
    sec8BSAction.vertexAction.saturation sec8Sigma1.range ∪
      sec8BSAction.vertexAction.saturation sec8Sigma2.range = Set.univ := by
  constructor
  · rw [Set.disjoint_left]
    rintro w ⟨_, ⟨_, rfl⟩, g₁, hg₁⟩ ⟨_, ⟨_, rfl⟩, g₂, hg₂⟩
    have h1 : w.1 = false := by rw [← hg₁, bsAction_smul_fst]
    have h2 : w.1 = true := by rw [← hg₂, bsAction_smul_fst]
    exact Bool.false_ne_true (h1.symm.trans h2)
  · apply Set.eq_univ_of_subset _ sec8BSAction_two_orbits.2
    rintro w (⟨g, hg⟩ | ⟨g, hg⟩)
    · exact Or.inl ⟨sec8RedBase, ⟨⟨sec8U1, trivial⟩, rfl⟩, g, hg⟩
    · exact Or.inr ⟨sec8BlueBase, ⟨⟨sec8U1, trivial⟩, rfl⟩, g, hg⟩

/-- The edge saturations of `\sigma_e` and `\sigma_{\bar{e}}` are disjoint and partition
`sec8BSForest.E`. -/
theorem sec8SigmaE_saturation_partition :
    Disjoint (sec8BSAction.edgeSaturation sec8SigmaE.range)
      (sec8BSAction.edgeSaturation sec8SigmaERev.range) ∧
    sec8BSAction.edgeSaturation sec8SigmaE.range ∪
      sec8BSAction.edgeSaturation sec8SigmaERev.range = Set.univ := by
  constructor
  · rw [Set.disjoint_left]
    rintro f ⟨_, ⟨_, rfl⟩, g₁, hg₁⟩ ⟨_, ⟨_, rfl⟩, g₂, hg₂⟩
    have h1 : f.1 = false := by rw [← hg₁, bsAction_smulE_fst]
    have h2 : f.1 = true := (congrArg Sigma.fst hg₂).symm.trans
      ((bsAction_smulE_fst _ _ _ _ _ _).trans (bsRev_fst _ _ _ _))
    exact Bool.false_ne_true (h1.symm.trans h2)
  · ext f; simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨e, c⟩ := f; obtain ⟨z, y, p, rfl⟩ := BSEdgeCoset.exists_rep c
    have hpair : pairBoolToDiscreteObj (discreteToPairFunctor.obj z) = z := by cases z <;> rfl
    let f0 : sec8BSForest.E := ⟨e, BSEdgeCoset.mk z p⟩
    have hmf : sec8BSAction.momentumE f0 = y :=
      (GroupoidGraphAction.momentumE_def sec8BSAction f0).trans
        ((bsAction_momentum _ _ _ _).trans
          ((bsSrc_range _ _ _ f0).trans (BSEdgeCoset.range_mk _ _)))
    let u0 : Pi1Obj sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted :=
      ⟨discreteToPairFunctor.obj z⟩
    have hconj : ∀ {a b c d : Pi1Obj sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted}
        (h1 : a = b) (h2 : c = d) (f : b ⟶ d),
        eqToHom h1.symm ≫ (eqToHom h1 ≫ f ≫ eqToHom h2.symm) ≫ eqToHom h2 = f := by
      rintro _ _ _ _ rfl rfl f; simp
    have habs : ∀ {e' : Bool} {z₁ z₂ : DiscreteBool} (hz : z₁ = z₂),
        absEdgeMap sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted sec8Orient e'
          (⟨hz⟩ : z₁ ⟶ z₂) = eqToHom (congrArg _ hz) := by
      rintro e' z₁ _ rfl; exact absEdgeMap_id _ _ _ _ _
    cases e with
    | false =>
      left
      have hm1 : sec8BSAction.momentumE (sec8SigmaE.toFun ⟨u0, trivial⟩) = u0 :=
        sec8SigmaE.proj_apply _
      have heq_obj : absEdgeObj sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted sec8Orient
          false z = u0 :=
        (absEdgeObj_of_mem _ _ (Set.mem_singleton false) _).trans
          (Pi1Obj.ext (sec8_rootObj_eq true _))
      let q : u0 ⟶ y := eqToHom heq_obj.symm ≫ p
      refine ⟨sec8SigmaE.toFun ⟨u0, trivial⟩, ⟨_, rfl⟩, eqToHom hm1 ≫ q ≫ eqToHom hmf.symm, ?_⟩
      refine (sec8BSAction.smulE_congr (g' := q) hm1 hmf (hconj hm1 hmf q) rfl rfl hm1).trans ?_
      refine (bsAction_smulE_mk _ _ _ q false _ _ hm1).trans ?_
      refine Sigma.ext rfl (heq_of_eq (BSEdgeCoset.mk_eq_iff.mpr ⟨rfl, ⟨hpair⟩, ?_⟩))
      rw [habs hpair]; simp [q]
    | true =>
      right
      let z' := sec8GraphOfGroupoids.edgeRevObj false (pairBoolToDiscreteObj u0.obj)
      have hz_rev : z' = z := by
        dsimp only [z', u0]; rw [hpair, GraphOfGroupoids.edgeRevObj_def]; simp [Equiv.cast_refl]
      let p0 : absEdgeObj sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted sec8Orient false
          (pairBoolToDiscreteObj u0.obj) ⟶ u0 :=
        eqToHom ((absEdgeObj_of_mem _ _ (Set.mem_singleton false) _).trans
          (Pi1Obj.ext ((sec8_rootObj_eq true _).trans (discreteToPair_pairBoolToDiscrete u0.obj))))
      let eRev : sec8BSForest.E :=
        ⟨true, BSEdgeCoset.mk z'
          (eqToHom (absEdgeObj_rev sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted
            sec8Orient_isOrientation false (pairBoolToDiscreteObj u0.obj)) ≫ p0)⟩
      have hrev : sec8SigmaERev.toFun ⟨u0, trivial⟩ = eRev :=
        bsRev_mk sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted sec8Orient_isOrientation
          false _ p0
      have hm1 : sec8BSAction.momentumE eRev = u0 := by
        rw [← hrev]; exact sec8SigmaERev.proj_apply _
      have heq_obj : absEdgeObj sec8GraphOfGroupoids sec8GraphOfGroupoids_isRooted sec8Orient
          true z = u0 :=
        (absEdgeObj_of_not_mem _ _ (by simp [sec8Orient]) _).trans
          (Pi1Obj.ext ((sec8_rootObj_eq true _).trans (sec8_αSrc_obj true z)))
      let q : u0 ⟶ y := eqToHom heq_obj.symm ≫ p
      refine ⟨eRev, ⟨⟨u0, trivial⟩, hrev⟩, eqToHom hm1 ≫ q ≫ eqToHom hmf.symm, ?_⟩
      refine (sec8BSAction.smulE_congr (g' := q) hm1 hmf (hconj hm1 hmf q) rfl rfl hm1).trans ?_
      refine (bsAction_smulE_mk _ _ _ q true z' _ hm1).trans ?_
      refine Sigma.ext rfl (heq_of_eq (BSEdgeCoset.mk_eq_iff.mpr ⟨rfl, ⟨hz_rev⟩, ?_⟩))
      rw [habs hz_rev]; simp [q, p0]

/-- Concrete tree of representatives built from `\sigma_1`, `\sigma_2`, `\sigma_e` on `sec8Graph`.
-/
noncomputable def sec8ConcreteTree : ConcreteTreeOfReps sec8BSAction where
  T := sec8Graph; hT := sec8Graph_isTree; root := false
  orient := sec8Orient; hO := sec8Orient_isOrientation
  vSec | false => sec8Sigma1 | true => sec8Sigma2
  vSec_root_dom := rfl
  eSec | false => sec8SigmaE | true => sec8SigmaERev
  eSec_dom e := by cases e <;> exact (Set.univ_inter Set.univ).symm
  eSec_rev e _ _ := by cases e with | false => rfl | true => exact sec8BSForest.rev_rev _
  eSec_src | false, x, _ => sec8SigmaE_src x.1
           | true, x, _ => (sec8BSForest.src_rev _).trans (sec8SigmaE_tgt x.1)
  eSec_tgt | false, x, _ => sec8SigmaE_tgt x.1
           | true, x, _ => (sec8BSForest.tgt_rev _).trans (sec8SigmaE_src x.1)
  dom_sub_of_mem_orient {e} he := by
    cases e with | false => exact fun _ _ ↦ trivial | true => exact absurd he (by simp [sec8Orient])
  orient_of_mem_darts_from_root {w} {p} hp d hd := by
    cases p with
    | nil => rw [SerreGraph.Path.darts_nil] at hd; cases hd
    | @cons _ _ q f =>
      cases q with
      | nil =>
        rw [SerreGraph.Path.darts_cons, SerreGraph.Path.darts_nil, List.nil_append,
          List.mem_singleton] at hd; subst hd
        have hsrc : sec8Graph.src f.1 = false := f.2.1
        cases hf1 : f.1 with
        | false => exact Set.mem_singleton false
        | true => rw [hf1] at hsrc; cases hsrc
      | @cons _ _ r g =>
        exact absurd (g.2.2.trans f.2.1.symm).symm
          ((SerreGraph.Path.isReduced_cons_cons sec8Graph r g f).mp hp).2
  pairwise_disjoint_vSat a b hne := by
    cases a <;> cases b <;> first | exact absurd rfl hne |
      exact sec8Sigma1_sigma2_saturation_partition.1 |
      exact sec8Sigma1_sigma2_saturation_partition.1.symm
  iUnion_vSat_eq_univ := by
    rw [← sec8Sigma1_sigma2_saturation_partition.2]
    ext w; simp only [Set.mem_iUnion, Set.mem_union, Bool.exists_bool]

/-! ## 4. Erratum 1: Wide Standing Assumption Obstruction on Disconnected Groupoids -/

/-- For any wide graph of groupoids whose fundamental groupoid is discrete, every fiber vertex set
of its Bass-Serre forest is in bijection with `Γ.V`. -/
theorem erratum_wide_discrete_same_fiber_card.{u, v, w, w', x, x'} {Γ : TauCeti.SerreGraph.{u, v}}
    (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ) (hW : 𝒢.IsWide)
    (T : Γ.SpanningTree) (r : Γ.V) {orient : Set Γ.E} (hO : Γ.IsOrientation orient)
    (hNe : ∀ a b : Pi1Obj 𝒢 (hW.isRootedAt T r), a ≠ b → IsEmpty (a ⟶ b))
    (hSub : ∀ a : Pi1Obj 𝒢 (hW.isRootedAt T r), Subsingleton (a ⟶ a))
    (y : Pi1Obj 𝒢 (hW.isRootedAt T r)) :
    Nonempty (((bsAction 𝒢 (hW.isRootedAt T r) hO).fiberGraph y).V ≃ Γ.V) := by
  let hR := hW.isRootedAt T r
  have hsurj : ∀ v : Γ.V, Function.Surjective (𝒢.rootObj hR v) := fun v z ↦ by
    let P := (𝒢.restrictSpanningTree T).toGraphOfPartialIsos
    have hfull : P.IsFull := (hW.restrictSpanningTree T).isFull_toGraphOfPartialIsos
    obtain ⟨p, -, -⟩ := T.isTree.existsUnique_isReduced r v
    have hdom : z ∈ (P.pathIso p).dom := by rw [hfull.pathIso_dom p]; trivial
    exact ⟨((P.pathIso p).toEquiv ⟨z, hdom⟩).1,
      ((P.rootRep_eq_iff hR).mpr (P.equivSetoid_of_path p hdom rfl)).trans (P.rootRep_root hR z)⟩
  refine ⟨Equiv.ofBijective (fun w ↦ w.1.1) ⟨?_, fun v ↦ ?_⟩⟩
  · rintro ⟨⟨v₁, c₁⟩, hc₁⟩ ⟨⟨v₂, c₂⟩, hc₂⟩ (hv : v₁ = v₂)
    subst hv
    obtain ⟨u₁, y₁, p₁, rfl⟩ := BSVertexCoset.exists_rep c₁
    obtain ⟨u₂, y₂, p₂, rfl⟩ := BSVertexCoset.exists_rep c₂
    have hy₁ : y₁ = y := (BSVertexCoset.range_mk u₁ p₁).symm.trans
      ((bsAction_momentum 𝒢 hR hO ⟨v₁, BSVertexCoset.mk u₁ p₁⟩).symm.trans hc₁)
    have hy₂ : y₂ = y := (BSVertexCoset.range_mk u₂ p₂).symm.trans
      ((bsAction_momentum 𝒢 hR hO ⟨v₁, BSVertexCoset.mk u₂ p₂⟩).symm.trans hc₂)
    subst y₁; subst y₂
    have ho₁ : (𝒢.pi1Vtx hR v₁).obj u₁ = y := by by_contra hne; exact (hNe _ _ hne).false p₁
    have ho₂ : (𝒢.pi1Vtx hR v₁).obj u₂ = y := by by_contra hne; exact (hNe _ _ hne).false p₂
    have hu : u₁ = u₂ := pi1Vtx_obj_injective 𝒢 hR v₁ (ho₁.trans ho₂.symm)
    subst hu
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq (BSVertexCoset.mk_eq_iff.mpr ⟨rfl, 𝟙 u₁, ?_⟩)))
    subst ho₁; have := hSub ((𝒢.pi1Vtx hR v₁).obj u₁); exact Subsingleton.elim _ _
  · obtain ⟨u, hu⟩ := hsurj v y.obj
    exact ⟨⟨⟨v, BSVertexCoset.mk u (eqToHom (Pi1Obj.ext hu))⟩,
      (bsAction_momentum _ _ _ _).trans (BSVertexCoset.range_mk _ _)⟩, rfl⟩

/-- Vertices of the two-fiber `DiscreteBool`-forest counterexample. -/
inductive Err1V : Type | lone | left | right deriving DecidableEq

/-- Two-fiber Serre forest whose `z1`-fiber is a point and whose `z2`-fiber is a segment. -/
abbrev err1Forest : TauCeti.SerreGraph.{0, 0} where
  V := Err1V; E := Bool; src | false => .left | true => .right
  rev b := !b; rev_rev b := Bool.not_not b; rev_ne b := by cases b <;> decide

/-- Trivial fiber-preserving `DiscreteBool`-action on `err1Forest`. -/
@[expose] def err1Action : GroupoidGraphAction DiscreteBool err1Forest where
  vertexAction :=
    { momentum | .lone => .z1 | .left => .z2 | .right => .z2
      momentum_surjective | .z1 => ⟨.lone, rfl⟩ | .z2 => ⟨.left, rfl⟩
      smul _ v _ := v, momentum_smul g _ hv := by cases g with | up h => exact hv.trans h
      comp_smul _ _ _ _ := rfl, id_smul _ := rfl }
  momentum_src_eq_tgt e := by cases e <;> rfl
  smulE _ e _ := e; src_smulE _ _ _ := rfl; comp_smulE _ _ _ _ := rfl
  id_smulE _ := rfl; rev_smulE _ _ _ := rfl

private lemma isTree_of_graphIso {G H : TauCeti.SerreGraph.{0, 0}} (iso : GraphIso G H)
    (hH : H.IsTree) : G.IsTree := by
  obtain ⟨v0⟩ := ((SerreGraph.connected_iff H).mp ((SerreGraph.isTree_iff H).mp hH).1).1
  rw [SerreGraph.isTree_iff]
  refine ⟨(SerreGraph.connected_iff _).mpr ⟨⟨iso.invHom.mapV v0⟩,
    (SerreGraph.preconnected_iff _).mpr fun a b ↦ ?_⟩,
    (SerreGraph.isAcyclic_iff _).mpr fun u p hp ↦ ?_⟩
  · obtain ⟨q⟩ := hH.nonempty_path (iso.toHom.mapV a) (iso.toHom.mapV b)
    exact ⟨(iso.invHom.toPrefunctor.mapPath q).cast
      (iso.toEquivV.symm_apply_apply a) (iso.toEquivV.symm_apply_apply b)⟩
  · have hred := (SerreGraph.Hom.isReduced_mapPath_iff G iso.toHom
      (fun _ _ _ h ↦ iso.toEquivE.injective h) p).mpr hp
    have hnil := hH.eq_nil_of_isReduced H _ hred
    cases p with | nil => rfl | cons _ _ => cases hnil

/-- `err1Action` is a genuine `DiscreteBool`-forest. -/
theorem err1Action_isGForest : err1Action.IsGForest := by
  refine ⟨fun _ e _ h ↦ err1Forest.rev_ne e h.symm, fun x ↦ ?_⟩
  cases x with
  | z1 =>
    let F1 := err1Action.fiberGraph .z1
    rw [SerreGraph.isTree_iff]
    refine ⟨(SerreGraph.connected_iff _).mpr ⟨⟨⟨.lone, rfl⟩⟩,
      (SerreGraph.preconnected_iff _).mpr fun a b ↦ ?_⟩,
      (SerreGraph.isAcyclic_iff _).mpr fun u p _ ↦ ?_⟩
    · rcases a with ⟨_ | _ | _, ha⟩ <;> rcases b with ⟨_ | _ | _, hb⟩ <;>
        simp [err1Action] at ha hb
      exact ⟨@Quiver.Path.nil F1.V F1.toQuiver _⟩
    · cases p with
      | nil => rfl
      | cons _ e => rcases e.1 with ⟨_ | _, he⟩ <;> simp [err1Action] at he
  | z2 =>
    let F2 := err1Action.fiberGraph .z2
    let hhom : F2.Hom sec8Graph :=
      { mapV := fun v ↦ match v.1 with | .left => false | .right => true | .lone => false
        mapE := fun e ↦ e.1, map_src := fun e ↦ by rcases e with ⟨_ | _, _⟩ <;> rfl
        map_rev := fun _ ↦ rfl }
    refine isTree_of_graphIso (GraphIso.ofBijective hhom ⟨?_, ?_⟩ ⟨?_, ?_⟩) sec8Graph_isTree
    · rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      cases a <;> cases b <;> dsimp [err1Action, hhom] at ha hb h <;>
        first | exact Subtype.ext rfl | exact absurd ha (by decide) |
          exact absurd hb (by decide) | exact absurd h (by decide)
    · rintro (_ | _) <;> [exact ⟨⟨.left, rfl⟩, rfl⟩; exact ⟨⟨.right, rfl⟩, rfl⟩]
    · intro a b h; exact Subtype.ext (show a.1 = b.1 from h)
    · rintro (_ | _) <;> [exact ⟨⟨false, rfl⟩, rfl⟩; exact ⟨⟨true, rfl⟩, rfl⟩]

/-- **Erratum 1 counterexample**: `err1Action` is a genuine `DiscreteBool`-forest that cannot be
realized as the Bass-Serre forest of ANY wide graph of groupoids. -/
theorem erratum_wide_disconnected_obstruction.{u, v, w, w', x, x'} :
    err1Action.IsGForest ∧
    ∀ {Γ : TauCeti.SerreGraph.{u, v}} (𝒢 : GraphOfGroupoids.{u, v, w, w', x, x'} Γ)
      (hW : 𝒢.IsWide) (T : Γ.SpanningTree) (r : Γ.V) {orient : Set Γ.E}
      (hO : Γ.IsOrientation orient)
      (ψ : GroupoidIso (Pi1Obj 𝒢 (hW.isRootedAt T r)) DiscreteBool)
      (φ : GraphIso (bassSerreForest 𝒢 (hW.isRootedAt T r) hO) err1Forest),
      (∀ w, err1Action.vertexAction.momentum (φ.toHom.mapV w) =
        ψ.toFunctor.obj ((bsAction 𝒢 (hW.isRootedAt T r) hO).vertexAction.momentum w)) →
      False := by
  refine ⟨err1Action_isGForest, fun {_} 𝒢 hW T r {_} hO ψ φ heq ↦ ?_⟩
  let hR := hW.isRootedAt T r
  have hNe : ∀ a b : Pi1Obj 𝒢 hR, a ≠ b → IsEmpty (a ⟶ b) := fun a b hne ↦ ⟨fun f ↦
    hne (ψ.toObjEquiv.injective (ψ.toFunctor.map f).down)⟩
  have hSub : ∀ a : Pi1Obj 𝒢 hR, Subsingleton (a ⟶ a) := fun a ↦ ⟨fun f g ↦ by
    have h1 : ψ.toFunctor.map f = ψ.toFunctor.map g := by
      cases ψ.toFunctor.map f; cases ψ.toFunctor.map g; rfl
    have h2 := congrArg ψ.invFunctor.map h1
    have hlf := Functor.congr_hom ψ.left_inv f; have hlg := Functor.congr_hom ψ.left_inv g
    simp only [Functor.comp_map, Functor.id_map] at hlf hlg
    exact (cancel_mono _).mp ((cancel_epi _).mp (by
      simpa only [Category.assoc] using hlf.symm.trans (h2.trans hlg)))⟩
  obtain ⟨e1⟩ := erratum_wide_discrete_same_fiber_card 𝒢 hW T r hO hNe hSub (ψ.invFunctor.obj .z1)
  obtain ⟨e2⟩ := erratum_wide_discrete_same_fiber_card 𝒢 hW T r hO hNe hSub (ψ.invFunctor.obj .z2)
  have hfib : ∀ z : DiscreteBool,
      ((bsAction 𝒢 hR hO).fiberGraph (ψ.invFunctor.obj z)).V ≃ (err1Action.fiberGraph z).V :=
    fun z ↦
    { toFun := fun w ↦ ⟨φ.toHom.mapV w.1, by
        rw [heq w.1, w.2]; exact congrFun (congrArg Functor.obj ψ.right_inv) z⟩
      invFun := fun u ↦ ⟨φ.invHom.mapV u.1, by
        have h1 := heq (φ.invHom.mapV u.1)
        have h2 : φ.toHom.mapV (φ.invHom.mapV u.1) = u.1 := φ.toEquivV.apply_symm_apply u.1
        rw [h2, u.2] at h1
        exact ψ.toObjEquiv.injective (by
          simpa using h1.symm.trans (congrFun (congrArg Functor.obj ψ.right_inv) z).symm)⟩
      left_inv := fun w ↦ Subtype.ext (φ.toEquivV.symm_apply_apply w.1)
      right_inv := fun u ↦ Subtype.ext (φ.toEquivV.apply_symm_apply u.1) }
  let e12 := ((hfib .z1).symm.trans (e1.trans e2.symm)).trans (hfib .z2)
  have hsub1 : Subsingleton (err1Action.fiberGraph .z1).V := ⟨fun a b ↦ by
    rcases a with ⟨_ | _ | _, ha⟩ <;> rcases b with ⟨_ | _ | _, hb⟩ <;>
      simp [err1Action] at ha hb; rfl⟩
  have hne2 : (⟨Err1V.left, rfl⟩ : (err1Action.fiberGraph .z2).V) ≠ ⟨Err1V.right, rfl⟩ :=
    fun h ↦ by cases h
  exact hne2 (e12.symm.injective (Subsingleton.elim _ _))

/-! ## 5. Erratum 2: Failure of Isotropy-Group Orbit Coverage of a Bass-Serre Fiber -/

/-- Wide graph of groupoids on `sec8Graph` with `𝒢_v = PairBool`, `𝒢_w = DiscreteBool`, and
`𝒢_e = DiscreteBool`. -/
@[expose] def err2GraphOfGroupoids : GraphOfGroupoids.{0, 0, 0, 0, 0, 0} sec8Graph where
  vertexGroupoid | false => PairBool | true => DiscreteBool
  instGroupoidVertexGroupoid | false => instGroupoidPairBool | true => instGroupoidDiscreteBool
  edgeGroupoid _ := DiscreteBool
  instGroupoidEdgeGroupoid _ := instGroupoidDiscreteBool
  α | false => 𝟭 DiscreteBool | true => discreteToPairFunctor
  α_totalMap_injective | false => fun _ _ h ↦ h | true => discreteToPairFunctor_totalMap_injective

/-- `err2GraphOfGroupoids` is wide. -/
theorem err2_isWide : err2GraphOfGroupoids.IsWide
  | false => Function.surjective_id | true => discreteToPairFunctor_obj_bijective.2
/-- `err2GraphOfGroupoids` is rooted at `(sec8Tree, false)`. -/
theorem err2_isRooted : err2GraphOfGroupoids.IsRootedAt sec8Tree false :=
  err2_isWide.isRootedAt sec8Tree false

@[simp] theorem err2_rootObj_false (x : PairBool) :
    err2GraphOfGroupoids.rootObj err2_isRooted false x = x :=
  err2GraphOfGroupoids.rootObj_root err2_isRooted x

@[simp] theorem err2_rootObj_true (z : DiscreteBool) :
    err2GraphOfGroupoids.rootObj err2_isRooted true z = discreteToPairFunctor.obj z := by
  have h := err2GraphOfGroupoids.rootObj_α_eq_αSrc err2_isRooted (e := false) (Set.mem_univ false) z
  have hsrc : (err2GraphOfGroupoids.αSrc false).obj z = discreteToPairFunctor.obj z :=
    (GraphOfGroupoids.αSrc_obj err2GraphOfGroupoids false z).trans (by cases z <;> rfl)
  change err2GraphOfGroupoids.rootObj err2_isRooted true z =
    err2GraphOfGroupoids.rootObj err2_isRooted false ((err2GraphOfGroupoids.αSrc false).obj z) at h
  rw [h, hsrc, err2_rootObj_false]

/-- First unit `u_1` of the Erratum 2 fundamental groupoid. -/
abbrev err2U1 : Pi1Obj err2GraphOfGroupoids err2_isRooted := ⟨.x1⟩

private noncomputable def err2ToPair : Pi1Obj err2GraphOfGroupoids err2_isRooted ⥤ PairBool :=
  Pi1.lift (fun a ↦ a.obj)
    (fun b ↦ match b with | false => 𝟭 PairBool | true => discreteToPairFunctor)
    (fun b x ↦ by cases b <;> [exact (err2_rootObj_false x).symm; exact (err2_rootObj_true x).symm])
    (fun _ _ ↦ PUnit.unit) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ {_ _} _ ↦ rfl)

private noncomputable def pairToErr2 : PairBool ⥤ Pi1Obj err2GraphOfGroupoids err2_isRooted where
  obj x := ⟨x⟩
  map {x y} _ :=
    eqToHom (Pi1Obj.ext (err2_rootObj_false x).symm) ≫
      (err2GraphOfGroupoids.pi1Vtx err2_isRooted false).map (X := x) (Y := y) PUnit.unit ≫
      eqToHom (Pi1Obj.ext (err2_rootObj_false y))
  map_id x := by
    have h1 : (err2GraphOfGroupoids.pi1Vtx err2_isRooted false).map (X := x) (Y := x) PUnit.unit =
        𝟙 _ := (err2GraphOfGroupoids.pi1Vtx err2_isRooted false).map_id x
    rw [h1]; simp
  map_comp {x y z} _ _ := by
    have hmc := ((err2GraphOfGroupoids.pi1Vtx err2_isRooted false).map_comp
      (X := x) (Y := y) (Z := z) PUnit.unit PUnit.unit).symm
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc ((err2GraphOfGroupoids.pi1Vtx err2_isRooted false).map
        (X := x) (Y := y) PUnit.unit), hmc]; rfl

/-- Every morphism in `Pi1Obj err2GraphOfGroupoids err2_isRooted` is uniquely determined by its
endpoints (so the fundamental groupoid has trivial isotropy). -/
theorem err2_hom_subsingleton (a b : Pi1Obj err2GraphOfGroupoids err2_isRooted) :
    Subsingleton (a ⟶ b) := by
  have hid : err2ToPair ⋙ pairToErr2 = 𝟭 _ := by
    refine Pi1.lift_unique (fun _ ↦ rfl) (fun v {x y} g ↦ ?_) (fun e z ↦ ?_)
    · cases v with
      | false =>
        cases g
        have hpair : ∀ (x' y' : err2GraphOfGroupoids.vertexGroupoid false)
            (hx : x' = x) (hy : y' = y),
            eqToHom (Pi1Obj.ext ((err2_rootObj_false x).trans hx.symm)) ≫
              (eqToHom (Pi1Obj.ext (err2_rootObj_false x').symm) ≫
                (err2GraphOfGroupoids.pi1Vtx err2_isRooted false).map
                  (X := x') (Y := y') PUnit.unit ≫
                eqToHom (Pi1Obj.ext (err2_rootObj_false y'))) ≫
              eqToHom (Pi1Obj.ext (hy.trans (err2_rootObj_false y).symm)) =
            (err2GraphOfGroupoids.pi1Vtx err2_isRooted false).map (X := x) (Y := y) PUnit.unit := by
          rintro _ _ rfl rfl; simp
        exact hpair _ _ (err2_rootObj_false x) (err2_rootObj_false y)
      | true =>
        cases g with
        | up hxy =>
          subst hxy
          have h1 : (err2GraphOfGroupoids.pi1Vtx err2_isRooted true).map (⟨rfl⟩ : x ⟶ x) = 𝟙 _ :=
            (err2GraphOfGroupoids.pi1Vtx err2_isRooted true).map_id x
          rw [h1, (err2ToPair ⋙ pairToErr2).map_id, (𝟭 _).map_id, Category.id_comp]
          exact (eqToHom_trans _ _).trans (eqToHom_refl _ rfl)
    · rw [err2GraphOfGroupoids.pi1Edge_r1 err2_isRooted (Set.mem_univ e) z]
      simp only [Functor.comp_map, Functor.id_map, eqToHom_map]
      exact (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans (eqToHom_trans _ _)
  refine ⟨fun f g ↦ ?_⟩
  have h2 := congrArg pairToErr2.map (rfl : err2ToPair.map f = err2ToPair.map g)
  have hlf := Functor.congr_hom hid f; have hlg := Functor.congr_hom hid g
  simp only [Functor.comp_map, Functor.id_map] at hlf hlg
  exact (cancel_mono _).mp ((cancel_epi _).mp (by
    simpa only [Category.assoc] using hlf.symm.trans (h2.trans hlg)))

/-- **Erratum 2 counterexample**: in the wide graph of groupoids `err2GraphOfGroupoids`, the
isotropy group at `u_1` is trivial, yet the fiber `u_1 X_{\mathcal{G}}` contains a vertex
`w_1 = ⟨true, BSVertexCoset.mk .z2 a_v⁻¹⟩` NOT in the isotropy-group orbit of the two
fundamental-subgraph vertices. -/
theorem erratum_isotropy_orbit_fails_in_bsFiber :
    (∀ g : err2U1 ⟶ err2U1, g = 𝟙 err2U1) ∧
    let M := bsAction err2GraphOfGroupoids err2_isRooted sec8Orient_isOrientation
    let v0 : (M.fiberGraph err2U1).V :=
      ⟨⟨false, BSVertexCoset.mk .x1 (eqToHom (Pi1Obj.ext (err2_rootObj_false .x1)))⟩,
        (bsAction_momentum _ _ _ _).trans (BSVertexCoset.range_mk _ _)⟩
    let w0 : (M.fiberGraph err2U1).V :=
      ⟨⟨true, BSVertexCoset.mk .z1 (eqToHom (Pi1Obj.ext (err2_rootObj_true .z1)))⟩,
        (bsAction_momentum _ _ _ _).trans (BSVertexCoset.range_mk _ _)⟩
    ∃ w1 : (M.fiberGraph err2U1).V,
      (∀ g : err2U1 ⟶ err2U1, (M.fiberGraphHom g).mapV v0 ≠ w1) ∧
      (∀ g : err2U1 ⟶ err2U1, (M.fiberGraphHom g).mapV w0 ≠ w1) := by
  have htriv : ∀ g : err2U1 ⟶ err2U1, g = 𝟙 err2U1 := fun g ↦
    (err2_hom_subsingleton err2U1 err2U1).elim g (𝟙 err2U1)
  refine ⟨htriv, ?_⟩
  let M := bsAction err2GraphOfGroupoids err2_isRooted sec8Orient_isOrientation
  let v0 : (M.fiberGraph err2U1).V :=
    ⟨⟨false, BSVertexCoset.mk .x1 (eqToHom (Pi1Obj.ext (err2_rootObj_false .x1)))⟩,
      (bsAction_momentum _ _ _ _).trans (BSVertexCoset.range_mk _ _)⟩
  have hobj2 : err2GraphOfGroupoids.rootObj err2_isRooted true .z2 =
      err2GraphOfGroupoids.rootObj err2_isRooted false .x2 :=
    (err2_rootObj_true .z2).trans (err2_rootObj_false .x2).symm
  let p_inv : (err2GraphOfGroupoids.pi1Vtx err2_isRooted true).obj .z2 ⟶ err2U1 :=
    eqToHom (Pi1Obj.ext hobj2) ≫
      (err2GraphOfGroupoids.pi1Vtx err2_isRooted false).map (PUnit.unit : PairBool.x2 ⟶ .x1) ≫
      eqToHom (Pi1Obj.ext (err2_rootObj_false .x1))
  let w1 : (M.fiberGraph err2U1).V :=
    ⟨⟨true, BSVertexCoset.mk (DiscreteBool.z2) p_inv⟩,
      (bsAction_momentum _ _ _ _).trans (BSVertexCoset.range_mk _ _)⟩
  refine ⟨w1, fun g hg ↦ ?_, fun g hg ↦ ?_⟩
  · have hfst := congrArg (fun a : (M.fiberGraph err2U1).V ↦ a.1.1) hg
    have h1 : ((M.fiberGraphHom g).mapV v0).1.1 = false := by
      rw [GroupoidGraphAction.fiberGraphHom_mapV_val, bsAction_smul_fst]
    exact Bool.false_ne_true (h1.symm.trans hfst)
  · rw [htriv g] at hg
    have hval := congrArg Subtype.val hg
    rw [GroupoidGraphAction.fiberGraphHom_id, SerreGraph.Hom.id_mapV] at hval
    obtain ⟨_, h, _⟩ := BSVertexCoset.mk_eq_iff.mp (eq_of_heq (Sigma.mk.inj hval).2)
    cases h.down

/-! ## 6. Erratum 3: Collapsing Unit Spaces Without `(R1)` Creates Spurious Loops -/

/-- Wide graph of groupoids on `sec8Graph` with trivial vertex and edge groupoids `TrivialGpd`. -/
abbrev err3GraphOfGroupoids : GraphOfGroupoids.{0, 0, 0, 0, 0, 0} sec8Graph where
  vertexGroupoid _ := TrivialGpd; edgeGroupoid _ := TrivialGpd
  α _ := 𝟭 TrivialGpd; α_totalMap_injective _ _ _ h := h
/-- `err3GraphOfGroupoids` is wide. -/
theorem err3_isWide : err3GraphOfGroupoids.IsWide := fun _ ↦ Function.surjective_id
/-- `err3GraphOfGroupoids` is rooted at `(sec8Tree, false)`. -/
theorem err3_isRooted : err3GraphOfGroupoids.IsRootedAt sec8Tree false :=
  err3_isWide.isRootedAt sec8Tree false
/-- Objects of the Erratum 3 fundamental groupoid. -/
abbrev Err3Obj := Pi1Obj err3GraphOfGroupoids err3_isRooted
/-- Formal expressions of the Erratum 3 fundamental groupoid. -/
abbrev Err3Expr := Pi1Expr err3GraphOfGroupoids err3_isRooted

/-- Congruence on `Err3Expr` imposing all groupoid, vertex, edge-reversal, and `(R2)` relations on
the collapsed unit space `X`, WITHOUT relation `(R1)`. -/
inductive CollapsedFreeRel : ∀ {a b : Err3Obj}, Err3Expr a b → Err3Expr a b → Prop
  | refl {a b} (p : Err3Expr a b) : CollapsedFreeRel p p
  | symm {a b} {p q : Err3Expr a b} : CollapsedFreeRel p q → CollapsedFreeRel q p
  | trans {a b} {p q s : Err3Expr a b} : CollapsedFreeRel p q → CollapsedFreeRel q s →
      CollapsedFreeRel p s
  | comp_congr {a b c} {p₁ p₂ : Err3Expr a b} {q₁ q₂ : Err3Expr b c} : CollapsedFreeRel p₁ p₂ →
      CollapsedFreeRel q₁ q₂ → CollapsedFreeRel (.comp p₁ q₁) (.comp p₂ q₂)
  | inv_congr {a b} {p₁ p₂ : Err3Expr a b} : CollapsedFreeRel p₁ p₂ →
      CollapsedFreeRel (.inv p₁) (.inv p₂)
  | id_comp {a b} (p : Err3Expr a b) : CollapsedFreeRel (.comp (.id a) p) p
  | comp_id {a b} (p : Err3Expr a b) : CollapsedFreeRel (.comp p (.id b)) p
  | assoc {a b c d} (p : Err3Expr a b) (q : Err3Expr b c) (s : Err3Expr c d) :
      CollapsedFreeRel (.comp (.comp p q) s) (.comp p (.comp q s))
  | inv_comp {a b} (p : Err3Expr a b) : CollapsedFreeRel (.comp (.inv p) p) (.id b)
  | comp_inv {a b} (p : Err3Expr a b) : CollapsedFreeRel (.comp p (.inv p)) (.id a)
  | vtx_id (v : sec8Graph.V) (x : TrivialGpd) :
      CollapsedFreeRel (.vtx v (𝟙 x)) (.id ⟨err3GraphOfGroupoids.rootObj err3_isRooted v x⟩)
  | vtx_comp (v : sec8Graph.V) {x y z : TrivialGpd} (g₁ : x ⟶ y) (g₂ : y ⟶ z) :
      CollapsedFreeRel (.comp (.vtx v g₁) (.vtx v g₂)) (.vtx v (g₁ ≫ g₂))
  | edge_rev (e : sec8Graph.E) (z : TrivialGpd) : CollapsedFreeRel (.inv (.edge e z))
      (Pi1Expr.cast (err3GraphOfGroupoids.pi1Obj_edgeRev_src err3_isRooted e z)
        (err3GraphOfGroupoids.pi1Obj_edgeRev_tgt err3_isRooted e z)
        (.edge (sec8Graph.rev e) (err3GraphOfGroupoids.edgeRevObj e z)))
  | r2 (e : sec8Graph.E) {z₁ z₂ : TrivialGpd} (h : z₁ ⟶ z₂) :
      CollapsedFreeRel (.comp (.vtx (sec8Graph.src e) ((err3GraphOfGroupoids.αSrc e).map h))
        (.edge e z₂)) (.comp (.edge e z₁)
          (.vtx (sec8Graph.tgt e) ((err3GraphOfGroupoids.α e).map h)))

/-- Object wrapper for the collapsed unit-space groupoid without `(R1)`. -/
structure CollapsedFreeObj : Type where
  /-- Underlying root object in `Err3Obj`. -/
  obj : Err3Obj

instance instGroupoidCollapsedFreeObj : Groupoid.{0} CollapsedFreeObj where
  Hom a b := Quot (CollapsedFreeRel (a := a.obj) (b := b.obj))
  id a := Quot.mk _ (.id a.obj)
  comp := Quot.lift₂ (fun p q ↦ Quot.mk _ (.comp p q))
    (fun p _ _ hq ↦ Quot.sound (.comp_congr (.refl p) hq))
    (fun _ _ q hp ↦ Quot.sound (.comp_congr hp (.refl q)))
  id_comp f := Quot.inductionOn f fun p ↦ Quot.sound (.id_comp p)
  comp_id f := Quot.inductionOn f fun p ↦ Quot.sound (.comp_id p)
  assoc f g h := Quot.inductionOn f fun p ↦ Quot.inductionOn g fun q ↦
    Quot.inductionOn h fun s ↦ Quot.sound (.assoc p q s)
  inv := Quot.lift (fun p ↦ Quot.mk _ (.inv p)) (fun _ _ hp ↦ Quot.sound (.inv_congr hp))
  inv_comp f := Quot.inductionOn f fun p ↦ Quot.sound (.inv_comp p)
  comp_inv f := Quot.inductionOn f fun p ↦ Quot.sound (.comp_inv p)

private def err3CollapsedWeightExpr : ∀ {a b : Err3Obj}, Err3Expr a b → ℤ
  | _, _, .id _ | _, _, .vtx _ _ => 0
  | _, _, .edge e _ => if e = false then 1 else -1
  | _, _, .comp p q => err3CollapsedWeightExpr p + err3CollapsedWeightExpr q
  | _, _, .inv p => -err3CollapsedWeightExpr p

private lemma err3CollapsedWeightExpr_cast {a a' b b' : Err3Obj} (ha : a = a') (hb : b = b')
    (p : Err3Expr a b) : err3CollapsedWeightExpr (p.cast ha hb) = err3CollapsedWeightExpr p := by
  subst ha hb; rfl

private lemma err3CollapsedWeightExpr_sound {a b : Err3Obj} {p q : Err3Expr a b}
    (h : CollapsedFreeRel p q) : err3CollapsedWeightExpr p = err3CollapsedWeightExpr q := by
  induction h with
  | refl _ | vtx_id _ _ | vtx_comp _ _ _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp_congr _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) ih₁ ih₂
  | inv_congr _ ih => exact congrArg Neg.neg ih
  | id_comp _ => exact Int.zero_add _
  | comp_id _ => exact Int.add_zero _
  | assoc _ _ _ => exact Int.add_assoc _ _ _
  | inv_comp _ => exact Int.add_left_neg _
  | comp_inv _ => exact Int.add_right_neg _
  | edge_rev e _ => rw [err3CollapsedWeightExpr_cast]; cases e <;> rfl
  | r2 _ _ => change 0 + _ = _ + 0; rw [Int.zero_add, Int.add_zero]

/-- **Erratum 3 counterexample**: collapsing all vertex units to `X` without `(R1)` yields a
non-trivial infinite-order closed edge loop `e : u ⟶ u`, whereas `Pi1Obj` (with `(R1)`) is
trivial and `FreeObj` keeps the endpoints of the edge distinct with trivial root isotropy. -/
theorem erratum_free_groupoid_without_r1_not_unique :
    (∃ (u : CollapsedFreeObj) (e : u ⟶ u), Function.Injective (gpdZpow e) ∧ e ≠ 𝟙 u) ∧
    (∀ a b : Pi1Obj err3GraphOfGroupoids err3_isRooted, Subsingleton (a ⟶ b)) ∧
    ((⟨false, .pt⟩ : FreeObj err3GraphOfGroupoids) ≠ ⟨true, .pt⟩ ∧
      Subsingleton ((⟨false, .pt⟩ : FreeObj err3GraphOfGroupoids) ⟶ ⟨false, .pt⟩)) := by
  have hpi1_sub : ∀ a b : Err3Obj, Subsingleton (a ⟶ b) := by
    have htriv : ∀ {a b : Err3Obj} (f : a ⟶ b),
        f = eqToHom (by rcases a with ⟨⟨⟩⟩; rcases b with ⟨⟨⟩⟩; rfl) := fun f ↦
      Pi1.hom_ind
        (motive := fun {a b} f ↦ f = eqToHom (by rcases a with ⟨⟨⟩⟩; rcases b with ⟨⟨⟩⟩; rfl))
        (fun _ ↦ by simp)
        (fun v {x y} g ↦ by
          cases x; cases y; cases g
          exact ((err3GraphOfGroupoids.pi1Vtx err3_isRooted v).map_id .pt).trans
            (eqToHom_refl _ rfl).symm)
        (fun e z ↦ by rw [err3GraphOfGroupoids.pi1Edge_r1 err3_isRooted (Set.mem_univ e) z])
        (fun ihf ihg ↦ by rw [ihf, ihg, eqToHom_trans])
        (fun ihf ↦ by rw [ihf, Groupoid.inv_eq_inv, inv_eqToHom]) f
    exact fun a b ↦ ⟨fun f g ↦ (htriv f).trans (htriv g).symm⟩
  refine ⟨?_, hpi1_sub, ?_⟩
  · let u : CollapsedFreeObj := ⟨⟨.pt⟩⟩
    have hpt : ∀ a : Err3Obj, a = u.obj := fun ⟨⟨⟩⟩ ↦ rfl
    let e : u ⟶ u := Quot.mk _ (Pi1Expr.cast (hpt _) (hpt _) (.edge false TrivialGpd.pt))
    let wFun : CollapsedFreeObj ⥤ IntOneGpd :=
      { obj := fun _ ↦ .pt, map_id := fun _ ↦ rfl,
        map := Quot.lift err3CollapsedWeightExpr (fun _ _ hr ↦ err3CollapsedWeightExpr_sound hr),
        map_comp := fun f g ↦ Quot.inductionOn f fun _ ↦ Quot.inductionOn g fun _ ↦ rfl }
    have hwe : wFun.map e = (1 : ℤ) :=
      err3CollapsedWeightExpr_cast (hpt _) (hpt _) (.edge false TrivialGpd.pt)
    have hpow : ∀ k : ℤ, wFun.map (gpdZpow e k) = k := fun k ↦ by
      rw [functor_map_gpdZpow, hwe]
      induction k using Int.induction_on with
      | zero => rfl
      | succ n ih => rw [gpdZpow_add_one]; exact congrArg (· + 1) ih
      | pred n ih => rw [gpdZpow_sub_one]; exact congrArg (· + -1) ih
    refine ⟨u, e, fun m n h ↦ by
        have h1 := congrArg wFun.map h; rwa [hpow m, hpow n] at h1,
      fun h ↦ by
        have h1 := congrArg wFun.map h; rw [hwe, wFun.map_id] at h1; exact Int.one_ne_zero h1⟩
  · refine ⟨fun h ↦ Bool.false_ne_true (congrArg FreeObj.vertex h), ⟨fun f g ↦ ?_⟩⟩
    let iso := pi1IsoFreeRoot err3_isRooted
    let f' : (⟨.pt⟩ : FreeRoot err3GraphOfGroupoids false) ⟶ ⟨.pt⟩ := f
    let g' : (⟨.pt⟩ : FreeRoot err3GraphOfGroupoids false) ⟶ ⟨.pt⟩ := g
    have h2 := congrArg iso.toFunctor.map
      ((hpi1_sub _ _).elim (iso.invFunctor.map f') (iso.invFunctor.map g'))
    have hrf := Functor.congr_hom iso.right_inv f'; have hrg := Functor.congr_hom iso.right_inv g'
    simp only [Functor.comp_map, Functor.id_map] at hrf hrg
    change f' = g'
    exact (cancel_mono _).mp ((cancel_epi _).mp (by
      simpa only [Category.assoc] using hrf.symm.trans (h2.trans hrg)))

/-! ## 7. Erratum 4: Unsplit Parent-Step Cycles and Unoriented Edge-Saturation Overlap -/

/-- Three-vertex star Serre graph with center `c` and two leaves `l1, l2`. -/
abbrev star3Graph (c l1 l2 : Fin 3) : TauCeti.SerreGraph.{0, 0} where
  V := Fin 3; E := Bool × Bool
  src | (false, false) => c | (false, true) => l1 | (true, false) => c | (true, true) => l2
  rev e := (e.1, !e.2); rev_rev e := Prod.ext rfl (Bool.not_not e.2)
  rev_ne e h := by have h2 := congrArg Prod.snd h; cases e.2 <;> simp at h2

private lemma star3Graph_isTree {c l1 l2 : Fin 3} (h1 : c ≠ l1) (h2 : c ≠ l2) (h12 : l1 ≠ l2) :
    (star3Graph c l1 l2).IsTree := by
  let Γ := star3Graph c l1 l2
  have hcov : ∀ v : Fin 3, v = c ∨ v = l1 ∨ v = l2 := fun v ↦ by omega
  have hsrc_ne : ∀ e : Γ.E, Γ.src e ≠ Γ.tgt e := by
    rintro ⟨_ | _, _ | _⟩ <;> [exact h1; exact h1.symm; exact h2; exact h2.symm]
  have hleaf : ∀ {e₁ e₂ : Γ.E}, Γ.tgt e₁ = Γ.src e₂ → e₂ ≠ Γ.rev e₁ →
      Γ.src e₂ = c ∧ Γ.src e₁ ≠ Γ.tgt e₂ := by
    rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ hst hne <;>
      first | exact absurd rfl hne | exact absurd hst h1 | exact absurd hst h1.symm |
        exact absurd hst h2 | exact absurd hst h2.symm | exact absurd hst h12 |
        exact absurd hst h12.symm | exact ⟨rfl, h12⟩ | exact ⟨rfl, h12.symm⟩
  rw [SerreGraph.isTree_iff]
  refine ⟨(SerreGraph.connected_iff _).mpr ⟨⟨c⟩,
    SerreGraph.preconnected_of_forall_nonempty_path _ c fun v ↦ ?_⟩,
    (SerreGraph.isAcyclic_iff _).mpr fun u p hp ↦ ?_⟩
  · rcases hcov v with hv | hv | hv <;> subst v
    · exact ⟨@Quiver.Path.nil Γ.V Γ.toQuiver c⟩
    · exact ⟨@Quiver.Hom.toPath Γ.V Γ.toQuiver c l1 ⟨(false, false), rfl, rfl⟩⟩
    · exact ⟨@Quiver.Hom.toPath Γ.V Γ.toQuiver c l2 ⟨(true, false), rfl, rfl⟩⟩
  · cases p with
    | nil => rfl
    | @cons _ _ q f =>
      exfalso; cases q with
      | nil => exact hsrc_ne f.1 (f.2.1.trans f.2.2.symm)
      | @cons _ _ r g =>
        have hgf := (SerreGraph.Path.isReduced_cons_cons Γ r g f).mp hp
        have hst : Γ.tgt g.1 = Γ.src f.1 := g.2.2.trans f.2.1.symm
        cases r with
        | nil => exact (hleaf hst hgf.2).2 (g.2.1.trans f.2.2.symm)
        | @cons _ _ s k =>
          have hkg := (SerreGraph.Path.isReduced_cons_cons Γ s k g).mp hgf.1
          exact hsrc_ne g.1 ((hleaf (k.2.2.trans g.2.1.symm) hkg.2).1.trans
            (hst.trans (hleaf hst hgf.2).1).symm)

/-- Two-fiber `DiscreteBool`-forest whose `z1`-fiber is `0 — 1 — 2` and `z2`-fiber is `1 — 0 — 2`.
-/
abbrev err4Forest : TauCeti.SerreGraph.{0, 0} where
  V := DiscreteBool × Fin 3; E := DiscreteBool × Bool × Bool
  src | (.z1, e) => (.z1, (star3Graph 1 0 2).src e) | (.z2, e) => (.z2, (star3Graph 0 1 2).src e)
  rev e := (e.1, (e.2.1, !e.2.2)); rev_rev e := Prod.ext rfl (Prod.ext rfl (Bool.not_not e.2.2))
  rev_ne e h := by
    have h2 := congrArg (fun x : DiscreteBool × Bool × Bool ↦ x.2.2) h; cases e.2.2 <;> simp at h2

/-- Trivial fiber-preserving `DiscreteBool`-action on `err4Forest`. -/
@[expose] def err4Action : GroupoidGraphAction DiscreteBool err4Forest where
  vertexAction :=
    { momentum v := v.1, momentum_surjective z := ⟨(z, 0), rfl⟩, smul _ v _ := v,
      momentum_smul g _ hv := by cases g with | up h => exact hv.trans h,
      comp_smul _ _ _ _ := rfl, id_smul _ := rfl }
  momentum_src_eq_tgt e := by rcases e with ⟨_ | _, _ | _, _ | _⟩ <;> rfl
  smulE _ e _ := e; src_smulE _ _ _ := rfl; comp_smulE _ _ _ _ := rfl
  id_smulE _ := rfl; rev_smulE _ _ _ := rfl

/-- `err4Action` is a genuine `DiscreteBool`-forest. -/
theorem err4Action_isGForest : err4Action.IsGForest := by
  refine ⟨fun _ e _ h ↦ err4Forest.rev_ne e h.symm, fun z ↦ ?_⟩
  have htree : ∀ (z : DiscreteBool) (c l1 l2 : Fin 3),
      (∀ e : Bool × Bool, err4Forest.src (z, e) = (z, (star3Graph c l1 l2).src e)) →
      c ≠ l1 → c ≠ l2 → l1 ≠ l2 → (err4Action.fiberGraph z).IsTree :=
    fun z c l1 l2 hsrc h1 h2 h12 ↦
      let hhom : (err4Action.fiberGraph z).Hom (star3Graph c l1 l2) :=
        { mapV := fun v ↦ v.1.2, mapE := fun e ↦ e.1.2, map_rev := fun _ ↦ rfl,
          map_src := fun ⟨⟨z', e'⟩, hz'⟩ ↦ by
            have hz_eq : z' = z := by cases z' <;> cases e' <;> exact hz'
            subst hz_eq; exact (congrArg Prod.snd (hsrc e')).symm }
      isTree_of_graphIso (GraphIso.ofBijective hhom
        ⟨fun a b h ↦ Subtype.ext (Prod.ext (a.2.trans b.2.symm) h), fun v ↦ ⟨⟨(z, v), rfl⟩, rfl⟩⟩
        ⟨fun ⟨⟨za, ea⟩, ha⟩ ⟨⟨zb, eb⟩, hb⟩ h ↦ by
          have hza : za = z := by cases za <;> cases ea <;> exact ha
          have hzb : zb = z := by cases zb <;> cases eb <;> exact hb
          subst hza hzb; exact Subtype.ext (Prod.ext rfl h),
         fun e ↦ ⟨⟨(z, e), by change (err4Forest.src (z, e)).1 = z; rw [hsrc e]⟩, rfl⟩⟩)
        (star3Graph_isTree h1 h2 h12)
  cases z with
  | z1 => exact htree .z1 1 0 2 (fun _ ↦ rfl) (by decide) (by decide) (by decide)
  | z2 => exact htree .z2 0 1 2 (fun _ ↦ rfl) (by decide) (by decide) (by decide)

/-- The `3`-cycle `K_3` on `Fin 3` obtained by attaching the unsplit section `σ_3(z) = (z, 2)` to
both of its parent sections `σ_1(z) = (z, 0)` and `σ_2(z) = (z, 1)`. -/
abbrev err4UnsplitGraph : TauCeti.SerreGraph.{0, 0} where
  V := Fin 3; E := {p : Fin 3 × Fin 3 // p.1 ≠ p.2}
  src e := e.1.1; rev e := ⟨(e.1.2, e.1.1), e.2.symm⟩; rev_rev _ := rfl
  rev_ne e h := e.2 (congrArg (fun d : {p : Fin 3 × Fin 3 // p.1 ≠ p.2} ↦ d.1.1) h).symm

private lemma dist_eq_one_of_edge {G : TauCeti.SerreGraph.{0, 0}} {u v : G.V}
    (huv : u ≠ v) (e : @Quiver.Hom G.V G.toQuiver u v) : G.dist u v = 1 := by
  let hp : G.Path u v := @Quiver.Hom.toPath G.V G.toQuiver u v e
  have hle : G.dist u v ≤ 1 := (SerreGraph.dist_le_length hp).trans_eq rfl
  have hpos : G.dist u v ≠ 0 := fun h0 ↦ by
    obtain ⟨q, hq⟩ := SerreGraph.exists_length_eq_dist ⟨hp⟩
    rw [h0] at hq; cases q with | nil => exact huv rfl | cons _ _ => cases hq
  omega

/-- **Erratum 4a counterexample**: in the genuine `DiscreteBool`-forest `err4Action`, attaching a
single unsplit vertex `2` to both parent orbits produces the `3`-cycle `err4UnsplitGraph`, which
is NOT a tree. -/
theorem erratum_unsplit_parent_step_cycle :
    err4Action.IsGForest ∧
    (err4Forest.dist (.z1, 1) (.z1, 2) = 1 ∧ err4Forest.dist (.z2, 0) (.z2, 2) = 1) ∧
    ¬ err4UnsplitGraph.IsTree := by
  refine ⟨err4Action_isGForest,
    ⟨dist_eq_one_of_edge (by decide) ⟨(.z1, (true, false)), rfl, rfl⟩,
     dist_eq_one_of_edge (by decide) ⟨(.z2, (true, false)), rfl, rfl⟩⟩, fun hT ↦ ?_⟩
  let Q := err4UnsplitGraph.toQuiver
  let e01 : @Quiver.Hom _ Q 0 1 := ⟨⟨(0, 1), by decide⟩, rfl, rfl⟩
  let e12 : @Quiver.Hom _ Q 1 2 := ⟨⟨(1, 2), by decide⟩, rfl, rfl⟩
  let e20 : @Quiver.Hom _ Q 2 0 := ⟨⟨(2, 0), by decide⟩, rfl, rfl⟩
  let cyc : err4UnsplitGraph.Path 0 0 :=
    @Quiver.Path.cons _ Q _ _ _ (@Quiver.Path.cons _ Q _ _ _
      (@Quiver.Path.cons _ Q _ _ _ (@Quiver.Path.nil _ Q 0) e01) e12) e20
  have hred : SerreGraph.Path.IsReduced err4UnsplitGraph cyc := by
    rw [SerreGraph.Path.isReduced_cons_cons, SerreGraph.Path.isReduced_cons_cons]
    refine ⟨⟨SerreGraph.Path.isReduced_toPath _ e01, ?_⟩, ?_⟩ <;> intro h <;> cases h
  have hnil := hT.eq_nil_of_isReduced err4UnsplitGraph cyc hred
  dsimp only [cyc] at hnil; cases hnil

/-- The infinite line tree on `ℤ` with darts `(n, false) : n → n + 1` and
`(n, true) : n + 1 → n`. -/
abbrev intLineGraph : TauCeti.SerreGraph.{0, 0} where
  V := ℤ; E := ℤ × Bool; src e := if e.2 then e.1 + 1 else e.1
  rev e := (e.1, !e.2); rev_rev e := Prod.ext rfl (Bool.not_not e.2)
  rev_ne e h := by have h2 := congrArg Prod.snd h; cases e.2 <;> simp at h2

/-- Free translation action of `IntOneGpd` (`ℤ`) on `intLineGraph`. -/
@[expose] def intLineAction : GroupoidGraphAction IntOneGpd intLineGraph where
  vertexAction :=
    { momentum _ := .pt, momentum_surjective | .pt => ⟨0, rfl⟩, smul k n _ := n + k,
      momentum_smul _ _ _ := rfl, comp_smul k₁ k₂ n _ := (Int.add_assoc n k₁ k₂).symm,
      id_smul n := Int.add_zero n }
  momentum_src_eq_tgt _ := rfl; smulE k e _ := (e.1 + k, e.2)
  src_smulE k e _ := by rcases e with ⟨n, _ | _⟩ <;> [rfl; exact Int.add_right_comm n k 1]
  comp_smulE k₁ k₂ e _ := Prod.ext (Int.add_assoc e.1 k₁ k₂).symm rfl
  id_smulE e := Prod.ext (Int.add_zero e.1) rfl; rev_smulE _ _ _ := rfl

private lemma intLine_reduced_monotone {a c : ℤ} (q : intLineGraph.Path a c) :
    ∀ {b : ℤ} (e : @Quiver.Hom intLineGraph.V intLineGraph.toQuiver c b),
      SerreGraph.Path.IsReduced intLineGraph (@Quiver.Path.cons _ intLineGraph.toQuiver _ _ _ q e) →
      (e.1.2 = false → a < b) ∧ (e.1.2 = true → b < a) := by
  induction q with
  | nil =>
    rintro b ⟨⟨n, _ | _⟩, hs, ht⟩ _
    · have hs' : n = a := hs; have ht' : n + 1 = b := ht
      exact ⟨fun _ ↦ by omega, fun h ↦ (by cases h)⟩
    · have hs' : n + 1 = a := hs; have ht' : n = b := ht
      exact ⟨fun h ↦ (by cases h), fun _ ↦ by omega⟩
  | @cons c0 c1 r f ih =>
    intro b e hp
    have hrf := (SerreGraph.Path.isReduced_cons_cons intLineGraph r f e).mp hp
    have ih' := ih f hrf.1
    have hst : intLineGraph.tgt f.1 = intLineGraph.src e.1 := f.2.2.trans e.2.1.symm
    have hne : e.1 ≠ intLineGraph.rev f.1 := hrf.2
    rcases f with ⟨⟨nf, df⟩, _, _⟩; rcases e with ⟨⟨ne, de⟩, hes, het⟩
    cases df <;> cases de
    · have hes' : ne = c1 := hes; have het' : ne + 1 = b := het; have := ih'.1 rfl
      exact ⟨fun _ ↦ by omega, fun h ↦ (by cases h)⟩
    · have hst' : nf + 1 = ne + 1 := hst; have hne' : (ne, true) ≠ (nf, true) := hne
      exact (hne' (Prod.ext (by omega) rfl)).elim
    · have hst' : nf = ne := hst; have hne' : (ne, false) ≠ (nf, false) := hne
      exact (hne' (Prod.ext hst'.symm rfl)).elim
    · have hes' : ne + 1 = c1 := hes; have het' : ne = b := het; have := ih'.2 rfl
      exact ⟨fun h ↦ (by cases h), fun _ ↦ by omega⟩

/-- `intLineAction` is a genuine `IntOneGpd`-forest. -/
theorem intLineAction_isGForest : intLineAction.IsGForest := by
  refine ⟨fun k e _ h ↦ ?_, fun x ↦ ?_⟩
  · have h2 := congrArg Prod.snd h; cases e.2 <;> simp [intLineAction] at h2
  · cases x
    have hline : intLineGraph.IsTree := by
      rw [SerreGraph.isTree_iff]
      refine ⟨(SerreGraph.connected_iff _).mpr ⟨⟨0⟩,
        SerreGraph.preconnected_of_forall_nonempty_path _ 0 fun n ↦ ?_⟩,
        (SerreGraph.isAcyclic_iff _).mpr fun u p hp ↦ ?_⟩
      · induction n using Int.induction_on with
        | zero => exact ⟨@Quiver.Path.nil intLineGraph.V intLineGraph.toQuiver 0⟩
        | succ k ih =>
          rcases ih with ⟨q⟩
          exact ⟨@Quiver.Path.cons _ intLineGraph.toQuiver _ _ _ q ⟨(k, false), rfl, rfl⟩⟩
        | pred k ih =>
          rcases ih with ⟨q⟩
          exact ⟨@Quiver.Path.cons _ intLineGraph.toQuiver _ _ _ q
            ⟨(-k - 1, true), by dsimp [intLineGraph]; omega, rfl⟩⟩
      · cases p with
        | nil => rfl
        | cons q e =>
          have hm := intLine_reduced_monotone q e hp
          cases hd : e.1.2 <;>
            [exact absurd (hm.1 hd) (Int.lt_irrefl u); exact absurd (hm.2 hd) (Int.lt_irrefl u)]
    let hhom : (intLineAction.fiberGraph .pt).Hom intLineGraph :=
      { mapV := Subtype.val, mapE := Subtype.val, map_src := fun _ ↦ rfl, map_rev := fun _ ↦ rfl }
    exact isTree_of_graphIso (GraphIso.ofBijective hhom
      ⟨fun _ _ h ↦ Subtype.ext h, fun v ↦ ⟨⟨v, rfl⟩, rfl⟩⟩
      ⟨fun _ _ h ↦ Subtype.ext h, fun e ↦ ⟨⟨e, rfl⟩, rfl⟩⟩) hline

/-- **Erratum 4b counterexample**: in the free `ℤ`-translation action on `intLineGraph`, both darts
`e_1 = (0, false)` and `e_2 = (-1, true)` originate at `0` in distinct `ℤ`-orbits, yet
`e_2 = (-1) • rev e_1`, so the `ℤ`-saturation of `rev e_1` overlaps that of `e_2`. -/
theorem erratum_unoriented_edge_saturation_overlap :
    intLineAction.IsGForest ∧
    let e1 : intLineGraph.E := (0, false)
    let e2 : intLineGraph.E := (-1, true)
    intLineGraph.src e1 = 0 ∧ intLineGraph.src e2 = 0 ∧
    e2 ∉ intLineAction.edgeOrbit e1 ∧ e2 ∈ intLineAction.edgeOrbit (intLineGraph.rev e1) := by
  refine ⟨intLineAction_isGForest, rfl, by decide, ?_, ⟨(-1 : ℤ), rfl⟩⟩
  rintro ⟨k, hk⟩; cases congrArg Prod.snd hk

end Papers.arxiv_2107_09576
