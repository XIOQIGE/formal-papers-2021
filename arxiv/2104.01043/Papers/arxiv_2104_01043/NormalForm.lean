module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titouan Carette, Yohann D'Anello, Simon
   Perdrix, "Quantum Algorithms and Oracles with the Scalable ZX-calculus", arXiv:2104.01043,
   https://arxiv.org/abs/2104.01043, DOI: https://doi.org/10.4204/EPTCS.343.10. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01043.ScalableProp

/-!
# Thickening and Normal Form of Scalable Props (Lemma 2)

Inductive thickening `T_k : S D → S D`, the normal-form characterization (Lemma 2,
`main.tex:197-199`), faithfulness of stripping `|·|`, and scaling composition laws.

## Main definitions
- `Papers.arxiv_2104_01043.thickenHom`

## Main results
- `Papers.arxiv_2104_01043.normal_form_lemma` (Lemma 2, `main.tex:197-199`)
- `Papers.arxiv_2104_01043.strip_injective`
- `Papers.arxiv_2104_01043.thickenHom_scaleHom_wire` (`main.tex:193`)
-/

public section

namespace Papers.arxiv_2104_01043

universe u

private theorem thickenTermNat_cong {D : MonoProp.{u}} (r : ℕ) {a b : ScalableObj}
    {f g : ScalableTerm D a b} (h : ScalableEq D f g) :
    ScalableEq D (ScalableTerm.thickenTermNat D r f) (ScalableTerm.thickenTermNat D r g) := by
  induction r with
  | zero =>
    rw [ScalableTerm.thickenTermNat_zero, ScalableTerm.thickenTermNat_zero]
    exact .cast_cong _ _ h
  | succ r ih =>
    rw [ScalableTerm.thickenTermNat_succ, ScalableTerm.thickenTermNat_succ]
    exact .cast_cong _ _ (.comp_cong (.refl _) (.comp_cong (.tensor_cong h ih) (.refl _)))

private theorem thickenTerm_cong {D : MonoProp.{u}} (k : ℕ+) {a b : ScalableObj}
    {f g : ScalableTerm D a b} (h : ScalableEq D f g) :
    ScalableEq D (ScalableTerm.thickenTerm D k f) (ScalableTerm.thickenTerm D k g) := by
  rw [ScalableTerm.thickenTerm_eq_thickenTermNat, ScalableTerm.thickenTerm_eq_thickenTermNat]
  exact .cast_cong _ _ (thickenTermNat_cong k.natPred h)

/-- The inductive thickening endofunctor `T_k : S D → S D` (`main.tex:183-187`). -/
def thickenHom {D : MonoProp.{u}} (k : ℕ+) {a b : ScalableObj} :
    ScalableHom D a b → ScalableHom D (a.thicken k) (b.thicken k) :=
  ScalableHom.lift (fun t ↦ ScalableHom.mk (ScalableTerm.thickenTerm D k t))
    (fun _ _ h ↦ ScalableHom.sound (thickenTerm_cong k h))

theorem thickenHom_mk {D : MonoProp.{u}} (k : ℕ+) {a b : ScalableObj} (t : ScalableTerm D a b) :
    thickenHom k (ScalableHom.mk t) = ScalableHom.mk (ScalableTerm.thickenTerm D k t) := by
  unfold thickenHom
  exact ScalableHom.lift_mk _ _ t

theorem strip_thickenHom {D : MonoProp.{u}} (k : ℕ+) {a b : ScalableObj}
    (f : ScalableHom D a b) :
    ScalableHom.strip (thickenHom k f) = D.thickenD k a b (ScalableHom.strip f) := by
  induction f using ScalableHom.inductionOn with
  | h t =>
    rw [thickenHom_mk, ScalableHom.strip_mk, ScalableHom.strip_mk]
    exact ScalableTerm.stripTerm_thickenTerm D k t

theorem thickenHom_one {D : MonoProp.{u}} {a b : ScalableObj} (f : ScalableHom D a b) :
    thickenHom 1 f =
      ScalableHom.cast (ScalableObj.thicken_one a).symm (ScalableObj.thicken_one b).symm f := by
  induction f using ScalableHom.inductionOn with
  | h t =>
    rw [thickenHom_mk, ScalableTerm.thickenTerm_eq_thickenTermNat, ScalableHom.mk_cast]
    have h0 : ScalableHom.mk (ScalableTerm.thickenTermNat D (1 : ℕ+).natPred t) =
        ScalableHom.cast (congrArg (fun k ↦ a.thicken k) (succPNat_natPred 1).symm)
          (congrArg (fun k ↦ b.thicken k) (succPNat_natPred 1).symm)
          (ScalableHom.cast (ScalableObj.thicken_one a).symm (ScalableObj.thicken_one b).symm
            (ScalableHom.mk t)) := by
      change ScalableHom.mk (ScalableTerm.thickenTermNat D 0 t) =
        ScalableHom.cast rfl rfl (ScalableHom.cast (ScalableObj.thicken_one a).symm
          (ScalableObj.thicken_one b).symm (ScalableHom.mk t))
      rw [ScalableTerm.thickenTermNat_zero, ScalableHom.cast_rfl]
      exact ScalableHom.mk_cast _ _ t
    rw [h0, ScalableHom.cast_trans, ScalableHom.cast_trans]

theorem thickenHom_scale_one (D : MonoProp.{u}) (k : ℕ+) {n m : ℕ} (f : D.Hom n m) :
    ScalableHom.cast (by rw [ScalableObj.thicken_wirePow, mul_one])
      (by rw [ScalableObj.thicken_wirePow, mul_one])
      (thickenHom k (ScalableHom.scale D 1 f)) =
      ScalableHom.scale D k f := by
  rw [← ScalableHom.mk_scale, thickenHom_mk, ← ScalableHom.mk_cast, ← ScalableHom.mk_scale]
  exact ScalableHom.sound (.thicken_scale k f)

private theorem uninterleave_interleave_nil (D : MonoProp.{u}) (k : ℕ+) :
    ScalableHom.mk (ScalableTerm.uninterleave D k ⟨[]⟩) = ScalableHom.id D ScalableObj.unit ∧
    ScalableHom.mk (ScalableTerm.interleave D k ⟨[]⟩) = ScalableHom.id D ScalableObj.unit :=
  ⟨by rw [ScalableTerm.uninterleave_nil]; exact ScalableHom.mk_id D ScalableObj.unit,
   by rw [ScalableTerm.interleave_nil]; exact ScalableHom.mk_id D ScalableObj.unit⟩

private theorem uninterleave_comp_interleave (D : MonoProp.{u}) (k : ℕ+) (a : ScalableObj) :
    ScalableHom.comp (ScalableHom.mk (ScalableTerm.uninterleave D k a))
      (ScalableHom.mk (ScalableTerm.interleave D k a)) =
      ScalableHom.id D (a.thicken (1 + k)) := by
  rcases a with ⟨l⟩
  induction l with
  | nil =>
    obtain ⟨hu, hi⟩ := uninterleave_interleave_nil D k
    change ScalableHom.comp (ScalableHom.mk (ScalableTerm.uninterleave D k ⟨[]⟩))
      (ScalableHom.mk (ScalableTerm.interleave D k ⟨[]⟩)) = ScalableHom.id D ScalableObj.unit
    rw [hu, hi]
    exact ScalableHom.id_comp (ScalableHom.id D ScalableObj.unit)
  | cons m rest ih =>
    rw [ScalableTerm.uninterleave_cons, ScalableTerm.interleave_cons]
    simp only [ScalableHom.mk_comp, ScalableHom.mk_cast, ScalableHom.mk_tensor,
      ScalableHom.mk_id, ScalableHom.mk_swap, mk_rewire]
    rw [ScalableHom.comp_assoc, ← ScalableHom.comp_assoc (ScalableHom.cast rfl _ _),
      ScalableHom.cast_comp_cast, ScalableHom.cast_rfl,
      ScalableHom.tensor_comp, ScalableHom.tensor_comp, ScalableHom.id_comp,
      ScalableHom.swap_swap, ScalableHom.id_comp, ScalableHom.tensor_id,
      ScalableHom.tensor_id, ScalableHom.id_comp,
      ScalableHom.cast_comp_cast, ScalableHom.tensor_comp,
      rewireHom_comp_rewireHom, rewireHom_self, ih, ScalableHom.tensor_id,
      ScalableHom.cast_id]

private theorem interleave_comp_uninterleave (D : MonoProp.{u}) (k : ℕ+) (a : ScalableObj) :
    ScalableHom.comp (ScalableHom.mk (ScalableTerm.interleave D k a))
      (ScalableHom.mk (ScalableTerm.uninterleave D k a)) =
      ScalableHom.id D (a.tensor (a.thicken k)) := by
  rcases a with ⟨l⟩
  induction l with
  | nil =>
    obtain ⟨hu, hi⟩ := uninterleave_interleave_nil D k
    change ScalableHom.comp (ScalableHom.mk (ScalableTerm.interleave D k ⟨[]⟩))
      (ScalableHom.mk (ScalableTerm.uninterleave D k ⟨[]⟩)) = ScalableHom.id D ScalableObj.unit
    rw [hi, hu]
    exact ScalableHom.id_comp (ScalableHom.id D ScalableObj.unit)
  | cons m rest ih =>
    rw [ScalableTerm.uninterleave_cons, ScalableTerm.interleave_cons]
    simp only [ScalableHom.mk_comp, ScalableHom.mk_cast, ScalableHom.mk_tensor,
      ScalableHom.mk_id, ScalableHom.mk_swap, mk_rewire]
    rw [ScalableHom.comp_assoc,
      ← ScalableHom.comp_assoc (ScalableHom.cast _ _ (ScalableHom.tensor (rewireHom D _ _ _) _)),
      ScalableHom.cast_comp_cast, ScalableHom.tensor_comp, rewireHom_comp_rewireHom,
      rewireHom_self, ih, ScalableHom.tensor_id, ScalableHom.cast_id,
      ScalableHom.id_comp, ScalableHom.cast_comp_cast, ScalableHom.tensor_comp,
      ScalableHom.tensor_comp, ScalableHom.id_comp, ScalableHom.swap_swap,
      ScalableHom.id_comp, ScalableHom.tensor_id, ScalableHom.tensor_id, ScalableHom.cast_id]

private theorem thickenHom_succPNat {D : MonoProp.{u}} (r : ℕ) {a b : ScalableObj}
    (f : ScalableHom D a b) :
    thickenHom (r + 1).succPNat f =
      ScalableHom.cast (congrArg (fun k ↦ a.thicken k) (succPNat_add_one r).symm)
        (congrArg (fun k ↦ b.thicken k) (succPNat_add_one r).symm)
        (ScalableHom.comp (ScalableHom.mk (ScalableTerm.uninterleave D r.succPNat a))
          (ScalableHom.comp (ScalableHom.tensor f (thickenHom r.succPNat f))
            (ScalableHom.mk (ScalableTerm.interleave D r.succPNat b)))) := by
  induction f using ScalableHom.inductionOn with | h t =>
  rw [thickenHom_mk, thickenHom_mk,
    ScalableTerm.thickenTerm_eq_thickenTermNat, ScalableTerm.thickenTerm_eq_thickenTermNat,
    ScalableHom.mk_cast, ScalableHom.mk_cast]
  have hnat : ∀ (s : ℕ), ScalableHom.mk (ScalableTerm.thickenTermNat D s.succPNat.natPred t) =
      ScalableHom.mk (ScalableTerm.thickenTermNat D s t) := fun _ ↦ rfl
  have h1 : ScalableHom.cast (congrArg (fun k ↦ a.thicken k) (succPNat_natPred (r + 1).succPNat))
      (congrArg (fun k ↦ b.thicken k) (succPNat_natPred (r + 1).succPNat))
      (ScalableHom.mk (ScalableTerm.thickenTermNat D (r + 1).succPNat.natPred t)) =
      ScalableHom.mk (ScalableTerm.thickenTermNat D (r + 1) t) := by
    change ScalableHom.cast rfl rfl (ScalableHom.mk (ScalableTerm.thickenTermNat D (r + 1) t)) = _
    exact ScalableHom.cast_rfl _
  have h0 : ScalableHom.cast (congrArg (fun k ↦ a.thicken k) (succPNat_natPred r.succPNat))
      (congrArg (fun k ↦ b.thicken k) (succPNat_natPred r.succPNat))
      (ScalableHom.mk (ScalableTerm.thickenTermNat D r.succPNat.natPred t)) =
      ScalableHom.mk (ScalableTerm.thickenTermNat D r t) := by
    change ScalableHom.cast rfl rfl (ScalableHom.mk (ScalableTerm.thickenTermNat D r t)) = _
    exact ScalableHom.cast_rfl _
  rw [h1, h0, ScalableTerm.thickenTermNat_succ, ScalableHom.mk_cast, ScalableHom.mk_comp,
    ScalableHom.mk_comp, ScalableHom.mk_tensor]

theorem thickenHom_id (D : MonoProp.{u}) (k : ℕ+) (a : ScalableObj) :
    thickenHom k (ScalableHom.id D a) = ScalableHom.id D (a.thicken k) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, r.succPNat = k := ⟨k.natPred, succPNat_natPred k⟩
  induction r with
  | zero =>
    change thickenHom 1 (ScalableHom.id D a) = ScalableHom.id D (a.thicken 1)
    rw [thickenHom_one, ScalableHom.cast_id]
  | succ r ih =>
    rw [thickenHom_succPNat, ih, ScalableHom.tensor_id, ScalableHom.id_comp,
      uninterleave_comp_interleave, ScalableHom.cast_id]

theorem thickenHom_comp {D : MonoProp.{u}} (k : ℕ+) {a b c : ScalableObj}
    (f : ScalableHom D a b) (g : ScalableHom D b c) :
    thickenHom k (ScalableHom.comp f g) =
      ScalableHom.comp (thickenHom k f) (thickenHom k g) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, r.succPNat = k := ⟨k.natPred, succPNat_natPred k⟩
  induction r with
  | zero =>
    change thickenHom 1 (ScalableHom.comp f g) =
      ScalableHom.comp (thickenHom 1 f) (thickenHom 1 g)
    rw [thickenHom_one, thickenHom_one, thickenHom_one, ScalableHom.cast_comp_cast]
  | succ r ih =>
    rw [thickenHom_succPNat, thickenHom_succPNat, thickenHom_succPNat, ih,
      ← ScalableHom.tensor_comp, ScalableHom.cast_comp_cast]
    congr 1
    conv_rhs =>
      rw [ScalableHom.comp_assoc]
      arg 2
      rw [ScalableHom.comp_assoc]
      arg 2
      rw [← ScalableHom.comp_assoc, interleave_comp_uninterleave, ScalableHom.id_comp]
    rw [ScalableHom.comp_assoc]

/-! ### Lemma 2: Normal form (`main.tex:197-199`) -/

private theorem normal_form_of_comp {D : MonoProp.{u}} {a b c : ScalableObj}
    (f : ScalableHom D a b) (g : ScalableHom D b c)
    (hf : f = ScalableHom.comp (splitToOnesHom D a)
      (ScalableHom.comp (ScalableHom.scale D 1 (ScalableHom.strip f)) (gatherFromOnesHom D b)))
    (hg : g = ScalableHom.comp (splitToOnesHom D b)
      (ScalableHom.comp (ScalableHom.scale D 1 (ScalableHom.strip g)) (gatherFromOnesHom D c))) :
    ScalableHom.comp f g = ScalableHom.comp (splitToOnesHom D a)
      (ScalableHom.comp (ScalableHom.scale D 1 (ScalableHom.strip (ScalableHom.comp f g)))
        (gatherFromOnesHom D c)) := by
  conv_lhs => rw [hf, hg]
  rw [ScalableHom.strip_comp, ScalableHom.scale_one_comp,
    ScalableHom.comp_assoc, ScalableHom.comp_assoc,
    ← ScalableHom.comp_assoc (gatherFromOnesHom D b), gatherFromOnesHom_comp_splitToOnesHom,
    ScalableHom.id_comp, ScalableHom.comp_assoc]

private theorem scale_one_castHom {D : MonoProp.{u}} {a a' b b' : ℕ}
    (ha : a = a') (hb : b = b') (u : D.Hom a b) :
    ScalableHom.scale D 1 (D.castHom ha hb u) =
      ScalableHom.cast (congrArg (ScalableObj.wirePow 1) ha)
        (congrArg (ScalableObj.wirePow 1) hb) (ScalableHom.scale D 1 u) := by
  subst ha; subst hb
  rw [D.castHom_rfl, ScalableHom.cast_rfl]

private theorem normal_form_of_tensor {D : MonoProp.{u}} {a₁ b₁ a₂ b₂ : ScalableObj}
    (f : ScalableHom D a₁ b₁) (g : ScalableHom D a₂ b₂)
    (hf : f = ScalableHom.comp (splitToOnesHom D a₁)
      (ScalableHom.comp (ScalableHom.scale D 1 (ScalableHom.strip f)) (gatherFromOnesHom D b₁)))
    (hg : g = ScalableHom.comp (splitToOnesHom D a₂)
      (ScalableHom.comp (ScalableHom.scale D 1 (ScalableHom.strip g)) (gatherFromOnesHom D b₂))) :
    ScalableHom.tensor f g = ScalableHom.comp (splitToOnesHom D (a₁.tensor a₂))
      (ScalableHom.comp (ScalableHom.scale D 1 (ScalableHom.strip (ScalableHom.tensor f g)))
        (gatherFromOnesHom D (b₁.tensor b₂))) := by
  conv_lhs => rw [hf, hg]
  have h1 : ScalableHom.tensor
      (ScalableHom.comp (splitToOnesHom D a₁)
        (ScalableHom.comp (ScalableHom.scale D 1 (ScalableHom.strip f)) (gatherFromOnesHom D b₁)))
      (ScalableHom.comp (splitToOnesHom D a₂)
        (ScalableHom.comp (ScalableHom.scale D 1 (ScalableHom.strip g)) (gatherFromOnesHom D b₂))) =
      ScalableHom.comp (ScalableHom.tensor (splitToOnesHom D a₁) (splitToOnesHom D a₂))
        (ScalableHom.comp
          (ScalableHom.tensor (ScalableHom.scale D 1 (ScalableHom.strip f))
            (ScalableHom.scale D 1 (ScalableHom.strip g)))
          (ScalableHom.tensor (gatherFromOnesHom D b₁) (gatherFromOnesHom D b₂))) := by
    rw [← ScalableHom.tensor_comp, ← ScalableHom.tensor_comp]
  rw [h1, ScalableHom.strip_tensor, scale_one_castHom, ScalableHom.scale_one_tensor,
    ScalableHom.cast_trans, splitToOnesHom_tensor]
  have hgat : gatherFromOnesHom D (b₁.tensor b₂) =
      ScalableHom.cast (by rw [ScalableObj.size_tensor, ScalableObj.wirePow_add]) rfl
        (ScalableHom.tensor (gatherFromOnesHom D b₁) (gatherFromOnesHom D b₂)) := by
    have hrew2 := (isRewiring_gatherFromOnesHom D (b₁.tensor b₂)).eq_rewireHom
    have hdom : (ScalableObj.wirePow 1 b₁.size).tensor (ScalableObj.wirePow 1 b₂.size) =
        ScalableObj.wirePow 1 (b₁.tensor b₂).size := by
      rw [ScalableObj.size_tensor, ScalableObj.wirePow_add]
    have heq := (IsRewiring.cast hdom rfl
      (IsRewiring.tensor (isRewiring_gatherFromOnesHom D b₁)
        (isRewiring_gatherFromOnesHom D b₂))).eq_rewireHom
    rw [hrew2, heq]
  rw [hgat, ScalableHom.cast_comp_cast, ScalableHom.cast_comp_cast, ScalableHom.cast_rfl]

private theorem normal_form_of_cast {D : MonoProp.{u}} {a a' b b' : ScalableObj}
    (ha : a = a') (hb : b = b') (f : ScalableHom D a b)
    (hf : f = ScalableHom.comp (splitToOnesHom D a)
      (ScalableHom.comp (ScalableHom.scale D 1 (ScalableHom.strip f)) (gatherFromOnesHom D b))) :
    ScalableHom.cast ha hb f = ScalableHom.comp (splitToOnesHom D a')
      (ScalableHom.comp (ScalableHom.scale D 1 (ScalableHom.strip (ScalableHom.cast ha hb f)))
        (gatherFromOnesHom D b')) := by
  subst ha; subst hb
  simpa [ScalableHom.cast_rfl] using hf

private theorem normal_form_rewiring {D : MonoProp.{u}} {a b : ScalableObj}
    {f : ScalableHom D a b} (hf : IsRewiring f) :
    f = ScalableHom.comp (splitToOnesHom D a)
      (ScalableHom.comp (ScalableHom.scale D 1 (ScalableHom.strip f)) (gatherFromOnesHom D b)) := by
  rw [hf.eq_rewireHom, strip_rewireHom, scale_one_castHom, ScalableHom.scale_one_id,
    ScalableHom.comp_cast_mid, ScalableHom.id_comp, rewireHom_eq_comp]

private theorem normal_form_swap (D : MonoProp.{u}) (a b : ScalableObj) :
    ScalableHom.swap D a b = ScalableHom.comp (splitToOnesHom D (a.tensor b))
      (ScalableHom.comp (ScalableHom.scale D 1 (ScalableHom.strip (ScalableHom.swap D a b)))
        (gatherFromOnesHom D (b.tensor a))) := by
  have hnat := ScalableHom.swap_natural (splitToOnesHom D a) (splitToOnesHom D b)
  have h1 := congrArg (fun x ↦ ScalableHom.comp x
    (ScalableHom.tensor (gatherFromOnesHom D b) (gatherFromOnesHom D a))) hnat
  rw [ScalableHom.comp_assoc, ScalableHom.comp_assoc, ScalableHom.tensor_comp,
    splitToOnesHom_comp_gatherFromOnesHom, splitToOnesHom_comp_gatherFromOnesHom,
    ScalableHom.tensor_id, ScalableHom.comp_id] at h1
  conv_lhs => rw [← h1]
  rw [ScalableHom.strip_swap, scale_one_castHom, ScalableHom.scale_one_swap,
    ScalableHom.cast_trans, splitToOnesHom_tensor]
  have hgat : gatherFromOnesHom D (b.tensor a) =
      ScalableHom.cast (by rw [ScalableObj.size_tensor, ScalableObj.wirePow_add]) rfl
        (ScalableHom.tensor (gatherFromOnesHom D b) (gatherFromOnesHom D a)) := by
    have hrew2 := (isRewiring_gatherFromOnesHom D (b.tensor a)).eq_rewireHom
    have hdom : (ScalableObj.wirePow 1 b.size).tensor (ScalableObj.wirePow 1 a.size) =
        ScalableObj.wirePow 1 (b.tensor a).size := by
      rw [ScalableObj.size_tensor, ScalableObj.wirePow_add]
    have heq := (IsRewiring.cast hdom rfl
      (IsRewiring.tensor (isRewiring_gatherFromOnesHom D b)
        (isRewiring_gatherFromOnesHom D a))).eq_rewireHom
    rw [hrew2, heq]
  rw [hgat, ScalableHom.cast_comp_cast, ScalableHom.cast_comp_cast, ScalableHom.cast_rfl]

private theorem normal_form_uninterleave (D : MonoProp.{u}) (k : ℕ+) (a : ScalableObj) :
    ScalableHom.mk (ScalableTerm.uninterleave D k a) =
      ScalableHom.comp (splitToOnesHom D (a.thicken (1 + k)))
        (ScalableHom.comp
          (ScalableHom.scale D 1
            (ScalableHom.strip (ScalableHom.mk (ScalableTerm.uninterleave D k a))))
          (gatherFromOnesHom D (a.tensor (a.thicken k)))) := by
  cases a with
  | mk l =>
    induction l with
    | nil =>
      have hu := (uninterleave_interleave_nil D k).1
      have h0 : ScalableHom.id D ScalableObj.unit =
          ScalableHom.comp (splitToOnesHom D ScalableObj.unit)
            (ScalableHom.comp (ScalableHom.scale D 1
              (ScalableHom.strip (ScalableHom.id D ScalableObj.unit)))
              (gatherFromOnesHom D ScalableObj.unit)) :=
        normal_form_rewiring (.id ScalableObj.unit)
      rw [← hu] at h0
      exact h0
    | cons m rest ih =>
      rw [ScalableTerm.uninterleave_cons, ScalableHom.mk_comp, ScalableHom.mk_cast,
        ScalableHom.mk_cast, ScalableHom.mk_tensor, ScalableHom.mk_tensor, ScalableHom.mk_tensor,
        ScalableHom.mk_id, ScalableHom.mk_id, ScalableHom.mk_swap, mk_rewire]
      refine normal_form_of_comp _ _ ?_ ?_
      · exact normal_form_of_cast _ _ _ (normal_form_of_tensor _ _
          (normal_form_rewiring (isRewiring_rewireHom _ _ _ _)) ih)
      · exact normal_form_of_cast _ _ _ (normal_form_of_tensor _ _
          (normal_form_of_tensor _ _ (normal_form_rewiring (.id _))
            (normal_form_swap D _ _)) (normal_form_rewiring (.id _)))

private theorem normal_form_interleave (D : MonoProp.{u}) (k : ℕ+) (a : ScalableObj) :
    ScalableHom.mk (ScalableTerm.interleave D k a) =
      ScalableHom.comp (splitToOnesHom D (a.tensor (a.thicken k)))
        (ScalableHom.comp
          (ScalableHom.scale D 1
            (ScalableHom.strip (ScalableHom.mk (ScalableTerm.interleave D k a))))
          (gatherFromOnesHom D (a.thicken (1 + k)))) := by
  cases a with
  | mk l =>
    induction l with
    | nil =>
      have hi : ScalableHom.mk (ScalableTerm.interleave D k ⟨[]⟩) =
          ScalableHom.id D ScalableObj.unit := by
        rw [ScalableTerm.interleave_nil]; exact ScalableHom.mk_id D ScalableObj.unit
      have h0 : ScalableHom.id D ScalableObj.unit =
          ScalableHom.comp (splitToOnesHom D ScalableObj.unit)
            (ScalableHom.comp (ScalableHom.scale D 1
              (ScalableHom.strip (ScalableHom.id D ScalableObj.unit)))
              (gatherFromOnesHom D ScalableObj.unit)) :=
        normal_form_rewiring (.id ScalableObj.unit)
      rw [← hi] at h0
      exact h0
    | cons m rest ih =>
      rw [ScalableTerm.interleave_cons, ScalableHom.mk_comp, ScalableHom.mk_cast,
        ScalableHom.mk_cast, ScalableHom.mk_tensor, ScalableHom.mk_tensor, ScalableHom.mk_tensor,
        ScalableHom.mk_id, ScalableHom.mk_id, ScalableHom.mk_swap, mk_rewire]
      refine normal_form_of_comp _ _ ?_ ?_
      · exact normal_form_of_cast _ _ _ (normal_form_of_tensor _ _
          (normal_form_of_tensor _ _ (normal_form_rewiring (.id _))
            (normal_form_swap D _ _)) (normal_form_rewiring (.id _)))
      · exact normal_form_of_cast _ _ _ (normal_form_of_tensor _ _
          (normal_form_rewiring (isRewiring_rewireHom _ _ _ _)) ih)

private theorem normal_form_thickenHom {D : MonoProp.{u}} (k : ℕ+) {a b : ScalableObj}
    (f : ScalableHom D a b)
    (hf : f = ScalableHom.comp (splitToOnesHom D a)
      (ScalableHom.comp (ScalableHom.scale D 1 (ScalableHom.strip f)) (gatherFromOnesHom D b))) :
    thickenHom k f = ScalableHom.comp (splitToOnesHom D (a.thicken k))
      (ScalableHom.comp (ScalableHom.scale D 1 (ScalableHom.strip (thickenHom k f)))
        (gatherFromOnesHom D (b.thicken k))) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, r.succPNat = k := ⟨k.natPred, succPNat_natPred k⟩
  induction r with
  | zero =>
    change thickenHom 1 f = ScalableHom.comp (splitToOnesHom D (a.thicken 1))
      (ScalableHom.comp (ScalableHom.scale D 1 (ScalableHom.strip (thickenHom 1 f)))
        (gatherFromOnesHom D (b.thicken 1)))
    rw [thickenHom_one]
    exact normal_form_of_cast _ _ f hf
  | succ r ih =>
    rw [thickenHom_succPNat]
    exact normal_form_of_cast _ _ _ (normal_form_of_comp _ _
      (normal_form_uninterleave D r.succPNat a)
      (normal_form_of_comp _ _
        (normal_form_of_tensor _ _ hf ih)
        (normal_form_interleave D r.succPNat b)))

private theorem splitToOnesHom_wirePow_one (D : MonoProp.{u}) (n : ℕ) :
    splitToOnesHom D (ScalableObj.wirePow 1 n) =
      ScalableHom.cast rfl (congrArg (ScalableObj.wirePow 1) (ScalableObj.size_wirePow_one n).symm)
        (ScalableHom.id D (ScalableObj.wirePow 1 n)) := by
  have h1 := (isRewiring_splitToOnesHom D (ScalableObj.wirePow 1 n)).eq_rewireHom
  have h2 := (IsRewiring.cast rfl
    (congrArg (ScalableObj.wirePow 1) (ScalableObj.size_wirePow_one n).symm)
    (.id (D := D) (ScalableObj.wirePow 1 n))).eq_rewireHom
  rw [h1, h2]

private theorem gatherFromOnesHom_wirePow_one (D : MonoProp.{u}) (n : ℕ) :
    gatherFromOnesHom D (ScalableObj.wirePow 1 n) =
      ScalableHom.cast (congrArg (ScalableObj.wirePow 1) (ScalableObj.size_wirePow_one n).symm) rfl
        (ScalableHom.id D (ScalableObj.wirePow 1 n)) := by
  have h1 := (isRewiring_gatherFromOnesHom D (ScalableObj.wirePow 1 n)).eq_rewireHom
  have h2 := (IsRewiring.cast
    (congrArg (ScalableObj.wirePow 1) (ScalableObj.size_wirePow_one n).symm) rfl
    (.id (D := D) (ScalableObj.wirePow 1 n))).eq_rewireHom
  rw [h1, h2]

private theorem normal_form_scale_one (D : MonoProp.{u}) {n m : ℕ} (f : D.Hom n m) :
    ScalableHom.scale D 1 f = ScalableHom.comp (splitToOnesHom D (ScalableObj.wirePow 1 n))
      (ScalableHom.comp
        (ScalableHom.scale D 1 (ScalableHom.strip (ScalableHom.scale D 1 f)))
        (gatherFromOnesHom D (ScalableObj.wirePow 1 m))) := by
  rw [splitToOnesHom_wirePow_one, gatherFromOnesHom_wirePow_one,
    ScalableHom.strip_scale_one, scale_one_castHom,
    ScalableHom.cast_comp_cast, ScalableHom.comp_id,
    ScalableHom.cast_comp_cast, ScalableHom.id_comp, ScalableHom.cast_rfl]

theorem normal_form_eq {D : MonoProp.{u}} {a b : ScalableObj} (f : ScalableHom D a b) :
    f = ScalableHom.comp (splitToOnesHom D a)
      (ScalableHom.comp (ScalableHom.scale D 1 (ScalableHom.strip f)) (gatherFromOnesHom D b)) := by
  induction f using ScalableHom.inductionOn with | h t =>
  induction t with
  | id a => rw [ScalableHom.mk_id]; exact normal_form_rewiring (.id a)
  | comp _ _ ih₁ ih₂ => rw [ScalableHom.mk_comp]; exact normal_form_of_comp _ _ ih₁ ih₂
  | tensor _ _ ih₁ ih₂ => rw [ScalableHom.mk_tensor]; exact normal_form_of_tensor _ _ ih₁ ih₂
  | cast ha hb _ ih => rw [ScalableHom.mk_cast]; exact normal_form_of_cast ha hb _ ih
  | swap a b => rw [ScalableHom.mk_swap]; exact normal_form_swap D a b
  | divider n => rw [ScalableHom.mk_divider]; exact normal_form_rewiring (.divider n)
  | gatherer n => rw [ScalableHom.mk_gatherer]; exact normal_form_rewiring (.gatherer n)
  | scale k f =>
    rw [ScalableHom.mk_scale, ← thickenHom_scale_one D k f]
    exact normal_form_of_cast _ _ _ (normal_form_thickenHom k _ (normal_form_scale_one D f))

/-- **Lemma 2 (Normal form, `main.tex:197-199`)**: For each `f : a → b` in `S D`, there is a
unique morphism `|f| : |a| → |b|` in `D` such that
`f = γ_{a, [1]^|a|} ≫ S_1(|f|) ≫ γ_{[1]^|b|, b}`.
(Note: `main.tex:198` writes `γ_{[1]^|a|, a}` for the domain rewiring `a → [1]^|a|`.) -/
theorem normal_form_lemma {D : MonoProp.{u}} {a b : ScalableObj} (f : ScalableHom D a b) :
    ∃! (u : D.Hom a.size b.size),
      f = ScalableHom.comp (rewireHom D a (ScalableObj.wirePow 1 a.size) (by simp))
        (ScalableHom.comp (ScalableHom.scale D 1 u)
          (rewireHom D (ScalableObj.wirePow 1 b.size) b (by simp))) := by
  have hsp : rewireHom D a (ScalableObj.wirePow 1 a.size) (by simp) = splitToOnesHom D a :=
    (isRewiring_rewireHom D a _ _).eq_rewireHom.trans
      (isRewiring_splitToOnesHom D a).eq_rewireHom.symm
  have hga : rewireHom D (ScalableObj.wirePow 1 b.size) b (by simp) = gatherFromOnesHom D b :=
    (isRewiring_rewireHom D _ b _).eq_rewireHom.trans
      (isRewiring_gatherFromOnesHom D b).eq_rewireHom.symm
  refine ⟨ScalableHom.strip f, ?_, ?_⟩
  · rw [hsp, hga]
    exact normal_form_eq f
  · intro u hu
    rw [hsp, hga] at hu
    have hs := congrArg ScalableHom.strip hu
    rw [ScalableHom.strip_comp, ScalableHom.strip_comp,
      strip_splitToOnesHom, strip_gatherFromOnesHom, ScalableHom.strip_scale_one,
      D.castHom_comp_castHom, D.comp_id, D.castHom_comp_castHom, D.id_comp, D.castHom_rfl] at hs
    exact hs.symm

/-- Wire-stripping `|·| : S D → D` is faithful (injective on hom-sets). -/
theorem strip_injective {D : MonoProp.{u}} {a b : ScalableObj}
    {f g : ScalableHom D a b} (h : ScalableHom.strip f = ScalableHom.strip g) : f = g := by
  rw [normal_form_eq f, normal_form_eq g, h]

/-- Scaling commutes with composition for every `k : ℕ+` (`main.tex:159`). -/
theorem scale_comp {D : MonoProp.{u}} (k : ℕ+) {a b c : ℕ} (f : D.Hom a b) (g : D.Hom b c) :
    ScalableHom.scale D k (D.comp f g) =
      ScalableHom.comp (ScalableHom.scale D k f) (ScalableHom.scale D k g) := by
  rw [← thickenHom_scale_one D k (D.comp f g), ScalableHom.scale_one_comp, thickenHom_comp,
    ← thickenHom_scale_one D k f, ← thickenHom_scale_one D k g, ScalableHom.cast_comp_cast]

/-- Scaling preserves identities for every `k : ℕ+` (`main.tex:159`). -/
theorem scale_id (D : MonoProp.{u}) (k : ℕ+) (n : ℕ) :
    ScalableHom.scale D k (D.id n) = ScalableHom.id D (ScalableObj.wirePow k n) := by
  rw [← thickenHom_scale_one D k (D.id n), ScalableHom.scale_one_id, thickenHom_id,
    ScalableHom.cast_id]

private theorem pnat_one_add_mul (k m : ℕ+) :
    (1 + k).val * m.val = m.val + k.val * m.val := by
  change (1 + k.val) * m.val = m.val + k.val * m.val
  rw [Nat.add_mul, Nat.one_mul]

private theorem strip_thickenHom_eq_of_eq {D : MonoProp.{u}} {k₁ k₂ : ℕ+} (hk : k₁ = k₂)
    {a b : ScalableObj} (f : ScalableHom D a b) :
    ScalableHom.strip (thickenHom k₁ f) =
      D.castHom (congrArg (fun k ↦ (a.thicken k).size) hk.symm)
        (congrArg (fun k ↦ (b.thicken k).size) hk.symm) (ScalableHom.strip (thickenHom k₂ f)) := by
  subst hk
  rw [D.castHom_rfl]

private theorem thickenHom_cast {D : MonoProp.{u}} (q : ℕ+) {x₁ x₂ y₁ y₂ : ScalableObj}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (g : ScalableHom D x₁ y₁) :
    thickenHom q (ScalableHom.cast hx hy g) =
      ScalableHom.cast (congrArg (ScalableObj.thicken q) hx)
        (congrArg (ScalableObj.thicken q) hy) (thickenHom q g) := by
  subst hx; subst hy
  rw [ScalableHom.cast_rfl, ScalableHom.cast_rfl]

private theorem strip_thickenHom_wire_succ {D : MonoProp.{u}} (k : ℕ+) {m n : ℕ+}
    (f : ScalableHom D (ScalableObj.wire m) (ScalableObj.wire n)) :
    ScalableHom.strip (thickenHom (1 + k) f) =
      D.castHom
        (by
          simp only [ScalableObj.size_thicken, ScalableObj.size_wire]
          exact (pnat_one_add_mul k m).symm)
        (by
          simp only [ScalableObj.size_thicken, ScalableObj.size_wire]
          exact (pnat_one_add_mul k n).symm)
        (D.tensor (ScalableHom.strip f) (ScalableHom.strip (thickenHom k f))) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, r.succPNat = k := ⟨k.natPred, succPNat_natPred k⟩
  have h1r : 1 + r.succPNat = (r + 1).succPNat := (succPNat_add_one r).symm
  have hun : D.uninterleaveD r.succPNat (ScalableObj.wire m) =
      D.castHom rfl
        (by
          simp only [ScalableObj.size_thicken, ScalableObj.size_wire]
          exact pnat_one_add_mul r.succPNat m)
        (D.id ((ScalableObj.wire m).thicken (1 + r.succPNat)).size) := by
    change D.uninterleaveD r.succPNat ⟨m :: []⟩ = _
    rw [D.uninterleaveD_cons]
    have hsz0 : (ScalableObj.mk []).size = 0 := ScalableObj.size_unit
    have hszt0 : (ScalableObj.thicken r.succPNat ⟨[]⟩).size = 0 := by
      rw [ScalableObj.size_thicken, hsz0, Nat.mul_zero]
    have hsz10 : (ScalableObj.thicken (1 + r.succPNat) ⟨[]⟩).size = 0 := by
      rw [ScalableObj.size_thicken, hsz0, Nat.mul_zero]
    have h0 : D.uninterleaveD r.succPNat ⟨[]⟩ =
        D.castHom hsz10.symm (by rw [hsz0, hszt0]) (D.id 0) := by
      rw [D.uninterleaveD_nil]; exact (D.castHom_rfl _).symm
    have hsw : D.swap (r.succPNat.val * m.val) (ScalableObj.size ⟨[]⟩) =
        D.castHom (by rw [hsz0, Nat.add_zero]) (by rw [hsz0, Nat.zero_add])
          (D.id (r.succPNat.val * m.val)) := by
      have haux : ∀ s (hs : s = 0), D.swap (r.succPNat.val * m.val) s =
          D.castHom (by rw [hs, Nat.add_zero]) (by rw [hs, Nat.zero_add])
            (D.id (r.succPNat.val * m.val)) := by
        intro s hs; subst hs
        have hsw0 := congrArg (D.castHom (Nat.add_zero _).symm (Nat.zero_add _).symm)
          (D.swap_zero_right (r.succPNat.val * m.val))
        rw [D.castHom_trans, D.castHom_rfl] at hsw0
        exact hsw0
      exact haux _ hsz0
    rw [h0, D.castHom_tensor_right, D.tensor_id, D.castHom_trans,
      hsw, D.castHom_tensor_right, D.tensor_id,
      D.castHom_tensor_left, D.tensor_id, D.castHom_trans]
    have hid1 : D.id (m.val + r.succPNat.val * m.val + 0) =
        D.castHom (by rw [hszt0]) (by rw [hszt0])
          (D.id (m.val + (r.succPNat.val * m.val) + (ScalableObj.thicken r.succPNat ⟨[]⟩).size)) :=
      (D.castHom_id (by rw [hszt0])).symm
    rw [hid1, D.castHom_trans, D.castHom_comp_castHom, D.id_comp]
    exact D.castHom_id_eq _ _ rfl _
  have hin : D.interleaveD r.succPNat (ScalableObj.wire n) =
      D.castHom rfl
        (by
          simp only [ScalableObj.size_thicken, ScalableObj.size_wire]
          exact (pnat_one_add_mul r.succPNat n).symm)
        (D.id ((ScalableObj.wire n).size + ((ScalableObj.wire n).thicken r.succPNat).size)) := by
    change D.interleaveD r.succPNat ⟨n :: []⟩ = _
    rw [D.interleaveD_cons]
    have hsz0 : (ScalableObj.mk []).size = 0 := ScalableObj.size_unit
    have hszt0 : (ScalableObj.thicken r.succPNat ⟨[]⟩).size = 0 := by
      rw [ScalableObj.size_thicken, hsz0, Nat.mul_zero]
    have hsz10 : (ScalableObj.thicken (1 + r.succPNat) ⟨[]⟩).size = 0 := by
      rw [ScalableObj.size_thicken, hsz0, Nat.mul_zero]
    have h0 : D.interleaveD r.succPNat ⟨[]⟩ =
        D.castHom (by rw [hsz0, hszt0]) hsz10.symm (D.id 0) := by
      rw [D.interleaveD_nil]; exact (D.castHom_rfl _).symm
    have hsw : D.swap (ScalableObj.size ⟨[]⟩) (r.succPNat.val * n.val) =
        D.castHom (by rw [hsz0, Nat.zero_add]) (by rw [hsz0, Nat.add_zero])
          (D.id (r.succPNat.val * n.val)) := by
      have haux : ∀ s (hs : s = 0), D.swap s (r.succPNat.val * n.val) =
          D.castHom (by rw [hs, Nat.zero_add]) (by rw [hs, Nat.add_zero])
            (D.id (r.succPNat.val * n.val)) := by
        intro s hs; subst hs
        have hsw0 : D.castHom (Nat.zero_add _).symm (Nat.add_zero _).symm
            (D.castHom (Nat.zero_add _) (Nat.add_zero _) (D.swap 0 (r.succPNat.val * n.val))) =
            D.castHom (Nat.zero_add _).symm (Nat.add_zero _).symm
              (D.id (r.succPNat.val * n.val)) :=
          congrArg (D.castHom (Nat.zero_add _).symm (Nat.add_zero _).symm)
            (D.swap_zero_left (r.succPNat.val * n.val))
        rw [D.castHom_trans, D.castHom_rfl] at hsw0
        exact hsw0
      exact haux _ hsz0
    rw [h0, D.castHom_tensor_right, D.tensor_id, D.castHom_trans,
      hsw, D.castHom_tensor_right, D.tensor_id,
      D.castHom_tensor_left, D.tensor_id, D.castHom_trans]
    have hid1 : D.id (n.val + r.succPNat.val * n.val + 0) =
        D.castHom (by rw [hszt0]) (by rw [hszt0])
          (D.id (n.val + (r.succPNat.val * n.val) + (ScalableObj.thicken r.succPNat ⟨[]⟩).size)) :=
      (D.castHom_id (by rw [hszt0])).symm
    rw [hid1, D.castHom_trans, D.castHom_comp_castHom, D.id_comp]
    exact D.castHom_id_eq _ _ rfl _
  have hstep := congrArg ScalableHom.strip (thickenHom_succPNat r f)
  rw [ScalableHom.strip_cast, ScalableHom.strip_comp, ScalableHom.strip_comp,
    ScalableHom.strip_tensor, ScalableHom.strip_mk, ScalableHom.strip_mk,
    ScalableTerm.stripTerm_uninterleave, ScalableTerm.stripTerm_interleave,
    D.castHom_comp_castHom, D.castHom_comp_castHom, D.castHom_rfl] at hstep
  rw [strip_thickenHom_eq_of_eq h1r f, hstep, D.castHom_trans, D.castHom_rfl, hun, hin]
  have hidL : D.id ((ScalableObj.wire m).thicken (1 + r.succPNat)).size =
      D.castHom
        (by simp only [ScalableObj.size_thicken, ScalableObj.size_wire]
            exact (pnat_one_add_mul r.succPNat m).symm)
        (by simp only [ScalableObj.size_thicken, ScalableObj.size_wire]
            exact (pnat_one_add_mul r.succPNat m).symm)
        (D.id ((ScalableObj.wire m).size + ((ScalableObj.wire m).thicken r.succPNat).size)) :=
    (D.castHom_id _).symm
  rw [hidL, D.castHom_trans, D.castHom_comp_right, D.comp_id,
    D.castHom_comp_castHom, D.id_comp]

/-- Thickening distributes over single-wire morphisms (`main.tex:192`, `dist0 = dist1`). -/
theorem thickenHom_wire_succ {D : MonoProp.{u}} (k : ℕ+) {m n : ℕ+}
    (f : ScalableHom D (ScalableObj.wire m) (ScalableObj.wire n)) :
    thickenHom (1 + k) f =
      ScalableHom.comp
        (rewireHom D ((ScalableObj.wire m).thicken (1 + k))
          ((ScalableObj.wire m).tensor ((ScalableObj.wire m).thicken k))
          (by
            simp only [ScalableObj.size_thicken, ScalableObj.size_wire, ScalableObj.size_tensor]
            exact pnat_one_add_mul k m))
        (ScalableHom.comp (ScalableHom.tensor f (thickenHom k f))
          (rewireHom D ((ScalableObj.wire n).tensor ((ScalableObj.wire n).thicken k))
            ((ScalableObj.wire n).thicken (1 + k))
            (by
              simp only [ScalableObj.size_thicken, ScalableObj.size_wire, ScalableObj.size_tensor]
              exact (pnat_one_add_mul k n).symm))) := by
  apply strip_injective
  rw [strip_thickenHom_wire_succ, ScalableHom.strip_comp, ScalableHom.strip_comp,
    ScalableHom.strip_tensor, strip_rewireHom, strip_rewireHom]
  have hidL : D.id ((ScalableObj.wire m).thicken (1 + k)).size =
      D.castHom
        (by simp only [ScalableObj.size_thicken, ScalableObj.size_wire]
            exact (pnat_one_add_mul k m).symm)
        (by simp only [ScalableObj.size_thicken, ScalableObj.size_wire]
            exact (pnat_one_add_mul k m).symm)
        (D.id ((ScalableObj.wire m).size + ((ScalableObj.wire m).thicken k).size)) :=
    (D.castHom_id _).symm
  have hidR : D.id ((ScalableObj.wire n).tensor ((ScalableObj.wire n).thicken k)).size =
      D.castHom (by simp) (by simp)
        (D.id ((ScalableObj.wire n).size + ((ScalableObj.wire n).thicken k).size)) :=
    (D.castHom_id _).symm
  rw [hidL, hidR, D.castHom_trans, D.castHom_trans,
    D.castHom_comp_castHom, D.comp_id, D.castHom_comp_castHom, D.id_comp]

/-- Thickening of a single-wire morphism is associative: `T_l(T_k(f)) = T_{l*k}(f)`. -/
theorem thickenHom_mul_wire {D : MonoProp.{u}} (l k : ℕ+) {m n : ℕ+}
    (f : ScalableHom D (ScalableObj.wire m) (ScalableObj.wire n)) :
    ScalableHom.cast (ScalableObj.thicken_mul l k _) (ScalableObj.thicken_mul l k _)
      (thickenHom l (thickenHom k f)) = thickenHom (l * k) f := by
  have hadd : ∀ (a b : ℕ+) (g : ScalableHom D (ScalableObj.wire m) (ScalableObj.wire n)),
      ScalableHom.strip (thickenHom (a + b) g) =
        D.castHom
          (by
            rw [ScalableObj.size_thicken, ScalableObj.size_thicken, ScalableObj.size_thicken,
              ScalableObj.size_wire, PNat.add_coe, Nat.add_mul])
          (by
            rw [ScalableObj.size_thicken, ScalableObj.size_thicken, ScalableObj.size_thicken,
              ScalableObj.size_wire, PNat.add_coe, Nat.add_mul])
          (D.tensor (ScalableHom.strip (thickenHom a g))
            (ScalableHom.strip (thickenHom b g))) := by
    intro a
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, r.succPNat = a := ⟨a.natPred, succPNat_natPred a⟩
    induction r with
    | zero =>
      intro b g
      have h0b : (0 : ℕ).succPNat + b = 1 + b := rfl
      have h01 : (0 : ℕ).succPNat = 1 := rfl
      rw [strip_thickenHom_eq_of_eq h0b g, strip_thickenHom_eq_of_eq h01 g,
        strip_thickenHom_wire_succ b g, thickenHom_one, ScalableHom.strip_cast,
        D.castHom_trans, D.castHom_trans, D.castHom_tensor_left, D.castHom_trans]
    | succ r ih =>
      intro b g
      have hsum : (r + 1).succPNat + b = 1 + (r.succPNat + b) := by
        rw [succPNat_add_one r, add_assoc]
      rw [strip_thickenHom_eq_of_eq hsum g,
        strip_thickenHom_eq_of_eq (succPNat_add_one r) g,
        strip_thickenHom_wire_succ (r.succPNat + b) g,
        strip_thickenHom_wire_succ r.succPNat g,
        ih b g, D.castHom_tensor_right, D.castHom_trans, D.castHom_trans,
        D.castHom_tensor_left, D.castHom_trans,
        D.castHom_tensor_left, D.castHom_trans, ← D.tensor_assoc, D.castHom_trans]
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, r.succPNat = l := ⟨l.natPred, succPNat_natPred l⟩
  induction r with
  | zero =>
    change ScalableHom.cast (ScalableObj.thicken_mul 1 k _) (ScalableObj.thicken_mul 1 k _)
      (thickenHom 1 (thickenHom k f)) = thickenHom (1 * k) f
    rw [thickenHom_one, ScalableHom.cast_trans]
    have h1k : ∀ (p : ℕ+) (hp : p = k),
        ScalableHom.cast (congrArg (fun q ↦ (ScalableObj.wire m).thicken q) hp.symm)
          (congrArg (fun q ↦ (ScalableObj.wire n).thicken q) hp.symm) (thickenHom k f) =
          thickenHom p f := by
      intro p hp; subst hp; exact ScalableHom.cast_rfl _
    exact h1k (1 * k) (one_mul k)
  | succ r ih =>
    apply strip_injective
    have hmul : (r + 1).succPNat * k = k + r.succPNat * k := by
      apply Subtype.ext
      change (r + 1 + 1) * k.val = k.val + (r + 1) * k.val
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hih := congrArg ScalableHom.strip ih
    rw [ScalableHom.strip_cast] at hih
    have hstep := strip_thickenHom_wire_succ r.succPNat (m := k * m) (n := k * n)
      (ScalableHom.cast (ScalableObj.thicken_wire k m) (ScalableObj.thicken_wire k n)
        (thickenHom k f))
    rw [thickenHom_cast, thickenHom_cast, ScalableHom.strip_cast, ScalableHom.strip_cast,
      ScalableHom.strip_cast, D.castHom_tensor, D.castHom_trans] at hstep
    have hstep' := congrArg (D.castHom
      (congrArg (fun z ↦ (z.thicken (1 + r.succPNat)).size) (ScalableObj.thicken_wire k m).symm)
      (congrArg (fun z ↦ (z.thicken (1 + r.succPNat)).size) (ScalableObj.thicken_wire k n).symm))
      hstep
    rw [D.castHom_trans, D.castHom_rfl, D.castHom_trans] at hstep'
    rw [ScalableHom.strip_cast, strip_thickenHom_eq_of_eq (succPNat_add_one r) (thickenHom k f),
      strip_thickenHom_eq_of_eq hmul f, hstep',
      hadd k (r.succPNat * k) f, ← hih, D.castHom_tensor_right,
      D.castHom_trans, D.castHom_trans, D.castHom_trans, D.castHom_trans]

/-- `T_l(S_k(f)) = S_{l * k}(f)` on single-wire morphisms `f : 1 → 1` (`main.tex:189`). -/
theorem thickenHom_scaleHom_wire (D : MonoProp.{u}) (l k : ℕ+) (f : D.Hom 1 1) :
    ScalableHom.cast (ScalableObj.thicken_wirePow l k 1) (ScalableObj.thicken_wirePow l k 1)
      (thickenHom l (ScalableHom.scale D k f)) = ScalableHom.scale D (l * k) f := by
  have h1 := thickenHom_scale_one D k f
  have h2 := thickenHom_scale_one D (l * k) f
  rw [← h1, ← h2]
  have hmul := thickenHom_mul_wire l k (m := 1) (n := 1)
    (ScalableHom.cast (ScalableObj.wirePow_one 1) (ScalableObj.wirePow_one 1)
      (ScalableHom.scale D 1 f))
  rw [thickenHom_cast, thickenHom_cast, thickenHom_cast, ScalableHom.cast_trans] at hmul
  have hmul' := congrArg (ScalableHom.cast
    (congrArg (ScalableObj.thicken (l * k)) (ScalableObj.wirePow_one 1).symm)
    (congrArg (ScalableObj.thicken (l * k)) (ScalableObj.wirePow_one 1).symm)) hmul
  rw [ScalableHom.cast_trans, ScalableHom.cast_trans, ScalableHom.cast_rfl] at hmul'
  rw [thickenHom_cast, ScalableHom.cast_trans, ← hmul', ScalableHom.cast_trans]

end Papers.arxiv_2104_01043
