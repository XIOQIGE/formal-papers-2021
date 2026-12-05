module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. E. Beasley, "A discrete optimisation
   approach for target path planning whilst evading sensors", arXiv:2106.08826 (June 2021, rev.
   September 2021), https://arxiv.org/abs/2106.08826. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_08826.EvasionProb
public import Papers.arxiv_2106_08826.Movement

/-!
# Path Probability of Evading Detection (PED)

Formalization of the probabilistic path evasion objective (`PED`), its logarithmic linearisation,
unit-probability evasion characterization, and time-horizon monotonicity and trade-off properties
from Section 4 of J. E. Beasley, *A discrete optimisation approach for target path planning whilst
evading sensors* (`arXiv:2106.08826`, June 2021, rev. September 2021).

Over discrete positive time steps `t ∈ {1, ..., T}` and agents `a : α`, each non-target vertex
`v ≠ target` occupied by agent `a` at time `t` (`x a t (some v) = 1`) contributes the vertex
evasion factor `Q v` (typically `evasionProbAt q Ω v`). Reaching `target` or exiting to the
absorbing vertex `none` contributes factor `1`.

## Main declarations

- **Step and path evasion probabilities**: `Papers.arxiv_2106_08826.stepEvasionProb`,
  `Papers.arxiv_2106_08826.pathPED`, `Papers.arxiv_2106_08826.pathPEDOfWalk`,
  `Papers.arxiv_2106_08826.logPathPED`, `Papers.arxiv_2106_08826.sensorPathPED`,
  `Papers.arxiv_2106_08826.sensorLogPathPED`.
- **Walk equivalence and bounds**: `Papers.arxiv_2106_08826.pathPED_indicatorOfWalk`,
  `Papers.arxiv_2106_08826.pathPED_nonneg`, `Papers.arxiv_2106_08826.pathPED_le_one`,
  `Papers.arxiv_2106_08826.sensorPathPED_nonneg`,
  `Papers.arxiv_2106_08826.sensorPathPED_le_one`.
- **Logarithmic linearisation and objective equivalence**: `Papers.arxiv_2106_08826.log_pathPED`,
  `Papers.arxiv_2106_08826.pathPED_eq_exp`,
  `Papers.arxiv_2106_08826.pathPED_le_iff_logPathPED_le`,
  `Papers.arxiv_2106_08826.pathPED_lt_iff_logPathPED_lt`,
  `Papers.arxiv_2106_08826.pathPED_eq_zero_iff`,
  `Papers.arxiv_2106_08826.log_sensorPathPED`, `Papers.arxiv_2106_08826.sensorPathPED_eq_exp`.
- **Unit-PED characterization**: `Papers.arxiv_2106_08826.sensorPathPED_eq_one_of_card_lt`,
  `Papers.arxiv_2106_08826.sensorLogPathPED_eq_zero_of_card_lt`,
  `Papers.arxiv_2106_08826.sensorPathPED_eq_one_of_detect_card_lt`,
  `Papers.arxiv_2106_08826.sensorLogPathPED_eq_zero_of_detect_card_lt`.
- **Horizon extension and PED vs time trade-off**:
  `Papers.arxiv_2106_08826.extendWalk`, `Papers.arxiv_2106_08826.extendMovementVars`,
  `Papers.arxiv_2106_08826.pathPED_extendMovementVars`,
  `Papers.arxiv_2106_08826.sSup_pathPED_mono_horizon`,
  `Papers.arxiv_2106_08826.exists_extendMovement_fixedTarget_of_le`,
  `Papers.arxiv_2106_08826.sSup_pathPED_fixedTarget_mono_horizon`,
  `Papers.arxiv_2106_08826.existsUnique_target_hit_of_minTimeObj_min_of_ped_ge`.
- **Concrete witnesses**: `Papers.arxiv_2106_08826.pathGraph_three_detProb_witness`,
  `Papers.arxiv_2106_08826.pathGraph_three_unitPED_witness`,
  `Papers.arxiv_2106_08826.horizon_ped_tradeoff_witness`.

## Source correspondence

Corresponds to Section 4 (`\label{sec4}`, lines 1268–1334) of `arXiv:2106.08826`:
- Equations `\label{prob1n1}` and `\label{prob3n}`: `pathPED`, `pathPEDOfWalk`, `logPathPED`,
  `log_pathPED`, `pathPED_eq_exp`, and `pathPED_le_iff_logPathPED_le`.
- Safe-path `PED = 1` insight: `sensorPathPED_eq_one_of_card_lt`,
  `sensorPathPED_eq_one_of_detect_card_lt`, and `pathGraph_three_unitPED_witness`.
- Horizon monotonicity and PED-vs-time trade-off (`\label{fig8}`, lines 1320–1333):
  `extendMovementVars`, `pathPED_extendMovementVars`, `sSup_pathPED_mono_horizon`,
  `existsUnique_target_hit_of_minTimeObj_min_of_ped_ge`, and `horizon_ped_tradeoff_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_08826

/-! ### Step, path, and logarithmic PED definitions -/

section Definitions

variable {V α σ : Type*} {T : ℕ}

/-- One-step evasion probability contribution for agent `a` at time `t`: the product of `Q v`
over all non-target vertices `v ≠ target` where `x a t (some v) = 1`. -/
noncomputable def stepEvasionProb [Fintype V] (Q : V → ℝ) (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) (a : α) (t : Fin (T + 1)) : ℝ :=
  ∏ v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1) (Classical.decPred _)
    Finset.univ, Q v

lemma stepEvasionProb_def [Fintype V] (Q : V → ℝ) (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) (a : α) (t : Fin (T + 1)) :
    stepEvasionProb Q target x a t =
      ∏ v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1) (Classical.decPred _)
        Finset.univ, Q v := rfl

lemma stepEvasionProb_eq_prod_filter [Fintype V] [DecidableEq V] (Q : V → ℝ) (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) (a : α) (t : Fin (T + 1)) :
    stepEvasionProb Q target x a t =
      ∏ v ∈ Finset.univ.filter (fun v : V ↦ v ≠ target ∧ x a t (some v) = 1), Q v := by
  rw [stepEvasionProb_def]; congr 1; ext v; simp

/-- Path probability of evading detection (`PED`, Equation `\label{prob1n1}`): the product over
positive time steps `t ≥ 1`, agents `a`, and occupied non-target vertices `v ≠ target` of `Q v`.
-/
noncomputable def pathPED [Fintype α] [Fintype V] (Q : V → ℝ) (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) : ℝ :=
  ∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
    ∏ a : α, stepEvasionProb Q target x a t

lemma pathPED_def [Fintype α] [Fintype V] (Q : V → ℝ) (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) :
    pathPED Q target x = ∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
      ∏ a : α, stepEvasionProb Q target x a t := rfl

/-- Triple-product expansion of `pathPED` matching Equation `\label{prob1n1}` explicitly. -/
lemma pathPED_eq_triple_prod [Fintype α] [Fintype V] [DecidableEq V] (Q : V → ℝ) (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) :
    pathPED Q target x = ∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
      ∏ a : α, ∏ v ∈ Finset.univ.filter (fun v : V ↦ v ≠ target ∧ x a t (some v) = 1), Q v := by
  rw [pathPED_def]
  exact Finset.prod_congr rfl fun t _ ↦ Finset.prod_congr rfl fun a _ ↦
    stepEvasionProb_eq_prod_filter Q target x a t

/-- Walk-based formulation of `PED`: at each positive time step `t ≥ 1` and agent `a`, a real
vertex `some v` with `v ≠ target` contributes `Q v`, while `some target` and `none` contribute `1`.
-/
def pathPEDOfWalk [Fintype α] [DecidableEq V] (Q : V → ℝ) (target : V)
    (pos : α → Fin (T + 1) → Option V) : ℝ :=
  ∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
    ∏ a : α, match pos a t with | some v => if v = target then 1 else Q v | none => 1

lemma pathPEDOfWalk_def [Fintype α] [DecidableEq V] (Q : V → ℝ) (target : V)
    (pos : α → Fin (T + 1) → Option V) : pathPEDOfWalk Q target pos =
      ∏ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
        ∏ a : α, match pos a t with | some v => if v = target then 1 else Q v | none => 1 := rfl

/-- Logarithmic linearisation of `PED` (Equation `\label{prob3n}`): the sum over positive time
steps `t ≥ 1`, agents `a`, and non-target vertices `v ≠ target` of
`Real.log (Q v) * x a t (some v)`. -/
noncomputable def logPathPED [Fintype α] [Fintype V] (Q : V → ℝ) (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
    ∑ a : α, ∑ v ∈ @Finset.filter V (· ≠ target) (Classical.decPred _) Finset.univ,
      Real.log (Q v) * x a t (some v)

lemma logPathPED_def [Fintype α] [Fintype V] (Q : V → ℝ) (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) : logPathPED Q target x =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
        ∑ a : α, ∑ v ∈ @Finset.filter V (· ≠ target) (Classical.decPred _) Finset.univ,
          Real.log (Q v) * x a t (some v) := rfl

lemma logPathPED_eq_sum_filter [Fintype α] [Fintype V] [DecidableEq V] (Q : V → ℝ) (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) :
    logPathPED Q target x = ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
      ∑ a : α, ∑ v ∈ Finset.univ.filter (· ≠ target), Real.log (Q v) * x a t (some v) := by
  rw [logPathPED_def]; refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1; ext v; simp

/-- Path probability of evading detection specialized to `evasionProbAt q Ω`. -/
noncomputable def sensorPathPED [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype V]
    (q : σ → V → ℝ) (Ω : ℕ) (target : V) (x : α → Fin (T + 1) → Option V → ℝ) : ℝ :=
  pathPED (evasionProbAt q Ω) target x

lemma sensorPathPED_def [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype V]
    (q : σ → V → ℝ) (Ω : ℕ) (target : V) (x : α → Fin (T + 1) → Option V → ℝ) :
    sensorPathPED q Ω target x = pathPED (evasionProbAt q Ω) target x := rfl

/-- Logarithmic `PED` objective specialized to `evasionProbAt q Ω`. -/
noncomputable def sensorLogPathPED [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype V]
    (q : σ → V → ℝ) (Ω : ℕ) (target : V) (x : α → Fin (T + 1) → Option V → ℝ) : ℝ :=
  logPathPED (evasionProbAt q Ω) target x

lemma sensorLogPathPED_def [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype V]
    (q : σ → V → ℝ) (Ω : ℕ) (target : V) (x : α → Fin (T + 1) → Option V → ℝ) :
    sensorLogPathPED q Ω target x = logPathPED (evasionProbAt q Ω) target x := rfl

end Definitions

/-! ### Basic evaluations, walk equivalence, and `[0, 1]` bounds -/

section BasicAPI

variable {V α σ : Type*} {T : ℕ}

private lemma mem_stepFilter {V : Type*} [Fintype V] {T : ℕ} {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ} {a : α} {t : Fin (T + 1)} {v : V}
    (hv : v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1) (Classical.decPred _)
      Finset.univ) : v ≠ target ∧ x a t (some v) = 1 :=
  (@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mp hv |>.2

private lemma mem_stepFilter_mpr {V : Type*} [Fintype V] {T : ℕ} {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ} {a : α} {t : Fin (T + 1)} {v : V}
    (hv : v ≠ target ∧ x a t (some v) = 1) :
    v ∈ @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1) (Classical.decPred _)
      Finset.univ :=
  (@Finset.mem_filter V _ (Classical.decPred _) Finset.univ v).mpr ⟨Finset.mem_univ v, hv⟩

private lemma mem_neTargetFilter {V : Type*} [Fintype V] {target v : V}
    (hv : v ∈ @Finset.filter V (· ≠ target) (Classical.decPred _) Finset.univ) : v ≠ target :=
  (@Finset.mem_filter V (· ≠ target) (Classical.decPred _) Finset.univ v).mp hv |>.2

private lemma filter_pos_fin_zero : Finset.univ.filter (fun t : Fin 1 ↦ 0 < t.val) = ∅ := by
  ext t; fin_cases t; simp

private lemma walkFactor_nonneg [DecidableEq V] {Q : V → ℝ} {target : V}
    (hQ : ∀ v, v ≠ target → 0 ≤ Q v) (w : Option V) :
    0 ≤ match w with | some v => if v = target then 1 else Q v | none => 1 := by
  cases w with | none => exact zero_le_one | some v => by_cases h : v = target <;> simp [h, hQ]

private lemma walkFactor_le_one [DecidableEq V] {Q : V → ℝ} {target : V}
    (hQ : ∀ v, v ≠ target → Q v ≤ 1) (w : Option V) :
    (match w with | some v => if v = target then 1 else Q v | none => 1) ≤ 1 := by
  cases w with | none => exact le_rfl | some v => by_cases h : v = target <;> simp [h, hQ]

@[simp, grind =] lemma stepEvasionProb_const_one [Fintype V] (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) (a : α) (t : Fin (T + 1)) :
    stepEvasionProb (fun _ ↦ (1 : ℝ)) target x a t = 1 := by
  rw [stepEvasionProb_def]; exact Finset.prod_eq_one fun _ _ ↦ rfl

@[simp, grind =] lemma pathPED_const_one [Fintype α] [Fintype V] (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) : pathPED (fun _ ↦ (1 : ℝ)) target x = 1 := by
  rw [pathPED_def]
  exact Finset.prod_eq_one fun t _ ↦ Finset.prod_eq_one fun a _ ↦
    stepEvasionProb_const_one target x a t

@[simp, grind =] lemma pathPEDOfWalk_const_one [Fintype α] [DecidableEq V] (target : V)
    (pos : α → Fin (T + 1) → Option V) : pathPEDOfWalk (fun _ ↦ (1 : ℝ)) target pos = 1 := by
  rw [pathPEDOfWalk_def]
  exact Finset.prod_eq_one fun t _ ↦ Finset.prod_eq_one fun a _ ↦
    by cases pos a t with | none => rfl | some v => simp

@[simp, grind =] lemma logPathPED_const_one [Fintype α] [Fintype V] (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) : logPathPED (fun _ ↦ (1 : ℝ)) target x = 0 := by
  rw [logPathPED_def]; simp [Real.log_one]

@[simp, grind =] lemma pathPED_zero_horizon [Fintype α] [Fintype V] (Q : V → ℝ) (target : V)
    (x : α → Fin 1 → Option V → ℝ) : pathPED Q target x = 1 := by
  rw [pathPED_def, filter_pos_fin_zero, Finset.prod_empty]

@[simp, grind =] lemma pathPEDOfWalk_zero_horizon [Fintype α] [DecidableEq V] (Q : V → ℝ)
    (target : V) (pos : α → Fin 1 → Option V) : pathPEDOfWalk Q target pos = 1 := by
  rw [pathPEDOfWalk_def, filter_pos_fin_zero, Finset.prod_empty]

@[simp, grind =] lemma logPathPED_zero_horizon [Fintype α] [Fintype V] (Q : V → ℝ) (target : V)
    (x : α → Fin 1 → Option V → ℝ) : logPathPED Q target x = 0 := by
  rw [logPathPED_def, filter_pos_fin_zero, Finset.sum_empty]

@[simp, grind =] lemma sensorPathPED_zero_horizon [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype V] (q : σ → V → ℝ) (Ω : ℕ) (target : V) (x : α → Fin 1 → Option V → ℝ) :
    sensorPathPED q Ω target x = 1 := by rw [sensorPathPED_def, pathPED_zero_horizon]

@[simp, grind =] lemma sensorLogPathPED_zero_horizon [Fintype σ] [DecidableEq σ] [Fintype α]
    [Fintype V] (q : σ → V → ℝ) (Ω : ℕ) (target : V) (x : α → Fin 1 → Option V → ℝ) :
    sensorLogPathPED q Ω target x = 0 := by rw [sensorLogPathPED_def, logPathPED_zero_horizon]

lemma stepEvasionProb_eq_one_of_forall_ne [Fintype V] {Q : V → ℝ} {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ} {a : α} {t : Fin (T + 1)}
    (h : ∀ v, v ≠ target → x a t (some v) ≠ 1) : stepEvasionProb Q target x a t = 1 := by
  rw [stepEvasionProb_def]
  have hempty : @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1) (Classical.decPred _)
      Finset.univ = ∅ := by
    ext v; simp only [Finset.notMem_empty, iff_false]
    exact fun hv ↦ h v (mem_stepFilter hv).1 (mem_stepFilter hv).2
  rw [hempty, Finset.prod_empty]

lemma stepEvasionProb_eq_of_unique [Fintype V] {Q : V → ℝ} {target v : V}
    {x : α → Fin (T + 1) → Option V → ℝ} {a : α} {t : Fin (T + 1)}
    (hne : v ≠ target) (hv : x a t (some v) = 1) (hother : ∀ u, u ≠ v → x a t (some u) ≠ 1) :
    stepEvasionProb Q target x a t = Q v := by
  classical
  rw [stepEvasionProb_def]
  have hsing : @Finset.filter V (fun u ↦ u ≠ target ∧ x a t (some u) = 1) (Classical.decPred _)
      Finset.univ = {v} := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨_, hu1⟩ ↦ by_contra fun huv ↦ hother u huv hu1, fun huv ↦ huv ▸ ⟨hne, hv⟩⟩
  rw [hsing, Finset.prod_singleton]

/-- Evaluation of `stepEvasionProb` on `indicatorOfWalk pos`. -/
@[simp, grind =]
theorem stepEvasionProb_indicatorOfWalk [Fintype V] [DecidableEq V]
    (Q : V → ℝ) (target : V) (pos : α → Fin (T + 1) → Option V)
    (a : α) (t : Fin (T + 1)) :
    stepEvasionProb Q target (indicatorOfWalk pos) a t =
      match pos a t with | some v => if v = target then 1 else Q v | none => 1 := by
  cases hpos : pos a t with
  | none =>
    refine stepEvasionProb_eq_one_of_forall_ne fun v _ ↦ ?_
    rw [indicatorOfWalk_eq_zero_iff.mpr (by rw [hpos]; exact (Option.some_ne_none v).symm)]
    norm_num
  | some v =>
    by_cases hvt : v = target
    · simp only [hvt, ↓reduceIte]
      exact stepEvasionProb_eq_one_of_forall_ne fun u hut ↦ by
        rw [indicatorOfWalk_eq_zero_iff.mpr
          (by rw [hpos, hvt]; exact fun heq ↦ hut (Option.some.inj heq).symm)]
        norm_num
    · simp only [hvt, ↓reduceIte]
      refine stepEvasionProb_eq_of_unique hvt (indicatorOfWalk_eq_one_iff.mpr hpos) fun u huv ↦ ?_
      rw [indicatorOfWalk_eq_zero_iff.mpr
        (by rw [hpos]; exact fun heq ↦ huv (Option.some.inj heq).symm)]
      norm_num

/-- Exact equivalence between `pathPED` and `pathPEDOfWalk`. -/
@[simp, grind =]
theorem pathPED_indicatorOfWalk [Fintype α] [Fintype V] [DecidableEq V]
    (Q : V → ℝ) (target : V) (pos : α → Fin (T + 1) → Option V) :
    pathPED Q target (indicatorOfWalk pos) = pathPEDOfWalk Q target pos := by
  rw [pathPED_def, pathPEDOfWalk_def]
  exact Finset.prod_congr rfl fun t _ ↦ Finset.prod_congr rfl fun a _ ↦
    stepEvasionProb_indicatorOfWalk Q target pos a t

/-- Every movement-feasible `x` corresponds to a unique absorbing walk `pos` with equal `PED`. -/
theorem pathPED_eq_pathPEDOfWalk_of_feasible [Fintype α] [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {γ : α → V} (Q : V → ℝ) (target : V)
    {x : α → Fin (T + 1) → Option V → ℝ} (hfeas : IsMovementFeasible G γ T x) :
    ∃ pos, IsAbsorbingWalk G γ T pos ∧ x = indicatorOfWalk pos ∧
      pathPED Q target x = pathPEDOfWalk Q target pos := by
  obtain ⟨pos, hwalk, hx⟩ := isMovementFeasible_iff_exists_absorbingWalk.mp hfeas
  exact ⟨pos, hwalk, hx, by rw [hx, pathPED_indicatorOfWalk]⟩

/-- Evaluation of `logPathPED` on `indicatorOfWalk pos`. -/
@[simp, grind =]
theorem logPathPED_indicatorOfWalk [Fintype α] [Fintype V] [DecidableEq V]
    (Q : V → ℝ) (target : V) (pos : α → Fin (T + 1) → Option V) :
    logPathPED Q target (indicatorOfWalk pos) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∑ a : α,
        match pos a t with | some v => if v = target then 0 else Real.log (Q v) | none => 0 := by
  rw [logPathPED_eq_sum_filter]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  cases hpos : pos a t with
  | none =>
    exact Finset.sum_eq_zero fun v _ ↦ by
      rw [indicatorOfWalk_eq_zero_iff.mpr (by rw [hpos]; exact (Option.some_ne_none v).symm),
        mul_zero]
  | some v =>
    by_cases hvt : v = target
    · simp only [hvt, ↓reduceIte]
      exact Finset.sum_eq_zero fun u hu ↦ by
        rw [indicatorOfWalk_eq_zero_iff.mpr (by
          rw [hpos, hvt]; exact fun heq ↦ (Finset.mem_filter.mp hu).2 (Option.some.inj heq).symm),
          mul_zero]
    · simp only [hvt, ↓reduceIte]
      rw [Finset.sum_eq_single v
        (fun u _ huv ↦ by
          rw [indicatorOfWalk_eq_zero_iff.mpr
            (by rw [hpos]; exact fun heq ↦ huv (Option.some.inj heq).symm), mul_zero])
        (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvt⟩) hnot),
        indicatorOfWalk_eq_one_iff.mpr hpos, mul_one]

lemma stepEvasionProb_congr [Fintype V] {Q₁ Q₂ : V → ℝ} {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ} {a : α} {t : Fin (T + 1)}
    (h : ∀ v, v ≠ target → x a t (some v) = 1 → Q₁ v = Q₂ v) :
    stepEvasionProb Q₁ target x a t = stepEvasionProb Q₂ target x a t := by
  rw [stepEvasionProb_def, stepEvasionProb_def]
  exact Finset.prod_congr rfl fun v hv ↦ h v (mem_stepFilter hv).1 (mem_stepFilter hv).2

lemma pathPED_congr [Fintype α] [Fintype V] {Q₁ Q₂ : V → ℝ} {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ}
    (h : ∀ a (t : Fin (T + 1)) (v : V), 0 < t.val → v ≠ target → x a t (some v) = 1 →
      Q₁ v = Q₂ v) : pathPED Q₁ target x = pathPED Q₂ target x := by
  rw [pathPED_def, pathPED_def]
  exact Finset.prod_congr rfl fun t ht ↦ Finset.prod_congr rfl fun a _ ↦
    stepEvasionProb_congr fun v hvt hv1 ↦ h a t v (Finset.mem_filter.mp ht).2 hvt hv1

lemma stepEvasionProb_nonneg [Fintype V] {Q : V → ℝ} {target : V}
    (hQ : ∀ v, v ≠ target → 0 ≤ Q v) (x : α → Fin (T + 1) → Option V → ℝ)
    (a : α) (t : Fin (T + 1)) : 0 ≤ stepEvasionProb Q target x a t := by
  rw [stepEvasionProb_def]; exact Finset.prod_nonneg fun v hv ↦ hQ v (mem_stepFilter hv).1

lemma stepEvasionProb_le_one [Fintype V] {Q : V → ℝ} {target : V}
    (hQ : ∀ v, v ≠ target → 0 ≤ Q v ∧ Q v ≤ 1) (x : α → Fin (T + 1) → Option V → ℝ)
    (a : α) (t : Fin (T + 1)) : stepEvasionProb Q target x a t ≤ 1 := by
  rw [stepEvasionProb_def]
  exact Finset.prod_le_one₀ (fun v hv ↦ (hQ v (mem_stepFilter hv).1).1)
    (fun v hv ↦ (hQ v (mem_stepFilter hv).1).2)

lemma stepEvasionProb_pos [Fintype V] {Q : V → ℝ} {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ} {a : α} {t : Fin (T + 1)}
    (hQ : ∀ v, v ≠ target → x a t (some v) = 1 → 0 < Q v) :
    0 < stepEvasionProb Q target x a t := by
  rw [stepEvasionProb_def]
  exact Finset.prod_pos fun v hv ↦ hQ v (mem_stepFilter hv).1 (mem_stepFilter hv).2

/-- Nonnegativity of `pathPED` whenever `Q v ≥ 0` for all `v ≠ target`. -/
theorem pathPED_nonneg [Fintype α] [Fintype V] {Q : V → ℝ} {target : V}
    (hQ : ∀ v, v ≠ target → 0 ≤ Q v) (x : α → Fin (T + 1) → Option V → ℝ) :
    0 ≤ pathPED Q target x := by
  rw [pathPED_def]
  exact Finset.prod_nonneg fun t _ ↦ Finset.prod_nonneg fun a _ ↦ stepEvasionProb_nonneg hQ x a t

/-- Upper bound `pathPED ≤ 1` whenever `0 ≤ Q v ≤ 1` for all `v ≠ target`. -/
theorem pathPED_le_one [Fintype α] [Fintype V] {Q : V → ℝ} {target : V}
    (hQ : ∀ v, v ≠ target → 0 ≤ Q v ∧ Q v ≤ 1) (x : α → Fin (T + 1) → Option V → ℝ) :
    pathPED Q target x ≤ 1 := by
  rw [pathPED_def]
  exact Finset.prod_le_one₀
    (fun t _ ↦ Finset.prod_nonneg fun a _ ↦ stepEvasionProb_nonneg (fun v hv ↦ (hQ v hv).1) x a t)
    (fun t _ ↦ Finset.prod_le_one₀
      (fun a _ ↦ stepEvasionProb_nonneg (fun v hv ↦ (hQ v hv).1) x a t)
      (fun a _ ↦ stepEvasionProb_le_one hQ x a t))

theorem pathPED_mem_Icc [Fintype α] [Fintype V] {Q : V → ℝ} {target : V}
    (hQ : ∀ v, v ≠ target → 0 ≤ Q v ∧ Q v ≤ 1) (x : α → Fin (T + 1) → Option V → ℝ) :
    pathPED Q target x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pathPED_nonneg (fun v hv ↦ (hQ v hv).1) x, pathPED_le_one hQ x⟩

theorem pathPED_pos [Fintype α] [Fintype V] {Q : V → ℝ} {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ}
    (hQ : ∀ a (t : Fin (T + 1)) (v : V), 0 < t.val → v ≠ target → x a t (some v) = 1 →
      0 < Q v) : 0 < pathPED Q target x := by
  rw [pathPED_def]
  exact Finset.prod_pos fun t ht ↦ Finset.prod_pos fun a _ ↦
    stepEvasionProb_pos fun v hvt hv1 ↦ hQ a t v (Finset.mem_filter.mp ht).2 hvt hv1

theorem pathPEDOfWalk_nonneg [Fintype α] [DecidableEq V] {Q : V → ℝ} {target : V}
    (hQ : ∀ v, v ≠ target → 0 ≤ Q v) (pos : α → Fin (T + 1) → Option V) :
    0 ≤ pathPEDOfWalk Q target pos := by
  rw [pathPEDOfWalk_def]
  exact Finset.prod_nonneg fun t _ ↦ Finset.prod_nonneg fun a _ ↦ walkFactor_nonneg hQ (pos a t)

theorem pathPEDOfWalk_le_one [Fintype α] [DecidableEq V] {Q : V → ℝ} {target : V}
    (hQ : ∀ v, v ≠ target → 0 ≤ Q v ∧ Q v ≤ 1) (pos : α → Fin (T + 1) → Option V) :
    pathPEDOfWalk Q target pos ≤ 1 := by
  rw [pathPEDOfWalk_def]
  exact Finset.prod_le_one₀
    (fun t _ ↦ Finset.prod_nonneg fun a _ ↦ walkFactor_nonneg (fun v hv ↦ (hQ v hv).1) (pos a t))
    (fun t _ ↦ Finset.prod_le_one₀
      (fun a _ ↦ walkFactor_nonneg (fun v hv ↦ (hQ v hv).1) (pos a t))
      (fun a _ ↦ walkFactor_le_one (fun v hv ↦ (hQ v hv).2) (pos a t)))

/-- Monotonicity of `pathPED` in the vertex evasion probabilities `Q`. -/
theorem pathPED_le_pathPED [Fintype α] [Fintype V] {Q₁ Q₂ : V → ℝ} {target : V}
    (hQ : ∀ v, v ≠ target → 0 ≤ Q₁ v ∧ Q₁ v ≤ Q₂ v) (x : α → Fin (T + 1) → Option V → ℝ) :
    pathPED Q₁ target x ≤ pathPED Q₂ target x := by
  rw [pathPED_def, pathPED_def]
  refine Finset.prod_le_prod₀ (fun t _ ↦ Finset.prod_nonneg fun a _ ↦
      stepEvasionProb_nonneg (fun v hv ↦ (hQ v hv).1) x a t) fun t _ ↦
    Finset.prod_le_prod₀ (fun a _ ↦ stepEvasionProb_nonneg (fun v hv ↦ (hQ v hv).1) x a t)
      fun a _ ↦ ?_
  rw [stepEvasionProb_def, stepEvasionProb_def]
  exact Finset.prod_le_prod₀ (fun v hv ↦ (hQ v (mem_stepFilter hv).1).1)
    (fun v hv ↦ (hQ v (mem_stepFilter hv).1).2)

/-- Nonnegativity of `sensorPathPED` under valid miss probabilities. -/
theorem sensorPathPED_nonneg [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype V]
    {q : σ → V → ℝ} (hq : IsValidMissProb q) (Ω : ℕ) (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) : 0 ≤ sensorPathPED q Ω target x := by
  rw [sensorPathPED_def]; exact pathPED_nonneg (fun v _ ↦ evasionProbAt_nonneg hq Ω v) x

/-- Upper bound `sensorPathPED ≤ 1` under valid miss probabilities. -/
theorem sensorPathPED_le_one [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype V]
    {q : σ → V → ℝ} (hq : IsValidMissProb q) (Ω : ℕ) (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) : sensorPathPED q Ω target x ≤ 1 := by
  rw [sensorPathPED_def]
  exact pathPED_le_one (fun v _ ↦ ⟨evasionProbAt_nonneg hq Ω v, evasionProbAt_le_one hq Ω v⟩) x

/-- Monotonicity of `sensorPathPED` with respect to the detection threshold `Ω`. -/
theorem sensorPathPED_le_of_omega_le [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype V]
    {q : σ → V → ℝ} (hq : IsValidMissProb q) {Ω₁ Ω₂ : ℕ} (hΩ : Ω₁ ≤ Ω₂) (target : V)
    (x : α → Fin (T + 1) → Option V → ℝ) :
    sensorPathPED q Ω₁ target x ≤ sensorPathPED q Ω₂ target x := by
  rw [sensorPathPED_def, sensorPathPED_def]
  exact pathPED_le_pathPED
    (fun v _ ↦ ⟨evasionProbAt_nonneg hq Ω₁ v, evasionProbAt_le_of_omega_le hq hΩ v⟩) x

/-- Monotonicity of `sensorPathPED` with respect to miss probabilities `q` (confusion dominance).
-/
theorem sensorPathPED_le_of_missProb_le [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype V]
    {q q' : σ → V → ℝ} (hq : IsValidMissProb q) (hq' : IsValidMissProb q') (target : V)
    (hle : ∀ s v, v ≠ target → q s v ≤ q' s v) (Ω : ℕ)
    (x : α → Fin (T + 1) → Option V → ℝ) :
    sensorPathPED q Ω target x ≤ sensorPathPED q' Ω target x := by
  rw [sensorPathPED_def, sensorPathPED_def]
  exact pathPED_le_pathPED (fun v hv ↦ ⟨evasionProbAt_nonneg hq Ω v,
    evasionProbAt_le_of_missProb_le hq hq' (fun s ↦ hle s v hv) Ω⟩) x

/-- Under `0 < Q v ≤ 1` and nonnegative movement variables, `logPathPED Q target x ≤ 0`. -/
theorem logPathPED_nonpos [Fintype α] [Fintype V] {Q : V → ℝ} {target : V}
    (hQ : ∀ v, v ≠ target → 0 < Q v ∧ Q v ≤ 1) {x : α → Fin (T + 1) → Option V → ℝ}
    (hx : ∀ a t v, 0 < t.val → v ≠ target → 0 ≤ x a t (some v)) : logPathPED Q target x ≤ 0 := by
  rw [logPathPED_def]
  refine Finset.sum_nonpos fun t ht ↦ Finset.sum_nonpos fun a _ ↦ Finset.sum_nonpos fun v hv ↦ ?_
  have hvt := mem_neTargetFilter hv
  exact mul_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (hQ v hvt).1.le (hQ v hvt).2)
    (hx a t v (Finset.mem_filter.mp ht).2 hvt)

end BasicAPI

/-! ### Logarithmic linearisation and zero-probability edge case -/

section LogLinearisation

variable {V α σ : Type*} {T : ℕ}

/-- Logarithmic linearisation of one step factor `stepEvasionProb` under binary occupancy. -/
theorem log_stepEvasionProb [Fintype V] {Q : V → ℝ} {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ} {a : α} {t : Fin (T + 1)}
    (hbin : ∀ v, v ≠ target → Optimization.IsBinary (x a t (some v)))
    (hpos : ∀ v, v ≠ target → x a t (some v) = 1 → 0 < Q v) :
    Real.log (stepEvasionProb Q target x a t) =
      ∑ v ∈ @Finset.filter V (· ≠ target) (Classical.decPred _) Finset.univ,
        Real.log (Q v) * x a t (some v) := by
  classical
  have hs₁ :
      @Finset.filter V (fun v ↦ v ≠ target ∧ x a t (some v) = 1) (Classical.decPred _)
        Finset.univ =
      (Finset.univ.filter (· ≠ target)).filter (fun v ↦ x a t (some v) = 1) := by
    ext v; rw [@Finset.mem_filter V _ (Classical.decPred _), Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
  have hs₂ :
      @Finset.filter V (· ≠ target) (Classical.decPred _) Finset.univ =
        Finset.univ.filter (· ≠ target) := by
    ext v; rw [@Finset.mem_filter V _ (Classical.decPred _), Finset.mem_filter]
  rw [stepEvasionProb_def, hs₁, hs₂, Real.log_prod]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rcases hbin v (Finset.mem_filter.mp hv).2 with h0 | h1
    · simp [h0]
    · simp [h1]
  · intro v hv; rw [Finset.mem_filter] at hv; exact (hpos v (Finset.mem_filter.mp hv.1).2 hv.2).ne'

/-- Logarithmic linearisation of `pathPED` (`\label{prob1n1}` → `\label{prob3n}`) for binary
movement variables with positive evasion probabilities at occupied non-target vertices. -/
theorem log_pathPED_of_binary [Fintype α] [Fintype V] {Q : V → ℝ} {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ} (hbin : IsBinaryMovementVars x)
    (hpos : ∀ a (t : Fin (T + 1)) (v : V), 0 < t.val → v ≠ target → x a t (some v) = 1 →
      0 < Q v) : Real.log (pathPED Q target x) = logPathPED Q target x := by
  rw [pathPED_def, logPathPED_def]
  have hstep : ∀ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val), ∀ a : α,
      stepEvasionProb Q target x a t ≠ 0 := fun t ht a ↦
    (stepEvasionProb_pos fun v hvt hv1 ↦ hpos a t v (Finset.mem_filter.mp ht).2 hvt hv1).ne'
  rw [Real.log_prod fun t ht ↦ (Finset.prod_pos fun a _ ↦
    stepEvasionProb_pos fun v hvt hv1 ↦ hpos a t v (Finset.mem_filter.mp ht).2 hvt hv1).ne']
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Real.log_prod fun a _ ↦ hstep t ht a]
  exact Finset.sum_congr rfl fun a _ ↦ log_stepEvasionProb (fun v _ ↦ hbin a t (some v))
    (fun v hvt hv1 ↦ hpos a t v (Finset.mem_filter.mp ht).2 hvt hv1)

/-- Exponential recovery of `pathPED` from `logPathPED` for binary movement variables. -/
theorem pathPED_eq_exp_of_binary [Fintype α] [Fintype V] {Q : V → ℝ} {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ} (hbin : IsBinaryMovementVars x)
    (hpos : ∀ a (t : Fin (T + 1)) (v : V), 0 < t.val → v ≠ target → x a t (some v) = 1 →
      0 < Q v) : pathPED Q target x = Real.exp (logPathPED Q target x) := by
  rw [← log_pathPED_of_binary hbin hpos, Real.exp_log (pathPED_pos hpos)]

/-- Exact logarithmic linearisation (Equations `\label{prob1n1}` and `\label{prob3n}`): under
`IsMovementFeasible G γ T x` and `∀ v ≠ target, 0 < Q v`, `Real.log (pathPED Q target x)` equals
`logPathPED Q target x`. -/
theorem log_pathPED [Fintype α] [Fintype V] {G : SimpleGraph V} {γ : α → V}
    {Q : V → ℝ} {target : V} {x : α → Fin (T + 1) → Option V → ℝ}
    (hfeas : IsMovementFeasible G γ T x) (hpos : ∀ v, v ≠ target → 0 < Q v) :
    Real.log (pathPED Q target x) = logPathPED Q target x :=
  log_pathPED_of_binary hfeas.binary fun _ _ v _ hvt _ ↦ hpos v hvt

/-- Exponential form of Equation `\label{prob1n1}` ↔ Equation `\label{prob3n}` under
`IsMovementFeasible G γ T x` and `∀ v ≠ target, 0 < Q v`. -/
theorem pathPED_eq_exp [Fintype α] [Fintype V] {G : SimpleGraph V} {γ : α → V}
    {Q : V → ℝ} {target : V} {x : α → Fin (T + 1) → Option V → ℝ}
    (hfeas : IsMovementFeasible G γ T x) (hpos : ∀ v, v ≠ target → 0 < Q v) :
    pathPED Q target x = Real.exp (logPathPED Q target x) :=
  pathPED_eq_exp_of_binary hfeas.binary fun _ _ v _ hvt _ ↦ hpos v hvt

/-- Equivalence of maximization objectives (`pathPED` vs `logPathPED`, non-strict). -/
theorem pathPED_le_iff_logPathPED_le [Fintype α] [Fintype V] {G : SimpleGraph V} {γ : α → V}
    {Q : V → ℝ} {target : V} {x y : α → Fin (T + 1) → Option V → ℝ}
    (hx : IsMovementFeasible G γ T x) (hy : IsMovementFeasible G γ T y)
    (hpos : ∀ v, v ≠ target → 0 < Q v) :
    pathPED Q target x ≤ pathPED Q target y ↔ logPathPED Q target x ≤ logPathPED Q target y := by
  rw [pathPED_eq_exp hx hpos, pathPED_eq_exp hy hpos, Real.exp_le_exp]

/-- Strict equivalence of maximization objectives (`pathPED` vs `logPathPED`). -/
theorem pathPED_lt_iff_logPathPED_lt [Fintype α] [Fintype V] {G : SimpleGraph V} {γ : α → V}
    {Q : V → ℝ} {target : V} {x y : α → Fin (T + 1) → Option V → ℝ}
    (hx : IsMovementFeasible G γ T x) (hy : IsMovementFeasible G γ T y)
    (hpos : ∀ v, v ≠ target → 0 < Q v) :
    pathPED Q target x < pathPED Q target y ↔ logPathPED Q target x < logPathPED Q target y := by
  rw [pathPED_eq_exp hx hpos, pathPED_eq_exp hy hpos, Real.exp_lt_exp]

/-- Specialized log-linearisation for `sensorPathPED` and `sensorLogPathPED`. -/
theorem log_sensorPathPED [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype V]
    {G : SimpleGraph V} {γ : α → V} {q : σ → V → ℝ} (hq : IsValidMissProb q)
    {Ω : ℕ} (hΩ : 1 ≤ Ω) (target : V) {x : α → Fin (T + 1) → Option V → ℝ}
    (hfeas : IsMovementFeasible G γ T x) (hpos : ∀ v, v ≠ target → ∀ s : σ, 0 < q s v) :
    Real.log (sensorPathPED q Ω target x) = sensorLogPathPED q Ω target x := by
  rw [sensorPathPED_def, sensorLogPathPED_def]
  exact log_pathPED hfeas fun v hvt ↦ evasionProbAt_pos_of_pos hq hΩ (hpos v hvt)

/-- Specialized exponential recovery for `sensorPathPED` and `sensorLogPathPED`. -/
theorem sensorPathPED_eq_exp [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype V]
    {G : SimpleGraph V} {γ : α → V} {q : σ → V → ℝ} (hq : IsValidMissProb q)
    {Ω : ℕ} (hΩ : 1 ≤ Ω) (target : V) {x : α → Fin (T + 1) → Option V → ℝ}
    (hfeas : IsMovementFeasible G γ T x) (hpos : ∀ v, v ≠ target → ∀ s : σ, 0 < q s v) :
    sensorPathPED q Ω target x = Real.exp (sensorLogPathPED q Ω target x) := by
  rw [sensorPathPED_def, sensorLogPathPED_def]
  exact pathPED_eq_exp hfeas fun v hvt ↦ evasionProbAt_pos_of_pos hq hΩ (hpos v hvt)

/-- Equivalence of `sensorPathPED` and `sensorLogPathPED` maximization objectives. -/
theorem sensorPathPED_le_iff_sensorLogPathPED_le [Fintype σ] [DecidableEq σ]
    [Fintype α] [Fintype V] {G : SimpleGraph V} {γ : α → V} {q : σ → V → ℝ}
    (hq : IsValidMissProb q) {Ω : ℕ} (hΩ : 1 ≤ Ω) (target : V)
    {x y : α → Fin (T + 1) → Option V → ℝ}
    (hx : IsMovementFeasible G γ T x) (hy : IsMovementFeasible G γ T y)
    (hpos : ∀ v, v ≠ target → ∀ s : σ, 0 < q s v) :
    sensorPathPED q Ω target x ≤ sensorPathPED q Ω target y ↔
      sensorLogPathPED q Ω target x ≤ sensorLogPathPED q Ω target y := by
  rw [sensorPathPED_def, sensorPathPED_def, sensorLogPathPED_def, sensorLogPathPED_def]
  exact pathPED_le_iff_logPathPED_le hx hy fun v hvt ↦ evasionProbAt_pos_of_pos hq hΩ (hpos v hvt)

/-- Zero-evasion edge case for `stepEvasionProb`. -/
theorem stepEvasionProb_eq_zero_of_eq_zero [Fintype V] {Q : V → ℝ} {target v : V}
    {x : α → Fin (T + 1) → Option V → ℝ} {a : α} {t : Fin (T + 1)}
    (hv : v ≠ target) (hx1 : x a t (some v) = 1) (hQ0 : Q v = 0) :
    stepEvasionProb Q target x a t = 0 := by
  rw [stepEvasionProb_def]; exact Finset.prod_eq_zero (mem_stepFilter_mpr ⟨hv, hx1⟩) hQ0

/-- Zero-evasion edge case for `pathPED`: if some active `(a, t, v)` with `0 < t.val`,
`v ≠ target`, and `x a t (some v) = 1` has `Q v = 0`, then `pathPED Q target x = 0`. -/
theorem pathPED_eq_zero_of_eq_zero [Fintype α] [Fintype V] {Q : V → ℝ} {target v : V}
    {x : α → Fin (T + 1) → Option V → ℝ} {a : α} {t : Fin (T + 1)}
    (htpos : 0 < t.val) (hv : v ≠ target) (hx1 : x a t (some v) = 1) (hQ0 : Q v = 0) :
    pathPED Q target x = 0 := by
  rw [pathPED_def]
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htpos⟩)
    (Finset.prod_eq_zero (Finset.mem_univ a) (stepEvasionProb_eq_zero_of_eq_zero hv hx1 hQ0))

/-- Exact characterization of `pathPED Q target x = 0`. -/
theorem pathPED_eq_zero_iff [Fintype α] [Fintype V] {Q : V → ℝ} {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ} :
    pathPED Q target x = 0 ↔
      ∃ t : Fin (T + 1), 0 < t.val ∧ ∃ a : α, ∃ v : V,
        v ≠ target ∧ x a t (some v) = 1 ∧ Q v = 0 := by
  rw [pathPED_def, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨t, ht, ha_prod⟩
    rw [Finset.prod_eq_zero_iff] at ha_prod; rcases ha_prod with ⟨a, _, hv_prod⟩
    rw [stepEvasionProb_def, Finset.prod_eq_zero_iff] at hv_prod
    rcases hv_prod with ⟨v, hv, hQ0⟩
    exact ⟨t, (Finset.mem_filter.mp ht).2, a, v,
      (mem_stepFilter hv).1, (mem_stepFilter hv).2, hQ0⟩
  · rintro ⟨t, htpos, a, v, hvt, hx1, hQ0⟩
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, htpos⟩, ?_⟩
    rw [Finset.prod_eq_zero_iff]
    exact ⟨a, Finset.mem_univ a, stepEvasionProb_eq_zero_of_eq_zero hvt hx1 hQ0⟩

/-- At detection threshold `Ω = 0`, visiting any non-target vertex at `t ≥ 1` forces
`sensorPathPED q 0 target x = 0`. -/
theorem sensorPathPED_eq_zero_of_omega_zero [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype V]
    (q : σ → V → ℝ) {target v : V} {x : α → Fin (T + 1) → Option V → ℝ}
    {a : α} {t : Fin (T + 1)} (htpos : 0 < t.val) (hv : v ≠ target) (hx1 : x a t (some v) = 1) :
    sensorPathPED q 0 target x = 0 := by
  rw [sensorPathPED_def]; exact pathPED_eq_zero_of_eq_zero htpos hv hx1 (evasionProbAt_zero q v)

end LogLinearisation

/-! ### Unit-PED characterization (`PED = 1`, Figure 7 insight) -/

section UnitPED

variable {V α σ : Type*} {T : ℕ}

/-- If every non-target vertex visited at `t ≥ 1` has `Q v = 1`, then `pathPED Q target x = 1`. -/
theorem pathPED_eq_one_of_visited [Fintype α] [Fintype V] {Q : V → ℝ} {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ}
    (hvisit : ∀ a (t : Fin (T + 1)) (v : V), 0 < t.val → v ≠ target → x a t (some v) = 1 →
      Q v = 1) : pathPED Q target x = 1 := by
  rw [pathPED_congr (Q₂ := fun _ ↦ (1 : ℝ)) hvisit, pathPED_const_one]

/-- If `x` is binary and every non-target vertex visited at `t ≥ 1` has `Q v = 1`, then
`logPathPED Q target x = 0`. -/
theorem logPathPED_eq_zero_of_visited [Fintype α] [Fintype V] {Q : V → ℝ} {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ} (hbin : IsBinaryMovementVars x)
    (hvisit : ∀ a (t : Fin (T + 1)) (v : V), 0 < t.val → v ≠ target → x a t (some v) = 1 →
      Q v = 1) : logPathPED Q target x = 0 := by
  rw [logPathPED_def]
  refine Finset.sum_eq_zero fun t ht ↦ Finset.sum_eq_zero fun a _ ↦
    Finset.sum_eq_zero fun v hv ↦ ?_
  rcases hbin a t (some v) with hx0 | hx1
  · rw [hx0, mul_zero]
  · rw [hvisit a t v (Finset.mem_filter.mp ht).2 (mem_neTargetFilter hv) hx1,
      Real.log_one, zero_mul]

/-- Unit-PED theorem (Figure `\label{fig7}` insight): under valid miss probabilities, if every
non-target vertex `v ≠ target` visited by an agent at `t ≥ 1` has strictly fewer than `Ω` sensors
with `q s v < 1`, then `sensorPathPED q Ω target x = 1`. -/
theorem sensorPathPED_eq_one_of_card_lt [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype V]
    {q : σ → V → ℝ} (hq : IsValidMissProb q) {Ω : ℕ} {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ}
    (hcard : ∀ a (t : Fin (T + 1)) (v : V), 0 < t.val → v ≠ target → x a t (some v) = 1 →
      (Finset.univ.filter (fun s : σ ↦ q s v < 1)).card < Ω) :
    sensorPathPED q Ω target x = 1 := by
  rw [sensorPathPED_def]
  exact pathPED_eq_one_of_visited fun a t v htpos hvt hx1 ↦
    evasionProbAt_eq_one_of_card_lt hq (hcard a t v htpos hvt hx1)

/-- Logarithmic counterpart of `sensorPathPED_eq_one_of_card_lt`. -/
theorem sensorLogPathPED_eq_zero_of_card_lt [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype V]
    {q : σ → V → ℝ} (hq : IsValidMissProb q) {Ω : ℕ} {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ} (hbin : IsBinaryMovementVars x)
    (hcard : ∀ a (t : Fin (T + 1)) (v : V), 0 < t.val → v ≠ target → x a t (some v) = 1 →
      (Finset.univ.filter (fun s : σ ↦ q s v < 1)).card < Ω) :
    sensorLogPathPED q Ω target x = 0 := by
  rw [sensorLogPathPED_def]
  exact logPathPED_eq_zero_of_visited hbin fun a t v htpos hvt hx1 ↦
    evasionProbAt_eq_one_of_card_lt hq (hcard a t v htpos hvt hx1)

/-- Detection-range version of unit-PED (Figure `\label{fig7}` insight): when
`IsOutsideDetectRange d q` and every non-target vertex visited at `t ≥ 1` lies within normal
detection range (`d s v = true`) of strictly fewer than `Ω` sensors,
`sensorPathPED q Ω target x = 1`. -/
theorem sensorPathPED_eq_one_of_detect_card_lt [Fintype σ] [DecidableEq σ] [Fintype α] [Fintype V]
    {d : σ → V → Bool} {q : σ → V → ℝ} (hq : IsValidMissProb q) (hd : IsOutsideDetectRange d q)
    {Ω : ℕ} {target : V} {x : α → Fin (T + 1) → Option V → ℝ}
    (hcard : ∀ a (t : Fin (T + 1)) (v : V), 0 < t.val → v ≠ target → x a t (some v) = 1 →
      (Finset.univ.filter (fun s : σ ↦ d s v = true)).card < Ω) :
    sensorPathPED q Ω target x = 1 := by
  rw [sensorPathPED_def]
  exact pathPED_eq_one_of_visited fun a t v htpos hvt hx1 ↦
    evasionProbAt_eq_one_of_detect_card_lt hq hd (hcard a t v htpos hvt hx1)

/-- Detection-range version of zero log-PED under binary movement variables. -/
theorem sensorLogPathPED_eq_zero_of_detect_card_lt [Fintype σ] [DecidableEq σ]
    [Fintype α] [Fintype V] {d : σ → V → Bool} {q : σ → V → ℝ}
    (hq : IsValidMissProb q) (hd : IsOutsideDetectRange d q) {Ω : ℕ} {target : V}
    {x : α → Fin (T + 1) → Option V → ℝ} (hbin : IsBinaryMovementVars x)
    (hcard : ∀ a (t : Fin (T + 1)) (v : V), 0 < t.val → v ≠ target → x a t (some v) = 1 →
      (Finset.univ.filter (fun s : σ ↦ d s v = true)).card < Ω) :
    sensorLogPathPED q Ω target x = 0 := by
  rw [sensorLogPathPED_def]
  exact logPathPED_eq_zero_of_visited hbin fun a t v htpos hvt hx1 ↦
    evasionProbAt_eq_one_of_detect_card_lt hq hd (hcard a t v htpos hvt hx1)

end UnitPED

/-! ### Horizon extension, PED monotonicity in `T`, and minimum-time trade-off -/

section HorizonTradeoff

variable {V α : Type*}

private lemma castSucc_le_of_succ_le {T₁ T₂ : ℕ} {t : Fin T₂} (h : t.succ.val ≤ T₁) :
    t.castSucc.val ≤ T₁ := by simp only [Fin.val_castSucc]; simp only [Fin.val_succ] at h; omega

private lemma val_lt_of_succ_le {T₁ T₂ : ℕ} {t : Fin T₂} (h : t.succ.val ≤ T₁) : t.val < T₁ := by
  simp only [Fin.val_succ] at h; omega

/-- Extending an agent walk from horizon `T₁` to `T₂ ≥ T₁` by transitioning to and remaining at
the absorbing vertex `none` (`0`) for all times `t > T₁`. -/
def extendWalk {T₁ T₂ : ℕ} (_ : T₁ ≤ T₂) (pos : α → Fin (T₁ + 1) → Option V) :
    α → Fin (T₂ + 1) → Option V :=
  fun a t ↦ if h : t.val ≤ T₁ then pos a ⟨t.val, Nat.lt_succ_of_le h⟩ else none

lemma extendWalk_def {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) (pos : α → Fin (T₁ + 1) → Option V) :
    extendWalk hT pos =
      fun a t ↦ if h : t.val ≤ T₁ then pos a ⟨t.val, Nat.lt_succ_of_le h⟩ else none := rfl

@[simp, grind =] lemma extendWalk_apply_le {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂)
    (pos : α → Fin (T₁ + 1) → Option V) (a : α) {t : Fin (T₂ + 1)} (ht : t.val ≤ T₁) :
    extendWalk hT pos a t = pos a ⟨t.val, Nat.lt_succ_of_le ht⟩ := dite_eq_left ht

@[simp, grind =] lemma extendWalk_apply_gt {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂)
    (pos : α → Fin (T₁ + 1) → Option V) (a : α) {t : Fin (T₂ + 1)} (ht : T₁ < t.val) :
    extendWalk hT pos a t = none := dite_eq_right (not_le_of_gt ht)

/-- Extending movement variables `x` from horizon `T₁` to `T₂ ≥ T₁` by placing every agent at the
absorbing vertex `none` (`0`) for all times `t > T₁`. -/
def extendMovementVars {T₁ T₂ : ℕ} (_ : T₁ ≤ T₂)
    (x : α → Fin (T₁ + 1) → Option V → ℝ) : α → Fin (T₂ + 1) → Option V → ℝ :=
  fun a t w ↦
    if h : t.val ≤ T₁ then x a ⟨t.val, Nat.lt_succ_of_le h⟩ w
    else match w with | none => 1 | some _ => 0

lemma extendMovementVars_def {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) (x : α → Fin (T₁ + 1) → Option V → ℝ) :
    extendMovementVars hT x = fun a t w ↦ if h : t.val ≤ T₁ then
      x a ⟨t.val, Nat.lt_succ_of_le h⟩ w else match w with | none => 1 | some _ => 0 := rfl

@[simp, grind =] lemma extendMovementVars_apply_le {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂)
    (x : α → Fin (T₁ + 1) → Option V → ℝ) (a : α) {t : Fin (T₂ + 1)} (ht : t.val ≤ T₁)
    (w : Option V) : extendMovementVars hT x a t w = x a ⟨t.val, Nat.lt_succ_of_le ht⟩ w :=
  dite_eq_left ht

@[simp, grind =] lemma extendMovementVars_apply_gt_none {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂)
    (x : α → Fin (T₁ + 1) → Option V → ℝ) (a : α) {t : Fin (T₂ + 1)} (ht : T₁ < t.val) :
    extendMovementVars hT x a t none = 1 := dite_eq_right (not_le_of_gt ht)

@[simp, grind =] lemma extendMovementVars_apply_gt_some {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂)
    (x : α → Fin (T₁ + 1) → Option V → ℝ) (a : α) {t : Fin (T₂ + 1)} (ht : T₁ < t.val) (v : V) :
    extendMovementVars hT x a t (some v) = 0 := dite_eq_right (not_le_of_gt ht)

private lemma extendMovementVars_castLE {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂)
    (x : α → Fin (T₁ + 1) → Option V → ℝ) (a : α) (t : Fin (T₁ + 1)) (w : Option V) :
    extendMovementVars hT x a (t.castLE (Nat.succ_le_succ hT)) w = x a t w := by
  have hle : (t.castLE (Nat.succ_le_succ hT)).val ≤ T₁ := by
    simpa [Fin.val_castLE] using Nat.lt_succ_iff.mp t.isLt
  rw [extendMovementVars_apply_le hT x a hle w]; rfl

/-- `extendMovementVars` commutes with `indicatorOfWalk`. -/
@[simp, grind =]
theorem extendMovementVars_indicatorOfWalk [DecidableEq V] {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂)
    (pos : α → Fin (T₁ + 1) → Option V) :
    extendMovementVars hT (indicatorOfWalk pos) = indicatorOfWalk (extendWalk hT pos) := by
  funext a t w
  by_cases ht : t.val ≤ T₁
  · rw [extendMovementVars_apply_le hT _ a ht w, indicatorOfWalk_apply, indicatorOfWalk_apply,
      extendWalk_apply_le hT pos a ht]
  · have hgt : T₁ < t.val := lt_of_not_ge ht
    rw [indicatorOfWalk_apply, extendWalk_apply_gt hT pos a hgt]
    cases w with | none => simp [hgt] | some _ => simp [hgt]

/-- Extending an absorbing walk by `none` preserves `IsAbsorbingWalk`. -/
theorem isAbsorbingWalk_extendWalk {G : SimpleGraph V} {γ : α → V} {T₁ T₂ : ℕ}
    (hT : T₁ ≤ T₂) {pos : α → Fin (T₁ + 1) → Option V}
    (hwalk : IsAbsorbingWalk G γ T₁ pos) : IsAbsorbingWalk G γ T₂ (extendWalk hT pos) := by
  rw [isAbsorbingWalk_iff]
  refine ⟨fun a ↦ by rw [extendWalk_apply_le hT pos a (Nat.zero_le T₁)]; exact hwalk.init a,
    fun a t ↦ ?_⟩
  by_cases hsucc : t.succ.val ≤ T₁
  · rw [extendWalk_apply_le hT pos a (castSucc_le_of_succ_le hsucc),
      extendWalk_apply_le hT pos a hsucc]
    exact hwalk.step a ⟨t.val, val_lt_of_succ_le hsucc⟩
  · rw [extendWalk_apply_gt hT pos a (lt_of_not_ge hsucc)]
    cases extendWalk hT pos a t.castSucc <;> simp

lemma isBinaryMovementVars_extendMovementVars {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂)
    {x : α → Fin (T₁ + 1) → Option V → ℝ} (hbin : IsBinaryMovementVars x) :
    IsBinaryMovementVars (extendMovementVars hT x) := by
  rw [isBinaryMovementVars_iff]; intro a t w
  by_cases ht : t.val ≤ T₁
  · rw [extendMovementVars_apply_le hT x a ht w]; exact hbin a ⟨t.val, Nat.lt_succ_of_le ht⟩ w
  · have hgt : T₁ < t.val := lt_of_not_ge ht
    cases w with
    | none => rw [extendMovementVars_apply_gt_none hT x a hgt]; exact Optimization.isBinary_one
    | some v => rw [extendMovementVars_apply_gt_some hT x a hgt v]; exact Optimization.isBinary_zero

lemma satisfiesPosSum_extendMovementVars [Fintype V] {γ : α → V} {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂)
    {x : α → Fin (T₁ + 1) → Option V → ℝ} (hsum : SatisfiesPosSum x)
    (hinit : SatisfiesInitPos γ x) : SatisfiesPosSum (extendMovementVars hT x) := by
  rw [satisfiesPosSum_iff]; intro a t _
  by_cases ht : t.val ≤ T₁
  · simp_rw [fun w ↦ extendMovementVars_apply_le hT x a ht w]
    exact hsum.sum_eq_one_all hinit a ⟨t.val, Nat.lt_succ_of_le ht⟩
  · have hgt : T₁ < t.val := lt_of_not_ge ht
    rw [Fintype.sum_option, extendMovementVars_apply_gt_none hT x a hgt,
      Finset.sum_eq_zero (fun v _ ↦ extendMovementVars_apply_gt_some hT x a hgt v), add_zero]

lemma satisfiesStepIn_extendMovementVars [Fintype V] {G : SimpleGraph V} {T₁ T₂ : ℕ}
    (hT : T₁ ≤ T₂) {x : α → Fin (T₁ + 1) → Option V → ℝ}
    (hbin : IsBinaryMovementVars x) (hin : SatisfiesStepIn G x) :
    SatisfiesStepIn G (extendMovementVars hT x) := by
  classical
  rw [satisfiesStepIn_iff_filter]; intro a v t
  by_cases hsucc : t.succ.val ≤ T₁
  · have hcast := castSucc_le_of_succ_le hsucc
    rw [extendMovementVars_apply_le hT x a hsucc (some v),
      extendMovementVars_apply_le hT x a hcast (some v),
      Finset.sum_congr rfl fun k _ ↦ extendMovementVars_apply_le hT x a hcast (some k)]
    exact (satisfiesStepIn_iff_filter.mp hin) a v ⟨t.val, val_lt_of_succ_le hsucc⟩
  · rw [extendMovementVars_apply_gt_some hT x a (lt_of_not_ge hsucc) v]
    have hbin2 := isBinaryMovementVars_extendMovementVars hT hbin
    exact add_nonneg (hbin2 a t.castSucc (some v)).nonneg
      (Finset.sum_nonneg fun k _ ↦ (hbin2 a t.castSucc (some k)).nonneg)

lemma satisfiesInitPos_extendMovementVars {γ : α → V} {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂)
    {x : α → Fin (T₁ + 1) → Option V → ℝ} (hinit : SatisfiesInitPos γ x) :
    SatisfiesInitPos γ (extendMovementVars hT x) := by
  rw [satisfiesInitPos_iff]
  have h0 : (0 : Fin (T₂ + 1)).val ≤ T₁ := Nat.zero_le T₁
  exact ⟨fun a ↦ by rw [extendMovementVars_apply_le hT x a h0]; exact hinit.1 a,
    fun a w hw ↦ by rw [extendMovementVars_apply_le hT x a h0]; exact hinit.2 a w hw⟩

/-- Extending movement variables by `none` preserves `IsMovementFeasible`. -/
theorem isMovementFeasible_extendMovementVars [Fintype V] {G : SimpleGraph V} {γ : α → V}
    {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) {x : α → Fin (T₁ + 1) → Option V → ℝ}
    (hfeas : IsMovementFeasible G γ T₁ x) :
    IsMovementFeasible G γ T₂ (extendMovementVars hT x) :=
  isMovementFeasible_of_minimal (isBinaryMovementVars_extendMovementVars hT hfeas.binary)
    (satisfiesPosSum_extendMovementVars hT hfeas.posSum hfeas.initPos)
    (satisfiesStepIn_extendMovementVars hT hfeas.binary hfeas.stepIn)
    (satisfiesInitPos_extendMovementVars hT hfeas.initPos)

private lemma filter_pos_castLE_image {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) :
    Finset.image (Fin.castLE (Nat.succ_le_succ hT))
      (Finset.univ.filter (fun t : Fin (T₁ + 1) ↦ 0 < t.val)) =
    (Finset.univ.filter (fun t : Fin (T₂ + 1) ↦ 0 < t.val)).filter (fun t ↦ t.val ≤ T₁) := by
  ext u
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by simpa using ht, by simpa using Nat.lt_succ_iff.mp t.isLt⟩
  · rintro ⟨hu1, hu2⟩
    exact ⟨⟨u.val, Nat.lt_succ_of_le hu2⟩, hu1, Fin.ext rfl⟩

private lemma prod_filter_pos_castLE {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) (f : Fin (T₂ + 1) → ℝ)
    (hgt : ∀ t : Fin (T₂ + 1), T₁ < t.val → f t = 1) :
    ∏ t ∈ Finset.univ.filter (fun t : Fin (T₂ + 1) ↦ 0 < t.val), f t =
      ∏ t ∈ Finset.univ.filter (fun t : Fin (T₁ + 1) ↦ 0 < t.val),
        f (t.castLE (Nat.succ_le_succ hT)) := by
  rw [← Finset.prod_filter_mul_prod_filter_not
    (Finset.univ.filter (fun t : Fin (T₂ + 1) ↦ 0 < t.val)) (fun t : Fin (T₂ + 1) ↦ t.val ≤ T₁),
    Finset.prod_eq_one fun t ht ↦ hgt t (lt_of_not_ge (Finset.mem_filter.mp ht).2), mul_one,
    ← filter_pos_castLE_image hT, Finset.prod_image]
  exact fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)

private lemma sum_filter_pos_castLE {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) (f : Fin (T₂ + 1) → ℝ)
    (hgt : ∀ t : Fin (T₂ + 1), T₁ < t.val → f t = 0) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin (T₂ + 1) ↦ 0 < t.val), f t =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T₁ + 1) ↦ 0 < t.val),
        f (t.castLE (Nat.succ_le_succ hT)) := by
  rw [← Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun t : Fin (T₂ + 1) ↦ 0 < t.val)) (fun t : Fin (T₂ + 1) ↦ t.val ≤ T₁),
    Finset.sum_eq_zero fun t ht ↦ hgt t (lt_of_not_ge (Finset.mem_filter.mp ht).2), add_zero,
    ← filter_pos_castLE_image hT, Finset.sum_image]
  exact fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)

/-- Extending movement variables by `none` for `t > T₁` preserves `pathPED` identically. -/
theorem pathPED_extendMovementVars [Fintype α] [Fintype V] {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂)
    (Q : V → ℝ) (target : V) (x : α → Fin (T₁ + 1) → Option V → ℝ) :
    pathPED Q target (extendMovementVars hT x) = pathPED Q target x := by
  classical
  rw [pathPED_def, pathPED_def, prod_filter_pos_castLE hT
    (fun t ↦ ∏ a : α, stepEvasionProb Q target (extendMovementVars hT x) a t)
    (fun t ht ↦ Finset.prod_eq_one fun a _ ↦ stepEvasionProb_eq_one_of_forall_ne fun v _ ↦ by
      rw [extendMovementVars_apply_gt_some hT x a ht v]; norm_num)]
  refine Finset.prod_congr rfl fun t _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
  rw [stepEvasionProb_def, stepEvasionProb_def]; congr 1; ext v; simp [extendMovementVars_castLE]

/-- Extending movement variables by `none` for `t > T₁` preserves `logPathPED` identically. -/
theorem logPathPED_extendMovementVars [Fintype α] [Fintype V] {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂)
    (Q : V → ℝ) (target : V) (x : α → Fin (T₁ + 1) → Option V → ℝ) :
    logPathPED Q target (extendMovementVars hT x) = logPathPED Q target x := by
  rw [logPathPED_def, logPathPED_def, sum_filter_pos_castLE hT
    (fun t ↦ ∑ a : α, ∑ v ∈ @Finset.filter V (· ≠ target) (Classical.decPred _) Finset.univ,
      Real.log (Q v) * extendMovementVars hT x a t (some v))
    (fun t ht ↦ Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun v _ ↦ by
      rw [extendMovementVars_apply_gt_some hT x a ht v, mul_zero])]
  exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun v _ ↦ by rw [extendMovementVars_castLE]

/-- Extending movement variables by `none` preserves `SatisfiesHorizonTarget` equivalence. -/
theorem satisfiesHorizonTarget_extendMovementVars_iff [Fintype α] {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂)
    (x : α → Fin (T₁ + 1) → Option V → ℝ) (target : V) :
    SatisfiesHorizonTarget (extendMovementVars hT x) target ↔ SatisfiesHorizonTarget x target := by
  rw [satisfiesHorizonTarget_iff, satisfiesHorizonTarget_iff]
  refine iff_of_eq (congrArg (1 ≤ ·) (Finset.sum_congr rfl fun a _ ↦ ?_))
  rw [sum_filter_pos_castLE hT (fun t ↦ extendMovementVars hT x a t (some target))
    (fun t ht ↦ extendMovementVars_apply_gt_some hT x a ht target)]
  exact Finset.sum_congr rfl fun t _ ↦ extendMovementVars_castLE hT x a t (some target)

/-- Extending movement variables by `none` preserves `SatisfiesTargetExit` for binary `x`. -/
theorem satisfiesTargetExit_extendMovementVars {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂)
    {x : α → Fin (T₁ + 1) → Option V → ℝ} (hbin : IsBinaryMovementVars x)
    {target : V} (hexit : SatisfiesTargetExit x target) :
    SatisfiesTargetExit (extendMovementVars hT x) target := by
  rw [satisfiesTargetExit_iff]; intro a t htpos
  by_cases hsucc : t.succ.val ≤ T₁
  · rw [extendMovementVars_apply_le hT x a (castSucc_le_of_succ_le hsucc) (some target),
      extendMovementVars_apply_le hT x a hsucc none]
    exact hexit a ⟨t.val, val_lt_of_succ_le hsucc⟩ htpos
  · rw [extendMovementVars_apply_gt_none hT x a (lt_of_not_ge hsucc)]
    exact (isBinaryMovementVars_extendMovementVars hT hbin a t.castSucc (some target)).le_one

/-- Extending movement variables by `none` preserves `SatisfiesExcessAgents`. -/
theorem satisfiesExcessAgents_extendMovementVars {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂)
    {x : α → Fin (T₁ + 1) → Option V → ℝ} {target : V}
    (hexcess : SatisfiesExcessAgents x target) :
    SatisfiesExcessAgents (extendMovementVars hT x) target := by
  rw [satisfiesExcessAgents_iff]; intro a hT₂
  have hsum : (∑ t ∈ Finset.univ.filter (fun t : Fin (T₂ + 1) ↦ 0 < t.val),
        extendMovementVars hT x a t (some target)) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T₁ + 1) ↦ 0 < t.val), x a t (some target) := by
    rw [sum_filter_pos_castLE hT (fun t ↦ extendMovementVars hT x a t (some target))
      (fun t ht ↦ extendMovementVars_apply_gt_some hT x a ht target)]
    exact Finset.sum_congr rfl fun t _ ↦ extendMovementVars_castLE hT x a t (some target)
  rw [hsum]
  rcases Nat.eq_zero_or_pos T₁ with rfl | hT₁
  · rw [filter_pos_fin_zero, Finset.sum_empty, sub_zero,
      extendMovementVars_apply_gt_none hT x a (by simp)]
  · rw [extendMovementVars_apply_le hT x a
      (Nat.succ_le_of_lt hT₁ : (⟨1, Nat.succ_lt_succ hT₂⟩ : Fin (T₂ + 1)).val ≤ T₁) none]
    exact hexcess a hT₁

/-- Extending movement variables by `none` preserves `minTimeObj` identically. -/
theorem minTimeObj_extendMovementVars [Fintype α] {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂)
    (x : α → Fin (T₁ + 1) → Option V → ℝ) (target : V) :
    minTimeObj (extendMovementVars hT x) target = minTimeObj x target := by
  rw [minTimeObj_eq_sum_pos, minTimeObj_eq_sum_pos]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sum_filter_pos_castLE hT (fun t ↦ (t.val : ℝ) * extendMovementVars hT x a t (some target))
    (fun t ht ↦ by rw [extendMovementVars_apply_gt_some hT x a ht target, mul_zero])]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [extendMovementVars_castLE, Fin.val_castLE]

/-- Constructive horizon monotonicity: any horizon-`T₁` movement solution reaching `target` under
`SatisfiesTargetExit` extends to a horizon-`T₂` solution (`T₁ ≤ T₂`) with identical `pathPED`,
`logPathPED`, and `minTimeObj`. -/
theorem exists_extendMovement_of_le [Fintype α] [Fintype V] {G : SimpleGraph V} {γ : α → V}
    {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) (Q : V → ℝ) (target : V) {x : α → Fin (T₁ + 1) → Option V → ℝ}
    (hfeas : IsMovementFeasible G γ T₁ x) (htgt : SatisfiesHorizonTarget x target)
    (hexit : SatisfiesTargetExit x target) :
    ∃ y : α → Fin (T₂ + 1) → Option V → ℝ,
      IsMovementFeasible G γ T₂ y ∧ SatisfiesHorizonTarget y target ∧
        SatisfiesTargetExit y target ∧ pathPED Q target y = pathPED Q target x ∧
        logPathPED Q target y = logPathPED Q target x ∧
        minTimeObj y target = minTimeObj x target :=
  ⟨extendMovementVars hT x, isMovementFeasible_extendMovementVars hT hfeas,
    (satisfiesHorizonTarget_extendMovementVars_iff hT x target).mpr htgt,
    satisfiesTargetExit_extendMovementVars hT hfeas.binary hexit,
    pathPED_extendMovementVars hT Q target x, logPathPED_extendMovementVars hT Q target x,
    minTimeObj_extendMovementVars hT x target⟩

/-- Optimal `pathPED` is non-decreasing in the time horizon `T` under `SatisfiesHorizonTarget` and
`SatisfiesTargetExit`. -/
theorem sSup_pathPED_mono_horizon [Fintype α] [Fintype V] {G : SimpleGraph V} {γ : α → V}
    {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) (Q : V → ℝ) (target : V)
    (hQ : ∀ v, v ≠ target → 0 ≤ Q v ∧ Q v ≤ 1)
    (hne : ∃ x : α → Fin (T₁ + 1) → Option V → ℝ, IsMovementFeasible G γ T₁ x ∧
      SatisfiesHorizonTarget x target ∧ SatisfiesTargetExit x target) :
    sSup {r : ℝ | ∃ x : α → Fin (T₁ + 1) → Option V → ℝ, IsMovementFeasible G γ T₁ x ∧
      SatisfiesHorizonTarget x target ∧ SatisfiesTargetExit x target ∧ pathPED Q target x = r} ≤
    sSup {r : ℝ | ∃ y : α → Fin (T₂ + 1) → Option V → ℝ, IsMovementFeasible G γ T₂ y ∧
      SatisfiesHorizonTarget y target ∧ SatisfiesTargetExit y target ∧ pathPED Q target y = r} := by
  obtain ⟨x₀, hfeas₀, htgt₀, hexit₀⟩ := hne
  have hne₁ : ({r : ℝ | ∃ x : α → Fin (T₁ + 1) → Option V → ℝ, IsMovementFeasible G γ T₁ x ∧
      SatisfiesHorizonTarget x target ∧ SatisfiesTargetExit x target ∧
      pathPED Q target x = r}).Nonempty := ⟨pathPED Q target x₀, x₀, hfeas₀, htgt₀, hexit₀, rfl⟩
  have hbdd₂ : BddAbove {r : ℝ | ∃ y : α → Fin (T₂ + 1) → Option V → ℝ,
      IsMovementFeasible G γ T₂ y ∧ SatisfiesHorizonTarget y target ∧
        SatisfiesTargetExit y target ∧ pathPED Q target y = r} :=
    ⟨1, by rintro r ⟨y, _, _, _, rfl⟩; exact pathPED_le_one hQ y⟩
  refine csSup_le hne₁ ?_; rintro r ⟨x, hfeas, htgt, hexit, rfl⟩
  obtain ⟨y, hy_feas, hy_tgt, hy_exit, hy_ped, _, _⟩ :=
    exists_extendMovement_of_le hT Q target hfeas htgt hexit
  exact le_csSup hbdd₂ ⟨y, hy_feas, hy_tgt, hy_exit, hy_ped⟩

/-- Constructive fixed-horizon extension: any horizon-`T₁` movement solution satisfying
`SatisfiesFixedTarget x target` extends to `T₂ ≥ T₁` by holding agents at `some target` when
they finish at `target` and sending all other agents to `none`. -/
theorem exists_extendMovement_fixedTarget_of_le [Fintype α] [Fintype V] {G : SimpleGraph V}
    {γ : α → V} {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) (Q : V → ℝ) (target : V)
    {x : α → Fin (T₁ + 1) → Option V → ℝ}
    (hfeas : IsMovementFeasible G γ T₁ x) (hfix : SatisfiesFixedTarget x target) :
    ∃ y : α → Fin (T₂ + 1) → Option V → ℝ,
      IsMovementFeasible G γ T₂ y ∧ SatisfiesFixedTarget y target ∧
        pathPED Q target y = pathPED Q target x := by
  classical
  obtain ⟨pos, hwalk, rfl⟩ := isMovementFeasible_iff_exists_absorbingWalk.mp hfeas
  let pos' : α → Fin (T₂ + 1) → Option V := fun a t ↦
    if h : t.val ≤ T₁ then pos a ⟨t.val, Nat.lt_succ_of_le h⟩
    else if pos a (Fin.last T₁) = some target then some target else none
  have hwalk' : IsAbsorbingWalk G γ T₂ pos' := by
    rw [isAbsorbingWalk_iff]; refine ⟨fun a ↦ by simp [pos', hwalk.init a], fun a t ↦ ?_⟩
    by_cases hsucc : t.succ.val ≤ T₁
    · have hcast := castSucc_le_of_succ_le hsucc
      dsimp only [pos']; rw [dite_eq_left hcast, dite_eq_left hsucc]
      exact hwalk.step a ⟨t.val, val_lt_of_succ_le hsucc⟩
    · dsimp only [pos']; rw [dite_eq_right hsucc]
      by_cases hcast : t.castSucc.val ≤ T₁
      · rw [dite_eq_left hcast]
        have hEq : (⟨t.castSucc.val, Nat.lt_succ_of_le hcast⟩ : Fin (T₁ + 1)) = Fin.last T₁ :=
          Fin.ext (by
            simp only [Fin.val_castSucc, Fin.val_last]
            simp only [Fin.val_succ, Fin.val_castSucc] at hsucc hcast
            omega)
        rw [hEq]; split_ifs with hlast
        · rw [hlast]; simp
        · cases pos a (Fin.last T₁) <;> simp
      · rw [dite_eq_right hcast]; split_ifs <;> simp
  let y := indicatorOfWalk pos'
  have hy_feas : IsMovementFeasible G γ T₂ y := isMovementFeasible_indicatorOfWalk_iff.mpr hwalk'
  have hy_fix : SatisfiesFixedTarget y target := by
    rw [satisfiesFixedTarget_iff] at hfix ⊢
    refine hfix.trans (Finset.sum_le_sum fun a _ ↦ ?_)
    change indicatorOfWalk pos a (Fin.last T₁) (some target) ≤
      indicatorOfWalk pos' a (Fin.last T₂) (some target)
    rw [indicatorOfWalk_apply, indicatorOfWalk_apply]
    rcases eq_or_lt_of_le hT with rfl | hlt
    · have hp : pos' a (Fin.last T₁) = pos a (Fin.last T₁) := by simp [pos']
      rw [hp]
    · have hp : pos' a (Fin.last T₂) =
          if pos a (Fin.last T₁) = some target then some target else none := by
        simp [pos', not_le_of_gt hlt]
      by_cases hlast : pos a (Fin.last T₁) = some target <;> simp [hp, hlast]
  have hy_ped : pathPED Q target y = pathPED Q target (indicatorOfWalk pos) := by
    rw [pathPED_indicatorOfWalk, pathPED_indicatorOfWalk, pathPEDOfWalk_def, pathPEDOfWalk_def,
      prod_filter_pos_castLE hT
        (fun t ↦ ∏ a : α, match pos' a t with | some v => if v = target then 1 else Q v | none => 1)
        (fun t ht ↦ Finset.prod_eq_one fun a _ ↦ by
          have hp : pos' a t =
              if pos a (Fin.last T₁) = some target then some target else none := by
            simp [pos', not_le_of_gt ht]
          rw [hp]; split_ifs <;> simp)]
    refine Finset.prod_congr rfl fun t _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
    have hle : (t.castLE (Nat.succ_le_succ hT)).val ≤ T₁ := by
      simpa [Fin.val_castLE] using Nat.lt_succ_iff.mp t.isLt
    have hp : pos' a (t.castLE (Nat.succ_le_succ hT)) = pos a t := by
      dsimp only [pos']; rw [dite_eq_left hle]; rfl
    rw [hp]
  exact ⟨y, hy_feas, hy_fix, hy_ped⟩

/-- Optimal `pathPED` is non-decreasing in the time horizon `T` under `SatisfiesFixedTarget`. -/
theorem sSup_pathPED_fixedTarget_mono_horizon [Fintype α] [Fintype V] {G : SimpleGraph V}
    {γ : α → V} {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) (Q : V → ℝ) (target : V)
    (hQ : ∀ v, v ≠ target → 0 ≤ Q v ∧ Q v ≤ 1) (hne : ∃ x : α → Fin (T₁ + 1) → Option V → ℝ,
      IsMovementFeasible G γ T₁ x ∧ SatisfiesFixedTarget x target) :
    sSup {r : ℝ | ∃ x : α → Fin (T₁ + 1) → Option V → ℝ, IsMovementFeasible G γ T₁ x ∧
      SatisfiesFixedTarget x target ∧ pathPED Q target x = r} ≤
    sSup {r : ℝ | ∃ y : α → Fin (T₂ + 1) → Option V → ℝ, IsMovementFeasible G γ T₂ y ∧
      SatisfiesFixedTarget y target ∧ pathPED Q target y = r} := by
  obtain ⟨x₀, hfeas₀, hfix₀⟩ := hne
  have hne₁ : ({r : ℝ | ∃ x : α → Fin (T₁ + 1) → Option V → ℝ, IsMovementFeasible G γ T₁ x ∧
      SatisfiesFixedTarget x target ∧ pathPED Q target x = r}).Nonempty :=
    ⟨pathPED Q target x₀, x₀, hfeas₀, hfix₀, rfl⟩
  have hbdd₂ : BddAbove {r : ℝ | ∃ y : α → Fin (T₂ + 1) → Option V → ℝ,
      IsMovementFeasible G γ T₂ y ∧ SatisfiesFixedTarget y target ∧ pathPED Q target y = r} :=
    ⟨1, by rintro r ⟨y, _, _, rfl⟩; exact pathPED_le_one hQ y⟩
  refine csSup_le hne₁ ?_; rintro r ⟨x, hfeas, hfix, rfl⟩
  obtain ⟨y, hy_feas, hy_fix, hy_ped⟩ :=
    exists_extendMovement_fixedTarget_of_le hT Q target hfeas hfix
  exact le_csSup hbdd₂ ⟨y, hy_feas, hy_fix, hy_ped⟩

private lemma absorbAtOne_walk {G : SimpleGraph V} {γ : α → V} {T : ℕ} [DecidableEq α]
    {pos : α → Fin (T + 1) → Option V} (hwalk : IsAbsorbingWalk G γ T pos) (a₂ : α) :
    IsAbsorbingWalk G γ T (fun a t ↦ if a = a₂ ∧ 0 < t.val then none else pos a t) := by
  rw [isAbsorbingWalk_iff]; refine ⟨fun a ↦ by simp [hwalk.init a], fun a t ↦ ?_⟩
  rcases eq_or_ne a a₂ with rfl | ha_ne
  · have hsucc : (if a = a ∧ 0 < t.succ.val then none else pos a t.succ) = none := by
      simp [Fin.val_succ]
    by_cases ht0 : 0 < t.val
    · have hcast : (if a = a ∧ 0 < t.castSucc.val then none else pos a t.castSucc) = none := by
        simp [Fin.val_castSucc, ht0]
      rw [hcast, hsucc]; simp
    · have hcast_eq : t.castSucc = 0 := Fin.ext (Nat.eq_zero_of_not_pos ht0)
      have hcast : (if a = a ∧ 0 < t.castSucc.val then none else pos a t.castSucc) =
          pos a t.castSucc := by simp [hcast_eq]
      rw [hcast, hsucc, hcast_eq, hwalk.init a]; simp
  · simp [ha_ne, hwalk.step a t]

private lemma pathPEDOfWalk_le_absorbAtOne [Fintype α] [DecidableEq V] [DecidableEq α]
    {Q : V → ℝ} {target : V} (hQ : ∀ v, v ≠ target → 0 ≤ Q v ∧ Q v ≤ 1)
    {T : ℕ} (pos : α → Fin (T + 1) → Option V) (a₂ : α) :
    pathPEDOfWalk Q target pos ≤
      pathPEDOfWalk Q target (fun a t ↦ if a = a₂ ∧ 0 < t.val then none else pos a t) := by
  rw [pathPEDOfWalk_def, pathPEDOfWalk_def]
  refine Finset.prod_le_prod₀
    (fun t _ ↦ Finset.prod_nonneg fun a _ ↦ walkFactor_nonneg (fun v hv ↦ (hQ v hv).1) (pos a t))
    fun t _ ↦ Finset.prod_le_prod₀
      (fun a _ ↦ walkFactor_nonneg (fun v hv ↦ (hQ v hv).1) (pos a t)) fun a _ ↦ ?_
  by_cases ha : a = a₂
  · subst ha; by_cases ht : 0 < t.val
    · simp only [ht, and_self, ↓reduceIte]
      exact walkFactor_le_one (fun v hv ↦ (hQ v hv).2) (pos a t)
    · simp [ht]
  · simp [ha]

private lemma absorbAtOne_minTimeObj_lt [Fintype α] [DecidableEq V] [DecidableEq α] {T : ℕ}
    (pos : α → Fin (T + 1) → Option V) (target : V) (a₂ : α) {t₂ : Fin (T + 1)}
    (ht₂pos : 0 < t₂.val) (hp₂one : indicatorOfWalk pos a₂ t₂ (some target) = 1) :
    minTimeObj (indicatorOfWalk fun a t ↦ if a = a₂ ∧ 0 < t.val then none else pos a t) target <
      minTimeObj (indicatorOfWalk pos) target := by
  let pos' : α → Fin (T + 1) → Option V := fun a t ↦ if a = a₂ ∧ 0 < t.val then none else pos a t
  rw [minTimeObj_eq_sum_pos, minTimeObj_eq_sum_pos]
  have hlt_a2 : ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
        (t.val : ℝ) * indicatorOfWalk pos' a₂ t (some target) <
      ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
        (t.val : ℝ) * indicatorOfWalk pos a₂ t (some target) := by
    have hzero : ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
          (t.val : ℝ) * indicatorOfWalk pos' a₂ t (some target) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        have hy0 : indicatorOfWalk pos' a₂ t (some target) = 0 := by
          rw [indicatorOfWalk_eq_zero_iff]
          have hp' : pos' a₂ t = none := by
            dsimp only [pos']; exact ite_eq_left ⟨rfl, (Finset.mem_filter.mp ht).2⟩
          rw [hp']; exact (Option.some_ne_none _).symm
        rw [hy0, mul_zero]
    have hsingle : (t₂.val : ℝ) * indicatorOfWalk pos a₂ t₂ (some target) ≤
        ∑ t ∈ Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 < t.val),
          (t.val : ℝ) * indicatorOfWalk pos a₂ t (some target) :=
      Finset.single_le_sum (fun t _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (isBinaryMovementVars_indicatorOfWalk pos a₂ t (some target)).nonneg)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ t₂, ht₂pos⟩)
    have ht2_ge1 : (1 : ℝ) ≤ (t₂.val : ℝ) := by exact_mod_cast ht₂pos
    rw [hp₂one, mul_one] at hsingle; linarith
  refine Finset.sum_lt_sum (fun a _ ↦ ?_) ⟨a₂, Finset.mem_univ a₂, hlt_a2⟩
  rcases eq_or_ne a a₂ with rfl | ha_ne
  · exact hlt_a2.le
  · exact le_of_eq (Finset.sum_congr rfl fun t _ ↦ by simp [ha_ne])

/-- Minimum-time optimality structure under a `PED` lower-bound constraint
(`p ≤ pathPED Q target x`, Section `\label{sec4}`, lines 1320–1322): when `0 ≤ Q v ≤ 1` for
`v ≠ target`, dropping excess agents to `none` can only increase `pathPED`, so any minimizer of
`minTimeObj` achieving `p ≤ pathPED Q target x` still has a unique positive-time target arrival
`(a, t)`. -/
theorem existsUnique_target_hit_of_minTimeObj_min_of_ped_ge [Fintype α] [Fintype V]
    {G : SimpleGraph V} {γ : α → V} {T : ℕ} {Q : V → ℝ} {target : V} (p : ℝ)
    (hQ : ∀ v, v ≠ target → 0 ≤ Q v ∧ Q v ≤ 1)
    {x : α → Fin (T + 1) → Option V → ℝ} (hfeas : IsMovementFeasible G γ T x)
    (hexit : SatisfiesTargetExit x target) (htgt : SatisfiesHorizonTarget x target)
    (hped : p ≤ pathPED Q target x)
    (hmin : ∀ y, IsMovementFeasible G γ T y → SatisfiesTargetExit y target →
      SatisfiesHorizonTarget y target → p ≤ pathPED Q target y →
      minTimeObj x target ≤ minTimeObj y target) :
    (∃! q : α × Fin (T + 1), 0 < q.2.val ∧ x q.1 q.2 (some target) = 1) ∧
      ∀ q : α × Fin (T + 1), 0 < q.2.val → x q.1 q.2 (some target) = 1 →
        minTimeObj x target = (q.2.val : ℝ) := by
  classical
  have hsum_ge : 1 ≤ ∑ q ∈ Finset.univ.filter (fun q : α × Fin (T + 1) ↦ 0 < q.2.val),
      x q.1 q.2 (some target) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simpa [Finset.sum_filter] using htgt
  have hne_pair : ∃ q ∈ Finset.univ.filter (fun q : α × Fin (T + 1) ↦ 0 < q.2.val),
      x q.1 q.2 (some target) = 1 := by
    by_contra hnone; push Not at hnone
    have hzero : ∑ q ∈ Finset.univ.filter (fun q : α × Fin (T + 1) ↦ 0 < q.2.val),
        x q.1 q.2 (some target) = 0 := Finset.sum_eq_zero fun q hq ↦
      (hfeas.binary q.1 q.2 (some target)).eq_zero_of_ne_one (hnone q hq)
    linarith
  obtain ⟨⟨a₁, t₁⟩, hp₁mem, hp₁one⟩ := hne_pair
  have ht₁pos : 0 < t₁.val := (Finset.mem_filter.mp hp₁mem).2
  have huniq : ∀ q : α × Fin (T + 1), 0 < q.2.val → x q.1 q.2 (some target) = 1 →
      q = (a₁, t₁) := by
    rintro ⟨a₂, t₂⟩ ht₂pos hp₂one
    by_cases ha : a₂ = a₁
    · subst ha
      exact Prod.ext rfl (hfeas.target_hit_unique_of_targetExit hexit ht₂pos ht₁pos hp₂one hp₁one)
    · obtain ⟨pos, hwalk, hx⟩ := isMovementFeasible_iff_exists_absorbingWalk.mp hfeas
      let pos' : α → Fin (T + 1) → Option V := fun a t ↦
        if a = a₂ ∧ 0 < t.val then none else pos a t
      let y := indicatorOfWalk pos'
      have hy_feas : IsMovementFeasible G γ T y :=
        isMovementFeasible_indicatorOfWalk_iff.mpr (absorbAtOne_walk hwalk a₂)
      have hy_exit : SatisfiesTargetExit y target := fun a t htpos ↦ by
        rcases eq_or_ne a a₂ with rfl | ha_ne
        · have hy0 : y a t.castSucc (some target) = 0 := by
            rw [indicatorOfWalk_eq_zero_iff]
            have hp' : pos' a t.castSucc = none := by
              dsimp only [pos']; exact ite_eq_left ⟨rfl, by simpa [Fin.val_castSucc] using htpos⟩
            rw [hp']; exact (Option.some_ne_none _).symm
          rw [hy0]; exact (hy_feas.binary a t.succ none).nonneg
        · have hy_eq : ∀ s, y a s = x a s := fun s ↦ by
            rw [hx]; funext w; simp [y, pos', ha_ne]
          rw [hy_eq t.castSucc, hy_eq t.succ]; exact hexit a t htpos
      have hy_tgt : SatisfiesHorizonTarget y target := by
        rw [satisfiesHorizonTarget_iff]; rw [hx] at hp₁one
        have hterm1 : y a₁ t₁ (some target) = 1 := by
          simp [y, pos', Ne.symm ha, indicatorOfWalk_eq_one_iff.mp hp₁one]
        exact (hterm1.symm.le.trans (Finset.single_le_sum
            (fun t _ ↦ (hy_feas.binary a₁ t (some target)).nonneg)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ t₁, ht₁pos⟩))).trans
          (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg
            fun t _ ↦ (hy_feas.binary a t (some target)).nonneg) (Finset.mem_univ a₁))
      have hy_ped : p ≤ pathPED Q target y := by
        have hle_walk := pathPEDOfWalk_le_absorbAtOne hQ pos a₂
        rw [← pathPED_indicatorOfWalk Q target pos, ← hx] at hle_walk
        exact hped.trans (hle_walk.trans (pathPED_indicatorOfWalk Q target pos').symm.le)
      rw [hx] at hp₂one
      have hdrop := absorbAtOne_minTimeObj_lt pos target a₂ ht₂pos hp₂one
      rw [← hx] at hdrop
      exact absurd (hmin y hy_feas hy_exit hy_tgt hy_ped) (not_le_of_gt hdrop)
  refine ⟨⟨(a₁, t₁), ⟨ht₁pos, hp₁one⟩, fun q ⟨hqpos, hqone⟩ ↦ huniq q hqpos hqone⟩, ?_⟩
  rintro ⟨a, t⟩ htpos htone
  have hpeq := huniq (a, t) htpos htone
  obtain ⟨rfl, rfl⟩ : a = a₁ ∧ t = t₁ := ⟨congrArg Prod.fst hpeq, congrArg Prod.snd hpeq⟩
  rw [minTimeObj_eq_sum_pos,
    Finset.sum_eq_single a (fun b _ hba ↦ Finset.sum_eq_zero fun s hs ↦ by
      rw [(hfeas.binary b s (some target)).eq_zero_of_ne_one fun h1 ↦
        hba (congrArg Prod.fst (huniq (b, s) (Finset.mem_filter.mp hs).2 h1)), mul_zero])
      (fun hnot ↦ absurd (Finset.mem_univ a) hnot),
    Finset.sum_eq_single t (fun s hs hst ↦ by
      rw [(hfeas.binary a s (some target)).eq_zero_of_ne_one fun h1 ↦
        hst (congrArg Prod.snd (huniq (a, s) (Finset.mem_filter.mp hs).2 h1)), mul_zero])
      (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ t, htpos⟩) hnot),
    htone, mul_one]

end HorizonTradeoff

/-! ### Concrete non-vacuity and trade-off witnesses -/

section ConcreteWitnesses

private lemma evasionProbAt_two_fin2 {V : Type*} (q : Fin 2 → V → ℝ) (v : V) :
    evasionProbAt q 2 v =
      q 0 v * q 1 v + ((1 - q 0 v) * q 1 v + (1 - q 1 v) * q 0 v) := by
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [evasionProbAt_two, Fin.prod_univ_two, Fin.sum_univ_two, he0, he1,
    Finset.prod_singleton, Finset.prod_singleton]

private lemma path3Walk_isAbsorbingWalk :
    let γ : Fin 2 → Fin 3 := fun a ↦ if a = 0 then 0 else 1
    let pos : Fin 2 → Fin 4 → Option (Fin 3) := fun a t ↦
      if a = 0 then match t.val with | 0 => some 0 | 1 => some 1 | 2 => some 2 | _ => none
      else if t.val = 0 then some 1 else none
    IsAbsorbingWalk (SimpleGraph.pathGraph 3) γ 3 pos := by
  intro γ pos; rw [isAbsorbingWalk_iff]
  refine ⟨fun a ↦ by fin_cases a <;> rfl, fun a t ↦ by
    fin_cases a <;> fin_cases t <;> simp [pos, SimpleGraph.pathGraph_adj]⟩

/-- Concrete non-vacuity witness on `SimpleGraph.pathGraph 3` with 2 sensors (`Ω = 2`),
verifying exact values of `sensorPathPED`, `sensorLogPathPED`, and exponential/logarithmic
equivalence (`Real.exp (sensorLogPathPED ...) = sensorPathPED ...`). -/
theorem pathGraph_three_detProb_witness :
    let γ : Fin 2 → Fin 3 := fun a ↦ if a = 0 then 0 else 1
    let pos : Fin 2 → Fin 4 → Option (Fin 3) := fun a t ↦
      if a = 0 then match t.val with | 0 => some 0 | 1 => some 1 | 2 => some 2 | _ => none
      else if t.val = 0 then some 1 else none
    let q : Fin 2 → Fin 3 → ℝ := fun s _ ↦ (![(1 / 2 : ℝ), 1 / 3]) s
    let x := indicatorOfWalk pos
    IsValidMissProb q ∧ IsMovementFeasible (SimpleGraph.pathGraph 3) γ 3 x ∧
      SatisfiesHorizonTarget x 2 ∧ SatisfiesTargetExit x 2 ∧
      sensorPathPED q 2 2 x = 2 / 3 ∧ sensorLogPathPED q 2 2 x = Real.log (2 / 3) ∧
      Real.exp (sensorLogPathPED q 2 2 x) = sensorPathPED q 2 2 x ∧
      Real.log (sensorPathPED q 2 2 x) = sensorLogPathPED q 2 2 x := by
  intro γ pos q x
  have hvalid : IsValidMissProb q := by
    rw [isValidMissProb_iff]; intro s _; fin_cases s <;> simp [q] <;> norm_num
  have hqpos : ∀ v : Fin 3, v ≠ 2 → ∀ s : Fin 2, 0 < q s v := fun _ _ s ↦ by
    fin_cases s <;> simp [q]
  have hev : ∀ v : Fin 3, evasionProbAt q 2 v = 2 / 3 := fun v ↦ by
    rw [evasionProbAt_two_fin2]; simp [q]; norm_num
  have hped : sensorPathPED q 2 2 x = 2 / 3 := by
    rw [sensorPathPED_def, pathPED_indicatorOfWalk, pathPEDOfWalk_def]
    simp only [Finset.prod_filter, Fin.prod_univ_succ, Fin.prod_univ_zero]; simp [pos, hev]
  have hlog : sensorLogPathPED q 2 2 x = Real.log (2 / 3) := by
    rw [sensorLogPathPED_def, logPathPED_indicatorOfWalk]
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp [pos, hev]
  have hfeas : IsMovementFeasible (SimpleGraph.pathGraph 3) γ 3 x :=
    isMovementFeasible_indicatorOfWalk_iff.mpr path3Walk_isAbsorbingWalk
  have htgt : SatisfiesHorizonTarget x 2 := by
    rw [satisfiesHorizonTarget_iff, Fin.sum_univ_two]
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [x, indicatorOfWalk_apply, pos]
  have hexit : SatisfiesTargetExit x 2 := by
    rw [satisfiesTargetExit_iff]; intro a t htpos; dsimp only [x]
    fin_cases a <;> fin_cases t <;> first
      | exact absurd htpos (by decide)
      | (rw [indicatorOfWalk_apply, indicatorOfWalk_apply]; dsimp only [pos]; simp)
  exact ⟨hvalid, hfeas, htgt, hexit, hped, hlog,
    (sensorPathPED_eq_exp hvalid (by norm_num) 2 hfeas hqpos).symm,
    log_sensorPathPED hvalid (by norm_num) 2 hfeas hqpos⟩

/-- Concrete `PED = 1` witness on `SimpleGraph.pathGraph 3` with 2 sensors (`Ω = 2`): when sensor
`1` is out of detection range at intermediate vertex `1` (`d 1 1 = false`, `q 1 1 = 1`),
`sensorPathPED = 1` and `sensorLogPathPED = 0`. -/
theorem pathGraph_three_unitPED_witness :
    let γ : Fin 2 → Fin 3 := fun a ↦ if a = 0 then 0 else 1
    let pos : Fin 2 → Fin 4 → Option (Fin 3) := fun a t ↦
      if a = 0 then match t.val with | 0 => some 0 | 1 => some 1 | 2 => some 2 | _ => none
      else if t.val = 0 then some 1 else none
    let d : Fin 2 → Fin 3 → Bool := fun s v ↦ !(s == 1 && v == 1)
    let q : Fin 2 → Fin 3 → ℝ := fun s v ↦ if d s v = false then 1 else (![(1 / 2 : ℝ), 1 / 3]) s
    let x := indicatorOfWalk pos
    IsValidMissProb q ∧ IsOutsideDetectRange d q ∧
      IsMovementFeasible (SimpleGraph.pathGraph 3) γ 3 x ∧
      sensorPathPED q 2 2 x = 1 ∧ sensorLogPathPED q 2 2 x = 0 := by
  intro γ pos d q x
  have hvalid : IsValidMissProb q := by
    rw [isValidMissProb_iff]; intro s v; fin_cases s <;> fin_cases v <;> simp [q, d] <;> norm_num
  have hout : IsOutsideDetectRange d q := by
    rw [isOutsideDetectRange_iff]; intro s v hs; simp [q, hs]
  have hfeas : IsMovementFeasible (SimpleGraph.pathGraph 3) γ 3 x :=
    isMovementFeasible_indicatorOfWalk_iff.mpr path3Walk_isAbsorbingWalk
  have hcard : ∀ a (t : Fin 4) (v : Fin 3), 0 < t.val → v ≠ 2 → x a t (some v) = 1 →
      (Finset.univ.filter (fun s : Fin 2 ↦ d s v = true)).card < 2 := by
    intro a t v htpos hv2 hx1
    have hpos : pos a t = some v := indicatorOfWalk_eq_one_iff.mp hx1
    have hv1 : v = 1 := by
      fin_cases a <;> fin_cases t <;> simp only [pos] at hpos <;> first
        | exact absurd htpos (by decide)
        | exact absurd (Option.some.inj hpos.symm) hv2
        | exact Option.some.inj hpos.symm | cases hpos
    subst hv1
    have hfilt : Finset.univ.filter (fun s : Fin 2 ↦ d s 1 = true) = {0} := by
      ext s; fin_cases s <;> simp [d]
    rw [hfilt, Finset.card_singleton]; norm_num
  exact ⟨hvalid, hout, hfeas, sensorPathPED_eq_one_of_detect_card_lt hvalid hout hcard,
    sensorLogPathPED_eq_zero_of_detect_card_lt hvalid hout hfeas.binary hcard⟩

/-- Concrete time-horizon vs `PED` trade-off witness (Figures `\label{fig7}` vs `\label{fig8}`,
lines 1320–1333): on a 5-vertex graph with a 2-step risky shortcut `0 → 1 → 4` (`Q_1(2) = 2/3`)
and a 3-step sensor-free detour `0 → 2 → 3 → 4` (`Q_2(2) = Q_3(2) = 1`), every horizon-`2` path
reaching target `4` has `sensorPathPED ≤ 2 / 3`, whereas at horizon `T = 3` there is a feasible path
achieving `sensorPathPED = 1`. -/
theorem horizon_ped_tradeoff_witness :
    let adj : Fin 5 → Fin 5 → Prop := fun u v ↦
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3)
    let G : SimpleGraph (Fin 5) :=
      { Adj := adj
        symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all [adj]⟩
        loopless := ⟨fun u h ↦ by fin_cases u <;> simp [adj] at h⟩ }
    let q : Fin 2 → Fin 5 → ℝ := fun s v ↦ if v = 1 then (![(1 / 2 : ℝ), 1 / 3]) s else 1
    IsValidMissProb q ∧
      (∀ x : Unit → Fin 3 → Option (Fin 5) → ℝ,
        IsMovementFeasible G (fun _ ↦ (0 : Fin 5)) 2 x → SatisfiesHorizonTarget x 4 →
        sensorPathPED q 2 4 x ≤ 2 / 3) ∧
      (∃ y : Unit → Fin 4 → Option (Fin 5) → ℝ,
        IsMovementFeasible G (fun _ ↦ (0 : Fin 5)) 3 y ∧ SatisfiesHorizonTarget y 4 ∧
        sensorPathPED q 2 4 y = 1) := by
  intro adj G q
  have hvalid : IsValidMissProb q := by
    rw [isValidMissProb_iff]; intro s v; fin_cases s <;> fin_cases v <;> simp [q] <;> norm_num
  refine ⟨hvalid, ?_, ?_⟩
  · intro x hfeas htgt
    obtain ⟨pos, hwalk, rfl⟩ := isMovementFeasible_iff_exists_absorbingWalk.mp hfeas
    have hhit : pos () 1 = some 4 ∨ pos () 2 = some 4 := by
      rw [satisfiesHorizonTarget_iff, Fintype.sum_unique, Finset.sum_filter,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero] at htgt
      simp only [PUnit.default_eq_unit, Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add,
        add_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at htgt
      have h1 : 0 < (1 : Fin 3).val := by decide
      have h2 : 0 < (2 : Fin 3).val := by decide
      rw [ite_eq_left h1, ite_eq_left h2] at htgt
      rcases (isBinaryMovementVars_indicatorOfWalk pos () 1 (some 4)) with hz1 | ho1
      · rw [hz1, zero_add] at htgt
        exact Or.inr (indicatorOfWalk_eq_one_iff.mp
          (le_antisymm (isBinaryMovementVars_indicatorOfWalk pos () 2 (some 4)).le_one htgt))
      · exact Or.inl (indicatorOfWalk_eq_one_iff.mp ho1)
    have hstep01 : IsAbsorbingStep G (some (0 : Fin 5)) (pos () 1) := by
      simpa [hwalk.init ()] using hwalk.step () 0
    have hstep12 : IsAbsorbingStep G (pos () 1) (pos () 2) := hwalk.step () 1
    have hpos1 : pos () 1 = some 1 := by
      rcases hhit with hp1 | hp2
      · rw [hp1, isAbsorbingStep_some_some] at hstep01
        rcases hstep01 with heq | hadj
        · cases heq
        · simp [G, adj] at hadj
      · cases hp1 : pos () 1 with
        | none => rw [hp1, hp2, isAbsorbingStep_none_some] at hstep12; exact False.elim hstep12
        | some v =>
          rw [hp1, isAbsorbingStep_some_some] at hstep01
          rw [hp1, hp2, isAbsorbingStep_some_some] at hstep12
          dsimp only [G, adj] at hstep01 hstep12; fin_cases v <;> simp_all
    have hev1 : evasionProbAt q 2 1 = 2 / 3 := by
      rw [evasionProbAt_two_fin2]; simp [q]; norm_num
    rw [sensorPathPED_def, pathPED_indicatorOfWalk, pathPEDOfWalk_def, Finset.prod_filter,
      Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_zero,
      Fintype.prod_unique, Fintype.prod_unique, Fintype.prod_unique]
    simp only [PUnit.default_eq_unit, Fin.val_zero, lt_self_iff_false, ↓reduceIte, one_mul,
      mul_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    have h1 : 0 < (1 : Fin 3).val := by decide
    have h2 : 0 < (2 : Fin 3).val := by decide
    rw [ite_eq_left h1, ite_eq_left h2, hpos1]; dsimp only
    have hne14 : (1 : Fin 5) ≠ 4 := by decide
    rw [ite_eq_right hne14, hev1]
    cases pos PUnit.unit 2 with
    | none => norm_num
    | some v =>
      by_cases hv4 : v = 4
      · simp [hv4]
      · simp only [hv4, ↓reduceIte]
        exact mul_le_of_le_one_right (by norm_num) (evasionProbAt_le_one hvalid 2 v)
  · let pos3 : Unit → Fin 4 → Option (Fin 5) := fun _ t ↦
      match t.val with | 0 => some 0 | 1 => some 2 | 2 => some 3 | _ => some 4
    have hwalk3 : IsAbsorbingWalk G (fun _ ↦ (0 : Fin 5)) 3 pos3 := by
      rw [isAbsorbingWalk_iff]; refine ⟨fun _ ↦ rfl, fun _ t ↦ ?_⟩
      fin_cases t <;> simp [pos3, G, adj]
    let y := indicatorOfWalk pos3
    have hy_feas : IsMovementFeasible G (fun _ ↦ (0 : Fin 5)) 3 y :=
      isMovementFeasible_indicatorOfWalk_iff.mpr hwalk3
    have hy_tgt : SatisfiesHorizonTarget y 4 := by
      rw [satisfiesHorizonTarget_iff, Fintype.sum_unique]
      simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
      norm_num [y, indicatorOfWalk_apply, pos3]
    have hy_card : ∀ a (t : Fin 4) (v : Fin 5), 0 < t.val → v ≠ 4 → y a t (some v) = 1 →
        (Finset.univ.filter (fun s : Fin 2 ↦ q s v < 1)).card < 2 := by
      intro _ t v htpos _ hy1
      have hpos := indicatorOfWalk_eq_one_iff.mp hy1
      have hv_ne1 : v ≠ 1 := by
        fin_cases t <;> first
        | exact absurd htpos (by decide)
        | (dsimp [pos3] at hpos; rw [← Option.some.inj hpos]; decide)
      have hfilt : Finset.univ.filter (fun s : Fin 2 ↦ q s v < 1) = ∅ := by
        ext s; fin_cases s <;> simp [q, hv_ne1]
      rw [hfilt, Finset.card_empty]; norm_num
    exact ⟨y, hy_feas, hy_tgt, sensorPathPED_eq_one_of_card_lt hvalid hy_card⟩

end ConcreteWitnesses

end Papers.arxiv_2106_08826
