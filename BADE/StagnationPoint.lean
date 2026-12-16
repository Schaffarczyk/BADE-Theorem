/-
  BADE – a stagnation point of the wake-side flow on the sheet
  ============================================================

  No `sorry`.  Continues `CounterFlow.lean`.  There it is proved that on the sheet of a
  Betz flow the two one-sided velocities are collinear, `v⁻ = c • v⁺`, and that every
  sheet point is either a wake-side stagnation point (`c = 0`), co-directional
  (`c > 0`) or counter-directional (`c < 0`).  Here the intermediate value theorem
  turns a change of orientation along the sheet into a stagnation point.

  Part A, real analysis.  `exists_zero_of_sign_change`: a function continuous on
  `[a, b]` with `f a < 0 < f b` vanishes in `(a, b)`.  `exists_last_zero_of_sign_change`:
  there is a LARGEST such zero `t`, and `f > 0` on `(t, b]`.

  Part B, the scalar form for a general load.  For speeds `V_out ≥ 0` and a signed wake
  speed `V_in` with `V_out² - V_in² = λ²` along a piece of the sheet,
  `V_in` continuous, `V_in < 0` at the inner end and `V_in > 0` at the outer end:
  there is a point with `V_in = 0`, `V_out = λ`, mean `(V_out + V_in)/2 = λ/2` and
  strength `V_out - V_in = λ` (`exists_stagnation_of_sign_change`).

  Part C, the flow.  `Flow.signedWake`: the component of `v⁻` along the direction of
  `v⁺`, defined without a choice; for `v⁻ = c • v⁺` it is `c |v⁺|`
  (`Flow.signedWake_eq_coeff`), so its sign is the orientation.  It is continuous where
  `v⁺, v⁻` are continuous and `v⁺ ≠ 0` (`Flow.continuousOn_signedWake`).
  `Flow.exists_stagnation_on_sheet`: given, on a parameter interval `[s₁, s₂]`, the jump
  `8/9`, collinearity and continuity of `v⁺, v⁻`, counter-direction at `s₁` and
  co-direction at `s₂`, there is an outermost wake-side stagnation point
  `s* ∈ (s₁, s₂)`: `v⁻ = 0`, `|v⁺| = 2√2/3`, `γ = 2√2/3`, signed mean `√2/3`, and the
  flow is co-directional on `(s*, s₂]`.  `IsBetzFlow.exists_stagnation_on_sheet`: the
  same for a Betz flow with the position of the sheet; jump and collinearity are then
  proved (`CounterFlow`).  `IsBetzFlow.exists_stagnation_of_edge_counterflow`: the edge
  form, with counter-direction for all small `s` (near the edge, `s → 0⁺`).
  `IsBetzFlow.exists_stagnation_of_gamma`: the same with the hypotheses written as
  `γ > 2√2/3` and `γ < 2√2/3` at the two ends.

  Named HYPOTHESES (not proved here for any flow):
    * continuity of the one-sided velocities `v⁺, v⁻` along the sheet;
    * counter-direction near the edge.  It holds in the Schmidt–Sparenberg model
      (`ss_counterDirectional`), but that a global flow is in this state near the edge
      is not proved (`SchmidtSparenbergEdge` concerns the geometry only);
    * co-direction at some point farther out.  The far wake is co-directional
      (`betz_far_wake`: wake speed 1/3, outer speed 1), but the transfer of these values
      to the one-sided limits on the sheet is not proved.

  NOT proved: uniqueness of the stagnation point.  The argument in the manuscript in
  preparation counts zeros with the argument principle for `q̄²` (winding numbers `0` in
  the slowly turning spiral and `-1` in the edge state); that is not formalised.  Only
  existence (and an outermost one) follows from the intermediate value theorem.  The
  position of the stagnation point is not determined.  The BADE conjecture is not proved.
-/
import Mathlib
import BADE.CounterFlow

open Filter Topology Set

namespace BADE

noncomputable section

/-! ### Part A: real analysis -/

/-- **Intermediate value theorem, sign change form.** -/
theorem exists_zero_of_sign_change {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a < 0) (hb : 0 < f b) :
    ∃ s ∈ Ioo a b, f s = 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (f a) (f b) := ⟨ha, hb⟩
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Ioo hab hf h0
  exact ⟨s, hs, hfs⟩

/-- **The largest zero.**  Under the same hypotheses there is a zero `t ∈ (a, b)` with
`f > 0` on `(t, b]`. -/
theorem exists_last_zero_of_sign_change {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a < 0) (hb : 0 < f b) :
    ∃ t ∈ Ioo a b, f t = 0 ∧ ∀ s ∈ Ioc t b, 0 < f s := by
  have hZc : IsClosed (Icc a b ∩ f ⁻¹' {0}) :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨s0, hs0, hfs0⟩ := exists_zero_of_sign_change hab hf ha hb
  have hne : (Icc a b ∩ f ⁻¹' {0}).Nonempty := ⟨s0, Ioo_subset_Icc_self hs0, hfs0⟩
  have hbdd : BddAbove (Icc a b ∩ f ⁻¹' {0}) := ⟨b, fun x hx => hx.1.2⟩
  have htZ : sSup (Icc a b ∩ f ⁻¹' {0}) ∈ Icc a b ∩ f ⁻¹' {0} := hZc.csSup_mem hne hbdd
  set t := sSup (Icc a b ∩ f ⁻¹' {0})
  have hft : f t = 0 := htZ.2
  have hta : a < t := by
    refine lt_of_le_of_ne htZ.1.1 fun h => ?_
    rw [← h] at hft
    linarith
  have htb : t < b := by
    refine lt_of_le_of_ne htZ.1.2 fun h => ?_
    rw [h] at hft
    linarith
  refine ⟨t, ⟨hta, htb⟩, hft, fun s hs => ?_⟩
  have has : a ≤ s := by linarith [hs.1]
  by_contra hle
  have hle' : f s ≤ 0 := not_lt.mp hle
  rcases hle'.lt_or_eq with hlt | heq
  · obtain ⟨r, hr, hfr⟩ := exists_zero_of_sign_change hs.2
      (hf.mono (Icc_subset_Icc has le_rfl)) hlt hb
    have hrZ : r ∈ Icc a b ∩ f ⁻¹' {0} := ⟨⟨by linarith [hr.1], hr.2.le⟩, hfr⟩
    have : r ≤ t := le_csSup hbdd hrZ
    linarith [hr.1, hs.1]
  · have hsZ : s ∈ Icc a b ∩ f ⁻¹' {0} := ⟨⟨has, hs.2⟩, heq⟩
    have : s ≤ t := le_csSup hbdd hsZ
    linarith [hs.1]

/-! ### Part B: scalar form, general load -/

/-- **A stagnation point of the wake-side flow, scalar form.**  `Vout ≥ 0` is the speed
on the outer side, `Vin` the signed tangential velocity on the wake side (positive when
it has the direction of the outer flow), `Vout² - Vin² = lam2` the Bernoulli jump
(`lam2 = λ² = -2b`).  If `Vin` is continuous, negative at the inner end and positive at
the outer end, then somewhere in between `Vin = 0`, `Vout = λ`, the mean velocity is
`λ/2` and the strength is `λ`. -/
theorem exists_stagnation_of_sign_change {Vout Vin : ℝ → ℝ} {lam2 a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn Vin (Icc a b))
    (hjump : ∀ s ∈ Icc a b, Vout s ^ 2 - Vin s ^ 2 = lam2)
    (hout : ∀ s ∈ Icc a b, 0 ≤ Vout s)
    (ha : Vin a < 0) (hb : 0 < Vin b) :
    ∃ s ∈ Ioo a b, Vin s = 0 ∧ Vout s = Real.sqrt lam2 ∧
      (Vout s + Vin s) / 2 = Real.sqrt lam2 / 2 ∧ Vout s - Vin s = Real.sqrt lam2 := by
  obtain ⟨s, hs, h0⟩ := exists_zero_of_sign_change hab hcont ha hb
  have hsI : s ∈ Icc a b := Ioo_subset_Icc_self hs
  have hv : Vout s ^ 2 = lam2 := by
    have := hjump s hsI
    rw [h0] at this
    linarith
  have hV : Vout s = Real.sqrt lam2 := by
    rw [← hv, Real.sqrt_sq (hout s hsI)]
  refine ⟨s, hs, h0, hV, ?_, ?_⟩
  · rw [h0, hV, add_zero]
  · rw [h0, hV, sub_zero]

/-- At a stagnation point the strength times the mean velocity is `λ²/2 = -b`. -/
theorem stagnation_strength_mul_mean {lam2 : ℝ} (h : 0 ≤ lam2) :
    Real.sqrt lam2 * (Real.sqrt lam2 / 2) = lam2 / 2 := by
  have := Real.mul_self_sqrt h
  linear_combination this / 2

/-! ### Part C: the flow -/

/-- **Signed wake-side velocity on the sheet**: the component of `v⁻` along the direction
of `v⁺` (zero if `v⁺ = 0`).  For `v⁻ = c • v⁺` it is `c |v⁺|`. -/
def Flow.signedWake (F : Flow) (s : ℝ) : ℝ :=
  ((F.velMinus s).1 * (F.velPlus s).1 + (F.velMinus s).2 * (F.velPlus s).2) /
    eucl (F.velPlus s)

/-- **Co-directional one-sided velocities at `s`** (strictly: `c > 0`). -/
def CoDirectionalAt (F : Flow) (s : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ F.velMinus s = c • F.velPlus s

section SignedWake

variable (F : Flow) {s c : ℝ}

/-- `signedWake = c |v⁺|`. -/
theorem Flow.signedWake_eq_coeff (hpar : F.velMinus s = c • F.velPlus s)
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) :
    F.signedWake s = c * eucl (F.velPlus s) := by
  have hpos := eucl_pos_of_ne (F.velPlus_ne_zero_of_jump hj)
  have hsq := eucl_sq (F.velPlus s)
  have hee : eucl (F.velPlus s) * eucl (F.velPlus s) =
      (F.velPlus s).1 ^ 2 + (F.velPlus s).2 ^ 2 := by
    rw [← hsq]; ring
  have hnum : c * (F.velPlus s).1 * (F.velPlus s).1 + c * (F.velPlus s).2 * (F.velPlus s).2
      = c * eucl (F.velPlus s) * eucl (F.velPlus s) := by
    linear_combination (-c) * hee
  rw [Flow.signedWake, hpar]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [hnum, mul_div_assoc, div_self hpos.ne', mul_one]

/-- Counter-direction makes the signed wake velocity negative. -/
theorem Flow.signedWake_neg_of_counter (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9)
    (h : CounterDirectionalAt F s) : F.signedWake s < 0 := by
  obtain ⟨c, hc, hpar⟩ := h
  have hpos := eucl_pos_of_ne (F.velPlus_ne_zero_of_jump hj)
  rw [F.signedWake_eq_coeff hpar hj]
  exact mul_neg_of_neg_of_pos hc hpos

/-- Co-direction makes the signed wake velocity positive. -/
theorem Flow.signedWake_pos_of_co (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9)
    (h : CoDirectionalAt F s) : 0 < F.signedWake s := by
  obtain ⟨c, hc, hpar⟩ := h
  have hpos := eucl_pos_of_ne (F.velPlus_ne_zero_of_jump hj)
  rw [F.signedWake_eq_coeff hpar hj]
  exact mul_pos hc hpos

/-- With collinearity, a positive signed wake velocity is co-direction. -/
theorem Flow.co_of_signedWake_pos (hpar : F.velMinus s = c • F.velPlus s)
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9)
    (h : 0 < F.signedWake s) : CoDirectionalAt F s := by
  have hpos := eucl_pos_of_ne (F.velPlus_ne_zero_of_jump hj)
  rw [F.signedWake_eq_coeff hpar hj] at h
  have hc : 0 < c := by
    by_contra hc
    have hc' : c ≤ 0 := not_lt.mp hc
    nlinarith
  exact ⟨c, hc, hpar⟩

/-- With collinearity, a vanishing signed wake velocity is a stagnation point. -/
theorem Flow.velMinus_eq_zero_of_signedWake (hpar : F.velMinus s = c • F.velPlus s)
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9)
    (h : F.signedWake s = 0) : c = 0 ∧ F.velMinus s = 0 := by
  have hpos := eucl_pos_of_ne (F.velPlus_ne_zero_of_jump hj)
  rw [F.signedWake_eq_coeff hpar hj] at h
  have hc : c = 0 := (mul_eq_zero.mp h).resolve_right hpos.ne'
  exact ⟨hc, (F.coeff_eq_zero_iff hpar hj).mp hc⟩

end SignedWake

/-- **Continuity of the signed wake velocity** where `v⁺, v⁻` are continuous and
`v⁺ ≠ 0`. -/
theorem Flow.continuousOn_signedWake (F : Flow) {S : Set ℝ}
    (hp : ContinuousOn F.velPlus S) (hm : ContinuousOn F.velMinus S)
    (hne : ∀ s ∈ S, F.velPlus s ≠ 0) : ContinuousOn F.signedWake S := by
  have hnum : ContinuousOn (fun s => (F.velMinus s).1 * (F.velPlus s).1 +
      (F.velMinus s).2 * (F.velPlus s).2) S :=
    ((continuous_fst.comp_continuousOn hm).mul (continuous_fst.comp_continuousOn hp)).add
      ((continuous_snd.comp_continuousOn hm).mul (continuous_snd.comp_continuousOn hp))
  have heu : ContinuousOn (fun s => eucl (F.velPlus s)) S := by
    change ContinuousOn (fun s => Real.sqrt ((F.velPlus s).1 ^ 2 + (F.velPlus s).2 ^ 2)) S
    exact Real.continuous_sqrt.comp_continuousOn (((continuous_fst.comp_continuousOn hp).pow 2).add
      ((continuous_snd.comp_continuousOn hp).pow 2))
  change ContinuousOn (fun s => ((F.velMinus s).1 * (F.velPlus s).1 +
      (F.velMinus s).2 * (F.velPlus s).2) / eucl (F.velPlus s)) S
  exact hnum.div heu fun s hs => (eucl_pos_of_ne (hne s hs)).ne'

/-- The values at a wake-side stagnation point with the jump `8/9`:
`|v⁺| = 2√2/3`, `γ = 2√2/3`, signed mean `√2/3`. -/
theorem Flow.values_at_stagnation (F : Flow) {s : ℝ}
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9)
    (h0 : F.velMinus s = 0) :
    eucl (F.velPlus s) = 2 * Real.sqrt 2 / 3 ∧ F.gamma s = 2 * Real.sqrt 2 / 3 ∧
      F.signedMean s = Real.sqrt 2 / 3 := by
  have hpar : F.velMinus s = (0 : ℝ) • F.velPlus s := by rw [h0, zero_smul]
  have hv : eucl (F.velPlus s) = 2 * Real.sqrt 2 / 3 := by
    have h1 : eucl (F.velPlus s) ^ 2 = 8 / 9 := by
      rw [h0, show eucl (0 : ℝ × ℝ) = 0 by simp [eucl]] at hj
      linarith
    rw [← sqrt_eight_ninths, ← h1, Real.sqrt_sq (eucl_nonneg _)]
  refine ⟨hv, (F.gamma_eq_iff_stagnation hpar hj).1.mpr rfl, ?_⟩
  rw [F.signedMean_eq_coeff hpar hj, hv]
  ring

/-- **Existence of an outermost wake-side stagnation point on a piece of the sheet.**
Hypotheses on `[s₁, s₂]`: the jump `8/9`, collinearity, continuity of `v⁺` and `v⁻`;
counter-direction at `s₁`, co-direction at `s₂`. -/
theorem Flow.exists_stagnation_on_sheet (F : Flow) {s₁ s₂ : ℝ} (h12 : s₁ ≤ s₂)
    (hjump : ∀ s ∈ Icc s₁ s₂, eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9)
    (hcol : ∀ s ∈ Icc s₁ s₂, ∃ c : ℝ, F.velMinus s = c • F.velPlus s)
    (hp : ContinuousOn F.velPlus (Icc s₁ s₂)) (hm : ContinuousOn F.velMinus (Icc s₁ s₂))
    (hcounter : CounterDirectionalAt F s₁) (hco : CoDirectionalAt F s₂) :
    ∃ t ∈ Ioo s₁ s₂, F.velMinus t = 0 ∧ eucl (F.velPlus t) = 2 * Real.sqrt 2 / 3 ∧
      F.gamma t = 2 * Real.sqrt 2 / 3 ∧ F.signedMean t = Real.sqrt 2 / 3 ∧
      ∀ s ∈ Ioc t s₂, CoDirectionalAt F s := by
  have h1I : s₁ ∈ Icc s₁ s₂ := ⟨le_rfl, h12⟩
  have h2I : s₂ ∈ Icc s₁ s₂ := ⟨h12, le_rfl⟩
  have hcont := F.continuousOn_signedWake hp hm
    fun s hs => F.velPlus_ne_zero_of_jump (hjump s hs)
  obtain ⟨t, ht, hft, hpos⟩ := exists_last_zero_of_sign_change h12 hcont
    (F.signedWake_neg_of_counter (hjump s₁ h1I) hcounter)
    (F.signedWake_pos_of_co (hjump s₂ h2I) hco)
  have htI : t ∈ Icc s₁ s₂ := Ioo_subset_Icc_self ht
  obtain ⟨c, hpar⟩ := hcol t htI
  have h0 := (F.velMinus_eq_zero_of_signedWake hpar (hjump t htI) hft).2
  obtain ⟨hv, hg, hmean⟩ := F.values_at_stagnation (hjump t htI) h0
  refine ⟨t, ht, h0, hv, hg, hmean, fun s hs => ?_⟩
  have hsI : s ∈ Icc s₁ s₂ := ⟨by linarith [ht.1, hs.1], hs.2⟩
  obtain ⟨c', hpar'⟩ := hcol s hsI
  exact F.co_of_signedWake_pos hpar' (hjump s hsI) (hpos s hs)

/-- **The same for a Betz flow with the position of the sheet**: jump and collinearity are
proved (`sheet_jump_betz_of_position`, `collinearOnSheet`); the hypotheses left are the
continuity of `v⁺, v⁻` on `[s₁, s₂]` and the orientations at the two ends. -/
theorem IsBetzFlow.exists_stagnation_on_sheet {F : Flow} (h : IsBetzFlow F)
    (outer_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (wake_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    {s₁ s₂ : ℝ} (h0 : 0 < s₁) (h12 : s₁ ≤ s₂)
    (hp : ContinuousOn F.velPlus (Icc s₁ s₂)) (hm : ContinuousOn F.velMinus (Icc s₁ s₂))
    (hcounter : CounterDirectionalAt F s₁) (hco : CoDirectionalAt F s₂) :
    ∃ t ∈ Ioo s₁ s₂, F.velMinus t = 0 ∧ eucl (F.velPlus t) = 2 * Real.sqrt 2 / 3 ∧
      F.gamma t = 2 * Real.sqrt 2 / 3 ∧ F.signedMean t = Real.sqrt 2 / 3 ∧
      ∀ s ∈ Ioc t s₂, CoDirectionalAt F s :=
  F.exists_stagnation_on_sheet h12
    (fun s hs => h.sheet_jump_betz_of_position (lt_of_lt_of_le h0 hs.1)
      (outer_side s (lt_of_lt_of_le h0 hs.1)) (wake_side s (lt_of_lt_of_le h0 hs.1)))
    (fun s hs => h.collinearOnSheet outer_side wake_side s (lt_of_lt_of_le h0 hs.1))
    hp hm hcounter hco

/-- **Edge form.**  For a Betz flow with the position of the sheet: if `v⁺, v⁻` are
continuous on `(0, s₂]`, the flow is counter-directional at all sheet points close to
the edge (`s → 0⁺`, as in the Schmidt–Sparenberg state) and co-directional at `s₂`, then
there is an outermost wake-side stagnation point in `(0, s₂)`. -/
theorem IsBetzFlow.exists_stagnation_of_edge_counterflow {F : Flow} (h : IsBetzFlow F)
    (outer_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (wake_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    {s₂ : ℝ} (hs₂ : 0 < s₂)
    (hp : ContinuousOn F.velPlus (Ioc 0 s₂)) (hm : ContinuousOn F.velMinus (Ioc 0 s₂))
    (hedge : ∀ᶠ s in 𝓝[>] (0 : ℝ), CounterDirectionalAt F s)
    (hco : CoDirectionalAt F s₂) :
    ∃ t ∈ Ioo 0 s₂, F.velMinus t = 0 ∧ eucl (F.velPlus t) = 2 * Real.sqrt 2 / 3 ∧
      F.gamma t = 2 * Real.sqrt 2 / 3 ∧ F.signedMean t = Real.sqrt 2 / 3 ∧
      ∀ s ∈ Ioc t s₂, CoDirectionalAt F s := by
  have hI : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 s₂ := Ioo_mem_nhdsGT hs₂
  obtain ⟨s₁, hc1, hs1⟩ := (hedge.and hI).exists
  have hsub : Icc s₁ s₂ ⊆ Ioc 0 s₂ := fun x hx => ⟨lt_of_lt_of_le hs1.1 hx.1, hx.2⟩
  obtain ⟨t, ht, rest⟩ := h.exists_stagnation_on_sheet outer_side wake_side hs1.1 hs1.2.le
    (hp.mono hsub) (hm.mono hsub) hc1 hco
  exact ⟨t, ⟨lt_trans hs1.1 ht.1, ht.2⟩, rest⟩

/-- **The same with the hypotheses on the strength**: `γ > 2√2/3` at `s₁` and
`γ < 2√2/3` at `s₂` (by `CounterFlow` these are counter- and co-direction). -/
theorem IsBetzFlow.exists_stagnation_of_gamma {F : Flow} (h : IsBetzFlow F)
    (outer_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (wake_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    {s₁ s₂ : ℝ} (h0 : 0 < s₁) (h12 : s₁ ≤ s₂)
    (hp : ContinuousOn F.velPlus (Icc s₁ s₂)) (hm : ContinuousOn F.velMinus (Icc s₁ s₂))
    (hg1 : 2 * Real.sqrt 2 / 3 < F.gamma s₁) (hg2 : F.gamma s₂ < 2 * Real.sqrt 2 / 3) :
    ∃ t ∈ Ioo s₁ s₂, F.velMinus t = 0 ∧ eucl (F.velPlus t) = 2 * Real.sqrt 2 / 3 ∧
      F.gamma t = 2 * Real.sqrt 2 / 3 ∧ F.signedMean t = Real.sqrt 2 / 3 ∧
      ∀ s ∈ Ioc t s₂, CoDirectionalAt F s := by
  have hs2 : 0 < s₂ := lt_of_lt_of_le h0 h12
  have hj1 := h.sheet_jump_betz_of_position h0 (outer_side s₁ h0) (wake_side s₁ h0)
  have hj2 := h.sheet_jump_betz_of_position hs2 (outer_side s₂ hs2) (wake_side s₂ hs2)
  obtain ⟨c1, hpar1⟩ := h.collinearOnSheet outer_side wake_side s₁ h0
  obtain ⟨c2, hpar2⟩ := h.collinearOnSheet outer_side wake_side s₂ hs2
  have hcounter : CounterDirectionalAt F s₁ :=
    ⟨c1, (F.gamma_gt_iff_coeff_neg hpar1 hj1).mp hg1, hpar1⟩
  have hc2 : 0 ≤ c2 := (F.gamma_le_iff_coeff_nonneg hpar2 hj2).mp hg2.le
  have hc2' : c2 ≠ 0 := by
    intro hz
    have := (F.gamma_eq_iff_stagnation hpar2 hj2).1.mpr hz
    linarith
  have hco : CoDirectionalAt F s₂ := ⟨c2, lt_of_le_of_ne hc2 (Ne.symm hc2'), hpar2⟩
  exact h.exists_stagnation_on_sheet outer_side wake_side h0 h12 hp hm hcounter hco

end

end BADE
