/-
  BADE – mean speed, sheet strength and transit time; the edge on an annulus (L4E)
  ================================================================================

  No `sorry`.  This file proves consequences of the Bernoulli jump
  `|v⁺|² - |v⁻|² = 8/9` on the sheet that need no speed bound, and a finite-range
  form of the edge statement BADE 2.

  Part A, real algebra.  For `a, b ≥ 0` with `a² - b² = J > 0`:
  `a ≥ √J`, `(a + b)/2 ≥ √J/2`, `(a - b) (a + b)/2 = J/2`, `a - b ≤ √J`.
  For `J = 8/9`: `√J = 2√2/3`.

  Part B, on the sheet.
    * `Flow.meanSpeed_ge_of_jump`: the jump alone gives the mean speed
      `(|v⁺| + |v⁻|)/2 ≥ √2/3`; the mean speed on the sheet never stagnates.
      No speed bound is used.
    * `CoDirectionalOnSheet F` (a named hypothesis, NOT proved for any flow):
      the two one-sided velocities are positively parallel at every point of the
      sheet.  `IsBetzFlow` contains tangency of both one-sided velocities to the
      sheet; that makes them parallel, but not positively parallel (they might
      point in opposite directions).  Co-directionality is an extra hypothesis.
      CORRECTION (see `CounterFlow.lean`): it is expected to hold only on the part
      of the sheet outside the stagnation point of the wake-side flow, and to FAIL
      in the edge state.  In the Schmidt–Sparenberg spiral the wake-side velocity
      on the sheet is `-e^{-π}` times the outer one (`ssVel_add_two_pi`), i.e.
      opposed; numerical evidence (manuscript in preparation) shows one wake-side
      stagnation point on the sheet with co-direction on one side and
      counter-direction on the other.
    * Under co-directionality and the jump: `γ = |v⁺| - |v⁻|`, `γ · mean = 4/9`,
      `γ ≤ 2√2/3`.
    * `IsBetzFlow.boundedStrength_of_coDirectional`: BADE 1 (`BoundedStrength`)
      with the constant `2√2/3`, without a speed bound `M`, IF the one-sided
      velocities are co-directional on the whole sheet.  Because that hypothesis is
      expected to fail near the edge, this theorem does NOT apply to the conjectured
      flow near the edge, and BADE 1 is not obtained from it.  Where the velocities
      are opposed, `γ > 2√2/3` (`CounterFlow.lean`).  The lower bound
      `γ ≥ 4/(9M)` of `Flow.gamma_bounds_betz` still needs `M`.

  Part C, integrated form.  `γ = (4/9) / mean` pointwise, hence
  `∫_a^b γ ds = (4/9) ∫_a^b ds / mean` and `∫_a^b γ ds ≤ (2√2/3)(b - a)` for
  `0 < a ≤ b`.  No integrability hypothesis is needed (the first is an equality of
  integrands on `[a, b]`; the second is a bound of a bounded integrand).
  CAUTION: `FlowDefs` does not require `s` to be arclength (the sheet is any regular
  `C²` curve).  The statements are about the parameter `s`.  Only if `s` is arclength
  is `∫ γ ds` the vortex mass of the sheet piece and `∫ ds / mean` a transit time
  ("vortex mass = 4/9 × transit time"); this reading is a remark, not a theorem here.

  Part D, the edge on an annulus (L4E).  `SpiralEdgeOnAnnulus F θ σ c ρ₀ δ ε`: the
  spiral law `|θ + σ ln ρ - c| ≤ ε` at every sheet point with `ρ₀ ≤ ρ ≤ δ`; `L4E F ρ₀ δ ε`
  asks for some polar angle `θ`, sign `σ` and constant `c` with that property.  This is
  what a numerical computation, which never reaches `ρ = 0`, can test.
    * `spiralEdge_param_of_schmidtSparenberg`: BADE 2 (`SchmidtSparenbergEdge`) gives,
      for every `ε > 0`, a PARAMETER bound `η > 0` such that the law holds with error
      `ε` for `0 < s < η`.  The limit in `SchmidtSparenbergEdge` is taken in the
      parameter `s → 0⁺`, not in `ρ → 0`.
    * `EdgeOnlyAtStart F`: away from `s = 0` the sheet stays away from the edge.
      `IsBetzFlow.edgeOnlyAtStart` derives it from `IsBetzFlow` and the hypothesis
      that no sheet point with `s > 0` is the edge point itself.
    * `spiralEdge_annulus_of_schmidtSparenberg`, `L4E_of_schmidtSparenberg`: BADE 2 and
      `EdgeOnlyAtStart` give, for every `ε > 0`, a radius `δ > 0` such that L4E holds
      on every annulus `ρ₀ ≤ ρ ≤ δ`.
    * `SpiralEdgeOnAnnulus.winding`: two sheet points in the annulus satisfy
      `|(θ₁ - θ₂) + σ (ln ρ₁ - ln ρ₂)| ≤ 2ε` (winding count).
  L4E does NOT bound the arclength of the sheet in the annulus: closeness of the
  angle to the spiral law is a `C⁰` statement and says nothing about the length
  of the curve (it may oscillate about the spiral).  No such bound is claimed.

  Not proved: L4E for the real flow (it follows from BADE 2 = L4, which is open),
  finite length of the sheet near the edge; L1–L4 are unchanged.  Co-directionality
  is not proved and is expected to be false near the edge (see Part B and
  `CounterFlow.lean`).
-/
import Mathlib
import BADE.SpeedBound

open Filter Topology Set

namespace BADE

noncomputable section

/-! ### Part A: real algebra -/

theorem sqrt_le_of_sq_sub_sq {a b J : ℝ} (ha : 0 ≤ a) (hj : a ^ 2 - b ^ 2 = J) :
    Real.sqrt J ≤ a := by
  have h : J ≤ a ^ 2 := by nlinarith [sq_nonneg b]
  calc Real.sqrt J ≤ Real.sqrt (a ^ 2) := Real.sqrt_le_sqrt h
    _ = a := Real.sqrt_sq ha

theorem mean_ge_of_sq_sub_sq {a b J : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : a ^ 2 - b ^ 2 = J) :
    Real.sqrt J / 2 ≤ (a + b) / 2 := by
  have := sqrt_le_of_sq_sub_sq ha hj
  linarith

theorem sub_mul_mean_of_sq_sub_sq {a b J : ℝ} (hj : a ^ 2 - b ^ 2 = J) :
    (a - b) * ((a + b) / 2) = J / 2 := by
  rw [← hj]; ring

theorem sub_le_sqrt_of_sq_sub_sq {a b J : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 < J)
    (hj : a ^ 2 - b ^ 2 = J) : a - b ≤ Real.sqrt J := by
  have h1 := sqrt_le_of_sq_sub_sq ha hj
  have hs : 0 < Real.sqrt J := Real.sqrt_pos.mpr hJ
  have hss : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt hJ.le
  by_contra hc
  push Not at hc
  have : Real.sqrt J * Real.sqrt J < (a - b) * (a + b) :=
    mul_lt_mul hc (by linarith) hs (by linarith)
  nlinarith

/-- `√(8/9) = 2√2/3`. -/
theorem sqrt_eight_ninths : Real.sqrt (8 / 9) = 2 * Real.sqrt 2 / 3 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : (8 / 9 : ℝ) = (2 * Real.sqrt 2 / 3) ^ 2 := by
    rw [div_pow, mul_pow, h2]; norm_num
  rw [e, Real.sqrt_sq (by positivity)]

/-- **Betz jump, the algebra.**  `a² - b² = 8/9` with `a, b ≥ 0` gives
mean `≥ √2/3`, `(a - b) · mean = 4/9` and `a - b ≤ 2√2/3`. -/
theorem betz_jump_algebra {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hj : a ^ 2 - b ^ 2 = 8 / 9) :
    Real.sqrt 2 / 3 ≤ (a + b) / 2 ∧ (a - b) * ((a + b) / 2) = 4 / 9 ∧
      a - b ≤ 2 * Real.sqrt 2 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · have := mean_ge_of_sq_sub_sq ha hb hj
    rw [sqrt_eight_ninths] at this
    linarith
  · rw [sub_mul_mean_of_sq_sub_sq hj]; norm_num
  · have := sub_le_sqrt_of_sq_sub_sq ha hb (by norm_num) hj
    rwa [sqrt_eight_ninths] at this

/-! ### Part B: on the sheet -/

/-- Mean of the two one-sided speeds on the sheet. -/
def Flow.meanSpeed (F : Flow) (s : ℝ) : ℝ :=
  (eucl (F.velPlus s) + eucl (F.velMinus s)) / 2

/-- **No stagnation of the mean speed.**  The jump `|v⁺|² - |v⁻|² = 8/9` at `s` alone
gives `(|v⁺| + |v⁻|)/2 ≥ √2/3`.  No speed bound is used. -/
theorem Flow.meanSpeed_ge_of_jump (F : Flow) {s : ℝ}
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) :
    Real.sqrt 2 / 3 ≤ F.meanSpeed s :=
  (betz_jump_algebra (eucl_nonneg _) (eucl_nonneg _) hj).1

/-- The same for a Betz flow with the position of the sheet, at every `s > 0`. -/
theorem IsBetzFlow.meanSpeed_ge {F : Flow} (h : IsBetzFlow F)
    (outer_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (wake_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s)) :
    ∀ s, 0 < s → Real.sqrt 2 / 3 ≤ F.meanSpeed s := fun s hs =>
  F.meanSpeed_ge_of_jump (h.sheet_jump_betz_of_position hs (outer_side s hs) (wake_side s hs))

/-- **Hypothesis (not proved): co-directional one-sided velocities.**  At every point
of the sheet the velocity on the `-` side is a non-negative multiple of the velocity
on the `+` side.  `IsBetzFlow` only makes both tangent to the sheet (hence collinear,
`IsBetzFlow.collinearOnSheet` in `CounterFlow.lean`, with a coefficient of either sign).
Expected to hold only outside the stagnation point of the wake-side flow on the sheet and
to FAIL in the edge state, where the wake-side velocity is opposed to the outer one (in the
Schmidt–Sparenberg spiral it is `-e^{-π}` times the outer one).  See `CounterFlow.lean`. -/
def CoDirectionalOnSheet (F : Flow) : Prop :=
  ∀ s, 0 < s → ∃ c : ℝ, 0 ≤ c ∧ F.velMinus s = c • F.velPlus s

theorem eucl_smul (c : ℝ) (a : ℝ × ℝ) : eucl (c • a) = |c| * eucl a := by
  simp only [eucl, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show (c * a.1) ^ 2 + (c * a.2) ^ 2 = c ^ 2 * (a.1 ^ 2 + a.2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Under co-directionality and a positive jump, `γ = |v⁺| - |v⁻|`. -/
theorem Flow.gamma_eq_sub_of_coDirectional (F : Flow) {s c : ℝ} (hc : 0 ≤ c)
    (hpar : F.velMinus s = c • F.velPlus s)
    (hj : 0 < eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2) :
    F.gamma s = eucl (F.velPlus s) - eucl (F.velMinus s) := by
  have hm : eucl (F.velMinus s) = c * eucl (F.velPlus s) := by
    rw [hpar, eucl_smul, abs_of_nonneg hc]
  have hd : F.velPlus s - F.velMinus s = (1 - c) • F.velPlus s := by
    rw [hpar, sub_smul, one_smul]
  have ha := eucl_nonneg (F.velPlus s)
  have hc1 : c < 1 := by
    rw [hm] at hj
    by_contra hcon
    push Not at hcon
    have h1 : 1 ≤ c ^ 2 := by nlinarith
    have : eucl (F.velPlus s) ^ 2 ≤ (c * eucl (F.velPlus s)) ^ 2 := by
      rw [mul_pow]
      nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (eucl (F.velPlus s)))]
    linarith
  rw [Flow.gamma, hd, eucl_smul, abs_of_pos (by linarith), hm]
  ring

/-- **Sheet strength from the jump**, under co-directionality at `s`:
`γ = |v⁺| - |v⁻|`, `γ · mean = 4/9`, `γ ≤ 2√2/3`. -/
theorem Flow.gamma_of_jump_coDirectional (F : Flow) {s c : ℝ} (hc : 0 ≤ c)
    (hpar : F.velMinus s = c • F.velPlus s)
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) :
    F.gamma s = eucl (F.velPlus s) - eucl (F.velMinus s) ∧
      F.gamma s * F.meanSpeed s = 4 / 9 ∧ F.gamma s ≤ 2 * Real.sqrt 2 / 3 := by
  have hg := F.gamma_eq_sub_of_coDirectional hc hpar (by rw [hj]; norm_num)
  obtain ⟨-, h2, h3⟩ := betz_jump_algebra (eucl_nonneg _) (eucl_nonneg _) hj
  refine ⟨hg, ?_, ?_⟩
  · rw [hg, Flow.meanSpeed]; exact h2
  · rw [hg]; exact h3

/-- **BADE 1 under co-directionality.**  A Betz flow with the position of the sheet and
co-directional one-sided velocities on the WHOLE sheet has `γ ≤ 2√2/3` there, hence
`BoundedStrength F`.  No bound `M` of the speed is used.  The lower bound
`γ ≥ 4/(9M)` (`Flow.gamma_bounds_betz`) still needs `M`.  Co-directionality is a
hypothesis, not proved for any flow and expected to FAIL near the edge (opposed
one-sided velocities, `γ > 2√2/3` there: `CounterFlow.lean`); so this theorem does not
apply to the conjectured flow near the edge. -/
theorem IsBetzFlow.gamma_le_of_coDirectional {F : Flow} (h : IsBetzFlow F)
    (outer_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (wake_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    (hcd : CoDirectionalOnSheet F) :
    ∀ s, 0 < s → F.gamma s * F.meanSpeed s = 4 / 9 ∧ F.gamma s ≤ 2 * Real.sqrt 2 / 3 := by
  intro s hs
  obtain ⟨c, hc, hpar⟩ := hcd s hs
  obtain ⟨-, h2, h3⟩ := F.gamma_of_jump_coDirectional hc hpar
    (h.sheet_jump_betz_of_position hs (outer_side s hs) (wake_side s hs))
  exact ⟨h2, h3⟩

theorem IsBetzFlow.boundedStrength_of_coDirectional {F : Flow} (h : IsBetzFlow F)
    (outer_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (wake_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    (hcd : CoDirectionalOnSheet F) : BoundedStrength F :=
  ⟨2 * Real.sqrt 2 / 3, fun s hs => (h.gamma_le_of_coDirectional outer_side wake_side hcd s hs).2⟩

/-! ### Part C: integrated form (in the sheet parameter `s`)

All results of this part assume `CoDirectionalOnSheet F` on the whole sheet and therefore
share its restriction: they are not expected to apply to the conjectured flow near the
edge.  For either orientation `γ · signedMean = 4/9` holds pointwise with the signed mean
of `CounterFlow.lean`; an integrated form with it is not stated. -/

/-- Pointwise: `γ = (4/9) / mean`. -/
theorem IsBetzFlow.gamma_eq_div_meanSpeed {F : Flow} (h : IsBetzFlow F)
    (outer_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (wake_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    (hcd : CoDirectionalOnSheet F) {s : ℝ} (hs : 0 < s) :
    F.gamma s = 4 / 9 * (1 / F.meanSpeed s) := by
  have h1 := (h.gamma_le_of_coDirectional outer_side wake_side hcd s hs).1
  have hm : 0 < F.meanSpeed s :=
    lt_of_lt_of_le (by positivity) (h.meanSpeed_ge outer_side wake_side s hs)
  field_simp
  linarith

/-- **"Vortex mass = 4/9 × transit time", in the parameter `s`.**  For `0 < a`:
`∫_a^b γ ds = (4/9) ∫_a^b ds / mean`.  If `s` is arclength, the left side is the
vortex mass of the sheet piece and the integral on the right a transit time; `FlowDefs`
does not make `s` arclength, so this reading is a remark only. -/
theorem IsBetzFlow.integral_gamma_eq {F : Flow} (h : IsBetzFlow F)
    (outer_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (wake_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    (hcd : CoDirectionalOnSheet F) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ s in a..b, F.gamma s = 4 / 9 * ∫ s in a..b, 1 / F.meanSpeed s := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hs0 : 0 < s := lt_of_lt_of_le (lt_min ha hb) hs.1
  exact h.gamma_eq_div_meanSpeed outer_side wake_side hcd hs0

/-- **Integrated bound.**  For `0 < a ≤ b`: `∫_a^b γ ds ≤ (2√2/3)(b - a)`. -/
theorem IsBetzFlow.integral_gamma_le {F : Flow} (h : IsBetzFlow F)
    (outer_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (wake_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    (hcd : CoDirectionalOnSheet F) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ s in a..b, F.gamma s ≤ 2 * Real.sqrt 2 / 3 * (b - a) := by
  have hn : ‖∫ s in a..b, F.gamma s‖ ≤ 2 * Real.sqrt 2 / 3 * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    have hs0 : 0 < s := by
      rw [Set.uIoc_of_le hab] at hs
      exact ha.trans hs.1
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F.gamma s from eucl_nonneg _)]
    exact (h.gamma_le_of_coDirectional outer_side wake_side hcd s hs0).2
  rw [abs_of_nonneg (by linarith)] at hn
  exact (le_abs_self _).trans (by rwa [Real.norm_eq_abs] at hn)

/-! ### Part D: the edge on an annulus (L4E) -/

/-- The spiral law with error `ε` at every sheet point with `ρ₀ ≤ ρ ≤ δ`, for a given
polar angle `θ`, sign `σ` and constant `c`. -/
def SpiralEdgeOnAnnulus (F : Flow) (θ : ℝ → ℝ) (σ c ρ₀ δ ε : ℝ) : Prop :=
  ∀ s, 0 < s → ρ₀ ≤ rho (F.sheet s) → rho (F.sheet s) ≤ δ →
    |θ s + σ * Real.log (rho (F.sheet s)) - c| ≤ ε

/-- **L4E**: the finite-range edge statement.  Same polar representation as in
`SchmidtSparenbergEdge`; the spiral law holds with error `ε` on the annulus
`ρ₀ ≤ ρ ≤ δ`. -/
def L4E (F : Flow) (ρ₀ δ ε : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioi 0) ∧
    (∀ s, 0 < s → F.sheet s - edgePt =
      (rho (F.sheet s) * Real.cos (θ s), rho (F.sheet s) * Real.sin (θ s))) ∧
    ∃ σ c : ℝ, (σ = 1 ∨ σ = -1) ∧ SpiralEdgeOnAnnulus F θ σ c ρ₀ δ ε

/-- **BADE 2 gives the law on a parameter range.**  The limit in
`SchmidtSparenbergEdge` is in the parameter `s → 0⁺`: for every `ε > 0` there is
`η > 0` with the law for `0 < s < η`. -/
theorem spiralEdge_param_of_schmidtSparenberg {F : Flow} (hSS : SchmidtSparenbergEdge F) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioi 0) ∧
      (∀ s, 0 < s → F.sheet s - edgePt =
        (rho (F.sheet s) * Real.cos (θ s), rho (F.sheet s) * Real.sin (θ s))) ∧
      ∃ σ c : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ ε, 0 < ε → ∃ η, 0 < η ∧
        ∀ s, 0 < s → s < η → |θ s + σ * Real.log (rho (F.sheet s)) - c| ≤ ε := by
  obtain ⟨θ, hθ, hpol, σ, c, hσ, hlim⟩ := hSS
  refine ⟨θ, hθ, hpol, σ, c, hσ, fun ε hε => ?_⟩
  obtain ⟨η, hη, hη'⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim ε hε
  refine ⟨η, hη, fun s hs hsη => ?_⟩
  have hd : dist s 0 < η := by rwa [Real.dist_eq, sub_zero, abs_of_pos hs]
  have := hη' (Set.mem_Ioi.mpr hs) hd
  rw [Real.dist_eq] at this
  exact this.le

/-- **Hypothesis: the sheet comes near the edge only at its start.**  For every
`η > 0` the points with `s ≥ η` keep a positive distance from the edge. -/
def EdgeOnlyAtStart (F : Flow) : Prop :=
  ∀ η, 0 < η → ∃ δ, 0 < δ ∧ ∀ s, η ≤ s → δ ≤ rho (F.sheet s)

theorem abs_fst_le_rho (q : ℝ × ℝ) : |q.1| ≤ rho q := by
  have : q.1 = (q - edgePt).1 := by simp [edgePt]
  rw [this, rho, eucl, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (q - edgePt).2])

theorem rho_pos_of_ne {q : ℝ × ℝ} (hq : q ≠ edgePt) : 0 < rho q := by
  rw [rho, eucl]
  apply Real.sqrt_pos.mpr
  by_contra hc
  push Not at hc
  have h1 : (q - edgePt).1 = 0 := by nlinarith [sq_nonneg (q - edgePt).1, sq_nonneg (q - edgePt).2]
  have h2 : (q - edgePt).2 = 0 := by nlinarith [sq_nonneg (q - edgePt).1, sq_nonneg (q - edgePt).2]
  exact hq (sub_eq_zero.mp (Prod.ext h1 h2))

theorem continuous_rho : Continuous rho := by
  unfold rho eucl
  fun_prop

/-- `EdgeOnlyAtStart` follows from `IsBetzFlow` if no sheet point with `s > 0` is the
edge itself. -/
theorem IsBetzFlow.edgeOnlyAtStart {F : Flow} (h : IsBetzFlow F)
    (hne : ∀ s, 0 < s → F.sheet s ≠ edgePt) : EdgeOnlyAtStart F := by
  intro η hη
  obtain ⟨K, hK⟩ := eventually_atTop.mp (tendsto_atTop.mp h.sheet_downstream 1)
  set K' := max K η with hK'
  have hcont : ContinuousOn (fun s => rho (F.sheet s)) (Icc η K') :=
    continuous_rho.comp_continuousOn
      (h.sheet_smooth.continuousOn.mono fun x hx => lt_of_lt_of_le hη hx.1)
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (le_max_right K η)) hcont
  have hm : 0 < rho (F.sheet s₀) := rho_pos_of_ne (hne s₀ (lt_of_lt_of_le hη hs₀.1))
  refine ⟨min 1 (rho (F.sheet s₀)), lt_min one_pos hm, fun s hs => ?_⟩
  by_cases hsK : s ≤ K'
  · exact (min_le_right _ _).trans (hmin ⟨hs, hsK⟩)
  · push Not at hsK
    have h1 : (1 : ℝ) ≤ (F.sheet s).1 := hK s ((le_max_left K η).trans hsK.le)
    have h2 := abs_fst_le_rho (F.sheet s)
    exact (min_le_left _ _).trans (h1.trans ((le_abs_self _).trans h2))

/-- **BADE 2 gives L4E on every annulus near the edge.**  With `EdgeOnlyAtStart`, for
every `ε > 0` there is `δ > 0` such that the law holds with error `ε` at every sheet
point with `ρ ≤ δ`; in particular on every annulus `ρ₀ ≤ ρ ≤ δ`. -/
theorem spiralEdge_annulus_of_schmidtSparenberg {F : Flow} (hSS : SchmidtSparenbergEdge F)
    (hE : EdgeOnlyAtStart F) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioi 0) ∧
      (∀ s, 0 < s → F.sheet s - edgePt =
        (rho (F.sheet s) * Real.cos (θ s), rho (F.sheet s) * Real.sin (θ s))) ∧
      ∃ σ c : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧
        ∀ ρ₀ : ℝ, SpiralEdgeOnAnnulus F θ σ c ρ₀ δ ε := by
  obtain ⟨θ, hθ, hpol, σ, c, hσ, hp⟩ := spiralEdge_param_of_schmidtSparenberg hSS
  refine ⟨θ, hθ, hpol, σ, c, hσ, fun ε hε => ?_⟩
  obtain ⟨η, hη, hη'⟩ := hp ε hε
  obtain ⟨δ, hδ, hδ'⟩ := hE η hη
  refine ⟨δ / 2, by positivity, fun ρ₀ s hs _ hρ => hη' s hs ?_⟩
  by_contra hc
  push Not at hc
  have := hδ' s hc
  linarith

/-- The same as an `L4E` statement. -/
theorem L4E_of_schmidtSparenberg {F : Flow} (hSS : SchmidtSparenbergEdge F)
    (hE : EdgeOnlyAtStart F) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ ρ₀ : ℝ, L4E F ρ₀ δ ε := by
  obtain ⟨θ, hθ, hpol, σ, c, hσ, h⟩ := spiralEdge_annulus_of_schmidtSparenberg hSS hE
  obtain ⟨δ, hδ, hδ'⟩ := h ε hε
  exact ⟨δ, hδ, fun ρ₀ => ⟨θ, hθ, hpol, σ, c, hσ, hδ' ρ₀⟩⟩

/-- **Winding count on the annulus.**  For two sheet points in the annulus
`|(θ s₁ - θ s₂) + σ (ln ρ₁ - ln ρ₂)| ≤ 2ε`.  (No bound on the arclength follows.) -/
theorem SpiralEdgeOnAnnulus.winding {F : Flow} {θ : ℝ → ℝ} {σ c ρ₀ δ ε : ℝ}
    (h : SpiralEdgeOnAnnulus F θ σ c ρ₀ δ ε) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (h₁ : ρ₀ ≤ rho (F.sheet s₁)) (h₁' : rho (F.sheet s₁) ≤ δ)
    (h₂ : ρ₀ ≤ rho (F.sheet s₂)) (h₂' : rho (F.sheet s₂) ≤ δ) :
    |(θ s₁ - θ s₂) + σ * (Real.log (rho (F.sheet s₁)) - Real.log (rho (F.sheet s₂)))|
      ≤ 2 * ε := by
  have a := abs_le.mp (h s₁ hs₁ h₁ h₁')
  have b := abs_le.mp (h s₂ hs₂ h₂ h₂')
  rw [abs_le]
  constructor <;> nlinarith [a.1, a.2, b.1, b.2]

end

end BADE
