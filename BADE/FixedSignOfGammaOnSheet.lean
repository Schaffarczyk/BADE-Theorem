/-
  BADE – the circulation density of the sheet has a fixed sign
  =============================================================

  No `sorry`.  Continues `CounterFlow.lean` and `StagnationPoint.lean`.  The strength
  `Flow.gamma = |v⁺ - v⁻|` is a magnitude.  For vortex-sheet theory (a sign condition in
  the spirit of Delort) what matters is the SIGNED circulation density, the tangential
  component of the velocity jump,
    `Flow.signedGamma s = (v⁺ - v⁻) · Γ'(s) / |Γ'(s)|`.
  Here it is shown that, for a Betz flow with the position of the sheet, this density has
  ONE sign along the whole sheet, also in the counter-flow region near the edge (inside
  the wake-side stagnation point of `StagnationPoint.lean`), provided the outer one-sided
  velocity `v⁺` is continuous along the sheet.

  Part A, pointwise (no continuity).  At a sheet point with the jump `8/9`, `v⁻ = c • v⁺`
  and `v⁺ = l • Γ'` (`Γ' ≠ 0`):
    * `(v⁺ - v⁻) · v⁺ = (1 - c)|v⁺|² > 0` (`Flow.jump_dot_velPlus_pos`): the jump points
      along the outer velocity, for EITHER sign of `c`;
    * `γ > 0`, `|signedGamma| = γ`, and `signedGamma` has the sign of the tangential
      component `Flow.tangentialPlus s = v⁺ · Γ'(s)` of the outer velocity, which does not
      vanish (`Flow.signedGamma_pointwise`).
  `IsBetzFlow.velPlus_parallel_tangent`: `v⁺` is a multiple of `Γ'` (tangency
  `sheet_tangentPlus`, `sheet_regular`); with `CounterFlow` (jump, collinearity) all of
  Part A holds at every sheet point of a Betz flow (`IsBetzFlow.signedGamma_pointwise`).

  Part B, along the sheet.  `fixed_sign_of_ne_zero`: a continuous, nowhere vanishing real
  function on a preconnected set has one sign (intermediate value theorem).
  `Γ'` is continuous on `s > 0` (`sheet_smooth`, `C²`), so `tangentialPlus` is continuous
  where `v⁺` is.  `IsBetzFlow.signedGamma_fixed_sign_on`: on every preconnected
  `S ⊆ (0, ∞)` on which `v⁺` is continuous there is `σ = ±1` with
  `signedGamma s = σ γ s`, `γ s > 0` and `σ · (v⁺ · Γ')(s) > 0` for all `s ∈ S`.
  `IsBetzFlow.signedGamma_fixed_sign`: the same on the whole sheet `s > 0`.
  `IsBetzFlow.signedGamma_eq_gamma_of_one_point`: if moreover `v⁺ · Γ' > 0` at one sheet
  point, then `σ = 1`: `signedGamma = γ > 0` everywhere.
  `IsBetzFlow.signedGamma_same_sign_counter_co`: at a counter-directional point and a
  co-directional point the signed densities have the same sign; the change of orientation
  of the wake-side flow at the stagnation point does not change the sign of the vorticity.

  Named HYPOTHESES (not proved here for any flow):
    * the position of the sheet (`outer_side`, `wake_side`, as in `CounterFlow`);
    * continuity of `v⁺` along the sheet (only `v⁺`: continuity of `v⁻`, needed in
      `StagnationPoint`, is NOT used).

  Scope.  This is a statement about a flow that is ASSUMED to exist (`IsBetzFlow`).
  It does not prove existence (L1): an existence proof via vortex-sheet compactness
  would need the fixed sign uniformly for approximating flows, before a limit exists;
  Delort's theorem concerns the planar initial value problem, not this steady
  axisymmetric problem with a disc force; and a weak solution with measure vorticity
  would not yet give a sheet on the streamline `ψ = ψ(E)`.  The sign of the azimuthal
  vorticity itself is `± signedGamma` with a convention-dependent overall sign (choice of
  normal and orientation of the parameter `s`).  The BADE conjecture is not proved.
-/
import Mathlib
import BADE.StagnationPoint

open Filter Topology Set

namespace BADE

noncomputable section

/-- **Tangential component of the outer velocity** against the (unnormalised) tangent
`Γ'(s)` of the sheet. -/
def Flow.tangentialPlus (F : Flow) (s : ℝ) : ℝ :=
  (F.velPlus s).1 * (deriv F.sheet s).1 + (F.velPlus s).2 * (deriv F.sheet s).2

/-- **Signed circulation density of the sheet**: the component of the jump `v⁺ - v⁻`
along the unit tangent `Γ'(s)/|Γ'(s)|`. -/
def Flow.signedGamma (F : Flow) (s : ℝ) : ℝ :=
  ((F.velPlus s - F.velMinus s).1 * (deriv F.sheet s).1 +
      (F.velPlus s - F.velMinus s).2 * (deriv F.sheet s).2) / eucl (deriv F.sheet s)

/-! ### Part A: pointwise -/

/-- The tangent is orthogonal to the normal. -/
theorem Flow.tangent_orth_normal (F : Flow) (s : ℝ) :
    (deriv F.sheet s).1 * (F.normal s).1 + (deriv F.sheet s).2 * (F.normal s).2 = 0 := by
  simp only [Flow.normal]; ring

/-- On a Betz flow the outer velocity is a multiple of the tangent. -/
theorem IsBetzFlow.velPlus_parallel_tangent {F : Flow} (h : IsBetzFlow F) {s : ℝ}
    (hs : 0 < s) : ∃ l : ℝ, F.velPlus s = l • deriv F.sheet s :=
  exists_smul_of_orthogonal (h.normal_ne_zero hs) (h.sheet_regular s hs)
    (F.tangent_orth_normal s) (h.sheet_tangentPlus s hs)

section Pointwise

variable (F : Flow) {s c l : ℝ}

/-- **The jump points along the outer velocity**: `(v⁺ - v⁻) · v⁺ = (1 - c)|v⁺|² > 0`,
for either sign of `c`. -/
theorem Flow.jump_dot_velPlus_pos (hpar : F.velMinus s = c • F.velPlus s)
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) :
    (F.velPlus s - F.velMinus s).1 * (F.velPlus s).1 +
        (F.velPlus s - F.velMinus s).2 * (F.velPlus s).2 =
      (1 - c) * eucl (F.velPlus s) ^ 2 ∧
    0 < (F.velPlus s - F.velMinus s).1 * (F.velPlus s).1 +
        (F.velPlus s - F.velMinus s).2 * (F.velPlus s).2 := by
  have hc := F.coeff_bounds hpar hj
  have hpos := eucl_pos_of_ne (F.velPlus_ne_zero_of_jump hj)
  have hsq := eucl_sq (F.velPlus s)
  have heq : (F.velPlus s - F.velMinus s).1 * (F.velPlus s).1 +
      (F.velPlus s - F.velMinus s).2 * (F.velPlus s).2 =
      (1 - c) * eucl (F.velPlus s) ^ 2 := by
    rw [hpar, hsq]
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have : 0 < 1 - c := by linarith [hc.2]
  positivity

/-- **Pointwise sign relation.**  With the jump `8/9`, `v⁻ = c • v⁺`, `v⁺ = l • Γ'` and
`Γ' ≠ 0`: `γ > 0`, `|signedGamma| = γ`, `signedGamma · (v⁺ · Γ') > 0` and `v⁺ · Γ' ≠ 0`. -/
theorem Flow.signedGamma_pointwise (hpar : F.velMinus s = c • F.velPlus s)
    (hj : eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9)
    (hl : F.velPlus s = l • deriv F.sheet s) (hτ : deriv F.sheet s ≠ 0) :
    0 < F.gamma s ∧ |F.signedGamma s| = F.gamma s ∧
      0 < F.signedGamma s * F.tangentialPlus s ∧ F.tangentialPlus s ≠ 0 := by
  have hc := F.coeff_bounds hpar hj
  have h1c : 0 < 1 - c := by linarith [hc.2]
  have he := eucl_pos_of_ne hτ
  have hsq := eucl_sq (deriv F.sheet s)
  have hl0 : l ≠ 0 := by
    intro h0
    apply F.velPlus_ne_zero_of_jump hj
    rw [hl, h0, zero_smul]
  have hl2 : 0 < l ^ 2 := lt_of_le_of_ne (sq_nonneg l) (Ne.symm (pow_ne_zero 2 hl0))
  set τ := deriv F.sheet s with hτdef
  have hd : F.velPlus s - F.velMinus s = ((1 - c) * l) • τ := by
    rw [hpar, hl]
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> ring
  have hee : eucl τ * eucl τ = τ.1 ^ 2 + τ.2 ^ 2 := by rw [← hsq]; ring
  -- the tangential component of `v⁺`
  have htp : F.tangentialPlus s = l * (eucl τ * eucl τ) := by
    rw [Flow.tangentialPlus, ← hτdef, hl, hee]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  -- the signed density
  have hsg : F.signedGamma s = (1 - c) * l * eucl τ := by
    have hnum : ((1 - c) * l) * τ.1 * τ.1 + ((1 - c) * l) * τ.2 * τ.2 =
        (1 - c) * l * eucl τ * eucl τ := by
      linear_combination (-((1 - c) * l)) * hee
    rw [Flow.signedGamma, ← hτdef, hd]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [hnum, mul_div_assoc, div_self he.ne', mul_one]
  -- the magnitude
  have hg : F.gamma s = (1 - c) * |l| * eucl τ := by
    rw [Flow.gamma, hd, eucl_smul, abs_mul, abs_of_pos h1c]
  have hal : 0 < |l| := abs_pos.mpr hl0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hg]; positivity
  · rw [hsg, hg, abs_mul, abs_mul, abs_of_pos h1c, abs_of_pos he]
  · rw [hsg, htp]
    have : (1 - c) * l * eucl τ * (l * (eucl τ * eucl τ)) =
        (1 - c) * l ^ 2 * (eucl τ * eucl τ * eucl τ) := by ring
    rw [this]
    positivity
  · rw [htp]
    exact mul_ne_zero hl0 (mul_pos he he).ne'

end Pointwise

/-- **Pointwise sign relation on a Betz flow** with the position of the sheet:
no further hypothesis. -/
theorem IsBetzFlow.signedGamma_pointwise {F : Flow} (h : IsBetzFlow F)
    (outer_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (wake_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    {s : ℝ} (hs : 0 < s) :
    0 < F.gamma s ∧ |F.signedGamma s| = F.gamma s ∧
      0 < F.signedGamma s * F.tangentialPlus s ∧ F.tangentialPlus s ≠ 0 := by
  have hj := h.sheet_jump_betz_of_position hs (outer_side s hs) (wake_side s hs)
  obtain ⟨c, hpar⟩ := h.collinearOnSheet outer_side wake_side s hs
  obtain ⟨l, hl⟩ := h.velPlus_parallel_tangent hs
  exact F.signedGamma_pointwise hpar hj hl (h.sheet_regular s hs)

/-! ### Part B: along the sheet -/

/-- **A continuous nowhere vanishing function on a preconnected set has one sign.** -/
theorem fixed_sign_of_ne_zero {f : ℝ → ℝ} {S : Set ℝ} (hS : IsPreconnected S)
    (hf : ContinuousOn f S) (hne : ∀ s ∈ S, f s ≠ 0) :
    (∀ s ∈ S, 0 < f s) ∨ (∀ s ∈ S, f s < 0) := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩⟩ := hc
  obtain ⟨t, ht, hft⟩ := hS.intermediate_value ha hb hf ⟨hfa, hfb⟩
  exact hne t ht hft

/-- The tangent `Γ'` is continuous on `s > 0` (the sheet is `C²` there). -/
theorem IsBetzFlow.continuousOn_tangent {F : Flow} (h : IsBetzFlow F) :
    ContinuousOn (deriv F.sheet) (Ioi 0) :=
  h.sheet_smooth.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)

/-- `v⁺ · Γ'` is continuous where `v⁺` is. -/
theorem IsBetzFlow.continuousOn_tangentialPlus {F : Flow} (h : IsBetzFlow F) {S : Set ℝ}
    (hS0 : S ⊆ Ioi 0) (hp : ContinuousOn F.velPlus S) :
    ContinuousOn F.tangentialPlus S := by
  have ht := h.continuousOn_tangent.mono hS0
  exact ((continuous_fst.comp_continuousOn hp).mul (continuous_fst.comp_continuousOn ht)).add
    ((continuous_snd.comp_continuousOn hp).mul (continuous_snd.comp_continuousOn ht))

/-- **Fixed sign of the circulation density on a piece of the sheet.**  On a preconnected
`S ⊆ (0, ∞)` on which `v⁺` is continuous there is one sign `σ = ±1` with
`signedGamma = σ γ`, `γ > 0` and `σ (v⁺ · Γ') > 0` throughout `S`. -/
theorem IsBetzFlow.signedGamma_fixed_sign_on {F : Flow} (h : IsBetzFlow F)
    (outer_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (wake_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    {S : Set ℝ} (hS : IsPreconnected S) (hS0 : S ⊆ Ioi 0) (hp : ContinuousOn F.velPlus S) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s ∈ S,
      F.signedGamma s = σ * F.gamma s ∧ 0 < F.gamma s ∧ 0 < σ * F.tangentialPlus s := by
  have hpt : ∀ s ∈ S, 0 < F.gamma s ∧ |F.signedGamma s| = F.gamma s ∧
      0 < F.signedGamma s * F.tangentialPlus s ∧ F.tangentialPlus s ≠ 0 := fun s hs =>
    h.signedGamma_pointwise outer_side wake_side (show (0 : ℝ) < s from hS0 hs)
  rcases fixed_sign_of_ne_zero hS (h.continuousOn_tangentialPlus hS0 hp)
      (fun s hs => (hpt s hs).2.2.2) with hpos | hneg
  · refine ⟨1, Or.inl rfl, fun s hs => ?_⟩
    obtain ⟨hg, habs, hprod, -⟩ := hpt s hs
    have ht := hpos s hs
    have hsg : 0 < F.signedGamma s := pos_of_mul_pos_left hprod ht.le
    refine ⟨?_, hg, by linarith⟩
    rw [← habs, abs_of_pos hsg, one_mul]
  · refine ⟨-1, Or.inr rfl, fun s hs => ?_⟩
    obtain ⟨hg, habs, hprod, -⟩ := hpt s hs
    have ht := hneg s hs
    have hsg : F.signedGamma s < 0 := by
      by_contra hc
      push Not at hc
      nlinarith
    refine ⟨?_, hg, by linarith⟩
    rw [← habs, abs_of_neg hsg]; ring

/-- **Fixed sign of the circulation density along the whole sheet**, if `v⁺` is continuous
on `s > 0`: `signedGamma = σ γ` with one `σ = ±1`, and `γ > 0`.  This includes the
counter-flow region near the edge. -/
theorem IsBetzFlow.signedGamma_fixed_sign {F : Flow} (h : IsBetzFlow F)
    (outer_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (wake_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    (hp : ContinuousOn F.velPlus (Ioi 0)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s, 0 < s →
      F.signedGamma s = σ * F.gamma s ∧ 0 < F.gamma s ∧ 0 < σ * F.tangentialPlus s := by
  obtain ⟨σ, hσ, hall⟩ :=
    h.signedGamma_fixed_sign_on outer_side wake_side isPreconnected_Ioi subset_rfl hp
  exact ⟨σ, hσ, fun s hs => hall s hs⟩

/-- **Orientation fixed by one point**: if moreover the outer velocity runs along the
parameter (`v⁺ · Γ' > 0`) at one sheet point, then `signedGamma = γ > 0` everywhere. -/
theorem IsBetzFlow.signedGamma_eq_gamma_of_one_point {F : Flow} (h : IsBetzFlow F)
    (outer_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (wake_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    (hp : ContinuousOn F.velPlus (Ioi 0)) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (h₀ : 0 < F.tangentialPlus s₀) :
    ∀ s, 0 < s → F.signedGamma s = F.gamma s ∧ 0 < F.signedGamma s := by
  obtain ⟨σ, hσ, hall⟩ := h.signedGamma_fixed_sign outer_side wake_side hp
  have hσ1 : σ = 1 := by
    rcases hσ with h1 | h1
    · exact h1
    · have := (hall s₀ hs₀).2.2
      rw [h1] at this
      linarith
  intro s hs
  obtain ⟨hsg, hg, -⟩ := hall s hs
  rw [hσ1, one_mul] at hsg
  exact ⟨hsg, hsg ▸ hg⟩

/-- **Same sign across the stagnation point**: at a counter-directional point `s₁` and a
co-directional point `s₂` the signed circulation densities have the same sign. -/
theorem IsBetzFlow.signedGamma_same_sign_counter_co {F : Flow} (h : IsBetzFlow F)
    (outer_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (wake_side : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    (hp : ContinuousOn F.velPlus (Ioi 0)) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (_hcounter : CounterDirectionalAt F s₁) (_hco : CoDirectionalAt F s₂) :
    0 < F.signedGamma s₁ * F.signedGamma s₂ := by
  obtain ⟨σ, hσ, hall⟩ := h.signedGamma_fixed_sign outer_side wake_side hp
  obtain ⟨h1, hg1, -⟩ := hall s₁ hs₁
  obtain ⟨h2, hg2, -⟩ := hall s₂ hs₂
  rw [h1, h2]
  have : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have : σ * F.gamma s₁ * (σ * F.gamma s₂) = F.gamma s₁ * F.gamma s₂ := by
    linear_combination (F.gamma s₁ * F.gamma s₂) * this
  rw [this]
  positivity

end

end BADE
