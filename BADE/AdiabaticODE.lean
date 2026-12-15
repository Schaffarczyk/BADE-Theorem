/-
  BADE – the perturbed adiabatic ODE
  ==================================

  The adiabatic law (`Adiabatic.lean`) is the ODE `dB/dξ = -2B³`, `ξ = ln ρ`, for the
  turning rate `B` of the slowly turning spiral.  For the actual sheet it can at best
  hold up to an error, `B' = -2B³ (1 + o(1))` or `|B'/B³ + 2| ≤ c B²`
  (`AdiabaticStatement.lean`).  This file proves what such a *perturbed* equation
  implies for `B` itself.  No `sorry`.

  * `adiabatic_rate_of_limit`
       if `B > 0`, `B' / B³ → -2` as `ξ → ∞`, then `4 ξ B(ξ)² → 1`,
       i.e. `B ~ (4 ln ρ)^{-1/2}`; in particular `B → 0`
       (`adiabatic_sq_tendsto_zero`).  Nothing about the size of `B` is assumed.
  * `adiabatic_rate_in_rho`: the same in the variable `ρ`, `4 ln ρ · B(ln ρ)² → 1`.
  * `inner_rate_of_adiabatic_limit`: applied to the turning rate `B = -Θ'` of
       `adiabatic_inner_conjecture`: the conclusion of that conjecture implies
       `4 ξ B² → 1`.  (The conjecture itself stays unproved.)
  * `adiabatic_log_correction`
       if `B → 0` and `|B'/B³ + 2| ≤ c B²` eventually, then
       `|1/B² - 4ξ| ≤ K + c ln ξ`: the error `O(B²)` changes `1/B²` only by a
       logarithm.
  * `adiabatic_range_bound`
       on a finite range `[ξ₁, ξ₂]` (the form of `AdiabaticOnRange`): if
       `|B'/B³ + 2| ≤ c B²` and `c B² ≤ β` there, then
       `|1/B(ξ₂)² - 1/B(ξ₁)² - 4 (ξ₂ - ξ₁)| ≤ 2β (ξ₂ - ξ₁)`.
  * `tendsto_div_of_tendsto_hasDerivAt`: the auxiliary fact used throughout,
       `f' → L` implies `f(x)/x → L`.

  Relation to the "Potential Theoretic Reduction to ODE" of Li–Lin–Weiss–Xie
  (arXiv:2608.18913, Fig. 1): there a representation formula is evaluated on the free
  surface and turned into a perturbed integral equation for the profile (steps 1–7);
  the last steps analyse the ODE and pass from the perturbed to the unperturbed
  equation (steps 8–9, "Tauberian step").  This file is only the analogue of the last
  steps for the adiabatic law, and only in the simplest form (a first-order ODE for
  `B`, perturbation already in differential form).  The hard part for BADE, deriving
  the perturbed equation for the actual sheet from the Biot–Savart / Plemelj
  representation with an error bound, is NOT done here.
-/
import Mathlib

open Filter Topology Set

namespace BADE

noncomputable section

/-! ### Monotonicity from a sign of the derivative -/

/-- A function whose derivative is `≥ 0` on a convex set is monotone there. -/
theorem monotoneOn_of_hasDerivAt_nonneg {D : Set ℝ} (hD : Convex ℝ D) {g g' : ℝ → ℝ}
    (hg : ∀ x ∈ D, HasDerivAt g (g' x) x) (h0 : ∀ x ∈ D, 0 ≤ g' x) : MonotoneOn g D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD
    (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h0 x (interior_subset hx))

/-- A function whose derivative is `≤ 0` on a convex set is antitone there. -/
theorem antitoneOn_of_hasDerivAt_nonpos {D : Set ℝ} (hD : Convex ℝ D) {g g' : ℝ → ℝ}
    (hg : ∀ x ∈ D, HasDerivAt g (g' x) x) (h0 : ∀ x ∈ D, g' x ≤ 0) : AntitoneOn g D :=
  antitoneOn_of_hasDerivWithinAt_nonpos hD
    (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hg x (interior_subset hx)).hasDerivWithinAt)
    (fun x hx => h0 x (interior_subset hx))

/-- **`f' → L` implies `f(x)/x → L`** as `x → ∞`. -/
theorem tendsto_div_of_tendsto_hasDerivAt {f f' : ℝ → ℝ} {L : ℝ}
    (hf : ∀ᶠ x in atTop, HasDerivAt f (f' x) x) (hL : Tendsto f' atTop (𝓝 L)) :
    Tendsto (fun x => f x / x) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hf.and (Metric.tendsto_nhds.1 hL _ hε2))
  set a' := max a 1 with ha'
  have hsub : ∀ x ∈ Ici a', a ≤ x := fun x hx => le_trans (le_max_left _ _) hx
  have hfd : ∀ x ∈ Ici a', HasDerivAt f (f' x) x := fun x hx => (ha x (hsub x hx)).1
  have hfL : ∀ x ∈ Ici a', |f' x - L| < ε / 2 := fun x hx => by
    have := (ha x (hsub x hx)).2
    rwa [Real.dist_eq] at this
  have hup : AntitoneOn (fun x => f x - (L + ε / 2) * x) (Ici a') :=
    antitoneOn_of_hasDerivAt_nonpos (convex_Ici a')
      (g' := fun x => f' x - (L + ε / 2))
      (fun x hx => ((hfd x hx).sub ((hasDerivAt_id' x).const_mul (L + ε / 2))).congr_deriv
        (by ring))
      (fun x hx => by
        have := (abs_lt.1 (hfL x hx)).2
        show f' x - (L + ε / 2) ≤ 0
        linarith)
  have hlow : MonotoneOn (fun x => f x - (L - ε / 2) * x) (Ici a') :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ici a')
      (g' := fun x => f' x - (L - ε / 2))
      (fun x hx => ((hfd x hx).sub ((hasDerivAt_id' x).const_mul (L - ε / 2))).congr_deriv
        (by ring))
      (fun x hx => by
        have := (abs_lt.1 (hfL x hx)).1
        show 0 ≤ f' x - (L - ε / 2)
        linarith)
  set C₁ := f a' - (L + ε / 2) * a' with hC₁
  set C₂ := f a' - (L - ε / 2) * a' with hC₂
  filter_upwards [eventually_ge_atTop a', eventually_gt_atTop (2 * (|C₁| + |C₂|) / ε)]
    with x hx hxK
  have hx0 : 0 < x := lt_of_lt_of_le one_pos (le_trans (le_max_right a 1) hx)
  have h1 : f x - (L + ε / 2) * x ≤ C₁ := hup (Set.mem_Ici.2 le_rfl) hx hx
  have h2 : C₂ ≤ f x - (L - ε / 2) * x := hlow (Set.mem_Ici.2 le_rfl) hx hx
  have hK : 2 * (|C₁| + |C₂|) < x * ε := (div_lt_iff₀ hε).1 hxK
  have e : f x / x - L = (f x - L * x) / x := by field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hx0, div_lt_iff₀ hx0, abs_lt]
  constructor
  · linarith [neg_abs_le C₂, abs_nonneg C₁]
  · linarith [le_abs_self C₁, abs_nonneg C₂]

/-! ### The perturbed adiabatic law -/

/-- The derivative of `1/B²` is `-2 B'/B³`. -/
theorem hasDerivAt_inv_sq {B : ℝ → ℝ} {b ξ : ℝ} (hB : HasDerivAt B b ξ) (hne : B ξ ≠ 0) :
    HasDerivAt (fun η => (B η ^ 2)⁻¹) (-2 * (b / B ξ ^ 3)) ξ := by
  have h := (hB.pow 2).inv (pow_ne_zero 2 hne)
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- **Rate of the perturbed adiabatic law.**  If `B > 0` and `B'/B³ → -2` as
`ξ = ln ρ → ∞`, then `4 ξ B(ξ)² → 1`, i.e. `B ~ 1/(2 √(ln ρ))`.  No smallness of `B`
is assumed; it follows. -/
theorem adiabatic_rate_of_limit {B B' : ℝ → ℝ}
    (hpos : ∀ᶠ ξ in atTop, 0 < B ξ) (hB : ∀ᶠ ξ in atTop, HasDerivAt B (B' ξ) ξ)
    (hlaw : Tendsto (fun ξ => B' ξ / B ξ ^ 3) atTop (𝓝 (-2))) :
    Tendsto (fun ξ => 4 * ξ * B ξ ^ 2) atTop (𝓝 1) := by
  have hd : ∀ᶠ ξ in atTop,
      HasDerivAt (fun η => (B η ^ 2)⁻¹) (-2 * (B' ξ / B ξ ^ 3)) ξ := by
    filter_upwards [hpos, hB] with ξ hp hb
    exact hasDerivAt_inv_sq hb hp.ne'
  have hL : Tendsto (fun ξ => -2 * (B' ξ / B ξ ^ 3)) atTop (𝓝 4) := by
    convert hlaw.const_mul (-2) using 2
    norm_num
  have hq := tendsto_div_of_tendsto_hasDerivAt hd hL
  have h4 : Tendsto (fun ξ => 4 / ((B ξ ^ 2)⁻¹ / ξ)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (4 : ℝ))).div hq (by norm_num : (4 : ℝ) ≠ 0)
    rwa [div_self (by norm_num : (4 : ℝ) ≠ 0)] at this
  refine h4.congr' ?_
  filter_upwards [hpos, eventually_gt_atTop 0] with ξ hp hξ
  field_simp

/-- Under the hypotheses of `adiabatic_rate_of_limit`, `B² → 0`. -/
theorem adiabatic_sq_tendsto_zero {B B' : ℝ → ℝ}
    (hpos : ∀ᶠ ξ in atTop, 0 < B ξ) (hB : ∀ᶠ ξ in atTop, HasDerivAt B (B' ξ) ξ)
    (hlaw : Tendsto (fun ξ => B' ξ / B ξ ^ 3) atTop (𝓝 (-2))) :
    Tendsto (fun ξ => B ξ ^ 2) atTop (𝓝 0) := by
  have h := (adiabatic_rate_of_limit hpos hB hlaw).div_atTop
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ξ hξ
  simp only [id]
  field_simp

/-- **The same in the variable `ρ`**: `4 ln ρ · B(ln ρ)² → 1` as `ρ → ∞`. -/
theorem adiabatic_rate_in_rho {B B' : ℝ → ℝ}
    (hpos : ∀ᶠ ξ in atTop, 0 < B ξ) (hB : ∀ᶠ ξ in atTop, HasDerivAt B (B' ξ) ξ)
    (hlaw : Tendsto (fun ξ => B' ξ / B ξ ^ 3) atTop (𝓝 (-2))) :
    Tendsto (fun ρ => 4 * Real.log ρ * B (Real.log ρ) ^ 2) atTop (𝓝 1) :=
  (adiabatic_rate_of_limit hpos hB hlaw).comp Real.tendsto_log_atTop

/-- **Consequence of the conclusion of `adiabatic_inner_conjecture`.**  For the
turning rate `B = -Θ'` of a sheet with polar angle `Θ(ln ρ)`: if `B > 0` far out,
`B` is differentiable there and `B'/B³ → -2`, then `4 ξ B² → 1`. -/
theorem inner_rate_of_adiabatic_limit {Θ : ℝ → ℝ}
    (hdiff : ∀ᶠ ξ in atTop, DifferentiableAt ℝ (fun η => -deriv Θ η) ξ)
    (hpos : ∀ᶠ ξ in atTop, 0 < -deriv Θ ξ)
    (hlaw : Tendsto (fun ξ => deriv (fun η => -deriv Θ η) ξ / (-deriv Θ ξ) ^ 3)
      atTop (𝓝 (-2))) :
    Tendsto (fun ξ => 4 * ξ * (-deriv Θ ξ) ^ 2) atTop (𝓝 1) :=
  adiabatic_rate_of_limit (B := fun η => -deriv Θ η)
    (B' := deriv (fun η => -deriv Θ η)) hpos
    (hdiff.mono fun _ h => h.hasDerivAt) hlaw

/-- **Logarithmic correction.**  If `B > 0`, `B → 0` and `|B'/B³ + 2| ≤ c B²`
eventually, then `1/B² = 4ξ + O(ln ξ)`: there is `K` with
`|1/B(ξ)² - 4ξ| ≤ K + c ln ξ` for all large `ξ`. -/
theorem adiabatic_log_correction {B B' : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hpos : ∀ᶠ ξ in atTop, 0 < B ξ) (hB : ∀ᶠ ξ in atTop, HasDerivAt B (B' ξ) ξ)
    (hzero : Tendsto B atTop (𝓝 0))
    (hlaw : ∀ᶠ ξ in atTop, |B' ξ / B ξ ^ 3 + 2| ≤ c * B ξ ^ 2) :
    ∃ K : ℝ, ∀ᶠ ξ in atTop, |(B ξ ^ 2)⁻¹ - 4 * ξ| ≤ K + c * Real.log ξ := by
  have hsq : Tendsto (fun ξ => c * B ξ ^ 2) atTop (𝓝 0) := by
    simpa using (hzero.pow 2).const_mul c
  have hlim : Tendsto (fun ξ => B' ξ / B ξ ^ 3) atTop (𝓝 (-2)) := by
    have h0 : Tendsto (fun ξ => B' ξ / B ξ ^ 3 + 2) atTop (𝓝 0) :=
      squeeze_zero_norm' (hlaw.mono fun ξ h => by rwa [Real.norm_eq_abs]) hsq
    have := h0.add_const (-2)
    simp only [zero_add, add_neg_cancel_right] at this
    exact this
  have hle : ∀ᶠ ξ in atTop, 4 * ξ * B ξ ^ 2 ≤ 2 :=
    (adiabatic_rate_of_limit hpos hB hlim).eventually (ge_mem_nhds (by norm_num))
  obtain ⟨a, ha⟩ := eventually_atTop.1
    (hpos.and (hB.and (hlaw.and (hle.and (eventually_gt_atTop 0)))))
  have hd : ∀ ξ ∈ Ici a, HasDerivAt (fun η => (B η ^ 2)⁻¹) (-2 * (B' ξ / B ξ ^ 3)) ξ :=
    fun ξ hξ => hasDerivAt_inv_sq (ha ξ hξ).2.1 (ha ξ hξ).1.ne'
  have hbound : ∀ ξ ∈ Ici a, |-2 * (B' ξ / B ξ ^ 3) - 4| ≤ c * ξ⁻¹ := by
    intro ξ hξ
    obtain ⟨-, -, hl, h2, hξ0⟩ := ha ξ hξ
    have e : -2 * (B' ξ / B ξ ^ 3) - 4 = -2 * (B' ξ / B ξ ^ 3 + 2) := by ring
    rw [e, abs_mul, abs_neg, abs_two, ← div_eq_mul_inv, le_div_iff₀ hξ0]
    nlinarith [mul_le_mul_of_nonneg_right hl hξ0.le, mul_le_mul_of_nonneg_left h2 hc]
  have hξpos : ∀ ξ ∈ Ici a, 0 < ξ := fun ξ hξ => (ha ξ hξ).2.2.2.2
  have hg : AntitoneOn (fun η => (B η ^ 2)⁻¹ - 4 * η - c * Real.log η) (Ici a) :=
    antitoneOn_of_hasDerivAt_nonpos (convex_Ici a)
      (g' := fun ξ => -2 * (B' ξ / B ξ ^ 3) - 4 - c * ξ⁻¹)
      (fun ξ hξ => (((hd ξ hξ).sub ((hasDerivAt_id' ξ).const_mul 4)).sub
        ((Real.hasDerivAt_log (hξpos ξ hξ).ne').const_mul c)).congr_deriv (by ring))
      (fun ξ hξ => by
        have := (abs_le.1 (hbound ξ hξ)).2
        show -2 * (B' ξ / B ξ ^ 3) - 4 - c * ξ⁻¹ ≤ 0
        linarith)
  have hh : MonotoneOn (fun η => (B η ^ 2)⁻¹ - 4 * η + c * Real.log η) (Ici a) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ici a)
      (g' := fun ξ => -2 * (B' ξ / B ξ ^ 3) - 4 + c * ξ⁻¹)
      (fun ξ hξ => (((hd ξ hξ).sub ((hasDerivAt_id' ξ).const_mul 4)).add
        ((Real.hasDerivAt_log (hξpos ξ hξ).ne').const_mul c)).congr_deriv (by ring))
      (fun ξ hξ => by
        have := (abs_le.1 (hbound ξ hξ)).1
        show 0 ≤ -2 * (B' ξ / B ξ ^ 3) - 4 + c * ξ⁻¹
        linarith)
  set G := (B a ^ 2)⁻¹ - 4 * a - c * Real.log a with hG
  set H := (B a ^ 2)⁻¹ - 4 * a + c * Real.log a with hH
  refine ⟨|G| + |H|, ?_⟩
  filter_upwards [eventually_ge_atTop a] with ξ hξ
  have h1 : (B ξ ^ 2)⁻¹ - 4 * ξ - c * Real.log ξ ≤ G := hg (Set.mem_Ici.2 le_rfl) hξ hξ
  have h2 : H ≤ (B ξ ^ 2)⁻¹ - 4 * ξ + c * Real.log ξ := hh (Set.mem_Ici.2 le_rfl) hξ hξ
  rw [abs_le]
  constructor
  · linarith [neg_abs_le H, abs_nonneg G]
  · linarith [le_abs_self G, abs_nonneg H]

/-- **The perturbed law on a finite range** (the form of `AdiabaticOnRange`).  If on
`[ξ₁, ξ₂]` the rate is positive, `|B'/B³ + 2| ≤ c B²` and `c B² ≤ β`, then `1/B²`
grows with slope `4` up to `2β`:
`|1/B(ξ₂)² - 1/B(ξ₁)² - 4 (ξ₂ - ξ₁)| ≤ 2β (ξ₂ - ξ₁)`. -/
theorem adiabatic_range_bound {B B' : ℝ → ℝ} {c β ξ₁ ξ₂ : ℝ} (h12 : ξ₁ ≤ ξ₂)
    (hpos : ∀ ξ ∈ Icc ξ₁ ξ₂, 0 < B ξ) (hB : ∀ ξ ∈ Icc ξ₁ ξ₂, HasDerivAt B (B' ξ) ξ)
    (hlaw : ∀ ξ ∈ Icc ξ₁ ξ₂, |B' ξ / B ξ ^ 3 + 2| ≤ c * B ξ ^ 2)
    (hβ : ∀ ξ ∈ Icc ξ₁ ξ₂, c * B ξ ^ 2 ≤ β) :
    |(B ξ₂ ^ 2)⁻¹ - (B ξ₁ ^ 2)⁻¹ - 4 * (ξ₂ - ξ₁)| ≤ 2 * β * (ξ₂ - ξ₁) := by
  have hd : ∀ ξ ∈ Icc ξ₁ ξ₂,
      HasDerivAt (fun η => (B η ^ 2)⁻¹) (-2 * (B' ξ / B ξ ^ 3)) ξ :=
    fun ξ hξ => hasDerivAt_inv_sq (hB ξ hξ) (hpos ξ hξ).ne'
  have hbound : ∀ ξ ∈ Icc ξ₁ ξ₂, |-2 * (B' ξ / B ξ ^ 3) - 4| ≤ 2 * β := by
    intro ξ hξ
    have e : -2 * (B' ξ / B ξ ^ 3) - 4 = -2 * (B' ξ / B ξ ^ 3 + 2) := by ring
    rw [e, abs_mul, abs_neg, abs_two]
    linarith [hlaw ξ hξ, hβ ξ hξ]
  have hg : AntitoneOn (fun η => (B η ^ 2)⁻¹ - (4 + 2 * β) * η) (Icc ξ₁ ξ₂) :=
    antitoneOn_of_hasDerivAt_nonpos (convex_Icc ξ₁ ξ₂)
      (g' := fun ξ => -2 * (B' ξ / B ξ ^ 3) - (4 + 2 * β))
      (fun ξ hξ => ((hd ξ hξ).sub ((hasDerivAt_id' ξ).const_mul (4 + 2 * β))).congr_deriv
        (by ring))
      (fun ξ hξ => by
        have := (abs_le.1 (hbound ξ hξ)).2
        show -2 * (B' ξ / B ξ ^ 3) - (4 + 2 * β) ≤ 0
        linarith)
  have hh : MonotoneOn (fun η => (B η ^ 2)⁻¹ - (4 - 2 * β) * η) (Icc ξ₁ ξ₂) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Icc ξ₁ ξ₂)
      (g' := fun ξ => -2 * (B' ξ / B ξ ^ 3) - (4 - 2 * β))
      (fun ξ hξ => ((hd ξ hξ).sub ((hasDerivAt_id' ξ).const_mul (4 - 2 * β))).congr_deriv
        (by ring))
      (fun ξ hξ => by
        have := (abs_le.1 (hbound ξ hξ)).1
        show 0 ≤ -2 * (B' ξ / B ξ ^ 3) - (4 - 2 * β)
        linarith)
  have m₁ : ξ₁ ∈ Icc ξ₁ ξ₂ := left_mem_Icc.2 h12
  have m₂ : ξ₂ ∈ Icc ξ₁ ξ₂ := right_mem_Icc.2 h12
  have h1 : (B ξ₂ ^ 2)⁻¹ - (4 + 2 * β) * ξ₂ ≤ (B ξ₁ ^ 2)⁻¹ - (4 + 2 * β) * ξ₁ :=
    hg m₁ m₂ h12
  have h2 : (B ξ₁ ^ 2)⁻¹ - (4 - 2 * β) * ξ₁ ≤ (B ξ₂ ^ 2)⁻¹ - (4 - 2 * β) * ξ₂ :=
    hh m₁ m₂ h12
  rw [abs_le]
  constructor <;> linarith

end

end BADE
