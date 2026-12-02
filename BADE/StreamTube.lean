/-
  BADE, part T7 (continued) – the stream tube via the stream function
  ===================================================================

  Aim: the balances `hB`, `hC`, `hM` assumed in `MomentumTheory.lean`.

  The rectangle balances of `Balances.lean` do not reach the stream tube: the
  axial momentum flux `r (u² + p)` jumps across the sheet, and Mathlib's
  divergence theorem needs continuous fluxes on the whole rectangle.  For the
  mass balance there is a way round this that needs only the one-dimensional
  fundamental theorem of calculus: the Stokes stream function.

  Proved here (no `sorry`):

  1. `IsStreamFunction.flux_eq`
       The mass flux through a radial segment is the difference of `ψ` at its
       ends, even if the segment crosses the sheet at countably many points.
  2. `IsStreamFunction.tube_flux`, `tube_flux_eq`
       Through every cross-section of the stream tube (from the axis to a
       point of the sheet) the flux is the same number `ψ_e`.
       This is the mass balance of the stream tube.
  3. `IsStreamFunction.psi_edge`, `disc_flux`
       `ψ = ψ_e` at the edge, and the flux through the sections `x → 0⁻`,
       `0 ≤ r ≤ 1` tends to `ψ_e`: the flux through the disc is `ψ_e`.
  4. `psi_e_far_wake`
       If the wake becomes a parallel jet (`u → u_w` uniformly on sections
       whose radius tends to `r_w`), then `ψ_e = u_w r_w² / 2`.
       With `u_d := 2 ψ_e` (mean axial velocity through the disc) this is
       `hC :  u_d = u_w r_w²`.
  5. `wake_speed_of_head`
       If the head in the wake is `1/2 - 4/9` (part T1) and `p → 0`, `v → 0`,
       `u → u_w ≥ 0` far downstream, then `u_w = 1/3`.  This is `hB`.
  6. `betz_far_wake_of_flow`
       From 4, 5 and the momentum balance `hM`:  `r_w = √2`, `u_d = 2/3`.

  Assumed, not proved:
  * the existence of the stream function `ψ` (`IsStreamFunction`);
  * the parallel-jet behaviour of the far wake (hypotheses of 4 and 5);
  * the momentum balance `hM : 4/9 = u_d (1 - u_w)`.  It needs a control
    volume containing disc and sheet and the decay of the pressure far from
    the disc; it cannot be obtained from rectangles with Mathlib's divergence
    theorem.  `hM` is now the only one of the three balances that is not
    derived.
-/
import Mathlib
import BADE.Balances
import BADE.MomentumTheory

open Filter Topology Set MeasureTheory

namespace BADE

noncomputable section

/-- The closed meridional half plane `r ≥ 0`. -/
def closedHalfPlane : Set (ℝ × ℝ) := {q | 0 ≤ q.2}

/-- `ψ` is a Stokes stream function of the flow `F`, with value `ψe` on the
sheet: continuous on the closed half plane (in particular across the sheet and
the disc), `∂ψ/∂r = r u` and `∂ψ/∂x = -r v` in the fluid region, `ψ = 0` on the
axis, `ψ = ψe` on the sheet (the sheet is a streamline). -/
structure IsStreamFunction (F : Flow) (ψ : ℝ × ℝ → ℝ) (ψe : ℝ) : Prop where
  cont : ContinuousOn ψ closedHalfPlane
  deriv_r : ∀ q ∈ F.region, HasDerivAt (fun r => ψ (q.1, r)) (q.2 * F.u q) q.2
  deriv_x : ∀ q ∈ F.region, HasDerivAt (fun x => ψ (x, q.2)) (-(q.2 * F.v q)) q.1
  axis : ∀ x : ℝ, ψ (x, 0) = 0
  sheet : ∀ s, 0 < s → ψ (F.sheet s) = ψe

namespace IsStreamFunction

variable {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe : ℝ}

/-- `ψ` is continuous along every radial segment in `r ≥ 0`. -/
theorem continuousOn_section (hψ : IsStreamFunction F ψ ψe) (x : ℝ) {r₁ r₂ : ℝ}
    (h0 : 0 ≤ r₁) : ContinuousOn (fun r => ψ (x, r)) (Icc r₁ r₂) := by
  have hc : Continuous fun r : ℝ => (x, r) := by fun_prop
  exact hψ.cont.comp hc.continuousOn fun r hr => le_trans h0 hr.1

/-- **Flux through a radial segment.**  `∫ r u dr = ψ(x, r₂) - ψ(x, r₁)`.
The segment may meet the sheet (or the disc) in a countable set `S`. -/
theorem flux_eq (hψ : IsStreamFunction F ψ ψe) {x r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (hle : r₁ ≤ r₂)
    {S : Set ℝ} (hS : S.Countable) (hreg : ∀ r ∈ Ioo r₁ r₂ \ S, (x, r) ∈ F.region)
    (hint : IntervalIntegrable (fun r => r * F.u (x, r)) volume r₁ r₂) :
    ∫ r in r₁..r₂, r * F.u (x, r) = ψ (x, r₂) - ψ (x, r₁) :=
  integral_eq_of_hasDerivAt_off_countable_of_le (fun r => ψ (x, r))
    (fun r => r * F.u (x, r)) hle hS (hψ.continuousOn_section x h0)
    (fun r hr => hψ.deriv_r (x, r) (hreg r hr)) hint

/-- **Flux through a cross-section of the stream tube.**  If `(x, ρ)` is a
point of the sheet, the flux between the axis and that point is `ψe`. -/
theorem tube_flux (hψ : IsStreamFunction F ψ ψe) {x ρ s : ℝ} (hs : 0 < s)
    (hsheet : F.sheet s = (x, ρ)) (hρ : 0 ≤ ρ)
    {S : Set ℝ} (hS : S.Countable) (hreg : ∀ r ∈ Ioo 0 ρ \ S, (x, r) ∈ F.region)
    (hint : IntervalIntegrable (fun r => r * F.u (x, r)) volume 0 ρ) :
    ∫ r in (0 : ℝ)..ρ, r * F.u (x, r) = ψe := by
  rw [hψ.flux_eq le_rfl hρ hS hreg hint, hψ.axis x, ← hsheet, hψ.sheet s hs, sub_zero]

/-- **Mass balance of the stream tube.**  Two cross-sections of the stream tube
carry the same flux. -/
theorem tube_flux_eq (hψ : IsStreamFunction F ψ ψe) {x₁ ρ₁ s₁ x₂ ρ₂ s₂ : ℝ}
    (hs₁ : 0 < s₁) (hsheet₁ : F.sheet s₁ = (x₁, ρ₁)) (hρ₁ : 0 ≤ ρ₁)
    {S₁ : Set ℝ} (hS₁ : S₁.Countable) (hreg₁ : ∀ r ∈ Ioo 0 ρ₁ \ S₁, (x₁, r) ∈ F.region)
    (hint₁ : IntervalIntegrable (fun r => r * F.u (x₁, r)) volume 0 ρ₁)
    (hs₂ : 0 < s₂) (hsheet₂ : F.sheet s₂ = (x₂, ρ₂)) (hρ₂ : 0 ≤ ρ₂)
    {S₂ : Set ℝ} (hS₂ : S₂.Countable) (hreg₂ : ∀ r ∈ Ioo 0 ρ₂ \ S₂, (x₂, r) ∈ F.region)
    (hint₂ : IntervalIntegrable (fun r => r * F.u (x₂, r)) volume 0 ρ₂) :
    ∫ r in (0 : ℝ)..ρ₁, r * F.u (x₁, r) = ∫ r in (0 : ℝ)..ρ₂, r * F.u (x₂, r) := by
  rw [hψ.tube_flux hs₁ hsheet₁ hρ₁ hS₁ hreg₁ hint₁, hψ.tube_flux hs₂ hsheet₂ hρ₂ hS₂ hreg₂ hint₂]

/-- `ψ = ψe` at the edge of the disc. -/
theorem psi_edge (hψ : IsStreamFunction F ψ ψe) (h : IsBetzFlow F) : ψ edgePt = ψe := by
  have hmem : edgePt ∈ closedHalfPlane := by
    show (0 : ℝ) ≤ (1 : ℝ)
    norm_num
  have h1 : Tendsto F.sheet (𝓝[>] 0) (𝓝[closedHalfPlane] edgePt) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h.sheet_start, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hh : (0 : ℝ) < (F.sheet s).2 := h.sheet_in_halfPlane s hs
    exact hh.le
  have h2 : Tendsto (fun s => ψ (F.sheet s)) (𝓝[>] 0) (𝓝 (ψ edgePt)) :=
    (hψ.cont edgePt hmem).tendsto.comp h1
  have h3 : Tendsto (fun s => ψ (F.sheet s)) (𝓝[>] 0) (𝓝 ψe) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hψ.sheet s hs).symm
  exact tendsto_nhds_unique h2 h3

/-- **Flux through the disc.**  The flux through the sections `x < 0`,
`0 ≤ r ≤ 1` tends to `ψe` as the disc is approached. -/
theorem disc_flux (hψ : IsStreamFunction F ψ ψe) (h : IsBetzFlow F)
    (hgood : ∀ᶠ x in 𝓝[<] (0 : ℝ), ∃ S : Set ℝ, S.Countable ∧
      (∀ r ∈ Ioo (0 : ℝ) 1 \ S, (x, r) ∈ F.region) ∧
      IntervalIntegrable (fun r => r * F.u (x, r)) volume 0 1) :
    Tendsto (fun x => ∫ r in (0 : ℝ)..1, r * F.u (x, r)) (𝓝[<] 0) (𝓝 ψe) := by
  have hmem : edgePt ∈ closedHalfPlane := by
    show (0 : ℝ) ≤ (1 : ℝ)
    norm_num
  have hc : Tendsto (fun x : ℝ => (x, (1 : ℝ))) (𝓝 0) (𝓝[closedHalfPlane] edgePt) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun x => ?_⟩
    · have : Continuous fun x : ℝ => (x, (1 : ℝ)) := by fun_prop
      exact this.tendsto 0
    · show (0 : ℝ) ≤ (1 : ℝ)
      norm_num
  have h1 : Tendsto (fun x : ℝ => ψ (x, 1)) (𝓝[<] 0) (𝓝 (ψ edgePt)) :=
    ((hψ.cont edgePt hmem).tendsto.comp hc).mono_left nhdsWithin_le_nhds
  rw [hψ.psi_edge h] at h1
  refine h1.congr' ?_
  filter_upwards [hgood] with x hx
  obtain ⟨S, hS, hreg, hint⟩ := hx
  rw [hψ.flux_eq le_rfl zero_le_one hS hreg hint, hψ.axis x, sub_zero]

end IsStreamFunction

/-! ### The far wake -/

/-- **`ψe` from the far wake (`hC`).**  Along cross-sections `x = xs n` of the
stream tube with radii `ρs n → rw`, each carrying the flux `ψe`, let the axial
velocity differ from `uw` by at most `ε n → 0` (parallel jet).  Then
`ψe = uw rw² / 2`. -/
theorem psi_e_far_wake {F : Flow} {ψe uw rw : ℝ} {xs ρs ε : ℕ → ℝ}
    (hflux : ∀ n, ∫ r in (0 : ℝ)..ρs n, r * F.u (xs n, r) = ψe)
    (hint : ∀ n, IntervalIntegrable (fun r => r * F.u (xs n, r)) volume 0 (ρs n))
    (hρ0 : ∀ n, 0 ≤ ρs n) (hρ : Tendsto ρs atTop (𝓝 rw))
    (hu : ∀ n, ∀ r ∈ Ioc 0 (ρs n), |F.u (xs n, r) - uw| ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0)) : ψe = uw * rw ^ 2 / 2 := by
  -- the defect dₙ = ψe - uw ρₙ²/2 is the integral of r (u - uw)
  have hd : ∀ n, ψe - uw * ρs n ^ 2 / 2 = ∫ r in (0 : ℝ)..ρs n, r * (F.u (xs n, r) - uw) := by
    intro n
    have hi2 : IntervalIntegrable (fun r : ℝ => r * uw) volume 0 (ρs n) :=
      (by fun_prop : Continuous fun r : ℝ => r * uw).intervalIntegrable _ _
    have e1 : (∫ r in (0 : ℝ)..ρs n, r * uw) = uw * ρs n ^ 2 / 2 := by
      rw [intervalIntegral.integral_mul_const, integral_id]
      ring
    have e2 : (∫ r in (0 : ℝ)..ρs n, r * (F.u (xs n, r) - uw))
        = (∫ r in (0 : ℝ)..ρs n, r * F.u (xs n, r)) - ∫ r in (0 : ℝ)..ρs n, r * uw := by
      rw [← intervalIntegral.integral_sub (hint n) hi2]
      congr 1
      funext r
      ring
    rw [e2, hflux n, e1]
  -- bound of the defect
  have hb : ∀ n, |ψe - uw * ρs n ^ 2 / 2| ≤ ρs n * ε n * ρs n := by
    intro n
    rw [hd n]
    have hbound : ∀ r ∈ Set.uIoc (0 : ℝ) (ρs n), ‖r * (F.u (xs n, r) - uw)‖ ≤ ρs n * ε n := by
      intro r hr
      rw [uIoc_of_le (hρ0 n)] at hr
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
      exact mul_le_mul hr.2 (hu n r hr) (abs_nonneg _) (hρ0 n)
    have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg (hρ0 n)] at this
  have h0 : Tendsto (fun n => ρs n * ε n * ρs n) atTop (𝓝 0) := by
    have := (hρ.mul hε).mul hρ
    simpa using this
  have h1 : Tendsto (fun n => |ψe - uw * ρs n ^ 2 / 2|) atTop (𝓝 0) :=
    squeeze_zero (fun n => abs_nonneg _) hb h0
  have h2 : Tendsto (fun n => ψe - uw * ρs n ^ 2 / 2) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr h1
  have h3 : Tendsto (fun n => ψe - uw * ρs n ^ 2 / 2) atTop (𝓝 (ψe - uw * rw ^ 2 / 2)) :=
    tendsto_const_nhds.sub (((hρ.pow 2).const_mul uw).div_const 2)
  have := tendsto_nhds_unique h3 h2
  linarith

/-- **Wake velocity from the head (`hB`).**  Along points `q n` of the wake
with head `1/2 - 4/9`, if `p → 0`, `v → 0` and `u → uw ≥ 0`, then `uw = 1/3`. -/
theorem wake_speed_of_head {F : Flow} {q : ℕ → ℝ × ℝ} {uw : ℝ}
    (hH : ∀ n, F.head (q n) = 1 / 2 - 4 / 9)
    (hp : Tendsto (fun n => F.p (q n)) atTop (𝓝 0))
    (hv : Tendsto (fun n => F.v (q n)) atTop (𝓝 0))
    (hu : Tendsto (fun n => F.u (q n)) atTop (𝓝 uw)) (hpos : 0 ≤ uw) : uw = 1 / 3 := by
  have h1 : Tendsto (fun n => F.head (q n)) atTop (𝓝 (0 + (uw ^ 2 + 0 ^ 2) / 2)) :=
    hp.add (((hu.pow 2).add (hv.pow 2)).div_const 2)
  have h2 : Tendsto (fun n => F.head (q n)) atTop (𝓝 (1 / 2 - 4 / 9)) := by
    refine tendsto_const_nhds.congr fun n => ?_
    exact (hH n).symm
  have h3 := tendsto_nhds_unique h1 h2
  have h4 : (uw - 1 / 3) * (uw + 1 / 3) = 0 := by nlinarith
  rcases mul_eq_zero.mp h4 with h | h <;> linarith

/-- **The far wake of the Betz flow.**  With `ψe = uw rw² / 2` (mass, from
`psi_e_far_wake`), `uw = 1/3` (energy, from `wake_speed_of_head`) and the
momentum balance `hM` for the mean disc velocity `u_d = 2 ψe`:
`rw = √2` and `u_d = 2/3`. -/
theorem betz_far_wake_of_flow {ψe uw rw : ℝ} (hmass : ψe = uw * rw ^ 2 / 2)
    (huw : uw = 1 / 3) (hrw : 0 ≤ rw) (hM : (4 / 9 : ℝ) = 2 * ψe * (1 - uw)) :
    rw = Real.sqrt 2 ∧ 2 * ψe = 2 / 3 := by
  have hB : (4 / 9 : ℝ) = (1 - uw ^ 2) / 2 := by rw [huw]; norm_num
  have hC : 2 * ψe = uw * rw ^ 2 := by rw [hmass]; ring
  obtain ⟨-, hud, hr⟩ := betz_far_wake (by rw [huw]; norm_num) hrw hB hM hC
  exact ⟨hr, hud⟩

end

end BADE
