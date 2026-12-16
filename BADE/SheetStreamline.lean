/-
  BADE – the sheet lies on the streamline `ψ = ψ(E)`
  ===================================================

  In `StreamTube.lean` the position of the sheet on a streamline is the field
  `IsStreamFunction.sheet : ∀ s > 0, ψ (F.sheet s) = ψe`, assumed together with
  the existence of `ψ`.  Here that field is derived.  It is replaced by a
  regularity hypothesis on `ψ`, and the value is identified as `ψe = ψ(E)`.

  Hypotheses (named, not proved for any flow):
  * `IsStreamFunctionOffSheet F ψ`: the fields of `IsStreamFunction` without
    `sheet` (continuity on `r ≥ 0`, `∂ψ/∂r = r u`, `∂ψ/∂x = -r v` in the fluid
    region, `ψ = 0` on the axis);
  * `SheetOneSidedC1 F ψ`: `ψ` is `C¹` up to the sheet from at least one side,
    locally: near each sheet point `Γ(s)` there is a `C¹` function `φ` on an open
    set that agrees with `ψ` on the sheet near `Γ(s)` and with `ψ` near the points
    `Γ(s) + ε n(s)` of the fluid region for all small `ε > 0` (or all small
    `ε < 0`).  The side may change from point to point.

  This regularity hypothesis is of a different kind from the field it replaces:
  it says nothing about where the sheet is, only that `ψ` is a classical
  (one-sided `C¹`) function up to it.  It is not logically weaker: the field
  `sheet` together with the other fields of `IsStreamFunction` does not imply it.

  Proved (no `sorry`):
  * `hasDerivAt_psi_along_sheet`: `d/ds ψ(Γ(s)) = 0` for `s > 0`.  The gradient
    of `φ` at `Γ(s)` is the limit of `(-r v, r u)` from the chosen side, i.e.
    `r` times the one-sided velocity turned by a right angle; the one-sided
    velocity is tangential (`sheet_tangentPlus/Minus`), so the gradient is
    normal to the sheet.
  * `psi_sheet_eq_edge`: `ψ(Γ(s)) = ψ(E)` for all `s > 0` (constancy on
    `(0, ∞)` and the limit `Γ(s) → E`, `sheet_start`, with continuity of `ψ`).
  * `IsStreamFunctionOffSheet.toIsStreamFunction`: `IsStreamFunction F ψ (ψ E)`.
  * `BetzCore.of_offSheet`: `BetzCore` with `ψe = ψ(E)` from these hypotheses.

  The smoothness of the sheet (`C²` for `s > 0`, `sheet_smooth`) is a field of
  `IsBetzFlow` and is not derived here.
-/
import Mathlib
import BADE.StreamTube
import BADE.Reduction

open Filter Topology Set

namespace BADE

noncomputable section

/-- The fields of `IsStreamFunction` without the position of the sheet. -/
structure IsStreamFunctionOffSheet (F : Flow) (ψ : ℝ × ℝ → ℝ) : Prop where
  cont : ContinuousOn ψ closedHalfPlane
  deriv_r : ∀ q ∈ F.region, HasDerivAt (fun r => ψ (q.1, r)) (q.2 * F.u q) q.2
  deriv_x : ∀ q ∈ F.region, HasDerivAt (fun x => ψ (x, q.2)) (-(q.2 * F.v q)) q.1
  axis : ∀ x : ℝ, ψ (x, 0) = 0

/-- Along the normal through `Γ(s)`, on the side selected by the filter `L`,
the points lie in the fluid region and `φ` agrees with `ψ` near them. -/
def AgreesOnSide (F : Flow) (ψ φ : ℝ × ℝ → ℝ) (s : ℝ) (L : Filter ℝ) : Prop :=
  ∀ᶠ ε in L, F.sheet s + ε • F.normal s ∈ F.region ∧
    φ =ᶠ[𝓝 (F.sheet s + ε • F.normal s)] ψ

/-- **`ψ` is one-sided `C¹` at the sheet point `Γ(s)`.**  There is a `C¹`
function `φ` on an open neighbourhood of `Γ(s)` that agrees with `ψ` on the
sheet near `Γ(s)` and, on one side of the sheet, with `ψ` itself. -/
def OneSidedC1At (F : Flow) (ψ : ℝ × ℝ → ℝ) (s : ℝ) : Prop :=
  ∃ (φ : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)), IsOpen U ∧ F.sheet s ∈ U ∧
    ContDiffOn ℝ 1 φ U ∧ (∀ᶠ t in 𝓝 s, φ (F.sheet t) = ψ (F.sheet t)) ∧
    (AgreesOnSide F ψ φ s (𝓝[>] 0) ∨ AgreesOnSide F ψ φ s (𝓝[<] 0))

/-- **Named hypothesis: `ψ` is one-sided `C¹` up to the sheet.** -/
def SheetOneSidedC1 (F : Flow) (ψ : ℝ × ℝ → ℝ) : Prop :=
  ∀ s, 0 < s → OneSidedC1At F ψ s

/-- The derivative of `φ` along `T` at a point of the fluid region where `φ`
agrees with `ψ` nearby: `T₁ (-r v) + T₂ (r u)`. -/
theorem fderiv_apply_of_agree {F : Flow} {ψ φ : ℝ × ℝ → ℝ}
    (hψ : IsStreamFunctionOffSheet F ψ) {p : ℝ × ℝ} (hp : p ∈ F.region)
    (hφ : DifferentiableAt ℝ φ p) (hag : φ =ᶠ[𝓝 p] ψ) (T : ℝ × ℝ) :
    fderiv ℝ φ p T = T.1 * (-(p.2 * F.v p)) + T.2 * (p.2 * F.u p) := by
  -- the two lines through `p`
  have hcx : Continuous fun x : ℝ => (x, p.2) := by fun_prop
  have hcr : Continuous fun r : ℝ => (p.1, r) := by fun_prop
  have hx : HasDerivAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hr : HasDerivAt (fun r : ℝ => (p.1, r)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have hφx : HasDerivAt (fun x : ℝ => φ (x, p.2)) (fderiv ℝ φ p (1, 0)) p.1 :=
    hφ.hasFDerivAt.comp_hasDerivAt (x := p.1) hx
  have hφr : HasDerivAt (fun r : ℝ => φ (p.1, r)) (fderiv ℝ φ p (0, 1)) p.2 :=
    hφ.hasFDerivAt.comp_hasDerivAt (x := p.2) hr
  have hex : (fun x : ℝ => ψ (x, p.2)) =ᶠ[𝓝 p.1] fun x : ℝ => φ (x, p.2) := by
    have : Tendsto (fun x : ℝ => (x, p.2)) (𝓝 p.1) (𝓝 p) := hcx.tendsto p.1
    filter_upwards [this.eventually hag] with x hx
    exact hx.symm
  have her : (fun r : ℝ => ψ (p.1, r)) =ᶠ[𝓝 p.2] fun r : ℝ => φ (p.1, r) := by
    have : Tendsto (fun r : ℝ => (p.1, r)) (𝓝 p.2) (𝓝 p) := hcr.tendsto p.2
    filter_upwards [this.eventually hag] with r hr
    exact hr.symm
  have e1 : fderiv ℝ φ p (1, 0) = -(p.2 * F.v p) :=
    (hφx.congr_of_eventuallyEq hex).unique (hψ.deriv_x p hp)
  have e2 : fderiv ℝ φ p (0, 1) = p.2 * F.u p :=
    (hφr.congr_of_eventuallyEq her).unique (hψ.deriv_r p hp)
  have hT : T = T.1 • ((1 : ℝ), (0 : ℝ)) + T.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hT, map_add, map_smul, map_smul, e1, e2, smul_eq_mul, smul_eq_mul]
  simp

/-- **Core computation.**  If `φ` is `C¹` near `Γ(s)`, agrees with `ψ` near the
points `Γ(s) + ε n(s)` of the fluid region for `ε` along `L → 0`, and the
velocity there tends to a tangential vector `w`, then the derivative of `φ` at
`Γ(s)` in the direction of the sheet vanishes. -/
theorem fderiv_tangent_eq_zero {F : Flow} {ψ φ : ℝ × ℝ → ℝ}
    (hψ : IsStreamFunctionOffSheet F ψ) {s : ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hγ : F.sheet s ∈ U) (hφ : ContDiffOn ℝ 1 φ U) {L : Filter ℝ} [L.NeBot]
    (hL : L ≤ 𝓝 0) (hag : AgreesOnSide F ψ φ s L) {w : ℝ × ℝ}
    (hw : Tendsto (fun ε : ℝ => F.vel (F.sheet s + ε • F.normal s)) L (𝓝 w))
    (htan : w.1 * (F.normal s).1 + w.2 * (F.normal s).2 = 0) :
    fderiv ℝ φ (F.sheet s) (deriv F.sheet s) = 0 := by
  set γ := F.sheet s with hγdef
  set T := deriv F.sheet s with hTdef
  set q : ℝ → ℝ × ℝ := fun ε => γ + ε • F.normal s with hqdef
  have hq : Tendsto q L (𝓝 γ) := by
    have hc : Continuous q := by
      simp only [hqdef]
      fun_prop
    have h0 : q 0 = γ := by simp [hqdef]
    have := hc.tendsto 0
    rw [h0] at this
    exact this.mono_left hL
  have hUn : U ∈ 𝓝 γ := hU.mem_nhds hγ
  have hcont : ContinuousAt (fderiv ℝ φ) γ :=
    (hφ.continuousOn_fderiv_of_isOpen hU le_rfl).continuousAt hUn
  -- limit of the derivative along the normal
  have hA : Tendsto (fun ε => fderiv ℝ φ (q ε) T) L (𝓝 (fderiv ℝ φ γ T)) := by
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ T).continuous.tendsto _).comp
      (hcont.tendsto.comp hq)
    simpa [Function.comp_def, ContinuousLinearMap.apply_apply] using h1
  -- the same derivative, computed from `ψ`
  have hB : ∀ᶠ ε in L, fderiv ℝ φ (q ε) T =
      T.1 * (-((q ε).2 * F.v (q ε))) + T.2 * ((q ε).2 * F.u (q ε)) := by
    filter_upwards [hag, hq.eventually (hU.mem_nhds hγ)] with ε hε hεU
    obtain ⟨hreg, hagε⟩ := hε
    have hdiff : DifferentiableAt ℝ φ (q ε) :=
      (hφ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hεU)
    exact fderiv_apply_of_agree hψ hreg hdiff hagε T
  have hr : Tendsto (fun ε => (q ε).2) L (𝓝 γ.2) :=
    (continuous_snd.tendsto γ).comp hq
  have hu : Tendsto (fun ε => F.u (q ε)) L (𝓝 w.1) :=
    (continuous_fst.tendsto w).comp hw
  have hv : Tendsto (fun ε => F.v (q ε)) L (𝓝 w.2) :=
    (continuous_snd.tendsto w).comp hw
  have hC : Tendsto (fun ε => T.1 * (-((q ε).2 * F.v (q ε))) + T.2 * ((q ε).2 * F.u (q ε)))
      L (𝓝 (T.1 * (-(γ.2 * w.2)) + T.2 * (γ.2 * w.1))) :=
    (tendsto_const_nhds.mul (hr.mul hv).neg).add (tendsto_const_nhds.mul (hr.mul hu))
  have heq : fderiv ℝ φ γ T = T.1 * (-(γ.2 * w.2)) + T.2 * (γ.2 * w.1) :=
    tendsto_nhds_unique (hA.congr' hB) hC
  rw [heq]
  have ht : w.1 * (-T.2) + w.2 * T.1 = 0 := by
    simpa [Flow.normal, hTdef] using htan
  linear_combination (-γ.2) * ht

/-- **The stream function is constant along the sheet:** `d/ds ψ(Γ(s)) = 0`. -/
theorem hasDerivAt_psi_along_sheet {F : Flow} {ψ : ℝ × ℝ → ℝ} (h : IsBetzFlow F)
    (hψ : IsStreamFunctionOffSheet F ψ) (hC1 : SheetOneSidedC1 F ψ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun t => ψ (F.sheet t)) 0 s := by
  obtain ⟨φ, U, hU, hγ, hφ, hagΓ, hside⟩ := hC1 s hs
  have hΓ : HasDerivAt F.sheet (deriv F.sheet s) s :=
    ((h.sheet_smooth.differentiableOn two_ne_zero).differentiableAt
      (Ioi_mem_nhds hs)).hasDerivAt
  have hφd : DifferentiableAt ℝ φ (F.sheet s) :=
    (hφ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hγ)
  have hcomp : HasDerivAt (fun t => φ (F.sheet t)) (fderiv ℝ φ (F.sheet s) (deriv F.sheet s)) s :=
    hφd.hasFDerivAt.comp_hasDerivAt (x := s) hΓ
  have hzero : fderiv ℝ φ (F.sheet s) (deriv F.sheet s) = 0 := by
    rcases hside with hag | hag
    · exact fderiv_tangent_eq_zero hψ hU hγ hφ nhdsWithin_le_nhds hag
        (h.sheet_velPlus s hs) (h.sheet_tangentPlus s hs)
    · exact fderiv_tangent_eq_zero hψ hU hγ hφ nhdsWithin_le_nhds hag
        (h.sheet_velMinus s hs) (h.sheet_tangentMinus s hs)
  rw [hzero] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hagΓ] with t ht
  exact ht.symm

/-- **The sheet lies on the streamline through the edge:** `ψ(Γ(s)) = ψ(E)`. -/
theorem psi_sheet_eq_edge {F : Flow} {ψ : ℝ × ℝ → ℝ} (h : IsBetzFlow F)
    (hψ : IsStreamFunctionOffSheet F ψ) (hC1 : SheetOneSidedC1 F ψ) :
    ∀ s, 0 < s → ψ (F.sheet s) = ψ edgePt := by
  intro s hs
  set g : ℝ → ℝ := fun t => ψ (F.sheet t) with hg
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g 0 t := fun t ht =>
    hasDerivAt_psi_along_sheet h hψ hC1 ht
  have hconst : ∀ t ∈ Ioi (0 : ℝ), g t = g s := fun t ht =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by simpa using (hd x hx).deriv) ht (show s ∈ Ioi (0 : ℝ) from hs)
  -- the limit at the edge
  have hmem : edgePt ∈ closedHalfPlane := by
    show (0 : ℝ) ≤ (1 : ℝ)
    norm_num
  have h1 : Tendsto F.sheet (𝓝[>] 0) (𝓝[closedHalfPlane] edgePt) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h.sheet_start, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hh : (0 : ℝ) < (F.sheet t).2 := h.sheet_in_halfPlane t ht
    exact hh.le
  have h2 : Tendsto g (𝓝[>] 0) (𝓝 (ψ edgePt)) :=
    (hψ.cont edgePt hmem).tendsto.comp h1
  have h3 : Tendsto g (𝓝[>] 0) (𝓝 (g s)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hconst t ht).symm
  exact tendsto_nhds_unique h3 h2

/-- **`IsStreamFunction` from the regularity hypothesis.**  The field `sheet`
is derived, with `ψe = ψ(E)`. -/
theorem IsStreamFunctionOffSheet.toIsStreamFunction {F : Flow} {ψ : ℝ × ℝ → ℝ}
    (hψ : IsStreamFunctionOffSheet F ψ) (h : IsBetzFlow F) (hC1 : SheetOneSidedC1 F ψ) :
    IsStreamFunction F ψ (ψ edgePt) :=
  { cont := hψ.cont, deriv_r := hψ.deriv_r, deriv_x := hψ.deriv_x, axis := hψ.axis,
    sheet := psi_sheet_eq_edge h hψ hC1 }

/-- Conversely, `IsStreamFunction` gives the fields of `IsStreamFunctionOffSheet`. -/
theorem IsStreamFunction.toOffSheet {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe : ℝ}
    (hψ : IsStreamFunction F ψ ψe) : IsStreamFunctionOffSheet F ψ :=
  { cont := hψ.cont, deriv_r := hψ.deriv_r, deriv_x := hψ.deriv_x, axis := hψ.axis }

/-- **`BetzCore` without the position of the sheet.**  The field `stream` of
`BetzCore` (part of L1) follows from a stream function without the field
`sheet` and the one-sided `C¹` hypothesis, with `ψe = ψ(E)`. -/
theorem BetzCore.of_offSheet {F : Flow} {ψ : ℝ × ℝ → ℝ} {uw rw : ℝ} (h : IsBetzFlow F)
    (houter : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (hwake : ∀ s, 0 < s →
      ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s))
    (hψ : IsStreamFunctionOffSheet F ψ) (hC1 : SheetOneSidedC1 F ψ)
    (hfar : FarWake F uw rw) : BetzCore F ψ (ψ edgePt) uw rw :=
  { betz := h, outer_side := houter, wake_side := hwake,
    stream := hψ.toIsStreamFunction h hC1, far_wake := hfar }

end

end BADE
