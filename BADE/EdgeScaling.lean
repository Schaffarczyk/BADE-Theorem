/-
  BADE – the global flow seen from the edge
  =========================================

  Two links between the global Betz flow `F` (`FlowDefs.lean`) and the local
  edge problem (`ACFFunctional.lean`, `SpiralRigidity.lean`).  No `sorry`.

  A. The Bernoulli jump in terms of the stream function.
     `|∇ψ|² = r² (u² + v²)` in the fluid region, hence on the sheet
        `|∇ψ⁺|² - |∇ψ⁻|² = (8/9) r²`,
     and the right-hand side tends to `8/9` at the edge.  This is the free
     boundary condition of the functional of the BoCoScha paper, Eq. (11),
     with `λ_E² = 8/9`.

       * `IsStreamFunction.psiGradSq_eq`
       * `sheet_jump_psi`
       * `jump_coefficient_tendsto`

  B. The rescaled flow.  With `X ↦ g (E + ρ X)` (`resc g ρ`), `E` the edge:

       * `resc_curl`        the rescaled velocity is irrotational, exactly;
       * `resc_div`         its planar divergence is `-ρ v / r`;
       * `resc_div_bound`   hence `|div| ≤ 2 M ρ` where the speed is at most `M`
                            and `r ≥ 1/2`;
       * `blowup_limit_planar`
            if along `ρ_n → 0` the derivatives of the rescaled velocity converge
            at a point to those of `(U₀, V₀)`, then `(U₀, V₀)` satisfies there
            `∂U₀/∂X + ∂V₀/∂Y = 0` and `∂V₀/∂X = ∂U₀/∂Y`: the limit is a planar
            potential flow, i.e. `U₀ - i V₀` satisfies the Cauchy–Riemann
            equations.  The axisymmetric term has disappeared.

     Together with the speed bound (unchanged by rescaling) and the jump `8/9`
     (the same at every scale) this identifies the planar edge problem of
     `SpiralRigidity.lean` as the limit problem of the global flow.

  NOT proved (the rest of part T6):
    * that the rescaled flows converge at all (compactness: needs bounds on the
      rescaled velocity gradient, uniform in `ρ`);
    * that the sheet of a limit is a logarithmic spiral `θ = s ln ρ` (only then
      `spiral_rigidity` applies and gives `s = -1`);
    * that the limit does not depend on the sequence up to the rotation that
      belongs to the scaling.
-/
import Mathlib
import BADE.Topology
import BADE.StreamTube

open Filter Topology Set

namespace BADE

noncomputable section

/-! ### A. The jump in terms of the stream function -/

/-- `|∇ψ|²`, from the two partial derivatives. -/
def psiGradSq (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun x => ψ (x, q.2)) q.1 ^ 2 + deriv (fun r => ψ (q.1, r)) q.2 ^ 2

/-- `|∇ψ|² = r² |vel|²` in the fluid region. -/
theorem IsStreamFunction.psiGradSq_eq {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe : ℝ}
    (hψ : IsStreamFunction F ψ ψe) {q : ℝ × ℝ} (hq : q ∈ F.region) :
    psiGradSq ψ q = q.2 ^ 2 * eucl (F.vel q) ^ 2 := by
  rw [psiGradSq, (hψ.deriv_x q hq).deriv, (hψ.deriv_r q hq).deriv, eucl_sq]
  simp only [Flow.vel]
  ring

/-- `r² |vel|²` next to the sheet tends to `r_s² |v^±|²`. -/
theorem tendsto_sq_mul_speed {F : Flow} {s : ℝ} {l : Filter ℝ} (hl : l ≤ 𝓝 0) {w : ℝ × ℝ}
    (hv : Tendsto (fun ε : ℝ => F.vel (F.sheet s + ε • F.normal s)) l (𝓝 w)) :
    Tendsto (fun ε : ℝ => (F.sheet s + ε • F.normal s).2 ^ 2
        * eucl (F.vel (F.sheet s + ε • F.normal s)) ^ 2) l
      (𝓝 ((F.sheet s).2 ^ 2 * eucl w ^ 2)) := by
  have hc : Continuous fun ε : ℝ => (F.sheet s + ε • F.normal s).2 := by fun_prop
  have h1 : Tendsto (fun ε : ℝ => (F.sheet s + ε • F.normal s).2) l (𝓝 (F.sheet s).2) := by
    have := (hc.tendsto 0).mono_left hl
    simpa using this
  have h2 : Tendsto (fun ε : ℝ => eucl (F.vel (F.sheet s + ε • F.normal s)) ^ 2) l
      (𝓝 (eucl w ^ 2)) := by
    simp only [eucl_sq]
    exact (((continuous_fst.tendsto w).comp hv).pow 2).add
      (((continuous_snd.tendsto w).comp hv).pow 2)
  exact (h1.pow 2).mul h2

/-- **The Bernoulli jump for the stream function.**  Under the hypotheses of
`sheet_jump_betz_of_position`, `|∇ψ|²` has one-sided limits on the sheet and
`|∇ψ⁺|² - |∇ψ⁻|² = (8/9) r²`. -/
theorem sheet_jump_psi {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe : ℝ} (h : IsBetzFlow F)
    (hψ : IsStreamFunction F ψ ψe) {s : ℝ} (hs : 0 < s)
    (hplus : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (hminus : ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s)) :
    ∃ Gp Gm : ℝ,
      Tendsto (fun ε : ℝ => psiGradSq ψ (F.sheet s + ε • F.normal s)) (𝓝[>] 0) (𝓝 Gp) ∧
      Tendsto (fun ε : ℝ => psiGradSq ψ (F.sheet s + ε • F.normal s)) (𝓝[<] 0) (𝓝 Gm) ∧
      Gp - Gm = 8 / 9 * (F.sheet s).2 ^ 2 := by
  refine ⟨(F.sheet s).2 ^ 2 * eucl (F.velPlus s) ^ 2,
    (F.sheet s).2 ^ 2 * eucl (F.velMinus s) ^ 2, ?_, ?_, ?_⟩
  · refine (tendsto_sq_mul_speed nhdsWithin_le_nhds (h.sheet_velPlus s hs)).congr' ?_
    filter_upwards [hplus] with ε hε
    exact (hψ.psiGradSq_eq hε.mem_region).symm
  · refine (tendsto_sq_mul_speed nhdsWithin_le_nhds (h.sheet_velMinus s hs)).congr' ?_
    filter_upwards [hminus] with ε hε
    exact (hψ.psiGradSq_eq hε.mem_region).symm
  · have hj := h.sheet_jump_betz_of_position hs hplus hminus
    linear_combination (F.sheet s).2 ^ 2 * hj

/-- The coefficient `(8/9) r²` of the jump tends to `8/9` at the edge. -/
theorem jump_coefficient_tendsto {F : Flow} (h : IsBetzFlow F) :
    Tendsto (fun s => 8 / 9 * (F.sheet s).2 ^ 2) (𝓝[>] 0) (𝓝 (8 / 9)) := by
  have h1 : Tendsto (fun s => (F.sheet s).2) (𝓝[>] 0) (𝓝 edgePt.2) :=
    (continuous_snd.tendsto edgePt).comp h.sheet_start
  have h2 := (h1.pow 2).const_mul (8 / 9 : ℝ)
  simpa [edgePt] using h2

/-! ### B. The rescaled flow -/

/-- A field seen from the edge at scale `ρ`: `X ↦ g (E + ρ X)`. -/
def resc (g : ℝ × ℝ → ℝ) (ρ : ℝ) (X : ℝ × ℝ) : ℝ := g (edgePt + ρ • X)

/-- Chain rule for the rescaling. -/
theorem fderiv_resc {g : ℝ × ℝ → ℝ} {ρ : ℝ} {X : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (edgePt + ρ • X)) (w : ℝ × ℝ) :
    fderiv ℝ (resc g ρ) X w = ρ * fderiv ℝ g (edgePt + ρ • X) w := by
  have ha : HasFDerivAt (fun X : ℝ × ℝ => edgePt + ρ • X)
      (ρ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) X :=
    ((hasFDerivAt_id X).const_smul ρ).const_add edgePt
  have hc : HasFDerivAt (resc g ρ)
      ((fderiv ℝ g (edgePt + ρ • X)).comp (ρ • ContinuousLinearMap.id ℝ (ℝ × ℝ))) X :=
    hg.hasFDerivAt.comp X ha
  rw [hc.fderiv]
  simp

theorem IsBetzFlow.differentiableAt_u {F : Flow} (h : IsBetzFlow F) {q : ℝ × ℝ}
    (hq : q ∈ F.region) : DifferentiableAt ℝ F.u q :=
  (h.u_smooth.contDiffAt (h.region_open.mem_nhds hq)).differentiableAt (by norm_num)

theorem IsBetzFlow.differentiableAt_v {F : Flow} (h : IsBetzFlow F) {q : ℝ × ℝ}
    (hq : q ∈ F.region) : DifferentiableAt ℝ F.v q :=
  (h.v_smooth.contDiffAt (h.region_open.mem_nhds hq)).differentiableAt (by norm_num)

/-- The rescaled velocity is irrotational (exactly, at every scale). -/
theorem resc_curl {F : Flow} (h : IsBetzFlow F) {ρ : ℝ} {X : ℝ × ℝ}
    (hq : edgePt + ρ • X ∈ F.region) :
    fderiv ℝ (resc F.v ρ) X (1, 0) = fderiv ℝ (resc F.u ρ) X (0, 1) := by
  rw [fderiv_resc (h.differentiableAt_v hq), fderiv_resc (h.differentiableAt_u hq),
    h.irrotational _ hq]

/-- The planar divergence of the rescaled velocity is `-ρ v / r`. -/
theorem resc_div {F : Flow} (h : IsBetzFlow F) {ρ : ℝ} {X : ℝ × ℝ}
    (hq : edgePt + ρ • X ∈ F.region) :
    fderiv ℝ (resc F.u ρ) X (1, 0) + fderiv ℝ (resc F.v ρ) X (0, 1)
      = -(ρ * (F.v (edgePt + ρ • X) / (edgePt + ρ • X).2)) := by
  rw [fderiv_resc (h.differentiableAt_u hq), fderiv_resc (h.differentiableAt_v hq)]
  have hc := h.continuity _ hq
  linear_combination ρ * hc

/-- `|v| ≤ |vel|`. -/
theorem abs_v_le_eucl (F : Flow) (q : ℝ × ℝ) : |F.v q| ≤ eucl (F.vel q) := by
  apply Real.abs_le_sqrt
  simp only [Flow.vel]
  nlinarith [sq_nonneg (F.u q)]

/-- **The axisymmetric term is of order `ρ`.**  Where the speed is at most `M`
and `r ≥ 1/2`, the planar divergence of the rescaled velocity is at most
`2 M ρ` in absolute value. -/
theorem resc_div_bound {F : Flow} (h : IsBetzFlow F) {ρ M : ℝ} (hρ : 0 ≤ ρ) {X : ℝ × ℝ}
    (hq : edgePt + ρ • X ∈ F.region) (hr : 1 / 2 ≤ (edgePt + ρ • X).2)
    (hM : eucl (F.vel (edgePt + ρ • X)) ≤ M) :
    |fderiv ℝ (resc F.u ρ) X (1, 0) + fderiv ℝ (resc F.v ρ) X (0, 1)| ≤ 2 * M * ρ := by
  rw [resc_div h hq, abs_neg, abs_mul, abs_of_nonneg hρ, abs_div]
  have hv : |F.v (edgePt + ρ • X)| ≤ M := (abs_v_le_eucl F _).trans hM
  have hr0 : (0 : ℝ) < (edgePt + ρ • X).2 := by linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hv
  rw [abs_of_pos hr0]
  have h1 : |F.v (edgePt + ρ • X)| / (edgePt + ρ • X).2 ≤ 2 * M := by
    rw [div_le_iff₀ hr0]
    nlinarith
  nlinarith

/-- **A `C¹` limit of the rescaled flow is a planar potential flow.**
Let `ρ_n → 0⁺`.  Suppose that at the point `X` the rescaled points are fluid
points with speed at most `M`, and the derivatives of the rescaled velocity
converge to the derivatives of `(U₀, V₀)`.  Then at `X`
`∂U₀/∂X + ∂V₀/∂Y = 0` and `∂V₀/∂X = ∂U₀/∂Y`. -/
theorem blowup_limit_planar {F : Flow} (h : IsBetzFlow F) {M : ℝ} {ρ : ℕ → ℝ}
    (hρpos : ∀ n, 0 < ρ n) (hρ : Tendsto ρ atTop (𝓝 0)) {X : ℝ × ℝ}
    (hq : ∀ n, edgePt + ρ n • X ∈ F.region)
    (hM : ∀ n, eucl (F.vel (edgePt + ρ n • X)) ≤ M)
    {U₀ V₀ : ℝ × ℝ → ℝ}
    (hU : Tendsto (fun n => fderiv ℝ (resc F.u (ρ n)) X) atTop (𝓝 (fderiv ℝ U₀ X)))
    (hV : Tendsto (fun n => fderiv ℝ (resc F.v (ρ n)) X) atTop (𝓝 (fderiv ℝ V₀ X))) :
    fderiv ℝ U₀ X (1, 0) + fderiv ℝ V₀ X (0, 1) = 0 ∧
      fderiv ℝ V₀ X (1, 0) = fderiv ℝ U₀ X (0, 1) := by
  have ev : ∀ (w : ℝ × ℝ) {g : ℕ → (ℝ × ℝ →L[ℝ] ℝ)} {L : ℝ × ℝ →L[ℝ] ℝ},
      Tendsto g atTop (𝓝 L) → Tendsto (fun n => g n w) atTop (𝓝 (L w)) := by
    intro w g L hg
    exact ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto L).comp hg
  constructor
  · -- divergence
    have hlim : Tendsto (fun n => fderiv ℝ (resc F.u (ρ n)) X (1, 0)
        + fderiv ℝ (resc F.v (ρ n)) X (0, 1)) atTop
        (𝓝 (fderiv ℝ U₀ X (1, 0) + fderiv ℝ V₀ X (0, 1))) :=
      (ev (1, 0) hU).add (ev (0, 1) hV)
    have hr : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ (edgePt + ρ n • X).2 := by
      have hc : Tendsto (fun n => (edgePt + ρ n • X).2) atTop (𝓝 1) := by
        have : Tendsto (fun n => (1 : ℝ) + ρ n * X.2) atTop (𝓝 (1 + 0 * X.2)) :=
          tendsto_const_nhds.add (hρ.mul_const _)
        simpa [edgePt] using this
      exact hc.eventually (eventually_ge_nhds (by norm_num))
    have hzero : Tendsto (fun n => fderiv ℝ (resc F.u (ρ n)) X (1, 0)
        + fderiv ℝ (resc F.v (ρ n)) X (0, 1)) atTop (𝓝 0) := by
      have hb : Tendsto (fun n => 2 * M * ρ n) atTop (𝓝 0) := by
        simpa using hρ.const_mul (2 * M)
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [hr] with n hn
      rw [Real.norm_eq_abs]
      exact resc_div_bound h (hρpos n).le (hq n) hn (hM n)
    exact tendsto_nhds_unique hlim hzero
  · -- curl
    have h1 := ev (1, 0) hV
    have h2 := ev (0, 1) hU
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    exact (resc_curl h (hq n)).symm

end

end BADE
