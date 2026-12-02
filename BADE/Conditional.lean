/-
  BADE – the conditional theorem
  ==============================

  One statement that collects what is proved about a global Betz flow `F`, with
  every input that is not proved listed by name in `BADEHypotheses`.

  * `BADE_conditional`
      Under `BADEHypotheses`:
        - the Bernoulli jump `|v⁺|² - |v⁻|² = 8/9` on the whole sheet,
        - `4/(9M) ≤ γ ≤ 2M` on the whole sheet,
        - BADE 1 (`BoundedStrength`), BADE 3 (`BoundedAtEdge`),
        - `u_w = 1/3`, `u_d = 2ψ_e = 2/3`, `r_w = √2`,
        - BADE 4 (`FiniteWakeRadius`, in the sharp form `WakeRadiusSqrtTwo`).

  * `BADE_of_hypotheses`, `BADE_reduction`
      The statement of the conjecture (`Statement.lean`) follows from: there is a
      flow satisfying `BADEHypotheses` whose sheet is a Schmidt–Sparenberg spiral
      at the edge (BADE 2).

  The inputs, i.e. what is NOT proved (see the fields of `BADEHypotheses`):

    1. `betz`           a Betz flow exists at all (part T9, the core); since
                        01.12.2026 `IsBetzFlow` includes irrotationality
                        outside the sheet;
    2. `outer_side`, `wake_side`   position of the sheet: which side is connected
                        to upstream infinity, which to the back of the disc;
    3. `sheet_speed`, `edge_speed`  the velocity is bounded on the sheet and near
                        the edge (this is the velocity part of BADE 3);
    4. `stream`         a Stokes stream function exists;
    5. `far_wake`       the wake becomes a parallel jet of some radius;
    6. `froude`         the axial momentum balance `4/9 = u_d (1 - u_w)`;
    7. BADE 2 (`SchmidtSparenbergEdge F`) for the global flow – not a field, it is
       the extra hypothesis of `BADE_of_hypotheses`.

  It is not proved that these hypotheses can be satisfied together: that would
  be the existence of the flow.

  Results on the local edge problem (`SpiralRigidity.lean`, `NeutralModes.lean`,
  `EdgeC1.lean`) support input 7 but are statements about a different object (the
  scale-free planar problem) and are not connected to `F` by a proved theorem.
-/
import Mathlib
import BADE.Topology
import BADE.StreamTube

open Filter Topology Set MeasureTheory

namespace BADE

noncomputable section

/-- **Far wake.**  The sheet radius tends to `rw`; along a sequence of
cross-sections of the stream tube the axial velocity tends uniformly to `uw`;
and at some points behind the disc `p → 0`, `v → 0`, `u → uw`. -/
structure FarWake (F : Flow) (uw rw : ℝ) : Prop where
  radius : Tendsto (fun s => (F.sheet s).2) atTop (𝓝 rw)
  uw_nonneg : 0 ≤ uw
  sections : ∃ sN xs ρs ε : ℕ → ℝ,
    (∀ n, 0 < sN n) ∧ (∀ n, F.sheet (sN n) = (xs n, ρs n)) ∧ Tendsto ρs atTop (𝓝 rw) ∧
    (∀ n, ∃ S : Set ℝ, S.Countable ∧ ∀ r ∈ Ioo 0 (ρs n) \ S, (xs n, r) ∈ F.region) ∧
    (∀ n, IntervalIntegrable (fun r => r * F.u (xs n, r)) volume 0 (ρs n)) ∧
    (∀ n, ∀ r ∈ Ioc 0 (ρs n), |F.u (xs n, r) - uw| ≤ ε n) ∧ Tendsto ε atTop (𝓝 0)
  wake_points : ∃ q : ℕ → ℝ × ℝ, (∀ n, BehindDisc F (q n)) ∧
    Tendsto (fun n => F.p (q n)) atTop (𝓝 0) ∧ Tendsto (fun n => F.v (q n)) atTop (𝓝 0) ∧
    Tendsto (fun n => F.u (q n)) atTop (𝓝 uw)

/-- **Everything that is assumed.**  `F` the flow, `ψ` its stream function with
value `ψe` on the sheet, `uw`, `rw` velocity and radius of the far wake, `M` a
bound of the speed, `δ` the size of the neighbourhood of the edge. -/
structure BADEHypotheses (F : Flow) (ψ : ℝ × ℝ → ℝ) (ψe uw rw M δ : ℝ) : Prop where
  /-- 1. the flow solves the Betz problem (existence is part T9) -/
  betz : IsBetzFlow F
  /-- 2. the `+` side of the sheet is connected to upstream infinity -/
  outer_side : ∀ s, 0 < s →
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s)
  /-- 2. the `-` side of the sheet is fluid that has passed the disc -/
  wake_side : ∀ s, 0 < s →
    ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s)
  /-- 3. the speed on both sides of the sheet is at most `M` -/
  M_pos : 0 < M
  sheet_speed : ∀ s, 0 < s → eucl (F.velPlus s) ≤ M ∧ eucl (F.velMinus s) ≤ M
  /-- 3. the speed is at most `M` within distance `δ` of the edge -/
  δ_pos : 0 < δ
  edge_speed : ∀ q ∈ F.region, rho q < δ → eucl (F.vel q) ≤ M
  /-- 4. Stokes stream function -/
  stream : IsStreamFunction F ψ ψe
  /-- 5. parallel jet far downstream -/
  far_wake : FarWake F uw rw
  /-- 6. axial momentum balance (Froude), with `u_d = 2 ψe` -/
  froude : (4 / 9 : ℝ) = 2 * ψe * (1 - uw)

/-- **Conditional BADE theorem.** -/
theorem BADE_conditional {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe uw rw M δ : ℝ}
    (H : BADEHypotheses F ψ ψe uw rw M δ) :
    (∀ s, 0 < s → eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) ∧
    (∀ s, 0 < s → 4 / (9 * M) ≤ F.gamma s ∧ F.gamma s ≤ 2 * M) ∧
    BoundedStrength F ∧ BoundedAtEdge F ∧
    uw = 1 / 3 ∧ 2 * ψe = 2 / 3 ∧ rw = Real.sqrt 2 ∧
    WakeRadiusSqrtTwo F ∧ FiniteWakeRadius F := by
  -- the jump
  have hjump : ∀ s, 0 < s → eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9 :=
    fun s hs => H.betz.sheet_jump_betz_of_position hs
      (H.outer_side s hs) (H.wake_side s hs)
  -- the sheet strength
  have hgamma : ∀ s, 0 < s → 4 / (9 * M) ≤ F.gamma s ∧ F.gamma s ≤ 2 * M := fun s hs =>
    F.gamma_bounds_betz H.M_pos (H.sheet_speed s hs).1 (H.sheet_speed s hs).2 (hjump s hs)
  have hB1 : BoundedStrength F := ⟨2 * M, fun s hs => (hgamma s hs).2⟩
  have hB3 : BoundedAtEdge F :=
    ⟨2 * M, δ, H.δ_pos,
      fun q hq hρ => le_trans (H.edge_speed q hq hρ) (by linarith [H.M_pos]),
      fun s hs _ => (hgamma s hs).2⟩
  -- the far wake
  obtain ⟨sN, xs, ρs, ε, hsN, hsheet, hρ, hgood, hint, hu, hε⟩ := H.far_wake.sections
  obtain ⟨q, hq, hp, hv, huq⟩ := H.far_wake.wake_points
  have hρ0 : ∀ n, 0 ≤ ρs n := by
    intro n
    have h1 : (0 : ℝ) < (F.sheet (sN n)).2 := H.betz.sheet_in_halfPlane (sN n) (hsN n)
    rw [hsheet n] at h1
    exact h1.le
  have hflux : ∀ n, ∫ r in (0 : ℝ)..ρs n, r * F.u (xs n, r) = ψe := by
    intro n
    obtain ⟨S, hS, hreg⟩ := hgood n
    exact H.stream.tube_flux (hsN n) (hsheet n) (hρ0 n) hS hreg (hint n)
  have hmass : ψe = uw * rw ^ 2 / 2 := psi_e_far_wake hflux hint hρ0 hρ hu hε
  have huw : uw = 1 / 3 :=
    wake_speed_of_head (fun n => H.betz.head_of_behindDisc (hq n)) hp hv huq
      H.far_wake.uw_nonneg
  have hrw0 : 0 ≤ rw := ge_of_tendsto' hρ hρ0
  obtain ⟨hrw, hud⟩ := betz_far_wake_of_flow hmass huw hrw0 H.froude
  have hB4 : WakeRadiusSqrtTwo F := by
    have := H.far_wake.radius
    rwa [hrw] at this
  exact ⟨hjump, hgamma, hB1, hB3, huw, hud, hrw, hB4, finiteWakeRadius_of_sqrtTwo hB4⟩

/-- **BADE from the hypotheses and the edge state.**  If in addition the sheet of
`F` is a Schmidt–Sparenberg spiral at the edge (BADE 2), all four parts of the
BADE statement hold for `F`. -/
theorem BADE_of_hypotheses {F : Flow} {ψ : ℝ × ℝ → ℝ} {ψe uw rw M δ : ℝ}
    (H : BADEHypotheses F ψ ψe uw rw M δ) (hedge : SchmidtSparenbergEdge F) :
    IsBetzFlow F ∧ BoundedStrength F ∧ SchmidtSparenbergEdge F ∧
      BoundedAtEdge F ∧ FiniteWakeRadius F := by
  obtain ⟨-, -, h1, h3, -, -, -, -, h4⟩ := BADE_conditional H
  exact ⟨H.betz, h1, hedge, h3, h4⟩

/-- **Reduction of the conjecture.**  The statement of `BADE_conjecture`
(`Statement.lean`) follows from the existence of a flow that satisfies
`BADEHypotheses` and has the Schmidt–Sparenberg edge. -/
theorem BADE_reduction
    (hex : ∃ (F : Flow) (ψ : ℝ × ℝ → ℝ) (ψe uw rw M δ : ℝ),
      BADEHypotheses F ψ ψe uw rw M δ ∧ SchmidtSparenbergEdge F) :
    ∃ F : Flow, IsBetzFlow F ∧ BoundedStrength F ∧ SchmidtSparenbergEdge F ∧
      BoundedAtEdge F ∧ FiniteWakeRadius F := by
  obtain ⟨F, ψ, ψe, uw, rw, M, δ, H, hedge⟩ := hex
  exact ⟨F, BADE_of_hypotheses H hedge⟩

end

end BADE
