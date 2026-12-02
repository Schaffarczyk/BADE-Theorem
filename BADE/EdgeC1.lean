/-
  BADE – the edge cannot be a point of one-sided continuity of the velocity
  ========================================================================

  Unconditional counterpart of the final sentence of Theorem 4 (BoCoScha paper).
  No blow-up theory, no monotonicity formula, no minimality is used.

  Statement.  Let `Ψ` be the stream function near the edge `E`, with the two
  phases `{Ψ > Ψ_e}` (outer) and `{Ψ < Ψ_e}` (inner).  Suppose

  (a) `∇Ψ` has a limit at `E` from the outer phase and a limit at `E` from the
      inner phase (the velocity is continuous up to the edge from each side);
  (b) the level set `{Ψ = Ψ_e}` reaches `E` through points at which `∇Ψ` is
      continuous (the passive branch: the dividing streamline upstream of the
      disc, which carries no vorticity);
  (c) a sheet reaches `E` through points at which the one-sided limits
      `G_out`, `G_in` of `|∇Ψ|²` exist.

  Then `G_out - G_in → 0` along the sheet towards `E`.  In particular the
  Bernoulli jump `G_out - G_in = -2 b r²` of Eq. (12) is impossible for `b ≠ 0`.

  The sheet in (c) is an arbitrary sequence of points; it need not be a graph
  `r = R(z)` and may wind around the edge.

  Proved here (no `sorry`):
  * `tendsto_of_tendsto_nhdsWithin_seq`   one-sided limits at nearby points
                                          inherit the one-sided limit at `E`
  * `gradLimits_eq`                       (a) + (b)  ⇒  the two limits agree
  * `jump_tendsto_zero`                   (a) + (b) + (c)  ⇒  jump → 0
  * `no_gradLimits_of_sheet_jump`         no sheet with jump → c ≠ 0
  * `not_gradLimitsAtEdge`                graph form `FiniteSlopeFullJump`, `b ≠ 0`
  * `not_gradLimitsAtEdge_betz`           Betz load `b = -4/9`
  * `no_edgeMinimizer_gradLimits`         the same for edge minimizers of Eq. (11)

  Consequence for BADE: with the full jump at the edge, bounded `u`, `v`, `γ`
  are possible only if the velocity has *no* one-sided limit at `E` – as in the
  Schmidt–Sparenberg spiral, where the speed stays between `e^{-π} V` and `V`
  while its direction turns indefinitely.
-/
import Mathlib
import BADE.BlowUpExistence

open Real Set Filter Topology

namespace BADE

noncomputable section

/-! ### A general lemma on one-sided limits -/

/-- If `f` has the limit `A` at `e` within `P`, and `c n` is the limit of `f`
within `P` at points `y n → e` of the closure of `P`, then `c n → A`. -/
theorem tendsto_of_tendsto_nhdsWithin_seq {E : Type*} [TopologicalSpace E] [RegularSpace E]
    {f : ℂ → E} {P : Set ℂ} {e : ℂ} {A : E} (hA : Tendsto f (𝓝[P] e) (𝓝 A))
    {y : ℕ → ℂ} (hy : Tendsto y atTop (𝓝 e)) (hyP : ∀ n, y n ∈ closure P)
    {c : ℕ → E} (hc : ∀ n, Tendsto f (𝓝[P] (y n)) (𝓝 (c n))) :
    Tendsto c atTop (𝓝 A) := by
  rw [(closed_nhds_basis A).tendsto_right_iff]
  rintro C ⟨hC, hCc⟩
  have h1 : f ⁻¹' C ∈ 𝓝[P] e := hA hC
  obtain ⟨U, hUo, heU, hU⟩ := mem_nhdsWithin.mp h1
  filter_upwards [hy.eventually (hUo.mem_nhds heU)] with n hn
  have : (𝓝[P] (y n)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hyP n)
  refine hCc.mem_of_tendsto (hc n) ?_
  have h2 : U ∩ P ∈ 𝓝[P] (y n) := mem_nhdsWithin.mpr ⟨U, hUo, hn, Subset.rfl⟩
  filter_upwards [h2] with z hz
  exact hU hz

/-! ### The two one-sided limits of `∇Ψ` agree -/

/-- `|L|²` for a linear form `L` on the plane. -/
def normSqForm (L : ℂ →L[ℝ] ℝ) : ℝ := L 1 ^ 2 + L Complex.I ^ 2

theorem continuous_normSqForm : Continuous normSqForm := by
  unfold normSqForm
  fun_prop

theorem gradSq_eq_normSqForm (Ψ : ℂ → ℝ) (x : ℂ) : gradSq Ψ x = normSqForm (fderiv ℝ Ψ x) := rfl

/-- **(a) + (b) ⇒ one limit.**  If `∇Ψ` has limits `A`, `B` at `e` from two sets
`P`, `Q`, and there are points `x n → e` in the closure of both at which `∇Ψ` is
continuous, then `A = B`. -/
theorem gradLimits_eq {Ψ : ℂ → ℝ} {P Q : Set ℂ} {e : ℂ} {A B : ℂ →L[ℝ] ℝ}
    (hA : Tendsto (fderiv ℝ Ψ) (𝓝[P] e) (𝓝 A)) (hB : Tendsto (fderiv ℝ Ψ) (𝓝[Q] e) (𝓝 B))
    {x : ℕ → ℂ} (hx : Tendsto x atTop (𝓝 e))
    (hxP : ∀ n, x n ∈ closure P) (hxQ : ∀ n, x n ∈ closure Q)
    (hxc : ∀ n, ContinuousAt (fderiv ℝ Ψ) (x n)) : A = B := by
  have h1 : Tendsto (fun n => fderiv ℝ Ψ (x n)) atTop (𝓝 A) :=
    tendsto_of_tendsto_nhdsWithin_seq hA hx hxP
      (fun n => (hxc n).tendsto.mono_left nhdsWithin_le_nhds)
  have h2 : Tendsto (fun n => fderiv ℝ Ψ (x n)) atTop (𝓝 B) :=
    tendsto_of_tendsto_nhdsWithin_seq hB hx hxQ
      (fun n => (hxc n).tendsto.mono_left nhdsWithin_le_nhds)
  exact tendsto_nhds_unique h1 h2

/-- **(a) + (b) + (c) ⇒ the jump tends to zero.**  `s n → e` are points of a
sheet (any geometry) at which the one-sided limits `Go n`, `Gi n` of `|∇Ψ|²`
from `P` and `Q` exist. -/
theorem jump_tendsto_zero {Ψ : ℂ → ℝ} {P Q : Set ℂ} {e : ℂ} {A B : ℂ →L[ℝ] ℝ}
    (hA : Tendsto (fderiv ℝ Ψ) (𝓝[P] e) (𝓝 A)) (hB : Tendsto (fderiv ℝ Ψ) (𝓝[Q] e) (𝓝 B))
    {x : ℕ → ℂ} (hx : Tendsto x atTop (𝓝 e))
    (hxP : ∀ n, x n ∈ closure P) (hxQ : ∀ n, x n ∈ closure Q)
    (hxc : ∀ n, ContinuousAt (fderiv ℝ Ψ) (x n))
    {s : ℕ → ℂ} (hs : Tendsto s atTop (𝓝 e))
    (hsP : ∀ n, s n ∈ closure P) (hsQ : ∀ n, s n ∈ closure Q)
    {Go Gi : ℕ → ℝ}
    (hGo : ∀ n, Tendsto (gradSq Ψ) (𝓝[P] (s n)) (𝓝 (Go n)))
    (hGi : ∀ n, Tendsto (gradSq Ψ) (𝓝[Q] (s n)) (𝓝 (Gi n))) :
    Tendsto (fun n => Go n - Gi n) atTop (𝓝 0) := by
  have hAB : A = B := gradLimits_eq hA hB hx hxP hxQ hxc
  have hqA : Tendsto (gradSq Ψ) (𝓝[P] e) (𝓝 (normSqForm A)) :=
    (continuous_normSqForm.tendsto A).comp hA
  have hqB : Tendsto (gradSq Ψ) (𝓝[Q] e) (𝓝 (normSqForm B)) :=
    (continuous_normSqForm.tendsto B).comp hB
  have h1 : Tendsto Go atTop (𝓝 (normSqForm A)) :=
    tendsto_of_tendsto_nhdsWithin_seq hqA hs hsP hGo
  have h2 : Tendsto Gi atTop (𝓝 (normSqForm B)) :=
    tendsto_of_tendsto_nhdsWithin_seq hqB hs hsQ hGi
  have h3 := h1.sub h2
  rwa [hAB, sub_self] at h3

/-- **No sheet with a non-vanishing jump.**  Under (a) and (b), a sheet reaching
`e` (any geometry) cannot carry a jump of `|∇Ψ|²` that tends to `c ≠ 0`. -/
theorem no_gradLimits_of_sheet_jump {Ψ : ℂ → ℝ} {P Q : Set ℂ} {e : ℂ} {A B : ℂ →L[ℝ] ℝ}
    (hA : Tendsto (fderiv ℝ Ψ) (𝓝[P] e) (𝓝 A)) (hB : Tendsto (fderiv ℝ Ψ) (𝓝[Q] e) (𝓝 B))
    {x : ℕ → ℂ} (hx : Tendsto x atTop (𝓝 e))
    (hxP : ∀ n, x n ∈ closure P) (hxQ : ∀ n, x n ∈ closure Q)
    (hxc : ∀ n, ContinuousAt (fderiv ℝ Ψ) (x n))
    {s : ℕ → ℂ} (hs : Tendsto s atTop (𝓝 e))
    (hsP : ∀ n, s n ∈ closure P) (hsQ : ∀ n, s n ∈ closure Q)
    {Go Gi : ℕ → ℝ}
    (hGo : ∀ n, Tendsto (gradSq Ψ) (𝓝[P] (s n)) (𝓝 (Go n)))
    (hGi : ∀ n, Tendsto (gradSq Ψ) (𝓝[Q] (s n)) (𝓝 (Gi n)))
    {c : ℝ} (hjump : Tendsto (fun n => Go n - Gi n) atTop (𝓝 c)) : c = 0 :=
  tendsto_nhds_unique hjump
    (jump_tendsto_zero hA hB hx hxP hxQ hxc hs hsP hsQ hGo hGi)

/-! ### The edge of the actuator disc -/

/-- **Velocity continuous up to the edge from each side.**
(a) `∇Ψ` has a limit at the edge from the outer phase and from the inner phase;
(b) the level set `{Ψ = Ψ_e}` reaches the edge through points at which `∇Ψ` is
continuous (the passive branch). -/
def GradLimitsAtEdge (Ψ : ℂ → ℝ) : Prop :=
  (∃ A : ℂ →L[ℝ] ℝ, Tendsto (fderiv ℝ Ψ) (𝓝[outerPhase Ψ] edge) (𝓝 A)) ∧
  (∃ B : ℂ →L[ℝ] ℝ, Tendsto (fderiv ℝ Ψ) (𝓝[innerPhase Ψ] edge) (𝓝 B)) ∧
  ∃ x : ℕ → ℂ, Tendsto x atTop (𝓝 edge) ∧
    ∀ n, x n ∈ closure (outerPhase Ψ) ∧ x n ∈ closure (innerPhase Ψ) ∧
      ContinuousAt (fderiv ℝ Ψ) (x n)

/-- Points of the graph sheet `r = R(z)` tend to the edge as `z ↓ 0`. -/
theorem tendsto_sheetPt_edge {R : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hR0 : R 0 = 1)
    (hRc : ContinuousOn R (Ico 0 δ)) {z : ℕ → ℝ} (hz : ∀ n, z n ∈ Ioo 0 δ)
    (hz0 : Tendsto z atTop (𝓝 0)) :
    Tendsto (fun n => R (z n)) atTop (𝓝 1) ∧
    Tendsto (fun n => sheetPt R (z n)) atTop (𝓝 edge) := by
  have h0 : (0 : ℝ) ∈ Ico 0 δ := ⟨le_rfl, hδ⟩
  have hzI : Tendsto z atTop (𝓝[Ico 0 δ] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz0
      (Eventually.of_forall fun n => ⟨(hz n).1.le, (hz n).2⟩)
  have hR : Tendsto (fun n => R (z n)) atTop (𝓝 1) := by
    have := (hRc 0 h0).tendsto.comp hzI
    rwa [hR0] at this
  refine ⟨hR, ?_⟩
  have h1 : Tendsto (fun n => ((z n : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 0).comp hz0
  have h2 : Tendsto (fun n => ((R (z n) : ℝ) : ℂ)) atTop (𝓝 ((1 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).comp hR
  have h3 := h1.add (h2.mul_const Complex.I)
  simpa [sheetPt, edge] using h3

/-- **Main theorem.**  If the free boundary enters the edge as a graph
`r = R(z)` carrying the full Bernoulli jump of Eq. (12) with `b ≠ 0`, then the
velocity is *not* continuous up to the edge from each side. -/
theorem not_gradLimitsAtEdge {b : ℝ} (hb : b ≠ 0) {Ψ : ℂ → ℝ}
    (hfs : FiniteSlopeFullJump b Ψ) : ¬ GradLimitsAtEdge Ψ := by
  rintro ⟨⟨A, hA⟩, ⟨B, hB⟩, x, hx, hxall⟩
  obtain ⟨δ, slope, R, Gout, Gin, hδ, hR0, hRc, -, hsheet⟩ := hfs
  -- axial positions zₙ = δ / (n + 2) ↓ 0
  set z : ℕ → ℝ := fun n => δ / ((n : ℝ) + 2) with hzdef
  have hz : ∀ n, z n ∈ Ioo 0 δ := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨by positivity, ?_⟩
    show δ / ((n : ℝ) + 2) < δ
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hz0 : Tendsto z atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop h1
  obtain ⟨hR, hs⟩ := tendsto_sheetPt_edge hδ hR0 hRc hz hz0
  have hjump : Tendsto (fun n => Gout (z n) - Gin (z n)) atTop (𝓝 (-2 * b * 1 ^ 2)) := by
    have h1 : Tendsto (fun n => -2 * b * R (z n) ^ 2) atTop (𝓝 (-2 * b * 1 ^ 2)) :=
      (hR.pow 2).const_mul (-2 * b)
    refine h1.congr fun n => ?_
    exact ((hsheet (z n) (hz n)).2.2.2.2.2).symm
  have hc := no_gradLimits_of_sheet_jump hA hB hx
    (fun n => (hxall n).1) (fun n => (hxall n).2.1) (fun n => (hxall n).2.2) hs
    (fun n => (hsheet (z n) (hz n)).2.1) (fun n => (hsheet (z n) (hz n)).2.2.1)
    (fun n => (hsheet (z n) (hz n)).2.2.2.1) (fun n => (hsheet (z n) (hz n)).2.2.2.2.1) hjump
  apply hb
  linarith

/-- The Betz load `b = -4/9` (jump `λ_E² = 8/9`). -/
theorem not_gradLimitsAtEdge_betz {Ψ : ℂ → ℝ} (hfs : FiniteSlopeFullJump (-4 / 9) Ψ) :
    ¬ GradLimitsAtEdge Ψ :=
  not_gradLimitsAtEdge (by norm_num) hfs

/-- The same for minimizers of Eq. (11): no edge minimizer brings the free
boundary into the edge carrying the full jump with a velocity that is continuous
up to the edge from each side.  (Minimality is not used in the proof; the
statement is recorded in this form for comparison with
`no_edgeMinimizer_finiteSlope`, where `EdgeBlowUpHypothesis` is assumed instead
of `GradLimitsAtEdge`.) -/
theorem no_edgeMinimizer_gradLimits {b : ℝ} (hb : b < 0) {Ψ : ℂ → ℝ}
    (_ : IsEdgeMinimizer b Ψ) (hgl : GradLimitsAtEdge Ψ) : ¬ FiniteSlopeFullJump b Ψ :=
  fun hfs => not_gradLimitsAtEdge hb.ne hfs hgl

end

end BADE
