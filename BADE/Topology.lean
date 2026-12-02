/-
  BADE, part T1 (closed) – the Bernoulli jump from irrotationality and the
  position of the sheet
  ======================================================================

  `Bernoulli.lean` proves `|v⁺|² - |v⁻|² = 8/9` on the sheet under two hypotheses
  on the head next to the sheet, which were justified by "streamline topology".
  Here these hypotheses are derived.  No `sorry`.

  Used from `IsBetzFlow`: the flow is irrotational in the fluid region,
  `∂v/∂x = ∂u/∂r` (field `irrotational`, definition `Irrotational` in
  `FlowDefs.lean`; a separate hypothesis until 01.12.2026).  All vorticity sits
  on the sheet; this is the classical actuator-disc model.

  1. `IsBetzFlow.fderiv_head_eq_zero`
       In an irrotational Betz flow the gradient of the total head vanishes
       (Crocco): `∂H/∂x = v ω`, `∂H/∂r = -u ω` with `ω = ∂v/∂x - ∂u/∂r`.
  2. `IsBetzFlow.head_eq_of_mem_component`
       Hence the head is constant on every connected component of the fluid
       region.  No streamlines are needed.
  3. `head_eq_half_of_reachesUpstream`
       `H = 1/2` at every point whose component reaches arbitrarily far
       upstream (`ReachesUpstream`).
  4. `head_of_behindDisc`
       `H = 1/2 - 4/9` at every point whose component touches the downstream
       face of the disc at a point whose upstream face is reached from upstream
       (`BehindDisc`).
  5. `IsBetzFlow.sheet_jump_betz_of_position`
       If the points next to the `+` side of the sheet reach upstream and the
       points next to the `-` side lie behind the disc, then
       `|v⁺|² - |v⁻|² = 8/9`.

  What is left of T1 are the two hypotheses of 5.  They are statements about
  the position of the sheet in the plane only (which side of the curve is
  connected to what); no fluid dynamics is involved.  Proving them for a given
  sheet is a Jordan-curve type argument.
-/
import Mathlib
import BADE.Bernoulli

open Filter Topology Set

namespace BADE

noncomputable section

/-- **Crocco.**  In an irrotational Betz flow the gradient of the total head
vanishes in the fluid region. -/
theorem IsBetzFlow.fderiv_head_eq_zero {F : Flow} (h : IsBetzFlow F)
    {q : ℝ × ℝ} (hq : q ∈ F.region) : fderiv ℝ F.head q = 0 := by
  have hn : F.region ∈ 𝓝 q := h.region_open.mem_nhds hq
  have hu : HasFDerivAt F.u (fderiv ℝ F.u q) q :=
    ((h.u_smooth.contDiffAt hn).differentiableAt (by norm_num)).hasFDerivAt
  have hv : HasFDerivAt F.v (fderiv ℝ F.v q) q :=
    ((h.v_smooth.contDiffAt hn).differentiableAt (by norm_num)).hasFDerivAt
  have hp : HasFDerivAt F.p (fderiv ℝ F.p q) q :=
    ((h.p_smooth.contDiffAt hn).differentiableAt (by norm_num)).hasFDerivAt
  have hH : HasFDerivAt F.head
      (fderiv ℝ F.p q + (F.u q) • fderiv ℝ F.u q + (F.v q) • fderiv ℝ F.v q) q := by
    have h1 := hp.add (((hu.pow 2).add (hv.pow 2)).const_mul (1 / 2 : ℝ))
    have hfun : F.head
        = F.p + fun y => (1 / 2 : ℝ) * (((fun x => F.u x ^ 2) + fun x => F.v x ^ 2) y) := by
      funext x
      simp only [Flow.head, Pi.add_apply]
      ring
    rw [hfun]
    refine h1.congr_fderiv ?_
    ext <;> simp <;> ring
  rw [hH.fderiv]
  have ex := h.euler_x q hq
  have er := h.euler_r q hq
  have hi := h.irrotational q hq
  refine ContinuousLinearMap.ext fun w => ?_
  have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hw]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, zero_apply]
  linear_combination w.1 * ex + w.1 * F.v q * hi + w.2 * er - w.2 * F.u q * hi

/-- **The head is constant on connected components of the fluid region.** -/
theorem IsBetzFlow.head_eq_of_mem_component {F : Flow} (h : IsBetzFlow F)
    {q q' : ℝ × ℝ} (hq' : q' ∈ connectedComponentIn F.region q) :
    F.head q' = F.head q := by
  have hq : q ∈ F.region := connectedComponentIn_nonempty_iff.mp ⟨q', hq'⟩
  have hsub : connectedComponentIn F.region q ⊆ F.region := connectedComponentIn_subset _ _
  have hd : DifferentiableOn ℝ F.head (connectedComponentIn F.region q) := fun x hx =>
    (h.differentiableAt_head (hsub hx)).differentiableWithinAt
  exact (h.region_open.connectedComponentIn).is_const_of_fderiv_eq_zero
    isPreconnected_connectedComponentIn hd
    (fun x hx => h.fderiv_head_eq_zero (hsub hx)) hq' (mem_connectedComponentIn hq)

/-- The connected component of `q` in the fluid region reaches arbitrarily far
upstream. -/
def ReachesUpstream (F : Flow) (q : ℝ × ℝ) : Prop :=
  ∀ M : ℝ, ∃ q' ∈ connectedComponentIn F.region q, q'.1 < M

/-- A point that reaches upstream lies in the fluid region. -/
theorem ReachesUpstream.mem_region {F : Flow} {q : ℝ × ℝ} (hq : ReachesUpstream F q) :
    q ∈ F.region := by
  obtain ⟨q', hq', -⟩ := hq 0
  exact connectedComponentIn_nonempty_iff.mp ⟨q', hq'⟩

/-- **`H = 1/2` on the part of the fluid connected to upstream infinity.** -/
theorem IsBetzFlow.head_eq_half_of_reachesUpstream {F : Flow} (h : IsBetzFlow F)
    {q : ℝ × ℝ} (hq : ReachesUpstream F q) : F.head q = 1 / 2 := by
  choose q' hq'mem hq'lt using fun n : ℕ => hq (-(n : ℝ))
  have hx : Tendsto (fun n => (q' n).1) atTop atBot :=
    tendsto_atBot_mono (fun n => (hq'lt n).le)
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have h1 : Tendsto q' atTop (comap Prod.fst atBot ⊓ 𝓟 halfPlane) := by
    refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr hx, tendsto_principal.mpr ?_⟩
    exact Eventually.of_forall fun n => (connectedComponentIn_subset _ _ (hq'mem n)).1
  have h2 : Tendsto (fun n => F.head (q' n)) atTop (𝓝 (1 / 2)) := h.upstream_uniform.comp h1
  have h3 : Tendsto (fun n => F.head (q' n)) atTop (𝓝 (F.head q)) := by
    refine tendsto_const_nhds.congr fun n => ?_
    exact (h.head_eq_of_mem_component (hq'mem n)).symm
  exact tendsto_nhds_unique h3 h2

/-- The connected component of `q` touches the downstream face of the disc at an
interior disc point (not on the sheet) whose upstream face is reached from
upstream infinity: `q` is fluid that has passed the disc. -/
def BehindDisc (F : Flow) (q : ℝ × ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ((0 : ℝ), r) ∉ F.sheetSet ∧
    (∃ᶠ q' in 𝓝[upSide] ((0 : ℝ), r), ReachesUpstream F q') ∧
    (∃ᶠ q' in 𝓝[downSide] ((0 : ℝ), r), q' ∈ connectedComponentIn F.region q)

theorem BehindDisc.mem_region {F : Flow} {q : ℝ × ℝ} (hq : BehindDisc F q) : q ∈ F.region := by
  obtain ⟨r, -, -, -, -, hdown⟩ := hq
  obtain ⟨q', hq'⟩ := hdown.exists
  exact connectedComponentIn_nonempty_iff.mp ⟨q', hq'⟩

/-- **`H = 1/2 - 4/9` behind the disc.** -/
theorem IsBetzFlow.head_of_behindDisc {F : Flow} (h : IsBetzFlow F)
    {q : ℝ × ℝ} (hq : BehindDisc F q) : F.head q = 1 / 2 - 4 / 9 := by
  obtain ⟨r, h0, h1, hns, hup, hdown⟩ := hq
  obtain ⟨Hm, Hp, hHm, hHp, hjump⟩ := h.disc_regular.head_jump h0 h1 hns
  have e1 : Hm = 1 / 2 := by
    by_contra hne
    obtain ⟨q', hq'1, hq'2⟩ := (hup.and_eventually (hHm.eventually_ne hne)).exists
    exact hq'2 (h.head_eq_half_of_reachesUpstream hq'1)
  have e2 : Hp = F.head q := by
    by_contra hne
    obtain ⟨q', hq'1, hq'2⟩ := (hdown.and_eventually (hHp.eventually_ne hne)).exists
    exact hq'2 (h.head_eq_of_mem_component hq'1)
  linarith

/-- **T1.**  In an irrotational Betz flow, if the points next to the `+` side of
the sheet at `s` are connected to upstream infinity and the points next to the
`-` side are fluid that has passed the disc, then `|v⁺|² - |v⁻|² = 8/9`. -/
theorem IsBetzFlow.sheet_jump_betz_of_position {F : Flow} (h : IsBetzFlow F)
    {s : ℝ} (hs : 0 < s)
    (hplus : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ReachesUpstream F (F.sheet s + ε • F.normal s))
    (hminus : ∀ᶠ ε in 𝓝[<] (0 : ℝ), BehindDisc F (F.sheet s + ε • F.normal s)) :
    eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9 :=
  h.sheet_jump_betz hs
    (hplus.mono fun _ hε => h.head_eq_half_of_reachesUpstream hε)
    (hminus.mono fun _ hε => h.head_of_behindDisc hε)

end

end BADE
