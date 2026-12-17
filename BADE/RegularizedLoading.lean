/-
  BADE, L1 – existence split into a regularised problem and a limit
  =================================================================

  `Reduction.lean` lists existence as the open statement
      `OpenExistence`  :  some flow satisfies `BetzCore`        (L1).
  This file replaces it by three separately named open statements and proves
  that together they give L1.  L1 itself is NOT proved here, and none of the
  three statements is proved.

  Idea.  Smooth the pressure jump towards the edge: `Δp(r) = (4/9)·g(r)` with a
  load profile `g` that is `C¹`, non-increasing, `0 ≤ g ≤ 1` and `g(1) = 0`;
  example `g_ε(r) = 1 - exp(-(1 - r)/ε)` (`expLoad`).  Behind the disc the total
  head of the streamline that crossed the disc at radius `R` is
  `H = H₀ - (4/9) g(R)`.  If the axial velocity on the disc is positive, the
  trace `r ↦ ψ(0, r)` is strictly increasing with inverse `R(ψ)`, and in the
  wake the stream function solves the semilinear equation
      `L ψ = r² H'(ψ)`,   `H(ψ) = H₀ - (4/9) g(R(ψ))`,
  with `L = ∂²_r - r⁻¹ ∂_r + ∂²_x` (`stokesL`), and `L ψ = 0` outside the wake.
  For fixed `g` there is no free boundary: the sheet is replaced by a vortex
  layer.  The sheet should appear in the limit `g → 1` on `[0, 1)`.

  * `RegularizedBetzFlow g H₀ R ψ ψE`   one flow with smooth loading `g`.
      STRONG ASSUMPTIONS built into this structure (they are not known to hold):
      - `disc_through`: the trace `ψ(0, ·)` is strictly increasing on `[0, 1]`
        (no reverse flow through the disc);
      - `eq_wake`: in the whole wake set `{x > 0, 0 < ψ < ψE}` the head is the
        function `H(ψ)` of the stream function.  This is the formal content of
        "no closed streamlines in the wake": on a closed streamline that does
        not cross the disc, `H` is not fixed by the loading.
  * `UniformBounds C c Cψ ψ ψE`   bounds `S1`–`S4` with constants that do not
      depend on the regularisation: local energy, speed away from the vortex
      layer and the edge, local mass of the vorticity, `c ≤ ψE ≤ Cψ`.
      Deliberately absent: a Lipschitz bound up to the edge (that is L2) and
      any statement on the shape of the sheet at the edge (that is L4).

  * `OpenRegularizedExistence gfam`   (L1a)  for all small `ε` a regularised
      flow with load `gfam ε` exists, with uniform bounds.
  * `OpenSheetCompactness gfam`       (L1b-i) every such family has a sequence
      `εₙ → 0` along which `ψ` converges locally uniformly to a limit that is
      `L`-harmonic off the level set `{x ≥ 0, ψ = ψE}` (`SheetLimit`).
  * `OpenSheetStructure gfam`         (L1b-ii) such a limit is the stream
      function of a flow satisfying `BetzCore` (sheet a `C²` curve from the
      edge, one-sided velocities, jump, far wake).  This is the hard part
      (two-phase compactness with the jump condition passing to the limit).

  Proved (no `sorry`, no `axiom`):
  * `openExistence_of_regularized`   L1a ∧ L1b-i ∧ L1b-ii ⊢ L1;
  * `BADE_of_regularized`            the reduction theorem with L1 replaced by
                                     L1a, L1b-i, L1b-ii;
  * `RegularizedBetzFlow.stokesL_nonneg`   with a non-increasing load the
      vorticity in the wake has one sign (`L ψ ≥ 0`), the input a Delort-type
      argument needs;
  * `headOf_monotoneOn`, `headOf_hasDerivAt`, `headOf_total`,
    `headOf_total_le`  the head across the wake is monotone in `ψ` and varies by
      `(4/9)·g(0) ≤ 4/9` in total;
  * `expLoad_loadProfile`, `expLoad_approx`, `expLoad_total_tendsto`
      `g_ε` is a load profile, `g_ε → 1` on `[0, 1)`, and the total variation of
      the head tends to the Betz value `4/9`.

  Literature (see the project notes): rigorous existence results with a head
  function `H(ψ)` take `H` from upstream data (jets with vorticity) or prescribe
  the vorticity function (vortex rings); none couples `H` to the trace of `ψ`
  on an interior surface.  Vortex layer → vortex sheet limits are known only
  for closed sheets.  So all three statements are open.
-/
import Mathlib
import BADE.Reduction
import BADE.BlowUpEquation

open Filter Topology Set MeasureTheory

namespace BADE

noncomputable section

/-! ### Load profiles -/

/-- A smooth load profile on the disc: the pressure jump at radius `r` is
`(4/9)·g(r)`.  `C¹`, non-increasing on `[0, 1]`, between `0` and `1`, zero at
the edge. -/
structure LoadProfile (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 g
  anti : AntitoneOn g (Icc 0 1)
  edge : g 1 = 0
  nonneg : ∀ r ∈ Icc (0 : ℝ) 1, 0 ≤ g r
  le_one : ∀ r ∈ Icc (0 : ℝ) 1, g r ≤ 1

/-- A family of load profiles that tends to the uniform Betz loading on `[0, 1)`
as `ε → 0⁺`. -/
def ApproxLoads (gfam : ℝ → ℝ → ℝ) : Prop :=
  (∀ ε, 0 < ε → LoadProfile (gfam ε)) ∧
    ∀ r, 0 ≤ r → r < 1 → Tendsto (fun ε => gfam ε r) (𝓝[>] 0) (𝓝 1)

/-- The example `g_ε(r) = 1 - exp(-(1 - r)/ε)`. -/
def expLoad (ε r : ℝ) : ℝ := 1 - Real.exp (-(1 - r) / ε)

theorem expLoad_one (ε : ℝ) : expLoad ε 1 = 0 := by simp [expLoad]

theorem expLoad_antitone {ε : ℝ} (hε : 0 < ε) : Antitone (expLoad ε) := by
  intro a b hab
  have h : -(1 - a) / ε ≤ -(1 - b) / ε := by
    rw [div_le_div_iff_of_pos_right hε]; linarith
  have := Real.exp_le_exp.mpr h
  simp only [expLoad]; linarith

theorem expLoad_nonneg {ε r : ℝ} (hε : 0 < ε) (hr : r ≤ 1) : 0 ≤ expLoad ε r := by
  have h : -(1 - r) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  have := Real.exp_le_one_iff.mpr h
  simp only [expLoad]; linarith

theorem expLoad_le_one (ε r : ℝ) : expLoad ε r ≤ 1 := by
  simp only [expLoad]; linarith [Real.exp_pos (-(1 - r) / ε)]

theorem expLoad_contDiff (ε : ℝ) : ContDiff ℝ 1 (expLoad ε) :=
  contDiff_const.sub (Real.contDiff_exp.comp ((contDiff_const.sub contDiff_id).neg.div_const ε))

/-- `g_ε' (r) = -exp(-(1 - r)/ε)/ε`. -/
theorem expLoad_hasDerivAt (ε r : ℝ) :
    HasDerivAt (expLoad ε) (-(Real.exp (-(1 - r) / ε) / ε)) r := by
  have h1 : HasDerivAt (fun x : ℝ => -(1 - x) / ε) (1 / ε) r := by
    exact (((hasDerivAt_id' r).const_sub 1).neg.div_const ε).congr_deriv (by ring)
  exact (h1.exp.const_sub 1).congr_deriv (by ring)

theorem expLoad_deriv_nonpos {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    -(Real.exp (-(1 - r) / ε) / ε) ≤ 0 := by
  have := div_pos (Real.exp_pos (-(1 - r) / ε)) hε
  linarith

theorem expLoad_loadProfile {ε : ℝ} (hε : 0 < ε) : LoadProfile (expLoad ε) where
  smooth := expLoad_contDiff ε
  anti := (expLoad_antitone hε).antitoneOn _
  edge := expLoad_one ε
  nonneg := fun _ hr => expLoad_nonneg hε hr.2
  le_one := fun r _ => expLoad_le_one ε r

/-- `g_ε(r) → 1` for every `r < 1`. -/
theorem expLoad_tendsto_one {r : ℝ} (hr : r < 1) :
    Tendsto (fun ε => expLoad ε r) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun ε : ℝ => (1 - r) * ε⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (by linarith)
  have h2 : Tendsto (fun ε : ℝ => -(1 - r) / ε) (𝓝[>] 0) atBot := by
    refine (tendsto_neg_atTop_atBot.comp h1).congr' ?_
    filter_upwards with ε
    show -((1 - r) * ε⁻¹) = -(1 - r) / ε
    ring
  have h3 := Real.tendsto_exp_atBot.comp h2
  have h4 : Tendsto (fun ε : ℝ => 1 - Real.exp (-(1 - r) / ε)) (𝓝[>] 0) (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub h3
  rw [sub_zero] at h4
  exact h4

theorem expLoad_approx : ApproxLoads expLoad :=
  ⟨fun _ hε => expLoad_loadProfile hε, fun _ _ hr => expLoad_tendsto_one hr⟩

/-! ### The head behind the disc as a function of the stream function -/

/-- Total head behind the disc on the streamline `ψ = s`: `H₀ - (4/9) g(R(s))`,
where `R(s)` is the radius at which that streamline crossed the disc. -/
def headOf (g : ℝ → ℝ) (H₀ : ℝ) (R : ℝ → ℝ) (s : ℝ) : ℝ := H₀ - 4 / 9 * g (R s)

/-- With a non-increasing load and an increasing crossing radius, the head is
non-decreasing in `ψ`. -/
theorem headOf_monotoneOn {g R : ℝ → ℝ} {H₀ : ℝ} {S : Set ℝ} (hg : LoadProfile g)
    (hR : MonotoneOn R S) (hmap : MapsTo R S (Icc 0 1)) : MonotoneOn (headOf g H₀ R) S := by
  intro a ha b hb hab
  have := hg.anti (hmap ha) (hmap hb) (hR ha hb hab)
  simp only [headOf]; linarith

theorem headOf_hasDerivAt {g R : ℝ → ℝ} {H₀ g' R' s : ℝ} (hg : HasDerivAt g g' (R s))
    (hR : HasDerivAt R R' s) : HasDerivAt (headOf g H₀ R) (-(4 / 9) * (g' * R')) s := by
  exact (((hg.comp s hR).const_mul (4 / 9 : ℝ)).const_sub H₀).congr_deriv (by ring)

theorem headOf_deriv_nonneg {g' R' : ℝ} (hg' : g' ≤ 0) (hR' : 0 ≤ R') :
    0 ≤ -(4 / 9) * (g' * R') := by nlinarith

/-- Total variation of the head across the wake: from the axis (`R = 0`) to the
edge streamline (`R = 1`) it is `(4/9)·g(0)`. -/
theorem headOf_total {g R : ℝ → ℝ} {H₀ ψE : ℝ} (hg : LoadProfile g) (h0 : R 0 = 0)
    (h1 : R ψE = 1) : headOf g H₀ R ψE - headOf g H₀ R 0 = 4 / 9 * g 0 := by
  simp only [headOf]; rw [h0, h1, hg.edge]; ring

theorem headOf_total_le {g R : ℝ → ℝ} {H₀ ψE : ℝ} (hg : LoadProfile g) (h0 : R 0 = 0)
    (h1 : R ψE = 1) : headOf g H₀ R ψE - headOf g H₀ R 0 ≤ 4 / 9 := by
  rw [headOf_total hg h0 h1]
  have := hg.le_one 0 ⟨le_rfl, zero_le_one⟩
  linarith

/-- For `g_ε` the total variation of the head tends to the Betz value `4/9`. -/
theorem expLoad_total_tendsto :
    Tendsto (fun ε => 4 / 9 * expLoad ε 0) (𝓝[>] 0) (𝓝 (4 / 9)) := by
  have := (expLoad_tendsto_one (r := 0) (by norm_num)).const_mul (4 / 9 : ℝ)
  simpa using this

/-! ### The regularised flow -/

/-- The Stokes operator `L ψ = ψ_rr - ψ_r / r + ψ_xx` (`x = q.1`, `r = q.2`). -/
def stokesL (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := d22 ψ q - d2 ψ q / q.2 + d11 ψ q

/-- The wake: downstream of the disc plane, between the axis and the edge
streamline. -/
def wakeSet (ψ : ℝ × ℝ → ℝ) (ψE : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.1 ∧ 0 < q.2 ∧ 0 < ψ q ∧ ψ q < ψE}

/-- Where the regularised stream function is expected to be `C²`: off the axis,
off the disc plane and off the edge streamline (the head `H` is only `C⁰` across
the edge streamline when `g'(1) ≠ 0`). -/
def smoothSet (ψ : ℝ × ℝ → ℝ) (ψE : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 < q.2 ∧ q.1 ≠ 0 ∧ ψ q ≠ ψE}

/-- Squared speed `|∇ψ|² / r²`. -/
def speedSq (ψ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := (d1 ψ q ^ 2 + d2 ψ q ^ 2) / q.2 ^ 2

/-- **A flow with smooth loading `g`.**  `ψE` is the value on the edge
streamline, `R` the inverse of the trace `r ↦ ψ(0, r)`.  The fields
`disc_through` and `eq_wake` are strong assumptions, see the header. -/
structure RegularizedBetzFlow (g : ℝ → ℝ) (H₀ : ℝ) (R : ℝ → ℝ) (ψ : ℝ × ℝ → ℝ)
    (ψE : ℝ) : Prop where
  cont : ContinuousOn ψ closedHalfPlane
  axis : ∀ x : ℝ, ψ (x, 0) = 0
  /-- Uniform flow of unit speed upstream. -/
  upstream : ∀ r, 0 < r → Tendsto (fun x => ψ (x, r)) atBot (𝓝 (r ^ 2 / 2))
  /-- No reverse flow through the disc (strong assumption). -/
  disc_through : StrictMonoOn (fun r => ψ (0, r)) (Icc 0 1)
  edge_value : ψ (0, 1) = ψE
  inv_left : ∀ r ∈ Icc (0 : ℝ) 1, R (ψ (0, r)) = r
  inv_maps : MapsTo R (Icc 0 ψE) (Icc 0 1)
  smooth : ContDiffOn ℝ 2 ψ (smoothSet ψ ψE)
  /-- In the whole wake the head is `H(ψ)` (strong assumption: no closed
  streamlines in the wake). -/
  eq_wake : ∀ q ∈ smoothSet ψ ψE, q ∈ wakeSet ψ ψE →
    stokesL ψ q = q.2 ^ 2 * deriv (headOf g H₀ R) (ψ q)
  eq_outside : ∀ q ∈ smoothSet ψ ψE, q ∉ wakeSet ψ ψE → stokesL ψ q = 0
  /-- The far wake is a parallel flow; outside radius `rw` it has unit speed. -/
  far_wake : ∃ (Φ : ℝ → ℝ) (rw : ℝ), 0 < rw ∧ Φ rw = ψE ∧
    (∀ r, rw ≤ r → Φ r = ψE + (r ^ 2 - rw ^ 2) / 2) ∧
    ∀ r, 0 < r → Tendsto (fun x => ψ (x, r)) atTop (𝓝 (Φ r))

/-- **Fixed sign of the vorticity in the wake.**  With a non-increasing load
(`g' ≤ 0`) and an increasing crossing radius (`R' ≥ 0`), `L ψ ≥ 0` at every
smooth point of the wake. -/
theorem RegularizedBetzFlow.stokesL_nonneg {g R : ℝ → ℝ} {H₀ ψE : ℝ} {ψ : ℝ × ℝ → ℝ}
    (hF : RegularizedBetzFlow g H₀ R ψ ψE) {q : ℝ × ℝ} (hq : q ∈ smoothSet ψ ψE)
    (hw : q ∈ wakeSet ψ ψE) {g' R' : ℝ} (hg : HasDerivAt g g' (R (ψ q)))
    (hR : HasDerivAt R R' (ψ q)) (hg' : g' ≤ 0) (hR' : 0 ≤ R') : 0 ≤ stokesL ψ q := by
  rw [hF.eq_wake q hq hw, (headOf_hasDerivAt (H₀ := H₀) hg hR).deriv]
  exact mul_nonneg (sq_nonneg _) (headOf_deriv_nonneg hg' hR')

/-- **Bounds S1–S4**, with constants `C K` (for compact `K`), `c`, `Cψ`. -/
structure UniformBounds (C : Set (ℝ × ℝ) → ℝ) (c Cψ : ℝ) (ψ : ℝ × ℝ → ℝ) (ψE : ℝ) :
    Prop where
  /-- S1: local energy, also across the edge. -/
  energy : ∀ K, IsCompact K → K ⊆ closedHalfPlane →
    ∫⁻ q in K, ENNReal.ofReal (speedSq ψ q) ≤ ENNReal.ofReal (C K)
  /-- S2: speed bound away from the vortex layer and the edge. -/
  away : ∀ K, IsCompact K → K ⊆ halfPlane → Disjoint K (closure (wakeSet ψ ψE)) →
    edgePt ∉ K → ∀ q ∈ K, speedSq ψ q ≤ C K
  /-- S3: local mass of the vorticity `|L ψ| / r`. -/
  vorticity : ∀ K, IsCompact K → K ⊆ halfPlane →
    ∫⁻ q in K ∩ smoothSet ψ ψE, ENNReal.ofReal (|stokesL ψ q| / q.2) ≤ ENNReal.ofReal (C K)
  /-- S4: the flux through the disc stays bounded and bounded away from `0`. -/
  psiE : c ≤ ψE ∧ ψE ≤ Cψ

/-- A family of regularised flows for `0 < ε < ε₀` with bounds independent of `ε`. -/
def RegularizedFamily (gfam : ℝ → ℝ → ℝ) (ε₀ : ℝ) (C : Set (ℝ × ℝ) → ℝ) (c Cψ H₀ : ℝ)
    (ψfam : ℝ → ℝ × ℝ → ℝ) (ψEfam : ℝ → ℝ) (Rfam : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε ∈ Ioo 0 ε₀, RegularizedBetzFlow (gfam ε) H₀ (Rfam ε) (ψfam ε) (ψEfam ε) ∧
    UniformBounds C c Cψ (ψfam ε) (ψEfam ε)

/-- What the limit `ε → 0` is expected to be at first: continuous, unit speed
upstream, `L`-harmonic off the level set `{x ≥ 0, ψ = ψE}` (where the sheet
should sit), `ψ(E) = ψE`. -/
structure SheetLimit (ψ : ℝ × ℝ → ℝ) (ψE : ℝ) : Prop where
  cont : ContinuousOn ψ closedHalfPlane
  axis : ∀ x : ℝ, ψ (x, 0) = 0
  upstream : ∀ r, 0 < r → Tendsto (fun x => ψ (x, r)) atBot (𝓝 (r ^ 2 / 2))
  edge_value : ψ edgePt = ψE
  smooth : ContDiffOn ℝ 2 ψ {q | 0 < q.2 ∧ ¬(0 ≤ q.1 ∧ ψ q = ψE)}
  harmonic : ∀ q, 0 < q.2 → ¬(0 ≤ q.1 ∧ ψ q = ψE) → stokesL ψ q = 0

/-- Convergence of the family along a sequence `εₙ → 0⁺`. -/
def ConvergesAlong (ε₀ : ℝ) (ψfam : ℝ → ℝ × ℝ → ℝ) (ψEfam : ℝ → ℝ) (εn : ℕ → ℝ)
    (ψ : ℝ × ℝ → ℝ) (ψE : ℝ) : Prop :=
  Tendsto εn atTop (𝓝[>] 0) ∧ (∀ n, εn n ∈ Ioo 0 ε₀) ∧
    TendstoLocallyUniformlyOn (fun n => ψfam (εn n)) ψ atTop closedHalfPlane ∧
    Tendsto (fun n => ψEfam (εn n)) atTop (𝓝 ψE)

/-! ### The three open statements -/

/-- **L1a (open): existence for smooth loading, with uniform bounds.** -/
def OpenRegularizedExistence (gfam : ℝ → ℝ → ℝ) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ (C : Set (ℝ × ℝ) → ℝ) (c Cψ H₀ : ℝ) (ψfam : ℝ → ℝ × ℝ → ℝ)
    (ψEfam : ℝ → ℝ) (Rfam : ℝ → ℝ → ℝ), 0 < c ∧
    RegularizedFamily gfam ε₀ C c Cψ H₀ ψfam ψEfam Rfam

/-- **L1b-i (open): compactness, vorticity concentrates on `ψ = ψE`.** -/
def OpenSheetCompactness (gfam : ℝ → ℝ → ℝ) : Prop :=
  ∀ (ε₀ : ℝ) (C : Set (ℝ × ℝ) → ℝ) (c Cψ H₀ : ℝ) (ψfam : ℝ → ℝ × ℝ → ℝ)
    (ψEfam : ℝ → ℝ) (Rfam : ℝ → ℝ → ℝ), 0 < ε₀ → 0 < c →
    RegularizedFamily gfam ε₀ C c Cψ H₀ ψfam ψEfam Rfam →
    ∃ (εn : ℕ → ℝ) (ψ : ℝ × ℝ → ℝ) (ψE : ℝ),
      ConvergesAlong ε₀ ψfam ψEfam εn ψ ψE ∧ SheetLimit ψ ψE

/-- **L1b-ii (open): structure of the limit.**  A limit as in L1b-i of a family
as in L1a is the stream function of a flow satisfying `BetzCore`: the level set
is a `C²` sheet from the edge, the one-sided velocities exist and carry the
jump, and the far wake is a parallel jet.  The family is an input, so the
statement can use that the loads tend to the Betz loading. -/
def OpenSheetStructure (gfam : ℝ → ℝ → ℝ) : Prop :=
  ∀ (ε₀ : ℝ) (C : Set (ℝ × ℝ) → ℝ) (c Cψ H₀ : ℝ) (ψfam : ℝ → ℝ × ℝ → ℝ)
    (ψEfam : ℝ → ℝ) (Rfam : ℝ → ℝ → ℝ) (εn : ℕ → ℝ) (ψ : ℝ × ℝ → ℝ) (ψE : ℝ),
    0 < ε₀ → 0 < c → RegularizedFamily gfam ε₀ C c Cψ H₀ ψfam ψEfam Rfam →
    ConvergesAlong ε₀ ψfam ψEfam εn ψ ψE → SheetLimit ψ ψE →
    ∃ (F : Flow) (uw rw : ℝ), BetzCore F ψ ψE uw rw

/-! ### The reduction -/

/-- **L1a ∧ L1b-i ∧ L1b-ii ⊢ L1.** -/
theorem openExistence_of_regularized {gfam : ℝ → ℝ → ℝ}
    (h1a : OpenRegularizedExistence gfam) (h1bi : OpenSheetCompactness gfam)
    (h1bii : OpenSheetStructure gfam) : OpenExistence := by
  obtain ⟨ε₀, hε₀, C, c, Cψ, H₀, ψfam, ψEfam, Rfam, hc, hfam⟩ := h1a
  obtain ⟨εn, ψ, ψE, hconv, hlim⟩ := h1bi ε₀ C c Cψ H₀ ψfam ψEfam Rfam hε₀ hc hfam
  obtain ⟨F, uw, rw, hcore⟩ :=
    h1bii ε₀ C c Cψ H₀ ψfam ψEfam Rfam εn ψ ψE hε₀ hc hfam hconv hlim
  exact ⟨F, ψ, ψE, uw, rw, hcore⟩

/-- **Reduction theorem with L1 split.**  L1a, L1b-i, L1b-ii (for any family of
loads, e.g. `expLoad`), L2, L3, L4 give the conclusion of
`BADE_of_open_statements`. -/
theorem BADE_of_regularized {gfam : ℝ → ℝ → ℝ}
    (h1a : OpenRegularizedExistence gfam) (h1bi : OpenSheetCompactness gfam)
    (h1bii : OpenSheetStructure gfam) (h2 : OpenLipschitz) (h3 : OpenFroude)
    (h4 : OpenEdge) :
    ∃ (F : Flow) (ψe uw rw : ℝ),
      (IsBetzFlow F ∧ BoundedStrength F ∧ SchmidtSparenbergEdge F ∧
        BoundedAtEdge F ∧ FiniteWakeRadius F) ∧
      (∀ s, 0 < s → eucl (F.velPlus s) ^ 2 - eucl (F.velMinus s) ^ 2 = 8 / 9) ∧
      uw = 1 / 3 ∧ 2 * ψe = 2 / 3 ∧ rw = Real.sqrt 2 :=
  BADE_of_open_statements (openExistence_of_regularized h1a h1bi h1bii) h2 h3 h4

end

end BADE
