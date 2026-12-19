/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import PoincareCore.Part054
import PoincareCore.Part053
import PoincareCore.Part055
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TangentSpace
local notation:max "Qc" => TopologicalSpace
local notation:max "Qd" => ContMDiffOn
local notation:max "Qe" => ChartedSpace
local notation:max "Qf" => NormedAddCommGroup
local notation:max "Qg" => IsManifold
local notation:max "Qh" => OpenPartialHomeomorph
local notation:max "Qi" => NormedSpace
local notation:max "Qj" => MDifferentiableAt
local notation:max "Qk" => ContinuousOn
local notation:max "Ql" => ContMDiff
local notation:max "Qm" => ContDiffAt
local notation:max "Qn" => ContMDiffAt
local notation:max "Qo" => TangentBundle
local notation:max "Qp" => DifferentiableAt
local notation:max "Qq" => IsCompact
local notation:max "Qr" => ContMDiffWithinAt
local notation:max "Qs" => HasDerivAt
local notation:max "Qt" => ContinuousMap
local notation:max "Qu" => ContDiffOn
local notation:max "Qv" => IntervalIntegrable
local notation:max "Qw" => MeasurableSpace
local notation:max "Qx" => MultilinearMap
local notation:max "Qy" => ConnectedSpace
local notation:max "Qz" => LocallyCompactSpace
local notation:max "Ja" => IsContinuousRiemannianBundle
local notation:max "Jb" => OrthonormalBasis
local notation:max "Jc" => BorelSpace
local notation:max "Jd" => ContinuousWithinAt
local notation:max "Je" => LipschitzOnWith
local notation:max "Jf" => ContDiff
local notation:max "Jg" => HasDerivWithinAt
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set Filter Topology
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "End" => E →L[ℝ] E
local notation "Data" => ℝ × ((E × (E × End)) × ((E × End) × (E × End)))
def dQR (p : Data) : ℝ := p.1
def daS (p : Data) : E := p.2.1.1
def esg (p : Data) : E := p.2.1.2.1
def esh (p : Data) : End := p.2.1.2.2
def dBf (p : Data) : E := p.2.2.1.1
def d7y (p : Data) : End := p.2.2.1.2
def dBg (p : Data) : E := p.2.2.2.1
def d7z (p : Data) : End := p.2.2.2.2
private theorem oLu : Jf ℝ ∞ (dQR (n := n)) := by
  unfold dQR
  fun_prop
private theorem lje : Jf ℝ ∞ (daS (n := n)) := by
  unfold daS
  fun_prop
private theorem uYi : Jf ℝ ∞ (esg (n := n)) := by
  unfold esg
  fun_prop
private theorem oLv : Jf ℝ ∞ (esh (n := n)) := by
  unfold esh
  fun_prop
private theorem jzm : Jf ℝ ∞ (dBf (n := n)) := by
  unfold dBf
  fun_prop
private theorem ljf : Jf ℝ ∞ (d7y (n := n)) := by
  unfold d7y
  fun_prop
private theorem jzn : Jf ℝ ∞ (dBg (n := n)) := by
  unfold dBg
  fun_prop
private theorem ljg : Jf ℝ ∞ (d7z (n := n)) := by
  unfold d7z
  fun_prop
noncomputable def ctl
    (D : aO g) (c : Qh M E)
    (s : ℝ) (y : E) (Q : End) (z : E) : E :=
  y + s • Q z - (1 / 2 : ℝ) •
    axl D c y (s • Q z) (s • Q z)
noncomputable def ibT
    (c k : Qh M E) (y : E) : E := c (k.symm y)
noncomputable def ibS
    (D : aO g) (c k : Qh M E)
    (s : ℝ) (y : E) (Q : End) (z : E) : E :=
  ctl D c s (ibT c k y)
    ((fderiv ℝ (c ∘ k.symm) y).comp Q) z
noncomputable def dQQ
    (D : aO g) (c k : Qh M E)
    (s : ℝ) (y : E) (Q : End) (z : E) : E :=
  (c ∘ k.symm) (ctl D k s y Q z) -
    ibS D c k s y Q z
noncomputable def fMC (p : Data) (z : E) : E := dQR p • esh p z
noncomputable def ibV
    (D : aO g) (c : Qh M E)
    (p : Data) (z : E) : E :=
  esh p z - axl D c (daS p)
    (esg p) (fMC p z)
noncomputable def dQO
    (D : aO g) (c cL cR : Qh M E)
    (a b : ℝ) (p : Data) (z : E) : E :=
  ctl D c (dQR p) (daS p) (esh p) z +
    ((b - dQR p) / (b - a)) •
      dQQ D c cL a (dBf p) (d7y p) z +
    ((dQR p - a) / (b - a)) •
      dQQ D c cR b (dBg p) (d7z p) z
noncomputable def dQP
    (D : aO g) (c cL cR : Qh M E)
    (a b : ℝ) (p : Data) (z : E) : E :=
  esg p + ibV D c p z -
    (1 / 2 : ℝ) •
      ((fderiv ℝ (axl D c) (daS p) (esg p))
          (fMC p z) (fMC p z) +
        axl D c (daS p)
          (ibV D c p z) (fMC p z) +
        axl D c (daS p)
          (fMC p z) (ibV D c p z)) +
    (b - a)⁻¹ •
      (dQQ D c cR b (dBg p) (d7z p) z -
        dQQ D c cL a (dBf p) (d7y p) z)
noncomputable def clS
    (g : RiemannianMetric n M) (D : aO g)
    (c cL cR : Qh M E) (a b : ℝ)
    (p : Data) (z : E) : ℝ :=
  aIf g c (dQO D c cL cR a b p z)
    (dQP D c cL cR a b p z)
    (dQP D c cL cR a b p z)
def gwM
    (c cL cR : Qh M E)
    (p : Data) : Prop :=
  daS p ∈ c.target ∧
    dBf p ∈ (cL.target ∩ cL.symm ⁻¹' c.source) ∧
    dBg p ∈ (cR.target ∩ cR.symm ⁻¹' c.source)
def dnc
    (D : aO g) (c cL cR : Qh M E)
    (a b : ℝ) : Set (Data × E) :=
  {q | gwM c cL cR q.1 ∧
    ctl D cL a (dBf q.1) (d7y q.1) q.2 ∈
      (cL.target ∩ cL.symm ⁻¹' c.source) ∧
    ctl D cR b (dBg q.1) (d7z q.1) q.2 ∈
      (cR.target ∩ cR.symm ⁻¹' c.source) ∧
    dQO D c cL cR a b q.1 q.2 ∈ c.target}
def gwL
    (c cL cR : Qh M E) : Set Data :=
  {p | gwM c cL cR p}
theorem uYj
    {c cL cR : Qh M E} :
    IsOpen (gwL c cL cR) := by
  unfold gwL gwM
  have hx : IsOpen {p : Data | daS p ∈ c.target} :=
    c.open_target.preimage lje.continuous
  have hl : IsOpen {p : Data | dBf p ∈
      (cL.target ∩ cL.symm ⁻¹' c.source)} := by
    exact (cL.isOpen_inter_preimage_symm c.open_source).preimage
      jzm.continuous
  have hr : IsOpen {p : Data | dBg p ∈
      (cR.target ∩ cR.symm ⁻¹' c.source)} := by
    exact (cR.isOpen_inter_preimage_symm c.open_source).preimage
      jzn.continuous
  exact hx.inter (hl.inter hr)
private theorem ib7 [T2Space M]
    {P : Type*} [Qf P] [Qi ℝ P]
    (D : aO g) {c : Qh M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    {s : P → ℝ} {y : P → E} {Q : P → End} {z : P → E} {p : P}
    (hs : Qm ℝ ∞ s p) (hy : Qm ℝ ∞ y p)
    (hQ : Qm ℝ ∞ Q p) (hz : Qm ℝ ∞ z p)
    (hyt : y p ∈ c.target) :
    Qm ℝ ∞
      (fun r => ctl D c (s r) (y r) (Q r) (z r)) p := by
  have ahj := ((d5L D hc hi).contDiffAt
    (c.open_target.mem_nhds hyt)).comp p hy
  have hA := hs.smul (hQ.clm_apply hz)
  have aZA := (ahj.clm_apply hA).clm_apply hA
  exact (hy.add hA).sub (aZA.const_smul (1 / 2 : ℝ))
private theorem oLw
    {c k : Qh M E}
    (hk : Qd 𝓘(ℝ, E) (𝓡 n) ∞ k.symm k.target)
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source) :
    Qu ℝ ∞ (c ∘ k.symm)
      (k.target ∩ k.symm ⁻¹' c.source) :=
  li1 hk hc
private theorem jzo [T2Space M]
    {P : Type*} [Qf P] [Qi ℝ P]
    (D : aO g) {c k : Qh M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    (hk : Qd (𝓡 n) 𝓘(ℝ, E) ∞ k k.source)
    (hki : Qd 𝓘(ℝ, E) (𝓡 n) ∞ k.symm k.target)
    (s : ℝ) {y : P → E} {Q : P → End} {z : P → E} {p : P}
    (hy : Qm ℝ ∞ y p) (hQ : Qm ℝ ∞ Q p)
    (hz : Qm ℝ ∞ z p)
    (hyt : y p ∈ k.target ∩ k.symm ⁻¹' c.source)
    (uYk : ctl D k s (y p) (Q p) (z p) ∈
      k.target ∩ k.symm ⁻¹' c.source) :
    Qm ℝ ∞
      (fun r => dQQ D c k s (y r) (Q r) (z r)) p := by
  have hO := k.isOpen_inter_preimage_symm c.open_source
  have aC3 := (oLw hki hc).contDiffAt
    (hO.mem_nhds hyt)
  have ffK := ib7 D hk hki (s := fun _ => s)
    contDiffAt_const hy hQ hz hyt.1
  have clh := ((oLw hki hc).contDiffAt
    (hO.mem_nhds uYk)).comp p ffK
  have hY := aC3.comp p hy
  have uYl := ((aC3.fderiv_right (m := ∞) (by simp)).comp p hy).clm_comp hQ
  have b9X := ib7 D hc hi (s := fun _ => s)
    contDiffAt_const hY uYl hz
    (c.map_source hyt.2)
  exact clh.sub b9X
private def ffT
    (D : aO g) (c cL cR : Qh M E)
    (a b : ℝ) : Set (Data × E) :=
  {q | gwM c cL cR q.1 ∧
    ctl D cL a (dBf q.1) (d7y q.1) q.2 ∈
      (cL.target ∩ cL.symm ⁻¹' c.source) ∧
    ctl D cR b (dBg q.1) (d7z q.1) q.2 ∈
      (cR.target ∩ cR.symm ⁻¹' c.source)}
private theorem uYm [T2Space M]
    (D : aO g) {c cL cR : Qh M E}
    (hl : Qd (𝓡 n) 𝓘(ℝ, E) ∞ cL cL.source)
    (hli : Qd 𝓘(ℝ, E) (𝓡 n) ∞ cL.symm cL.target)
    (hr : Qd (𝓡 n) 𝓘(ℝ, E) ∞ cR cR.source)
    (hri : Qd 𝓘(ℝ, E) (𝓡 n) ∞ cR.symm cR.target)
    (a b : ℝ) : IsOpen (ffT D c cL cR a b) := by
  let O0 : Set (Data × E) := {q | gwM c cL cR q.1}
  let rL : Data × E → E :=
    fun q => ctl D cL a (dBf q.1) (d7y q.1) q.2
  let rR : Data × E → E :=
    fun q => ctl D cR b (dBg q.1) (d7z q.1) q.2
  have hO0 : IsOpen O0 := uYj.preimage continuous_fst
  have hL : Qu ℝ ∞ rL O0 := by
    intro q hq
    exact (ib7 D hl hli (s := fun _ => a) contDiffAt_const
      ((jzm.comp contDiff_fst).contDiffAt)
      ((ljf.comp contDiff_fst).contDiffAt)
      contDiffAt_snd hq.2.1.1).contDiffWithinAt
  have hR : Qu ℝ ∞ rR O0 := by
    intro q hq
    exact (ib7 D hr hri (s := fun _ => b) contDiffAt_const
      ((jzn.comp contDiff_fst).contDiffAt)
      ((ljg.comp contDiff_fst).contDiffAt)
      contDiffAt_snd hq.2.2.1).contDiffWithinAt
  have hOL := hL.continuousOn.isOpen_inter_preimage hO0
    (cL.isOpen_inter_preimage_symm c.open_source)
  have hO := (hR.continuousOn.mono inter_subset_left).isOpen_inter_preimage hOL
    (cR.isOpen_inter_preimage_symm c.open_source)
  have hset : ffT D c cL cR a b =
      O0 ∩ rL ⁻¹' (cL.target ∩ cL.symm ⁻¹' c.source) ∩
        rR ⁻¹' (cR.target ∩ cR.symm ⁻¹' c.source) := by
    ext q
    simp only [ffT, O0, rL, rR, mem_setOf_eq, mem_inter_iff,
      mem_preimage, and_assoc]
  rw [hset]
  exact hO
private theorem oLx [T2Space M]
    (D : aO g) {c cL cR : Qh M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    (hl : Qd (𝓡 n) 𝓘(ℝ, E) ∞ cL cL.source)
    (hli : Qd 𝓘(ℝ, E) (𝓡 n) ∞ cL.symm cL.target)
    (hr : Qd (𝓡 n) 𝓘(ℝ, E) ∞ cR cR.source)
    (hri : Qd 𝓘(ℝ, E) (𝓡 n) ∞ cR.symm cR.target)
    (a b : ℝ) {q : Data × E} (hq : q ∈ ffT D c cL cR a b) :
    Qm ℝ ∞ (fun r : Data × E => dQO D c cL cR a b r.1 r.2) q := by
  have ht : Qm ℝ ∞ (fun r : Data × E => dQR r.1) q :=
    (oLu.comp contDiff_fst).contDiffAt
  have hX : Qm ℝ ∞ (fun r : Data × E => daS r.1) q :=
    (lje.comp contDiff_fst).contDiffAt
  have hP : Qm ℝ ∞ (fun r : Data × E => esh r.1) q :=
    (oLv.comp contDiff_fst).contDiffAt
  have hYL : Qm ℝ ∞ (fun r : Data × E => dBf r.1) q :=
    (jzm.comp contDiff_fst).contDiffAt
  have hQL : Qm ℝ ∞ (fun r : Data × E => d7y r.1) q :=
    (ljf.comp contDiff_fst).contDiffAt
  have hYR : Qm ℝ ∞ (fun r : Data × E => dBg r.1) q :=
    (jzn.comp contDiff_fst).contDiffAt
  have hQR : Qm ℝ ∞ (fun r : Data × E => d7z r.1) q :=
    (ljg.comp contDiff_fst).contDiffAt
  have ffK := ib7 D hc hi ht hX hP contDiffAt_snd hq.1.1
  have clh := jzo D hc hi hl hli a hYL hQL
    contDiffAt_snd hq.1.2.1 hq.2.1
  have b9X := jzo D hc hi hr hri b hYR hQR
    contDiffAt_snd hq.1.2.2 hq.2.2
  have hla : Qm ℝ ∞ (fun r : Data × E => (b - dQR r.1) / (b - a)) q :=
    (contDiffAt_const.sub ht).div_const (b - a)
  have hra : Qm ℝ ∞ (fun r : Data × E => (dQR r.1 - a) / (b - a)) q :=
    (ht.sub contDiffAt_const).div_const (b - a)
  exact (ffK.add (hla.smul clh)).add (hra.smul b9X)
theorem oLy [T2Space M]
    (D : aO g) {c cL cR : Qh M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    (hl : Qd (𝓡 n) 𝓘(ℝ, E) ∞ cL cL.source)
    (hli : Qd 𝓘(ℝ, E) (𝓡 n) ∞ cL.symm cL.target)
    (hr : Qd (𝓡 n) 𝓘(ℝ, E) ∞ cR cR.source)
    (hri : Qd 𝓘(ℝ, E) (𝓡 n) ∞ cR.symm cR.target)
    (a b : ℝ) : IsOpen (dnc D c cL cR a b) := by
  have hF : Qu ℝ ∞
      (fun q : Data × E => dQO D c cL cR a b q.1 q.2)
      (ffT D c cL cR a b) := by
    intro q hq
    exact (oLx D hc hi hl hli hr hri a b hq).contDiffWithinAt
  have hO := hF.continuousOn.isOpen_inter_preimage
    (uYm D hl hli hr hri a b) c.open_target
  have hset : dnc D c cL cR a b =
      ffT D c cL cR a b ∩
        (fun q : Data × E => dQO D c cL cR a b q.1 q.2) ⁻¹'
          c.target := by
    ext q
    simp only [dnc, ffT, mem_setOf_eq, mem_inter_iff,
      mem_preimage, and_assoc]
  rw [hset]
  exact hO
theorem uYn [T2Space M]
    (D : aO g) {c cL cR : Qh M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    (hl : Qd (𝓡 n) 𝓘(ℝ, E) ∞ cL cL.source)
    (hli : Qd 𝓘(ℝ, E) (𝓡 n) ∞ cL.symm cL.target)
    (hr : Qd (𝓡 n) 𝓘(ℝ, E) ∞ cR cR.source)
    (hri : Qd 𝓘(ℝ, E) (𝓡 n) ∞ cR.symm cR.target)
    (a b : ℝ) :
    Qu ℝ ∞ (fun q : Data × E => dQO D c cL cR a b q.1 q.2)
      (dnc D c cL cR a b) := by
  intro q hq
  exact (oLx D hc hi hl hli hr hri a b
    ⟨hq.1, hq.2.1, hq.2.2.1⟩).contDiffWithinAt
set_option synthInstance.maxHeartbeats 400000 in
private theorem uYo [T2Space M]
    (D : aO g) {c cL cR : Qh M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    (hl : Qd (𝓡 n) 𝓘(ℝ, E) ∞ cL cL.source)
    (hli : Qd 𝓘(ℝ, E) (𝓡 n) ∞ cL.symm cL.target)
    (hr : Qd (𝓡 n) 𝓘(ℝ, E) ∞ cR cR.source)
    (hri : Qd 𝓘(ℝ, E) (𝓡 n) ∞ cR.symm cR.target)
    (a b : ℝ) {q : Data × E} (hq : q ∈ ffT D c cL cR a b) :
    Qm ℝ ∞ (fun r : Data × E => dQP D c cL cR a b r.1 r.2) q := by
  have ht : Qm ℝ ∞ (fun r : Data × E => dQR r.1) q :=
    (oLu.comp contDiff_fst).contDiffAt
  have hX : Qm ℝ ∞ (fun r : Data × E => daS r.1) q :=
    (lje.comp contDiff_fst).contDiffAt
  have hT : Qm ℝ ∞ (fun r : Data × E => esg r.1) q :=
    (uYi.comp contDiff_fst).contDiffAt
  have hP : Qm ℝ ∞ (fun r : Data × E => esh r.1) q :=
    (oLv.comp contDiff_fst).contDiffAt
  have hYL : Qm ℝ ∞ (fun r : Data × E => dBf r.1) q :=
    (jzm.comp contDiff_fst).contDiffAt
  have hQL : Qm ℝ ∞ (fun r : Data × E => d7y r.1) q :=
    (ljf.comp contDiff_fst).contDiffAt
  have hYR : Qm ℝ ∞ (fun r : Data × E => dBg r.1) q :=
    (jzn.comp contDiff_fst).contDiffAt
  have hQR : Qm ℝ ∞ (fun r : Data × E => d7z r.1) q :=
    (ljg.comp contDiff_fst).contDiffAt
  have gwN := (d5L D hc hi).contDiffAt
    (c.open_target.mem_nhds hq.1.1)
  have ahj := gwN.comp q hX
  have uYp := (gwN.fderiv_right (m := ∞) (by simp)).comp q hX
  have hPz : Qm ℝ ∞ (fun r : Data × E => esh r.1 r.2) q :=
    hP.clm_apply contDiffAt_snd
  have hA := ht.smul hPz
  have hJ := hPz.sub ((ahj.clm_apply hT).clm_apply hA)
  have hG1 := ((uYp.clm_apply hT).clm_apply hA).clm_apply hA
  have hG2 := (ahj.clm_apply hJ).clm_apply hA
  have hG3 := (ahj.clm_apply hA).clm_apply hJ
  have clh := jzo D hc hi hl hli a hYL hQL
    contDiffAt_snd hq.1.2.1 hq.2.1
  have b9X := jzo D hc hi hr hri b hYR hQR
    contDiffAt_snd hq.1.2.2 hq.2.2
  exact ((hT.add hJ).sub (((hG1.add hG2).add hG3).const_smul (1 / 2 : ℝ))).add
    ((b9X.sub clh).const_smul (b - a)⁻¹)
theorem uYr [T2Space M]
    (D : aO g) {c cL cR : Qh M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    (hl : Qd (𝓡 n) 𝓘(ℝ, E) ∞ cL cL.source)
    (hli : Qd 𝓘(ℝ, E) (𝓡 n) ∞ cL.symm cL.target)
    (hr : Qd (𝓡 n) 𝓘(ℝ, E) ∞ cR cR.source)
    (hri : Qd 𝓘(ℝ, E) (𝓡 n) ∞ cR.symm cR.target)
    (a b : ℝ) :
    Qu ℝ ∞ (fun q : Data × E => dQP D c cL cR a b q.1 q.2)
      (dnc D c cL cR a b) := by
  intro q hq
  exact (uYo D hc hi hl hli hr hri a b
    ⟨hq.1, hq.2.1, hq.2.2.1⟩).contDiffWithinAt
theorem ljc [T2Space M]
    (D : aO g) {c cL cR : Qh M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    (hl : Qd (𝓡 n) 𝓘(ℝ, E) ∞ cL cL.source)
    (hli : Qd 𝓘(ℝ, E) (𝓡 n) ∞ cL.symm cL.target)
    (hr : Qd (𝓡 n) 𝓘(ℝ, E) ∞ cR cR.source)
    (hri : Qd 𝓘(ℝ, E) (𝓡 n) ∞ cR.symm cR.target)
    (a b : ℝ) :
    Qu ℝ ∞ (fun q : Data × E => clS g D c cL cR a b q.1 q.2)
      (dnc D c cL cR a b) := by
  have hF := uYn D hc hi hl hli hr hri a b
  have hW := uYr D hc hi hl hli hr hri a b
  have hG := (fMA g hc hi).comp hF (fun _ h => h.2.2.2)
  exact (hG.clm_apply hW).clm_apply hW
@[simp] theorem oLz
    (D : aO g) (c : Qh M E)
    (s : ℝ) (y : E) (Q : End) :
    ctl D c s y Q 0 = y := by
  simp [ctl]
@[simp] theorem ae1L
    (D : aO g) (c k : Qh M E)
    (s : ℝ) (y : E) (Q : End) :
    dQQ D c k s y Q 0 = 0 := by
  simp [dQQ, ibS, ibT]
@[simp] theorem uYs
    (D : aO g) (c cL cR : Qh M E)
    (a b : ℝ) (p : Data) :
    dQO D c cL cR a b p 0 = daS p := by
  simp [dQO]
@[simp] theorem ae1M
    (D : aO g) (c cL cR : Qh M E)
    (a b : ℝ) (p : Data) :
    dQP D c cL cR a b p 0 = esg p := by
  simp [dQP, ibV, fMC]
@[simp] theorem ae1N
    (D : aO g) (c cL cR : Qh M E)
    (a b : ℝ) (p : Data) :
    clS g D c cL cR a b p 0 =
      aIf g c (daS p) (esg p) (esg p) := by
  simp [clS]
theorem ljh
    (D : aO g) (c cL cR : Qh M E)
    (a b : ℝ) {p : Data} (hp : gwM c cL cR p) :
    (p, (0 : E)) ∈ dnc D c cL cR a b := by
  refine ⟨hp, ?_, ?_, ?_⟩
  · simpa only [oLz] using hp.2.1
  · simpa only [oLz] using hp.2.2
  · simpa only [uYs] using hp.1
def fMM (a b L R : ℝ) (H HL HR : Set E) : Set Data :=
  Icc a b ×ˢ
    ((H ×ˢ (Metric.closedBall (0 : E) (L * R) ×ˢ Metric.closedBall (0 : End) L)) ×ˢ
      ((HL ×ˢ Metric.closedBall (0 : End) L) ×ˢ
        (HR ×ˢ Metric.closedBall (0 : End) L)))
theorem uYt (a b L R : ℝ)
    {H HL HR : Set E} (hH : Qq H) (hHL : Qq HL) (hHR : Qq HR) :
    Qq (fMM a b L R H HL HR) :=
  isCompact_Icc.prod ((hH.prod ((isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _))).prod
      ((hHL.prod (isCompact_closedBall _ _)).prod
        (hHR.prod (isCompact_closedBall _ _))))
theorem uYu
    {c cL cR : Qh M E} (a b L R : ℝ)
    {H HL HR : Set E} (hH : H ⊆ c.target)
    (hHL : HL ⊆ cL.target ∩ cL.symm ⁻¹' c.source)
    (hHR : HR ⊆ cR.target ∩ cR.symm ⁻¹' c.source) :
    fMM a b L R H HL HR ⊆ gwL c cL cR := by
  intro p hp
  exact ⟨hH hp.2.1.1, hHL hp.2.2.1.1, hHR hp.2.2.2.1⟩
theorem uXR [T2Space M]
    (D : aO g) {c cL cR : Qh M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    (hl : Qd (𝓡 n) 𝓘(ℝ, E) ∞ cL cL.source)
    (hli : Qd 𝓘(ℝ, E) (𝓡 n) ∞ cL.symm cL.target)
    (hr : Qd (𝓡 n) 𝓘(ℝ, E) ∞ cR cR.source)
    (hri : Qd 𝓘(ℝ, E) (𝓡 n) ∞ cR.symm cR.target)
    (a b L R : ℝ) (_hab : a < b) (_hL : 1 ≤ L) (_hR : 0 ≤ R)
    {H HL HR : Set E} (hH : Qq H) (hHL : Qq HL) (hHR : Qq HR)
    (hHt : H ⊆ c.target)
    (uYv : HL ⊆ cL.target ∩ cL.symm ⁻¹' c.source)
    (uYw : HR ⊆ cR.target ∩ cR.symm ⁻¹' c.source) :
    ∃ ρ B : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ B ∧
      fMM a b L R H HL HR ×ˢ Metric.closedBall (0 : E) ρ ⊆
        dnc D c cL cR a b ∧
      ∀ p ∈ fMM a b L R H HL HR,
        ‖fderiv ℝ (clS g D c cL cR a b p) 0‖ ≤ B ∧
        ‖fderiv ℝ (fderiv ℝ (clS g D c cL cR a b p)) 0‖ ≤ B ∧
        (∀ v w,
          fderiv ℝ (fderiv ℝ (clS g D c cL cR a b p)) 0 v w =
          fderiv ℝ (fderiv ℝ (clS g D c cL cR a b p)) 0 w v) ∧
        ∀ z, ‖z‖ ≤ ρ →
          |clS g D c cL cR a b p z -
              clS g D c cL cR a b p 0 -
              fderiv ℝ (clS g D c cL cR a b p) 0 z -
              fderiv ℝ (fderiv ℝ (clS g D c cL cR a b p)) 0 z z / 2| ≤
            B * ‖z‖ ^ 3 := by
  exact uYx
    (fMM a b L R H HL HR)
    (uYt a b L R hH hHL hHR)
    (dnc D c cL cR a b)
    (oLy D hc hi hl hli hr hri a b)
    (fun q : Data × E => clS g D c cL cR a b q.1 q.2)
    ((ljc D hc hi hl hli hr hri a b).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 3))
    (fun p hp => ljh D c cL cR a b
      (uYu a b L R hHt uYv uYw hp))
private theorem oLA
    {P V Y : Type*} [Qf P] [Qi ℝ P]
    [Qf V] [Qi ℝ V]
    [Qf Y] [Qi ℝ Y]
    {O : Set (P × V)} (hO : IsOpen O) {f : P × V → Y}
    (hf : Qu ℝ ∞ f O) :
    Qu ℝ ∞ (fun q : P × V => fderiv ℝ (fun z => f (q.1, z)) q.2) O := by
  intro q hq
  have hpull : Qm ℝ ∞
      (fun r : (P × V) × V => f (r.1.1, r.2)) (q, q.2) := by
    exact (hf.contDiffAt (hO.mem_nhds hq)).comp (q, q.2)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (hpull.fderiv (m := ∞) contDiffAt_snd (by simp)).contDiffWithinAt
theorem uYf [T2Space M]
    (D : aO g) {c cL cR : Qh M E}
    (hc : Qd (𝓡 n) 𝓘(ℝ, E) ∞ c c.source)
    (hi : Qd 𝓘(ℝ, E) (𝓡 n) ∞ c.symm c.target)
    (hl : Qd (𝓡 n) 𝓘(ℝ, E) ∞ cL cL.source)
    (hli : Qd 𝓘(ℝ, E) (𝓡 n) ∞ cL.symm cL.target)
    (hr : Qd (𝓡 n) 𝓘(ℝ, E) ∞ cR cR.source)
    (hri : Qd 𝓘(ℝ, E) (𝓡 n) ∞ cR.symm cR.target)
    (a b : ℝ) :
    Qk
      (fun p : Data => fderiv ℝ (clS g D c cL cR a b p) 0)
      (gwL c cL cR) ∧
    Qk
      (fun p : Data => fderiv ℝ (fderiv ℝ (clS g D c cL cR a b p)) 0)
      (gwL c cL cR) := by
  let O := dnc D c cL cR a b
  let e : Data × E → ℝ := fun q => clS g D c cL cR a b q.1 q.2
  have hO : IsOpen O := oLy D hc hi hl hli hr hri a b
  have he : Qu ℝ ∞ e O := ljc D hc hi hl hli hr hri a b
  have h1 := oLA hO he
  have h2 := oLA hO h1
  constructor
  · intro p hp
    have hzero : (p, (0 : E)) ∈ O := ljh D c cL cR a b hp
    have hs : Qm ℝ ∞ (fun r : Data => (r, (0 : E))) p :=
      contDiffAt_id.prodMk contDiffAt_const
    exact (((h1.contDiffAt (hO.mem_nhds hzero)).comp p hs).continuousAt).continuousWithinAt
  · intro p hp
    have hzero : (p, (0 : E)) ∈ O := ljh D c cL cR a b hp
    have hs : Qm ℝ ∞ (fun r : Data => (r, (0 : E))) p :=
      contDiffAt_id.prodMk contDiffAt_const
    exact (((h2.contDiffAt (hO.mem_nhds hzero)).comp p hs).continuousAt).continuousWithinAt
theorem oLq [T2Space M]
    (c cL cR : Qh M E) {C CL CR : Set M}
    (hC : Qq C) (hCL : Qq CL) (hCR : Qq CR)
    (hCs : C ⊆ c.source) (lji : CL ⊆ cL.source) (ljj : CR ⊆ cR.source) :
    Qq (c '' C) ∧
      Qq (cL '' (C ∩ CL)) ∧ Qq (cR '' (C ∩ CR)) ∧
      c '' C ⊆ c.target ∧
      cL '' (C ∩ CL) ⊆ cL.target ∩ cL.symm ⁻¹' c.source ∧
      cR '' (C ∩ CR) ⊆ cR.target ∩ cR.symm ⁻¹' c.source := by
  have hL : C ∩ CL ⊆ cL.source := fun _ h => lji h.2
  have hR : C ∩ CR ⊆ cR.source := fun _ h => ljj h.2
  refine ⟨hC.image_of_continuousOn (c.continuousOn.mono hCs),
    (hC.inter_right hCL.isClosed).image_of_continuousOn (cL.continuousOn.mono hL),
    (hC.inter_right hCR.isClosed).image_of_continuousOn (cR.continuousOn.mono hR),
    ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact c.map_source (hCs hx)
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨cL.map_source (lji hx.2), ?_⟩
    change cL.symm (cL x) ∈ c.source
    rw [cL.left_inv (lji hx.2)]
    exact hCs hx.1
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨cR.map_source (ljj hx.2), ?_⟩
    change cR.symm (cR x) ∈ c.source
    rw [cR.left_inv (ljj hx.2)]
    exact hCs hx.1
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
open Set Topology Filter
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {J : Set ℝ}
set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
theorem jyS (F : bY n M J)
    {U : Set M} {X Y Z : (y : M) → Qb (𝓡 n) y} {t : ℝ} {x : M}
    (hU : IsOpen U)
    (hX : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U)
    (hZ : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Z) U)
    (ht : t ∈ interior J) (hx : x ∈ U) :
    Qs (fun s ↦ (F.metric t).inner x ((F.connection s).connection Y x (X x)) (Z x))
      (-(F.connection t).j7 (F.connection t).v9
          x ![X x, Y x, Z x] -
        (F.connection t).j7 (F.connection t).v9
          x ![Y x, X x, Z x] +
        (F.connection t).j7 (F.connection t).v9
          x ![Z x, X x, Y x]) t := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric t).toRiemannianMetric⟩
  let E := Qb (𝓡 n) x
  let : FiniteDimensional ℝ E := VectorBundle.finiteDimensional ℝ
    (Qa ℝ (Fin n)) (Qb (𝓡 n) : M → Type _) x
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : Qf (E →L[ℝ] ℝ) := inferInstance
  let : Qi ℝ (E →L[ℝ] ℝ) := inferInstance
  let : Qf (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let : Qi ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let D := F.connection t
  let A : ℝ → E := fun s ↦ (F.connection s).connection Y x (X x) - D.connection Y x (X x)
  let H : ℝ → r6 n M 2 :=
    fun s y v ↦ (F.metric s).inner y (v 0) (v 1) - (F.metric t).inner y (v 0) (v 1)
  let K (P Q R : (y : M) → Qb (𝓡 n) y) :=
    aHm D D.v9 ![P, Q, R] x
  have hAt : A t = 0 := sub_self _
  have hg (y : M) (a b : Qb (𝓡 n) y) :
      Qs (fun s ↦ (F.metric s).inner y a b) (-2 * D.e4 y a b) t :=
    (F.equation t (interior_subset ht) y a b).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  have d7 {V : Set M} {P Q : (y : M) → Qb (𝓡 n) y}
      (hP : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% P) V)
      (hQ : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Q) V) :
      Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M ↦ (F.metric p.1).inner p.2 (P p.2) (Q p.2)) (J ×ˢ V) := by
    have hP' : Qd (𝓘(ℝ, ℝ).prod (𝓡 n))
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (fun p : ℝ × M ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p.2 (P p.2))
        (J ×ˢ V) := hP.comp contMDiffOn_snd (fun _ hp ↦ hp.2)
    have hQ' : Qd (𝓘(ℝ, ℝ).prod (𝓡 n))
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (fun p : ℝ × M ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p.2 (Q p.2))
        (J ×ˢ V) := hQ.comp contMDiffOn_snd (fun _ hp ↦ hp.2)
    intro p hp
    have hm := (F.smooth p ⟨hp.1, mem_univ p.2⟩).mono
      (show J ×ˢ V ⊆ J ×ˢ univ from fun q hq ↦ ⟨hq.1, mem_univ q.2⟩)
    have he : Qr (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
        (fun q ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q.2
          ((F.metric q.1).inner q.2 (P q.2) (Q q.2))) (J ×ˢ V) p :=
      hm.clm_bundle_apply₂ (hP' p hp) (hQ' p hp)
    simp only [Bundle.contMDiffWithinAt_totalSpace] at he
    exact he.2
  have hC {V : Set M} (hV : IsOpen V)
      {P Q R : (y : M) → Qb (𝓡 n) y}
      (hP : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% P) V)
      (hQ : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Q) V)
      (hR : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% R) V)
      (hxV : x ∈ V) :
      Qs (fun s ↦ aHm D (H s) ![P, Q, R] x)
        (-2 * K P Q R) t := by
    have hQd := (hQ.contMDiffAt (hV.mem_nhds hxV)).mdifferentiableAt (by simp)
    have hRd := (hR.contMDiffAt (hV.mem_nhds hxV)).mdifferentiableAt (by simp)
    have cAn (g : RiemannianMetric n M) : Qj (𝓡 n) 𝓘(ℝ, ℝ)
        (fun y ↦ g.inner y (Q y) (R y)) x := by
      let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
        ⟨g.toRiemannianMetric⟩
      exact hQd.inner_bundle hRd
    have m5 := ((iby D hV hQ hR).contMDiffAt
      (hV.mem_nhds hxV)).mdifferentiableAt (by simp)
    have oD := c64 hV (d7 hQ hR) ht hxV
      (fun y _ ↦ hg y (Q y) (R y)) (P x)
    have hv : mvfderiv (𝓡 n) (fun y ↦ -2 * D.e4 y (Q y) (R y)) x (P x) =
        -2 * mvfderiv (𝓡 n) (fun y ↦ D.e4 y (Q y) (R y)) x (P x) := by
      erw [mvfderiv_fun_mul mdifferentiableAt_const m5]
      simp only [mvfderiv_const, add_apply, smul_apply, zero_apply, mul_zero, add_zero, smul_eq_mul]
    have hd0 := (oD.congr_deriv hv).sub_const
      (mvfderiv (𝓡 n) (fun y ↦ (F.metric t).inner y (Q y) (R y)) x (P x))
    have hd1 := (hg x (D.connection Q x (P x)) (R x)).sub_const
      ((F.metric t).inner x (D.connection Q x (P x)) (R x))
    have hd2 := (hg x (Q x) (D.connection R x (P x))).sub_const
      ((F.metric t).inner x (Q x) (D.connection R x (P x)))
    have heq (s : ℝ) : aHm D (H s) ![P, Q, R] x =
        (mvfderiv (𝓡 n) (fun y ↦ (F.metric s).inner y (Q y) (R y)) x (P x) -
          mvfderiv (𝓡 n) (fun y ↦ (F.metric t).inner y (Q y) (R y)) x (P x)) -
        (((F.metric s).inner x (D.connection Q x (P x)) (R x) -
            (F.metric t).inner x (D.connection Q x (P x)) (R x)) +
          ((F.metric s).inner x (Q x) (D.connection R x (P x)) -
            (F.metric t).inner x (Q x) (D.connection R x (P x)))) := by
      simp only [aHm, Fin.sum_univ_succ]
      change mvfderiv (𝓡 n) (fun y ↦ (F.metric s).inner y (Q y) (R y) -
          (F.metric t).inner y (Q y) (R y)) x (P x) -
        (((F.metric s).inner x (D.connection Q x (P x)) (R x) -
            (F.metric t).inner x (D.connection Q x (P x)) (R x)) +
          (((F.metric s).inner x (Q x) (D.connection R x (P x)) -
            (F.metric t).inner x (Q x) (D.connection R x (P x))) + 0)) = _
      erw [mvfderiv_sub (cAn (F.metric s)) (cAn (F.metric t))]
      simp only [sub_apply, add_zero]
    apply ((hd0.sub (hd1.add hd2)).congr_of_eventuallyEq
      (Eventually.of_forall heq)).congr_deriv
    simp only [K, aHm, Fin.sum_univ_succ]
    change -2 * mvfderiv (𝓡 n) (fun y ↦ D.e4 y (Q y) (R y)) x (P x) -
        (-2 * D.e4 x (D.connection Q x (P x)) (R x) +
          -2 * D.e4 x (Q x) (D.connection R x (P x))) =
      -2 * (mvfderiv (𝓡 n) (fun y ↦ D.e4 y (Q y) (R y)) x (P x) -
        (D.e4 x (D.connection Q x (P x)) (R x) +
          (D.e4 x (Q x) (D.connection R x (P x)) + 0)))
    ring
  have ckz {V : Set M} (hV : IsOpen V)
      (hXV : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) V)
      (hYV : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) V)
      {W : (y : M) → Qb (𝓡 n) y}
      (hW : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) V)
      (hxV : x ∈ V) :
      Qs (fun s ↦ (F.metric s).inner x (A s) (W x))
        (-K X Y W - K Y X W + K W X Y) t := by
    have hXd := (hXV.contMDiffAt (hV.mem_nhds hxV)).mdifferentiableAt (by simp)
    have hYd := (hYV.contMDiffAt (hV.mem_nhds hxV)).mdifferentiableAt (by simp)
    have hWd := (hW.contMDiffAt (hV.mem_nhds hxV)).mdifferentiableAt (by simp)
    have hd := ((hC hV hXV hYV hW hxV).add (hC hV hYV hXV hW hxV)).sub
      (hC hV hW hXV hYV hxV)
    have hd' : Qs (fun s ↦ 2 * (F.metric s).inner x (A s) (W x))
        ((-2 * K X Y W + -2 * K Y X W) - -2 * K W X Y) t :=
      hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
        lhM D (F.connection s) hXd hYd hWd)
    have heq : (fun s ↦ (2 * (F.metric s).inner x (A s) (W x)) / 2) =
        (fun s ↦ (F.metric s).inner x (A s) (W x)) := by
      funext s
      ring
    have oJI := hd'.div_const 2
    rw [heq] at oJI
    apply oJI.congr_deriv
    ring
  have b4T {V W : Type} [Qf V] [Qi ℝ V]
      [FiniteDimensional ℝ V] [Qf W] [Qi ℝ W]
      {L : ℝ → V →L[ℝ] W}
      (hL : ∀ v, Qp ℝ (fun s ↦ L s v) t) :
      Qp ℝ L t := by
    let d := Module.finrank ℝ V
    have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
    let e1 := ContinuousLinearEquiv.ofFinrankEq hd
    let e2 := (e1.arrowCongr (1 : W ≃L[ℝ] W)).trans (ContinuousLinearEquiv.piRing (Fin d))
    have hc : Qp ℝ (fun s ↦ e2 (L s)) t :=
      differentiableAt_pi.mpr fun _ ↦ hL _
    have he := e2.symm.toContinuousLinearMap.differentiableAt.comp t hc
    have heq : (fun s ↦ e2.symm (e2 (L s))) = L := by
      funext s
      exact e2.symm_apply_apply (L s)
    have he' : Qp ℝ (fun s ↦ e2.symm (e2 (L s))) t := by
      simpa only [Function.comp_apply, ContinuousLinearEquiv.coe_coe] using! he
    rwa [heq] at he'
  let G : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun s ↦ (F.metric s).inner x
  let lhN : ℝ → E →L[ℝ] ℝ := fun s ↦ G s (A s)
  have hGd : Qp ℝ G t := by
    apply b4T (V := E) (W := E →L[ℝ] ℝ) (L := G)
    intro a
    apply b4T (V := E) (W := ℝ) (L := fun s ↦ G s a)
    intro b
    exact (hg x a b).differentiableAt
  have hPd : Qp ℝ lhN t := by
    apply b4T (V := E) (W := ℝ) (L := lhN)
    intro w
    let e := trivializationAt (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
    let V := U ∩ e.baseSet
    have hV : IsOpen V := hU.inter e.open_baseSet
    have hxV : x ∈ V := ⟨hx, FiberBundle.mem_baseSet_trivializationAt' x⟩
    let W : (y : M) → Qb (𝓡 n) y :=
      FiberBundle.extend (EuclideanSpace ℝ (Fin n)) (show TangentSpace (𝓡 n) x from w)
    have hW : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n)))
        ∞ (T% W) V := (avC (n := n) (M := M) (x := x) w).mono
          inter_subset_right
    have he := ckz hV (hX.mono inter_subset_left) (hY.mono inter_subset_left) hW hxV
    simpa only [W, FiberBundle.extend_apply_self] using! he.differentiableAt
  let Q := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  let B : ℝ → E →L[ℝ] E := fun s ↦ Q.toContinuousLinearMap.comp (G s)
  have hBd : Qp ℝ B t :=
    (differentiableAt_const Q.toContinuousLinearMap).clm_comp hGd
  have hInv (s : ℝ) : (B s).IsInvertible := by
    have hz (a : E) (ha : B s a = 0) : a = 0 := by
      have hg0 : G s a = 0 := Q.injective (by simpa [B] using ha)
      have hi : (F.metric s).inner x a a = 0 := by
        simpa [G] using congrArg (fun L : E →L[ℝ] ℝ ↦ L a) hg0
      by_contra hne
      exact (ne_of_gt ((F.metric s).pos x a hne)) hi
    have hinj : Function.Injective (B s) := by
      intro a b h
      apply sub_eq_zero.mp
      apply hz
      rw [map_sub, h, sub_self]
    have hsurj : Function.Surjective (B s) := LinearMap.injective_iff_surjective.mp hinj
    exact ⟨(LinearEquiv.ofBijective (B s).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
      by ext a; rfl⟩
  have hBi : Qp ℝ (fun s ↦ (B s).inverse) t :=
    (((hInv t).contDiffAt_map_inverse (n := 1)).differentiableAt (by norm_num)).comp t hBd
  have hrec : Qp ℝ (fun s ↦ (B s).inverse (Q (lhN s))) t :=
    hBi.clm_apply (Q.toContinuousLinearMap.differentiableAt.comp t hPd)
  have hAd : Qp ℝ A t := by
    apply hrec.congr_of_eventuallyEq
    exact Eventually.of_forall fun s ↦ ((hInv s).inverse_apply_self (A s)).symm
  have uTw : Qs (fun s ↦ (F.metric s).inner x (A s) (Z x))
      (G t (deriv A t) (Z x)) t := by
    have aBC : Qs G (deriv G t) t := hGd.hasDerivAt
    simpa only [hAt, map_zero, zero_apply, zero_add, add_zero] using!
      (aBC.clm_apply (F := E) (G := E →L[ℝ] ℝ) hAd.hasDerivAt).clm_apply
        (F := E) (G := ℝ) (hasDerivAt_const t (Z x : E))
  have ibz : G t (deriv A t) (Z x) = -K X Y Z - K Y X Z + K Z X Y :=
    uTw.unique (ckz hU hX hY hZ hx)
  have uTx : Qs (fun s ↦ (F.connection s).connection Y x (X x))
      (deriv A t) t := by
    have heq : (fun s ↦ A s + D.connection Y x (X x)) =
        (fun s ↦ (F.connection s).connection Y x (X x)) := by
      funext s
      dsimp only [A]
      abel
    simpa only [heq] using hAd.hasDerivAt.add_const (D.connection Y x (X x))
  have uTz : Qs
      (fun s ↦ (F.metric t).inner x ((F.connection s).connection Y x (X x)) (Z x))
      (G t (deriv A t) (Z x)) t := by
    have lhO : Qs (fun _ : ℝ ↦ G t) (0 : E →L[ℝ] E →L[ℝ] ℝ) t :=
      hasDerivAt_const t (G t)
    simpa only [map_zero, zero_apply, zero_add, add_zero] using!
      (lhO.clm_apply (F := E) (G := E →L[ℝ] ℝ) uTx).clm_apply
        (F := E) (G := ℝ) (hasDerivAt_const t (Z x : E))
  have ibA {P Q R : (y : M) → Qb (𝓡 n) y}
      (hP : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% P) U)
      (hQ : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Q) U)
      (hR : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% R) U) :
      K P Q R = D.j7 D.v9 x ![P x, Q x, R x] := by
    have uTA (i : Fin 3) : Qd (𝓡 n)
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (![P, Q, R] i)) U := by
      fin_cases i
      · exact hP
      · exact hQ
      · exact hR
    have he := bWh D
      (isSmoothCovariantTensor_ricciEvaluation D) hU uTA hx
    calc
      K P Q R = D.j7 D.v9 x
          (fun i ↦ ![P, Q, R] i x) := he
      _ = _ := by
        congr 1
        ext i
        fin_cases i <;> rfl
  apply uTz.congr_deriv
  rw [ibz, ibA hX hY hZ, ibA hY hX hZ, ibA hZ hX hY]
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
open Set Topology Filter Function
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {J : Set ℝ} {U : Set M}
set_option backward.isDefEq.respectTransparency false in
private theorem fMq (F : bY n M J)
    {X Y : (y : M) → Qb (𝓡 n) y}
    (hX : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U) :
    Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦ (F.metric p.1).inner p.2 (X p.2) (Y p.2)) (J ×ˢ U) := by
  have hX' : Qd (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p.2 (X p.2))
      (J ×ˢ U) := hX.comp contMDiffOn_snd (fun _ hp ↦ hp.2)
  have hY' : Qd (𝓘(ℝ, ℝ).prod (𝓡 n))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun p : ℝ × M ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) p.2 (Y p.2))
      (J ×ˢ U) := hY.comp contMDiffOn_snd (fun _ hp ↦ hp.2)
  intro p hp
  have hm := (F.smooth p ⟨hp.1, mem_univ p.2⟩).mono
    (show J ×ˢ U ⊆ J ×ˢ univ from fun q hq ↦ ⟨hq.1, mem_univ q.2⟩)
  have he : Qr (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
      (fun q ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q.2
        ((F.metric q.1).inner q.2 (X q.2) (Y q.2))) (J ×ˢ U) p :=
    hm.clm_bundle_apply₂ (hX' p hp) (hY' p hp)
  simp only [Bundle.contMDiffWithinAt_totalSpace] at he
  exact he.2
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem uTU (F : bY n M J)
    {q : ℝ × M → ℝ} {X Y : (y : M) → Qb (𝓡 n) y}
    (hU : IsOpen U)
    (hq : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ q (J ×ˢ U))
    (hX : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% X) U)
    (hY : Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U) :
    Qk
      (fun p : ℝ × M ↦
        (F.connection p.1).axg (fun y ↦ q (p.1, y)) X Y p.2) (J ×ˢ U) := by
  have fO := (cf2 hU
    (cf2 hU hq hY) hX).continuousOn
  intro p0 hp0
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric p0.1).toRiemannianMetric⟩
  let E := Qa ℝ (Fin n)
  let t := trivializationAt E (Qb (𝓡 n) : M → Type _) p0.2
  let O := U ∩ t.baseSet
  have hO : IsOpen O := hU.inter t.open_baseSet
  have hxT : p0.2 ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' p0.2
  have hpO : p0 ∈ J ×ˢ O := ⟨hp0.1, hp0.2, hxT⟩
  let S := fun y ↦ t.symmL ℝ y
  have b5K (v : E) {y : M} (hy : y ∈ t.baseSet) :
      FiberBundle.extend E (S p0.2 v) y = S y v := by
    change t.symm y (t ⟨p0.2, t.symmL ℝ p0.2 v⟩).2 = t.symmL ℝ y v
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) t hxT,
      t.continuousLinearMapAt_symmL hxT, t.symmL_apply hy]
  have hS (v : E) :
      Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (fun y ↦ S y v)) O := by
    apply ((avC (S p0.2 v)).mono inter_subset_right).congr
    intro y hy
    exact congrArg (Bundle.TotalSpace.mk y) (b5K v hy.2).symm
  let Z := fun p : ℝ × M ↦ (F.connection p.1).connection Y p.2 (X p.2)
  let B : ℝ × M → E →L[ℝ] E →L[ℝ] ℝ := fun p ↦
    ((F.metric p.1).inner p.2).bilinearComp (S p.2) (S p.2)
  let P : ℝ × M → E →L[ℝ] ℝ := fun p ↦
    ((F.metric p.1).inner p.2 (Z p)).comp (S p.2)
  let D : ℝ × M → E →L[ℝ] ℝ := fun p ↦
    (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (fun y ↦ q (p.1, y)) p.2).comp (S p.2)
  have hB : Qk B (J ×ˢ O) := by
    apply continuousOn_clm_apply.mpr
    intro v
    apply continuousOn_clm_apply.mpr
    intro w
    exact (fMq F (hS v) (hS w)).continuousOn
  have hP : Qk P (J ×ˢ O) := by
    apply continuousOn_clm_apply.mpr
    intro v
    exact (fMo F hO
      (hX.mono inter_subset_left) (hY.mono inter_subset_left) (hS v)).continuousOn
  have hD : Qk D (J ×ˢ O) := by
    apply continuousOn_clm_apply.mpr
    intro v
    exact (cf2 hO
      (hq.mono (prod_mono Subset.rfl inter_subset_left))
      (hS v)).continuousOn
  let Q := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  let A : ℝ × M → E →L[ℝ] E := fun p ↦ Q.toContinuousLinearMap.comp (B p)
  have hA : Qk A (J ×ˢ O) := continuousOn_const.clm_comp hB
  have hInv {p : ℝ × M} (hp : p.2 ∈ t.baseSet) : (A p).IsInvertible := by
    have hz (v : E) (hv : A p v = 0) : v = 0 := by
      have hBv : B p v = 0 := Q.injective (by simpa [A] using hv)
      have hi : (F.metric p.1).inner p.2 (S p.2 v) (S p.2 v) = 0 := by
        simpa [B] using congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hBv
      have hSv : S p.2 v = 0 := by
        by_contra hne
        exact (ne_of_gt ((F.metric p.1).pos p.2 _ hne)) hi
      have hv' := congrArg (t.continuousLinearMapAt ℝ p.2) hSv
      simpa only [S, t.continuousLinearMapAt_symmL hp, map_zero] using hv'
    have hinj : Function.Injective (A p) := by
      intro v w h
      apply sub_eq_zero.mp
      apply hz
      rw [map_sub, h, sub_self]
    have hsurj : Function.Surjective (A p) := (LinearMap.injective_iff_surjective).mp hinj
    exact ⟨(LinearEquiv.ofBijective (A p).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
      by ext v; rfl⟩
  have ibB : Qm ℝ ∞ ContinuousLinearMap.inverse (A p0) :=
    (hInv hxT).contDiffAt_map_inverse
  have hAi : Jd (fun p ↦ (A p).inverse) (J ×ˢ O) p0 :=
    ibB.continuousAt.comp_continuousWithinAt (hA p0 hpO)
  have hrec : Jd (fun p ↦ (A p).inverse (Q (P p))) (J ×ˢ O) p0 :=
    hAi.clm_apply (Q.continuous.continuousAt.comp_continuousWithinAt (hP p0 hpO))
  have kJ : Jd (fun p : ℝ × M ↦ mvfderiv (𝓡 n) (fun y ↦ q (p.1, y)) p.2 (Z p))
      (J ×ˢ O) p0 := by
    apply ((hD p0 hpO).clm_apply hrec).congr_of_mem ?_ hpO
    intro p hp
    have he : (A p).inverse (Q (P p)) = t.continuousLinearMapAt ℝ p.2 (Z p) := by
      apply (hInv hp.2.2).inverse_apply_eq.mpr
      change Q (P p) = Q (B p (t.continuousLinearMapAt ℝ p.2 (Z p)))
      apply congrArg Q
      ext v
      change (F.metric p.1).inner p.2 (Z p) (S p.2 v) =
        (F.metric p.1).inner p.2 (S p.2 (t.continuousLinearMapAt ℝ p.2 (Z p))) (S p.2 v)
      rw [t.symmL_continuousLinearMapAt hp.2.2]
    change mvfderiv (𝓡 n) (fun y ↦ q (p.1, y)) p.2 (Z p) = D p ((A p).inverse (Q (P p)))
    rw [he]
    change mvfderiv (𝓡 n) (fun y ↦ q (p.1, y)) p.2 (Z p) =
      mvfderiv (𝓡 n) (fun y ↦ q (p.1, y)) p.2 (S p.2 (t.continuousLinearMapAt ℝ p.2 (Z p)))
    rw [t.symmL_continuousLinearMapAt hp.2.2]
  have hH : Jd
      (fun p : ℝ × M ↦
        (F.connection p.1).axg (fun y ↦ q (p.1, y)) X Y p.2) (J ×ˢ O) p0 :=
    ((fO p0 hp0).mono (prod_mono Subset.rfl inter_subset_left)).sub kJ
  apply hH.mono_of_mem_nhdsWithin
  have hn : (Prod.snd ⁻¹' t.baseSet : Set (ℝ × M)) ∈ 𝓝 p0 :=
    continuous_snd.continuousAt.preimage_mem_nhds (t.open_baseSet.mem_nhds hxT)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with p hp hpt
  exact ⟨hp.1, hp.2, hpt⟩
set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem eOj (F : bY n M J)
    {q : ℝ × M → ℝ}
    (hq : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ q (J ×ˢ univ)) :
    Qk
      (fun p : ℝ × M ↦ (F.connection p.1).laplacian (fun y ↦ q (p.1, y)) p.2)
      (J ×ˢ univ) := by
  classical
  have sO (s : ℝ) (hs : s ∈ J) :
      Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ q (s, y)) := by
    have hmap : Ql (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun y : M ↦ (s, y)) := contMDiff_const.prodMk contMDiff_id
    exact ContMDiffOn.comp_contMDiff (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ).prod (𝓡 n))
      (I'' := 𝓘(ℝ, ℝ)) (f := fun y : M ↦ (s, y)) (g := q)
      hq hmap (fun y ↦ ⟨hs, mem_univ y⟩)
  let T : (p : ℝ × M) → Qx ℝ (fun _ : Fin 2 ↦ Qb (𝓡 n) p.2) ℝ :=
    fun p ↦ if hp : p.1 ∈ J then
      Classical.choose ((cG3 (F.connection p.1)
        (sO p.1 hp)).1 p.2)
      else 0
  have hT (p : ℝ × M) (hp : p.1 ∈ J) (v : Fin 2 → Qb (𝓡 n) p.2) :
      (F.connection p.1).k8 (fun y ↦ q (p.1, y)) p.2 (v 0) (v 1) = T p v := by
    simp only [T, dif_pos hp]
    exact Classical.choose_spec ((cG3 (F.connection p.1)
      (sO p.1 hp)).1 p.2) v
  have htrace := gwr F isOpen_univ T (by
    intro V hV hVU X Y hX hY
    apply (uTU F hV
      (hq.mono (prod_mono Subset.rfl hVU)) hX hY).congr
    intro p hp
    change T p ![X p.2, Y p.2] =
      (F.connection p.1).axg (fun y ↦ q (p.1, y)) X Y p.2
    calc
      T p ![X p.2, Y p.2] =
          (F.connection p.1).k8 (fun y ↦ q (p.1, y)) p.2 (X p.2) (Y p.2) :=
        (hT p hp.1 ![X p.2, Y p.2]).symm
      _ = _ := (hessianOnFields_eq_hessian_of_contMDiff (F.connection p.1)
        (sO p.1 hp.1) hV hX hY hp.2).symm)
  apply htrace.congr
  intro p hp
  apply Finset.sum_congr rfl
  intro i _
  exact hT p hp.1
    ![(F.metric p.1).orthonormalBasis p.2 i, (F.metric p.1).orthonormalBasis p.2 i]
set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem dMY (F : bY n M J) :
    Qk (fun p : ℝ × M ↦ (F.connection p.1).z6 p.2)
      (J ×ˢ Set.univ) := by
  classical
  let I := 𝓘(ℝ, ℝ).prod (𝓡 n)
  have hJ : UniqueDiffOn ℝ J := uniqueDiffOn_convex F.interval.convex
    (F.interval.convex.nontrivial_iff_nonempty_interior.mp F.nontrivial)
  have b4T {E' G : Type} [Qf E'] [Qi ℝ E']
      [FiniteDimensional ℝ E'] [Qf G] [Qi ℝ G]
      {L : ℝ × M → E' →L[ℝ] G} {V : Set (ℝ × M)} {p : ℝ × M}
      (hL : ∀ v : E', Qr I 𝓘(ℝ, G) ∞ (fun q ↦ L q v) V p) :
      Qr I 𝓘(ℝ, E' →L[ℝ] G) ∞ L V p := by
    let d := Module.finrank ℝ E'
    have hd : d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
    let e1 := ContinuousLinearEquiv.ofFinrankEq hd
    let e2 := (e1.arrowCongr (1 : G ≃L[ℝ] G)).trans (ContinuousLinearEquiv.piRing (Fin d))
    have hc : Qr I 𝓘(ℝ, Fin d → G) ∞ (fun q ↦ e2 (L q)) V p := by
      apply contMDiffWithinAt_pi_space.mpr
      intro i
      exact hL _
    have h := e2.symm.toContinuousLinearMap.contMDiffAt.comp_contMDiffWithinAt p hc
    have heq : (fun q ↦ e2.symm (e2 (L q))) = L := by
      funext q
      exact e2.symm_apply_apply (L q)
    have h' : Qr I 𝓘(ℝ, E' →L[ℝ] G) ∞
        (fun q ↦ e2.symm (e2 (L q))) V p := by
      simpa only [Function.comp_apply, ContinuousLinearEquiv.coe_coe] using! h
    rwa [heq] at h'
  intro p0 hp0
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric p0.1).toRiemannianMetric⟩
  let E := Qa ℝ (Fin n)
  let t := trivializationAt E (Qb (𝓡 n) : M → Type _) p0.2
  let V := J ×ˢ t.baseSet
  have hxT : p0.2 ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' p0.2
  have hpV : p0 ∈ V := ⟨hp0.1, hxT⟩
  let S := fun y ↦ t.symmL ℝ y
  have b5K (v : E) {y : M} (hy : y ∈ t.baseSet) :
      FiberBundle.extend E (S p0.2 v) y = S y v := by
    change t.symm y (t ⟨p0.2, t.symmL ℝ p0.2 v⟩).2 = t.symmL ℝ y v
    rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) t hxT,
      t.continuousLinearMapAt_symmL hxT, t.symmL_apply hy]
  have hS (v : E) :
      Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, E)) ∞ (T% (fun y ↦ S y v)) t.baseSet := by
    apply (avC (S p0.2 v)).congr
    intro y hy
    exact congrArg (Bundle.TotalSpace.mk y) (b5K v hy).symm
  have hSP (v : E) : Qd I ((𝓡 n).prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M ↦ Bundle.TotalSpace.mk' E p.2 (S p.2 v)) V :=
    (hS v).comp contMDiffOn_snd (fun _ h ↦ h.2)
  let B : ℝ × M → E →L[ℝ] E →L[ℝ] ℝ := fun p ↦
    ((F.metric p.1).inner p.2).bilinearComp (S p.2) (S p.2)
  have hBs (v w : E) : Qd I 𝓘(ℝ, ℝ) ∞ (fun p ↦ B p v w) V := by
    intro p hp
    have hg := (F.smooth p ⟨hp.1, Set.mem_univ p.2⟩).mono
      (show V ⊆ J ×ˢ Set.univ from fun q hq ↦ ⟨hq.1, Set.mem_univ q.2⟩)
    have happ : Qr I ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
        (fun q ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ)
          q.2 (B q v w)) V p := by
      exact hg.clm_bundle_apply₂ (hSP v p hp) (hSP w p hp)
    simp only [Bundle.contMDiffWithinAt_totalSpace] at happ
    exact happ.2
  have ibC {f : ℝ × M → ℝ} (hf : Qd I 𝓘(ℝ, ℝ) ∞ f V) :
      Qd I 𝓘(ℝ, ℝ) ∞
        (fun p ↦ derivWithin (fun τ ↦ f (τ, p.2)) J p.1) V := by
    intro p hp
    have hmap : Ql (I.prod 𝓘(ℝ, ℝ)) I ∞
        (fun q : (ℝ × M) × ℝ ↦ (q.2, q.1.2)) :=
      contMDiff_snd.prodMk (contMDiff_snd.comp contMDiff_fst)
    have hc : Qr (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun q : (ℝ × M) × ℝ ↦ f (q.2, q.1.2)) (V ×ˢ J) (p, p.1) :=
      (hf p hp).comp (p, p.1) (hmap (p, p.1)).contMDiffWithinAt
        (show Set.MapsTo (fun q : (ℝ × M) × ℝ ↦ (q.2, q.1.2)) (V ×ˢ J) V from
          fun _ hq ↦ ⟨hq.2, hq.1.2⟩)
    have hd := ContMDiffWithinAt.mfderivWithin
      (f := fun (q : ℝ × M) (τ : ℝ) ↦ f (τ, q.2)) (g := Prod.fst)
      hc contMDiffWithinAt_fst hp (fun q hq ↦ hq.1) (m := ∞) (by simp)
      hJ.uniqueMDiffOn
    have ha := hd.clm_apply (contMDiffWithinAt_const (c := (1 : ℝ)))
    simpa only [inTangentCoordinates_model_space, mfderivWithin_eq_fderivWithin,
      derivWithin] using! ha
  choose R hR using fun p : ℝ × M ↦
    (isSmoothCovariantTensor_ricciEvaluation (F.connection p.1)).1 p.2
  have hRC (p : ℝ × M) (a b : Qb (𝓡 n) p.2) :
      (F.connection p.1).e4 p.2 a b = R p ![a, b] := hR p ![a, b]
  have hu0 {p : ℝ × M} (a b z : Qb (𝓡 n) p.2) :
      Function.update ![a, b] 0 z = ![z, b] := by
    ext i
    fin_cases i <;> simp [Function.update]
  have hu1 {p : ℝ × M} (a b z : Qb (𝓡 n) p.2) :
      Function.update ![a, b] 1 z = ![a, z] := by
    ext i
    fin_cases i <;> simp [Function.update]
  have ha1 (p : ℝ × M) (a b z : Qb (𝓡 n) p.2) :
      (F.connection p.1).e4 p.2 (a + b) z =
        (F.connection p.1).e4 p.2 a z + (F.connection p.1).e4 p.2 b z := by
    simp only [hRC]
    simpa only [hu0] using (R p).map_update_add ![a, z] 0 a b
  have ha2 (p : ℝ × M) (a b z : Qb (𝓡 n) p.2) :
      (F.connection p.1).e4 p.2 z (a + b) =
        (F.connection p.1).e4 p.2 z a + (F.connection p.1).e4 p.2 z b := by
    simp only [hRC]
    simpa only [hu1] using (R p).map_update_add ![z, a] 1 a b
  have hs1 (p : ℝ × M) (c : ℝ) (a b : Qb (𝓡 n) p.2) :
      (F.connection p.1).e4 p.2 (c • a) b =
        c • (F.connection p.1).e4 p.2 a b := by
    simp only [hRC]
    simpa only [hu0] using (R p).map_update_smul ![a, b] 0 c a
  have hs2 (p : ℝ × M) (c : ℝ) (a b : Qb (𝓡 n) p.2) :
      (F.connection p.1).e4 p.2 a (c • b) =
        c • (F.connection p.1).e4 p.2 a b := by
    simp only [hRC]
    simpa only [hu1] using (R p).map_update_smul ![a, b] 1 c b
  let C : ℝ × M → E →L[ℝ] E →L[ℝ] ℝ := fun p ↦
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ LinearMap.toContinuousLinearMap
          { toFun := fun w ↦ (F.connection p.1).e4 p.2 (S p.2 v) (S p.2 w)
            map_add' := by intro a b; rw [map_add, ha2]
            map_smul' := by intro c a; rw [map_smul, hs2]; rfl }
        map_add' := by
          intro a b
          ext w
          change (F.connection p.1).e4 p.2 (S p.2 (a + b)) (S p.2 w) = _
          rw [map_add, ha1]
          rfl
        map_smul' := by
          intro c a
          ext w
          change (F.connection p.1).e4 p.2 (S p.2 (c • a)) (S p.2 w) = _
          rw [map_smul, hs1]
          rfl }
  have hCs (v w : E) : Qd I 𝓘(ℝ, ℝ) ∞ (fun p ↦ C p v w) V := by
    apply ((ibC (hBs v w)).mul (contMDiffOn_const (c := (-1 / 2 : ℝ)))).congr
    intro p hp
    have he := (F.equation p.1 hp.1 p.2 (S p.2 v) (S p.2 w)).derivWithin (hJ p.1 hp.1)
    change (F.connection p.1).e4 p.2 (S p.2 v) (S p.2 w) =
      derivWithin (fun τ ↦ (F.metric τ).inner p.2 (S p.2 v) (S p.2 w)) J p.1 * (-1 / 2)
    rw [he]
    ring
  have hB : Qr I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ B V p0 :=
    b4T fun v ↦ b4T fun w ↦ hBs v w p0 hpV
  have hC : Qr I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ C V p0 :=
    b4T fun v ↦ b4T fun w ↦ hCs v w p0 hpV
  let Q := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  let A : ℝ × M → E →L[ℝ] E := fun p ↦ Q.toContinuousLinearMap.comp (B p)
  let H : ℝ × M → E →L[ℝ] E := fun p ↦ Q.toContinuousLinearMap.comp (C p)
  have hA : Qr I 𝓘(ℝ, E →L[ℝ] E) ∞ A V p0 :=
    contMDiffWithinAt_const.clm_comp hB
  have hH : Qr I 𝓘(ℝ, E →L[ℝ] E) ∞ H V p0 :=
    contMDiffWithinAt_const.clm_comp hC
  have hInv {p : ℝ × M} (hp : p.2 ∈ t.baseSet) : (A p).IsInvertible := by
    have hz (v : E) (hv : A p v = 0) : v = 0 := by
      have hBv : B p v = 0 := Q.injective (by simpa [A] using hv)
      have hi : (F.metric p.1).inner p.2 (S p.2 v) (S p.2 v) = 0 := by
        simpa [B] using congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hBv
      have hSv : S p.2 v = 0 := by
        by_contra hne
        exact (ne_of_gt ((F.metric p.1).pos p.2 _ hne)) hi
      have hv' := congrArg (t.continuousLinearMapAt ℝ p.2) hSv
      simpa only [S, t.continuousLinearMapAt_symmL hp, map_zero] using hv'
    have hinj : Function.Injective (A p) := by
      intro v w h
      apply sub_eq_zero.mp
      apply hz
      rw [map_sub, h, sub_self]
    have hsurj : Function.Surjective (A p) := (LinearMap.injective_iff_surjective).mp hinj
    exact ⟨(LinearEquiv.ofBijective (A p).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv,
      by ext v; rfl⟩
  let L := fun p ↦ (A p).inverse.comp (H p)
  have hL : Qr I 𝓘(ℝ, E →L[ℝ] E) ∞ L V p0 :=
    ((hInv hxT).contDiffAt_map_inverse.contMDiffAt.comp_contMDiffWithinAt p0 hA).clm_comp hH
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let tr := fun p ↦ ∑ i, b.repr ((L p).comp (L p) (b i)) i
  have htr : Qr I 𝓘(ℝ, ℝ) ∞ tr V p0 := by
    apply ContMDiffWithinAt.sum
    intro i _
    exact (b.coord i).toContinuousLinearMap.contMDiffAt.comp_contMDiffWithinAt p0
      ((hL.clm_comp hL).clm_apply contMDiffWithinAt_const)
  have er8 (p : ℝ × M) : LinearMap.trace ℝ E ((L p).comp (L p)).toLinearMap = tr p := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, tr]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  have heq {p : ℝ × M} (hp : p.2 ∈ t.baseSet) :
      tr p = (F.connection p.1).z6 p.2 := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric p.1).toRiemannianMetric⟩
    let e := (t.continuousLinearEquivAt ℝ p.2 hp).symm
    let K := e.toLinearEquiv.conj (L p).toLinearMap
    have hrec (v : E) : B p (L p v) = C p v := by
      apply Q.injective
      change A p ((A p).inverse (H p v)) = H p v
      exact (hInv hp).self_apply_inverse _
    have hK (a b : Qb (𝓡 n) p.2) :
        (F.metric p.1).inner p.2 (K a) b = (F.connection p.1).e4 p.2 a b := by
      have h := congrArg (fun f : E →L[ℝ] ℝ ↦ f (e.symm b)) (hrec (e.symm a))
      have hSe (v : E) : S p.2 v = e v :=
        (congrFun (t.symm_continuousLinearEquivAt_eq hp) v).symm
      change (F.metric p.1).inner p.2 (S p.2 (L p (e.symm a))) (S p.2 (e.symm b)) =
        (F.connection p.1).e4 p.2 (S p.2 (e.symm a)) (S p.2 (e.symm b)) at h
      simp only [hSe, e.apply_symm_apply] at h
      exact h
    have hconj : e.toLinearEquiv.conj ((L p).comp (L p)).toLinearMap = K.comp K := by
      ext a
      change e (L p (L p (e.symm a))) = e (L p (e.symm (e (L p (e.symm a)))))
      rw [e.symm_apply_apply]
    have hSq : (∑ i, inner ℝ ((F.metric p.1).orthonormalBasis p.2 i)
        (K (K ((F.metric p.1).orthonormalBasis p.2 i)))) =
        (F.connection p.1).z6 p.2 := by
      let b0 := (F.metric p.1).orthonormalBasis p.2
      have caO (a : Qb (𝓡 n) p.2) :
          K a = ∑ j, (F.connection p.1).e4 p.2 a (b0 j) • b0 j := by
        calc
          _ = ∑ j, inner ℝ (b0 j) (K a) • b0 j := (b0.sum_repr' (K a)).symm
          _ = _ := by
            apply Finset.sum_congr rfl
            intro j _
            change (F.metric p.1).inner p.2 (b0 j) (K a) • b0 j = _
            rw [(F.metric p.1).symm, hK]
      apply Finset.sum_congr rfl
      intro i _
      change inner ℝ (b0 i) (K (K (b0 i))) = _
      rw [caO (b0 i), map_sum, inner_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [map_smul, inner_smul_right]
      change (F.connection p.1).e4 p.2 (b0 i) (b0 j) *
        (F.metric p.1).inner p.2 (b0 i) (K (b0 j)) =
          (F.connection p.1).e4 p.2 (b0 i) (b0 j) ^ 2
      rw [(F.metric p.1).symm, hK, ricci_symm (F.connection p.1) p.2 (b0 j) (b0 i)]
      ring
    calc
      tr p = LinearMap.trace ℝ E ((L p).comp (L p)).toLinearMap := (er8 p).symm
      _ = LinearMap.trace ℝ (Qb (𝓡 n) p.2) (K.comp K) := by
        rw [← hconj]
        exact (LinearMap.trace_conj' ((L p).comp (L p)).toLinearMap e.toLinearEquiv).symm
      _ = ∑ i, inner ℝ ((F.metric p.1).orthonormalBasis p.2 i)
          (K (K ((F.metric p.1).orthonormalBasis p.2 i))) := by
        rw [LinearMap.trace_eq_matrix_trace ℝ ((F.metric p.1).orthonormalBasis p.2).toBasis]
        simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
          OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.repr_apply_apply, LinearMap.comp_apply]
      _ = _ := hSq
  have bau : Qr I 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M ↦ (F.connection p.1).z6 p.2) V p0 := by
    apply htr.congr_of_eventuallyEq_of_mem ?_ hpV
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (heq hp.2).symm
  apply bau.continuousWithinAt.mono_of_mem_nhdsWithin
  have hO : (Prod.snd ⁻¹' t.baseSet : Set (ℝ × M)) ∈ 𝓝 p0 :=
    continuous_snd.continuousAt.preimage_mem_nhds (t.open_baseSet.mem_nhds hxT)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with p hp hpt
  exact ⟨hp.1, hpt⟩
end PoincareMT.aaH
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.oY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
set_option backward.isDefEq.respectTransparency false in
theorem fcP (F : bY n M (Set.Icc a b))
    {γ : ℝ → M} {Y Z : (s : ℝ) → Qb (𝓡 n) (γ s)}
    {x : ℝ} (hx : x ∈ Set.Ioo a b)
    (hγ : Qj (𝓘(ℝ, ℝ)) (𝓡 n) γ x)
    (hY : Qj (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n))
      (fun s ↦ (⟨γ s, Y s⟩ : Qo (𝓡 n) M)) x)
    (hZ : Qj (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n))
      (fun s ↦ (⟨γ s, Z s⟩ : Qo (𝓡 n) M)) x) :
    Qs (fun s ↦ (F.metric s).inner (γ s) (Y s) (Z s))
      (-2 * (F.connection x).e4 (γ x) (Y x) (Z x) +
        (F.metric x).inner (γ x)
          (adf (F.connection x) γ Y x) (Z x) +
        (F.metric x).inner (γ x) (Y x)
          (adf (F.connection x) γ Z x)) x := by
  let B : ℝ × ℝ → ℝ := fun z ↦ (F.metric z.1).inner (γ z.2) (Y z.2) (Z z.2)
  have hdomain : Set.Icc a b ×ˢ (Set.univ : Set M) ∈ 𝓝 (x, γ x) :=
    prod_mem_nhds (Icc_mem_nhds hx.1 hx.2) Filter.univ_mem
  have d7 := (F.smooth.contMDiffAt hdomain).mdifferentiableAt (by simp)
  have hfst : Qj (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ))
      (Prod.fst : ℝ × ℝ → ℝ) (x, x) := differentiableAt_fst.mdifferentiableAt
  have hsnd : Qj (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ))
      (Prod.snd : ℝ × ℝ → ℝ) (x, x) := differentiableAt_snd.mdifferentiableAt
  have r7 : Qj (𝓘(ℝ, ℝ × ℝ)) ((𝓘(ℝ, ℝ)).prod (𝓡 n))
      (fun z : ℝ × ℝ ↦ (z.1, γ z.2)) (x, x) :=
    hfst.prodMk (hγ.comp (x, x) hsnd)
  have hpair : Qj (𝓘(ℝ, ℝ × ℝ)) ((𝓡 n).prod (𝓘(ℝ, ℝ)))
      (fun z : ℝ × ℝ ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ)
        (γ z.2) (B z)) (x, x) :=
    (d7.comp (x, x) r7).clm_bundle_apply₂
      (hY.comp (x, x) hsnd) (hZ.comp (x, x) hsnd)
  have hB : Qp ℝ B (x, x) := by
    rw [mdifferentiableAt_totalSpace] at hpair
    exact hpair.2.differentiableAt
  have htime := (F.equation x (Set.Ioo_subset_Icc_self hx) (γ x) (Y x) (Z x)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)
  have oD := bSs (F.connection x) hγ hY hZ
  have fO := hB.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, x)) x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x x))
  have kJ := hB.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (x, s)) x
    ((hasDerivAt_const x x).prodMk (hasDerivAt_id x))
  have hdiag := hB.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, s)) x
    ((hasDerivAt_id x).prodMk (hasDerivAt_id x))
  have yTF : fderiv ℝ B (x, x) (1, 0) =
      -2 * (F.connection x).e4 (γ x) (Y x) (Z x) := fO.unique htime
  have yTG : fderiv ℝ B (x, x) (0, 1) =
      (F.metric x).inner (γ x)
        (adf (F.connection x) γ Y x) (Z x) +
      (F.metric x).inner (γ x) (Y x)
        (adf (F.connection x) γ Z x) := kJ.unique oD
  apply hdiag.congr_deriv
  have hv : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by simp
  rw [hv, map_add, yTF, yTG]
  ring
end PoincareMT.oY
end
section
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.oY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem yTE {g : RiemannianMetric n M}
    (D : aO g) {γ : ℝ → M} {x : ℝ}
    (hγ : ContinuousAt γ x) (v : Qb (𝓡 n) (γ x)) :
    adf D γ
        (fun s ↦ FiberBundle.extend (Qa ℝ (Fin n)) v (γ s)) x =
      D.connection (FiberBundle.extend (Qa ℝ (Fin n)) v)
        (γ x) (jV γ x) := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) (γ x)
  have iJ : ∀ᶠ s in 𝓝 x, γ s ∈ e.baseSet :=
    hγ (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (γ x)))
  have heq : (fun s ↦ (e ⟨γ s, FiberBundle.extend (Qa ℝ (Fin n)) v (γ s)⟩).2)
      =ᶠ[𝓝 x] (fun _ : ℝ ↦ (e ⟨γ x, v⟩).2) := by
    filter_upwards [iJ] with s hs
    change (e ⟨γ s, e.symm (γ s) (e ⟨γ x, v⟩).2⟩).2 = (e ⟨γ x, v⟩).2
    simpa only using congrArg Prod.snd (e.apply_mk_symm hs (e ⟨γ x, v⟩).2)
  simp only [adf, FiberBundle.extend_apply_self]
  change e.symmL ℝ (γ x)
      (deriv (fun s ↦ (e ⟨γ s, FiberBundle.extend (Qa ℝ (Fin n)) v (γ s)⟩).2) x) +
        D.connection (FiberBundle.extend (Qa ℝ (Fin n)) v)
          (γ x) (jV γ x) = _
  rw [heq.deriv_eq, deriv_const, map_zero, zero_add]
theorem dOt {g : RiemannianMetric n M}
    (D : aO g) {γ : ℝ → M} {x : ℝ}
    (hγ : Qj (𝓘(ℝ, ℝ)) (𝓡 n) γ x)
    (W : (p : M) → Qb (𝓡 n) p)
    (hW : Qj (𝓡 n) ((𝓡 n).prod (𝓡 n))
      (fun p ↦ (⟨p, W p⟩ : Qo (𝓡 n) M)) (γ x)) :
    adf D γ (fun s ↦ W (γ s)) x =
      D.connection W (γ x) (jV γ x) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  by_contra hne
  let A := adf D γ (fun s ↦ W (γ s)) x
  let B := D.connection W (γ x) (jV γ x)
  let v := A - B
  let Z := FiberBundle.extend (Qa ℝ (Fin n)) v
  have hZ : Qj (𝓡 n) ((𝓡 n).prod (𝓡 n))
      (fun p ↦ (⟨p, Z p⟩ : Qo (𝓡 n) M)) (γ x) :=
    FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qa ℝ (Fin n)) v
  have hZx : Z (γ x) = v := FiberBundle.extend_apply_self _ _
  have hpair : Qj (𝓡 n) ((𝓡 n).prod (𝓘(ℝ, ℝ)))
      (fun p ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) p
        (g.inner p (W p) (Z p))) (γ x) :=
    ((g.contMDiff (γ x)).mdifferentiableAt (by simp)).clm_bundle_apply₂ hW hZ
  have hf : Qj (𝓡 n) (𝓘(ℝ, ℝ))
      (fun p ↦ g.inner p (W p) (Z p)) (γ x) := by
    rw [mdifferentiableAt_totalSpace] at hpair
    exact hpair.2
  have hchain : Qs (fun s ↦ g.inner (γ s) (W (γ s)) (Z (γ s)))
      (mvfderiv (𝓡 n) (fun p ↦ g.inner p (W p) (Z p)) (γ x) (jV γ x)) x :=
    (hf.hasMFDerivAt.comp x hγ.hasMFDerivAt).hasFDerivAt.hasDerivAt
  have lV := D.a7t.mvfderiv_inner_eq
    (FiberBundle.extend (Qa ℝ (Fin n)) (jV γ x)) hW hZ
  have hvalue : mvfderiv (𝓡 n) (fun p ↦ g.inner p (W p) (Z p)) (γ x)
      (jV γ x) =
        g.inner (γ x) B (Z (γ x)) +
          g.inner (γ x) (W (γ x)) (D.connection Z (γ x) (jV γ x)) := by
    simpa only [FiberBundle.extend_apply_self] using! lV
  have hpull := bSs D hγ (hW.comp x hγ) (hZ.comp x hγ)
  have heq := hpull.unique hchain
  rw [yTE D hγ.continuousAt v, hvalue, hZx] at heq
  have hz : g.inner (γ x) v v = 0 := by
    change g.inner (γ x) (A - B) v = 0
    simp only [map_sub, sub_apply]
    exact sub_eq_zero.mpr (add_right_cancel heq)
  exact ((g.pos (γ x) v (sub_ne_zero.mpr hne)).ne') hz
end PoincareMT.oY
end
section
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
open Filter
universe u
namespace PoincareMT.oY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
theorem qaC (hc : aeE F c) {t : ℝ}
    (ht : t ∈ Set.Icc a b) :
    Ql (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) 1
      (fun x ↦ (⟨c x t, jV (fun y ↦ c y t) x⟩ :
        Qo (𝓡 n) M)) := by
  have hone : Ql (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)).tangent 1
      (fun x : ℝ ↦ (⟨x, 1⟩ : Qo (𝓘(ℝ, ℝ)) ℝ)) := by
    apply contMDiff_vectorSpace_iff_contDiff.mpr
    exact contDiff_const
  exact ((hc.wA_regular t ht).contMDiff_tangentMap (m := 1) (by norm_num)).comp hone
theorem c8U (hc : aeE F c) {t : ℝ}
    (ht : t ∈ Set.Icc a b) : Jf ℝ 1 (oc F c t) := by
  have hX := qaC F c hc ht
  have hγ : Ql (𝓘(ℝ, ℝ)) (𝓡 n) 1 (fun x ↦ c x t) :=
    (hc.wA_regular t ht).of_le (by norm_num)
  have hpair : Ql (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓘(ℝ, ℝ))) 1
      (fun x ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) (c x t)
        ((F.metric t).inner (c x t) (jV (fun y ↦ c y t) x)
          (jV (fun y ↦ c y t) x))) :=
    (((F.metric t).contMDiff.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).comp hγ).clm_bundle_apply₂
      hX hX
  have hsq : Ql (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) 1
      (fun x ↦ (F.metric t).inner (c x t) (jV (fun y ↦ c y t) x)
        (jV (fun y ↦ c y t) x)) := by
    intro x
    exact (Bundle.contMDiffAt_totalSpace.mp (hpair x)).2
  exact hsq.contDiff.sqrt fun x ↦ ((F.metric t).pos _ _ (hc.immersed t ht x)).ne'
theorem dO3 (hc : aeE F c) {t : ℝ}
    (ht : t ∈ Set.Icc a b) :
    Ql (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) 1
      (fun x ↦ (⟨c x t, afv F c t x⟩ : Qo (𝓡 n) M)) := by
  have hX := qaC F c hc ht
  have hv : Ql (𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)) 1
      (fun x ↦ (oc F c t x)⁻¹) :=
    ((c8U F c hc ht).inv (fun x ↦ (aDl F c hc ht x).ne')).contMDiff
  intro x
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨((hc.wA_regular t ht).of_le (by norm_num) x), ?_⟩
  have jU := (hv x).smul (Bundle.contMDiffAt_totalSpace.mp (hX x)).2
  apply jU.congr_of_eventuallyEq
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) (c x t)
  have iJ : ∀ᶠ y in 𝓝 x, c y t ∈ e.baseSet :=
    (hc.wA_regular t ht).continuous.continuousAt
      (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' (c x t)))
  filter_upwards [iJ] with y hy
  change (e ⟨c y t, (oc F c t y)⁻¹ • jV (fun z ↦ c z t) y⟩).2 =
    (oc F c t y)⁻¹ • (e ⟨c y t, jV (fun z ↦ c z t) y⟩).2
  simpa only [e.continuousLinearMapAt_apply_of_mem ℝ hy] using
    (e.continuousLinearMapAt ℝ (c y t)).map_smul
      (oc F c t y)⁻¹ (jV (fun z ↦ c z t) y)
theorem gsm (hc : aeE F c) {t : ℝ}
    (ht : t ∈ Set.Icc a b) (x : ℝ) :
    (F.metric t).inner (c x t) (adK F c t x)
      (afv F c t x) = 0 := by
  have hS := (dO3 F c hc ht x).mdifferentiableAt (by simp)
  have hpair := bSs (F.connection t)
    ((hc.wA_regular t ht x).mdifferentiableAt (by norm_num)) hS hS
  have hconst : (fun y ↦ (F.metric t).inner (c y t) (afv F c t y)
      (afv F c t y)) = fun _ : ℝ ↦ (1 : ℝ) :=
    funext (jpG F c hc ht)
  rw [hconst] at hpair
  have heq := hpair.unique (hasDerivAt_const x (1 : ℝ))
  have hz : (F.metric t).inner (c x t)
      (adf (F.connection t) (fun y ↦ c y t)
        (afv F c t) x) (afv F c t x) = 0 := by
    rw [(F.metric t).symm (c x t) (afv F c t x)] at heq
    linarith
  simp only [adK, arh, map_smul, smul_apply,
    smul_eq_mul, hz, mul_zero]
end PoincareMT.oY
end
section
set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.oY
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ} (F : bY n M (Set.Icc a b)) (c : ℝ → ℝ → M)
theorem h2o (hc : aeE F c) :
    Qd (𝓘(ℝ, ℝ × ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × ℝ ↦ (⟨c z.1 z.2, jV (fun y ↦ c y z.2) z.1⟩ :
        Qo (𝓡 n) M)) (Set.univ ×ˢ Set.Ioo a b) := by
  have aak := hc.aoa
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at aak
  have h := aaE.Variation.Geometry.j1p (isOpen_univ.prod isOpen_Ioo) _ aak
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact h
theorem yTT (hc : aeE F c) :
    Qd (𝓘(ℝ, ℝ × ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × ℝ ↦ (⟨c z.1 z.2, jV (fun s ↦ c z.1 s) z.2⟩ :
        Qo (𝓡 n) M)) (Set.univ ×ˢ Set.Ioo a b) := by
  have aak := hc.aoa
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at aak
  have h := aaE.Variation.Geometry.j1q (isOpen_univ.prod isOpen_Ioo) _ aak
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact h
theorem dlO (hc : aeE F c) :
    Qd (𝓘(ℝ, ℝ × ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × ℝ ↦ (⟨c z.1 z.2, adK F c z.2 z.1⟩ :
        Qo (𝓡 n) M)) (Set.univ ×ˢ Set.Ioo a b) := by
  apply (yTT F c hc).congr
  intro z hz
  exact congrArg (Bundle.TotalSpace.mk (c z.1 z.2)) (hc.equation z.2 hz.2 z.1).symm
theorem clf
    (hc : Qd (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞
      (fun z : ℝ × ℝ ↦ c z.1 z.2) (Set.univ ×ˢ Set.Ioo a b))
    (Y Z : (z : ℝ × ℝ) → Qb (𝓡 n) (c z.1 z.2))
    (hY : Qd (𝓘(ℝ, ℝ × ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × ℝ ↦ (⟨c z.1 z.2, Y z⟩ : Qo (𝓡 n) M))
      (Set.univ ×ˢ Set.Ioo a b))
    (hZ : Qd (𝓘(ℝ, ℝ × ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × ℝ ↦ (⟨c z.1 z.2, Z z⟩ : Qo (𝓡 n) M))
      (Set.univ ×ˢ Set.Ioo a b)) :
    Qu ℝ ∞ (fun z : ℝ × ℝ ↦ (F.metric z.2).inner (c z.1 z.2) (Y z) (Z z))
      (Set.univ ×ˢ Set.Ioo a b) := by
  have ht : Ql (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ)) ∞ (Prod.snd : ℝ × ℝ → ℝ) :=
    contDiff_snd.contMDiff
  have hg := F.smooth.comp (ht.contMDiffOn.prodMk hc)
    (fun z hz ↦ ⟨Set.Ioo_subset_Icc_self hz.2, Set.mem_univ _⟩)
  suffices Qd (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × ℝ ↦ (F.metric z.2).inner (c z.1 z.2) (Y z) (Z z))
      (Set.univ ×ˢ Set.Ioo a b) from this.contDiffOn
  intro z hz
  have hp : Qr (𝓘(ℝ, ℝ × ℝ)) ((𝓡 n).prod (𝓘(ℝ, ℝ))) ∞
      (fun w : ℝ × ℝ ↦ Bundle.TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ)
        (c w.1 w.2) ((F.metric w.2).inner (c w.1 w.2) (Y w) (Z w)))
      (Set.univ ×ˢ Set.Ioo a b) z :=
    (hg z hz).clm_bundle_apply₂ (hY z hz) (hZ z hz)
  exact (Bundle.contMDiffWithinAt_totalSpace.mp hp).2
theorem bqj (hc : aeE F c) :
    Qu ℝ ∞ (fun z : ℝ × ℝ ↦ oc F c z.2 z.1)
      (Set.univ ×ˢ Set.Ioo a b) := by
  have hX := h2o F c hc
  exact (clf F c hc.aoa _ _ hX hX).sqrt
    (fun z hz ↦ ((F.metric z.2).pos _ _
      (hc.immersed z.2 (Set.Ioo_subset_Icc_self hz.2) z.1)).ne')
theorem cG9 (hc : aeE F c) :
    Qu ℝ ∞ (fun z : ℝ × ℝ ↦ abB F c z.2 z.1)
      (Set.univ ×ˢ Set.Ioo a b) := by
  have hH := dlO F c hc
  exact clf F c hc.aoa _ _ hH hH
end PoincareMT.oY
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
section lj1
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qg (𝓡 3) ∞ M]
structure fNe (g : RiemannianMetric 3 M)
    (F : Qt abk (yW (M := M))) : Prop where
  onA : Continuous (fun c => als g (F c))
  h5g : BddAbove (Set.range (fun c => als g (F c)))
  attained : ∃ c, als g (F c) = bCs g F
  nonnegative : 0 ≤ bCs g F
structure icI (g : RiemannianMetric 3 M)
    (F : Qt abk (yW (M := M))) : Prop where
  nonempty : (esA g F).Nonempty
  bounded_below : BddBelow (esA g F)
  nonnegative : 0 ≤ b04 g F
  jzJ : ∀ G : Qt abk (yW (M := M)),
    a0w G → F.Homotopic G → b04 g F ≤ bCs g G
  e9E : ∀ epsilon : ℝ, 0 < epsilon →
    ∃ G : Qt abk (yW (M := M)),
      a0w G ∧ F.Homotopic G ∧
        bCs g G < b04 g F + epsilon
  oMz :
    ∀ G : Qt abk (yW (M := M)),
      a0w G → F.Homotopic G →
        b04 g F = b04 g G
def oME (q : aGf) (x : M) : Prop :=
  ∀ F : Qt abk (yW (M := M)),
    a0w F →
      ∃! alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x),
        bLY q x alpha F
structure ff9 (q : aGf)
    (g : RiemannianMetric 3 M) (x : M)
    (alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x)) :
    Prop where
  u08 : ∃ Gamma : beX (M := M),
    bvG q x Gamma ∧ bCF Gamma = ⟨x, alpha⟩
  nonempty : (icJ q g x alpha).Nonempty
  bounded_below : BddBelow (icJ q g x alpha)
  nonnegative : 0 ≤ bdN q g x alpha
  u09 : ∀ F : Qt abk (yW (M := M)),
    a0w F → bLY q x alpha F →
      icJ q g x alpha = esA g F
  jzZ : ∀ F : Qt abk (yW (M := M)),
    a0w F → bLY q x alpha F →
      bdN q g x alpha = b04 g F
  e9E : ∀ epsilon : ℝ, 0 < epsilon →
    ∃ F : Qt abk (yW (M := M)),
      a0w F ∧ bLY q x alpha F ∧
        bCs g F < bdN q g x alpha + epsilon
end lj1
structure aVC : Prop where
  family : ∀ {M : Type u} [Qc M]
      [Qe lQ M] [Qg (𝓡 3) ∞ M]
      [T2Space M] [SecondCountableTopology M] (g : RiemannianMetric 3 M),
    Qq (Set.univ : Set M) →
    ∀ F : Qt abk (yW (M := M)),
      a0w F → fNe g F
  ff5 : ∀ {M : Type u} [Qc M]
      [Qe lQ M] [Qg (𝓡 3) ∞ M]
      [T2Space M] [SecondCountableTopology M] (g : RiemannianMetric 3 M),
    Qq (Set.univ : Set M) →
    ∀ F : Qt abk (yW (M := M)),
      a0w F → icI g F
structure oMB
    {n : ℕ} {M : Type u} [Qc M]
    [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) : Prop where
  positive : 0 < jzY g
  least : IsLeast (lj0 g) (jzY g)
  attained : ∃ f : aZ → M, eHZ g f ∧
    ¬ aFp f ∧ aGY g f = jzY g
def oMD : Prop :=
  ∀ {M : Type u} [Qc M]
    [Qe lQ M] [Qg (𝓡 3) ∞ M]
    [T2Space M] [SecondCountableTopology M] (g : RiemannianMetric 3 M),
  Qq (Set.univ : Set M) → ∀ eta : ℝ, 0 < eta →
    ∃ zeta : ℝ, 0 < zeta ∧ zeta < eta / 2 ∧
      ∀ F : Qt abk (yW (M := M)),
        a0w F → (∀ c, ayZ g (F c) < zeta) →
          bCs g F < eta
structure b5R (q : aGf) : Prop extends aVC.{u} where
  u1a : ∀ {M : Type u} [Qc M]
      [Qe lQ M] [Qg (𝓡 3) ∞ M]
      [T2Space M] [SecondCountableTopology M],
    Qq (Set.univ : Set M) → IsConnected (Set.univ : Set M) →
    ∀ x : M, Subsingleton (HomotopyGroup.Pi 2 M x) → oME q x
  esq : ∀ {M : Type u} [Qc M]
      [Qe lQ M] [Qg (𝓡 3) ∞ M]
      [T2Space M] [SecondCountableTopology M] (g : RiemannianMetric 3 M),
    Qq (Set.univ : Set M) → IsConnected (Set.univ : Set M) →
    ∀ x : M, Subsingleton (HomotopyGroup.Pi 2 M x) →
    ∀ alpha : HomotopyGroup.Pi 2 (yW (M := M)) (aky x),
      ff9 q g x alpha
  sphere : ∀ {n : ℕ} {M : Type u} [Qc M]
      [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
      [T2Space M] [SecondCountableTopology M] (g : RiemannianMetric n M),
    Qq (Set.univ : Set M) → ∀ x : M,
      Nontrivial (HomotopyGroup.Pi 2 M x) → oMB g
  u1b : oMD.{u}
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal intervalIntegral
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe lQ M] [Qg (𝓡 3) ∞ M]
structure bLt (M : Type u) [Qc M]
    [Qe lQ M] [Qg (𝓡 3) ∞ M]
    (t₀ t₁ : ℝ) where
  cPM : t₀ ≤ t₁
  flow : bY 3 M (Set.Icc t₀ t₁)
  compact : Qq (Set.univ : Set M)
  hausdorff : T2Space M
  eK6 : SecondCountableTopology M
  family : Qt abk (yW (M := M))
  cQd : a0w family
structure k13 (M : Type u) [Qc M]
    [Qe lQ M] [Qg (𝓡 3) ∞ M]
    {t₀ t₁ : ℝ} (P : bLt M t₀ t₁) (zeta : ℝ) where
  family : Set.Icc t₀ t₁ →
    Qt abk (yW (M := M))
  ok2 : Continuous (fun p : Set.Icc t₀ t₁ × abk =>
    (family p.1) p.2)
  null : ∀ t, a0w (family t)
  k14 : ∀ t, P.family.Homotopic (family t)
  k15 : ∀ c,
    |als (P.flow.metric t₀)
        ((family ⟨t₀, ⟨le_rfl, P.cPM⟩⟩) c) -
      als (P.flow.metric t₀) (P.family c)| < zeta
  jrI : ∀ c,
    ayZ (P.flow.metric t₁)
        ((family ⟨t₁, ⟨P.cPM, le_rfl⟩⟩) c) < zeta ∨
      als (P.flow.metric t₁)
          ((family ⟨t₁, ⟨P.cPM, le_rfl⟩⟩) c) ≤
        aVD P.flow
          (als (P.flow.metric t₀)
            ((family ⟨t₀, ⟨le_rfl, P.cPM⟩⟩) c)) t₁ + zeta
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal intervalIntegral
universe u v
namespace PoincareMT
noncomputable def oMp (X : Type u) [Qc X] :
    ModuleCat.{u} ℤ :=
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 3).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X))
structure u0R where
  ambient : l5.{u}
  carrier : l5.{u}
  inclusion : carrier.carrier → ambient.carrier
  bSV : Topology.IsOpenEmbedding inclusion
  aBh : Ql (𝓡 3) (𝓡 3) ∞ inclusion
  a8A : RiemannianMetric 3 ambient.carrier
  metric : RiemannianMetric 3 carrier.carrier
  connection : aO metric
  amg : ∀ x v w,
    a8A.inner (inclusion x)
      (mfderiv (𝓡 3) (𝓡 3) inclusion x v)
      (mfderiv (𝓡 3) (𝓡 3) inclusion x w) = metric.inner x v w
  compact : Qq (Set.univ : Set carrier.carrier)
  connected : IsConnected (Set.univ : Set carrier.carrier)
  family : beX (M := carrier.carrier)
  u0S : Set.range inclusion = connectedComponent (inclusion family.basepoint)
  gw2 : Subsingleton (HomotopyGroup.Pi 2 carrier.carrier family.basepoint)
  cH2 : HomotopyGroup.Pi 2 (yW (M := carrier.carrier))
    (aky family.basepoint) ≃*
      HomotopyGroup.Pi 3 carrier.carrier family.basepoint
  dng : HomotopyGroup.Pi 3 carrier.carrier family.basepoint ≃*
    Multiplicative ℤ
  orientation : oMp carrier.carrier ≃ₗ[ℤ] ULift.{u} ℤ
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open Bundle
open scoped Manifold ContDiff Bundle NNReal ENNReal
namespace PoincareMT
theorem u2M
    {m n : ℕ} {M N : Type*}
    [Qc M] [Qe (Qa ℝ (Fin m)) M]
    [Qg (𝓡 m) ∞ M] [T2Space M]
    [Qc N] [Qe (Qa ℝ (Fin n)) N]
    [Qg (𝓡 n) ∞ N] [T2Space N]
    (g : RiemannianMetric m M) (h : RiemannianMetric n N)
    {f : M → N} (hf : MDifferentiable (𝓡 m) (𝓡 n) f)
    {L : ℝ} (hL : 0 ≤ L)
    (hbound : ∀ x y, h.edist (f x) (f y) ≤ ENNReal.ofReal L * g.edist x y)
    (x : M) (v : Qb (𝓡 m) x) :
    h.inner (f x) (mfderiv (𝓡 m) (𝓡 n) f x v) (mfderiv (𝓡 m) (𝓡 n) f x v) ≤
      L ^ 2 * g.inner x v v := by
  let : Qz M := ChartedSpace.locallyCompactSpace (Qa ℝ (Fin m)) M
  let : Qz N := ChartedSpace.locallyCompactSpace (Qa ℝ (Fin n)) N
  let : RiemannianBundle (Qb (𝓡 m) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (Qb (𝓡 n) : N → Type _) := ⟨h.toRiemannianMetric⟩
  let : Ja (Qa ℝ (Fin m))
      (Qb (𝓡 m) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : Ja (Qa ℝ (Fin n))
      (Qb (𝓡 n) : N → Type _) :=
    ⟨⟨h.inner, h.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 m) M
  let : EMetricSpace N := EMetricSpace.ofRiemannianMetric (𝓡 n) N
  let : IsRiemannianManifold (𝓡 m) M := ⟨fun _ _ => rfl⟩
  let : IsRiemannianManifold (𝓡 n) N := ⟨fun _ _ => rfl⟩
  have zO : LipschitzWith (NNReal.mk L hL) f := by
    intro x y
    change h.edist (f x) (f y) ≤ (NNReal.mk L hL : ℝ≥0∞) * g.edist x y
    simpa only [ENNReal.ofReal_eq_coe_nnreal hL] using hbound x y
  have hb := u2N hf zO x v
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hsq
  exact hsq
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle
open Set
universe u
noncomputable section
namespace PoincareMT.bY.Frame
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
def anK (F : bY n M (Ico a b)) (t : ℝ) (x : M) :
    Qb (𝓡 n) x →L[ℝ] Qb (𝓡 n) x :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  letI : Qf (Qb (𝓡 n) x) := inferInstance
  letI : Qi ℝ (Qb (𝓡 n) x) := inferInstance
  letI : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
  dDz (bC2 F x) a b
    (pgH F x).continuousOn t
@[simp] theorem lGv (F : bY n M (Ico a b))
    (hab : a < b) (x : M) :
    anK F a x = ContinuousLinearMap.id ℝ (Qb (𝓡 n) x) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  let : Qf (Qb (𝓡 n) x) := inferInstance
  let : Qi ℝ (Qb (𝓡 n) x) := inferInstance
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
  unfold anK
  exact pgL _ hab _
theorem lGu (F : bY n M (Ico a b))
    {t : ℝ} (ht : t ∈ Ico a b) (x : M) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric a).toRiemannianMetric⟩
    letI : Qf (Qb (𝓡 n) x) := inferInstance
    letI : Qi ℝ (Qb (𝓡 n) x) := inferInstance
    Jg (fun s => anK F s x)
      ((bC2 F x t).comp (anK F t x)) (Ico a b) t := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  let : Qf (Qb (𝓡 n) x) := inferInstance
  let : Qi ℝ (Qb (𝓡 n) x) := inferInstance
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
  unfold anK
  exact pgM _ _ ht
theorem wll (F : bY n M (Ico a b))
    (t : ℝ) (x : M) : Function.Bijective (anK F t x) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  let : Qf (Qb (𝓡 n) x) := inferInstance
  let : Qi ℝ (Qb (𝓡 n) x) := inferInstance
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
  by_cases ht : t ∈ Ico a b
  · unfold anK
    exact wk1 _ _ ht
  · simp only [anK, dDz, dif_neg ht]
    exact Function.bijective_id
theorem fky (F : bY n M (Ico a b))
    (hab : a < b) {t : ℝ} (ht : t ∈ Ico a b) (x : M)
    (v w : Qb (𝓡 n) x) :
    (F.metric t).inner x (anK F t x v) (anK F t x w) =
      (F.metric a).inner x v w := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  let : Qf (Qb (𝓡 n) x) := inferInstance
  let : Qi ℝ (Qb (𝓡 n) x) := inferInstance
  let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
  exact wk2 (bC2 F x) hab
    (pgH F x).continuousOn
    (fun s => (F.metric s).inner x) (evp F x)
    (fun _ hs => pgG F x hs)
    (fun s _ => lGq F x s)
    (fun _ hs => wkT F x hs) ht v w
def dDA (F : bY n M (Ico a b)) (t : ℝ) (x : M) :
    Qb (𝓡 n) x ≃L[ℝ] Qb (𝓡 n) x :=
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric a).toRiemannianMetric⟩
  letI : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) x
  (LinearEquiv.ofBijective (anK F t x).toLinearMap
    (wll F t x)).toContinuousLinearEquiv
@[simp] theorem jLI
    (F : bY n M (Ico a b)) (t : ℝ) (x : M) :
    (dDA F t x).toContinuousLinearMap = anK F t x := by
  rfl
end PoincareMT.bY.Frame
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT
noncomputable section
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {T : ayA K} {C : Type v} [Qc C]
  [Qe (Qa ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C]
private lemma oNJ
    (e : aFv F T C) (t : T.Point) (x : C) :
    mfderiv (gI n) (gI n) e.tol9 (t, x)
        (T.apD t, 0) =
      mfderiv (𝓡∂ 1) (gI n)
        (fun s : T.Point ↦ e.tol9 (s, x)) t (T.apD t) := by
  letI : Qf (Qb (𝓡∂ 1) t) :=
    inferInstanceAs (Qf (Qa ℝ (Fin 1)))
  letI : Qi ℝ (Qb (𝓡∂ 1) t) :=
    inferInstanceAs (Qi ℝ (Qa ℝ (Fin 1)))
  letI : Qf (Qb (𝓡 n) x) :=
    inferInstanceAs (Qf (Qa ℝ (Fin n)))
  letI : Qi ℝ (Qb (𝓡 n) x) :=
    inferInstanceAs (Qi ℝ (Qa ℝ (Fin n)))
  letI : Qf
      (Qb (gI n) (e.tol9 (t, x))) :=
    inferInstanceAs (Qf
      (Qa ℝ (Fin 1) × Qa ℝ (Fin n)))
  letI : Qi ℝ
      (Qb (gI n) (e.tol9 (t, x))) :=
    inferInstanceAs (Qi ℝ
      (Qa ℝ (Fin 1) × Qa ℝ (Fin n)))
  have hprod := mfderiv_prod_eq_add_apply
    (p := (t, x))
    (e.smooth.mdifferentiableAt (by simp))
    (v := (T.apD t, 0))
  calc
    mfderiv (gI n) (gI n) e.tol9 (t, x)
        (T.apD t, 0) =
      mfderiv (𝓡∂ 1) (gI n)
        (fun s : T.Point ↦ e.tol9 (s, x)) t (T.apD t) +
        mfderiv (𝓡 n) (gI n)
          (fun y : C ↦ e.tol9 (t, y)) x 0 := hprod
    _ = mfderiv (𝓡∂ 1) (gI n)
        (fun s : T.Point ↦ e.tol9 (s, x)) t (T.apD t) := by
      rw [map_zero, add_zero]
private lemma u4k
    (e : aFv F T C) (G : aX3 e)
    (t : T.Point) (x : C) (a : ℝ) (u : Qb (𝓡 n) x) :
    mfderiv (gI n) (gI n) e.tol9 (t, x)
        (a • T.apD t, u) =
      a • clX e t x +
        (G.abS t x u).val := by
  letI : Qf (Qb (𝓡∂ 1) t) :=
    inferInstanceAs (Qf (Qa ℝ (Fin 1)))
  letI : Qi ℝ (Qb (𝓡∂ 1) t) :=
    inferInstanceAs (Qi ℝ (Qa ℝ (Fin 1)))
  letI : Qf (Qb (𝓡 n) x) :=
    inferInstanceAs (Qf (Qa ℝ (Fin n)))
  letI : Qi ℝ (Qb (𝓡 n) x) :=
    inferInstanceAs (Qi ℝ (Qa ℝ (Fin n)))
  letI : Qf
      (Qb (gI n) (e.tol9 (t, x))) :=
    inferInstanceAs (Qf
      (Qa ℝ (Fin 1) × Qa ℝ (Fin n)))
  letI : Qi ℝ
      (Qb (gI n) (e.tol9 (t, x))) :=
    inferInstanceAs (Qi ℝ
      (Qa ℝ (Fin 1) × Qa ℝ (Fin n)))
  have hprod := mfderiv_prod_eq_add_apply
    (p := (t, x))
    (e.smooth.mdifferentiableAt (by simp))
    (v := (a • T.apD t, u))
  have htime :
      mfderiv (𝓡∂ 1) (gI n)
          (fun s : T.Point ↦ e.tol9 (s, x)) t
          (a • T.apD t) =
        a • clX e t x := by
    rw [map_smul]
    simpa only [clX] using
      congrArg (fun z => a • z) (oNJ e t x).symm
  calc
    mfderiv (gI n) (gI n) e.tol9 (t, x)
        (a • T.apD t, u) =
      mfderiv (𝓡∂ 1) (gI n)
        (fun s : T.Point ↦ e.tol9 (s, x)) t
          (a • T.apD t) +
        mfderiv (𝓡 n) (gI n)
          (fun y : C ↦ e.tol9 (t, y)) x u := hprod
    _ = a • clX e t x +
        (G.abS t x u).val := by
      rw [htime, G.abS_eq]
lemma fNq
    (e : auf F T C) (G : aPa e)
    (t : T.Point) (x : C) :
    aRh G.toaX3 t x = 0 := by
  let e' := e.toaFv
  let G' := G.toaX3
  have aev : clX e' t x =
      F.ajt (e.tol9 (t, x)) := by
    unfold clX
    rw [oNJ e' t x]
    exact e.bqJ t x
  have aAx : F.aou (e.tol9 (t, x))
      (F.ajt (e.tol9 (t, x))) = 0 := by
    apply Subtype.ext
    rw [F.cRj]
    change F.ajt (e.tol9 (t, x)) -
      (show ℝ from mfderiv (gI n) 𝓘(ℝ)
        F.rW (e.tol9 (t, x))
          (F.ajt (e.tol9 (t, x)))) •
        F.ajt (e.tol9 (t, x)) = 0
    have hnorm : (show ℝ from mfderiv (gI n) 𝓘(ℝ)
        F.rW (e.tol9 (t, x))
          (F.ajt (e.tol9 (t, x)))) = 1 :=
      F.ajt_normalized (e.tol9 (t, x))
    rw [hnorm]
    change F.ajt (e.tol9 (t, x)) -
      (1 : ℝ) • F.ajt (e.tol9 (t, x)) = 0
    simp
  change (G'.abS t x).symm
      (-F.aou (e.tol9 (t, x))
        (clX e' t x)) = 0
  rw [aev, aAx]
  rw [neg_zero]
  change (G'.abS t x).symm
      (0 : F.Horizontal (e.tol9 (t, x))) = 0
  exact (G'.abS t x).symm.map_zero
lemma jAw
    (e : aFv F T C) (G : aX3 e)
    (t : T.Point) (x : C) (a : ℝ) (u : Qb (𝓡 n) x) :
    F.aou (e.tol9 (t, x))
      (mfderiv (gI n) (gI n) e.tol9 (t, x)
        (a • T.apD t, u)) =
      G.abS t x (u - a • aRh G t x) := by
  have hprod := u4k e G t x a u
  have bFa : G.abS t x (aRh G t x) =
      -F.aou (e.tol9 (t, x))
        (clX e t x) := by
    unfold aRh
    exact (G.abS t x).apply_symm_apply _
  let p : F.Point := e.tol9 (t, x)
  let P : Qb (gI n) p →L[ℝ] F.Horizontal p :=
    F.aou p
  let E : Qb (𝓡 n) x ≃L[ℝ] F.Horizontal p :=
    G.abS t x
  have cOF :
      mfderiv (gI n) (gI n) e.tol9 (t, x)
        (a • T.apD t, u) =
      a • clX e t x + (E u).val := by
    simpa only [E] using hprod
  have u4l : E (aRh G t x) =
      -P (clX e t x) := by
    dsimp [E, P, p]
    exact bFa
  change P
      (mfderiv (gI n) (gI n) e.tol9 (t, x)
        (a • T.apD t, u)) =
      E (u - a • aRh G t x)
  calc
    P
        (mfderiv (gI n) (gI n) e.tol9 (t, x)
          (a • T.apD t, u)) =
      P
        (a • clX e t x +
          (E u).val) := by rw [cOF]
    _ = a • P
          (clX e t x) +
        E u := by
      rw [map_add, map_smul]
      rw [show P (E u).val = E u from F.bIL p (E u)]
    _ = E u - a •
          (-P
            (clX e t x)) := by
      rw [sub_eq_add_neg, smul_neg, neg_neg]
      abel
    _ = E (u - a • aRh G t x) := by
      rw [map_sub, map_smul, u4l]
private lemma u4m
    (e : aFv F T C) (G : aX3 e)
    (t : T.Point) (x : C) :
    (show ℝ from mfderiv (gI n) 𝓘(ℝ) F.rW
      (e.tol9 (t, x))
      (mfderiv (gI n) (gI n) e.tol9 (t, x)
        (T.apD t, aRh G t x))) = 1 := by
  letI : Qe (ModelProd (EuclideanHalfSpace 1)
      (Qa ℝ (Fin n))) F.Point := F.chartedSpace
  letI : Qg (gI n) ∞ F.Point := F.isManifold
  letI : Qe (EuclideanHalfSpace 1) T.Point := T.chartedSpace
  letI : Qg (𝓡∂ 1) ∞ T.Point := T.isManifold
  change (show ℝ from mfderiv (gI n) 𝓘(ℝ) time
      (e.tol9 (t, x))
      (mfderiv (gI n) (gI n) e.tol9 (t, x)
        (T.apD t, aRh G t x))) = 1
  letI : Qf (Qb (𝓡∂ 1) t) :=
    inferInstanceAs (Qf (Qa ℝ (Fin 1)))
  letI : Qi ℝ (Qb (𝓡∂ 1) t) :=
    inferInstanceAs (Qi ℝ (Qa ℝ (Fin 1)))
  letI : Qf (Qb (𝓡 n) x) :=
    inferInstanceAs (Qf (Qa ℝ (Fin n)))
  letI : Qi ℝ (Qb (𝓡 n) x) :=
    inferInstanceAs (Qi ℝ (Qa ℝ (Fin n)))
  letI : Qf
      (Qb (gI n) (e.tol9 (t, x))) :=
    inferInstanceAs (Qf
      (Qa ℝ (Fin 1) × Qa ℝ (Fin n)))
  letI : Qi ℝ
      (Qb (gI n) (e.tol9 (t, x))) :=
    inferInstanceAs (Qi ℝ
      (Qa ℝ (Fin 1) × Qa ℝ (Fin n)))
  have hcomp := mfderiv_comp_apply (x := (t, x))
    (F.bdJ.mdifferentiableAt (by simp))
    (e.smooth.mdifferentiableAt (by simp))
    (T.apD t, aRh G t x)
  have heq : time ∘ e.tol9 =
      (fun q : T.Point × C ↦ q.1.val) := by
    funext q
    exact e.asE q
  rw [heq] at hcomp
  have jU := mfderiv_prod_eq_add_apply
    (p := (t, x))
    (f := fun q : T.Point × C ↦ q.1.val)
    (T.aBh.mdifferentiableAt (by simp) |>.comp
      (t, x) (mdifferentiableAt_fst (I := 𝓡∂ 1) (I' := 𝓡 n)))
    (v := (T.apD t, aRh G t x))
  have hconst :
      mfderiv (𝓡 n) 𝓘(ℝ) (fun _ : C ↦ (t.val : ℝ)) x
          (aRh G t x) = 0 := by
    have hzero := mfderiv_const (I := 𝓡 n) (I' := 𝓘(ℝ))
      (x := x) (c := (t.val : ℝ))
    have u4n := congrArg
      (fun L => L (aRh G t x)) hzero
    simpa only [zero_apply] using u4n
  have bVx :
      mfderiv (gI n) 𝓘(ℝ)
          (fun q : T.Point × C ↦ q.1.val) (t, x)
            (T.apD t, aRh G t x) =
        mfderiv (𝓡∂ 1) 𝓘(ℝ)
          (fun s : T.Point ↦ s.val) t (T.apD t) := by
    calc
      mfderiv (gI n) 𝓘(ℝ)
          (fun q : T.Point × C ↦ q.1.val) (t, x)
            (T.apD t, aRh G t x) =
        mfderiv (𝓡∂ 1) 𝓘(ℝ)
            (fun z : T.Point ↦ z.val) t (T.apD t) +
          mfderiv (𝓡 n) 𝓘(ℝ)
            (fun z : C ↦ t.val) x (aRh G t x) := jU
      _ = mfderiv (𝓡∂ 1) 𝓘(ℝ)
            (fun z : T.Point ↦ z.val) t (T.apD t) + 0 := by
        congr 1
      _ = mfderiv (𝓡∂ 1) 𝓘(ℝ)
            (fun s : T.Point ↦ s.val) t (T.apD t) := by
        simp
  have cZi :
      mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : T.Point → ℝ) t
          (T.apD t) = 1 := by
    rw [← T.dQ3]
    exact (T.aWs t).apply_symm_apply 1
  have u4o :
      mfderiv (gI n) 𝓘(ℝ)
          (fun q : T.Point × C ↦ q.1.val) (t, x)
            (T.apD t, aRh G t x) = 1 := by
    calc
      mfderiv (gI n) 𝓘(ℝ)
          (fun q : T.Point × C ↦ q.1.val) (t, x)
            (T.apD t, aRh G t x) =
        mfderiv (𝓡∂ 1) 𝓘(ℝ)
            (fun s : T.Point ↦ s.val) t (T.apD t) := bVx
      _ = 1 := cZi
  have fMp :
      (show ℝ from mfderiv (gI n) 𝓘(ℝ) time
        (e.tol9 (t, x))
        (mfderiv (gI n) (gI n) e.tol9 (t, x)
          (T.apD t, aRh G t x))) =
      (show ℝ from mfderiv (gI n) 𝓘(ℝ)
        (fun q : T.Point × C ↦ q.1.val) (t, x)
          (T.apD t, aRh G t x)) := by
    rw [← hcomp]
  have u4p :
      (show ℝ from mfderiv (gI n) 𝓘(ℝ)
        (fun q : T.Point × C ↦ q.1.val) (t, x)
          (T.apD t, aRh G t x)) = 1 := u4o
  exact fMp.trans u4p
lemma oNC
    (e : aFv F T C) (G : aX3 e)
    (t : T.Point) (x : C) :
    mfderiv (gI n) (gI n) e.tol9 (t, x)
      (T.apD t, aRh G t x) =
      F.ajt (e.tol9 (t, x)) := by
  letI : Qe (ModelProd (EuclideanHalfSpace 1)
      (Qa ℝ (Fin n))) F.Point := F.chartedSpace
  letI : Qg (gI n) ∞ F.Point := F.isManifold
  letI : Qe (EuclideanHalfSpace 1) T.Point := T.chartedSpace
  letI : Qg (𝓡∂ 1) ∞ T.Point := T.isManifold
  let p : F.Point := e.tol9 (t, x)
  let w : Qb (gI n) p :=
    mfderiv (gI n) (gI n) e.tol9 (t, x)
      (T.apD t, aRh G t x)
  have r8 : F.aou p w = 0 := by
    have h := jAw e G t x 1 (aRh G t x)
    have h' : F.aou p w =
        G.abS t x
          (aRh G t x - 1 • aRh G t x) := by
      simpa [p, w] using h
    rw [h']
    apply Subtype.ext
    simp only [one_smul, sub_self, map_zero]
    rfl
  have htime :
      (show ℝ from mfderiv (gI n) 𝓘(ℝ) time p w) = 1 := by
    change (show ℝ from mfderiv (gI n) 𝓘(ℝ) F.rW p w) = 1
    simpa [p, w] using u4m e G t x
  have hdecomp := F.eON p w
  rw [htime, r8] at hdecomp
  simpa [p, w] using hdecomp
end
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT
noncomputable section
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I K : mO} {F : ald n X time I}
  {T : ayA K} {C : Type v} [Qc C]
  [Qe (Qa ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C]
private theorem u4e {M N : Type*} [Qc M]
    [Qc N] {f : M → N}
    (h : ∀ x, map f (𝓝 x) = 𝓝 (f x)) : IsOpenMap f := by
  intro U hU
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro y ⟨x, hx, rfl⟩
  rw [← h x]
  exact image_mem_map (hU.mem_nhds hx)
set_option backward.isDefEq.respectTransparency false in
private theorem u4f
    {M N : Type*} [Qc M] [Qc N]
    [Qe (Qa ℝ (Fin n)) M]
    [Qe (Qa ℝ (Fin n)) N]
    [Qg (𝓡 n) ∞ M] [Qg (𝓘(ℝ, Qa ℝ (Fin n))) ∞ N]
    {f : M → N} {x : M}
    (hf : Qn (𝓡 n) (𝓘(ℝ, Qa ℝ (Fin n))) ∞ f x)
    (hbij : Function.Bijective
      (mfderiv (𝓡 n) (𝓘(ℝ, Qa ℝ (Fin n))) f x)) :
    ∃ g : N → M, Qn (𝓘(ℝ, Qa ℝ (Fin n))) (𝓡 n) ∞ g (f x) ∧
      ∀ᶠ z in 𝓝 x, g (f z) = z := by
  let c := extChartAt (𝓡 n) x
  let d := extChartAt (𝓘(ℝ, Qa ℝ (Fin n))) (f x)
  let F := writtenInExtChartAt (𝓡 n) (𝓘(ℝ, Qa ℝ (Fin n))) x f
  have hF : Qm ℝ ∞ F (c x) := by
    simpa [F, c, writtenInExtChartAt, contDiffWithinAt_univ] using
      (contMDiffAt_iff.mp hf).2
  have hderiv : mfderiv (𝓡 n) (𝓘(ℝ, Qa ℝ (Fin n))) f x =
      fderiv ℝ F (c x) := by
    rw [mfderiv, if_pos (hf.mdifferentiableAt (by simp))]
    simp [F, c]
  have bnS : Function.Bijective (fderiv ℝ F (c x)) := by
    rwa [hderiv] at hbij
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ F (c x))
    (LinearMap.ker_eq_bot.mpr bnS.1) (LinearMap.range_eq_top.mpr bnS.2)
  have hdF : HasFDerivAt F
      (e : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) (c x) :=
    (hF.differentiableAt (by simp)).hasFDerivAt
  let i := hF.localInverse hdF (by simp)
  have hi : ContDiffAt ℝ ∞ i (F (c x)) := hF.to_localInverse hdF (by simp)
  have hix : i (F (c x)) = c x := hF.localInverse_apply_image hdF (by simp)
  have hFx : F (c x) = d (f x) := by simp [F, c, d, writtenInExtChartAt]
  have hil : ∀ᶠ z in 𝓝 (c x), i (F z) = z :=
    (hF.hasStrictFDerivAt' hdF (by simp)).eventually_left_inverse
  let g : N → M := fun y ↦ c.symm (i (d y))
  have hg : Qn (𝓘(ℝ, Qa ℝ (Fin n))) (𝓡 n) ∞ g (f x) := by
    have hd : Qn (𝓘(ℝ, Qa ℝ (Fin n)))
        (𝓘(ℝ, Qa ℝ (Fin n))) ∞ d (f x) :=
      contMDiffAt_extChartAt
    have hi' : Qn (𝓘(ℝ, Qa ℝ (Fin n)))
        (𝓘(ℝ, Qa ℝ (Fin n))) ∞ i (d (f x)) := by
      rw [← hFx]
      exact hi.contMDiffAt
    have hcs : Qn (𝓘(ℝ, Qa ℝ (Fin n))) (𝓡 n) ∞
        c.symm (i (d (f x))) := by
      rw [← hFx, hix]
      exact (contMDiffOn_extChartAt_symm x).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓡 n) x).mem_nhds (mem_extChartAt_target x))
    exact hcs.comp (f x) (hi'.comp (f x) hd)
  have hc : ContinuousAt c x := continuousAt_extChartAt x
  have heq : ∀ᶠ z in 𝓝 x, g (f z) = z := by
    filter_upwards [hc.tendsto.eventually hil,
      (isOpen_extChartAt_source (I := 𝓡 n) x).mem_nhds (mem_extChartAt_source x)]
      with z hzi hzc
    dsimp [g]
    have hFz : F (c z) = d (f z) := by
      simp only [F, writtenInExtChartAt, Function.comp_apply]
      rw [c.left_inv hzc]
    rw [← hFz, hzi, c.left_inv hzc]
  exact ⟨g, hg, heq⟩
theorem oNF
    {M N : Type*} [Qc M] [Qc N]
    [Qe (Qa ℝ (Fin n)) M]
    [Qe (Qa ℝ (Fin n)) N]
    [Qg (𝓡 n) ∞ M] [Qg (𝓡 n) ∞ N] [Nonempty M]
    {f : M → N} (hf : Ql (𝓡 n) (𝓡 n) ∞ f)
    (hinj : Function.Injective f)
    (hbij : ∀ x, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ f := by
  have hmap : ∀ x, map f (𝓝 x) = 𝓝 (f x) := fun x ↦
    Poincare.bVy (hf x) (hbij x)
  have hopen : IsOpenEmbedding f :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hf.continuous hinj
      (u4e hmap)
  have hlocal : IsLocalHomeomorph f := hopen.isLocalHomeomorph
  intro x
  obtain ⟨e, hx, he⟩ := hlocal x
  have hinv : Qd (𝓡 n) (𝓡 n) ∞ e.invFun e.target := by
    intro y hy
    have hz : e.invFun y ∈ e.source := e.map_target hy
    have hfy : f (e.invFun y) = y := by
      rw [he]
      exact e.right_inv hy
    have hgi : Qn (𝓡 n) (𝓡 n) ∞ (Function.invFun f) y := by
      rw [← hfy]
      exact Poincare.cxZ (hf (e.invFun y))
        (hbij (e.invFun y)) (Eventually.of_forall (Function.leftInverse_invFun hinj))
    have heq : e.invFun =ᶠ[𝓝 y] Function.invFun f := by
      filter_upwards [e.open_target.mem_nhds hy] with y' hy'
      apply hinj
      have hleft : f (e.invFun y') = y' := by
        rw [he]
        exact e.right_inv hy'
      exact hleft.trans (Function.invFun_eq ⟨e.invFun y', hleft⟩).symm
    exact hgi.congr_of_eventuallyEq heq |>.contMDiffWithinAt
  refine ⟨{ toPartialEquiv := e.toPartialEquiv
            open_source := e.open_source
            open_target := e.open_target
            contMDiffOn_toFun := ?_
            contMDiffOn_invFun := hinv }, hx, ?_⟩
  · exact hf.contMDiffOn.congr fun z _z ↦ (congr_fun he z).symm
  · exact fun z _z ↦ congr_fun he z
theorem oNG
    (e : aFv F T C)
    (S : ∀ s : ℝ, aFQ F s) (t : T.Point) :
    (Subtype.val : (S t.val).Point → F.Point) ∘ aFR e S t =
      (fun x : C ↦ e.tol9 (t, x)) := by
  rfl
set_option backward.isDefEq.respectTransparency false in
private theorem oNH
    (e : aFv F T C)
    (S : ∀ s : ℝ, aFQ F s)
    (G : aX3 e)
    (t : T.Point) (x : C) :
    Qn (𝓡 n) (𝓡 n) ∞ (aFR e S t) x := by
  letI : Qe (Qa ℝ (Fin n)) (S t.val).Point :=
    (S t.val).chartedSpace
  letI : Qg (𝓡 n) ∞ (S t.val).Point := (S t.val).isManifold
  letI : Qf (Qb (𝓡 n) x) :=
    inferInstanceAs (Qf (Qa ℝ (Fin n)))
  letI : Qi ℝ (Qb (𝓡 n) x) :=
    inferInstanceAs (Qi ℝ (Qa ℝ (Fin n)))
  let q : (S t.val).Point := aFR e S t x
  let p : F.Point := q.val
  letI : Qf (Qb (𝓡 n) q) :=
    inferInstanceAs (Qf (Qa ℝ (Fin n)))
  letI : Qi ℝ (Qb (𝓡 n) q) :=
    inferInstanceAs (Qi ℝ (Qa ℝ (Fin n)))
  letI : Qf (Qb (gI n) p) :=
    inferInstanceAs
      (Qf (Qa ℝ (Fin 1) × Qa ℝ (Fin n)))
  letI : Qi ℝ (Qb (gI n) p) :=
    inferInstanceAs
      (Qi ℝ (Qa ℝ (Fin 1) × Qa ℝ (Fin n)))
  let D : Qb (𝓡 n) q →L[ℝ] Qb (gI n) p :=
    mfderiv (𝓡 n) (gI n)
      (Subtype.val : (S t.val).Point → F.Point) q
  have eLD : Function.Injective D := (S t.val).fNn q
  letI : FiniteDimensional ℝ (Qb (gI n) p) := by
    exact ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.prod
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).finiteDimensional_of_finite
  obtain ⟨P₀, hP₀⟩ := D.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr eLD)
  let P : (Qa ℝ (Fin 1) × Qa ℝ (Fin n)) →L[ℝ]
      Qa ℝ (Fin n) :=
    P₀.toContinuousLinearMap
  have hP : P.comp D =
      ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)) := by
    apply ContinuousLinearMap.ext
    intro v
    change P₀ (D v) = v
    exact congrArg (fun f ↦ f v) hP₀
  let h : (S t.val).Point → Qa ℝ (Fin n) :=
    fun z ↦ P (extChartAt (gI n) p z.val)
  have hinc : Qn (𝓡 n) (gI n) ∞
      (Subtype.val : (S t.val).Point → F.Point) q :=
    (S t.val).aBh q
  have lC : Qn (gI n)
      (𝓘(ℝ, Qa ℝ (Fin 1) × Qa ℝ (Fin n))) ∞
      (extChartAt (gI n) p) p := contMDiffAt_extChartAt
  have hh : Qn (𝓡 n) (𝓘(ℝ, Qa ℝ (Fin n))) ∞ h q := by
    have hcomp := lC.comp q hinc
    have dBc : Qn
        (𝓘(ℝ, Qa ℝ (Fin 1) × Qa ℝ (Fin n)))
        (𝓘(ℝ, Qa ℝ (Fin n))) ∞ P
        (extChartAt (gI n) p q.val) := P.contMDiffAt
    simpa [h, Function.comp_def] using dBc.comp q hcomp
  have u4g := hinc.mdifferentiableAt (by simp)
  have fNo := lC.mdifferentiableAt (by simp)
  have hcomp' := mfderiv_comp q fNo u4g
  have dBc : Qn
      (𝓘(ℝ, Qa ℝ (Fin 1) × Qa ℝ (Fin n)))
      (𝓘(ℝ, Qa ℝ (Fin n))) ∞ P
      (extChartAt (gI n) p q.val) := P.contMDiffAt
  have hP' := dBc.mdifferentiableAt
    (x := extChartAt (gI n) p q.val) (by simp : (∞ : ℕ∞ω) ≠ 0)
  have u4h : Qn (𝓡 n)
      (𝓘(ℝ, Qa ℝ (Fin 1) × Qa ℝ (Fin n))) ∞
      (extChartAt (gI n) p ∘
        (Subtype.val : (S t.val).Point → F.Point)) q := by
    simpa [p] using lC.comp q hinc
  have u4i := u4h.mdifferentiableAt
    (by simp : (∞ : ℕ∞ω) ≠ 0)
  have o9 := mfderiv_comp q hP' u4i
  have hmf :
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (h q)).toContinuousLinearMap.comp
          (mfderiv (𝓡 n) (𝓘(ℝ, Qa ℝ (Fin n))) h q) =
        ContinuousLinearMap.id ℝ (Qa ℝ (Fin n)) := by
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (h q)).toContinuousLinearMap.comp
        (mfderiv (𝓡 n) (𝓘(ℝ, Qa ℝ (Fin n)))
          (P ∘ (extChartAt (gI n) p ∘
            (Subtype.val : (S t.val).Point → F.Point))) q) = _
    rw [o9]
    have u4j : mfderiv
        (𝓘(ℝ, Qa ℝ (Fin 1) × Qa ℝ (Fin n)))
        (𝓘(ℝ, Qa ℝ (Fin n))) P
        (extChartAt (gI n) p q.val) = P := by
      rw [mfderiv, if_pos (dBc.mdifferentiableAt (by simp))]
      simp [ContinuousLinearMap.fderiv]
    have hbase :
        (extChartAt (gI n) p ∘
            (Subtype.val : (S t.val).Point → F.Point)) q =
          extChartAt (gI n) p q.val := rfl
    rw [hbase, u4j]
    rw [hcomp', mfderiv_extChartAt_self]
    apply ContinuousLinearMap.ext
    intro v
    change P (D v) = v
    have hv := congrArg (fun L ↦ L v) hP
    have hid : (ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))) v = v := rfl
    have hv' : P (D v) = (ContinuousLinearMap.id ℝ (Qa ℝ (Fin n))) v := by
      exact hv
    exact hv'.trans hid
  have hbij : Function.Bijective
      (mfderiv (𝓡 n) (𝓘(ℝ, Qa ℝ (Fin n))) h q) := by
    let E := NormedSpace.fromTangentSpace (𝕜 := ℝ) (h q)
    constructor
    · intro v w hvw
      have hv := congrArg (fun L ↦ L v) hmf
      have hw := congrArg (fun L ↦ L w) hmf
      change E (mfderiv (𝓡 n) (𝓘(ℝ, Qa ℝ (Fin n))) h q v) = v at hv
      change E (mfderiv (𝓡 n) (𝓘(ℝ, Qa ℝ (Fin n))) h q w) = w at hw
      rw [hvw] at hv
      exact (hw.symm.trans hv).symm
    · intro w
      refine ⟨E.symm w, ?_⟩
      apply E.injective
      have hw := congrArg (fun L ↦ L (E.symm w)) hmf
      change E (mfderiv (𝓡 n) (𝓘(ℝ, Qa ℝ (Fin n))) h q (E.symm w)) =
        E (E.symm w) at hw
      exact hw
  obtain ⟨g, hg, hleft⟩ := u4f hh hbij
  let k : C → Qa ℝ (Fin n) :=
    fun y ↦ P (extChartAt (gI n) p (e.tol9 (t, y)))
  have oNI : Qn (𝓡 n) (gI n) ∞
      (fun y : C ↦ e.tol9 (t, y)) x := by
    exact (e.smooth (t, x)).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  have hk : Qn (𝓡 n) (𝓡 n) ∞ k x := by
    have hcomp := lC.comp x oNI
    have dBc : Qn
        (𝓘(ℝ, Qa ℝ (Fin 1) × Qa ℝ (Fin n)))
        (𝓘(ℝ, Qa ℝ (Fin n))) ∞ P
        (extChartAt (gI n) p (e.tol9 (t, x))) := by
      simpa [p] using P.contMDiffAt
    simpa [k, Function.comp_def] using dBc.comp x hcomp
  have hfcont : ContinuousAt (aFR e S t) x := by
    have hcont : Continuous (aFR e S t) := by
      apply continuous_induced_rng.mpr
      change Continuous ((Subtype.val : (S t.val).Point → F.Point) ∘
        aFR e S t)
      rw [oNG]
      exact (e.embedding.comp (isEmbedding_prodMkRight t)).continuous
    exact hcont.continuousAt
  have bxs : ∀ᶠ y in 𝓝 x,
      g (k y) = aFR e S t y := by
    filter_upwards [hfcont.preimage_mem_nhds hleft] with y hy
    have heq : h (aFR e S t y) = k y := by
      rfl
    rw [← heq]
    exact hy
  have hcomp := hg.comp x hk
  have fNp :
      (fun y : C ↦ g (k y)) =ᶠ[𝓝 x] aFR e S t := by
    filter_upwards [bxs] with y hy
    exact hy
  exact hcomp.congr_of_eventuallyEq fNp.symm
theorem eOL
    (e : aFv F T C)
    (S : ∀ s : ℝ, aFQ F s)
    (G : aX3 e)
    (t : T.Point) (x : C) (u : Qb (𝓡 n) x) :
    (S t.val).aoE (aFR e S t x)
      (mfderiv (𝓡 n) (𝓡 n) (aFR e S t) x u) =
        G.abS t x u := by
  letI : Qe (Qa ℝ (Fin n)) (S t.val).Point :=
    (S t.val).chartedSpace
  letI : Qg (𝓡 n) ∞ (S t.val).Point := (S t.val).isManifold
  letI : Qf (Qb (𝓡 n) x) :=
    inferInstanceAs (Qf (Qa ℝ (Fin n)))
  letI : Qi ℝ (Qb (𝓡 n) x) :=
    inferInstanceAs (Qi ℝ (Qa ℝ (Fin n)))
  letI : Qf
      (Qb (𝓡 n) (aFR e S t x)) :=
    inferInstanceAs (Qf (Qa ℝ (Fin n)))
  letI : Qi ℝ
      (Qb (𝓡 n) (aFR e S t x)) :=
    inferInstanceAs (Qi ℝ (Qa ℝ (Fin n)))
  have hsmooth : Ql (𝓡 n) (𝓡 n) ∞ (aFR e S t) :=
    fun y ↦ oNH e S G t y
  have sO := hsmooth.mdifferentiableAt (x := x) (by simp)
  have hincl : Qj (𝓡 n) (gI n)
      (Subtype.val : (S t.val).Point → F.Point)
      (aFR e S t x) :=
    (S t.val).aBh.mdifferentiableAt (x := aFR e S t x)
      (by simp)
  have hcomp := mfderiv_comp x hincl sO
  have hcomp' := congrArg (fun L => L u) hcomp
  have ag1 := G.abS_eq t x u
  have hval := (S t.val).dQ2 (aFR e S t x)
    (mfderiv (𝓡 n) (𝓡 n) (aFR e S t) x u)
  have ic3 :
      mfderiv (𝓡 n) (gI n)
          (Subtype.val : (S t.val).Point → F.Point)
          (aFR e S t x)
          (mfderiv (𝓡 n) (𝓡 n) (aFR e S t) x u) =
        mfderiv (𝓡 n) (gI n)
          (fun y : C ↦ e.tol9 (t, y)) x u := by
    rw [oNG e S t] at hcomp'
    change
      mfderiv (𝓡 n) (gI n) (fun y : C ↦ e.tol9 (t, y)) x u =
        mfderiv (𝓡 n) (gI n)
          (Subtype.val : (S t.val).Point → F.Point)
          (aFR e S t x)
          (mfderiv (𝓡 n) (𝓡 n) (aFR e S t) x u) at hcomp'
    exact hcomp'.symm
  apply Subtype.ext
  rw [hval]
  simpa [ag1] using ic3
theorem dnm
    (e : aFv F T C)
    (S : ∀ s : ℝ, aFQ F s)
    (G : aX3 e)
    (t : T.Point) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (aFR e S t) := by
  letI : Qe (Qa ℝ (Fin n)) (S t.val).Point :=
    (S t.val).chartedSpace
  letI : Qg (𝓡 n) ∞ (S t.val).Point := (S t.val).isManifold
  by_cases hC : Nonempty C
  · letI : Nonempty C := hC
    apply oNF
      (fun y ↦ oNH e S G t y)
    · intro a b hab
      have hval := congrArg (fun z : (S t.val).Point ↦ z.val) hab
      have hsp : e.tol9 (t, a) = e.tol9 (t, b) := by
        simpa [aFR] using hval
      exact congrArg Prod.snd (e.embedding.injective hsp)
    · intro y
      letI : Qf (Qb (𝓡 n) y) :=
        inferInstanceAs (Qf (Qa ℝ (Fin n)))
      letI : Qi ℝ (Qb (𝓡 n) y) :=
        inferInstanceAs (Qi ℝ (Qa ℝ (Fin n)))
      letI : Qf
          (Qb (𝓡 n) (aFR e S t y)) :=
        inferInstanceAs (Qf (Qa ℝ (Fin n)))
      letI : Qi ℝ
          (Qb (𝓡 n) (aFR e S t y)) :=
        inferInstanceAs (Qi ℝ (Qa ℝ (Fin n)))
      have hi : Function.Injective
          (mfderiv (𝓡 n) (𝓡 n) (aFR e S t) y) := by
        intro u v huv
        have aks :
            (S t.val).aoE (aFR e S t y)
                (mfderiv (𝓡 n) (𝓡 n) (aFR e S t) y u) =
              (S t.val).aoE (aFR e S t y)
                (mfderiv (𝓡 n) (𝓡 n) (aFR e S t) y v) :=
          congrArg
            (fun z : Qb (𝓡 n) (aFR e S t y) ↦
              (S t.val).aoE (aFR e S t y) z) huv
        have hG : G.abS t y u =
            G.abS t y v := by
          exact (eOL e S G t y u).symm.trans
            (aks.trans (eOL e S G t y v))
        exact (G.abS t y).injective hG
      letI : FiniteDimensional ℝ (Qb (𝓡 n) y) := by
        unfold TangentSpace
        exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.finiteDimensional_of_finite
      letI : FiniteDimensional ℝ
          (Qb (𝓡 n) (aFR e S t y)) := by
        unfold TangentSpace
        exact (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.finiteDimensional_of_finite
      have hfin : Module.finrank ℝ (Qb (𝓡 n) y) =
          Module.finrank ℝ
            (Qb (𝓡 n) (aFR e S t y)) := by
        unfold TangentSpace
        rfl
      exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hi⟩
  · intro y
    exact (hC ⟨y⟩).elim
theorem u38
    (e : aFv F T C)
    (S : ∀ s : ℝ, aFQ F s)
    (G : aX3 e)
    (t : T.Point) (x : C) (u v : Qb (𝓡 n) x)
    (azZ :
      (S t.val).aoE (aFR e S t x)
          (mfderiv (𝓡 n) (𝓡 n) (aFR e S t) x u) =
        G.abS t x u)
    (lkC :
      (S t.val).aoE (aFR e S t x)
          (mfderiv (𝓡 n) (𝓡 n) (aFR e S t) x v) =
        G.abS t x v) :
    (S t.val).abN.inner (aFR e S t x)
      (mfderiv (𝓡 n) (𝓡 n) (aFR e S t) x u)
      (mfderiv (𝓡 n) (𝓡 n) (aFR e S t) x v) =
      (G.metric t.val).inner x u v := by
  rw [(S t.val).ahN]
  rw [azZ, lkC]
  exact (G.ahN t x u v).symm
end
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {F : ald n X time I}
  {S : ∀ t : ℝ, aFQ F t}
structure aR5 (D : arj F S)
    (T : a83) : Prop where
  u4d : ∀ (C : Type v) [Qc C]
    [Qe (Qa ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C]
    (K : mO) (e : aFv F (T.interval K) C),
    Nonempty (aX3 e)
  ic2 : ∀ (C : Type v) [Qc C]
    [Qe (Qa ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C]
    (K : mO) (e : aFv F (T.interval K) C)
    (G : aX3 e),
    Nonempty (a82 G.metric)
  fge : ∀ (C : Type v) [Qc C]
    [Qe (Qa ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C]
    (K : mO) (e : aFv F (T.interval K) C)
    (G : aX3 e) (c : a82 G.metric),
    c0J D G c
  oND : ∀ (C : Type v) [Qc C]
    [Qe (Qa ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C]
    (K : mO) (e : auf F (T.interval K) C)
    (G : aPa e), ∀ (t : (T.interval K).Point) (x : C),
      aRh G.toaX3 t x = 0
  jAy : ∀ (C : Type v) [Qc C]
    [Qe (Qa ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C]
    (K : mO) (e : auf F (T.interval K) C)
    (G : aPa e) (c : a82 G.metric),
    esN D (Set.range e.tol9) ↔
      eOK G.metric c K
  gxi : ∀ (C : Type v) [Qc C]
    [Qe (Qa ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C]
    (K : mO) (e : auf F (T.interval K) C)
    (G : aPa e),
    esN D (Set.range e.tol9) →
      Nonempty (aZN D e G)
  oNE : a0G D →
    ∀ (C : Type v) [Qc C]
      [Qe (Qa ℝ (Fin n)) C] [Qg (𝓡 n) ∞ C]
      (K : mO) (e : auf F (T.interval K) C),
      ∃ G : aPa e, Nonempty (aZN D e G)
  lkB : ∀ (B : Type u) (C : B → Type v)
    [∀ b, Qc (C b)]
    [∀ b, Qe (Qa ℝ (Fin n)) (C b)]
    [∀ b, Qg (𝓡 n) ∞ (C b)]
    (K : B → mO)
    (e : ∀ b, auf F (T.interval (K b)) (C b))
    (G : ∀ b, aPa (e b))
    (c : ∀ b, a82 (G b).metric),
    (∀ p : F.Point, ∃ b, ∃ q : (T.interval (K b)).Point × C b,
      (e b).tol9 q = p) →
    (∀ b, eOK (G b).metric (c b) (K b)) →
      a0G D
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO}
def b1B
    (G : wN n X time I)
    (T : ℝ) (x : G.Point) : Set (G.Horizontal x × ℝ) :=
  {z | 0 ≤ z.2 ∧ T - z.2 ^ 2 ∈ I.domain}
noncomputable def dof
    (G : wN n X time I)
    {x : G.Point}
    (gamma : G.Horizontal x → ℝ → G.Point) (s : ℝ)
    (Z : G.Horizontal x) :
    G.Horizontal x →L[ℝ] Qb (gI n) (gamma Z s) :=
  letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  mfderiv (𝓘(ℝ, G.Horizontal x)) (gI n)
    (fun V : G.Horizontal x => gamma V s) Z
def et6
    (G : wN n X time I)
    {x : G.Point}
    (gamma : G.Horizontal x → ℝ → G.Point)
    (D : Set (G.Horizontal x × ℝ)) : Prop :=
  letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  Qd ((𝓘(ℝ, G.Horizontal x)).prod (𝓘(ℝ, ℝ)))
    (gI n) ∞ (fun z => gamma z.1 z.2) D
def jEA
    (G : wN n X time I)
    {T : ℝ} {x : G.Point} {τ : ℝ}
    (f : G.Horizontal x → (G.slices (T - τ)).Point)
    (U : Set (G.Horizontal x)) : Prop :=
  letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  Qd (𝓘(ℝ, G.Horizontal x)) (𝓡 n) ∞ f U
def ltK
    (G : wN n X time I)
    {T : ℝ} {x : G.Point} {τ : ℝ}
    (f : (G.slices (T - τ)).Point → G.Horizontal x)
    (V : Set (G.slices (T - τ)).Point) : Prop :=
  letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  Qd (𝓡 n) (𝓘(ℝ, G.Horizontal x)) ∞ f V
noncomputable def ltL
    (G : wN n X time I)
    {T : ℝ} {x : G.Point} {τ : ℝ}
    (f : G.Horizontal x → (G.slices (T - τ)).Point)
    (Z : G.Horizontal x) :
    G.Horizontal x →L[ℝ] Qb (𝓡 n) (f Z) :=
  letI : Bundle.RiemannianBundle (G.Horizontal : G.Point → Type _) :=
    ⟨G.e9.q8.toRiemannianMetric⟩
  mfderiv (𝓘(ℝ, G.Horizontal x)) (𝓡 n) f Z
structure aIj
    (G : wN n X time I)
    (T τ : ℝ) (x y : G.Point) (Z : G.Horizontal x) where
  path : zH G T 0 τ x y
  adZ : agU G path
  extension : ahK G adZ.curve
    (nU 0 τ) adZ.zP
  euler : ∀ s ∈ nU 0 τ, ∀ W,
    aCy G adZ extension s W = 0
  bSZ : ∃ h : adZ.curve 0 = x,
    h ▸ adZ.zP 0 = (2 : ℝ) • Z
structure acB
    (G : wN n X time I)
    (T : ℝ) (x : G.Point) where
  a0H : G.e9.rW x = T
  domain : Set (G.Horizontal x × ℝ)
  cII : domain ⊆ b1B G T x
  d8W : ∀ z ∈ domain, ∃ U : Set (G.Horizontal x × ℝ),
    IsOpen U ∧ z ∈ U ∧ U ∩ b1B G T x ⊆ domain
  bkW : ∀ Z : G.Horizontal x, (Z, 0) ∈ domain
  gamma : G.Horizontal x → ℝ → G.Point
  bfQ : ∀ Z, gamma Z 0 = x
  dCi : et6 G gamma domain
  fPN : Qk
    (fun z : G.Horizontal x × ℝ => gamma z.1 z.2) domain
  clock : ∀ Z s, (Z, s) ∈ domain →
    G.e9.rW (gamma Z s) = T - s ^ 2
  path : ∀ Z s, (Z, s) ∈ domain → 0 < s →
    zH G T 0 (s ^ 2) x (gamma Z s)
  cH8 : ∀ Z s hs hpos τ, τ ∈ Set.Icc 0 (s ^ 2) →
    (path Z s hs hpos).curve τ = gamma Z (Real.sqrt τ)
  jEE : ∀ Z s hs hpos,
    ahK G (path Z s hs hpos).curve
      (Set.Ioo 0 (s ^ 2)) (path Z s hs hpos).zP
  ltM : ∀ Z s hs hpos,
    b6c G (path Z s hs hpos)
      (jEE Z s hs hpos)
  dnr : ∀ Z s, 0 < s →
    ((Z, s) ∈ domain ↔
      ∃ y : G.Point, Nonempty (aIj G T (s ^ 2) x y Z))
  gzA : ∀ Z s (_hpos : 0 < s) (y : G.Point)
    (P : aIj G T (s ^ 2) x y Z),
    Set.EqOn P.path.curve (fun τ => gamma Z (Real.sqrt τ)) (Set.Icc 0 (s ^ 2))
  adZ : ∀ Z s hs hpos,
    agU G (path Z s hs hpos)
  c0O : ∀ Z s hs hpos,
    ahK G (adZ Z s hs hpos).curve
      (nU 0 (s ^ 2))
      (adZ Z s hs hpos).zP
  da5 : ∀ Z s hs hpos,
    ∀ r ∈ nU 0 (s ^ 2), ∀ W,
      aCy G (adZ Z s hs hpos)
        (c0O Z s hs hpos) r W = 0
  eO0 : ∀ Z s hs hpos,
    ∃ h : (adZ Z s hs hpos).curve 0 = x,
      h ▸ (adZ Z s hs hpos).zP 0 = (2 : ℝ) • Z
  action : G.Horizontal x → ℝ → ℝ
  bPp : ∀ Z s (hs : (Z, s) ∈ domain) (hpos : 0 < s),
    action Z s = ag5 G (path Z s hs hpos)
  ltN : ∀ Z s (hs : (Z, s) ∈ domain) (hpos : 0 < s),
    ajV (path Z s hs hpos) →
      action Z s = aMx G T 0 (s ^ 2) x (gamma Z s)
  d8X : ∀ Z s (hs : (Z, s) ∈ domain) (hpos : 0 < s),
    let R := adZ Z s hs hpos
    Jg (fun r : ℝ => action Z r)
      ((1 / 2 : ℝ) * G.e9.q8.inner (R.curve s)
          (R.zP s) (R.zP s) +
        2 * s ^ 2 * afA G.wC (R.curve s))
      {r | (Z, r) ∈ domain} s
  bmG : G.Horizontal x → ℝ → ℝ
  c0M : ∀ Z s (_hs : (Z, s) ∈ domain) (_hpos : 0 < s),
    bmG Z s = action Z s / (2 * s)
  fNx : ∀ Z s (hs : (Z, s) ∈ domain) (hpos : 0 < s),
    ajV (path Z s hs hpos) →
      bmG Z s = aQx G T 0 (s ^ 2) x (gamma Z s)
  doj : ∀ Z s (hs : (Z, s) ∈ domain) (hpos : 0 < s),
    ∃ h : (adZ Z s hs hpos).curve 0 = x,
      h ▸ mfderivWithin (𝓘(ℝ, ℝ)) (gI n)
          (adZ Z s hs hpos).curve (nU 0 (s ^ 2))
          0 (1 : ℝ) =
        (2 : ℝ) • (Z : Qb (gI n) x)
  differential : ∀ Z s (_hs : (Z, s) ∈ domain),
    G.Horizontal x →L[ℝ] G.Horizontal (gamma Z s)
  ltO : ∀ Z s (_hs : (Z, s) ∈ domain),
    G.Horizontal x →L[ℝ] Qb (gI n) (gamma Z s)
  vw3 : ∀ Z s (hs : (Z, s) ∈ domain),
      ltO Z s hs =
        dof G gamma s Z
  d8Y : ∀ Z s (hs : (Z, s) ∈ domain) W,
    (differential Z s hs W).val =
      dof G gamma s Z W
  vw4 : ∀ Z s (hs : (Z, s) ∈ domain) W,
    (differential Z s hs W).val = ltO Z s hs W
  vw5 : ∀ Z s (hs : (Z, s) ∈ domain)
    (hpos : 0 < s) (W : G.Horizontal x),
    ∃ Q : cbg G (adZ Z s hs hpos).curve
      (nU 0 (s ^ 2)),
      ∃ hEq : (adZ Z s hs hpos).curve s = gamma Z s,
        differential Z s hs W = hEq ▸ Q.field s
  gzx : ∀ Z s hs hpos (W : G.Horizontal x),
    {Q : cbg G (adZ Z s hs hpos).curve
        (nU 0 (s ^ 2)) //
      Q.field 0 = 0 ∧ ∃ hEq : (adZ Z s hs hpos).curve 0 = x,
        hEq ▸ bjg Q 0 = (2 : ℝ) • W}
  oXF : ∀ Z s hs hpos (W : G.Horizontal x),
    ∀ r ∈ nU 0 (s ^ 2), ∀ V,
      bAC G (adZ Z s hs hpos)
        (gzx Z s hs hpos W).1 r V = 0
  vw6 : ∀ Z s hs hpos (W : G.Horizontal x),
    ∃ hEq : (adZ Z s hs hpos).curve s = gamma Z s,
      differential Z s hs W = hEq ▸ ((gzx Z s hs hpos W).1).field s
  vw7 : ∀ Z s hs hpos (W : G.Horizontal x),
    ((gzx Z s hs hpos W).1).field 0 = 0
  vw8 : ∀ Z s hs hpos (W : G.Horizontal x),
    ∃ hEq : (adZ Z s hs hpos).curve 0 = x,
      hEq ▸ bjg (gzx Z s hs hpos W).1 0 =
        (2 : ℝ) • W
  bIZ : ∀ Z, Set.OrdConnected {s | (Z, s) ∈ domain}
def caV
    (G : wN n X time I)
    (T τ : ℝ) (x : G.Point) (E : acB G T x)
    (Z : G.Horizontal x) : Prop :=
  (Z, Real.sqrt τ) ∈ E.domain ∧
    ∃ p : zH G T 0 τ x (E.gamma Z (Real.sqrt τ)),
      Set.EqOn p.curve (fun r => E.gamma Z (Real.sqrt r)) (Set.Icc 0 τ) ∧
      ajV p ∧
      ∀ q : zH G T 0 τ x (E.gamma Z (Real.sqrt τ)),
        ajV q → Set.EqOn q.curve p.curve (Set.Icc 0 τ)
def c1m
    (G : wN n X time I)
    (T τ : ℝ) (x : G.Point) (E : acB G T x)
    (Z : G.Horizontal x) : Prop :=
  ∃ hZ : (Z, Real.sqrt τ) ∈ E.domain,
    Function.Bijective (E.differential Z (Real.sqrt τ) hZ) ∧
    ∃ U : Set (G.Horizontal x), IsOpen U ∧ Z ∈ U ∧
      ∀ W ∈ U, caV G T τ x E W
structure alT
    (G : wN n X time I)
    (T τ : ℝ) (x : G.Point) (E : acB G T x) where
  ai5 : 0 < τ
  carrier : Set (G.Horizontal x)
  rO : IsOpen carrier
  awG : ∀ Z, Z ∈ carrier → (Z, Real.sqrt τ) ∈ E.domain
  av4 : G.Horizontal x → G.Point
  cgc : ∀ Z, Z ∈ carrier → av4 Z = E.gamma Z (Real.sqrt τ)
  bhl : ∀ Z, Z ∈ carrier →
    G.e9.rW (av4 Z) = T - τ
  ahe : G.Horizontal x → (G.slices (T - τ)).Point
  bPn : ∀ Z, Z ∈ carrier →
    (ahe Z).val = av4 Z
  eQt : ∀ Z (_hZ : Z ∈ carrier),
    G.Horizontal x →L[ℝ] G.Horizontal (av4 Z)
  ltv : ∀ Z (hZ : Z ∈ carrier),
    (cgc Z hZ) ▸ eQt Z hZ =
      E.differential Z (Real.sqrt τ) (awG Z hZ)
  ltw : ∀ Z (hZ : Z ∈ carrier),
    Function.Bijective (eQt Z hZ)
  oXn : Qk av4 carrier
  dQ8 : Qk ahe carrier
  jEz : jEA G ahe carrier
  ihT : ∀ Z (_hZ : Z ∈ carrier),
    ∃ U : Set (G.Horizontal x), ∃ V : Set (G.slices (T - τ)).Point,
      ∃ inv : (G.slices (T - τ)).Point → G.Horizontal x,
      IsOpen U ∧ IsOpen V ∧ Z ∈ U ∧ ahe Z ∈ V ∧
      U ⊆ carrier ∧ ahe '' U = V ∧
      Qk inv V ∧
      (∀ S : Set (G.Horizontal x), IsOpen S → S ⊆ U →
        IsOpen (ahe '' S)) ∧
      (∀ q ∈ V, inv q ∈ U) ∧
      jEA G ahe U ∧
      ltK G inv V ∧
      (∀ W, W ∈ U → inv (ahe W) = W) ∧
      (∀ q, q ∈ V → ahe (inv q) = q)
  ltx : ∀ Z (hZ : Z ∈ carrier) v,
    (bPn Z hZ) ▸
      ((G.slices (T - τ)).aoE (ahe Z)
        (ltL G ahe Z v)).val =
      (eQt Z hZ v).val
  c0L : ∀ Z (_hZ : Z ∈ carrier),
    ∃ p : zH G T 0 τ x (av4 Z),
      Set.EqOn p.curve (fun r => E.gamma Z (Real.sqrt r)) (Set.Icc 0 τ) ∧
      ajV p ∧
      (∀ q : zH G T 0 τ x (av4 Z),
        ajV q → Set.EqOn q.curve p.curve (Set.Icc 0 τ))
  oXo : ∀ Z (hZ : Z ∈ carrier),
    Function.Bijective (eQt Z hZ)
  bAB : ∀ Z, Z ∈ carrier ↔
    c1m G T τ x E Z
  lkJ : ∀ Z (_hZ : Z ∈ carrier),
    ∃ U : Set (G.Horizontal x),
      IsOpen U ∧ Z ∈ U ∧ U ⊆ carrier ∧
      ∀ W, W ∈ U →
        caV G T τ x E W
def fPL
    (G : wN n X time I)
    {T : ℝ} {x : G.Point} (E : acB G T x) :
    Set (G.Horizontal x × ℝ) :=
  {z | ∃ τ : ℝ, ∃ H : alT G T τ x E,
    0 < τ ∧ z.1 ∈ H.carrier ∧ z.2 = Real.sqrt τ}
def gzw {α : Type*} [Qc α]
    (A S : Set α) : Set α :=
  {z | z ∈ S ∧ ∃ U : Set α, IsOpen U ∧ z ∈ U ∧ U ∩ A ⊆ S}
def aFx
    (G : wN n X time I)
    {T : ℝ} {x : G.Point} (E : acB G T x) :
    Set (G.Horizontal x × ℝ) :=
  gzw (b1B G T x) (fPL G E)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {E : Type*} [Qf E] [Qi ℝ E]
theorem vFS {U : Set E} (hU : IsOpen U)
    {z₀ : E} (hz₀ : z₀ ∈ U) {a c s : ℝ} (has : a < s) (hsc : s ≤ c)
    (γ : E × ℝ → G.Point)
    (hγ : Qd ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ γ
      (U ×ˢ Icc a c)) :
    ∃ b : G.jN.index, ∃ V : Set E, IsOpen V ∧ z₀ ∈ V ∧ V ⊆ U ∧
      ∃ l r : ℝ, a < l ∧ l < s ∧ s ≤ r ∧ r ≤ c ∧ Icc l r ∈ 𝓝[Icc a c] s ∧
      ∃ β : E × ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
          G.jN.wA b,
        Qd ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ β
          (V ×ˢ Icc l r) ∧
        (∀ z ∈ V ×ˢ Icc l r, (G.jN.cylinder b).tol9 (β z) = γ z) ∧
        ∀ z ∈ V ×ˢ Icc l r, (β z).1.val = G.e9.rW (γ z) := by
  obtain ⟨b, N, lift, hN, hpN, hlift, hright, lB⟩ :=
    cbj G (γ (z₀, s))
  have iJ : γ ⁻¹' N ∈ 𝓝[U ×ˢ Icc a c] (z₀, s) :=
    (hγ.continuousOn (z₀, s) ⟨hz₀, has.le, hsc⟩).preimage_mem_nhdsWithin
      (hN.mem_nhds hpN)
  obtain ⟨V, hV, hzV, hVU, l, r, hal, hls, hsr, hrc, hmap, htime⟩ :=
    iid hU hz₀ has hsc iJ
  have hsub : V ×ˢ Icc l r ⊆ U ×ˢ Icc a c :=
    prod_mono hVU (Icc_subset_Icc hal.le hrc)
  exact ⟨b, V, hV, hzV, hVU, l, r, hal, hls, hsr, hrc, htime, lift ∘ γ,
    hlift.comp (hγ.mono hsub) hmap,
    fun z hz => hright (γ z) (hmap hz), fun z hz => lB (γ z) (hmap hz)⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
universe u v
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {P : Type v} (f : ℝ × P → G.Point) (j : G.jN.index)
  (lift : G.Point → (G.oZ.interval (G.jN.interval j)).Point ×
    G.jN.wA j) (χ : ℝ → ℝ) (d : P → Qa ℝ (Fin n))
theorem gz8 {z : ℝ × P}
    (hs : z.1 ∉ tsupport χ) : dbO f j lift χ d z = f z := by
  simp only [dbO, if_neg hs]
theorem oZz {z : ℝ × P}
    (hz : (G.jN.cylinder j).tol9 (lift (f z)) = f z) (hd : d z.2 = 0) :
    dbO f j lift χ d z = f z := by
  rw [gAm f j lift χ d hz]
  simp only [fQz, hd, smul_zero,
    TopologicalSpace.Opens.cIL, Prod.mk.eta, hz]
theorem oZy {z : ℝ × P}
    (hz : z.1 ∈ tsupport χ → (G.jN.cylinder j).tol9 (lift (f z)) = f z) :
    G.e9.rW (dbO f j lift χ d z) =
      G.e9.rW (f z) := by
  by_cases hs : z.1 ∈ tsupport χ
  · rw [gAm f j lift χ d (hz hs)]
    simp only [fQz, (G.jN.cylinder j).asE]
    exact ((G.jN.cylinder j).asE (lift (f z))).symm.trans
      (congrArg G.e9.rW (hz hs))
  · rw [gz8 f j lift χ d hs]
theorem vBZ {z : ℝ × P}
    (hz : (G.jN.cylinder j).tol9 (lift (f z)) = f z)
    (hχ : χ z.1 = 1) (y : G.jN.wA j)
    (hd : d z.2 = y.val - (lift (f z)).2.val) :
    dbO f j lift χ d z =
      (G.jN.cylinder j).tol9 ((lift (f z)).1, y) := by
  rw [gAm f j lift χ d hz]
  have hshift : (lift (f z)).2.val + χ z.1 • d z.2 ∈ G.jN.wA j := by
    rw [hχ, one_smul, hd, add_comm, sub_add_cancel]
    exact y.property
  have hpoint : (G.jN.wA j).bCZ (lift (f z)).2 (χ z.1 • d z.2) = y := by
    apply Subtype.ext
    rw [(G.jN.wA j).dCm hshift, hχ, one_smul, hd,
      add_comm, sub_add_cancel]
  simp only [fQz, hpoint]
variable [Qc P]
theorem oZw {C : Set ℝ} {U : Set P} {V : Set G.Point}
    (hC : Qq C) (hU : IsOpen U) (hf : Qk f (C ×ˢ U))
    (hlift : Qk lift V) (hχ : Continuous χ) (hd : Qk d U)
    (hsrc : ∀ z ∈ C ×ˢ U, z.1 ∈ tsupport χ → f z ∈ V)
    {p : P} (hp : p ∈ U) (hdp : d p = 0) :
    ∃ N : Set P, IsOpen N ∧ p ∈ N ∧ N ⊆ U ∧
      ∀ z ∈ C ×ˢ N, z.1 ∈ tsupport χ →
        (lift (f z)).2.val + χ z.1 • d z.2 ∈ G.jN.wA j := by
  let K := C ∩ tsupport χ
  have hK : Qq K := hC.inter_right (isClosed_tsupport χ)
  have hL : Qk (fun z : ℝ × P => lift (f z)) (K ×ˢ U) :=
    hlift.comp (hf.mono (fun _ hz => ⟨hz.1.1, hz.2⟩))
      (fun z hz => hsrc z ⟨hz.1.1, hz.2⟩ hz.1.2)
  let F := fun z : ℝ × P => (lift (f z)).2.val + χ z.1 • d z.2
  have hF : Qk F (K ×ˢ U) :=
    (continuous_subtype_val.comp_continuousOn hL.snd).add
      ((hχ.comp continuous_fst).continuousOn.smul
        (hd.comp continuousOn_snd (fun _ hz => hz.2)))
  have hcenter (s : ℝ) (_hs : s ∈ K) : F (s, p) ∈ G.jN.wA j := by
    simpa only [F, hdp, smul_zero, add_zero] using (lift (f (s, p))).2.property
  obtain ⟨N, hN, hpN, hNU, hshift⟩ := luH hK hU hF
    (G.jN.wA j).isOpen hp hcenter
  exact ⟨N, hN, hpN, hNU, fun z hz hs => hshift z.1 ⟨hz.1, hs⟩ z.2 hz.2⟩
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {E : Type*} [Qf E] [Qi ℝ E]
theorem o0A
    (b : G.jN.index)
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b)
    {U : Set E} (hU : IsOpen U) {z₀ : E} (hz₀ : z₀ ∈ U) {S : ℝ} (hS : 0 < S)
    (γ : E × ℝ → G.Point)
    (hγ : Qd ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ γ
      (U ×ˢ Icc 0 S))
    (hzero : ∀ A ∈ U, γ (A, 0) = (G.jN.cylinder b).tol9 (t₀, x₀)) :
    ∃ V : Set E, IsOpen V ∧ z₀ ∈ V ∧ V ⊆ U ∧ ∃ d : ℝ, 0 < d ∧ d ≤ S ∧
      ∃ β : E × ℝ → (G.oZ.interval (G.jN.interval b)).Point ×
          G.jN.wA b,
        Qd ((𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ))) (gI n) ∞ β (V ×ˢ Icc 0 d) ∧
        (∀ z ∈ V ×ˢ Icc 0 d, (G.jN.cylinder b).tol9 (β z) = γ z) ∧
        (∀ z ∈ V ×ˢ Icc 0 d, (β z).1.val = G.e9.rW (γ z)) ∧
        ∀ A ∈ V, β (A, 0) = (t₀, x₀) := by
  let h := G.jN.aHq b (t₀, x₀)
  have hz : γ (z₀, 0) ∈ h.localInverse.source := by
    rw [hzero z₀ hz₀]
    exact h.localInverse_mem_source
  have iJ : γ ⁻¹' h.localInverse.source ∈ 𝓝[U ×ˢ Icc 0 S] (z₀, 0) :=
    (hγ.continuousOn (z₀, 0) ⟨hz₀, le_rfl, hS.le⟩).preimage_mem_nhdsWithin
      (h.localInverse_open_source.mem_nhds hz)
  obtain ⟨V, hV, hzV, hVU, d, hd, hdS, hmap⟩ :=
    o0c hU hz₀ hS iJ
  refine ⟨V, hV, hzV, hVU, d, hd, hdS, h.localInverse ∘ γ,
    h.localInverse_contMDiffOn.comp
      (hγ.mono (prod_mono hVU (Icc_subset_Icc le_rfl hdS))) hmap, ?_, ?_, ?_⟩
  · intro z hz
    exact h.localInverse_right_inv (hmap hz)
  · intro z hz
    exact ((G.jN.cylinder b).asE (h.localInverse (γ z))).symm.trans
      (congrArg G.e9.rW (h.localInverse_right_inv (hmap hz)))
  · intro A hA
    change h.localInverse (γ (A, 0)) = (t₀, x₀)
    rw [hzero A (hVU hA)]
    exact h.localInverse_left_inv h.localInverse_mem_target
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point}
private theorem cIK {q r : G.Point} (h : q = r)
    (v : G.Horizontal q) :
    (show ahC n from (h ▸ v : G.Horizontal r).val) = v.val := by
  cases h
  rfl
private theorem vIP {q r : G.Point} (h : q = r)
    (v w : G.Horizontal q) :
    G.e9.q8.inner r (h ▸ v) (h ▸ w) =
      G.e9.q8.inner q v w := by
  cases h
  rfl
theorem o1F (p : zH G T τ₁ τ₂ x y)
    {t : ℝ} (ht : t ∈ Set.Ioo τ₁ τ₂) :
    (p.zP t).val =
      mfderiv (𝓘(ℝ, ℝ)) (gI n) p.curve t (1 : ℝ) +
        G.e9.ajt (p.curve t) := by
  rw [p.a5B t ht]
  simp [add_comm]
theorem vIQ
    (p q : zH G T τ₁ τ₂ x y)
    (h : Set.EqOn p.curve q.curve (Set.Ioo τ₁ τ₂)) :
    Set.EqOn (a0I G p) (a0I G q)
      (Set.Ioo τ₁ τ₂) := by
  intro t ht
  have hpoint := h ht
  have iJ : p.curve =ᶠ[𝓝 t] q.curve :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) h
  have hd := iJ.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := gI n)
  have hv : (show ahC n from (p.zP t).val) =
      (q.zP t).val := by
    rw [o1F p ht, o1F q ht, hd]
    rw [hpoint]
  have aev : hpoint ▸ p.zP t = q.zP t := by
    apply Subtype.ext
    exact (cIK hpoint (p.zP t)).trans hv
  have d7 := vIP hpoint
    (p.zP t) (p.zP t)
  rw [aev] at d7
  unfold a0I aD5
  rw [← d7, hpoint]
theorem et7 (p q : zH G T τ₁ τ₂ x y)
    (h : Set.EqOn p.curve q.curve (Set.Ioo τ₁ τ₂)) :
    ag5 G p = ag5 G q :=
  intervalIntegral.integral_congr_Ioo_of_le p.ad4.le
    (vIQ p q h)
theorem lwQ (p q : zH G T τ₁ τ₂ x y)
    (h : Set.EqOn p.curve q.curve (Set.Ioo τ₁ τ₂)) :
    ajV p ↔ ajV q := by
  unfold ajV
  rw [et7 p q h]
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped intervalIntegral
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point}
def iij (p : zH G T τ₁ τ₂ x y)
    (a b : ℝ) (ha : τ₁ ≤ a) (hab : a < b) (hb : b ≤ τ₂) :
    zH G T a b (p.curve a) (p.curve b) where
  akW := p.akW.trans ha
  ad4 := hab
  a0H := p.ay6 a ⟨ha, hab.le.trans hb⟩
  bhl := p.ay6 b ⟨ha.trans hab.le, hb⟩
  curve := p.curve
  aTy := rfl
  aQy := rfl
  ay6 := fun t ht => p.ay6 t ⟨ha.trans ht.1, ht.2.trans hb⟩
  bqM := p.bqM.mono
    (fun _ ht => ⟨ha.trans ht.1, ht.2.trans hb⟩)
  a2Y := p.a2Y.mono
    (fun _ ht => ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩)
  zP := p.zP
  a5B := fun t ht => p.a5B t
    ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
  a7U := p.a7U.mono_set (by
    rw [Set.uIcc_of_le hab.le, Set.uIcc_of_le p.ad4.le]
    exact fun _ ht => ⟨ha.trans ht.1, ht.2.trans hb⟩)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ c : ℝ} {x y : G.Point}
structure cIR (q : zH G T τ₁ τ₂ x y)
    (p : zH G T τ₁ c x (q.curve c)) where
  index : G.jN.index
  image : Set G.Point
  lxA : IsOpen image
  lift : G.Point → (G.oZ.interval (G.jN.interval index)).Point ×
    G.jN.wA index
  et9 : Qd (gI n) (gI n) ∞ lift image
  fQI : ∀ z ∈ image, (G.jN.cylinder index).tol9 (lift z) = z
  ijN : ∀ z ∈ image, (lift z).1.val = G.e9.rW z
  radius : ℝ
  radius_pos : 0 < radius
  c1x : τ₁ < c - radius
  eQ4 : c + radius < τ₂
  euo : Set (Qa ℝ (Fin n))
  o1C : Qq euo
  o1B : Convex ℝ euo
  dnt : euo ⊆ G.jN.wA index
  lxz : ∀ z ∈ image, (lift z).2.val ∈ euo
  fiG : ∀ s ∈ Icc (c - radius) c, p.curve s ∈ image
  d9j : ∀ s ∈ Icc (c - radius) (c + radius), q.curve s ∈ image
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace PoincareMT
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO}
variable {G : wN n X time I}
structure aoo
    (G : wN n X time I)
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    (p : zH G T τ₁ τ₂ x y)
    (R : agU G p) where
  family : ℝ → ℝ → G.Point
  dbK : ∀ u τ, G.Horizontal (family τ u)
  gzL : ∀ τ, family τ 0 = p.curve τ
  radius : ℝ
  radius_pos : 0 < radius
  afZ : Set ℝ := Set.Ioo (-radius) radius
  afZ_eq : afZ = Set.Ioo (-radius) radius
  afZ_nonempty : afZ.Nonempty
  fh9 : ∀ u ∈ afZ, ∀ τ ∈ Set.Icc τ₁ τ₂,
    G.e9.rW (family τ u) = T - τ
  fP4 : ∀ u ∈ afZ, ∀ τ ∈ Set.Ioo τ₁ τ₂,
    mfderiv (𝓘(ℝ, ℝ)) (gI n) (fun r => family r u) τ (1 : ℝ) =
      -G.e9.ajt (family τ u) + (dbK u τ).val
  wJ : ℝ → ℝ → G.Point
  awH : Set (ℝ × ℝ)
  aA2 : nU τ₁ τ₂ ×ˢ afZ ⊆ awH
  azM : Qd ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ)))
    (gI n) ∞ (fun z => wJ z.1 z.2) awH
  azL : ∀ s ∈ nU τ₁ τ₂,
    ∀ u ∈ afZ, wJ s u = family (s ^ 2) u
  a0M : ∀ s, wJ s 0 = R.curve s
  jE1 : ∀ s u, G.Horizontal (wJ s u)
  lux : ∀ s (hs : s ∈ nU τ₁ τ₂)
      u (hu : u ∈ afZ),
    jE1 s u =
      (azL s hs u hu).symm ▸ ((2 * s) • dbK u (s ^ 2))
  cms : Prop
  dbI : cms ↔
    (∀ u ∈ afZ, family τ₁ u = p.curve τ₁)
  iip : Prop
  fia : iip ↔
    (∀ u ∈ afZ, family τ₂ u = p.curve τ₂)
  a7U : ∀ u ∈ afZ,
    Qv
      (aD5 G (fun τ => family τ u) (dbK u))
      MeasureTheory.volume τ₁ τ₂
noncomputable def a5G
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    {p : zH G T τ₁ τ₂ x y}
    {R : agU G p}
    (V : aoo G (p := p) (R := R)) (u : ℝ) : ℝ :=
  ∫ τ in τ₁..τ₂,
    aD5 G (fun r => V.family r u) (V.dbK u) τ
noncomputable def axO
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    {p : zH G T τ₁ τ₂ x y}
    {R : agU G p}
    (V : aoo G (p := p) (R := R)) (s : ℝ) :
    G.Horizontal (R.curve s) :=
  (V.a0M s).symm ▸
    G.e9.aou (V.wJ s 0)
      (mfderiv (𝓘(ℝ, ℝ)) (gI n)
        (fun u => V.wJ s u) 0 (1 : ℝ))
noncomputable def cmw
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    {p : zH G T τ₁ τ₂ x y}
    {R : agU G p}
    (V : aoo G (p := p) (R := R)) (s u : ℝ) :
    G.Horizontal (V.wJ s u) :=
  G.e9.aou (V.wJ s u)
    (mfderiv (𝓘(ℝ, ℝ)) (gI n)
      (fun r => V.wJ s r) u (1 : ℝ))
structure a0L
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    {p : zH G T τ₁ τ₂ x y}
    {R : agU G p}
    (V : aoo G (p := p) (R := R)) where
  bXf : ahK G R.curve
    (nU τ₁ τ₂) R.zP
  aD9 : ahK G R.curve
    (nU τ₁ τ₂) (axO V)
  c1o : ∀ s ∈ nU τ₁ τ₂,
    ahK G (fun u => V.wJ s u) V.afZ
      (cmw V s)
noncomputable def d8Z
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    {p : zH G T τ₁ τ₂ x y}
    {R : agU G p}
    (V : aoo G (p := p) (R := R))
    (D : a0L V) (s : ℝ)
    (hs : s ∈ nU τ₁ τ₂) :
    G.Horizontal (R.curve s) :=
  (V.a0M s).symm ▸
    as7 G (fun u => V.wJ s u)
      V.afZ (cmw V s) (D.c1o s hs) 0
noncomputable def gzM
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    {p : zH G T τ₁ τ₂ x y}
    {R : agU G p}
    (V : aoo G (p := p) (R := R)) : ℝ :=
  G.e9.q8.inner (R.curve (Real.sqrt τ₂))
      (cAy R (Real.sqrt τ₂)) (axO V (Real.sqrt τ₂)) -
    G.e9.q8.inner (R.curve (Real.sqrt τ₁))
      (cAy R (Real.sqrt τ₁)) (axO V (Real.sqrt τ₁))
noncomputable def fP5
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    {p : zH G T τ₁ τ₂ x y}
    {R : agU G p}
    (V : aoo G (p := p) (R := R))
    (D : a0L V) : ℝ :=
  ∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
    -aCy G R D.bXf s (axO V s)
noncomputable def eQz
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    {p : zH G T τ₁ τ₂ x y}
    {R : agU G p}
    (V : aoo G (p := p) (R := R))
    (D : a0L V) : ℝ :=
  let h₂ : Real.sqrt τ₂ ∈ nU τ₁ τ₂ :=
    ⟨Real.sqrt_le_sqrt (le_of_lt p.ad4), le_rfl⟩
  let h₁ : Real.sqrt τ₁ ∈ nU τ₁ τ₂ :=
    ⟨le_rfl, Real.sqrt_le_sqrt (le_of_lt p.ad4)⟩
  G.e9.q8.inner (R.curve (Real.sqrt τ₂))
      (cAy R (Real.sqrt τ₂))
      (d8Z V D (Real.sqrt τ₂) h₂) -
    G.e9.q8.inner (R.curve (Real.sqrt τ₁))
      (cAy R (Real.sqrt τ₁))
      (d8Z V D (Real.sqrt τ₁) h₁)
noncomputable def dR2
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    {p : zH G T τ₁ τ₂ x y}
    {R : agU G p}
    (V : aoo G (p := p) (R := R))
    (D : a0L V) (s : ℝ) : ℝ :=
  let q := R.curve s
  let A := cAy R s
  let Y := axO V s
  let DY := as7 G R.curve
    (nU τ₁ τ₂) (axO V)
    D.aD9 s
  G.e9.q8.inner q DY DY +
    byg G.wC q Y A A Y +
    2 * s ^ 2 * dRY G q Y Y -
    4 * s * cA0 G q Y A Y +
    2 * s * cA0 G q A Y Y
noncomputable def ct7
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    {p : zH G T τ₁ τ₂ x y}
    {R : agU G p}
    (V : aoo G (p := p) (R := R))
    (D : a0L V) : ℝ :=
  ∫ s in Real.sqrt τ₁..Real.sqrt τ₂, dR2 V D s
def luv
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    {p : zH G T τ₁ τ₂ x y}
    {R : agU G p}
    (V : aoo G (p := p) (R := R))
    (D : a0L V) : Prop :=
  ∃ Q : cbg G R.curve
      (nU τ₁ τ₂),
    Q.field = axO V ∧
    HEq Q.extension D.aD9 ∧
    Q.field (Real.sqrt τ₁) = 0 ∧
    Q.field (Real.sqrt τ₂) = 0 ∧
    (∀ s ∈ nU τ₁ τ₂,
      ∀ W : G.Horizontal (R.curve s), bAC G R Q s W = 0)
def jE0
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    {p : zH G T τ₁ τ₂ x y}
    {R : agU G p}
    (V : aoo G (p := p) (R := R))
    (D : a0L V) : Prop :=
  Qs (a5G V)
    (gzM V + fP5 V D) 0
def iiq
    {T τ₁ τ₂ : ℝ} {x y : G.Point}
    {p : zH G T τ₁ τ₂ x y}
    {R : agU G p}
    (V : aoo G (p := p) (R := R))
    (D : a0L V) : Prop :=
  (∃ d₁ : ℝ,
    Qs (a5G V) d₁ 0 ∧
      d₁ = gzM V + fP5 V D) ∧
  (∃ d₂ : ℝ,
    Qs (fun u => deriv (fun v => a5G V v) u) d₂ 0 ∧
      d₂ = eQz V D + ct7 V D)
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
theorem vB4 (b : G.jN.index)
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b) (hnext : ∃ a ∈ I.domain, t₀.val < a) :
    ∃ a ∈ (G.jN.interval b).domain, t₀.val < a := by
  by_contra hnone
  have dmL : IsGreatest (G.jN.interval b).domain t₀.val := by
    refine ⟨t₀.property, ?_⟩
    intro a ha
    exact le_of_not_gt (fun hat => hnone ⟨a, ha, hat⟩)
  have lvu : (𝓡∂ 1).IsBoundaryPoint t₀ := by
    change t₀ ∈ (𝓡∂ 1).boundary (G.oZ.interval (G.jN.interval b)).Point
    rw [(G.oZ.interval (G.jN.interval b)).aBy]
    exact (Proofs.M11.iiV (G.jN.interval b) t₀.property).mpr
      (Or.inr dmL)
  have lvv : (gI n).IsBoundaryPoint (t₀, x₀) := by
    change (t₀, x₀) ∈ ((𝓡∂ 1).prod (𝓡 n)).boundary _
    rw [ModelWithCorners.boundary_prod]
    exact Or.inr ⟨lvu, mem_univ _⟩
  let p := (G.jN.cylinder b).tol9 (t₀, x₀)
  have bMe : (gI n).IsBoundaryPoint p :=
    ((G.jN.aHq b (t₀, x₀)).isBoundaryPoint_iff (by simp)).mp lvv
  have lB : G.e9.rW p = t₀.val := (G.jN.cylinder b).asE _
  have lvw : t₀.val ∈ I.domain :=
    (G.jN.cylinder b).adn t₀.property
  have dbF : t₀.val ∈ frontier I.domain := by
    change p ∈ (gI n).boundary G.Point at bMe
    rw [G.e9.aBy] at bMe
    exact lB ▸ bMe
  have asM : IsLeast I.domain t₀.val := by
    rcases (Proofs.M11.iiV I lvw).mp dbF with hmin | hmax
    · exact hmin
    · obtain ⟨a, ha, hat⟩ := hnext
      exact False.elim (not_lt_of_ge (hmax.2 ha) hat)
  have hopen := (G.jN.aHq b).isOpen_range
  have iJ : range (G.jN.cylinder b).tol9 ∈ 𝓝 p :=
    hopen.mem_nhds ⟨(t₀, x₀), rfl⟩
  have hconstant : G.e9.rW =ᶠ[𝓝 p] fun _ => t₀.val := by
    filter_upwards [iJ] with q hq
    obtain ⟨z, rfl⟩ := hq
    rw [(G.jN.cylinder b).asE]
    exact le_antisymm (dmL.2 z.1.property)
      (asM.2 ((G.jN.cylinder b).adn z.1.property))
  have hzero : mfderiv (gI n) (𝓘(ℝ, ℝ)) G.e9.rW p = 0 := by
    rw [hconstant.mfderiv_eq, mfderiv_const]
    rfl
  have hnorm := G.e9.ajt_normalized p
  change mfderiv (gI n) (𝓘(ℝ, ℝ)) G.e9.rW p
    (G.e9.ajt p) = 1 at hnorm
  rw [hzero] at hnorm
  exact (zero_ne_one : (0 : ℝ) ≠ 1) hnorm
theorem vB5 (b : G.jN.index)
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b) :
    (G.jN.interval b).domain ∈ 𝓝[I.domain] t₀.val :=
  vB6 (G.jN.interval b).ordConnected
    t₀.property (lvx b t₀ x₀) (vB4 b t₀ x₀)
theorem vB7 (b : G.jN.index)
    (t₀ : (G.oZ.interval (G.jN.interval b)).Point)
    (x₀ : G.jN.wA b) {T s : ℝ} {C : Set ℝ}
    (lB : T - s ^ 2 = t₀.val) (htime : ∀ r ∈ C, T - r ^ 2 ∈ I.domain) :
    {r | T - r ^ 2 ∈ (G.jN.interval b).domain} ∈ 𝓝[C] s := by
  have hc : Jd (fun r : ℝ => T - r ^ 2) C s :=
    (continuous_const.sub (continuous_id.pow 2)).continuousWithinAt
  have ht := hc.tendsto_nhdsWithin htime
  rw [lB] at ht
  exact ht.eventually (vB5 b t₀ x₀)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qc X] {time : X → ℝ}
  {I : mO} {G : wN n X time I}
  {T τ₁ τ₂ : ℝ} {x y : G.Point} (p : zH G T τ₁ τ₂ x y)
theorem vAc {s : ℝ} (hs : s ∈ Ioo τ₁ τ₂)
    (W : G.Horizontal (p.curve s)) :
    ∃ b : G.jN.index, ∃ U : Set G.Point,
      ∃ lift : G.Point → (G.oZ.interval (G.jN.interval b)).Point ×
        G.jN.wA b,
      IsOpen U ∧ p.curve s ∈ U ∧
      Qd (gI n) (gI n) ∞ lift U ∧
      (∀ q ∈ U, (G.jN.cylinder b).tol9 (lift q) = q) ∧
      ∃ η : ℝ → Qa ℝ (Fin n), Jf ℝ ∞ η ∧
        tsupport η ⊆ Ioo τ₁ τ₂ ∧ (∀ r ∈ tsupport η, p.curve r ∈ U) ∧
        ((G.jN.metric b).abS
          (lift (p.curve s)).1 (lift (p.curve s)).2 (η s)).val = W.val := by
  obtain ⟨b, U, lift, hU, hsU, hlift, hright, _⟩ := cbj G (p.curve s)
  let J := Ioo τ₁ τ₂ ∩ p.curve ⁻¹' U
  have hJ : IsOpen J := p.a2Y.continuousOn.isOpen_inter_preimage isOpen_Ioo hU
  obtain ⟨ζ, hζs, _, hζ, _, hζone⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hJ.mem_nhds ⟨hs, hsU⟩)
  have hW : ∃ v : G.Horizontal ((G.jN.cylinder b).tol9 (lift (p.curve s))),
      v.val = W.val := by
    rw [hright _ hsU]
    exact ⟨W, rfl⟩
  obtain ⟨v, hv⟩ := hW
  obtain ⟨w, hw⟩ := ((G.jN.metric b).abS
    (lift (p.curve s)).1 (lift (p.curve s)).2).surjective v
  refine ⟨b, U, lift, hU, hsU, hlift, hright, fun r => ζ r • w,
    hζ.smul contDiff_const, ?_, ?_, ?_⟩
  · intro r hr
    exact (hζs (tsupport_smul_subset_left ζ (fun _ => w) hr)).1
  · intro r hr
    exact (hζs (tsupport_smul_subset_left ζ (fun _ => w) hr)).2
  · have hvalue : (G.jN.metric b).abS
        (lift (p.curve s)).1 (lift (p.curve s)).2 (ζ s • w) = v := by
      rw [hζone, one_smul, hw]
    exact (congrArg Subtype.val hvalue).trans hv
end PoincareMT.k6
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace Poincare.bY.ad8
open PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {J : Set ℝ}
lemma jMQ
    (D : aO g) (hD : D.adt)
    (x : M) (a u v w : Qb (𝓡 n) x) :
    D.j7
        (fun y z ↦ akR D y (z 0) (z 1) (z 2)) x ![a, u, v, w] =
      D.j7 (D.j7 D.v9)
          x ![a, u, v, w] -
        D.j7 (D.j7 D.v9)
          x ![a, v, u, w] := by
  have hA := hD.2.2.1 2 D.v9 hD.2.1
  have hp : (fun y (z : Fin 3 → Qb (𝓡 n) y) ↦
      akR D y (z 0) (z 1) (z 2)) =
      (fun y z ↦ D.j7 D.v9 y z -
        D.j7 D.v9 y (z ∘ Equiv.swap 0 1)) := by
    funext y z
    have he : ![z 0, z 1, z 2] = z := by
      ext i
      fin_cases i <;> rfl
    have hs : ![z 1, z 0, z 2] = z ∘ Equiv.swap 0 1 := by
      ext i
      fin_cases i <;> simp [Equiv.swap_apply_def]
    simp only [akR, he, hs]
  rw [hp, D.cYN hA (hA.perm (Equiv.swap 0 1))]
  dsimp only
  rw [D.bpY (D.j7 D.v9)
    (Equiv.swap 0 1) x ![a, u, v, w]]
  congr 2
  ext i
  fin_cases i <;> simp [Equiv.swap_apply_def] <;> rfl
end Poincare.bY.ad8
end
section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Manifold ContDiff Bundle
open Matrix
namespace Poincare.bY.ad8
variable {I J : Type*} [Fintype I] [Fintype J]
lemma wyW
    (R : I → I → I → I → ℝ) (P : I → I → I → ℝ) (M : I → I → ℝ)
    (C : J → I → ℝ)
    (hQ : (Matrix.fromBlocks
      (fun ac bd : I × I => R ac.1 ac.2 bd.1 bd.2)
      (fun (ac : I × I) d => P ac.1 ac.2 d)
      (fun c (bd : I × I) => P bd.1 bd.2 c) M).PosSemidef) :
    (Matrix.fromBlocks
      (fun ac bd : J × J => ∑ a, ∑ b, ∑ c, ∑ d,
        C ac.1 a * C ac.2 b * R a b c d * C bd.1 c * C bd.2 d)
      (fun (ac : J × J) d => ∑ a, ∑ b, ∑ c,
        C ac.1 a * C ac.2 b * P a b c * C d c)
      (fun c (bd : J × J) => ∑ a, ∑ b, ∑ d,
        C bd.1 a * C bd.2 b * P a b d * C c d)
      (fun a b => ∑ c, ∑ d, C a c * M c d * C b d)).PosSemidef := by
  classical
  let B : Matrix ((J × J) ⊕ J) ((I × I) ⊕ I) ℝ :=
    Matrix.fromBlocks (fun ab cd => C ab.1 cd.1 * C ab.2 cd.2) 0 0 C
  have h := hQ.mul_mul_conjTranspose_same B
  have hsum (f : I → I → I → I → ℝ) :
      (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
    rw [Finset.sum_comm_cycle]
    apply Finset.sum_congr rfl
    intro c _
    exact Finset.sum_comm_cycle
  convert h using 1
  ext (ab | a) (cd | c)
  · simp only [Matrix.mul_apply, B, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.conjTranspose_apply, star_trivial, Matrix.zero_apply,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, Finset.sum_mul]
    rw [hsum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  · simp only [Matrix.mul_apply, B, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.conjTranspose_apply, star_trivial, Matrix.zero_apply,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
      Finset.sum_mul]
    rw [Finset.sum_comm_cycle]
  · simp only [Matrix.mul_apply, B, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.conjTranspose_apply, star_trivial, Matrix.zero_apply,
      zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  · simp only [Matrix.mul_apply, B, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.conjTranspose_apply, star_trivial, Matrix.zero_apply,
      zero_mul, mul_zero, Finset.sum_const_zero, zero_add, Finset.sum_mul]
    rw [Finset.sum_comm]
open PoincareMT
universe u
variable {n : ℕ} {N : Type u} [Qc N]
  [Qe (Qa ℝ (Fin n)) N] [Qg (𝓡 n) ∞ N]
lemma pl1 (g : RiemannianMetric n N)
    {T : r6 n N 2} (hT : vX T)
    (x : N) (u v : Qb (𝓡 n) x) :
    T x ![u, v] = ∑ a, ∑ b, g.inner x u (g.orthonormalBasis x a) *
      T x ![g.orthonormalBasis x a, g.orthonormalBasis x b] *
        g.inner x v (g.orthonormalBasis x b) := by
  have h₀ : T x ![u, v] = ∑ a, g.inner x u (g.orthonormalBasis x a) *
      T x ![g.orthonormalBasis x a, v] := by
    have he (q) : Function.update ![u, v] 0 q = ![q, v] := by
      ext i; fin_cases i <;> simp [Function.update]
    simpa only [he] using hT.dkJ g x ![u, v] 0 u
  have h₁ (w) : T x ![w, v] = ∑ b, g.inner x v (g.orthonormalBasis x b) *
      T x ![w, g.orthonormalBasis x b] := by
    have he (q) : Function.update ![w, v] 1 q = ![w, q] := by
      ext i; fin_cases i <;> simp [Function.update]
    simpa only [he] using hT.dkJ g x ![w, v] 1 v
  rw [h₀]
  simp_rw [h₁, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring
lemma pl2 (g : RiemannianMetric n N)
    {T : r6 n N 3} (hT : vX T)
    (x : N) (u v w : Qb (𝓡 n) x) :
    T x ![u, v, w] = ∑ a, ∑ b, ∑ c,
      g.inner x u (g.orthonormalBasis x a) * g.inner x v (g.orthonormalBasis x b) *
        T x ![g.orthonormalBasis x a, g.orthonormalBasis x b, g.orthonormalBasis x c] *
          g.inner x w (g.orthonormalBasis x c) := by
  have h₀ : T x ![u, v, w] = ∑ a, g.inner x u (g.orthonormalBasis x a) *
      T x ![g.orthonormalBasis x a, v, w] := by
    have he (q) : Function.update ![u, v, w] 0 q = ![q, v, w] := by
      ext i; fin_cases i <;> simp [Function.update]
    simpa only [he] using hT.dkJ g x ![u, v, w] 0 u
  have h₁ (q) : T x ![q, v, w] = ∑ b, g.inner x v (g.orthonormalBasis x b) *
      T x ![q, g.orthonormalBasis x b, w] := by
    have he (r) : Function.update ![q, v, w] 1 r = ![q, r, w] := by
      ext i; fin_cases i <;> simp [Function.update]
    simpa only [he] using hT.dkJ g x ![q, v, w] 1 v
  have h₂ (q r) : T x ![q, r, w] = ∑ c, g.inner x w (g.orthonormalBasis x c) *
      T x ![q, r, g.orthonormalBasis x c] := by
    have he (s) : Function.update ![q, r, w] 2 s = ![q, r, s] := by
      ext i; fin_cases i <;> simp [Function.update]
    simpa only [he] using hT.dkJ g x ![q, r, w] 2 w
  rw [h₀]
  simp_rw [h₁, h₂, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring
lemma pl3 (g : RiemannianMetric n N)
    {T : r6 n N 4} (hT : vX T)
    (x : N) (u v w z : Qb (𝓡 n) x) :
    T x ![u, v, w, z] = ∑ a, ∑ b, ∑ c, ∑ d,
      g.inner x u (g.orthonormalBasis x a) * g.inner x v (g.orthonormalBasis x b) *
        T x ![g.orthonormalBasis x a, g.orthonormalBasis x b,
          g.orthonormalBasis x c, g.orthonormalBasis x d] *
          g.inner x w (g.orthonormalBasis x c) * g.inner x z (g.orthonormalBasis x d) := by
  have h₀ : T x ![u, v, w, z] = ∑ a, g.inner x u (g.orthonormalBasis x a) *
      T x ![g.orthonormalBasis x a, v, w, z] := by
    have he (q) : Function.update ![u, v, w, z] 0 q = ![q, v, w, z] := by
      ext i; fin_cases i <;> simp [Function.update]
    simpa only [he] using hT.dkJ g x ![u, v, w, z] 0 u
  have h₁ (q) : T x ![q, v, w, z] = ∑ b, g.inner x v (g.orthonormalBasis x b) *
      T x ![q, g.orthonormalBasis x b, w, z] := by
    have he (r) : Function.update ![q, v, w, z] 1 r = ![q, r, w, z] := by
      ext i; fin_cases i <;> simp [Function.update]
    simpa only [he] using hT.dkJ g x ![q, v, w, z] 1 v
  have h₂ (q r) : T x ![q, r, w, z] = ∑ c, g.inner x w (g.orthonormalBasis x c) *
      T x ![q, r, g.orthonormalBasis x c, z] := by
    have he (s) : Function.update ![q, r, w, z] 2 s = ![q, r, s, z] := by
      ext i; fin_cases i <;> simp [Function.update]
    simpa only [he] using hT.dkJ g x ![q, r, w, z] 2 w
  have h₃ (q r s) : T x ![q, r, s, z] = ∑ d, g.inner x z (g.orthonormalBasis x d) *
      T x ![q, r, s, g.orthonormalBasis x d] := by
    have he (t) : Function.update ![q, r, s, z] 3 t = ![q, r, s, t] := by
      ext i; fin_cases i <;> simp [Function.update]
    simpa only [he] using hT.dkJ g x ![q, r, s, z] 3 z
  rw [h₀]
  simp_rw [h₁, h₂, h₃, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring
theorem lJk
    (g : RiemannianMetric n N)
    {R : r6 n N 4} {P : r6 n N 3}
    {B : r6 n N 2}
    (hR : vX R) (hP : vX P)
    (hB : vX B) (x : N)
    (hQ : (Matrix.fromBlocks
      (fun ac bd : Fin (Module.finrank ℝ (Qb (𝓡 n) x)) ×
          Fin (Module.finrank ℝ (Qb (𝓡 n) x)) =>
        R x ![g.orthonormalBasis x ac.1, g.orthonormalBasis x ac.2,
        g.orthonormalBasis x bd.1, g.orthonormalBasis x bd.2])
      (fun ac d => P x ![g.orthonormalBasis x ac.1, g.orthonormalBasis x ac.2,
        g.orthonormalBasis x d])
      (fun c bd => P x ![g.orthonormalBasis x bd.1, g.orthonormalBasis x bd.2,
        g.orthonormalBasis x c])
      (fun a b => B x ![g.orthonormalBasis x a, g.orthonormalBasis x b])).PosSemidef)
    (e : J → Qb (𝓡 n) x) :
    (Matrix.fromBlocks (fun ac bd : J × J => R x ![e ac.1, e ac.2, e bd.1, e bd.2])
      (fun ac d => P x ![e ac.1, e ac.2, e d])
      (fun c bd => P x ![e bd.1, e bd.2, e c])
      (fun a b => B x ![e a, e b])).PosSemidef := by
  have h := wyW
    (fun a b c d => R x ![g.orthonormalBasis x a, g.orthonormalBasis x b,
      g.orthonormalBasis x c, g.orthonormalBasis x d])
    (fun a b c => P x ![g.orthonormalBasis x a, g.orthonormalBasis x b,
      g.orthonormalBasis x c])
    (fun a b => B x ![g.orthonormalBasis x a, g.orthonormalBasis x b])
    (fun a b => g.inner x (e a) (g.orthonormalBasis x b)) hQ
  simpa only [← pl1 g hB, ← pl2 g hP,
    ← pl3 g hR] using h
end Poincare.bY.ad8
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle ENNReal
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M N : Type*}
  [Qc M] [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
  [Qc N] [Qe (Qa ℝ (Fin n)) N]
  [Qg (𝓡 n) ∞ N]
theorem eS1
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : M → N) {γ : ℝ → M} {C : ℝ} (hC : 0 ≤ C)
    (hγ : Ql 𝓘(ℝ, ℝ) (𝓡 n) 1 γ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, Qj (𝓡 n) (𝓡 n) f (γ t))
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : Qb (𝓡 n) (γ t),
      h.cV (f (γ t)) (mfderiv (𝓡 n) (𝓡 n) f (γ t) v) ≤
        C * g.cV (γ t) v) :
    h.pathELength (f ∘ γ) 0 1 ≤ ENNReal.ofReal C * g.pathELength γ 0 1 := by
  rw [aUb, aUb,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have dw3 : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (f ∘ γ) t 1 =
      mfderiv (𝓡 n) (𝓡 n) f (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) := by
    exact mfderiv_comp_apply t (hf t ht) (hγ.mdifferentiable (by simp) t) 1
  exact (ENNReal.ofReal_le_ofReal (by rw [dw3]; exact hbound t ht _)).trans_eq
    (ENNReal.ofReal_mul hC)
theorem eSj
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (f : M → N) (p : M) {r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    (hf : ∀ z ∈ g.ball p (3 * r), Qn (𝓡 n) (𝓡 n) 1 f z)
    (hbound : ∀ z ∈ g.ball p (3 * r), ∀ v : Qb (𝓡 n) z,
      h.cV (f z) (mfderiv (𝓡 n) (𝓡 n) f z v) ≤ C * g.cV z v)
    {x y : M} (hx : x ∈ g.ball p r) (hy : y ∈ g.ball p r) :
    h.edist (f x) (f y) ≤ ENNReal.ofReal C * g.edist x y := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hxy : g.edist x y < ENNReal.ofReal (2 * r) := by
    calc
      g.edist x y ≤ g.edist x p + g.edist p y := Manifold.riemannianEDist_triangle
      _ < ENNReal.ofReal r + ENNReal.ofReal r :=
        ENNReal.add_lt_add (by simpa [ball, edist, Manifold.riemannianEDist_comm] using hx) hy
      _ = ENNReal.ofReal (2 * r) := by
        rw [← ENNReal.ofReal_add hr.le hr.le]
        congr 1
        ring
  have hdiv : h.edist (f x) (f y) / ENNReal.ofReal C ≤ g.edist x y := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro b hb
    obtain ⟨γ, hγ0, hγ1, hγ, uj, _⟩ :=
      Manifold.exists_lt_locally_constant_of_riemannianEDist_lt (lt_min hb hxy)
        (zero_lt_one : (0 : ℝ) < 1)
    have hball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ g.ball p (3 * r) := by
      intro t ht
      have hxt : g.edist x (γ t) < ENNReal.ofReal (2 * r) := by
        exact ((Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn hγ0 rfl ht.1).trans
          (Manifold.pathELength_mono le_rfl ht.2)).trans_lt
          (uj.trans_le (min_le_right _ _))
      calc
        g.edist p (γ t) ≤ g.edist p x + g.edist x (γ t) :=
          Manifold.riemannianEDist_triangle
        _ < ENNReal.ofReal r + ENNReal.ofReal (2 * r) := ENNReal.add_lt_add hx hxt
        _ = ENNReal.ofReal (3 * r) := by
          rw [← ENNReal.ofReal_add hr.le (by positivity : 0 ≤ 2 * r)]
          congr 1
          ring
    have eOV := g.eS1 h f hC.le hγ
      (fun t ht => (hf _ (hball t ht)).mdifferentiableAt (by simp))
      (fun t ht => hbound _ (hball t ht))
    have hsmooth : Qd 𝓘(ℝ, ℝ) (𝓡 n) 1 (f ∘ γ) (Icc 0 1) := by
      intro t ht
      exact ((hf _ (hball t ht)).comp t hγ.contMDiffAt).contMDiffWithinAt
    have hdist : h.edist (f x) (f y) ≤ h.pathELength (f ∘ γ) 0 1 := by
      let : Bundle.RiemannianBundle (Qb (𝓡 n) : N → Type _) :=
        ⟨h.toRiemannianMetric⟩
      exact Manifold.riemannianEDist_le_pathELength hsmooth
        (congrArg f hγ0) (congrArg f hγ1) zero_le_one
    apply (ENNReal.div_le_iff (ne_of_gt (ENNReal.ofReal_pos.mpr hC))
      ENNReal.ofReal_ne_top).mpr
    calc
      h.edist (f x) (f y) ≤ ENNReal.ofReal C * g.pathELength γ 0 1 :=
        hdist.trans eOV
      _ ≤ b * ENNReal.ofReal C := by
        rw [mul_comm b]
        exact mul_le_mul_right (uj.le.trans (min_le_left _ _)) _
  simpa only [mul_comm] using (ENNReal.div_le_iff
    (ne_of_gt (ENNReal.ofReal_pos.mpr hC)) ENNReal.ofReal_ne_top).mp hdiv
theorem ww3
    (g : RiemannianMetric n M) (h : RiemannianMetric n N) (f : M → N)
    {x : M} {δ : ℝ}
    (lZ : ∀ u : Qb (𝓡 n) x, g.cV x u ≤ 1 →
      |h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x u) -
        g.inner x u u| ≤ δ) (v : Qb (𝓡 n) x) :
    |h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x v) -
      g.inner x v v| ≤ δ * g.inner x v v := by
  by_cases hv : v = 0
  · subst v
    simp
  let a := g.cV x v
  have ha : 0 < a := Real.sqrt_pos.mpr (g.pos x v hv)
  have ha2 : a ^ 2 = g.inner x v v := Real.sq_sqrt (g.pos x v hv).le
  let u : Qb (𝓡 n) x := a⁻¹ • v
  have hu : g.cV x u = 1 := by
    simp only [u, cV, map_smul, smul_apply, smul_eq_mul]
    rw [show a⁻¹ * (a⁻¹ * g.inner x v v) = 1 by rw [← ha2]; field_simp]
    exact Real.sqrt_one
  have hvu : a • u = v := by simp [u, smul_smul, ha.ne']
  have hc := mul_le_mul_of_nonneg_left (lZ u hu.le) (sq_nonneg a)
  have hid :
      |h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x v) -
        g.inner x v v| = a ^ 2 *
      |h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x u) -
        g.inner x u u| := by
    conv_lhs => rw [← hvu]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [show a * (a * h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)
        (mfderiv (𝓡 n) (𝓡 n) f x u)) - a * (a * g.inner x u u) =
      a ^ 2 * (h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)
        (mfderiv (𝓡 n) (𝓡 n) f x u) - g.inner x u u) by ring,
      abs_mul, abs_of_nonneg (sq_nonneg a)]
  rw [hid]
  simpa only [ha2, mul_comm] using hc
theorem jMc
    (g : RiemannianMetric n M) (h : RiemannianMetric n N) (f : M → N)
    {x : M} {C : ℝ} (hC : 1 < C)
    (lZ : ∀ u : Qb (𝓡 n) x, g.cV x u ≤ 1 →
      |h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x u) (mfderiv (𝓡 n) (𝓡 n) f x u) -
        g.inner x u u| ≤ (C - 1) / C) (v : Qb (𝓡 n) x) :
    h.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) ≤ C * g.cV x v ∧
      g.cV x v ≤ C * h.cV (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) := by
  have hC0 : 0 < C := zero_lt_one.trans hC
  have hC2 : C ≤ C ^ 2 := by nlinarith
  let A := g.inner x v v
  let B := h.inner (f x) (mfderiv (𝓡 n) (𝓡 n) f x v) (mfderiv (𝓡 n) (𝓡 n) f x v)
  have hA : 0 ≤ A := by
    by_cases hv : v = 0
    · simp [A, hv]
    · exact (g.pos x v hv).le
  have hB : 0 ≤ B := by
    by_cases hv : mfderiv (𝓡 n) (𝓡 n) f x v = 0
    · simp [B, hv]
    · exact (h.pos _ _ hv).le
  have zL := abs_le.mp (g.ww3 h f lZ v)
  change -((C - 1) / C * A) ≤ B - A ∧ B - A ≤ (C - 1) / C * A at zL
  have hδ : C * ((C - 1) / C) = C - 1 := by field_simp
  have hδC : 1 + (C - 1) / C ≤ C := by
    apply (le_sub_iff_add_le').mp
    apply (div_le_iff₀ hC0).mpr
    nlinarith [sq_nonneg (C - 1)]
  have hBA : B ≤ C * A := by
    have hm := mul_le_mul_of_nonneg_right hδC hA
    nlinarith [zL.2]
  have hAB : A ≤ C * B := by
    have hm := mul_le_mul_of_nonneg_left zL.1 hC0.le
    have heq : C * ((C - 1) / C * A) = (C - 1) * A := by rw [← mul_assoc, hδ]
    nlinarith
  have ww4 := hBA.trans (mul_le_mul_of_nonneg_right hC2 hA)
  have ww5 := hAB.trans (mul_le_mul_of_nonneg_right hC2 hB)
  constructor
  · have hh := Real.sqrt_le_sqrt ww4
    rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC0.le] at hh
    exact hh
  · have hh := Real.sqrt_le_sqrt ww5
    rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC0.le] at hh
    exact hh
end PoincareMT.RiemannianMetric
namespace PoincareMT.aNa
variable {n : ℕ} {T' T : ℝ} {L C : d5 n}
  {F : anZ n T' T L} {G : anZ n T' T C} {U : Set L.carrier}
theorem gD3
    (e : aNa F G (Ioo T' T ×ˢ U))
    {s : ℝ} (hs : s ∈ Ioo T' T) {x : L.carrier} (hx : x ∈ U) :
    (e.inverse (s, (e.toFun (s, x)).2)).2 = x := by
  have hp : e.toFun (s, x) = (s, (e.toFun (s, x)).2) :=
    Prod.ext (e.bv0 s x) rfl
  have hh := e.tA (s, x) ⟨hs, hx⟩
  rw [hp] at hh
  exact congrArg Prod.snd hh
theorem plm
    (e : aNa F G (Ioo T' T ×ˢ U))
    (hU : @IsOpen L.carrier L.topologicalSpace U)
    {s : ℝ} (hs : s ∈ Ioo T' T) {x : L.carrier} (hx : x ∈ U) :
    letI : Qc L.carrier := L.topologicalSpace
    letI : Qe (Qa ℝ (Fin n)) L.carrier := L.chartedSpace
    letI : Qg (𝓡 n) ∞ L.carrier := L.isManifold
    letI : Qc C.carrier := C.topologicalSpace
    letI : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
    letI : Qg (𝓡 n) ∞ C.carrier := C.isManifold
    ∀ v : Qb (𝓡 n) x,
      mfderiv (𝓡 n) (𝓡 n) (fun y => (e.inverse (s, y)).2) (e.toFun (s, x)).2
        (mfderiv (𝓡 n) (𝓡 n) (fun y => (e.toFun (s, y)).2) x v) = v := by
  let : Qc L.carrier := L.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) L.carrier := L.chartedSpace
  let : Qg (𝓡 n) ∞ L.carrier := L.isManifold
  let : Qc C.carrier := C.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) C.carrier := C.chartedSpace
  let : Qg (𝓡 n) ∞ C.carrier := C.isManifold
  let f := fun y => (e.toFun (s, y)).2
  let inv := fun y => (e.inverse (s, y)).2
  have heq : (inv ∘ f) =ᶠ[𝓝 x] id := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact e.gD3 hs hy
  have hcomp := mfderiv_comp x
    ((e.cBx hU hs hx).mdifferentiableAt (by simp))
    ((e.aVQ hU hs hx).mdifferentiableAt (by simp))
  have hid := heq.mfderiv_eq (I := 𝓡 n) (I' := 𝓡 n)
  rw [hcomp, mfderiv_id] at hid
  intro v
  exact congrArg (fun A => A v) hid
end PoincareMT.aNa
namespace PoincareMT.adL
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {T' T : ℝ} {S : auw n T' T}
theorem lI3
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    (hcover : ∀ A : ℝ, 0 < A → ∃ j : ℕ, ∀ᶠ k in atTop,
      (S.flow (G.subsequence k)).azx A ⊆
        (fun x => ((G.embedding k).toFun (0, x)).2) '' G.exhaustion j)
    {A C : ℝ} (hA : 0 < A) (hC : 1 < C) (hC2 : C < 2) :
    ∀ᶠ k in atTop, ∀ x ∈ (S.flow (G.subsequence k)).azx A,
      ∀ y ∈ (S.flow (G.subsequence k)).azx A,
      let dL := G.f9.bck (G.m4.w9 0)
      let dS := (S.carrier (G.subsequence k)).bck
        ((S.flow (G.subsequence k)).w9 0)
      let inv := fun z => ((G.embedding k).inverse (0, z)).2
      dL.edist (inv x) (inv y) ≤ ENNReal.ofReal C * dS.edist x y ∧
        dS.edist x y ≤ ENNReal.ofReal C * dL.edist (inv x) (inv y) := by
  let : Qc G.f9.carrier := G.f9.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  let : Qg (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  have hC0 : 0 < C := zero_lt_one.trans hC
  obtain ⟨j, hj⟩ := hcover (3 * A) (by positivity)
  let K := closure (G.exhaustion j) ∪ closure (G.m4.azx (6 * A))
  have hK : Qq K := (G.aWt j).union
    (G.lI4 hT hcover (6 * A) (by positivity))
  obtain ⟨l, hl⟩ := G.aoZ hK
  obtain ⟨N, hlN, hN⟩ := G.b12 l K {0} hK hl
    isCompact_singleton (singleton_subset_iff.mpr hT) ((C - 1) / C)
    (div_pos (sub_pos.mpr hC) hC0)
  filter_upwards [hj, eventually_ge_atTop N, eventually_ge_atTop j] with k bqR hkN hkj
  let Q := S.carrier (G.subsequence k)
  let : Qc Q.carrier := Q.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) Q.carrier := Q.chartedSpace
  let : Qg (𝓡 n) ∞ Q.carrier := Q.isManifold
  let gL := G.m4.w9 0
  let gS := (S.flow (G.subsequence k)).w9 0
  let pL := G.m4.base
  let pS := (S.flow (G.subsequence k)).base
  let f := fun z => ((G.embedding k).toFun (0, z)).2
  let inv := fun z => ((G.embedding k).inverse (0, z)).2
  have dnV : K ⊆ G.exhaustion k := hl.trans (G.auQ (hlN.trans hkN))
  have hleft (z : G.f9.carrier) (hz : z ∈ G.exhaustion k) : inv (f z) = z :=
    (G.embedding k).gD3 hT hz
  have hnorm (z : G.f9.carrier) (hz : z ∈ K)
      (v : Qb (𝓡 n) z) :
      gS.cV (f z) (mfderiv (𝓡 n) (𝓡 n) f z v) ≤ C * gL.cV z v ∧
        gL.cV z v ≤ C * gS.cV (f z) (mfderiv (𝓡 n) (𝓡 n) f z v) := by
    apply gL.jMc gS f hC
    intro u hu
    exact (hN k hkN 0 (mem_singleton 0) z hz u u hu hu).le
  have d5t : ∀ z ∈ gS.ball pS (3 * A),
      Qn (𝓡 n) (𝓡 n) 1 inv z := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := bqR hz
    exact ((G.embedding k).cBx (G.ae9 k) hT
      (G.auQ hkj hw)).of_le (by simp)
  have eS2 : ∀ z ∈ gS.ball pS (3 * A), ∀ v : Qb (𝓡 n) z,
      gL.cV (inv z) (mfderiv (𝓡 n) (𝓡 n) inv z v) ≤ C * gS.cV z v := by
    intro z hz v
    obtain ⟨w, hw, heq⟩ := bqR hz
    have hwk := G.auQ hkj hw
    subst z
    obtain ⟨v', hv'⟩ := ((G.embedding k).dcy
      (G.ae9 k) hT hwk).2 v
    rw [← hv', (G.embedding k).plm (G.ae9 k) hT hwk]
    change gL.cV (inv (f w)) v' ≤ _
    rw [hleft w hwk]
    exact (hnorm w (Or.inl (subset_closure hw)) v').2
  have wL {x y : Q.carrier} (hx : x ∈ gS.ball pS A) (hy : y ∈ gS.ball pS A) :
      gL.edist (inv x) (inv y) ≤ ENNReal.ofReal C * gS.edist x y :=
    gS.eSj gL inv pS hA hC0
      d5t eS2 hx hy
  have hfp : f pL = pS := congrArg Prod.snd (G.ay7 k)
  have hip : inv pS = pL := by rw [← hfp, hleft pL (G.a1H k)]
  have hpS : pS ∈ gS.ball pS A := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : Q.carrier → Type _) :=
      ⟨gS.toRiemannianMetric⟩
    change Manifold.riemannianEDist (𝓡 n) pS pS < ENNReal.ofReal A
    rw [Manifold.riemannianEDist_self]
    exact ENNReal.ofReal_pos.mpr hA
  have pln {x : Q.carrier} (hx : x ∈ gS.ball pS A) :
      inv x ∈ gL.ball pL (2 * A) := by
    have hh := wL hpS hx
    rw [hip] at hh
    have hm : ENNReal.ofReal C * gS.edist pS x <
        ENNReal.ofReal C * ENNReal.ofReal A :=
      (ENNReal.mul_lt_mul_right (ne_of_gt (ENNReal.ofReal_pos.mpr hC0))
        ENNReal.ofReal_ne_top) hx
    have hCA : ENNReal.ofReal C * ENNReal.ofReal A < ENNReal.ofReal (2 * A) := by
      rw [← ENNReal.ofReal_mul hC0.le]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * A)).mpr
        (mul_lt_mul_of_pos_right hC2 hA)
    exact hh.trans_lt (hm.trans hCA)
  have yI {x y : G.f9.carrier}
      (hx : x ∈ gL.ball pL (2 * A)) (hy : y ∈ gL.ball pL (2 * A)) :
      gS.edist (f x) (f y) ≤ ENNReal.ofReal C * gL.edist x y := by
    apply gL.eSj gS f pL
      (by positivity : 0 < 2 * A) hC0 _ _ hx hy
    · intro z hz
      have hzK : z ∈ K := Or.inr (subset_closure (by
        change z ∈ gL.ball pL (6 * A)
        simpa only [show 3 * (2 * A) = 6 * A by ring] using hz))
      exact ((G.embedding k).aVQ (G.ae9 k) hT
        (dnV hzK)).of_le (by simp)
    · intro z hz v
      have hzK : z ∈ K := Or.inr (subset_closure (by
        change z ∈ gL.ball pL (6 * A)
        simpa only [show 3 * (2 * A) = 6 * A by ring] using hz))
      exact (hnorm z hzK v).1
  have hright {x : Q.carrier} (hx : x ∈ gS.ball pS A) : f (inv x) = x := by
    have hx3 : x ∈ gS.ball pS (3 * A) :=
      hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    obtain ⟨z, hz, rfl⟩ := bqR hx3
    rw [hleft z (G.auQ hkj hz)]
  intro x hx y hy
  change gL.edist (inv x) (inv y) ≤ ENNReal.ofReal C * gS.edist x y ∧
    gS.edist x y ≤ ENNReal.ofReal C * gL.edist (inv x) (inv y)
  refine ⟨wL hx hy, ?_⟩
  have hh := yI (pln hx) (pln hy)
  rwa [hright hx, hright hy] at hh
theorem ww6
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    (hcover : ∀ A : ℝ, 0 < A → ∃ j : ℕ, ∀ᶠ k in atTop,
      (S.flow (G.subsequence k)).azx A ⊆
        (fun x => ((G.embedding k).toFun (0, x)).2) '' G.exhaustion j)
    {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ (S.flow (G.subsequence k)).azx A,
      ∀ y ∈ (S.flow (G.subsequence k)).azx A,
      let dL := G.f9.bck (G.m4.w9 0)
      let dS := (S.carrier (G.subsequence k)).bck
        ((S.flow (G.subsequence k)).w9 0)
      let inv := fun z => ((G.embedding k).inverse (0, z)).2
      |(dL.edist (inv x) (inv y)).toReal - (dS.edist x y).toReal| < ε := by
  let C := 1 + min (1 / 2) (ε / (4 * A))
  have hC : 1 < C := by
    have hh : 0 < min (1 / 2) (ε / (4 * A)) := lt_min (by norm_num) (by positivity)
    dsimp [C]
    linarith
  have hC2 : C < 2 := by
    have hh := min_le_left (1 / 2 : ℝ) (ε / (4 * A))
    dsimp [C]
    linarith
  have yJ : (C - 1) * (2 * A) < ε := by
    have hh := (le_div_iff₀ (by positivity : 0 < 4 * A)).mp
      (min_le_right (1 / 2 : ℝ) (ε / (4 * A)))
    dsimp [C]
    nlinarith
  filter_upwards [G.lI3 hT hcover hA hC hC2]
    with k hk
  intro x hx y hy
  let : Qc G.f9.carrier := G.f9.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) G.f9.carrier :=
    G.f9.chartedSpace
  let : Qg (𝓡 n) ∞ G.f9.carrier := G.f9.isManifold
  let : T3Space G.f9.carrier := G.f9.t3Space
  let : PreconnectedSpace G.f9.carrier := ⟨G.f9.connected.isPreconnected⟩
  let Q := S.carrier (G.subsequence k)
  let : Qc Q.carrier := Q.topologicalSpace
  let : Qe (Qa ℝ (Fin n)) Q.carrier := Q.chartedSpace
  let : Qg (𝓡 n) ∞ Q.carrier := Q.isManifold
  let : T3Space Q.carrier := Q.t3Space
  let : PreconnectedSpace Q.carrier := ⟨Q.connected.isPreconnected⟩
  let gL := G.m4.w9 0
  let gS := (S.flow (G.subsequence k)).w9 0
  let inv := fun z => ((G.embedding k).inverse (0, z)).2
  let pS := (S.flow (G.subsequence k)).base
  have eS3 := gL.edist_ne_top (inv x) (inv y)
  have feO := gS.edist_ne_top x y
  have hh := hk x hx y hy
  change gL.edist (inv x) (inv y) ≤ ENNReal.ofReal C * gS.edist x y ∧
    gS.edist x y ≤ ENNReal.ofReal C * gL.edist (inv x) (inv y) at hh
  have hLS := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top feO) hh.1
  have hSL := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top eS3) hh.2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zero_le_one.trans hC.le)] at hLS hSL
  have hsource : (gS.edist x y).toReal < 2 * A := by
    let : Bundle.RiemannianBundle (Qb (𝓡 n) : Q.carrier → Type _) :=
      ⟨gS.toRiemannianMetric⟩
    apply (ENNReal.lt_ofReal_iff_toReal_lt feO).mp
    calc
      gS.edist x y ≤ gS.edist x pS + gS.edist pS y := Manifold.riemannianEDist_triangle
      _ < ENNReal.ofReal A + ENNReal.ofReal A :=
        ENNReal.add_lt_add (by
          have hx' : gS.edist pS x < ENNReal.ofReal A := hx
          simpa only [RiemannianMetric.edist, Manifold.riemannianEDist_comm] using hx') hy
      _ = ENNReal.ofReal (2 * A) := by
        rw [← ENNReal.ofReal_add hA.le hA.le]
        congr 1
        ring
  change |(gL.edist (inv x) (inv y)).toReal - (gS.edist x y).toReal| < ε
  have hprod := mul_le_mul_of_nonneg_left hsource.le (sub_pos.mpr hC).le
  apply abs_lt.mpr
  constructor
  · by_cases hab : (gL.edist (inv x) (inv y)).toReal ≤ (gS.edist x y).toReal
    · have ha := mul_le_mul_of_nonneg_left hab (sub_pos.mpr hC).le
      nlinarith
    · linarith
  · nlinarith
theorem ww7
    (G : adL S) (hT : T' < 0 ∧ 0 < T)
    (hcover : ∀ A : ℝ, 0 < A → ∃ j : ℕ, ∀ᶠ k in atTop,
      (S.flow (G.subsequence k)).azx A ⊆
        (fun x => ((G.embedding k).toFun (0, x)).2) '' G.exhaustion j)
    (x y : ∀ k, (S.carrier (G.subsequence k)).carrier)
    {A D : ℝ} (hA : 0 < A)
    (hx : ∀ᶠ k in atTop, x k ∈ (S.flow (G.subsequence k)).azx A)
    (hy : ∀ᶠ k in atTop, y k ∈ (S.flow (G.subsequence k)).azx A)
    (hd : Tendsto (fun k =>
      (((S.carrier (G.subsequence k)).bck
        ((S.flow (G.subsequence k)).w9 0)).edist (x k) (y k)).toReal)
      atTop (𝓝 D)) :
    Tendsto (fun k =>
      ((G.f9.bck (G.m4.w9 0)).edist
        ((G.embedding k).inverse (0, x k)).2
        ((G.embedding k).inverse (0, y k)).2).toReal) atTop (𝓝 D) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsource := (Metric.tendsto_nhds.mp hd) (ε / 2) (by positivity)
  filter_upwards [hx, hy, hsource,
    G.ww6 hT hcover hA
      (show 0 < ε / 2 by positivity)] with k hkx hky hkd hki
  have zL := hki (x k) hkx (y k) hky
  rw [Real.dist_eq] at hkd ⊢
  have adp := abs_sub_le
    (((G.f9.bck (G.m4.w9 0)).edist
      ((G.embedding k).inverse (0, x k)).2
      ((G.embedding k).inverse (0, y k)).2).toReal)
    ((((S.carrier (G.subsequence k)).bck
      ((S.flow (G.subsequence k)).w9 0)).edist (x k) (y k)).toReal) D
  linarith
end PoincareMT.adL
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem aO.dDg
    {g : RiemannianMetric n M} (D : aO g)
    (hD : D.adt) (x : M)
    (m5 : ∀ v : Qb (𝓡 n) x, 0 ≤ D.e4 x v v) :
    D.z6 x ≤ (D.aF x) ^ 2 := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨A, hA⟩ := hD.2.1.1 x
  let B := c8T A
  have hB (u v : Qb (𝓡 n) x) : B u v = D.e4 x u v := by
    simpa only [B, jot, aO.v9,
      Matrix.cons_val_zero, Matrix.cons_val_one] using (hA ![u, v]).symm
  have hsym (u v : Qb (𝓡 n) x) : B u v = B v u := by
    rw [hB, hB]
    exact (hD.2.2.2.1 x u v u v).2.2.2
  have hsq (u v : Qb (𝓡 n) x) :
      (D.e4 x u v) ^ 2 ≤ D.e4 x u u * D.e4 x v v := by
    have hq : ∀ z : ℝ,
        0 ≤ B u u * (z * z) + (2 * B u v) * z + B v v := by
      intro z
      have h : 0 ≤ B (z • u + v) (z • u + v) := hB _ _ ▸ m5 _
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul] at h
      rw [hsym v u] at h
      nlinarith
    have hd := discrim_le_zero hq
    simp only [discrim, hB] at hd
    nlinarith
  let b := g.orthonormalBasis x
  change (∑ i, ∑ j, (D.e4 x (b i) (b j)) ^ 2) ≤
    (∑ i, D.e4 x (b i) (b i)) ^ 2
  calc
    _ ≤ ∑ i, ∑ j, D.e4 x (b i) (b i) * D.e4 x (b j) (b j) :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hsq (b i) (b j)))
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]
theorem bY.phZ
    (hC : ai0.{u}) {J : Set ℝ} (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (m5 : ∀ v : Qb (𝓡 n) x, 0 ≤ (F.connection t).e4 x v v) :
    deriv (fun s => (F.connection s).aF x) t ≤
      (F.connection t).laplacian (F.connection t).aF x +
        2 * ((F.connection t).aF x) ^ 2 := by
  have hd := (hC.ay4 n M J F t (interior_subset ht) x).hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  rw [hd.deriv]
  have hnorm := (F.connection t).dDg
    (hC.acO n M (F.metric t) (F.connection t)) x m5
  linarith
theorem bY.wnS
    [T2Space M] (hC : ai0.{u}) {J : Set ℝ} (F : bY n M J)
    {t : ℝ} (ht : t ∈ interior J) (x : M)
    (yZ : (F.connection t).aaO x) :
    deriv (fun s => (F.connection s).aF x) t ≤
      (F.connection t).laplacian (F.connection t).aF x +
        2 * ((F.connection t).aF x) ^ 2 :=
  F.phZ hC ht x
    (fun v => ((F.connection t).aH9
      (hC.acO n M (F.metric t) (F.connection t)) x yZ v).1)
end PoincareMT
end
section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle intervalIntegral
universe u
namespace Poincare.Geometry.bY.ad8
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M] {J : Set ℝ}
theorem wmw
    (jo : PoincareMT.kD.{u})
    (F : PoincareMT.bY n M J) {T a b : ℝ} (hTa : T < a) (hab : a < b)
    (hJ : Icc a b ⊆ J) (γ : ℝ → M)
    (hγ : Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Icc a b))
    (hdiff : ∀ t ∈ Ioo a b,
      0 ≤ deriv (fun s ↦ (F.connection s).aF (γ t)) t +
        mvfderiv (𝓡 n) (F.connection t).aF (γ t)
          (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1) +
        (F.connection t).aF (γ t) / (t - T) +
        (F.metric t).inner (γ t)
          (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1)
          (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1) / 2 *
          (F.connection t).aF (γ t)) :
    (F.connection a).aF (γ a) * (a - T) *
        Real.exp (-PoincareMT.b1W F γ a b / 2) ≤
      (F.connection b).aF (γ b) * (b - T) := by
  let H : lhm T a b := {
    hTa := hTa
    hab := hab.le
    f := fun t ↦ (F.connection t).aF (γ t)
    f' := fun t ↦ deriv (fun s ↦ (F.connection s).aF (γ t)) t +
      mvfderiv (𝓡 n) (F.connection t).aF (γ t)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1)
    clN := fun t ↦ (F.metric t).inner (γ t)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1)
    ffC := phm jo J F γ hJ hγ.continuousOn
    ibl := phv F hab hJ γ hγ
    ibm := jLL F hab hJ γ hγ
    derivative := fun _ ht ↦ phw jo F hJ γ hγ ht
    differential := hdiff }
  exact H.integrated
theorem wmx
    (jo : PoincareMT.ai0.{u})
    (F : PoincareMT.bY n M J) {a b : ℝ} (hab : a < b)
    (hJ : Icc a b ⊆ J) (γ : ℝ → M)
    (hγ : Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Icc a b))
    (hdiff : ∀ t ∈ Ioo a b,
      0 ≤ deriv (fun s ↦ (F.connection s).aF (γ t)) t +
        mvfderiv (𝓡 n) (F.connection t).aF (γ t)
          (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1) +
        (F.metric t).inner (γ t)
          (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1)
          (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1) / 2 *
          (F.connection t).aF (γ t)) :
    (F.connection a).aF (γ a) *
        Real.exp (-PoincareMT.b1W F γ a b / 2) ≤
      (F.connection b).aF (γ b) := by
  let H : lhn a b := {
    hab := hab.le
    f := fun t ↦ (F.connection t).aF (γ t)
    f' := fun t ↦ deriv (fun s ↦ (F.connection s).aF (γ t)) t +
      mvfderiv (𝓡 n) (F.connection t).aF (γ t)
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1)
    clN := fun t ↦ (F.metric t).inner (γ t)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1)
      (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1)
    ffC := phm jo J F γ hJ hγ.continuousOn
    ibl := phv F hab hJ γ hγ
    ibm := jLL F hab hJ γ hγ
    derivative := fun _ ht ↦ phw jo F hJ γ hγ ht
    differential := hdiff }
  exact H.integrated
private theorem phx [T2Space M]
    {g : PoincareMT.RiemannianMetric n M} (D : PoincareMT.aO g)
    (hD : D.adt) (x : M)
    (kq : D.aaO x)
    (v : Qb (𝓡 n) x) (dR c : ℝ)
    (hdiff : 0 ≤ dR + c +
      2 * mvfderiv (𝓡 n) D.aF x ((1 / 2 : ℝ) • v) +
      2 * D.e4 x ((1 / 2 : ℝ) • v) ((1 / 2 : ℝ) • v)) :
    0 ≤ dR + mvfderiv (𝓡 n) D.aF x v + c +
      g.inner x v v / 2 * D.aF x := by
  have hbound := (D.aH9
    hD x kq ((1 / 2 : ℝ) • v)).2
  simp only [map_smul, smul_apply, smul_eq_mul] at hdiff hbound
  nlinarith
theorem phy [T2Space M]
    (jo : PoincareMT.kD.{u})
    {T₀ T₁ a b : ℝ} (hTa : T₀ < a) (hab : a < b) (hbT : b < T₁)
    (F : PoincareMT.bY n M (Ioo T₀ T₁))
    (kq : ∀ t ∈ Ioo T₀ T₁, ∀ x : M,
      (F.connection t).aaO x)
    (hdiff : ∀ t ∈ Ioo T₀ T₁, ∀ x : M, ∀ v : Qb (𝓡 n) x,
      ∃ dR : ℝ,
        Jg (fun s ↦ (F.connection s).aF x) dR
          (Ioo T₀ T₁) t ∧
        0 ≤ dR + (F.connection t).aF x / (t - T₀) +
          2 * mvfderiv (𝓡 n) (F.connection t).aF x v +
          2 * (F.connection t).e4 x v v)
    (γ : ℝ → M) (hγ : Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Icc a b))
    {x₁ x₂ : M} (hγa : γ a = x₁) (hγb : γ b = x₂) :
    (F.connection a).aF x₁ * (a - T₀) *
        Real.exp (-PoincareMT.b1W F γ a b / 2) ≤
      (F.connection b).aF x₂ * (b - T₀) := by
  rw [← hγa, ← hγb]
  have hJ : Icc a b ⊆ Ioo T₀ T₁ :=
    fun _ ht ↦ ⟨hTa.trans_le ht.1, ht.2.trans_lt hbT⟩
  apply wmw jo F hTa hab hJ γ hγ
  intro t ht
  have htJ := hJ ⟨ht.1.le, ht.2.le⟩
  let v := mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1
  obtain ⟨dR, hdR, hi⟩ := hdiff t htJ (γ t) ((1 / 2 : ℝ) • v)
  rw [(hdR.hasDerivAt (Ioo_mem_nhds htJ.1 htJ.2)).deriv]
  exact phx (F.connection t)
    (jo.acO n M (F.metric t) (F.connection t))
    (γ t) (kq t htJ (γ t)) v dR _ hi
theorem lGT [T2Space M]
    (jo : PoincareMT.ai0.{u})
    (F : PoincareMT.bY n M (Iic 0))
    (kq : ∀ t ≤ 0, ∀ x : M, (F.connection t).aaO x)
    (hdiff : ∀ t ≤ 0, ∀ x : M, ∀ v : Qb (𝓡 n) x,
      ∃ dR : ℝ,
        Jg (fun s ↦ (F.connection s).aF x) dR (Iic 0) t ∧
        0 ≤ dR + 2 * mvfderiv (𝓡 n) (F.connection t).aF x v +
          2 * (F.connection t).e4 x v v)
    {a b : ℝ} (hab : a < b) (hb : b ≤ 0)
    (γ : ℝ → M) (hγ : Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ (Icc a b))
    {x₁ x₂ : M} (hγa : γ a = x₁) (hγb : γ b = x₂) :
    (F.connection a).aF x₁ *
        Real.exp (-PoincareMT.b1W F γ a b / 2) ≤
      (F.connection b).aF x₂ := by
  rw [← hγa, ← hγb]
  have hJ : Icc a b ⊆ Iic (0 : ℝ) := fun _ ht ↦ ht.2.trans hb
  apply wmx jo F hab hJ γ hγ
  intro t ht
  have ht0 : t < 0 := ht.2.trans_le hb
  let v := mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ t 1
  obtain ⟨dR, hdR, hi⟩ := hdiff t ht0.le (γ t) ((1 / 2 : ℝ) • v)
  rw [(hdR.hasDerivAt (Iic_mem_nhds ht0)).deriv]
  simpa only [add_zero] using phx (F.connection t)
    (jo.acO n M (F.metric t) (F.connection t))
    (γ t) (kq t ht0.le (γ t)) v dR 0 (by simpa only [add_zero] using hi)
theorem wmy
    (jo : PoincareMT.kD.{u})
    (hfinite :
      ∀ (n : ℕ) (M : Type u) [Qc M]
        [Qe (Qa ℝ (Fin n)) M]
        [Qg (𝓡 n) ∞ M]
        [T2Space M] [T3Space M] [SecondCountableTopology M],
        ∀ T₀ T₁ : ℝ, T₀ < T₁ →
        ∀ F : PoincareMT.bY n M (Set.Ioo T₀ T₁),
        (∀ t ∈ Set.Ioo T₀ T₁, PoincareMT.mC (F.metric t)) →
        (∀ t ∈ Set.Ioo T₀ T₁, ∀ x : M,
          PoincareMT.aO.aaO
            (F.connection t) x) →
        (∀ t ∈ Set.Ioo T₀ T₁, ∃ K : ℝ, 0 ≤ K ∧
          ∀ x : M, PoincareMT.aO.bEA
            (F.connection t) K x) →
        ∀ t ∈ Set.Ioo T₀ T₁, ∀ x : M,
          ∀ v : Qb (𝓡 n) x, ∃ dR : ℝ,
            Jg
                (fun s ↦ (F.connection s).aF x) dR
                (Set.Ioo T₀ T₁) t ∧
            0 ≤ dR + (F.connection t).aF x / (t - T₀) +
              2 * mvfderiv (𝓡 n)
                (fun y ↦ (F.connection t).aF y) x v +
              2 * (F.connection t).e4 x v v) :
    PoincareMT.b6A.{u} := by
  refine
    { fkA := fun n M _ _ _ _ g x y ↦
        Poincare.Geometry.bY.ad8.fkA g x y
      phj := hfinite
      phk := ?_
      fkB := ?_
      lGN := ?_ }
  · intro n M _ _ _ _ _ _ T₀ T₁ t₁ t₂ hT₀ h₁₂ phz F hcomplete kq hbound
      γ hγ x₁ x₂ hγ₁ hγ₂
    refine phy jo hT₀ h₁₂ phz F
      (fun t ht x ↦ kq t ht x) ?_ γ hγ hγ₁ hγ₂
    intro t ht x v
    obtain ⟨dR, hdR, hineq⟩ := hfinite n M T₀ T₁
      (lt_trans (lt_trans hT₀ h₁₂) phz) F hcomplete kq hbound t ht x v
    exact ⟨dR, hdR, hineq⟩
  · intro n M _ _ _ _ _ _ _ F hcomplete kq hbound _
    intro t ht x v
    exact Poincare.Geometry.bY.ad8.phn
      jo hfinite F hcomplete kq hbound t ht x v
  · intro n M _ _ _ _ _ _ _ F hcomplete kq hbound _
    intro t₁ t₂ wmz ht₂ γ hγ x₁ x₂ hγ₁ hγ₂
    refine lGT jo F
      (fun t ht x ↦ kq t ht x) ?_ wmz ht₂ γ hγ hγ₁ hγ₂
    intro t ht x v
    exact Poincare.Geometry.bY.ad8.phn
      jo hfinite F hcomplete kq hbound t ht x v
end Poincare.Geometry.bY.ad8
end
section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 800000
open scoped Manifold ContDiff Bundle Topology BigOperators
open Bundle Manifold Set
universe u
namespace PoincareMT.bY.Local
theorem d7Y
    {E : Type*} [Qf E] [Qi ℝ E]
    [FiniteDimensional ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hpos : ∀ v : E, v ≠ 0 → 0 < B v v) : B.IsInvertible := by
  have hzero (v : E) (hv : B v = 0) : v = 0 := by
    by_contra hne
    have hp := hpos v hne
    rw [hv] at hp
    simp at hp
  have hinj : Function.Injective B.toLinearMap := by
    intro v w hvw
    have hz : B (v - w) = 0 := by
      change B.toLinearMap (v - w) = 0
      rw [map_sub, hvw, sub_self]
    exact sub_eq_zero.mp (hzero (v - w) hz)
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    calc
      _ = Module.finrank ℝ (Module.Dual ℝ E) := Subspace.dual_finrank_eq.symm
      _ = _ := (LinearMap.toContinuousLinearMap :
        (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq
  let j : E ≃L[ℝ] (E →L[ℝ] ℝ) :=
    (B.toLinearMap.linearEquivOfInjective hinj hdim).toContinuousLinearEquiv
  refine ⟨j, ?_⟩
  ext v w
  rfl
theorem vOQ
    {X E : Type*} [Qc X]
    [Qf E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {B : X → E →L[ℝ] E →L[ℝ] ℝ} {K : Set X}
    (hK : Qq K) (hB : Qk B K)
    (hpos : ∀ x ∈ K, ∀ v : E, v ≠ 0 → 0 < B x v v) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ x ∈ K,
      ‖B x‖ ≤ C ∧ ‖ContinuousLinearMap.inverse (B x)‖ ≤ C ∧
      ∀ l : E →L[ℝ] ℝ,
        c * ‖l‖ ^ 2 ≤ l (ContinuousLinearMap.inverse (B x) l) ∧
        l (ContinuousLinearMap.inverse (B x) l) ≤ C * ‖l‖ ^ 2 := by
  let : Qf (E →L[ℝ] ℝ) := inferInstance
  let : Qi ℝ (E →L[ℝ] ℝ) := inferInstance
  let : Qf ((E →L[ℝ] ℝ) →L[ℝ] ℝ) := inferInstance
  let : Qi ℝ ((E →L[ℝ] ℝ) →L[ℝ] ℝ) := inferInstance
  let : Qf (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let : Qi ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let : Qf ((E →L[ℝ] ℝ) →L[ℝ] E) := inferInstance
  let : Qi ℝ ((E →L[ℝ] ℝ) →L[ℝ] E) := inferInstance
  have hBi (x : X) (hx : x ∈ K) : (B x).IsInvertible :=
    d7Y (hpos x hx)
  have hI : Qk (fun x => (B x).inverse) K := by
    intro x hx
    exact ((hBi x hx).contDiffAt_map_inverse (n := ∞)).continuousAt.comp_continuousWithinAt
      (hB x hx)
  let H (x : X) : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ).comp ((B x).inverse)
  have hH : Qk H K := continuousOn_const.clm_comp hI
  have k2O (x : X) (hx : x ∈ K) (l : E →L[ℝ] ℝ) (hl : l ≠ 0) :
      0 < H x l l := by
    let v := (B x).inverse l
    have hbv : B x v = l := (hBi x hx).self_apply_inverse l
    have hv : v ≠ 0 := by
      intro hz
      apply hl
      rw [← hbv, hz, map_zero]
    change 0 < l v
    rw [← hbv]
    exact hpos x hx v hv
  obtain ⟨c, C₀, hc, hC₀, hdiag⟩ := fI5 hK hH k2O
  obtain ⟨C₁, hC₁⟩ := hK.bddAbove_image hB.norm
  obtain ⟨C₂, hC₂⟩ := hK.bddAbove_image hI.norm
  refine ⟨c, max C₀ (max C₁ C₂), hc, hC₀.trans_le (le_max_left _ _), ?_⟩
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · exact (hC₁ (Set.mem_image_of_mem (fun x => ‖B x‖) hx)).trans
      ((le_max_left C₁ C₂).trans (le_max_right C₀ _))
  · exact (hC₂ (Set.mem_image_of_mem (fun x => ‖(B x).inverse‖) hx)).trans
      ((le_max_right C₁ C₂).trans (le_max_right C₀ _))
  · intro l
    have hd := hdiag x hx l
    change c * ‖l‖ ^ 2 ≤ l ((B x).inverse l) ∧
      l ((B x).inverse l) ≤ C₀ * ‖l‖ ^ 2 at hd
    exact ⟨hd.1, hd.2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem bI5
    {g : ℝ → RiemannianMetric n M} {J : Set ℝ}
    (hg : RiemannianMetric.ahF g J) (x₀ : M) :
    let e := trivializationAt
      (Qa ℝ (Fin n)) (Qb (𝓡 n)) x₀
    let G := fun q : ℝ × M =>
      ContinuousLinearMap.inCoordinates (Qa ℝ (Fin n))
        (Qb (𝓡 n)) (Qa ℝ (Fin n) →L[ℝ] ℝ)
        (fun x => Qb (𝓡 n) x →L[ℝ] ℝ)
        x₀ q.2 x₀ q.2 ((g q.1).inner q.2)
    (∀ q : ℝ × M, q.2 ∈ e.baseSet → (G q).IsInvertible) ∧
      Qd (𝓘(ℝ, ℝ).prod (𝓡 n))
        𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ]
          Qa ℝ (Fin n) →L[ℝ] ℝ) ∞ G (J ×ˢ e.baseSet) ∧
      Qd (𝓘(ℝ, ℝ).prod (𝓡 n))
        𝓘(ℝ, (Qa ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
          Qa ℝ (Fin n)) ∞
        (fun q => ContinuousLinearMap.inverse (G q)) (J ×ˢ e.baseSet) := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x₀
  let G := fun q : ℝ × M =>
    ContinuousLinearMap.inCoordinates (Qa ℝ (Fin n))
      (Qb (𝓡 n)) (Qa ℝ (Fin n) →L[ℝ] ℝ)
      (fun x => Qb (𝓡 n) x →L[ℝ] ℝ)
      x₀ q.2 x₀ q.2 ((g q.1).inner q.2)
  let frame (a : Qa ℝ (Fin n)) (x : M) : Qb (𝓡 n) x :=
    e.symmL ℝ x a
  have hframe (a : Qa ℝ (Fin n)) : Qd (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% (frame a)) e.baseSet := by
    rw [e.contMDiffOn_section_baseSet_iff (IB := (𝓡 n)) (n := ∞)]
    refine (contMDiffOn_const (c := a)).congr ?_
    intro x hx
    simpa [frame, Trivialization.symmL_apply _ hx] using
      congrArg Prod.snd (e.apply_mk_symm hx a)
  have heval (q : ℝ × M) (hq : q.2 ∈ e.baseSet)
      (a b : Qa ℝ (Fin n)) :
      G q a b = (g q.1).inner q.2 (frame a q.2) (frame b q.2) := by
    dsimp [G]
    rw [inCoordinates_apply_eq₂
      (F₁ := EuclideanSpace ℝ (Fin n)) (F₂ := EuclideanSpace ℝ (Fin n)) (F₃ := ℝ)
      (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
      (E₃ := fun _ : M => ℝ) hq hq (by simp)]
    rw [← Trivialization.symmL_apply (R := ℝ) e hq a,
      ← Trivialization.symmL_apply (R := ℝ) e hq b]
    simp [frame]
  have hGi (q : ℝ × M) (hq : q.2 ∈ e.baseSet) : (G q).IsInvertible := by
    apply d7Y
    intro a ha
    rw [heval q hq a a]
    apply (g q.1).pos q.2
    intro hz
    have heq := congrArg (e.continuousLinearMapAt ℝ q.2) hz
    change e.continuousLinearMapAt ℝ q.2 (e.symmL ℝ q.2 a) =
      e.continuousLinearMapAt ℝ q.2 0 at heq
    rw [Trivialization.continuousLinearMapAt_symmL _ hq, map_zero] at heq
    exact ha heq
  have hG : Qd (𝓘(ℝ, ℝ).prod (𝓡 n))
      𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] ℝ) ∞ G (J ×ˢ e.baseSet) := by
    intro q hq
    apply dSw.mpr
    intro a
    apply dSw.mpr
    intro b
    have hpair : Qd (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
        (fun p => G p a b) (J ×ˢ e.baseSet) :=
      (contMDiffOn_family_metric_pair hg (frame a) (frame b) (hframe a) (hframe b)).congr
        (fun p hp => heval p hp.2 a b)
    exact hpair q hq
  refine ⟨hGi, hG, ?_⟩
  intro q hq
  exact ContMDiffAt.comp_contMDiffWithinAt q
    ((hGi q hq.2).contDiffAt_map_inverse.contMDiffAt) (hG q hq)
theorem ikF
    {g : RiemannianMetric n M} (D : aO g) (x0 : M) :
    let V := Qa ℝ (Fin n)
    let c := chartAt V x0
    let e := trivializationAt V (Qb (𝓡 n)) x0
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let E := e.localFrame b
    let theta := e.localFrameCoeff (𝓡 n) b
    let G := fun y : M =>
      ContinuousLinearMap.inCoordinates V (Qb (𝓡 n))
        (V →L[ℝ] ℝ) (fun z => Qb (𝓡 n) z →L[ℝ] ℝ)
        x0 y x0 y (g.inner y)
    let a := fun (y : M) (j k : Fin n) =>
      (ContinuousLinearMap.inverse (G y) (EuclideanSpace.proj k)) j
    let Gamma := fun (y : M) (i p j : Fin n) =>
      theta j y (D.connection (E p) y (E i y))
    ∀ z ∈ c.target, ∀ i j k : Fin n,
      let x := c.symm z
      fderiv ℝ (fun w => a (c.symm w) j k) z (EuclideanSpace.single i 1) =
        -(∑ p, (Gamma x i p j * a x p k + Gamma x i p k * a x j p)) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  let V := Qa ℝ (Fin n)
  let c := chartAt V x0
  let e := trivializationAt V (Qb (𝓡 n)) x0
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let E := e.localFrame b
  let theta := e.localFrameCoeff (𝓡 n) b
  let G := fun y : M =>
    ContinuousLinearMap.inCoordinates V (Qb (𝓡 n))
      (V →L[ℝ] ℝ) (fun z => Qb (𝓡 n) z →L[ℝ] ℝ)
      x0 y x0 y (g.inner y)
  let a := fun (y : M) (j k : Fin n) =>
    (ContinuousLinearMap.inverse (G y) (EuclideanSpace.proj k)) j
  let Gamma := fun (y : M) (i p j : Fin n) =>
    theta j y (D.connection (E p) y (E i y))
  let raised := fun (j : Fin n) (y : M) =>
    e.symmL ℝ y (ContinuousLinearMap.inverse (G y) (EuclideanSpace.proj j))
  let S := fun W : (y : M) → Qb (𝓡 n) y =>
    Qd (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) ∞ (T% W) e.baseSet
  have hE (i : Fin n) : S (E i) :=
    e.contMDiffOn_localFrame_baseSet (I := 𝓡 n) ∞ b i
  have hframe (i : Fin n) {y : M} (hy : y ∈ e.baseSet) :
      E i y = e.symmL ℝ y (EuclideanSpace.single i 1) := by
    change e.localFrame b i y = _
    rw [e.localFrame_apply_of_mem_baseSet b hy]
    simp only [Trivialization.basisAt, Module.Basis.map_apply, b,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rw [Trivialization.linearEquivAt_symm_apply, Trivialization.symmL_apply _ hy]
  have o5c (i p : Fin n) {y : M} (hy : y ∈ e.baseSet) :
      theta i y (E p y) = if p = i then 1 else 0 := by
    rw [e.localFrameCoeff_apply_of_mem_baseSet b hy (E p) i]
    change ((e.basisAt b hy).repr (e.localFrame b p y)) i = _
    rw [e.localFrame_apply_of_mem_baseSet b hy]
    exact Module.Basis.repr_self_apply _ _ _
  have acg : RiemannianMetric.ahF (fun _ : ℝ => g) Set.univ :=
    (g.contMDiff.comp contMDiff_snd).contMDiffOn
  have hInv := bI5 acg x0
  have hGi {y : M} (hy : y ∈ e.baseSet) : (G y).IsInvertible := hInv.1 (0, y) hy
  have jHQ : Qd (𝓡 n) 𝓘(ℝ, (V →L[ℝ] ℝ) →L[ℝ] V) ∞
      (fun y => (G y).inverse) e.baseSet :=
    hInv.2.2.comp
      (show ContMDiffOn (𝓡 n) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞
        (fun y : M => ((0 : ℝ), y)) e.baseSet from
        contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y hy => ⟨Set.mem_univ (0 : ℝ), hy⟩)
  have fQ8 (j : Fin n) : S (raised j) := by
    dsimp only [S]
    rw [e.contMDiffOn_section_baseSet_iff (IB := 𝓡 n) (n := ∞)]
    apply (jHQ.clm_apply (contMDiffOn_const (c := EuclideanSpace.proj j))).congr
    intro y hy
    dsimp only [raised]
    rw [Trivialization.symmL_apply _ hy]
    exact congrArg Prod.snd (e.apply_mk_symm hy ((G y).inverse (EuclideanSpace.proj j)))
  have d7 {y : M} (hy : y ∈ e.baseSet) (v w : V) :
      G y v w = g.inner y (e.symmL ℝ y v) (e.symmL ℝ y w) := by
    dsimp only [G]
    rw [inCoordinates_apply_eq₂
      (F₁ := V) (F₂ := V) (F₃ := ℝ)
      (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
      (E₃ := fun _ : M => ℝ) hy hy (by simp)]
    rw [← Trivialization.symmL_apply (R := ℝ) e hy v,
      ← Trivialization.symmL_apply (R := ℝ) e hy w]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq]
  have hpair (j k : Fin n) {y : M} (hy : y ∈ e.baseSet) :
      g.inner y (raised j y) (E k y) = if k = j then 1 else 0 := by
    rw [hframe k hy]
    change g.inner y (e.symmL ℝ y ((G y).inverse (EuclideanSpace.proj j))) _ = _
    rw [← d7 hy, (hGi hy).self_apply_inverse]
    change (EuclideanSpace.single k (1 : ℝ)) j = if k = j then 1 else 0
    simp only [PiLp.single_apply, eq_comm]
  have oq (v : V) : v = ∑ p : Fin n, v p • EuclideanSpace.single p 1 := by
    simpa only [b, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply] using (b.sum_repr v).symm
  have vS2 (k : Fin n) {y : M} (hy : y ∈ e.baseSet) :
      raised k y = ∑ p : Fin n, a y p k • E p y := by
    dsimp only [raised]
    rw [oq ((G y).inverse (EuclideanSpace.proj k)), map_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [map_smul, hframe p hy]
  have o5d (j k : Fin n) {y : M} (hy : y ∈ e.baseSet) :
      theta j y (raised k y) = a y j k := by
    rw [vS2 k hy]
    simp only [map_sum, map_smul, smul_eq_mul, o5c _ _ hy,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have vS3 (j : Fin n) (W : (y : M) → Qb (𝓡 n) y)
      {y : M} (hy : y ∈ e.baseSet) :
      g.inner y (raised j y) (W y) = theta j y (W y) := by
    have hrec : W y = ∑ p, theta p y (W y) • E p y :=
      e.eq_sum_localFrameCoeff_smul (I := 𝓡 n) (b := b) hy
    rw [hrec]
    simp only [map_sum, map_smul, smul_eq_mul, hpair _ _ hy, o5c _ _ hy]
  intro z hz i j k
  let x := c.symm z
  have hx : x ∈ e.baseSet := by
    simpa only [e, TangentBundle.trivializationAt_baseSet] using c.map_target hz
  have hmd (W : (y : M) → Qb (𝓡 n) y) (hW : S W) :
      Qj (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, V)) (T% W) x :=
    (hW.contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
  have vS4 (p : Fin n) :
      g.inner x (D.connection (raised k) x (E i x)) (E p x) = -Gamma x i p k := by
    have heq : (fun y => g.inner y (raised k y) (E p y)) =ᶠ[𝓝 x]
        (fun _ => if p = k then (1 : ℝ) else 0) :=
      Filter.eventuallyEq_of_mem (e.open_baseSet.mem_nhds hx) fun y hy => hpair k p hy
    have hzero : mvfderiv (𝓡 n) (fun y => g.inner y (raised k y) (E p y))
        x (E i x) = 0 := by
      calc
        _ = mvfderiv (𝓡 n) (fun _ : M => if p = k then (1 : ℝ) else 0) x (E i x) := by
          dsimp only [mvfderiv]
          rw [heq.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)), heq.eq_of_nhds]
          rfl
        _ = 0 := by rw [mvfderiv_const]; rfl
    rw [D.cbs (E i) (raised k) (E p) (hmd _ (fQ8 k)) (hmd _ (hE p)),
      vS3 k (fun y => D.connection (E p) y (E i y)) hx] at hzero
    change _ + Gamma x i p k = 0 at hzero
    linarith
  have vS5 : D.connection (raised k) x (E i x) =
      -(∑ p : Fin n, Gamma x i p k • raised p x) := by
    apply ext_inner_right ℝ
    intro v
    change g.inner x (D.connection (raised k) x (E i x)) v =
      g.inner x (-(∑ p : Fin n, Gamma x i p k • raised p x)) v
    have hv : v = ∑ p : Fin n, (e.basisAt b hx).repr v p • E p x := by
      simpa only [E, e.localFrame_apply_of_mem_baseSet b hx] using
        ((e.basisAt b hx).sum_repr v).symm
    rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro p _
    congr 1
    rw [vS4 p]
    simp [map_neg, map_sum, map_smul, smul_eq_mul, hpair _ _ hx]
  have jU := jG1 D x0 (raised k)
    (fQ8 k) hx i j
  change theta j x (D.connection (raised k) x (E i x)) =
    mvfderiv (𝓡 n) (fun y => theta j y (raised k y)) x (E i x) +
      ∑ p, Gamma x i p j * theta p x (raised k x) at jU
  have heq : (fun y => theta j y (raised k y)) =ᶠ[𝓝 x] (fun y => a y j k) :=
    Filter.eventuallyEq_of_mem (e.open_baseSet.mem_nhds hx) fun y hy => o5d j k hy
  have vS6 : mvfderiv (𝓡 n) (fun y => theta j y (raised k y)) x (E i x) =
      mvfderiv (𝓡 n) (fun y => a y j k) x (E i x) := by
    dsimp only [mvfderiv]
    rw [heq.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ)), heq.eq_of_nhds]
    rfl
  have ha : Qd (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => a y j k) e.baseSet :=
    (contMDiffOn_const (c := EuclideanSpace.proj j)).clm_apply
      (jHQ.clm_apply (contMDiffOn_const (c := EuclideanSpace.proj k)))
  have lC : mvfderiv (𝓡 n) (fun y => a y j k) x (E i x) =
      fderiv ℝ (fun w => a (c.symm w) j k) z (EuclideanSpace.single i 1) := by
    have hc : Qj 𝓘(ℝ, V) (𝓡 n) c.symm z :=
      ((contMDiffOn_chart_symm (I := 𝓡 n) (n := ∞) (x := x0)).contMDiffAt
        (c.open_target.mem_nhds hz)).mdifferentiableAt (by simp)
    have ht : e.symmL ℝ x = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm z := by
      have hh := TangentBundle.symmL_trivializationAt (I := 𝓡 n) (x₀ := x0)
        (c.map_target hz)
      simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.comp_def, id_eq, Set.range_id,
        mfderivWithin_univ] at hh
      change e.symmL ℝ x = mfderiv 𝓘(ℝ, V) (𝓡 n) c.symm (c x) at hh
      rwa [c.right_inv hz] at hh
    have hfd : fderiv ℝ (fun w => a (c.symm w) j k) z (EuclideanSpace.single i 1) =
        mvfderiv (𝓡 n) (fun y => a y j k) x
          (e.symmL ℝ x (EuclideanSpace.single i 1)) := by
      rw [← mfderiv_eq_fderiv]
      change mvfderiv 𝓘(ℝ, V) ((fun y => a y j k) ∘ c.symm) z
        (EuclideanSpace.single i 1) = _
      have hfa : Qj (𝓡 n) 𝓘(ℝ, ℝ) (fun y => a y j k) (c.symm z) :=
        (ha.contMDiffAt (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)
      rw [mvfderiv_comp_apply z hfa hc (EuclideanSpace.single i 1), ← ht]
      rfl
    exact (congrArg (mvfderiv (𝓡 n) (fun y => a y j k) x) (hframe i hx)).trans hfd.symm
  rw [vS5, map_neg, map_sum] at jU
  simp only [map_smul, smul_eq_mul, o5d _ _ hx, vS6, lC] at jU
  change fderiv ℝ (fun w => a (c.symm w) j k) z (EuclideanSpace.single i 1) = _
  rw [Finset.sum_add_distrib]
  linarith
theorem cR0
    (g : RiemannianMetric n M) (x0 : M) :
    let V := Qa ℝ (Fin n)
    let e := trivializationAt V (Qb (𝓡 n)) x0
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    let theta := e.localFrameCoeff (𝓡 n) b
    let G := fun y : M =>
      ContinuousLinearMap.inCoordinates V (Qb (𝓡 n))
        (V →L[ℝ] ℝ) (fun z => Qb (𝓡 n) z →L[ℝ] ℝ)
        x0 y x0 y (g.inner y)
    let a := fun (y : M) (i j : Fin n) =>
      (ContinuousLinearMap.inverse (G y) (EuclideanSpace.proj j)) i
    ∀ x ∈ e.baseSet, ∀ i j : Fin n,
      a x i j = ∑ r, theta i x ((g.orthonormalBasis x) r) *
        theta j x ((g.orthonormalBasis x) r) := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  dsimp only
  let V := Qa ℝ (Fin n)
  let e := trivializationAt V (Qb (𝓡 n)) x0
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let theta := e.localFrameCoeff (𝓡 n) b
  let G := fun y : M =>
    ContinuousLinearMap.inCoordinates V (Qb (𝓡 n))
      (V →L[ℝ] ℝ) (fun z => Qb (𝓡 n) z →L[ℝ] ℝ)
      x0 y x0 y (g.inner y)
  let a := fun (y : M) (i j : Fin n) =>
    (ContinuousLinearMap.inverse (G y) (EuclideanSpace.proj j)) i
  intro x hx i j
  change a x i j = _
  have lX (p : Fin n) (v : Qb (𝓡 n) x) :
      theta p x v = (e.continuousLinearMapAt ℝ x v) p := by
    have hh := e.localFrameCoeff_apply_of_mem_baseSet (I := 𝓡 n) b hx
      (FiberBundle.extend V v) p
    rw [FiberBundle.extend_apply_self] at hh
    change theta p x v = _ at hh
    rw [hh]
    simp only [Trivialization.basisAt, Module.Basis.map_repr, LinearEquiv.symm_symm,
      LinearEquiv.trans_apply, b, OrthonormalBasis.coe_toBasis_repr_apply,
      Trivialization.linearEquivAt_apply]
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ e hx]
    rfl
  have d7 (v w : V) :
      G x v w = g.inner x (e.symmL ℝ x v) (e.symmL ℝ x w) := by
    dsimp only [G]
    rw [inCoordinates_apply_eq₂
      (F₁ := V) (F₂ := V) (F₃ := ℝ)
      (E₁ := TangentSpace (𝓡 n)) (E₂ := TangentSpace (𝓡 n))
      (E₃ := fun _ : M => ℝ) hx hx (by simp)]
    rw [← Trivialization.symmL_apply (R := ℝ) e hx v,
      ← Trivialization.symmL_apply (R := ℝ) e hx w]
    simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq]
  have acg : RiemannianMetric.ahF (fun _ : ℝ => g) Set.univ :=
    (g.contMDiff.comp contMDiff_snd).contMDiffOn
  have hGi : (G x).IsInvertible :=
    (bI5 acg x0).1 (0, x) hx
  let raised := e.symmL ℝ x ((G x).inverse (EuclideanSpace.proj j))
  have vS7 : theta i x raised = a x i j := by
    rw [lX]
    change (e.continuousLinearMapAt ℝ x
      (e.symmL ℝ x ((G x).inverse (EuclideanSpace.proj j)))) i = _
    rw [Trivialization.continuousLinearMapAt_symmL _ hx]
  have hpair (v : Qb (𝓡 n) x) :
      g.inner x raised v = theta j x v := by
    calc
      _ = G x ((G x).inverse (EuclideanSpace.proj j))
          (e.continuousLinearMapAt ℝ x v) := by
        rw [d7, Trivialization.symmL_continuousLinearMapAt _ hx]
      _ = (e.continuousLinearMapAt ℝ x v) j := by
        rw [hGi.self_apply_inverse]
        rfl
      _ = _ := (lX j v).symm
  let o := g.orthonormalBasis x
  have hsum : (∑ r, g.inner x (o r) raised * theta i x (o r)) = theta i x raised := by
    have hh := o.sum_repr' raised
    change (∑ r, g.inner x (o r) raised • o r) = raised at hh
    simpa only [map_sum, map_smul, smul_eq_mul] using
      congrArg (theta i x) hh
  calc
    a x i j = theta i x raised := vS7.symm
    _ = ∑ r, g.inner x (o r) raised * theta i x (o r) := hsum.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [g.symm x (o r) raised, hpair (o r)]
      exact mul_comm _ _
theorem o3q
    {σ ι κ V : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ]
    [Qf V] [Qi ℝ V]
    (G : V →L[ℝ] V →L[ℝ] ℝ)
    (a : ι → ι → ℝ) (c : κ → ι → ℝ)
    (ha : ∀ i j, a i j = ∑ p, c p i * c p j)
    (K L : (σ → ι) → V) :
    (∑ α : σ → ι, ∑ β : σ → ι,
      (∏ s, a (α s) (β s)) * G (K α) (L β)) =
      ∑ γ : σ → κ,
        G (∑ α : σ → ι, (∏ s, c (γ s) (α s)) • K α)
          (∑ β : σ → ι, (∏ s, c (γ s) (β s)) • L β) := by
  classical
  let coeff : (σ → κ) → (σ → ι) → ℝ := fun γ α => ∏ s, c (γ s) (α s)
  have aiL (α β : σ → ι) :
      (∏ s, a (α s) (β s)) = ∑ γ : σ → κ, coeff γ α * coeff γ β := by
    simp_rw [ha]
    simpa only [coeff, Finset.prod_mul_distrib] using
      (Fintype.prod_sum (fun (s : σ) (p : κ) => c p (α s) * c p (β s)))
  have hex (γ : σ → κ) :
      G (∑ α : σ → ι, coeff γ α • K α) (∑ β : σ → ι, coeff γ β • L β) =
        ∑ α : σ → ι, ∑ β : σ → ι,
          (coeff γ α * coeff γ β) * G (K α) (L β) := by
    simp only [map_sum, map_smul, sum_apply, smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β _
    ring
  calc
    _ = ∑ α : σ → ι, ∑ β : σ → ι,
        (∑ γ : σ → κ, coeff γ α * coeff γ β) * G (K α) (L β) := by
      simp only [aiL]
    _ = ∑ γ : σ → κ, ∑ α : σ → ι, ∑ β : σ → ι,
        (coeff γ α * coeff γ β) * G (K α) (L β) := by
      symm
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro α _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro β _
      exact (Finset.sum_mul ..).symm
    _ = _ := Finset.sum_congr rfl fun γ _ => (hex γ).symm
end PoincareMT.bY.Local
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.bY
variable {n : ℕ} {M : Type*} [Qc M] [T2Space M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {T' T : ℝ}
theorem wkG
    (F : bY n M (Ioo T' T)) (hT : T' < 0 ∧ 0 < T)
    (e : Qa ℝ (Fin n) → M) (x : Qa ℝ (Fin n))
    {K : ℝ} (hK : 0 ≤ K)
    (kq : ∀ t ∈ Ioo T' T, (F.connection t).iQ (e x) ≤ K)
    {t : ℝ} (ht : t ∈ Ioo T' T) (v : Qa ℝ (Fin n)) :
    Real.exp (-(2 * (n : ℝ) ^ 3 * K) * (T - T')) *
        (F.metric 0).c7 e x v v ≤
      (F.metric t).c7 e x v v ∧
    (F.metric t).c7 e x v v ≤
      Real.exp ((2 * (n : ℝ) ^ 3 * K) * (T - T')) *
        (F.metric 0).c7 e x v v := by
  let w := mfderiv (𝓡 n) (𝓡 n) e x v
  have hnonneg (τ : ℝ) : 0 ≤ (F.metric τ).inner (e x) w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact ((F.metric τ).pos (e x) w hw).le
  have m5 : ∀ τ ∈ Ioo T' T, |(F.connection τ).e4 (e x) w w| ≤
      ((n : ℝ) ^ 3 * K) * (F.metric τ).inner (e x) w w := by
    intro τ hτ
    have h := (F.connection τ).bxt (e x) w
    have hdim : Module.finrank ℝ (Qb (𝓡 n) (e x)) = n :=
      finrank_euclideanSpace_fin
    simp only [Fintype.card_fin, hdim] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (kq τ hτ) (by positivity)) (hnonneg τ))
  have h := F.cHo (convex_Ioo T' T) (Subset.refl _)
    (e x) w ((n : ℝ) ^ 3 * K) m5 hT ht
  have htime : |t - 0| ≤ T - T' := by
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, hT.1, hT.2]
  have hC : 0 ≤ 2 * ((n : ℝ) ^ 3 * K) := by positivity
  change Real.exp (-(2 * (n : ℝ) ^ 3 * K) * (T - T')) *
      (F.metric 0).inner (e x) w w ≤ (F.metric t).inner (e x) w w ∧
    (F.metric t).inner (e x) w w ≤
      Real.exp ((2 * (n : ℝ) ^ 3 * K) * (T - T')) * (F.metric 0).inner (e x) w w
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ?_) (hnonneg 0)) h.1
    nlinarith [mul_le_mul_of_nonneg_left htime hC]
  · apply h.2.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ?_) (hnonneg 0))
    nlinarith [mul_le_mul_of_nonneg_left htime hC]
end PoincareMT.bY
end
section
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem c0D (D : aO g) (x : M)
    (hsec : ∀ v w : Qb (𝓡 n) x, 0 ≤ D.jW x v w v w)
    (v : Qb (𝓡 n) x) : 0 ≤ D.e4 x v v := by
  exact Finset.sum_nonneg fun i _ ↦ hsec v (g.orthonormalBasis x i)
theorem ffU (D : aO g) (x : M)
    (hsec : ∀ v w : Qb (𝓡 n) x, 0 ≤ D.jW x v w v w) :
    0 ≤ D.aF x := by
  exact Finset.sum_nonneg fun i _ ↦
    c0D D x hsec (g.orthonormalBasis x i)
set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
theorem ljq
    (D : aO g) (x : M)
    (hsec : ∀ v w : Qb (𝓡 n) x, 0 ≤ D.jW x v w v w)
    (hscalar : D.aF x = 0)
    (u v w z : Qb (𝓡 n) x) : D.jW x u v w z = 0 := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E := Qb (𝓡 n) x
  let b := g.orthonormalBasis x
  have hzero (B : LinearMap.BilinForm ℝ E) (hB : B.IsSymm)
      (hp : ∀ a, 0 ≤ B a a) (ht : ∑ i, B (b i) (b i) = 0) :
      ∀ a c, B a c = 0 := by
    have hd := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hp (b i))).mp ht
    have hk (i : Fin (Module.finrank ℝ E)) : B (b i) = 0 := by
      exact LinearMap.mem_ker.mp ((B.apply_apply_same_eq_zero_iff hp
        (LinearMap.BilinForm.isSymm_iff.mp hB)).mp
        (hd i (Finset.mem_univ i)))
    intro a c
    rw [← b.sum_repr a, map_sum]
    simp only [map_smul, hk,
      LinearMap.zero_apply, smul_zero, Finset.sum_const_zero]
  obtain ⟨A, hA⟩ := (isSmoothCovariantTensor_ricciEvaluation D).1 x
  have m5 (a c : E) : D.e4 x a c = A ![a, c] := hA ![a, c]
  have hu0 (a c d : E) : Function.update ![a, c] 0 d = ![d, c] := by
    ext i
    fin_cases i <;> simp [Function.update]
  have hu1 (a c d : E) : Function.update ![a, c] 1 d = ![a, d] := by
    ext i
    fin_cases i <;> simp [Function.update]
  have uYJ (a c d : E) : D.e4 x (a + c) d = D.e4 x a d + D.e4 x c d := by
    simp only [m5]
    simpa only [hu0] using A.map_update_add ![a, d] 0 a c
  have ljr (a c d : E) : D.e4 x d (a + c) = D.e4 x d a + D.e4 x d c := by
    simp only [m5]
    simpa only [hu1] using A.map_update_add ![d, a] 1 a c
  have uYK (s : ℝ) (a c : E) : D.e4 x (s • a) c = s • D.e4 x a c := by
    simp only [m5]
    simpa only [hu0] using A.map_update_smul ![a, c] 0 s a
  have uYL (s : ℝ) (a c : E) : D.e4 x a (s • c) = s • D.e4 x a c := by
    simp only [m5]
    simpa only [hu1] using A.map_update_smul ![a, c] 1 s c
  let B : LinearMap.BilinForm ℝ E :=
    { toFun := fun a ↦
        { toFun := fun c ↦ D.e4 x a c
          map_add' := fun c d ↦ ljr c d a
          map_smul' := fun s c ↦ uYL s a c }
      map_add' := by intro a c; ext d; exact uYJ a c d
      map_smul' := by intro s a; ext c; exact uYK s a c }
  have a8J : B.IsSymm := ⟨fun a c ↦ ricci_symm D x a c⟩
  have am1 (a : E) : 0 ≤ B a a := c0D D x hsec a
  have uYM (a c : E) : D.e4 x a c = 0 := hzero B a8J am1 hscalar a c
  obtain ⟨T, hT⟩ := (isSmoothCovariantTensor_riemannEvaluation D).1 x
  have hR (a c d e : E) : D.jW x a c d e = T ![a, c, d, e] :=
    hT ![a, c, d, e]
  have hv0 (a c d e f : E) : Function.update ![a, c, d, e] 0 f = ![f, c, d, e] := by
    ext i
    fin_cases i <;> simp [Function.update]
  have hv1 (a c d e f : E) : Function.update ![a, c, d, e] 1 f = ![a, f, d, e] := by
    ext i
    fin_cases i <;> simp [Function.update]
  have hv2 (a c d e f : E) : Function.update ![a, c, d, e] 2 f = ![a, c, f, e] := by
    ext i
    fin_cases i <;> simp [Function.update]
  have hv3 (a c d e f : E) : Function.update ![a, c, d, e] 3 f = ![a, c, d, f] := by
    ext i
    fin_cases i <;> simp [Function.update]
  have uYN (a a' c d e : E) : D.jW x (a + a') c d e =
      D.jW x a c d e + D.jW x a' c d e := by
    simp only [hR]
    simpa only [hv0] using T.map_update_add ![a, c, d, e] 0 a a'
  have uYO (a c c' d e : E) : D.jW x a (c + c') d e =
      D.jW x a c d e + D.jW x a c' d e := by
    simp only [hR]
    simpa only [hv1] using T.map_update_add ![a, c, d, e] 1 c c'
  have oLG (a c d d' e : E) : D.jW x a c (d + d') e =
      D.jW x a c d e + D.jW x a c d' e := by
    simp only [hR]
    simpa only [hv2] using T.map_update_add ![a, c, d, e] 2 d d'
  have uYP (a c d e e' : E) : D.jW x a c d (e + e') =
      D.jW x a c d e + D.jW x a c d e' := by
    simp only [hR]
    simpa only [hv3] using T.map_update_add ![a, c, d, e] 3 e e'
  have lh2 (s : ℝ) (a c d e : E) : D.jW x a (s • c) d e =
      s • D.jW x a c d e := by
    simp only [hR]
    simpa only [hv1] using T.map_update_smul ![a, c, d, e] 1 s c
  have uYQ (s : ℝ) (a c d e : E) : D.jW x a c d (s • e) =
      s • D.jW x a c d e := by
    simp only [hR]
    simpa only [hv3] using T.map_update_smul ![a, c, d, e] 3 s e
  have dlZ (a c e : E) : D.jW x a c a e = 0 := by
    let C : LinearMap.BilinForm ℝ E :=
      { toFun := fun v ↦
          { toFun := fun z ↦ D.jW x a v a z
            map_add' := fun z z' ↦ uYP a v a z z'
            map_smul' := fun s z ↦ uYQ s a v a z }
        map_add' := by intro v v'; ext z; exact uYO a v v' a z
        map_smul' := by intro s v; ext z; exact lh2 s a v a z }
    have bB9 : C.IsSymm := ⟨fun v z ↦ cf3 D x a v a z⟩
    have hCpos (v : E) : 0 ≤ C v v := hsec a v
    exact hzero C bB9 hCpos (uYM a a) c e
  have aA8 (a c d e : E) :
      D.jW x a c d e + D.jW x d c a e = 0 := by
    have h := dlZ (a + d) c e
    rw [uYN, oLG, oLG, dlZ, dlZ] at h
    simpa only [zero_add, add_zero] using h
  have hp1 := aA8 u v w z
  have hp2 := aA8 v w u z
  have hs1 := awa D x w v u z
  have hs2 := awa D x u w v z
  have hc := cqY D x u v w z
  linarith only [hp1, hp2, hs1, hs2, hc]
theorem uYR
    (D : aO g) (x : M)
    (hsec : ∀ v w : Qb (𝓡 n) x, 0 ≤ D.jW x v w v w)
    (hscalar : D.aF x = 0) : D.iQ x = 0 := by
  simp [aO.iQ,
    ljq D x hsec hscalar]
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle
open Set
universe u
namespace PoincareMT.aaH
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem uY4
    (D : aO g) (m : ℝ)
    (hmin : ∀ (y : M) (v : Qb (𝓡 n) y),
      m * g.inner y v v ≤ D.e4 y v v)
    (x : M) (u : Qb (𝓡 n) x)
    (aag : D.e4 x u u = m * g.inner x u u) :
    0 ≤ D.agS D.v9 x ![u, u] := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let G : r6 n M 2 := fun y v ↦ g.inner y (v 0) (v 1)
  have hG : vX G := by
    constructor
    · intro y
      refine ⟨MultilinearMap.mk' (R := ℝ) (G y) ?_ ?_, fun _ ↦ rfl⟩
      · intro v i a b
        fin_cases i <;> simp [G, Function.update, map_add, add_apply]
      · intro v i s a
        fin_cases i <;> simp [G, Function.update, map_smul, smul_apply]
    · intro U hU X hX
      exact (hX 0).inner_bundle (hX 1)
  have hR : vX D.v9 := isSmoothCovariantTensor_ricciEvaluation D
  let S : r6 n M 2 := fun y v ↦ D.v9 y v - m * G y v
  have hS : vX S := by
    constructor
    · intro y
      obtain ⟨A, hA⟩ := hR.1 y
      obtain ⟨B, hB⟩ := hG.1 y
      refine ⟨A - m • B, ?_⟩
      intro v
      simp only [S, hA, hB, sub_apply, smul_apply, smul_eq_mul]
    · intro U hU X hX
      exact (hR.2 U hU X hX).sub (contMDiffOn_const.mul (hG.2 U hU X hX))
  have fO : D.j7 S = D.j7 D.v9 := by
    have aGy (y : M) (a b c : Qb (𝓡 n) y) :
        D.j7 S y ![a, b, c] =
          D.j7 D.v9 y ![a, b, c] := by
      let E := Qa ℝ (Fin n)
      let e := trivializationAt E (Qb (𝓡 n) : M → Type _) y
      have hy : y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' y
      let X := FiberBundle.extend E b
      let Y := FiberBundle.extend E c
      have hX := (avC b).contMDiffAt (e.open_baseSet.mem_nhds hy)
      have hY := (avC c).contMDiffAt (e.open_baseSet.mem_nhds hy)
      let f := fun z ↦ D.e4 z (X z) (Y z)
      let k := fun z ↦ g.inner z (X z) (Y z)
      have hf : Qj (𝓡 n) 𝓘(ℝ, ℝ) f y :=
        ((iby D e.open_baseSet (avC b)
          (avC c)).contMDiffAt
            (e.open_baseSet.mem_nhds hy)).mdifferentiableAt (by simp)
      have hk : Qj (𝓡 n) 𝓘(ℝ, ℝ) k y :=
        (hX.inner_bundle hY).mdifferentiableAt (by simp)
      have hmk : mvfderiv (𝓡 n) (fun z ↦ m * k z) y = m • mvfderiv (𝓡 n) k y := by
        rw [mvfderiv_fun_mul mdifferentiableAt_const hk]
        simp only [mvfderiv_const, smul_zero, add_zero]
      have hsub : mvfderiv (𝓡 n) (fun z ↦ f z - m * k z) y =
          mvfderiv (𝓡 n) f y - m • mvfderiv (𝓡 n) k y := by
        have he := mvfderiv_fun_sub hf ((mdifferentiableAt_const (c := m)).mul hk)
        simpa only [Pi.mul_def, hmk] using! he
      have d7 : mvfderiv (𝓡 n) k y a =
          g.inner y (D.connection X y a) c + g.inner y b (D.connection Y y a) := by
        simpa only [FiberBundle.extend_apply_self] using!
          bFF D (FiberBundle.extend E a)
            (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
      have hDS : D.j7 S y ![a, b, c] =
          mvfderiv (𝓡 n) (fun z ↦ f z - m * k z) y a -
            ((D.e4 y (D.connection X y a) c - m * g.inner y (D.connection X y a) c) +
              (D.e4 y b (D.connection Y y a) - m * g.inner y b (D.connection Y y a))) := by
        simp [aO.j7, S, G, aO.v9,
          Fin.sum_univ_succ, Function.update, f, k, X, Y, E]
        ring
      have hDR : D.j7 D.v9 y ![a, b, c] =
          mvfderiv (𝓡 n) f y a -
            (D.e4 y (D.connection X y a) c + D.e4 y b (D.connection Y y a)) := by
        simp [aO.j7, aO.v9,
          Fin.sum_univ_succ, Function.update, f, X, Y, E]
      rw [hDS, hDR, hsub]
      simp only [sub_apply, smul_apply, smul_eq_mul, d7]
      ring
    funext y v
    have hv : v = ![v 0, v 1, v 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hv]
    exact aGy y _ _ _
  have kJ : D.aaC S 2 =
      D.aaC D.v9 2 := by
    simp only [aO.aaC, fO]
  have bgJ : D.agS S = D.agS D.v9 := by
    funext y v
    simp only [aO.agS, kJ]
  have hsymm (y : M) (a b : Qb (𝓡 n) y) : S y ![a, b] = S y ![b, a] := by
    change D.e4 y a b - m * g.inner y a b = D.e4 y b a - m * g.inner y b a
    rw [ricci_symm D y a b, g.symm y a b]
  rw [← bgJ]
  apply uYV D hS hsymm isOpen_univ (mem_univ x)
    (fun y _ a ↦ sub_nonneg.mpr (hmin y a)) u
  exact sub_eq_zero.mpr aag
end PoincareMT.aaH
end
section
open scoped Manifold ContDiff Bundle BigOperators
open Set Function
universe u
namespace PoincareMT.aaH
section Algebra
variable {E : Type*} [Qf E] [InnerProductSpace ℝ E]
private noncomputable def eOp
    (A : Qx ℝ (fun _ : Fin 2 ↦ E) ℝ) : LinearMap.BilinForm ℝ E :=
  (MultilinearMap.ofSubsingleton ℝ E (E →ₗ[ℝ] ℝ) (0 : Fin 1)).symm A.curryRight
private theorem fMQ (A : Qx ℝ (fun _ : Fin 2 ↦ E) ℝ)
    (a b : E) : eOp A a b = A ![a, b] := by
  apply congrArg A
  funext i
  fin_cases i <;> rfl
private theorem esm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : LinearMap.BilinForm ℝ E)
    (b : Jb ι ℝ E) (c : Jb κ ℝ E) :
    (∑ i, B (b i) (b i)) = ∑ j, B (c j) (c j) := by
  classical
  calc
    _ = ∑ i, ∑ j, inner ℝ (c j) (b i) * B (b i) (c j) := by
      apply Finset.sum_congr rfl
      intro i hi
      conv_lhs => arg 2; rw [← c.sum_repr' (b i)]
      simp only [map_sum, map_smul, smul_eq_mul]
    _ = ∑ j, ∑ i, inner ℝ (c j) (b i) * B (b i) (c j) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have h := congrArg (fun a : E ↦ B a (c j)) (b.sum_repr' (c j))
      simp only [map_sum, LinearMap.sum_apply, map_smul,
        LinearMap.smul_apply, smul_eq_mul] at h
      rw [← h]
      apply Finset.sum_congr rfl
      intro i hi
      rw [real_inner_comm (c j) (b i)]
private theorem ljv {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C B : LinearMap.BilinForm ℝ E)
    (b : Jb ι ℝ E) (c : Jb κ ℝ E) :
    (∑ i, ∑ j, C (b i) (b j) * B (b i) (b j)) =
      ∑ i, ∑ j, C (c i) (c j) * B (c i) (c j) := by
  classical
  calc
    _ = ∑ j, ∑ i, C (b i) (b j) * B (b i) (b j) := Finset.sum_comm
    _ = ∑ j, ∑ i, C (c i) (b j) * B (c i) (b j) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact esm
        (LinearMap.BilinForm.linMulLin (C.flip (b j)) (B.flip (b j))) b c
    _ = ∑ i, ∑ j, C (c i) (b j) * B (c i) (b j) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      exact esm (LinearMap.BilinForm.linMulLin (C (c i)) (B (c i))) b c
private noncomputable def gwO
    (T : Qx ℝ (fun _ : Fin 4 ↦ E) ℝ) (a c : E) :
    LinearMap.BilinForm ℝ E :=
  eOp ((T.curryMid 2 c).curryLeft a)
private theorem ljw
    (T : Qx ℝ (fun _ : Fin 4 ↦ E) ℝ) (a b c d : E) :
    gwO T a c b d = T ![a, b, c, d] := by
  rw [gwO, fMQ]
  apply congrArg T
  funext i
  fin_cases i <;> rfl
private noncomputable def ljx
    (T : Qx ℝ (fun _ : Fin 4 ↦ E) ℝ) (b d : E) :
    LinearMap.BilinForm ℝ E :=
  eOp ((T.curryMid 3 d).curryMid 1 b)
private theorem uY7
    (T : Qx ℝ (fun _ : Fin 4 ↦ E) ℝ) (a b c d : E) :
    ljx T b d a c = T ![a, b, c, d] := by
  rw [ljx, fMQ]
  apply congrArg T
  funext i
  fin_cases i <;> rfl
private noncomputable def ffW {ι : Type*} [Fintype ι]
    (b : Jb ι ℝ E) (T : Qx ℝ (fun _ : Fin 4 ↦ E) ℝ)
    (B : LinearMap.BilinForm ℝ E) : LinearMap.BilinForm ℝ E :=
  (2 : ℝ) • (∑ i, ∑ j, B (b i) (b j) • ljx T (b i) (b j)) -
    (2 : ℝ) • ∑ i, LinearMap.BilinForm.linMulLin (B.flip (b i)) (B (b i))
private theorem oLN {ι : Type*} [Fintype ι]
    (b : Jb ι ℝ E) (T : Qx ℝ (fun _ : Fin 4 ↦ E) ℝ)
    (B : LinearMap.BilinForm ℝ E) (a c : E) :
    ffW b T B a c =
      2 * (∑ i, ∑ j, T ![a, b i, c, b j] * B (b i) (b j)) -
        2 * (∑ i, B a (b i) * B (b i) c) := by
  classical
  simp only [ffW, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.BilinForm.linMulLin_apply,
    uY7, smul_eq_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  exact mul_comm _ _
end Algebra
set_option maxHeartbeats 800000 in
private theorem uY8
    (R : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (B : Fin 3 → Fin 3 → ℝ)
    (epsilon : ℝ)
    (fO : ∀ a b c d, R a b c d = -R b a c d)
    (hlast : ∀ a b c d, R a b c d = -R a b d c)
    (hpair : ∀ a b c d, R a b c d = R c d a b)
    (hsymm : ∀ a b, B a b = B b a)
    (htrace : ∀ a b, B a b = ∑ i, R a i b i)
    (h00 : B 0 0 = -epsilon) (h01 : B 0 1 = 0) (h02 : B 0 2 = 0) :
    2 * (∑ i, ∑ j, R 0 i 0 j * B i j) - 2 * (∑ i, B 0 i * B i 0) -
      2 * epsilon * B 0 0 + epsilon * ((∑ i, B i i) + epsilon) =
        (B 1 1 - B 2 2) ^ 2 + 4 * (B 1 2) ^ 2 := by
  have hf (a c d) : R a a c d = 0 := by linarith only [fO a a c d]
  have hl (a b c) : R a b c c = 0 := by linarith only [hlast a b c c]
  have hrev (a b) : R b a b a = R a b a b := by
    rw [fO b a b a, hlast a b b a, neg_neg]
  have hd0 := htrace 0 0
  have hd1 := htrace 1 1
  have hd2 := htrace 2 2
  have hc := htrace 1 2
  norm_num [Fin.sum_univ_succ, hf, hl] at hd0 hd1 hd2 hc
  rw [h00] at hd0
  rw [hrev 0 1] at hd1
  rw [hrev 0 2, hrev 1 2] at hd2
  have hRa : R 0 1 0 1 = (-epsilon + B 1 1 - B 2 2) / 2 := by
    linarith only [hd0, hd1, hd2]
  have hRb : R 0 2 0 2 = (-epsilon + B 2 2 - B 1 1) / 2 := by
    linarith only [hd0, hd1, hd2]
  have hRc : R 0 1 0 2 = B 1 2 := by
    rw [fO 1 0 2 0, hlast 0 1 2 0, neg_neg] at hc
    exact hc.symm
  have hRd : R 0 2 0 1 = B 1 2 := (hpair 0 2 0 1).trans hRc
  norm_num [Fin.sum_univ_succ, hf, hl, h00, h01, h02,
    hRa, hRb, hRc, hRd, hsymm 2 1]
  ring
set_option maxHeartbeats 1200000 in
private theorem uY9
    {E : Type*} [Qf E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ι : Type*} [Fintype ι] (b : Jb ι ℝ E)
    (T : Qx ℝ (fun _ : Fin 4 ↦ E) ℝ) (B : LinearMap.BilinForm ℝ E)
    (hdim : Module.finrank ℝ E = 3)
    (fO : ∀ a b c d, T ![a, b, c, d] = -T ![b, a, c, d])
    (hlast : ∀ a b c d, T ![a, b, c, d] = -T ![a, b, d, c])
    (hpair : ∀ a b c d, T ![a, b, c, d] = T ![c, d, a, b])
    (hsymm : ∀ a c, B a c = B c a)
    (htrace : ∀ a c, B a c = ∑ i, T ![a, b i, c, b i])
    (epsilon : ℝ) (hshift : ∀ a, 0 ≤ B a a + epsilon * inner ℝ a a)
    (u : E) (aag : B u u + epsilon * inner ℝ u u = 0) :
    -epsilon * ((∑ i, B (b i) (b i)) + epsilon) * inner ℝ u u ≤
      ffW b T B u u - 2 * epsilon * B u u := by
  classical
  by_cases hu : u = 0
  · subst u
    simp
  let S : LinearMap.BilinForm ℝ E := B + epsilon • innerₗ E
  have uZa : S.IsSymm := ⟨fun a c ↦ by
    change B a c + epsilon * inner ℝ a c = B c a + epsilon * inner ℝ c a
    rw [hsymm a c, real_inner_comm a c]⟩
  have aAO (a : E) : 0 ≤ S a a := hshift a
  have kLu : S u u = 0 := aag
  have aNB : S u = 0 := LinearMap.mem_ker.mp
    ((S.apply_apply_same_eq_zero_iff aAO
      (LinearMap.BilinForm.isSymm_iff.mp uZa)).mp kLu)
  let v0 : E := ‖u‖⁻¹ • u
  have hv0 : ‖v0‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hu
  have hon : Orthonormal ℝ
      (({0} : Set (Fin 3)).domRestrict (fun _ : Fin 3 ↦ v0)) := by
    let : Subsingleton ↥({0} : Set (Fin 3)) := Set.subsingleton_singleton.coe_sort
    exact ⟨fun _ ↦ hv0, Subsingleton.pairwise⟩
  obtain ⟨e, he⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (E := E) (ι := Fin 3) (v := fun _ ↦ v0) (s := {0})
    (by simpa using hdim) hon
  have he0 : e 0 = ‖u‖⁻¹ • u := he 0 (Set.mem_singleton 0)
  have jg : ‖u‖ • e 0 = u := by
    rw [he0, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]
  have uZb : S (e 0) = 0 := by rw [he0, map_smul, aNB, smul_zero]
  have hrow (i : Fin 3) :
      B (e 0) (e i) = -epsilon * (if (0 : Fin 3) = i then 1 else 0) := by
    have h := congrArg (fun L : E →ₗ[ℝ] ℝ ↦ L (e i)) uZb
    change B (e 0) (e i) + epsilon * inner ℝ (e 0) (e i) = 0 at h
    rw [e.inner_eq_ite] at h
    linarith only [h]
  have ljy (a c : E) : B a c = ∑ i, T ![a, e i, c, e i] := by
    calc
      _ = ∑ i, gwO T a c (b i) (b i) := by
        simpa only [ljw] using htrace a c
      _ = ∑ i, gwO T a c (e i) (e i) :=
        esm (gwO T a c) b e
      _ = _ := by simp only [ljw]
  have hscalar : (∑ i, B (b i) (b i)) = ∑ i, B (e i) (e i) := esm B b e
  have hQ : ffW b T B (e 0) (e 0) =
      2 * (∑ i, ∑ j, T ![e 0, e i, e 0, e j] * B (e i) (e j)) -
        2 * (∑ i, B (e 0) (e i) * B (e i) (e 0)) := by
    rw [oLN]
    have hC := ljv (gwO T (e 0) (e 0)) B b e
    simp only [ljw] at hC
    have hSq := esm
      (LinearMap.BilinForm.linMulLin (B (e 0)) (B.flip (e 0))) b e
    exact congrArg₂ (fun a c : ℝ ↦ 2 * a - 2 * c) hC hSq
  have hframe := uY8
    (fun i j k l ↦ T ![e i, e j, e k, e l]) (fun i j ↦ B (e i) (e j)) epsilon
    (fun i j k l ↦ fO (e i) (e j) (e k) (e l))
    (fun i j k l ↦ hlast (e i) (e j) (e k) (e l))
    (fun i j k l ↦ hpair (e i) (e j) (e k) (e l))
    (fun i j ↦ hsymm (e i) (e j)) (fun i j ↦ ljy (e i) (e j))
    (by simpa using hrow 0) (by simpa using hrow 1) (by simpa using hrow 2)
  have hnon : 0 ≤ ffW b T B (e 0) (e 0) - 2 * epsilon * B (e 0) (e 0) +
      epsilon * ((∑ i, B (b i) (b i)) + epsilon) := by
    rw [hQ, hscalar, hframe]
    positivity
  have oLO (L : LinearMap.BilinForm ℝ E) :
      L u u = ‖u‖ ^ 2 * L (e 0) (e 0) := by
    calc
      _ = L (‖u‖ • e 0) (‖u‖ • e 0) :=
        congrArg₂ (fun a c : E ↦ L a c) jg.symm jg.symm
      _ = _ := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
  rw [oLO B, oLO (ffW b T B), real_inner_self_eq_norm_sq]
  have abK := mul_nonneg (sq_nonneg ‖u‖) hnon
  nlinarith only [abK]
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem uY6
    (D : aO g) (x : M) (epsilon : ℝ)
    (hshift : ∀ v : Qb (𝓡 3) x,
      0 ≤ D.e4 x v v + epsilon * g.inner x v v)
    (u : Qb (𝓡 3) x)
    (aag : D.e4 x u u + epsilon * g.inner x u u = 0) :
    -epsilon * (D.aF x + epsilon) * g.inner x u u ≤
      D.bhf x u u - 2 * epsilon * D.e4 x u u := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E := Qb (𝓡 3) x
  let : FiniteDimensional ℝ E := VectorBundle.finiteDimensional ℝ
    (Qa ℝ (Fin 3)) (Qb (𝓡 3) : M → Type _) x
  let b := g.orthonormalBasis x
  obtain ⟨T, hT⟩ := (isSmoothCovariantTensor_riemannEvaluation D).1 x
  obtain ⟨A, hA⟩ := (isSmoothCovariantTensor_ricciEvaluation D).1 x
  let B : LinearMap.BilinForm ℝ E := eOp A
  have hR (a b c d : E) : T ![a, b, c, d] = D.jW x a b c d :=
    (hT ![a, b, c, d]).symm
  have hB (a c : E) : B a c = D.e4 x a c :=
    (fMQ A a c).trans (hA ![a, c]).symm
  have hinner (a c : E) : inner ℝ a c = g.inner x a c := rfl
  have hdim : Module.finrank ℝ E = 3 := by
    change Module.finrank ℝ (Qa ℝ (Fin 3)) = 3
    exact finrank_euclideanSpace_fin
  have fO (a b c d : E) : T ![a, b, c, d] = -T ![b, a, c, d] := by
    simpa only [hR] using awa D x b a c d
  have hlast (a b c d : E) : T ![a, b, c, d] = -T ![a, b, d, c] := by
    simpa only [hR] using ayW D x a b c d
  have hpair (a b c d : E) : T ![a, b, c, d] = T ![c, d, a, b] := by
    simpa only [hR] using cf3 D x a b c d
  have hsymm (a c : E) : B a c = B c a := by simpa only [hB] using ricci_symm D x a c
  have htrace (a c : E) : B a c = ∑ i, T ![a, b i, c, b i] := by
    simp only [hB, hR]
    rfl
  have adD : ffW b T B u u = D.bhf x u u := by
    rw [oLN]
    change 2 * (∑ i, ∑ j, T ![u, b i, u, b j] * B (b i) (b j)) -
      2 * (∑ i, B u (b i) * B (b i) u) =
        2 * (∑ i, ∑ j, D.jW x u (b i) u (b j) * D.e4 x (b i) (b j)) -
          2 * (∑ i, D.e4 x u (b i) * D.e4 x (b i) u)
    apply congrArg₂ (fun a c : ℝ ↦ 2 * a - 2 * c)
    · apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact congrArg₂ (fun a c : ℝ ↦ a * c) (hR u (b i) u (b j)) (hB (b i) (b j))
    · apply Finset.sum_congr rfl
      intro i hi
      exact congrArg₂ (fun a c : ℝ ↦ a * c) (hB u (b i)) (hB (b i) u)
  have hscalar : (∑ i, B (b i) (b i)) = D.aF x := by
    simp only [hB]
    rfl
  have h := uY9 b T B hdim fO hlast hpair hsymm htrace epsilon
    (fun a ↦ by rw [hB a a, hinner a a]; exact hshift a) u
    (by rw [hB u u, hinner u u]; exact aag)
  calc
    _ = -epsilon * ((∑ i, B (b i) (b i)) + epsilon) * inner ℝ u u := by
      rw [hscalar, hinner u u]
    _ ≤ ffW b T B u u - 2 * epsilon * B u u := h
    _ = _ := by rw [adD, hB u u]
end PoincareMT.aaH
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Topology
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.oY
set_option maxHeartbeats 800000 in
theorem d47 {p : ℝ} (C : a37 p) : okT C := by
  let : Qe (Qa ℝ (Fin 1)) (AddCircle p) := C.chartedSpace
  let : Qg (𝓡 1) ∞ (AddCircle p) := C.isManifold
  have hframe : Ql (𝓡 1) ((𝓡 1).prod 𝓘(ℝ, Qa ℝ (Fin 1))) ∞
      (fun q : C.Point => (⟨q, C.frame q⟩ : Qo (𝓡 1) C.Point)) := by
    intro q
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hlocal := C.eLM s
    have hconst : Ql 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞
        (fun r : ℝ => (⟨r, (1 : ℝ)⟩ : Qo 𝓘(ℝ, ℝ) ℝ)) :=
      contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
    have hlift := hconst.contMDiffAt.comp (s : C.Point) hlocal.localInverse_contMDiffAt
    have h := (C.cr3.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp
      (s : C.Point) hlift
    apply h.congr_of_eventuallyEq
    filter_upwards [hlocal.localInverse_open_source.mem_nhds hlocal.localInverse_mem_source]
      with q hq
    change (⟨q, C.frame q⟩ : Qo (𝓡 1) C.Point) =
      ⟨((hlocal.localInverse q : ℝ) : AddCircle p),
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun r : ℝ => (r : AddCircle p))
          (hlocal.localInverse q) 1⟩
    rw [← C.fcD (hlocal.localInverse q), hlocal.localInverse_right_inv hq]
  have hunit (q : C.Point) : C.abN.inner q (C.frame q) (C.frame q) = 1 := by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [C.fcD, C.epV]
    norm_num
  have hnonzero (q : C.Point) : C.frame q ≠ 0 := by
    intro hq
    have h := hunit q
    simp only [hq, map_zero] at h
    norm_num at h
  have hspan (q : C.Point) (V : Qb (𝓡 1) q) : ∃ r : ℝ, r • C.frame q = V :=
    exists_smul_eq_of_finrank_eq_one (by simp [TangentSpace]) (hnonzero q) V
  refine {
    jpd := hframe
    gq3 := hunit
    tPV := ?_
    tPW := ?_
    tPX := ?_ }
  · intro q V
    have hpair := aaH.bFF C.fdy (fun _ => V)
      ((hframe q).mdifferentiableAt (by simp)) ((hframe q).mdifferentiableAt (by simp))
    have heq : (fun y => C.abN.inner y (C.frame y) (C.frame y)) = fun _ => (1 : ℝ) :=
      funext hunit
    rw [heq, mvfderiv_const] at hpair
    rw [C.abN.symm q (C.frame q)] at hpair
    obtain ⟨r, hr⟩ := hspan q (C.fdy.connection C.frame q V)
    rw [← hr] at hpair
    simp only [map_smul, smul_apply, smul_eq_mul, hunit, mul_one] at hpair
    change 0 = r + r at hpair
    have hr0 : r = 0 := by linarith
    rw [← hr, hr0, zero_smul]
  · intro q V W Z T
    obtain ⟨A, hA⟩ := (aaH.isSmoothCovariantTensor_riemannEvaluation C.fdy).1 q
    have hzero : A (fun _ => C.frame q) = 0 := by
      have hs := aaH.awa C.fdy q
        (C.frame q) (C.frame q) (C.frame q) (C.frame q)
      have he : C.fdy.jW q
          (C.frame q) (C.frame q) (C.frame q) (C.frame q) = A (fun _ => C.frame q) :=
        hA (fun _ => C.frame q)
      rw [he] at hs
      linarith
    choose r hr using fun i : Fin 4 => hspan q (![V, W, Z, T] i)
    have heq : ![V, W, Z, T] = fun i => r i • C.frame q := funext fun i => (hr i).symm
    change C.fdy.wX q ![V, W, Z, T] = 0
    rw [hA, heq, A.map_smul_univ, hzero, smul_zero]
  · unfold RiemannianMetric.pathELength
    simp only [pathELength_eq_lintegral_mfderiv_Icc, kJL]
    have hnorm (s : ℝ) : C.abN.cV (C.quotient s)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) C.quotient s 1) = 1 := by
      change Real.sqrt (C.metric.inner (s : AddCircle p)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun r : ℝ => (r : AddCircle p)) s 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun r : ℝ => (r : AddCircle p)) s 1)) = 1
      rw [C.epV]
      norm_num
    simp_rw [hnorm]
    simp [Real.volume_Icc]
end PoincareMT.oY
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped Manifold ContDiff Bundle
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem yK8
    (g : RiemannianMetric n M) {p : ℝ} (C : a37 p)
    (P : bqh C n M) :
    ∃ G : RiemannianMetric (n + 1) P.Point,
      ∀ (q : P.Point) (V W : Qb (𝓡 (n + 1)) q),
        G.inner q V W =
          g.inner q.1 (P.split q V).1 (P.split q W).1 +
            C.abN.inner q.2 (P.split q V).2 (P.split q W).2 := by
  let := P.chartedSpace
  let E := Qa ℝ (Fin (n + 1))
  let Q : (q : P.Point) → Qb (𝓡 (n + 1)) q →L[ℝ]
      Qb (𝓡 (n + 1)) q →L[ℝ] ℝ := fun q =>
    Poincare.Gluing.bZ0 (I := 𝓡 (n + 1)) g Prod.fst q +
      Poincare.Gluing.bZ0 (I := 𝓡 (n + 1)) C.abN Prod.snd q
  have hQ (q : P.Point) (V W : Qb (𝓡 (n + 1)) q) :
      Q q V W = g.inner q.1 (P.split q V).1 (P.split q W).1 +
        C.abN.inner q.2 (P.split q V).2 (P.split q W).2 := by
    change g.inner q.1
        (mfderiv (𝓡 (n + 1)) (𝓡 n) Prod.fst q V)
        (mfderiv (𝓡 (n + 1)) (𝓡 n) Prod.fst q W) +
      C.abN.inner q.2
        (mfderiv (𝓡 (n + 1)) (𝓡 1) Prod.snd q V)
        (mfderiv (𝓡 (n + 1)) (𝓡 1) Prod.snd q W) = _
    rw [← P.bmo, ← P.bmo, ← P.cG2, ← P.cG2]
  have hpos (q : P.Point) (V : Qb (𝓡 (n + 1)) q) (hV : V ≠ 0) :
      0 < Q q V V := by
    rw [hQ]
    by_cases hs : (P.split q V).1 = 0
    · have ht : (P.split q V).2 ≠ 0 := by
        intro ht
        apply hV
        apply (P.split q).injective
        ext <;> simp [hs, ht]
      simpa only [hs, map_zero, zero_apply, zero_add] using
        C.abN.pos q.2 _ ht
    · exact add_pos_of_pos_of_nonneg (g.pos q.1 _ hs)
        (by
          by_cases ht : (P.split q V).2 = 0
          · simp only [ht, map_zero, le_refl]
          · exact (C.abN.pos q.2 _ ht).le)
  have hfst : Ql (𝓡 (n + 1)) (𝓡 n) ∞ (Prod.fst : P.Point → M) :=
    contMDiff_fst.comp P.aI7
  have hsnd : Ql (𝓡 (n + 1)) (𝓡 1) ∞ (Prod.snd : P.Point → C.Point) :=
    contMDiff_snd.comp P.aI7
  refine ⟨{
    inner := Q
    symm := fun q V W => by rw [hQ, hQ, g.symm, C.abN.symm]
    pos := hpos
    isVonNBounded := fun q => g78 (F := E) (Q q) (hpos q)
    contMDiff := ?_
  }, hQ⟩
  intro q
  exact (Poincare.Gluing.gnU g (hfst q)).add_section
    (Poincare.Gluing.gnU C.abN (hsnd q))
end PoincareMT.oY
end
section
set_option backward.isDefEq.respectTransparency false
open Set
namespace PoincareMT.acL
theorem eQU {X E : Type*} [Qc X]
    [Qf E] [Qi ℝ E] [FiniteDimensional ℝ E]
    {K : Set X} (hK : Qq K) (B : X → E →L[ℝ] E →L[ℝ] ℝ)
    (hB : Qk B K)
    (hpos : ∀ x ∈ K, ∀ v : E, v ≠ 0 → 0 < B x v v) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ v : E, c * ‖v‖ ^ 2 ≤ B x v v := by
  have hcont : Qk (fun z : X × E ↦ B z.1 z.2 z.2)
      (K ×ˢ Metric.sphere (0 : E) 1) :=
    ((hB.comp continuous_fst.continuousOn (fun z hz ↦ hz.1)).clm_apply
      continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
  obtain ⟨c, hc, hmin⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_forall_le'
    hcont (fun z hz ↦ hpos z.1 hz.1 z.2 (by
      intro hv
      simpa [hv] using hz.2))
  refine ⟨c, hc, ?_⟩
  intro x hx v
  by_cases hv : v = 0
  · simp [hv]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let w : E := ‖v‖⁻¹ • v
  have hw : w ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp [w, norm_smul, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)), hn]
  have h := mul_le_mul_of_nonneg_left (hmin (x, w) ⟨hx, hw⟩) (sq_nonneg ‖v‖)
  calc
    c * ‖v‖ ^ 2 = ‖v‖ ^ 2 * c := mul_comm _ _
    _ ≤ ‖v‖ ^ 2 * B x w w := h
    _ = B x v v := by
      simp only [w, map_smul, smul_apply, smul_eq_mul]
      field_simp
end PoincareMT.acL
open scoped Manifold ContDiff Bundle
namespace PoincareMT.acL
universe u
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
noncomputable def bBb (g : RiemannianMetric n M) (x y : M) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  (trivializationAt
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (fun z : M ↦ Qb (𝓡 n) z →L[ℝ] Qb (𝓡 n) z →L[ℝ] ℝ) x
    (Bundle.TotalSpace.mk' _ y (g.inner y))).2
theorem cCW (g : RiemannianMetric n M) {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (v w : Qa ℝ (Fin n)) :
    bBb g x y v w = g.inner y
      ((trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x).symmL ℝ y v)
      ((trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x).symmL ℝ y w) := by
  have hb : y ∈
      (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x).baseSet := hy
  unfold bBb
  rw [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hb hb (Set.mem_univ y)]
  simp only [Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_coe, id_eq,
    Bundle.Trivialization.symmL_apply _ hb]
theorem eug (g : RiemannianMetric n M) {x y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (v : Qa ℝ (Fin n)) (hv : v ≠ 0) :
    0 < bBb g x y v v := by
  rw [cCW g hy]
  apply g.pos
  intro hz
  apply hv
  have h := Bundle.Trivialization.continuousLinearMapAt_symmL (R := ℝ)
    (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x) hy v
  rw [hz, map_zero] at h
  exact h.symm
theorem mjj (g : RiemannianMetric n M) (x : M) :
    Qk (bBb g x) (chartAt (Qa ℝ (Fin n)) x).source := by
  let e := trivializationAt
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (fun z : M ↦ Qb (𝓡 n) z →L[ℝ] Qb (𝓡 n) z →L[ℝ] ℝ) x
  apply continuous_snd.comp_continuousOn (e.continuousOn.comp
    g.contMDiff.continuous.continuousOn ?_)
  intro y hy
  have hb : y ∈ e.baseSet := by
    change y ∈ (chartAt (Qa ℝ (Fin n)) x).source ∩
      ((chartAt (Qa ℝ (Fin n)) x).source ∩ univ)
    exact ⟨hy, hy, mem_univ y⟩
  exact (Bundle.Trivialization.mem_source e).mpr hb
theorem mjk {J : Set ℝ} (F : bY n M J) (x : M) :
    Qk (fun z : ℝ × M ↦ bBb (F.metric z.1) x z.2)
      (J ×ˢ (chartAt (Qa ℝ (Fin n)) x).source) := by
  let e := trivializationAt
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (fun z : M ↦ Qb (𝓡 n) z →L[ℝ] Qb (𝓡 n) z →L[ℝ] ℝ) x
  apply continuous_snd.comp_continuousOn (e.continuousOn.comp
    (F.smooth.continuousOn.mono (prod_mono Subset.rfl (subset_univ _))) ?_)
  intro z hz
  have hb : z.2 ∈ e.baseSet := by
    change z.2 ∈ (chartAt (Qa ℝ (Fin n)) x).source ∩
      ((chartAt (Qa ℝ (Fin n)) x).source ∩ univ)
    exact ⟨hz.2, hz.2, mem_univ _⟩
  exact (Bundle.Trivialization.mem_source e).mpr hb
noncomputable def a4H {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) (z : ℝ × M) :
    Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • bBb (F.metric (T - z.1 ^ 2)) x z.2
theorem cT4 {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) {a b : ℝ} {K : Set M}
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J)
    (hsrc : K ⊆ (chartAt (Qa ℝ (Fin n)) x).source) :
    Qk (a4H F T x) (Icc a b ×ˢ K) := by
  let φ : ℝ × M → ℝ × M := fun z ↦ (T - z.1 ^ 2, z.2)
  have hφ : Qk φ (Icc a b ×ˢ K) := by
    exact ((continuous_const.sub (continuous_fst.pow 2)).prodMk continuous_snd).continuousOn
  have eXq : MapsTo φ (Icc a b ×ˢ K)
      (J ×ˢ (chartAt (Qa ℝ (Fin n)) x).source) := by
    intro z hz
    exact ⟨htime z.1 hz.1, hsrc hz.2⟩
  have hc := (mjk F x).comp hφ eXq
  exact (continuousOn_const : Qk (fun _ : ℝ × M ↦ (1 / 2 : ℝ))
      (Icc a b ×ˢ K)).smul hc
theorem miU {J : Set ℝ} (F : bY n M J)
    (T : ℝ) (x : M) (s : ℝ) {y : M}
    (hy : y ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (v : Qa ℝ (Fin n)) : 0 ≤ a4H F T x (s, y) v v := by
  change 0 ≤ (1 / 2 : ℝ) * bBb (F.metric (T - s ^ 2)) x y v v
  apply mul_nonneg (by norm_num)
  by_cases hv : v = 0
  · simp [hv]
  · exact (eug _ hy v hv).le
theorem eed {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u}) (T : ℝ) {a b : ℝ} {K : Set M}
    (htime : ∀ s ∈ Icc a b, T - s ^ 2 ∈ J) :
    Qk (fun z : ℝ × M ↦
      2 * z.1 ^ 2 * (F.connection (T - z.1 ^ 2)).aF z.2) (Icc a b ×ˢ K) := by
  let φ : ℝ × M → ℝ × M := fun z ↦ (T - z.1 ^ 2, z.2)
  have hφ : Qk φ (Icc a b ×ˢ K) := by
    exact ((continuous_const.sub (continuous_fst.pow 2)).prodMk continuous_snd).continuousOn
  have eXq : MapsTo φ (Icc a b ×ˢ K) (J ×ˢ (Set.univ : Set M)) := by
    intro z hz
    exact ⟨htime z.1 hz.1, mem_univ _⟩
  have hc := (jo.azp n M J F).continuousOn.comp hφ eXq
  exact (continuous_const.mul (continuous_fst.pow 2)).continuousOn.mul hc
theorem dGf {α : ℝ → M} {x : M} {s : ℝ}
    (hs : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hα : Qj (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    deriv ((extChartAt (𝓡 n) x) ∘ α) s =
      (trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) x).continuousLinearMapAt
        ℝ (α s) (jV (n := n) α s) := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hs]
  have h := mfderiv_comp_apply s (mdifferentiableAt_extChartAt hs) hα 1
  rw [mfderiv_eq_fderiv] at h
  change (fderiv ℝ ((extChartAt (𝓡 n) x) ∘ α) s) 1 = _ at h
  exact h
theorem f1z (g : RiemannianMetric n M) {α : ℝ → M} {x : M} {s : ℝ}
    (hs : α s ∈ (chartAt (Qa ℝ (Fin n)) x).source)
    (hα : Qj (𝓘(ℝ, ℝ)) (𝓡 n) α s) :
    bBb g x (α s) (deriv ((extChartAt (𝓡 n) x) ∘ α) s)
      (deriv ((extChartAt (𝓡 n) x) ∘ α) s) = apu g α s := by
  rw [cCW g hs, dGf hs hα,
    Bundle.Trivialization.symmL_continuousLinearMapAt _ hs]
  rfl
open MeasureTheory Filter
open scoped intervalIntegral
theorem iD4 (g : RiemannianMetric n M) (x : M)
    {K : Set M} (hK : Qq K)
    (hsrc : K ⊆ (chartAt (Qa ℝ (Fin n)) x).source) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a b C : ℝ} (hab : a ≤ b) (α : ℝ → M),
      Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 α (Ioo a b) → MapsTo α (Icc a b) K →
      Qv (apu g α) volume a b →
      (∫ s in a..b, apu g α s) ≤ C →
      ∃ hLp : MemLp (deriv ((extChartAt (𝓡 n) x) ∘ α)) 2 (volume.restrict (Icc a b)),
        ‖hLp.toLp (deriv ((extChartAt (𝓡 n) x) ∘ α))‖ ≤ Real.sqrt (c⁻¹ * C) := by
  obtain ⟨c, hc, atg⟩ := eQU hK (bBb g x)
    ((mjj g x).mono hsrc)
    (fun y hy v hv ↦ eug g (hsrc hy) v hv)
  refine ⟨c, hc, ?_⟩
  intro a b C hab α hα hαK hE hbound
  let d := deriv ((extChartAt (𝓡 n) x) ∘ α)
  have hd : AEStronglyMeasurable d (volume.restrict (Icc a b)) :=
    aestronglyMeasurable_deriv _ _
  have hq : IntegrableOn (apu g α) (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hE
  have hpoint : ∀ᵐ s ∂volume.restrict (Icc a b),
      ‖d s‖ ^ 2 ≤ c⁻¹ * apu g α s := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hm := ((hα s hs).contMDiffAt (isOpen_Ioo.mem_nhds hs)).mdifferentiableAt
      (by norm_num)
    have hb := atg (α s) (hαK (Ioo_subset_Icc_self hs)) (d s)
    rw [f1z g (hsrc (hαK (Ioo_subset_Icc_self hs))) hm] at hb
    calc
      ‖d s‖ ^ 2 = c⁻¹ * (c * ‖d s‖ ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      _ ≤ c⁻¹ * apu g α s := mul_le_mul_of_nonneg_left hb (inv_pos.mpr hc).le
  have hd2 : Integrable (fun s ↦ ‖d s‖ ^ 2) (volume.restrict (Icc a b)) := by
    apply (hq.const_mul c⁻¹).mono' (hd.norm.pow 2)
    filter_upwards [hpoint] with s hs
    change |‖d s‖ ^ 2| ≤ c⁻¹ * apu g α s
    simpa only [abs_of_nonneg (sq_nonneg ‖d s‖)] using hs
  have hLp : MemLp d 2 (volume.restrict (Icc a b)) :=
    (memLp_two_iff_integrable_sq_norm hd).mpr hd2
  refine ⟨hLp, Real.le_sqrt_of_sq_le ?_⟩
  have hnorm : ‖hLp.toLp d‖ ^ 2 = ∫ s in Icc a b, ‖d s‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hLp.coeFn_toLp] with s hs
    rw [hs, real_inner_self_eq_norm_sq]
  rw [hnorm]
  calc
    _ ≤ ∫ s in Icc a b, c⁻¹ * apu g α s :=
      integral_mono_ae hd2 (hq.const_mul c⁻¹) hpoint
    _ = c⁻¹ * ∫ s in a..b, apu g α s := by
      rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hab]
    _ ≤ c⁻¹ * C := mul_le_mul_of_nonneg_left hbound (inv_pos.mpr hc).le
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle intervalIntegral Topology
open MeasureTheory
universe u
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
theorem cug {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂) :
    Qk (aB2 p.curve) (abF τ₁ τ₂) := by
  apply p.continuous.comp (continuous_id.pow 2).continuousOn
  intro s hs
  change τ₁ ≤ s ^ 2 ∧ s ^ 2 ≤ τ₂
  constructor
  · simpa only [Real.sq_sqrt p.nonnegative] using
      (sq_le_sq₀ (Real.sqrt_nonneg τ₁) ((Real.sqrt_nonneg τ₁).trans hs.1)).mpr hs.1
  · simpa only [Real.sq_sqrt (p.nonnegative.trans p.ordered.le)] using
      (sq_le_sq₀ ((Real.sqrt_nonneg τ₁).trans hs.1) (Real.sqrt_nonneg τ₂)).mpr hs.2
theorem j1H {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂) :
    Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 (aB2 p.curve)
      (Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) := by
  exact p.regular.comp ((contDiff_id.pow 2).contMDiff.contMDiffOn)
    (fun s hs ↦ (b2E p.nonnegative hs).2)
theorem qba {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂)
    (g : RiemannianMetric n M) {s : ℝ}
    (hs : s ∈ Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    apu g (aB2 p.curve) s =
      2 * ((Real.sqrt (s ^ 2) * apu g p.curve (s ^ 2)) * (2 * s)) := by
  have hpos := (b2E p.nonnegative hs).1
  have hτ := (b2E p.nonnegative hs).2
  have hγ := (p.regular _ hτ).contMDiffAt (isOpen_Ioo.mem_nhds hτ)
  have hv := edJ (hγ.mdifferentiableAt one_ne_zero)
  unfold apu aB2
  rw [hv, Real.sqrt_sq hpos.le]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring
theorem f1j {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂) (g : RiemannianMetric n M)
    (hW : Qv (fun τ ↦ Real.sqrt τ * apu g p.curve τ)
      volume τ₁ τ₂) :
    Qv (apu g (aB2 p.curve))
      volume (Real.sqrt τ₁) (Real.sqrt τ₂) ∧
    (∫ s in Real.sqrt τ₁..Real.sqrt τ₂,
      apu g (aB2 p.curve) s) =
      2 * ∫ τ in τ₁..τ₂, Real.sqrt τ * apu g p.curve τ := by
  let W := fun τ ↦ Real.sqrt τ * apu g p.curve τ
  have hle := Real.sqrt_le_sqrt p.ordered.le
  have hderiv (s : ℝ) : Qs (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
    simpa using hasDerivAt_pow 2 s
  have hnonneg : ∀ s ∈ Set.uIoo (Real.sqrt τ₁) (Real.sqrt τ₂), 0 ≤ 2 * s := by
    intro s hs
    rw [Set.uIoo_of_le hle] at hs
    exact mul_nonneg (by norm_num) ((Real.sqrt_nonneg τ₁).trans hs.1.le)
  have adx : Qv (fun s ↦ W (s ^ 2) * (2 * s))
      volume (Real.sqrt τ₁) (Real.sqrt τ₂) := by
    apply (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      (f := fun s : ℝ ↦ s ^ 2) (f' := fun s ↦ 2 * s) (g := W)
      (continuous_id.pow 2).continuousOn (fun s _ ↦ hderiv s) hnonneg).mpr
    simpa only [Real.sq_sqrt p.nonnegative,
      Real.sq_sqrt (p.nonnegative.trans p.ordered.le)] using hW
  have aro : (∫ s in Real.sqrt τ₁..Real.sqrt τ₂, W (s ^ 2) * (2 * s)) =
      ∫ τ in τ₁..τ₂, W τ := by
    have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f := fun s : ℝ ↦ s ^ 2) (f' := fun s ↦ 2 * s) (g := W)
      (continuous_id.pow 2).continuousOn (fun s _ ↦ hderiv s) hnonneg
    simpa only [Function.comp_apply, Real.sq_sqrt p.nonnegative,
      Real.sq_sqrt (p.nonnegative.trans p.ordered.le)] using h
  constructor
  · apply (adx.const_mul 2).congr_uIoo
    intro s hs
    rw [Set.uIoo_of_le hle] at hs
    exact (qba p g hs).symm
  · calc
      _ = ∫ s in Real.sqrt τ₁..Real.sqrt τ₂, 2 * (W (s ^ 2) * (2 * s)) :=
        intervalIntegral.integral_congr_Ioo_of_le hle
          (fun s hs ↦ qba p g hs)
      _ = 2 * ∫ s in Real.sqrt τ₁..Real.sqrt τ₂, W (s ^ 2) * (2 * s) :=
        intervalIntegral.integral_const_mul _ _
      _ = _ := by rw [aro]
theorem qbb {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂) {s : ℝ}
    (hs : s ∈ Set.Ioo (Real.sqrt τ₁) (Real.sqrt τ₂)) :
    axb F T (aB2 p.curve) s =
      aBX F T p.curve (s ^ 2) * (2 * s) := by
  have hpos := (b2E p.nonnegative hs).1
  have hτ := (b2E p.nonnegative hs).2
  have hγ := (p.regular _ hτ).contMDiffAt (isOpen_Ioo.mem_nhds hτ)
  have hv := edJ (hγ.mdifferentiableAt one_ne_zero)
  unfold axb aBX aB2
  rw [hv, Real.sqrt_sq hpos.le]
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring
theorem fpj {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} (p : adA F T τ₁ τ₂) :
    Qv (axb F T (aB2 p.curve))
      volume (Real.sqrt τ₁) (Real.sqrt τ₂) ∧
      chR F T τ₁ τ₂ (aB2 p.curve) =
        ag4 F T τ₁ τ₂ p.curve := by
  have hle := Real.sqrt_le_sqrt p.ordered.le
  have adx : Qv
      (fun s ↦ aBX F T p.curve (s ^ 2) * (2 * s))
      volume (Real.sqrt τ₁) (Real.sqrt τ₂) := by
    apply (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
      (f := fun s : ℝ ↦ s ^ 2) (f' := fun s ↦ 2 * s)
      (g := aBX F T p.curve) (continuous_id.pow 2).continuousOn
      (fun s _ ↦ by simpa using hasDerivAt_pow 2 s) ?_).mpr
    · simpa only [Real.sq_sqrt p.nonnegative,
        Real.sq_sqrt (p.nonnegative.trans p.ordered.le)] using p.a1G
    · intro s hs
      have agR : 0 < s := (Real.sqrt_nonneg τ₁).trans_lt
        (by simpa [min_eq_left hle] using hs.1)
      exact mul_nonneg (by norm_num) agR.le
  constructor
  · apply adx.congr_uIoo
    intro s hs
    rw [Set.uIoo_of_le hle] at hs
    exact (qbb p hs).symm
  · rw [gL6 p]
    exact intervalIntegral.integral_congr_Ioo_of_le hle
      (fun s hs ↦ qbb p hs)
theorem gAr {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    {g r : ℝ → ℝ}
    (hr : Qv r volume (Real.sqrt a) (Real.sqrt b))
    (heq : ∀ s ∈ Set.Ioo (Real.sqrt a) (Real.sqrt b),
      r s = g (s ^ 2) * (2 * s)) :
    Qv g volume a b := by
  have yT : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hnonneg : ∀ s ∈ Set.uIoo (Real.sqrt a) (Real.sqrt b), 0 ≤ 2 * s := by
    intro s hs
    rw [Set.uIoo_of_le yT] at hs
    exact mul_nonneg (by norm_num) ((Real.sqrt_nonneg a).trans hs.1.le)
  have hiff := intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (f := fun s : ℝ ↦ s ^ 2) (f' := fun s ↦ 2 * s) (g := g)
    (continuous_id.pow 2).continuousOn (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
    hnonneg
  have adx : Qv (fun s ↦ g (s ^ 2) * (2 * s)) volume
      (Real.sqrt a) (Real.sqrt b) := by
    apply hr.congr_uIoo
    intro s hs
    rw [Set.uIoo_of_le yT] at hs
    exact heq s hs
  simpa only [Real.sq_sqrt ha, Real.sq_sqrt (ha.trans hab)] using hiff.mp adx
end PoincareMT.acL
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u v
namespace PoincareMT.acL
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
def yXa {ι : Type v} {C : Set ℝ}
    (O : TopologicalSpace.Opens ℝ) (hCO : C ⊆ O)
    (ρ : SmoothPartitionOfUnity ι (𝓘(ℝ, ℝ)) O univ)
    (V : ι → Set ℝ) (α : ℝ → M) (Y : ∀ s, Qb (𝓡 n) (α s))
    (E : ∀ i, agB (C ∩ V i) α Y)
    (r7 : ∀ i s, s ∈ V i → (s, α s) ∈ (E i).domain)
    (hρ : ρ.IsSubordinate (fun i ↦ (Subtype.val : O → ℝ) ⁻¹' V i)) :
    agB C α Y where
  extension := deF O ρ (fun i ↦ (E i).extension)
  domain := fpR O ρ (fun i ↦ (E i).domain)
  acq := j1Z O ρ _ (fun i ↦ (E i).acq)
  arY s hs := j10 O ρ _ α
    (fun t i ht ↦ r7 i t (hρ i ht)) ⟨s, hCO hs⟩
  smooth z hz := by
    rcases hz with ⟨⟨s, x⟩, hz, rfl⟩
    have hdomain := (gMj O ρ (fun i ↦ (E i).domain)).mp hz
    have aiE : ∀ i ∈ ρ.fintsupport s,
        Qn ((𝓘(ℝ, ℝ)).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
          (fun w : ℝ × M ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) w.2
            (aJP O ρ i w.1 • (E i).extension w.1 w.2)) ((s : ℝ), x) := by
      intro i hi
      exact fpS (E i) (f := id)
        (hdomain i ((ρ.mem_fintsupport_iff s i).mp hi)) contDiffAt_id
        (gMi O ρ i s)
    have hsum := iEs (ρ.fintsupport s)
      (fun i r y ↦ aJP O ρ i r • (E i).extension r y) aiE
    apply ContMDiffAt.contMDiffWithinAt
    apply hsum.congr_of_eventuallyEq
    have iJ : ∀ᶠ w : ℝ × M in 𝓝 ((s : ℝ), x), ∀ y : M,
        deF O ρ (fun i ↦ (E i).extension) w.1 y =
          ∑ i ∈ ρ.fintsupport s, aJP O ρ i w.1 •
            (E i).extension w.1 y :=
      (continuous_fst.continuousAt : ContinuousAt (Prod.fst : ℝ × M → ℝ)
        ((s : ℝ), x)).eventually
          (iEt O ρ (fun i ↦ (E i).extension) s)
    filter_upwards [iJ] with w hw
    exact congrArg (fun v : Qb (𝓡 n) w.2 ↦
      Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) w.2 v) (hw w.2)
  agrees t ht := by
    let s : O := ⟨t, hCO ht⟩
    have hS := (ey1 O ρ s).self_of_nhds
    rw [f1v O ρ (fun i ↦ (E i).extension) (α t) hS]
    calc
      (∑ i ∈ ρ.fintsupport s, aJP O ρ i t • (E i).extension t (α t)) =
          ∑ i ∈ ρ.fintsupport s, aJP O ρ i t • Y t := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [(E i).agrees t ⟨ht, hρ i ((ρ.mem_fintsupport_iff s i).mp hi)⟩]
      _ = (∑ i ∈ ρ.fintsupport s, aJP O ρ i t) • Y t :=
        (Finset.sum_smul ..).symm
      _ = Y t := by rw [f1o O ρ s hS, one_smul]
theorem yXb {C : Set ℝ}
    (α : ℝ → M) (Y : ∀ s, Qb (𝓡 n) (α s))
    (hloc : ∀ s ∈ C, ∃ V : Set ℝ, IsOpen V ∧ s ∈ V ∧
      ∃ E : agB (C ∩ V) α Y,
        ∀ t ∈ V, (t, α t) ∈ E.domain) :
    Nonempty (agB C α Y) := by
  classical
  choose V hV hsV E r7 using fun s : C ↦ hloc s s.property
  let O : TopologicalSpace.Opens ℝ := ⟨⋃ i : C, V i, isOpen_iUnion hV⟩
  have hCO : C ⊆ O := fun s hs ↦ mem_iUnion.mpr ⟨⟨s, hs⟩, hsV ⟨s, hs⟩⟩
  let : Qz O := O.isOpen.locallyCompactSpace
  have hcover : (univ : Set O) ⊆ ⋃ i : C, (Subtype.val : O → ℝ) ⁻¹' V i := by
    intro s _
    obtain ⟨i, hi⟩ := mem_iUnion.mp s.property
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : SmoothPartitionOfUnity C (𝓘(ℝ, ℝ)) O univ,
      ρ.IsSubordinate (fun i ↦ (Subtype.val : O → ℝ) ⁻¹' V i) :=
    SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℝ)) isClosed_univ _
      (fun i ↦ (hV i).preimage continuous_subtype_val) hcover
  exact ⟨yXa O hCO ρ V α Y E r7 hρ⟩
set_option maxHeartbeats 1000000 in
theorem yXc {a b : ℝ} (hab : a < b)
    {U : Set ℝ} (hU : IsOpen U) (hCU : Icc a b ⊆ U)
    (α : ℝ → M) (hα : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (Y : ∀ s, Qb (𝓡 n) (α s))
    (hY : Qd (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) (Y s)) (Icc a b))
    {s : ℝ} (hs : s ∈ Icc a b) :
    ∃ V : Set ℝ, IsOpen V ∧ s ∈ V ∧
      ∃ E : agB (Icc a b ∩ V) α Y,
        ∀ t ∈ V, (t, α t) ∈ E.domain := by
  let e := trivializationAt (Qa ℝ (Fin n)) (Qb (𝓡 n)) (α s)
  have iJ : U ∩ α ⁻¹' e.baseSet ∈ 𝓝 s := by
    refine inter_mem (hU.mem_nhds (hCU hs)) ?_
    exact ((hα s (hCU hs)).contMDiffAt (hU.mem_nhds (hCU hs))).continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ _))
  obtain ⟨l, r, ⟨hls, hsr⟩, lC⟩ := mem_nhds_iff_exists_Ioo_subset.mp iJ
  let l' := (l + s) / 2
  let r' := (s + r) / 2
  let c := max a l'
  let d := min b r'
  have hll : l < l' := by dsimp only [l']; linarith
  have cRU : l' < s := by dsimp only [l']; linarith
  have hsr' : s < r' := by dsimp only [r']; linarith
  have hrr : r' < r := by dsimp only [r']; linarith
  have hcd : c < d := max_lt
    (lt_min hab (hs.1.trans_lt hsr'))
    (lt_min (cRU.trans_le hs.2) (cRU.trans hsr'))
  have hsub : Icc c d ⊆ Icc a b :=
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hsrc : ∀ t ∈ Icc c d, α t ∈ e.baseSet := by
    intro t ht
    exact (lC ⟨hll.trans_le ((le_max_right _ _).trans ht.1),
      (ht.2.trans (min_le_right _ _)).trans_lt hrr⟩).2
  let y := fun t ↦ (e (Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α t) (Y t))).2
  have hpair := e.contMDiffOn.comp (hY.mono hsub)
    (fun t ht ↦ e.mem_source.mpr (hsrc t ht))
  have hy : Qu ℝ ∞ y (Icc c d) :=
    ContMDiffOn.contDiffOn (fun t ht ↦ (hpair t ht).snd)
  obtain ⟨g, hg, hgy⟩ := fic hcd y hy
  let V := Ioo l' r'
  have miA : ∀ t ∈ V, α t ∈ e.baseSet := fun t ht ↦
    (lC ⟨hll.trans ht.1, ht.2.trans hrr⟩).2
  have asj : Icc a b ∩ V ⊆ Icc c d := fun t ht ↦
    ⟨max_le ht.1.1 ht.2.1.le, le_min ht.1.2 ht.2.2.le⟩
  let E : agB (Icc a b ∩ V) α Y :=
    gL9 e g isOpen_Ioo inter_subset_right
      (fun t ht ↦ miA t ht.2) hg.contMDiff.contMDiffOn (by
        intro t ht
        rw [hgy (asj ht)]
        exact e.symm_apply_apply_mk (miA t ht.2) (Y t))
  exact ⟨V, isOpen_Ioo, ⟨cRU, hsr'⟩, E, fun t ht ↦ ⟨ht, miA t ht⟩⟩
theorem iEj {a b : ℝ} (hab : a < b)
    {U : Set ℝ} (hU : IsOpen U) (hCU : Icc a b ⊆ U)
    (α : ℝ → M) (hα : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U)
    (Y : ∀ s, Qb (𝓡 n) (α s))
    (hY : Qd (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s) (Y s)) (Icc a b)) :
    Nonempty (agB (Icc a b) α Y) :=
  yXb α Y
    (fun _ hs ↦ yXc hab hU hCU α hα Y hY hs)
end PoincareMT.acL
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe uV vV
namespace PoincareMT.acL
variable {n : ℕ} {M : Type uV} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem drB {E : Type vV}
    [Qf E] [Qi ℝ E] {U : Set E} (hU : IsOpen U)
    (α : E → M) (hα : Qd (𝓘(ℝ, E)) (𝓡 n) ∞ α U) (v : E) :
    Qd (𝓘(ℝ, E)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s)
        (mfderiv (𝓘(ℝ, E)) (𝓡 n) α s v)) U := by
  have hv : Ql (𝓘(ℝ, E)) (𝓘(ℝ, E)).tangent ∞
      (fun s : E ↦ (⟨s, v⟩ : Qo (𝓘(ℝ, E)) E)) := by
    apply contMDiff_vectorSpace_iff_contDiff.mpr
    exact contDiff_const
  have aks := hα.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  have hcomp := aks.comp hv.contMDiffOn (fun s hs ↦ hs)
  apply hcomp.congr
  intro s hs
  change Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s)
      (mfderiv (𝓘(ℝ, E)) (𝓡 n) α s v) =
    Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s)
      (mfderivWithin (𝓘(ℝ, E)) (𝓡 n) α U s v)
  rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hs)]
theorem gMe {I U : Set ℝ} (hU : IsOpen U)
    (hsub : I ⊆ U) (hI : UniqueDiffOn ℝ I) (α : ℝ → M)
    (hα : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ α U) :
    Nonempty (agB I α (acy (n := n) α I)) := by
  have hY : Qd (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (α s)
        (jV (n := n) α s)) U :=
    drB hU α hα 1
  obtain ⟨E⟩ := gMf hU α hα (jV (n := n) α) hY
  refine ⟨{
    extension := E.extension
    domain := E.domain
    acq := E.acq
    arY := fun s hs ↦ E.arY s (hsub hs)
    smooth := E.smooth
    agrees := ?_ }⟩
  intro s hs
  rw [E.agrees s (hsub hs)]
  unfold acy jV
  rw [mfderivWithin_eq_mfderiv (hI.uniqueMDiffOn s hs)
    (((hα s (hsub hs)).contMDiffAt (hU.mem_nhds (hsub hs))).mdifferentiableAt (by simp))]
theorem iEf {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (H : ℝ × ℝ → M)
    (hH : Qd ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞ H W)
    (v : ℝ × ℝ) :
    Qd ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × ℝ ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (H z)
        (mfderiv ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) H z v)) W := by
  have hH' : Qd (𝓘(ℝ, ℝ × ℝ)) (𝓡 n) ∞ H W := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hH
  have h := drB hW H hH' v
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  exact h
theorem mib (H : ℝ × ℝ → M) {z : ℝ × ℝ}
    (hH : Qj ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) H z) :
    jV (n := n) (fun r ↦ H (r, z.2)) z.1 =
      mfderiv ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) H z (1, 0) := by
  have hchain := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ))
    (I' := (𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (I'' := 𝓡 n)
    (f := fun r : ℝ ↦ (r, z.2)) (g := H) z.1 hH
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const) (1 : ℝ)
  rw [mfderiv_prod_left] at hchain
  exact hchain
theorem j1s (H : ℝ × ℝ → M) {z : ℝ × ℝ}
    (hH : Qj ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) H z) :
    jV (n := n) (fun r ↦ H (z.1, r)) z.2 =
      mfderiv ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) H z (0, 1) := by
  have hchain := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ))
    (I' := (𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (I'' := 𝓡 n)
    (f := fun r : ℝ ↦ (z.1, r)) (g := H) z.2 hH
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id) (1 : ℝ)
  rw [mfderiv_prod_right] at hchain
  exact hchain
theorem j1p {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (H : ℝ × ℝ → M)
    (hH : Qd ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞ H W) :
    Qd ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × ℝ ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (H z)
        (jV (n := n) (fun r ↦ H (r, z.2)) z.1)) W := by
  apply (iEf hW H hH (1, 0)).congr
  intro z hz
  exact congrArg (fun w : Qb (𝓡 n) (H z) ↦
    Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (H z) w)
      (mib H
        (((hH z hz).contMDiffAt (hW.mem_nhds hz)).mdifferentiableAt (by simp)))
theorem j1q {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (H : ℝ × ℝ → M)
    (hH : Qd ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) (𝓡 n) ∞ H W) :
    Qd ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, ℝ))) ((𝓡 n).prod (𝓡 n)) ∞
      (fun z : ℝ × ℝ ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (H z)
        (jV (n := n) (fun r ↦ H (z.1, r)) z.2)) W := by
  apply (iEf hW H hH (0, 1)).congr
  intro z hz
  exact congrArg (fun w : Qb (𝓡 n) (H z) ↦
    Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (H z) w)
      (j1s H
        (((hH z hz).contMDiffAt (hW.mem_nhds hz)).mdifferentiableAt (by simp)))
theorem iEe {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) :
    Qd (𝓘(ℝ, ℝ)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun s ↦ Bundle.TotalSpace.mk' (Qa ℝ (Fin n)) (V.ac1 s)
        (atq V s)) ((fun s : ℝ ↦ (s, (0 : ℝ))) ⁻¹' V.awH) := by
  exact (j1q V.aKW
    (fun z ↦ V.wJ z.1 z.2) V.azM).comp
      (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun s hs ↦ hs)
theorem cgG {J : Set ℝ} {F : bY n M J}
    {T τ₁ τ₂ : ℝ} {p : adA F T τ₁ τ₂}
    (V : aqx F T τ₁ τ₂ p) : Nonempty (aHY V) := by
  classical
  let U := (fun s : ℝ ↦ (s, (0 : ℝ))) ⁻¹' V.awH
  have hU : IsOpen U := V.aKW.preimage (continuous_id.prodMk continuous_const)
  have hsub : abF τ₁ τ₂ ⊆ U := by
    intro s hs
    exact V.aA2 ⟨hs, neg_neg_of_pos V.radius_pos, V.radius_pos⟩
  have hα : Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ V.ac1 U :=
    V.azM.comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn (fun s hs ↦ hs)
  have hC : UniqueDiffOn ℝ (abF τ₁ τ₂) :=
    uniqueDiffOn_Icc (Real.sqrt_lt_sqrt p.nonnegative p.ordered)
  obtain ⟨mic⟩ := gMe hU hsub hC V.ac1 hα
  obtain ⟨mie⟩ := gMf hU V.ac1 hα
    (atq V) (iEe V)
  have ao4 (s : ℝ) (hs : s ∈ abF τ₁ τ₂) :
      Nonempty (agB V.afZ (V.wJ s)
        (acy (n := n) (V.wJ s) V.afZ)) := by
    apply gMe isOpen_Ioo Subset.rfl isOpen_Ioo.uniqueDiffOn
      (V.wJ s)
    exact V.azM.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      (fun t ht ↦ V.aA2 ⟨hs, ht⟩)
  exact ⟨{
    aNZ := mic
    aD9 := deE hsub mie
    c1o := fun s hs ↦ Classical.choice (ao4 s hs) }⟩
end PoincareMT.acL
end
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
theorem qga {J : Set ℝ} {F : bY n M J}
    (jo : kD.{u}) {T iE : ℝ}
    (ko : Set.Icc (T - iE) T ⊆ J) {p : M}
    (A : apa F T iE p) (Z : Qb (𝓡 n) p)
    (b : ℝ) (hb : 0 < b) (hmax : b < iE) :
    Qs (fun t ↦ A.action Z t / (2 * Real.sqrt t))
      (((F.connection (T - b)).aF (A.gamma Z b) +
          (F.metric (T - b)).inner (A.gamma Z b)
            (jV (A.gamma Z) b) (jV (A.gamma Z) b)) / 2 -
        (A.action Z b / (2 * Real.sqrt b)) / (2 * b)) b := by
  have hs : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have h := (qfe jo ko A Z b hb hmax).div
    ((Real.hasDerivAt_sqrt hb.ne').const_mul 2) (mul_pos zero_lt_two hs).ne'
  apply h.congr_deriv
  dsimp only [aBX]
  rw [show 2 * b = 2 * (Real.sqrt b) ^ 2 by rw [Real.sq_sqrt hb.le]]
  field_simp [hs.ne']
  <;> ring
set_option backward.isDefEq.respectTransparency false in
theorem iig {J : Set ℝ} (F : bY n M J)
    (T b : ℝ) (B : M × ℝ → ℝ) (q : M) (X : Qb (𝓡 n) q)
    (hB : ∀ v : Qb (𝓡 n) q,
      mvfderiv (𝓡 n) (fun x ↦ B (x, b)) q v = (F.metric (T - b)).inner q X v) :
    aTL F T B b q = (F.metric (T - b)).inner q X X := by
  letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric (T - b)).toRiemannianMetric⟩
  unfold aTL
  simp only [hB]
  change (∑ i, (inner ℝ X ((F.metric (T - b)).orthonormalBasis q i)) ^ 2) = inner ℝ X X
  rw [OrthonormalBasis.sum_sq_inner_left, real_inner_self_eq_norm_sq]
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem y7K {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (z0 : ℝ × (E × E))
    (hz0 : z0.1 ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b) ∧
      z0.2.1 ∈ (chartAt E p).target) :
    let S : Set (ℝ × (E × E)) :=
      {z | z.1 ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b) ∧ z.2.1 ∈ (chartAt E p).target}
    ∃ (beta : (ℝ × (E × E)) × ℝ → E × E) (W : Set (ℝ × (E × E))) (d : ℝ),
      IsOpen W ∧ z0 ∈ W ∧ W ⊆ S ∧ 0 < d ∧
      Qu ℝ ∞ beta (W ×ˢ Set.Ioo (-d) d) ∧
      (∀ z ∈ W, beta (z, 0) = z.2) ∧
      ∀ z ∈ W, ∀ t ∈ Set.Ioo (-d) d,
        (z.1 + t, beta (z, t)) ∈ S ∧
        Qs (fun r ↦ beta (z, r))
          (aWu (aqy F T p) (a3n F T p)
            (z.1 + t, beta (z, t))) t := by
  let U := Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ (chartAt E p).target
  let S : Set (ℝ × (E × E)) := {z | (z.1, z.2.1) ∈ U}
  have hU : IsOpen U := isOpen_Ioo.prod (chartAt E p).open_target
  have hS : IsOpen S :=
    hU.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have zW : Qu ℝ ∞
      (aWu (aqy F T p) (a3n F T p)) S :=
    euj _ _ U hU
      (bGy F T b hb ko p)
      (dGm F jo T b hb ko p)
      (fun z hz v hv ↦ bUs F T p z hz.2 v hv)
  exact h4V S hS _ zW z0 hz0
end PoincareMT.xT
end
section
set_option maxSynthPendingDepth 3
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.xT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin n)
theorem y7I {J : Set ℝ} (F : bY n M J)
    (jo : kD.{u})
    (T b : ℝ) (hb : 0 < b) (ko : Set.Icc (T - b) T ⊆ J)
    (p : M) (y0 v0 : E) (hy0 : y0 ∈ (chartAt E p).target) :
    ∃ (beta : (E × E) × ℝ → E × E) (W : Set (E × E)) (d : ℝ),
      IsOpen W ∧ (y0, v0) ∈ W ∧ W ⊆ (chartAt E p).target ×ˢ Set.univ ∧ 0 < d ∧
      Qu ℝ ∞ beta (W ×ˢ Set.Ioo (-d) d) ∧
      (∀ q ∈ W, beta (q, 0) = q) ∧
      ∀ q ∈ W, ∀ s ∈ Set.Ioo (-d) d,
        s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b) ∧ (beta (q, s)).1 ∈ (chartAt E p).target ∧
        Qs (fun r ↦ beta (q, r))
          (aWu (aqy F T p) (a3n F T p)
            (s, beta (q, s))) s := by
  let U := Set.Ioo (-Real.sqrt b) (Real.sqrt b) ×ˢ (chartAt E p).target
  let S : Set (ℝ × (E × E)) := {z | (z.1, z.2.1) ∈ U}
  have hU : IsOpen U := isOpen_Ioo.prod (chartAt E p).open_target
  have hS : IsOpen S :=
    hU.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have zW : Qu ℝ ∞
      (aWu (aqy F T p) (a3n F T p)) S :=
    euj _ _ U hU
      (bGy F T b hb ko p)
      (dGm F jo T b hb ko p)
      (fun z hz v hv ↦ bUs F T p z hz.2 v hv)
  have hzero : (0 : ℝ) ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b) :=
    ⟨neg_lt_zero.mpr (Real.sqrt_pos.mpr hb), Real.sqrt_pos.mpr hb⟩
  obtain ⟨B, V, d, hV, h0V, hVS, hd, hB, hB0, y7J⟩ :=
    h4V S hS _ zW (0, (y0, v0)) ⟨hzero, hy0⟩
  let W : Set (E × E) := {q | (0, q) ∈ V}
  let beta : (E × E) × ℝ → E × E := fun z ↦ B ((0, z.1), z.2)
  have hW : IsOpen W := hV.preimage (continuous_const.prodMk continuous_id)
  have hmap : Jf ℝ ∞ (fun z : (E × E) × ℝ ↦ (((0 : ℝ), z.1), z.2)) :=
    (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  refine ⟨beta, W, d, hW, h0V, ?_, hd, ?_, ?_, ?_⟩
  · intro q hq
    exact ⟨(hVS hq).2, Set.mem_univ _⟩
  · exact hB.comp hmap.contDiffOn (fun z hz ↦ ⟨hz.1, hz.2⟩)
  · intro q hq
    exact hB0 (0, q) hq
  · intro q hq s hs
    have h := y7J (0, q) hq s hs
    have ht : s ∈ Set.Ioo (-Real.sqrt b) (Real.sqrt b) := by
      simpa only [zero_add] using h.1.1
    have hy : (beta (q, s)).1 ∈ (chartAt E p).target := h.1.2
    refine ⟨ht, hy, ?_⟩
    simpa only [zero_add] using h.2
end PoincareMT.xT
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.abG
theorem y2l {a b : ℝ} (hab : a ≤ b) {E : ℝ → ℝ}
    (hE : Qk E (Icc a b)) (hpos : ∀ s, 0 ≤ E s) :
    (∫ s in Icc a b, Real.sqrt (E s)) ≤
      Real.sqrt ((b - a) * ∫ s in a..b, E s) := by
  have hv := hE.sqrt
  have hvint := hv.integrableOn_Icc (μ := volume)
  have hLp : MemLp (fun s ↦ Real.sqrt (E s)) 2 (volume.restrict (Icc a b)) :=
    (memLp_two_iff_integrable_sq hvint.aestronglyMeasurable).mpr
      ((hv.pow 2).integrableOn_Icc)
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall (fun s ↦ Real.sqrt_nonneg (E s)))
    (Eventually.of_forall (fun _ : ℝ ↦ (zero_le_one : (0 : ℝ) ≤ 1)))
    (by simpa using hLp) (memLp_const (1 : ℝ))
  simp only [mul_one, Real.rpow_two, Real.sq_sqrt (hpos _), one_pow,
    ← Real.sqrt_eq_rpow] at hCS
  have aE4 : (∫ _ : ℝ in Icc a b, (1 : ℝ)) = b - a := by
    simp [sub_nonneg.mpr hab]
  rw [aE4, mul_comm, ← Real.sqrt_mul (sub_nonneg.mpr hab)] at hCS
  simpa only [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab] using hCS
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem y2m (g : RiemannianMetric n M)
    {γ : ℝ → M} {U : Set ℝ} {a b : ℝ}
    (hU : IsOpen U) (hγ : Qd (𝓘(ℝ, ℝ)) (𝓡 n) 1 γ U)
    (hab : a ≤ b) (hI : Icc a b ⊆ U) :
    g.edist (γ a) (γ b) ≤ ENNReal.ofReal
      (Real.sqrt ((b - a) * ∫ s in a..b,
        g.inner (γ s) (jV γ s) (jV γ s))) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let E := fun s ↦ g.inner (γ s) (jV γ s) (jV γ s)
  have hE : Qk E (Icc a b) :=
    (qdG g hU hγ).mono hI
  have hpos (s : ℝ) : 0 ≤ E s := by
    by_cases hv : jV (n := n) γ s = 0
    · simp [E, hv]
    · exact (g.pos _ _ hv).le
  have uj : Manifold.pathELength (𝓡 n) γ a b =
      ENNReal.ofReal (∫ s in Icc a b, Real.sqrt (E s)) := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc,
      ofReal_integral_eq_lintegral_ofReal hE.sqrt.integrableOn_Icc
        (Eventually.of_forall (fun s ↦ Real.sqrt_nonneg (E s)))]
    apply lintegral_congr
    intro s
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  change Manifold.riemannianEDist (𝓡 n) (γ a) (γ b) ≤ _
  apply (Manifold.riemannianEDist_le_pathELength (hγ.mono hI) rfl rfl hab).trans
  rw [uj]
  exact ENNReal.ofReal_le_ofReal (y2l hab hE hpos)
end PoincareMT.abG
end
section
open Filter Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M] [Qw M] [Jc M] [T3Space M]
theorem yZ4
    (F : bY n M (Iic 0))
    (hV : ∀ R : ℝ, 0 < R → Nonempty (dRc F 0 R)) (p : M) :
    ∃ V : ℝ, 0 ≤ V ∧
      (∀ τ : ℝ, 0 < τ → V ≤ bjB F 0 p τ) ∧
      Tendsto (bjB F 0 p) atTop (𝓝 V) ∧
      ∀ a : ℕ → ℝ, Tendsto a atTop atTop → ∀ τ : ℝ, 0 < τ →
        Tendsto (fun k ↦ bjB F 0 p (a k * τ)) atTop (𝓝 V) := by
  have hpos (τ : ℝ) (hτ : 0 < τ) : 0 < bjB F 0 p τ := by
    obtain ⟨Q⟩ := hV (τ + 1) (by linarith)
    exact (Q.inm p τ hτ (by linarith)).1
  have hmono : AntitoneOn (bjB F 0 p) (Ioi 0) := by
    intro a ha b hb hab
    change 0 < a at ha
    change 0 < b at hb
    obtain ⟨Q⟩ := hV (b + 1) (by linarith)
    exact Q.monotone p ⟨ha, by linarith⟩ ⟨hb, by linarith⟩ hab
  let f : ℝ → ℝ := fun t ↦ bjB F 0 p (max t 1)
  have hf : Antitone f := by
    intro s t hst
    exact hmono (by change 0 < max s 1; positivity)
      (by change 0 < max t 1; positivity) (max_le_max_right 1 hst)
  have hnonneg (t : ℝ) : 0 ≤ f t :=
    (hpos _ (lt_of_lt_of_le zero_lt_one (le_max_right t 1))).le
  have hbdd : BddBelow (range f) := ⟨0, by rintro _ ⟨t, rfl⟩; exact hnonneg t⟩
  have hlim : Tendsto (bjB F 0 p) atTop (𝓝 (⨅ t, f t)) := by
    apply (tendsto_atTop_ciInf hf hbdd).congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    simp only [f, max_eq_left ht]
  refine ⟨⨅ t, f t, le_ciInf hnonneg, ?_, hlim, ?_⟩
  · intro τ hτ
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop τ] with t ht
    exact hmono hτ (lt_of_lt_of_le hτ ht) ht
  · intro a ha τ hτ
    exact hlim.comp (ha.atTop_mul_const hτ)
theorem yz6
    (F : bY n M (Iic 0))
    (hV : ∀ R : ℝ, 0 < R → Nonempty (dRc F 0 R)) (p x : M)
    (hscalar : 0 < (F.connection (-1 / 2)).aF x) :
    ∃ V : ℝ, 0 ≤ V ∧ V < bFY n ∧
      Tendsto (bjB F 0 p) atTop (𝓝 V) ∧
      ∀ a : ℕ → ℝ, Tendsto a atTop atTop → ∀ τ : ℝ, 0 < τ →
        Tendsto (fun k ↦ bjB F 0 p (a k * τ)) atTop (𝓝 V) := by
  obtain ⟨V, hV0, hVle, hlim, yZ5⟩ := yZ4 F hV p
  obtain ⟨Q⟩ := hV 2 (by norm_num)
  refine ⟨V, hV0, ?_, hlim, yZ5⟩
  exact lt_of_le_of_lt (hVle 1 zero_lt_one)
    (yZV Q zero_lt_one (by norm_num) p x hscalar)
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem y2C (G : alj F T iE p)
    (Z : Qb (𝓡 n) p) {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    Qs (fun s ↦ G.toapa.action Z s / (2 * Real.sqrt s))
      (((F.connection (T - τ)).aF (G.gamma Z τ) +
          (F.metric (T - τ)).inner (G.gamma Z τ) (jV (G.gamma Z) τ)
            (jV (G.gamma Z) τ)) / 2 -
        (G.toapa.action Z τ / (2 * Real.sqrt τ)) / (2 * τ)) τ := by
  have hs : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.2 hτ).ne'
  have h := (G.d8X Z τ hτ hmax).div
    ((Real.hasDerivAt_sqrt hτ.ne').const_mul 2) (mul_ne_zero (by norm_num) hs)
  apply h.congr_deriv
  dsimp only [aBX]
  field_simp
  rw [show Real.sqrt τ ^ 3 = τ * Real.sqrt τ by
    rw [pow_succ, Real.sq_sqrt hτ.le], Real.sq_sqrt hτ.le]
  ring
variable [Qy M]
theorem y2D
    (akk : aKl F T iE) {q : M} {τ : ℝ}
    (r : aZQ F T iE p q τ) :
    2 * deriv (fun s ↦ aat F T p q s) τ =
      (F.connection (T - τ)).aF q -
        aTL F T (fun z ↦ aat F T p z.1 z.2) τ q -
        aat F T p q τ / τ := by
  obtain ⟨hd, hg, _⟩ := akk.dFZ p q τ r
  rw [(gMr r).deriv_eq,
    r.cbo (q, τ) r.aCc] at hd
  rw [j2y r,
    r.cbo (q, τ) r.aCc] at hg
  rw [hd, hg]
  ring
set_option backward.isDefEq.respectTransparency false in
theorem y2E
    (hL : an6 F T iE) (G : alj F T iE p)
    (Z : Qb (𝓡 n) p) {τ : ℝ}
    (hreg : (Z, τ) ∈ G.toapa.ahS) :
    aTL F T (fun z ↦ aat F T p z.1 z.2)
      τ (G.gamma Z τ) =
      (F.metric (T - τ)).inner (G.gamma Z τ) (jV (G.gamma Z) τ)
        (jV (G.gamma Z) τ) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric (T - τ)).toRiemannianMetric⟩
  obtain ⟨hτ, hmax, hmin, _⟩ := hreg.1
  have hsrc : (Z, τ) ∈ G.aJi.source := G.cuh.symm ▸ hreg
  have aKg : (G.gamma Z τ, τ) ∈ G.cBb := by
    change (G.gamma Z τ, τ) ∈ G.aJi.target
    simpa only [G.cgM] using G.aJi.map_source hsrc
  have hr := G.cBc (G.gamma Z τ, τ) aKg
  have hpair := iE2 hL G Z hτ hmax hmin
    ((iE1 hr).mdifferentiableAt (by simp)) hreg.2.2
  unfold aTL
  simp_rw [hpair]
  exact (((F.metric (T - τ)).orthonormalBasis (G.gamma Z τ)).sum_sq_inner_left _).trans
    (real_inner_self_eq_norm_sq _).symm
theorem y2F
    (hL : an6 F T iE)
    (akk : aKl F T iE)
    (G : alj F T iE p) (Z : Qb (𝓡 n) p) {τ : ℝ}
    (hreg : (Z, τ) ∈ G.toapa.ahS) :
    Qs (fun s ↦ G.toapa.action Z s / (2 * Real.sqrt s))
      (deriv (fun s ↦ aat F T p (G.gamma Z τ) s) τ +
        aTL F T (fun z ↦ aat F T p z.1 z.2)
          τ (G.gamma Z τ)) τ := by
  obtain ⟨hτ, hmax, hmin, _⟩ := hreg.1
  have hsrc : (Z, τ) ∈ G.aJi.source := G.cuh.symm ▸ hreg
  have aKg : (G.gamma Z τ, τ) ∈ G.cBb := by
    change (G.gamma Z τ, τ) ∈ G.aJi.target
    simpa only [G.cgM] using G.aJi.map_source hsrc
  have hid := y2D akk
    (G.cBc (G.gamma Z τ, τ) aKg)
  have ha := mjI hL G Z hτ hmax hmin
  have hg := y2E hL G Z hreg
  apply (y2C G Z hτ hmax).congr_deriv
  rw [← ha, ← hg]
  field_simp [hτ.ne']
  have hid' : 2 * deriv (fun s ↦ aat F T p (G.gamma Z τ) s) τ =
      (F.connection (T - τ)).aF (G.gamma Z τ) -
        aTL F T (fun z ↦ aat F T p z.1 z.2)
          τ (G.gamma Z τ) - aat F T p (G.gamma Z τ) τ / τ := by
    simpa only [Prod.fst, Prod.snd] using hid
  have qdP := congrArg (fun x : ℝ ↦ x * τ) hid'
  field_simp [hτ.ne'] at qdP
  nlinarith [qdP]
end PoincareMT.abG
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem y2u (G : alj F T iE p)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) (x v : Qa ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ G.toapa.action (apY (F.metric T) p y) τ) x v =
      2 * Real.sqrt τ * (F.metric (T - τ)).inner
        (G.gamma (apY (F.metric T) p x) τ)
        (jV (G.gamma (apY (F.metric T) p x)) τ)
        (G.toapa.aGm (apY (F.metric T) p x) τ
          (apY (F.metric T) p v)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  let β := (apY (F.metric T) p).toContinuousLinearEquiv
  let A := fun Z ↦ G.toapa.action Z τ
  have hbase : Qp ℝ
      (fun z : Qb (𝓡 n) p × ℝ ↦ G.toapa.action z.1 z.2)
      (β x, τ) := (G.cSo.contDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hτ, hmax⟩)).differentiableAt
          (by simp)
  have hmap : Qp ℝ (fun Z : Qb (𝓡 n) p ↦ (Z, τ)) (β x) :=
    differentiableAt_id.prodMk (differentiableAt_const τ)
  have hA' := hbase.comp (f := fun Z : Qb (𝓡 n) p ↦ (Z, τ)) (β x) hmap
  have hA : Qp ℝ A (β x) := hA'
  change fderiv ℝ (A ∘ β) x v = _
  rw [fderiv_comp x hA β.differentiableAt, β.fderiv]
  exact G.iCt (β x) τ hτ hmax (β v)
set_option backward.isDefEq.respectTransparency false in
theorem y2v
    (G : alj F T iE p) {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE)
    (ha : ∀ y : Qa ℝ (Fin n),
      G.toapa.action (apY (F.metric T) p y) τ /
        (2 * Real.sqrt τ) = ‖y‖ ^ 2) (x v : Qa ℝ (Fin n)) :
    (F.metric (T - τ)).inner (G.gamma (apY (F.metric T) p x) τ)
      (jV (G.gamma (apY (F.metric T) p x)) τ)
      (G.toapa.aGm (apY (F.metric T) p x) τ
        (apY (F.metric T) p v)) = 2 * inner ℝ x v := by
  have hne : 2 * Real.sqrt τ ≠ 0 := mul_ne_zero (by norm_num) (Real.sqrt_pos.2 hτ).ne'
  have hfun : (fun y : Qa ℝ (Fin n) ↦
      G.toapa.action (apY (F.metric T) p y) τ) =
      (fun y ↦ (2 * Real.sqrt τ) * ‖y‖ ^ 2) := by
    funext y
    exact ((div_eq_iff hne).mp (ha y)).trans (mul_comm _ _)
  have hd := y2u G hτ hmax x v
  rw [hfun, ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (2 * Real.sqrt τ)).fderiv]
    at hd
  have hv : ((2 * Real.sqrt τ) • (2 • innerSL ℝ x)) v =
      (2 * Real.sqrt τ) * (2 * inner ℝ x v) := by
    simp only [_root_.smul_apply, two_smul, _root_.add_apply, smul_eq_mul, innerSL_apply_apply]
    ring
  rw [hv] at hd
  exact (mul_left_cancel₀ hne hd).symm
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem mjR (G : alj F T iE p)
    (hmax : 0 < iE) (Z : Qb (𝓡 n) p) :
    Tendsto (G.wJ Z) (𝓝 (0 : ℝ)) (𝓝 p) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  have hQ := G.azM.contMDiffAt
    (G.aKW.mem_nhds (j2E G hmax Z))
  have hc := hQ.continuousAt.comp
    (continuousAt_const.prodMk (continuousAt_id (X := ℝ) (x := 0)))
  simpa only [Function.comp_def, G.bFX] using hc.tendsto
set_option backward.isDefEq.respectTransparency false in
theorem qdV
    (G : alj F T iE p) (hmax : 0 < iE)
    (Z W : Qb (𝓡 n) p) {s : ℝ} (hs : s ∈ Ioo 0 (Real.sqrt iE))
    (hq : G.gamma Z (s ^ 2) ∈ (chartAt (Qa ℝ (Fin n)) p).source) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    fderiv ℝ (cn7 G) (Z, s) (W, 0) =
      fderiv ℝ (aY9 G p) (Z, s ^ 2) (W, 0) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  have aJh : s ^ 2 < iE := by nlinarith [Real.sq_sqrt hmax.le, hs.1, hs.2]
  have hdom : (Z, s) ∈ G.awH := G.aA2 ⟨mem_univ _, hs.1.le, hs.2⟩
  have hqs : G.wJ Z s ∈ (chartAt (Qa ℝ (Fin n)) p).source := by
    rwa [G.azL Z s ⟨hs.1.le, hs.2⟩]
  rw [gMv
      ((iE9 G (Z, s) hdom hqs).differentiableAt (by simp)) W,
    gMv ((eXz G p (Z, s ^ 2)
      ⟨mem_univ _, sq_pos_of_pos hs.1, aJh⟩ hq).differentiableAt (by simp)) W]
  have heq : (fun V ↦ cn7 G (V, s)) =
      (fun V ↦ aY9 G p (V, s ^ 2)) := by
    funext V
    exact congrArg (extChartAt (𝓡 n) p) (G.azL V s ⟨hs.1.le, hs.2⟩)
  rw [heq]
set_option backward.isDefEq.respectTransparency false in
theorem y2S
    (G : alj F T iE p) (hmax : 0 < iE)
    (x u v : Qa ℝ (Fin n)) {s : ℝ} (hs : s ∈ Ioo 0 (Real.sqrt iE))
    (hq : G.gamma (apY (F.metric T) p x) (s ^ 2) ∈
      (chartAt (Qa ℝ (Fin n)) p).source) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    let Z := apY (F.metric T) p x
    axQ (F.metric (T - s ^ 2)) (aym G (s ^ 2)) x u v =
      cn6 F T p (G.wJ Z s, s ^ 2)
        (fderiv ℝ (cn7 G) (Z, s) (apY (F.metric T) p u, 0))
        (fderiv ℝ (cn7 G) (Z, s) (apY (F.metric T) p v, 0)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  dsimp only
  have aJh : s ^ 2 < iE := by nlinarith [Real.sq_sqrt hmax.le, hs.1, hs.2]
  rw [mjP G (sq_pos_of_pos hs.1) aJh x p hq u v,
    qdV G hmax _ _ hs hq,
    qdV G hmax _ _ hs hq]
  dsimp only [bGw, aY9]
  rw [(extChartAt (𝓡 n) p).left_inv (by simpa only [extChartAt_source] using hq),
    G.azL _ s ⟨hs.1.le, hs.2⟩]
set_option backward.isDefEq.respectTransparency false in
theorem qdR (G : alj F T iE p)
    (hmax : 0 < iE) (hT : T ∈ J) (ko : Icc (T - iE) T ⊆ J)
    (Z : Qb (𝓡 n) p) :
    Tendsto (fun s : ℝ ↦ cn6 F T p (G.wJ Z s, s ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (cn6 F T p (p, 0))) := by
  have hQ : Tendsto (G.wJ Z) (𝓝[>] (0 : ℝ)) (𝓝 p) :=
    (mjR G hmax Z).mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun s : ℝ ↦ s ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [id_eq, zero_pow (by decide : (2 : ℕ) ≠ 0)] using!
      ((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 0) (𝓝 0)).mono_left
        nhdsWithin_le_nhds).pow 2
  have hp := hQ.prodMk_nhds hs
  have ars : Tendsto (fun s : ℝ ↦ (G.wJ Z s, s ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝[univ ×ˢ Icc 0 iE] (p, 0)) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨hp, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (Real.sqrt_pos.2 hmax)] with s hs
    refine ⟨mem_univ _, sq_nonneg _, ?_⟩
    nlinarith [Real.sq_sqrt hmax.le, hs.1, hs.2]
  exact (y1G hT ko p).tendsto.comp ars
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem gLm (g : RiemannianMetric n M)
    (f : Qa ℝ (Fin n) → M) (x : Qa ℝ (Fin n))
    (C : Qa ℝ (Fin n) →ₗ[ℝ] Qa ℝ (Fin n)) :
    Real.sqrt (Matrix.det (fun i j : Fin n ↦ axQ g f x
      (C (EuclideanSpace.basisFun (Fin n) ℝ i))
      (C (EuclideanSpace.basisFun (Fin n) ℝ j)))) =
        asc g f x * C.normDet := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let D : Qa ℝ (Fin n) →ₗ[ℝ] Qb (𝓡 n) (f x) :=
    (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap
  have hs := (D.comp C).normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin n) ℝ)
  rw [RCLike.ofReal_real_eq_id, id_eq] at hs
  change Real.sqrt (Matrix.gram ℝ (fun i ↦ (D.comp C)
      (EuclideanSpace.basisFun (Fin n) ℝ i))).det = _
  rw [← hs, Real.sqrt_sq (D.comp C).normDet_nonneg,
    LinearMap.normDet_comp_of_finrank_eq C D rfl,
    fpB]
theorem iCT
    (C : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n)) :
    0 < C.toLinearMap.normDet := by
  refine lt_of_le_of_ne C.toLinearMap.normDet_nonneg ?_
  exact Ne.symm (fun h ↦ LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp h
    (LinearMap.ker_eq_bot.mpr C.injective))
end PoincareMT.abG
end
section
namespace PoincareMT.abG
theorem lw7 {n : ℕ} {a J : ℝ → ℝ} {d R L t : ℝ}
    (ht : 0 < t) (ha : Qs a d t) (hJ : Qs J (J t * (R + L)) t) :
    Qs (fun s ↦ Real.rpow s (-(n : ℝ) / 2) * Real.exp (-a s) * J s)
      ((Real.rpow t (-(n : ℝ) / 2) * Real.exp (-a t) * J t) *
        (R + L - d - (n : ℝ) / (2 * t))) t := by
  have hp := Real.hasDerivAt_rpow_const (p := -(n : ℝ) / 2) (Or.inl ht.ne')
  apply ((hp.mul ha.neg.exp).mul hJ).congr_deriv
  rw [Real.rpow_sub_one ht.ne']
  simp only [Pi.neg_apply, Real.rpow_eq_pow, Pi.mul_apply]
  ring
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal NNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [T3Space M] {Y : Type*} [Qf Y] [Qi ℝ Y]
set_option backward.isDefEq.respectTransparency false in
theorem me5 (g : RiemannianMetric n M)
    (e : Qh (Qa ℝ (Fin n)) M)
    (he : Qd (𝓡 n) (𝓡 n) 1 e e.source)
    (hei : Qd (𝓡 n) (𝓡 n) 1 e.symm e.target)
    {x : Qa ℝ (Fin n)} (hx : x ∈ e.source)
    (L : Qa ℝ (Fin n) ≃L[ℝ] Y)
    (hL : ∀ v, ‖L v‖ = g.cV (e x) (mfderiv (𝓡 n) (𝓡 n) e x v))
    {r : ℝ≥0} (hr : (1 : ℝ) < r) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    letI : Ja (Qa ℝ (Fin n))
        (Qb (𝓡 n) : M → Type _) :=
      ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
    letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
    ∃ V : Set (Qa ℝ (Fin n)), IsOpen V ∧ x ∈ V ∧ V ⊆ e.source ∧
      Je r (e ∘ L.symm) (L '' V) ∧
      Je r (L ∘ e.symm) (e '' V) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : Ja (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ ↦ rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have heD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn one_ne_zero, hei.mdifferentiableOn one_ne_zero⟩
  have cAc := meM g
    (he.contMDiffAt (e.open_source.mem_nhds hx)) (heD.mfderiv_bijective hx) hr
  obtain ⟨W, hWsub, amu, hxW⟩ := mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds hx) cAc)
  have cu3 : W ⊆ e.source := fun y hy ↦ (hWsub hy).1
  have c9I : ∀ y ∈ W, ∀ v,
      ‖L v‖ / (r : ℝ) ≤ g.cV (e y) (mfderiv (𝓡 n) (𝓡 n) e y v) ∧
      g.cV (e y) (mfderiv (𝓡 n) (𝓡 n) e y v) ≤ r * ‖L v‖ := by
    intro y hy v
    simpa only [hL] using (hWsub hy).2 v
  have me6 : IsOpen (e '' W) := e.isOpen_image_of_subset_source amu cu3
  have f0T : e '' W ⊆ e.target := image_mono cu3 |>.trans e.image_source_subset
  obtain ⟨ε, hε, b4e⟩ := EMetric.mem_nhds_iff.mp
    (me6.mem_nhds (mem_image_of_mem e hxW))
  obtain ⟨a, ha, haε⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (a := (3 : ℝ≥0∞)) (by norm_num) hε.ne'
  have me7 : (a : ℝ≥0∞) + a + a < ε := by
    convert haε using 1
    ring
  have hball : ∀ q, g.edist (e x) q < (a : ℝ≥0∞) + a + a → q ∈ e '' W := by
    intro q hq
    apply b4e
    change edist q (e x) < ε
    rw [edist_comm]
    exact hq.trans me7
  obtain ⟨b, hb, dyT⟩ := Metric.mem_nhds_iff.mp
    ((L.toHomeomorph.isOpenMap W amu).mem_nhds (mem_image_of_mem L hxW))
  change Metric.ball (L x) b ⊆ L '' W at dyT
  have f0U : MapsTo L.symm (Metric.ball (L x) b) W := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := dyT hy
    simpa only [L.symm_apply_apply] using hz
  have yI : Je r (e ∘ L.symm) (Metric.ball (L x) b) := by
    intro y hy z hz
    apply me1 g
      (convex_ball _ _) Metric.isOpen_ball
      (he.comp L.symm.toContinuousLinearMap.contMDiff.contMDiffOn
        (fun w hw ↦ cu3 (f0U hw))) ?_ hy hz
    intro w hw v
    exact meO g L
      (heD.mdifferentiableAt (cu3 (f0U hw)))
      (fun u ↦ (c9I _ (f0U hw) u).2) v
  have dcX : Qk (L ∘ e.symm) (e '' W) :=
    L.continuous.comp_continuousOn (e.symm.continuousOn.mono f0T)
  have ikh : ∀ q ∈ e '' W,
      Qj (𝓡 n) 𝓘(ℝ, Y) (L ∘ e.symm) q := fun q hq ↦
    L.differentiableAt.mdifferentiableAt.comp q
      (heD.mdifferentiableAt_symm (f0T hq))
  have eS2 : ∀ q ∈ e '' W, ∀ v : Qb (𝓡 n) q,
      ‖mvfderiv (𝓡 n) (L ∘ e.symm) q v‖ ≤ r * g.cV q v := by
    intro q hq v
    have hqW : e.symm q ∈ W := by
      obtain ⟨y, hy, rfl⟩ := hq
      simpa only [e.left_inv (cu3 hy)] using hy
    exact meP g L e heD (f0T hq)
      (zero_lt_one.trans hr) (fun u ↦ (c9I _ hqW u).1) v
  let V := (W ∩ L ⁻¹' Metric.ball (L x) b) ∩
    (e.source ∩ e ⁻¹' Metric.eball (e x) (a : ℝ≥0∞))
  have hVopen : IsOpen V :=
    (amu.inter (Metric.isOpen_ball.preimage L.continuous)).inter
      (e.isOpen_inter_preimage Metric.isOpen_eball)
  have hxV : x ∈ V := by
    refine ⟨⟨hxW, Metric.mem_ball_self hb⟩, hx, ?_⟩
    exact Metric.mem_eball_self (by exact_mod_cast ha)
  refine ⟨V, hVopen, hxV, fun y hy ↦ hy.2.1, yI.mono ?_, ?_⟩
  · rintro y ⟨z, hz, rfl⟩
    exact hz.1.2
  intro q hq q' hq'
  apply edist_le_mul_riemannianEDist_of_vector_differential g dcX ikh
    eS2 hball
  · obtain ⟨y, hy, rfl⟩ := hq
    change edist (e x) (e y) < (a : ℝ≥0∞)
    simpa only [edist_comm] using
      (show edist (e y) (e x) < (a : ℝ≥0∞) from hy.2.2)
  · obtain ⟨y, hy, rfl⟩ := hq'
    change edist (e x) (e y) < (a : ℝ≥0∞)
    simpa only [edist_comm] using
      (show edist (e y) (e x) < (a : ℝ≥0∞) from hy.2.2)
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [Qy M] {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option backward.isDefEq.respectTransparency false in
theorem y1l (hL : an6 F T iE)
    (G : alj F T iE p) (q₀ : M)
    (z : Qb (𝓡 n) p × ℝ)
    (hreg : z ∈ G.toapa.ahS)
    (hq : G.gamma z.1 z.2 ∈ (chartAt (Qa ℝ (Fin n)) q₀).source)
    (v : Qb (𝓡 n) q₀) :
    letI : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
      ⟨(F.metric T).toRiemannianMetric⟩
    fderiv ℝ ((fun x ↦ aat F T p x z.2) ∘ (extChartAt (𝓡 n) q₀).symm)
        (aY9 G q₀ z) v =
      bGw F T q₀ (aY9 G q₀ z, z.2)
        (fderiv ℝ (aY9 G q₀) z (0, 1)) v := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  obtain ⟨hτ, hmax, hmin, _⟩ := hreg.1
  have hsrc : z ∈ G.aJi.source := G.cuh.symm ▸ hreg
  have aKg : (G.gamma z.1 z.2, z.2) ∈ G.cBb := by
    change (G.gamma z.1 z.2, z.2) ∈ G.aJi.target
    simpa only [G.cgM] using G.aJi.map_source hsrc
  have hr := G.cBc (G.gamma z.1 z.2, z.2) aKg
  have hd := (iE1 hr).mdifferentiableAt (by simp)
  have hpair := iE2 hL G z.1 hτ hmax hmin hd
    hreg.2.2 (FiberBundle.extend (Qa ℝ (Fin n)) v (G.gamma z.1 z.2))
  have hc := gMs q₀ v hq hd
  change fderiv ℝ ((fun x ↦ aat F T p x z.2) ∘ (extChartAt (𝓡 n) q₀).symm)
      (extChartAt (𝓡 n) q₀ (G.gamma z.1 z.2)) v = _
  rw [hc, hpair, fpW G q₀ z ⟨mem_univ _, hτ, hmax⟩ hq]
  have lC : G.gamma z.1 z.2 ∈ (extChartAt (𝓡 n) q₀).source := by
    simpa only [extChartAt_source] using hq
  dsimp only [bGw, aY9]
  rw [(extChartAt (𝓡 n) q₀).left_inv lC]
  have d7 := eei (F := F) (T := T) q₀
    (G.gamma z.1 z.2, z.2) hq (jV (G.gamma z.1) z.2)
    (FiberBundle.extend (Qa ℝ (Fin n)) v (G.gamma z.1 z.2))
  rw [iE6 q₀ v hq] at d7
  exact d7.symm
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem qdu {f : M → ℝ} {q : M} (hmin : IsLocalMin f q) :
    IsLocalMin (f ∘ (extChartAt (𝓡 n) q).symm) (extChartAt (𝓡 n) q q) := by
  have hi := (contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := 1) q).contMDiffAt
    (extChartAt_target_mem_nhds (I := 𝓡 n) q)
  apply IsLocalMin.comp_continuous _ hi.continuousAt
  simpa only [extChartAt_to_inv] using hmin
theorem y1z {f : M → ℝ} {q : M}
    (hf : Qj (𝓡 n) (𝓘(ℝ, ℝ)) f q) (hmin : IsLocalMin f q) :
    mvfderiv (𝓡 n) f q = 0 := by
  ext v
  rw [← qdn q hf v,
    (qdu hmin).fderiv_eq_zero]
  rfl
theorem y1A (g : RiemannianMetric n M) (D : aO g)
    {f : M → ℝ} {q : M} (hf : Qn (𝓡 n) (𝓘(ℝ, ℝ)) 2 f q)
    (hmin : IsLocalMin f q) (v : Qb (𝓡 n) q) :
    0 ≤ D.k8 f q v v := by
  have hi : Qn (𝓡 n) (𝓡 n) 2 (extChartAt (𝓡 n) q).symm
      (extChartAt (𝓡 n) q q) :=
    (contMDiffOn_extChartAt_symm q).contMDiffAt
      (extChartAt_target_mem_nhds (I := 𝓡 n) q)
  have hf' : Qn (𝓡 n) (𝓘(ℝ, ℝ)) 2 f
      ((extChartAt (𝓡 n) q).symm (extChartAt (𝓡 n) q q)) := by
    simpa only [extChartAt_to_inv] using hf
  have jU := (hf'.comp (extChartAt (𝓡 n) q q) hi).contDiffAt
  have hzero := y1z (hf.mdifferentiableAt two_ne_zero) hmin
  unfold aO.k8 aO.axg
  rw [FiberBundle.extend_apply_self, qdq q hf v,
    hzero, zero_apply, sub_zero]
  exact y1m jU (qdu hmin) v
theorem laplacian_nonneg_of_isLocalMin (g : RiemannianMetric n M) (D : aO g)
    {f : M → ℝ} {q : M} (hf : Qn (𝓡 n) (𝓘(ℝ, ℝ)) 2 f q)
    (hmin : IsLocalMin f q) : 0 ≤ D.laplacian f q := by
  exact Finset.sum_nonneg (fun i _ ↦ y1A g D hf hmin
    (g.orthonormalBasis q i))
end PoincareMT.abG
end
section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem iE7 {f : M → ℝ} {q : M}
    (hf : Qn (𝓡 n) (𝓘(ℝ, ℝ)) 2 f q)
    {Y : (x : M) → Qb (𝓡 n) x}
    (hY : Qj (𝓡 n) (𝓡 n).tangent
      (fun x ↦ (⟨x, Y x⟩ : Qo (𝓡 n) M)) q) :
    Qj (𝓡 n) (𝓘(ℝ, ℝ))
      (fun x ↦ mvfderiv (𝓡 n) f x (Y x)) q := by
  have hD := (hf.mfderiv_const (m := 1) (by norm_num)).mdifferentiableAt one_ne_zero
  have hE := hD.clm_apply_of_inCoordinates hY (hf.mdifferentiableAt two_ne_zero)
  have hs := (contMDiff_snd_tangentBundle_modelSpace ℝ (𝓘(ℝ, ℝ)) (n := 1)).mdifferentiable
    one_ne_zero
  exact (hs (⟨f q, mfderiv (𝓡 n) (𝓘(ℝ, ℝ)) f q (Y q)⟩ :
    Qo (𝓘(ℝ, ℝ)) ℝ)).comp q hE
set_option backward.isDefEq.respectTransparency false in
theorem y1y (g : RiemannianMetric n M) (D : aO g)
    {f : M → ℝ} {q : M} (hf : Qn (𝓡 n) (𝓘(ℝ, ℝ)) 2 f q)
    (u : Qb (𝓡 n) q) :
    TensorialAt (𝓡 n) (Qa ℝ (Fin n))
      (fun Y : (x : M) → Qb (𝓡 n) x ↦
        mvfderiv (𝓡 n) (fun x ↦ mvfderiv (𝓡 n) f x (Y x)) q u -
          mvfderiv (𝓡 n) f q (D.connection Y q u)) q := by
  constructor
  · intro a Y ha hY
    have heq : (fun x ↦ mvfderiv (𝓡 n) f x ((a • Y) x)) =
        (fun x ↦ a x * mvfderiv (𝓡 n) f x (Y x)) := by
      funext x
      change mvfderiv (𝓡 n) f x (a x • Y x) = _
      exact (mvfderiv (𝓡 n) f x).map_smul (a x) (Y x)
    rw [heq, mvfderiv_fun_mul ha (iE7 hf hY),
      D.connection.isCovariantDerivativeOnUniv.leibniz hY ha]
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul]
    ring
  · intro Y Z hY hZ
    have heq : (fun x ↦ mvfderiv (𝓡 n) f x ((Y + Z) x)) =
        (fun x ↦ mvfderiv (𝓡 n) f x (Y x) + mvfderiv (𝓡 n) f x (Z x)) := by
      funext x
      simp only [Pi.add_apply, map_add]
    rw [heq, mvfderiv_fun_add (iE7 hf hY)
      (iE7 hf hZ),
      D.connection.isCovariantDerivativeOnUniv.add hY hZ]
    simp only [_root_.add_apply, map_add]
    ring
set_option backward.isDefEq.respectTransparency false in
theorem y1x (g : RiemannianMetric n M) (D : aO g)
    {f : M → ℝ} {q : M} (hf : Qn (𝓡 n) (𝓘(ℝ, ℝ)) 2 f q)
    (u : Qb (𝓡 n) q) {Y : (x : M) → Qb (𝓡 n) x}
    (hY : Qj (𝓡 n) (𝓡 n).tangent
      (fun x ↦ (⟨x, Y x⟩ : Qo (𝓡 n) M)) q) :
    D.k8 f q u (Y q) =
      mvfderiv (𝓡 n) (fun x ↦ mvfderiv (𝓡 n) f x (Y x)) q u -
        mvfderiv (𝓡 n) f q (D.connection Y q u) := by
  have hext := FiberBundle.mdifferentiableAt_extend (𝓡 n) (Qa ℝ (Fin n)) (Y q)
  have h := (y1y g D hf u).pointwise hY hext
    (FiberBundle.extend_apply_self (Qa ℝ (Fin n)) (Y q)).symm
  simpa only [aO.k8, aO.axg,
    FiberBundle.extend_apply_self] using h.symm
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
noncomputable def eek (G : alj F T iE p)
    (Z : Qb (𝓡 n) p) (s : ℝ) : ℝ :=
  (F.metric T).inner (G.wJ Z s)
    (jV (G.wJ Z) s) (jV (G.wJ Z) s)
set_option backward.isDefEq.respectTransparency false in
theorem qec (G : alj F T iE p)
    (Z : Qb (𝓡 n) p) :
    Qd (𝓘(ℝ, ℝ)) (𝓡 n) ∞ (G.wJ Z)
      {s | (Z, s) ∈ G.awH} := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  exact G.azM.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
    (fun _ hs ↦ hs)
theorem qee (G : alj F T iE p)
    (Z : Qb (𝓡 n) p) {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    Qk (eek G Z) (Icc 0 (Real.sqrt τ)) := by
  have hU : IsOpen {s : ℝ | (Z, s) ∈ G.awH} :=
    G.aKW.preimage (continuous_const.prodMk continuous_id)
  apply (qdG (F.metric T) hU
    ((qec G Z).of_le (by decide))).mono
  intro s hs
  apply G.aA2
  exact ⟨mem_univ _, hs.1, hs.2.trans_lt (Real.sqrt_lt_sqrt hτ.le hmax)⟩
theorem y3J (G : alj F T iE p)
    (Z : Qb (𝓡 n) p) {s : ℝ} (hs : s ∈ Ioo 0 (Real.sqrt iE)) :
    eek G Z s = (2 * s) ^ 2 *
      (F.metric T).inner (G.gamma Z (s ^ 2))
        (jV (G.gamma Z) (s ^ 2)) (jV (G.gamma Z) (s ^ 2)) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  have hmax : 0 < iE := Real.sqrt_pos.mp (hs.1.trans hs.2)
  have aJh : s ^ 2 < iE := by nlinarith [Real.sq_sqrt hmax.le, hs.1, hs.2]
  have heq : G.wJ Z =ᶠ[𝓝 s] (fun r : ℝ ↦ G.gamma Z (r ^ 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    exact G.azL Z r ⟨hr.1.le, hr.2⟩
  rw [eek, y2n (F.metric T) heq]
  apply y2o
  have hg := G.bwt.contMDiffAt (x := (Z, s ^ 2))
    ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ Z, sq_pos_of_pos hs.1, aJh⟩)
  exact (hg.comp (s ^ 2) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt
    (by simp)
end PoincareMT.abG
end
section
open MeasureTheory Set Filter
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [T3Space M] [SecondCountableTopology M] [Qw M] [Jc M]
set_option backward.isDefEq.respectTransparency false in
theorem y0z
    (g : RiemannianMetric n M) {f : M → ℝ}
    (hf : ∀ q : M,
      ∃ S : Set (Qa ℝ (Fin n)), IsOpen S ∧ extChartAt (𝓡 n) q q ∈ S ∧
        S ⊆ (extChartAt (𝓡 n) q).target ∧
        ∃ K : ℝ≥0, Je K (f ∘ (extChartAt (𝓡 n) q).symm) S) :
    m7 g {q | ¬ Qj (𝓡 n) (𝓘(ℝ, ℝ)) f q} = 0 := by
  apply measure_null_of_locally_null
  intro q _hq
  obtain ⟨S, hSopen, hqS, _hStarget, K, zO⟩ := hf q
  obtain ⟨r, hr, _hrtarget, C, lC⟩ := foV g q
  let e := extChartAt (𝓡 n) q
  let U := S ∩ Metric.ball (e q) r
  have hUopen : IsOpen U := hSopen.inter Metric.isOpen_ball
  have hqU : e q ∈ U := ⟨hqS, Metric.mem_ball_self hr⟩
  let B := {y | y ∈ U ∧ ¬ Qp ℝ (f ∘ e.symm) y}
  have l9Z : volume B = 0 := by
    have adX : ∀ᵐ y ∂volume, y ∈ U → Qp ℝ (f ∘ e.symm) y := by
      filter_upwards [LipschitzOnWith.ae_differentiableWithinAt_of_mem (μ := volume)
        (zO.mono (show U ⊆ S from inter_subset_left))] with y hy hyU
      exact (hy hyU).differentiableAt (hUopen.mem_nhds hyU)
    simpa only [Classical.not_imp] using ae_iff.mp adX
  have himage : m7 g (e.symm '' B) = 0 :=
    f0e g
      (fun _ hy ↦ hy.1.2) l9Z lC
  let V := e.source ∩ e ⁻¹' U
  have hV : V ∈ 𝓝 q := inter_mem (extChartAt_source_mem_nhds (I := 𝓡 n) q)
    ((continuousAt_extChartAt (I := 𝓡 n) q).preimage_mem_nhds (hUopen.mem_nhds hqU))
  refine ⟨V ∩ {x | ¬ Qj (𝓡 n) (𝓘(ℝ, ℝ)) f x},
    inter_mem (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin, ?_⟩
  apply measure_mono_null _ himage
  intro x hx
  refine ⟨e x, ⟨hx.1.2, ?_⟩, e.left_inv hx.1.1⟩
  intro hdiff
  apply hx.2
  apply (mdifferentiableAt_iff_source_of_mem_source (I := 𝓡 n)
    (I' := 𝓘(ℝ, ℝ)) (f := f) (x := q)
    (by simpa only [← extChartAt_source (𝓡 n)] using hx.1.1)).mpr
  simpa only [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ]
    using hdiff.mdifferentiableAt
end PoincareMT.abG
end
section
open MeasureTheory Set Filter
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [T3Space M] [SecondCountableTopology M] [Qw M] [Jc M]
set_option backward.isDefEq.respectTransparency false in
theorem y0x
    (g : RiemannianMetric n M) {f : Qa ℝ (Fin n) → M}
    (hf : MDifferentiable (𝓡 n) (𝓡 n) f) :
    m7 g (f '' {x | ¬ Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x)}) = 0 := by
  apply measure_null_of_locally_null
  intro q _hq
  obtain ⟨r, hr, _hrtarget, C, lC⟩ := foV g q
  let e := extChartAt (𝓡 n) q
  let U := Metric.ball (e q) r
  let V := e.source ∩ e ⁻¹' U
  have hV : V ∈ 𝓝 q := inter_mem (extChartAt_source_mem_nhds (I := 𝓡 n) q)
    ((continuousAt_extChartAt (I := 𝓡 n) q).preimage_mem_nhds
      (Metric.ball_mem_nhds _ hr))
  let A := {x | ¬ Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x) ∧ f x ∈ V}
  have jU : ∀ x ∈ A, Qp ℝ (e ∘ f) x := by
    intro x hx
    have he : Qj (𝓡 n) (𝓡 n) e (f x) :=
      mdifferentiableAt_extChartAt (by
        simpa only [← extChartAt_source (𝓡 n)] using hx.2.1)
    exact (he.comp x (hf x)).differentiableAt
  have hdet : ∀ x ∈ A, (fderiv ℝ (e ∘ f) x).det = 0 := by
    intro x hx
    let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
      inferInstanceAs (FiniteDimensional ℝ (Qa ℝ (Fin n)))
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    intro hker
    have hinj : Function.Injective (fderiv ℝ (e ∘ f) x) := LinearMap.ker_eq_bot.mp hker
    have he : Qj (𝓡 n) (𝓡 n) e (f x) :=
      mdifferentiableAt_extChartAt (by
        simpa only [← extChartAt_source (𝓡 n)] using hx.2.1)
    have hchain := mfderiv_comp x he (hf x)
    rw [mfderiv_eq_fderiv] at hchain
    have hdf : Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x) := by
      intro v w hvw
      apply hinj
      rw [hchain]
      exact congrArg (mfderiv (𝓡 n) (𝓡 n) e (f x)) hvw
    exact hx.1 ⟨hdf, LinearMap.injective_iff_surjective.mp hdf⟩
  have aag : volume ((e ∘ f) '' A) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx ↦ (jU x hx).hasFDerivAt.hasFDerivWithinAt) hdet
  have himage : m7 g (e.symm '' ((e ∘ f) '' A)) = 0 :=
    f0e g
      (by rintro _ ⟨x, hx, rfl⟩; exact hx.2.2) aag lC
  refine ⟨V ∩ f '' {x | ¬ Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x)},
    inter_mem (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin, ?_⟩
  apply measure_mono_null _ himage
  rintro y ⟨hyV, x, hx, rfl⟩
  exact ⟨e (f x), ⟨x, ⟨hx, hyV⟩, rfl⟩, e.left_inv hyV.1⟩
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
theorem y0n (g : RiemannianMetric n M) {x y : M}
    (hxy : x = y) (X : Qb (𝓡 n) x) (Y : Qb (𝓡 n) y)
    (D : (q : M) → Qb (𝓡 n) q → ℝ)
    (hX : ∀ v, D x v = g.inner x X v) (hY : ∀ v, D y v = g.inner y Y v) :
    hxy ▸ X = Y := by
  subst y
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro v
  exact (hX v).symm.trans (hY v)
variable [Qy M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
theorem y0o
    (hL : an6 F T iE) (G : alj F T iE p)
    (Z W : Qb (𝓡 n) p) {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE)
    (hZ : aEx F T 0 τ (G.path Z τ hτ hmax))
    (hW : aEx F T 0 τ (G.path W τ hτ hmax))
    (j6 : G.gamma Z τ = G.gamma W τ)
    (hl : Qj (𝓡 n) (𝓘(ℝ, ℝ)) (fun q ↦ aat F T p q τ)
      (G.gamma Z τ))
    (hsZ : Function.Surjective (G.toapa.aGm Z τ))
    (hsW : Function.Surjective (G.toapa.aGm W τ)) :
    j6 ▸ jV (n := n) (G.gamma Z) τ =
      jV (n := n) (G.gamma W) τ := by
  apply y0n (F.metric (T - τ)) j6 _ _
    (fun q v ↦ mvfderiv (𝓡 n) (fun x ↦ aat F T p x τ) q v)
  · exact iE2 hL G Z hτ hmax hZ hl hsZ
  · exact iE2 hL G W hτ hmax hW
      (j6 ▸ hl) hsW
end PoincareMT.abG
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [Qy M] [T3Space M] [Qw M] [Jc M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
set_option maxHeartbeats 800000 in
theorem y0p
    (hL : an6 F T iE) (akk : aKl F T iE)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    Measurable (fun q : M ↦ deriv (fun s ↦ aat F T p q s) τ) := by
  let a := τ / 2
  let b := (τ + iE) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have haτ : a < τ := by dsimp [a]; linarith
  have hτb : τ < b := by dsimp [b]; linarith
  have hb : b < iE := by dsimp [b]; linarith
  let c := fun s : ℝ ↦ max a (min b s)
  have hc (s : ℝ) : c s ∈ Ioo 0 iE :=
    ⟨ha.trans_le (le_max_left _ _),
      (max_le (haτ.trans hτb).le (min_le_left _ _)).trans_lt hb⟩
  let f := fun (q : M) (s : ℝ) ↦ aat F T p q (c s)
  have hf : Continuous f.uncurry :=
    (eXw hL akk p).comp_continuous
      (continuous_fst.prodMk (show Continuous (fun z : M × ℝ ↦ c z.2) by
        dsimp only [c]; fun_prop)) (fun z ↦ ⟨mem_univ _, hc z.2⟩)
  have hm : Measurable (fun q : M ↦ deriv (f q) τ) :=
    (measurable_deriv_with_param hf).comp (measurable_id.prodMk measurable_const)
  have heq (q : M) : deriv (f q) τ = deriv (fun s ↦ aat F T p q s) τ := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_Ioo.mem_nhds (show τ ∈ Ioo a b from ⟨haτ, hτb⟩)] with s hs
    dsimp only [f, c]
    rw [min_eq_right hs.2.le, max_eq_right hs.1.le]
  simpa only [heq] using hm
theorem y0q
    (hL : an6 F T iE) (akk : aKl F T iE)
    {τ : ℝ} (hτ : 0 < τ) (hmax : τ < iE) :
    Measurable (fun q : M ↦ -deriv (fun s ↦ aat F T p q s) τ +
      ((n : ℝ) / 2 - aat F T p q τ) / τ) := by
  have hu : Continuous (fun q : M ↦ aat F T p q τ) :=
    (eXw hL akk p).comp_continuous
      (continuous_id.prodMk continuous_const) (fun _ ↦ ⟨mem_univ _, hτ, hmax⟩)
  exact (y0p hL akk hτ hmax).neg.add
    ((measurable_const.sub hu.measurable).div_const τ)
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Bundle Topology NNReal
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [Qy M] [T3Space M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p q : M}
theorem y05
    (hL : an6 F T iE)
    (akk : aKl F T iE)
    {S : Set ℝ} (hS : Convex ℝ S) (ecF : S ⊆ Set.Ioo 0 iE)
    {C : ℝ≥0}
    (avZ : ∀ s ∈ S, ∃ B : cKD F T p q s,
      |deriv (fun t ↦ B.representative (q, t)) s| ≤ C) :
    Je C (fun s ↦ aat F T p q s) S := by
  have hf : Qk (fun s ↦ aat F T p q s) S :=
    (eXw hL akk p).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hs ↦ ⟨Set.mem_univ _, ecF hs⟩)
  apply y07 hS hf
  intro s hs
  obtain ⟨B, hB⟩ := avZ s hs
  obtain ⟨d, hd⟩ := B.fUl_derivative
  have hdom : ∀ᶠ z : M × ℝ in 𝓝 (q, s),
      aat F T p z.1 z.2 ≤ B.representative z :=
    Filter.eventually_of_mem (B.a5x.mem_nhds B.aCc) B.dominates
  refine ⟨fun t ↦ B.representative (q, t),
    ContinuousLinearMap.toSpanSingleton ℝ d, hd.hasFDerivAt, B.touches,
    (continuous_const.prodMk continuous_id).continuousAt hdom, ?_⟩
  simpa only [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, hd.deriv] using hB
end PoincareMT.abG
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
set_option backward.isDefEq.respectTransparency false in
theorem y0t (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M} {x : Qa ℝ (Fin n)}
    (hJ : 0 < asc g f x) :
    Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x) := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qb (𝓡 n) (f x)) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qb (𝓡 n) : M → Type _) (f x)
  let D : Qa ℝ (Fin n) →ₗ[ℝ] Qb (𝓡 n) (f x) :=
    (mfderiv (𝓡 n) (𝓡 n) f x).toLinearMap
  rw [fpB] at hJ
  have hker : D.ker = ⊥ := by
    by_contra hne
    exact hJ.ne' (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr hne)
  have hinj : Function.Injective D := LinearMap.ker_eq_bot.mp hker
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rfl) (f := D)).mp hinj⟩
set_option backward.isDefEq.respectTransparency false in
theorem y0w {f : Qa ℝ (Fin n) → M}
    (hf : Ql (𝓡 n) (𝓡 n) ∞ f)
    (hD : ∀ x, Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x)) :
    IsOpenMap f := by
  apply isOpenMap_iff_nhds_le.mpr
  intro x
  let c := chartAt (Qa ℝ (Fin n)) (f x)
  let H : Qa ℝ (Fin n) → Qa ℝ (Fin n) := c ∘ f
  have hc : f x ∈ c.source := mem_chart_source _ _
  have hH : Qm ℝ ∞ H x := by
    have hh := ((contMDiffAt_extChartAt' (I := 𝓡 n) (n := ∞) hc).comp x (hf x)).contDiffAt
    simpa only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] using hh
  have hdH : Function.Bijective (fderiv ℝ H x) := by
    have hd := mfderiv_comp x (mdifferentiableAt_extChartAt hc)
      ((hf x).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, mfderiv_extChartAt_self, ContinuousLinearMap.id_comp] at hd
    have heq : fderiv ℝ H x = mfderiv (𝓡 n) (𝓡 n) f x := by
      simpa only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp] using hd
    rw [heq]
    exact hD x
  let L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n) :=
    (LinearEquiv.ofBijective (fderiv ℝ H x).toLinearMap hdH).toContinuousLinearEquiv
  have hder : HasFDerivAt H (L : Qa ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)) x := (hH.differentiableAt (by simp)).hasFDerivAt
  let e := hH.toOpenPartialHomeomorph H hder (by simp)
  have he : x ∈ e.source := hH.mem_toOpenPartialHomeomorph_source hder (by simp)
  have hmap : map H (𝓝 x) = 𝓝 (H x) := e.map_nhds_eq he
  have heq : (c.symm ∘ H) =ᶠ[𝓝 x] f := by
    filter_upwards [(hf x).continuousAt (c.open_source.mem_nhds hc)] with y hy
    exact c.left_inv hy
  have bX9 : map f (𝓝 x) = 𝓝 (f x) := by
    calc
      map f (𝓝 x) = map c.symm (map H (𝓝 x)) := by
        rw [map_map]
        exact Filter.map_congr heq.symm
      _ = map c.symm (𝓝 (H x)) := congrArg (map c.symm) hmap
      _ = 𝓝 (f x) := c.symm_map_nhds_eq hc
  exact bX9.ge
end PoincareMT.abG
end
section
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.abG
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {J : Set ℝ} {F : bY n M J} {T iE : ℝ} {p : M}
noncomputable def qep
    (G : alj F T iE p) (τ : ℝ) (hτ : 0 < τ)
    (hsource : (aym G τ).source = univ)
    (htarget : (aym G τ).target = univ) :
    Diffeomorph (𝓡 n) (𝓡 n) (Qa ℝ (Fin n)) M ∞ :=
  let L := LinearEquiv.smulOfNeZero ℝ (Qa ℝ (Fin n)) (2 * Real.sqrt τ)⁻¹
    (inv_ne_zero (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 hτ).ne'))
  L.toContinuousLinearEquiv.toDiffeomorph.trans (qes G τ hsource htarget)
set_option backward.isDefEq.respectTransparency false in
theorem qeq
    (G : alj F T iE p) (τ : ℝ) (hτ : 0 < τ)
    (hsource : (aym G τ).source = univ)
    (htarget : (aym G τ).target = univ)
    (y : Qa ℝ (Fin n)) :
    qep G τ hτ hsource htarget y =
      cCY G τ y := by
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨(F.metric T).toRiemannianMetric⟩
  change aym G τ ((2 * Real.sqrt τ)⁻¹ • y) = _
  rw [drE, map_smul]
  rfl
set_option backward.isDefEq.respectTransparency false in
theorem y4j
    (G : alj F T iE p) {τ : ℝ} (hτ : 0 < τ)
    (hsource : (aym G τ).source = univ)
    (htarget : (aym G τ).target = univ)
    (acN : ∀ x u v : Qa ℝ (Fin n),
      axQ (F.metric (T - τ)) (aym G τ) x u v =
        4 * τ * inner ℝ u v)
    (x u v : Qa ℝ (Fin n)) :
    axQ (F.metric (T - τ)) (cCY G τ) x u v =
      inner ℝ u v := by
  let a := (2 * Real.sqrt τ)⁻¹
  let L := (LinearEquiv.smulOfNeZero ℝ (Qa ℝ (Fin n)) a
    (inv_ne_zero (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 hτ).ne'))).toContinuousLinearEquiv
  let E := qes G τ hsource htarget
  have hfun : cCY G τ = E ∘ L := by
    funext y
    exact (qeq G τ hτ hsource htarget y).symm
  rw [hfun]
  change (F.metric (T - τ)).inner (E (L x))
    (mfderiv (𝓡 n) (𝓡 n) (E ∘ L) x u)
    (mfderiv (𝓡 n) (𝓡 n) (E ∘ L) x v) = _
  have hE := (E.contMDiffAt (x := L x)).mdifferentiableAt (by simp)
  rw [mfderiv_comp_apply x hE L.differentiableAt.mdifferentiableAt,
    mfderiv_comp_apply x hE L.differentiableAt.mdifferentiableAt,
    mfderiv_eq_fderiv, L.fderiv]
  change axQ (F.metric (T - τ)) (aym G τ)
    (a • x) (a • u) (a • v) = _
  rw [acN]
  simp only [inner_smul_left, inner_smul_right, conj_trivial]
  dsimp only [a]
  have hs : (Real.sqrt τ) ^ 2 = τ := Real.sq_sqrt hτ.le
  have hn : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.2 hτ).ne'
  field_simp
  rw [hs]
  ring
end PoincareMT.abG
end
section
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem zjA (D : aO g)
    (f : M → ℝ) (c : ℝ) (x : M) :
    let b := g.orthonormalBasis x
    D.iF7 f c x = D.z6 x +
      (∑ i, ∑ j, (D.k8 f x (b i) (b j)) ^ 2) +
      2 * (∑ i, ∑ j, D.e4 x (b i) (b j) * D.k8 f x (b i) (b j)) -
      2 * c * (D.aF x + D.laplacian f x) + (n : ℝ) * c ^ 2 := by
  classical
  let : Bundle.RiemannianBundle (Qb (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let b := g.orthonormalBasis x
  have d7 (i j) : g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    b.inner_eq_ite i j
  have he (i j) :
      (D.e4 x (b i) (b j) + D.k8 f x (b i) (b j) -
          c * g.inner x (b i) (b j)) ^ 2 =
        (D.e4 x (b i) (b j)) ^ 2 + (D.k8 f x (b i) (b j)) ^ 2 +
          2 * (D.e4 x (b i) (b j) * D.k8 f x (b i) (b j)) -
          2 * c * (if i = j then D.e4 x (b i) (b j) +
            D.k8 f x (b i) (b j) else 0) +
          (if i = j then c ^ 2 else 0) := by
    rw [d7]
    split_ifs <;> ring
  have hdim : Module.finrank ℝ (Qb (𝓡 n) x) = n :=
    finrank_euclideanSpace_fin
  dsimp only [b] at he
  simp only [iF7, he,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdim]
  simp only [z6, aF, laplacian,
    Finset.sum_add_distrib]
end PoincareMT.aO
end
section
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.akq
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M]
  [Qg (𝓡 n) ∞ M] [Qw M] [Jc M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qy M]
theorem j3A (S : akq n M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : M, ∀ v : Qb (𝓡 n) x,
      |S.connection.k8 S.potential x v v| ≤ C * S.metric.inner x v v := by
  obtain ⟨K, hK, hbound⟩ := S.a72
  refine ⟨1 / 2 + (n : ℝ) ^ 3 * K, by positivity, ?_⟩
  intro x v
  have hv : 0 ≤ S.metric.inner x v v := by
    by_cases h : v = 0
    · simp [h]
    · exact (S.metric.pos x v h).le
  have awc := S.connection.bxt x v
  have hdim : Module.finrank ℝ (Qb (𝓡 n) x) = n := by
    change Module.finrank ℝ (Qa ℝ (Fin n)) = n
    simp
  simp only [Fintype.card_fin, hdim] at awc
  have kq : S.connection.iQ x ≤ K :=
    (le_abs_self _).trans (hbound x)
  have zcW : |S.connection.e4 x v v| ≤ (n : ℝ) ^ 3 * K *
      S.metric.inner x v v :=
    awc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left kq (by positivity)) hv)
  have aze : S.connection.k8 S.potential x v v =
      (1 / 2 : ℝ) * S.metric.inner x v v - S.connection.e4 x v v := by
    linarith [S.bMT x v v]
  rw [aze]
  calc
    |(1 / 2 : ℝ) * S.metric.inner x v v - S.connection.e4 x v v| ≤
        |(1 / 2 : ℝ) * S.metric.inner x v v| + |S.connection.e4 x v v| :=
      abs_sub _ _
    _ ≤ (1 / 2 : ℝ) * S.metric.inner x v v +
        (n : ℝ) ^ 3 * K * S.metric.inner x v v := by
      rw [abs_of_nonneg (mul_nonneg (by norm_num) hv)]
      exact add_le_add_right zcW _
    _ = (1 / 2 + (n : ℝ) ^ 3 * K) * S.metric.inner x v v := by ring
end PoincareMT.akq
end
section
set_option linter.style.haveILetI false
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
namespace bMS
variable {P : Type u} [Qc P]
  [Qe (Qa ℝ (Fin 3)) P] [Qg (𝓡 3) ∞ P]
theorem zdL (d : bMS (P := P))
    (t : ℝ) (ht : t < 0) :
    letI := d.aFT
    letI := d.a0Z
    letI := d.a4F
    ∀ p : d.surface, ∀ v w : Qb (𝓡 2) p,
      (d.cC3 t).inner p v w =
        (-t) * (d.cC3 (-1)).inner p v w := by
  letI := d.aFT
  letI := d.a0Z
  letI := d.a4F
  intro p v w
  rw [d.gKS t ht, d.gKS (-1) (by norm_num)]
  ring
theorem qhR (d : bMS (P := P))
    (t : ℝ) (ht : t < 0) :
    letI := d.aFT
    letI := d.a0Z
    letI := d.a4F
    letI := d.aUV
    letI := d.aZ7
    ∀ p : d.surface × ℝ, ∀ v w : Qb (𝓡 3) p,
      (d.bMR t).inner p v w =
        (-t) * (d.cC3 (-1)).inner p.1
          (d.cKu p v) (d.cKu p w) +
      d.cTT p v * d.cTT p w := by
  letI := d.aFT
  letI := d.a0Z
  letI := d.a4F
  letI := d.aUV
  letI := d.aZ7
  intro p v w
  rw [d.kNY_formula t ht, d.zdL t ht]
end bMS
namespace a3l
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qw M] [Jc M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qy M]
  {S : akq 3 M} {G : apL S}
theorem mmu (q : a3l G) :
    letI := q.a4E
    letI := q.a61
    letI := q.a62
    letI := q.product.aFT
    letI := q.product.a0Z
    letI := q.product.a4F
    letI := q.product.aUV
    letI := q.product.aZ7
    ∀ p : q.product.surface × ℝ, ∀ v w : Qb (𝓡 3) p,
      let v' := mfderiv (𝓡 3) (𝓡 3) q.involution p v
      let w' := mfderiv (𝓡 3) (𝓡 3) q.involution p w
      (q.product.cC3 (-1)).inner p.1
          (q.product.cKu p v)
          (q.product.cKu p w) =
        (q.product.cC3 (-1)).inner (q.involution p).1
          (q.product.cKu (q.involution p) v')
          (q.product.cKu (q.involution p) w') ∧
      q.product.cTT p v * q.product.cTT p w =
        q.product.cTT (q.involution p) v' *
          q.product.cTT (q.involution p) w' := by
  letI := q.a4E
  letI := q.a61
  letI := q.a62
  letI := q.product.aFT
  letI := q.product.a0Z
  letI := q.product.a4F
  letI := q.product.aUV
  letI := q.product.aZ7
  intro p v w
  have h₁ := q.fSq (-1) (by norm_num) p v w
  have h₂ := q.fSq (-2) (by norm_num) p v w
  simp only [q.product.qhR (-1) (by norm_num),
    q.product.qhR (-2) (by norm_num)] at h₁ h₂
  dsimp only
  constructor <;> linarith
end a3l
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.a3l
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qw M] [Jc M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qy M]
  {S : akq 3 M} {G : apL S}
theorem mmq (q : a3l G) :
    letI := q.a4E
    letI := q.a61
    letI := q.a62
    letI := q.product.aFT
    letI := q.product.aUV
    letI := q.product.aZ7
    letI := q.bAN
    letI := q.bF1
    letI := q.bTy
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ q.quotient_map := by
  let := q.a4E
  let := q.a61
  let := q.a62
  let := q.product.aFT
  let := q.product.aUV
  let := q.product.aZ7
  let := q.bAN
  let := q.bF1
  let := q.bTy
  apply Poincare.cd8 q.do7
  intro p
  exact (q.product.bMR (-1)).aXJ
    (q.cgZ (-1)) p
    (fun v w ↦ (q.eWA (-1) (by norm_num) p v w).symm)
theorem qhK (q : a3l G) :
    letI := q.a4E
    letI := q.a61
    letI := q.a62
    letI := q.product.aFT
    letI := q.product.aUV
    letI := q.product.aZ7
    letI := q.bAN
    letI := q.bF1
    letI := q.bTy
    IsOpenQuotientMap q.quotient_map := by
  let := q.a4E
  let := q.a61
  let := q.a62
  let := q.product.aFT
  let := q.product.aUV
  let := q.product.aZ7
  let := q.bAN
  let := q.bF1
  let := q.bTy
  exact ⟨q.eR3, q.do7.continuous,
    q.mmq.isOpenMap⟩
theorem lDT (r : Setoid aZ)
    (hr : ∀ x y, r x y ↔ x = y ∨ x = -y)
    (q : a3l G) :
    letI := q.a4E
    letI := q.a61
    letI := q.a62
    letI := q.product.aFT
    letI := q.product.a0Z
    letI := q.product.a4F
    letI := q.product.aUV
    letI := q.product.aZ7
    letI := q.bAN
    letI := q.bF1
    letI := q.bTy
    (∀ p : q.product.surface × ℝ,
      q.involution p = (q.product.aEC.symm (-(q.product.aEC p.1)), p.2)) →
    ∃ e : q.aQD ≃ₜ (Quotient r × ℝ), ∀ p : q.product.surface × ℝ,
      e (q.quotient_map p) = (Quotient.mk r (q.product.aEC p.1), p.2) := by
  let := q.a4E
  let := q.a61
  let := q.a62
  let := q.product.aFT
  let := q.product.a0Z
  let := q.product.a4F
  let := q.product.aUV
  let := q.product.aZ7
  let := q.bAN
  let := q.bF1
  let := q.bTy
  intro oA
  let E : q.product.surface × ℝ ≃ₜ aZ × ℝ :=
    q.product.aEC.toHomeomorph.prodCongr (Homeomorph.refl ℝ)
  let proj : aZ × ℝ → Quotient r × ℝ := Prod.map (Quotient.mk r) id
  have r8 : IsOpenQuotientMap proj :=
    (Poincare.Topology.fj6 r Neg.neg continuous_neg hr).prodMap
      IsOpenQuotientMap.id
  have hc : IsOpenQuotientMap (proj ∘ E) := r8.comp E.isOpenQuotientMap
  let f : C(q.product.surface × ℝ, q.aQD) :=
    ⟨q.quotient_map, q.do7.continuous⟩
  let c : C(q.product.surface × ℝ, Quotient r × ℝ) := ⟨proj ∘ E, hc.continuous⟩
  have hf : Topology.IsQuotientMap f := q.qhK.isQuotientMap
  have hcf : ∀ p p', f p = f p' ↔ c p = c p' := by
    intro p p'
    change q.quotient_map p = q.quotient_map p' ↔
      (Quotient.mk r (q.product.aEC p.1), p.2) =
        (Quotient.mk r (q.product.aEC p'.1), p'.2)
    rw [q.iB5, oA p]
    constructor
    · rintro (rfl | rfl)
      · rfl
      · apply Prod.ext
        · apply Quotient.sound
          apply (hr _ _).mpr
          right
          simp
        · rfl
    · intro h
      have hs := Quotient.exact (congrArg Prod.fst h)
      have hl := congrArg Prod.snd h
      rcases (hr _ _).mp hs with hs | hs
      · left
        exact Prod.ext (q.product.aEC.injective hs.symm) hl.symm
      · right
        apply Prod.ext
        · apply q.product.aEC.injective
          rw [hs]
          simp
        · exact hl.symm
  refine ⟨hf.fj7 hc.isQuotientMap hcf, ?_⟩
  intro p
  exact hf.fSQ hc.isQuotientMap hcf p
end PoincareMT.a3l
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qw M] [Jc M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Qy M]
inductive ezd
    (S : akq 3 M)
    (G : apL S) : Type (u + 2) where
  | edK : cig G →
      ezd S G
  | cSl : dFU G →
      ezd S G
  | edL : a3l G →
      ezd S G
structure zdY
    (S : akq 3 M) where
  flow : apL S
  model : ezd S flow
structure qh2
    (S : akq 3 M) where
  conclusion : zdY S
end PoincareMT
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set PoincareMT Module
open scoped Manifold ContDiff Bundle Topology InnerProductSpace
namespace PoincareMT.bY.Splitting
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
private abbrev E3 := Qa ℝ (Fin 3)
private abbrev cXW := (𝓡 2).prod 𝓘(ℝ, ℝ)
private instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
private def bBS (x : aZ) : Qb (𝓡 2) x →L[ℝ] E3 :=
  mvfderiv (𝓡 2) (Subtype.val : aZ → E3) x
private theorem ziZ (x : aZ)
    (v : Qb (𝓡 2) x) :
    inner ℝ (x : E3) (bBS x v) = 0 := by
  apply Submodule.mem_orthogonal_singleton_iff_inner_right.mp
  rw [← range_mvfderiv_subtypeVal (n := 2) x]
  exact ⟨v, rfl⟩
private theorem zi0 (x : aZ) :
    Function.Injective (fun v : Qb (𝓡 2) x × ℝ =>
      bBS x v.1 + v.2 • (x : E3)) := by
  intro u v huv
  have hx : inner ℝ (x : E3) (x : E3) = 1 := by
    rw [real_inner_self_eq_norm_sq]
    have hn : ‖(x : E3)‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using x.property
    rw [hn, one_pow]
  have w8 := congrArg (fun z : E3 => inner ℝ (x : E3) z) huv
  simp only [inner_add_right, real_inner_smul_right, ziZ,
    hx, mul_one, zero_add] at w8
  apply Prod.ext
  · apply injective_mvfderiv_subtypeVal_sphere (n := 2) x
    exact add_right_cancel (by simpa only [w8, bBS] using huv)
  · exact w8
variable {P : Type*} [Qc P]
  [Qe E3 P] [Qg (𝓡 3) ∞ P]
private theorem qjv
    {E : Type*} [Qf E] [Qi ℝ E]
    (f : P → E) (hf : Ql (𝓡 3) 𝓘(ℝ, E) ∞ f)
    (X : ∀ p : P, Qb (𝓡 3) p)
    (hX : Ql (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, E3)) ∞
      (fun p => Bundle.TotalSpace.mk' E3 p (X p))) :
    Ql (𝓡 3) 𝓘(ℝ, E) ∞ (fun p => mvfderiv (𝓡 3) f p (X p)) := by
  exact (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp
    ((hf.contMDiff_tangentMap (m := ∞) (by simp)).comp hX)
private def f2l
    (e : P ≃ₘ⟮𝓡 3, cXW⟯ (aZ × ℝ)) (p : P) :
    Qb (𝓡 3) p →L[ℝ] E3 :=
  mvfderiv (𝓡 3) (fun z => (e z).1.val) p +
    (mvfderiv (𝓡 3) (fun z => (e z).2) p).smulRight (e p).1.val
omit [Qg (𝓡 3) ∞ P] in
private theorem qjw
    (e : P ≃ₘ⟮𝓡 3, cXW⟯ (aZ × ℝ))
    (p : P) (v : Qb (𝓡 3) p) :
    f2l e p v =
      bBS (e p).1
        (mfderiv (𝓡 3) cXW e p v).1 +
          (mfderiv (𝓡 3) cXW e p v).2 • (e p).1.val := by
  have he := e.contMDiff.mdifferentiable (by simp)
  have hfst : MDifferentiable (𝓡 3) (𝓡 2) (fun z => (e z).1) :=
    mdifferentiable_fst.comp he
  have hcoe : MDifferentiable (𝓡 2) (𝓡 3) (Subtype.val : aZ → E3) :=
    (contMDiff_coe_sphere (n := 2) (m := ∞)).mdifferentiable (by simp)
  unfold f2l
  change mvfderiv (𝓡 3)
    ((Subtype.val : aZ → E3) ∘ (Prod.fst ∘ e)) p v +
    mvfderiv (𝓡 3) (Prod.snd ∘ e) p v • (e p).1.val = _
  unfold mvfderiv
  erw [mfderiv_comp p (hcoe _) (hfst p),
    mfderiv_comp p mdifferentiableAt_fst (he p),
    mfderiv_comp p mdifferentiableAt_snd (he p), mfderiv_fst, mfderiv_snd]
  rfl
omit [Qg (𝓡 3) ∞ P] in
private theorem zi1
    (e : P ≃ₘ⟮𝓡 3, cXW⟯ (aZ × ℝ)) (p : P) :
    Function.Bijective (f2l e p) := by
  let : FiniteDimensional ℝ (Qb (𝓡 3) p) := by
    unfold TangentSpace
    infer_instance
  have hi : Function.Injective (f2l e p) := by
    intro u v huv
    rw [qjw, qjw] at huv
    have h := zi0 (e p).1 huv
    exact (e.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) p).injective h
  have hdim : Module.finrank ℝ (Qb (𝓡 3) p) = Module.finrank ℝ E3 := rfl
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hi⟩
def zi2
    (e : P ≃ₘ⟮𝓡 3, cXW⟯ (aZ × ℝ)) :
    mmo (P := P) where
  form p := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det.compLinearMap
    (f2l e p).toLinearMap
  nonvanishing p := by
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let A := LinearEquiv.ofBijective (f2l e p).toLinearMap
      (zi1 e p)
    refine ⟨fun i => A.symm (b i), ?_⟩
    change b.det (fun i => A (A.symm (b i))) ≠ 0
    simpa only [A.apply_symm_apply, b.det_self] using (one_ne_zero : (1 : ℝ) ≠ 0)
  cuy X hX := by
    have hs : Ql (𝓡 3) (𝓡 3) ∞ (fun p => (e p).1.val) :=
      (contMDiff_coe_sphere (n := 2)).comp (contMDiff_fst.comp e.contMDiff)
    have ht : Ql (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun p => (e p).2) :=
      contMDiff_snd.comp e.contMDiff
    have hA (i : Fin 3) : Ql (𝓡 3) (𝓡 3) ∞
        (fun p => f2l e p (X i p)) :=
      (qjv _ hs (X i) (hX i)).add
        ((qjv _ ht (X i) (hX i)).smul hs)
    intro p
    simp only [AlternatingMap.compLinearMap_apply, Basis.det_apply]
    apply Poincare.Manifold.dwW
    intro i j
    have r8 : ContDiff ℝ ∞ (fun v : E3 => v i) := by fun_prop
    have h := r8.contMDiff.comp (hA j)
    simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
    convert! h.contMDiffAt using 1
def ziX
    {N : Type*} [Qc N]
    [Qe (Qa ℝ (Fin 2)) N] [Qg (𝓡 2) ∞ N]
    (s : N ≃ₘ⟮𝓡 2, 𝓡 2⟯ aZ) :
    letI := RiemannianMetric.aAN (n := 2) (M := N)
    letI := RiemannianMetric.aKB (n := 2) (M := N)
    mmo (P := N × ℝ) := by
  letI := RiemannianMetric.aAN (n := 2) (M := N)
  letI := RiemannianMetric.aKB (n := 2) (M := N)
  exact zi2
    ((RiemannianMetric.bN9 (n := 2) (M := N)).symm.trans
      (s.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)))
end PoincareMT.bY.Splitting
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bMS
variable {M P : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  [Qw M] [Jc M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [Qy M]
  [Qc P] [Qe (Qa ℝ (Fin 3)) P]
  [Qg (𝓡 3) ∞ P]
  {S : akq 3 M} (G : apL S)
  (d : bMS (P := P))
local instance : Qc d.surface := d.aFT
local instance : Qe (Qa ℝ (Fin 3)) (d.surface × ℝ) :=
  d.aUV
local instance : Qg (𝓡 3) ∞ (d.surface × ℝ) := d.aZ7
def zii
    (τ : d.surface × ℝ → d.surface × ℝ)
    (hτ : Ql (𝓡 3) (𝓡 3) ∞ τ)
    (hττ : Function.Involutive τ) (hfree : ∀ p, τ p ≠ p)
    (q : d.surface × ℝ → M) (hq : Ql (𝓡 3) (𝓡 3) ∞ q)
    (hsurj : Function.Surjective q)
    (aiS : ∀ p z, q p = q z ↔ z = p ∨ z = τ p)
    (d7 : ∀ t : ℝ, t < 0 → ∀ p : d.surface × ℝ,
      ∀ v w : Qb (𝓡 3) p,
        (d.bMR t).inner p v w = (G.flow.metric t).inner (q p)
          (mfderiv (𝓡 3) (𝓡 3) q p v) (mfderiv (𝓡 3) (𝓡 3) q p w)) :
    a3l G := by
  have hcomp : q ∘ τ = q := funext fun p =>
    ((aiS p (τ p)).mpr (Or.inr rfl)).symm
  refine {
    cover := P
    a4E := inferInstance
    a61 := inferInstance
    a62 := inferInstance
    product := d
    involution := τ
    fqg := hττ
    fSp := hfree
    cmR := hτ
    fSq := ?_
    aQD := M
    bAN := inferInstance
    bF1 := inferInstance
    bTy := inferInstance
    quotient_map := q
    do7 := hq
    eR3 := hsurj
    iB5 := aiS
    mmp := G.flow
    cgZ := G.flow.metric
    dDe := G.flow.connection
    zdp := fun _ _ => rfl
    zdq := fun _ _ => HEq.rfl
    eWA := d7
    f0z := ?_ }
  · intro t ht p v w
    rw [d7 t ht p, d7 t ht (τ p)]
    calc
      (G.flow.metric t).inner (q p)
          (mfderiv (𝓡 3) (𝓡 3) q p v) (mfderiv (𝓡 3) (𝓡 3) q p w) =
          (G.flow.metric t).inner ((q ∘ τ) p)
            (mfderiv (𝓡 3) (𝓡 3) (q ∘ τ) p v)
            (mfderiv (𝓡 3) (𝓡 3) (q ∘ τ) p w) := by rw [hcomp]
      _ = _ := by
        rw [mfderiv_comp p (hq.mdifferentiable (by simp) _)
          (hτ.mdifferentiable (by simp) _)]
        rfl
  · refine ⟨Diffeomorph.refl (𝓡 3) M ∞, ?_⟩
    intro t ht p v w
    change (G.flow.metric t).inner p v w =
      (G.flow.metric t).inner p (mfderiv (𝓡 3) (𝓡 3) id p v)
        (mfderiv (𝓡 3) (𝓡 3) id p w)
    rw [mfderiv_id]
    rfl
end PoincareMT.bMS
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Topology
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
namespace aJa
theorem bT9 (C : aJa n M a b) :
    Ql (𝓡 (n + 1)) (𝓡 n) ∞ (fun q : C.Point => q.1) := by
  let := C.chartedSpace
  exact contMDiff_fst.comp C.aI7
theorem iGf (C : aJa n M a b) :
    Ql (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : C.Point => (q.2 : ℝ)) := by
  let := C.chartedSpace
  exact (contMDiff_subtype_val.comp contMDiff_snd).comp C.aI7
theorem gLZ (C : aJa n M a b)
    (q : C.Point) (V : Qb ((𝓡 n).prod 𝓘(ℝ, ℝ)) q) :
    C.split q
        (mfderiv (M' := C.Point) ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
          (id : a97 M a b → C.Point) q V) =
      (V.1, V.2) := by
  let := C.chartedSpace
  apply Prod.ext
  · rw [C.bmo]
    have h := mfderiv_comp_apply (f := (id : a97 M a b → C.Point))
      (g := (Prod.fst : C.Point → M)) q
      (C.bT9.mdifferentiableAt (by simp))
      (C.bvg.mdifferentiableAt (by simp)) V
    simpa +instances only [Function.comp_def, id_eq, mfderiv_fst,
      ContinuousLinearMap.coe_fst'] using! h.symm
  · rw [C.gsB]
    have h := mfderiv_comp_apply (f := (id : a97 M a b → C.Point))
      (g := fun p : C.Point => (p.2 : ℝ)) q
      (C.iGf.mdifferentiableAt (by simp))
      (C.bvg.mdifferentiableAt (by simp)) V
    have ht := mfderiv_comp_apply
      (I := (𝓡 n).prod 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
      (f := (Prod.snd : a97 M a b → aQq a b))
      (g := (Subtype.val : aQq a b → ℝ)) q
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
      mdifferentiableAt_snd V
    rw [Poincare.l9.Realization.cIN, mfderiv_snd] at ht
    exact h.symm.trans ht
theorem b1a (C : aJa n M a b) :
    C.d5T C.ajt := by
  let := C.chartedSpace
  have hreal : Ql 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ)).tangent ∞
      (fun t : ℝ => (⟨t, 1⟩ : Qo 𝓘(ℝ, ℝ) ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hinc : Ql 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (Subtype.val : aQq a b → ℝ) := contMDiff_subtype_val
  have hinv (t : aQq a b) :
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : aQq a b → ℝ) t).IsInvertible := by
    rw [Poincare.l9.Realization.cIN]
    exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩
  have hunit : Ql 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ)).tangent ∞
      (fun t : aQq a b => (⟨t, (1 : ℝ)⟩ : Qo 𝓘(ℝ, ℝ) (aQq a b))) := by
    have h := hreal.mpullback_vectorField hinc hinv (by simp)
    apply h.congr
    intro t
    dsimp only [VectorField.mpullback]
    rw [Poincare.l9.Realization.cIN]
    congr 1
    change (1 : ℝ) = (ContinuousLinearMap.id ℝ ℝ).inverse 1
    simp
  have hzero : Ql ((𝓡 n).prod 𝓘(ℝ, ℝ))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun q : a97 M a b => (⟨q.1, 0⟩ : Qo (𝓡 n) M)) :=
    (contMDiff_zeroSection ℝ (Qb (𝓡 n) : M → Type _)).comp contMDiff_fst
  have hprod : Ql ((𝓡 n).prod 𝓘(ℝ, ℝ))
      ((𝓡 n).prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun q : a97 M a b =>
        (⟨q, (0, 1)⟩ : Qo ((𝓡 n).prod 𝓘(ℝ, ℝ))
          (a97 M a b))) :=
    contMDiff_equivTangentBundleProd_symm.comp (hzero.prodMk (hunit.comp contMDiff_snd))
  have h := ((C.bvg.contMDiff_tangentMap (m := ∞) (by simp)).comp
    hprod).comp C.aI7
  apply h.congr
  intro q
  dsimp only [Function.comp_apply, id_eq, tangentMap]
  rw [TotalSpace.mk_inj]
  apply (C.split q).injective
  erw [C.gLZ]
  exact (C.split q).apply_symm_apply (0, 1)
theorem p7w (C : aJa n M a b)
    (B : ℝ → (p : M) → Qb (𝓡 n) p) :
    C.d5T (C.a1y B) ↔
      Ql ((𝓡 n).prod 𝓘(ℝ, ℝ))
        ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
        (fun q : a97 M a b =>
          (⟨q.1, B q.2 q.1⟩ : Qo (𝓡 n) M)) := by
  let := C.chartedSpace
  constructor
  · intro hB
    have h := ((C.bT9.contMDiff_tangentMap (m := ∞) (by simp)).comp
      hB).comp C.bvg
    apply h.congr
    intro q
    dsimp only [Function.comp_apply, id_eq, tangentMap]
    rw [TotalSpace.mk_inj]
    symm
    change mfderiv (𝓡 (n + 1)) (𝓡 n) (Prod.fst : C.Point → M) q
      (C.horizontal q (B q.2 q.1)) = B q.2 q.1
    rw [← C.bmo]
    exact congrArg Prod.fst ((C.split q).apply_symm_apply (B q.2 q.1, 0))
  · intro hB
    have hzero : Ql ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ)).tangent ∞
        (fun q : a97 M a b =>
          (⟨q.2, 0⟩ : Qo 𝓘(ℝ, ℝ) (aQq a b))) :=
      (contMDiff_zeroSection ℝ (Qb 𝓘(ℝ, ℝ) : aQq a b → Type _)).comp
        contMDiff_snd
    have hprod : Ql ((𝓡 n).prod 𝓘(ℝ, ℝ))
        ((𝓡 n).prod 𝓘(ℝ, ℝ)).tangent ∞
        (fun q : a97 M a b =>
          (⟨q, (B q.2 q.1, 0)⟩ : Qo ((𝓡 n).prod 𝓘(ℝ, ℝ))
            (a97 M a b))) :=
      contMDiff_equivTangentBundleProd_symm.comp (hB.prodMk hzero)
    have h := ((C.bvg.contMDiff_tangentMap (m := ∞) (by simp)).comp
      hprod).comp C.aI7
    apply h.congr
    intro q
    dsimp only [Function.comp_apply, id_eq, tangentMap]
    rw [TotalSpace.mk_inj]
    apply (C.split q).injective
    erw [C.gLZ]
    exact (C.split q).apply_symm_apply (B q.2 q.1, 0)
theorem mfc (C : aJa n M a b)
    (q : C.Point) (V : Qb (𝓡 (n + 1)) q) :
    C.horizontal q (C.split q V).1 + (C.split q V).2 • C.ajt q = V := by
  apply (C.split q).injective
  simp [horizontal, ajt]
end aJa
namespace aRX
theorem iDU {F : bY n M (Set.Icc a b)}
    (G : aRX F) (q : G.charts.Point)
    (V W : Qb (𝓡 n) q.1) :
    G.metric.inner q (G.charts.horizontal q V) (G.charts.horizontal q W) =
      (F.metric q.2).inner q.1 V W := by
  simp [G.ahN, aJa.horizontal]
theorem dGd {F : bY n M (Set.Icc a b)}
    (G : aRX F) (q : G.charts.Point)
    (V : Qb (𝓡 (n + 1)) q) :
    G.metric.inner q V (G.charts.ajt q) = (G.charts.split q V).2 := by
  simp [G.ahN, aJa.ajt]
theorem gsC {F : bY n M (Set.Icc a b)}
    (G : aRX F) (q : G.charts.Point) :
    G.metric.inner q (G.charts.ajt q) (G.charts.ajt q) = 1 := by
  rw [G.dGd]
  simp [aJa.ajt]
end aRX
end PoincareMT.oY
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold Set Topology
open scoped Manifold ContDiff Bundle
noncomputable section
namespace PoincareMT.oY
variable {n : ℕ} {M : Type*} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  {a b : ℝ}
theorem zoW (F : bY n M (Set.Icc a b))
    (C : aJa n M a b) :
    ∃ g : RiemannianMetric (n + 1) C.Point,
      ∀ (q : C.Point) (V W : Qb (𝓡 (n + 1)) q),
        g.inner q V W =
          (F.metric q.2).inner q.1 (C.split q V).1 (C.split q W).1 +
            (C.split q V).2 * (C.split q W).2 := by
  let := C.chartedSpace
  let E := Qa ℝ (Fin (n + 1))
  let A : (q : C.Point) → Qb (𝓡 (n + 1)) q →L[ℝ]
      Qb (𝓡 n) q.1 := fun q =>
    (ContinuousLinearMap.fst ℝ _ ℝ).comp (C.split q).toContinuousLinearMap
  let T : (q : C.Point) → Qb (𝓡 (n + 1)) q →L[ℝ] ℝ := fun q =>
    (ContinuousLinearMap.snd ℝ _ ℝ).comp (C.split q).toContinuousLinearMap
  let Q : (q : C.Point) → Qb (𝓡 (n + 1)) q →L[ℝ]
      Qb (𝓡 (n + 1)) q →L[ℝ] ℝ := fun q =>
    ((A q).precomp ℝ).comp (((F.metric q.2).inner q.1).comp (A q)) +
      ((T q).precomp ℝ).comp ((ContinuousLinearMap.mul ℝ ℝ).comp (T q))
  have hQ (q : C.Point) (V W : Qb (𝓡 (n + 1)) q) :
      Q q V W = (F.metric q.2).inner q.1 (C.split q V).1 (C.split q W).1 +
        (C.split q V).2 * (C.split q W).2 := rfl
  have hpos (q : C.Point) (V : Qb (𝓡 (n + 1)) q) (hV : V ≠ 0) :
      0 < Q q V V := by
    rw [hQ]
    by_cases hs : (C.split q V).1 = 0
    · have ht : (C.split q V).2 ≠ 0 := by
        intro ht
        apply hV
        apply (C.split q).injective
        ext <;> simp [hs, ht]
      simpa only [hs, map_zero, zero_apply, zero_add] using
        mul_self_pos.mpr ht
    · exact add_pos_of_pos_of_nonneg ((F.metric q.2).pos q.1 _ hs)
        (mul_self_nonneg _)
  have oD : Ql (𝓡 (n + 1)) (𝓡 n) ∞
      (Prod.fst : C.Point → M) :=
    contMDiff_fst.comp C.aI7
  have lB : Ql (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : C.Point => (q.2 : ℝ)) :=
    (contMDiff_subtype_val.comp contMDiff_snd).comp C.aI7
  have hg : Ql (𝓡 (n + 1))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun q : C.Point => TotalSpace.mk'
        (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
        (E := fun p : M => Qb (𝓡 n) p →L[ℝ] Qb (𝓡 n) p →L[ℝ] ℝ)
        q.1 ((F.metric q.2).inner q.1)) := by
    rw [← contMDiffOn_univ]
    exact F.smooth.comp (lB.prodMk oD).contMDiffOn
      (fun q _ => ⟨Ioo_subset_Icc_self q.2.property, mem_univ _⟩)
  refine ⟨{
    inner := Q
    symm := fun q V W => by rw [hQ, hQ, (F.metric q.2).symm, mul_comm]
    pos := hpos
    isVonNBounded := fun q => g78 (F := E) (Q q) (hpos q)
    contMDiff := ?_
  }, hQ⟩
  intro p
  let e := trivializationAt E (Qb (𝓡 (n + 1)) : C.Point → Type _) p
  have hp : p ∈ e.baseSet := mem_baseSet_trivializationAt E _ p
  let S : E → (q : C.Point) → Qb (𝓡 (n + 1)) q :=
    fun v q => e.symmL ℝ q v
  have hS (v : E) : Qn (𝓡 (n + 1)) ((𝓡 (n + 1)).prod 𝓘(ℝ, E)) ∞
      (fun q : C.Point => TotalSpace.mk' E q (S v q)) p := by
    rw [e.contMDiffAt_section_iff hp]
    apply (contMDiffAt_const (c := v)).congr_of_eventuallyEq
    filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
    simpa only [S, Trivialization.symmL_apply _ hq] using
      congrArg Prod.snd (e.apply_mk_symm hq v)
  have hA (v : E) : Qn (𝓡 (n + 1))
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞
      (fun q : C.Point => TotalSpace.mk' (Qa ℝ (Fin n))
        q.1 (A q (S v q))) p := by
    have h := ((oD p).mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates
      (hS v) (oD p)
    apply h.congr_of_eventuallyEq
    filter_upwards [] with q
    congr 1
    exact C.bmo q (S v q)
  have hT (v : E) : Qn (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞
      (fun q : C.Point => T q (S v q)) p := by
    have h := ((lB p).mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates
      (hS v) (lB p)
    have hh := (contMDiff_snd_tangentBundle_modelSpace (n := ∞) ℝ 𝓘(ℝ, ℝ)
      _).comp p h
    apply hh.congr_of_eventuallyEq
    filter_upwards [] with q
    exact C.gsB q (S v q)
  rw [contMDiffAt_section]
  apply aaH.bkb
  intro v
  apply aaH.bkb
  intro w
  have hpair : Qn (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : C.Point => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q.1
        ((F.metric q.2).inner q.1 (A q (S v q)) (A q (S w q)))) p :=
    (hg p).clm_bundle_apply₂ (hA v) (hA w)
  have hsum := ((Bundle.contMDiffAt_totalSpace.mp hpair).2).add ((hT v).mul (hT w))
  apply hsum.congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hq hq (mem_univ q)]
  simp only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.linearMapAt_trivialization,
    LinearMap.id_apply, Q, add_apply, ContinuousLinearMap.comp_apply,
    Pi.add_apply, Pi.mul_apply, S]
  rw [Trivialization.symmL_apply e hq, Trivialization.symmL_apply e hq]
  rfl
theorem zoP [T2Space M] [SecondCountableTopology M]
    (F : bY n M (Set.Icc a b)) (C : aJa n M a b) :
    Nonempty (aRX F) := by
  obtain ⟨g, hg⟩ := zoW F C
  obtain ⟨D⟩ := c7v g
  exact ⟨{ charts := C, metric := g, connection := D, ahN := hg }⟩
end PoincareMT.oY
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
theorem xMO
    {n m : ℕ} {M N : Type*} [Qc M] [Qc N]
    [Qe (Qa ℝ (Fin n)) M]
    [Qe (Qa ℝ (Fin m)) N]
    [Qg (𝓡 n) ∞ M] [Qg (𝓡 m) ∞ N]
    (g : RiemannianMetric n M) (h : RiemannianMetric m N)
    {x : M} {y : N} (v : Qb (𝓡 n) x) (w : Qb (𝓡 m) y)
    {Q lambda : ℝ} (hQ : 0 < Q) (aaY : 0 < lambda)
    (nW : lambda ^ 2 * g.inner x v v ≤ Q * h.inner y w w)
    (apz : lambda ^ 2 * (Q * h.inner y w w) ≤ g.inner x v v) :
    g.cV x v ≤ (Real.sqrt Q / lambda) * h.cV y w ∧
      h.cV y w ≤ (1 / (lambda * Real.sqrt Q)) * g.cV x v := by
  have hg : 0 ≤ g.inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact (g.pos x v hv).le
  have hh : 0 ≤ h.inner y w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (h.pos y w hw).le
  constructor
  · change Real.sqrt (g.inner x v v) ≤
      (Real.sqrt Q / lambda) * Real.sqrt (h.inner y w w)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, div_pow, Real.sq_sqrt hQ.le, Real.sq_sqrt hh]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ (sq_pos_of_pos aaY)).mpr (by nlinarith [nW])
  · change Real.sqrt (h.inner y w w) ≤
      (1 / (lambda * Real.sqrt Q)) * Real.sqrt (g.inner x v v)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hQ.le, Real.sq_sqrt hg, one_pow,
      div_mul_eq_mul_div, one_mul]
    exact (le_div_iff₀ (mul_pos (sq_pos_of_pos aaY) hQ)).mpr (by
      nlinarith [apz])
variable {S : aew.{u}} {J : Set ℝ}
  (G : ab9 S J)
private local instance : Qc G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance : Qe (Qa ℝ (Fin 3)) G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance : Qg (𝓡 3) ∞ G.limit.carrier.carrier := G.limit.carrier.isManifold
theorem pNq
    {K : Set G.limit.rS.carrier} (hK : Qq K)
    (t : ℝ) (ht : t ∈ J) {lambda : ℝ}
    (aaY : 0 < lambda) (gIu : lambda < 1) :
    ∀ᶠ k : ℕ in atTop,
      K ⊆ G.exhaustion.space k ∧ t ∈ Icc (-G.exhaustion.time k) 0 ∧
      ∀ x ∈ K, ∀ v : Qb (𝓡 3) x,
        ∀ hs : t ∈ Icc (-G.exhaustion.time k) 0,
        (G.limit.flow.metric t).cV x v ≤
          (Real.sqrt (S.scale (G.subsequence k)) / lambda) *
            ((S.flow (G.subsequence k)).metric
              ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k))).cV
              ((G.embedding k).forward t hs x)
              (mfderiv (𝓡 3) (𝓡 3) ((G.embedding k).forward t hs) x v) ∧
        ((S.flow (G.subsequence k)).metric
            ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k))).cV
            ((G.embedding k).forward t hs x)
            (mfderiv (𝓡 3) (𝓡 3) ((G.embedding k).forward t hs) x v) ≤
          (1 / (lambda * Real.sqrt (S.scale (G.subsequence k)))) *
            (G.limit.flow.metric t).cV x v := by
  let delta := (1 - lambda ^ 2) / 2
  have hsq : lambda ^ 2 < 1 := by nlinarith
  have hd : 0 < delta := by dsimp [delta]; linarith
  have hd1 : delta < 1 := by dsimp [delta]; nlinarith [sq_nonneg lambda]
  have hl : lambda ^ 2 ≤ 1 - delta := by dsimp [delta]; linarith
  have hu : lambda ^ 2 * (1 + delta) ≤ 1 := by
    dsimp [delta]
    nlinarith [mul_nonneg (sub_nonneg.mpr hsq.le) (sub_nonneg.mpr hsq.le)]
  filter_upwards [l1V G hK t ht hd hd1]
    with k hk
  refine ⟨hk.1, hk.2.1, ?_⟩
  intro x hx v hs
  have hg : 0 ≤ (G.limit.flow.metric t).inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((G.limit.flow.metric t).pos x v hv).le
  have hb := hk.2.2 x hx v hs
  apply xMO (G.limit.flow.metric t)
    ((S.flow (G.subsequence k)).metric
      ((S.base (G.subsequence k)).1 + t / S.scale (G.subsequence k)))
    v _ (G.embedding k).iO aaY
  · exact (mul_le_mul_of_nonneg_right hl hg).trans hb.1
  · calc
      _ ≤ lambda ^ 2 * ((1 + delta) * (G.limit.flow.metric t).inner x v v) :=
        mul_le_mul_of_nonneg_left hb.2 (sq_nonneg lambda)
      _ = (lambda ^ 2 * (1 + delta)) * (G.limit.flow.metric t).inner x v v := by ring
      _ ≤ (G.limit.flow.metric t).inner x v v := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hu hg
end PoincareMT.je
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Poincare.Gluing Poincare.Analysis.Calculus
open scoped Topology NNReal Manifold ContDiff
namespace PoincareMT.je
open adN
variable {ι : Type*} {n : ℕ}
    (U : ι → Set (Qa ℝ (Fin n))) (hU : ∀ i, IsOpen (U i))
    [∀ i, Nonempty (Piece U i)]
    {M : ℕ → Type*} [∀ k, MetricSpace (M k)]
    [∀ k, Qe (Qa ℝ (Fin n)) (M k)]
    [∀ k, Qg (𝓡 n) ∞ (M k)]
    {e : ∀ k i, Piece U i → M k}
    {D : ∀ i j, C(Piece U i × Piece U j, ℝ)}
    (hD : ∀ i j x y, Tendsto (fun k => dist (e k i x) (e k j y)) atTop
      (𝓝 (D i j (x, y))))
    (L : ι → ℝ≥0) (he : ∀ k i, LipschitzWith (L i) (e k i))
    (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (jG : ∀ k i x y, c i * dist x y ≤ dist (e k i x) (e k i y))
    (hopen : ∀ k i, Topology.IsOpenEmbedding (e k i))
    (hconn : ∀ k (p : M k) r, IsPreconnected (ball p r))
    (hsmooth : letI : ∀ i, Qe (Qa ℝ (Fin n)) (Piece U i) :=
        fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
      ∀ k i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e k i))
include hD he hc jG hopen hconn hsmooth
theorem xr3
    (i j : ι)
    (hbound : ax4
      (Subtype.val '' overlap (fun i j => D i j) i j)
      (fun k => azr U hU
        (fun x => Function.invFun (e k j) (e k i x))))
    (a6s apT : ℕ → Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (A B : Qa ℝ (Fin n) →
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ)
    (hA : ∀ x ∈ U i, ∀ v w,
      Tendsto (fun k => a6s k x v w) atTop (𝓝 (A x v w)))
    (hB : TendstoLocallyUniformlyOn apT B atTop (U j))
    (bka : Qk B (U j))
    (hsource : ∀ x ∈ Subtype.val '' overlap (fun i j => D i j) i j,
      ∀ᶠ k in atTop, ∀ v w,
        let f := azr U hU
          (fun y => Function.invFun (e k j) (e k i y))
        apT k (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) = a6s k x v w) :
    let f := azr U hU (transition (fun i j => D i j) i j)
    ∀ x ∈ Subtype.val '' overlap (fun i j => D i j) i j, ∀ v w,
      B (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) = A x v w := by
  let : ∀ i, Qe (Qa ℝ (Fin n)) (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ∀ i, Qg (𝓡 n) ∞ (Piece U i) :=
    fun i => (hU i).isOpenEmbedding_subtypeVal.isManifold_singleton
  let : ∀ i, Qz (Piece U i) := fun i => (hU i).locallyCompactSpace
  apply aF4.jjp (hU j)
    (a6s := a6s) (apT := apT)
    (fseq := fun k => azr U hU
      (fun x => Function.invFun (e k j) (e k i x)))
    ?_ hB bka ?_ ?_ ?_ hsource
  · rintro _ ⟨x, _, rfl⟩ v w
    exact hA x x.property v w
  · rintro _ ⟨x, _, rfl⟩
    rw [dBD]
    exact (transition (fun i j => D i j) i j x).property
  · intro x hx
    exact gHy U hU hD L he c hc jG hopen hconn i j hx
  · intro x hx v
    have nQ := pGk U hU hD L he c hc jG
      hopen hconn hsmooth i j hbound 1 hx
    have hev := ContinuousMultilinearMap.uniformContinuous_eval_const
      (𝕜 := ℝ) (F := Qa ℝ (Fin n)) (fun _ : Fin 1 => v)
    simpa only [Function.comp_def, iteratedFDeriv_one_apply] using
      (hev.continuous.tendsto _).comp nQ
end PoincareMT.je
end
section
noncomputable section
open CategoryTheory Set Metric
open scoped Topology unitInterval ContinuousMap
universe u v w
namespace PoincareMT.au6.Topology
open Poincare.Topology Poincare.Topology
theorem yuW (n : Nat)
    (s : sphere (0 : Qa Real (Fin (n + 2))) 1) :
    ∃ q : C((Fin (n + 1) → unitInterval),
        sphere (0 : Qa Real (Fin (n + 2))) 1),
      _root_.Topology.IsQuotientMap q ∧
      (∀ a b, q a = q b ↔ a = b ∨
        (a ∈ Cube.boundary (Fin (n + 1)) ∧ b ∈ Cube.boundary (Fin (n + 1)))) ∧
      q (fun _ => 0) = s := by
  obtain ⟨q, hq, aiS⟩ := eyu n
  let b := q (fun _ => 0)
  let R := Submodule.reflection (Real ∙ (b.val - s.val))ᗮ
  let e : sphere (0 : Qa Real (Fin (n + 2))) 1 ≃ₜ
      sphere (0 : Qa Real (Fin (n + 2))) 1 :=
    R.toHomeomorph.subtype (fun z => by
      simp only [mem_sphere_zero_iff_norm]
      change ‖z‖ = 1 ↔ ‖R z‖ = 1
      rw [R.norm_map])
  have heb : e b = s := by
    apply Subtype.ext
    exact Submodule.reflection_sub
      ((mem_sphere_zero_iff_norm.mp b.property).trans
        (mem_sphere_zero_iff_norm.mp s.property).symm)
  let q' : C((Fin (n + 1) → unitInterval),
      sphere (0 : Qa Real (Fin (n + 2))) 1) :=
    ⟨fun z => e (q z), e.continuous.comp q.continuous⟩
  have hq' : _root_.Topology.IsQuotientMap q' :=
    .of_surjective_continuous
      (show Function.Surjective q' from e.surjective.comp hq.surjective) q'.continuous
  refine ⟨q', hq', ?_, heb⟩
  intro a b
  exact (e.injective.eq_iff).trans (aiS a b)
theorem yuX
    {S : Type u} [Qc S] [T2Space S]
    (eS : S ≃ₜ sphere (0 : Qa Real (Fin 4)) 1)
    (f : C(S, S))
    (hbij : Function.Bijective
      (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
        (ModuleCat.of Int (ULift.{u} Int)) 3)) :
    ∃ e : S ≃ₕ S, e.toFun = f := by
  haveI : SimplyConnectedSpace (sphere (0 : Qa Real (Fin 4)) 1) :=
    c2N (by simp)
  haveI : PathConnectedSpace S :=
    eS.symm.surjective.pathConnectedSpace eS.symm.continuous
  have nW (x : S) (k : Nat) (hk : 1 ≤ k) (hk' : k ≤ 2) :
      Subsingleton (HomotopyGroup.Pi k S x) := by
    have hcases : k = 1 ∨ k = 2 := by omega
    rcases hcases with rfl | rfl
    · haveI : Subsingleton (HomotopyGroup.Pi 1
          (sphere (0 : Qa Real (Fin 4)) 1) (eS x)) :=
        fZx (N := Fin 1) (by simp) (eS x)
      exact (eyv 0 eS x).injective.subsingleton
    · haveI : Subsingleton (HomotopyGroup.Pi 2
          (sphere (0 : Qa Real (Fin 4)) 1) (eS x)) :=
        fZx (N := Fin 2) (by simp) (eS x)
      exact (eyv 1 eS x).injective.subsingleton
  obtain ⟨q, hq, aiS⟩ := eyu 2
  let qX := (eS.symm : C(_, S)).comp q
  have hqX : _root_.Topology.IsQuotientMap qX :=
    .of_surjective_continuous (eS.symm.surjective.comp hq.surjective) qX.continuous
  have mbt (a b : Fin 3 → unitInterval) : qX a = qX b ↔ a = b ∨
      (a ∈ Cube.boundary (Fin 3) ∧ b ∈ Cube.boundary (Fin 3)) :=
    (eS.symm.injective.eq_iff).trans (aiS a b)
  obtain ⟨r, hr, yuY, jZn⟩ :=
    yuW 2 (eS (f (qX (fun _ => 0))))
  let qY := (eS.symm : C(_, S)).comp r
  have hqY : _root_.Topology.IsQuotientMap qY :=
    .of_surjective_continuous (eS.symm.surjective.comp hr.surjective) qY.continuous
  have iBZ (a b : Fin 3 → unitInterval) : qY a = qY b ↔ a = b ∨
      (a ∈ Cube.boundary (Fin 3) ∧ b ∈ Cube.boundary (Fin 3)) :=
    (eS.symm.injective.eq_iff).trans (yuY a b)
  have hbase : f (qX (fun _ => 0)) = qY (fun _ => 0) := by
    change _ = eS.symm (r (fun _ => 0))
    rw [jZn, eS.symm_apply_apply]
  apply yuZ 2 qX hqX mbt qY hqY iBZ f hbase
  exact yu0
    (TopCat.of S) (TopCat.of S) 1 (TopCat.ofHom f) (qX (fun _ => 0))
    (nW _) (nW _) hbij
theorem yu1
    {X Y S : Type u} [Qc X] [Qc Y] [Qc S]
    (eX : X ≃ₕ S) (eY : Y ≃ₕ S) (f : C(X, Y))
    (hbij : Function.Bijective
      (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f))
        (ModuleCat.of Int (ULift.{u} Int)) 3)) :
    Function.Bijective
      (SSet.homologyMap
        (TopCat.toSSet.map (TopCat.ofHom (eY.toFun.comp (f.comp eX.invFun))))
        (ModuleCat.of Int (ULift.{u} Int)) 3) := by
  let R := ModuleCat.of Int (ULift.{u} Int)
  haveI : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) R 3) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  haveI : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom eX.invFun)) R 3) :=
    mbu
      (X := TopCat.of S) (Y := TopCat.of X) R 3 eX.symm
  haveI : IsIso (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom eY.toFun)) R 3) :=
    mbu
      (X := TopCat.of Y) (Y := TopCat.of S) R 3 eY
  haveI : IsIso (SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom (eY.toFun.comp (f.comp eX.invFun)))) R 3) := by
    change IsIso (SSet.homologyMap
      (TopCat.toSSet.map (TopCat.ofHom eX.invFun ≫ TopCat.ofHom f ≫
        TopCat.ofHom eY.toFun)) R 3)
    rw [Functor.map_comp, Functor.map_comp, SSet.homologyMap_comp,
      SSet.homologyMap_comp]
    infer_instance
  exact ConcreteCategory.bijective_of_isIso _
theorem yu2
    {X : Type u} [Qc X] {Y : Type v} [Qc Y]
    {S : Type w} [Qc S]
    (eX : X ≃ₕ S) (eY : Y ≃ₕ S) (f : C(X, Y))
    (he : ∃ e : S ≃ₕ S, e.toFun = eY.toFun.comp (f.comp eX.invFun)) :
    ∃ e : X ≃ₕ Y, e.toFun = f := by
  obtain ⟨e, he⟩ := he
  let E := eX.trans (e.trans eY.symm)
  have hEf : E.toFun.Homotopic f := by
    change (eY.invFun.comp (e.toFun.comp eX.toFun)).Homotopic f
    rw [he]
    change ((eY.invFun.comp eY.toFun).comp
      (f.comp (eX.invFun.comp eX.toFun))).Homotopic f
    exact (eY.left_inv.comp (ContinuousMap.Homotopic.refl _)).trans
      ((ContinuousMap.Homotopic.refl f).comp eX.left_inv)
  exact ⟨yu3 E f hEf.symm, rfl⟩
end PoincareMT.au6.Topology
end
end
section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aRs
variable {F : uO.{u}} {T : ℝ}
  {E : awo F T} (K : aRs E)
theorem yd6 {A : Set K.component}
    (hclosed : IsClosed A) (hnot : ¬ Qq A) :
    ∃ e : av6 K, ∀ n, (A ∩ e.tail n).Nonempty := by
  let : LocallyConnectedSpace (E.extended.slice T).carrier :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) _
  let : Qz (E.extended.slice T).carrier :=
    ChartedSpace.locallyCompactSpace (Qa ℝ (Fin 3)) _
  have hKo : IsOpen K.component := K.arX.symm ▸ isOpen_connectedComponent
  have hKc : IsClosed K.component := K.arX.symm ▸ isClosed_connectedComponent
  let : LocallyConnectedSpace K.component := hKo.locallyConnectedSpace
  let : Qz K.component := hKc.locallyCompactSpace
  let : PreconnectedSpace K.component := isPreconnected_iff_preconnectedSpace.mp
    (K.arX.symm ▸ isPreconnected_connectedComponent)
  let C : CompactExhaustion K.component := CompactExhaustion.choice K.component
  have hA : ∀ L : Set K.component, Qq L → ¬ A ⊆ L := by
    intro L hL hsub
    exact hnot (hL.of_isClosed_subset hclosed hsub)
  obtain ⟨p, hp, ake, htrace⟩ :=
    Poincare.Topology.yd7 C hA
  let e : av6 K := {
    exhaustion := C
    tail := fun n => connectedComponentIn (C n)ᶜ (p n)
    gIO := fun n => ⟨p n, hp n, rfl⟩
    nested := ake
    chb := fun n L hL hsub => htrace n L hL (inter_subset_right.trans hsub) }
  refine ⟨e, fun n => nonempty_iff_ne_empty.mpr ?_⟩
  intro heq
  exact htrace n ∅ isCompact_empty (heq ▸ subset_rfl)
theorem yd8 {V : Set (E.extended.slice T).carrier}
    (hV : IsOpen V)
    (hcover : ∀ e : av6 K, ∃ n, Subtype.val '' e.tail n ⊆ V) :
    Qq (K.component \ V) := by
  let A : Set K.component := Subtype.val ⁻¹' Vᶜ
  have hA : IsClosed A := hV.isClosed_compl.preimage continuous_subtype_val
  have hAc : Qq A := by
    by_contra hnot
    obtain ⟨e, he⟩ := K.yd6 hA hnot
    obtain ⟨n, hn⟩ := hcover e
    obtain ⟨x, hxA, hx⟩ := he n
    exact hxA (hn ⟨x, hx, rfl⟩)
  have himage : Subtype.val '' A = K.component \ V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hxK, hxV⟩
      exact ⟨⟨x, hxK⟩, hxV, rfl⟩
  rw [← himage]
  exact hAc.image continuous_subtype_val
end PoincareMT.aRs
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle BigOperators
universe u
namespace PoincareMT.amn
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M] [Qg (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} {epsilon : ℝ} (N : amn g epsilon)
def aUL : r6 3 N.model.carrier 2 :=
  fun x v => N.scale * bax g N.forward x v -
    N.afY.inner x (v 0) (v 1)
theorem yeK (j : ℕ) (hj : j ≤ ⌊epsilon⁻¹⌋₊)
    (x : N.model.carrier) :
    N.afY.acp
      (N.aCP.aaC N.aUL j) x < epsilon := by
  obtain ⟨bound, hbound, nQ⟩ := N.aj0
  have hterm := Finset.single_le_sum (s := Finset.range (⌊epsilon⁻¹⌋₊ + 1)) (a := j)
    (f := fun k => (N.afY.acp
      (N.aCP.aaC N.aUL k) x) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have aek : (N.afY.acp
      (N.aCP.aaC N.aUL j) x) ^ 2 <
        epsilon ^ 2 := hterm.trans_lt ((nQ x).trans_lt hbound)
  nlinarith [N.epsilon_pos]
include N in
theorem yeL (hepsilon : epsilon ≤ 1 / 200) :
    2 ≤ ⌊epsilon⁻¹⌋₊ := by
  apply Nat.le_floor
  have hi := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 1 / 200) N.epsilon_pos).mpr hepsilon
  norm_num at hi ⊢
  linarith
end PoincareMT.amn
end
end
section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Manifold ContDiff Bundle Topology NNReal ENNReal
universe u
namespace PoincareMT.M10
export PoincareMT.abG (foV)
end PoincareMT.M10
namespace PoincareMT.M10
export PoincareMT.abG (f0e)
end PoincareMT.M10
namespace PoincareMT.Proofs.wI
variable {n : ℕ} {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin n)) M] [Qg (𝓡 n) ∞ M]
  [T3Space M] [SecondCountableTopology M] [Qw M] [Jc M]
theorem ynj
    (g : RiemannianMetric n M) {f : M → ℝ} (A : Set M)
    (hf : ∀ q ∈ A,
      ∃ S : Set (Qa ℝ (Fin n)), IsOpen S ∧ extChartAt (𝓡 n) q q ∈ S ∧
        S ⊆ (extChartAt (𝓡 n) q).target ∧
        ∃ K : ℝ≥0, Je K (f ∘ (extChartAt (𝓡 n) q).symm) S) :
    m7 g
      {q | q ∈ A ∧ ¬ Qj (𝓡 n) (𝓘(ℝ, ℝ)) f q} = 0 := by
  apply measure_null_of_locally_null
  intro q hq
  obtain ⟨S, hSopen, hqS, _, K, zO⟩ := hf q hq.1
  obtain ⟨r, hr, _, C, lC⟩ := M10.foV g q
  let e := extChartAt (𝓡 n) q
  let U := S ∩ Metric.ball (e q) r
  have hUopen : IsOpen U := hSopen.inter Metric.isOpen_ball
  have hqU : e q ∈ U := ⟨hqS, Metric.mem_ball_self hr⟩
  let B := {y | y ∈ U ∧ ¬ Qp ℝ (f ∘ e.symm) y}
  have l9Z : volume B = 0 := by
    have adX : ∀ᵐ y ∂volume, y ∈ U → Qp ℝ (f ∘ e.symm) y := by
      filter_upwards [LipschitzOnWith.ae_differentiableWithinAt_of_mem (μ := volume)
        (zO.mono (show U ⊆ S from inter_subset_left))] with y hy hyU
      exact (hy hyU).differentiableAt (hUopen.mem_nhds hyU)
    simpa only [Classical.not_imp] using ae_iff.mp adX
  have himage : m7 g (e.symm '' B) = 0 :=
    M10.f0e g
      (fun _ hy => hy.1.2) l9Z lC
  let V := e.source ∩ e ⁻¹' U
  have hV : V ∈ 𝓝 q := inter_mem (extChartAt_source_mem_nhds (I := 𝓡 n) q)
    ((continuousAt_extChartAt (I := 𝓡 n) q).preimage_mem_nhds (hUopen.mem_nhds hqU))
  refine ⟨V ∩ {x | x ∈ A ∧ ¬ Qj (𝓡 n) (𝓘(ℝ, ℝ)) f x},
    inter_mem (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin, ?_⟩
  apply measure_mono_null _ himage
  intro x hx
  refine ⟨e x, ⟨hx.1.2, ?_⟩, e.left_inv hx.1.1⟩
  intro hdiff
  apply hx.2.2
  apply (mdifferentiableAt_iff_source_of_mem_source (I := 𝓡 n)
    (I' := 𝓘(ℝ, ℝ)) (f := f) (x := q)
    (by simpa only [← extChartAt_source (𝓡 n)] using hx.1.1)).mpr
  simpa only [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ]
    using hdiff.mdifferentiableAt
theorem yni
    (g : RiemannianMetric n M) {f : Qa ℝ (Fin n) → M}
    (D : Set (Qa ℝ (Fin n)))
    (hf : ∀ x ∈ D, Qj (𝓡 n) (𝓡 n) f x) :
    m7 g
      (f '' {x | x ∈ D ∧ ¬ Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x)}) = 0 := by
  apply measure_null_of_locally_null
  intro q _
  obtain ⟨r, hr, _, C, lC⟩ := M10.foV g q
  let e := extChartAt (𝓡 n) q
  let U := Metric.ball (e q) r
  let V := e.source ∩ e ⁻¹' U
  have hV : V ∈ 𝓝 q := inter_mem (extChartAt_source_mem_nhds (I := 𝓡 n) q)
    ((continuousAt_extChartAt (I := 𝓡 n) q).preimage_mem_nhds
      (Metric.ball_mem_nhds _ hr))
  let A := {x | (x ∈ D ∧ ¬ Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x)) ∧ f x ∈ V}
  have jU : ∀ x ∈ A, Qp ℝ (e ∘ f) x := by
    intro x hx
    have he : Qj (𝓡 n) (𝓡 n) e (f x) :=
      mdifferentiableAt_extChartAt (by
        simpa only [← extChartAt_source (𝓡 n)] using hx.2.1)
    exact (he.comp x (hf x hx.1.1)).differentiableAt
  have hdet : ∀ x ∈ A, (fderiv ℝ (e ∘ f) x).det = 0 := by
    intro x hx
    let : FiniteDimensional ℝ (Qb (𝓡 n) x) :=
      inferInstanceAs (FiniteDimensional ℝ (Qa ℝ (Fin n)))
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    intro hker
    have hinj : Function.Injective (fderiv ℝ (e ∘ f) x) := LinearMap.ker_eq_bot.mp hker
    have he : Qj (𝓡 n) (𝓡 n) e (f x) :=
      mdifferentiableAt_extChartAt (by
        simpa only [← extChartAt_source (𝓡 n)] using hx.2.1)
    have hchain := mfderiv_comp x he (hf x hx.1.1)
    rw [mfderiv_eq_fderiv] at hchain
    have hdf : Function.Injective (mfderiv (𝓡 n) (𝓡 n) f x) := by
      intro v w hvw
      apply hinj
      rw [hchain]
      exact congrArg (mfderiv (𝓡 n) (𝓡 n) e (f x)) hvw
    exact hx.1.2 ⟨hdf, LinearMap.injective_iff_surjective.mp hdf⟩
  have aag : volume ((e ∘ f) '' A) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun x hx => (jU x hx).hasFDerivAt.hasFDerivWithinAt) hdet
  have himage : m7 g (e.symm '' ((e ∘ f) '' A)) = 0 :=
    M10.f0e g
      (by rintro _ ⟨x, hx, rfl⟩; exact hx.2.2) aag lC
  refine ⟨V ∩ f '' {x | x ∈ D ∧ ¬ Function.Bijective (mfderiv (𝓡 n) (𝓡 n) f x)},
    inter_mem (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin, ?_⟩
  apply measure_mono_null _ himage
  rintro y ⟨hyV, x, hx, rfl⟩
  exact ⟨e (f x), ⟨x, ⟨hx, hyV⟩, rfl⟩, e.left_inv hyV.1⟩
end PoincareMT.Proofs.wI
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
namespace PoincareMT
namespace bm4
variable {atlas : a4w} {g₀ : k5}
  {F : anL g₀} {t epsilon C C' : ℝ} {x : cZ}
theorem mar (N : bm4 atlas F t epsilon C x) :
    0 < aem (F.metric t) (F.connection t) N.carrier := by
  have aj8 : x ∈ N.vQ := interior_subset N.eu0
  rw [N.dD9] at aj8
  have hbounded : BddAbove (Set.range (fun z : {y // y ∈ N.carrier} =>
      (F.connection t).aF z.1)) := by
    refine ⟨C * (F.connection t).aF x, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact (N.aKj x aj8.1 z.1 z.2).le
  exact (N.ahx x aj8.1).trans_le
    (le_csSup hbounded ⟨⟨x, aj8.1⟩, rfl⟩)
def bkZ (N : bm4 atlas F t epsilon C x)
    (hCC' : C ≤ C') : bm4 atlas F t epsilon C' x := by
  have hC' : 0 < C' := N.an2.trans_le hCC'
  have hinv : C'⁻¹ ≤ C⁻¹ := (inv_le_inv₀ hC' N.an2).2 hCC'
  have hsup := N.mar
  refine { N with
    an2 := hC'
    aKj := ?_
    esQ := ?_
    aUB := ?_
    iqe := ?_
    aND := ?_
    jNC := ?_ }
  · intro y hy z hz
    exact (N.aKj y hy z hz).trans_le
      (mul_le_mul_of_nonneg_right hCC' (N.ahx y hy).le)
  · intro y hy z hz
    exact (N.esQ y hy z hz).trans_le
      (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hCC' (Real.rpow_nonneg hsup.le _)))
  · exact N.aUB.trans_le
      (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hCC' (Real.rpow_nonneg hsup.le _)))
  · intro y hy
    obtain ⟨r, hr, hscalar, hsubset, hcompact, z9⟩ := N.iqe y hy
    refine ⟨r, hr, hscalar, hsubset, hcompact, ?_⟩
    exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hinv (pow_nonneg hr.le 3))).trans_lt z9
  · intro y hy
    exact (N.aND y hy).trans_le
      (mul_le_mul_of_nonneg_right hCC' (Real.rpow_nonneg (N.ahx y hy).le _))
  · intro y hy
    exact (N.jNC y hy).trans_le
      (mul_le_mul_of_nonneg_right hCC' (sq_nonneg _))
end bm4
theorem c2u.bkZ
    {atlas : a4w} {g₀ : k5}
    {F : anL g₀} {t epsilon C C' : ℝ} {x : cZ}
    (h : c2u atlas F t x epsilon C) (hCC' : C ≤ C') :
    c2u atlas F t x epsilon C' := by
  cases h with
  | cap N => exact .cap (N.bkZ hCC')
  | jND N hdisjoint => exact .jND N hdisjoint
  | jNE N => exact .jNE N
namespace M45
theorem ypR {g₀ : k5}
    {E : agj g₀}
    (U : cuK g₀ E)
    (gamma aOp : ℝ) (kN : 0 < gamma) (kF : gamma < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ 1 ≤ C ∧ aOp ≤ C ∧
      ∀ t ∈ Set.Ico 0 E.flow.base.lifetime, ∀ x : cZ,
        c2u E.atlas E.flow t x gamma C := by
  obtain ⟨C, hC, ae8⟩ := U.canonical gamma kN kF
  refine ⟨max C (max 1 aOp), hC.trans_le (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _), ?_⟩
  intro t ht x
  exact (ae8 t ht x).bkZ (le_max_left _ _)
end M45
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
structure eOx : Prop where
  lK4 : ∀ g₀ : k5,
    Nonempty (pn7.{u} g₀)
end PoincareMT
end
section
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT
variable {M : Type u} [Qc M]
  [Qe (Qa ℝ (Fin 3)) M]
  [Qg (𝓡 3) ∞ M] [Qw M] [Jc M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
abbrev bjx
    {F : uO.{u}} {T : ℝ}
    (H : zX F T M) := arM H
end PoincareMT
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (isSmoothCovariantTensor_ricciEvaluation)
end PoincareMT.M04
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (cz7)
end PoincareMT.Proofs.M03
end
section
set_option autoImplicit true
namespace PoincareMT.Proofs.M03
export PoincareMT.bY.Local (cR3)
end PoincareMT.Proofs.M03
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (ljz)
end PoincareMT.M04
end
section
set_option autoImplicit true
namespace PoincareMT.M04
export PoincareMT.aaH (ica)
end PoincareMT.M04
end
