/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Field
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.SeparatedMap
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Topology.Algebra.ContinuousAffineEquiv
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Connected.LocallyConnected
import PoincareCore.Part099
import PoincareCore.Part100
import PoincareCore.Part101
local notation:max "Qa" => NormedAddCommGroup
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => NormedSpace
local notation:max "Qd" => TopologicalSpace
local notation:max "Qe" => EuclideanSpace
local notation:max "Qf" => LocallyCompactSpace
local notation:max "Qg" => ContMDiffOn
local notation:max "Qh" => MeasurableSpace
local notation:max "Qi" => ContinuousOn
local notation:max "Qj" => IsCompact
local notation:max "Qk" => BorelSpace
local notation:max "Ql" => HasCompactSupport
local notation:max "Qm" => ContMDiff
local notation:max "Qn" => PreconnectedSpace
local notation:max "Qo" => ChartedSpace
local notation:max "Qp" => HasDerivAt
local notation:max "Qq" => IsManifold
local notation:max "Qr" => Continuous
local notation:max "Qs" => IsLocalHomeomorphOn
local notation:max "Qt" => DecidableEq
local notation:max "Qu" => TangentSpace
local notation:max "Qv" => ContDiff
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.nD
open M04
variable {n : ℕ} {M : Type*} [Qd M]
  [Qo (Qe ℝ (Fin n)) M] [Qq (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem wRh
    (D : aO g) {h : M → ℝ} (hh : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ h)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hmin : ∀ y ∈ U, ∀ a b : Qu (𝓡 n) y,
      h y * aj1 g y a b ≤ D.jW y a b a b)
    (u v : Qu (𝓡 n) x)
    (aag : D.jW x u v u v = h x * aj1 g x u v) :
    D.laplacian h x * aj1 g x u v ≤
      D.agS D.wX x ![u, v, u, v] := by
  let G := b5P g
  have hG : vX G := eso g
  have hR : vX D.wX :=
    isSmoothCovariantTensor_riemannEvaluation D
  let S : r6 n M 4 := fun y w => D.wX y w - h y * G y w
  have hS : vX S := hR.wRj (hG.pty hh)
  have hpair (a b c d : Qu (𝓡 n) x) :
      S x ![a, b, c, d] = S x ![c, d, a, b] := by
    change D.jW x a b c d - h x *
        (g.inner x a c * g.inner x b d - g.inner x a d * g.inner x b c) =
      D.jW x c d a b - h x *
        (g.inner x c a * g.inner x d b - g.inner x c b * g.inner x d a)
    rw [cf3 D x a b c d,
      g.symm x c a, g.symm x d b, g.symm x c b, g.symm x d a]
    ring
  have acN (y : M) (a b : Qu (𝓡 n) y) :
      G y ![a, b, a, b] = aj1 g y a b := by
    change g.inner y a a * g.inner y b b - g.inner y a b * g.inner y b a = _
    rw [g.symm y b a]
    simp only [aj1, pow_two]
  have hdiag (y : M) (a b : Qu (𝓡 n) y) :
      S y ![a, b, a, b] = D.jW y a b a b - h y * aj1 g y a b := by
    change D.jW y a b a b - h y * G y ![a, b, a, b] = _
    rw [acN]
  have hpos := ica D hS hU hx hpair
    (fun y hy a b => by rw [hdiag]; exact sub_nonneg.mpr (hmin y hy a b)) u v
    (by rw [hdiag]; exact sub_eq_zero.mpr aag)
  have hdiff : D.agS S x ![u, v, u, v] =
      D.agS D.wX x ![u, v, u, v] -
        D.laplacian h x * aj1 g x u v := by
    rw [show S = (fun y w => D.wX y w - h y * G y w) from rfl,
      D.wRk hR (hG.pty hh),
      D.wRf hG
        (ffX D) hh, acN]
  rw [hdiff] at hpos
  exact sub_nonneg.mp hpos
end PoincareMT.nD
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.nD
set_option backward.isDefEq.respectTransparency false in
theorem w2v (g₀ : k5) (r : ℝ) :
    let α := (Real.sqrt (bTY g₀ r))⁻¹
    aO.afl g₀.metric (EuclideanSpace.single (0 : Fin 3) r)
      (α • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (α • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  let x : cZ := EuclideanSpace.single 0 r
  let b := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
  let B : cZ →L[ℝ] cZ →L[ℝ] ℝ := g₀.metric.inner x
  let c := bTY g₀ r
  let α := (Real.sqrt c)⁻¹
  have hc : 0 < c := (dc9 g₀ r).2
  have h11 : B (b 1) (b 1) = c := rfl
  have h12 : B (b 1) (b 2) = 0 := (lQ6 g₀ r).2.2.1
  have h22 : B (b 2) (b 2) = c := (lQ6 g₀ r).2.2.2
  have hs : α * (α * c) = 1 := by
    dsimp [α]
    field_simp [(Real.sqrt_pos.mpr hc).ne']
    exact (Real.sq_sqrt hc.le).symm
  change B (α • b 1) (α • b 1) = 1 ∧
    B (α • b 2) (α • b 2) = 1 ∧ B (α • b 1) (α • b 2) = 0
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_smul, smul_apply, smul_eq_mul, h11] using hs
  · simpa only [map_smul, smul_apply, smul_eq_mul, h22] using hs
  · simp only [map_smul, smul_apply, smul_eq_mul, h12, mul_zero]
set_option backward.isDefEq.respectTransparency false in
theorem w2w (g₀ : k5) {R r : ℝ}
    (htip : ∀ x ∈ g₀.metric.ball 0 R, ∀ u v,
      aO.afl g₀.metric x u v →
        g₀.connection.oH x u v = (1 / 4 : ℝ))
    (hr : EuclideanSpace.single (0 : Fin 3) r ∈ g₀.metric.ball 0 R) :
    0 < g₀.connection.jW (EuclideanSpace.single (0 : Fin 3) r)
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  let x : cZ := EuclideanSpace.single 0 r
  let u : cZ := EuclideanSpace.single 1 1
  let v : cZ := EuclideanSpace.single 2 1
  let α := (Real.sqrt (bTY g₀ r))⁻¹
  have hα : 0 < α := inv_pos.mpr (Real.sqrt_pos.mpr (dc9 g₀ r).2)
  have ho : aO.afl g₀.metric x (α • u) (α • v) :=
    w2v g₀ r
  have h := htip x hr (α • u) (α • v) ho
  unfold aO.oH at h
  rw [ho.1, ho.2.1, ho.2.2] at h
  norm_num at h
  have hp : 0 < g₀.connection.jW x (α • u) (α • v) (α • u) (α • v) := by
    rw [h]
    norm_num
  rw [g₀.connection.bnX,
    g₀.connection.bxr,
    g₀.connection.bN8,
    g₀.connection.bst] at hp
  simpa only [mul_pos_iff_of_pos_left hα] using hp
theorem w1T (g₀ : k5) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 ≤ r → r < δ →
      0 < g₀.connection.jW (EuclideanSpace.single (0 : Fin 3) r)
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  obtain ⟨R, hR, htip⟩ := g₀.gEB
  have hz : cJM g₀ 0 = 0 := by simp [cJM]
  have he : {r : ℝ | cJM g₀ r < R} ∈ 𝓝 0 :=
    (lQ0 g₀ 0).continuousAt
      (Iio_mem_nhds (by rw [hz]; exact hR))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨δ, hδ, fun r hr hrδ => w2w g₀ htip ?_⟩
  have hlen : cJM g₀ r < R := hsub (by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr] using hrδ)
  exact (pxw g₀ hr).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hlen)
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.nD
variable {g : RiemannianMetric 3 cZ} (e : ahQ g)
theorem jQo {x : cZ}
    (hx : x ∈ aoG e) : amH e 0 x = x := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hh : 3 < z.2 := hz.2.1
  rw [bPY e 0 (by linarith)]
  simp
theorem jQn (r : ℝ) (hr : -3 < r) (s : ℝ)
    {x : cZ} (hx : x ∈ aoG e) :
    amH e s (amH e r x) =
      amH e (r + s) x := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hh : 3 < z.2 := hz.2.1
  rw [bPY e r (by linarith),
    bPY e s (show 0 ≤ z.2 + r by linarith),
    bPY e (r + s) (by linarith)]
  simp only [add_assoc]
theorem wZb {x : cZ}
    (hx : x ∈ aoG e) :
    mfderiv (𝓡 3) (𝓡 3) (amH e 0) x =
      ContinuousLinearMap.id ℝ cZ := by
  have heq : amH e 0 =ᶠ[𝓝 x] id := by
    filter_upwards [(aj6 e).mem_nhds hx] with y hy
    exact jQo e hy
  have hh := heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_id] at hh
  convert hh using 1
  rfl
theorem pwt (r : ℝ) (hr : -3 < r)
    (s : ℝ) (hs : -3 < s) {x : cZ}
    (hx : x ∈ aoG e)
    (hshift : amH e r x ∈ aoG e) :
    mfderiv (𝓡 3) (𝓡 3) (amH e (r + s)) x =
      (mfderiv (𝓡 3) (𝓡 3) (amH e s) (amH e r x)).comp
        (mfderiv (𝓡 3) (𝓡 3) (amH e r) x) := by
  have hd (a : ℝ) (ha : -3 < a) (y : cZ) (hy : y ∈ aoG e) :
      MDifferentiableAt (𝓡 3) (𝓡 3) (amH e a) y :=
    ((dcW e ha y hy).contMDiffAt
      ((aj6 e).mem_nhds hy)).mdifferentiableAt (by simp)
  have heq : amH e s ∘ amH e r =ᶠ[𝓝 x]
      amH e (r + s) := by
    filter_upwards [(aj6 e).mem_nhds hx] with y hy
    exact jQn e r hr s hy
  have hh := heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp x (hd s hs _ hshift) (hd r hr _ hx)] at hh
  exact hh.symm
theorem wZc (r : ℝ) (hr : -3 < r) (hneg : -3 < -r)
    {x : cZ} (hx : x ∈ aoG e)
    (hshift : amH e r x ∈ aoG e) :
    (mfderiv (𝓡 3) (𝓡 3) (amH e r) x).inverse =
      mfderiv (𝓡 3) (𝓡 3) (amH e (-r)) (amH e r x) := by
  have hi := fU6 e hr hx
  have hcomp := pwt e r hr (-r) hneg hx hshift
  rw [add_neg_cancel, wZb e hx] at hcomp
  ext v
  have hh := congrArg (fun L => L ((mfderiv (𝓡 3) (𝓡 3)
    (amH e r) x).inverse v)) hcomp
  change (mfderiv (𝓡 3) (𝓡 3) (amH e r) x).inverse v =
    mfderiv (𝓡 3) (𝓡 3) (amH e (-r)) (amH e r x)
      (mfderiv (𝓡 3) (𝓡 3) (amH e r) x
        ((mfderiv (𝓡 3) (𝓡 3) (amH e r) x).inverse v)) at hh
  rwa [hi.self_apply_inverse] at hh
end PoincareMT.nD
end
section
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.rH
theorem poi
    {F : kW.{u}} {C : l5.{u}}
    {origin scale c d : ℝ} {U : Set C.carrier}
    (e : rJ F C origin scale (Ico 0 c) U)
    (hU : IsOpen U) (hcd : c < d) (r : ℝ) (hr : r ∈ Ico 0 c)
    (hJ : Ico (origin + r / scale) (origin + d / scale) ⊆ F.vO)
    (hNo : Disjoint F.lG (Ioo (origin + r / scale) (origin + d / scale))) :
    ∃ E : rJ F C origin scale (Ico 0 d) U,
      ∀ s (hs : s ∈ Ico 0 c) (hs' : s ∈ Ico 0 d) x,
        E.forward s hs' x = e.forward s hs x := by
  classical
  let bridge := aWD e hU r hr
  have lB : StrictMono (fun s : ℝ => origin + s / scale) := by
    intro s t hst
    dsimp only
    linarith [(div_lt_div_iff_of_pos_right e.iO).mpr hst]
  have chs (s : ℝ) (hs : s < d) (hrs : r ≤ s) :
      origin + s / scale ∈ Ico (origin + r / scale) (origin + d / scale) :=
    ⟨lB.monotone hrs, lB hs⟩
  let post (s : ℝ) (hs : s < d) (hrs : r ≤ s) :=
    F.c2v hJ hNo ⟨origin + s / scale, chs s hs hrs⟩
  let chart (s : ℝ) (hs : s ∈ Ico 0 d) :
      PartialDiffeomorph (𝓡 3) (𝓡 3) C.carrier
        (F.slice (origin + s / scale)).carrier ∞ :=
    if hsc : s < c then aWD e hU s ⟨hs.1, hsc⟩
    else bridge.trans (post s hs.2 (hr.2.le.trans (le_of_not_gt hsc))).toPartialDiffeomorph
  have hsource (s : ℝ) (hs : s ∈ Ico 0 d) : (chart s hs).source = U := by
    dsimp only [chart]
    split_ifs
    · rfl
    · change U ∩ bridge ⁻¹' (univ : Set (F.slice (origin + r / scale)).carrier) = U
      simp only [preimage_univ, inter_univ]
  have aeP (s : ℝ) (hs : s ∈ Ico 0 d) (hsc : s < c) (x : C.carrier) :
      chart s hs x = e.forward s ⟨hs.1, hsc⟩ x := by
    dsimp only [chart]
    rw [dif_pos hsc]
    rfl
  have aw7 (s : ℝ) (hs : s ∈ Ico 0 d) (hcs : c ≤ s) (x : C.carrier) :
      chart s hs x = post s hs.2 (hr.2.le.trans hcs) (e.forward r hr x) := by
    dsimp only [chart]
    rw [dif_neg (not_lt_of_ge hcs)]
    rfl
  have adq (s : ℝ) (hs : s ∈ Ico 0 c) (hrs : r ≤ s) (x : C.carrier) (hx : x ∈ U) :
      post s (hs.2.trans hcd) hrs (e.forward r hr x) = e.forward s hs x :=
    wEV e r hr hJ hNo s hs
      (chs s (hs.2.trans hcd) hrs) x hx
  have mD (a b : ℝ) (hab : a < b) (hK : Icc a b ⊆ F.vO)
      (hfree : Disjoint F.lG (Ioc a b))
      (s : ℝ) (hs : s ∈ Ico 0 c) (t : ℝ) (ht : t ∈ Ico 0 d) (hct : c ≤ t)
      (hs' : origin + s / scale ∈ Icc a b) (ht' : origin + t / scale ∈ Icc a b)
      (x : C.carrier) (hx : x ∈ U) :
      (F.am3 a b hab hK hfree).transport
        ⟨origin + s / scale, hs'⟩ ⟨origin + t / scale, ht'⟩ (e.forward s hs x) =
          post t ht.2 (hr.2.le.trans hct) (e.forward r hr x) := by
    let z := max s r
    have hz : z ∈ Ico 0 c := ⟨le_max_of_le_left hs.1, max_lt hs.2 hr.2⟩
    have hrz : r ≤ z := le_max_right _ _
    have hsz : s ≤ z := le_max_left _ _
    have hzt : z ≤ t := max_le (hs.2.le.trans hct) (hr.2.le.trans hct)
    have hz' : origin + z / scale ∈ Icc a b :=
      ⟨hs'.1.trans (lB.monotone hsz), (lB.monotone hzt).trans ht'.2⟩
    have he := e.aNd a b hab hK hfree s hs z hz hs' hz' x hx
    have hp := F.jNG hJ hNo hab hK hfree
      ⟨origin + z / scale, chs z (hz.2.trans hcd) hrz⟩
      ⟨origin + t / scale, chs t ht.2 (hr.2.le.trans hct)⟩ hz' ht' (e.forward r hr x)
    change (F.am3 a b hab hK hfree).transport
      ⟨origin + z / scale, hz'⟩ ⟨origin + t / scale, ht'⟩
        (post z (hz.2.trans hcd) hrz (e.forward r hr x)) = _ at hp
    rw [adq z hz hrz x hx, ← he, az4.eat] at hp
    exact hp
  have lKR (s : ℝ) (hs : s ∈ Ico 0 d)
      (hT : origin + s / scale ∈ F.lG) : s < c := by
    by_contra hsc
    exact Set.disjoint_left.mp hNo hT
      ⟨lB (hr.2.trans_le (le_of_not_gt hsc)), lB hs.2⟩
  let E : rJ F C origin scale (Ico 0 d) U := {
    iO := e.iO
    aJd := ordConnected_Ico
    afN := by
      rintro _ ⟨s, hs, rfl⟩
      by_cases hsc : s < c
      · exact e.afN (mem_image_of_mem _ ⟨hs.1, hsc⟩)
      · exact hJ (chs s hs.2 (hr.2.le.trans (le_of_not_gt hsc)))
    forward := fun s hs => chart s hs
    inverse := fun s hs => (chart s hs).symm
    aa6 := by
      intro s hs
      simpa only [hsource] using (chart s hs).contMDiffOn
    yF := by
      intro s hs
      have himage : chart s hs '' U = (chart s hs).target := by
        rw [← hsource s hs]
        exact (chart s hs).toPartialEquiv.image_source_eq_target
      rw [himage]
      exact (chart s hs).contMDiffOn_invFun
    tA := by
      intro s hs x hx
      exact (chart s hs).left_inv (hsource s hs ▸ hx)
    z7 := by
      intro s hs y hy
      rcases hy with ⟨x, hx, rfl⟩
      exact (chart s hs).right_inv ((chart s hs).map_source (hsource s hs ▸ hx))
    aNd := by
      intro a b hab hK hfree s hs t ht hs' ht' x hx
      by_cases hsc : s < c
      · by_cases htc : t < c
        · rw [aeP s hs hsc x, aeP t ht htc x]
          exact e.aNd a b hab hK hfree
            s ⟨hs.1, hsc⟩ t ⟨ht.1, htc⟩ hs' ht' x hx
        · rw [aeP s hs hsc x, aw7 t ht (le_of_not_gt htc) x]
          exact mD a b hab hK hfree s ⟨hs.1, hsc⟩ t ht (le_of_not_gt htc) hs' ht' x hx
      · by_cases htc : t < c
        · rw [aw7 s hs (le_of_not_gt hsc) x, aeP t ht htc x]
          have h := mD a b hab hK hfree t ⟨ht.1, htc⟩ s hs
            (le_of_not_gt hsc) ht' hs' x hx
          have hi := congrArg ((F.am3 a b hab hK hfree).transport
            ⟨origin + s / scale, hs'⟩ ⟨origin + t / scale, ht'⟩) h
          simpa only [az4.eat, az4.iqj]
            using hi.symm
        · rw [aw7 s hs (le_of_not_gt hsc) x, aw7 t ht (le_of_not_gt htc) x]
          exact F.jNG hJ hNo hab hK hfree
            ⟨origin + s / scale, chs s hs.2 (hr.2.le.trans (le_of_not_gt hsc))⟩
            ⟨origin + t / scale, chs t ht.2 (hr.2.le.trans (le_of_not_gt htc))⟩
            hs' ht' (e.forward r hr x)
    bcA := by
      intro s hs hT _ aXo
      have hsc := lKR s hs hT
      rintro _ ⟨x, hx, rfl⟩
      rw [aeP s hs hsc x]
      obtain ⟨t, ht, hts⟩ := aXo
      exact e.bcA s ⟨hs.1, hsc⟩ hT
        ⟨t, ⟨ht.1, hts.trans hsc⟩, hts⟩ (mem_image_of_mem _ hx)
    aVR := by
      intro s hs hT _ t ht ht' x hx
      have hsc := lKR s hs hT
      have htc : t < c := (lB.lt_iff_lt.mp ht'.2).trans hsc
      rw [aeP t ht htc x]
      exact e.aVR s ⟨hs.1, hsc⟩ hT t ⟨ht.1, htc⟩ ht' x hx
    aY5 := by
      intro s hs hT _ t ht ht' x hx
      have hsc := lKR s hs hT
      have htc : t < c := (lB.lt_iff_lt.mp ht'.2).trans hsc
      rw [aeP t ht htc x, aeP s hs hsc x]
      exact e.aY5 s ⟨hs.1, hsc⟩ hT t ⟨ht.1, htc⟩ ht' x hx
  }
  exact ⟨E, fun s hs hs' x => aeP s hs' hs.2 x⟩
end PoincareMT.rH
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Topology ENNReal
universe u
namespace PoincareMT.ahq
theorem p65
    (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier]
    (aLl : ∀ t ∈ Ico (F.event T hT).kQ T, aUJ (F.connection t) t) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧
      Tendsto (fun t => m7 (F.metric t) univ)
        (𝓝[F.vO ∩ Iio T] T) (𝓝 L) := by
  have hstart : (F.event T hT).kQ ∈ F.vO :=
    dpI F T hT ⟨le_rfl, (F.event T hT).ag9⟩
  obtain ⟨L, hL, hlim⟩ := ENNReal.pXc
    (F.event T hT).ag9 (l8f F hstart).ne
    (fun s hs t ht hst => yJQ F T hT aLl hs ht hst)
  exact ⟨L, hL, hlim.mono_left (nhdsWithin_mono _ inter_subset_right)⟩
theorem p66
    (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
    [Nonempty (F.slice T).carrier] {L : ℝ≥0∞}
    (hlim : Tendsto (fun t => m7 (F.metric t) univ)
      (𝓝[F.vO ∩ Iio T] T) (𝓝 L)) :
    m7 (F.event T hT).ani univ ≤ L := by
  let E := F.event T hT
  have hleft : 𝓝[<] T ≤ 𝓝[F.vO ∩ Iio T] T := by
    rw [← nhdsWithin_Ico_eq_nhdsLT E.ag9]
    apply nhdsWithin_mono
    exact fun _ ht => ⟨dpI F T hT ht, ht.2⟩
  have heq : (fun t => m7 (E.aiO.metric t) univ) =ᶠ[𝓝[<] T]
      (fun t => m7 (F.metric t) univ) := by
    filter_upwards [Ioo_mem_nhdsLT E.ag9] with t ht
    let rt : Ico E.kQ T := ⟨t, ⟨ht.1.le, ht.2⟩⟩
    apply (meC (E.aiO.metric t)
      (F.metric t) (E.abr rt) _).symm
    intro x a b
    simpa only [one_mul] using E.bhk rt x a b
  have nT := (hlim.mono_left hleft).congr' heq.symm
  exact (yJR E).trans_eq nT.liminf_eq
end PoincareMT.ahq
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter MeasureTheory
open scoped Topology ENNReal
universe u
namespace PoincareMT.ahq
theorem yJS
    (F : kW.{u}) {a b : ℝ} (ha : a ∈ F.vO)
    (hb : b ∈ F.vO) (hab : a ≤ b)
    (aLl : ∀ t ∈ Icc a b, aUJ (F.connection t) t)
    (bqZ : ∀ T ∈ F.lG ∩ Ioc a b, ∃ L : ℝ≥0∞,
      Tendsto (fun t => m7 (F.metric t) univ)
        (𝓝[F.vO ∩ Iio T] T) (𝓝 L) ∧
      m7 (F.metric T) univ ≤ L) :
    m7 (F.metric b) univ ≤
      ENNReal.ofReal (Real.exp (6 * (b - a))) * m7 (F.metric a) univ := by
  classical
  let V := fun t => m7 (F.metric t) univ
  let w := fun t => ENNReal.ofReal (Real.exp (-(6 * t))) * V t
  have hfinite : (F.lG ∩ Ioc a b).Finite :=
    (mey F ha hb).subset
      (inter_subset_inter_right _ Ioc_subset_Icc_self)
  let S := hfinite.toFinset
  have hmem (t : ℝ) : t ∈ S ↔ t ∈ F.lG ∩ Ioc a b := hfinite.mem_toFinset
  have hJ : Icc a b ⊆ F.vO := F.aJc.out ha hb
  have hw : w b ≤ w a := by
    apply yJT S hab (fun t ht => ((hmem t).mp ht).2)
    · intro x hx y hy hxy hdisjoint
      have hno : Disjoint F.lG (Ioc x y) := by
        apply disjoint_left.mpr
        intro z hz hzxy
        exact disjoint_left.mp hdisjoint
          ((hmem z).mpr ⟨hz, hx.1.trans_lt hzxy.1, hzxy.2.trans hy.2⟩) hzxy
      have p68 : Icc x y ⊆ Icc a b := fun r hr =>
        ⟨hx.1.trans hr.1, hr.2.trans hy.2⟩
      have hv := l8g F hxy (p68.trans hJ) hno
        (fun r hr => aLl r (p68 hr))
      have hw' := mul_le_mul_right hv (ENNReal.ofReal (Real.exp (-(6 * y))))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add] at hw'
      have he : -(6 * y) + 6 * (y - x) = -(6 * x) := by ring
      rw [he] at hw'
      exact hw'
    · intro T hTS
      have hT := (hmem T).mp hTS
      obtain ⟨L, hlim, hVT⟩ := bqZ T hT
      have hleft : 𝓝[<] T ≤ 𝓝[F.vO ∩ Iio T] T := by
        rw [← nhdsWithin_Ico_eq_nhdsLT hT.2.1]
        apply nhdsWithin_mono
        intro t ht
        exact ⟨hJ ⟨ht.1, ht.2.le.trans hT.2.2⟩, ht.2⟩
      have aiL : Qr (fun t : ℝ => ENNReal.ofReal (Real.exp (-(6 * t)))) :=
        ENNReal.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)
      refine ⟨ENNReal.ofReal (Real.exp (-(6 * T))) * L, ?_, mul_le_mul_right hVT _⟩
      exact ENNReal.Tendsto.mul
        ((aiL.tendsto T).mono_left nhdsWithin_le_nhds)
        (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))))
        (hlim.mono_left hleft) (Or.inr ENNReal.ofReal_ne_top)
  calc
    V b = ENNReal.ofReal (Real.exp (6 * b)) * w b := by
      dsimp [w]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (6 * b)) * w a := mul_le_mul_right hw _
    _ = _ := by
      dsimp [w, V]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      have he : 6 * b + -(6 * a) = 6 * (b - a) := by ring
      rw [he]
theorem yJs
    (F : kW.{u})
    (E : ∀ (T : ℝ) (hT : T ∈ F.lG),
      ∀ [Nonempty (F.slice T).carrier], iAY F T hT)
    {a b : ℝ} (ha : a ∈ F.vO) (hb : b ∈ F.vO) (hab : a ≤ b)
    (aLl : ∀ t ∈ Icc a b, aUJ (F.connection t) t) :
    m7 (F.metric b) univ ≤
      ENNReal.ofReal (Real.exp (6 * (b - a))) * m7 (F.metric a) univ := by
  apply yJS F ha hb hab aLl
  intro T hT
  rcases isEmpty_or_nonempty (F.slice T).carrier with bSz | hNonempty
  · let := bSz
    let D := F.aPe T hT.1
    refine ⟨D.bJi,
      D.dcG.mono_left (nhdsWithin_mono _ inter_subset_right), ?_⟩
    rw [univ_eq_empty_iff.mpr bSz, measure_empty]
    exact bot_le
  · let := hNonempty
    let D := E T hT.1
    refine ⟨D.bJi, D.dcG, ?_⟩
    exact (le_add_of_nonneg_right (show (0 : ℝ≥0∞) ≤ D.loss from bot_le)).trans
      (D.iAZ.trans D.aBF_volume_le_left_limit)
end PoincareMT.ahq
end
section
set_option autoImplicit true
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace PoincareMT.abq.cO1
open Set Metric Filter
open scoped ContDiff _root_.Topology
variable {E : Type*} [Qa E] [Qc ℝ E]
variable {B : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {x : E}
variable (D : cO1 B U x)
def time : ℝ := D.radius / 2
theorem af7 : 0 < D.time := half_pos D.radius_pos
theorem agF : D.time ∈ Ioo (-D.radius) D.radius := by
  dsimp [time]
  constructor <;> linarith [D.radius_pos]
def endpoint (v : E) : E := (D.flow (v, D.time)).1
theorem nYv : ContDiffOn ℝ ∞ D.endpoint (ball 0 D.radius) :=
  D.smooth.fst.comp (contDiffOn_id.prodMk contDiffOn_const)
    (fun _ hv => ⟨hv, D.agF⟩)
theorem eJh : D.endpoint 0 = x :=
  congrArg Prod.fst (D.zero D.agF)
theorem sYa {v : E} (hv : v ∈ ball 0 D.radius) :
    Qp (fun s : ℝ => D.endpoint (s • v)) (D.time • v) 0 := by
  have hzero : (0 : ℝ) ∈ Ioo (-D.radius) D.radius :=
    ⟨by linarith [D.radius_pos], D.radius_pos⟩
  have aak : Qp (fun s => (D.flow (v, s)).1) v 0 := by
    simpa [D.initial v hv, aMY, Function.comp_def] using
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt 0
        (D.hasDerivAt v hv 0 hzero)
  have htime : Qp (fun s : ℝ => (D.flow (v, s * D.time)).1) (D.time • v) 0 := by
    simpa only [Function.comp_def, one_mul, id_eq] using
      aak.scomp_of_eq 0 ((hasDerivAt_id 0).mul_const D.time) (by simp)
  apply htime.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
    with s hs
  simpa only [endpoint, jjv] using
    congrArg Prod.fst (D.scaling (abs_lt.mpr hs).le hv D.agF)
theorem sYb :
    HasFDerivAt D.endpoint (D.time • ContinuousLinearMap.id ℝ E) 0 := by
  have hd := (D.nYv.contDiffAt (ball_mem_nhds 0 D.radius_pos)).differentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have aj7 : (fun v => fderiv ℝ D.endpoint 0 v) =ᶠ[𝓝 (0 : E)]
      (fun v => D.time • v) := by
    filter_upwards [ball_mem_nhds (0 : E) D.radius_pos] with v hv
    have w8 : Qp (fun s : ℝ => D.endpoint (s • v))
        (fderiv ℝ D.endpoint 0 v) 0 := by
      simpa only [Function.comp_def, one_smul, id_eq] using
        hd.hasFDerivAt.comp_hasDerivAt_of_eq 0
          ((hasDerivAt_id 0).smul_const v) (by simp)
    exact w8.unique (D.sYa hv)
  have hA : HasFDerivAt (fun v : E => D.time • v) (fderiv ℝ D.endpoint 0) 0 :=
    (fderiv ℝ D.endpoint 0).hasFDerivAt.congr_of_eventuallyEq aj7.symm
  exact hd.hasFDerivAt.congr_fderiv
    (hA.unique ((hasFDerivAt_id (0 : E)).const_smul D.time))
def domain : Set E := (fun v : E => D.time⁻¹ • v) ⁻¹' ball 0 D.radius
theorem cyL : IsOpen D.domain := by
  change IsOpen ((fun v : E => D.time⁻¹ • v) ⁻¹' ball (0 : E) D.radius)
  exact isOpen_ball.preimage (by fun_prop)
theorem nYw : (0 : E) ∈ D.domain := by
  simpa [domain] using (mem_ball_self D.radius_pos : (0 : E) ∈ ball 0 D.radius)
def exponential (v : E) : E := D.endpoint (D.time⁻¹ • v)
theorem nYx : D.exponential 0 = x := by
  simpa [exponential] using D.eJh
theorem hf7 : ContDiffOn ℝ ∞ D.exponential D.domain :=
  D.nYv.comp ((contDiff_id.const_smul _).contDiffOn) (fun _ hv => hv)
theorem hf8 :
    HasFDerivAt D.exponential (ContinuousLinearMap.id ℝ E) 0 := by
  have o9 : HasFDerivAt D.endpoint (D.time • ContinuousLinearMap.id ℝ E)
      (D.time⁻¹ • (0 : E)) := by simpa using D.sYb
  have h := o9.comp 0 ((hasFDerivAt_id (0 : E)).const_smul D.time⁻¹)
  apply h.congr_fderiv
  ext v
  simp [smul_smul, D.af7.ne']
def trajectory (v : E) (t : ℝ) : E × E :=
  b9k D.time (D.flow (D.time⁻¹ • v, D.time * t))
theorem gob {v : E} (hv : v ∈ D.domain) :
    D.trajectory v 0 = (x, v) := by
  simp only [trajectory, mul_zero, D.initial _ hv]
  ext <;> simp [smul_smul, D.af7.ne']
theorem fE5 (v : E) : (D.trajectory v 1).1 = D.exponential v := by
  simp only [trajectory, mul_one, jjv, exponential, endpoint]
theorem hf9 {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    D.time * t ∈ Ioo (-D.radius) D.radius := by
  have hp := D.af7
  have aeZg := mul_lt_mul_of_pos_left ht.1 hp
  have aeZh := mul_lt_mul_of_pos_left ht.2 hp
  dsimp [time] at *
  constructor <;> nlinarith
theorem kOn :
    ContDiffOn ℝ ∞ (fun p : E × ℝ => D.trajectory p.1 p.2)
      (D.domain ×ˢ Ioo (-2 : ℝ) 2) := by
  exact (b9k (E := E) D.time).contDiff.contDiffOn.comp
    (D.smooth.comp ((contDiffOn_fst.const_smul _).prodMk
      (contDiffOn_const.mul contDiffOn_snd))
      (fun p hp => ⟨hp.1, D.hf9 hp.2⟩)) (fun _ _ => mem_univ _)
theorem eJg {v : E} (hv : v ∈ D.domain)
    {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) :
    Qp (D.trajectory v) (aMY B (D.trajectory v t)) t := by
  exact goa (D.hasDerivAt _ hv _ (D.hf9 ht))
theorem faW {v : E} (hv : v ∈ D.domain)
    {t : ℝ} (ht : t ∈ Ioo (-2 : ℝ) 2) : (D.trajectory v t).1 ∈ U := by
  exact (D.kOm (D.stays _ hv _ (D.hf9 ht))).1
end PoincareMT.abq.cO1
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qd M]
  [Qo (Qe ℝ (Fin n)) M] [Qq (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem dx6 (g : RiemannianMetric n M) (p : M)
    {s : Set ℝ} (hs : IsOpen s) {q w : ℝ → Qe ℝ (Fin n)}
    (hq : ∀ t ∈ s, q t ∈ (extChartAt (𝓡 n) p).target ∧ Qp q (w t) t ∧
      Qp w
        (-ajp (g.c7 (extChartAt (𝓡 n) p).symm)
          (q t) (w t) (w t)) t) :
    g.og (fun t => (extChartAt (𝓡 n) p).symm (q t)) s := by
  intro t ht
  refine ⟨p, q, w, ?_⟩
  filter_upwards [hs.mem_nhds ht] with u hu
  exact ⟨rfl, hq u hu⟩
theorem enw (g : RiemannianMetric n M)
    (p : M) (v : Qe ℝ (Fin n)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ γ : ℝ → M,
      g.og γ (Ioo (-δ) δ) ∧ γ 0 = p ∧
      Qp (fun t => extChartAt (𝓡 n) p (γ t)) v 0 := by
  obtain ⟨q, w, ε, hε, hq0, hw0, hqw⟩ := g.sXr p v
  let δ := min ε (1 / 2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hsub : Ioo (-δ) δ ⊆ Ioo (-ε) ε := by
    intro t ht
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) ht.1,
      lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  let γ := fun t => (extChartAt (𝓡 n) p).symm (q t)
  have hq : (fun t => extChartAt (𝓡 n) p (γ t)) =ᶠ[𝓝 0] q := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-ε) ε by
      constructor <;> linarith)] with t ht
    exact (extChartAt (𝓡 n) p).right_inv (hqw t ht).1
  refine ⟨δ, hδ, (min_le_right ε (1 / 2)).trans_lt (by norm_num), γ,
    g.dx6 p isOpen_Ioo (fun t ht =>
      ⟨(hqw t (hsub ht)).1, (hqw t (hsub ht)).2.1, (hqw t (hsub ht)).2.2.1⟩), ?_, ?_⟩
  · dsimp [γ]
    rw [hq0]
    exact (extChartAt (𝓡 n) p).left_inv (mem_extChartAt_source p)
  · have hd := (hqw 0 (show (0 : ℝ) ∈ Ioo (-ε) ε by
      constructor <;> linarith)).2.1
    rw [hw0] at hd
    exact hd.congr_of_eventuallyEq hq
theorem og.bVJ
    {γ : ℝ → M} {s : Set ℝ} (hγ : g.og γ s) (h0 : (0 : ℝ) ∈ s)
    {p : M} (hp : γ 0 = p) {v : Qe ℝ (Fin n)}
    (hv : Qp (fun t => extChartAt (𝓡 n) p (γ t)) v 0) :
    g.cV (γ 0) (mfderiv (𝓘(ℝ, ℝ)) (𝓡 n) γ 0 1) =
      Real.sqrt (g.c7 (extChartAt (𝓡 n) p).symm
        (extChartAt (𝓡 n) p p) v v) := by
  obtain ⟨r, q, w, hlocal⟩ := hγ 0 h0
  have hcont : ContinuousAt γ 0 := by
    have h := hlocal.self_of_nhds
    exact (((contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) r).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) r).mem_nhds h.2.1)).continuousAt.comp
        h.2.2.1.continuousAt).congr (hlocal.mono fun _ hu => hu.1.symm)
  have heq : γ =ᶠ[𝓝 0] fun t =>
      (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p (γ t)) := by
    filter_upwards [hcont.preimage_mem_nhds (by
      rw [hp]
      exact (isOpen_extChartAt_source (I := 𝓡 n) p).mem_nhds
        (mem_extChartAt_source p))] with t ht
    exact ((extChartAt (𝓡 n) p).left_inv ht).symm
  rw [heq.mfderiv_eq, heq.self_of_nhds]
  have h := g.gn8 p hv (by
    rw [hp]
    exact mem_extChartAt_target p)
  simpa only [hp] using h
theorem og.gmi
    {γ : ℝ → M} {a b : ℝ} (hγ : g.og γ (Ioo a b))
    (h0 : (0 : ℝ) ∈ Ioo a b) {p : M} (hp : γ 0 = p)
    {v : Qe ℝ (Fin n)}
    (hv : Qp (fun t => extChartAt (𝓡 n) p (γ t)) v 0)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    g.edist p (γ t) ≤
      ENNReal.ofReal (Real.sqrt (g.c7 (extChartAt (𝓡 n) p).symm
        (extChartAt (𝓡 n) p p) v v)) * ENNReal.ofReal |t| := by
  obtain ⟨C, hC⟩ := hγ.bxo (h0.1.trans h0.2)
  have hC0 := hC 0 h0
  rw [hγ.bVJ h0 hp hv] at hC0
  have h := hγ.glJ hC h0 ht
  rw [hp] at h
  simpa only [hC0, ENNReal.ofReal_coe_nnreal, edist_dist, Real.dist_eq,
    zero_sub, abs_neg] using h
end PoincareMT.RiemannianMetric
end
section
set_option maxSynthPendingDepth 12
noncomputable section
open Set MeasureTheory UniformSpace
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh M] [Qk M] [T3Space M]
  [Qo (Qe ℝ (Fin n)) M] [Qq (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
def aIA (D : aO g) (Ω : Set M) :
    aeI D Ω →L[ℝ] aeI D Ω →L[ℝ] ℝ :=
  innerSL ℝ - (innerSL ℝ).bilinearComp (toL2 D Ω) (toL2 D Ω)
@[simp] theorem gou (v w : aeI D Ω) :
    aIA D Ω v w = ⟪v, w⟫_ℝ - ⟪toL2 D Ω v, toL2 D Ω w⟫_ℝ := rfl
theorem nZ2 (v w : aeI D Ω) :
    aIA D Ω v w = aIA D Ω w v := by
  simp only [gou, real_inner_comm]
@[simp] theorem hh7 (f h : aep D Ω) :
    aIA D Ω (f : aeI D Ω) (h : aeI D Ω) =
      ∫ x, g.inner x (D.gradient f x) (D.gradient h x) ∂g.e6 := by
  simp only [gou, Completion.inner_coe, toL2_coe,
    aep.inner_eq, d3v, bHM, add_sub_cancel_left]
theorem nZ1 (v : aeI D Ω) :
    0 ≤ aIA D Ω v v := by
  rw [gou, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  exact sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (nZ3 v) 2)
def ckw (D : aO g) (Ω : Set M) (P : ℝ) : Prop :=
  ∀ f : aep D Ω, ‖aEN D Ω f‖ ^ 2 ≤
    P * ∫ x, g.inner x (D.gradient f x) (D.gradient f x) ∂g.e6
theorem nT4 {P : ℝ} (hP : ckw D Ω P)
    (v : aeI D Ω) :
    ‖toL2 D Ω v‖ ^ 2 ≤ P * aIA D Ω v v := by
  induction v using Completion.induction_on with
  | hp =>
    apply isClosed_le
    · fun_prop
    · fun_prop
  | ih f => simpa only [toL2_coe, hh7] using hP f
theorem kLC {P : ℝ} (hP : ckw D Ω P)
    (v : aeI D Ω) :
    ‖v‖ ^ 2 ≤ (P + 1) * aIA D Ω v v := by
  have h := nT4 hP v
  have he : ‖v‖ ^ 2 = aIA D Ω v v + ‖toL2 D Ω v‖ ^ 2 := by
    rw [gou, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  nlinarith
theorem hi8 {P : ℝ} (hP0 : 0 ≤ P)
    (hP : ckw D Ω P) : IsCoercive (aIA D Ω) := by
  refine ⟨(P + 1)⁻¹, by positivity, fun v ↦ ?_⟩
  have hp : 0 < P + 1 := by positivity
  have h := kLC hP v
  calc
    (P + 1)⁻¹ * ‖v‖ * ‖v‖ = ‖v‖ ^ 2 / (P + 1) := by ring
    _ ≤ aIA D Ω v v := (div_le_iff₀ hp).mpr (by simpa [mul_comm] using h)
def fD4 (D : aO g) (Ω : Set M) {P : ℝ}
    (hP0 : 0 ≤ P) (hP : ckw D Ω P) :
    (aeI D Ω →L[ℝ] ℝ) →L[ℝ] aeI D Ω :=
  (hi8 hP0 hP).continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    (InnerProductSpace.toDual ℝ (aeI D Ω)).symm.toContinuousLinearEquiv.toContinuousLinearMap
theorem jhB {P : ℝ} (hP0 : 0 ≤ P) (hP : ckw D Ω P)
    (ell : aeI D Ω →L[ℝ] ℝ) (v : aeI D Ω) :
    aIA D Ω (fD4 D Ω hP0 hP ell) v = ell v := by
  rw [← (hi8 hP0 hP).continuousLinearEquivOfBilin_apply]
  simp only [fD4, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  exact InnerProductSpace.toDual_symm_apply
theorem s1a {P : ℝ} (hP0 : 0 ≤ P) (hP : ckw D Ω P)
    (ell : aeI D Ω →L[ℝ] ℝ) (w : aeI D Ω)
    (hw : ∀ v : aeI D Ω, aIA D Ω w v = ell v) :
    w = fD4 D Ω hP0 hP ell := by
  apply (hi8 hP0 hP).continuousLinearEquivOfBilin.injective
  apply ext_inner_right ℝ
  intro v
  rw [(hi8 hP0 hP).continuousLinearEquivOfBilin_apply,
    (hi8 hP0 hP).continuousLinearEquivOfBilin_apply,
    hw, jhB]
theorem s1b {P : ℝ} (hP0 : 0 ≤ P)
    (hP : ckw D Ω P) (ell : aeI D Ω →L[ℝ] ℝ) (w : aeI D Ω)
    (hw : ∀ f : aep D Ω, aIA D Ω w (f : aeI D Ω) = ell f) :
    w = fD4 D Ω hP0 hP ell := by
  apply s1a hP0 hP ell w
  intro v
  induction v using Completion.induction_on with
  | hp => exact isClosed_eq ((aIA D Ω) w).continuous ell.continuous
  | ih f => exact hw f
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory UniformSpace Filter
open scoped Manifold ContDiff InnerProductSpace Topology
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh M] [Qk M] [T3Space M]
  [Qo (Qe ℝ (Fin n)) M] [Qq (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
theorem kKM {f h : M → ℝ}
    (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hh : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ h) (hfc : Ql f) :
    (∫ x, f x * D.laplacian h x ∂g.e6) =
      -(∫ x, g.inner x (D.gradient f x) (D.gradient h x) ∂g.e6) := by
  classical
  let b : ∀ x : tsupport f, SmoothBumpFunction (𝓡 n) (x : M) :=
    fun x => Classical.choice inferInstance
  let U (x : tsupport f) : Set M := interior {y | b x y = 1}
  have hcover : tsupport f ⊆ ⋃ x, U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩,
      mem_interior_iff_mem_nhds.mpr (b ⟨x, hx⟩).eventuallyEq_one⟩
  obtain ⟨s, hs⟩ := hfc.isCompact.elim_finite_subcover U (fun _ => isOpen_interior) hcover
  let B : SmoothBumpCovering s (𝓡 n) M (tsupport f) :=
    { c := fun i => i.val.val
      toFun := fun i => b i.val
      c_mem' := fun i => i.val.property
      locallyFinite' := locallyFinite_of_finite _
      eventuallyEq_one' := by
        intro x hx
        obtain ⟨i, his, hxi⟩ := mem_iUnion₂.mp (hs hx)
        exact ⟨⟨i, his⟩, mem_of_superset (isOpen_interior.mem_nhds hxi) interior_subset⟩ }
  let ρ := B.toSmoothPartitionOfUnity
  let w : s → M → ℝ := fun i x => ρ i x * f x
  have hw (i : s) : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ (w i) :=
    (ρ i).contMDiff.mul hf
  have hwc (i : s) : Ql (w i) := hfc.mul_left
  have hws (i : s) : tsupport (w i) ⊆
      (chartAt (Qe ℝ (Fin n)) i.val.val).source := by
    apply tsupport_mul_subset_left.trans
    exact (closure_mono (B.support_toSmoothPartitionOfUnity_subset i)).trans
      (b i.val).tsupport_subset_chartAt_source
  have hsum (x : M) : ∑ i : s, w i x = f x := by
    by_cases hx : x ∈ tsupport f
    · have hp := ρ.sum_eq_one hx
      simpa only [w, ← Finset.sum_mul, finsum_eq_sum_of_fintype, hp, one_mul] using
        congrArg (fun z : ℝ => z * f x) hp
    · simp [w, image_eq_zero_of_notMem_tsupport hx]
  have oR (x : M) : D.gradient f x = ∑ i : s, D.gradient (w i) x := by
    conv_lhs => rw [← funext hsum]
    exact D.jg2 Finset.univ w x
      (fun i _ => (hw i x).mdifferentiableAt (by simp))
  have hlocal (i : s) := D.kKR
    (chartAt (Qe ℝ (Fin n)) i.val.val).symm
    contMDiffOn_chart_symm contMDiffOn_chart (hw i) hh (hwc i) (hws i)
  calc
    _ = ∫ x, ∑ i : s, w i x * D.laplacian h x ∂g.e6 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only
        rw [← Finset.sum_mul, hsum]
    _ = ∑ i : s, ∫ x, w i x * D.laplacian h x ∂g.e6 :=
      integral_finsetSum _ (fun i _ => D.c67 (hw i) hh (hwc i))
    _ = -(∑ i : s, ∫ x, g.inner x (D.gradient (w i) x) (D.gradient h x)
        ∂g.e6) := by simp only [hlocal, Finset.sum_neg_distrib]
    _ = -(∫ x, ∑ i : s, g.inner x (D.gradient (w i) x) (D.gradient h x)
        ∂g.e6) := by
      rw [integral_finsetSum _ (fun i _ => D.c66 (hw i) hh (hwc i))]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        dsimp only
        rw [oR, map_sum, sum_apply]
theorem gmq (u : aeI D Ω) :
    ∃ f : ℕ → aep D Ω,
      Tendsto (fun k => (f k : aeI D Ω)) atTop (𝓝 u) ∧
      Tendsto (fun k => aEN D Ω (f k)) atTop (𝓝 (toL2 D Ω u)) := by
  have hd : u ∈ closure (range (fun f : aep D Ω => (f : aeI D Ω))) := by
    rw [Completion.denseRange_coe.closure_eq]
    exact mem_univ _
  obtain ⟨s, hs, hsu⟩ := mem_closure_iff_seq_limit.mp hd
  choose f hf using hs
  have hfu : Tendsto (fun k => (f k : aeI D Ω)) atTop (𝓝 u) := by
    simpa only [hf] using hsu
  exact ⟨f, hfu, by
    simpa only [Function.comp_def, toL2_coe] using
      (toL2 D Ω).continuous.continuousAt.tendsto.comp hfu⟩
theorem sIG
    (f h : aep D Ω) :
    bHM f h = ∫ x, (f x - D.laplacian f x) * h x ∂g.e6 := by
  have alh := kKM (D := D)
    h.smooth f.smooth h.hasCompactSupport
  have heq : (fun x => (f x - D.laplacian f x) * h x) =
      fun x => h x * f x - h x * D.laplacian f x := by funext x; ring
  rw [heq, integral_sub (h.integrable_mul f)
    (D.c67 h.smooth f.smooth h.hasCompactSupport), alh,
    nSO f h]
  simp only [bHM, sub_neg_eq_add]
theorem jg6 (f : aep D Ω)
    (u : aeI D Ω) :
    ⟪(f : aeI D Ω), u⟫_ℝ = ⟪f.bZT, toL2 D Ω u⟫_ℝ := by
  induction u using Completion.induction_on with
  | hp =>
    exact isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (toL2 D Ω).continuous)
  | ih h =>
    rw [Completion.inner_coe, aep.inner_eq, toL2_coe,
      sIG, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [f.e9U.coeFn_toLp, h.memLp.coeFn_toLp] with x hfx hhx
    change (f x - D.laplacian f x) * h x =
      inner ℝ (f.bZT x) ((aEN D Ω h) x)
    rw [show f.bZT x = f x - D.laplacian f x from hfx,
      show (aEN D Ω h) x = h x from hhx]
    simp [mul_comm]
theorem sIH
    (u : aeI D Ω) (lambda : ℝ)
    (bxu : ∀ v : aeI D Ω,
      ⟪u, v⟫_ℝ = (1 + lambda) * ⟪toL2 D Ω u, toL2 D Ω v⟫_ℝ)
    (f : aep D Ω) :
    ⟪f.bZT, toL2 D Ω u⟫_ℝ =
    (1 + lambda) * ⟪toL2 D Ω u, aEN D Ω f⟫_ℝ := by
  rw [← jg6 f u]
  rw [real_inner_comm]
  rw [bxu]
  rw [toL2_coe]
theorem aep.nSP (f : aep D Ω) :
    MemLp (D.laplacian f) 2 g.e6 :=
  (D.bir f.smooth).memLp_of_hasCompactSupport
    (D.cGg f.hasCompactSupport)
theorem e9V (v : Lp ℝ 2 g.e6) (f : aep D Ω) :
    (∫ x, f x * v x ∂g.e6) = ⟪v, aEN D Ω f⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.memLp.coeFn_toLp] with x hx
  change f x * v x = inner ℝ (v x) ((aEN D Ω f) x)
  rw [show (aEN D Ω f) x = f x from hx]
  simp
theorem sIy
    (u : aeI D Ω) (lambda : ℝ)
    (bxu : ∀ v : aeI D Ω,
      ⟪u, v⟫_ℝ = (1 + lambda) * ⟪toL2 D Ω u, toL2 D Ω v⟫_ℝ)
    (f : aep D Ω) :
    (∫ x, D.laplacian f x * (toL2 D Ω u) x ∂g.e6) =
      -lambda * ∫ x, f x * (toL2 D Ω u) x ∂g.e6 := by
  have h := sIH u lambda bxu f
  have hleft : ⟪f.bZT, toL2 D Ω u⟫_ℝ =
      (∫ x, f x * (toL2 D Ω u) x ∂g.e6) -
        ∫ x, D.laplacian f x * (toL2 D Ω u) x ∂g.e6 := by
    rw [L2.inner_def]
    calc
      (∫ x, inner ℝ (f.bZT x) ((toL2 D Ω u) x) ∂g.e6) =
          ∫ x, (f x - D.laplacian f x) * (toL2 D Ω u) x ∂g.e6 := by
        apply integral_congr_ae
        filter_upwards [f.e9U.coeFn_toLp] with x hx
        rw [show f.bZT x = f x - D.laplacian f x from hx]
        simp [mul_comm]
      _ = _ := by
        have h₁ := f.memLp.integrable_mul (Lp.memLp (toL2 D Ω u))
        have h₂ := f.nSP.integrable_mul (Lp.memLp (toL2 D Ω u))
        simpa only [Pi.mul_apply, sub_mul] using integral_sub h₁ h₂
  rw [hleft, ← e9V] at h
  linarith
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qd M] [T3Space M]
  [Qo (Qe ℝ (Fin n)) M] [Qq (𝓡 n) ∞ M]
theorem kIC
    (g : RiemannianMetric n M) (hc : mC g)
    {X : (x : M) → Qu (𝓡 n) x}
    (hX : Qm (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% X))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, g.cV x (X x) ≤ C) :
    ∃ Φ : ℝ → M → M,
      (∀ x, Φ 0 x = x) ∧
      (∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => Φ t x) X) ∧
      (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      Qm (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 n) ∞ (Function.uncurry Φ) := by
  let : Bundle.RiemannianBundle (Qu (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hsmooth : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
      (fun tx : ℝ × M => (⟨tx.2, X tx.2⟩ : TangentBundle (𝓡 n) M))
      (univ ×ˢ univ) := (hX.comp contMDiff_snd).contMDiffOn
  have abP (s : ℝ) (_ : s ∈ (univ : Set ℝ)) (x : M) (a b : ℝ)
      (hsab : s ∈ Icc a b) (_ : Icc a b ⊆ (univ : Set ℝ)) :
      ∃ K : Set M, Qj K ∧ ∀ (I : Set ℝ), IsOpen I → Convex ℝ I → s ∈ I →
        ∀ (γ : ℝ → M), γ s = x → Qg 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I →
          (∀ t ∈ I, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) γ t
            ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t)))) →
          ∀ t ∈ I ∩ Icc a b, γ t ∈ K := by
    refine ⟨{y | g.edist x y ≤ ENNReal.ofReal (C * (b - a))},
      g.aEl hc x _, ?_⟩
    intro I hI hconv hsI γ oC hγ cNW t ht
    have oM (u : ℝ) (hu : u ∈ I) :
        g.cV (γ u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ u 1) ≤ C := by
      rw [(cNW u hu).mfderiv]
      change g.cV (γ u) ((1 : ℝ) • X (γ u)) ≤ C
      simpa only [one_smul] using hbound (γ u)
    have hsub : uIcc s t ⊆ I := hconv.ordConnected.uIcc_subset hsI ht.1
    change g.edist x (γ t) ≤ _
    rw [← oC]
    rcases le_total s t with hst | hts
    · have hd := g.em5 hI hγ hst
        (by simpa only [uIcc_of_le hst] using hsub)
        (fun u hu => oM u (hsub (by simpa only [uIcc_of_le hst] using hu)))
      exact hd.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (by linarith [hsab.1, ht.2.2]) hC))
    · have hd := g.em5 hI hγ hts
        (by simpa only [uIcc_of_ge hts] using hsub)
        (fun u hu => oM u (hsub (by simpa only [uIcc_of_ge hts] using hu)))
      rw [show g.edist (γ t) (γ s) = g.edist (γ s) (γ t) from
        Manifold.riemannianEDist_comm] at hd
      exact hd.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (by linarith [hsab.2, ht.2.1]) hC))
  obtain ⟨E, hi, hs, cNW, _, _⟩ :=
    Poincare.Manifold.jdT
      (X := fun _ => X) isOpen_univ convex_univ hsmooth abP
  let Φ : ℝ → M → M := E 0
  have oC : ∀ x, Φ 0 x = x := hi 0 (mem_univ 0)
  have aak : ∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => Φ t x) X :=
    fun x t => cNW 0 (mem_univ 0) x t (mem_univ t)
  refine ⟨Φ, oC, aak, ?_, ?_⟩
  · intro s t x
    have he := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (hX.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))
      ((aak x).comp_add t) (aak (Φ t x)) (by
        simp only [Function.comp_apply, zero_add, oC])
    exact congrFun he s
  · apply contMDiffOn_univ.mp
    simpa only [univ_prod_univ, Φ, Function.uncurry] using! hs 0 (mem_univ 0)
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh M] [Qk M] [T3Space M]
  [Qo (Qe ℝ (Fin n)) M] [Qq (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
omit [Qh M] [Qk M] [T3Space M] in
theorem kKT
    (e : Qb (Qe ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set (Qe ℝ (Fin n))} (hK : Qj K)
    (hKs : K ⊆ e.source) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ g.zR e x := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ (x) (hx : x ∈ K) := g.aFq
    (he.contMDiffAt (e.open_source.mem_nhds (hKs hx)))
    (hD.mfderiv_injective (hKs hx))
  exact hK.exists_forall_le'
    (fun x hx => (hρ x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hρ x hx).2)
omit [Qh M] [Qk M] [T3Space M] [Qq (𝓡 n) ∞ M] in
theorem tnr
    (e : Qb (Qe ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    {f : M → ℝ} (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {x : Qe ℝ (Fin n)} (hx : x ∈ e.source)
    (v : Qe ℝ (Fin n)) :
    fderiv ℝ (azX e f) x v =
      mvfderiv (𝓡 n) f (e x) (mfderiv (𝓡 n) (𝓡 n) e x v) := by
  rw [(hE4 e f hx).fderiv_eq]
  have h := congrArg (fun L => L v) (mvfderiv_comp x
    ((hf (e x)).mdifferentiableAt (by simp))
    ((he.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)))
  simp only [mvfderiv, mfderiv_eq_fderiv, NormedSpace.fromTangentSpace] at h
  convert! h using 1
omit [Qh M] [Qk M] [T3Space M] in
theorem nZM
    (e : Qb (Qe ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    {K : Set (Qe ℝ (Fin n))} (hK : Qj K)
    (hKs : K ⊆ e.source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : M → ℝ), Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
      ∀ x ∈ K, ‖fderiv ℝ (azX e f) x‖ ^ 2 ≤
        C * g.inner (e x) (D.gradient f (e x)) (D.gradient f (e x)) := by
  have hB : Qi (g.c7 e) K := fun x hx =>
    (g.aii
      (he.contMDiffAt (e.open_source.mem_nhds (hKs hx)))).continuousAt.continuousWithinAt
  have hBn : Qi (fun x => ‖g.c7 e x‖) K := by
    exact (continuous_norm (E := Qe ℝ (Fin n) →L[ℝ]
      Qe ℝ (Fin n) →L[ℝ] ℝ)).comp_continuousOn hB
  obtain ⟨A, hA⟩ := hK.bddAbove_image hBn
  let C := max A 0
  have hC : 0 ≤ C := le_max_right _ _
  refine ⟨C, hC, fun f hf x hx => ?_⟩
  have hBC : ‖g.c7 e x‖ ≤ C :=
    (hA (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  let : Bundle.RiemannianBundle (Qu (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hcoeff (v : Qe ℝ (Fin n)) :
      ‖mfderiv (𝓡 n) (𝓡 n) e x v‖ ≤ Real.sqrt C * ‖v‖ := by
    have h := (g.c7 e x).le_opNorm₂ v v
    have hh : g.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
        (mfderiv (𝓡 n) (𝓡 n) e x v) ≤ C * ‖v‖ ^ 2 := by
      change |g.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
        (mfderiv (𝓡 n) (𝓡 n) e x v)| ≤ _ at h
      calc
        _ ≤ |g.inner (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)
            (mfderiv (𝓡 n) (𝓡 n) e x v)| := le_abs_self _
        _ ≤ ‖g.c7 e x‖ * ‖v‖ * ‖v‖ := h
        _ ≤ C * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
    change inner ℝ (mfderiv (𝓡 n) (𝓡 n) e x v)
      (mfderiv (𝓡 n) (𝓡 n) e x v) ≤ C * ‖v‖ ^ 2 at hh
    rw [real_inner_self_eq_norm_sq] at hh
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg C)
      (norm_nonneg v))).mp
    simpa only [mul_pow, Real.sq_sqrt hC] using hh
  have hop : ‖fderiv ℝ (azX e f) x‖ ≤
      ‖D.gradient f (e x)‖ * Real.sqrt C := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
    intro v
    rw [tnr e he hf (hKs hx) v, Real.norm_eq_abs]
    have h := D.b4x f (e x)
      (mfderiv (𝓡 n) (𝓡 n) e x v)
    change |mvfderiv (𝓡 n) f (e x) (mfderiv (𝓡 n) (𝓡 n) e x v)| ≤
      ‖D.gradient f (e x)‖ * ‖mfderiv (𝓡 n) (𝓡 n) e x v‖ at h
    exact h.trans (by nlinarith [hcoeff v, norm_nonneg (D.gradient f (e x))])
  change _ ≤ C * inner ℝ (D.gradient f (e x)) (D.gradient f (e x))
  rw [real_inner_self_eq_norm_sq]
  have hs := sq_le_sq₀ (norm_nonneg (fderiv ℝ (azX e f) x))
    (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg C)) |>.mpr hop
  simpa only [mul_pow, Real.sq_sqrt hC, mul_comm] using hs
theorem fFm
    (e : Qb (Qe ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {f : M → ℝ} (hf : Qr f) (hs : tsupport f ⊆ e.target) :
    (∫ y, f y ∂g.e6) =
      ∫ x, azX e f x * g.zR e x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := e.target) (fun x hx => image_eq_zero_of_notMem_tsupport
      (fun h => hx (hs h))), g.dki e he hei
        hf.continuousOn]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := e.source) (f := fun x => azX e f x * g.zR e x)
    (μ := volume) (fun x hx => by simp [azX, indicator_of_notMem hx])]
  exact setIntegral_congr_fun e.open_source.measurableSet fun x hx => by
    rw [b9z e f hx]
omit [Qh M] [Qk M] [T3Space M] in
theorem n85
    (e : Qb (Qe ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {f : M → ℝ} (hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hc : Ql f) (hs : tsupport f ⊆ e.target) :
    Integrable (fun x => azX e f x * g.zR e x) volume := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hρ : Qi (g.zR e) e.source := by
    intro x hx
    exact (g.aFq
      (he.contMDiffAt (e.open_source.mem_nhds hx))
      (hD.mfderiv_injective hx)).1.continuousAt.continuousWithinAt
  have hU := (eo5 e he hf hc hs).continuous
  have hUs := gp7 e hc hs
  have hUc := dN8 e hc hs
  apply Continuous.integrable_of_hasCompactSupport _ hUc.mul_right
  exact (hU.continuousOn.mul hρ).continuous_of_tsupport_subset e.open_source
    (tsupport_mul_subset_left.trans hUs)
omit [Qh M] [Qk M] [T3Space M] in
private theorem n86 (f : M → ℝ) (x : M) :
    0 ≤ g.inner x (D.gradient f x) (D.gradient f x) := by
  by_cases h : D.gradient f x = 0
  · simp [h]
  · exact (g.pos x _ h).le
theorem tnn
    (e : Qb (Qe ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set M} (hK : Qj K) (hKs : K ⊆ e.target) :
    ∃ C ≥ 0, ∀ f : aep D Ω, tsupport (f : M → ℝ) ⊆ K →
      (∫ x, ‖fderiv ℝ (azX e f) x‖ ^ 2) ≤ C * ‖f‖ ^ 2 := by
  have hK' : Qj (e.symm '' K) :=
    hK.image_of_continuousOn (e.symm.continuousOn.mono hKs)
  have hsource : e.symm '' K ⊆ e.source := by
    rintro x ⟨y, hy, rfl⟩
    exact e.map_target (hKs hy)
  obtain ⟨c, hc, hρ⟩ := kKT (g := g) e he hei hK' hsource
  obtain ⟨A, hA, hder⟩ := nZM (D := D) e he hK' hsource
  refine ⟨A / c, div_nonneg hA hc.le, fun f hf => ?_⟩
  let G : M → ℝ := fun y => g.inner y (D.gradient f y) (D.gradient f y)
  have hG := D.bBL f.smooth f.smooth
  have hGc := D.cXZ f.hasCompactSupport (f : M → ℝ)
  have hGs : tsupport G ⊆ e.target :=
    (D.jg1 f f).trans (hf.trans hKs)
  have hGi := n85 (g := g) e he hei hG hGc hGs
  have hfs := hf.trans hKs
  have hUs : tsupport (azX e f) ⊆ e.symm '' K :=
    (fb0 e f.hasCompactSupport hfs).trans (image_mono hf)
  have hpoint (x : Qe ℝ (Fin n)) :
      c * ‖fderiv ℝ (azX e f) x‖ ^ 2 ≤
        A * (azX e G x * g.zR e x) := by
    by_cases hx : x ∈ e.symm '' K
    · rw [b9z e G (hsource hx)]
      have hg : 0 ≤ G (e x) := n86 f (e x)
      have hd := mul_le_mul_of_nonneg_left (hder f f.smooth x hx) hc.le
      have hr := mul_le_mul_of_nonneg_left (hρ x hx) (mul_nonneg hA hg)
      dsimp only [G] at hg ⊢
      nlinarith
    · have hd : fderiv ℝ (azX e f) x = 0 :=
        image_eq_zero_of_notMem_tsupport
          (fun ht => hx (hUs (tsupport_fderiv_subset ℝ ht)))
      rw [hd, norm_zero, zero_pow two_ne_zero, mul_zero]
      apply mul_nonneg hA
      apply mul_nonneg _ (Real.sqrt_nonneg _)
      by_cases hxs : x ∈ e.source
      · rw [b9z e G hxs]
        exact n86 f (e x)
      · simp [azX, indicator_of_notMem hxs]
  have hint := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => mul_nonneg hc.le (sq_nonneg _))
    (hGi.const_mul A) (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul, integral_const_mul,
    ← fFm e he hei hG.continuous hGs] at hint
  have kTr : (∫ y, G y ∂g.e6) ≤ ‖f‖ ^ 2 := by
    rw [f.norm_sq, bHM]
    exact le_add_of_nonneg_left (integral_nonneg fun y => mul_self_nonneg (f y))
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hc).mpr
  calc
    (∫ x, ‖fderiv ℝ (azX e f) x‖ ^ 2) * c ≤
        A * ∫ y, G y ∂g.e6 := by simpa only [mul_comm] using hint
    _ ≤ A * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left kTr hA
theorem tnm
    (e : Qb (Qe ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set M} (hK : Qj K) (hKs : K ⊆ e.target) :
    ∃ C ≥ 0, ∀ f : aep D Ω, tsupport (f : M → ℝ) ⊆ K →
      (∫ x, azX e f x ^ 2) ≤ C * ‖f‖ ^ 2 := by
  have hK' : Qj (e.symm '' K) :=
    hK.image_of_continuousOn (e.symm.continuousOn.mono hKs)
  have hsource : e.symm '' K ⊆ e.source := by
    rintro x ⟨y, hy, rfl⟩
    exact e.map_target (hKs hy)
  obtain ⟨c, hc, hρ⟩ := kKT (g := g) e he hei hK' hsource
  refine ⟨c⁻¹, inv_nonneg.mpr hc.le, fun f hf => ?_⟩
  have hfs := hf.trans hKs
  have hUs : tsupport (azX e f) ⊆ e.symm '' K :=
    (fb0 e f.hasCompactSupport hfs).trans (image_mono hf)
  let F : M → ℝ := fun y => f y * f y
  have hFs : tsupport F ⊆ e.target := tsupport_mul_subset_left.trans hfs
  have hFi := n85 (g := g) e he hei
    (f.smooth.mul f.smooth) f.hasCompactSupport.mul_right hFs
  have hF (x : Qe ℝ (Fin n)) :
      azX e F x = azX e f x ^ 2 := by
    by_cases hx : x ∈ e.source
    · simp only [b9z e _ hx, F, pow_two]
    · simp [azX, indicator_of_notMem hx]
  have hpoint (x : Qe ℝ (Fin n)) :
      c * azX e f x ^ 2 ≤ azX e F x * g.zR e x := by
    rw [hF]
    by_cases hx : x ∈ e.symm '' K
    · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hρ x hx)
        (sq_nonneg (azX e f x))
    · rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hUs ht))]
      simp
  have hint := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => mul_nonneg hc.le (sq_nonneg _))
    hFi (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul,
    ← fFm e he hei (f.smooth.continuous.mul
      f.smooth.continuous) hFs] at hint
  have kTr : (∫ y, F y ∂g.e6) ≤ ‖f‖ ^ 2 := by
    rw [f.norm_sq, bHM]
    exact le_add_of_nonneg_right (kS6 f)
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using hint.trans kTr)
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh M] [Qk M] [T3Space M]
  [Qo (Qe ℝ (Fin n)) M] [Qq (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
theorem tns
    (e : Qb (Qe ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {f : M → ℝ} (hf : Qr f) (hs : tsupport f ⊆ e.target) :
    (∫ x, f x ^ 2 ∂g.e6) =
      ∫ x, azX e f x ^ 2 * g.zR e x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := e.target) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), zero_pow two_ne_zero])]
  rw [g.dki e he hei
    (f := fun x => f x ^ 2) (hf.pow 2).continuousOn]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := e.source) (f := fun x => azX e f x ^ 2 * g.zR e x)
    (μ := volume) (fun x hx => by simp [azX, indicator_of_notMem hx])]
  exact setIntegral_congr_fun e.open_source.measurableSet fun x hx => by
    rw [b9z e f hx]
theorem tnt
    (e : Qb (Qe ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set M} (hK : Qj K) (hKs : K ⊆ e.target) :
    ∃ C ≥ 0, ∀ f : aep D Ω, tsupport (f : M → ℝ) ⊆ K →
      (∫ x, f x ^ 2 ∂g.e6) ≤ C * ∫ x, azX e f x ^ 2 := by
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hK' : Qj (e.symm '' K) :=
    hK.image_of_continuousOn (e.symm.continuousOn.mono hKs)
  have hsource : e.symm '' K ⊆ e.source := by
    rintro x ⟨y, hy, rfl⟩
    exact e.map_target (hKs hy)
  have hρ : Qi (g.zR e) (e.symm '' K) := by
    intro x hx
    exact (g.aFq
      (he.contMDiffAt (e.open_source.mem_nhds (hsource hx)))
      (hD.mfderiv_injective (hsource hx))).1.continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn hρ
  refine ⟨|C|, abs_nonneg C, fun f hf => ?_⟩
  have hfs := hf.trans hKs
  have hU := eo5 e he f.smooth f.hasCompactSupport hfs
  have hUc := dN8 e f.hasCompactSupport hfs
  have hUs : tsupport (azX e f) ⊆ e.symm '' K :=
    (fb0 e f.hasCompactSupport hfs).trans (image_mono hf)
  have hUi : Integrable (fun x => azX e f x ^ 2) volume := by
    convert!
      (hU.continuous.mul hU.continuous).integrable_of_hasCompactSupport
        (μ := volume) (hUc.mul_right (f := azX e f)) using 1
    funext x
    exact pow_two _
  rw [tns e he hei f.smooth.continuous hfs,
    ← integral_const_mul]
  apply integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg _)
      (Real.sqrt_nonneg _))
    (hUi.const_mul |C|)
  apply Filter.Eventually.of_forall
  intro x
  change azX e f x ^ 2 * g.zR e x ≤
    |C| * azX e f x ^ 2
  by_cases hx : x ∈ e.symm '' K
  · have hbound : g.zR e x ≤ |C| :=
      (le_abs_self _).trans ((hC x hx).trans (le_abs_self C))
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hbound
      (sq_nonneg (azX e f x))
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hUs h))]
    simp
omit [Qh M] [Qk M] [T3Space M] in
theorem aep.dyM
    (e : Qb (Qe ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (f : aep D Ω) (hs : tsupport (f : M → ℝ) ⊆ e.target) :
    MemLp (azX e f) 2 volume :=
  (eo5 e he f.smooth f.hasCompactSupport hs).continuous.memLp_of_hasCompactSupport
    (dN8 e f.hasCompactSupport hs)
def aep.eo6
    (e : Qb (Qe ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (f : aep D Ω) (hs : tsupport (f : M → ℝ) ⊆ e.target) : Lp ℝ 2
      (volume : Measure (Qe ℝ (Fin n))) :=
  (f.dyM e he hs).toLp _
omit [Qh M] [Qk M] [T3Space M] in
theorem aep.tnu
    (e : Qb (Qe ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (f : aep D Ω) (hs : tsupport (f : M → ℝ) ⊆ e.target) :
    ‖f.eo6 e he hs‖ ^ 2 = ∫ x, azX e f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(f.dyM e he hs).coeFn_toLp] with x hx
  change inner ℝ (f.eo6 e he hs x) (f.eo6 e he hs x) = _
  change inner ℝ ((f.dyM e he hs).toLp _ x)
    ((f.dyM e he hs).toLp _ x) = _
  rw [hx]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
theorem tnv
    (e : Qb (Qe ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set M} (hK : Qj K) (hKs : K ⊆ e.target) :
    ∃ C ≥ 0, ∀ (f : aep D Ω) (hf : tsupport (f : M → ℝ) ⊆ K),
      ‖aEN D Ω f‖ ≤ C * ‖f.eo6 e he (hf.trans hKs)‖ := by
  obtain ⟨C, hC, hbound⟩ := tnt
    (D := D) (Ω := Ω) e he hei hK hKs
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, fun f hf => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hC, f.tnu,
    ← real_inner_self_eq_norm_sq, d3v]
  simpa only [pow_two] using hbound f hf
omit [Qh M] [Qk M] [T3Space M] in
@[simp] theorem aep.coe_sub (f h : aep D Ω) :
    ⇑(f - h) = fun x => f x - h x := rfl
omit [Qh M] [Qk M] [T3Space M] in
theorem aep.tnw
    (e : Qb (Qe ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (f h : aep D Ω) (hf : tsupport (f : M → ℝ) ⊆ e.target)
    (hh : tsupport (h : M → ℝ) ⊆ e.target) :
    (f - h).eo6 e he ((tsupport_sub f h).trans (union_subset hf hh)) =
      f.eo6 e he hf - h.eo6 e he hh := by
  have hsub : azX e (f - h) = azX e f - azX e h := by
    funext x
    by_cases hx : x ∈ e.source
    · simp only [b9z e _ hx, Pi.sub_apply]
    · simp [azX, indicator_of_notMem hx]
  exact ((f - h).dyM e he
    ((tsupport_sub f h).trans (union_subset hf hh))).toLp_congr
    ((f.dyM e he hf).sub (h.dyM e he hh))
    (Filter.Eventually.of_forall fun x => congrFun hsub x) |>.trans
      ((f.dyM e he hf).toLp_sub (h.dyM e he hh))
theorem tnp
    (e : Qb (Qe ℝ (Fin n)) M)
    (he : Qg (𝓡 n) (𝓡 n) ∞ e e.source)
    (hei : Qg (𝓡 n) (𝓡 n) ∞ e.symm e.target)
    {K : Set M} (hK : Qj K) (hKs : K ⊆ e.target)
    (f : ℕ → aep D Ω) (hf : ∀ k, tsupport (f k : M → ℝ) ⊆ K)
    (hc : CauchySeq (fun k => (f k).eo6 e he ((hf k).trans hKs))) :
    CauchySeq (fun k => aEN D Ω (f k)) := by
  obtain ⟨C, hC, hbound⟩ := tnv
    (D := D) (Ω := Ω) e he hei hK hKs
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (ε / (C + 1)) (div_pos hε (by positivity))
  refine ⟨N, fun i hi j hj => ?_⟩
  have hij := hbound (f i - f j) ((tsupport_sub _ _).trans (union_subset (hf i) (hf j)))
  rw [aep.tnw e he (f i) (f j) ((hf i).trans hKs) ((hf j).trans hKs),
    map_sub, ← dist_eq_norm, ← dist_eq_norm] at hij
  refine hij.trans_lt ?_
  have hd := hN i hi j hj
  have hd0 := dist_nonneg (x := (f i).eo6 e he ((hf i).trans hKs))
    (y := (f j).eo6 e he ((hf j).trans hKs))
  have hpos : 0 < C + 1 := by positivity
  have := (lt_div_iff₀ hpos).mp hd
  nlinarith
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff InnerProductSpace Bundle
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qd M]
  [Qo (Qe ℝ (Fin n)) M] [Qq (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
def aep.a2G (f : aep D Ω) (χ : M → ℝ)
    (hχ : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) : aep D Ω :=
  ⟨fun x => χ x * f x, hχ.mul f.smooth, f.hasCompactSupport.mul_left,
    tsupport_mul_subset_right.trans f.support_subset⟩
@[simp] theorem aep.kTn (f : aep D Ω) (χ : M → ℝ)
    (hχ : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (x : M) :
    f.a2G χ hχ x = χ x * f x := rfl
theorem aep.fGL (f : aep D Ω) (χ : M → ℝ)
    (hχ : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) :
    tsupport (f.a2G χ hχ : M → ℝ) ⊆ tsupport χ :=
  tsupport_mul_subset_left
@[simp] theorem aep.coe_sum {ι : Type*} (s : Finset ι) (f : ι → aep D Ω) :
    ⇑(∑ i ∈ s, f i) = ∑ i ∈ s, ⇑(f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih => simp only [Finset.sum_insert hi, aep.coe_add, ih]; rfl
def n83 (D : aO g) (Ω : Set M) (χ : M → ℝ)
    (hχ : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) :
    aep D Ω →ₗ[ℝ] aep D Ω where
  toFun f := f.a2G χ hχ
  map_add' f h := by
    apply Subtype.ext
    funext x
    exact mul_add _ _ _
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change χ x * (c * f x) = c * (χ x * f x)
    ring
theorem tnf (χ : M → ℝ)
    (hχ : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (f : aep D Ω) (x : M) :
    g.inner x (D.gradient (f.a2G χ hχ) x) (D.gradient (f.a2G χ hχ) x) ≤
      2 * χ x ^ 2 * g.inner x (D.gradient f x) (D.gradient f x) +
      2 * f x ^ 2 * g.inner x (D.gradient χ x) (D.gradient χ x) := by
  let : Bundle.RiemannianBundle (Qu (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hmul := D.biq ((hχ x).mdifferentiableAt (by simp))
    ((f.smooth x).mdifferentiableAt (by simp))
  change inner ℝ (D.gradient (fun y => χ y * f y) x)
    (D.gradient (fun y => χ y * f y) x) ≤ _
  rw [hmul, real_inner_self_eq_norm_sq]
  change ‖χ x • D.gradient f x + f x • D.gradient χ x‖ ^ 2 ≤
    2 * χ x ^ 2 * inner ℝ (D.gradient f x) (D.gradient f x) +
    2 * f x ^ 2 * inner ℝ (D.gradient χ x) (D.gradient χ x)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h := norm_add_le (χ x • D.gradient f x) (f x • D.gradient χ x)
  have hs := sq_le_sq₀ (norm_nonneg (χ x • D.gradient f x + f x • D.gradient χ x))
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr h
  rw [norm_smul, norm_smul] at hs
  have hsum : (‖χ x‖ * ‖D.gradient f x‖ + ‖f x‖ * ‖D.gradient χ x‖) ^ 2 ≤
      2 * (‖χ x‖ * ‖D.gradient f x‖) ^ 2 +
      2 * (‖f x‖ * ‖D.gradient χ x‖) ^ 2 := by
    nlinarith [sq_nonneg (‖χ x‖ * ‖D.gradient f x‖ - ‖f x‖ * ‖D.gradient χ x‖)]
  simpa only [mul_pow, Real.norm_eq_abs, sq_abs, mul_assoc] using hs.trans hsum
variable [Qh M] [Qk M] [T3Space M]
theorem kTo (χ : M → ℝ)
    (hχ : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (hc : Ql χ) :
    ∃ C ≥ 0, ∀ f : aep D Ω, ‖f.a2G χ hχ‖ ≤ C * ‖f‖ := by
  let : Bundle.RiemannianBundle (Qu (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨a, ha⟩ := (hc.mul_right (f := χ)).exists_bound_of_continuous
    (hχ.continuous.mul hχ.continuous)
  obtain ⟨b, hb⟩ := (D.cXZ hc χ).exists_bound_of_continuous
    (D.bsj hχ hχ)
  have ha' (x : M) : χ x ^ 2 ≤ |a| := by
    have := (le_abs_self (χ x * χ x)).trans ((ha x).trans (le_abs_self a))
    simpa only [pow_two] using this
  have hb' (x : M) : g.inner x (D.gradient χ x) (D.gradient χ x) ≤ |b| :=
    (le_abs_self _).trans ((hb x).trans (le_abs_self b))
  let C := 1 + 3 * |a| + 2 * |b|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨Real.sqrt C, Real.sqrt_nonneg C, fun f => ?_⟩
  have hpoint (x : M) :
      f.a2G χ hχ x * f.a2G χ hχ x +
        g.inner x (D.gradient (f.a2G χ hχ) x) (D.gradient (f.a2G χ hχ) x) ≤
      C * (f x * f x + g.inner x (D.gradient f x) (D.gradient f x)) := by
    have hg0 : 0 ≤ g.inner x (D.gradient f x) (D.gradient f x) := by
      change 0 ≤ inner ℝ (D.gradient f x) (D.gradient f x)
      exact real_inner_self_nonneg
    have hval := mul_le_mul_of_nonneg_right (ha' x) (sq_nonneg (f x))
    have oR := tnf χ hχ f x
    have kTp := mul_le_mul_of_nonneg_right (ha' x) hg0
    have kTq := mul_le_mul_of_nonneg_left (hb' x) (sq_nonneg (f x))
    dsimp only [aep.kTn, C]
    nlinarith [mul_nonneg (abs_nonneg a) (sq_nonneg (f x)),
      mul_nonneg (abs_nonneg a) hg0, mul_nonneg (abs_nonneg b) hg0]
  have he : bHM (f.a2G χ hχ) (f.a2G χ hχ) ≤ C * bHM f f := by
    rw [bHM, bHM,
      ← integral_add ((f.a2G χ hχ).integrable_mul _) ((f.a2G χ hχ).e9W _),
      ← integral_add (f.integrable_mul f) (f.e9W f), ← integral_const_mul]
    exact integral_mono
      (((f.a2G χ hχ).integrable_mul _).add ((f.a2G χ hχ).e9W _))
      (((f.integrable_mul f).add (f.e9W f)).const_mul C) hpoint
  rw [← aep.norm_sq, ← aep.norm_sq] at he
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg C) (norm_nonneg f))).mp
  simpa only [mul_pow, Real.sq_sqrt hC] using he
def hD9 (D : aO g) (Ω : Set M) (χ : M → ℝ)
    (hχ : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (hc : Ql χ) :
    aep D Ω →L[ℝ] aep D Ω :=
  (n83 D Ω χ hχ).mkContinuous
    (kTo (D := D) (Ω := Ω) χ hχ hc).choose
    (kTo (D := D) (Ω := Ω) χ hχ hc).choose_spec.2
@[simp] theorem tng (χ : M → ℝ)
    (hχ : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (hc : Ql χ)
    (f : aep D Ω) : hD9 D Ω χ hχ hc f = f.a2G χ hχ := rfl
omit [Qh M] [Qk M] [T3Space M] in
theorem aep.n81 {ι : Type*} [Fintype ι] {K : Set M}
    (ρ : SmoothPartitionOfUnity ι (𝓡 n) M K) (hΩ : Ω ⊆ K)
    (f : aep D Ω) :
    ∑ i, f.a2G (ρ i) (ρ i).contMDiff = f := by
  classical
  apply Subtype.ext
  rw [aep.coe_sum]
  funext x
  simp only [Finset.sum_apply, aep.kTn, ← Finset.sum_mul]
  by_cases hx : x ∈ K
  · have hsum : ∑ i, ρ i x = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx
    rw [hsum, one_mul]
  · have hf : f x = 0 := image_eq_zero_of_notMem_tsupport
      (fun hs => hx (hΩ (f.support_subset hs)))
    simp only [hf, mul_zero]
theorem tnh {ι : Type*} [Fintype ι] {K : Set M}
    (ρ : SmoothPartitionOfUnity ι (𝓡 n) M K) (hΩ : Ω ⊆ K)
    (f : aep D Ω) :
    ∑ i, aEN D Ω (f.a2G (ρ i) (ρ i).contMDiff) = aEN D Ω f := by
  rw [← map_sum, f.n81 ρ hΩ]
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory UniformSpace
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh M] [Qk M] [T3Space M]
  [Qo (Qe ℝ (Fin n)) M] [Qq (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω₁ Ω₂ : Set M}
def hh8 (hΩ : Ω₁ ⊆ Ω₂) : aep D Ω₁ →ₗᵢ[ℝ] aep D Ω₂ where
  toFun f := ⟨f, f.smooth, f.hasCompactSupport, f.support_subset.trans hΩ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl
@[simp] theorem aeZC (hΩ : Ω₁ ⊆ Ω₂) (f : aep D Ω₁) (x : M) :
    hh8 hΩ f x = f x := rfl
def inclusion (hΩ : Ω₁ ⊆ Ω₂) : aeI D Ω₁ →L[ℝ] aeI D Ω₂ :=
  Poincare.Analysis.Dirichlet.completionMap
    (Completion.toComplL.comp (hh8 (D := D) hΩ).toContinuousLinearMap)
@[simp] theorem nZX (hΩ : Ω₁ ⊆ Ω₂) (f : aep D Ω₁) :
    inclusion hΩ (f : aeI D Ω₁) = (hh8 hΩ f : aeI D Ω₂) :=
  Poincare.Analysis.Dirichlet.completionMap_coe _ _
@[simp] theorem tlU (hΩ : Ω₁ ⊆ Ω₂) (u : aeI D Ω₁) :
    ‖inclusion hΩ u‖ = ‖u‖ := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (inclusion hΩ).continuous.norm continuous_norm
  | ih f => simp
def tlV (hΩ : Ω₁ ⊆ Ω₂) : aeI D Ω₁ →ₗᵢ[ℝ] aeI D Ω₂ where
  toLinearMap := (inclusion hΩ).toLinearMap
  norm_map' := tlU hΩ
@[simp] theorem s1d (hΩ : Ω₁ ⊆ Ω₂) (u v : aeI D Ω₁) :
    ⟪inclusion hΩ u, inclusion hΩ v⟫_ℝ = ⟪u, v⟫_ℝ :=
  (tlV hΩ).inner_map_map u v
@[simp] theorem aeZD (hΩ : Ω₁ ⊆ Ω₂) (f : aep D Ω₁) :
    aEN D Ω₂ (hh8 hΩ f) = aEN D Ω₁ f := rfl
@[simp] theorem toL2_inclusion (hΩ : Ω₁ ⊆ Ω₂) (u : aeI D Ω₁) :
    toL2 D Ω₂ (inclusion hΩ u) = toL2 D Ω₁ u := by
  induction u using Completion.induction_on with
  | hp =>
    exact isClosed_eq ((toL2 D Ω₂).continuous.comp (inclusion hΩ).continuous)
      (toL2 D Ω₁).continuous
  | ih f => simp
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory UniformSpace
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh M] [Qk M] [T3Space M]
  [Qo (Qe ℝ (Fin n)) M] [Qq (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
theorem tlW (hΩ : MeasurableSet Ω) (φ : aep D Ω) :
    LpToLpRestrictCLM M ℝ ℝ g.e6 2 Ωᶜ (aEN D Ω φ) = 0 := by
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have hφ : (aEN D Ω φ : M → ℝ) =ᵐ[g.e6] φ := φ.memLp.coeFn_toLp
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ Ωᶜ (aEN D Ω φ),
    ae_restrict_of_ae hφ, ae_restrict_mem hΩ.compl]
    with x hx hval abY
  rw [hx, hval]
  change φ x = 0
  exact image_eq_zero_of_notMem_tsupport (fun h => abY (φ.support_subset h))
theorem tlX (hΩ : MeasurableSet Ω) (u : aeI D Ω) :
    LpToLpRestrictCLM M ℝ ℝ g.e6 2 Ωᶜ (toL2 D Ω u) = 0 := by
  induction u using Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((LpToLpRestrictCLM M ℝ ℝ g.e6 2 Ωᶜ).continuous.comp (toL2 D Ω).continuous)
      continuous_const
  | ih φ => simpa using tlW hΩ φ
theorem toL2_ae_zero_outside (hΩ : MeasurableSet Ω) (u : aeI D Ω) :
    ∀ᵐ x ∂g.e6, x ∉ Ω → toL2 D Ω u x = 0 := by
  have h := (Lp.eq_zero_iff_ae_eq_zero.mp (tlX hΩ u))
  have hres := LpToLpRestrictCLM_coeFn ℝ Ωᶜ (toL2 D Ω u)
  have hz : (toL2 D Ω u : M → ℝ) =ᵐ[g.e6.restrict Ωᶜ] 0 := hres.symm.trans h
  exact (ae_restrict_iff' hΩ.compl).mp hz
def toDomainL2 (D : aO g) (Ω : Set M) :
    aeI D Ω →L[ℝ] Lp ℝ 2 (g.e6.restrict Ω) :=
  (LpToLpRestrictCLM M ℝ ℝ g.e6 2 Ω).comp (toL2 D Ω)
theorem toDomainL2_ae (u : aeI D Ω) :
    (toDomainL2 D Ω u : M → ℝ) =ᵐ[g.e6.restrict Ω] toL2 D Ω u :=
  LpToLpRestrictCLM_coeFn ℝ Ω (toL2 D Ω u)
theorem kSA (hΩ : MeasurableSet Ω) (u : aeI D Ω) :
    ‖toDomainL2 D Ω u‖ = ‖toL2 D Ω u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  rw [eLpNorm_congr_ae (toDomainL2_ae u), ← eLpNorm_indicator_eq_eLpNorm_restrict hΩ]
  apply eLpNorm_congr_ae
  filter_upwards [toL2_ae_zero_outside hΩ u] with x hx
  by_cases hxΩ : x ∈ Ω
  · simp [hxΩ]
  · simp [hxΩ, hx hxΩ]
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory UniformSpace
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.aO.Dirichlet
universe u
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh M] [Qk M] [T3Space M] [Qn M]
  [Qo (Qe ℝ (Fin n)) M] [Qq (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
theorem s1i (u : aeI D Ω) (φ : aep D Ω) :
    ⟪u, (φ : aeI D Ω)⟫_ℝ = ⟪toL2 D Ω u, φ.bZT⟫_ℝ := by
  rw [← tlT φ]
  exact (toL2 D Ω).adjoint_inner_right u φ.bZT
def aep.bSc (φ : aep D Ω) : Lp ℝ 2 g.e6 :=
  aEN D Ω φ - φ.bZT
omit [Qn M] in
theorem aep.s1h (φ : aep D Ω) :
    (φ.bSc : M → ℝ) =ᵐ[g.e6] D.laplacian φ := by
  filter_upwards [Lp.coeFn_sub (aEN D Ω φ) φ.bZT,
    φ.memLp.coeFn_toLp, φ.e9U.coeFn_toLp] with x hsub hφ hΔ
  change (aEN D Ω φ - φ.bZT) x = D.laplacian φ x
  rw [hsub]
  change (aEN D Ω φ) x - φ.bZT x = D.laplacian φ x
  change (aEN D Ω φ) x = φ x at hφ
  change φ.bZT x = φ x - D.laplacian φ x at hΔ
  rw [hφ, hΔ]
  ring
end PoincareMT.aO.Dirichlet
end
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh M] [Qk M] [T3Space M]
  [Qo (Qe ℝ (Fin n)) M]
  [Qq (𝓡 n) ∞ M] [Qn M]
  {g : RiemannianMetric n M}
omit [Qh M] [Qk M] [T3Space M] [Qq (𝓡 n) ∞ M]
  [Qn M] in
private lemma c8E {F : ℝ × M → ℝ}
    (hF : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    {t : ℝ} (ht : 0 < t) (x : M) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (t, x) :=
  hF.contMDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
omit [Qn M] in
theorem n7x (D : aO g)
    {F : ℝ × M → ℝ}
    (hF : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    (alz : ∀ t, 0 < t → ∀ x, Qp (fun s ↦ F (s, x))
      (D.laplacian (fun y ↦ F (t, y)) x) t)
    {s : Set ℝ} (hs : MeasurableSet s) (agR : s ⊆ Ioi 0)
    (μ : Measure ℝ) :
    AEStronglyMeasurable (fun p : ℝ × M ↦ g.inner p.2
      (D.gradient (fun y ↦ F (p.1, y)) p.2)
      (D.gradient (fun y ↦ F (p.1, y)) p.2))
      ((μ.restrict s).prod g.e6) := by
  let q : ℝ → M → ℝ := fun t x ↦ g.inner x
    (D.gradient (fun y ↦ F (t, y)) x) (D.gradient (fun y ↦ F (t, y)) x)
  have hqm : Measurable (fun p : Ioi (0 : ℝ) × M ↦ q p.1 p.2) := by
    apply measurable_uncurry_of_continuous_of_measurable (u := fun t : Ioi (0 : ℝ) ↦ q t)
    · intro x
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (D.enr
        (c8E hF t.property x) (alz t t.property)).continuousAt.comp
          continuous_subtype_val.continuousAt
    · intro t
      have hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ F (t, y)) :=
        fun x ↦ (c8E hF t.property x).comp x
          (contMDiffAt_const.prodMk contMDiffAt_id)
      exact (D.bsj hf hf).measurable
  let τ : ℝ → ℝ := (Ioi 0).piecewise id (fun _ ↦ 1)
  have hτ : Measurable τ := measurable_id.piecewise measurableSet_Ioi measurable_const
  have bOD (t : ℝ) : 0 < τ t := by
    by_cases ht : 0 < t
    · simp [τ, ht]
    · simp [τ, ht]
  let σ : ℝ → Ioi (0 : ℝ) := fun t ↦ ⟨τ t, bOD t⟩
  have hσ : Measurable σ := hτ.subtype_mk
  have hm : StronglyMeasurable (fun p : ℝ × M ↦ q (σ p.1) p.2) :=
    (hqm.comp ((hσ.comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  apply hm.aestronglyMeasurable.congr
  have hp : ∀ᵐ p : ℝ × M ∂(μ.restrict s).prod g.e6, p.1 ∈ s :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hs)
  filter_upwards [hp] with p hp
  simp only [σ, τ, piecewise, agR hp, if_true, id_eq]
  rfl
theorem kSr (D : aO g)
    {F : ℝ × M → ℝ}
    (hF : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    (hFc : Qi F (Ici 0 ×ˢ univ))
    (alz : ∀ t, 0 < t → ∀ x, Qp (fun s ↦ F (s, x))
      (D.laplacian (fun y ↦ F (t, y)) x) t)
    {η : M → ℝ} (hη : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ η)
    (hηc : Ql η) {b : ℝ} (hb : 0 < b) :
    Integrable (fun p : ℝ × M ↦ η p.2 ^ 2 * g.inner p.2
      (D.gradient (fun y ↦ F (p.1, y)) p.2)
      (D.gradient (fun y ↦ F (p.1, y)) p.2))
      ((volume.restrict (Ioc 0 b)).prod g.e6) := by
  have hm := ((hη.continuous.comp continuous_snd).pow 2).aestronglyMeasurable.mul
    (D.n7x hF alz (s := Ioc 0 b) measurableSet_Ioc
      (fun _ ht ↦ ht.1) volume)
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hf : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y ↦ F (t, y)) :=
      fun x ↦ (c8E hF ht.1 x).comp x
        (contMDiffAt_const.prodMk contMDiffAt_id)
    exact ((hη.continuous.pow 2).mul (D.bsj hf hf)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hηc.isCompact (by
        intro x hx
        by_contra h
        exact hx (by simp [image_eq_zero_of_notMem_tsupport h])))
  · have hi := (D.n7y hF hFc alz hη hηc hb).1.1
    apply hi.congr
    filter_upwards [] with t
    apply integral_congr_ae
    filter_upwards [] with x
    symm
    apply Real.norm_of_nonneg
    apply mul_nonneg (sq_nonneg _)
    by_cases hv : D.gradient (fun y ↦ F (t, y)) x = 0
    · simp [hv]
    · exact (g.pos x _ hv).le
theorem thJ (D : aO g)
    {F : ℝ × M → ℝ}
    (hF : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ))
    (hFc : Qi F (Ici 0 ×ˢ univ))
    (alz : ∀ t, 0 < t → ∀ x, Qp (fun s ↦ F (s, x))
      (D.laplacian (fun y ↦ F (t, y)) x) t)
    {η : M → ℝ} (hη : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ η)
    (hηc : Ql η) {b : ℝ} (hb : 0 < b) :
    (∫ p : ℝ × M, η p.2 ^ 2 * g.inner p.2
      (D.gradient (fun y ↦ F (p.1, y)) p.2)
      (D.gradient (fun y ↦ F (p.1, y)) p.2)
      ∂((volume.restrict (Ioc 0 b)).prod g.e6)) =
    ∫ t in 0..b, ∫ x, η x ^ 2 * g.inner x
      (D.gradient (fun y ↦ F (t, y)) x)
      (D.gradient (fun y ↦ F (t, y)) x) ∂g.e6 := by
  rw [integral_prod _ (D.kSr hF hFc alz hη hηc hb),
    intervalIntegral.integral_of_le hb.le]
end PoincareMT.aO
end
section
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qd M]
  [Qh M] [Qk M] [T3Space M]
  [Qo (Qe ℝ (Fin n)) M]
  [Qq (𝓡 n) ∞ M] [Qn M]
  {g : RiemannianMetric n M}
theorem thb (D : aO g)
    {u ξ : ℝ × M → ℝ} {a b : ℝ} (hab : a ≤ b)
    {U : Set ℝ} (hU : IsOpen U) (fGz : Ioo a b ⊆ U)
    (hu : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ u (U ×ˢ univ))
    (hξ : Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ ξ (U ×ˢ univ))
    (huc : Qi u (Icc a b ×ˢ univ))
    (hξc : Qi ξ (Icc a b ×ˢ univ))
    (hu0 : ∀ t ∈ Ioo a b, ∀ x, 0 ≤ u (t, x))
    (hsub : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun s ↦ u (s, x)) t ≤ D.laplacian (fun y ↦ u (t, y)) x)
    (aiL : ∀ t ∈ Ioo a b, ∀ x, deriv (fun s ↦ ξ (s, x)) t +
      g.inner x (D.gradient (fun y ↦ ξ (t, y)) x)
        (D.gradient (fun y ↦ ξ (t, y)) x) ≤ 0)
    {η : M → ℝ} (hη : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ η)
    (hηc : Ql η) :
    (∫ x, η x ^ 2 * Real.exp (ξ (b, x)) * u (b, x) ^ 2 ∂g.e6) ≤
      (∫ x, η x ^ 2 * Real.exp (ξ (a, x)) * u (a, x) ^ 2 ∂g.e6) +
      4 * ∫ t in a..b, ∫ x, Real.exp (ξ (t, x)) * u (t, x) ^ 2 *
        g.inner x (D.gradient η x) (D.gradient η x) ∂g.e6 := by
  let E : ℝ → ℝ := fun t ↦ ∫ x, η x ^ 2 * Real.exp (ξ (t, x)) * u (t, x) ^ 2
    ∂g.e6
  let W : ℝ → ℝ := fun t ↦ ∫ x, Real.exp (ξ (t, x)) * u (t, x) ^ 2 *
    g.inner x (D.gradient η x) (D.gradient η x) ∂g.e6
  let E' : ℝ → ℝ := fun t ↦ ∫ x, η x ^ 2 * Real.exp (ξ (t, x)) *
    (2 * u (t, x) * deriv (fun s ↦ u (s, x)) t +
      u (t, x) ^ 2 * deriv (fun s ↦ ξ (s, x)) t) ∂g.e6
  have hug (t : ℝ) (ht : t ∈ U) (x : M) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ u (t, x) :=
    hu.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have hξg (t : ℝ) (ht : t ∈ U) (x : M) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ ξ (t, x) :=
    hξ.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have hEc : Qi E (Icc a b) := by
    apply continuousOn_integral_of_compact_support hηc.isCompact
    · exact (((hη.continuous.comp continuous_snd).pow 2).continuousOn.mul
        (Real.continuous_exp.comp_continuousOn hξc)).mul (huc.pow 2)
    · intro t x _ hx
      simp [image_eq_zero_of_notMem_tsupport hx]
  have hWc : Qi W (Icc a b) := by
    apply continuousOn_integral_of_compact_support hηc.isCompact
    · exact ((Real.continuous_exp.comp_continuousOn hξc).mul (huc.pow 2)).mul
        ((D.bsj hη hη).comp continuous_snd).continuousOn
    · intro t x _ hx
      simp [D.bVB hx]
  have hdc : Qi (fun p : ℝ × M ↦ η p.2 ^ 2 * Real.exp (ξ p) *
      (2 * u p * deriv (fun s ↦ u (s, p.2)) p.1 +
        u p ^ 2 * deriv (fun s ↦ ξ (s, p.2)) p.1)) (U ×ˢ univ) := by
    intro p hp
    exact (((((hη.continuous.continuousAt.comp continuousAt_snd).pow 2).mul
      (Real.continuous_exp.continuousAt.comp (hξg p.1 hp.1 p.2).continuousAt))).mul
        ((((hug p.1 hp.1 p.2).continuousAt.const_mul 2).mul
          (Poincare.Manifold.cNZ (hug p.1 hp.1 p.2)).continuousAt).add
        (((hug p.1 hp.1 p.2).continuousAt.pow 2).mul
          (Poincare.Manifold.cNZ (hξg p.1 hp.1 p.2)).continuousAt))).continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ U) : Qp E (E' t) t := by
    apply Poincare.acI.n7u hU
      (F := fun t x ↦ η x ^ 2 * Real.exp (ξ (t, x)) * u (t, x) ^ 2)
      (G := fun t x ↦ η x ^ 2 * Real.exp (ξ (t, x)) *
        (2 * u (t, x) * deriv (fun s ↦ u (s, x)) t +
          u (t, x) ^ 2 * deriv (fun s ↦ ξ (s, x)) t))
      ?_ hdc hηc.isCompact ?_ ?_ ?_ ht
    · exact (((hη.continuous.comp continuous_snd).pow 2).continuousOn.mul
        (Real.continuous_exp.comp_continuousOn hξ.continuousOn)).mul (hu.continuousOn.pow 2)
    · intro t ht x hx
      simp [image_eq_zero_of_notMem_tsupport hx]
    · intro t ht x hx
      simp [image_eq_zero_of_notMem_tsupport hx]
    · intro t ht x
      have hu' := ((hug t ht x).comp t (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt (by simp)
      have hξ' := ((hξg t ht x).comp t (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt (by simp)
      convert! ((hξ'.hasDerivAt.exp.const_mul (η x ^ 2)).mul (hu'.hasDerivAt.pow 2)) using 1
      simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one,
        Function.comp_def, id_eq, Pi.pow_apply]
      ring
  have hi := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hEc
    (fun t ht ↦ (hd t (fGz ht)).hasDerivWithinAt)
    ((hWc.const_mul 4).integrableOn_Icc) (fun t ht ↦ ?_)
  · rw [intervalIntegral.integral_const_mul] at hi
    change E b ≤ E a + 4 * ∫ t in a..b, W t
    linarith
  · exact D.thf hη hηc
      (fun x ↦ (hug t (fGz ht) x).comp x (contMDiffAt_const.prodMk contMDiffAt_id))
      (fun x ↦ (hξg t (fGz ht) x).comp x (contMDiffAt_const.prodMk contMDiffAt_id))
      (continuous_iff_continuousAt.mpr (fun x ↦
        (Poincare.Manifold.cNZ (hug t (fGz ht) x)).continuousAt.comp
          (continuousAt_const.prodMk continuousAt_id)))
      (continuous_iff_continuousAt.mpr (fun x ↦
        (Poincare.Manifold.cNZ (hξg t (fGz ht) x)).continuousAt.comp
          (continuousAt_const.prodMk continuousAt_id)))
      (hu0 t ht) (hsub t ht) (aiL t ht)
end PoincareMT.aO
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aO
variable {n : ℕ} {M : Type u} [Qd M]
  [Qh M] [Qk M] [T3Space M]
  [Qo (Qe ℝ (Fin n)) M] [Qq (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
private lemma tjy
    {φ U V : M → ℝ} (hφ : Qr φ) (hφc : Ql φ)
    (hU : Qi U (tsupport φ)) (hV : Qi V (tsupport φ)) {δ : ℝ}
    (hUV : ∀ x ∈ tsupport φ, ‖U x - V x‖ ≤ δ) :
    ‖(∫ x, φ x * U x ∂g.e6) -
      (∫ x, φ x * V x ∂g.e6)‖ ≤
      δ * ∫ x, ‖φ x‖ ∂g.e6 := by
  have hφi := hφ.integrable_of_hasCompactSupport (μ := g.e6) hφc
  have hφU : Integrable (fun x => φ x * U x) g.e6 :=
    ((hφ.continuousOn.mul hU).integrableOn_compact hφc).integrable_of_forall_notMem_eq_zero
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  have hφV : Integrable (fun x => φ x * V x) g.e6 :=
    ((hφ.continuousOn.mul hV).integrableOn_compact hφc).integrable_of_forall_notMem_eq_zero
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
  rw [← integral_sub hφU hφV]
  calc
    _ ≤ ∫ x, δ * ‖φ x‖ ∂g.e6 := by
      apply norm_integral_le_of_norm_le (hφi.norm.const_mul δ)
      filter_upwards [] with x
      by_cases hx : x ∈ tsupport φ
      · rw [← mul_sub, norm_mul]
        exact (mul_le_mul_of_nonneg_left (hUV x hx) (norm_nonneg _)).trans_eq
          (mul_comm _ _)
      · simp [image_eq_zero_of_notMem_tsupport hx]
    _ = _ := integral_const_mul _ _
theorem n79
    {F : ℕ → ℝ × M → ℝ} {U : ℝ × M → ℝ} {s : Set ℝ}
    {φ : M → ℝ} (hφ : Qr φ) (hφc : Ql φ)
    (hF : ∀ᶠ j in atTop, ∀ t ∈ s, Qi (fun x => F j (t, x)) (tsupport φ))
    (hU : ∀ t ∈ s, Qi (fun x => U (t, x)) (tsupport φ))
    (hlim : TendstoUniformlyOn F U atTop (s ×ˢ tsupport φ)) :
    TendstoUniformlyOn (fun j t => ∫ x, φ x * F j (t, x) ∂g.e6)
      (fun t => ∫ x, φ x * U (t, x) ∂g.e6) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
  intro ε hε
  let C := ∫ x, ‖φ x‖ ∂g.e6
  have hC : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
  have hδ : 0 < ε / (C + 1) := div_pos hε (by positivity)
  filter_upwards [hlim (ε / (C + 1)) hδ, hF] with j hj hFj
  intro t ht
  rw [dist_comm, dist_eq_norm]
  have hb := tjy (g := g) hφ hφc
    (hFj t ht) (hU t ht) (fun x hx => by
      simpa only [dist_eq_norm, norm_sub_rev] using (hj (t, x) ⟨ht, hx⟩).le)
  have heq : ε / (C + 1) * (C + 1) = ε := div_mul_cancel₀ ε (by positivity)
  exact hb.trans_lt (by change ε / (C + 1) * C < ε; nlinarith)
theorem tjz [Qn M]
    (D : aO g) {F : ℕ → ℝ × M → ℝ} {U : ℝ × M → ℝ}
    {Ω : ℕ → Set M} (hΩ : ∀ j, IsOpen (Ω j))
    (hF : ∀ j, Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (F j) (Ioi 0 ×ˢ Ω j))
    {φ : M → ℝ} (hφ : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hφc : Ql φ) (hφΩ : ∀ᶠ j in atTop, tsupport φ ⊆ Ω j)
    {s : Set ℝ} (hs : IsOpen s) (hs0 : s ⊆ Ioi 0)
    (hU : ∀ t ∈ s, Qi (fun x => U (t, x)) (tsupport φ))
    (hlim : TendstoUniformlyOn F U atTop (s ×ˢ tsupport φ))
    (alz : ∀ᶠ j in atTop, ∀ t ∈ s, ∀ x ∈ tsupport φ,
      Qp (fun r => F j (r, x)) (D.laplacian (fun y => F j (t, y)) x) t)
    {t : ℝ} (ht : t ∈ s) :
    Qp (fun r => ∫ x, φ x * U (r, x) ∂g.e6)
      (∫ x, U (t, x) * D.laplacian φ x ∂g.e6) t := by
  have hFc : ∀ᶠ j in atTop, ∀ r ∈ s,
      Qi (fun x => F j (r, x)) (tsupport φ) := by
    filter_upwards [hφΩ] with j hj
    intro r hr
    exact (hF j).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx => ⟨hs0 hr, hj hx⟩)
  have hl := n79 (g := g) hφ.continuous hφc hFc hU hlim
  have hr := n79 (g := g) (D.bir hφ)
    (D.cGg hφc)
    (hFc.mono (fun j hj r hr => (hj r hr).mono (D.cyq φ)))
    (fun r hr => (hU r hr).mono (D.cyq φ))
    (hlim.mono (prod_mono Subset.rfl (D.cyq φ)))
  simp_rw [mul_comm (D.laplacian φ _) (F _ _), mul_comm (D.laplacian φ _) (U _)] at hr
  apply hasDerivAt_of_tendstoUniformlyOn hs hr ?_ (fun r hr => hl.tendsto_at hr) ht
  filter_upwards [alz, hφΩ] with j hj hφj
  intro r hr
  exact D.tjB (hΩ j) (hF j) hφ hφc hφj
    (hs0 hr) (hj r hr)
theorem n74 [Qn M]
    (D : aO g) {Ω : ℕ → Set M} (hΩ : ∀ j, IsOpen (Ω j))
    (hmono : Monotone Ω) (hcover : ⋃ j, Ω j = univ)
    {F : ℕ → ℝ × M → ℝ} {U : ℝ × M → ℝ}
    (hF : ∀ j, Qg (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (F j) (Ioi 0 ×ˢ Ω j))
    (alz : ∀ j t, 0 < t → ∀ x ∈ Ω j,
      Qp (fun r => F j (r, x)) (D.laplacian (fun y => F j (t, y)) x) t)
    (hlim : TendstoLocallyUniformlyOn F U atTop (Ioi 0 ×ˢ univ))
    {φ : M → ℝ} (hφ : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ)
    (hφc : Ql φ) {t : ℝ} (ht : 0 < t) :
    Qp (fun r => ∫ x, φ x * U (r, x) ∂g.e6)
      (∫ x, U (t, x) * D.laplacian φ x ∂g.e6) t := by
  obtain ⟨N, hN⟩ := hφc.isCompact.elim_directed_cover Ω hΩ
    (by rw [hcover]; exact subset_univ _) hmono.directed_le
  have hφΩ : ∀ᶠ j in atTop, tsupport φ ⊆ Ω j :=
    eventually_atTop.mpr ⟨N, fun j hj => hN.trans (hmono hj)⟩
  have hc : Qj (Icc (t / 2) (t + 1) ×ˢ tsupport φ) := isCompact_Icc.prod hφc
  have hpos : Icc (t / 2) (t + 1) ⊆ Ioi (0 : ℝ) := by
    intro r hr
    change 0 < r
    linarith [hr.1]
  have hl := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).mp
    (hlim.mono (prod_mono hpos (subset_univ _)))
  have hFc : ∀ᶠ j in atTop, Qi (F j) (Icc (t / 2) (t + 1) ×ˢ tsupport φ) := by
    filter_upwards [hφΩ] with j hj
    exact (hF j).continuousOn.mono (prod_mono hpos hj)
  have hUc := hl.continuousOn hFc.frequently
  apply D.tjz hΩ hF hφ hφc hφΩ
    isOpen_Ioo (Ioo_subset_Icc_self.trans hpos) ?_
    (hl.mono (prod_mono Ioo_subset_Icc_self Subset.rfl)) ?_ (by constructor <;> linarith)
  · intro r hr
    exact hUc.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx => ⟨Ioo_subset_Icc_self hr, hx⟩)
  · filter_upwards [hφΩ] with j hj
    intro r hr x hx
    exact alz j r (hpos (Ioo_subset_Icc_self hr)) x (hj hx)
end PoincareMT.aO
end
section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal
namespace PoincareMT.aO
variable {n : ℕ} {M : Type*} [Qd M] [T3Space M]
  [Qh M] [Qk M] [SecondCountableTopology M]
  [Qo (Qe ℝ (Fin n)) M] [Qq (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem tyv
    (D : aO g) {l φ : M → ℝ} (hl : Qr l)
    (hlocal : ∀ a : M, ∃ O : Set (Qe ℝ (Fin n)),
      IsOpen O ∧ (chartAt (Qe ℝ (Fin n)) a) a ∈ O ∧
      O ⊆ (chartAt (Qe ℝ (Fin n)) a).target ∧
      ∃ C : ℝ≥0, LipschitzOnWith C
        (l ∘ (chartAt (Qe ℝ (Fin n)) a).symm) O)
    (hφ : Qm (𝓡 n) 𝓘(ℝ, ℝ) ∞ φ) (hc : Ql φ) :
    Integrable (fun x => Real.exp (-l x) *
      g.inner x (D.gradient l x) (D.gradient φ x)) g.e6 ∧
    (∫ x, Real.exp (-l x) * D.laplacian φ x ∂g.e6) =
      ∫ x, Real.exp (-l x) * g.inner x (D.gradient l x) (D.gradient φ x)
        ∂g.e6 := by
  let : Qf M := ChartedSpace.locallyCompactSpace (Qe ℝ (Fin n)) M
  let : SigmaCompactSpace M := inferInstance
  have hF : Qv ℝ ∞ (fun s : ℝ => Real.exp (-s)) := Real.contDiff_exp.comp contDiff_neg
  have hcomp := tye (hF.of_le (by simp)).locallyLipschitz hlocal
  have hcont : Qr (fun x => Real.exp (-l x)) := hl.neg.rexp
  obtain ⟨hi, heq⟩ := D.kVs hcont hcomp hφ hc
  have hp : (fun x => mvfderiv (𝓡 n) (fun y => Real.exp (-l y)) x (D.gradient φ x)) =ᵐ[g.e6]
      (fun x => -(Real.exp (-l x) * g.inner x (D.gradient l x) (D.gradient φ x))) := by
    filter_upwards [g.tyd hlocal] with x hx
    have hd : deriv (fun s : ℝ => Real.exp (-s)) (l x) = -Real.exp (-l x) := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_exp (-l x)).comp (l x) (hasDerivAt_id (l x)).neg).deriv
    rw [← D.aha]
    have oR := D.cx0 hx (hF.differentiable (by simp) (l x))
    simp only [Function.comp_def] at oR
    rw [oR, hd]
    simp only [map_smul, smul_apply, smul_eq_mul, neg_mul]
  have hi' := (hi.congr hp).neg
  have hi'' : Integrable (fun x => -(-(Real.exp (-l x) *
      g.inner x (D.gradient l x) (D.gradient φ x)))) g.e6 := hi'
  refine ⟨by simpa only [neg_neg] using hi'', ?_⟩
  rw [heq, integral_congr_ae hp, integral_neg, neg_neg]
end PoincareMT.aO
end
end
section
attribute [local instance] PoincareMT.ald.l6 PoincareMT.ald.w5 PoincareMT.ald.aaG PoincareMT.ald.p9
set_option backward.isDefEq.respectTransparency false
open Bundle
open scoped Manifold ContDiff Bundle Topology
open PoincareMT
namespace Poincare.l9.Realization
variable {n : ℕ} {X : Type*} [Qd X]
noncomputable def zpx (A : apE n X) :
    letI := aHZ A
    letI := bUu A
    letI := b7f A
    letI := cvK A
    ContMDiffRiemannianMetric (gI n) ∞ (Qe ℝ (Fin n))
      (fun p ↦ bDE A p) :=
  letI := aHZ A
  letI := bUu A
  letI := b7f A
  letI := cvK A
  {
    inner := dGy A
    symm := qkX A
    pos := mnM A
    isVonNBounded := fun p ↦ iie (dGy A p)
      (mnM A p)
    contMDiff := qkY A
  }
noncomputable def bYd [T2Space X] [SecondCountableTopology X]
    (A : apE n X) : ald n X A.time A.interval where
  chartedSpace := aHZ A
  isManifold := cKK A
  t2Space := inferInstance
  t3Space := qkZ A
  abd := inferInstance
  bdJ := j4y A
  ct9 := A.ct9
  aBy := zpy A
  ajt := ezk A
  b1a := qk0 A
  ajt_normalized := qk1 A
  gNb := bUu A
  gNc := b7f A
  gNd := cvK A
  gNe := drK A
  dR9 := qk2 A
  aou := iGl A
  cRj := zpz A
  bIL := zpA A
  eON := zpB A
  b5W := zpC A
  metric := zpx A
end Poincare.l9.Realization
end
section
open Poincare.Manifold.kG.Plane
open Set
open scoped ContDiff
namespace PoincareMT.M25.abJ
variable {E : Type*} [Qa E] [Qc ℝ E]
private theorem rUF {n : ℕ} (i : Fin (n + 1)) :
    (finRotate (n + 3)).symm i.castSucc.succ = i.castSucc.castSucc ∧
      finRotate (n + 3) i.castSucc.succ = i.succ.succ := by
  constructor
  · apply (finRotate (n + 3)).injective
    rw [Equiv.apply_symm_apply]
    exact (finRotate_of_lt i.castSucc.isLt).symm
  · have hi : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
    rw [hi]
    exact finRotate_of_lt i.succ.isLt
private theorem adl7 {n : ℕ} {p : Polygon E (n + 3)}
    (hp : aq8 p) (A B : E)
    (hf : ∀ v, p v ∈ segment ℝ A B) (i : Fin (n + 1)) :
    p i.castSucc.succ ∈ segment ℝ
      (p ((finRotate (n + 3)).symm i.castSucc.succ))
      (p (finRotate (n + 3) i.castSucc.succ)) := by
  obtain ⟨hpred, hsucc⟩ := rUF i
  rw [hpred, hsucc]
  simp only [segment_eq_image_lineMap ℝ] at hf
  obtain ⟨a, _, ha⟩ := hf i.castSucc.castSucc
  obtain ⟨b, _, hb⟩ := hf i.castSucc.succ
  obtain ⟨c, _, hc⟩ := hf i.succ.succ
  have hcases : b ∈ segment ℝ a c ∨ a ∈ segment ℝ b c ∨ c ∈ segment ℝ a b := by
    simp only [segment_eq_Icc', mem_Icc]
    rcases le_total a b with hab | hba <;>
      rcases le_total b c with hbc | hcb <;>
      rcases le_total a c with hac | hca <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, *]
    all_goals first | tauto | exact Or.inl ⟨by linarith, by linarith⟩
  have himage (x y z : ℝ) (hz : z ∈ segment ℝ x y) :
      AffineMap.lineMap A B z ∈ segment ℝ
        (AffineMap.lineMap A B x) (AffineMap.lineMap A B y) := by
    rw [← image_segment]
    exact mem_image_of_mem _ hz
  rcases hcases with h | h | h
  · simpa only [ha, hb, hc] using himage a c b h
  · have he : p i.castSucc.castSucc ∈ p.edgeSet ℝ i.succ.castSucc := by
      rw [aCK]
      have hmid : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
      rw [hmid]
      simpa only [ha, hb, hc] using himage b c a h
    rcases (hp.aVV _ _).mp he with h | h <;>
      have hv := congrArg Fin.val h <;>
      simp only [Fin.val_castSucc, Fin.val_succ] at hv <;> omega
  · have he : p i.succ.succ ∈ p.edgeSet ℝ i.castSucc.castSucc := by
      rw [aCK]
      simpa only [ha, hb, hc] using himage a b c h
    rcases (hp.aVV _ _).mp he with h | h <;>
      have hv := congrArg Fin.val h <;>
      simp only [Fin.val_castSucc, Fin.val_succ] at hv <;> omega
private theorem adl8 {n : ℕ} (p : Polygon E (n + 3))
    (A B : E) (hf : ∀ v, p v ∈ segment ℝ A B) (k : Fin (n + 3))
    {u : ℝ} (hu : u ∈ Icc 0 1) :
    ∀ v, bry p k u v ∈ segment ℝ A B := by
  intro v
  by_cases hv : v = k
  · subst v
    rw [bry, eYJ]
    exact (convex_segment A B).lineMap_mem (hf k)
      ((convex_segment A B).midpoint_mem (hf _) (hf _)) hu
  · simpa only [bry, deU _ _ _ hv] using hf v
private theorem adl9 {n : ℕ} (p : Polygon E (n + 3))
    (i j : Fin (n + 1))
    (hc : i.castSucc.succ = j.castSucc.succ ∨
      (j.castSucc.succ ≠ i.castSucc.succ ∧
        j.castSucc.succ ≠ (finRotate (n + 3)).symm i.castSucc.succ ∧
        j.castSucc.succ ≠ finRotate (n + 3) i.castSucc.succ))
    (hs : p i.castSucc.succ ∈ segment ℝ
      (p ((finRotate (n + 3)).symm i.castSucc.succ))
      (p (finRotate (n + 3) i.castSucc.succ)))
    {u : ℝ} (hu : u ∈ Icc 0 1) :
    bry p j.castSucc.succ u i.castSucc.succ ∈ segment ℝ
      (bry p j.castSucc.succ u
        ((finRotate (n + 3)).symm i.castSucc.succ))
      (bry p j.castSucc.succ u
        (finRotate (n + 3) i.castSucc.succ)) := by
  rcases hc with heq | ⟨hne, hp, hn⟩
  · rw [← heq]
    obtain ⟨hpred, hsucc⟩ := rUF i
    have hp : (finRotate (n + 3)).symm i.castSucc.succ ≠ i.castSucc.succ := by
      rw [hpred]
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_succ, Fin.val_castSucc] at hv
      omega
    have hn : finRotate (n + 3) i.castSucc.succ ≠ i.castSucc.succ := by
      rw [hsucc]
      intro h
      have hv := congrArg Fin.val h
      simp only [Fin.val_succ, Fin.val_castSucc] at hv
      omega
    simp only [bry, deU _ _ _ hp,
      deU _ _ _ hn, eYJ]
    exact (convex_segment _ _).lineMap_mem hs (midpoint_mem_segment _ _) hu
  · simpa only [bry, deU _ _ _ hne.symm,
      deU _ _ _ hp.symm,
      deU _ _ _ hn.symm] using hs
theorem adma
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 2) {n : ℕ}
    (A B : E) (X : E →ₗ[ℝ] ℝ) (hAB : X A < X B)
    (p : ℝ → Polygon E (n + 3))
    (diN : ∀ v, Qv ℝ ∞ (fun t => p t v))
    (cXu : ∀ t, aq8 (p t) ∧ p t 0 = A ∧
      p t (Fin.last (n + 2)) = B ∧ ∀ v, v ≠ 0 → v ≠ Fin.last (n + 2) →
        X A < X (p t v) ∧ X (p t v) < X B)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4)
    (hflat : ∀ t, t ∈ Ioo (-ε) ε ∪ Ioo (1 - ε) (1 + ε) →
      ∀ v, p t v ∈ segment ℝ A B) :
    ∃ N : ℕ, 0 < N ∧ ∃ c : Fin N → Fin (n + 1), ∃ ρ ν : ℝ,
      0 < ρ ∧ ρ < min (1 / (32 * (N : ℝ))) (ε / 8) ∧ 0 < ν ∧ ν < ε / 8 ∧
      (∀ i j : Fin N, i.val + 1 = j.val →
        (c i).castSucc.succ = (c j).castSucc.succ ∨
        ((c j).castSucc.succ ≠ (c i).castSucc.succ ∧
          (c j).castSucc.succ ≠ (finRotate (n + 3)).symm (c i).castSucc.succ ∧
          (c j).castSucc.succ ≠ finRotate (n + 3) (c i).castSucc.succ)) ∧
      ∃ F : ℝ × ℝ → Polygon E (n + 3),
        (∀ v, Qv ℝ ∞ (fun z => F z v)) ∧
        (∀ s t, aq8 (F (s, t)) ∧ F (s, t) 0 = A ∧
          F (s, t) (Fin.last (n + 2)) = B ∧
          ∀ v, v ≠ 0 → v ≠ Fin.last (n + 2) →
            X A < X (F (s, t) v) ∧ X (F (s, t) v) < X B) ∧
        (∀ s t, s ≤ 0 → F (s, t) = p t) ∧
        (∀ s t, 1 ≤ s → F (s, t) = F (1, t)) ∧
        (∀ s t, t ≤ ν ∨ 1 - ν ≤ t → F (s, t) = p t) ∧
        (∀ s t, t ∈ Ioo (-ε) ε ∪ Ioo (1 - ε) (1 + ε) →
          ∀ v, F (s, t) v ∈ segment ℝ A B) ∧
        ∀ i : Fin N, ∀ t ∈ Ioo ((i.val : ℝ) / N - ρ) (((i.val : ℝ) + 1) / N + ρ),
          F (1, t) (c i).castSucc.succ ∈ segment ℝ
            (F (1, t) ((finRotate (n + 3)).symm (c i).castSucc.succ))
            (F (1, t) (finRotate (n + 3) (c i).castSucc.succ)) := by
  classical
  let Good (q : Polygon E (n + 3)) : Prop := aq8 q ∧ q 0 = A ∧
    q (Fin.last (n + 2)) = B ∧ ∀ v, v ≠ 0 → v ≠ Fin.last (n + 2) →
      X A < X (q v) ∧ X (q v) < X B
  let Flat (q : Polygon E (n + 3)) : Prop := ∀ v, q v ∈ segment ℝ A B
  let i7d (q : Polygon E (n + 3)) (i : Fin (n + 1)) : Prop :=
    q i.castSucc.succ ∈ segment ℝ (q ((finRotate (n + 3)).symm i.castSucc.succ))
      (q (finRotate (n + 3) i.castSucc.succ))
  let R (i j : Fin (n + 1)) : Prop := i.castSucc.succ = j.castSucc.succ ∨
    (j.castSucc.succ ≠ i.castSucc.succ ∧
      j.castSucc.succ ≠ (finRotate (n + 3)).symm i.castSucc.succ ∧
      j.castSucc.succ ≠ finRotate (n + 3) i.castSucc.succ)
  let U (i : Fin (n + 1)) : Set ℝ := {t | bde (p t) i.castSucc.succ}
  have hU (i : Fin (n + 1)) : IsOpen (U i) := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact (cXu t).1.rUC i.castSucc.succ ht
      (fun v => (diN v).continuous.continuousAt)
  have hcover : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, ∃ j, R i j ∧ t ∈ U j := by
    intro t _ i
    by_cases hi : bde (p t) i.castSucc.succ
    · exact ⟨i, Or.inl rfl, hi⟩
    · have hil : i.castSucc.succ ≠ Fin.last (n + 2) := by
        intro hh
        have hv := congrArg Fin.val hh
        simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hv
        omega
      obtain ⟨k, hk, hkp, hkn⟩ := (cXu t).1.rUB
        hdim X (by simpa only [(cXu t).2.1, (cXu t).2.2.1] using hAB)
        (by simpa only [(cXu t).2.1, (cXu t).2.2.1] using (cXu t).2.2.2)
        i.castSucc.succ (Fin.succ_ne_zero _) hil hi
      have hk0 : 0 < k.val := Fin.pos_iff_ne_zero.mpr hk.1
      have hkl : k.val < n + 2 := Fin.lt_last_iff_ne_last.mpr hk.2.1
      let j : Fin (n + 1) := ⟨k.val - 1, by omega⟩
      have hj : j.castSucc.succ = k := Fin.ext (by dsimp [j]; omega)
      refine ⟨j, Or.inr ?_, ?_⟩
      · rw [hj]
        exact ⟨fun hh => hi (hh ▸ hk), hkp, hkn⟩
      · change bde (p t) j.castSucc.succ
        rwa [hj]
  obtain ⟨N, hN, c, gNN, lV⟩ := admb U R hU hcover
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  let h : ℝ := 1 / N
  have hh : 0 < h := one_div_pos.mpr hNR
  let ρ : ℝ := min (h / 32) (ε / 8) / 2
  have hm : 0 < min (h / 32) (ε / 8) := lt_min (by positivity) (by positivity)
  have hρ : 0 < ρ := half_pos hm
  have hρh : ρ < h / 32 := (half_lt_self hm).trans_le (min_le_left _ _)
  have hρε : ρ < ε / 8 := (half_lt_self hm).trans_le (min_le_right _ _)
  let ν : ℝ := ε / 32
  have hν : 0 < ν := by dsimp [ν]; positivity
  have hνε : ν < ε / 8 := by dsimp [ν]; linarith
  have afCA : 2 * ν < ε := by dsimp [ν]; linarith
  obtain ⟨β, hβs, hβb, fHf, dos⟩ :=
    fqN (2 * ν) (1 - 2 * ν) hν
  have eef (t : ℝ) (ht : t ≤ ν ∨ 1 - ν ≤ t) : β t = 0 := by
    apply dos t
    rcases ht with ht | ht
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  let a (i : Fin N) : ℝ := i.val / N
  let b (i : Fin N) : ℝ := (i.val + 1) / N
  let O (i : Fin N) := Ioo (a i - 4 * ρ) (b i + 4 * ρ)
  let W (i : Fin N) := Ioo (a i - ρ) (b i + ρ)
  let C := Ioo (-ε) ε ∪ Ioo (1 - ε) (1 + ε)
  have hab (i : Fin N) : a i < b i := by
    dsimp [a, b]
    exact (div_lt_div_iff_of_pos_right hNR).mpr (by linarith)
  have ha0 (i : Fin N) : 0 ≤ a i := div_nonneg (Nat.cast_nonneg _) hNR.le
  have hb1 (i : Fin N) : b i ≤ 1 := by
    apply (div_le_one hNR).mpr
    exact_mod_cast i.isLt
  have hba (i : Fin N) : b i = a i + h := by dsimp [a, b, h]; ring
  have hsep (i j : Fin N) (hij : i.val + 2 ≤ j.val) : b i + 8 * ρ < a j := by
    have hv : (i.val : ℝ) + 2 ≤ j.val := by exact_mod_cast hij
    have hd := div_le_div_of_nonneg_right hv hNR.le
    have heq : ((i.val : ℝ) + 2) / N = b i + h := by dsimp [b, h]; ring
    rw [heq] at hd
    linarith
  have hOad (i : Fin N) (t : ℝ) (ht : t ∈ O i) :
      bde (p t) (c i).castSucc.succ := by
    apply gNN i
    have aiw : (1 : ℝ) / (4 * N) = h / 4 := by dsimp [h]; ring
    rw [aiw]
    exact ⟨by dsimp [O, a] at ht; linarith [ht.1],
      by dsimp [O, b] at ht; linarith [ht.2]⟩
  have hWO (i : Fin N) : W i ⊆ O i :=
    fun _ ht => ⟨by dsimp [W, O] at *; linarith [ht.1],
      by dsimp [W, O] at *; linarith [ht.2]⟩
  have admd (i : Fin N) (t : ℝ) (ht : t ∈ W i) : -ρ < t ∧ t < 1 + ρ :=
    ⟨by dsimp [W] at ht; linarith [ht.1, ha0 i],
      by dsimp [W] at ht; linarith [ht.2, hb1 i]⟩
  have adme (i : Fin N) (t : ℝ) (ht : t ∈ W i) (hβ : β t ≠ 1) : t ∈ C := by
    have aq1 := admd i t ht
    by_cases ht0 : t < 2 * ν
    · exact Or.inl ⟨by linarith [aq1.1], by linarith⟩
    · have ht1 : 1 - 2 * ν < t := by
        by_contra hh
        exact hβ (fHf t ⟨le_of_not_gt ht0, le_of_not_gt hh⟩)
      exact Or.inr ⟨by linarith, by linarith [aq1.2]⟩
  have hind : ∀ m : ℕ, m ≤ N → ∃ F : ℝ × ℝ → Polygon E (n + 3),
      (∀ v, Qv ℝ ∞ (fun z => F z v)) ∧ (∀ s t, Good (F (s, t))) ∧
      (∀ s t, s ≤ 0 → F (s, t) = p t) ∧
      (∀ s t, 1 ≤ s → F (s, t) = F (1, t)) ∧
      (∀ s t, t ≤ ν ∨ 1 - ν ≤ t → F (s, t) = p t) ∧
      (∀ s t, t ∈ C → Flat (F (s, t))) ∧
      (∀ j : Fin N, j.val < m → ∀ t ∈ W j, i7d (F (1, t)) (c j)) ∧
      (∀ j : Fin N, m ≤ j.val → ∀ t ∈ O j,
        bde (F (1, t)) (c j).castSucc.succ) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun z => p z.2, fun v => (diN v).comp contDiff_snd,
        fun _ t => cXu t, fun _ _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ _ => rfl, fun _ t ht => hflat t ht,
        fun j hj => by omega, fun j _ t ht => hOad j t ht⟩
    | succ m ih =>
      intro hm
      obtain ⟨F, hFs, hFg, hF0, hF1, arE, g1s, bNT, nsa⟩ := ih (by omega)
      let i : Fin N := ⟨m, by omega⟩
      let H : ℝ → Polygon E (n + 3) := fun t => F (1, t)
      have hHs (v : Fin (n + 3)) : Qv ℝ ∞ (fun t => H t v) :=
        (hFs v).comp (contDiff_const.prodMk contDiff_id)
      obtain ⟨χ, θ, hχs, hχb, awy, bsI, _, _, _, hPs, hPg, ba3,
        hP1, _, hPad, admg, _, _, _⟩ := rUD
        A B X hAB H (c i) hHs (fun t => hFg 1 t) (hab i).le (show 0 < 2 * ρ by positivity)
        (fun t ht => nsa i (by rfl) t
          ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      let P : ℝ × ℝ → Polygon E (n + 3) := fun z =>
        bry (H z.2) (c i).castSucc.succ (Real.smoothTransition z.1 * χ z.2)
      let D : ℝ × ℝ → Polygon E (n + 3) := fun z =>
        P (Real.smoothTransition z.1 * β z.2, z.2)
      have hDs (v : Fin (n + 3)) : Qv ℝ ∞ (fun z => D z v) :=
        (hPs v).comp (((Real.smoothTransition.contDiff.comp contDiff_fst).mul
          (hβs.comp contDiff_snd)).prodMk contDiff_snd)
      have hDg (s t : ℝ) : Good (D (s, t)) := hPg _ _
      have hD0 (s t : ℝ) (hs : s ≤ 0) : D (s, t) = H t := by
        apply ba3
        left
        simp only [Real.smoothTransition.zero_of_nonpos hs, zero_mul, le_refl]
      have hD1 (s t : ℝ) (hs : 1 ≤ s) : D (s, t) = D (1, t) := by
        dsimp [D]
        rw [Real.smoothTransition.one_of_one_le hs, Real.smoothTransition.one]
      have bDS (s t : ℝ) (ht : t ∉ O i) : D (s, t) = H t := by
        apply ba3
        right
        by_cases ht0 : t ≤ a i - 4 * ρ
        · exact Or.inl (by linarith)
        · right
          have ht1 : b i + 4 * ρ ≤ t := le_of_not_gt (fun hh => ht ⟨lt_of_not_ge ht0, hh⟩)
          linarith
      have bMb (s t : ℝ) (ht : t ≤ ν ∨ 1 - ν ≤ t) : D (s, t) = H t := by
        apply ba3
        left
        rw [eef t ht, mul_zero]
      have hcoef (s t : ℝ) : Real.smoothTransition (Real.smoothTransition s * β t) * χ t ∈
          Icc (0 : ℝ) 1 := by
        refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (hχb t).1, ?_⟩
        nlinarith [Real.smoothTransition.le_one (Real.smoothTransition s * β t),
          Real.smoothTransition.nonneg (Real.smoothTransition s * β t),
          (hχb t).1, (hχb t).2]
      have eAp (s t : ℝ) (ht : t ∈ C) : Flat (D (s, t)) :=
        adl8 (H t) A B (g1s 1 t ht) _ (hcoef s t)
      have admh (t : ℝ) (ht : t ∈ W i) : i7d (D (1, t)) (c i) := by
        by_cases hb : β t = 1
        · have heq : D (1, t) = P (1, t) := by
            dsimp [D]
            rw [Real.smoothTransition.one, hb, one_mul]
          rw [heq]
          change P (1, t) (c i).castSucc.succ ∈ _
          rw [admg t ⟨by dsimp [W] at ht; linarith [ht.1],
            by dsimp [W] at ht; linarith [ht.2]⟩]
          exact midpoint_mem_segment _ _
        · exact adl7 (hDg 1 t).1 A B
            (eAp 1 t (adme i t ht hb)) (c i)
      have bIP (j : Fin N) (hj : j.val < m) (t : ℝ) (ht : t ∈ W j) :
          i7d (D (1, t)) (c j) := by
        by_cases hji : j.val + 1 = i.val
        · exact adl9 (H t) (c j) (c i) (lV j i hji)
            (bNT j hj t ht) (hcoef 1 t)
        · rw [bDS 1 t (by
            have hs := hsep j i (by dsimp [i] at hji ⊢; omega)
            intro hti
            dsimp [O, W] at ht hti
            linarith [ht.2, hti.1])]
          exact bNT j hj t ht
      have kXz (j : Fin N) (hj : m + 1 ≤ j.val) (t : ℝ) (ht : t ∈ O j) :
          bde (D (1, t)) (c j).castSucc.succ := by
        have kx2 := nsa j (by omega) t ht
        by_cases hti : t ∈ O i
        · have hji : i.val + 1 = j.val := by
            by_contra hh
            have hs := hsep i j (by dsimp [i] at *; omega)
            dsimp [O] at ht hti
            linarith [ht.1, hti.2]
          rcases lV i j hji with heq | ⟨hne, hp, hn⟩
          · rw [← heq] at kx2 ⊢
            exact hPad _ t kx2
          · exact (hFg 1 t).1.admi hdim
              (c i).castSucc.succ (c j).castSucc.succ
              (nsa i (by rfl) t hti) kx2 hne hp hn (hcoef 1 t)
        · rw [bDS 1 t hti]
          exact kx2
      let G : ℝ × ℝ → Polygon E (n + 3) := fun z =>
        ⟨fun v => F (2 * z.1, z.2) v + D (2 * z.1 - 1, z.2) v - H z.2 v⟩
      have aQ4 (s t : ℝ) : G (s, t) = F (2 * s, t) ∨ G (s, t) = D (2 * s - 1, t) := by
        by_cases hs : s ≤ 1 / 2
        · left
          apply congrArg Polygon.mk
          funext v
          change F (2 * s, t) v + D (2 * s - 1, t) v - H t v = _
          rw [hD0 _ t (by linarith)]
          exact add_sub_cancel_right _ _
        · right
          apply congrArg Polygon.mk
          funext v
          change F (2 * s, t) v + D (2 * s - 1, t) v - H t v = _
          rw [hF1 _ t (by linarith)]
          exact add_sub_cancel_left _ _
      have hG1 (t : ℝ) : G (1, t) = D (1, t) := by
        apply congrArg Polygon.mk
        funext v
        change F (2 * 1, t) v + D (2 * 1 - 1, t) v - H t v = _
        rw [hF1 _ t (by norm_num)]
        simp only [mul_one, show (2 : ℝ) - 1 = 1 by norm_num]
        exact add_sub_cancel_left _ _
      refine ⟨G, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro v
        exact (((hFs v).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)).add
          ((hDs v).comp (((contDiff_const.mul contDiff_fst).sub contDiff_const).prodMk
            contDiff_snd))).sub ((hHs v).comp contDiff_snd)
      · intro s t
        rcases aQ4 s t with hh | hh
        · rw [hh]; exact hFg _ _
        · rw [hh]; exact hDg _ _
      · intro s t hs
        apply congrArg Polygon.mk
        funext v
        change F (2 * s, t) v + D (2 * s - 1, t) v - H t v = _
        rw [hF0 _ t (by linarith), hD0 _ t (by linarith)]
        exact add_sub_cancel_right _ _
      · intro s t hs
        rw [hG1]
        apply congrArg Polygon.mk
        funext v
        change F (2 * s, t) v + D (2 * s - 1, t) v - H t v = _
        rw [hF1 _ t (by linarith), hD1 _ t (by linarith)]
        exact add_sub_cancel_left _ _
      · intro s t ht
        rcases aQ4 s t with hh | hh
        · rw [hh]; exact arE _ _ ht
        · rw [hh, bMb _ _ ht]; exact arE _ _ ht
      · intro s t ht
        rcases aQ4 s t with hh | hh
        · rw [hh]; exact g1s _ _ ht
        · rw [hh]; exact eAp _ _ ht
      · intro j hj t ht
        rw [hG1]
        by_cases hji : j = i
        · subst j; exact admh t ht
        · exact bIP j (by have hh : j.val ≠ m := fun hh => hji (Fin.ext hh); omega) t ht
      · intro j hj t ht
        rw [hG1]
        exact kXz j hj t ht
  obtain ⟨F, hFs, hFg, hF0, hF1, arE, g1s, admj, _⟩ := hind N le_rfl
  refine ⟨N, hN, c, ρ, ν, hρ, ?_, hν, hνε, lV, F,
    hFs, hFg, hF0, hF1, arE, g1s, ?_⟩
  · have heq : h / 32 = 1 / (32 * (N : ℝ)) := by dsimp [h]; ring
    exact lt_min (heq ▸ hρh) hρε
  · intro i t ht
    exact admj i i.isLt t ht
end PoincareMT.M25.abJ
end
section
open Poincare.Manifold.kG.Plane
open Set
open scoped ContDiff Topology
namespace PoincareMT.M25.abJ
theorem adl5
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {n : ℕ}
    (A B : E) (X : E →ₗ[ℝ] ℝ) (hAB : X A < X B)
    (p : ℝ → Polygon E (n + 2))
    (diN : ∀ j, Qv ℝ ∞ (fun t => p t j))
    (cXu : ∀ t, aq8 (p t) ∧ p t 0 = A ∧
      p t (Fin.last (n + 1)) = B ∧ ∀ j, j ≠ 0 → j ≠ Fin.last (n + 1) →
        X A < X (p t j) ∧ X (p t j) < X B)
    (t0 : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ∃ F : ℝ × ℝ → Polygon E (n + 2),
      (∀ j, Qv ℝ ∞ (fun z : ℝ × ℝ => F z j)) ∧
      (∀ s t, aq8 (F (s, t)) ∧ F (s, t) 0 = A ∧
        F (s, t) (Fin.last (n + 1)) = B ∧
        ∀ j, j ≠ 0 → j ≠ Fin.last (n + 1) →
          X A < X (F (s, t) j) ∧ X (F (s, t) j) < X B) ∧
      (∀ s t, s ≤ 0 → F (s, t) = p t) ∧
      (∀ s t, 1 ≤ s → F (s, t) = F (1, t)) ∧
      (∀ s t, δ ≤ |t - t0| → F (s, t) = p t) ∧
      ∀ t, |t - t0| < ε → ∀ j, F (1, t) j ∈ segment ℝ A B := by
  classical
  induction n generalizing t0 δ with
  | zero =>
    refine ⟨δ / 2, half_pos hδ, half_lt_self hδ, fun z => p z.2,
      (fun j => (diN j).comp contDiff_snd), (fun _ t => cXu t),
      (fun _ _ _ => rfl), (fun _ _ _ => rfl), (fun _ _ _ => rfl), ?_⟩
    intro t _ j
    fin_cases j
    · change p t 0 ∈ segment ℝ A B
      rw [(cXu t).2.1]
      exact left_mem_segment ℝ A B
    · change p t (Fin.last 1) ∈ segment ℝ A B
      rw [(cXu t).2.2.1]
      exact right_mem_segment ℝ A B
  | succ n ih =>
    have hp0 := cXu t0
    let u : Fin (n + 3) := ⟨1, by omega⟩
    have hu0 : u ≠ 0 := by
      intro h
      have hv := congrArg Fin.val h
      change 1 = 0 at hv
      omega
    have hul : u ≠ Fin.last (n + 2) := by
      intro h
      have hv := congrArg Fin.val h
      change 1 = n + 2 at hv
      omega
    have hex : ∃ k, bde (p t0) k := by
      by_cases had : bde (p t0) u
      · exact ⟨u, had⟩
      · obtain ⟨k, hk, _, _⟩ := hp0.1.rUB hdim X
          (by rw [hp0.2.1, hp0.2.2.1]; exact hAB)
          (by rw [hp0.2.1, hp0.2.2.1]; exact hp0.2.2.2) u hu0 hul had
        exact ⟨k, hk⟩
    obtain ⟨k, hk⟩ := hex
    have hkpos : 0 < k.val := by
      apply Nat.pos_of_ne_zero
      intro hn
      exact hk.1 (Fin.ext (by simpa only [Fin.val_zero] using hn))
    have eoE : k.val < n + 2 := Fin.lt_last_iff_ne_last.mpr hk.2.1
    let i : Fin (n + 1) := ⟨k.val - 1, by omega⟩
    have hik : i.castSucc.succ = k := by
      apply Fin.ext
      change k.val - 1 + 1 = k.val
      omega
    have aSc := hp0.1.rUC k hk
      (fun j => (diN j).continuous.continuousAt)
    obtain ⟨μ, hμ, hμad⟩ := Metric.eventually_nhds_iff.mp aSc
    let d : ℝ := min δ μ / 8
    have hd : 0 < d := div_pos (lt_min hδ hμ) (by norm_num)
    have hdδ : 4 * d < δ := by
      have hh : 8 * d ≤ δ := by dsimp [d]; linarith [min_le_left δ μ]
      linarith
    have hdμ : 4 * d < μ := by
      have hh : 8 * d ≤ μ := by dsimp [d]; linarith [min_le_right δ μ]
      linarith
    have had (t : ℝ) (ht : t ∈ Ioo (t0 - 2 * d - 2 * d) (t0 + 2 * d + 2 * d)) :
        bde (p t) i.castSucc.succ := by
      rw [hik]
      apply hμad
      rw [Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨χ, θ, _, _, _, _, _hθ, _, cDc, hPs, hPg, a35, dDP,
      _, _, _, hqs, hqg, aMW⟩ :=
      rUD A B X hAB p i diN cXu
        (a := t0 - 2 * d) (b := t0 + 2 * d) (by linarith) hd had
    let P : ℝ × ℝ → Polygon E (n + 3) := fun z => bry (p z.2)
      i.castSucc.succ (Real.smoothTransition z.1 * χ z.2)
    let H : ℝ → Polygon E (n + 3) := fun t => P (1, t)
    let q : ℝ → Polygon E (n + 2) := fun t =>
      bKw (H (θ t)) i.castSucc.succ
    change ∀ j, Qv ℝ ∞ (fun z : ℝ × ℝ => P z j) at hPs
    change ∀ s t, 1 ≤ s → P (s, t) = H t at dDP
    change ∀ t, aul (q t) = aul (H (θ t)) ∧
      bZh (q t) i (1 / 2) = H (θ t) at aMW
    have hHs (j : Fin (n + 3)) : Qv ℝ ∞ (fun t => H t j) :=
      (hPs j).comp (contDiff_const.prodMk contDiff_id)
    obtain ⟨ε, hε, hεd, Q, hQs, hQg, hQzero, i7a, a16, dKT⟩ :=
      ih q hqs hqg t0 hd
    let K : Set ℝ := Icc (t0 - d) (t0 + d)
    let U : Set ℝ := Ioo (t0 - 2 * d) (t0 + 2 * d)
    have hKU : K ⊆ U := by
      intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hθU (t : ℝ) (ht : t ∈ U) : θ t = t := cDc t ⟨ht.1.le, ht.2.le⟩
    have i7b (t : ℝ) (ht : t ∈ U) :
        q t = bKw (H t) i.castSucc.succ := by
      dsimp only [q]
      rw [hθU t ht]
    have aiL (t : ℝ) (ht : t ∈ U) : H t i.castSucc.succ =
        AffineMap.lineMap (H t (i.castSucc.succ.succAbove i.castSucc))
          (H t (i.castSucc.succ.succAbove i.succ)) (1 / 2 : ℝ) := by
      have heq : bZh (q t) i (1 / 2) = H t := by
        simpa only [hθU t ht] using (aMW t).2
      obtain ⟨hc, hr, _, _, _⟩ := d1a (q t) i (1 / 2)
      rw [heq] at hc hr
      rw [hr, hr]
      exact hc
    have iyz (s t : ℝ) (ht : t ∉ K) : Q (s, t) = Q (0, t) := by
      have acH : d ≤ |t - t0| := by
        by_contra hn
        have hh := abs_lt.mp (lt_of_not_ge hn)
        exact ht ⟨by linarith [hh.1], by linarith [hh.2]⟩
      rw [a16 s t acH, hQzero 0 t le_rfl]
    obtain ⟨R, i7c, _, hRs, hRg, aFu, d5f, bfi, _, _⟩ :=
      kx0 A B X hAB i H Q (fun _ => (1 / 2 : ℝ))
        (K := K) (U := U) isClosed_Icc isOpen_Ioo hKU hHs (fun t => hPg 1 t)
        hQs hQg contDiff_const (fun _ => by norm_num)
        (fun s t hs => (hQzero s t hs).trans (hQzero 0 t le_rfl).symm)
        i7a iyz
        (fun t ht => (hQzero 0 t le_rfl).trans (i7b t ht)) aiL
    have nr9 (t : ℝ) (ht : |t - t0| < ε) :
        ∀ j, R (1, t) j ∈ segment ℝ A B := by
      have hU : t ∈ U := by
        have hh := abs_lt.mp ht
        exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
      rw [i7c 1 t hU]
      obtain ⟨hc, hr, _, _, _⟩ := d1a (Q (1, t)) i (1 / 2)
      intro j
      rcases Fin.eq_self_or_eq_succAbove i.castSucc.succ j with rfl | ⟨j, rfl⟩
      · rw [hc]
        exact (convex_segment (𝕜 := ℝ) A B).lineMap_mem
          (dKT t ht i.castSucc) (dKT t ht i.succ) (by norm_num)
      · rw [hr]
        exact dKT t ht j
    let F : ℝ × ℝ → Polygon E (n + 3) := fun z =>
      ⟨fun j => P (3 * z.1, z.2) j + R (3 * z.1 - 2, z.2) j - H z.2 j⟩
    have hleft (s t : ℝ) (hs : s ≤ 2 / 3) : F (s, t) = P (3 * s, t) := by
      apply congrArg Polygon.mk
      funext j
      change P (3 * s, t) j + R (3 * s - 2, t) j - H t j = P (3 * s, t) j
      rw [aFu (3 * s - 2) t (by linarith), add_sub_cancel_right]
    have hright (s t : ℝ) (hs : 1 / 3 ≤ s) : F (s, t) = R (3 * s - 2, t) := by
      apply congrArg Polygon.mk
      funext j
      change P (3 * s, t) j + R (3 * s - 2, t) j - H t j = R (3 * s - 2, t) j
      rw [dDP (3 * s) t (by linarith)]
      abel
    have kxY (t : ℝ) : F (1, t) = R (1, t) := by
      simpa only [mul_one, show (3 : ℝ) - 2 = 1 by norm_num] using
        hright                                      1 t (by norm_num)
    have rUE (s t : ℝ) (ht : δ ≤ |t - t0|) : P (s, t) = p t := by
      apply a35
      right
      by_cases ht0 : t ≤ t0
      · left
        rw [abs_of_nonpos (sub_nonpos.mpr ht0)] at ht
        linarith
      · right
        rw [abs_of_nonneg (sub_nonneg.mpr (lt_of_not_ge ht0).le)] at ht
        linarith
    refine ⟨ε, hε, by linarith, F, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      exact ((hPs j).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)).add
        ((hRs j).comp (((contDiff_const.mul contDiff_fst).sub contDiff_const).prodMk
          contDiff_snd)) |>.sub ((hHs j).comp contDiff_snd)
    · intro s t
      by_cases hs : s ≤ 2 / 3
      · rw [hleft s t hs]
        exact hPg (3 * s) t
      · rw [hright s t (by linarith)]
        exact hRg (3 * s - 2) t
    · intro s t hs
      rw [hleft s t (by linarith)]
      exact a35 (3 * s) t (Or.inl (by linarith))
    · intro s t hs
      rw [hright s t (by linarith), d5f (3 * s - 2) t (by linarith), kxY]
    · intro s t ht
      have htK : t ∉ K := by
        intro hm
        have hh : |t - t0| ≤ d := abs_le.mpr
          ⟨by linarith [hm.1], by linarith [hm.2]⟩
        linarith
      by_cases hs : s ≤ 2 / 3
      · rw [hleft s t hs, rUE (3 * s) t ht]
      · rw [hright s t (by linarith), bfi (3 * s - 2) t htK]
        exact rUE 1 t ht
    · intro t ht
      rw [kxY]
      exact nr9 t ht
end PoincareMT.M25.abJ
end
section
noncomputable section
open Set Metric
open scoped Topology
namespace Poincare.Topology.Orientation.ProjectivePlane
open PoincareMT
abbrev Shell := aZ × cJe
instance afDs : Qf Shell := by
  let : Qf cJe := isOpen_Ioo.locallyCompactSpace
  let : CompactSpace aZ :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  infer_instance
instance afDt : Qn Shell := by
  let : Qn aZ := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by
      norm_num [E3])) (0 : E3) 1)
  let : Qn cJe :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  infer_instance
instance afDu : Nonempty Shell := by
  obtain ⟨x, hx⟩ := NormedSpace.sphere_nonempty (x := (0 : E3)).mpr
    (show (0 : ℝ) ≤ 1 by norm_num)
  exact ⟨(⟨x, hx⟩, ⟨0, by norm_num⟩)⟩
private def g1L : C(cJe, Set.Ioi (0 : ℝ)) :=
  ⟨fun t => ⟨(t : ℝ) + 2, by
    change (0 : ℝ) < (t : ℝ) + 2
    linarith [t.property.1]⟩, by fun_prop⟩
private theorem adwJ :
    _root_.Topology.IsOpenEmbedding g1L := by
  have z8 : _root_.Topology.IsOpenEmbedding
      ((fun z : Set.Ioi (0 : ℝ) => (z : ℝ)) ∘ g1L) := by
    let a : ℝ ≃ₜ ℝ := affineHomeomorph 1 2 (by norm_num)
    change _root_.Topology.IsOpenEmbedding
      (fun t : cJe => (t : ℝ) + 2)
    simpa [a, g1L, Function.comp_def] using
      (a.isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal)
  exact _root_.Topology.IsOpenEmbedding.of_comp g1L
    isOpen_Ioi.isOpenEmbedding_subtypeVal z8
private def g1M : C(Shell,
    aZ × Set.Ioi (0 : ℝ)) :=
  ⟨fun z => (z.1, g1L z.2), by fun_prop⟩
private def adwK : C(({0}ᶜ : Set E3), E3) :=
  ⟨Subtype.val, continuous_subtype_val⟩
def d1d : C(Shell, E3) := by
  let H := homeomorphSphereProd E3 1 one_pos
  let hrad : C(Shell, ({0}ᶜ : Set E3)) :=
    ⟨fun z => H.symm (g1M z), by fun_prop⟩
  exact adwK.comp hrad
theorem ggW :
    _root_.Topology.IsOpenEmbedding d1d := by
  let H := homeomorphSphereProd E3 1 one_pos
  let hprod : _root_.Topology.IsOpenEmbedding g1M :=
    (Homeomorph.refl aZ).isOpenEmbedding.prodMap adwJ
  let hrad : C(Shell, ({0}ᶜ : Set E3)) :=
    ⟨fun z => H.symm (g1M z), by fun_prop⟩
  have adwL : _root_.Topology.IsOpenEmbedding hrad := by
    exact H.symm.isOpenEmbedding.comp hprod
  exact isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp adwL
def dvR : Shell ≃ₜ Shell :=
  ntH.prodCongr (Homeomorph.refl cJe)
theorem adv1 (z : Shell) :
    d1d (dvR z) = -d1d z := by
  change ((homeomorphSphereProd E3 1 one_pos).symm
      (g1M (dvR z)) : E3) =
    -((homeomorphSphereProd E3 1 one_pos).symm (g1M z) : E3)
  simp [g1M, dvR, g1L,
    ntH, homeomorphSphereProd_symm_apply_coe]
end Poincare.Topology.Orientation.ProjectivePlane
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory HomologicalComplex Set
namespace Poincare.Topology.Orientation.ProjectivePlane
open Poincare.Topology
def negation : C(E3, E3) := ⟨fun x => -x, continuous_neg⟩
private theorem rXj (x : E3) :
    MapsTo negation ({x}ᶜ : Set E3) ({-x}ᶜ : Set E3) := by
  intro z hz he
  exact hz (neg_injective he)
theorem adwt (O : aqA E3) (x : E3) :
    aJX negation neg_injective x 3 (O.aql x) =
      -O.aql (negation x) := by
  have hzero : MapsTo negation ({0}ᶜ : Set E3) ({0}ᶜ : Set E3) := by
    intro z hz he
    exact hz (neg_eq_zero.mp he)
  have hcomp :
      aqg (translation x) (e6I x) ≫
        aqg negation (rXj x) =
      aqg negation hzero ≫
        aqg (translation (-x)) (e6I (-x)) := by
    rw [diD, diD]
    congr 1
    ext z : 1
    simp [negation, translation, add_comm]
  have h := congrArg (fun k => (ConcreteCategory.hom (homologyMap k 3))
    (O.aql 0)) hcomp
  rw [homologyMap_comp, homologyMap_comp, ModuleCat.comp_apply,
    ModuleCat.comp_apply, kyA] at h
  have hn : homologyMap (aqg negation hzero) 3 =
      -𝟙 (dKW E3 0 3) := adwn
  rw [hn] at h
  change homologyMap (aqg negation (rXj x)) 3
      (O.aql x) = homologyMap
        (aqg (translation (-x)) (e6I (-x))) 3
        (-O.aql 0) at h
  rw [map_neg, kyA] at h
  exact h
theorem rpa (O : aqA E3) (x : E3) :
    (O.pullback negation (Homeomorph.neg E3).isOpenEmbedding).aql x =
      -O.aql x := by
  apply (bRi negation (Homeomorph.neg E3).isOpenEmbedding x 3).injective
  change aJX negation neg_injective x 3 _ =
    aJX negation neg_injective x 3 _
  rw [aqA.map_pullback, map_neg, adwt, neg_neg]
end Poincare.Topology.Orientation.ProjectivePlane
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory HomologicalComplex Set Filter Metric
open scoped Topology unitInterval
namespace Poincare.Topology.Orientation.ProjectivePlane
open Poincare.Topology
private def affineMap (x y : E3) (L : E3 ≃L[Real] E3) : C(E3, E3) :=
  ⟨fun z => y + L (z - x), by fun_prop⟩
private theorem kyz (x y : E3) (L : E3 ≃L[Real] E3) :
    MapsTo (affineMap x y L) ({x}ᶜ : Set E3) ({y}ᶜ : Set E3) := by
  intro z hz he
  change y + L (z - x) = y at he
  have hzL : L (z - x) = 0 :=
    add_left_cancel (show y + L (z - x) = y + 0 by simpa using he)
  exact hz (sub_eq_zero.mp (L.injective (hzL.trans L.map_zero.symm)))
private theorem adv9 (O : aqA E3) (x y : E3)
    (L : E3 ≃L[Real] E3) (hL : 0 < L.toLinearEquiv.toLinearMap.det) :
    homologyMap (aqg (affineMap x y L) (kyz x y L)) 3
      (O.aql x) = O.aql y := by
  let l : C(E3, E3) := ⟨L, L.continuous⟩
  have hl : MapsTo l ({0}ᶜ : Set E3) ({0}ᶜ : Set E3) := by
    intro z hz he
    exact hz (L.injective (he.trans L.map_zero.symm))
  have hc : aqg (translation x) (e6I x) ≫
      aqg (affineMap x y L) (kyz x y L) =
      aqg l hl ≫ aqg (translation y)
        (e6I y) := by
    rw [diD, diD]
    congr 1
    ext z : 1
    change y + L ((z + x) - x) = L z + y
    simp [add_comm]
  have h := congrArg (fun k =>
      (ConcreteCategory.hom (homologyMap k 3)) (O.aql 0)) hc
  rw [homologyMap_comp, homologyMap_comp, ModuleCat.comp_apply,
    ModuleCat.comp_apply, kyA] at h
  have hp := rXg L hL 3
  change homologyMap (aqg l hl) 3 = 𝟙 _ at hp
  rw [hp, ModuleCat.id_apply, kyA] at h
  exact h
theorem ro8
    (O : aqA E3) (c : Qb E3 E3)
    [Qf c.source] (x : c.source)
    (hdet : 0 < (fderiv Real (fun z : E3 => c z)
      (x : E3)).toLinearMap.det) :
    (O.pullback (⟨c.source.domRestrict c, c.continuousOn.domRestrict⟩ : C(c.source, E3))
      c.isOpenEmbedding_restrict).aql x =
      (O.pullback (⟨Subtype.val, continuous_subtype_val⟩ : C(c.source, E3))
        c.open_source.isOpenEmbedding_subtypeVal).aql x := by
  let F : E3 → E3 := fun z => c z
  have hdiff : DifferentiableAt Real F (x : E3) := by
    by_contra hn
    rw [fderiv_zero_of_not_differentiableAt hn] at hdet
    simp at hdet
  let L : E3 ≃L[Real] E3 :=
    (fderiv Real F (x : E3)).toContinuousLinearEquivOfDetNeZero (ne_of_gt hdet)
  have d5S : HasFDerivAt F L.toContinuousLinearMap (x : E3) := by
    simpa only [L, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      using hdiff.hasFDerivAt
  have nty : 0 < L.toLinearEquiv.toLinearMap.det := by
    change 0 < (fderiv Real F (x : E3)).toLinearMap.det
    exact hdet
  obtain ⟨r, hr, hrU, H, kO⟩ := adwa
    c.open_source x.property c.continuousOn L d5S
  let B : Set E3 := ball (x : E3) r
  let z : B := ⟨x, mem_ball_self hr⟩
  let cxr : C(B, c.source) :=
    ⟨fun w => ⟨w.val, hrU w.property⟩, continuous_subtype_val.subtype_mk _⟩
  let buR : C(B, E3) := ⟨Subtype.val, continuous_subtype_val⟩
  let epI : C(c.source, E3) := ⟨Subtype.val, continuous_subtype_val⟩
  have rXh : Function.Injective epI := by
    intro a b hab
    exact Subtype.ext hab
  let fzV : C(c.source, E3) :=
    ⟨c.source.domRestrict c, c.continuousOn.domRestrict⟩
  let cB : C(B, E3) := fzV.comp cxr
  let aB : C(B, E3) := (affineMap x (c x) L).comp buR
  have cie : _root_.Topology.IsOpenEmbedding cxr := by
    apply c.open_source.isOpenEmbedding_subtypeVal.of_comp cxr
    exact isOpen_ball.isOpenEmbedding_subtypeVal
  have ntz : MapsTo buR ({z}ᶜ : Set B) ({(x : E3)}ᶜ : Set E3) := by
    intro w hw he
    exact hw (Subtype.ext he)
  have hpc : MapsTo cB ({z}ᶜ : Set B) ({c (x : E3)}ᶜ : Set E3) := by
    intro w hw he
    exact hw (Subtype.ext (c.injOn (hrU w.property) x.property he))
  have hpa : MapsTo aB ({z}ᶜ : Set B) ({c (x : E3)}ᶜ : Set E3) :=
    (kyz x (c x) L).comp ntz
  have hhom : homologyMap (aqg aB hpa) 3 =
      homologyMap (aqg cB hpc) 3 := by
    exact ntx H hpa hpc
      (fun t w hw => kO t w (fun he => hw (Subtype.ext he))) 3
  let UO := O.pullback epI c.open_source.isOpenEmbedding_subtypeVal
  let b : dKW B z 3 := (bRi cxr cie z 3).symm
    (UO.aql x)
  have hbu : aJX cxr cie.injective z 3 b = UO.aql x := by
    exact (bRi cxr cie z 3).apply_symm_apply _
  have hbe : homologyMap (aqg buR ntz) 3 b = O.aql (x : E3) := by
    have hh := congrArg (fun k => k b)
      (dKX cxr epI cie.injective rXh z 3)
    have jNL : aJX epI rXh (cxr z) 3
        (UO.aql x) = O.aql (epI (cxr z)) := by
        simpa [UO, cxr, z] using
        (aqA.map_pullback O epI
          c.open_source.isOpenEmbedding_subtypeVal x)
    rw [ModuleCat.comp_apply, hbu, jNL] at hh
    have hcomp : epI.comp cxr = buR := by
      ext w
      rfl
    simpa [buR, epI, cxr, z, hcomp, aJX, e6J] using hh.symm
  have bW4 : aJX fzV c.isOpenEmbedding_restrict.injective x 3
      (UO.aql x) = O.aql (fzV x) := by
    have hc := congrArg (fun k => k b)
      (dKX cxr fzV cie.injective
        c.isOpenEmbedding_restrict.injective z 3)
    rw [ModuleCat.comp_apply, hbu] at hc
    change aJX fzV c.isOpenEmbedding_restrict.injective x 3
      (UO.aql x) = homologyMap (aqg cB hpc) 3 b at hc
    rw [← hhom] at hc
    have ha : aqg buR ntz ≫
        aqg (affineMap x (c x) L) (kyz x (c x) L) =
        aqg aB hpa := diD _ _ _ _
    rw [← ha, homologyMap_comp, ModuleCat.comp_apply, hbe, adv9 O
      (x : E3) (c x) L nty] at hc
    exact hc
  apply (bRi fzV c.isOpenEmbedding_restrict x 3).injective
  change aJX fzV c.isOpenEmbedding_restrict.injective x 3 _ =
    aJX fzV c.isOpenEmbedding_restrict.injective x 3 _
  rw [aqA.map_pullback, bW4]
end Poincare.Topology.Orientation.ProjectivePlane
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory HomologicalComplex Set Filter
open scoped Topology
universe u
namespace Poincare.Topology.Orientation.ProjectivePlane
open Poincare.Topology
private def az9 {X : Type u} {Y : Type u} [Qd X]
    [Qd Y] (e : Qb X Y) : C(e.source, Y) :=
  ⟨e.source.domRestrict e, e.continuousOn.domRestrict⟩
private def ntD {X : Type u} [Qd X]
    {Y : Type u} [Qd Y] (e : Qb X Y) :
    C(e.source, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩
private theorem adwB
    {X Y : Type u} [Qd X] [Qd Y]
    [T2Space X] [T2Space Y] [Qf X]
    (O : aqA Y) (f g : C(X, Y))
    (hf : _root_.Topology.IsOpenEmbedding f)
    (hg : _root_.Topology.IsOpenEmbedding g) (hfg : f = g) (x : X) :
    (O.pullback f hf).aql x = (O.pullback g hg).aql x := by
  subst g
  rfl
def ntE
    {X : Type u} {Y : Type u} [Qd X] [Qd Y]
    [T2Space X] [T2Space Y]
    (f : X → Y) (O : aqA Y) (Q : aqA X) : Prop :=
  ∀ (x : X) (e : Qb X Y) (hx : x ∈ e.source) (_hfe : f = e),
    aJX (az9 e) e.isOpenEmbedding_restrict.injective
      ⟨x, hx⟩ 3
      ((bRi (ntD e)
        e.open_source.isOpenEmbedding_subtypeVal ⟨x, hx⟩ 3).symm
        (Q.aql x)) = O.aql ((az9 e) ⟨x, hx⟩)
private theorem rXr
    {X : Type u} {Y : Type u} [Qd X] [Qd Y]
    [T2Space X] [T2Space Y] [Qf Y]
    (O : aqA Y) (e₁ e₂ : Qb X Y)
    [Qf e₁.source] [Qf e₂.source]
    [Qf ↥(e₁.source ∩ e₂.source)]
    (h₁ : ∀ x, e₁ x = e₂ x) (x : X)
    (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source) :
    let W := e₁.source ∩ e₂.source
    let z : W := ⟨x, hx₁, hx₂⟩
    ((O.pullback (az9 e₁) e₁.isOpenEmbedding_restrict).pullback
      (⟨fun w : W => ⟨w.1, w.2.1⟩,
        continuous_subtype_val.subtype_mk _⟩)
      (by
        apply e₁.open_source.isOpenEmbedding_subtypeVal.of_comp
        change _root_.Topology.IsOpenEmbedding
          ((e₁.source ∩ e₂.source).domRestrict (fun w : X => w))
        exact (e₁.open_source.inter e₂.open_source).isOpenEmbedding_subtypeVal)).aql z =
      ((O.pullback (az9 e₂) e₂.isOpenEmbedding_restrict).pullback
      (⟨fun w : W => ⟨w.1, w.2.2⟩,
        continuous_subtype_val.subtype_mk _⟩)
      (by
        apply e₂.open_source.isOpenEmbedding_subtypeVal.of_comp
        change _root_.Topology.IsOpenEmbedding
          ((e₁.source ∩ e₂.source).domRestrict (fun w : X => w))
        exact (e₁.open_source.inter e₂.open_source).isOpenEmbedding_subtypeVal)).aql z := by
  let W := e₁.source ∩ e₂.source
  let z : W := ⟨x, hx₁, hx₂⟩
  let w₁ : C(W, e₁.source) :=
    ⟨fun w => ⟨w.1, w.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  let w₂ : C(W, e₂.source) :=
    ⟨fun w => ⟨w.1, w.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hw₁ : _root_.Topology.IsOpenEmbedding w₁ := by
    apply e₁.open_source.isOpenEmbedding_subtypeVal.of_comp w₁
    change _root_.Topology.IsOpenEmbedding
      ((e₁.source ∩ e₂.source).domRestrict (fun w : X => w))
    exact (e₁.open_source.inter e₂.open_source).isOpenEmbedding_subtypeVal
  have hw₂ : _root_.Topology.IsOpenEmbedding w₂ := by
    apply e₂.open_source.isOpenEmbedding_subtypeVal.of_comp w₂
    change _root_.Topology.IsOpenEmbedding
      ((e₁.source ∩ e₂.source).domRestrict (fun w : X => w))
    exact (e₁.open_source.inter e₂.open_source).isOpenEmbedding_subtypeVal
  let c₁ := (az9 e₁).comp w₁
  let c₂ := (az9 e₂).comp w₂
  have hc₁ : _root_.Topology.IsOpenEmbedding c₁ := by
    exact e₁.isOpenEmbedding_restrict.comp hw₁
  have hc₂ : _root_.Topology.IsOpenEmbedding c₂ := by
    exact e₂.isOpenEmbedding_restrict.comp hw₂
  have hcomp : c₁ = c₂ := by
    ext w
    exact h₁ w.1
  have hleft := aqA.pullback_comp O w₁ (az9 e₁)
    hw₁ e₁.isOpenEmbedding_restrict z
  have hlocal :
      ((O.pullback (az9 e₁) e₁.isOpenEmbedding_restrict).pullback w₁ hw₁).aql z =
        ((O.pullback (az9 e₂) e₂.isOpenEmbedding_restrict).pullback w₂ hw₂).aql z := by
    have aap : (O.pullback c₁ hc₁).aql z =
        (O.pullback c₂ hc₂).aql z := by
      exact adwB O c₁ c₂ hc₁ hc₂ hcomp z
    have hright := aqA.pullback_comp O w₂ (az9 e₂)
      hw₂ e₂.isOpenEmbedding_restrict z
    exact hleft.trans (aap.trans hright.symm)
  exact hlocal
theorem rwb
    {X : Type u} {Y : Type u} [Qd X] [Qd Y]
    [T2Space X] [T2Space Y] [Qf X] [Qf Y]
    (f : X → Y) (hf : IsLocalHomeomorph f) (O : aqA Y) :
    ∃ Q : aqA X,
      ∀ x : X, ∃ e : Qb X Y, ∃ hx : x ∈ e.source, f = e ∧
        aJX (az9 e) e.isOpenEmbedding_restrict.injective
          ⟨x, hx⟩ 3
          ((bRi
            (⟨Subtype.val, continuous_subtype_val⟩ : C(e.source, X))
            e.open_source.isOpenEmbedding_subtypeVal
            ⟨x, hx⟩ 3).symm
            (Q.aql x)) = O.aql ((az9 e) ⟨x, hx⟩) := by
  let e (x : X) : Qb X Y := (hf x).choose
  have he (x : X) : x ∈ (e x).source := (hf x).choose_spec.1
  have hfe (x : X) : f = e x := (hf x).choose_spec.2
  let U (x : X) : Set X := (e x).source
  let bsc : ∀ x : X, aqA (U x) := fun x => by
    letI : Qf (U x) := (e x).open_source.locallyCompactSpace
    exact O.pullback (az9 (e x)) (e x).isOpenEmbedding_restrict
  have hU : ∀ x : X, IsOpen (U x) := fun x => (e x).open_source
  have hcover : ∀ x : X, ∃ i : X, x ∈ U i := fun x => ⟨x, he x⟩
  have lV : ∀ (i j : X) (x : X) (hi : x ∈ U i) (hj : x ∈ U j),
      (bsc i).b8p ⟨x, hi⟩ = (bsc j).b8p ⟨x, hj⟩ := by
    intro i j x hi hj
    let W := U i ∩ U j
    let z : W := ⟨x, hi, hj⟩
    let : Qf (U i) := (e i).open_source.locallyCompactSpace
    let : Qf (U j) := (e j).open_source.locallyCompactSpace
    let : Qf W := (hU i |>.inter (hU j)).locallyCompactSpace
    let wᵢ : C(W, U i) :=
      ⟨fun w => ⟨w.1, w.2.1⟩, continuous_subtype_val.subtype_mk _⟩
    let wⱼ : C(W, U j) :=
      ⟨fun w => ⟨w.1, w.2.2⟩, continuous_subtype_val.subtype_mk _⟩
    have hwᵢ : _root_.Topology.IsOpenEmbedding wᵢ := by
      apply (hU i).isOpenEmbedding_subtypeVal.of_comp wᵢ
      change _root_.Topology.IsOpenEmbedding
        ((U i ∩ U j).domRestrict (fun w : X => w))
      exact (hU i |>.inter (hU j)).isOpenEmbedding_subtypeVal
    have hwⱼ : _root_.Topology.IsOpenEmbedding wⱼ := by
      apply (hU j).isOpenEmbedding_subtypeVal.of_comp wⱼ
      change _root_.Topology.IsOpenEmbedding
        ((U i ∩ U j).domRestrict (fun w : X => w))
      exact (hU i |>.inter (hU j)).isOpenEmbedding_subtypeVal
    let bEo : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have cXw : _root_.Topology.IsOpenEmbedding bEo :=
      (hU i |>.inter (hU j)).isOpenEmbedding_subtypeVal
    let ekV : C(U i, X) := ⟨Subtype.val, continuous_subtype_val⟩
    let ekW : C(U j, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have i7D : Function.Injective ekV := Subtype.val_injective
    have i7E : Function.Injective ekW := Subtype.val_injective
    have hci : ekV.comp wᵢ = bEo := by ext w; rfl
    have hcj : ekW.comp wⱼ = bEo := by ext w; rfl
    have hli := congrArg (fun k => k (((bsc i).pullback wᵢ hwᵢ).aql z))
      (dKX wᵢ ekV hwᵢ.injective i7D z 3)
    have hlj := congrArg (fun k => k (((bsc j).pullback wⱼ hwⱼ).aql z))
      (dKX wⱼ ekW hwⱼ.injective i7E z 3)
    rw [ModuleCat.comp_apply, aqA.map_pullback] at hli
    rw [ModuleCat.comp_apply, aqA.map_pullback] at hlj
    have hli' : (bsc i).b8p ⟨x, hi⟩ =
        aJX bEo cXw.injective z 3 (((bsc i).pullback wᵢ hwᵢ).aql z) := by
      have eW7 : aJX (ekV.comp wᵢ)
          (i7D.comp hwᵢ.injective) z 3 (((bsc i).pullback wᵢ hwᵢ).aql z) =
          aJX bEo cXw.injective z 3
            (((bsc i).pullback wᵢ hwᵢ).aql z) := by
        cases hci
        rfl
      simpa [aqA.b8p, bEo, ekV, wᵢ, z] using hli.trans eW7
    have i7F : (bsc j).b8p ⟨x, hj⟩ =
        aJX bEo cXw.injective z 3 (((bsc j).pullback wⱼ hwⱼ).aql z) := by
      have eW7 : aJX (ekW.comp wⱼ)
          (i7E.comp hwⱼ.injective) z 3 (((bsc j).pullback wⱼ hwⱼ).aql z) =
          aJX bEo cXw.injective z 3
            (((bsc j).pullback wⱼ hwⱼ).aql z) := by
        cases hcj
        rfl
      simpa [aqA.b8p, bEo, ekW, wⱼ, z] using hlj.trans eW7
    have hlocal := rXr O (e i) (e j)
      (fun y => by rw [← hfe i, ← hfe j]) x hi hj
    have bbJ :
        ((bsc i).pullback wᵢ hwᵢ).aql z =
          ((bsc j).pullback wⱼ hwⱼ).aql z := by
      simpa [bsc, U, wᵢ, wⱼ] using hlocal
    have hmaps := congrArg (fun q => aJX bEo cXw.injective z 3 q)
      bbJ
    exact hli'.trans (hmaps.trans i7F.symm)
  let Q := aqA.glue U hU bsc hcover lV
  refine ⟨Q, ?_⟩
  intro x
  let ex := e x
  let hx := he x
  let : Qf ex.source := ex.open_source.locallyCompactSpace
  let inc : C(ex.source, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let ntF : _root_.Topology.IsOpenEmbedding inc := ex.open_source.isOpenEmbedding_subtypeVal
  let z : ex.source := ⟨x, hx⟩
  refine ⟨ex, hx, hfe x, ?_⟩
  have a7D := aqA.rXs U hU bsc hcover lV x x hx
  have hmap := aqA.map_pullback O (az9 ex)
    ex.isOpenEmbedding_restrict z
  change aJX (az9 ex) ex.isOpenEmbedding_restrict.injective z 3
    ((bRi inc ntF z 3).symm (Q.aql x)) = O.aql ((az9 ex) z)
  have hinv : (bRi inc ntF z 3).symm (Q.aql x) =
      (bsc x).aql z := by
    apply (bRi inc ntF z 3).injective
    rw [LinearEquiv.apply_symm_apply, a7D]
    rfl
  rw [hinv]
  exact hmap
theorem adv2
    {X : Type u} {Y : Type u} [Qd X] [Qd Y]
    [T2Space X] [T2Space Y] [Qf X] [Qf Y]
    (f : X → Y) (hf : IsLocalHomeomorph f) (O : aqA Y) :
    ∃ Q : aqA X, ntE f O Q := by
  let I := {e : Qb X Y // f = e}
  let U : I → Set X := fun i => i.1.source
  let bsc : ∀ i : I, aqA (U i) := fun i => by
    letI : Qf (U i) := i.1.open_source.locallyCompactSpace
    exact O.pullback (az9 i.1) i.1.isOpenEmbedding_restrict
  have hU : ∀ i : I, IsOpen (U i) := fun i => i.1.open_source
  have hcover : ∀ x : X, ∃ i : I, x ∈ U i := by
    intro x
    obtain ⟨e, hx, hfe⟩ := hf x
    exact ⟨⟨e, hfe⟩, hx⟩
  have lV : ∀ (i j : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j),
      (bsc i).b8p ⟨x, hi⟩ = (bsc j).b8p ⟨x, hj⟩ := by
    intro i j x hi hj
    let W := U i ∩ U j
    let z : W := ⟨x, hi, hj⟩
    let : Qf (U i) := i.1.open_source.locallyCompactSpace
    let : Qf (U j) := j.1.open_source.locallyCompactSpace
    let : Qf W := (hU i |>.inter (hU j)).locallyCompactSpace
    let wᵢ : C(W, U i) :=
      ⟨fun w => ⟨w.1, w.2.1⟩, continuous_subtype_val.subtype_mk _⟩
    let wⱼ : C(W, U j) :=
      ⟨fun w => ⟨w.1, w.2.2⟩, continuous_subtype_val.subtype_mk _⟩
    have hwᵢ : _root_.Topology.IsOpenEmbedding wᵢ := by
      apply (hU i).isOpenEmbedding_subtypeVal.of_comp wᵢ
      change _root_.Topology.IsOpenEmbedding
        ((U i ∩ U j).domRestrict (fun w : X => w))
      exact (hU i |>.inter (hU j)).isOpenEmbedding_subtypeVal
    have hwⱼ : _root_.Topology.IsOpenEmbedding wⱼ := by
      apply (hU j).isOpenEmbedding_subtypeVal.of_comp wⱼ
      change _root_.Topology.IsOpenEmbedding
        ((U i ∩ U j).domRestrict (fun w : X => w))
      exact (hU i |>.inter (hU j)).isOpenEmbedding_subtypeVal
    let bEo : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have cXw : _root_.Topology.IsOpenEmbedding bEo :=
      (hU i |>.inter (hU j)).isOpenEmbedding_subtypeVal
    let ekV : C(U i, X) := ⟨Subtype.val, continuous_subtype_val⟩
    let ekW : C(U j, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have i7D : Function.Injective ekV := Subtype.val_injective
    have i7E : Function.Injective ekW := Subtype.val_injective
    have hci : ekV.comp wᵢ = bEo := by ext w; rfl
    have hcj : ekW.comp wⱼ = bEo := by ext w; rfl
    have hli := congrArg (fun k => k (((bsc i).pullback wᵢ hwᵢ).aql z))
      (dKX wᵢ ekV hwᵢ.injective i7D z 3)
    have hlj := congrArg (fun k => k (((bsc j).pullback wⱼ hwⱼ).aql z))
      (dKX wⱼ ekW hwⱼ.injective i7E z 3)
    rw [ModuleCat.comp_apply, aqA.map_pullback] at hli
    rw [ModuleCat.comp_apply, aqA.map_pullback] at hlj
    have hli' : (bsc i).b8p ⟨x, hi⟩ =
        aJX bEo cXw.injective z 3 (((bsc i).pullback wᵢ hwᵢ).aql z) := by
      have eW7 : aJX (ekV.comp wᵢ)
          (i7D.comp hwᵢ.injective) z 3 (((bsc i).pullback wᵢ hwᵢ).aql z) =
          aJX bEo cXw.injective z 3
            (((bsc i).pullback wᵢ hwᵢ).aql z) := by
        cases hci
        rfl
      simpa [aqA.b8p, bEo, ekV, wᵢ, z] using hli.trans eW7
    have i7F : (bsc j).b8p ⟨x, hj⟩ =
        aJX bEo cXw.injective z 3 (((bsc j).pullback wⱼ hwⱼ).aql z) := by
      have eW7 : aJX (ekW.comp wⱼ)
          (i7E.comp hwⱼ.injective) z 3 (((bsc j).pullback wⱼ hwⱼ).aql z) =
          aJX bEo cXw.injective z 3
            (((bsc j).pullback wⱼ hwⱼ).aql z) := by
        cases hcj
        rfl
      simpa [aqA.b8p, bEo, ekW, wⱼ, z] using hlj.trans eW7
    have hlocal := rXr O i.1 j.1
      (fun y => by rw [← i.2, ← j.2]) x hi hj
    have bbJ :
        ((bsc i).pullback wᵢ hwᵢ).aql z =
          ((bsc j).pullback wⱼ hwⱼ).aql z := by
      simpa [bsc, U, wᵢ, wⱼ] using hlocal
    have hmaps := congrArg (fun q => aJX bEo cXw.injective z 3 q)
      bbJ
    exact hli'.trans (hmaps.trans i7F.symm)
  let Q := aqA.glue U hU bsc hcover lV
  refine ⟨Q, ?_⟩
  unfold ntE
  intro x e hx hfe
  let i : I := ⟨e, hfe⟩
  let : Qf e.source := e.open_source.locallyCompactSpace
  let inc : C(e.source, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let hinc : _root_.Topology.IsOpenEmbedding inc := e.open_source.isOpenEmbedding_subtypeVal
  let z : e.source := ⟨x, hx⟩
  have a7D := aqA.rXs U hU bsc hcover lV i x hx
  have hmap := aqA.map_pullback O (az9 e)
    e.isOpenEmbedding_restrict z
  change aJX (az9 e) e.isOpenEmbedding_restrict.injective z 3
    ((bRi inc hinc z 3).symm (Q.aql x)) = O.aql ((az9 e) z)
  have hinv : (bRi inc hinc z 3).symm (Q.aql x) =
      (bsc i).aql z := by
    apply (bRi inc hinc z 3).injective
    rw [LinearEquiv.apply_symm_apply, a7D]
    rfl
  rw [hinv]
  exact hmap
theorem adv4
    {X Y : Type} [Qd X] [Qd Y]
    [T2Space X] [T2Space Y] [Qf X] [Qf Y]
    (p : X → Y) (hp : IsLocalHomeomorph p) (O : aqA Y)
    (Q : aqA X) (hQ : ntE p O Q)
    (τ : X ≃ₜ X) (hfix : ∀ x, p (τ x) = p x) (x : X) :
    aJX (⟨τ, τ.continuous⟩ : C(X, X)) τ.injective x 3
      (Q.aql x) = Q.aql (τ x) := by
  obtain ⟨e, he, hpe⟩ := hp (τ x)
  let et := τ.toOpenPartialHomeomorph.trans e
  have het : x ∈ et.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨by simp, he⟩
  have hpet : p = et := by
    funext y
    calc
      p y = p (τ y) := (hfix y).symm
      _ = e (τ y) := congrFun hpe (τ y)
      _ = et y := rfl
  have adwD := hQ x et het hpet
  have adwE := hQ (τ x) e he hpe
  let aT : C(et.source, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let aE : C(e.source, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let u : C(et.source, e.source) :=
    ⟨fun z => ⟨τ z.1, by
      exact z.2.2⟩, by fun_prop⟩
  let hA : _root_.Topology.IsOpenEmbedding aT := et.open_source.isOpenEmbedding_subtypeVal
  let hB : _root_.Topology.IsOpenEmbedding aE := e.open_source.isOpenEmbedding_subtypeVal
  let ePC : C(X, X) := ⟨τ, τ.continuous⟩
  have htu : ePC.comp aT = aE.comp u := by
    ext z
    rfl
  have hu : _root_.Topology.IsOpenEmbedding u := by
    apply _root_.Topology.IsOpenEmbedding.of_comp u hB
    change _root_.Topology.IsOpenEmbedding (ePC.comp aT)
    exact τ.isOpenEmbedding.comp hA
  let zT : et.source := ⟨x, het⟩
  let zE : e.source := ⟨τ x, he⟩
  let qT := (bRi aT hA zT 3).symm (Q.aql x)
  let qE := (bRi aE hB zE 3).symm (Q.aql (τ x))
  have hT : aJX (az9 et) et.isOpenEmbedding_restrict.injective
      zT 3 qT = O.aql ((az9 et) zT) := by
    simpa [qT, zT, aT, ntD] using adwD
  have hE : aJX (az9 e) e.isOpenEmbedding_restrict.injective
      zE 3 qE = O.aql ((az9 e) zE) := by
    simpa [qE, zE, aE, ntD] using adwE
  let ce := az9 e
  let cet := az9 et
  have lC : cet = ce.comp u := by
    ext z
    rfl
  have adwF : aJX cet
      et.isOpenEmbedding_restrict.injective zT 3 =
      aJX u hu.injective zT 3 ≫
        aJX ce e.isOpenEmbedding_restrict.injective (u zT) 3 := by
    rw [dKX]
    cases lC
    rfl
  have aap : aJX ce e.isOpenEmbedding_restrict.injective zE 3
      (aJX u hu.injective zT 3 qT) =
      aJX ce e.isOpenEmbedding_restrict.injective zE 3 qE := by
    have ht := congrArg (fun k => k qT) adwF
    rw [ModuleCat.comp_apply] at ht
    exact ht.symm.trans (hT.trans hE.symm)
  have hq : aJX u hu.injective zT 3 qT = qE := by
    apply (bRi ce e.isOpenEmbedding_restrict zE 3).injective
    exact aap
  have kyq : aJX aT hA.injective zT 3 qT = Q.aql x := by
    exact (bRi aT hA zT 3).apply_symm_apply _
  have adwG : aJX aE hB.injective zE 3 qE = Q.aql (τ x) := by
    exact (bRi aE hB zE 3).apply_symm_apply _
  have hcomp' : aJX aT hA.injective zT 3 ≫
      aJX ePC τ.injective x 3 =
      aJX u hu.injective zT 3 ≫
        aJX aE hB.injective zE 3 := by
    exact (dKX aT ePC hA.injective τ.injective zT 3).trans
      (dKX u aE hu.injective hB.injective zT 3).symm
  have hfinal := congrArg (fun k => k qT) hcomp'
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, kyq, hq] at hfinal
  exact hfinal.trans adwG
end Poincare.Topology.Orientation.ProjectivePlane
end
end
section
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT
theorem advD : advE.{u} := by
  intro advF M _ _ _ _ _ _ _
  letI : Qh M := borel M
  letI : Qk M := ⟨rfl⟩
  letI : T3Space M := inferInstance
  letI : SecondCountableTopology M := inferInstance
  obtain ⟨N, ⟨I⟩⟩ := advF M
  obtain ⟨R⟩ := I.reduction
  obtain ⟨d⟩ := R.reduction
  exact ⟨Diffeomorph.trans I.global.certificate.cH0 d⟩
end PoincareMT
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
theorem abyr
    {X E ι : Type*} [Qd X] [T2Space X]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (e : ι → Qb X V3)
    {C L : Set X} (hC : Qj C) (hL : IsClosed L)
    {q : ℝ → X} (lP : L ∪ q '' I ⊆ interior C)
    (hzero : q 0 ∈ frontier L) (hone : q 1 ∈ frontier L)
    (kZ : ∀ t ∈ Ioo (0 : ℝ) 1, q t ∉ L)
    (S : Fin 2 → Set X) (hSL : ∀ i, S i ⊆ frontier L)
    (K P D A : SimplicialComplex ℝ E) (B : Fin 2 → SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hPK : P ≤ K) (hDK : D ≤ K) (hAK : A ≤ K)
    (hBK : ∀ i, B i ≤ K) (F : X → E) (hF : Qr F)
    (H : C ≃ₜ K.space) (g : E → C)
    (hHF : ∀ x : C, (H x : E) = F x)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (hP : P.space = F '' L) (hD : D.space = F '' frontier L)
    (hA : A.space = F '' (q '' I)) (hB : ∀ i, (B i).space = F '' S i)
    (abp : ∀ x ∈ C, ∃ (i : ι) (V : Set X) (a : E →ᴬ[ℝ] V3),
      IsOpen V ∧ x ∈ V ∧ V ⊆ (e i).source ∧ EqOn (a ∘ F) (e i) V) :
    ∃ (N : SimplicialComplex ℝ E) (J : (C \ interior L : Set X) ≃ₜ N.space)
      (v : E → (C \ interior L : Set X)),
      N ≤ K ∧ N.faces.Finite ∧ N.space = F '' (C \ interior L) ∧
      D ≤ N ∧ A ≤ N ∧ (∀ i, B i ≤ N) ∧
      (∀ x : (C \ interior L : Set X), (J x : E) = F x) ∧
      Qi v N.space ∧
      (∀ z : N.space, (v z : X) = (J.symm z : X)) ∧
      e5 e (fun z => (v z : X)) N.space ∧
      ∀ z ∈ N.space, (v z : X) = (g z : X) := by
  have hLC : L ⊆ interior C := fun _ hx => lP (Or.inl hx)
  have hqC : MapsTo q I C := fun t ht =>
    interior_subset (lP (Or.inr ⟨t, ht, rfl⟩))
  have cW : frontier L ⊆ C \ interior L :=
    fun _ hx => ⟨interior_subset (hLC (hL.frontier_subset hx)), hx.2⟩
  have gOt : q '' I ⊆ C \ interior L := by
    rintro x ⟨t, ht, rfl⟩
    refine ⟨hqC ht, ?_⟩
    by_cases ht0 : t = 0
    · subst t
      exact hzero.2
    by_cases ht1 : t = 1
    · subst t
      exact hone.2
    intro htL
    exact kZ t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
      (interior_subset htL)
  obtain ⟨N, J, hNK, hN, hNs, hJF, hmarks⟩ :=
    abut hC hLC K P hK hPK F hF H hHF hP
  have hDN : D ≤ N := hmarks D hDK (hD.subset.trans (image_mono cW))
  have hAN : A ≤ N := hmarks A hAK (hA.subset.trans (image_mono gOt))
  have hBN (i : Fin 2) : B i ≤ N :=
    hmarks (B i) (hBK i) ((hB i).subset.trans (image_mono ((hSL i).trans cW)))
  let x0 : (C \ interior L : Set X) := ⟨q 0, cW hzero⟩
  obtain ⟨v, hvc, hv, bY1⟩ := c4w e N hN J F
    (Subset.refl (C \ interior L)) x0 hJF (fun x hx => abp x hx.1)
  have hgF (x : X) (hx : x ∈ C) : (g (F x) : X) = x := by
    have h := hg (H ⟨x, hx⟩)
    rw [H.symm_apply_apply] at h
    simpa only [hHF] using h
  refine ⟨N, J, v, hNK, hN, hNs, hDN, hAN, hBN, hJF, hvc, hv, bY1, ?_⟩
  intro z hz
  have hFJ : F (J.symm ⟨z, hz⟩) = z :=
    (hJF (J.symm ⟨z, hz⟩)).symm.trans
      (congrArg Subtype.val (J.apply_symm_apply ⟨z, hz⟩))
  have hgJ := hgF (J.symm ⟨z, hz⟩) (J.symm ⟨z, hz⟩).property.1
  rw [hFJ] at hgJ
  exact (hv ⟨z, hz⟩).trans hgJ.symm
end PoincareMT.aY
end
section
open Set
namespace Geometry
theorem e5.gVk
    {E F X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
    [FiniteDimensional ℝ F] [Qd X]
    {e : ι → Qb X F} {f : E → X} {S : Set E}
    (hf : e5 e f S) (B : Qb X F)
    (lV : ∀ i, (e i).symm.trans B ∈ jz F)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hKS : K.space ⊆ S)
    (himage : MapsTo f K.space B.source) :
    fF (B ∘ f) K.space := by
  apply K.duf hK
  intro x
  let inc : K.space → S := Set.inclusion hKS
  have hinc : Qr inc := continuous_subtype_val.subtype_mk _
  obtain ⟨i, N, V, _, _, hV, hxV, hVN, hfi, aae⟩ :=
    hf.coordinates (inc x)
  obtain ⟨J, W, hJ, hJK, hW, hxW, hWJ, hJV⟩ :=
    K.a7f hK x (hV.preimage hinc) hxV
  have hJN : J.space ⊆ N.space := by
    intro y hy
    have hyV : inc ⟨y, hJK hy⟩ ∈ V := hJV
      (show (⟨y, hJK hy⟩ : K.space) ∈ Subtype.val ⁻¹' J.space from hy)
    exact hVN ⟨inc ⟨y, hJK hy⟩, hyV, rfl⟩
  have apo := ((aTW F _).mp (lV i)).1
  have akj := apo.afH (aae.restrict J hJ hJN) (by
    intro y hy
    change e i (f y) ∈ (e i).target ∧ (e i).symm (e i (f y)) ∈ B.source
    refine ⟨(e i).mapsTo (hfi (hJN hy)), ?_⟩
    rw [(e i).left_inv (hfi (hJN hy))]
    exact himage (hJK hy))
  have nT : fF (B ∘ f) J.space := akj.congr (by
    intro y hy
    change B ((e i).symm (e i (f y))) = B (f y)
    rw [(e i).left_inv (hfi (hJN hy))])
  obtain ⟨M, hM, hMJ, oA⟩ := nT
  exact ⟨M, W, hM, hW, hxW, fun y hy => hMJ.symm.subset (hWJ hy), oA⟩
end Geometry
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
open Classical in
theorem abyF
    {E V X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qa V] [Qc ℝ V]
    [FiniteDimensional ℝ V] [Qd X]
    (e : ι → Qb X V)
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {C W : Set X} (H : C ≃ₜ K.space) (g : E → C)
    (hg : ∀ z : K.space, (g z : X) = (H.symm z : X))
    (F : X → E) (hHF : ∀ y : C, (H y : E) = F y)
    (A : Set E) {f : E → ℝ} (hf : K.n9 f)
    (hzero : ∀ v ∈ K.vertices, v ∉ A → f v = 0)
    (ac6 : ∀ p ∈ K.vertices, p ∈ A →
      ∃ G : Qb X V,
        MapsTo (fun z => (g z : X)) (K.jZ p).space G.source ∧
        (K.jZ p).n9 (fun z => G (g z)) ∧
        (∀ i, (e i).symm.trans G ∈ jz V) ∧
        G.source ⊆ interior C ∩ W)
    (x : K.space) (hx : f x ≠ 0)
    (hreg : ∀ v ∈ K.vertices, f v ≠ f x) :
    ∃ (b : V →ᴬ[ℝ] ℝ) (w : V) (Q : Qb X V),
      b.contLinear w = 1 ∧ (g x : X) ∈ Q.source ∧ b (Q (g x)) = 0 ∧
      Q.source ⊆ interior C ∩ W ∧ MapsTo F Q.source K.space ∧
      (∀ i, (e i).symm.trans Q ∈ jz V) ∧
      ∀ y ∈ Q.source, b (Q y) = f (F y) - f x := by
  classical
  obtain ⟨p, hpK, hpA, O, hO, xQ, hOT⟩ :=
    K.m1S hK hf A hzero x hx
  obtain ⟨G, hsource, jU, lV, lU⟩ := ac6 p hpK hpA
  let T := K.jZ p
  have hTK : T ≤ K := fun _ hs => hs.1
  have hxT : (x : E) ∈ T.space := hOT (mem_image_of_mem Subtype.val xQ)
  have hfT : T.n9 f := fun s hs => hf s (hTK hs)
  have iJ3 : ∀ v ∈ T.vertices, f v ≠ f x := fun v hv => hreg v (hTK hv)
  obtain ⟨b, w, Q, hbw, _, hxQ, _, hbQ, hQG, hQF, akn, ju, _, _⟩ :=
    K.rfA e hK H g hg F hHF T T hTK le_rfl
      x hxT hO xQ hOT G hsource (fun y hy => (lU hy).1)
      jU lV hfT iJ3 0 (fun _ _ => rfl)
  refine ⟨b, w, Q, hbw, hxQ, hbQ, ?_, ?_, akn, ju⟩
  · exact fun y hy => lU (hQG hy).1
  · exact fun y hy => zV hTK (hQF hy)
end PoincareMT.aY
end
section
open Set Geometry
namespace ContinuousLinearMap
theorem abuG
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (ell : E →L[ℝ] ℝ) (v d : E) (hv : ell v = 1) (hd : ell d < 0) :
    ∃ H : E ≃ₜ E, H.toOpenPartialHomeomorph ∈ jz E ∧
      (∀ x, ell (H x) = ell x) ∧ (∀ x, ell x = 0 → H x = x) ∧
      ∀ t : ℝ, 0 ≤ t → H (t • d) = (t * ell d) • v := by
  let k : E := (ell d)⁻¹ • d - v
  have hk : ell k = 0 := by
    simp only [k, map_sub, map_smul, hv, smul_eq_mul, inv_mul_cancel₀ hd.ne, sub_self]
  obtain ⟨H, hPL, hH, _, ju⟩ :=
    ell.mKg k 0 hk (map_zero ell)
  refine ⟨H, hPL, ju, ?_, ?_⟩
  · intro x hx
    rw [hH, hx, min_self, max_self, zero_smul, zero_smul, sub_zero, sub_zero]
  · intro t ht
    have htd : t * ell d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hd.le
    rw [hH, map_smul, smul_eq_mul, min_eq_left htd, smul_zero, sub_zero]
    dsimp only [k]
    rw [smul_sub, smul_smul]
    have hcancel : (t * ell d) * (ell d)⁻¹ = t := by
      rw [mul_assoc, mul_inv_cancel₀ hd.ne, mul_one]
    rw [hcancel]
    abel
end ContinuousLinearMap
end
section
open Set Geometry
namespace ContinuousLinearMap
theorem mQo
    {E : Type*} [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (ell : E →L[ℝ] ℝ) (u v : E) (hu : ell u < 0) (hv : 0 < ell v) :
    ∃ w : E, ell w = 1 ∧ ∃ H : E ≃ₜ E,
      H.toOpenPartialHomeomorph ∈ jz E ∧ H 0 = 0 ∧
      (∀ x, ell (H x) = ell x) ∧
      (∀ t : ℝ, 0 ≤ t → H (t • u) = (t * ell u) • w) ∧
      ∀ t : ℝ, 0 ≤ t → H (t • v) = (t * ell v) • w := by
  let w : E := (ell v)⁻¹ • v
  have hu0 : ell u ≠ 0 := ne_of_lt hu
  have hv0 : ell v ≠ 0 := ne_of_gt hv
  have hw : ell w = 1 := by
    simp only [w, map_smul, smul_eq_mul, inv_mul_cancel₀ hv0]
  let a : E := (ell u)⁻¹ • u - w
  let b : E := (ell v)⁻¹ • v - w
  have ha : ell a = 0 := by
    simp only [a, map_sub, map_smul, smul_eq_mul, hw, inv_mul_cancel₀ hu0, sub_self]
  have hb : ell b = 0 := by
    simp only [b, map_sub, map_smul, smul_eq_mul, hw, inv_mul_cancel₀ hv0, sub_self]
  obtain ⟨H, hPL, hH, _, ju⟩ := ell.mKg a b ha hb
  refine ⟨w, hw, H, hPL, ?_, ju, ?_, ?_⟩
  · simp only [hH, map_zero, min_self, max_self, zero_smul, sub_zero]
  · intro t ht
    have htu : ell (t • u) ≤ 0 := by
      simpa only [map_smul, smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos ht hu.le
    rw [hH, min_eq_left htu, max_eq_right htu, zero_smul, sub_zero]
    simp only [map_smul, smul_eq_mul]
    change t • u - (t * ell u) • ((ell u)⁻¹ • u - w) = (t * ell u) • w
    rw [smul_sub, smul_smul, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
    abel
  · intro t ht
    have htv : 0 ≤ ell (t • v) := by
      simpa only [map_smul, smul_eq_mul] using mul_nonneg ht hv.le
    rw [hH, min_eq_right htv, max_eq_left htv, zero_smul, sub_zero]
    simp only [map_smul, smul_eq_mul]
    change t • v - (t * ell v) • ((ell v)⁻¹ • v - w) = (t * ell v) • w
    rw [smul_sub, smul_smul, mul_assoc, mul_inv_cancel₀ hv0, mul_one]
    abel
end ContinuousLinearMap
end
section
open Set Geometry
namespace OpenPartialHomeomorph
variable {X E : Type*} [Qd X]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
theorem rdI (H : Qb X E)
    {P : Set X} (ell : E →ᴬ[ℝ] ℝ) (hell : ell.toAffineMap.linear ≠ 0)
    (kF : ∀ x ∈ H.source, x ∈ P ↔ 0 ≤ ell (H x))
    {x : X} (hx : x ∈ H.source) : x ∈ interior P ↔ 0 < ell (H x) := by
  have cW := H.aN7 ell hell kF
  constructor
  · intro hi
    have hp : x ∈ P := interior_subset hi
    have hn : x ∉ frontier P := (mem_interior_iff_notMem_frontier hp).mp hi
    refine lt_of_le_of_ne ((kF x hx).mp hp) ?_
    intro hz
    exact hn ((cW.apply_mem_iff hx).mp hz.symm)
  · intro hpos
    have hp : x ∈ P := (kF x hx).mpr hpos.le
    apply (mem_interior_iff_notMem_frontier hp).mpr
    intro hf
    exact (ne_of_gt hpos) ((cW.apply_mem_iff hx).mpr hf)
end OpenPartialHomeomorph
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.compl_interior
    {X ι : Type*} [Qd X]
    {e : ι → Qb X V3} {P : Set X}
    (hP : j3 e P) :
    j3 e (interior P)ᶜ ∧ frontier (interior P)ᶜ = frontier P := by
  have fq : ∀ x ∈ frontier P,
      ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3) (H : Qb X V3),
        ell.contLinear v = 1 ∧ x ∈ H.source ∧ ell (H x) = 0 ∧
        (∀ i, (e i).symm.trans H ∈ jz V3) ∧
        ∀ y ∈ H.source, y ∈ (interior P)ᶜ ↔ 0 ≤ ell (H y) := by
    intro x hx
    obtain ⟨ell, v, H, hv, hxH, hzero, lV, kF⟩ := hP.halfspace x hx
    have hell : ell.toAffineMap.linear ≠ 0 := by
      intro h
      have hval : ell.toAffineMap.linear v = 1 := hv
      rw [h] at hval
      norm_num at hval
    refine ⟨-ell, -v, H, ?_, hxH, ?_, lV, ?_⟩
    · simp only [ContinuousAffineMap.neg_contLinear, neg_apply,
        map_neg, neg_neg, hv]
    · change -ell (H x) = 0
      rw [hzero, neg_zero]
    · intro y hy
      change y ∉ interior P ↔ 0 ≤ -ell (H y)
      rw [H.rdI ell hell kF hy]
      exact not_lt.trans neg_nonneg.symm
  have hsub : frontier (interior P)ᶜ ⊆ frontier P := by
    rw [frontier_compl]
    exact frontier_interior_subset
  refine ⟨⟨hP.cover, hP.compatible, isOpen_interior.isClosed_compl,
    fun x hx => fq x (hsub hx)⟩, Subset.antisymm hsub ?_⟩
  intro x hx
  obtain ⟨ell, v, H, hv, hxH, hzero, _, kF⟩ := fq x hx
  have hell : ell.toAffineMap.linear ≠ 0 := by
    intro h
    have hval : ell.toAffineMap.linear v = 1 := hv
    rw [h] at hval
    norm_num at hval
  exact ((H.aN7 ell hell kF).apply_mem_iff hxH).mp hzero
end PoincareMT.aY
end
section
open Set Geometry
namespace OpenPartialHomeomorph
theorem blG
    {X E : Type*} [Qd X]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    (A B : Qb X E)
    (hAB : A.symm.trans B ∈ jz E)
    {U : Set X} (hU : IsOpen U) :
    A.symm.trans (B.restrOpen U hU) ∈ jz E := by
  obtain ⟨hf, hg⟩ := (aTW E _).mp hAB
  apply (aTW E _).mpr
  exact ⟨hf.mono (A.symm.trans (B.restrOpen U hU)).open_source
      (fun _ hx => ⟨hx.1, hx.2.1⟩),
    hg.mono (A.symm.trans (B.restrOpen U hU)).open_target
      (fun _ hx => ⟨hx.1.1, hx.2⟩)⟩
end OpenPartialHomeomorph
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qd X]
  {e : ι → Qb X V3} {P R : Set X}
theorem j3.kbS
    (hP : j3 e P) (hR : j3 e R)
    (hB : frontier R ⊆ interior P) : j3 e (P ∩ R) := by
  refine ⟨hR.cover, hR.compatible, hP.closed.inter hR.closed, ?_⟩
  intro x hx
  rw [Set.f5F hP.closed hR.closed hB] at hx
  rcases hx with hxR | hxP
  · obtain ⟨ell, v, B, hv, hxB, hzero, hBe, hBR⟩ := hR.halfspace x hxR
    let C := B.restrOpen (interior P) isOpen_interior
    refine ⟨ell, v, C, hv, ⟨hxB, hB hxR⟩, hzero, ?_, ?_⟩
    · intro i
      exact (e i).blG B (hBe i) isOpen_interior
    · intro y hy
      change (y ∈ P ∧ y ∈ R) ↔ 0 ≤ ell (B y)
      exact ⟨fun h => (hBR y hy.1).mp h.2,
        fun h => ⟨interior_subset hy.2, (hBR y hy.1).mpr h⟩⟩
  · obtain ⟨ell, v, B, hv, hxB, hzero, hBe, hBP⟩ := hP.halfspace x hxP.1
    have dhA : x ∈ interior R :=
      Set.m0B hB hxP
    let C := B.restrOpen (interior R) isOpen_interior
    refine ⟨ell, v, C, hv, ⟨hxB, dhA⟩, hzero, ?_, ?_⟩
    · intro i
      exact (e i).blG B (hBe i) isOpen_interior
    · intro y hy
      change (y ∈ P ∧ y ∈ R) ↔ 0 ≤ ell (B y)
      exact ⟨fun h => (hBP y hy.1).mp h.1,
        fun h => ⟨(hBP y hy.1).mpr h, interior_subset hy.2⟩⟩
end PoincareMT.aY
end
section
open Set
namespace PoincareMT.aY
variable {Y : Type*} [Qd Y]
theorem bKn.fjR
    (j6 : bKn Y) : ¬ Qj (univ : Set Y) := by
  intro hY
  obtain ⟨D, _, hYD, hconn, _⟩ := j6 univ hY
  obtain ⟨x, hx⟩ := hconn.nonempty
  exact hx (interior_subset (hYD (mem_univ x)))
theorem bKn.rdG
    [Qn Y] (j6 : bKn Y)
    {K : Set Y} (hK : Qj K) (hne : K.Nonempty) :
    (frontier K).Nonempty := by
  apply nonempty_frontier_iff.mpr
  refine ⟨hne, ?_⟩
  intro hKU
  rw [hKU] at hK
  exact j6.fjR hK
end PoincareMT.aY
end
section
open Set Geometry Geometry.SimplicialComplex
namespace PoincareMT.aY
variable {E X : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qt E]
theorem abBz
    (K R T : SimplicialComplex ℝ E) (hdim : Module.finrank ℝ E = 2)
    (L C : {s : K.faces // s.val.card = 3} → SimplicialComplex ℝ E)
    (Q : {s : K.faces // s.val.card = 2} → SimplicialComplex ℝ E)
    (hLR : ∀ s, L s ≤ R)
    (hLS : ∀ s, (L s).space = frontier (convexHull ℝ (s.val.val : Set E)))
    (hQR : ∀ s, Q s ≤ R)
    (hQS : ∀ s, (Q s).space = convexHull ℝ (s.val.val : Set E))
    (q7 : T.faces = ⋃ s, (C s).faces)
    (hcone : ∀ s z, z ∈ (C s).faces ↔ z.Nonempty ∧
      (z.erase (s.val.val.centroid ℝ id) = ∅ ∨
        z.erase (s.val.val.centroid ℝ id) ∈ (L s).faces))
    (g0 g : E → X) (F : Set X)
    (fq : ∀ s : {s : K.faces // s.val.card = 3},
      EqOn g g0 (frontier (convexHull ℝ (s.val.val : Set E))))
    (cMO : ∀ s : {s : K.faces // s.val.card = 3}, g (s.val.val.centroid ℝ id) ∉ F)
    (aeu : ∀ x ∈ K.vertices, g0 x ∉ F)
    (f6m : ∀ s ∈ K.faces, s.card = 2 →
      ∀ x ∈ convexHull ℝ (s : Set E), g0 x ∈ F →
      ∀ y ∈ convexHull ℝ (s : Set E), g0 y ∈ F → x = y) :
    ∀ z ∈ T.faces, z.card = 2 → ∃ x ∈ z, g x ∉ F := by
  intro z hz hcard
  rw [q7] at hz
  obtain ⟨s, hs⟩ := mem_iUnion.mp hz
  apply (L s).abBS (C s) (hcone s) (g ⁻¹' F) (cMO s) _ z hs hcard
  obtain ⟨J, hJ, hJK, hJS, _, e1N, _⟩ :=
    K.m2H hdim s.val.property s.property
  let QJ : {e : J.faces // e.val.card = 2} → SimplicialComplex ℝ E :=
    fun e => Q ⟨⟨e.val.val, hJK e.val.property⟩, e.property⟩
  have abBT : Disjoint J.vertices (g ⁻¹' F) := by
    apply disjoint_left.mpr
    intro x hx hxF
    have hxS : x ∈ J.space := J.vertices_subset_space hx
    have hxK : x ∈ K.vertices := hJK hx
    exact aeu x hxK (by rwa [← fq s (hJS.subset hxS)])
  apply J.abBU R (L s) hJ e1N (hLR s)
    ((hLS s).trans hJS.symm) QJ (fun e => hQR _) (fun e => hQS _) (g ⁻¹' F) abBT
  intro e he bgi x hx hxF y hy hyF
  refine f6m e (hJK he) bgi x hx ?_ y hy ?_
  · rwa [← fq s (hJS.subset (J.convexHull_subset_space he hx))]
  · rwa [← fq s (hJS.subset (J.convexHull_subset_space he hy))]
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem eBz
    {E X ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd X] [T2Space X]
    {e : ι → Qb X V3}
    (K : SimplicialComplex ℝ E) {g : E → X}
    (hg : e5 e g K.space) (hgi : InjOn g K.space)
    {T : Set E} (hTK : T ⊆ K.space)
    (b : T ≃ₜ sphere (0 : V3) 1) (hb : b.f8) :
    Nonempty (oG e (g '' T)) := by
  classical
  have eiV := hb
  obtain ⟨_, ⟨J, hJ, hJT, _⟩, _⟩ := eiV
  have hT : Qj T := by
    rw [← hJT]
    exact J.adC hJ
  let : CompactSpace T := isCompact_iff_compactSpace.mp hT
  let q₀ : T ≃ g '' T := Equiv.Set.imageOfInjOn g T (hgi.mono hTK)
  have hq₀ : Qr q₀ :=
    (hg.continuousOn.mono hTK).domRestrict.subtype_mk _
  let q : T ≃ₜ g '' T := q₀.toHomeomorphOfContinuousClosed hq₀ hq₀.isClosedMap
  obtain ⟨v, hv, biB⟩ := hb.symm
  have hvK : MapsTo v (sphere (0 : V3) 1) K.space := by
    intro x hx
    rw [← biB ⟨x, hx⟩]
    exact hTK (b.symm ⟨x, hx⟩).property
  have hPL : e5 e (g ∘ v) (sphere (0 : V3) 1) := by
    have gbv := hv
    obtain ⟨N, hN, hNs, _⟩ := gbv
    rw [← hNs]
    exact hg.afH N hN (hNs.symm ▸ hv)
      (by simpa only [hNs] using hvK)
  refine ⟨{
    parametrization := b.symm.trans q
    map := g ∘ v
    map_eq := ?_
    afd := hPL
  }⟩
  intro x
  change g (v x) = g (b.symm x)
  exact congrArg g (biB x).symm
end PoincareMT.aY
end
section
open Set
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E] [Qt E]
  (K : SimplicialComplex ℝ E)
theorem abz7 :
    (⋃ C : K.lJ.pZ.ConnectedComponent,
      (K.abX C).faces) = K.faces := by
  ext s
  constructor
  · intro hs
    obtain ⟨C, hsC⟩ := mem_iUnion.mp hs
    exact K.aqj C hsC
  · intro hs
    obtain ⟨v, hvs⟩ := K.nonempty_of_mem_faces hs
    have hv : v ∈ K.vertices := K.down_closed hs
      (Finset.singleton_subset_iff.mpr hvs) (Finset.singleton_nonempty v)
    let C := K.lJ.pZ.connectedComponentMk ⟨v, hv⟩
    have hvC := (K.gTQ C ⟨v, hv⟩).mpr rfl
    exact mem_iUnion.mpr ⟨C, K.cc8 C hvC hs
      (Finset.singleton_subset_iff.mpr hvs)⟩
theorem abz8 :
    Pairwise fun C D : K.lJ.pZ.ConnectedComponent =>
      Disjoint (K.abX C).faces (K.abX D).faces := by
  intro C D hCD
  apply disjoint_left.mpr
  intro s hsC hsD
  obtain ⟨v, hvs⟩ := K.nonempty_of_mem_faces hsC.1
  obtain ⟨p, hp, hpv⟩ := hsC.2 v hvs
  obtain ⟨q, hq, hqv⟩ := hsD.2 v hvs
  have hpq : p = q := Subtype.ext (hpv.trans hqv.symm)
  exact disjoint_left.mp
    (K.lJ.pZ.pairwise_disjoint_supp_connectedComponent hCD)
    hp (hpq.symm ▸ hq)
def fxc
    (A : Finset K.lJ.pZ.ConnectedComponent) :
    SimplicialComplex ℝ E :=
  K.ayT (⋃ C ∈ A, Subtype.val '' C.supp)
theorem rf0
    (A : Finset K.lJ.pZ.ConnectedComponent) :
    K.fxc A ≤ K := K.ciX _
theorem kmJ
    (A : Finset K.lJ.pZ.ConnectedComponent) :
    (K.fxc A).faces = ⋃ C ∈ A, (K.abX C).faces := by
  ext s
  constructor
  · intro hs
    obtain ⟨v, hvs⟩ := K.nonempty_of_mem_faces hs.1
    obtain ⟨C, hC⟩ := mem_iUnion.mp (hs.2 v hvs)
    obtain ⟨hCA, p, hpC, hpv⟩ := mem_iUnion.mp hC
    have a7e : p.val ∈ s := hpv.symm ▸ hvs
    have abz9 := (K.gTQ C p).mpr hpC
    exact mem_iUnion.mpr ⟨C, mem_iUnion.mpr ⟨hCA,
      K.cc8 C abz9 hs.1 (Finset.singleton_subset_iff.mpr a7e)⟩⟩
  · intro hs
    obtain ⟨C, hC⟩ := mem_iUnion.mp hs
    obtain ⟨hCA, hsC⟩ := mem_iUnion.mp hC
    refine ⟨hsC.1, ?_⟩
    intro v hv
    exact mem_iUnion.mpr ⟨C, mem_iUnion.mpr ⟨hCA, hsC.2 v hv⟩⟩
theorem abzX
    (A : Finset K.lJ.pZ.ConnectedComponent) :
    (K.fxc A).space =
      ⋃ C ∈ A, (K.abX C).space := by
  ext x
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
    rw [K.kmJ] at hs
    obtain ⟨C, hC⟩ := mem_iUnion.mp hs
    obtain ⟨hCA, hsC⟩ := mem_iUnion.mp hC
    exact mem_iUnion.mpr ⟨C, mem_iUnion.mpr ⟨hCA,
      (K.abX C).convexHull_subset_space hsC hxs⟩⟩
  · intro hx
    obtain ⟨C, hC⟩ := mem_iUnion.mp hx
    obtain ⟨hCA, hxC⟩ := mem_iUnion.mp hC
    obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hxC
    apply mem_space_iff.mpr
    refine ⟨s, ?_, hxs⟩
    rw [K.kmJ]
    exact mem_iUnion.mpr ⟨C, mem_iUnion.mpr ⟨hCA, hs⟩⟩
theorem abAa (hK : K.faces.Finite)
    (A : Finset K.lJ.pZ.ConnectedComponent) (n : ℕ) :
    Nat.card ((K.fxc A).acf n) =
      ∑ C ∈ A, Nat.card ((K.abX C).acf n) := by
  classical
  let hA := hK.subset (K.rf0 A)
  let hC := fun C => hK.subset (K.aqj C)
  let faces := fun C => (hC C).toFinset.filter (fun s => s.card = n)
  have hcard (L : SimplicialComplex ℝ E) (hL : L.faces.Finite) :
      Nat.card (L.acf n) = (hL.toFinset.filter (fun s => s.card = n)).card :=
    Nat.subtype_card _ (by intro s; simp)
  have asY : hA.toFinset.filter (fun s => s.card = n) = A.biUnion faces := by
    ext s
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, K.kmJ,
      mem_iUnion, Finset.mem_biUnion, faces]
    aesop
  have hdisjoint : Set.PairwiseDisjoint (A : Set _) faces := by
    intro C _ D _ hCD
    apply Finset.disjoint_left.mpr
    intro s hsC hsD
    exact disjoint_left.mp (K.abz8 hCD)
      ((hC C).mem_toFinset.mp (Finset.mem_filter.mp hsC).1)
      ((hC D).mem_toFinset.mp (Finset.mem_filter.mp hsD).1)
  rw [hcard _ hA, asY, Finset.card_biUnion hdisjoint]
  apply Finset.sum_congr rfl
  intro C _
  exact (hcard _ (hC C)).symm
theorem rf6 (hK : K.faces.Finite)
    (A : Finset K.lJ.pZ.ConnectedComponent) :
    (K.fxc A).aiu =
      ∑ C ∈ A, (K.abX C).aiu := by
  simp only [aiu, K.abAa hK A,
    Nat.cast_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
theorem abz0 (hK : K.faces.Finite)
    {ι : Type*} [Fintype ι]
    (pick : ι ↪ K.lJ.pZ.ConnectedComponent) :
    (K.fxc (Finset.univ.map pick)).aiu =
      ∑ i, (K.abX (pick i)).aiu := by
  rw [K.rf6 hK, Finset.sum_map]
theorem abAb
    [Fintype K.lJ.pZ.ConnectedComponent] :
    K.fxc Finset.univ = K := by
  apply SimplicialComplex.ext
  rw [K.kmJ]
  simpa only [Finset.mem_univ, iUnion_true] using K.abz7
theorem abdS (hK : K.faces.Finite) :
    letI : Finite K.vertices := (K.asy hK).to_subtype
    letI : Fintype K.lJ.pZ.ConnectedComponent := Fintype.ofFinite _
    K.aiu = ∑ C, (K.abX C).aiu := by
  letI : Finite K.vertices := (K.asy hK).to_subtype
  letI : Fintype K.lJ.pZ.ConnectedComponent := Fintype.ofFinite _
  simpa only [K.abAb] using
    K.rf6 hK Finset.univ
end Geometry.SimplicialComplex
end
section
open Set Metric
open scoped Topology
namespace OpenPartialHomeomorph
variable {X E : Type*} [Qd X]
  [Qa E] [Qc ℝ E]
theorem re8
    (H : Qb X E) {R : Set X} (ell : E →ᴬ[ℝ] ℝ)
    (kF : ∀ y ∈ H.source, y ∈ R ↔ 0 ≤ ell (H y))
    (x : R) (hxH : (x : X) ∈ H.source) {N : Set R} (hN : N ∈ 𝓝 x) :
    ∃ V : Set R, IsOpen V ∧ x ∈ V ∧ IsPathConnected V ∧ V ⊆ N := by
  obtain ⟨W, hW, hWN⟩ := (mem_nhds_subtype R x N).mp hN
  obtain ⟨U, hUW, hU, hxU⟩ := mem_nhds_iff.mp hW
  have hopen : IsOpen (H.target ∩ H.symm ⁻¹' U) := H.isOpen_inter_preimage_symm hU
  have abxL : H x ∈ H.target ∩ H.symm ⁻¹' U :=
    ⟨H.map_source hxH, by
      change H.symm (H x) ∈ U
      rw [H.left_inv hxH]
      exact hxU⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (H x) abxL
  let T : Set E := ball (H x) r ∩ (ell : E → ℝ) ⁻¹' Ici 0
  have dRu : T ⊆ H.target := fun _ hz => (hball hz.1).1
  have cYL : IsPathConnected T :=
    ((convex_ball (H x) r).inter
      (Convex.affine_preimage ell.toAffineMap (convex_Ici (0 : ℝ)))).isPathConnected
        ⟨H x, mem_ball_self hr, (kF x hxH).mp x.property⟩
  let V : Set R := (Subtype.val : R → X) ⁻¹'
    (H.source ∩ H ⁻¹' ball (H x) r)
  have hV : IsOpen V :=
    (H.isOpen_inter_preimage isOpen_ball).preimage continuous_subtype_val
  have himage : (Subtype.val : R → X) '' V = H.symm '' T := by
    apply Subset.antisymm
    · rintro y ⟨z, hz, rfl⟩
      exact ⟨H z, ⟨hz.2, (kF z hz.1).mp z.property⟩, H.left_inv hz.1⟩
    · rintro y ⟨z, hz, rfl⟩
      have hzH := dRu hz
      have hyR : H.symm z ∈ R := by
        apply (kF _ (H.map_target hzH)).mpr
        rw [H.right_inv hzH]
        exact hz.2
      refine ⟨⟨H.symm z, hyR⟩, ?_, rfl⟩
      change H.symm z ∈ H.source ∧ H (H.symm z) ∈ ball (H x) r
      exact ⟨H.map_target hzH, by rw [H.right_inv hzH]; exact hz.1⟩
  have aNL : IsPathConnected V := by
    apply Topology.IsInducing.subtypeVal.isPathConnected_iff.mpr
    rw [himage]
    exact cYL.image' (H.symm.continuousOn.mono dRu)
  refine ⟨V, hV, ⟨hxH, mem_ball_self hr⟩, aNL, ?_⟩
  intro y hy
  apply hWN
  apply hUW
  have h := (hball hy.2).2
  simpa only [mem_preimage, H.left_inv hy.1] using h
end OpenPartialHomeomorph
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.locallyPathConnectedSpace
    {X ι : Type*} [Qd X]
    {e : ι → Qb X V3} {R : Set X}
    (hR : j3 e R) : LocallyPathConnectedSpace R := by
  refine ⟨fun x => ?_⟩
  rw [Filter.hasBasis_self]
  intro N hN
  have hlocal : ∃ V : Set R, IsOpen V ∧ x ∈ V ∧ IsPathConnected V ∧ V ⊆ N := by
    by_cases hxB : (x : X) ∈ frontier R
    · obtain ⟨ell, v, H, _, hxH, _, _, kF⟩ := hR.halfspace x hxB
      exact H.re8 ell kF x hxH hN
    · have hxR : (x : X) ∈ interior R :=
        (mem_interior_iff_notMem_frontier x.property).mpr hxB
      obtain ⟨j, hxj⟩ := hR.cover x
      let H := (e j).restrOpen (interior R) isOpen_interior
      let ell : V3 →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ V3 0
      have kF : ∀ y ∈ H.source, y ∈ R ↔ 0 ≤ ell (H y) := by
        intro y hy
        exact iff_of_true (interior_subset hy.2) le_rfl
      exact H.re8 ell kF x
        ⟨hxj, hxR⟩ hN
  obtain ⟨V, hV, hxV, hconn, hVN⟩ := hlocal
  exact ⟨V, hV.mem_nhds hxV, hconn, hVN⟩
end PoincareMT.aY
end
section
open Set unitInterval
namespace Geometry.SimplicialComplex
theorem abg2
    {E ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (J P P₀ : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hP : P.faces.Finite) (hP₀ : P₀.faces.Finite)
    (hcv : Convex ℝ J.space) (aGq : P₀.space ⊆ P.space)
    (hPJ : P.space ⊆ J.space)
    (cW : P.space ∩ frontier J.space ⊆ P₀.space)
    (A : AffineSubspace ℝ E) (hPA : P.space ⊆ A)
    (L : ι → SimplicialComplex ℝ E) (hL : ∀ i, (L i).faces.Finite)
    (hLA : ∀ i, (L i).space ⊆ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ R K K₀ : SimplicialComplex ℝ E,
      R.faces.Finite ∧ R.aqi J ∧ K ≤ R ∧ K.space = P.space ∧
      K₀ ≤ K ∧ K₀.space = P₀.space ∧
      (∀ s ∈ K.faces, (∀ v ∈ s, v ∈ K₀.vertices) → s ∈ K₀.faces) ∧
      ∃ H : aCl J.space P₀.space ε,
        R.n9 (H.map 1) ∧
        (∀ t x, H.map t x - x ∈ A.direction) ∧
        (∃ S : SimplicialComplex ℝ E,
          S.faces.Finite ∧ S.space = H.map 1 '' P.space) ∧
        ∀ i s, s ∈ K.faces → s ∉ K₀.faces → ∀ t, t ∈ (L i).faces →
          affineSpan ℝ (H.map 1 '' (s : Set E) ∪ (t : Set E)) = A ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (s : Set E))))
              (convexHull ℝ (t : Set E)) := by
  obtain ⟨R, K, K₀, Q, hR, hRJ, hK, hKs, hK₀, aw5,
    kL, hQ, hQs, hfree⟩ :=
    J.mP7 P P₀ hJ hP hP₀ hcv aGq hPJ cW
  have hRs : R.space = J.space := hRJ.aaN
  have dH4 : Convex ℝ R.space := hRs.symm ▸ hcv
  have e0Z : frontier R.space ⊆ Q.space := by
    rw [hRs, hQs]
    exact subset_union_right
  have e00 : K₀.space ⊆ Q.space := by
    rw [aw5, hQs]
    exact subset_union_left
  have hKA : K.space ⊆ A := by
    rw [hKs]
    exact hPA
  obtain ⟨H, a18, bYJ, eDB, bUM⟩ :=
    q8O R Q K K₀ hR dH4 hQ e0Z hK
      kL e00 hfree A hKA L hL hLA hε
  let F : aCl J.space P₀.space ε :=
    { map := H.map
      continuous_map := H.continuous_map
      continuous_symm := H.continuous_symm
      zero := H.zero
      outside := by simpa only [hRs] using H.outside
      a4Q := fun t x hx => bYJ t x (aw5.symm ▸ hx)
      carrier := by simpa only [hRs] using H.carrier
      bno := by
        rw [← hRs]
        exact H.bno
      small := H.small }
  refine ⟨R, K, K₀, hR, hRJ, hK, hKs, hK₀, aw5, kL,
    F, a18, eDB, ?_, bUM⟩
  have brP : K.n9 (H.map 1) := fun s hs => a18 s (hK hs)
  have hinj : InjOn (H.map 1) K.space := (H.map 1).injective.injOn
  refine ⟨brP.afc hinj, brP.apx hinj (hR.subset hK), ?_⟩
  rw [brP.akX hinj, hKs]
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem ki7
    (K N N₀ N₁ : SimplicialComplex ℝ E)
    (q7 : N.faces = N₀.faces ∪ N₁.faces)
    (hdis : Disjoint N₀.space N₁.space) {x : E} (hx : x ∈ N₀.space) :
    x ∈ (K.auK N).space ↔
      x ∈ (K.auK N₀).space := by
  rw [K.gSI N, K.gSI N₀]
  constructor
  · intro h
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp h
    refine mem_iUnion₂.mpr ⟨t, ⟨ht.1, ?_⟩, hxt⟩
    intro htN
    exact ht.2 (q7 ▸ Or.inl htN)
  · intro h
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp h
    refine mem_iUnion₂.mpr ⟨t, ⟨ht.1, ?_⟩, hxt⟩
    intro htN
    rw [q7] at htN
    rcases htN with htN | htN
    · exact ht.2 htN
    · exact disjoint_left.mp hdis hx (N₁.convexHull_subset_space htN hxt)
theorem ki8
    (N N₀ N₁ : SimplicialComplex ℝ E)
    (q7 : N.faces = N₀.faces ∪ N₁.faces) :
    N.space = N₀.space ∪ N₁.space := by
  ext x
  simp only [mem_space_iff, q7, mem_union]
  aesop
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  (K L₀ L₁ : SimplicialComplex ℝ E)
theorem iTH
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ L₀.vertices ∪ L₁.vertices) →
      s ∈ L₀.faces ∨ s ∈ L₁.faces)
    (hdis : Disjoint L₀.space L₁.space) {s : Finset E} (hs : s ∈ K.faces) :
    ¬ ((∃ v ∈ s, v ∈ L₀.vertices) ∧ ∃ v ∈ s, v ∈ L₁.vertices) := by
  classical
  rintro ⟨⟨v, hv, hv₀⟩, w, hw, hw₁⟩
  have he : ({v, w} : Finset E) ∈ K.faces :=
    K.down_closed hs (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hv
      · exact hw) (Finset.insert_nonempty _ _)
  have abdV := kL {v, w} he (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Or.inl hv₀
    · exact Or.inr hw₁)
  rcases abdV with he₀ | he₁
  · exact disjoint_left.mp hdis (L₀.subset_space he₀ (show w ∈ ({v, w} : Finset E) by simp))
      (L₁.subset_space hw₁ (Finset.mem_singleton_self w))
  · exact disjoint_left.mp hdis (L₀.subset_space hv₀ (Finset.mem_singleton_self v))
      (L₁.subset_space he₁ (show v ∈ ({v, w} : Finset E) by simp))
theorem q5a [Fintype K.faces]
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ L₀.vertices ∪ L₁.vertices) →
      s ∈ L₀.faces ∨ s ∈ L₁.faces)
    (hdis : Disjoint L₀.space L₁.space) :
    Disjoint (K.ai9 L₀).space (K.ai9 L₁).space := by
  classical
  rw [disjoint_left]
  intro x hx₀ hx₁
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx₀
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx₁
  have mVE := K.aaB.inter_subset_convexHull hs.1 ht.1 ⟨hxs, hxt⟩
  obtain ⟨z, hzs, hzt⟩ := convexHull_nonempty_iff.mp ⟨x, mVE⟩
  obtain ⟨a, ha, hav, haz⟩ := hs.2 z hzs
  obtain ⟨b, hb, hbv, hbz⟩ := ht.2 z hzt
  have hab : a = b := congrArg Subtype.val
    (K.aGt (show (⟨a, ha⟩ : K.faces).val.centroid ℝ id =
      (⟨b, hb⟩ : K.faces).val.centroid ℝ id from haz.trans hbz.symm))
  exact K.iTH L₀ L₁ kL hdis ha
    ⟨hav, hab.symm ▸ hbv⟩
theorem q42 [Fintype K.faces]
    (L : SimplicialComplex ℝ E) (hLv : L.vertices = L₀.vertices ∪ L₁.vertices)
    (kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ L₀.vertices ∪ L₁.vertices) →
      s ∈ L₀.faces ∨ s ∈ L₁.faces)
    (hdis : Disjoint L₀.space L₁.space) :
    (K.ai9 L).faces =
      (K.ai9 L₀).faces ∪ (K.ai9 L₁).faces := by
  classical
  ext t
  constructor
  · intro ht
    obtain ⟨a, ha, q7, hchain, heq⟩ :=
      (K.bD8 t).mp ht.1
    obtain ⟨s, hs⟩ := ha
    have mVF : s.centroid ℝ id ∈ t := heq.symm ▸ Finset.mem_image_of_mem _ hs
    obtain ⟨u, hu, huv, hus⟩ := ht.2 _ mVF
    have hus' : u = s := congrArg Subtype.val (K.aGt
      (show (⟨u, hu⟩ : K.faces).val.centroid ℝ id =
        (⟨s, q7 s hs⟩ : K.faces).val.centroid ℝ id from hus))
    subst u
    obtain ⟨v, hv, hvL⟩ := huv
    rcases hLv.subset hvL with hv₀ | hv₁
    · left
      refine ⟨ht.1, ?_⟩
      intro z hz
      obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp (heq ▸ hz)
      obtain ⟨u, hu, huv, huz⟩ := ht.2 z hz
      have huw : u = w := congrArg Subtype.val (K.aGt
        (show (⟨u, hu⟩ : K.faces).val.centroid ℝ id =
          (⟨w, q7 w hw⟩ : K.faces).val.centroid ℝ id from huz.trans hwz.symm))
      subst u
      refine ⟨w, q7 w hw, ?_, hwz⟩
      obtain ⟨q, hq, hqL⟩ := huv
      rcases hLv.subset hqL with hq₀ | hq₁
      · exact ⟨q, hq, hq₀⟩
      · rcases hchain s hs w hw with hsw | hws
        · exact (K.iTH L₀ L₁ kL hdis (q7 w hw)
            ⟨⟨v, hsw hv, hv₀⟩, q, hq, hq₁⟩).elim
        · exact (K.iTH L₀ L₁ kL hdis (q7 s hs)
            ⟨⟨v, hv, hv₀⟩, q, hws hq, hq₁⟩).elim
    · right
      refine ⟨ht.1, ?_⟩
      intro z hz
      obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp (heq ▸ hz)
      obtain ⟨u, hu, huv, huz⟩ := ht.2 z hz
      have huw : u = w := congrArg Subtype.val (K.aGt
        (show (⟨u, hu⟩ : K.faces).val.centroid ℝ id =
          (⟨w, q7 w hw⟩ : K.faces).val.centroid ℝ id from huz.trans hwz.symm))
      subst u
      refine ⟨w, q7 w hw, ?_, hwz⟩
      obtain ⟨q, hq, hqL⟩ := huv
      rcases hLv.subset hqL with hq₀ | hq₁
      · rcases hchain s hs w hw with hsw | hws
        · exact (K.iTH L₀ L₁ kL hdis (q7 w hw)
            ⟨⟨q, hq, hq₀⟩, v, hsw hv, hv₁⟩).elim
        · exact (K.iTH L₀ L₁ kL hdis (q7 s hs)
            ⟨⟨q, hws hq, hq₀⟩, v, hv, hv₁⟩).elim
      · exact ⟨q, hq, hq₁⟩
  · rintro (ht | ht)
    · refine ⟨ht.1, ?_⟩
      intro z hz
      obtain ⟨s, hs, ⟨v, hv, hvL⟩, hsz⟩ := ht.2 z hz
      exact ⟨s, hs, ⟨v, hv, hLv.symm.subset (Or.inl hvL)⟩, hsz⟩
    · refine ⟨ht.1, ?_⟩
      intro z hz
      obtain ⟨s, hs, ⟨v, hv, hvL⟩, hsz⟩ := ht.2 z hz
      exact ⟨s, hs, ⟨v, hv, hLv.symm.subset (Or.inr hvL)⟩, hsz⟩
end Geometry.SimplicialComplex
end
section
open Set Geometry
open scoped BigOperators
namespace Geometry.SimplicialComplex
variable {E β : Type*} [Qa E] [Qc ℝ E] [Fintype β]
theorem iP7
    (U : SimplicialComplex ℝ E) (L : β → SimplicialComplex ℝ E)
    (hL : ∀ i, (L i).faces.Finite)
    (q7 : U.faces = ⋃ i, (L i).faces)
    (hdis : Pairwise (fun i j ↦ Disjoint (L i).space (L j).space)) :
    U.aiu = ∑ i, (L i).aiu := by
  classical
  have hU : U.faces.Finite := q7 ▸ finite_iUnion hL
  have hfinset : hU.toFinset = Finset.univ.biUnion (fun i ↦ (hL i).toFinset) := by
    ext s
    simp [q7]
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset β) : Set β)
      (fun i ↦ (hL i).toFinset) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro s hi hj
    have hsi := (hL i).mem_toFinset.mp hi
    have hsj := (hL j).mem_toFinset.mp hj
    obtain ⟨v, hvs⟩ := (L i).nonempty_of_mem_faces hsi
    have hv : v ∈ convexHull ℝ (s : Set E) := subset_convexHull ℝ _ hvs
    exact Set.disjoint_left.mp (hdis hij)
      ((L i).convexHull_subset_space hsi hv) ((L j).convexHull_subset_space hsj hv)
  rw [U.gS8 hU, hfinset, Finset.sum_biUnion hd]
  apply Finset.sum_congr rfl
  intro i _
  exact ((L i).gS8 (hL i)).symm
end Geometry.SimplicialComplex
end
section
open Set PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  (K L : SimplicialComplex ℝ E)
def e28 : SimpleGraph (Triangle K.toPreAbstractSimplicialComplex) where
  Adj q r := q ≠ r ∧ ∃ s ∈ K.faces, s.card = 2 ∧ s ∉ L.faces ∧ s ⊆ q.val ∧ s ⊆ r.val
  symm := ⟨by
    rintro q r ⟨hqr, s, hs, hcard, hmark, hsq, hsr⟩
    exact ⟨hqr.symm, s, hs, hcard, hmark, hsr, hsq⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
def dJl (C : (K.e28 L).ConnectedComponent) :
    SimplicialComplex ℝ E where
  faces := {s | s ∈ K.faces ∧ ∃ t ∈ C.supp, s ⊆ t.val}
  indep hs := K.indep hs.1
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
    intro r hrs hr
    obtain ⟨t, ht, hst⟩ := hs.2
    exact ⟨K.down_closed hs.1 hrs hr, t, ht, hrs.trans hst⟩
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1
theorem q6K
    (C : (K.e28 L).ConnectedComponent)
    (t : Triangle K.toPreAbstractSimplicialComplex) :
    t.val ∈ (K.dJl L C).faces ↔ t ∈ C.supp := by
  constructor
  · rintro ⟨_, u, hu, htu⟩
    have heq : t = u := Subtype.ext
      (Finset.eq_of_subset_of_card_le htu (by rw [t.property.2, u.property.2]))
    exact heq.symm ▸ hu
  · exact fun ht ↦ ⟨t.property.1, t, ht, subset_rfl⟩
theorem q6I
    (C : (K.e28 L).ConnectedComponent)
    {s t : Finset E} (hs : s ∈ (K.dJl L C).faces)
    (hsc : s.card = 2) (hmark : s ∉ L.faces)
    (ht : t ∈ K.faces) (htc : t.card = 3) (hst : s ⊆ t) :
    t ∈ (K.dJl L C).faces := by
  obtain ⟨u, hu, hsu⟩ := hs.2
  let q : Triangle K.toPreAbstractSimplicialComplex := ⟨t, ht, htc⟩
  apply (K.q6K L C q).mpr
  by_cases heq : u = q
  · exact heq ▸ hu
  · exact C.mem_supp_of_adj_mem_supp hu ⟨heq, s, hs.1, hsc, hmark, hsu, hst⟩
end Geometry.SimplicialComplex
end
section
open Set Metric Geometry Topology Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
open Classical in
theorem abdg
    (G : SimplicialComplex ℝ E) (hG : G.faces.Finite)
    (btA : ∀ x ∈ G.space, ∃ u v : E, u ≠ x ∧ v ≠ x ∧
      segment ℝ x u ∩ segment ℝ x v ⊆ {x} ∧
      ∀ᶠ z in 𝓝 x, z ∈ G.space ↔ z ∈ segment ℝ x u ∪ segment ℝ x v) :
    (∀ a ∈ G.faces, a.card ≤ 2) ∧
      ∀ v : G.vertices, (G.lJ.pZ.neighborSet v).ncard = 2 := by
  classical
  have hlocal : ∀ x : G.space, ∃ U : Set E, IsOpen U ∧ (x : E) ∈ U ∧
      ∃ F : Finset (AffineSubspace ℝ E),
        (∀ A ∈ F, Module.finrank ℝ A.direction ≤ 1) ∧
          ∀ z ∈ G.space ∩ U, ∃ A ∈ F, z ∈ A := by
    intro x
    obtain ⟨u, v, _hu, _hv, _hinter, iJ⟩ := btA x x.property
    obtain ⟨U, hUsub, hU, hxU⟩ := _root_.mem_nhds_iff.mp iJ
    refine ⟨U, hU, hxU, {affineSpan ℝ ({(x : E), u} : Set E),
      affineSpan ℝ ({(x : E), v} : Set E)}, ?_, ?_⟩
    · intro A hA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl <;> rw [direction_affineSpan]
      · exact (collinear_pair ℝ (x : E) u).finrank_le_one
      · exact (collinear_pair ℝ (x : E) v).finrank_le_one
    · intro z hz
      rcases (hUsub hz.2).mp hz.1 with hzu | hzv
      · exact ⟨_, Finset.mem_insert_self _ _,
          convexHull_subset_affineSpan _ (by simpa only [convexHull_pair] using hzu)⟩
      · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
          convexHull_subset_affineSpan _ (by simpa only [convexHull_pair] using hzv)⟩
  choose U hU hxU F iTx c14 using hlocal
  obtain ⟨I, hI⟩ := (G.adC hG).elim_finite_subcover U hU
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  let cover := I.biUnion F
  have hdim : ∀ A ∈ cover, Module.finrank ℝ A.direction ≤ 1 := by
    intro A hA
    obtain ⟨x, _hx, hAF⟩ := Finset.mem_biUnion.mp hA
    exact iTx x A hAF
  have hcover : ∀ x ∈ G.space, ∃ A ∈ cover, x ∈ A := by
    intro x hx
    obtain ⟨z, hzI, hxU⟩ := mem_iUnion₂.mp (hI hx)
    obtain ⟨A, hA, hxA⟩ := c14 z x ⟨hx, hxU⟩
    exact ⟨A, Finset.mem_biUnion.mpr ⟨z, hzI, hA⟩, hxA⟩
  have hcard : ∀ a ∈ G.faces, a.card ≤ 2 :=
    fun _ ha => G.cLB cover hdim hcover ha
  have f75 (v : G.vertices) : (G.link (v : E)).space =
      (G.aaQ {(v : E)}).vertices := by
    rw [← G.aYo]
    apply subset_antisymm
    · intro z hz
      obtain ⟨a, ha, hza⟩ := SimplicialComplex.mem_space_iff.mp hz
      have hbound := G.gU0 hcard {(v : E)} ha
      have hpos := Finset.card_pos.mpr ((G.aaQ {(v : E)}).nonempty_of_mem_faces ha)
      simp only [Finset.card_singleton] at hbound
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (show a.card = 1 by omega)
      have hza' : z = a := by
        simpa only [Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] using hza
      exact hza'.symm ▸ ha
    · exact (G.aaQ {(v : E)}).vertices_subset_space
  have hdegree (v : G.vertices) :
      (G.lJ.pZ.neighborSet v).ncard = 2 := by
    obtain ⟨u, w, hu, hw, hinter, iJ⟩ :=
      btA v (G.vertices_subset_space v.property)
    let e : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-(v : E))
    have he0 : e v = 0 := by change -(v : E) + v = 0; exact neg_add_cancel _
    have dAo : e.symm 0 = (v : E) := e.injective (by rw [e.apply_symm_apply, he0])
    let hf := G.wY e.toContinuousAffineMap
    let J := hf.afc e.injective.injOn
    have hJ := hf.apx e.injective.injOn hG
    have hJs : J.space = e '' G.space := hf.akX e.injective.injOn
    have hJv : (0 : E) ∈ J.vertices := by
      rw [hf.aTS e.injective.injOn]
      exact ⟨v, v.property, he0⟩
    have hJl : (J.link 0).space = e '' (G.link (v : E)).space := by
      have h := hf.blI e.injective.injOn v.property
      change (J.link (e v)).space = e '' (G.link (v : E)).space at h
      simpa only [he0] using h
    have hcount : (J.link 0).space.ncard =
        (G.lJ.pZ.neighborSet v).ncard := by
      rw [hJl, ncard_image_of_injective _ e.injective, f75,
        G.cpl]
    have acW (a : E) : e '' segment ℝ (v : E) a = segment ℝ 0 (e a) := by
      have h := image_segment ℝ e.toAffineEquiv.toAffineMap (v : E) a
      change e '' segment ℝ (v : E) a = segment ℝ (e v) (e a) at h
      simpa only [he0] using h
    have hpre (S : Set E) (z : E) : e.symm z ∈ S ↔ z ∈ e '' S := by
      constructor
      · intro hz
        exact ⟨e.symm z, hz, e.apply_symm_apply z⟩
      · rintro ⟨a, ha, rfl⟩
        simpa only [e.symm_apply_apply] using ha
    have d6o : ∀ᶠ z in 𝓝 (0 : E),
        z ∈ J.space ∩ {a | (0 : E →ₗ[ℝ] ℝ) a = 0} ↔
          z ∈ segment ℝ 0 (e u) ∪ segment ℝ 0 (e w) := by
      have htend : Tendsto e.symm (𝓝 (0 : E)) (𝓝 (v : E)) := by
        simpa only [dAo] using e.symm.continuous.tendsto 0
      have h := htend.eventually iJ
      filter_upwards [h] with z hz
      simp only [LinearMap.zero_apply, Set.ofPred_true, inter_univ]
      rw [hJs, ← acW u, ← acW w, ← image_union, ← hpre, ← hpre]
      exact hz
    have heu : e u ≠ 0 := fun h => hu (e.injective (h.trans he0.symm))
    have hew : e w ≠ 0 := fun h => hw (e.injective (h.trans he0.symm))
    rw [← hcount]
    have iTy : segment ℝ 0 (e u) ∩ segment ℝ 0 (e w) ⊆ {0} := by
      rw [← acW u, ← acW w, ← image_inter e.injective]
      rintro z ⟨a, ha, rfl⟩
      exact (congrArg e (hinter ha)).trans he0
    simpa only [LinearMap.zero_apply, Set.ofPred_true, inter_univ] using
      J.ftd hJ hJv (0 : E →ₗ[ℝ] ℝ)
        heu hew iTy d6o
  exact ⟨hcard, hdegree⟩
end Geometry.SimplicialComplex
end
section
open Set
open scoped BigOperators
open PreAbstractSimplicialComplex.afK
namespace LinearMap
theorem abaD
    {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]
    (F : V →ₗ[k] W) (Z B : Submodule k V) (C : Submodule k W)
    (hrel : ∀ x ∈ Z, F x ∈ C → x ∈ B) :
    Module.finrank k Z ≤ Module.finrank k B + Module.finrank k (W ⧸ C) := by
  let q : Z →ₗ[k] W ⧸ C := C.mkQ.comp (F.comp Z.subtype)
  have hker (x : LinearMap.ker q) : (x.val : V) ∈ B := by
    apply hrel x.val x.val.property
    have hx : C.mkQ (F (x.val : V)) = 0 := x.property
    exact (Submodule.Quotient.mk_eq_zero C).mp hx
  let j : LinearMap.ker q →ₗ[k] B :=
    { toFun := fun x => ⟨x.val, hker x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hj : Function.Injective j := by
    intro x y hxy
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : B => (z : V)) hxy
  have hdim := LinearMap.finrank_le_finrank_of_injective hj
  have hrange := (LinearMap.range q).finrank_le
  have hsum := q.finrank_range_add_finrank_ker
  omega
end LinearMap
namespace AbstractSimplicialComplex
variable {ι : Type*} [Fintype ι] [Qt ι] (A : AbstractSimplicialComplex ι)
omit [Fintype ι] in
theorem abaP :
    Nat.card (Edge A.toPreAbstractSimplicialComplex) = Nat.card A.pZ.edgeSet := by
  have hall (e : Edge A.toPreAbstractSimplicialComplex) :
      bEb A.toPreAbstractSimplicialComplex A.pZ e := by
    obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.mp e.property.2
    refine ⟨u, v, ⟨huv, he ▸ e.property.1⟩, ?_⟩
    rw [he]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv hall)).symm.trans
    (A.mTF A.pZ le_rfl).symm
theorem abaQ
    (hdegree : ∀ v, (A.pZ.neighborSet v).ncard = 2) :
    Nat.card (Edge A.toPreAbstractSimplicialComplex) = Nat.card ι := by
  classical
  have hdeg (v : ι) : A.pZ.degree v = 2 := by
    rw [← A.pZ.card_neighborSet_eq_degree]
    simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_card] using hdegree v
  have hsum := A.pZ.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  rw [A.abaP]
  have hc : Nat.card A.pZ.edgeSet = A.pZ.edgeFinset.card := by
    simp only [SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  rw [hc, Nat.card_eq_fintype_card]
  omega
theorem abaE
    (hconn : A.pZ.Connected)
    (hdegree : ∀ v, (A.pZ.neighborSet v).ncard = 2) :
    Module.finrank (ZMod 2) ((Edge A.toPreAbstractSimplicialComplex → ZMod 2) ⧸
      LinearMap.range (apR A.toPreAbstractSimplicialComplex)) = 1 := by
  classical
  have h0 := (apR A.toPreAbstractSimplicialComplex).finrank_range_add_finrank_ker
  rw [A.f9e hconn, Module.finrank_pi] at h0
  have hq := (LinearMap.range
    (apR A.toPreAbstractSimplicialComplex)).finrank_quotient_add_finrank
  rw [Module.finrank_pi] at hq
  have he := A.abaQ hdegree
  simp only [Nat.card_eq_fintype_card] at he
  omega
end AbstractSimplicialComplex
end
section
open Set Geometry
namespace PoincareMT.aY.dO
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
local notation "I" => Icc (0 : ℝ) 1
theorem qTK
    (K : SimplicialComplex ℝ F) (L : SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (hL : L.faces.Finite)
    (c : E × ℝ → F) (hc : fF c (L.space ×ˢ I))
    (hinj : InjOn c (L.space ×ˢ I)) (lU : MapsTo c (L.space ×ˢ I) K.space)
    (hopen : IsOpen ((Subtype.val : K.space → F) ⁻¹'
      (c '' (L.space ×ˢ Ico (0 : ℝ) 1)))) :
    ∃ J : SimplicialComplex ℝ F, J.faces.Finite ∧
      J.space = K.space \ c '' (L.space ×ˢ Ico (0 : ℝ) 1) ∧
      (c '' (L.space ×ˢ I)) ∪ J.space = K.space ∧
      ∀ z ∈ L.space ×ˢ I, c z ∈ J.space ↔ z.2 = 1 := by
  let O := c '' (L.space ×ˢ Ico (0 : ℝ) 1)
  let avx : E → F := fun x ↦ c (x, 1)
  let top : E →ᴬ[ℝ] E × ℝ :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E 1)
  have htop : fF top L.space :=
    (L.wY top).afb hL
  have aZf : fF avx L.space :=
    hc.comp htop (fun x hx ↦ ⟨hx, zero_le_one, le_rfl⟩)
  obtain ⟨C, hC, hCs⟩ := hc.a9z
  obtain ⟨B, hB, hBs⟩ := aZf.a9z
  have hOC : O ⊆ C.space := by
    rw [hCs]
    exact image_mono (prod_mono_right Ico_subset_Icc_self)
  have hCK : C.space ⊆ K.space := by
    rw [hCs]
    exact image_subset_iff.mpr lU
  have aa8O : C.space \ O = B.space := by
    rw [hCs, hBs]
    apply Subset.antisymm
    · rintro y ⟨⟨z, hz, rfl⟩, hyO⟩
      have hz1 : z.2 = 1 := le_antisymm hz.2.2 (not_lt.mp (fun hlt ↦
        hyO ⟨z, ⟨hz.1, hz.2.1, hlt⟩, rfl⟩))
      exact ⟨z.1, hz.1, by dsimp [avx]; rw [← hz1]⟩
    · rintro y ⟨x, hx, rfl⟩
      refine ⟨⟨(x, 1), ⟨hx, zero_le_one, le_rfl⟩, rfl⟩, ?_⟩
      rintro ⟨z, hz, heq⟩
      have he := hinj ⟨hz.1, hz.2.1, hz.2.2.le⟩
        ⟨hx, zero_le_one, le_rfl⟩ heq
      have ju := congrArg Prod.snd he
      exact (ne_of_lt hz.2.2) ju
  let : CompactSpace K.space := (isCompact_iff_compactSpace.mp (K.adC hK))
  have hclosed : IsClosed (K.space \ O) := by
    have hcompact := hopen.isClosed_compl.isCompact.image continuous_subtype_val
    have heq : (Subtype.val : K.space → F) '' (((Subtype.val : K.space → F) ⁻¹' O)ᶜ) =
        K.space \ O := by
      ext x
      simp only [mem_image, mem_compl_iff, mem_preimage, mem_sdiff]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.property, hy⟩
      · rintro ⟨hx, hn⟩
        exact ⟨⟨x, hx⟩, hn, rfl⟩
    rw [heq] at hcompact
    exact hcompact.isClosed
  obtain ⟨J, hJ, hJs⟩ := aa8P K C B hK hC hB
    hCK hOC aa8O hclosed
  refine ⟨J, hJ, hJs, ?_, ?_⟩
  · rw [hJs, ← hCs]
    apply Subset.antisymm (union_subset hCK sdiff_subset)
    intro x hx
    by_cases xQ : x ∈ O
    · exact Or.inl (hOC xQ)
    · exact Or.inr ⟨hx, xQ⟩
  · intro z hz
    rw [hJs]
    constructor
    · intro hzJ
      exact le_antisymm hz.2.2 (not_lt.mp (fun hlt ↦
        hzJ.2 ⟨z, ⟨hz.1, hz.2.1, hlt⟩, rfl⟩))
    · intro hz1
      refine ⟨lU hz, ?_⟩
      rintro ⟨w, hw, heq⟩
      have he := hinj ⟨hw.1, hw.2.1, hw.2.2.le⟩ hz heq
      have ju := congrArg Prod.snd he
      exact (ne_of_lt hw.2.2) (ju.trans hz1)
end PoincareMT.aY.dO
end
section
open Set Geometry
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
theorem j3.abhy
    {X Y ι : Type*} [Qd X]
    {e : ι → Qb X V3} {R : Set X}
    (he : j3 e R) {p : X → Y} (hp : IsLocallyInjective p)
    {x : X} (hxR : x ∈ R) {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ Q : Qb X V3,
      x ∈ Q.source ∧ Q.source ⊆ U ∧ InjOn p Q.source ∧
      (∀ i, (e i).symm.trans Q ∈ jz V3) ∧
      (Q.source ⊆ interior R ∨
        ∃ (ell : V3 →ᴬ[ℝ] ℝ) (v : V3),
          ell.contLinear v = 1 ∧ ell (Q x) = 0 ∧
          (∀ y ∈ Q.source, y ∈ R ↔ 0 ≤ ell (Q y)) ∧
          ∀ y ∈ Q.source, y ∈ frontier R ↔ ell (Q y) = 0) := by
  obtain ⟨V, hV, hxV, hpV⟩ := hp x
  have arT (B : Qb X V3)
      (hB : ∀ i, (e i).symm.trans B ∈ jz V3)
      (W : Set X) (hW : IsOpen W) :
      ∀ i, (e i).symm.trans (B.restrOpen W hW) ∈ jz V3 := by
    intro i
    apply (amL _).mpr
    exact ((amL _).mp (hB i)).mono
      ((e i).symm.trans (B.restrOpen W hW)).open_source
      (fun z hz => ⟨hz.1, hz.2.1⟩)
  by_cases aga : x ∈ interior R
  · obtain ⟨i, hxi⟩ := he.cover x
    let W := U ∩ V ∩ interior R
    have hW : IsOpen W := (hU.inter hV).inter isOpen_interior
    let Q := (e i).restrOpen W hW
    refine ⟨Q, ⟨hxi, ⟨hxU, hxV⟩, aga⟩,
      (fun y hy => hy.2.1.1), hpV.mono (fun y hy => hy.2.1.2),
      arT (e i) (fun k => he.compatible k i) W hW,
      Or.inl (fun y hy => hy.2.2)⟩
  · have ag8 : x ∈ frontier R := ⟨subset_closure hxR, aga⟩
    obtain ⟨ell, v, B, hv, hxB, hzero, hB, kF⟩ := he.halfspace x ag8
    have hell : ell.toAffineMap.linear ≠ 0 := by
      intro h
      have hval : ell.toAffineMap.linear v = 1 := hv
      rw [h] at hval
      norm_num at hval
    have cW := B.aN7 ell hell kF
    let W := U ∩ V
    have hW : IsOpen W := hU.inter hV
    let Q := B.restrOpen W hW
    refine ⟨Q, ⟨hxB, hxU, hxV⟩, (fun y hy => hy.2.1),
      hpV.mono (fun y hy => hy.2.2), arT B hB W hW,
      Or.inr ⟨ell, v, hv, hzero, ?_, ?_⟩⟩
    · exact fun y hy => kF y hy.1
    · exact fun y hy => (cW.apply_mem_iff hy.1).symm
end PoincareMT.aY
end
section
open Set Metric Geometry
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D2" => closedBall (0 : V2) 1
theorem aa3q
    {X ι : Type*} [Qd X]
    (e : ι → Qb X V3) (i : ι)
    {T : Set V3} (c : D2 ≃ₜ T) (hc : c.f8) (hT : T ⊆ (e i).target) :
    ∃ (b : D2 ≃ₜ ((e i).symm '' T)) (j : V2 → X),
      e5 e j D2 ∧
      (∀ x : D2, j x = (b x : X)) ∧
      (∀ x : D2, (b x : X) = (e i).symm (c x)) ∧
      (∀ x : D2, e i (b x) = c x) ∧
      Qj ((e i).symm '' T) ∧ ((e i).symm '' T) ⊆ (e i).source := by
  obtain ⟨f, hf, hfv⟩ := hc
  let q := (e i).symm.homeomorphOfImageSubsetSource hT rfl
  let b := c.trans q
  let j := (e i).symm ∘ f
  have hmap : MapsTo f D2 (e i).target := by
    intro x hx
    rw [← hfv ⟨x, hx⟩]
    exact hT (c ⟨x, hx⟩).property
  have hcopy := hf
  obtain ⟨K, hK, hKs, _⟩ := hcopy
  have hj : e5 e j D2 := by
    rw [← hKs]
    exact cwN K hK (hKs ▸ hf) i (hKs ▸ hmap)
  refine ⟨b, j, hj, ?_, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · intro x
    change (e i).symm (f x) = (e i).symm (c x)
    rw [hfv]
  · intro x
    exact (e i).right_inv (hT (c x).property)
  · let : CompactSpace ((e i).symm '' T) := b.compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
  · rintro x ⟨y, hy, rfl⟩
    exact (e i).map_target (hT hy)
end PoincareMT.aY.dO
end
section
open Set Geometry Topology
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
variable {X ι : Type*} [Qd X]
theorem q22
    (a : Qb X V3) (U : TopologicalSpace.Opens V3)
    (hU : Nonempty U) (hUT : (U : Set V3) ⊆ a.target) :
    IsOpenEmbedding (fun y : U ↦ a.symm (y : V3)) := by
  let C := a.symm.subtypeRestr hU
  have hsource : C.source = univ := by
    dsimp only [C]
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    ext y
    change (y : V3) ∈ a.target ↔ y ∈ (univ : Set U)
    exact iff_of_true (hUT y.property) (mem_univ y)
  exact C.isOpenEmbedding hsource
theorem kha
    (a : Qb X V3) (U : TopologicalSpace.Opens V3)
    (hU : Nonempty U) (hUT : (U : Set V3) ⊆ a.target) (R : Set X) :
    frontier {y : U | a.symm (y : V3) ∈ R} =
      {y : U | a.symm (y : V3) ∈ frontier R} := by
  have hj := q22 a U hU hUT
  exact (hj.isOpenMap.preimage_frontier_eq_frontier_preimage hj.continuous R).symm
theorem j3.ie7
    {e : ι → Qb X V3} {R : Set X} (he : j3 e R)
    (i : ι) (U : TopologicalSpace.Opens V3) (hU : Nonempty U)
    (hUT : (U : Set V3) ⊆ (e i).target) :
    j3 (fun _ : Unit ↦ U.openPartialHomeomorphSubtypeCoe hU)
      {y : U | (e i).symm (y : V3) ∈ R} := by
  let j := U.openPartialHomeomorphSubtypeCoe hU
  let C := (e i).symm.subtypeRestr hU
  have bth : C.source = univ := by
    dsimp only [C]
    rw [OpenPartialHomeomorph.subtypeRestr_source]
    ext y
    change (y : V3) ∈ (e i).target ↔ y ∈ (univ : Set U)
    exact iff_of_true (hUT y.property) (mem_univ y)
  have hCopen := q22 (e i) U hU hUT
  refine ⟨fun y ↦ ⟨(), mem_univ y⟩, ?_, he.closed.preimage hCopen.continuous, ?_⟩
  · intro _ _
    exact j.kip
  · intro x hx
    have ajL : (e i).symm (x : V3) ∈ frontier R :=
      (kha (e i) U hU hUT R).subset hx
    obtain ⟨ell, v, B, hv, hxB, hzero, hB, kF⟩ := he.halfspace _ ajL
    let D := C.trans B
    have hxC : x ∈ C.source := bth.symm ▸ mem_univ x
    refine ⟨ell, v, D, hv, ⟨hxC, hxB⟩, hzero, ?_, ?_⟩
    · intro _
      apply (amL _).mpr
      have hPL := (amL _).mp (hB i)
      have hsource : (j.symm.trans D).source ⊆ ((e i).symm.trans B).source := by
        intro z hz
        have aB0 : ((j.symm z : U) : V3) = z := j.right_inv hz.1
        refine ⟨?_, ?_⟩
        · apply hUT
          exact aB0 ▸ (j.symm z).property
        have hh := hz.2.2
        change (e i).symm ((j.symm z : U) : V3) ∈ B.source at hh
        rwa [aB0] at hh
      apply (hPL.mono (j.symm.trans D).open_source hsource).congr
      intro z hz
      have aB0 : ((j.symm z : U) : V3) = z := j.right_inv hz.1
      change B ((e i).symm z) = B ((e i).symm ((j.symm z : U) : V3))
      rw [aB0]
    · intro y hy
      exact kF ((e i).symm (y : V3)) hy.2
end PoincareMT.aY
end
section
universe u v
open Set Metric Geometry
namespace PoincareMT.aY.dO
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
variable {X : Type u} [Qd X] {ι : Type v}
structure khJ
    (e : ι → Qb X V3) (R F : Set X)
    (base : F) (J : Subgroup (FundamentalGroup F base)) where
  map : V2 → X
  rim : C(Q, F)
  afd : e5 e map D
  embedding : Topology.IsEmbedding (fun x : D => map x.val)
  inside : MapsTo map D R
  brW : ∀ x : Q, map x.val = (rim x : X)
  bYU : ∀ x : D, map x.val ∈ frontier R ↔ x.val ∈ Q
  aFh : Path base (rim ajf)
  outside : FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk
      ((aFh.trans (acZ.map rim.continuous)).trans aFh.symm)) ∉ J
end PoincareMT.aY.dO
end
section
open Set Geometry unitInterval
namespace PoincareMT.aY.dO
private theorem rbB {E : Type*}
    (V : Set E) (hV : V.Finite) (height : E → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ V, height v ≠ 0 → δ ≤ |height v| := by
  induction V, hV using Set.Finite.induction_on with
  | empty => exact ⟨1, by norm_num, fun _ hv => hv.elim⟩
  | @insert a V _ha _hV ih =>
    obtain ⟨δ, hδ, hbound⟩ := ih
    by_cases hzero : height a = 0
    · refine ⟨δ, hδ, ?_⟩
      intro v hv aom
      rcases mem_insert_iff.mp hv with rfl | hv
      · exact (aom hzero).elim
      · exact hbound v hv aom
    · refine ⟨min δ |height a|, lt_min hδ (abs_pos.mpr hzero), ?_⟩
      intro v hv aom
      rcases mem_insert_iff.mp hv with rfl | hv
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hbound v hv aom)
private theorem rbC
    {E : Type*} [Qa E] [Qc ℝ E]
    (ell : E →L[ℝ] ℝ) {δ ε : ℝ} (hδ : 0 < δ)
    (hε : (‖ell‖ + 1) * ε < δ / 2)
    {x y : E} (hxy : dist y x < ε) (hbound : δ ≤ |ell x|) :
    |ell y - ell x| < |ell x| / 2 ∧
      (0 < ell y ↔ 0 < ell x) ∧ (ell y < 0 ↔ ell x < 0) := by
  have hnorm := ell.dist_le_opNorm y x
  have hdist : |ell y - ell x| ≤ ‖ell‖ * dist y x := by
    simpa only [Real.dist_eq] using hnorm
  have hmul : ‖ell‖ * dist y x ≤ (‖ell‖ + 1) * dist y x :=
    mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  have cQ : |ell y - ell x| < δ / 2 :=
    (hdist.trans hmul).trans_lt
      ((mul_lt_mul_of_pos_left hxy (by positivity)).trans hε)
  have kF : |ell y - ell x| < |ell x| / 2 :=
    cQ.trans_le (by linarith)
  have amE : ell x ≠ 0 := by
    intro hx
    rw [hx, abs_zero] at hbound
    linarith
  refine ⟨kF, ?_⟩
  have habs := abs_lt.mp kF
  rcases lt_or_gt_of_ne amE with hx | hx
  · rw [abs_of_neg hx] at habs
    have hy : ell y < 0 := by linarith
    exact ⟨iff_of_false (not_lt_of_ge hy.le) (not_lt_of_ge hx.le),
      iff_of_true hy hx⟩
  · rw [abs_of_pos hx] at habs
    have hy : 0 < ell y := by linarith
    exact ⟨iff_of_true hy hx,
      iff_of_false (not_lt_of_ge hy.le) (not_lt_of_ge hx.le)⟩
private theorem abof
    {E : Type*} [Qa E] [Qc ℝ E]
    (ell : E →L[ℝ] ℝ) (hell : ell ≠ 0)
    (L : SimplicialComplex ℝ E) {f : E → E} {v : E}
    (hL : L.space ⊆ {x | ell x = 0})
    (hmem : ell (f v) = 0 → f v ∈ L.space)
    (arx : ∀ t ∈ L.faces,
      affineSpan ℝ (f '' ({v} : Set E) ∪ (t : Set E)) = ⊤ ∨
        Disjoint (intrinsicInterior ℝ (convexHull ℝ (f '' ({v} : Set E))))
          (convexHull ℝ (t : Set E))) : ell (f v) ≠ 0 := by
  intro hzero
  obtain ⟨t, ht, hvt⟩ := SimplicialComplex.mem_space_iff.mp (hmem hzero)
  rcases arx t ht with hspan | hdisjoint
  · let A : AffineSubspace ℝ E := ell.toLinearMap.ker.toAffineSubspace
    have hle : affineSpan ℝ (f '' ({v} : Set E) ∪ (t : Set E)) ≤ A := by
      apply affineSpan_le.mpr
      intro x hx
      change ell x = 0
      rcases hx with ⟨w, hw, rfl⟩ | hx
      · rw [mem_singleton_iff.mp hw]
        exact hzero
      · exact hL (L.subset_space ht hx)
    rw [hspan] at hle
    apply hell
    ext x
    exact hle (show x ∈ (⊤ : AffineSubspace ℝ E) from mem_univ x)
  · have hv : f v ∈ intrinsicInterior ℝ (convexHull ℝ (f '' ({v} : Set E))) := by
      simp only [image_singleton, convexHull_singleton, intrinsicInterior_singleton,
        mem_singleton_iff]
    exact Set.disjoint_left.mp hdisjoint hv hvt
theorem ablW
    {E : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E]
    (J P P₀ : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hP : P.faces.Finite) (hP₀ : P₀.faces.Finite)
    (hcv : Convex ℝ J.space) (aGq : P₀.space ⊆ P.space)
    (hPJ : P.space ⊆ J.space)
    (cW : P.space ∩ frontier J.space ⊆ P₀.space)
    (ell : E →L[ℝ] ℝ) (hell : ell ≠ 0) :
    ∃ R K K₀ L : SimplicialComplex ℝ E,
      R.faces.Finite ∧ R.aqi J ∧ K ≤ R ∧ K.space = P.space ∧
      K₀ ≤ K ∧ K₀.space = P₀.space ∧
      (∀ s ∈ K.faces, (∀ v ∈ s, v ∈ K₀.vertices) → s ∈ K₀.faces) ∧
      L.faces.Finite ∧ L.space = J.space ∩ {x | ell x = 0} ∧
      ∃ δ : ℝ, 0 < δ ∧
        (∀ v ∈ R.vertices, ell v ≠ 0 → δ ≤ |ell v|) ∧
        ∀ ε : ℝ, 0 < ε → ∃ H : aCl J.space P₀.space ε,
          R.n9 (H.map 1) ∧
          (∀ v ∈ R.vertices, ell v ≠ 0 → ∀ t,
            |ell (H.map t v) - ell v| < |ell v| / 2 ∧
              (0 < ell (H.map t v) ↔ 0 < ell v) ∧
              (ell (H.map t v) < 0 ↔ ell v < 0)) ∧
          (∀ v ∈ K.vertices,
            ell (H.map 1 v) = 0 ↔ v ∈ K₀.vertices ∧ ell v = 0) ∧
          (∀ s ∈ K.faces, (∀ v ∈ s, ell (H.map 1 v) = 0) ↔
            s ∈ K₀.faces ∧ ∀ v ∈ s, ell v = 0) ∧
          (∃ A : SimplicialComplex ℝ E, A.faces.Finite ∧
            A.space = H.map 1 '' P.space ∧ K₀ ≤ A) ∧
          ∀ s ∈ K.faces, s ∉ K₀.faces → ∀ t ∈ L.faces,
            affineSpan ℝ (H.map 1 '' (s : Set E) ∪ (t : Set E)) = ⊤ ∨
              Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (s : Set E))))
                (convexHull ℝ (t : Set E)) := by
  classical
  obtain ⟨R, K, K₀, Q, hR, hRJ, hK, hKs, hK₀, aw5,
    kL, hQ, hQs, hfree⟩ :=
    J.mP7 P P₀ hJ hP hP₀ hcv aGq hPJ cW
  obtain ⟨L, hL, hLs⟩ :=
    J.co9 hJ ell.toLinearMap.toAffineMap 0
  obtain ⟨δ, hδ, aby⟩ :=
    rbB R.vertices
      (R.asy hR) ell
  refine ⟨R, K, K₀, L, hR, hRJ, hK, hKs, hK₀, aw5, kL,
    hL, hLs, δ, hδ, aby, ?_⟩
  intro ε hε
  obtain ⟨η, hη, cel⟩ := exists_pos_mul_lt (half_pos hδ) (‖ell‖ + 1)
  let ζ := min ε η
  have hζ : 0 < ζ := lt_min hε hη
  have iVy : (‖ell‖ + 1) * ζ < δ / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right ε η) (by positivity)).trans_lt cel
  have hRs : R.space = J.space := hRJ.aaN
  have dH4 : Convex ℝ R.space := hRs.symm ▸ hcv
  have e0Z : frontier R.space ⊆ Q.space := by
    rw [hRs, hQs]
    exact subset_union_right
  have e00 : K₀.space ⊆ Q.space := by
    rw [aw5, hQs]
    exact subset_union_left
  obtain ⟨H, a18, bYJ, bUM⟩ :=
    SimplicialComplex.mG4 R Q K K₀ hR dH4
      hQ e0Z hK kL e00 hfree (fun _ : Unit => L) (fun _ => hL) hζ
  let F : aCl J.space P₀.space ε :=
    { map := H.map
      continuous_map := H.continuous_map
      continuous_symm := H.continuous_symm
      zero := H.zero
      outside := by simpa only [hRs] using H.outside
      a4Q := fun t x hx => bYJ t x (aw5.symm ▸ hx)
      carrier := by simpa only [hRs] using H.carrier
      bno := by
        rw [← hRs]
        exact H.bno
      small := fun t x => (H.small t x).trans_le (min_le_left ε η) }
  have ajv (v : E) (hv : v ∈ R.vertices) (aom : ell v ≠ 0) (t : I) :
      |ell (H.map t v) - ell v| < |ell v| / 2 ∧
        (0 < ell (H.map t v) ↔ 0 < ell v) ∧
        (ell (H.map t v) < 0 ↔ ell v < 0) :=
    rbC ell hδ iVy (H.small t v)
      (aby v hv aom)
  have kO (v : E) (hv : v ∈ K.vertices) (hv₀ : v ∉ K₀.vertices) :
      ell (H.map 1 v) ≠ 0 := by
    apply abof ell hell L
    · intro x hx
      exact (hLs.subset hx).2
    · intro hx
      apply hLs.symm.subset
      refine ⟨?_, hx⟩
      exact hRs.subset ((H.carrier 1).subset
        ⟨v, R.vertices_subset_space (hK hv), rfl⟩)
    · intro t ht
      simpa only [Finset.coe_singleton] using bUM () {v} hv hv₀ t ht
  have hzero (v : E) (hv : v ∈ K.vertices) :
      ell (H.map 1 v) = 0 ↔ v ∈ K₀.vertices ∧ ell v = 0 := by
    constructor
    · intro hz
      have hv₀ : v ∈ K₀.vertices := by
        by_contra hn
        exact kO v hv hn hz
      refine ⟨hv₀, ?_⟩
      rwa [bYJ 1 v (K₀.vertices_subset_space hv₀)] at hz
    · rintro ⟨hv₀, hz⟩
      rw [bYJ 1 v (K₀.vertices_subset_space hv₀)]
      exact hz
  have mY2 (s : Finset E) (hs : s ∈ K.faces) :
      (∀ v ∈ s, ell (H.map 1 v) = 0) ↔
        s ∈ K₀.faces ∧ ∀ v ∈ s, ell v = 0 := by
    have hvK (v : E) (hv : v ∈ s) : v ∈ K.vertices :=
      K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    constructor
    · intro hz
      exact ⟨kL s hs (fun v hv => ((hzero v (hvK v hv)).mp (hz v hv)).1),
        fun v hv => ((hzero v (hvK v hv)).mp (hz v hv)).2⟩
    · rintro ⟨hs₀, hz⟩ v hv
      rw [bYJ 1 v (K₀.subset_space hs₀ hv)]
      exact hz v hv
  have brP : K.n9 (H.map 1) := fun s hs => a18 s (hK hs)
  have hinj : InjOn (H.map 1) K.space := (H.map 1).injective.injOn
  refine ⟨F, a18, ajv, hzero, mY2, ?_, bUM ()⟩
  refine ⟨brP.afc hinj, brP.apx hinj (hR.subset hK),
    ?_, brP.f96 hinj hK₀ (fun x hx => bYJ 1 x hx)⟩
  rw [brP.akX hinj, hKs]
theorem rbD
    {E : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E]
    (J B P C : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hB : B.faces.Finite)
    (hP : P.faces.Finite) (hC : C.faces.Finite)
    (hcv : Convex ℝ J.space) (hPB : P.space ⊆ B.space)
    (hBJ : B.space ⊆ J.space) (hCJ : C.space ⊆ J.space)
    (height ell : E →L[ℝ] ℝ) (oW : P.space ⊆ {x | height x = 0})
    (a95 : ∃ u : E, height u = 0 ∧ ell u ≠ 0) :
    ∃ R W K K₀ L : SimplicialComplex ℝ E,
      R.faces.Finite ∧ R.aqi J ∧ W ≤ R ∧ W.space = B.space ∧
      K ≤ W ∧ K.space = P.space ∧ K₀ ≤ K ∧
      K₀.space = P.space ∩ (C.space ∪ frontier J.space) ∧
      (∀ s ∈ K.faces, (∀ v ∈ s, v ∈ K₀.vertices) → s ∈ K₀.faces) ∧
      L.faces.Finite ∧ L.space = J.space ∩ {x | height x = 0 ∧ ell x = 0} ∧
      ∃ δ : ℝ, 0 < δ ∧
        (∀ v ∈ R.vertices, ell v ≠ 0 → δ ≤ |ell v|) ∧
        ∀ ε : ℝ, 0 < ε → ∃ H : aCl J.space C.space ε,
          R.n9 (H.map 1) ∧
          (∀ t x, height (H.map t x) = height x) ∧
          (∀ v ∈ R.vertices, ell v ≠ 0 → ∀ t,
            |ell (H.map t v) - ell v| < |ell v| / 2 ∧
              (0 < ell (H.map t v) ↔ 0 < ell v) ∧
              (ell (H.map t v) < 0 ↔ ell v < 0)) ∧
          (∀ v ∈ K.vertices,
            ell (H.map 1 v) = 0 ↔ v ∈ K₀.vertices ∧ ell v = 0) ∧
          (∀ s ∈ K.faces, (∀ v ∈ s, ell (H.map 1 v) = 0) ↔
            s ∈ K₀.faces ∧ ∀ v ∈ s, ell v = 0) ∧
          (∀ s ∈ W.faces, (∀ v ∈ s, ell (H.map 1 v) = 0) →
            ∀ v ∈ s, ell v = 0) ∧
          (∃ W' K' : SimplicialComplex ℝ E,
            W'.faces.Finite ∧ K'.faces.Finite ∧
            W'.space = H.map 1 '' B.space ∧ K'.space = H.map 1 '' P.space ∧
            K' ≤ W' ∧ K₀ ≤ K') ∧
          ∀ s ∈ K.faces, s ∉ K₀.faces → ∀ t ∈ L.faces,
            affineSpan ℝ (H.map 1 '' (s : Set E) ∪ (t : Set E)) =
                height.toLinearMap.ker.toAffineSubspace ∨
              Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (s : Set E))))
                (convexHull ℝ (t : Set E)) := by
  classical
  obtain ⟨D, hD, hDs⟩ := J.fsM hJ hcv
  obtain ⟨Q₀, hQ₀, mY3⟩ := C.a8k D hC hD
  have hQ₀J : Q₀.space ⊆ J.space := by
    rw [mY3, hDs]
    exact union_subset hCJ (J.adC hJ).isClosed.frontier_subset
  obtain ⟨P₀, hP₀, a55⟩ := P.a2f Q₀ hP hQ₀
  let M : Bool × Bool → SimplicialComplex ℝ E
    | (false, false) => B
    | (false, true) => P
    | (true, false) => P₀
    | (true, true) => Q₀
  have hM : ∀ i, (M i).faces.Finite := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> assumption
  have hMJ : ∀ i, (M i).space ⊆ J.space := by
    rintro ⟨a, b⟩
    cases a <;> cases b
    · exact hBJ
    · exact hPB.trans hBJ
    · exact fun x hx => hBJ (hPB (a55.subset hx).1)
    · exact hQ₀J
  obtain ⟨R, T, hR, hRJ, hT⟩ :=
    J.b27 hJ M hM hMJ
  let W := T (false, false)
  let K := T (false, true)
  let K₀ := T (true, false)
  let Q := T (true, true)
  have hW : W ≤ R := (hT (false, false)).1
  have hK : K ≤ R := (hT (false, true)).1
  have mY4 : K₀ ≤ R := (hT (true, false)).1
  have hQ : Q ≤ R := (hT (true, true)).1
  have hWs : W.space = B.space := (hT (false, false)).2.1
  have hKs : K.space = P.space := (hT (false, true)).2.1
  have hQs : Q.space = C.space ∪ frontier J.space := by
    rw [(hT (true, true)).2.1, mY3, hDs]
  have aw5 : K₀.space = P.space ∩ (C.space ∪ frontier J.space) := by
    rw [(hT (true, false)).2.1, a55, mY3, hDs]
  have hKW : K ≤ W := by
    intro s hs
    apply (hT (false, false)).2.2 s (hK hs)
    intro v hv
    apply SimplicialComplex.f6E hW
    · exact R.down_closed (hK hs) (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)
    · exact hWs.symm.subset (hPB (hKs.subset (K.subset_space hs hv)))
  have hK₀ : K₀ ≤ K := by
    intro s hs
    apply (hT (false, true)).2.2 s (mY4 hs)
    intro v hv
    apply SimplicialComplex.f6E hK
    · exact R.down_closed (mY4 hs) (Finset.singleton_subset_iff.mpr hv)
        (Finset.singleton_nonempty v)
    · exact hKs.symm.subset (aw5.subset (K₀.subset_space hs hv)).1
  have kL : ∀ s ∈ K.faces, (∀ v ∈ s, v ∈ K₀.vertices) → s ∈ K₀.faces :=
    fun s hs => (hT (true, false)).2.2 s (hK hs)
  have hfree : ∀ v ∈ K.vertices, v ∉ K₀.vertices → v ∉ Q.vertices := by
    intro v hv hv₀ hvQ
    apply hv₀
    apply SimplicialComplex.f6E mY4 (hK hv)
    exact aw5.symm.subset
      ⟨hKs.subset (K.vertices_subset_space hv), hQs.subset (Q.vertices_subset_space hvQ)⟩
  obtain ⟨V, hV, hVs⟩ :=
    J.co9 hJ height.toLinearMap.toAffineMap 0
  obtain ⟨L, hL, mGD⟩ :=
    V.co9 hV ell.toLinearMap.toAffineMap 0
  have hLs : L.space = J.space ∩ {x | height x = 0 ∧ ell x = 0} := by
    rw [mGD, hVs]
    ext x
    change ((x ∈ J.space ∧ height x = 0) ∧ ell x = 0) ↔
      (x ∈ J.space ∧ height x = 0 ∧ ell x = 0)
    exact and_assoc
  let A : AffineSubspace ℝ E := height.toLinearMap.ker.toAffineSubspace
  have hKA : K.space ⊆ A := fun x hx => oW (hKs.subset hx)
  have hLA : L.space ⊆ A := fun x hx => (hLs.subset hx).2.1
  obtain ⟨δ, hδ, aby⟩ :=
    rbB R.vertices
      (R.asy hR) ell
  refine ⟨R, W, K, K₀, L, hR, hRJ, hW, hWs, hKW, hKs, hK₀, aw5, kL,
    hL, hLs, δ, hδ, aby, ?_⟩
  intro ε hε
  obtain ⟨η, hη, cel⟩ := exists_pos_mul_lt (half_pos hδ) (‖ell‖ + 1)
  let ζ := min ε η
  have hζ : 0 < ζ := lt_min hε hη
  have iVy : (‖ell‖ + 1) * ζ < δ / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right ε η) (by positivity)).trans_lt cel
  have hRs : R.space = J.space := hRJ.aaN
  have dH4 : Convex ℝ R.space := hRs.symm ▸ hcv
  have e0Z : frontier R.space ⊆ Q.space := by
    rw [hRs, hQs]
    exact subset_union_right
  have e00 : K₀.space ⊆ Q.space := by
    rw [aw5, hQs]
    exact inter_subset_right
  obtain ⟨H, a18, bYJ, eDB, bUM⟩ :=
    SimplicialComplex.q8O R Q K K₀ hR dH4
      hQ e0Z hK kL e00 hfree A hKA (fun _ : Unit => L) (fun _ => hL)
      (fun _ => hLA) hζ
  let F : aCl J.space C.space ε :=
    { map := H.map
      continuous_map := H.continuous_map
      continuous_symm := H.continuous_symm
      zero := H.zero
      outside := by simpa only [hRs] using H.outside
      a4Q := fun t x hx => H.a4Q t x (hQs.symm.subset (Or.inl hx))
      carrier := by simpa only [hRs] using H.carrier
      bno := by
        rw [← hRs]
        exact H.bno
      small := fun t x => (H.small t x).trans_le (min_le_left ε η) }
  have ju (t : I) (x : E) : height (H.map t x) = height x := by
    have hd : H.map t x - x ∈ height.toLinearMap.ker := by
      simpa only [A, Submodule.toAffineSubspace_direction] using eDB t x
    have hz : height (H.map t x - x) = 0 := hd
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  have ajv (v : E) (hv : v ∈ R.vertices) (aom : ell v ≠ 0) (t : I) :
      |ell (H.map t v) - ell v| < |ell v| / 2 ∧
        (0 < ell (H.map t v) ↔ 0 < ell v) ∧
        (ell (H.map t v) < 0 ↔ ell v < 0) :=
    rbC ell hδ iVy (H.small t v)
      (aby v hv aom)
  have kO (v : E) (hv : v ∈ K.vertices) (hv₀ : v ∉ K₀.vertices) :
      ell (H.map 1 v) ≠ 0 := by
    intro hz
    have hvL : H.map 1 v ∈ L.space :=
      hLs.symm.subset ⟨hRs.subset ((H.carrier 1).subset
        ⟨v, R.vertices_subset_space (hK hv), rfl⟩),
        (ju 1 v).trans (oW (hKs.subset (K.vertices_subset_space hv))), hz⟩
    obtain ⟨s, hs, hvs⟩ := SimplicialComplex.mem_space_iff.mp hvL
    have arx := bUM () {v} hv hv₀ s hs
    simp only [Finset.coe_singleton] at arx
    rcases arx with hspan | hdisjoint
    · have hle : affineSpan ℝ (H.map 1 '' ({v} : Set E) ∪ (s : Set E)) ≤
          ell.toLinearMap.ker.toAffineSubspace := by
        apply affineSpan_le.mpr
        intro x hx
        change ell x = 0
        rcases hx with ⟨w, hw, rfl⟩ | hx
        · rw [mem_singleton_iff.mp hw]
          exact hz
        · exact (hLs.subset (L.subset_space hs hx)).2.2
      rw [hspan] at hle
      obtain ⟨u, hu, dtG⟩ := a95
      exact dtG (hle (show u ∈ A from hu))
    · have hv' : H.map 1 v ∈ intrinsicInterior ℝ
          (convexHull ℝ (H.map 1 '' ({v} : Set E))) := by
        simp only [image_singleton, convexHull_singleton, intrinsicInterior_singleton,
          mem_singleton_iff]
      exact Set.disjoint_left.mp hdisjoint hv' hvs
  have hzero (v : E) (hv : v ∈ K.vertices) :
      ell (H.map 1 v) = 0 ↔ v ∈ K₀.vertices ∧ ell v = 0 := by
    constructor
    · intro hz
      have hv₀ : v ∈ K₀.vertices := by
        by_contra hn
        exact kO v hv hn hz
      refine ⟨hv₀, ?_⟩
      rwa [bYJ 1 v (K₀.vertices_subset_space hv₀)] at hz
    · rintro ⟨hv₀, hz⟩
      rw [bYJ 1 v (K₀.vertices_subset_space hv₀)]
      exact hz
  have mY2 (s : Finset E) (hs : s ∈ K.faces) :
      (∀ v ∈ s, ell (H.map 1 v) = 0) ↔
        s ∈ K₀.faces ∧ ∀ v ∈ s, ell v = 0 := by
    have hvK (v : E) (hv : v ∈ s) : v ∈ K.vertices :=
      K.down_closed hs (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    constructor
    · intro hz
      exact ⟨kL s hs (fun v hv => ((hzero v (hvK v hv)).mp (hz v hv)).1),
        fun v hv => ((hzero v (hvK v hv)).mp (hz v hv)).2⟩
    · rintro ⟨hs₀, hz⟩ v hv
      rw [bYJ 1 v (K₀.subset_space hs₀ hv)]
      exact hz v hv
  have oL (s : Finset E) (hs : s ∈ W.faces)
      (hz : ∀ v ∈ s, ell (H.map 1 v) = 0) : ∀ v ∈ s, ell v = 0 := by
    intro v hv
    by_contra hn
    have hvR : v ∈ R.vertices := R.down_closed (hW hs)
      (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    have cQ := (ajv v hvR hn 1).1
    rw [hz v hv, zero_sub, abs_neg] at cQ
    have hnonneg := abs_nonneg (ell v)
    linarith
  have gVY : W.n9 (H.map 1) := fun s hs => a18 s (hW hs)
  have brP : K.n9 (H.map 1) := fun s hs => a18 s (hK hs)
  have dls : InjOn (H.map 1) W.space := (H.map 1).injective.injOn
  have b73 : InjOn (H.map 1) K.space := (H.map 1).injective.injOn
  have aboh : brP.afc b73 ≤ gVY.afc dls := by
    intro s hs
    change s ∈ (brP.afc b73).faces at hs
    change s ∈ (gVY.afc dls).faces
    rw [brP.aq0 b73] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    rw [gVY.aq0 dls]
    exact ⟨t, hKW ht, rfl⟩
  refine ⟨F, a18, ju, ajv, hzero, mY2, oL, ?_, bUM ()⟩
  refine ⟨gVY.afc dls, brP.afc b73,
    gVY.apx dls (hR.subset hW),
    brP.apx b73 (hR.subset hK), ?_, ?_, aboh,
    brP.f96 b73 hK₀ (fun x hx => bYJ 1 x hx)⟩
  · rw [gVY.akX dls, hWs]
  · rw [brP.akX b73, hKs]
end PoincareMT.aY.dO
end
section
open PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  (K A : SimplicialComplex ℝ E) [Fintype K.vertices] [Fintype A.vertices]
local notation "KA" => K.lJ.toPreAbstractSimplicialComplex
local notation "AA" => A.lJ.toPreAbstractSimplicialComplex
theorem khC (hAK : A ≤ K)
    (aEF : ∀ {s t : Finset E}, s ∈ A.faces → t ∈ K.faces → s ⊆ t → t ∈ A.faces)
    (z : Edge AA → ZMod 2) (hz : ak5 AA z = 0) :
    ak5 KA (Function.extend (K.a9C A hAK 2) z 0) = 0 := by
  classical
  let : Qt K.vertices := Classical.decEq K.vertices
  let i2 := K.a9C A hAK 2
  let i3 := K.a9C A hAK 3
  let ze := Function.extend i2 z 0
  have arT : ze ∘ i2 = z := by
    funext q
    exact i2.injective.extend_apply z 0 q
  funext t
  change ak5 KA ze t = 0
  by_cases ht : t ∈ Set.range i3
  · obtain ⟨q, rfl⟩ := ht
    calc
      ak5 KA ze (i3 q) = ak5 AA (ze ∘ i2) q :=
        (congrFun (K.iRb A hAK ze) q).symm
      _ = 0 := by rw [arT, hz]; rfl
  · rw [f8C]
    apply Finset.sum_eq_zero
    intro e he
    have hne : ¬∃ q, i2 q = e := by
      rintro ⟨q, rfl⟩
      apply ht
      apply (K.khD A hAK 3 t).mpr
      have hsub : (i2 q).val ⊆ t.val := (Finset.mem_filter.mp he).2
      have ad5 : (i2 q).val.map (Function.Embedding.subtype _) ⊆
          t.val.map (Function.Embedding.subtype _) := Finset.map_subset_map.mpr hsub
      change (K.a9C A hAK 2 q).val.map
        (Function.Embedding.subtype _) ⊆ t.val.map (Function.Embedding.subtype _) at ad5
      rw [K.e2m] at ad5
      exact aEF q.property.1 t.property.1 ad5
    exact Function.extend_apply' (f := (i2 : Edge AA → Edge KA))
      z (0 : Edge KA → ZMod 2) e hne
theorem aa2x (hAK : A ≤ K)
    (aEF : ∀ {s t : Finset E}, s ∈ A.faces → t ∈ K.faces → s ⊆ t → t ∈ A.faces)
    (aJE : LinearMap.ker (ak5 KA) = LinearMap.range (apR KA)) :
    LinearMap.ker (ak5 AA) = LinearMap.range (apR AA) := by
  classical
  apply le_antisymm
  · intro z hz
    let i2 := K.a9C A hAK 2
    let ze := Function.extend i2 z 0
    have hze : ze ∈ LinearMap.ker (ak5 KA) :=
      K.khC A hAK aEF z hz
    rw [aJE] at hze
    obtain ⟨a, ha⟩ := hze
    refine ⟨a ∘ K.cVR A hAK, ?_⟩
    rw [K.khE A hAK, ha]
    funext e
    exact i2.injective.extend_apply z 0 e
  · rintro z ⟨a, rfl⟩
    exact dgW AA a
variable [Qt E]
theorem aa2p
    (C : K.lJ.pZ.ConnectedComponent)
    [Fintype (K.abX C).vertices]
    (aJE : LinearMap.ker (ak5 KA) = LinearMap.range (apR KA)) :
    let L := (K.abX C).lJ.toPreAbstractSimplicialComplex
    LinearMap.ker (ak5 L) = LinearMap.range (apR L) :=
  K.aa2x (K.abX C)
    (K.aqj C) (fun hs ht hst => K.cc8 C hs ht hst)
    aJE
end Geometry.SimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qt E]
theorem aa2d
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {p : E} (hp : p ∈ K.vertices)
    (ell : E →ᴬ[ℝ] ℝ) (hell : ell.toAffineMap.linear ≠ 0)
    (hzero : ell p = 0) (kF : K.space ⊆ {z | 0 ≤ ell z})
    {V : Set E} (hV : IsOpen V) (hpV : p ∈ V)
    (amm : V ∩ {z | 0 ≤ ell z} ⊆ K.space) :
    ContractibleSpace (K.aaQ {p}).space := by
  let pK : K.space := ⟨p, K.vertices_subset_space hp⟩
  have ab8 : (K.ags {p}).space ∈ 𝓝[K.space] p := by
    rw [← map_nhds_subtype_val pK]
    apply K.dto hK hp pK
    simp [pK, intrinsicInterior_singleton]
  obtain ⟨η, hη, aa2e⟩ := Metric.mem_nhdsWithin_iff.mp ab8
  have cQ : V ∩ Metric.ball p η ∈ 𝓝 p :=
    inter_mem (hV.mem_nhds hpV) (Metric.ball_mem_nhds p hη)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp cQ
  have mP3 : Metric.ball p ε ∩ {z | 0 ≤ ell z} ⊆
      (K.ags {p}).space := by
    intro z hz
    exact aa2e ⟨(hball hz.1).2, amm ⟨(hball hz.1).1, hz.2⟩⟩
  let B : Set E := (Metric.ball p ε ∩ {z | 0 ≤ ell z}) \ {p}
  let D : Set E := (K.ags {p}).space \
    (affineSpan ℝ (({p} : Finset E) : Set E) : Set E)
  have hspan : (affineSpan ℝ (({p} : Finset E) : Set E) : Set E) = {p} := by
    simp only [Finset.coe_singleton, AffineSubspace.coe_affineSpan_singleton]
  have hBD : B ⊆ D := by
    intro z hz
    exact ⟨mP3 hz.1, hspan.symm ▸ hz.2⟩
  obtain ⟨R, bFH, czZ, fs9⟩ := K.kdw hK {p}
  have cc5 : p ∈ convexHull ℝ (({p} : Finset E) : Set E) := by simp
  have hcompact : Qj (K.aaQ {p}).space :=
    (K.aaQ {p}).adC (cwM hK {p})
  obtain ⟨M, hM, hbound⟩ := hcompact.isBounded.subset_ball_lt 0 p
  let δ : ℝ := min (1 / 2) (ε / (2 * M))
  have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have aBe : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδM : δ * M < ε := by
    have hle : δ ≤ ε / (2 * M) := min_le_right _ _
    have hle' : δ * (2 * M) ≤ ε := (le_div_iff₀ (by positivity)).mp hle
    nlinarith
  have w8 (y : E) (hy : y ∈ (K.aaQ {p}).space) :
      AffineMap.lineMap p y δ ∈ B := by
    obtain ⟨hD, _⟩ := fs9 p cc5 y hy δ ⟨hδpos, aBe⟩
    have cB1 : K.ags {p} ≤ K := fun _ ht => ht.1
    refine ⟨⟨?_, kF (zV cB1 hD.1)⟩, ?_⟩
    · rw [Metric.mem_ball, dist_lineMap_left, Real.norm_eq_abs,
        abs_of_pos hδpos, dist_comm]
      exact (mul_lt_mul_of_pos_left (Metric.mem_ball.mp (hbound hy)) hδpos).trans hδM
    · exact hspan ▸ hD.2
  let ρ : C(B, (K.aaQ {p}).space) :=
    ⟨fun z => ⟨R z, czZ (hBD z.property)⟩,
      (bFH.mono hBD).domRestrict.subtype_mk _⟩
  let σ : C((K.aaQ {p}).space, B) :=
    ⟨fun y => ⟨AffineMap.lineMap p (y : E) δ, w8 y y.property⟩, by
      apply Continuous.subtype_mk
      simp only [AffineMap.lineMap_apply_module]
      exact continuous_const.add (continuous_const.smul continuous_subtype_val)⟩
  have yQ : Function.LeftInverse ρ σ := by
    intro y
    apply Subtype.ext
    exact (fs9 p cc5 y y.property δ ⟨hδpos, aBe⟩).2
  let : ContractibleSpace B :=
    ell.aa2f hell hzero hε
  exact ρ.aa2g σ yQ
end Geometry.SimplicialComplex
end
section
namespace PreAbstractSimplicialComplex.afK
variable {ι : Type*} (A : PreAbstractSimplicialComplex ι)
theorem q7M (q r : Triangle A) (hqr : q ≠ r)
    (e f : Edge A) (heq : e.val ⊆ q.val) (her : e.val ⊆ r.val)
    (hfq : f.val ⊆ q.val) (hfr : f.val ⊆ r.val) : e = f := by
  classical
  have hne : q.val ∩ r.val ≠ q.val := by
    intro h
    have hsub : q.val ⊆ r.val := by
      intro x hx
      rw [← h] at hx
      exact (Finset.mem_inter.mp hx).2
    apply hqr
    apply Subtype.ext
    exact Finset.eq_of_subset_of_card_le hsub (by rw [q.property.2, r.property.2])
  have hlt := Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, hne⟩)
  have hcard : (q.val ∩ r.val).card ≤ 2 := by rw [q.property.2] at hlt; omega
  have he : e.val = q.val ∩ r.val := Finset.eq_of_subset_of_card_le
    (fun x hx => Finset.mem_inter.mpr ⟨heq hx, her hx⟩)
    (by rw [e.property.2]; exact hcard)
  have hf : f.val = q.val ∩ r.val := Finset.eq_of_subset_of_card_le
    (fun x hx => Finset.mem_inter.mpr ⟨hfq hx, hfr hx⟩)
    (by rw [f.property.2]; exact hcard)
  exact Subtype.ext (he.trans hf.symm)
theorem mW0 (T : SimpleGraph ι)
    (s : (ayq A T).edgeSet) :
    ∃! e : Edge A, ¬bEb A T e ∧ ∀ q ∈ s.val, e.val ⊆ q.val := by
  rcases s with ⟨s, hs⟩
  induction s using Sym2.ind with
  | h q r =>
    obtain ⟨hqr, e, he, heq, her⟩ := (ayq A T).mem_edgeSet.mp hs
    refine ⟨e, ⟨he, ?_⟩, ?_⟩
    · intro t ht
      rcases Sym2.mem_iff.mp ht with rfl | rfl
      · exact heq
      · exact her
    · intro f hf
      exact q7M A q r hqr f e
        (hf.2 q (Sym2.mem_mk_left q r)) (hf.2 r (Sym2.mem_mk_right q r)) heq her
variable [Fintype ι]
open Classical in
theorem mW1 (T : SimpleGraph ι)
    (k9 : ∀ e : Edge A, (azV A e).card = 2)
    (s : (ayq A T).edgeSet) (e : Edge A)
    (q7N : ∀ q ∈ s.val, e.val ⊆ q.val) : azV A e = s.val.toFinset := by
  rcases s with ⟨s, hs⟩
  induction s using Sym2.ind with
  | h q r =>
    have hqr := ((ayq A T).mem_edgeSet.mp hs).1
    rw [Sym2.toFinset_mk_eq]
    exact kjY A (fun e => (k9 e).le) e q r hqr
      (q7N q (Sym2.mem_mk_left q r)) (q7N r (Sym2.mem_mk_right q r))
noncomputable def br2 (T : SimpleGraph ι)
    (k9 : ∀ e : Edge A, (azV A e).card = 2) :
    (ayq A T).edgeSet ≃ {e : Edge A // ¬bEb A T e} := by
  classical
  choose f hf using fun s => (mW0 A T s).exists
  let j : (ayq A T).edgeSet →
      {e : Edge A // ¬bEb A T e} := fun s => ⟨f s, (hf s).1⟩
  apply Equiv.ofBijective j
  constructor
  · intro p q hpq
    have he : f p = f q := congrArg Subtype.val hpq
    apply Subtype.ext
    apply Sym2.toFinset_injective
    rw [← mW1 A T k9 p (f p) (hf p).2,
      ← mW1 A T k9 q (f q) (hf q).2, he]
  · intro e
    obtain ⟨q, r, hqr, hpair⟩ := Finset.card_eq_two.mp (k9 e.val)
    have heq : e.val.val ⊆ q.val := (Finset.mem_filter.mp
      (show q ∈ azV A e.val by rw [hpair]; simp)).2
    have her : e.val.val ⊆ r.val := (Finset.mem_filter.mp
      (show r ∈ azV A e.val by rw [hpair]; simp)).2
    let s : (ayq A T).edgeSet :=
      ⟨s(q, r), (ayq A T).mem_edgeSet.mpr
        ⟨hqr, e.val, e.property, heq, her⟩⟩
    refine ⟨s, ?_⟩
    apply Subtype.ext
    exact q7M A q r hqr (f s) e.val
      ((hf s).2 q (Sym2.mem_mk_left q r)) ((hf s).2 r (Sym2.mem_mk_right q r)) heq her
theorem q7O (T : SimpleGraph ι)
    (k9 : ∀ e : Edge A, (azV A e).card = 2) :
    Nat.card (ayq A T).edgeSet =
      Nat.card {e : Edge A // ¬bEb A T e} :=
  Nat.card_congr (br2 A T k9)
end PreAbstractSimplicialComplex.afK
end
section
open PreAbstractSimplicialComplex.afK
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  (K A : SimplicialComplex ℝ E) [Fintype K.vertices] [Fintype A.vertices]
local notation "KA" => K.lJ.toPreAbstractSimplicialComplex
local notation "AA" => A.lJ.toPreAbstractSimplicialComplex
open Classical in
theorem abgj (hAK : A ≤ K) :
    (LinearMap.funLeft (ZMod 2) (ZMod 2)
        (K.a9C A hAK 3)).dualMap (cWf AA) =
      eCQ KA
        (fun t => t.val.map (Function.Embedding.subtype _) ∈ A.faces) := by
  classical
  apply LinearMap.ext
  intro f
  change cWf AA (f ∘ K.a9C A hAK 3) = _
  rw [kki, kkj]
  apply Finset.sum_bij (fun t _ => K.a9C A hAK 3 t)
  · intro t _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [K.e2m]
    exact t.property.1
  · intro t _ u _ h
    exact (K.a9C A hAK 3).injective h
  · intro q hq
    obtain ⟨t, ht⟩ := (K.khD A hAK 3 q).mpr
      (Finset.mem_filter.mp hq).2
    exact ⟨t, Finset.mem_univ _, ht⟩
  · intro t _
    rfl
omit [Fintype K.vertices] [Fintype A.vertices] in
open Classical in
theorem abgk [Finite K.vertices] (hAK : A ≤ K)
    (c : Module.Dual (ZMod 2) (Triangle KA → ZMod 2)) :
    c ∈ LinearMap.range (LinearMap.funLeft (ZMod 2) (ZMod 2)
        (K.a9C A hAK 3)).dualMap ↔
      ∀ t : Triangle KA,
        t.val.map (Function.Embedding.subtype _) ∉ A.faces → c (Pi.single t 1) = 0 := by
  let : Fintype K.vertices := Fintype.ofFinite _
  rw [aa3k]
  simp only [K.khD A hAK 3]
  constructor
  · intro h t ht
    convert h t ht using 1
    congr 1
    funext q
    by_cases hq : q = t <;> simp [hq]
  · intro h t ht
    convert h t ht using 1
    congr 1
    funext q
    by_cases hq : q = t <;> simp [hq]
omit [Fintype A.vertices] in
theorem abgl (hAK : A ≤ K) (t : Triangle AA) :
    eCQ KA
      (fun q => q.val.map (Function.Embedding.subtype _) ∈ A.faces) ≠ 0 := by
  classical
  have ht : (K.a9C A hAK 3 t).val.map
      (Function.Embedding.subtype _) ∈ A.faces := by
    rw [K.e2m]
    exact t.property.1
  intro h
  have hz := q1s KA
    (fun q => q.val.map (Function.Embedding.subtype _) ∈ A.faces)
    (K.a9C A hAK 3 t)
  rw [h, LinearMap.zero_apply, if_pos ht] at hz
  exact zero_ne_one hz
end Geometry.SimplicialComplex
end
section
open Set unitInterval
namespace Geometry.SimplicialComplex
theorem qMt
    {E ι : Type*} [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    (J P P₀ : SimplicialComplex ℝ E)
    (hJ : J.faces.Finite) (hP : P.faces.Finite) (hP₀ : P₀.faces.Finite)
    (hcv : Convex ℝ J.space) (aGq : P₀.space ⊆ P.space)
    (hPJ : P.space ⊆ J.space)
    (cW : P.space ∩ frontier J.space ⊆ P₀.space)
    (L : ι → SimplicialComplex ℝ E) (hL : ∀ i, (L i).faces.Finite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R K K₀ : SimplicialComplex ℝ E,
      R.faces.Finite ∧ R.aqi J ∧ K ≤ R ∧ K.space = P.space ∧
      K₀ ≤ K ∧ K₀.space = P₀.space ∧
      (∀ s ∈ K.faces, (∀ v ∈ s, v ∈ K₀.vertices) → s ∈ K₀.faces) ∧
      ∃ H : aCl J.space P₀.space ε,
        R.n9 (H.map 1) ∧
        (∃ A : SimplicialComplex ℝ E,
          A.faces.Finite ∧ A.space = H.map 1 '' P.space) ∧
        ∀ i s, s ∈ K.faces → s ∉ K₀.faces → ∀ t, t ∈ (L i).faces →
          affineSpan ℝ (H.map 1 '' (s : Set E) ∪ (t : Set E)) = ⊤ ∨
            Disjoint (intrinsicInterior ℝ (convexHull ℝ (H.map 1 '' (s : Set E))))
              (convexHull ℝ (t : Set E)) := by
  obtain ⟨R, K, K₀, Q, hR, hRJ, hK, hKs, hK₀, aw5,
    kL, hQ, hQs, hfree⟩ :=
    J.mP7 P P₀ hJ hP hP₀ hcv aGq hPJ cW
  have hRs : R.space = J.space := hRJ.aaN
  have dH4 : Convex ℝ R.space := hRs.symm ▸ hcv
  have e0Z : frontier R.space ⊆ Q.space := by
    rw [hRs, hQs]
    exact subset_union_right
  have e00 : K₀.space ⊆ Q.space := by
    rw [aw5, hQs]
    exact subset_union_left
  obtain ⟨H, a18, bYJ, bUM⟩ :=
    mG4 R Q K K₀ hR dH4 hQ e0Z hK
      kL e00 hfree L hL hε
  let F : aCl J.space P₀.space ε :=
    { map := H.map
      continuous_map := H.continuous_map
      continuous_symm := H.continuous_symm
      zero := H.zero
      outside := by simpa only [hRs] using H.outside
      a4Q := fun t x hx => bYJ t x (aw5.symm ▸ hx)
      carrier := by simpa only [hRs] using H.carrier
      bno := by
        rw [← hRs]
        exact H.bno
      small := H.small }
  refine ⟨R, K, K₀, hR, hRJ, hK, hKs, hK₀, aw5, kL,
    F, a18, ?_, bUM⟩
  have brP : K.n9 (H.map 1) := fun s hs => a18 s (hK hs)
  have hinj : InjOn (H.map 1) K.space := (H.map 1).injective.injOn
  refine ⟨brP.afc hinj, brP.apx hinj (hR.subset hK), ?_⟩
  rw [brP.akX hinj, hKs]
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace IsLocalHomeomorph
variable {X M E ι κ : Type*} [Qd X] [Qd M]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
theorem khz
    {p : X → M} (hp : IsLocalHomeomorph p)
    (e : ι → Qb M E)
    (d : κ → Qb X E) (index : κ → ι)
    (bQl : ∀ k, (d k).target ⊆ (e (index k)).target)
    (bzI : ∀ k, EqOn (p ∘ (d k).symm) (e (index k)).symm (d k).target)
    {R : Set M}
    (fq : ∀ x ∈ frontier R,
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : Qb M E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ i, (e i).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, y ∈ R ↔ 0 ≤ ell (B y)) :
    ∀ x ∈ frontier (p ⁻¹' R),
      ∃ (ell : E →ᴬ[ℝ] ℝ) (v : E) (B : Qb X E),
        ell.contLinear v = 1 ∧ x ∈ B.source ∧ ell (B x) = 0 ∧
        (∀ k, (d k).symm.trans B ∈ jz E) ∧
        ∀ y ∈ B.source, y ∈ p ⁻¹' R ↔ 0 ≤ ell (B y) := by
  intro x hx
  have hpx : p x ∈ frontier R := by
    rw [← hp.isOpenMap.preimage_frontier_eq_frontier_preimage hp.continuous R] at hx
    exact hx
  obtain ⟨ell, v, B, hv, hxB, egM, lV, j8⟩ := fq (p x) hpx
  let B' : Qb X E := (hp.localInverseAt x).symm.trans B
  have hval : (B' : X → E) = B ∘ p := by
    funext y
    change B ((hp.localInverseAt x).symm y) = B (p y)
    rw [hp.localInverseAt_symm]
  have hsource : MapsTo p B'.source B.source := by
    intro y hy
    change y ∈ (hp.localInverseAt x).target ∧
      (hp.localInverseAt x).symm y ∈ B.source at hy
    simpa only [hp.localInverseAt_symm] using hy.2
  have hxB' : x ∈ B'.source := by
    change x ∈ (hp.localInverseAt x).target ∧
      (hp.localInverseAt x).symm x ∈ B.source
    simpa only [hp.self_mem_localInverseAt_target, hp.localInverseAt_symm, true_and]
      using hxB
  refine ⟨ell, v, B', hv, hxB', ?_, ?_, ?_⟩
  · rw [hval]
    exact egM
  · intro k
    have hsub : ((d k).symm.trans B').source ⊆
        ((e (index k)).symm.trans B).source := by
      intro z hz
      refine ⟨bQl k hz.1, ?_⟩
      have h := hsource hz.2
      have he : p ((d k).symm z) = (e (index k)).symm z := bzI k hz.1
      change p ((d k).symm z) ∈ B.source at h
      change (e (index k)).symm z ∈ B.source
      exact he ▸ h
    have heq : EqOn ((d k).symm.trans B')
        ((e (index k)).symm.trans B) ((d k).symm.trans B').source := by
      intro z hz
      change B' ((d k).symm z) = B ((e (index k)).symm z)
      rw [hval]
      exact congrArg B (bzI k hz.1)
    apply (amL _).mpr
    exact (((amL _).mp (lV (index k))).mono
      ((d k).symm.trans B').open_source hsub).congr heq.symm
  · intro y hy
    rw [hval]
    exact j8 (p y) (hsource hy)
end IsLocalHomeomorph
end
section
namespace PreAbstractSimplicialComplex
variable {V : Type*} (A : PreAbstractSimplicialComplex V)
theorem iUw (s t : A.faces)
    (hcard : s.val.card = t.val.card) : ¬A.dZj.Adj s t := by
  rintro ⟨hne, hst | hts⟩
  · exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hst hcard.ge))
  · exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hts hcard.le).symm)
theorem kkn (s t : A.faces)
    (hcard : s.val.card < t.val.card) : A.dZj.Adj s t ↔ s.val ⊆ t.val := by
  constructor
  · rintro ⟨_, hst | hts⟩
    · exact hst
    · exact (Nat.not_le_of_lt hcard (Finset.card_le_card hts)).elim
  · intro hst
    refine ⟨?_, Or.inl hst⟩
    intro he
    exact (Nat.ne_of_lt hcard) (congrArg (fun q : A.faces => q.val.card) he)
end PreAbstractSimplicialComplex
open PreAbstractSimplicialComplex.afK
namespace AbstractSimplicialComplex
variable {V : Type*} [Qt V] (A : AbstractSimplicialComplex V)
  (T : SimpleGraph V) (hT : T ≤ A.pZ)
noncomputable def cMF : V ⊕ T.edgeSet → A.faces
  | Sum.inl v => ⟨{v}, A.singleton_mem v⟩
  | Sum.inr e => ⟨e.val.toFinset, by
      obtain ⟨q, hq, _⟩ := A.kko T hT e
      rw [← hq]
      exact q.property.1⟩
theorem gVm (e : T.edgeSet) :
    (A.cMF T hT (Sum.inr e)).val.card = 2 :=
  Sym2.card_toFinset_of_not_isDiag _ (T.not_isDiag_of_mem_edgeSet e.property)
theorem abg0 : Function.Injective (A.cMF T hT) := by
  intro x y h
  rcases x with v | e <;> rcases y with w | d
  · exact congrArg Sum.inl (Finset.singleton_injective (congrArg Subtype.val h))
  · have hc := congrArg (fun s : A.faces => s.val.card) h
    change 1 = (A.cMF T hT (Sum.inr d)).val.card at hc
    rw [A.gVm] at hc
    omega
  · have hc := congrArg (fun s : A.faces => s.val.card) h
    change (A.cMF T hT (Sum.inr e)).val.card = 1 at hc
    rw [A.gVm] at hc
    omega
  · exact congrArg Sum.inr
      (Subtype.ext (Sym2.toFinset_injective (congrArg Subtype.val h)))
private theorem q8l (v : V) (e : T.edgeSet) :
    A.toPreAbstractSimplicialComplex.dZj.Adj
      (A.cMF T hT (Sum.inl v)) (A.cMF T hT (Sum.inr e)) ↔
        v ∈ e.val := by
  rw [A.toPreAbstractSimplicialComplex.kkn _ _ (by
    change 1 < (A.cMF T hT (Sum.inr e)).val.card
    rw [A.gVm]
    omega)]
  change {v} ⊆ e.val.toFinset ↔ v ∈ e.val
  rw [Finset.singleton_subset_iff, Sym2.mem_toFinset]
noncomputable def q8m :
    T.bHc ↪g A.toPreAbstractSimplicialComplex.dZj where
  toFun := A.cMF T hT
  inj' := A.abg0 T hT
  map_rel_iff' := by
    intro x y
    rcases x with v | e <;> rcases y with w | d
    · exact iff_false_intro
        (A.toPreAbstractSimplicialComplex.iUw _ _ (by
          change ({v} : Finset V).card = ({w} : Finset V).card
          simp only [Finset.card_singleton]))
    · exact A.q8l T hT v d
    · exact (A.toPreAbstractSimplicialComplex.dZj.adj_comm _ _).trans
        (A.q8l T hT w e)
    · exact iff_false_intro
        (A.toPreAbstractSimplicialComplex.iUw _ _ (by
          change (A.cMF T hT (Sum.inr e)).val.card =
            (A.cMF T hT (Sum.inr d)).val.card
          rw [A.gVm, A.gVm]))
end AbstractSimplicialComplex
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qt E]
theorem mG1
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {s : Finset E} (hs : s ∈ K.faces)
    (ell : E →ᴬ[ℝ] ℝ) (hell : ell.toAffineMap.linear ≠ 0)
    (kF : K.space ⊆ {z | 0 ≤ ell z})
    (hzero : ∀ z ∈ affineSpan ℝ (s : Set E), ell z = 0)
    {V : Set E} (hV : IsOpen V)
    (amm : V ∩ {z | 0 ≤ ell z} ⊆ K.space)
    (nZ : (convexHull ℝ (s : Set E) ∩ V).Nonempty) :
    IsConnected (K.aaQ s).space := by
  obtain ⟨x, hxs, hxV⟩ :=
    (convex_convexHull ℝ (s : Set E)).cwx hV nZ
  let xK : K.space := ⟨x, K.convexHull_subset_space hs (intrinsicInterior_subset hxs)⟩
  have ab8 : (K.ags s).space ∈ 𝓝[K.space] x := by
    rw [← map_nhds_subtype_val xK]
    exact K.dto hK hs xK hxs
  obtain ⟨δ, hδ, abgF⟩ := Metric.mem_nhdsWithin_iff.mp ab8
  have cQ : V ∩ Metric.ball x δ ∈ 𝓝 x :=
    inter_mem (hV.mem_nhds hxV) (Metric.ball_mem_nhds x hδ)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp cQ
  have mP3 : Metric.ball x ε ∩ {z | 0 ≤ ell z} ⊆ (K.ags s).space := by
    intro z hz
    exact abgF ⟨(hball hz.1).2, amm ⟨(hball hz.1).1, hz.2⟩⟩
  let A := affineSpan ℝ (s : Set E)
  let B := (Metric.ball x ε ∩ {z | 0 ≤ ell z}) \ (A : Set E)
  let D := (K.ags s).space \ (A : Set E)
  have hBD : B ⊆ D := fun _ hy => ⟨mP3 hy.1, hy.2⟩
  have hconn : IsConnected B := by
    apply ell.abgu hell Metric.isOpen_ball (convex_ball x ε)
    · refine ⟨x, Metric.mem_ball_self hε, ?_⟩
      change 0 ≤ ell x
      rw [hzero x (convexHull_subset_affineSpan _ (intrinsicInterior_subset hxs))]
    · intro z hz
      exact hzero z hz
  obtain ⟨R, bFH, czZ, fs9⟩ := K.kdw hK s
  have himage : R '' B = (K.aaQ s).space := by
    apply subset_antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact czZ (hBD hy)
    · intro y hy
      have iJ : ∀ᶠ r : ℝ in 𝓝[>] 0,
          AffineMap.lineMap x y r ∈ Metric.ball x ε :=
        AffineMap.lineMap_continuous.continuousWithinAt.eventually_mem
          (by simpa using Metric.ball_mem_nhds x hε)
      obtain ⟨r, ckX, hr⟩ := (iJ.and (Ioo_mem_nhdsGT zero_lt_one)).exists
      obtain ⟨hrD, hrR⟩ := fs9 x (intrinsicInterior_subset hxs) y hy r
        ⟨hr.1, hr.2.le⟩
      have cB1 : K.ags s ≤ K := fun _ ht => ht.1
      have a9N : 0 ≤ ell (AffineMap.lineMap x y r) :=
        kF (zV cB1 hrD.1)
      exact ⟨AffineMap.lineMap x y r, ⟨⟨ckX, a9N⟩, hrD.2⟩, hrR⟩
  rw [← himage]
  exact hconn.image R (bFH.mono hBD)
end Geometry.SimplicialComplex
end
section
open Set
namespace Set
variable {E F V : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
  [Qa V] [Qc ℝ V]
theorem c8.rmG
    {C B b : Set E} {D : Set ℝ} {z : ℝ}
    (hball : c8 V (frontier (C ×ˢ D) \ interior B ×ˢ {z})
      (b ×ˢ {z})) (e : E ≃ᴬ[ℝ] F) :
    c8 V
      (frontier ((e '' C) ×ˢ D) \ interior (e '' B) ×ˢ {z}) ((e '' b) ×ˢ {z}) := by
  let G := e.prodCongr (ContinuousAffineEquiv.refl ℝ ℝ)
  have hprod (s : Set E) (t : Set ℝ) : G '' (s ×ˢ t) = (e '' s) ×ˢ t := by
    change Prod.map e id '' (s ×ˢ t) = (e '' s) ×ˢ t
    rw [prodMap_image_prod, image_id]
  have cW : G '' frontier (C ×ˢ D) = frontier ((e '' C) ×ˢ D) :=
    (G.toHomeomorph.image_frontier (C ×ˢ D)).trans (congrArg frontier (hprod C D))
  have hinter : e '' interior B = interior (e '' B) := e.toHomeomorph.image_interior B
  have o7 : G '' (frontier (C ×ˢ D) \ interior B ×ˢ {z}) =
      frontier ((e '' C) ×ˢ D) \ interior (e '' B) ×ˢ {z} := by
    rw [image_sdiff G.injective, cW, hprod, hinter]
  have himage := hball.affine_image G.toContinuousAffineMap G.injective.injOn
  change c8 V (G '' (frontier (C ×ˢ D) \ interior B ×ˢ {z}))
    (G '' (b ×ˢ {z})) at himage
  rwa [o7, hprod] at himage
end Set
end
section
open Set
namespace ContinuousAffineMap
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem mXN (a : F →ᴬ[ℝ] E) {s : Set E} (hcv : Convex ℝ s)
    (hne : ∃ y, a y ∈ interior s) : interior (a ⁻¹' s) = a ⁻¹' interior s := by
  apply Subset.antisymm _ (preimage_interior_subset_interior_preimage a.continuous)
  intro x hx
  by_contra hnot
  obtain ⟨y, hy⟩ := hne
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hcv.interior isOpen_interior hnot
  have hle : ∀ z ∈ s, L z ≤ L (a x) := by
    intro z hz
    apply le_on_closure (fun w hw => (hL w hw).le)
      L.continuous.continuousOn continuousOn_const
    rw [hcv.closure_interior_eq_closure_of_nonempty_interior ⟨a y, hy⟩]
    exact subset_closure hz
  let A : F →ᵃ[ℝ] ℝ := L.toLinearMap.toAffineMap.comp a.toAffineMap -
    AffineMap.const ℝ F (L (a x))
  have hAx : A x = 0 := sub_self _
  have hAy : A y < 0 := sub_neg.mpr (hL (a y) hy)
  have hA : A.linear ≠ 0 := by
    intro hzero
    have h := A.linearMap_vsub y x
    change A.linear (y - x) = A y - A x at h
    rw [hzero, LinearMap.zero_apply, hAx, sub_zero] at h
    linarith
  have hsub : a ⁻¹' s ⊆ {z | A z ≤ 0} := fun z hz => sub_nonpos.mpr (hle (a z) hz)
  have hxi := interior_mono hsub hx
  rw [A.gTm hA] at hxi
  change A x < 0 at hxi
  exact (hAx ▸ hxi).false
theorem gRQ (a : F →ᴬ[ℝ] E) {s : Set E}
    (hs : IsClosed s) (hcv : Convex ℝ s) (hne : ∃ y, a y ∈ interior s) :
    frontier (a ⁻¹' s) = a ⁻¹' frontier s := by
  rw [frontier, (hs.preimage a.continuous).closure_eq, a.mXN hcv hne,
    frontier, hs.closure_eq, preimage_sdiff]
end ContinuousAffineMap
end
section
open Set Metric Geometry
namespace Set
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem IsCompact.bYC {S : Set E} (hS : Qj S) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ Convex ℝ K.space ∧
      S ⊆ interior K.space := by
  classical
  let ι := Fin (Module.finrank ℝ E)
  let c : E ≃L[ℝ] (ι → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [ι])
  obtain ⟨R, hR, hbound⟩ := (hS.image c.continuous).isBounded.exists_pos_norm_lt
  let C : Set E := c ⁻¹' closedBall (0 : ι → ℝ) R
  have hC : Qj C := c.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hcv : Convex ℝ C := (convex_closedBall (0 : ι → ℝ) R).linear_preimage c.toLinearMap
  have hSC : S ⊆ interior C := by
    intro x hx
    change x ∈ interior (c.toHomeomorph ⁻¹' closedBall (0 : ι → ℝ) R)
    rw [← c.toHomeomorph.preimage_interior]
    apply ball_subset_interior_closedBall
    change c x ∈ ball (0 : ι → ℝ) R
    rw [mem_ball, dist_zero_right]
    exact hbound (c x) (mem_image_of_mem c hx)
  let A : ι ⊕ ι → E →ᵃ[ℝ] ℝ := fun i =>
    ((bwR i).comp c.toLinearMap).toAffineMap - AffineMap.const ℝ E R
  let H := Finset.univ.image A
  have hrep : C = {x | ∀ a ∈ H, a x ≤ 0} := by
    ext x
    change dist (c x) 0 ≤ R ↔ ∀ a ∈ H, a x ≤ 0
    rw [dist_zero_right]
    constructor
    · intro hx a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      change bwR i (c x) - R ≤ 0
      exact sub_nonpos.mpr ((eg8 i (c x)).trans hx)
    · intro hx
      apply (pi_norm_le_iff_of_nonneg hR.le).mpr
      intro i
      have hp : c x i - R ≤ 0 := hx (A (.inl i)) (Finset.mem_image.mpr ⟨.inl i, by simp, rfl⟩)
      have hn : -(c x i) - R ≤ 0 := hx (A (.inr i)) (Finset.mem_image.mpr ⟨.inr i, by simp, rfl⟩)
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨K, hK, hKC⟩ := hC.b3f H hrep
  exact ⟨K, hK, hKC.symm ▸ hcv, hKC.symm ▸ hSC⟩
end Set
end
section
open Set NormedSpace
open scoped Topology
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem IsCompact.c5G {s : Set E} (hs : Qj s)
    (hcv : Convex ℝ s) (hzero : (0 : E) ∈ interior s) {x : E} (hx : x ≠ 0) :
    0 < (gauge s x)⁻¹ ∧ (gauge s x)⁻¹ • x ∈ frontier s := by
  have hnhds : s ∈ 𝓝 (0 : E) := mem_interior_iff_mem_nhds.mp hzero
  have hpos : 0 < gauge s x := (gauge_pos (absorbent_nhds_zero hnhds)
    (isVonNBounded_of_isBounded ℝ hs.isBounded)).mpr hx
  refine ⟨inv_pos.mpr hpos, (gauge_eq_one_iff_mem_frontier hcv hnhds).mp ?_⟩
  rw [gauge_smul_of_nonneg (inv_nonneg.mpr hpos.le), smul_eq_mul,
    inv_mul_cancel₀ hpos.ne']
theorem IsCompact.nmc {s : Set E} (hs : Qj s)
    (hcv : Convex ℝ s) (hzero : (0 : E) ∈ interior s) {x : E} (hx : x ≠ 0) :
    ∃ y ∈ frontier s, normalize y = normalize x := by
  obtain ⟨hpos, hmem⟩ := hs.c5G hcv hzero hx
  exact ⟨_, hmem, normalize_smul_of_pos hpos x⟩
variable [FiniteDimensional ℝ E]
theorem eEE {ι : Type*} [Finite ι]
    (L : ι → E →ₗ[ℝ] ℝ) (hL : ∀ i, L i ≠ 0) :
    frontier {x | ∀ i, L i x ≤ 1} =
      {x | (∀ i, L i x ≤ 1) ∧ ∃ i, L i x = 1} := by
  let A : ι → E →ᵃ[ℝ] ℝ := fun i => (L i).toAffineMap - AffineMap.const ℝ E 1
  have hA : ∀ i, (A i).linear ≠ 0 := by
    intro i
    simpa [A] using hL i
  have h := ac1k A hA
  simpa only [A, AffineMap.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap,
    AffineMap.const_apply, sub_nonpos, sub_eq_zero] using h
theorem i4Y {ι : Type*} [Finite ι]
    (L : ι → E →ₗ[ℝ] ℝ) (hL : ∀ i, L i ≠ 0)
    {x : E} {r : ℝ} (hr : 0 < r) {i : ι} (hi : ∀ j, L j x ≤ L i x)
    (cW : r • x ∈ frontier {y | ∀ j, L j y ≤ 1}) : L i (r • x) = 1 := by
  rw [eEE L hL] at cW
  obtain ⟨hle, j, hj⟩ := cW
  apply le_antisymm (hle i)
  rw [← hj]
  simpa only [map_smul, smul_eq_mul] using mul_le_mul_of_nonneg_left (hi j) hr.le
end
section
open Set Geometry
namespace Set
variable {M E F : Type*}
  [Qa M] [Qc ℝ M]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem c8.dKG
    {d q : Set E} (hd : c8 M d q) (e : E ≃L[ℝ] F) :
    c8 M (e '' d) (e '' q) ∧
    (e.toHomeomorph.image d).f8 ∧
    (∀ x : d, (e.toHomeomorph.image d x : F) = e x) ∧
    (∀ (u : Set E) (x : d), (x : E) ∈ u ↔
      (e.toHomeomorph.image d x : F) ∈ e '' u) ∧
    ∀ (u : Set E) (hud : u ⊆ d) (x : u),
      e.toHomeomorph.image d ⟨x, hud x.property⟩ =
        ⟨e.toHomeomorph.image u x,
          image_mono hud (e.toHomeomorph.image u x).property⟩ := by
  have htarget : c8 M (e '' d) (e '' q) :=
    hd.affine_image e.toContinuousAffineEquiv.toContinuousAffineMap e.injective.injOn
  have hPL : (e.toHomeomorph.image d).f8 := by
    have hcopy := hd
    obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKd, _⟩, _⟩, _⟩ := hcopy
    exact ⟨e, ⟨K, hK, hKd,
      K.wY e.toContinuousAffineEquiv.toContinuousAffineMap⟩,
      fun _ => rfl⟩
  refine ⟨htarget, hPL, fun _ => rfl, ?_, ?_⟩
  · intro u x
    change (x : E) ∈ u ↔ e (x : E) ∈ e '' u
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, heq⟩
      simpa only [e.injective heq] using hy
  · intro u hud x
    apply Subtype.ext
    rfl
end Set
end
section
open Set Geometry
namespace Geometry
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F]
theorem fF.mXO {f : ℝ → F} {l u : ℝ}
    (hf : fF f (Icc l u)) (hlu : l ≤ u) :
    ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Icc l u ∧ l ∈ T ∧ u ∈ T ∧
      ∀ x y : ℝ, l ≤ x → y ≤ u → x < y → Disjoint (Ioo x y) (T : Set ℝ) →
        ∃ A : ℝ →ᴬ[ℝ] F, EqOn f A (Icc x y) := by
  classical
  obtain ⟨K, hK, oD, q7⟩ := hf
  let T := hK.toFinset.biUnion id ∪ {l, u}
  have am4 {t : Finset ℝ} (ht : t ∈ K.faces) {v : ℝ} (hv : v ∈ t) : v ∈ T :=
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, hK.mem_toFinset.mpr ht, hv⟩)
  refine ⟨T, ?_, Finset.mem_union_right _ (Finset.mem_insert_self _ _),
    Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), ?_⟩
  · intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨t, ht, hv⟩ := Finset.mem_biUnion.mp hv
      exact oD ▸ K.subset_space (hK.mem_toFinset.mp ht) hv
    · rcases Finset.mem_insert.mp hv with rfl | hv
      · exact ⟨le_rfl, hlu⟩
      · rw [Finset.mem_singleton.mp hv]
        exact ⟨hlu, le_rfl⟩
  · intro x y hlx hyu hxy hdisj
    have hm : (x + y) / 2 ∈ K.space := by
      rw [oD]
      constructor <;> linarith
    obtain ⟨t, ht, hmt⟩ := SimplicialComplex.mem_space_iff.mp hm
    have htne := K.nonempty_of_mem_faces ht
    have hmin := Finset.min'_mem t htne
    have hmax := Finset.max'_mem t htne
    have hbounds : convexHull ℝ (t : Set ℝ) ⊆ Icc (t.min' htne) (t.max' htne) :=
      convexHull_min (fun z hz => ⟨Finset.min'_le t z hz, Finset.le_max' t z hz⟩)
        (convex_Icc _ _)
    have hmb := hbounds hmt
    have hleft : t.min' htne ≤ x := by
      by_contra h
      exact Set.disjoint_left.mp hdisj ⟨lt_of_not_ge h, by linarith [hmb.1]⟩ (am4 ht hmin)
    have hright : y ≤ t.max' htne := by
      by_contra h
      exact Set.disjoint_left.mp hdisj ⟨by linarith [hmb.2], lt_of_not_ge h⟩ (am4 ht hmax)
    have ahG := (convex_convexHull ℝ (t : Set ℝ)).segment_subset
      (subset_convexHull ℝ _ hmin) (subset_convexHull ℝ _ hmax)
    rw [segment_eq_Icc (Finset.min'_le t _ hmax)] at ahG
    obtain ⟨A, hA⟩ := q7 t ht
    exact ⟨A, hA.mono (fun z hz => ahG ⟨hleft.trans hz.1, hz.2.trans hright⟩)⟩
theorem fF.acZA [FiniteDimensional ℝ E]
    {f : E → F} {s : Set E} (hf : fF f s)
    (a : ℝ →ᴬ[ℝ] E) (ha : MapsTo a (Icc (0 : ℝ) 1) s) :
    ∃ T : Finset ℝ, (T : Set ℝ) ⊆ Icc (0 : ℝ) 1 ∧ 0 ∈ T ∧ 1 ∈ T ∧
      ∀ x y : ℝ, 0 ≤ x → y ≤ 1 → x < y → Disjoint (Ioo x y) (T : Set ℝ) →
        ∃ A : ℝ →ᴬ[ℝ] F, EqOn (f ∘ a) A (Icc x y) := by
  classical
  let H : Finset (ℝ →ᵃ[ℝ] ℝ) :=
    {-(AffineMap.id ℝ ℝ), AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1}
  have hrep : Icc (0 : ℝ) 1 = {t | ∀ B ∈ H, B t ≤ 0} := by
    ext t
    simp [H]
  obtain ⟨K, hK, oD⟩ := isCompact_Icc.b3f H hrep
  have haf : fF a (Icc (0 : ℝ) 1) :=
    ⟨K, hK, oD, K.wY a⟩
  exact (hf.comp haf ha).mXO zero_le_one
end Geometry
end
section
open Set Geometry
namespace Set
theorem aa2 {a b : ℝ} (hab : a < b) :
    c8 ℝ (Icc a b) {a, b} := by
  classical
  let H : Finset (ℝ →ᵃ[ℝ] ℝ) :=
    {AffineMap.const ℝ ℝ a - AffineMap.id ℝ ℝ,
      AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ b}
  have hrep : Icc a b = {x | ∀ A ∈ H, A x ≤ 0} := by
    ext x
    simp [H]
  obtain ⟨K, hK, hKs⟩ := isCompact_Icc.b3f H hrep
  rw [← frontier_Icc hab.le]
  exact dtb isCompact_Icc (convex_Icc a b)
    (by rw [interior_Icc]; exact nonempty_Ioo.mpr hab) K hK hKs
theorem bNe {E : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    {a b : ℝ} (hab : a < b) (f : ℝ →ᴬ[ℝ] E) (hf : InjOn f (Icc a b)) :
    c8 ℝ (f '' Icc a b) {f a, f b} := by
  simpa only [image_pair] using (aa2 hab).affine_image f hf
end Set
end
section
open Set Geometry
namespace bD2
def square : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
theorem njo :
    ∃ K : SimplicialComplex ℝ (ℝ × ℝ), K.faces.Finite ∧ K.space = square := by
  classical
  let X : (ℝ × ℝ) →ᵃ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).toAffineMap
  let Y : (ℝ × ℝ) →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).toAffineMap
  let C : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ (ℝ × ℝ) 1
  apply (isCompact_Icc.prod isCompact_Icc).b3f
    {-X, X - C, -Y, Y - C}
  ext q
  simp only [mem_prod, mem_Icc, mem_ofPred_eq, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  change (0 ≤ q.1 ∧ q.1 ≤ 1) ∧ (0 ≤ q.2 ∧ q.2 ≤ 1) ↔
    -q.1 ≤ 0 ∧ q.1 - 1 ≤ 0 ∧ -q.2 ≤ 0 ∧ q.2 - 1 ≤ 0
  simp only [neg_nonpos, sub_nonpos]
  tauto
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem rMu {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc 0 1) :
    0 < a * t + b * (1 - t) := by
  by_cases ht0 : t = 0
  · simpa [ht0] using hb
  · exact add_pos_of_pos_of_nonneg (mul_pos ha (lt_of_le_of_ne ht.1 (Ne.symm ht0)))
      (mul_nonneg hb.le (sub_nonneg.mpr ht.2))
theorem acVr {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (Q : (ℝ × ℝ) →ᴬ[ℝ] E) :
    (Q ∘ aZk a b) '' square =
      {x | ∃ t ∈ Icc (0 : ℝ) 1,
        x ∈ segment ℝ (Q (0, t)) (Q (a * t + b * (1 - t), t))} := by
  have acW (t : ℝ) (ht : t ∈ Icc 0 1) :
      segment ℝ (0, t) (a * t + b * (1 - t), t) =
        {q : ℝ × ℝ | 0 ≤ q.1 ∧ q.1 ≤ a * t + b * (1 - t) ∧ q.2 = t} := by
    ext q
    rw [bbn.ccR (rMu ha hb ht).ne]
    simp [uIcc_of_le (rMu ha hb ht).le, bbn.height, and_assoc]
  have him (t : ℝ) :
      Q '' segment ℝ (0, t) (a * t + b * (1 - t), t) =
        segment ℝ (Q (0, t)) (Q (a * t + b * (1 - t), t)) :=
    image_segment ℝ Q.toAffineMap _ _
  change (fun x => Q (aZk a b x)) '' square = _
  rw [← image_image Q (aZk a b), square, acQW ha hb]
  ext x
  constructor
  · rintro ⟨q, ⟨hqt, hqx, hqw⟩, rfl⟩
    refine ⟨q.2, hqt, ?_⟩
    rw [← him]
    exact ⟨q, (acW q.2 hqt).symm ▸ And.intro hqx (And.intro hqw rfl), rfl⟩
  · rintro ⟨t, ht, hx⟩
    rw [← him] at hx
    obtain ⟨q, hq, rfl⟩ := hx
    rw [acW t ht] at hq
    exact ⟨q, ⟨hq.2.2.symm ▸ ht, hq.1, hq.2.2.symm ▸ hq.2.1⟩, rfl⟩
theorem acVs {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (Q : (ℝ × ℝ) →ᴬ[ℝ] E) (hQ : Function.Injective Q) :
    ∃ e : square ≃ₜ (Q ∘ aZk a b) '' square, e.f8 ∧
      ∀ p : square, (e p : E) = Q (aZk a b p) := by
  obtain ⟨K, hK, oD⟩ := njo
  have hPL : fF (aZk a b) square :=
    oD ▸ nkH a b K hK
  exact (hPL.postcomp Q).akI
    (hQ.comp (nkE ha hb).injective).injOn
end bD2
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.acKc
    {S s s' d B : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β)
    (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (j8 : s ∩ s' ⊆ {x | A x = 0})
    (H : E ≃ₜ E) (aD3 : ∀ x ∈ s, A x ≤ A (H x))
    (hneg : ∀ x ∈ s, A x < 0 → H x = x)
    (hfix : ∀ x ∈ M.residual, H x = x)
    {lower upper : E → ℝ}
    (D : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)} ≃ₜ
      (H '' (M.collar ∩ s)))
    (hDA : ∀ p, A (D p) = (p : E × ℝ).2)
    (aZf : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)},
      (p : E × ℝ).2 = upper (p : E × ℝ).1 → (D p : E) ∈ M.residual ∩ s)
    (acR : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)},
      (p : E × ℝ).2 = lower (p : E × ℝ).1 → 0 < A (D p) → (D p : E) ∈ H '' d)
    (hsource : ∀ x ∈ S, A x ∈ Ioo (0 : ℝ) β →
      x ∈ closure (S ∩ {y | A y < A x}) ∧
        x ∈ closure (S ∩ {y | A x < A y}))
    (hcap : ∀ x ∈ H '' d, A x ∈ Ioo (0 : ℝ) β →
      x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
        x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y})) :
    ∀ x ∈ H '' (s ∪ d), A x ∈ Ioo (0 : ℝ) β →
      x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
        x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y}) := by
  have hsS : s ⊆ S := subset_union_left.trans hunion.subset
  have htarget : H '' (M.collar ∩ s) ⊆ H '' (s ∪ d) :=
    image_mono (inter_subset_right.trans subset_union_left)
  have ad6 (x : E) (hx : x ∈ H '' (M.collar ∩ s))
      (hxA : A x ∈ Ioo (0 : ℝ) β) :
      x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
        x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y}) := by
    let p := D.symm ⟨x, hx⟩
    have hp : (D p : E) = x := congrArg Subtype.val (D.apply_symm_apply _)
    have aiS := D.rJz A hDA p
    by_cases hlo : lower (p : E × ℝ).1 < (p : E × ℝ).2
    · have jG := closure_mono (inter_subset_inter_left _ htarget) (aiS.1 hlo)
      rw [hp] at jG
      refine ⟨jG, ?_⟩
      by_cases hhi : (p : E × ℝ).2 < upper (p : E × ℝ).1
      · have j4 := closure_mono (inter_subset_inter_left _ htarget) (aiS.2 hhi)
        rwa [hp] at j4
      · have htop : (p : E × ℝ).2 = upper (p : E × ℝ).1 :=
          le_antisymm p.property.2.2 (le_of_not_gt hhi)
        have hxR : x ∈ M.residual ∩ s := hp ▸ aZf p htop
        exact H.acR1 A hs' hunion j8 aD3
          hxR.2 hxA.1 (hfix x hxR.1) (hsource x (hsS hxR.2) hxA).2
    · have hbot : (p : E × ℝ).2 = lower (p : E × ℝ).1 :=
        le_antisymm (le_of_not_gt hlo) p.property.2.1
      have hxD : x ∈ H '' d := hp ▸ acR p hbot (hp.symm ▸ hxA.1)
      exact hcap x hxD hxA
  intro x hx hxA
  have bci := (gZZ hsS M.cover H aD3 hneg hfix
    ⟨hxA.1, hxA.2.le⟩).subset ⟨hx, rfl⟩
  rcases bci.1 with hxT | hxR
  · obtain ⟨y, hyd | hyT, hyx⟩ := hxT
    · exact hcap x ⟨y, hyd, hyx⟩ hxA
    · exact ad6 x ⟨y, hyT, hyx⟩ hxA
  · by_cases hxT : x ∈ H '' (M.collar ∩ s)
    · exact ad6 x hxT hxA
    · have hxnot : x ∉ M.collar :=
        fun hxC => hxT ⟨x, ⟨hxC, hxR.2⟩, hfix x hxR.1⟩
      obtain ⟨hlo, hhi⟩ := hsource x (hsS hxR.2) hxA
      exact M.acKP hs' hunion j8 H hfix
        hxR hxnot hxA hlo hhi
end Geometry
end
section
open Set
namespace Polygon
variable {E : Type*} [Qa E] [Qc ℝ E] {n : ℕ}
  [FiniteDimensional ℝ E]
theorem rIR (P : Polygon E (n + 3))
    (hPe : P.vH) (hPi : Function.Injective P)
    {B T s₀ s₁ : Set E} {upper A : E → ℝ}
    (C : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)} ≃ₜ T)
    (ju : ∀ p, A (C p) = (p : E × ℝ).2)
    (acR : ∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).2 = 0 → (C p : E) = (p : E × ℝ).1)
    (hbB : P.boundary ℝ ⊆ B) (hu : Geometry.fF upper B)
    (q : E) (ajO : upper q = 0)
    (hpos : ∀ x ∈ P.boundary ℝ, x ≠ q → 0 < upper x)
    (hs₀ : c8 (ℝ × ℝ) s₀ (P.boundary ℝ))
    (hs₁ : c8 (ℝ × ℝ) s₁ (P.boundary ℝ))
    (hcover : T ⊆ s₀ ∪ s₁) (hinter : s₀ ∩ s₁ = P.boundary ℝ)
    (aDA : P.boundary ℝ ⊆ {x | A x = 0}) :
    (∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).1 ∈ P.boundary ℝ →
        (C p : E) ∈ s₀ ∧ ((C p : E) ∈ s₁ ↔ (p : E × ℝ).2 = 0)) ∨
    (∀ p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)},
      (p : E × ℝ).1 ∈ P.boundary ℝ →
        (C p : E) ∈ s₁ ∧ ((C p : E) ∈ s₀ ↔ (p : E × ℝ).2 = 0)) := by
  obtain ⟨e⟩ := P.blL hPe hPi
  have hpre := (dZ1 (P.boundary ℝ) e q).isPreconnected
  have hsB : P.boundary ℝ \ {q} ⊆ B := sdiff_subset.trans hbB
  have mo : ∀ x ∈ P.boundary ℝ \ {q}, 0 < upper x :=
    fun x hx => hpos x hx.1 hx.2
  have kH := C.acTs ju hpre hsB
    (hu.continuousOn.mono hsB) mo hs₀.isCompact.isClosed hs₁.isCompact.isClosed
    hcover (hinter.subset.trans aDA)
  have bQN (p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)})
      (hp : (p : E × ℝ).1 ∈ P.boundary ℝ) (hz : 0 < (p : E × ℝ).2) :
      (p : E × ℝ).1 ∈ P.boundary ℝ \ {q} := by
    refine ⟨hp, ?_⟩
    intro heq
    have hle := p.property.2.2
    rw [show (p : E × ℝ).1 = q from heq, ajO] at hle
    exact (not_le_of_gt hz) hle
  have kvc (p : {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc 0 (upper p.1)})
      (hp : (p : E × ℝ).1 ∈ P.boundary ℝ) (hz : (p : E × ℝ).2 = 0) :
      (C p : E) ∈ s₀ ∩ s₁ := by
    rw [acR p hz]
    exact hinter.symm.subset hp
  rcases kH with h | h
  · left
    intro p hp
    by_cases hz : (p : E × ℝ).2 = 0
    · exact ⟨(kvc p hp hz).1, iff_of_true (kvc p hp hz).2 hz⟩
    · have hpz := lt_of_le_of_ne p.property.2.1 (Ne.symm hz)
      have hm := h p (bQN p hp hpz) hpz
      exact ⟨hm.1, iff_of_false hm.2 hz⟩
  · right
    intro p hp
    by_cases hz : (p : E × ℝ).2 = 0
    · exact ⟨(kvc p hp hz).2, iff_of_true (kvc p hp hz).1 hz⟩
    · have hpz := lt_of_le_of_ne p.property.2.1 (Ne.symm hz)
      have hm := h p (bQN p hp hpz) hpz
      exact ⟨hm.1, iff_of_false hm.2 hz⟩
end Polygon
end
section
open Set Geometry
namespace Geometry
theorem e5.mPp
    {D E M ι : Type*} [Qa D] [Qc ℝ D]
    [FiniteDimensional ℝ D] [Qa E] [Qc ℝ E]
    [FiniteDimensional ℝ E] [Qd M]
    {e : ι → Qb M E}
    (hcover : ∀ x, ∃ i, x ∈ (e i).source)
    (lV : ∀ i j, (e i).symm.trans (e j) ∈ jz E)
    (S : SimplicialComplex ℝ D) (hS : S.faces.Finite)
    {f : D → M} (hf : e5 e f S.space)
    (v0 : S.space) {O : Set M} (hO : IsOpen O) (hfO : MapsTo f S.space O) :
    ∃ (d : ι × O → Qb O E) (g : D → O),
      (∀ x, ∃ k, x ∈ (d k).source) ∧
      (∀ k l, (d k).symm.trans (d l) ∈ jz E) ∧
      (∀ k, (d k).target ⊆ (e k.1).target) ∧
      (∀ k, (d k : O → E) = (e k.1) ∘ Subtype.val) ∧
      (∀ k, EqOn (Subtype.val ∘ (d k).symm) (e k.1).symm (d k).target) ∧
      e5 d g S.space ∧
      EqOn (Subtype.val ∘ g) f S.space ∧
      g '' S.space = {x : O | (x : M) ∈ f '' S.space} := by
  classical
  obtain ⟨d, ch3, cy7, _, bQl, aSG, bzI, c5a⟩ :=
    hO.isOpenEmbedding_subtypeVal.isLocalHomeomorph.iQZ
      e hcover lV
  let g : D → O := fun x => if hx : x ∈ S.space then ⟨f x, hfO hx⟩
    else ⟨f v0, hfO v0.property⟩
  have hgf : EqOn (Subtype.val ∘ g) f S.space := by
    intro x hx
    simp only [Function.comp_apply, g, dif_pos hx]
  have hgc : Qi g S.space := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc : Qr (fun x : S.space => (g x : M)) :=
      hf.continuousOn.domRestrict.congr (fun x => (hgf x.property).symm)
    exact hc.subtype_mk (fun x => (g x).property)
  have hg : e5 d g S.space := hf.lift d
    (fun i x => (cy7 i x).mpr) (fun k x _ => congrFun (aSG k) x) S hS hgc hgf
  refine ⟨d, g, ch3, c5a, bQl, aSG, bzI, hg, hgf, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, (hgf hy).symm⟩
  · rintro ⟨y, hy, hyx⟩
    exact ⟨y, hy, Subtype.ext ((hgf hy).trans hyx)⟩
end Geometry
end
section
open Set Geometry
namespace Geometry
variable {E F X Y ι κ : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
  [Qd X] [Qd Y]
def aNo (E : Type*) [Qd E] : Unit → Qb E E :=
  fun _ => OpenPartialHomeomorph.refl E
def aAJ (Q : ι → Qb E X) (R : κ → Qb F Y) :
    ι × κ → Qb (E × F) (X × Y) :=
  fun i => (Q i.1).prod (R i.2)
omit [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qc ℝ F] [FiniteDimensional ℝ F] in
theorem cjE (Q : ι → Qb E X)
    (R : κ → Qb F Y)
    (hQ : ∀ x, ∃ i, x ∈ (Q i).target) (hR : ∀ y, ∃ j, y ∈ (R j).target)
    (z : X × Y) : ∃ i, z ∈ (aAJ Q R i).target := by
  obtain ⟨i, hi⟩ := hQ z.1
  obtain ⟨j, hj⟩ := hR z.2
  exact ⟨(i, j), hi, hj⟩
theorem dKz (E : Type*) [Qd E] (x : E) :
    ∃ i, x ∈ (aNo E i).target := ⟨(), mem_univ _⟩
omit [FiniteDimensional ℝ E] in
theorem gfk (Q : ι → Qb E X)
    (hQ : ∀ i j, k7 ((Q i).trans (Q j).symm)
      ((Q i).trans (Q j).symm).source) :
    aCq Q Q id univ := by
  refine ⟨isOpen_univ, continuous_id.continuousOn, ?_⟩
  intro i j
  have hdom : cFs (Q i) (Q j) id univ = ((Q i).trans (Q j).symm).source := by
    ext x
    simp only [cFs, mem_inter_iff, mem_preimage, mem_univ, and_true,
      Function.comp_apply, id_eq, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source]
  rw [hdom]
  exact hQ i j
omit [FiniteDimensional ℝ F] in
theorem i4h (a : E →ᴬ[ℝ] F) {U : Set E} (hU : IsOpen U) :
    aCq (aNo E) (aNo F) a U := by
  refine ⟨hU, a.continuous.continuousOn, ?_⟩
  intro i j
  have hdom : cFs (aNo E i) (aNo F j) a U = U := by
    ext x
    change ((x ∈ univ ∧ x ∈ U) ∧ a x ∈ univ) ↔ x ∈ U
    simp
  rw [hdom]
  exact adV a hU
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem rIK (Q : ι → Qb E X)
    (f : X → F) (U : Set X) (hU : IsOpen U) (hf : Qi f U)
    (hPL : ∀ i, k7 (f ∘ Q i) ((Q i).source ∩ Q i ⁻¹' U)) :
    aCq Q (aNo F) f U := by
  refine ⟨hU, hf, ?_⟩
  intro i j
  have hdom : cFs (Q i) (aNo F j) f U = (Q i).source ∩ Q i ⁻¹' U := by
    ext x
    change ((x ∈ (Q i).source ∧ Q i x ∈ U) ∧ f (Q i x) ∈ univ) ↔ _
    simp
  rw [hdom]
  exact hPL i
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem aCq.acO6
    {Q : ι → Qb E X} {f : X → F} {U : Set X}
    (hf : aCq Q (aNo F) f U) (i : ι) :
    k7 (f ∘ Q i) ((Q i).source ∩ Q i ⁻¹' U) := by
  have h := hf.coordinates i ()
  have hdom : cFs (Q i) (aNo F ()) f U = (Q i).source ∩ Q i ⁻¹' U := by
    ext x
    change ((x ∈ (Q i).source ∧ Q i x ∈ U) ∧ f (Q i x) ∈ univ) ↔ _
    simp
  rw [hdom] at h
  exact h
end Geometry
namespace AddCircle
variable (p : ℝ) [Fact (0 < p)]
noncomputable def bBB : ℝ → Qb ℝ (AddCircle p) :=
  fun a => openPartialHomeomorphCoe p a
theorem fzd (z : AddCircle p) :
    ∃ a, z ∈ (bBB p a).target := by
  obtain ⟨b, hb⟩ := m6a p z
  exact ⟨if b then 0 else p / 2, hb⟩
theorem gfk :
    aCq (bBB p) (bBB p) id univ :=
  Geometry.gfk (bBB p) (kvO p)
end AddCircle
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qt E]
theorem khO
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    {p : E} (hp : p ∈ K.vertices) {n : ℕ} (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    (ccS : P.boundary ℝ = (K.link p).space) :
    c8 (ℝ × ℝ) (K.jZ p).space (K.link p).space := by
  classical
  let a : E ≃ᴬ[ℝ] E := ContinuousAffineEquiv.constVAdd ℝ E (-p)
  have hap : a p = 0 := by change -p + p = 0; exact neg_add_cancel p
  let hf := K.wY a.toContinuousAffineMap
  let J := hf.afc a.injective.injOn
  have hJ : J.faces.Finite := hf.apx a.injective.injOn hK
  have bpr : (J.jZ 0).space = a '' (K.jZ p).space := by
    have h := hf.df7 a.injective.injOn hp
    change (J.jZ (a p)).space = a '' (K.jZ p).space at h
    simpa only [hap] using h
  have a2e : (J.link 0).space = a '' (K.link p).space := by
    have h := hf.blI a.injective.injOn hp
    change (J.link (a p)).space = a '' (K.link p).space at h
    simpa only [hap] using h
  have hzJ : (0 : E) ∈ J.vertices := by
    rw [hf.aTS a.injective.injOn]
    exact ⟨p, hp, hap⟩
  have hne : (K.link p).space.Nonempty :=
    ⟨P 0, ccS ▸ P.aWK 0⟩
  have hneJ : (J.link 0).space.Nonempty := a2e.symm ▸ hne.image a
  let T := Polygon.dh6 0
  have hT : AffineIndependent ℝ T := Polygon.gdE 0
  let basis : AffineBasis (Fin 3) ℝ (ℝ × ℝ) := ⟨T, hT,
    hT.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_prod])⟩
  let C := convexHull ℝ (range T)
  have hC : Qj C := (finite_range T).isCompact_convexHull ℝ
  have hcv : Convex ℝ C := convex_convexHull ℝ _
  obtain ⟨q, hq⟩ : (interior C).Nonempty := ⟨_, basis.centroid_mem_interior_convexHull⟩
  let b : (ℝ × ℝ) ≃ᴬ[ℝ] (ℝ × ℝ) := ContinuousAffineEquiv.constVAdd ℝ (ℝ × ℝ) (-q)
  have hbq : b q = 0 := by change -q + q = 0; exact neg_add_cancel q
  have hbC : Qj (b '' C) := hC.image b.continuous
  have e4A : Convex ℝ (b '' C) := hcv.affine_image b.toAffineEquiv.toAffineMap
  have hb0 : (0 : ℝ × ℝ) ∈ interior (b '' C) := by
    change (0 : ℝ × ℝ) ∈ interior (b.toHomeomorph '' C)
    rw [← b.toHomeomorph.image_interior]
    exact ⟨q, hq, hbq⟩
  have cW : b '' frontier C = frontier (b '' C) := b.toHomeomorph.image_frontier C
  obtain ⟨e, he, _⟩ := P.gVK hP hinj T hT
  let e' := (Homeomorph.setCongr ccS.symm).trans
    (e.trans (Homeomorph.setCongr (rfl : frontier C = frontier C)))
  have he' : e'.f8 := he.setCongr ccS rfl
  let d := (a.toHomeomorph.image (K.link p).space).symm.trans
    (e'.trans (b.toHomeomorph.image (frontier C)))
  let d' := (Homeomorph.setCongr a2e).trans (d.trans (Homeomorph.setCongr cW))
  have hd' : d'.f8 := (he'.f7n a b).setCongr a2e.symm cW
  have hball := hd'.rI1 J hJ hzJ hneJ hbC e4A hb0
  have wL (S : Set E) : a.symm '' (a '' S) = S := by simp
  have himage := hball.affine_image a.symm.toContinuousAffineMap a.symm.injective.injOn
  change c8 (ℝ × ℝ)
    (a.symm '' (J.jZ 0).space) (a.symm '' (J.link 0).space) at himage
  simpa only [bpr, a2e, wL] using himage
end Geometry.SimplicialComplex
end
section
open Set
namespace Polygon
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}
theorem iPf (P : Polygon E (n + 3))
    (hP : P.vH) (hinj : Function.Injective P)
    {C : Set E} (hcv : Convex ℝ C) (hC0 : (0 : E) ∈ interior C)
    (hPC : P.boundary ℝ ⊆ frontier C) :
    c8 (ℝ × ℝ) (convexJoin ℝ {0} (P.boundary ℝ)) (P.boundary ℝ) := by
  let T := dh6 0
  have hT : AffineIndependent ℝ T := gdE 0
  let b : AffineBasis (Fin 3) ℝ (ℝ × ℝ) := ⟨T, hT,
    hT.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [Module.finrank_prod])⟩
  obtain ⟨e, he, _⟩ := P.gVK hP hinj T hT
  exact he.iPf hcv hC0 hPC
    ⟨P 0, P.aWK 0⟩ ((finite_range T).isCompact_convexHull ℝ)
    (convex_convexHull ℝ _) ⟨_, b.centroid_mem_interior_convexHull⟩
end Polygon
end
section
open Set
namespace Geometry.aml
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem rGd
    {S : Set E} {A : E →ᵃ[ℝ] ℝ} {q x : E} {β γ : ℝ}
    (M : aml S A q β) (bby : aml S (-A) q γ)
    (hx : x ∈ S ∩ {y | A y = 0})
    (hacc : x ∈ closure ((S ∩ {y | A y = 0}) \ {x})) :
    x ∈ closure (S ∩ {y | A y < 0}) ∧
      x ∈ closure (S ∩ {y | 0 < A y}) := by
  by_cases hxq : x = q
  · subst x
    exact (M.acJm bby hacc hx).symm
  · have hxneg : x ∈ S ∩ {y | (-A) y = 0} := by
      simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_eq_zero] using hx
    refine ⟨?_, M.i3G hx hxq⟩
    simpa only [AffineMap.coe_neg, Pi.neg_apply, neg_pos] using
      bby.i3G hxneg hxq
end Geometry.aml
namespace Homeomorph
variable {E : Type*} [Qd E]
theorem rGe
    {s d b : Set E} (H : E ≃ₜ E) (A : E → ℝ)
    (hs : IsClosed s) (hinter : d ∩ s ⊆ b)
    {p : E} (hp : p ∈ d \ b) {c : ℝ}
    (af9 : (H '' d) ∩ {x | A x = c} = {H p}) :
    H p ∉ closure (((H '' (s ∪ d)) ∩ {x | A x = A (H p)}) \ {H p}) := by
  have hps : p ∉ s := fun h => hp.2 (hinter ⟨hp.1, h⟩)
  have hnot : H p ∉ H '' s := by
    rintro ⟨y, hy, hyp⟩
    exact hps ((H.injective hyp) ▸ hy)
  have hc : A (H p) = c := (af9.symm.subset (mem_singleton _)).2
  rw [hc]
  intro hacc
  apply hnot
  apply closure_minimal (t := H '' s) _ (H.isClosedMap _ hs) hacc
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hx.1.1
  rcases hy with hys | hyd
  · exact ⟨y, hys, hyx⟩
  · exact (hx.2 (af9.subset ⟨⟨y, hyd, hyx⟩, hx.1.2⟩)).elim
variable [T2Space E]
theorem acJn
    {S s s' d : Set E} (H : E ≃ₜ E) (A : E → ℝ)
    (hs' : IsClosed s') (hunion : s ∪ s' = S) (j8 : s ∩ s' ⊆ d)
    (aD3 : ∀ y, A y ≤ A (H y))
    (hfix : ∀ y ∈ s, A y < 0 → H y = y)
    {x : E} (hx : x ∈ s \ d)
    (hlo : x ∈ closure (S ∩ {y | A y < 0}))
    (hhi : x ∈ closure (S ∩ {y | 0 < A y})) :
    x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < 0}) ∧
      x ∈ closure ((H '' (s ∪ d)) ∩ {y | 0 < A y}) := by
  have hxnot : x ∉ s' := fun h => hx.2 (j8 ⟨hx.1, h⟩)
  have hlocal {V : Set E} (h : x ∈ closure (S ∩ V)) :
      x ∈ closure (s ∩ V) := by
    apply closure_mono _ (hs'.isOpen_compl.inter_closure ⟨hxnot, h⟩)
    exact fun y hy => ⟨(hunion.symm.subset hy.2.1).resolve_right hy.1, hy.2.2⟩
  have hlo' := hlocal hlo
  have nT : H x = x := by
    apply closure_minimal (t := {y | H y = y}) _
      (isClosed_eq H.continuous continuous_id) hlo'
    exact fun y hy => hfix y hy.1 hy.2
  refine ⟨?_, ?_⟩
  · apply closure_mono _ hlo'
    exact fun y hy => ⟨⟨y, Or.inl hy.1, hfix y hy.1 hy.2⟩, hy.2⟩
  · have himage := mem_closure_image H.continuous.continuousAt (hlocal hhi)
    rw [nT] at himage
    apply closure_mono _ himage
    rintro y ⟨z, hz, rfl⟩
    exact ⟨⟨z, Or.inl hz.1, rfl⟩, hz.2.trans_le (aD3 z)⟩
theorem rGf
    {S s s' d : Set E} (H : E ≃ₜ E) (A : E → ℝ)
    (hs' : IsClosed s') (hunion : s ∪ s' = S) (j8 : s ∩ s' ⊆ d)
    (aD3 : ∀ y, A y ≤ A (H y))
    (hfix : ∀ y ∈ s, A y < 0 → H y = y)
    (hzero : (H '' (s ∪ d)) ∩ {y | A y = 0} ⊆ (s ∩ {y | A y = 0}) \ d)
    (hsource : ∀ x ∈ S, x ∈ closure ((S ∩ {y | A y = A x}) \ {x}) →
      x ∈ closure (S ∩ {y | A y < A x}) ∧
        x ∈ closure (S ∩ {y | A x < A y})) :
    ∀ x ∈ H '' (s ∪ d), A x = 0 →
      x ∈ closure (((H '' (s ∪ d)) ∩ {y | A y = 0}) \ {x}) →
      x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < 0}) ∧
        x ∈ closure ((H '' (s ∪ d)) ∩ {y | 0 < A y}) := by
  intro x hx amE hacc
  have ajL := hzero ⟨hx, amE⟩
  have hsS : s ⊆ S := subset_union_left.trans hunion.subset
  have acJo : x ∈ closure ((S ∩ {y | A y = A x}) \ {x}) := by
    rw [amE]
    apply closure_mono _ hacc
    intro y hy
    have aZ5 := hzero hy.1
    exact ⟨⟨hsS aZ5.1.1, aZ5.1.2⟩, hy.2⟩
  obtain ⟨hlo, hhi⟩ := hsource x (hsS ajL.1.1) acJo
  rw [amE] at hlo hhi
  exact H.acJn A hs' hunion j8
    aD3 hfix ⟨ajL.1.1, ajL.2⟩ hlo hhi
end Homeomorph
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.acJw
    {S s s' d rim TX TY : Set E} {A : E →ᵃ[ℝ] ℝ} {q p : E} {β t : ℝ}
    (M : aml S A q β)
    (hs' : IsClosed s') (hunion : s ∪ s' = S)
    (j8 : s ∩ s' ⊆ {x | A x = 0})
    (hsplit : M.collar ∩ s = TX ∪ TY) (hdisj : Disjoint TX TY)
    (lW : IsClosed rim)
    (hY : ∀ w : {w : E × ℝ | w.1 ∈ S ∩ {x | A x = 0} ∧
        w.2 ∈ Icc 0 (M.upper w.1)},
      (M.chart w : E) ∈ TY ↔ (w : E × ℝ).1 ∈ rim)
    (H : E ≃ₜ E) (aD3 : ∀ x ∈ s, A x ≤ A (H x))
    (hneg : ∀ x ∈ s, A x < 0 → H x = x)
    (hfix : ∀ x ∈ M.residual, H x = x)
    (ht : t < β) (aZf : ∀ x ∈ rim, t < M.upper x)
    (c31 : ∀ x ∈ TY, t ≤ A (H x))
    (gZ2 : ∀ x ∈ TY, A (H x) = t → x ∈ d)
    (F : (TX ∪ (M.residual ∩ s) : Set E) ≃ₜ
      ((H '' TX) ∪ (M.residual ∩ s) : Set E))
    (hFA : ∀ x, A (F x) = A x)
    (hsource : ∀ x ∈ S, A x ∈ Ioc (0 : ℝ) t →
      x ∈ closure (S ∩ {y | A y < A x}) ∧
        x ∈ closure (S ∩ {y | A x < A y}))
    (hcap : ∀ x ∈ H '' d, x ≠ H p →
      x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
        x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y})) :
    ∀ x ∈ H '' (s ∪ d), A x ∈ Ioc (0 : ℝ) t → x ≠ H p →
      x ∈ closure ((H '' (s ∪ d)) ∩ {y | A y < A x}) ∧
        x ∈ closure ((H '' (s ∪ d)) ∩ {y | A x < A y}) := by
  have hcover := M.acLC
    (subset_union_left.trans hunion.subset) hsplit H aD3 hneg hfix ht.le c31 gZ2
  intro x hx hxA aF3
  rcases (hcover.subset ⟨hx, hxA⟩).1 with hxD | hxR
  · exact hcap x hxD aF3
  · exact M.acJF hs' hunion j8
      hsplit hdisj lW hY H hfix ht aZf F hFA hsource x hxR hxA
end Geometry
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem aml.rGo
    {S s b k d : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (_M : aml S A q β) (hs : s ⊆ S)
    (hB : S ∩ {x | A x = 0} = b ∪ k)
    (_hcap : d ∩ S = b) (hbd : b ⊆ d)
    (hdK : d ∩ k ⊆ {q}) (hq : q ∈ d) :
    (((s ∪ d) ∩ {x | A x = 0}) \ d) ∪ (d ∩ {q}) = (k ∩ s) ∪ {q} := by
  have hkB : k ⊆ S ∩ {x | A x = 0} := subset_union_right.trans hB.symm.subset
  ext x
  constructor
  · rintro (⟨⟨hx | hx, hz⟩, hnd⟩ | hx)
    · have hk : x ∈ k := (hB.subset ⟨hs hx, hz⟩).resolve_left (fun hb => hnd (hbd hb))
      exact Or.inl ⟨hk, hx⟩
    · exact (hnd hx).elim
    · exact Or.inr hx.2
  · rintro (hx | hx)
    · by_cases hxd : x ∈ d
      · have hxq : x = q := hdK ⟨hxd, hx.1⟩
        exact Or.inr ⟨hxd, hxq⟩
      · exact Or.inl ⟨⟨Or.inl hx.2, (hkB hx.1).2⟩, hxd⟩
    · have hxq : x = q := hx
      exact Or.inr ⟨hxq.symm ▸ hq, hx⟩
end Geometry
end
section
open Set
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem aml.acKV
    {S s d TX TY X : Set E} {A : E →ᵃ[ℝ] ℝ} {q : E} {β : ℝ}
    (M : aml S A q β) (hs : s ⊆ S)
    (hsplit : M.collar ∩ s = TX ∪ TY) (hd : d ⊆ {x | A x = 0})
    (kS : TX ∩ ((M.residual ∩ s) ∪ (TY ∪ d)) = TX ∩ M.residual)
    (i3W : TY ∩ {x | A x = 0} ⊆ d)
    (H : E ≃ₜ E) (aD3 : ∀ x, A x ≤ A (H x))
    (hneg : ∀ x ∈ s, A x < 0 → H x = x)
    (tW : ∀ x, β ≤ A x → H x = x)
    (hR : ∀ x ∈ M.residual, H x = x)
    (gZ9 : (H '' d) ∩ {x | A x = 0} ⊆ {q})
    (ahv : ∀ (L : SimplicialComplex ℝ E), L.faces.Finite →
      fF (H : E → E) L.space)
    (hzero : (H '' (s ∪ d)) ∩ {x | A x = 0} = X)
    (hX : X ⊆ S ∩ {x | A x = 0}) (hqX : q ∈ X)
    (Ks Kd KY KX : SimplicialComplex ℝ E)
    (hKs : Ks.faces.Finite) (blV : Ks.space = s)
    (hKd : Kd.faces.Finite) (dvK : Kd.space = d)
    (hKY : KY.faces.Finite) (njl : KY.space = TY)
    (hKX : KX.faces.Finite) (c6g : KX.space = X)
    (D : {p : E × ℝ | p.1 ∈ X ∧ p.2 ∈ Icc 0 (M.upper p.1)} ≃ₜ (H '' TX))
    (hD : D.f8) (axY : ∀ p, A (D p) = (p : E × ℝ).2)
    (rHc : ∀ p : {p : E × ℝ | p.1 ∈ X ∧ p.2 ∈ Icc 0 (M.upper p.1)},
      (p : E × ℝ).2 = 0 → (D p : E) = (p : E × ℝ).1)
    (c0j : ∀ p, (D p : E) ∈ H '' M.residual ↔
      (p : E × ℝ).2 = M.upper (p : E × ℝ).1) :
    Nonempty (aml (H '' (s ∪ d)) A q β) := by
  have hTY : TY ⊆ M.collar :=
    (subset_union_right.trans hsplit.symm.subset).trans inter_subset_left
  obtain ⟨J₀, hJ₀, dgJ⟩ := M.b3I.a2f Ks
    M.cpW hKs
  rw [M.cpX, blV] at dgJ
  obtain ⟨W, hW, hWs⟩ := KY.a8k Kd hKY hKd
  rw [njl, dvK] at hWs
  have hHW : fF (H : E → E) (TY ∪ d) := hWs ▸ ahv W hW
  obtain ⟨e, he, _⟩ := hHW.akI H.injective.injOn
  have hcopy := he.symm
  obtain ⟨_, ⟨J₁, hJ₁, iQl, _⟩, _⟩ := hcopy
  obtain ⟨J, hJ, hJs⟩ := J₀.a8k J₁ hJ₀ hJ₁
  rw [dgJ, iQl] at hJs
  let bGl := (M.residual ∩ s) ∪ (H '' (TY ∪ d))
  have acLo : H '' (M.residual ∩ s) = M.residual ∩ s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hR y hy.1).symm ▸ hy
    · exact fun hx => ⟨x, hx, hR x hx.1⟩
  have eAu : H '' ((M.residual ∩ s) ∪ (TY ∪ d)) = bGl := by
    rw [image_union, acLo]
  have gSA : (H '' TX) ∩ bGl = (H '' TX) ∩ (H '' M.residual) := by
    rw [← eAu, ← image_inter H.injective, kS, image_inter H.injective]
  have njr : fF M.upper X :=
    c6g ▸ M.cE1.restrict KX hKX (c6g.subset.trans hX)
  have hdomain : {p : E × ℝ | p.1 ∈ X ∧ p.2 ∈ Icc 0 (M.upper p.1)} =
      {p : E × ℝ | p.1 ∈ (H '' (s ∪ d)) ∩ {x | A x = 0} ∧
        p.2 ∈ Icc 0 (M.upper p.1)} := by rw [hzero]
  let C := (Homeomorph.setCongr hdomain.symm).trans
    (D.trans (Homeomorph.setCongr rfl))
  refine ⟨{
    anr := M.anr
    cWE := (hzero.symm.subset hqX).1
    cpV := M.cpV
    upper := M.upper
    collar := H '' TX
    residual := bGl
    b3I := J
    chart := C
    bG9 := hD.setCongr hdomain rfl
    cpW := hJ
    cpX := hJs
    cover := M.acLp hs hsplit hd H aD3 hneg tW hR
    cWF := M.acLq hTY i3W H aD3 gZ9
    avx_contact := ?_
    cE1 := hzero.symm ▸ njr
    bzr := fun x hx => M.bzr x (hX (hzero.subset hx))
    cpY := M.cpY
    bVb := fun x hx => M.bVb x (hX (hzero.subset hx))
    height := fun p => axY ⟨p, hdomain.symm ▸ p.property⟩
    bottom := fun p => rHc ⟨p, hdomain.symm ▸ p.property⟩
    du4 := ?_ }⟩
  · intro p
    have af3 : (C p : E) ∈ bGl ↔ (C p : E) ∈ H '' M.residual :=
      ⟨fun hp => (gSA.subset ⟨(C p).property, hp⟩).2,
        fun hp => (gSA.symm.subset ⟨(C p).property, hp⟩).2⟩
    exact af3.trans (c0j ⟨p, hdomain.symm ▸ p.property⟩)
  · intro x hx
    let p : {p : E × ℝ | p.1 ∈ X ∧ p.2 ∈ Icc 0 (M.upper p.1)} :=
      ⟨(x, 0), hzero.subset hx, le_rfl, (M.bzr x (hX (hzero.subset hx))).1⟩
    have hp : (D p : E) = x := rHc p rfl
    have hmem : (D p : E) ∈ H '' TX := (D p).property
    rw [hp] at hmem
    exact hmem
end Geometry
end
section
open Set Geometry
namespace Homeomorph
theorem cwF {E F ι : Type*}
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qc ℝ F] [Finite ι]
    (S : ι → Set E) (T : ι → Set F) (e : ∀ i, S i ≃ₜ T i)
    (he : ∀ i, (e i).f8)
    (adq : ∀ i j (x : S i), (x : E) ∈ S j ↔ (e i x : F) ∈ T j)
    (hagree : ∀ i j (x : E) (hi : x ∈ S i) (hj : x ∈ S j),
      (e i ⟨x, hi⟩ : F) = e j ⟨x, hj⟩) :
    ∃ H : (⋃ i, S i) ≃ₜ (⋃ i, T i), H.f8 ∧
      ∀ i (x : S i), (H ⟨x, mem_iUnion.mpr ⟨i, x.property⟩⟩ : F) = e i x := by
  classical
  let f : E → F := fun x => if hx : x ∈ ⋃ i, S i then
    e (mem_iUnion.mp hx).choose ⟨x, (mem_iUnion.mp hx).choose_spec⟩ else 0
  have aeh (i : ι) (x : S i) : f x = (e i x : F) := by
    have hx : (x : E) ∈ ⋃ i, S i := mem_iUnion.mpr ⟨i, x.property⟩
    dsimp only [f]
    rw [dif_pos hx]
    exact hagree _ i x _ x.property
  have asx (i : ι) : fF f (S i) := by
    obtain ⟨g, hg, hge⟩ := he i
    exact hg.congr fun x hx => (hge ⟨x, hx⟩).symm.trans (aeh i ⟨x, hx⟩).symm
  have hinj : InjOn f (⋃ i, S i) := by
    intro x hx y hy hxy
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hyj⟩ := mem_iUnion.mp hy
    have hxy' : (e i ⟨x, hxi⟩ : F) = e j ⟨y, hyj⟩ := by
      rw [← aeh, ← aeh]
      exact hxy
    have hxj : x ∈ S j := (adq i j ⟨x, hxi⟩).mpr (hxy'.symm ▸ (e j ⟨y, hyj⟩).property)
    have heq : e j ⟨x, hxj⟩ = e j ⟨y, hyj⟩ :=
      Subtype.ext ((hagree i j x hxi hxj).symm.trans hxy')
    exact congrArg Subtype.val ((e j).injective heq)
  have himage : f '' (⋃ i, S i) = ⋃ i, T i := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      rw [aeh i ⟨x, hxi⟩]
      exact mem_iUnion.mpr ⟨i, (e i ⟨x, hxi⟩).property⟩
    · intro hy
      obtain ⟨i, hyi⟩ := mem_iUnion.mp hy
      let x := (e i).symm ⟨y, hyi⟩
      refine ⟨x, mem_iUnion.mpr ⟨i, x.property⟩, ?_⟩
      rw [aeh]
      exact congrArg Subtype.val ((e i).apply_symm_apply ⟨y, hyi⟩)
  have hex := (fF.iUnion asx).akI hinj
  rw [himage] at hex
  obtain ⟨H, hH, anh⟩ := hex
  exact ⟨H, hH, fun i x => (anh _).trans (aeh i x)⟩
end Homeomorph
end
section
open Set Geometry
namespace Homeomorph
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem f8.mTi
    {a b : ℝ} {s : Set E} {e : Icc a b ≃ₜ s} (he : e.f8) (c : ℝ) :
    ∃ d : (Icc a b ×ˢ {c} : Set (ℝ × ℝ)) ≃ₜ s, d.f8 ∧
      ∀ x, (d x : E) = e ⟨(x : ℝ × ℝ).1, x.property.1⟩ := by
  have hcopy := he
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hcopy
  let f : ℝ →ᴬ[ℝ] ℝ × ℝ :=
    (ContinuousAffineMap.id ℝ ℝ).prod (ContinuousAffineMap.const ℝ ℝ c)
  have hf : fF f (Icc a b) :=
    ⟨K, hK, hKs, K.wY f⟩
  have hinj : InjOn f (Icc a b) := by
    intro x _ y _ h
    exact congrArg Prod.fst h
  have himage : f '' Icc a b = Icc a b ×ˢ {c} := by
    change (fun x : ℝ => (x, c)) '' Icc a b = Icc a b ×ˢ {c}
    exact (prod_singleton (s := Icc a b) (b := c)).symm
  have hex := hf.akI hinj
  rw [himage] at hex
  obtain ⟨F, hF, aos⟩ := hex
  refine ⟨F.symm.trans e, hF.symm.trans he, ?_⟩
  intro z
  let x : Icc a b := ⟨(z : ℝ × ℝ).1, z.property.1⟩
  have hz : F x = z := by
    apply Subtype.ext
    rw [aos]
    exact Prod.ext rfl z.property.2.symm
  have hinv : F.symm z = x := by rw [← hz, F.symm_apply_apply]
  change (e (F.symm z) : E) = e x
  rw [hinv]
theorem f8.mTj
    {a b : ℝ} {s : Set E} {e : Icc a b ≃ₜ s} (he : e.f8) (c : ℝ) :
    ∃ d : ({c} ×ˢ Icc a b : Set (ℝ × ℝ)) ≃ₜ s, d.f8 ∧
      ∀ x, (d x : E) = e ⟨(x : ℝ × ℝ).2, x.property.2⟩ := by
  have hcopy := he
  obtain ⟨_, ⟨K, hK, hKs, _⟩, _⟩ := hcopy
  let f : ℝ →ᴬ[ℝ] ℝ × ℝ :=
    (ContinuousAffineMap.const ℝ ℝ c).prod (ContinuousAffineMap.id ℝ ℝ)
  have hf : fF f (Icc a b) :=
    ⟨K, hK, hKs, K.wY f⟩
  have hinj : InjOn f (Icc a b) := by
    intro x _ y _ h
    exact congrArg Prod.snd h
  have himage : f '' Icc a b = {c} ×ˢ Icc a b := by
    change (fun x : ℝ => (c, x)) '' Icc a b = {c} ×ˢ Icc a b
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨rfl, hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨x.2, hy, Prod.ext hx.symm rfl⟩
  have hex := hf.akI hinj
  rw [himage] at hex
  obtain ⟨F, hF, aos⟩ := hex
  refine ⟨F.symm.trans e, hF.symm.trans he, ?_⟩
  intro z
  let x : Icc a b := ⟨(z : ℝ × ℝ).2, z.property.2⟩
  have hz : F x = z := by
    apply Subtype.ext
    rw [aos]
    exact Prod.ext z.property.1.symm rfl
  have hinv : F.symm z = x := by rw [← hz, F.symm_apply_apply]
  change (e (F.symm z) : E) = e x
  rw [hinv]
theorem kuI {Y : Type*} [Qd Y]
    {I J : Set ℝ} {s t : Set Y}
    (e : I ≃ₜ s) (d : J ≃ₜ t) (A : Y → ℝ) (x₀ : I) (y₀ : J)
    (he : ∀ x : I, A (e x) = (y₀ : ℝ))
    (hd : ∀ y : J, A (d y) = (y : ℝ))
    (hmatch : (e x₀ : Y) = d y₀) (x : I) :
    (e x : Y) ∈ t ↔ x = x₀ := by
  constructor
  · intro hx
    let y := d.symm ⟨e x, hx⟩
    have hy : (d y : Y) = e x :=
      congrArg Subtype.val (d.apply_symm_apply ⟨e x, hx⟩)
    have hyy : y = y₀ := by
      apply Subtype.ext
      exact (hd y).symm.trans ((congrArg A hy).trans (he x))
    apply e.injective
    apply Subtype.ext
    rw [hyy] at hy
    exact hy.symm.trans hmatch.symm
  · rintro rfl
    rw [hmatch]
    exact (d y₀).property
end Homeomorph
end
section
open Set Geometry
namespace aPj
noncomputable def acJz (delta w : ℝ) (hd : 0 < delta) (hw : 0 ≤ w) :
    ℝ ≃ₜ ℝ where
  toFun := value delta w
  invFun := value delta⁻¹ w
  left_inv := aU4 hd hw
  right_inv t := by simpa only [inv_inv] using aU4 (inv_pos.mpr hd) hw t
  continuous_toFun := (fsI delta).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (fsI delta⁻¹).comp (continuous_const.prodMk continuous_id)
end aPj
namespace gZ3
theorem acJA {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      F.toOpenPartialHomeomorph ∈ jz (ℝ × ℝ) ∧
      (∀ z, ‖z‖ ≤ a → F z = (-z.2, z.1)) ∧
      ∀ z, b ≤ ‖z‖ → F z = z := by
  let delta := (b - a) / (3 * a)
  have hd : 0 < delta := div_pos (sub_pos.mpr hab) (mul_pos (by norm_num) ha)
  let r := aPj.acJz delta a hd ha.le
  let R := r.prodCongr r
  have eC2 (z : ℝ × ℝ) : R z =
      (aPj.value delta a z.1, aPj.value delta a z.2) := rfl
  have aZc : R.toOpenPartialHomeomorph ∈ jz (ℝ × ℝ) := by
    have hw := adV
      (ContinuousAffineMap.const ℝ (ℝ × ℝ) a) isOpen_univ
    have hx := adV
      (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap isOpen_univ
    have hy := adV
      (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap isOpen_univ
    apply (amL R.toOpenPartialHomeomorph).mpr
    exact (aPj.gZ4 delta hw hx).prod_mk
      (aPj.gZ4 delta hw hy)
  have chT (z : ℝ × ℝ) (hz : ‖z‖ ≤ a) : R z = z := by
    have hx : |z.1| ≤ a := (norm_fst_le z).trans hz
    have hy : |z.2| ≤ a := (norm_snd_le z).trans hz
    rw [eC2, aPj.c4r (abs_le.mp hx),
      aPj.c4r (abs_le.mp hy)]
  have acJB (z : ℝ × ℝ) (hz : ‖z‖ ≤ a) : R.symm z = z := by
    calc
      R.symm z = R.symm (R z) := congrArg R.symm (chT z hz).symm
      _ = z := R.symm_apply_apply z
  have hhi : aPj.value delta a (4 * a) = b := by
    rw [aPj.df2 ha.le (by linarith)]
    dsimp only [delta]
    field_simp
    ring
  have hlo : aPj.value delta a (-(4 * a)) = -b := by
    rw [aPj.ef2 ha.le (by linarith)]
    dsimp only [delta]
    field_simp
    ring
  have hmono := aPj.f5M hd ha.le
  have hrange (t : ℝ) (ht : |t| < 4 * a) :
      |aPj.value delta a t| < b := by
    apply abs_lt.mpr
    constructor
    · rw [← hlo]
      exact hmono (abs_lt.mp ht).1
    · rw [← hhi]
      exact hmono (abs_lt.mp ht).2
  have acJC (z : ℝ × ℝ) (hz : b ≤ ‖z‖) : 4 * a ≤ ‖R.symm z‖ := by
    by_contra hn
    have hp : ‖R.symm z‖ < 4 * a := lt_of_not_ge hn
    have hx := hrange (R.symm z).1 (lt_of_le_of_lt (norm_fst_le (R.symm z)) hp)
    have hy := hrange (R.symm z).2 (lt_of_le_of_lt (norm_snd_le (R.symm z)) hp)
    have hnorm : ‖R (R.symm z)‖ < b := by
      rw [eC2, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_lt hx hy
    rw [R.apply_symm_apply] at hnorm
    exact (not_lt_of_ge hz) hnorm
  obtain ⟨H, apQ, bk8, auH⟩ := acJD ha
  let F := R.symm.trans (H.trans R)
  refine ⟨F, ?_, ?_, ?_⟩
  · dsimp only [F]
    rw [Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.trans_toOpenPartialHomeomorph]
    exact (jz (ℝ × ℝ)).trans
      ((jz (ℝ × ℝ)).symm aZc)
      ((jz (ℝ × ℝ)).trans apQ aZc)
  · intro z hz
    change R (H (R.symm z)) = (-z.2, z.1)
    rw [acJB z hz, bk8 z hz]
    apply chT
    simpa only [Prod.norm_def, norm_neg, max_comm] using hz
  · intro z hz
    change R (H (R.symm z)) = z
    rw [auH (R.symm z) (acJC z hz), R.apply_symm_apply]
end gZ3
end
section
open Set Geometry
namespace e5J
noncomputable def value (r R s : ℝ) : ℝ :=
  min 1 (max 0 ((R - |s|) / (R - r)))
theorem acJ6 (r R s : ℝ) : value r R s ∈ Icc 0 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
theorem acJ7 {r R s : ℝ} (hrR : r < R) (hs : |s| ≤ r) :
    value r R s = 1 := by
  have h : 1 ≤ (R - |s|) / (R - r) :=
    (one_le_div (sub_pos.mpr hrR)).mpr (by linarith)
  exact min_eq_left (h.trans (le_max_right _ _))
theorem rGB {r R s : ℝ} (hrR : r < R) (hs : R ≤ |s|) :
    value r R s = 0 := by
  unfold value
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) (sub_pos.mpr hrR).le)]
  norm_num
theorem fsI (r R : ℝ) : Qr (value r R) := by
  unfold value
  fun_prop
theorem kbY (r R : ℝ)
    (K : SimplicialComplex ℝ ℝ) (hK : K.faces.Finite) :
    fF (value r R) K.space := by
  have hi := (K.wY (ContinuousAffineMap.id ℝ ℝ)).afb hK
  have hn := (K.wY (-ContinuousAffineMap.id ℝ ℝ)).afb hK
  have habs : fF (abs : ℝ → ℝ) K.space :=
    (hi.max hn).congr (fun _ _ => abs_eq_max_neg.symm)
  have hR := (K.wY
    (ContinuousAffineMap.const ℝ ℝ R)).afb hK
  have hone := (K.wY
    (ContinuousAffineMap.const ℝ ℝ (1 : ℝ))).afb hK
  have hdiv : fF (fun s => (R - |s|) / (R - r)) K.space := by
    apply ((hR.sub habs).postcomp ((R - r)⁻¹ • ContinuousAffineMap.id ℝ ℝ)).congr
    intro s _
    change (R - r)⁻¹ * (R - |s|) = (R - |s|) / (R - r)
    rw [div_eq_mul_inv, mul_comm]
  exact hone.min hdiv.cdm
theorem gZ4 (r R : ℝ) :
    k7 (value r R) univ := by
  intro x _
  obtain ⟨K, hK, hxK, _⟩ :=
    SimplicialComplex.a3s
      isCompact_singleton isOpen_univ (singleton_subset_iff.mpr (mem_univ x))
  obtain ⟨J, hJ, hJK, hv⟩ := kbY r R K hK
  refine ⟨J, hJ, ?_, fun _ _ => mem_univ _, hv⟩
  rw [hJK]
  exact hxK (mem_singleton x)
end e5J
end
section
open Set Filter
open scoped Topology
namespace NormedSpace
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem nju {p u v : E}
    (hu : u ≠ p) (hv : v ≠ p)
    (hinter : segment ℝ p u ∩ segment ℝ p v ⊆ {p}) :
    normalize (u - p) ≠ normalize (v - p) := by
  apply njv (sub_ne_zero.mpr hu) (sub_ne_zero.mpr hv)
  intro x hx
  have njw : p + (u - p) = u := by abel
  have hvadd : p + (v - p) = v := by abel
  have hxu : p + x ∈ segment ℝ p u := by
    simpa only [add_zero, njw] using (mem_segment_translate ℝ p).mpr hx.1
  have hxv : p + x ∈ segment ℝ p v := by
    simpa only [add_zero, hvadd] using (mem_segment_translate ℝ p).mpr hx.2
  have hpx : p + x = p := hinter ⟨hxu, hxv⟩
  exact add_left_cancel (hpx.trans (add_zero p).symm)
theorem njx
    {S : Set E} {p u a b : E} (hu : u ≠ p)
    (ahG : segment ℝ p u ⊆ S)
    (hlocal : ∀ᶠ x in 𝓝 p, x ∈ S → x ∈ segment ℝ p a ∪ segment ℝ p b) :
    normalize (u - p) ∈ ({normalize (a - p), normalize (b - p)} : Set E) := by
  have htend : Tendsto (fun z : E => p + z) (𝓝 0) (𝓝 p) := by
    have h : Tendsto (fun z : E => p + z) (𝓝 0) (𝓝 (p + 0)) :=
      (continuous_const.add continuous_id).continuousAt
    simpa only [add_zero] using h
  have hN : {z : E | p + z ∈ S → p + z ∈ segment ℝ p a ∪ segment ℝ p b} ∈ 𝓝 0 :=
    htend.eventually hlocal
  obtain ⟨r, hr, hNr⟩ := Set.eBU hN (u - p)
  let x := p + r • (u - p)
  have hxu : x ∈ segment ℝ p u := by
    have njw : p + (u - p) = u := by abel
    have hru : r • (u - p) ∈ segment ℝ 0 (u - p) :=
      (convex_segment (0 : E) (u - p)).smul_mem_of_zero_mem
        (left_mem_segment ℝ 0 (u - p)) (right_mem_segment ℝ 0 (u - p))
        ⟨hr.1.le, hr.2⟩
    simpa only [add_zero, njw] using (mem_segment_translate ℝ p).mpr hru
  have hxp : x - p = r • (u - p) := by dsimp only [x]; abel
  have aF3 : x - p ≠ 0 := by
    rw [hxp]
    exact smul_ne_zero hr.1.ne' (sub_ne_zero.mpr hu)
  have acLs : normalize (x - p) = normalize (u - p) := by
    rw [hxp]
    exact normalize_smul_of_pos hr.1 (u - p)
  have hdir (v : E) (hxv : x ∈ segment ℝ p v) :
      normalize (u - p) = normalize (v - p) := by
    have hsub : x - p ∈ segment ℝ 0 (v - p) := by
      simpa only [neg_add_cancel, ← sub_eq_neg_add] using
        (mem_segment_translate ℝ (-p)).mpr hxv
    exact acLs.symm.trans (iPm hsub aF3)
  rcases hNr (ahG hxu) with hxa | hxb
  · exact Or.inl (hdir a hxa)
  · exact Or.inr (hdir b hxb)
theorem acLu
    {S : Set E} {p u v w a b : E}
    (hu : u ≠ p) (hv : v ≠ p) (hw : w ≠ p)
    (huv : segment ℝ p u ∩ segment ℝ p v ⊆ {p})
    (huw : segment ℝ p u ∩ segment ℝ p w ⊆ {p})
    (hvw : segment ℝ p v ∩ segment ℝ p w ⊆ {p})
    (huS : segment ℝ p u ⊆ S) (hvS : segment ℝ p v ⊆ S)
    (hwS : segment ℝ p w ⊆ S)
    (hlocal : ∀ᶠ x in 𝓝 p, x ∈ S → x ∈ segment ℝ p a ∪ segment ℝ p b) : False := by
  have acLv := nju hu hv huv
  have klh := nju hu hw huw
  have mYQ := nju hv hw hvw
  have hdu := njx hu huS hlocal
  have hdv := njx hv hvS hlocal
  have hdw := njx hw hwS hlocal
  rcases hdu with hu | hu <;> rcases hdv with hv | hv <;> rcases hdw with hw | hw
  all_goals first
    | exact acLv (hu.trans hv.symm)
    | exact klh (hu.trans hw.symm)
    | exact mYQ (hv.trans hw.symm)
end NormedSpace
end
section
open Set Geometry
namespace aoI
def coordinates : Fin 3 → (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
  ![(LinearMap.fst ℝ ℝ ℝ).toAffineMap, (LinearMap.snd ℝ ℝ ℝ).toAffineMap,
    AffineMap.const ℝ (ℝ × ℝ) 1 - (LinearMap.fst ℝ ℝ ℝ).toAffineMap -
      (LinearMap.snd ℝ ℝ ℝ).toAffineMap]
def base : Set (ℝ × ℝ) := {p | ∀ i, 0 ≤ coordinates i p}
def avx (p : ℝ × ℝ) : ℝ := min p.1 (min p.2 (1 - p.1 - p.2))
theorem bD3 :
    base = convexHull ℝ (range aDv.atV) := by
  ext p
  rw [aDv.b7C]
  simp only [base, mem_ofPred_eq, coordinates, Fin.forall_fin_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.forall_fin_zero, and_true]
  change (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ 0 ≤ 1 - p.1 - p.2) ↔
    (0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1)
  constructor <;> rintro ⟨hx, hy, hz⟩ <;> exact ⟨hx, hy, by linarith⟩
theorem d0X : Qj base := by
  rw [bD3]
  exact (finite_range _).isCompact_convexHull ℝ
theorem bNf : c8 (ℝ × ℝ) base (frontier base) := by
  rw [bD3]
  exact aDv.atV.dgr
    aDv.ciL
theorem b76 (p : ℝ × ℝ) : 0 ≤ avx p ↔ p ∈ base := by
  simp [avx, base, coordinates, Fin.forall_fin_succ]
theorem njJ : interior base = {p | 0 < avx p} := by
  have hnonzero (i : Fin 3) : (-(coordinates i)).linear ≠ 0 := by
    intro h
    have hv := LinearMap.congr_fun h ((1, 1) : ℝ × ℝ)
    fin_cases i <;> norm_num [coordinates] at hv
  have hbase : base = {p | ∀ i, (-(coordinates i)) p ≤ 0} := by
    ext p
    simp [base]
  rw [hbase, eCy _ hnonzero]
  ext p
  simp [avx, coordinates, Fin.forall_fin_succ]
theorem cVA : frontier base = {p | avx p = 0} := by
  rw [frontier, d0X.isClosed.closure_eq, njJ]
  ext p
  change (p ∈ base ∧ ¬ 0 < avx p) ↔ avx p = 0
  constructor
  · rintro ⟨hp, hn⟩
    exact le_antisymm (not_lt.mp hn) ((b76 p).mpr hp)
  · intro hp
    exact ⟨(b76 p).mp hp.ge, by simp [hp]⟩
theorem njK (p : ℝ × ℝ) (i : Fin 3) : avx p ≤ coordinates i p := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)
theorem i35 : fF avx base := by
  have hbase := bNf
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, oD, _⟩, _⟩, _⟩ := hbase
  rw [← oD]
  apply K.rHD hK coordinates
  intro p _
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image (fun i => coordinates i p)
    Finset.univ_nonempty
  refine ⟨i, le_antisymm (njK p i) ?_, njK p⟩
  exact le_min (hi 0 (Finset.mem_univ _))
    (le_min (hi 1 (Finset.mem_univ _)) (hi 2 (Finset.mem_univ _)))
end aoI
end
section
open Set Filter
open scoped Topology
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E] [Qt E]
theorem acK4
    (K : SimplicialComplex ℝ E) (L : E →ₗ[ℝ] ℝ)
    (hlocal : ∀ᶠ x in 𝓝 (0 : E), x ∈ K.space ∩ {y | L y = 0} → x = 0) :
    (K.link 0).space ∩ {x | L x = 0} = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨r, hr, iJ⟩ := Set.eBU hlocal y
  have hy0 : y ≠ 0 := fun h => K.fsN (h ▸ hy.1)
  have hry : r • y ∈ K.space := by
    obtain ⟨s, hs, hys⟩ := mem_space_iff.mp hy.1
    apply K.convexHull_subset_space hs.2.2
    exact (convex_convexHull ℝ _).smul_mem_of_zero_mem
      (subset_convexHull ℝ _ (Finset.mem_insert_self _ _))
      (convexHull_mono (Finset.subset_insert _ _) hys) ⟨hr.1.le, hr.2⟩
  exact smul_ne_zero hr.1.ne' hy0 (iJ ⟨hry, by
    change L (r • y) = 0
    rw [map_smul, hy.2, smul_zero]⟩)
theorem acK5
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite)
    (hzero : (0 : E) ∈ K.vertices) (L : E →ₗ[ℝ] ℝ)
    (h : aP9 (K.space ∩ {x | L x = 0}) 0)
    (hacc : (0 : E) ∈ closure ((K.space ∩ {x | L x = 0}) \ {0})) :
    ((K.link 0).space ∩ {x | L x = 0}).ncard = 2 := by
  have hq : (0 : E) ∈ K.space ∩ {x | L x = 0} :=
    ⟨K.vertices_subset_space hzero, L.map_zero⟩
  obtain ⟨u, v, hu, hv, hinter, _, hlocal⟩ := h.acK2 hq hacc
  exact K.ftd hK hzero L hu hv hinter.subset hlocal
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F]
theorem fF.graph {f : E → F} {s : Set E}
    (hf : fF f s) :
    fF (fun x => (x, f x)) s := by
  obtain ⟨K, hK, rfl, q7⟩ := hf
  refine ⟨K, hK, rfl, fun r hr => ?_⟩
  obtain ⟨a, ha⟩ := q7 r hr
  exact ⟨(ContinuousAffineMap.id ℝ E).prod a, fun x hx => Prod.ext rfl (ha hx)⟩
end Geometry
namespace Set
theorem c8.graph {V E F : Type*}
    [Qa V] [Qc ℝ V]
    [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
    [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
    {s b : Set E} (hs : c8 V s b)
    {f : E → F} (hf : fF f s) :
    c8 V ((fun x => (x, f x)) '' s) ((fun x => (x, f x)) '' b) :=
  hs.image hf.graph (fun _ _ _ _ h => congrArg Prod.fst h)
end Set
end
section
open Set Geometry
namespace OpenPartialHomeomorph
variable {M E ι : Type*} [Qd M]
  [Qa E] [Qc ℝ E]
structure rlu
    (c : ι → Qb M E) (d : Qb M E)
    (Q : Set M) where
  neighborhood : Set M
  a5x : IsOpen neighborhood
  bem : Q ⊆ neighborhood
  iOV : neighborhood ⊆ (⋃ i, (c i).source) ∩ d.source
  support : Set M
  f3e : Qj support
  support_subset : support ⊆ (⋃ i, (c i).source) ∩ d.source
  correction : ((⋃ i, (c i).source) ∩ d.source : Set M) ≃ₜ
    ((⋃ i, (c i).source) ∩ d.source : Set M)
  fixed : ∀ x : ((⋃ i, (c i).source) ∩ d.source : Set M),
    (x : M) ∉ support → correction x = x
  coordinates : M → E
  bLe : ∀ x : ((⋃ i, (c i).source) ∩ d.source : Set M),
    coordinates x = d (correction x)
  m6n : ∀ i, k7 (coordinates ∘ (c i).symm)
    ((c i).target ∩ (c i).symm ⁻¹' neighborhood)
variable [FiniteDimensional ℝ E]
def fxM : Prop :=
  ∀ s : Finset (Qb M E),
    (∀ i j : s, (i : Qb M E).symm.trans
      (j : Qb M E) ∈ jz E) →
    ∀ (d : Qb M E) (Q : Set M), Qj Q →
      Q ⊆ (⋃ i : s, (i : Qb M E).source) ∩ d.source →
      Nonempty (rlu (fun i : s => (i : Qb M E))
        d Q)
end OpenPartialHomeomorph
end
section
open Set Filter
open scoped Topology
namespace Geometry.aLx
variable {E : Type*} [Qa E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
theorem a9G.acHB
    {P : E → aLx E} {U B S : Set E} (hP : a9G P U)
    (hU : IsOpen U) (hB : IsClosed B) (hBU : B ⊆ U)
    (hS : Qj S) (hc : Convex ℝ S) (hne : S.Nonempty)
    (fq : intrinsicFrontier ℝ S ⊆ U)
    (hBS : B ∩ S ⊆ intrinsicFrontier ℝ S)
    (T : Submodule ℝ E) (hT : (affineSpan ℝ S).direction ≤ T)
    (hdim : ∀ x ∈ U,
      Module.finrank ℝ (P x).subspace + Module.finrank ℝ T = Module.finrank ℝ E)
    (A : Set E)
    (hdisjoint : ∀ L : Submodule ℝ E, L.aHD A → Disjoint T L)
    [ContractibleSpace {Q : E →L[ℝ] T // Function.RightInverse T.subtypeL Q ∧
      Q.ker.aHD A}]
    (adx : ∀ x ∈ intrinsicFrontier ℝ S, (P x).subspace.aHD A) :
    ∃ W : Set E, IsOpen W ∧ B ∪ S ⊆ W ∧
      ∃ R : E → aLx E, a9G R W ∧
        (∀ y ∈ W, Module.finrank ℝ (R y).subspace + Module.finrank ℝ T = Module.finrank ℝ E) ∧
        R =ᶠ[𝓝ˢ B] P ∧ ∀ x ∈ S, (R x).subspace.aHD A := by
  obtain ⟨p, hp⟩ := hne
  let pA : affineSpan ℝ S := ⟨p, subset_affineSpan ℝ S hp⟩
  let c := (affineSpan ℝ S).f6K pA
  let C := c ⁻¹' S
  obtain ⟨hC, hCc, hCi, himage, cW⟩ :=
    AffineSubspace.acHC hS hc pA
  let a := T.ktX p
  let b := (affineSpan ℝ S).direction.niw T hT
  have ha : a.contLinear = T.subtypeL := T.acHD p
  have hzero : (fun x => a (b (x, 0))) = c := by
    funext x
    exact Submodule.acHE (affineSpan ℝ S) T hT pA x
  let : ContractibleSpace {Q : E →L[ℝ] T // Function.RightInverse a.contLinear Q ∧
      Q.ker.aHD A} := by rw [ha]; infer_instance
  have hJ : Function.Injective a.contLinear := by rw [ha]; exact Subtype.val_injective
  have bFu : (fun x => a (b (x, 0))) '' frontier C ⊆ U := by
    rw [hzero]
    exact cW ▸ fq
  have hBS' : B ∩ (fun x => a (b (x, 0))) '' C ⊆
      (fun x => a (b (x, 0))) '' frontier C := by
    rw [hzero, himage, cW]
    exact hBS
  obtain ⟨W, hW, hcover, R, hR, iN8, hRP, hRT⟩ :=
    hP.acHG hU hB hBU a b hJ hC hCc hCi bFu hBS'
      hdim A (by
        rw [ha]
        change ∀ L : Submodule ℝ E, L.aHD A → Disjoint T.subtype.range L
        simpa only [Submodule.range_subtype] using hdisjoint)
      (fun x hx => adx _ (cW ▸ (hzero ▸ mem_image_of_mem c hx)))
  refine ⟨W, hW, ?_, R, hR, iN8, hRP, ?_⟩
  · rwa [hzero, himage] at hcover
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := himage ▸ hx
    change (R (c y)).subspace.aHD A
    rw [← congrFun hzero y]
    exact hRT y hy
end Geometry.aLx
end
section
open Set Filter
open scoped Topology ContDiff
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Qt E]
  [Qa F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
theorem abSY (K : SimplicialComplex ℝ E)
    (hfinite : K.faces.Finite)
    (hpure : ∀ t ∈ K.faces, ∃ u ∈ K.faces,
      t ⊆ u ∧ u.card = Module.finrank ℝ F + 1)
    {s : Finset E} (hs : s ∈ K.faces)
    (hpair : ∀ t ∈ K.faces, s ⊆ t → t.card = Module.finrank ℝ F →
      K.d0U (Module.finrank ℝ F) t)
    (a : K.space) (ha : (a : E) ∈ intrinsicInterior ℝ (convexHull ℝ (s : Set E)))
    {P : E → aLx E} {U : Set E}
    (hP : aLx.a9G P U) (hU : IsOpen U) (haU : (a : E) ∈ U)
    (hdim : ∀ y ∈ U,
      Module.finrank ℝ (P y).subspace + Module.finrank ℝ F = Module.finrank ℝ E)
    (adx : (P a).subspace.aHD (K.ags s).space) :
    ∃ e : Qb K.space F, ∃ b : F →ᴬ[ℝ] E, ∃ Q : E → E →L[ℝ] F,
      a ∈ e.source ∧
      (∀ z ∈ e.target, ContDiffAt ℝ ∞ Q (b z)) ∧
      ∀ y ∈ e.source, Function.RightInverse b.contLinear (Q y) ∧
        (Q y).ker = (P y).subspace ∧ Q (b (e y)) = Q y ∧
        b (e y) - y ∈ (P y).subspace := by
  obtain ⟨t, ht, hst, htcard⟩ := hpure s hs
  let T := (affineSpan ℝ (t : Set E)).direction
  let A : F ≃L[ℝ] T := ContinuousLinearEquiv.ofFinrankEq
    (K.bzb ht htcard).symm
  let J : F →L[ℝ] E := T.subtypeL.comp A.toContinuousLinearMap
  have hJ : Function.Injective J := Subtype.val_injective.comp A.injective
  have fai : J.range ≤ T := by
    rintro x ⟨z, rfl⟩
    exact (A z).property
  have bcP : t ∈ (K.ags s).faces :=
    ⟨ht, by simpa only [Finset.union_eq_right.mpr hst] using ht⟩
  have hdisjoint : ∀ L : Submodule ℝ E,
      L.aHD (K.ags s).space → Disjoint J.range L := by
    intro L hL
    exact ((K.ags s).nix bcP hL).mono_left
      fai
  obtain ⟨V, hV, haV, _, Q, hQ, hspec, aSm⟩ :=
    hP.rFj hU (singleton_subset_iff.mpr haU) J hJ hdim
      (K.ags s).space hdisjoint (by simpa using adx)
  have rFk : (a : E) ∈ V := haV (mem_singleton _)
  obtain ⟨e, hae, heV, he⟩ := K.acHH hfinite hpure hs hpair a ha
    hV rFk Q hQ J (fun y hy => (hspec y hy).1) aSm (hspec a rFk).2.2
  let b : F →ᴬ[ℝ] E := ContinuousAffineMap.const ℝ F (a : E) + J.toContinuousAffineMap
  have hb (z : F) : b z = (a : E) + J z := rfl
  have acHI : b.contLinear = J := by
    ext z
    change (0 : E) + J z = J z
    exact zero_add _
  refine ⟨e, b, Q, hae, ?_, fun y hy => ?_⟩
  · intro z hz
    have hy := e.map_target hz
    have h := (he (e.symm z) hy).2.1
    rw [e.right_inv hz] at h
    exact hQ.contDiffAt (hV.mem_nhds h)
  · obtain ⟨_, sO, heq, hmem⟩ := he y hy
    obtain ⟨hnorm, hker, _⟩ := hspec y (heV hy)
    refine ⟨?_, hker, heq, ?_⟩
    · rwa [acHI]
    · rwa [← hker]
end Geometry.SimplicialComplex
end
section
open Set Geometry
namespace Geometry
variable {E : Type*} [Qa E] [Qc ℝ E]
theorem fF.acQG {g : E × ℝ → ℝ} {S : Set (E × ℝ)}
    (hg : fF g S) (ε : ℝ) :
    fF (fun p : E × ℝ => (p.1, p.2 + ε * g p)) S := by
  obtain ⟨K, hK, oD, q7⟩ := hg
  refine ⟨K, hK, oD, fun s hs => ?_⟩
  obtain ⟨a, ha⟩ := q7 s hs
  refine ⟨(ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap.prod
    ((ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap + ε • a), ?_⟩
  intro p hp
  change (p.1, p.2 + ε * g p) = (p.1, p.2 + ε * a p)
  rw [ha hp]
end Geometry
end
section
open Set Geometry
namespace Set
theorem nkI {E F : Type*} {f : E → F}
    {s : Set E} {r : E → ℝ} {A : F → ℝ} {k : ℝ} (hk : k ≠ 0)
    (ju : ∀ x ∈ s, A (f x) = k * r x) (t : ℝ) :
    f '' (s ∩ {x | r x = t}) = (f '' s) ∩ {y | A y = k * t} := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxt⟩, rfl⟩
    exact ⟨mem_image_of_mem f hx, (ju x hx).trans (congrArg (k * ·) hxt)⟩
  · rintro ⟨⟨x, hx, rfl⟩, hxt⟩
    exact ⟨x, ⟨hx, mul_left_cancel₀ hk ((ju x hx).symm.trans hxt)⟩, rfl⟩
theorem acQX {E F : Type*} {f : E → F}
    {s : Set E} {r : E → ℝ} {A : F → ℝ} {k : ℝ} (hk : 0 < k)
    (ju : ∀ x ∈ s, A (f x) = k * r x) (t : ℝ) :
    f '' (s ∩ {x | r x ≤ t}) = (f '' s) ∩ {y | A y ≤ k * t} := by
  ext y
  constructor
  · rintro ⟨x, ⟨hx, hxt⟩, rfl⟩
    exact ⟨mem_image_of_mem f hx,
      (ju x hx).le.trans (mul_le_mul_of_nonneg_left hxt hk.le)⟩
  · rintro ⟨⟨x, hx, rfl⟩, hxt⟩
    exact ⟨x, ⟨hx, (mul_le_mul_iff_right₀ hk).mp (by rwa [← ju x hx])⟩, rfl⟩
end Set
namespace Geometry
variable {V E F : Type*} [Qa V] [Qc ℝ V]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem fF.acQY {f : E → F} {S d b : Set E}
    (hf : fF f S) (hinj : InjOn f S) (hdS : d ⊆ S) (hb : b ⊆ d)
    {r : E → ℝ} {A : F → ℝ} {k t : ℝ} (hk : k ≠ 0)
    (ju : ∀ x ∈ d, A (f x) = k * r x)
    (oW : c8 V (d ∩ {x | r x = t}) (b ∩ {x | r x = t})) :
    c8 V ((f '' d) ∩ {y | A y = k * t})
      ((f '' b) ∩ {y | A y = k * t}) := by
  have h := oW.aqT hf (inter_subset_left.trans hdS) hinj
  rwa [nkI hk ju,
    nkI hk (fun x hx => ju x (hb hx))] at h
theorem fF.acQT {f : E → F} {S d : Set E}
    (hf : fF f S) (hinj : InjOn f S) (hdS : d ⊆ S)
    {r : E → ℝ} {A : F → ℝ} {k t : ℝ} (hk : 0 < k)
    (ju : ∀ x ∈ d, A (f x) = k * r x)
    (oW : c8 V (d ∩ {x | r x ≤ t}) (d ∩ {x | r x = t})) :
    c8 V ((f '' d) ∩ {y | A y ≤ k * t})
      ((f '' d) ∩ {y | A y = k * t}) := by
  have h := oW.aqT hf (inter_subset_left.trans hdS) hinj
  rwa [acQX hk ju,
    nkI hk.ne' ju] at h
end Geometry
end
section
open Set Geometry
namespace Geometry
variable {V E : Type*}
  [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
theorem fF.acSa
    {f₀ f₁ : V → E} {S₀ S₁ u j w q : Set V} {a R : Set E}
    (hf₀ : fF f₀ S₀) (hf₁ : fF f₁ S₁)
    (b2m : InjOn f₀ S₀) (b5E : InjOn f₁ S₁)
    (hS₀ : S₀ = u ∪ w) (hS₁ : S₁ = j ∪ w)
    (huw : Disjoint u w) (hjw : Disjoint j w) (haw : Disjoint a (f₁ '' w))
    (hu : c8 ℝ u q)
    (ha : c8 ℝ (a ∪ f₁ '' j) (f₁ '' q))
    (aWG : (f₀ '' u) ∩ R = f₀ '' q)
    (a4L : (a ∪ f₁ '' j) ∩ R = f₁ '' q)
    (hq : EqOn f₀ f₁ q)
    (fzk : ∀ x ∈ w, f₀ x ∈ R ↔ f₁ x ∈ R)
    (aZh : ∀ x ∈ w, f₀ x ∈ R → f₀ x = f₁ x)
    (K : SimplicialComplex ℝ V) (hK : K.faces.Finite) (hKw : K.space = w)
    (J : SimplicialComplex ℝ E) (hJ : J.faces.Finite) (hJR : J.space = R) :
    ∃ F : ((f₀ '' S₀) ∪ R : Set E) ≃ₜ ((a ∪ f₁ '' S₁) ∪ R : Set E),
      F.f8 ∧
      (∀ x : R, (F ⟨x, Or.inr x.property⟩ : E) = x) ∧
      (∀ x : w, (F ⟨f₀ x, Or.inl
        ⟨x, hS₀.symm.subset (Or.inr x.property), rfl⟩⟩ : E) = f₁ x) ∧
      ∀ x : ((f₀ '' S₀) ∪ R : Set E),
        (x : E) ∈ f₀ '' u ↔ (F x : E) ∈ a ∪ f₁ '' j := by
  have hu₀ : u ⊆ S₀ := subset_union_left.trans hS₀.symm.subset
  have hw₀ : w ⊆ S₀ := subset_union_right.trans hS₀.symm.subset
  have hj₁ : j ⊆ S₁ := subset_union_left.trans hS₁.symm.subset
  have hw₁ : w ⊆ S₁ := subset_union_right.trans hS₁.symm.subset
  have hfw₀ : fF f₀ w := by
    rw [← hKw]
    exact hf₀.restrict K hK (hKw.subset.trans hw₀)
  have hfw₁ : fF f₁ w := by
    rw [← hKw]
    exact hf₁.restrict K hK (hKw.subset.trans hw₁)
  obtain ⟨e₀, he₀, e5V⟩ := hfw₀.akI (b2m.mono hw₀)
  obtain ⟨e₁, he₁, gfs⟩ := hfw₁.akI (b5E.mono hw₁)
  have hc₀ (x : w) : (e₀ x : E) ∈ R ↔ f₀ x ∈ R := by rw [e5V]
  have hc₁ (x : w) : (e₁ x : E) ∈ R ↔ f₀ x ∈ R := by
    rw [gfs]
    exact (fzk x x.property).symm
  have heq (x : w) (hx : f₀ x ∈ R) : (e₀ x : E) = e₁ x :=
    (e5V x).trans ((aZh x x.property hx).trans (gfs x).symm)
  obtain ⟨D, hD, hDR, hDw, _, _⟩ :=
    he₀.kt6 (q := {x | f₀ x ∈ R})
      he₁ hc₀ hc₁ heq J hJ hJR
  have acSn (x : w) :
      (D ⟨f₀ x, Or.inl ⟨x, x.property, rfl⟩⟩ : E) = f₁ x := by
    simpa only [e5V, gfs] using hDw x
  have acSo : Disjoint (f₀ '' u) (f₀ '' w) :=
    disjoint_image_image fun x hx y hy hxy =>
      disjoint_left.mp huw hx ((b2m (hu₀ hx) (hw₀ hy) hxy).symm ▸ hy)
  have cq4 : Disjoint (f₁ '' j) (f₁ '' w) :=
    disjoint_image_image fun x hx y hy hxy =>
      disjoint_left.mp hjw hx ((b5E (hj₁ hx) (hw₁ hy) hxy).symm ▸ hy)
  have acSp : Disjoint (a ∪ f₁ '' j) (f₁ '' w) := disjoint_union_left.mpr ⟨haw, cq4⟩
  have himage : f₀ '' q = f₁ '' q := image_congr hq
  have hA₀ : c8 ℝ (f₀ '' u) (f₀ '' q) :=
    hu.aqT hf₀ hu₀ b2m
  have hA₁ : c8 ℝ (a ∪ f₁ '' j) (f₀ '' q) := himage.symm ▸ ha
  have duE : (f₀ '' u) ∩ ((f₀ '' w) ∪ R) = f₀ '' q := by
    rw [inter_union_distrib_left, acSo.inter_eq, empty_union, aWG]
  have gbw : (a ∪ f₁ '' j) ∩ ((f₁ '' w) ∪ R) = f₀ '' q := by
    rw [inter_union_distrib_left, acSp.inter_eq, empty_union, a4L, himage]
  have hqR : f₀ '' q ⊆ R := aWG.symm.subset.trans inter_subset_right
  have hq₀ : f₀ '' q ⊆ (f₀ '' w) ∪ R := hqR.trans subset_union_right
  have hq₁ : f₀ '' q ⊆ (f₁ '' w) ∪ R := hqR.trans subset_union_right
  have hmem (x : ((f₀ '' w) ∪ R : Set E)) :
      (x : E) ∈ f₀ '' q ↔ (D x : E) ∈ f₀ '' q :=
    D.aH0 (Homeomorph.refl (f₀ '' q)) hq₀ hq₁
      (fun y => Subtype.ext (hDR ⟨y, hqR y.property⟩)) x
  obtain ⟨G, hG, aas, hGu, _⟩ :=
    hA₀.dgR hA₁ duE gbw D hD hmem
  have hsource : (f₀ '' u) ∪ ((f₀ '' w) ∪ R) = (f₀ '' S₀) ∪ R := by
    rw [hS₀, image_union, union_assoc]
  have htarget : (a ∪ f₁ '' j) ∪ ((f₁ '' w) ∪ R) = (a ∪ f₁ '' S₁) ∪ R := by
    simp only [hS₁, image_union, union_assoc]
  let F := (Homeomorph.setCongr hsource.symm).trans
    (G.trans (Homeomorph.setCongr htarget))
  refine ⟨F, hG.setCongr hsource htarget, ?_, ?_, ?_⟩
  · intro x
    exact (congrArg Subtype.val (aas ⟨x, Or.inr x.property⟩)).trans (hDR x)
  · intro x
    exact (congrArg Subtype.val (aas ⟨f₀ x, Or.inl ⟨x, x.property, rfl⟩⟩)).trans
      (acSn x)
  · intro x
    exact hGu ⟨x, hsource.symm ▸ x.property⟩
end Geometry
end
section
open Set Geometry
namespace Set
variable {E X : Type*} [Qa E] [Qc ℝ E]
  [Qa X] [Qc ℝ X] [FiniteDimensional ℝ X]
theorem c8.acN1
    {s b d : Set X} (hs : c8 E s b) (A : X →ᵃ[ℝ] ℝ)
    (aiW : d ⊆ {x | A x = 0}) {β t : ℝ} (ht : 0 < t) (H : X ≃ₜ X)
    (aD3 : ∀ x, A x ≤ A (H x))
    (hneg : ∀ x ∈ (s ∪ d) ∩ {x | A x < 0}, H x = x)
    (tW : ∀ x, β ≤ A x → H x = x)
    (ao2 : ∀ c ∈ Ioo (0 : ℝ) β, t ≤ c →
      ∃ F : (s ∩ {x | A x = c} : Set X) ≃ₜ
        ((H '' (s ∪ d)) ∩ {x | A x = c} : Set X), F.f8) :
    ∀ c : ℝ, c < 0 ∨ t ≤ c →
      ∃ F : (s ∩ {x | A x = c} : Set X) ≃ₜ
        ((H '' (s ∪ d)) ∩ {x | A x = c} : Set X), F.f8 := by
  intro c hc
  have hcne : c ≠ 0 := hc.elim ne_of_lt (fun h => (ht.trans_le h).ne')
  by_cases hin : c ∈ Ioo (0 : ℝ) β
  · exact ao2 c hin (hc.resolve_left (not_lt_of_ge hin.1.le))
  have hold : (s ∪ d) ∩ {x | A x = c} = s ∩ {x | A x = c} := by
    ext x
    constructor
    · rintro ⟨hx | hx, hxA⟩
      · exact ⟨hx, hxA⟩
      · exact (hcne (hxA.symm.trans (aiW hx))).elim
    · exact fun hx => ⟨Or.inl hx.1, hx.2⟩
  have heq : (H '' (s ∪ d)) ∩ {x | A x = c} = s ∩ {x | A x = c} := by
    by_cases hn : c < 0
    · exact (rJD A H (fun x _ => aD3 x)
        (fun x hx hxA => hneg x ⟨hx, hxA⟩) hn).trans hold
    · have hpos : 0 < c := lt_of_le_of_ne (le_of_not_gt hn) hcne.symm
      have aR9 : β ≤ c := le_of_not_gt (fun h => hin ⟨hpos, h⟩)
      exact (H.injective.rJC (t := {x | A x = c})
        (fun x hx => tW x (hx ▸ aR9))).trans hold
  have hcopy := hs
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  obtain ⟨J, hJ, a1w⟩ := K.co9 hK A c
  rw [hKs] at a1w
  exact ⟨Homeomorph.setCongr heq.symm,
    ⟨id, ⟨J, hJ, a1w, J.wY (ContinuousAffineMap.id ℝ X)⟩,
      fun _ => rfl⟩⟩
end Set
end
section
open Set Geometry
namespace LinearMap
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [Qa F] [Qc ℝ F]
noncomputable def dh9 (L : E →ₗ[ℝ] ℝ) (f : E → F) (x : E) : F :=
  L x • f ((L x)⁻¹ • x)
theorem gdK (L : E →ₗ[ℝ] ℝ) (f : E → F)
    {y : E} (hy : L y = 1) (r : ℝ) :
    L.dh9 f (r • y) = r • f y := by
  by_cases hr : r = 0
  · simp [dh9, hr]
  · simp [dh9, map_smul, hy, smul_eq_mul, inv_smul_smul₀ hr]
theorem acI0 (L : E →ₗ[ℝ] ℝ) (f : E → F)
    {s : Set E} (hL : ∀ x ∈ s, L x = 1) :
    L.dh9 f '' convexJoin ℝ {0} s = convexJoin ℝ {0} (f '' s) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, r, hr, rfl⟩ := (aTU s x).mp hx
    rw [L.gdK f (hL y hy)]
    exact (aTU _ _).mpr ⟨f y, mem_image_of_mem f hy, r, hr, rfl⟩
  · intro hz
    obtain ⟨w, ⟨y, hy, rfl⟩, r, hr, rfl⟩ :=
      (aTU (f '' s) z).mp hz
    exact ⟨r • y, (aTU s _).mpr ⟨y, hy, r, hr, rfl⟩,
      L.gdK f (hL y hy) r⟩
theorem acI1 (L : E →ₗ[ℝ] ℝ) (M : F →ₗ[ℝ] ℝ)
    {f : E → F} {s : Set E} (hL : ∀ x ∈ s, L x = 1)
    (hM : ∀ x ∈ s, M (f x) = 1) (hf : InjOn f s) :
    InjOn (L.dh9 f) (convexJoin ℝ {0} s) := by
  intro x hx y hy hxy
  obtain ⟨u, hu, r, _, rfl⟩ := (aTU s x).mp hx
  obtain ⟨v, hv, t, _, rfl⟩ := (aTU s y).mp hy
  rw [L.gdK f (hL u hu), L.gdK f (hL v hv)] at hxy
  have hrt : r = t := by
    have h := congrArg M hxy
    simpa only [map_smul, hM u hu, hM v hv, smul_eq_mul, mul_one] using h
  subst t
  by_cases hr : r = 0
  · simp [hr]
  · rw [hf hu hv (smul_right_injective F hr hxy)]
end LinearMap
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [Qt E] {K : SimplicialComplex ℝ E} {f : E → F}
theorem n9.dh9 (hf : K.n9 f)
    (L : E →ₗ[ℝ] ℝ) (hL : ∀ x ∈ K.space, L x = 1) :
    (K.aNl (K.iMz L one_ne_zero hL)
      (L.gQ0 one_ne_zero hL)).n9
      (L.dh9 f) := by
  intro s hs
  rcases hs.2 with he | hbase
  · have hs0 : s = {0} :=
      ((Finset.erase_eq_empty_iff s 0).mp he).resolve_left hs.1.ne_empty
    refine ⟨ContinuousAffineMap.const ℝ E (0 : F), ?_⟩
    intro x hx
    have hx0 : x = 0 := by simpa [hs0] using hx
    simp [hx0, LinearMap.dh9]
  · obtain ⟨a, ha⟩ := hf _ hbase
    let b : E →ᴬ[ℝ] F :=
      (a.contLinear + L.toContinuousLinearMap.smulRight (a 0)).toContinuousAffineMap
    refine ⟨b, ?_⟩
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0, LinearMap.dh9, b]
    · have hsub : (s : Set E) ⊆ insert (0 : E) (s.erase 0 : Set E) := by
        intro y hy
        by_cases hy0 : y = 0
        · exact Or.inl hy0
        · exact Or.inr (Finset.mem_erase.mpr ⟨hy0, hy⟩)
      obtain ⟨y, hy, r, _, rfl⟩ :=
        kt5 (convexHull_mono hsub hx) hx0
      have hLy : L y = 1 := hL y (K.convexHull_subset_space hbase hy)
      have acI2 : a y = a.contLinear y + a 0 :=
        congrFun (a : E →ᵃ[ℝ] F).decomp y
      rw [L.gdK f hLy, ha hy, acI2]
      simp [b, map_smul, hLy, smul_add]
end Geometry.SimplicialComplex
namespace Geometry
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
theorem fF.dh9 {f : E → F} {s : Set E}
    (hf : fF f s) (hne : s.Nonempty)
    (L : E →ₗ[ℝ] ℝ) (hL : ∀ x ∈ s, L x = 1) :
    fF (L.dh9 f) (convexJoin ℝ {0} s) := by
  classical
  obtain ⟨K, hK, rfl, hf⟩ := hf
  let hlin := K.iMz L one_ne_zero hL
  let hrad := L.gQ0 one_ne_zero hL
  refine ⟨K.aNl hlin hrad, SimplicialComplex.cU2 hK hlin hrad,
    K.coL hlin hrad hne, ?_⟩
  exact hf.dh9 L hL
end Geometry
namespace Homeomorph
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
theorem f8.rDx {s : Set E} {t : Set F}
    {e : s ≃ₜ t} (he : e.f8) (hne : s.Nonempty)
    (L : E →ₗ[ℝ] ℝ) (M : F →ₗ[ℝ] ℝ)
    (hL : ∀ x ∈ s, L x = 1) (hM : ∀ y ∈ t, M y = 1) :
    ∃ H : convexJoin ℝ {0} s ≃ₜ convexJoin ℝ {0} t, H.f8 ∧
      ∀ (y : s) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1),
        (H ⟨r • (y : E), (aTU s _).mpr
          ⟨y, y.property, r, hr, rfl⟩⟩ : F) = r • (e y : F) := by
  obtain ⟨f, hf, hef⟩ := he
  have hfm : MapsTo f s t := fun x hx => by
    rw [← hef ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  have hfi : InjOn f s := by
    intro x hx y hy hxy
    have hexy : e ⟨x, hx⟩ = e ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [hef] using hxy
    exact congrArg Subtype.val (e.injective hexy)
  have hft : f '' s = t := by
    apply Subset.antisymm (image_subset_iff.mpr hfm)
    intro y hy
    exact ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property,
      (hef _).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩))⟩
  have hF := hf.dh9 hne L hL
  have hFi := L.acI1 M hL (fun x hx => hM _ (hfm hx)) hfi
  have him : L.dh9 f '' convexJoin ℝ {0} s = convexJoin ℝ {0} t := by
    rw [L.acI0 f hL, hft]
  obtain ⟨G, ⟨g, hg, hGg⟩, hG⟩ := hF.akI hFi
  let H := G.trans (Homeomorph.setCongr him)
  refine ⟨H, ⟨g, hg, hGg⟩, ?_⟩
  intro y r hr
  change (G _ : F) = _
  rw [hG, L.gdK f (hL y y.property), ← hef]
end Homeomorph
end
section
open Set unitInterval
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qt E]
theorem rgy (K : SimplicialComplex ℝ E)
    {a b : E} (hab : a ≠ b) (u6 : {a, b} ∈ K.faces) :
    ∃ (J : SimplicialComplex ℝ E) (l : E →ᴬ[ℝ] ℝ),
      J.faces.Finite ∧ J ≤ K ∧ J.space = segment ℝ a b ∧
      l a = 0 ∧ l b = 1 ∧
      (∀ t : ℝ, l (AffineMap.lineMap a b t) = t) ∧
      MapsTo l J.space (Icc 0 1) ∧
      ∀ x ∈ J.space, AffineMap.lineMap a b (l x) = x := by
  classical
  let A : Finset K.faces := {⟨{a, b}, u6⟩}
  let J := K.bD0 A
  have n8 : {a, b} ∈ J.faces := by
    apply (K.dYi A _).mpr
    exact ⟨by simp, ⟨{a, b}, u6⟩, Finset.mem_singleton_self _, Finset.Subset.refl _⟩
  have oD : J.space = segment ℝ a b := by
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx
      obtain ⟨_, t, ht, hst⟩ := (K.dYi A s).mp hs
      have ht' : t = ⟨{a, b}, u6⟩ := Finset.mem_singleton.mp ht
      subst t
      have hx' := convexHull_mono (show (s : Set E) ⊆ ({a, b} : Finset E) from hst) hxs
      simpa only [Finset.coe_pair, convexHull_pair] using hx'
    · intro hx
      apply J.convexHull_subset_space n8
      simpa only [Finset.coe_pair, convexHull_pair] using hx
  obtain ⟨l, hl⟩ := (K.indep u6).eBT
    (fun x : E => if x = a then (0 : ℝ) else 1)
  have hla : l a = 0 := by simpa using hl (show a ∈ ({a, b} : Finset E) by simp)
  have hlb : l b = 1 := by simpa [hab.symm] using hl (show b ∈ ({a, b} : Finset E) by simp)
  have w8 (t : ℝ) : l (AffineMap.lineMap a b t) = t := by
    change l.toAffineMap (AffineMap.lineMap a b t) = t
    rw [AffineMap.apply_lineMap]
    change AffineMap.lineMap (l a) (l b) t = t
    rw [hla, hlb]
    simp [AffineMap.lineMap_apply]
  have u7 (x : E) (hx : x ∈ J.space) :
      ∃ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap a b t = x := by
    rw [oD, segment_eq_image_lineMap] at hx
    exact hx
  refine ⟨J, l, K.egU A, K.dJE A,
    oD, hla, hlb, w8, ?_, ?_⟩
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := u7 x hx
    simpa only [w8] using ht
  · intro x hx
    obtain ⟨t, _, rfl⟩ := u7 x hx
    rw [w8]
theorem acIr
    {X V ι : Type*} [Qd X]
    [Qa V] [Qc ℝ V]
    {e : ι → Qb X V}
    (K : SimplicialComplex ℝ E) {a b : E}
    (hab : a ≠ b) (u6 : {a, b} ∈ K.faces)
    (H : C(I × I, X)) {q : ℝ → X}
    (hq : e5 e q (Icc 0 1))
    (hH1 : ∀ s : I, H (1, s) = q s) :
    ∃ (J : SimplicialComplex ℝ E) (l : E →ᴬ[ℝ] ℝ) (G : C(I × J.space, X)),
      J.faces.Finite ∧ J ≤ K ∧ J.space = segment ℝ a b ∧
      l a = 0 ∧ l b = 1 ∧
      (∀ t : ℝ, l (AffineMap.lineMap a b t) = t) ∧
      MapsTo l J.space (Icc 0 1) ∧
      (∀ x ∈ J.space, AffineMap.lineMap a b (l x) = x) ∧
      (∀ (t : I) (x : J.space) (s : I),
        (x : E) = AffineMap.lineMap a b (s : ℝ) → G (t, x) = H (t, s)) ∧
      (∀ f : E → X, (∀ s : I, H (0, s) = f (AffineMap.lineMap a b (s : ℝ))) →
        ∀ x : J.space, G (0, x) = f x) ∧
      (∀ x : J.space, G (1, x) = q (l x)) ∧
      e5 e (q ∘ l) J.space := by
  obtain ⟨J, l, hJ, hJK, oD, hla, hlb, w8, hmap, hinv⟩ :=
    K.rgy hab u6
  let p : C(I × J.space, I × I) :=
    ⟨fun z => (z.1, ⟨l z.2, hmap z.2.property⟩),
      continuous_fst.prodMk
        ((l.continuous.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩
  let G := H.comp p
  refine ⟨J, l, G, hJ, hJK, oD, hla, hlb, w8, hmap, hinv, ?_, ?_, ?_, ?_⟩
  · intro t x s hxs
    have heq : (⟨l x, hmap x.property⟩ : I) = s := by
      apply Subtype.ext
      change l x = (s : ℝ)
      rw [hxs, w8]
    change H (t, ⟨l x, hmap x.property⟩) = H (t, s)
    rw [heq]
  · intro f hf x
    change H (0, ⟨l x, hmap x.property⟩) = f x
    rw [hf, hinv x x.property]
  · intro x
    exact hH1 ⟨l x, hmap x.property⟩
  · exact hq.afH J hJ
      ⟨J, hJ, rfl, J.wY l⟩ hmap
end Geometry.SimplicialComplex
end
section
open Set
namespace Polygon
theorem nkA {n : ℕ}
    (P : Polygon (ℝ × ℝ) (n + 3)) (hP : P.vH) (hinj : Function.Injective P)
    (oq : c8 (ℝ × ℝ) (closure P.inside) (P.boundary ℝ))
    (T : Polygon (ℝ × ℝ) 3) (hT : AffineIndependent ℝ T) :
    ∃ e : closure P.inside ≃ₜ convexHull ℝ (range T), e.f8 ∧
      (∀ x : closure P.inside, (x : ℝ × ℝ) ∈ P.boundary ℝ ↔
        (e x : ℝ × ℝ) ∈ frontier (convexHull ℝ (range T))) ∧
      (∀ (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1)
        (hx : AffineMap.lineMap (P (Fin.last (n + 2))) (P 0) t ∈ closure P.inside),
        (e ⟨AffineMap.lineMap (P (Fin.last (n + 2))) (P 0) t, hx⟩ : ℝ × ℝ) =
          AffineMap.lineMap (T 2) (T 0) t) := by
  obtain ⟨eb, heb, hb⟩ := P.gVK hP hinj T hT
  obtain ⟨e, cdb, he, hi⟩ :=
    oq.exists_extension (T.dgr hT) eb heb
  refine ⟨e, cdb, hi, ?_⟩
  intro t ht hx
  have hxb : AffineMap.lineMap (P (Fin.last (n + 2))) (P 0) t ∈ P.boundary ℝ := by
    apply mem_iUnion.mpr
    refine ⟨Fin.last (n + 2), t, ht, ?_⟩
    simp only [finRotate_last]
  exact (congrArg (fun z : convexHull ℝ (range T) => (z : ℝ × ℝ)) (he ⟨_, hxb⟩)).trans
    (hb t ht hxb)
end Polygon
end
section
open Set AffineMap
namespace Polygon
variable {E : Type*} [Qa E] [Qc ℝ E] {n : ℕ}
theorem rJn
    (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (t : Fin (n + 3) → ℝ)
    (ht : ∀ i, t i ∈ Icc (0 : ℝ) 1) (i : Fin (n + 3)) :
    segment ℝ (P (finRotate (n + 3) i)) (P.atc t i) ∩
      segment ℝ (P (finRotate (n + 3) i)) (P.atc t (finRotate (n + 3) i)) =
        {P (finRotate (n + 3) i)} := by
  have hleft : segment ℝ (P (finRotate (n + 3) i)) (P.atc t i) ⊆
      P.edgeSet ℝ i := by
    change segment ℝ (P (finRotate (n + 3) i)) (P.atc t i) ⊆
      affineSegment ℝ (P i) (P (finRotate (n + 3) i))
    rw [affineSegment_eq_segment]
    exact (convex_segment (𝕜 := ℝ) (P i) (P (finRotate (n + 3) i))).segment_subset
      (right_mem_segment ℝ (P i) (P (finRotate (n + 3) i)))
      (lineMap_mem_segment ℝ (P i) (P (finRotate (n + 3) i)) (ht i))
  have hright :
      segment ℝ (P (finRotate (n + 3) i)) (P.atc t (finRotate (n + 3) i)) ⊆
        P.edgeSet ℝ (finRotate (n + 3) i) := by
    change segment ℝ (P (finRotate (n + 3) i)) (P.atc t (finRotate (n + 3) i)) ⊆
      affineSegment ℝ (P (finRotate (n + 3) i))
        (P (finRotate (n + 3) (finRotate (n + 3) i)))
    rw [affineSegment_eq_segment]
    exact (convex_segment (𝕜 := ℝ) (P (finRotate (n + 3) i))
      (P (finRotate (n + 3) (finRotate (n + 3) i)))).segment_subset
      (left_mem_segment ℝ (P (finRotate (n + 3) i))
        (P (finRotate (n + 3) (finRotate (n + 3) i))))
      (lineMap_mem_segment ℝ (P (finRotate (n + 3) i))
        (P (finRotate (n + 3) (finRotate (n + 3) i))) (ht (finRotate (n + 3) i)))
  apply Subset.antisymm
  · exact (inter_subset_inter hleft hright).trans (P.i4F hP hinj i).subset
  · rintro x rfl
    exact ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩
theorem abPV
    (P : Polygon E (n + 3)) (hP : P.vH)
    (hinj : Function.Injective P) (t : Fin (n + 3) → ℝ)
    (ht : ∀ i, t i ∈ Ioo (0 : ℝ) 1) (i : Fin (n + 3))
    (agu : P (finRotate (n + 3) i) = 0) :
    NormedSpace.normalize (P.atc t i) ≠
      NormedSpace.normalize (P.atc t (finRotate (n + 3) i)) := by
  have hnonzero (k : Fin (n + 3)) : P.atc t k ≠ 0 := by
    intro h
    exact P.kuV hP hinj t (ht k)
      ⟨finRotate (n + 3) i, agu.trans h.symm⟩
  apply NormedSpace.njv (hnonzero i)
    (hnonzero (finRotate (n + 3) i))
  have hinter := P.rJn hP hinj t
    (fun k => ⟨(ht k).1.le, (ht k).2.le⟩) i
  rw [agu] at hinter
  exact hinter.subset
end Polygon
end
section
open Set Geometry
namespace Polygon
theorem d7h {n : ℕ} (P : Polygon (ℝ × ℝ) (n + 3))
    (hP : P.vH) (hinj : Function.Injective P) :
    ∃ K : SimplicialComplex ℝ (ℝ × ℝ), P.e5U K := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact P.acVz hP hinj
    | succ N =>
      obtain ⟨a, b, hab, hba, hab', hd⟩ := P.rI0 hP hinj
      obtain ⟨m, n, e, hm, hn, he, ha, hb⟩ :=
        Fin.rHo a b hab hba hab'
      let u : Fin (m + 2) → ℝ × ℝ := fun i => P (e (i.castAdd (n + 2)))
      let v : Fin (n + 2) → ℝ × ℝ := fun i => P (e (Fin.natAdd (m + 2) i))
      have hfun : Fin.append u v = P ∘ e := by
        funext i
        induction i using Fin.addCases <;>
          simp only [Fin.append_left, Fin.append_right] <;> rfl
      have am5 : mk (Fin.append u v) = P.reindex e := congrArg mk hfun
      have hs : (mk (Fin.append u v)).vH := by
        rw [am5]
        exact P.nk6 hP e he
      have hi : Function.Injective (Fin.append u v) := by
        rw [hfun]
        exact hinj.comp e.injective
      have hua : u 0 = P a := congrArg P ha
      have hvb : v 0 = P b := congrArg P hb
      have hdiagonal : openSegment ℝ (u 0) (v 0) ⊆ (mk (Fin.append u v)).inside := by
        rw [hua, hvb, am5, P.nk8 e he]
        exact hd
      have ahd : segment ℝ (u 0) (v 0) ∩ (mk (Fin.append u v)).boundary ℝ ⊆
          {u 0, v 0} := by
        rintro x ⟨hx, hxb⟩
        rw [← insert_endpoints_openSegment] at hx
        rcases hx with rfl | rfl | hx
        · simp
        · simp
        · exact ((hdiagonal hx).1 hxb).elim
      obtain ⟨hsQ, hsR⟩ := i4p u v hs hi ahd
      obtain ⟨hiQ, hiR⟩ := g0j u v hi
      obtain ⟨C, hC⟩ := ih m (by omega) (mk (Fin.snoc u (v 0))) hsQ hiQ
      obtain ⟨D, hD⟩ := ih n (by omega) (mk (Fin.snoc v (u 0))) hsR hiR
      obtain ⟨K, hK⟩ := acVe u v hs hi hdiagonal C D hC hD
      rw [am5] at hK
      exact ⟨K, hK.acVu e he⟩
end Polygon
end
section
open Set Geometry
namespace aKz
def domain (β : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 1 ∧ p.2 ∈ Icc 0 (β * p.1)}
theorem acT9 (β : ℝ) : Convex ℝ (domain β) := by
  let X := LinearMap.fst ℝ ℝ ℝ
  let Y := LinearMap.snd ℝ ℝ ℝ
  have h := ((convex_Icc (0 : ℝ) 1).linear_preimage X).inter
    (((convex_Ici (0 : ℝ)).linear_preimage Y).inter
      ((convex_Iic (0 : ℝ)).linear_preimage (Y - β • X)))
  have hset : domain β = X ⁻¹' Icc 0 1 ∩
      (Y ⁻¹' Ici 0 ∩ (Y - β • X) ⁻¹' Iic 0) := by
    ext p
    change (p.1 ∈ Icc 0 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ β * p.1) ↔
      (p.1 ∈ Icc 0 1 ∧ 0 ≤ p.2 ∧ p.2 - β * p.1 ≤ 0)
    rw [sub_nonpos]
  rw [hset]
  exact h
theorem njZ {β : ℝ} (hβ : 0 < β) :
    domain β = convexHull ℝ (range ![((0, 0) : ℝ × ℝ), (1, 0), (1, β)]) := by
  apply Subset.antisymm
  · intro p hp
    have hfrac : p.2 / β ≤ p.1 := (div_le_iff₀ hβ).mpr (by
      simpa only [mul_comm] using hp.2.2)
    apply mem_convexHull_of_exists_fintype
      ![1 - p.1, p.1 - p.2 / β, p.2 / β] ![((0, 0) : ℝ × ℝ), (1, 0), (1, β)]
    · intro i
      fin_cases i
      · exact sub_nonneg.mpr hp.1.2
      · exact sub_nonneg.mpr hfrac
      · exact div_nonneg hp.2.1 hβ.le
    · simp [Fin.sum_univ_succ]
    · exact mem_range_self
    · apply Prod.ext
      · simp [Fin.sum_univ_succ]
      · simpa [Fin.sum_univ_succ] using (div_mul_cancel₀ p.2 hβ.ne')
  · apply convexHull_min ?_ (acT9 β)
    rintro p ⟨i, rfl⟩
    fin_cases i <;> simp [domain, hβ.le]
theorem nj0 {β : ℝ} (hβ : 0 < β) :
    ∃ K : SimplicialComplex ℝ (ℝ × ℝ), K.faces.Finite ∧ K.space = domain β := by
  classical
  have hc : Qj (domain β) := by
    rw [njZ hβ]
    exact (finite_range _).isCompact_convexHull ℝ
  let X := (LinearMap.fst ℝ ℝ ℝ).toAffineMap
  let Y := (LinearMap.snd ℝ ℝ ℝ).toAffineMap
  let C : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ (ℝ × ℝ) 1
  apply hc.b3f {-X, X - C, -Y, Y - β • X}
  ext p
  simp only [domain, mem_ofPred_eq, mem_Icc, Finset.mem_insert,
    Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  change ((0 ≤ p.1 ∧ p.1 ≤ 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ β * p.1) ↔
    (-p.1 ≤ 0 ∧ p.1 - 1 ≤ 0 ∧ -p.2 ≤ 0 ∧ p.2 - β * p.1 ≤ 0)
  simp only [neg_nonpos, sub_nonpos]
  tauto
end aKz
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E]
theorem rJP (K : SimplicialComplex ℝ (E × ℝ))
    (hK : K.faces.Finite) {B : Set E} {lower upper : E → ℝ}
    (oD : K.space = {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)})
    (c : ℝ) :
    ∃ H : {x : E | x ∈ B ∧ c ∈ Icc (lower x) (upper x)} ≃ₜ
        (K.space ∩ {p : E × ℝ | p.2 = c} : Set (E × ℝ)),
      H.f8 ∧ ∀ x, (H x : E × ℝ) = ((x : E), c) := by
  let A : (E × ℝ) →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ E ℝ).toAffineMap
  obtain ⟨J, hJ, hJs⟩ := K.co9 hK A c
  have r8 : fF (Prod.fst : E × ℝ → E) J.space :=
    ⟨J, hJ, rfl, J.wY
      (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap⟩
  have hinj : InjOn (Prod.fst : E × ℝ → E) J.space := by
    intro p hp q hq hpq
    have hp' : p ∈ K.space ∩ {p : E × ℝ | p.2 = c} := hJs ▸ hp
    have hq' : q ∈ K.space ∩ {p : E × ℝ | p.2 = c} := hJs ▸ hq
    exact Prod.ext hpq (hp'.2.trans hq'.2.symm)
  have himage : Prod.fst '' J.space = {x : E | x ∈ B ∧ c ∈ Icc (lower x) (upper x)} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : p ∈ K.space ∩ {p : E × ℝ | p.2 = c} := hJs ▸ hp
      have hpB : p ∈ {p : E × ℝ | p.1 ∈ B ∧ p.2 ∈ Icc (lower p.1) (upper p.1)} :=
        oD ▸ hp'.1
      exact ⟨hpB.1, hp'.2 ▸ hpB.2⟩
    · intro hx
      refine ⟨(x, c), ?_, rfl⟩
      rw [hJs, oD]
      exact ⟨hx, rfl⟩
  obtain ⟨e, he, heval⟩ := r8.akI hinj
  let H := (Homeomorph.setCongr himage.symm).trans
    (e.symm.trans (Homeomorph.setCongr hJs))
  refine ⟨H, he.symm.setCongr himage hJs, fun x => ?_⟩
  apply Prod.ext
  · change ((e.symm ⟨x, himage.symm ▸ x.property⟩ : E × ℝ).1) = (x : E)
    have h := heval (e.symm ⟨x, himage.symm ▸ x.property⟩)
    simpa only [e.apply_symm_apply] using h.symm
  · exact (H x).property.2
end Geometry.SimplicialComplex
end
section
open Set
namespace Geometry
variable {E F G X ι : Type*}
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
  [Qa G] [Qc ℝ G] [FiniteDimensional ℝ G]
  [Qd X]
theorem e5.gRy
    {e : ι → Qb X F} {f : E → X} {S : Set E}
    (hf : e5 e f S) (hinj : InjOn f S)
    (c : Qb X F)
    (lV : ∀ i, c.symm.trans (e i) ∈ jz F)
    {g : G → F} {q : G → E} {U : Set G}
    (hg : k7 g U) (hq : Qi q U)
    (hqS : MapsTo q U S) (hgt : MapsTo g U c.target)
    (heq : ∀ y ∈ U, f (q y) = c.symm (g y)) :
    k7 q U := by
  intro x hx
  obtain ⟨i, J, O, hJ, hJS, hO, xQ, hOJ, hfJ, aae⟩ :=
    hf.coordinates ⟨q x, hqS hx⟩
  let qS : U → S := fun y => ⟨q y, hqS y.property⟩
  have nbQ : Qr qS := hq.domRestrict.subtype_mk _
  let V : Set G := (Subtype.val : U → G) '' (qS ⁻¹' O)
  have hV : IsOpen V := hg.isOpen.isOpenMap_subtype_val _ (hO.preimage nbQ)
  have hxV : x ∈ V := ⟨⟨x, hx⟩, xQ, rfl⟩
  have hVU : V ⊆ U := by rintro _ ⟨y, _, rfl⟩; exact y.property
  have hqJ : MapsTo q V J.space := by
    rintro y ⟨z, hz, rfl⟩
    exact hOJ ⟨qS z, hz, rfl⟩
  have hfinj : InjOn ((e i) ∘ f) J.space := by
    intro y hy z hz h
    exact hinj (hJS hy) (hJS hz) ((e i).injOn (hfJ hy) (hfJ hz) h)
  obtain ⟨b, hb, atC⟩ := aae.akI hfinj
  obtain ⟨r, hr, aDn⟩ := hb.symm
  have cAE (y : E) (hy : y ∈ J.space) : r (e i (f y)) = y := by
    have h := aDn (b ⟨y, hy⟩)
    rw [b.symm_apply_apply] at h
    simpa only [atC, Function.comp_apply] using h.symm
  have apo := ((aTW F (c.symm.trans (e i))).mp
    (lV i)).1
  have hsub : V ⊆ U ∩ g ⁻¹' (c.symm.trans (e i)).source := by
    intro y hy
    refine ⟨hVU hy, hgt (hVU hy), ?_⟩
    change c.symm (g y) ∈ (e i).source
    rw [← heq y (hVU hy)]
    exact hfJ (hqJ hy)
  have hlocal := (apo.comp hg).mono hV hsub
  obtain ⟨K, hK, hxK, hKV, hmap⟩ := hlocal x hxV
  have acWU : MapsTo ((c.symm.trans (e i)) ∘ g) K.space
      (((e i) ∘ f) '' J.space) := by
    intro y hy
    refine ⟨q y, hqJ (hKV hy), ?_⟩
    change e i (f (q y)) = e i (c.symm (g y))
    rw [heq y (hVU (hKV hy))]
  have hqK := hr.comp (hmap.afb hK) acWU
  have fPC : fF q K.space := hqK.congr (by
    intro y hy
    change r (e i (c.symm (g y))) = q y
    rw [← heq y (hVU (hKV hy))]
    exact cAE (q y) (hqJ (hKV hy)))
  obtain ⟨R, hR, hRs, hqR⟩ := fPC
  exact ⟨R, hR, hRs.symm ▸ hxK, hRs.subset.trans (hKV.trans hVU), hqR⟩
end Geometry
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
theorem bwJ (K : SimplicialComplex ℝ E)
    (J : SimplicialComplex ℝ F) (hK : K.faces.Finite) (hJ : J.faces.Finite) :
    ∃ L : SimplicialComplex ℝ (E × F), L.faces.Finite ∧ L.space = K.space ×ˢ J.space ∧
      ∀ q ∈ L.faces, ∃ s ∈ K.faces, ∃ t ∈ J.faces,
        convexHull ℝ (q : Set (E × F)) ⊆
          convexHull ℝ (s : Set E) ×ˢ convexHull ℝ (t : Set F) := by
  classical
  let : Fintype K.faces := hK.fintype
  let : Fintype J.faces := hJ.fintype
  let π₁ : E × F →ᵃ[ℝ] E := (LinearMap.fst ℝ E F).toAffineMap
  let π₂ : E × F →ᵃ[ℝ] F := (LinearMap.snd ℝ E F).toAffineMap
  have hcell (i : K.faces × J.faces) :
      ∃ L : SimplicialComplex ℝ (E × F), L.faces.Finite ∧
        L.space = convexHull ℝ (i.1.val : Set E) ×ˢ convexHull ℝ (i.2.val : Set F) := by
    obtain ⟨H₁, hH₁⟩ := i.1.val.cLO (K.indep i.1.property)
    obtain ⟨H₂, hH₂⟩ := i.2.val.cLO (J.indep i.2.property)
    let H := H₁.image (fun a => a.comp π₁) ∪ H₂.image (fun a => a.comp π₂)
    have hrep : convexHull ℝ (i.1.val : Set E) ×ˢ convexHull ℝ (i.2.val : Set F) =
        {x | ∀ a ∈ H, a x ≤ 0} := by
      rw [hH₁, hH₂]
      ext x
      change ((∀ a ∈ H₁, a x.1 ≤ 0) ∧ (∀ a ∈ H₂, a x.2 ≤ 0)) ↔ _
      constructor
      · rintro ⟨hx, hy⟩ a ha
        rcases Finset.mem_union.mp ha with ha | ha
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
          exact hx b hb
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
          exact hy b hb
      · intro hx
        exact ⟨fun a ha => hx (a.comp π₁)
          (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩)),
          fun a ha => hx (a.comp π₂)
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))⟩
    exact ((i.1.val.finite_toSet.isCompact_convexHull ℝ).prod
      (i.2.val.finite_toSet.isCompact_convexHull ℝ)).b3f
      H hrep
  choose C hC oD using hcell
  obtain ⟨L, hL, hLs, q7⟩ := bcW C hC
  refine ⟨L, hL, hLs.trans ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      rw [oD i] at hi
      exact ⟨K.convexHull_subset_space i.1.property hi.1,
        J.convexHull_subset_space i.2.property hi.2⟩
    · intro hx
      obtain ⟨s, hs, hxs⟩ := mem_space_iff.mp hx.1
      obtain ⟨t, ht, hxt⟩ := mem_space_iff.mp hx.2
      refine mem_iUnion.mpr ⟨(⟨s, hs⟩, ⟨t, ht⟩), ?_⟩
      rw [oD]
      exact ⟨hxs, hxt⟩
  · intro q hq
    obtain ⟨i, r, hr, hqr⟩ := q7 q hq
    refine ⟨i.1.val, i.1.property, i.2.val, i.2.property, ?_⟩
    exact (hqr.trans ((C i).convexHull_subset_space hr)).trans (oD i).subset
end Geometry.SimplicialComplex
end
section
open Set
namespace IsLocalHomeomorphOn
variable {X Y : Type*} [Qd X] [Qd Y]
theorem rNr {f g : X → Y} {U V : Set X}
    (hf : Qs f U) (hg : Qs g V)
    (hU : IsOpen U) (hV : IsOpen V) (heq : EqOn f g (U ∩ V)) :
    ∃ F : X → Y, Qs F (U ∪ V) ∧
      EqOn F f U ∧ EqOn F g V := by
  classical
  let F : X → Y := fun x => if x ∈ U then f x else g x
  have hFf : EqOn F f U := fun x hx => by simp only [F, if_pos hx]
  have hFg : EqOn F g V := by
    intro x hx
    by_cases hxU : x ∈ U
    · exact (hFf hxU).trans (heq ⟨hxU, hx⟩)
    · simp only [F, if_neg hxU]
  refine ⟨F, IsLocalHomeomorphOn.mk F (U ∪ V) ?_, hFf, hFg⟩
  intro x hx
  rcases hx with hx | hx
  · obtain ⟨e, hxe, he⟩ := hf x hx
    refine ⟨e.restr U, ⟨hxe, hU.interior_eq.symm ▸ hx⟩, ?_⟩
    intro y hy
    exact (hFf (interior_subset hy.2)).trans (congrFun he y)
  · obtain ⟨e, hxe, he⟩ := hg x hx
    refine ⟨e.restr V, ⟨hxe, hV.interior_eq.symm ▸ hx⟩, ?_⟩
    intro y hy
    exact (hFg (interior_subset hy.2)).trans (congrFun he y)
theorem prod_id {Z : Type*} [Qd Z] {f : X → Y} {U : Set X}
    (hf : Qs f U) :
    Qs (fun z : X × Z => (f z.1, z.2)) (U ×ˢ univ) := by
  intro z hz
  obtain ⟨e, hze, he⟩ := hf z.1 hz.1
  refine ⟨e.prod (OpenPartialHomeomorph.refl Z), ⟨hze, mem_univ _⟩, ?_⟩
  funext p
  exact Prod.ext (congrFun he p.1) rfl
end IsLocalHomeomorphOn
namespace aPj
theorem ac2n {X Y : Type*}
    [Qd X] [Qd Y]
    (U K : Set X) (hU : IsOpen U) (delta : ℝ) (hd : 0 < delta) (hd1 : delta ≤ 1)
    (h : X × ℝ → Y × ℝ) (g : X → Y)
    (hh : IsLocalHomeomorphOn h (univ ×ˢ Ioo (-delta) delta))
    (hg : Qs g U)
    (ju : MapsTo h (univ ×ˢ Ioo (-delta) delta) (univ ×ˢ Ioo (-1) 1))
    (hprod : EqOn h (fun z => (g z.1, z.2)) (U ×ˢ Ioo (-delta) delta))
    (w : X → ℝ) (hc : Qr w) (hw : ∀ x, w x ∈ Icc 0 1)
    (hout : ∀ x, x ∉ U → w x = 0) (lP : ∀ x ∈ K, w x = 1) :
    ∃ F B : X × ℝ → Y × ℝ,
      Qs F (univ ×ˢ Ioo (-1) 1) ∧
      MapsTo F (univ ×ˢ Ioo (-1) 1) (univ ×ˢ Ioo (-1) 1) ∧
      EqOn F (fun z => (g z.1, z.2)) (K ×ˢ Ioo (-1) 1) ∧
      F = B ∘ homeomorph delta hd w (fun x => (hw x).1) hc ∧
      EqOn B h (univ ×ˢ Ioo (-delta) delta) ∧
      EqOn B (fun z => (g z.1, z.2)) (U ×ˢ Ioo (-1) 1) ∧
      MapsTo (homeomorph delta hd w (fun x => (hw x).1) hc)
        (univ ×ˢ Ioo (-1) 1)
        ((univ ×ˢ Ioo (-delta) delta) ∪ (U ×ˢ Ioo (-1) 1)) := by
  let T : Set (X × ℝ) := univ ×ˢ Ioo (-delta) delta
  let P : Set (X × ℝ) := U ×ˢ Ioo (-1) 1
  let V : Set (X × ℝ) := univ ×ˢ Ioo (-1) 1
  let G : X × ℝ → Y × ℝ := fun z => (g z.1, z.2)
  have hG : Qs G P :=
    hg.prod_id.mono (fun _ hz => ⟨hz.1, mem_univ _⟩)
  have heq : EqOn h G (T ∩ P) := fun _ hz => hprod ⟨hz.2.1, hz.1.2⟩
  obtain ⟨F, hF, hFh, hFG⟩ := hh.rNr hG
    (isOpen_univ.prod isOpen_Ioo) (hU.prod isOpen_Ioo) heq
  let C := homeomorph delta hd w (fun x => (hw x).1) hc
  have hCV : MapsTo C V (T ∪ P) := by
    intro z hz
    by_cases hzU : z.1 ∈ U
    · exact Or.inr ⟨hzU, ac2U hd hd1 (hw z.1).1 (hw z.1).2 hz.2⟩
    · apply Or.inl
      refine ⟨mem_univ _, ?_⟩
      change value delta (w z.1) z.2 ∈ Ioo (-delta) delta
      rw [hout z.1 hzU, iPB]
      constructor <;> nlinarith [mul_pos hd (show 0 < z.2 + 1 by linarith [hz.2.1]),
        mul_pos hd (show 0 < 1 - z.2 by linarith [hz.2.2])]
  have hFV : MapsTo F (T ∪ P) (univ ×ˢ Ioo (-1) 1) := by
    intro z hz
    rcases hz with hz | hz
    · rw [hFh hz]
      exact ju hz
    · rw [hFG hz]
      exact ⟨mem_univ _, hz.2⟩
  refine ⟨F ∘ C, F, hF.comp C.isLocalHomeomorph.isLocalHomeomorphOn hCV,
    fun _ hz => hFV (hCV hz), ?_, rfl, hFh, hFG, hCV⟩
  intro z hz
  have hzU : z.1 ∈ U := by
    by_contra hn
    have he := (hout z.1 hn).symm.trans (lP z.1 hz.1)
    norm_num at he
  have hCz : C z = z := by
    apply Prod.ext
    · rfl
    · change value delta (w z.1) z.2 = z.2
      rw [lP z.1 hz.1]
      exact c4r ⟨hz.2.1.le, hz.2.2.le⟩
  change F (C z) = G z
  rw [hCz]
  exact hFG ⟨hzU, hz.2⟩
end aPj
end
section
open Set
theorem IsPreconnected.e0n {X : Type*}
    [Qd X] {S U : Set X} (hS : IsPreconnected S)
    (hU : IsOpen U) (hdis : Disjoint (frontier U) S) :
    S ⊆ U ∨ S ⊆ (closure U)ᶜ := by
  by_cases nZ : (S ∩ U).Nonempty
  · exact Or.inl (hS.aTT hU hdis nZ)
  · right
    intro x hx hxc
    have hxn : x ∉ U := fun hxU => nZ ⟨x, hx, hxU⟩
    have hxf : x ∈ frontier U := ⟨hxc, fun hi => hxn (interior_subset hi)⟩
    exact Set.disjoint_left.mp hdis hxf hx
namespace Set
variable {E X : Type*} [Qa E] [Qc ℝ E]
  [Qa X] [Qc ℝ X]
theorem c8.bnp {d q : Set X}
    (hd : c8 E d q) : IsConnected (d \ q) := by
  obtain ⟨_, C, _, hcv, hne, e, _, heb⟩ := hd
  let I : Set C := (Subtype.val : C → E) ⁻¹' interior C
  have e0o : (Subtype.val : C → E) '' I = interior C :=
    image_preimage_eq_of_subset (by simpa using (interior_subset : interior C ⊆ C))
  have ac4E : IsPreconnected I := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [e0o]
    exact hcv.interior.isPreconnected
  have hIne : I.Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨⟨y, interior_subset hy⟩, hy⟩
  let g : C → X := fun y => e.symm y
  have hg : Qr g := continuous_subtype_val.comp e.symm.continuous
  have hgI : g '' I = d \ q := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(e.symm y).property, ?_⟩
      intro hq
      have hf := (heb (e.symm y)).mp hq
      rw [e.apply_symm_apply] at hf
      exact hf.2 hy
    · rintro ⟨hxd, hxq⟩
      let z : d := ⟨x, hxd⟩
      refine ⟨e z, ?_, by simp [g, z]⟩
      by_contra hi
      exact hxq ((heb z).mpr ⟨subset_closure (e z).property, hi⟩)
  rw [← hgI]
  exact (show IsConnected I from ⟨hIne, ac4E⟩).image g hg.continuousOn
theorem kcD {Y : Type*}
    [Qd Y] {U V : Set Y} (hU : IsOpen U) (hV : IsOpen V)
    (hdis : Disjoint U V) : closure U ∩ closure V = frontier U ∩ frontier V := by
  apply Subset.antisymm
  · intro x hx
    refine ⟨⟨hx.1, ?_⟩, ⟨hx.2, ?_⟩⟩
    · intro hi
      exact Set.disjoint_left.mp (hdis.closure_right hU) (interior_subset hi) hx.2
    · intro hi
      exact Set.disjoint_left.mp (hdis.closure_left hV) hx.1 (interior_subset hi)
  · exact inter_subset_inter frontier_subset_closure frontier_subset_closure
private theorem nmG
    {Y : Type*} [Qd Y] {U V c d q : Set Y}
    (hU : IsOpen U) (hq : q ⊆ d) (hd : d ⊆ frontier U)
    (ctW : frontier V = c ∪ d) (hc : c \ q ⊆ (closure U)ᶜ) :
    Disjoint (frontier V) U := by
  apply Set.disjoint_left.mpr
  intro x hxf hxU
  have feW : x ∉ frontier U := by
    intro hf
    exact hf.2 (by rwa [hU.interior_eq])
  rw [ctW] at hxf
  rcases hxf with hxc | hxd
  · by_cases hxq : x ∈ q
    · exact feW (hd (hq hxq))
    · exact hc ⟨hxc, hxq⟩ (subset_closure hxU)
  · exact feW (hd hxd)
theorem abSx [FiniteDimensional ℝ X]
    {b c d q U V : Set X}
    (hb : c8 (ℝ × ℝ) b q)
    (hc : c8 (ℝ × ℝ) c q)
    (hbc : b ∩ c = q) (hbd : b ∩ d = q) (hcd : c ∩ d = q)
    (A : X →ᵃ[ℝ] ℝ) (v : X) (hv : 0 < A.linear v) {a : ℝ}
    (aiW : d ⊆ {x | A x = a})
    (hU : IsOpen U) (hV : IsOpen V)
    (hUb : Bornology.IsBounded U) (hVb : Bornology.IsBounded V)
    (hUc : IsConnected U) (hVc : IsConnected V)
    (hUf : frontier U = b ∪ d) (hVf : frontier V = c ∪ d) :
    closure U ∩ closure V = d ∨ U ⊆ V ∨ V ⊆ U := by
  have hqd : q ⊆ d := by rw [← hbd]; exact inter_subset_right
  have hdU : d ⊆ frontier U := by rw [hUf]; exact subset_union_right
  have hdV : d ⊆ frontier V := by rw [hVf]; exact subset_union_right
  have hbU : b ⊆ closure U := by
    exact (show b ⊆ frontier U by rw [hUf]; exact subset_union_left).trans
      frontier_subset_closure
  have hcV : c ⊆ closure V := by
    exact (show c ⊆ frontier V by rw [hVf]; exact subset_union_left).trans
      frontier_subset_closure
  have e4U : Disjoint (frontier V) (b \ q) := by
    apply Set.disjoint_left.mpr
    intro x hxf hxb
    rw [hVf] at hxf
    rcases hxf with hxc | hxd
    · exact hxb.2 (hbc ▸ And.intro hxb.1 hxc)
    · exact hxb.2 (hbd ▸ And.intro hxb.1 hxd)
  have ac4F : Disjoint (frontier U) (c \ q) := by
    apply Set.disjoint_left.mpr
    intro x hxf hxc
    rw [hUf] at hxf
    rcases hxf with hxb | hxd
    · exact hxc.2 (hbc ▸ And.intro hxb hxc.1)
    · exact hxc.2 (hcd ▸ And.intro hxc.1 hxd)
  have ac4G := hb.bnp.isPreconnected.e0n
    hV e4U
  have i0B := hc.bnp.isPreconnected.e0n
    hU ac4F
  rcases ac4G with efg | bLM
  · rcases i0B with hcin | cJf
    · have cW : frontier (U ∪ V) ⊆ {x | A x = a} := by
        intro x hxf
        have hxn : x ∉ U ∪ V := by
          intro hx
          exact hxf.2 (by rwa [(hU.union hV).interior_eq])
        have an3 : x ∈ closure U ∪ closure V := by
          rw [← closure_union]
          exact hxf.1
        apply aiW
        rcases an3 with hxU | hxV
        · have hx : x ∈ b ∪ d := hUf ▸
            (show x ∈ frontier U from ⟨hxU, fun hi => hxn (Or.inl (interior_subset hi))⟩)
          rcases hx with hxb | hxd
          · by_cases hxq : x ∈ q
            · exact hqd hxq
            · exact (hxn (Or.inr (efg ⟨hxb, hxq⟩))).elim
          · exact hxd
        · have hx : x ∈ c ∪ d := hVf ▸
            (show x ∈ frontier V from ⟨hxV, fun hi => hxn (Or.inr (interior_subset hi))⟩)
          rcases hx with hxc | hxd
          · by_cases hxq : x ∈ q
            · exact hqd hxq
            · exact (hxn (Or.inl (hcin ⟨hxc, hxq⟩))).elim
          · exact hxd
      have hempty := (hU.union hV).ac4H
        (hUb.union hVb) A v hv cW
      obtain ⟨x, hx⟩ := hUc.nonempty
      exact (Set.notMem_empty x (hempty ▸ Or.inl hx)).elim
    · right
      left
      apply hUc.isPreconnected.aTT hV
        (nmG hU hqd hdU hVf cJf)
      obtain ⟨x, hx⟩ := hb.bnp.nonempty
      exact (closure_inter_open_nonempty_iff hV).mp ⟨x, hbU hx.1, efg hx⟩
  · rcases i0B with hcin | cJf
    · right
      right
      apply hVc.isPreconnected.aTT hU
        (nmG hV hqd hdV hUf bLM)
      obtain ⟨x, hx⟩ := hc.bnp.nonempty
      exact (closure_inter_open_nonempty_iff hU).mp ⟨x, hcV hx.1, hcin hx⟩
    · left
      have kO := nmG hU hqd hdU hVf cJf
      have hdis : Disjoint U V := by
        apply Set.disjoint_left.mpr
        intro x hxU hxV
        have hsub := hUc.isPreconnected.aTT hV kO
          ⟨x, hxU, hxV⟩
        obtain ⟨y, hy⟩ := hb.bnp.nonempty
        exact bLM hy ((closure_mono hsub) (hbU hy.1))
      rw [kcD hU hV hdis, hUf, hVf]
      apply Subset.antisymm
      · intro x hx
        rcases hx.1 with hxb | hxd
        · rcases hx.2 with hxc | hxd
          · exact hqd (hbc ▸ And.intro hxb hxc)
          · exact hxd
        · exact hxd
      · intro x hx
        exact ⟨Or.inr hx, Or.inr hx⟩
end Set
end
section
open Set Geometry
namespace Geometry.SimplicialComplex
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
theorem n9.rN3
    {K : SimplicialComplex ℝ E} {f : E → F} (hf : K.n9 f)
    (hK : K.faces.Finite) (hcv : Convex ℝ K.space)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hinj : InjOn f K.space) {x : E} (hx : x ∈ interior K.space) :
    f x ∈ interior (f '' K.space) := by
  classical
  let L := hf.afc hinj
  have q7 : L.faces = (fun s : Finset E => s.image f) '' K.faces :=
    hf.aq0 hinj
  have oD : L.space = f '' K.space := hf.akX hinj
  have hcard : ∀ s ∈ K.faces, (s.image f).card = s.card := fun s hs =>
    Finset.card_image_of_injOn (hinj.mono (K.subset_space hs))
  have nmL : InjOn (fun s : Finset E => s.image f) K.faces := by
    intro s hs t ht he
    apply Finset.coe_injective
    apply (hinj.image_eq_image_iff (K.subset_space hs) (K.subset_space ht)).mp
    simpa only [Finset.coe_image] using congrArg (fun r : Finset F => (r : Set F)) he
  have hpure : ∀ s ∈ L.faces, ∃ t ∈ L.faces,
      s ⊆ t ∧ t.card = Module.finrank ℝ F + 1 := by
    intro s hs
    rw [q7] at hs
    obtain ⟨v, hv, rfl⟩ := hs
    obtain ⟨w, hw, hvw, dgL⟩ :=
      K.fxg hK hcv ⟨x, hx⟩ hv
    refine ⟨w.image f, q7 ▸ mem_image_of_mem _ hw,
      Finset.image_subset_image hvw, ?_⟩
    rw [hcard w hw, dgL, hdim]
  have hxL : f x ∈ L.space := oD ▸ mem_image_of_mem f (interior_subset hx)
  have akj := L.rN6
    (hf.apx hinj hK) hpure hxL
  rw [oD] at akj
  apply akj
  intro s hs hscard hxs
  rw [q7] at hs
  obtain ⟨v, hv, rfl⟩ := hs
  have hvcard : v.card = Module.finrank ℝ E := by
    rw [hcard v hv, ← hdim] at hscard
    exact hscard
  have hxv : x ∈ convexHull ℝ (v : Set E) := by
    rw [Finset.coe_image, ← hf.image_convexHull hv] at hxs
    obtain ⟨y, hyv, hyx⟩ := hxs
    have he := hinj (K.convexHull_subset_space hv hyv) (interior_subset hx) hyx
    exact he ▸ hyv
  obtain ⟨t, ht, u, hu, hvt, hvu, htcard, hucard, htu⟩ :=
    K.acXF hK hcv hv hvcard ⟨x, hxv, hx⟩
  refine ⟨t.image f, q7 ▸ mem_image_of_mem _ ht,
    u.image f, q7 ▸ mem_image_of_mem _ hu,
    Finset.image_subset_image hvt, Finset.image_subset_image hvu, ?_, ?_, ?_⟩
  · rw [hcard t ht, htcard, hdim]
  · rw [hcard u hu, hucard, hdim]
  · exact fun he => htu (nmL ht hu he)
end Geometry.SimplicialComplex
namespace Set
variable {E X : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa X] [Qc ℝ X]
  [FiniteDimensional ℝ X]
theorem c8.qZl
    {s b : Set X} (hs : c8 E s b)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ X) : s \ b ⊆ interior s := by
  obtain ⟨_, C, _, hcv, _, e, he, heb⟩ := hs
  obtain ⟨f, ⟨K, hK, hKC, hfK⟩, hfv⟩ := he.symm
  have hinj : InjOn f K.space := by
    intro x hx y hy hxy
    have h : e.symm ⟨x, hKC.subset hx⟩ = e.symm ⟨y, hKC.subset hy⟩ :=
      Subtype.ext ((hfv ⟨x, hKC.subset hx⟩).trans
        (hxy.trans (hfv ⟨y, hKC.subset hy⟩).symm))
    exact congrArg Subtype.val (e.symm.injective h)
  have himage : f '' K.space = s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hfv ⟨y, hKC.subset hy⟩ ▸ (e.symm ⟨y, hKC.subset hy⟩).property
    · intro hx
      refine ⟨e ⟨x, hx⟩, hKC.symm.subset (e ⟨x, hx⟩).property, ?_⟩
      rw [← hfv, e.symm_apply_apply]
  rintro x ⟨hxs, hxb⟩
  have hxC : (e ⟨x, hxs⟩ : E) ∈ interior C := by
    by_contra hnot
    exact hxb ((heb ⟨x, hxs⟩).mpr ⟨subset_closure (e ⟨x, hxs⟩).property, hnot⟩)
  have hcvK : Convex ℝ K.space := by rwa [hKC]
  have hxK : (e ⟨x, hxs⟩ : E) ∈ interior K.space := by rwa [hKC]
  have hfx : f (e ⟨x, hxs⟩) = x := (hfv _).symm.trans
    (congrArg Subtype.val (e.symm_apply_apply ⟨x, hxs⟩))
  have hout := hfK.rN3 hK hcvK hdim hinj hxK
  rw [himage, hfx] at hout
  exact hout
end Set
end
section
open Set Geometry
namespace Geometry
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
theorem fF.rN8
    {f : E → F} {S : Set E} (hf : fF f S)
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (hcont : Qi f L.space) (a : E →ᴬ[ℝ] F)
    (hoff : ∀ x ∈ L.space, x ∉ S → f x = a x) :
    fF f L.space := by
  classical
  obtain ⟨K, hK, rfl, hfK⟩ := hf
  let : Fintype K.faces := hK.fintype
  choose H hH using fun i : K.faces =>
    i.val.cLO (K.indep i.property)
  let ccW := Finset.univ.biUnion H
  let N := hL.toFinset.sup Finset.card
  have hN (s : Finset E) (hs : s ∈ L.faces) : s.card ≤ N + 1 :=
    (Finset.le_sup (hL.mem_toFinset.mpr hs)).trans (Nat.le_succ N)
  obtain ⟨R, hR, hRL, _, hRH⟩ :=
    L.bNi hL hN ccW
  refine ⟨R, hR, hRL.aaN, fun s hs => ?_⟩
  have hsne := R.nonempty_of_mem_faces hs
  let p := s.centroid ℝ id
  have hp : p ∈ convexHull ℝ (s : Set E) := s.centroid_mem_convexHull hsne
  by_cases hpK : p ∈ K.space
  · obtain ⟨t, ht, hpt⟩ := SimplicialComplex.mem_space_iff.mp hpK
    let i : K.faces := ⟨t, ht⟩
    have hsub : convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
      intro x hx
      have hptH : ∀ A ∈ H i, A p ≤ 0 := by rwa [hH i] at hpt
      rw [hH i]
      intro A hA
      have gfC : A ∈ ccW :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hA⟩
      have kH := (hRH A gfC s hs).imp
        (fun h z hz => h z (subset_convexHull ℝ _ hz))
        (fun h z hz => h z (subset_convexHull ℝ _ hz))
      exact s.fs8 hsne A kH (hptH A hA) x hx
    obtain ⟨b, hb⟩ := hfK t ht
    exact ⟨b, fun x hx => hb (hsub hx)⟩
  · refine ⟨a, fun x hx => ?_⟩
    have ahG : openSegment ℝ p x ⊆ K.spaceᶜ := by
      intro y hy hyK
      obtain ⟨t, ht, hyt⟩ := SimplicialComplex.mem_space_iff.mp hyK
      let i : K.faces := ⟨t, ht⟩
      have aSL : p ∉ convexHull ℝ (t : Set E) :=
        fun h => hpK (K.convexHull_subset_space ht h)
      have rOk : ¬ ∀ A ∈ H i, A p ≤ 0 := by rwa [hH i] at aSL
      push Not at rOk
      obtain ⟨A, hA, hAp⟩ := rOk
      have gfC : A ∈ ccW :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hA⟩
      have hAx : 0 ≤ A x := by
        rcases hRH A gfC s hs with atw | hnonneg
        · exact (not_le_of_gt hAp (atw p hp)).elim
        · exact hnonneg x hx
      have hyH : ∀ B ∈ H i, B y ≤ 0 := by rwa [hH i] at hyt
      have hAy := hyH A hA
      rw [openSegment_eq_image_lineMap] at hy
      obtain ⟨r, hr, rfl⟩ := hy
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring'] at hAy
      have mo := mul_pos (sub_pos.mpr hr.2) hAp
      have hnonneg := mul_nonneg hr.1.le hAx
      nlinarith
    have rOl : segment ℝ p x ⊆ L.space := by
      intro y hy
      rw [← hRL.aaN]
      exact R.convexHull_subset_space hs ((convex_convexHull ℝ _).segment_subset hp hx hy)
    have nT : EqOn f a (openSegment ℝ p x) := fun z hz =>
      hoff z (rOl (openSegment_subset_segment ℝ p x hz)) (ahG hz)
    exact nT.of_subset_closure (hcont.mono rOl) a.continuous.continuousOn
      (openSegment_subset_segment ℝ p x) segment_subset_closure_openSegment
      (right_mem_segment ℝ p x)
theorem fF.m3k
    {f : E → F} {S : Set E} (hf : fF f S)
    (hcont : Qr f) (a : E →ᴬ[ℝ] F)
    (hoff : ∀ x, x ∉ S → f x = a x)
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite) :
    fF f L.space :=
  hf.rN8 L hL hcont.continuousOn a
    (fun x _ hx => hoff x hx)
theorem fF.mXl
    {H : E ≃ₜ E} {S : Set E} (hH : fF (H : E → E) S)
    (hoff : ∀ x, x ∉ S → H x = x)
    (L : SimplicialComplex ℝ E) (hL : L.faces.Finite) :
    fF (H : E → E) L.space :=
  hH.m3k H.continuous
    (ContinuousAffineMap.id ℝ E) hoff L hL
end Geometry
namespace Homeomorph
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
  [FiniteDimensional ℝ F]
theorem mMC (H : E ≃ₜ F)
    (hH : ∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
      fF (H : E → F) K.space)
    (L : SimplicialComplex ℝ F) (hL : L.faces.Finite) :
    fF (H.symm : F → E) L.space := by
  have hcompact : Qj (H ⁻¹' L.space) :=
    H.isCompact_preimage.mpr (L.adC hL)
  obtain ⟨K, hK, gbe, _⟩ :=
    SimplicialComplex.a3s hcompact
      isOpen_univ (subset_univ _)
  have hinv : fF (H.symm : F → E) (H '' K.space) :=
    (hH K hK).inverse (fun x _ => H.symm_apply_apply x)
  apply hinv.restrict L hL
  intro y hy
  refine ⟨H.symm y, interior_subset (gbe ?_), H.apply_symm_apply y⟩
  change H (H.symm y) ∈ L.space
  rwa [H.apply_symm_apply]
end Homeomorph
namespace Set
variable {E F : Type*} [Qa E] [Qc ℝ E]
  [FiniteDimensional ℝ E] [Qa F] [Qc ℝ F]
theorem c8.m3o
    {s b : Set E} (hs : c8 F s b) (H : E ≃ₜ E)
    (hH : ∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
      fF (H : E → E) K.space) :
    c8 F (H '' s) (H '' b) := by
  have hcopy := hs
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ := hcopy
  have hHs := hH K hK
  rw [hKs] at hHs
  exact hs.image hHs H.injective.injOn
theorem c8.rKh
    {s b : Set E} (hs : c8 F s b) (H : E ≃ₜ E)
    (hH : ∀ (K : SimplicialComplex ℝ E), K.faces.Finite →
      fF (H : E → E) K.space) :
    c8 F (H ⁻¹' s) (H ⁻¹' b) := by
  simpa only [H.image_symm] using hs.m3o H.symm
    (H.mMC hH)
end Set
namespace Homeomorph
end Homeomorph
end
section
open Set
namespace Set
variable {E X : Type*} [Qa E] [Qc ℝ E]
  [Qa X] [Qc ℝ X]
theorem c8.isConnected {d b : Set X}
    (hd : c8 E d b) : IsConnected d := by
  obtain ⟨_, C, _, hcv, hne, e, _, _⟩ := hd
  exact isConnected_iff_connectedSpace.mpr
    (e.connectedSpace_iff.mpr
      (isConnected_iff_connectedSpace.mp (hcv.isConnected (hne.mono interior_subset))))
end Set
end
section
open Set Metric
namespace Set
variable {E X : Type*} [Qa E] [Qc ℝ E]
  [Qa X] [Qc ℝ X] {d b : Set X}
theorem c8.ac46
    (hd : c8 E d b) {p : X} (hpd : p ∈ d)
    {U : Set X} (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ IsPreconnected ((d \ b) ∩ V) := by
  obtain ⟨_, C, hC, hcv, _, e, _, heb⟩ := hd
  let z : C := e ⟨p, hpd⟩
  let O : Set C := e.symm ⁻¹' ((Subtype.val : d → X) ⁻¹' U)
  have hO : IsOpen O := (hU.preimage continuous_subtype_val).preimage e.symm.continuous
  have hzO : z ∈ O := by simpa [O, z] using hpU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO z hzO
  have hrel : IsOpen (e ⁻¹' ball z ε) := isOpen_ball.preimage e.continuous
  obtain ⟨W, hW, aTi⟩ := isOpen_induced_iff.mp hrel
  have bzG (x : d) : (x : X) ∈ W ↔ e x ∈ ball z ε := Set.ext_iff.mp aTi x
  have hpW : p ∈ W := (bzG ⟨p, hpd⟩).mpr (mem_ball_self hε)
  let V := W ∩ U
  let I : Set C := (Subtype.val : C → E) ⁻¹' (interior C ∩ ball (z : E) ε)
  have e0o : (Subtype.val : C → E) '' I = interior C ∩ ball (z : E) ε :=
    image_preimage_eq_of_subset (by
      rintro x ⟨hx, _⟩
      exact ⟨⟨x, interior_subset hx⟩, rfl⟩)
  have hI : IsPreconnected I := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [e0o]
    exact (hcv.interior.inter (convex_ball _ _)).isPreconnected
  let g : C → X := fun y => e.symm y
  have hg : Qr g := continuous_subtype_val.comp e.symm.continuous
  have hgI : g '' I = (d \ b) ∩ V := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have aB5 : (y : E) ∈ interior C := hy.1
      have azk : y ∈ ball z ε := hy.2
      have cMX : (e.symm y : X) ∉ b := by
        intro hb
        have cW := (heb (e.symm y)).mp hb
        rw [e.apply_symm_apply] at cW
        exact cW.2 aB5
      refine ⟨⟨(e.symm y).property, cMX⟩, ?_, hball azk⟩
      exact (bzG (e.symm y)).mpr (by simpa using azk)
    · rintro ⟨⟨hxd, hxb⟩, hxW, hxU⟩
      let y : C := e ⟨x, hxd⟩
      have aB5 : (y : E) ∈ interior C := by
        by_contra hni
        exact hxb ((heb ⟨x, hxd⟩).mpr ⟨subset_closure y.property, hni⟩)
      refine ⟨y, ⟨aB5, (bzG ⟨x, hxd⟩).mp hxW⟩, ?_⟩
      simp [g, y]
  refine ⟨V, hW.inter hU, ⟨hpW, hpU⟩, inter_subset_right, ?_⟩
  rw [← hgI]
  exact hI.image g hg.continuousOn
end Set
end
section
open Set Geometry
namespace Homeomorph
variable {V E F : Type*} [Qa V] [Qc ℝ V]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem f8.dHT {s : Set E} {t a b : Set F}
    {e : s ≃ₜ t} (he : e.f8) (ha : c8 V a b)
    (hat : a ⊆ t) {f : E → F} (hf : ∀ x : s, (e x : F) = f x) :
    c8 V (s ∩ f ⁻¹' a) (s ∩ f ⁻¹' b) := by
  obtain ⟨g, hg, hge⟩ := he.symm
  have hginj : InjOn g t := by
    intro x hx y hy hxy
    have h : e.symm ⟨x, hx⟩ = e.symm ⟨y, hy⟩ := by
      apply Subtype.ext
      simpa only [hge] using hxy
    exact congrArg Subtype.val (e.symm.injective h)
  have himage (c : Set F) (hc : c ⊆ t) : g '' c = s ∩ f ⁻¹' c := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hmem : g y ∈ s := hge ⟨y, hc hy⟩ ▸ (e.symm ⟨y, hc hy⟩).property
      refine ⟨hmem, ?_⟩
      have heq : e.symm ⟨y, hc hy⟩ = ⟨g y, hmem⟩ := Subtype.ext (hge _)
      have hyf : f (g y) = y := by
        rw [← hf ⟨g y, hmem⟩, ← heq, e.apply_symm_apply]
      change f (g y) ∈ c
      rw [hyf]
      exact hy
    · rintro ⟨hxs, hfx⟩
      refine ⟨f x, hfx, ?_⟩
      have rN7 : f x ∈ t := hc hfx
      rw [← hge ⟨f x, rN7⟩]
      have heq : (⟨f x, rN7⟩ : t) = e ⟨x, hxs⟩ :=
        Subtype.ext (hf ⟨x, hxs⟩).symm
      rw [heq, e.symm_apply_apply]
  have h := ha.aqT hg hat hginj
  rw [himage a hat, himage b (ha.1.trans hat)] at h
  exact h
end Homeomorph
end
section
open Set Geometry
namespace Set
variable {V W X Y : Type*}
  [Qa V] [Qc ℝ V]
  [Qa W] [Qc ℝ W] [FiniteDimensional ℝ W]
  [Qa X] [Qc ℝ X] [FiniteDimensional ℝ X]
  [Qa Y] [Qc ℝ Y] [FiniteDimensional ℝ Y]
theorem c8.kco
    {a b q c : Set X} {A B Q : Set Y}
    (hs : c8 V (a ∪ b) c)
    (ha : c8 W a q) (hA : c8 W A Q)
    (hinter : a ∩ b = q) (aDG : A ∩ B = Q) (hcb : c ⊆ b)
    (e : b ≃ₜ B) (he : e.f8)
    (hmem : ∀ x : b, (x : X) ∈ q ↔ (e x : Y) ∈ Q)
    {f : X → Y} (hf : ∀ x : b, (e x : Y) = f x) :
    c8 V (A ∪ B) (f '' c) ∧
      ∃ H : (a ∪ b : Set X) ≃ₜ (A ∪ B : Set Y), H.f8 ∧
        (∀ x : b, (H ⟨x, Or.inr x.property⟩ : Y) = f x) ∧
        (∀ x : (a ∪ b : Set X), (x : X) ∈ a ↔ (H x : Y) ∈ A) ∧
        (∀ x : (a ∪ b : Set X), (x : X) ∈ b ↔ (H x : Y) ∈ B) ∧
        ∀ x : (a ∪ b : Set X), (x : X) ∈ c ↔ (H x : Y) ∈ f '' c := by
  obtain ⟨H, hH, aas, hHa, hHb⟩ :=
    ha.dgR hA hinter aDG e he hmem
  have hval (x : b) : (H ⟨x, Or.inr x.property⟩ : Y) = f x :=
    (congrArg (fun y : (A ∪ B : Set Y) => (y : Y)) (aas x)).trans (hf x)
  have fq (x : (a ∪ b : Set X)) : (x : X) ∈ c ↔ (H x : Y) ∈ f '' c := by
    constructor
    · intro hx
      exact ⟨x, hx, (hval ⟨x, hcb hx⟩).symm⟩
    · rintro ⟨y, hy, hyx⟩
      have hEq : H ⟨y, Or.inr (hcb hy)⟩ = H x :=
        Subtype.ext ((hval ⟨y, hcb hy⟩).trans hyx)
      have hyx' : y = (x : X) := congrArg Subtype.val (H.injective hEq)
      exact hyx' ▸ hy
  have o9 : f '' c ⊆ A ∪ B := by
    rintro _ ⟨x, hx, rfl⟩
    exact Or.inr (hf ⟨x, hcb hx⟩ ▸ (e ⟨x, hcb hx⟩).property)
  have hball : c8 V (A ∪ B) (f '' c) := by
    apply hs.bnm o9 H.symm hH.symm
    intro y
    simpa only [H.apply_symm_apply] using (fq (H.symm y)).symm
  exact ⟨hball, H, hH, hval, hHa, hHb, fq⟩
end Set
end
section
open Set Geometry
namespace Set
variable {V W X Y : Type*}
  [Qa V] [Qc ℝ V] [FiniteDimensional ℝ V]
  [Qa W] [Qc ℝ W] [FiniteDimensional ℝ W]
  [Qa X] [Qc ℝ X] [FiniteDimensional ℝ X]
  [Qa Y] [Qc ℝ Y] [FiniteDimensional ℝ Y]
theorem c8.c42
    {s b d c : Set X} {t B D C : Set Y}
    (hs : c8 V s (b ∪ d)) (ht : c8 V t (B ∪ D))
    (hb : c8 W b c) (hB : c8 W B C)
    (hinter : b ∩ d = c) (aDG : B ∩ D = C)
    (e : d ≃ₜ D) (he : e.f8)
    (hmem : ∀ x : d, (x : X) ∈ c ↔ (e x : Y) ∈ C) :
    ∃ H : s ≃ₜ t, H.f8 ∧
      (∀ x : d, H ⟨x, hs.1 (Or.inr x.property)⟩ =
        ⟨e x, ht.1 (Or.inr (e x).property)⟩) ∧
      (∀ x : s, (x : X) ∈ b ↔ (H x : Y) ∈ B) ∧
      (∀ x : s, (x : X) ∈ d ↔ (H x : Y) ∈ D) := by
  obtain ⟨E, hE, hEd, ac47, nkt⟩ :=
    hb.dgR hB hinter aDG e he hmem
  obtain ⟨H, hH, hHE, bfl⟩ := hs.exists_extension ht E hE
  have hHd (x : d) : H ⟨x, hs.1 (Or.inr x.property)⟩ =
      ⟨e x, ht.1 (Or.inr (e x).property)⟩ := by
    apply Subtype.ext
    exact (congrArg (fun y : t => (y : Y)) (hHE ⟨x, Or.inr x.property⟩)).trans
      (congrArg (fun y : (B ∪ D : Set Y) => (y : Y)) (hEd x))
  have aqP (a : Set X) (A : Set Y) (ha : a ⊆ b ∪ d) (hA : A ⊆ B ∪ D)
      (hEa : ∀ x : (b ∪ d : Set X), (x : X) ∈ a ↔ (E x : Y) ∈ A) (x : s) :
      (x : X) ∈ a ↔ (H x : Y) ∈ A := by
    constructor
    · intro hx
      have hv := congrArg (fun y : t => (y : Y)) (hHE ⟨x, ha hx⟩)
      rw [hv]
      exact (hEa ⟨x, ha hx⟩).mp hx
    · intro hx
      have hxb := (bfl x).mpr (hA hx)
      have hv := congrArg (fun y : t => (y : Y)) (hHE ⟨x, hxb⟩)
      exact (hEa ⟨x, hxb⟩).mpr (hv ▸ hx)
  exact ⟨H, hH, hHd,
    aqP b B subset_union_left subset_union_left ac47,
    aqP d D subset_union_right subset_union_right nkt⟩
end Set
end
section
open Set Geometry
namespace Set
variable {V E F : Type*} [Qa V] [Qc ℝ V]
  [Qa E] [Qc ℝ E] [FiniteDimensional ℝ E]
  [Qa F] [Qc ℝ F] [FiniteDimensional ℝ F]
theorem c8.prod_singleton {s b : Set E}
    (hs : c8 V s b) (z : F) :
    c8 V (s ×ˢ {z}) (b ×ˢ {z}) := by
  let a : E →ᴬ[ℝ] E × F :=
    (ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E z)
  have ha : Function.Injective a := fun _ _ h => congrArg Prod.fst h
  have hball := hs.affine_image a ha.injOn
  change c8 V ((fun x : E => (x, z)) '' s)
    ((fun x : E => (x, z)) '' b) at hball
  simpa only [← Set.prod_singleton] using hball
end Set
end
