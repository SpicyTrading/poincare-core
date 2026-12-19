/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.Compact
import PoincareCore.Part163
import PoincareCore.Part162
import PoincareCore.Part164
import PoincareCore.Part165
local notation:max "Qa" => EuclideanSpace
local notation:max "Qb" => TopologicalSpace
local notation:max "Qc" => TangentSpace
local notation:max "Qd" => ChartedSpace
local notation:max "Qe" => IsManifold
local notation:max "Qf" => ContMDiffOn
local notation:max "Qg" => OpenPartialHomeomorph
local notation:max "Qh" => MeasurableSpace
local notation:max "Qi" => BorelSpace
local notation:max "Qj" => NormedAddCommGroup
local notation:max "Qk" => Continuous
local notation:max "Ql" => ContMDiff
local notation:max "Qm" => MDifferentiableAt
local notation:max "Qn" => PreconnectedSpace
local notation:max "Qo" => HasDerivWithinAt
local notation:max "Qp" => NormedSpace
local notation:max "Qq" => ContinuousOn
local notation:max "Qr" => MeasurableSet
local notation:max "Qs" => AffineBasis
local notation:max "Qt" => HasDerivAt
local notation:max "Qu" => ContDiffAt
local notation:max "Qv" => Diffeomorph
local notation:max "Qw" => IsCompactOperator
local notation:max "Qx" => DifferentiableWithinAt
local notation:max "Qy" => ContMDiffAt
local notation:max "Qz" => ContDiff
local notation:max "Ja" => IsCompact
local notation:max "Jb" => LipschitzWith
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] PoincareMT.dVv.measurableSpace Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.aFQ.aaq Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.bY.Splitting
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
theorem zir
    (F : bY 2 M (Iic 0))
    (aeV : ∀ t ≤ 0, aC7 (F.metric t) (F.connection t))
    (hzero : ∀ x, (F.connection 0).aF x = 1)
    (t : ℝ) (ht : t ≤ 0) (x : M) :
    (F.connection t).aF x = 1 / (1 - t) := by
  let R : ℝ → ℝ := fun s => (F.connection s).aF x
  have hpos (s : ℝ) (hs : s ≤ 0) : 0 < R s := by
    obtain ⟨c, hc, he⟩ := (bXu _).mp
      (aeV s hs)
    change 0 < (F.connection s).aF x
    rw [he x]
    exact hc
  have hderiv (s : ℝ) (hs : s < 0) : Qt R ((R s) ^ 2) s := by
    have he := F.gDa
      (show s ∈ interior (Iic (0 : ℝ)) by simpa only [interior_Iic, mem_Iio] using hs) x
    obtain ⟨c, _, hc⟩ := (bXu _).mp
      (aeV s hs.le)
    have hfun : (F.connection s).aF = fun _ => c := funext hc
    have ab7 : (F.connection s).laplacian (F.connection s).aF x = 0 := by
      rw [hfun]
      simp [aO.laplacian, aO.k8,
        aO.axg, mvfderiv_const]
    simpa only [ab7, zero_add] using he
  have hq (s : ℝ) (hs : s < 0) :
      Qt ((fun x : ℝ => 1) / R + id) 0 s := by
    have he := ((hasDerivAt_const s (1 : ℝ)).div (hderiv s hs)
      (ne_of_gt (hpos s hs.le))).add (hasDerivAt_id s)
    have hval : (0 * R s - 1 * R s ^ 2) / R s ^ 2 + 1 = 0 := by
      field_simp [ne_of_gt (hpos s hs.le)]
      ring
    rw [hval] at he
    exact he
  have hconst : EqOn ((fun x : ℝ => 1) / R + id)
      (fun _ => 1 / R (-1) + (-1)) (Iio 0) := by
    intro s hs
    exact isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio (0 : ℝ)).isPreconnected
      (fun z hz => (hq z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hq z hz).deriv) hs (by norm_num)
  have hcont : Qq ((fun x : ℝ => 1) / R + id) (Iic 0) :=
    (continuousOn_const.div (F.evc x)
      (fun s hs => ne_of_gt (hpos s hs))).add continuousOn_id
  have hext := hconst.of_subset_closure hcont continuousOn_const
    Iio_subset_Iic_self (by rw [closure_Iio])
  have he : 1 / R t + t = 1 := by
    have he0 := hext (show (0 : ℝ) ∈ Iic 0 by simp)
    have he1 := hext ht
    change 1 / (F.connection 0).aF x + 0 = _ at he0
    rw [hzero] at he0
    norm_num at he0 he1
    simpa only [one_div] using he1.trans he0.symm
  have hden : 1 - t ≠ 0 := by linarith
  apply (eq_div_iff hden).mpr
  have he' : 1 / R t = 1 - t := by linarith
  have he'' := (div_eq_iff (ne_of_gt (hpos t ht))).mp he'
  nlinarith
theorem wau
    (F : bY 2 M (Iic 0))
    (aeV : ∀ t ≤ 0, aC7 (F.metric t) (F.connection t))
    (hzero : ∀ x, (F.connection 0).aF x = 1)
    (t : ℝ) (ht : t ≤ 0) (x : M) (a b : Qc (𝓡 2) x) :
    (F.metric t).inner x a b = (1 - t) * (F.metric 0).inner x a b := by
  let f : ℝ → ℝ := fun s => (F.metric s).inner x a b
  have hg (s : ℝ) (hs : s < 0) : Qt f (-f s / (1 - s)) s := by
    have he := (F.equation s hs.le x a b).hasDerivAt (Iic_mem_nhds hs)
    have awc : -2 * (F.connection s).e4 x a b = -f s / (1 - s) := by
      rw [(F.connection s).dcv,
        zir F aeV hzero s hs.le x]
      dsimp only [f]
      ring
    rwa [awc] at he
  have hq (s : ℝ) (hs : s < 0) :
      Qt (f / ((fun x : ℝ => 1) - (id : ℝ → ℝ))) 0 s := by
    have hden : 1 - s ≠ 0 := by linarith
    have he := (hg s hs).div ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)) hden
    have hval :
        (-f s / (1 - s) * ((fun x : ℝ => (1 : ℝ)) - (id : ℝ → ℝ)) s - f s * (0 - 1)) /
            ((fun x : ℝ => (1 : ℝ)) - (id : ℝ → ℝ)) s ^ 2 = 0 := by
      simp only [Pi.sub_apply, id_eq]
      field_simp [hden]
      ring
    rw [hval] at he
    exact he
  have hconst : EqOn (f / ((fun x : ℝ => 1) - (id : ℝ → ℝ)))
      (fun _ => f (-1) / (1 - (-1))) (Iio 0) := by
    intro s hs
    exact isOpen_Iio.is_const_of_deriv_eq_zero (convex_Iio (0 : ℝ)).isPreconnected
      (fun z hz => (hq z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hq z hz).deriv) hs (by norm_num)
  have hcont : Qq (f / ((fun x : ℝ => 1) - (id : ℝ → ℝ))) (Iic 0) :=
    (Poincare.Geometry.bY.ad8.inV F x a b).continuousOn.div
      (continuousOn_const.sub continuousOn_id) (fun s hs => by
        change 1 - s ≠ 0
        have hs' : s ≤ 0 := hs
        linarith)
  have hext := hconst.of_subset_closure hcont continuousOn_const
    Iio_subset_Iic_self (by rw [closure_Iio])
  have he : f t / (1 - t) = f 0 := by
    have he0 := hext (show (0 : ℝ) ∈ Iic 0 by simp)
    have he1 := hext ht
    norm_num only [sub_zero, div_one] at he0 he1
    have eXU : f t / (1 - t) = f (-1) / 2 := by
      simpa only [Pi.div_apply, Pi.sub_apply, id_eq] using he1
    have dbo : f (-1) / 2 = f 0 := by
      simpa only [Pi.div_apply, Pi.sub_apply, id_eq, sub_zero, div_one] using he0.symm
    exact eXU.trans dbo
  have hden : 1 - t ≠ 0 := by linarith
  simpa only [mul_comm] using (div_eq_iff hden).mp he
end PoincareMT.bY.Splitting
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.bY.Splitting
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem jS6
    (D : aO g) (hD : D.adt) {x : M}
    (hdim : ∀ᶠ y in 𝓝 x, at3 D y = at3 D x)
    (v : Qc (𝓡 n) x) (hv : ∀ w, D.e4 x v w = 0)
    (hunit : g.inner x v v = 1) :
    ∃ (U : Set M) (V : (y : M) → Qc (𝓡 n) y),
      IsOpen U ∧ x ∈ U ∧
      Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) U ∧ V x = v ∧
      ∀ y ∈ U, g.inner y (V y) (V y) = 1 ∧ ∀ w, D.e4 y (V y) w = 0 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  obtain ⟨U, V, hU, hx, hV, hVx, aag⟩ :=
    lye D hD hdim v hv
  let q : M → ℝ := fun y => g.inner y (V y) (V y)
  have hq (y : M) (hy : y ∈ U) :
      Qy (𝓡 n) 𝓘(ℝ, ℝ) ∞ q y := by
    exact (hV.contMDiffAt (hU.mem_nhds hy)).inner_bundle
      (hV.contMDiffAt (hU.mem_nhds hy))
  have hqx : q x = 1 := by simp only [q, hVx, hunit]
  have iJ : ∀ᶠ y in 𝓝 x, 0 < q y :=
    (hq x hx).continuousAt.eventually (Ioi_mem_nhds (by rw [hqx]; norm_num))
  obtain ⟨O, hOq, hO, xQ⟩ := mem_nhds_iff.mp iJ
  let W : (y : M) → Qc (𝓡 n) y :=
    fun y => (Real.sqrt (q y))⁻¹ • V y
  refine ⟨U ∩ O, W, hU.inter hO, ⟨hx, xQ⟩, ?_, ?_, ?_⟩
  · intro y hy
    have hs : Qy (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun z => Real.sqrt (q z)) y :=
      (Real.contDiffAt_sqrt (hOq hy.2).ne').contMDiffAt.comp y (hq y hy.1)
    have hi := (contDiffAt_inv ℝ (Real.sqrt_pos.mpr (hOq hy.2)).ne').contMDiffAt.comp y hs
    exact (hi.smul_section (hV.contMDiffAt (hU.mem_nhds hy.1))).contMDiffWithinAt
  · simp only [W, hqx, Real.sqrt_one, inv_one, one_smul, hVx]
  · intro y hy
    constructor
    · simp only [W, map_smul, smul_apply, smul_eq_mul]
      change (Real.sqrt (q y))⁻¹ * ((Real.sqrt (q y))⁻¹ * q y) = 1
      field_simp [(Real.sqrt_pos.mpr (hOq hy.2)).ne']
      exact (Real.sq_sqrt (hOq hy.2).le).symm
    · intro w
      rw [← bS8]
      change cgk D y ((Real.sqrt (q y))⁻¹ • V y) w = 0
      rw [map_smul, LinearMap.smul_apply]
      rw [bS8, aag y hy.1 w, smul_zero]
theorem inz
    (hC : kD.{u}) {a b : ℝ} (hab : a < b)
    (F : bY n M (Icc a b))
    (hsec : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (V : (y : M) → Qc (𝓡 n) y) {x : M}
    (hV : Qy (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) x)
    (aag : ∀ᶠ y in 𝓝 x, ∀ w, (F.connection b).e4 y (V y) w = 0)
    (hunit : ∀ᶠ y in 𝓝 x, (F.metric b).inner y (V y) (V y) = 1)
    (hdim : at3 (F.connection b) x = 1)
    (u : Qc (𝓡 n) x) : (F.connection b).connection V x u = 0 := by
  let D := F.connection b
  let g := F.metric b
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  have hderiv : ∀ w, D.e4 x (D.connection V x u) w = 0 :=
    jBu hC hab F hsec V hV
      (aag.mono fun y hy => hy (V y)) u
  let v : bcv D x := ⟨V x, (a9b D x _).mpr aag.self_of_nhds⟩
  have hv : v ≠ 0 := by
    intro hz
    have heq : V x = 0 := congrArg Subtype.val hz
    have := hunit.self_of_nhds
    simp only [heq, map_zero] at this
    norm_num at this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hdim
    ⟨D.connection V x u, (a9b D x _).mpr hderiv⟩
  have hc' : c • V x = D.connection V x u := congrArg Subtype.val hc
  have h := D.a7t.mvfderiv_inner_eq
    (FiberBundle.extend (Qa ℝ (Fin n)) u)
    (hV.mdifferentiableAt (by simp)) (hV.mdifferentiableAt (by simp))
  change mvfderiv (𝓡 n) (fun y => g.inner y (V y) (V y)) x
    (FiberBundle.extend (Qa ℝ (Fin n)) u x) =
      g.inner x (D.connection V x (FiberBundle.extend (Qa ℝ (Fin n)) u x)) (V x) +
      g.inner x (V x) (D.connection V x (FiberBundle.extend (Qa ℝ (Fin n)) u x)) at h
  rw [FiberBundle.extend_apply_self, Poincare.aMc hunit,
    mvfderiv_const] at h
  rw [← hc'] at h
  simp only [map_smul, smul_apply, smul_eq_mul, zero_apply] at h
  rw [hunit.self_of_nhds] at h
  have hc0 : c = 0 := by linarith
  simpa only [hc0, zero_smul] using hc'.symm
theorem pco
    (hC : kD.{u}) {a b : ℝ} (hab : a < b)
    (F : bY n M (Icc a b))
    (hsec : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (hdim : ∀ y : M, at3 (F.connection b) y = 1) (x : M) :
    ∃ (U : Set M) (V : (y : M) → Qc (𝓡 n) y),
      IsOpen U ∧ x ∈ U ∧
      Qf (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V) U ∧
      ∀ y ∈ U, (F.metric b).inner y (V y) (V y) = 1 ∧
        (∀ w, (F.connection b).e4 y (V y) w = 0) ∧
        ∀ w, (F.connection b).connection V y w = 0 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨(F.metric b).toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qc (𝓡 n) x) := by
    unfold TangentSpace
    infer_instance
  obtain ⟨z, hz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < at3 (F.connection b) x by rw [hdim]; norm_num)
  have hz' : (z : Qc (𝓡 n) x) ≠ 0 := fun he => hz (Subtype.ext he)
  let q := (F.metric b).inner x z z
  have hq : 0 < q := (F.metric b).pos x z hz'
  let v : Qc (𝓡 n) x := (Real.sqrt q)⁻¹ • (z : Qc (𝓡 n) x)
  have hv : ∀ w, (F.connection b).e4 x v w = 0 :=
    (a9b _ _ _).mp ((bcv (F.connection b) x).smul_mem _ z.property)
  have hu : (F.metric b).inner x v v = 1 := by
    simp only [v, map_smul, smul_apply, smul_eq_mul]
    change (Real.sqrt q)⁻¹ * ((Real.sqrt q)⁻¹ * q) = 1
    field_simp [(Real.sqrt_pos.mpr hq).ne']
    exact (Real.sq_sqrt hq.le).symm
  obtain ⟨U, V, hU, hx, hV, _, aag⟩ := jS6
    (F.connection b) (hC.acO n M (F.metric b) (F.connection b))
    (Eventually.of_forall fun y => (hdim y).trans (hdim x).symm) v hv hu
  refine ⟨U, V, hU, hx, hV, fun y hy => ⟨(aag y hy).1, (aag y hy).2, ?_⟩⟩
  intro w
  exact inz hC hab F hsec V
    (hV.contMDiffAt (hU.mem_nhds hy))
    (Filter.mem_of_superset (hU.mem_nhds hy) fun z hz => (aag z hz).2)
    (Filter.mem_of_superset (hU.mem_nhds hy) fun z hz => (aag z hz).1) (hdim y) w
end PoincareMT.bY.Splitting
end
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators
open Poincare.Geometry.avP.Operator
universe u
namespace PoincareMT.aO
variable {M : Type u} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M}
theorem lWm
    (D : aO g) (hD : D.adt)
    (x : M) (hsec : ∀ u z : TangentSpace (𝓡 3) x,
      0 ≤ D.jW x u z u z) :
    letI : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    ∀ (b : OrthonormalBasis (Fin 3) ℝ (TangentSpace (𝓡 3) x)),
      D.jW x (b 1) (b 2) (b 1) (b 2) = 0 →
      D.aMV x (b 1) (b 2) (b 1) (b 2) ≤ 0 →
      ∃ v : TangentSpace (𝓡 3) x, v ≠ 0 ∧ ∀ w, D.e4 x v w = 0 := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  intro b hzero aQ9
  let R := fun i j k l => D.jW x (b i) (b j) (b k) (b l)
  let A := bxm R
  have hA (i j) : A i j = R (aFG i) (aFH i)
      (aFG j) (aFH j) := rfl
  have hsym (i j) : A i j = A j i := (hD.2.2.2.1 x _ _ _ _).2.1
  have h00 : A 0 0 = 0 := hzero
  have h01 : A 0 1 = 0 := by
    change D.jW x (b 1) (b 2) (b 2) (b 0) = 0
    rw [D.ayW, (hD.2.2.2.1 x (b 1) (b 2) (b 0) (b 2)).2.1]
    rw [D.j33 hD x hsec hzero, neg_zero]
  have h02 : A 0 2 = 0 := by
    have hz : D.jW x (b 2) (b 1) (b 2) (b 1) = 0 := by
      rw [D.awa, D.ayW, neg_neg, hzero]
    change D.jW x (b 1) (b 2) (b 0) (b 1) = 0
    rw [D.awa, (hD.2.2.2.1 x (b 2) (b 1) (b 0) (b 1)).2.1]
    rw [D.j33 hD x hsec hz, neg_zero]
  have a2z : Poincare.Geometry.avP.Operator.aMV A 0 0 ≤ 0 := by
    rw [← D.nP2 hD x b 0 0]
    exact (D.zhj hD x hsec hzero) ▸ aQ9
  have hdet : A 1 1 * A 2 2 - A 1 2 ^ 2 ≤ 0 := by
    simp only [Poincare.Geometry.avP.Operator.aMV,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.mul_apply,
      Fin.sum_univ_three, h00, h01, h02, zero_mul, zero_add,
      Matrix.adjugate_fin_three] at a2z
    change 2 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) ≤ 0 at a2z
    rw [hsym 2 1] at a2z
    nlinarith
  have m5 (v : TangentSpace (𝓡 3) x) : 0 ≤ D.e4 x v v :=
    Finset.sum_nonneg fun i _ => hsec v (g.orthonormalBasis x i)
  have hdiag (i j) : D.e4 x (b i) (b j) =
      (D.aF x / 2) * (if i = j then 1 else 0) - A i j := by
    have h := D.fW1 hD x b i j
    rw [D.cJR] at h
    change (D.aF x / 2) * inner ℝ (b i) (b j) -
      D.e4 x (b i) (b j) = A i j at h
    rw [b.inner_eq_ite] at h
    linarith
  have htrace : D.aF x / 2 = A 1 1 + A 2 2 := by
    rw [D.fW2 hD x b,
      gll]
    change 2 * Matrix.trace A / 2 = _
    simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, h00]
    ring
  have h11 : D.e4 x (b 1) (b 1) = A 2 2 := by rw [hdiag, htrace]; norm_num
  have h22 : D.e4 x (b 2) (b 2) = A 1 1 := by rw [hdiag, htrace]; norm_num
  have h12 : D.e4 x (b 1) (b 2) = -A 1 2 := by
    rw [hdiag, if_neg (by decide : (1 : Fin 3) ≠ 2), mul_zero, zero_sub]
  have h21 : D.e4 x (b 2) (b 1) = -A 1 2 := by
    rw [(hD.2.2.2.1 x (b 2) (b 1) (b 2) (b 1)).2.2.2, h12]
  by_cases qi4 : A 1 1 = 0
  · refine ⟨b 2, b.orthonormal.ne_zero 2, ?_⟩
    exact PoincareMT.bY.Splitting.dSn
      D hD x m5 (h22.trans qi4)
  · let v := (A 1 1) • b 1 + (A 1 2) • b 2
    have hv : v ≠ 0 := by
      intro hz
      have h := congrArg (fun z => inner ℝ z (b 1)) hz
      simp only [v, inner_add_left, real_inner_smul_left, b.inner_eq_ite] at h
      simp only [ite_true, if_neg (by decide : (2 : Fin 3) ≠ 1),
        mul_one, mul_zero, add_zero, inner_zero_left] at h
      exact qi4 h
    have hvalue : D.e4 x v v = A 1 1 * (A 1 1 * A 2 2 - A 1 2 ^ 2) := by
      let B : LinearMap.BilinForm ℝ (TangentSpace (𝓡 3) x) :=
        ∑ i, D.a3N x
          (g.orthonormalBasis x i) (g.orthonormalBasis x i)
      have hB (u w) : B u w = D.e4 x u w := by
        simp [B, aO.e4, LinearMap.sum_apply]
      rw [← hB]
      simp only [v, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, hB, h11, h22, h12, h21]
      ring
    have aag : D.e4 x v v = 0 := by
      apply le_antisymm _ (m5 v)
      rw [hvalue]
      exact mul_nonpos_of_nonneg_of_nonpos (h22 ▸ m5 (b 2)) hdet
    exact ⟨v, hv, PoincareMT.bY.Splitting.dSn
      D hD x m5 aag⟩
end PoincareMT.aO
namespace PoincareMT.bY
theorem zhk
    {M : Type u} [Qb M] [T2Space M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (hC : kD.{u}) (F : bY 3 M (Iic 0))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    (x : M) (v w : Qc (𝓡 3) x)
    (hv : (F.metric 0).inner x v v = 1)
    (hw : (F.metric 0).inner x w w = 1)
    (hvw : (F.metric 0).inner x v w = 0)
    (hzero : (F.connection 0).jW x v w v w = 0) :
    ∃ z : Qc (𝓡 3) x, z ≠ 0 ∧ ∀ u, (F.connection 0).e4 x z u = 0 := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨(F.metric 0).toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qc (𝓡 3) x) := by
    unfold TangentSpace
    infer_instance
  have hvw' : inner ℝ v w = 0 := hvw
  have hwv : inner ℝ w v = 0 := by rw [real_inner_comm, hvw']
  have hframe : Orthonormal ℝ (({1, 2} : Set (Fin 3)).domRestrict ![0, v, w]) := by
    apply orthonormal_iff_ite.mpr
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i = 1 ∨ i = 2 := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hi
    have hj' : j = 1 ∨ j = 2 := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hj
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
    · change inner ℝ v v = 1
      exact hv
    · simpa using hvw'
    · simpa using hwv
    · change inner ℝ w w = 1
      exact hw
  obtain ⟨b, hb⟩ := hframe.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ (TangentSpace (𝓡 3) x) = Fintype.card (Fin 3) from
      finrank_euclideanSpace_fin)
  have hb1 : b 1 = v := by simpa using hb 1 (by simp)
  have hb2 : b 2 = w := by simpa using hb 2 (by simp)
  have hD := hC.acO 3 M (F.metric 0) (F.connection 0)
  apply (F.connection 0).lWm hD x
    (fun u z => (F.connection 0).aLF
      x (yZ 0 le_rfl x) u z) b
  · simpa only [hb1, hb2] using hzero
  · simpa only [hb1, hb2] using
      F.zhl hC yZ x v w hzero
theorem pcn
    {M : Type u} [Qb M] [T2Space M] [ConnectedSpace M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (hC : kD.{u}) (F : bY 3 M (Iic 0))
    (yZ : ∀ t ≤ 0, ∀ x, (F.connection t).aaO x)
    (x : M) (v w : Qc (𝓡 3) x)
    (hv : (F.metric 0).inner x v v = 1)
    (hw : (F.metric 0).inner x w w = 1)
    (hvw : (F.metric 0).inner x v w = 0)
    (hzero : (F.connection 0).jW x v w v w = 0) :
    ∀ t ≤ 0, ∀ y : M, ∃ z : Qc (𝓡 3) y,
      z ≠ 0 ∧ ∀ u, (F.connection t).e4 y z u = 0 := by
  obtain ⟨z, hz, hzn⟩ := F.zhk
    hC yZ x v w hv hw hvw hzero
  have hpos : 0 < Splitting.at3 (F.connection 0) x := by
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨z, (Splitting.a9b _ _ _).mpr hzn⟩, ?_⟩
    intro heq
    exact hz (congrArg Subtype.val heq)
  intro t ht y
  have hab : t - 1 < (0 : ℝ) := by linarith
  let G := Poincare.Geometry.bY.ad8.asr F
    (show Icc (t - 1) 0 ⊆ Iic (0 : ℝ) from fun _ hs => hs.2) ordConnected_Icc
    ⟨t - 1, left_mem_Icc.mpr hab.le, 0, right_mem_Icc.mpr hab.le, hab.ne⟩
  have hsec : ∀ s ∈ Icc (t - 1) 0, (G.connection s).ahW := by
    intro s hs p a b
    exact (F.connection s).aLF
      p (yZ s hs.2 p) a b
  have aya := Splitting.o2Y hC hab G hsec x
    (show t ∈ Icc (t - 1) 0 from ⟨by linarith, ht⟩)
    (right_mem_Icc.mpr hab.le) ht
  have oD := Splitting.eus hC hab G hsec
    (show t ∈ Ioc (t - 1) 0 from ⟨by linarith, ht⟩) x y
  have zhm : 0 < Splitting.at3 (F.connection t) y := by
    change 0 < Splitting.at3 (G.connection t) y
    rw [← oD]
    exact hpos.trans_le aya
  obtain ⟨z, hz⟩ := Module.finrank_pos_iff_exists_ne_zero.mp zhm
  refine ⟨z, ?_, (Splitting.a9b _ _ _).mp z.property⟩
  intro heq
  exact hz (Subtype.ext heq)
end PoincareMT.bY
end
section
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.bY
variable {M : Type*} [Qb M] [Qh M] [Qi M]
  [T3Space M] [CompactSpace M] [Qn M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {J : Set ℝ}
omit [Qn M] in
theorem zkU (F : bY 2 M J)
    {t : ℝ} (ht : t ∈ interior J) :
    Qt (fun s => (F.metric s).e6.real univ)
      (-(∫ x, (F.connection t).aF x ∂(F.metric t).e6)) t := by
  have h := F.mni
    (u := fun _ _ => (1 : ℝ)) (v := fun _ => 0) ht
    (fun _ _ _ => contMDiffAt_const) (fun _ => hasDerivAt_const t 1)
  simpa only [integral_const, smul_eq_mul, mul_one, zero_sub, integral_neg] using h
theorem qjV (F : bY 2 M J)
    {t : ℝ} (ht : t ∈ interior J) :
    Qt (fun s => ∫ x, (F.connection s).aF x
      ∂(F.metric s).e6) 0 t := by
  have h := F.mni ht
    (fun s hs x => F.mnf hs x)
    (F.gDa ht)
  have heq : (∫ x, (F.connection t).laplacian (F.connection t).aF x +
      ((F.connection t).aF x) ^ 2 -
      (F.connection t).aF x * (F.connection t).aF x
      ∂(F.metric t).e6) = 0 := by
    simp only [pow_two, add_sub_cancel_right]
    exact (F.connection t).j4f
      (F.connection t).atH
  exact heq ▸ h
theorem zkJ [Nonempty M] (F : bY 2 M J)
    {t : ℝ} (ht : t ∈ interior J) :
    Qt (fun s => a9f.bMV (F.connection s))
      (a9f.bMV (F.connection t) ^ 2) t := by
  have h := (F.qjV ht).div
    (F.zkU ht)
    (a9f.j4d (g := F.metric t)).ne'
  convert h using 1 <;> first | rfl | simp only
    [zero_mul, zero_sub, mul_neg, neg_neg, a9f.bMV, div_pow, ← pow_two]
end PoincareMT.bY
end
section
open Set MeasureTheory Filter
open scoped Manifold ContDiff InnerProductSpace Bundle Topology
open Bundle
namespace PoincareMT.aO
variable {M : Type*} [Qb M] [Qh M] [Qi M]
  [T3Space M] [Qn M] [CompactSpace M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
omit [Qh M] [Qi M] [T3Space M] [Qn M] [CompactSpace M] in
private theorem mnh (D : aO g) {u v : M → ℝ}
    (hu : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ u)
    (hv : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ v) :
    Qk (fun x => g.inner x (D.gradient u x) (D.gradient v x)) := by
  have hs : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun x => g.inner x (D.gradient u x) (D.gradient v x)) := by
    intro x
    simpa using (contMDiffAt_totalSpace.mp
      (((g.contMDiff x).clm_bundle_apply (D.aH7 (hu x))).clm_bundle_apply
        (D.aH7 (hv x)))).2
  exact hs.continuous
theorem zkx
    (D : aO g) (hR : ∀ x, 0 < D.aF x)
    {u : M → ℝ} (hu : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ u) (r : ℝ) :
    2 * (∫ x, (D.aF x - r) * D.laplacian u x ∂g.e6) ≤
      (∫ x, g.inner x (D.gradient D.aF x) (D.gradient D.aF x) /
        D.aF x ∂g.e6) +
      ∫ x, (D.laplacian u x) ^ 2 ∂g.e6 := by
  let R := D.aF
  have hRs := D.atH
  have hnr := mnh D hRs hRs
  have hnu := mnh D hu hu
  have zky := mnh D hRs hu
  have hji : Integrable (fun x =>
      g.inner x (D.gradient R x) (D.gradient R x) / R x) g.e6 :=
    (hnr.div hRs.continuous (fun x => (hR x).ne')).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hei : Integrable (fun x => R x * g.inner x (D.gradient u x) (D.gradient u x))
      g.e6 := (hRs.continuous.mul hnu).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hci := zky.integrable_of_hasCompactSupport
    (μ := g.e6) (HasCompactSupport.of_compactSpace _)
  have hp (x : M) : 0 ≤
      g.inner x (D.gradient R x) (D.gradient R x) / R x +
      2 * g.inner x (D.gradient R x) (D.gradient u x) +
      R x * g.inner x (D.gradient u x) (D.gradient u x) := by
    let : RiemannianBundle (Qc (𝓡 2) : M → Type _) := ⟨g.toRiemannianMetric⟩
    have hs : 0 ≤ g.inner x (D.gradient R x + R x • D.gradient u x)
        (D.gradient R x + R x • D.gradient u x) := by
      change 0 ≤ inner ℝ (D.gradient R x + R x • D.gradient u x)
        (D.gradient R x + R x • D.gradient u x)
      exact real_inner_self_nonneg
    change 0 ≤ inner ℝ (D.gradient R x + R x • D.gradient u x)
      (D.gradient R x + R x • D.gradient u x) at hs
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at hs
    have hsymm : inner ℝ (D.gradient u x) (D.gradient R x) =
        inner ℝ (D.gradient R x) (D.gradient u x) := real_inner_comm _ _
    rw [hsymm] at hs
    apply (nonneg_of_mul_nonneg_right (a := R x) ?_ (hR x))
    change 0 ≤ R x * (inner ℝ (D.gradient R x) (D.gradient R x) / R x +
      2 * inner ℝ (D.gradient R x) (D.gradient u x) +
      R x * inner ℝ (D.gradient u x) (D.gradient u x))
    have hne : R x ≠ 0 := (hR x).ne'
    rw [mul_add, mul_add, mul_div_cancel₀ _ hne]
    nlinarith
  have hint : 0 ≤ ∫ x,
      g.inner x (D.gradient R x) (D.gradient R x) / R x +
      2 * g.inner x (D.gradient R x) (D.gradient u x) +
      R x * g.inner x (D.gradient u x) (D.gradient u x) ∂g.e6 :=
    integral_nonneg hp
  have hadd : Integrable (fun x =>
      g.inner x (D.gradient R x) (D.gradient R x) / R x +
      2 * g.inner x (D.gradient R x) (D.gradient u x)) g.e6 :=
    hji.add (hci.const_mul 2)
  rw [integral_add hadd hei, integral_add hji (hci.const_mul 2), integral_const_mul] at hint
  have alh := D.dkE hRs hu (HasCompactSupport.of_compactSpace _)
  have aJx : (∫ x, (R x - r) * D.laplacian u x ∂g.e6) =
      ∫ x, R x * D.laplacian u x ∂g.e6 := by
    simp_rw [sub_mul]
    rw [integral_sub (D.c67 hRs hu (HasCompactSupport.of_compactSpace _))
      (((D.bBM hu).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul r), integral_const_mul,
      D.j4f hu, mul_zero, sub_zero]
  rw [aJx]
  have hb := D.zkz hu
  change 0 ≤ (∫ x, g.inner x (D.gradient R x) (D.gradient R x) / R x ∂g.e6) +
    2 * (∫ x, g.inner x (D.gradient R x) (D.gradient u x) ∂g.e6) +
    ∫ x, R x * g.inner x (D.gradient u x) (D.gradient u x) ∂g.e6 at hint
  dsimp [R] at *
  linarith
theorem zkA (D : aO g)
    (hR : ∀ x, 0 < D.aF x) {r : ℝ}
    (hr : (∫ x, D.aF x ∂g.e6) = r * g.e6.real univ) :
    (∫ x, (D.aF x - r) ^ 2 ∂g.e6) ≤
      ∫ x, g.inner x (D.gradient D.aF x) (D.gradient D.aF x) /
        D.aF x ∂g.e6 := by
  let J := ∫ x, g.inner x (D.gradient D.aF x) (D.gradient D.aF x) /
    D.aF x ∂g.e6
  have hmem : MemLp (fun x => D.aF x - r) 2
      (g.e6.restrict univ) := by
    have hcont : Qk (fun x => D.aF x - r) :=
      D.atH.continuous.sub continuous_const
    simpa only [Measure.restrict_univ] using hcont.memLp_of_hasCompactSupport
        (μ := g.e6) (p := 2) (HasCompactSupport.of_compactSpace _)
  let F := hmem.toLp (fun x => D.aF x - r)
  have bBY : (F : M → ℝ) =ᵐ[g.e6] (fun x => D.aF x - r) := by
    simpa only [Measure.restrict_univ] using hmem.coeFn_toLp
  have aJx : (∫ x, F x ∂g.e6) = 0 := by
    rw [integral_congr_ae bBY, integral_sub
      (D.atH.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const r), integral_const, hr]
    simp only [smul_eq_mul]
    ring
  have hclosed : IsClosed {H : Lp ℝ 2 (g.e6.restrict univ) |
      2 * ⟪F, H⟫_ℝ ≤ J + ‖H‖ ^ 2} :=
    isClosed_le (continuous_const.mul (continuous_const.inner continuous_id))
      (continuous_const.add (continuous_norm.pow 2))
  have hrange : Set.range (Dirichlet.ezg D) ⊆
      {H : Lp ℝ 2 (g.e6.restrict univ) | 2 * ⟪F, H⟫_ℝ ≤ J + ‖H‖ ^ 2} := by
    rintro _ ⟨u, rfl⟩
    have hΔ : (Dirichlet.ezg D u : M → ℝ) =ᵐ[g.e6]
        D.laplacian u := by
      simpa only [Measure.restrict_univ] using Dirichlet.qjR D u
    have hpair : ⟪F, Dirichlet.ezg D u⟫_ℝ =
        ∫ x, (D.aF x - r) * D.laplacian u x ∂g.e6 := by
      rw [L2.inner_def, setIntegral_univ]
      apply integral_congr_ae
      filter_upwards [bBY, hΔ] with x hx hy
      simp [hx, hy, mul_comm]
    have hnorm : ‖Dirichlet.ezg D u‖ ^ 2 =
        ∫ x, (D.laplacian u x) ^ 2 ∂g.e6 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, setIntegral_univ]
      apply integral_congr_ae
      filter_upwards [hΔ] with x hx
      simp [hx, pow_two]
    change 2 * ⟪F, Dirichlet.ezg D u⟫_ℝ ≤
      J + ‖Dirichlet.ezg D u‖ ^ 2
    rw [hpair, hnorm]
    exact D.zkx hR u.smooth r
  have hlim := (closure_minimal hrange hclosed)
    (Dirichlet.zkB D F aJx)
  change 2 * ⟪F, F⟫_ℝ ≤ J + ‖F‖ ^ 2 at hlim
  have hnorm : ‖F‖ ^ 2 = ∫ x, (D.aF x - r) ^ 2 ∂g.e6 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, setIntegral_univ]
    apply integral_congr_ae
    filter_upwards [bBY] with x hx
    simp [hx, pow_two]
  rw [real_inner_self_eq_norm_sq, hnorm] at hlim
  dsimp [J] at hlim
  linarith
end PoincareMT.aO
end
section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
namespace PoincareMT.bY
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {a b : ℝ}
theorem j3t (hab : a < b)
    (F : bY 2 M (Icc a b)) :
    Qf (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => (F.connection p.1).aF p.2)
      (Icc a b ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, _⟩
  let v : Qc (𝓡 2) x := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let X := FiberBundle.extend (Qa ℝ (Fin 2)) v
  have hX : Qy (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, Qa ℝ (Fin 2))) ∞
      (T% X) x := FiberBundle.contMDiffAt_extend (k := ∞) (𝓡 2) _ v
  have m5 := Splitting.jGL hab F ht hX hX
  have d7 := F.fQX ht hX hX
  have hpos : 0 < (F.metric t).inner x (X x) (X x) := by
    simp only [X, FiberBundle.extend_apply_self]
    exact (F.metric t).pos x v ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ne_zero 0)
  have hquot := ((contMDiffWithinAt_const (c := (2 : ℝ))).mul m5).div₀
    d7 (ne_of_gt hpos)
  apply hquot.congr_of_eventuallyEq_of_mem
    (hx := show (t, x) ∈ Icc a b ×ˢ (univ : Set M) from ⟨ht, mem_univ _⟩)
  filter_upwards [d7.continuousWithinAt.eventually (eventually_ne_nhds (ne_of_gt hpos))]
    with p hp
  simp only [Pi.div_apply, Pi.mul_apply]
  rw [(F.connection p.1).dcv]
  field_simp [hp]
theorem zkf (hab : a < b)
    (F : bY 2 M (Icc a b)) :
    Qq (fun z : M × ℝ => (F.connection z.2).aF z.1)
      (univ ×ˢ Icc a b) := by
  intro z hz
  have hc := (j3t hab F
    (z.2, z.1) ⟨hz.2, hz.1⟩).continuousWithinAt
  exact hc.comp (f := Prod.swap) (x := z) (continuous_swap.continuousAt.continuousWithinAt)
    (fun z hz => ⟨hz.2, hz.1⟩)
end PoincareMT.bY
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.awI
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] [ConnectedSpace M]
  {K : oz 2 M} {S : afq K}
theorem mnb (L : awI S)
    {t : ℝ} (ht : t < 0) :
    let C := L.convergence.limit.carrier
    letI : TopologicalSpace C.carrier := C.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.carrier := C.chartedSpace
    letI : IsManifold (𝓡 2) ∞ C.carrier := C.isManifold
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => L.potential (x, t)) := by
  let C := L.convergence.limit.carrier
  let : TopologicalSpace C.carrier := C.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.carrier := C.chartedSpace
  let : IsManifold (𝓡 2) ∞ C.carrier := C.isManifold
  change ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => L.potential (x, t))
  intro x
  exact (L.dVB.contMDiffAt
    ((isOpen_univ.prod isOpen_Iio).mem_nhds
      (show (x, t) ∈ Set.univ ×ˢ Set.Iio 0 from ⟨Set.mem_univ x, ht⟩))).comp x
      (contMDiffAt_id.prodMk contMDiffAt_const)
theorem compactSpace (L : awI S) :
    let C := L.convergence.limit.carrier
    letI : TopologicalSpace C.carrier := C.topologicalSpace
    CompactSpace C.carrier := by
  let C := L.convergence.limit.carrier
  let : TopologicalSpace C.carrier := C.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.carrier := C.chartedSpace
  let : IsManifold (𝓡 2) ∞ C.carrier := C.isManifold
  let : T3Space C.carrier := C.t3Space
  let : PreconnectedSpace C.carrier := ⟨C.connected.isPreconnected⟩
  let F := L.convergence.limit.flow
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) 2 (fun x => L.potential (x, -1)) :=
    (L.mnb (by norm_num : (-1 : ℝ) < 0)).of_le (by decide)
  apply (F.connection (-1)).j4a
    (L.convergence.limit.complete (-1) (by norm_num))
    hf
    (by norm_num : (0 : ℝ) < 1 / 2)
  · intro x v w
    have h := L.bMT (-1) (by norm_num) x v w
    dsimp [F] at *
    norm_num at h
    linarith
  · exact L.convergence.limit.au2 (-1) (by norm_num)
  · exact L.fS6 (-1) (by norm_num)
theorem a72 (L : awI S) :
    let C := L.convergence.limit.carrier
    letI : TopologicalSpace C.carrier := C.topologicalSpace
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.carrier := C.chartedSpace
    letI : IsManifold (𝓡 2) ∞ C.carrier := C.isManifold
    ∀ t : ℝ, t < 0 → ∃ B : ℝ, 0 ≤ B ∧ ∀ x : C.carrier,
      |(L.convergence.limit.flow.connection t).iQ x| ≤ B := by
  let C := L.convergence.limit.carrier
  let : TopologicalSpace C.carrier := C.topologicalSpace
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) C.carrier := C.chartedSpace
  let : IsManifold (𝓡 2) ∞ C.carrier := C.isManifold
  let : CompactSpace C.carrier := L.compactSpace
  change ∀ t : ℝ, t < 0 → ∃ B : ℝ, 0 ≤ B ∧ ∀ x : C.carrier, _
  intro t _
  obtain ⟨B, hB, hb⟩ :=
    (L.convergence.limit.flow.connection t).s6H
  refine ⟨B, hB.le, fun x => ?_⟩
  rw [abs_of_nonneg (show 0 ≤ (L.convergence.limit.flow.connection t).iQ x
    from Real.sqrt_nonneg _)]
  exact hb x
end PoincareMT.awI
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
theorem zlG (D : aO g) (x : M)
    (U T : Qc (𝓡 2) x) (hUT : g.inner x U T = 0) :
    D.curvature x U T T =
      (D.aF x / 2 * g.inner x T T) • U := by
  apply (g.akx x).injective
  apply ContinuousLinearMap.ext
  intro v
  change D.jW x U T v T = _
  rw [D.cYp, hUT]
  simp only [zero_mul, sub_zero, map_smul, smul_apply, smul_eq_mul]
  ring
open aOe ah8 cen
theorem zlD (D : aO g)
    {γ : ℝ → M} {P : ℝ → Qa ℝ (Fin 2) →L[ℝ] Qa ℝ (Fin 2)}
    {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hi : ∀ s ∈ Icc a b, (P s).IsInvertible)
    (hγ : ∀ s ∈ Ioo a b, Qy 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ s)
    (hP : ∀ s ∈ Icc a b, ∀ u,
      Qu ℝ ∞ (af5 γ (γ s) (fun r => P r u)) s ∧
      afs g γ (fun r => P r u) 1 s = 0)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ (Ioo a b))
    (u : Qa ℝ (Fin 2))
    (horth : g.inner (γ t) (P t u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) = 0)
    (azn : deriv (deriv φ) t =
      -(D.aF (γ t) / 2 *
        g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1)) * φ t) :
    afs g γ
        (afs g γ (fun s => P s (φ s • u)) 1) 1 t =
      -D.curvature (γ t) (P t (φ t • u))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) := by
  let W := fun s => φ s • u
  let V := fun s => deriv φ s • u
  have hWs (s : ℝ) (hs : s ∈ Ioo a b) : Qu ℝ ∞ W s :=
    (hφ.contDiffAt (isOpen_Ioo.mem_nhds hs)).smul contDiffAt_const
  have hVs (s : ℝ) (hs : s ∈ Ioo a b) : Qu ℝ ∞ V s :=
    ((hφ.contDiffAt (isOpen_Ioo.mem_nhds hs)).fderiv_right (by simp)).clm_apply
      contDiffAt_const |>.smul contDiffAt_const
  have hd (s : ℝ) (hs : s ∈ Ioo a b) : deriv W s = V s := by
    exact (((hφ.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by simp)).hasDerivAt.smul_const u).deriv
  have hdV : deriv V t = deriv (deriv φ) t • u := by
    have hs : Qu ℝ ∞ (deriv φ) t :=
      ((hφ.contDiffAt (isOpen_Ioo.mem_nhds ht)).fderiv_right (by simp)).clm_apply contDiffAt_const
    exact (hs.differentiableAt (by simp)).hasDerivAt.smul_const u |>.deriv
  have heq : afs g γ (fun s => P s (φ s • u)) 1 =ᶠ[𝓝 t]
      (fun s => P s (V s)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [hMX hs hi (hγ s hs) (hP s (Ioo_subset_Icc_self hs)) (hWs s hs),
      hd s hs]
  rw [g.g7B γ heq,
    hMX ht hi (hγ t ht) (hP t (Ioo_subset_Icc_self ht)) (hVs t ht),
    hdV, azn]
  have cyR : g.inner (γ t) (P t (φ t • u))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) = 0 := by
    simp only [map_smul, smul_apply, smul_eq_mul, horth, mul_zero]
  rw [D.zlG _ _ _ cyR]
  simp only [map_smul, smul_smul, neg_mul, neg_smul, map_neg]
end PoincareMT.aO
end
end
section
open Set MeasureTheory Filter
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
theorem zll (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (adR : ∀ x, ∀ v w : Qc (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    (x : M) (hreg : 0 < D.aiZ f x) :
    D.a3M f x / g.cV x (g.gradient f x) =
      (lambda - D.aF x / 2) / D.aiZ f x := by
  rw [D.jof hf x hreg]
  have mD : g.inner x (D.gradient (D.aiZ f) x) (D.gradient f x) =
      2 * (lambda - (1 / 2 : ℝ) * D.aF x) * D.aiZ f x := by
    rw [D.aha]
    unfold aiZ
    rw [D.emE (hf x),
      D.gM7 adR]
    ring
  rw [mD]
  have ab7 := D.mnm adR x
  change (_ / Real.sqrt (D.aiZ f x)) / Real.sqrt (D.aiZ f x) = _
  have hs := Real.sq_sqrt hreg.le
  have hn := (Real.sqrt_pos.mpr hreg).ne'
  field_simp
  rw [hs, show D.laplacian f x = 2 * lambda - D.aF x by linarith]
  ring
variable [Qh M] [Qi M] [T3Space M]
theorem zlm (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (adR : ∀ x, ∀ v w : Qc (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    {I : Set ℝ} (hI : IsOpen I) (kZ : IsProperMap (I.restrictPreimage f))
    (hreg : ∀ x, f x ∈ I → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x ≠ 0)
    {q r : ℝ → ℝ}
    (hQ : ∀ x, f x ∈ I → D.aiZ f x = q (f x))
    (hR : ∀ x, f x ∈ I → D.aF x = r (f x))
    {t : ℝ} (ht : t ∈ I) :
    Qt (g.aTd hf)
      ((lambda - r t / 2) / q t * g.aTd hf t) t := by
  apply ((D.fCQ hf hI kZ hreg).2 t ht).congr_deriv
  have heq : (fun z : akZ f (g.ahS hf) t =>
      D.a3M f (aai f (g.ahS hf) t z) /
        g.cV (aai f (g.ahS hf) t z)
          (g.gradient f (aai f (g.ahS hf) t z))) =
      fun _ => (lambda - r t / 2) / q t := by
    funext z
    have hzt : f (aai f (g.ahS hf) t z) = t := z.2
    have hz : f (aai f (g.ahS hf) t z) ∈ I := by rw [hzt]; exact ht
    rw [D.zll hf adR _
      (Real.sqrt_pos.mp ((g.b8S f _).mpr (hreg _ hz))),
      hQ _ hz, hR _ hz, hzt]
  rw [heq, integral_const]
  simp only [smul_eq_mul, RiemannianMetric.aTd, mul_comm]
theorem zln
    (D : aO g) {f : M → ℝ} {lambda a b : ℝ}
    (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (adR : ∀ x, ∀ v w : Qc (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    (kZ : IsProperMap ((Ioo a b).restrictPreimage f))
    (hreg : ∀ x, f x ∈ Ioo a b → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) f x ≠ 0)
    {q r : ℝ → ℝ}
    (hQ : ∀ x, f x ∈ Ioo a b → D.aiZ f x = q (f x))
    (hR : ∀ x, f x ∈ Ioo a b → D.aF x = r (f x))
    (hq : ∀ t ∈ Ioo a b, 0 < q t)
    (hqd : ∀ t ∈ Ioo a b, Qt q (2 * lambda - r t) t) :
    ∃ c : ℝ, ∀ t ∈ Ioo a b,
      g.aTd hf t / Real.sqrt (q t) = c := by
  have hd (t : ℝ) (ht : t ∈ Ioo a b) :
      Qt (fun s => g.aTd hf s / Real.sqrt (q s)) 0 t := by
    have hA := D.zlm hf adR isOpen_Ioo
      kZ hreg hQ hR ht
    have hs := (hqd t ht).sqrt (hq t ht).ne'
    apply (hA.div hs (Real.sqrt_pos.mpr (hq t ht)).ne').congr_deriv
    have he := Real.sq_sqrt (hq t ht).le
    have hn := (Real.sqrt_pos.mpr (hq t ht)).ne'
    field_simp
    rw [he, div_self (hq t ht).ne']
    ring
  exact isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo a b).isPreconnected
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv)
end PoincareMT.aO
end
section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.aO
variable {M : Type*} [Qb M] [Qn M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
theorem zlx (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (aaY : 0 < lambda)
    (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qc (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    (hnot : ¬ aC7 g D)
    {p : M} (hp : IsLocalMin f p) : D.aF p < 2 * lambda := by
  have hfs := D.dGu hf adR
  apply lt_of_le_of_ne (D.qj2 hfs adR hp)
  intro heq
  exact hnot (D.mnl aaY hf adR
    (D.qj5 hfs hp) heq)
theorem zly (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (aaY : 0 < lambda)
    (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qc (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    (hnot : ¬ aC7 g D)
    {p : M} (hp : IsLocalMax f p) : 2 * lambda < D.aF p := by
  have hfs := D.dGu hf adR
  apply lt_of_le_of_ne (D.qj3 hfs adR hp)
  intro heq
  exact hnot (D.mnl aaY hf adR
    (D.qj6 hfs hp) heq.symm)
theorem zlw (D : aO g)
    {f : M → ℝ} {lambda : ℝ} (aaY : 0 < lambda)
    (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qc (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    {p q x : M} (hpx : f p < f x) (hxq : f x < f q)
    (hR : 0 ≤ D.aF x) : D.gradient f x ≠ 0 := by
  intro hx
  rcases D.zlu aaY hf adR hx hR with hmin | hmax
  · exact (not_lt_of_ge (hmin (mem_univ p))) hpx
  · exact (not_lt_of_ge (hmax (mem_univ q))) hxq
theorem zlz [CompactSpace M] [Nonempty M]
    (D : aO g) {f : M → ℝ} {lambda : ℝ} (aaY : 0 < lambda)
    (hf : Ql (𝓡 2) 𝓘(ℝ, ℝ) 2 f)
    (adR : ∀ x, ∀ v w : Qc (𝓡 2) x,
      D.e4 x v w + D.k8 f x v w = lambda * g.inner x v w)
    (hnot : ¬ aC7 g D) :
    ∃ p q : M, (∀ x, f p ≤ f x ∧ f x ≤ f q) ∧
      D.gradient f p = 0 ∧ D.gradient f q = 0 ∧ f p < f q ∧
      D.aF p < 2 * lambda ∧ 2 * lambda < D.aF q ∧
      4 * lambda < D.aF p + D.aF q := by
  have hfs := D.dGu hf adR
  obtain ⟨z⟩ := ‹Nonempty M›
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMinOn ⟨z, mem_univ z⟩ hf.continuous.continuousOn
  obtain ⟨q, _, hq⟩ := isCompact_univ.exists_isMaxOn ⟨z, mem_univ z⟩ hf.continuous.continuousOn
  have hp' := hp.isLocalMin Filter.univ_mem
  have hq' := hq.isLocalMax Filter.univ_mem
  have hgp := D.qj5 hfs hp'
  have hgq := D.qj6 hfs hq'
  have hRp := D.zlx aaY hf adR hnot hp'
  have hRq := D.zly aaY hf adR hnot hq'
  have hpq : f p < f q := by
    apply lt_of_le_of_ne (hp (mem_univ q))
    intro heq
    have hR := D.fql hf adR p q
    rw [heq, sub_self, Real.exp_zero, mul_one] at hR
    linarith
  exact ⟨p, q, fun x => ⟨hp (mem_univ x), hq (mem_univ x)⟩,
    hgp, hgq, hpq, hRp, hRq,
    D.zlo aaY hf adR hgp hgq hpq⟩
end PoincareMT.aO
end
section
noncomputable section
open Set Filter Bundle
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bY.Splitting
open Poincare.bY.Splitting _root_.PoincareMT.aO
private lemma dSo
    {E G : Type*} [Qj E] [Qp ℝ E]
    [Qj G] [Qp ℝ G] [FiniteDimensional ℝ E]
    {f : ℝ → E →L[ℝ] G} {S : Set ℝ} {t : ℝ}
    (hf : ∀ v, Qx ℝ (fun s => f s v) S t) :
    Qx ℝ f S t := by
  let d := Module.finrank ℝ E
  let e₁ : E ≃L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let e₂ := (e₁.arrowCongr (1 : G ≃L[ℝ] G)).trans
    (ContinuousLinearEquiv.piRing (Fin d))
  rw [← Function.id_comp f, ← e₂.symm_comp_self]
  exact e₂.symm.differentiableAt.comp_differentiableWithinAt t
    (differentiableWithinAt_pi.mpr fun i => hf _)
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {a b : ℝ}
lemma vNh
    (hC : ai0.{u}) (F : bY n M (Icc a b))
    (p x : M) {t : ℝ} (ht : t ∈ Icc a b) :
    Qx ℝ
      (fun s => dSm (F.connection s) p x) (Icc a b) t := by
  have hB : Qx ℝ
      (fun s => jGG (F.connection s) p x) (Icc a b) t := by
    apply dSo
    intro v
    apply dSo
    intro w
    simpa only [lyd] using
      (hC.e4_evolution n M (Icc a b) F t ht x
        (aOj p v x) (aOj p w x)).differentiableWithinAt
  exact (differentiableWithinAt_const _).clm_comp hB
theorem vLR
    (hC : ai0.{u}) (F : bY n M (Icc a b)) (x : M)
    (hdim : AntitoneOn (fun t => at3 (F.connection t) x) (Icc a b))
    (aT9 : ∀ t ∈ Ioc a b, ∀ v : Qc (𝓡 n) x,
      (∀ w, (F.connection t).e4 x v w = 0) →
      ∀ w, Qo (fun s => (F.connection s).e4 x v w) 0 (Icc a b) t) :
    AntitoneOn (fun t => bcv (F.connection t) x) (Icc a b) := by
  let E := Qa ℝ (Fin n)
  let e := trivializationAt E (Qc (𝓡 n)) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (Qc (𝓡 n)) x
  let A := fun r => dSm (F.connection r) x x
  have hA (r : ℝ) (hr : r ∈ Icc a b) : Qx ℝ A (Icc a b) r :=
    vNh hC F x x hr
  have hsym (r : ℝ) : (A r).toLinearMap.IsSymmetric := by
    intro v w
    change inner ℝ (A r v) w = inner ℝ v (A r w)
    conv_rhs => rw [real_inner_comm]
    rw [fQU, fQU]
    exact ((hC.acO n M (F.metric r) (F.connection r)).2.2.2.1 x _ _ 0 0).2.2.2
  have aNB {c d : ℝ} (hc : a < c) (hd : d ≤ b) (hcd : c < d) :
      AntitoneOn (fun r => (A r).ker) (Icc c d) := by
    have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hc.le hd
    let dA := fun r => derivWithin A (Icc c d) r
    have hAd (r : ℝ) (hr : r ∈ Icc c d) :
        Qo A (dA r) (Icc c d) r :=
      ((hA r (hsub hr)).mono hsub).hasDerivWithinAt
    apply vNg hAd (fun r _ => hsym r)
    · intro r hr s hs hrs
      change Module.finrank ℝ (dSm (F.connection s) x x).ker ≤
        Module.finrank ℝ (dSm (F.connection r) x x).ker
      rw [jGH _ x hx,
        jGH _ x hx]
      exact hdim (hsub hr) (hsub hs) hrs
    · intro r hr v hv
      apply ext_inner_right ℝ
      intro w
      have aag := (gAJ (F.connection r) x hx v).mp hv
      have hz := (aT9 r ⟨hc.trans_le hr.1, hr.2.trans hd⟩
        (aOj x v x) aag (aOj x w x)).mono hsub
      have hp := ((hAd r hr).clm_apply (hasDerivWithinAt_const r (Icc c d) v)).inner ℝ
        (hasDerivWithinAt_const r (Icc c d) w)
      have hz' : Qo (fun s => inner ℝ (A s v) w) 0 (Icc c d) r := by
        simpa only [A, fQU] using hz
      have heq := (hp.derivWithin (uniqueDiffOn_Icc hcd r hr)).symm.trans
        (hz'.derivWithin (uniqueDiffOn_Icc hcd r hr))
      simpa only [inner_add_left, map_zero, inner_zero_left, inner_zero_right,
        add_zero, zero_add] using heq
  intro s hs t ht hst v hv
  rw [a9b] at hv ⊢
  by_cases hst' : s = t
  · rw [hst']
    exact hv
  have gAQ : s < t := lt_of_le_of_ne hst hst'
  have hat : a < t := hs.1.trans_lt gAQ
  have aeP (r : ℝ) (hr : r ∈ Ioc a t) : ∀ w, (F.connection r).e4 x v w = 0 := by
    by_cases hrt : r = t
    · rw [hrt]
      exact hv
    have hrt' : r < t := lt_of_le_of_ne hr.2 hrt
    let v₀ := e.continuousLinearMapAt ℝ x v
    have hv₀ : A t v₀ = 0 := by
      apply (gAJ (F.connection t) x hx v₀).mpr
      change ∀ w, (F.connection t).e4 x (e.symmL ℝ x (e.continuousLinearMapAt ℝ x v)) w = 0
      rw [e.symmL_continuousLinearMapAt hx]
      exact hv
    have hrv := aNB hr.1 ht.2 hrt' (left_mem_Icc.mpr hr.2) (right_mem_Icc.mpr hr.2) hr.2 hv₀
    have h := (gAJ (F.connection r) x hx v₀).mp hrv
    change ∀ w, (F.connection r).e4 x (e.symmL ℝ x (e.continuousLinearMapAt ℝ x v)) w = 0 at h
    rwa [e.symmL_continuousLinearMapAt hx] at h
  intro w
  have heq : EqOn (fun r => (F.connection r).e4 x v w) (fun _ => 0) (Ioc a t) :=
    fun r hr => aeP r hr w
  apply heq.of_subset_closure _ continuousOn_const Ioc_subset_Icc_self
    (by rw [closure_Ioc hat.ne]) ⟨hs.1, hst⟩
  intro r hr
  exact ((hC.e4_evolution n M (Icc a b) F r
    ⟨hr.1, hr.2.trans ht.2⟩ x v w).continuousWithinAt).mono (Icc_subset_Icc_right ht.2)
end PoincareMT.bY.Splitting
end
end
section
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u
namespace PoincareMT.bY.Splitting
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem vLI
    (hC : ai0.{u}) {a b : ℝ} (hab : a < b)
    (F : bY n M (Icc a b))
    (hsec : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (hdim : ∀ x y, at3 (F.connection b) x = at3 (F.connection b) y)
    (x : M) (v : Qc (𝓡 n) x)
    (hv : (F.connection b).e4 x v v = 0)
    (u w : Qc (𝓡 n) x) :
    (F.connection b).j7 (F.connection b).v9
      x ![u, v, w] = 0 := by
  have hD := hC.acO n M (F.metric b) (F.connection b)
  have m5 (z : Qc (𝓡 n) x) : 0 ≤ (F.connection b).e4 x z z :=
    Finset.sum_nonneg fun i _ => hsec b ⟨hab.le, le_rfl⟩ x z
      ((F.metric b).orthonormalBasis x i)
  obtain ⟨U, V, hU, hxU, hV, hVx, aag⟩ :=
    lye (F.connection b) hD
      (Eventually.of_forall fun y => hdim y x) v
      (dSn _ hD x m5 hv)
  have hn : ∀ᶠ y in 𝓝 x, (F.connection b).e4 y (V y) (V y) = 0 :=
    Filter.mem_of_superset (hU.mem_nhds hxU) fun y hy => aag y hy (V y)
  simpa only [hVx] using
    (o2O hC hab F hsec V
      ((hV x hxU).contMDiffAt (hU.mem_nhds hxU)) hn u w).1
theorem vLJ
    (hC : ai0.{u}) {a b : ℝ} (hab : a < b)
    (F : bY n M (Icc a b))
    (hsec : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (hdim : ∀ x y, at3 (F.connection b) x = at3 (F.connection b) y)
    (x : M) (v : Qc (𝓡 n) x)
    (hv : (F.connection b).e4 x v v = 0) (w : Qc (𝓡 n) x) :
    (F.connection b).agS (F.connection b).v9 x ![v, w] = 0 := by
  have hD := hC.acO n M (F.metric b) (F.connection b)
  have m5 (z : Qc (𝓡 n) x) : 0 ≤ (F.connection b).e4 x z z :=
    Finset.sum_nonneg fun i _ => hsec b ⟨hab.le, le_rfl⟩ x z
      ((F.metric b).orthonormalBasis x i)
  obtain ⟨U, V, hU, hxU, hV, hVx, aag⟩ :=
    lye (F.connection b) hD
      (Eventually.of_forall fun y => hdim y x) v
      (dSn _ hD x m5 hv)
  have hV' := (hV x hxU).contMDiffAt (hU.mem_nhds hxU)
  have hn : ∀ᶠ y in 𝓝 x, (F.connection b).e4 y (V y) (V y) = 0 :=
    Filter.mem_of_superset (hU.mem_nhds hxU) fun y hy => aag y hy (V y)
  have hDV (u : Qc (𝓡 n) x) :
      (F.connection b).e4 x ((F.connection b).connection V x u)
        ((F.connection b).connection V x u) = 0 :=
    jBu hC hab F hsec V hV' hn u _
  have fO : ∀ᶠ y in 𝓝 x, ∀ z : Qc (𝓡 n) y,
      (F.connection b).e4 y z z = 0 → ∀ u w,
        (F.connection b).j7 (F.connection b).v9
          y ![u, z, w] = 0 :=
    Eventually.of_forall fun y z hz u w =>
      vLI hC hab F hsec hdim y z hz u w
  unfold aO.agS
  apply Finset.sum_eq_zero
  intro i _
  change (F.connection b).j7
    ((F.connection b).j7 (F.connection b).v9) x
    ![(F.metric b).orthonormalBasis x i, (F.metric b).orthonormalBasis x i, v, w] = 0
  simpa only [hVx] using vLK
    (F.connection b) hD V hV' hn hDV fO
    ((F.metric b).orthonormalBasis x i) ((F.metric b).orthonormalBasis x i) w
theorem vLL
    (hC : ai0.{u}) {a b : ℝ}
    (F : bY n M (Icc a b))
    (hsec : ∀ t ∈ Icc a b, (F.connection t).ahW)
    (hdim : ∀ t ∈ Ioc a b, ∀ x y,
      at3 (F.connection t) x = at3 (F.connection t) y)
    {t : ℝ} (ht : t ∈ Ioc a b) (x : M) (v : Qc (𝓡 n) x)
    (hv : (F.connection t).e4 x v v = 0) (w : Qc (𝓡 n) x) :
    Qo (fun s => (F.connection s).e4 x v w) 0 (Icc a b) t := by
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  let G := Poincare.Geometry.bY.ad8.asr F hsub ordConnected_Icc
    ⟨a, left_mem_Icc.mpr ht.1.le, t, right_mem_Icc.mpr ht.1.le, ht.1.ne⟩
  have bgJ := vLJ hC ht.1 G
    (fun r hr => hsec r (hsub hr)) (hdim t ht) x v hv w
  have a2z := o2P (F.connection t)
    (hC.acO n M (F.metric t) (F.connection t)) x
    (hsec t ⟨ht.1.le, ht.2⟩ x) hv w
  have h := hC.e4_evolution n M (Icc a b) F t ⟨ht.1.le, ht.2⟩ x v w
  change (F.connection t).agS (F.connection t).v9 x ![v, w] = 0 at bgJ
  simpa only [bgJ, a2z, add_zero] using h
end PoincareMT.bY.Splitting
end
section
set_option backward.isDefEq.respectTransparency true
open scoped Manifold ContDiff
universe u
namespace PoincareMT
noncomputable def x8S
    (P02 : bLV.{u}) (G53 : esr.{u})
    {g₀ : k5} (D : ayb.{u} g₀)
    (L : bIG D.flow) (P : dBn D.flow L)
    {T : ℝ} (A : aMw D.flow T P.witness)
    (S : Set.Icc (0 : ℝ) T) (hS : S.1 ∈ D.flow.lG)
    [Nonempty (D.flow.slice S.1).carrier] : d7N D S.1 hS := by
  let l6C : Set.Icc (0 : ℝ) T :=
    ⟨(D.flow.event S.1 hS).kQ,
      (D.flow.event S.1 hS).ayz,
      (D.flow.event S.1 hS).ag9.le.trans S.2.2⟩
  let parent := A.component l6C
  let child := A.component S
  letI : SimplyConnectedSpace parent.carrier.carrier :=
    P.jzE l6C.1 (A.afN l6C.2) parent
  letI : SimplyConnectedSpace child.carrier.carrier :=
    P.jzE S.1 (A.afN S.2) child
  exact
    { topology := Classical.choice (L.fZt S.1 hS)
      parent := parent
      child := child
      x8T := by
        rw [← P.l6p S.1 hS (inferInstance : Nonempty (D.flow.slice S.1).carrier)]
        exact ⟨A.eV2 S hS inferInstance,
          A.jW6 S hS inferInstance,
          (A.l6o S hS inferInstance).1.symm⟩
      admissible := L.admissible
      cAu := fun t => l6D parent ((D.flow.event S.1 hS).aiO.metric t)
      bSW := l6D child (D.flow.metric S.1)
      jAk := fun t => pUL parent
        ((D.flow.event S.1 hS).aiO.metric t.1)
      jAf := pUL child (D.flow.metric S.1)
      separating := x8U P02 G53 D S.1 hS parent
      retained := {x | parent.inclusion x ∈ interior (D.flow.event S.1 hS).acu ∧
        (D.flow.event S.1 hS).abT.map (parent.inclusion x) ∈ Set.range child.inclusion}
      c2l := rfl
      dFA := x8V D S.1 hS parent child
      bUc := fun _ hx => hx.1
      iz0 := fun _ hx => hx.2
      inherited := A.pUt S hS inferInstance
      gxa := inferInstance
      fNj := inferInstance
      fZw := Classical.choice (x8W parent) }
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.je
open Proofs.je
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "V" => n6
theorem pKF {H s u : ℝ}
    (hH : 0 < H) (hs : 0 ≤ s) (hu : u ∈ Icc (-H * s) 0) :
    ∃ w ∈ Icc (0 : ℝ) 1, u = -H * s * (1 - w) ∧ s + u / H = s * w := by
  by_cases hs0 : s = 0
  · have hu0 : u = 0 := le_antisymm hu.2 (by simpa only [hs0, mul_zero] using hu.1)
    exact ⟨1, by norm_num, by simp [hs0, hu0], by simp [hs0, hu0]⟩
  · have agR : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    let w := 1 + u / (H * s)
    have hprod : 0 < H * s := mul_pos hH agR
    have hw0 : 0 ≤ w := by
      have h := (le_div_iff₀ hprod).mpr (show (-1 : ℝ) * (H * s) ≤ u by linarith only [hu.1])
      dsimp only [w]
      linarith only [h]
    have hw1 : w ≤ 1 := by
      have h := div_nonpos_of_nonpos_of_nonneg hu.2 hprod.le
      dsimp only [w]
      linarith only [h]
    refine ⟨w, ⟨hw0, hw1⟩, ?_, ?_⟩
    · dsimp only [w]
      field_simp [hH.ne', hs0]
      ring
    · dsimp only [w]
      field_simp [hH.ne', hs0]
theorem xBy {H H0 s v d w : ℝ}
    (hH : 0 < H) (hHL : H ≤ H0 + 1) (hv : 0 ≤ v)
    (hs : |s - v| ≤ d) (jg : |H - H0| ≤ d) (hw : w ∈ Icc (0 : ℝ) 1) :
    |(-H * s * (1 - w)) - (-H0 * v * (1 - w))| ≤ (H0 + 1 + v) * d := by
  have hprod : |H * s - H0 * v| ≤ (H0 + 1 + v) * d := by
    have heq : H * s - H0 * v = H * (s - v) + (H - H0) * v := by ring
    rw [heq]
    calc
      _ ≤ |H * (s - v)| + |(H - H0) * v| := abs_add_le _ _
      _ = H * |s - v| + |H - H0| * v := by
        rw [abs_mul, abs_mul, abs_of_pos hH, abs_of_nonneg hv]
      _ ≤ (H0 + 1) * d + d * v := add_le_add
        (mul_le_mul hHL hs (abs_nonneg _) (hH.le.trans hHL))
        (mul_le_mul_of_nonneg_right jg hv)
      _ = _ := by ring
  have heq : (-H * s * (1 - w)) - (-H0 * v * (1 - w)) =
      -(H * s - H0 * v) * (1 - w) := by ring
  rw [heq, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hw.2)]
  exact ((mul_le_mul_of_nonneg_left (show 1 - w ≤ 1 by linarith only [hw.1])
    (abs_nonneg (H * s - H0 * v))).trans_eq (mul_one _)).trans hprod
theorem xEL (B : abl)
    (c : ℝ) (q : aZ) (p : V) (a b : Fin 3) :
    vh (awJ 1 c B) (chartAt E₂ q) p a b =
      vh B (chartAt E₂ q) (p + (0, c)) a b := by
  simp only [vh, awJ, ayO,
    bDr, one_smul, ContinuousLinearMap.fst_prod_snd,
    ContinuousLinearMap.id_apply, Prod.fst_add, Prod.snd_add]
  congr 2
  · exact congrArg (chartAt E₂ q).symm (add_zero p.1).symm
  · ring
  · exact congrArg (fun y : E₂ => (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ q).symm y)
      (oK a).1) (add_zero p.1).symm
  · exact congrArg (fun y : E₂ => (mfderiv (𝓡 2) (𝓡 2) (chartAt E₂ q).symm y)
      (oK b).1) (add_zero p.1).symm
theorem xBz (B D : abl)
    (c : ℝ) (q : aZ) (r : ℝ) (j : ℕ) (a b : Fin 3) :
    iteratedFDeriv ℝ j (fun y =>
      vh (awJ 1 c B) (chartAt E₂ q) y a b -
      vh (awJ 1 c D) (chartAt E₂ q) y a b)
      (0, r) =
      iteratedFDeriv ℝ j (fun y =>
        vh B (chartAt E₂ q) y a b -
        vh D (chartAt E₂ q) y a b) (0, r + c) := by
  simp only [xEL]
  simpa only [Prod.mk_add_mk, zero_add] using iteratedFDeriv_comp_add_right (𝕜 := ℝ)
    (f := fun y : V => vh B (chartAt E₂ q) y a b -
      vh D (chartAt E₂ q) y a b) j (0, c) (0, r)
end PoincareMT.je
end
section
open Set Filter
open scoped Manifold ContDiff BigOperators Topology
namespace PoincareMT.Proofs.je
open nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "V" => n6
noncomputable def c2Q (v : ℝ) {r : ℕ} (a : Fin r → Fin 3) : ℝ :=
  v * if ∀ i, a i = 2 then 1 else 0
theorem xwK
    (u v : ℝ) (q : aZ) {r : ℕ}
    (T : V → (Fin r → Fin 3) → ℝ) (p : V) (a : Fin (r + 1) → Fin 3) :
    awk u (chartAt E₂ q)
        (fun y b => T y b + c2Q v b) p a =
      awk u (chartAt E₂ q) T p a := by
  have hzero (i : Fin r) (j : Fin 3) :
      akc u (chartAt E₂ q) p j (a 0) (a i.succ) *
        c2Q v (Function.update (fun k => a k.succ) i j) = 0 := by
    by_cases h : ∀ k, Function.update (fun k => a k.succ) i j k = 2
    · have hj : j = 2 := by simpa only [Function.update_self] using h i
      rw [jTG u q p j (a 0) (a i.succ) (Or.inl hj), zero_mul]
    · simp only [c2Q, if_neg h, mul_zero]
  simp only [awk, fderiv_add_const]
  simp_rw [mul_add, hzero, add_zero]
theorem pH0
    (u : ℝ) (q : aZ) {r : ℕ} {T S : V → (Fin r → Fin 3) → ℝ} {p : V}
    (h : ∀ a, (fun y => T y a) =ᶠ[𝓝 p] fun y => S y a)
    (a : Fin (r + 1) → Fin 3) :
    awk u (chartAt E₂ q) T p a =
      awk u (chartAt E₂ q) S p a := by
  unfold awk
  rw [(h (fun i => a i.succ)).fderiv_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun v => akc u (chartAt E₂ q) p j
    (a 0) (a i.succ) * v) (h (Function.update (fun k => a k.succ) i j)).self_of_nhds
theorem pH1
    (lambda c : ℝ) {u : ℝ} (hu : u < 1)
    (B : e8 → V →L[ℝ] V →L[ℝ] ℝ)
    (q : aZ) {U : Set V} (hU : IsOpen U)
    (hB : ∀ i j : Fin 3, ContDiffOn ℝ ∞
      (fun y => vh (fun z v w => B z v w) (chartAt E₂ q) y i j) U)
    (k : ℕ) (p : V) (hp : aCj lambda c p ∈ U)
    (a : Fin (2 + (k + 1)) → Fin 3) :
    abt u (chartAt E₂ q)
        (awJ lambda c (fun z v w => B z v w)) (k + 1) p a =
      cCq lambda c
        (abt u (chartAt E₂ q) (fun z v w => B z v w) (k + 1)) p a := by
  have hsmooth (j : ℕ) (b : Fin (2 + j) → Fin 3) (y : V) (hy : y ∈ U) :
      Qu ℝ ∞ (fun z => abt u (chartAt E₂ q)
        (fun z v w => B z v w) j z b) y :=
    nD.irp hu q
      (fun i l => ((hB i l).contDiffAt (hU.mem_nhds hy)).sub
        (a22 u q i l).contDiffAt) j b
  induction k generalizing p with
  | zero =>
    have heq : abt u (chartAt E₂ q)
        (awJ lambda c (fun z v w => B z v w)) 0 =
        fun y b => cCq lambda c
          (abt u (chartAt E₂ q) (fun z v w => B z v w) 0) y b +
          c2Q (lambda ^ 2 - 1) b := by
      funext y b
      simpa only [c2Q, Nat.add_zero, Fin.forall_fin_two] using
        lXB lambda c u B q y b
    change awk u (chartAt E₂ q)
        (abt u (chartAt E₂ q)
          (awJ lambda c (fun z v w => B z v w)) 0) p a = _
    rw [heq, xwK]
    exact pHE lambda c u q _ p
      (fun b => (hsmooth 0 b _ hp).differentiableAt (by simp)) a
  | succ k ih =>
    have hA : Qk (aCj lambda c) :=
      continuous_fst.prodMk ((continuous_const.mul continuous_snd).add continuous_const)
    have heq (b : Fin (2 + (k + 1)) → Fin 3) :
        (fun y => abt u (chartAt E₂ q)
          (awJ lambda c (fun z v w => B z v w)) (k + 1) y b) =ᶠ[𝓝 p]
        fun y => cCq lambda c
          (abt u (chartAt E₂ q)
            (fun z v w => B z v w) (k + 1)) y b := by
      filter_upwards [hA.continuousAt.eventually (hU.mem_nhds hp)] with y hy
      exact ih y hy b
    change awk u (chartAt E₂ q)
        (abt u (chartAt E₂ q)
          (awJ lambda c (fun z v w => B z v w)) (k + 1)) p a = _
    rw [pH0 u q heq]
    exact pHE lambda c u q _ p
      (fun b => (hsmooth (k + 1) b _ hp).differentiableAt (by simp)) a
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem xwi
    {g h : RiemannianMetric 3 M} (N : d9 g) (D : aO h)
    (hR : 0 < D.aF N.center)
    (lZ : acF N.epsilon 0 (fun z v w =>
      D.aF N.center * oP h N.cO z v w)) :
    ∃ N' : d9 h, N'.epsilon = N.epsilon ∧ N'.center = N.center ∧
      N'.carrier = N.carrier ∧ N'.cO = N.cO ∧
      N'.dD = N.dD ∧ N'.lK = N.lK ∧
      N'.connection = D ∧ HEq N'.coordinate N.coordinate := by
  have jg : (D.aF N.center ^ (-1 / 2 : ℝ))⁻¹ ^ 2 =
      D.aF N.center := by
    rw [inv_pow, ← Real.rpow_mul_natCast hR.le (-1 / 2) 2]
    norm_num [Real.rpow_neg_one]
  let N' : d9 h := {
    epsilon := N.epsilon
    epsilon_pos := N.epsilon_pos
    aiJ := N.aiJ
    scale := D.aF N.center ^ (-1 / 2 : ℝ)
    iO := Real.rpow_pos_of_pos hR _
    center := N.center
    connection := D
    aiy := hR
    aye := rfl
    carrier := N.carrier
    rO := N.rO
    coordinate := N.coordinate
    cO := N.cO
    cO_eq := N.cO_eq
    acz := N.acz
    dD := N.dD
    aa3 := N.aa3
    dD_left := N.dD_left
    dD_right := N.dD_right
    afX := N.afX
    lK := N.lK
    amF := N.amF
    aay := N.aay
    abQ := N.abQ
    aj0 := ⟨by simpa only [jg] using lZ⟩ }
  exact ⟨N', rfl, rfl, rfl, rfl, rfl, rfl, rfl, HEq.rfl⟩
theorem xwj
    (hC : kD.{u}) {J : Set ℝ} (F : bY 3 M J) (x : M) :
    Qk (fun s : J => (F.connection s.val).aF x) := by
  have hmap : Qk (fun s : J => (s.val, x)) :=
    continuous_subtype_val.prodMk continuous_const
  have hscalar : Qq
      (fun p : ℝ × M => (F.connection p.1).aF p.2) (J ×ˢ univ) :=
    (hC.azp 3 M J F).continuousOn
  have h := hscalar.comp_continuous hmap (fun s => ⟨s.property, mem_univ x⟩)
  exact h
theorem pHl [T3Space M]
    (hC : kD.{u}) {a b : ℝ} (hab : a < b)
    (F : bY 3 M (Icc a b)) (t : Icc a b)
    (N : d9 (F.metric t.val)) (aeS : N.connection = F.connection t.val)
    {K : Set M} (hK : Ja K) (hNK : N.carrier ⊆ K) :
    ∀ᶠ s : Icc a b in 𝓝 t, ∃ N' : d9 (F.metric s.val),
      N'.epsilon = N.epsilon ∧ N'.center = N.center ∧ N'.carrier = N.carrier ∧
      N'.cO = N.cO ∧ N'.dD = N.dD ∧
      N'.lK = N.lK ∧ N'.connection = F.connection s.val ∧
      HEq N'.coordinate N.coordinate := by
  let lambda : Icc a b → ℝ := fun s => (F.connection s.val).aF N.center
  have aaY : Qk lambda := xwj hC F N.center
  have mo : 0 < lambda t := by
    change 0 < (F.connection t.val).aF N.center
    rw [← aeS]
    exact N.aiy
  have hvalue : lambda t = N.scale⁻¹ ^ 2 := by
    change (F.connection t.val).aF N.center = N.scale⁻¹ ^ 2
    rw [← aeS, N.aye, inv_pow,
      ← Real.rpow_mul_natCast N.aiy.le (-1 / 2) 2]
    norm_num [Real.rpow_neg_one]
  filter_upwards [aaY.continuousAt.eventually (Ioi_mem_nhds mo),
    xvH hab F t N hK hNK lambda
      aaY.continuousAt hvalue] with s hs lZ
  exact xwi N (F.connection s.val) hs lZ
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.je
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M] [Qd E₃ M]
  [Qe (𝓡 3) ∞ M]
theorem xwr [T2Space M]
    {a b : ℝ} (hab : a < b) (F : bY 3 M (Icc a b))
    {g0 : RiemannianMetric 3 M} (N : d9 g0)
    (m : ℕ) (hm : m ≤ Nat.floor N.epsilon⁻¹)
    (p : M) {H : Set E₃} (hH : Ja H)
    (hHt : H ⊆ (extChartAt (𝓡 3) p).target) {rho : ℝ} (jD : 0 < rho) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      |s - t| < delta → ∀ (q : aZ) (z : ℝ),
        z ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ →
        N.cO (q, z) ∈ (extChartAt (𝓡 3) p).source →
        (extChartAt (𝓡 3) p) (N.cO (q, z)) ∈ H →
        ∀ j ≤ m, ∀ i l : Fin 3, ‖iteratedFDeriv ℝ j (fun y =>
          vh (oP (F.metric s) N.cO)
              (chartAt E₂ q) y i l -
            vh (oP (F.metric t) N.cO)
              (chartAt E₂ q) y i l) (0, z)‖ < rho := by
  obtain ⟨C, hC, hbound⟩ := xws N m hm p hH hHt
  let eta := rho / (C + 1)
  have jh : 0 < eta := div_pos jD (by positivity)
  have cQ : C * eta < rho := by
    have heq : (C + 1) * eta = rho := by dsimp only [eta]; field_simp
    nlinarith
  obtain ⟨delta, hdelta, hmod⟩ := pFE hab F
    (isOpen_extChartAt_target p) (contMDiffOn_extChartAt_symm p) hH hHt m jh
  refine ⟨delta, hdelta, ?_⟩
  intro s hs t ht hst q z hz hsource hcenter j hj i l
  exact (hbound (F.metric s) (F.metric t) eta jh.le
    (fun x hx k hk => (hmod s hs t ht hst x hx k hk).le)
    q z hz hsource hcenter j hj i l).trans_lt cQ
end PoincareMT.Proofs.je
end
section
open Set
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.je
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem pN7
    {x y : M} (hx : x ∈ N.carrier) (hy : y ∈ N.carrier)
    (ju : (N.dD x).2 = (N.dD y).2) :
    (g.edist x y).toReal ≤ 20 * N.scale := by
  have jg := N.iO
  have hroot : Real.sqrt (1 + N.epsilon) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · linarith [N.aiJ]
  have xPd : Real.sqrt 2 ≤ 2 := by norm_num
  have hangle : Real.sqrt 2 * (Real.pi + 1) ≤ 10 := by
    calc
      _ ≤ 2 * 5 := mul_le_mul xPd (by linarith [Real.pi_le_four])
        (by positivity) (by norm_num)
      _ = 10 := by norm_num
  have xg : N.scale * Real.sqrt (1 + N.epsilon) *
      (Real.sqrt 2 * (Real.pi + 1)) ≤ 20 * N.scale := by
    calc
      _ ≤ (N.scale * 2) * 10 := mul_le_mul
        (mul_le_mul_of_nonneg_left hroot N.iO.le) hangle
        (by positivity) (by positivity)
      _ = _ := by ring
  have uj := (bqQ (g := g) N.carrier x y).trans
    (N.cma hx hy)
  simp only [ju, sub_self, abs_zero, zero_add] at uj
  have hbound := uj.trans (ENNReal.ofReal_le_ofReal xg)
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 20 * N.scale)] using
    ENNReal.toReal_mono                  ENNReal.ofReal_ne_top hbound
theorem pN6
    (hepsilon : N.epsilon ≤ 1 / 100) {gamma : ℝ → M} {s : ℝ} (hs : 0 ≤ s)
    (kN : g.og gamma (Icc 0 s))
    (o7 : MapsTo gamma (Icc 0 s) N.carrier)
    (oM : ∀ t ∈ Icc 0 s,
      g.cV (gamma t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) gamma t 1) = 1)
    (hstart : gamma 0 = N.center)
    (fq : |(N.dD (gamma s)).2| = N.epsilon⁻¹ / 2) :
    25 * N.scale ≤ s := by
  have oQ := N.epsilon_pos
  have cg5 := ((N.aDr N.center).mp N.aay).2
  have aWY := N.iok hs kN o7 oM
  rw [hstart, cg5, sub_zero, fq] at aWY
  have hroot : 1 / 2 ≤ Real.sqrt (1 - N.epsilon) := by
    have yT := Real.sq_sqrt (show 0 ≤ 1 - N.epsilon by linarith)
    nlinarith [Real.sqrt_nonneg (1 - N.epsilon)]
  have xg : 0 < N.scale * Real.sqrt (1 - N.epsilon) :=
    mul_pos N.iO (Real.sqrt_pos.mpr (by linarith))
  have abK := (le_inv_mul_iff₀ xg).mp aWY
  have nW := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hroot N.iO.le)
    (by positivity : 0 ≤ N.epsilon⁻¹ / 2)).trans abK
  have hinv : 100 ≤ N.epsilon⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ N.epsilon_pos).mpr
    linarith
  have ad7 := mul_le_mul_of_nonneg_left hinv N.iO.le
  nlinarith
end PoincareMT.je
end
section
open Set Filter TopologicalSpace VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.je
open Poincare.Geometry.Manifold.ahV
theorem xoR
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {g : RiemannianMetric n M} (D : aO g) (hg : mC g)
    (V : (x : M) → TangentSpace (𝓡 n) x)
    (hV : ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% V))
    (hunit : ∀ x, g.inner x (V x) (V x) = 1)
    (aum : ∀ x v, D.connection V x v = 0) (p : M) :
    let C := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
    let gC := g.aFF p
    let W := mpullback (𝓡 n) (𝓡 n) (Subtype.val : C → M) V
    ConnectedSpace C ∧ mC gC ∧
      ContMDiff (𝓡 n) ((𝓡 n).prod (𝓡 n)) ∞ (T% W) ∧
      ∀ x : C, W x = V x.val ∧ gC.inner x (W x) (W x) = 1 ∧
        ∀ v, gC.abj.connection W x v = 0 := by
  let C := Poincare.atD (EuclideanSpace ℝ (Fin n)) p
  let gC := g.aFF p
  let W := mpullback (𝓡 n) (𝓡 n) (Subtype.val : C → M) V
  have hi := Poincare.auM (𝓡 n) C
  have hinv (x : C) : (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : C → M) x).IsInvertible :=
    ⟨hi.mfderivToContinuousLinearEquiv (by simp) x, rfl⟩
  have hm (x : C) (v w : TangentSpace (𝓡 n) x) :
      gC.inner x v w = g.inner x.val
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : C → M) x v)
        (mfderiv (𝓡 n) (𝓡 n) (Subtype.val : C → M) x w) := rfl
  have d7 (x : C) (v w : TangentSpace (𝓡 n) x) :
      gC.inner x v w = g.inner x.val v w := by
    simpa only [bVA] using hm x v w
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · exact RiemannianMetric.jey isClosed_connectedComponent
      g gC hm hg
  · intro x
    exact (hV x.val).mpullback_vectorField_preimage
      (hi.contMDiff x) (hinv x) (by simp)
  · intro x
    have heq : W x = V x.val := jS4 C V x
    refine ⟨heq, ?_, ?_⟩
    · rw [d7]
      exact (congrArg (fun z : EuclideanSpace ℝ (Fin n) => g.inner x.val z z) heq).trans
        (hunit x.val)
    · intro v
      rw [pFk D C gC.abj d7 V x
        ((hV x.val).mdifferentiableAt (by simp))]
      exact aum x.val v
end PoincareMT.je
end
section
open Set
open scoped Manifold ContDiff
universe u v
namespace PoincareMT.je
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem xo0
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (cQ : 2 * epsilon < 1 / 2) :
    ∃ rho : ℝ, 0 < rho ∧ ∃ sigma : ℝ, 0 < sigma ∧ sigma ≤ 1 / 2 ∧
      ∀ (M : Type u) (X : Type v) [Qb M] [Qb X]
        [Qd E₃ M] [Qd E₃ X]
        [Qe (𝓡 3) ∞ M] [Qe (𝓡 3) ∞ X]
        (g : RiemannianMetric 3 M) (h : RiemannianMetric 3 X)
        (N : d9 g), N.epsilon = epsilon →
      ∀ (D : aO h) (phi : PartialDiffeomorph (𝓡 3) (𝓡 3) M X ∞),
      N.carrier ⊆ phi.source →
      (∀ (q : aZ) (z : ℝ), z ∈ Ioo (-(2 * epsilon)⁻¹) (2 * epsilon)⁻¹ →
        ∀ j ≤ Nat.floor (2 * epsilon)⁻¹, ∀ a b : Fin 3,
          ‖iteratedFDeriv ℝ j (fun y =>
            vh
                (fun z v w => N.scale⁻¹ ^ 2 *
                  oP h (phi ∘ N.cO) z v w)
                (chartAt E₂ q) y a b -
              vh
                (fun z v w => N.scale⁻¹ ^ 2 * oP g N.cO z v w)
                (chartAt E₂ q) y a b) (0, z)‖ ≤ rho) →
      |N.scale ^ 2 * D.aF (phi N.center) - 1| ≤ sigma →
      ∃ E : d9 h,
        E.epsilon = 2 * epsilon ∧ E.center = phi N.center ∧ E.connection = D ∧
        E.carrier = phi '' N.region (-(2 * epsilon)⁻¹) (2 * epsilon)⁻¹ ∧
        E.cO = phi ∘ N.cO := by
  obtain ⟨rho, jD, sigma, oO, dqv, aC5⟩ :=
    xo4 hepsilon
  refine ⟨rho, jD, sigma, oO, dqv, ?_⟩
  intro M X _ _ _ _ _ _ g h N hN D phi hsource nQ aam
  let B0 : abl := fun z v w => N.scale⁻¹ ^ 2 *
    oP g N.cO z v w
  have hB0 : acF epsilon 0 B0 := by
    simpa only [← hN] using N.aj0.1
  let B : abl := fun z v w => N.scale⁻¹ ^ 2 *
    oP h (phi ∘ N.cO) z v w
  have hsmooth : Qf Ic (𝓡 3) ∞ (phi ∘ N.cO)
      (univ ×ˢ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) :=
    phi.contMDiffOn_toFun.comp N.acz
      (fun _ hz => hsource (N.a4z hz.2))
  have hB : akJ (2 * epsilon) B := by
    have hs := (nD.b2g h hsmooth).const_mul
      (beta := N.scale⁻¹ ^ 2)
    rw [hN] at hs
    exact hs.dT6 hepsilon (by linarith)
  let beta := N.scale ^ 2 * D.aF (phi N.center)
  have iu4 : 0 < beta := by
    have hh := (abs_le.mp (aam.trans dqv)).1
    dsimp only [beta]
    linarith
  have hR : 0 < D.aF (phi N.center) := by
    by_contra hnot
    have hh := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg N.scale) (le_of_not_gt hnot)
    exact (not_lt_of_ge hh) iu4
  have lZ := aC5 B0 hB0 B hB nQ beta aam
  have aiA : acF (2 * N.epsilon) 0 (fun z v w =>
      D.aF (phi N.center) *
        oP h (phi ∘ N.cO) z v w) := by
    rw [hN]
    have heq : (fun z v w => beta * B z v w) = fun z v w =>
        D.aF (phi N.center) *
          oP h (phi ∘ N.cO) z v w := by
      funext z v w
      dsimp only [beta, B]
      field_simp [N.iO.ne']
    rwa [heq] at lZ
  obtain ⟨E, hE⟩ := xo5 N D phi
    (by simpa only [hN] using cQ) (fun _ hx => hsource hx.1) hR aiA
  exact ⟨E, by simpa only [hN] using hE⟩
end PoincareMT.je
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.alE.bnc
namespace brq
variable {F : kW.{u}} {W : al9 F} {T : ℝ}
    (hT : T ∈ F.lG) [Nonempty (F.slice T).carrier] (hTW : T ∈ W.interval)
theorem yaD : Nonempty (carrier hT).carrier := by
  obtain ⟨y, hy⟩ := (F.event T hT).pVu
  exact ⟨(F.event T hT).abT.fZE.symm ⟨y, hy⟩⟩
def edg : (carrier hT).carrier → (slice W T).carrier :=
  fun x => ⟨(F.event T hT).abT.map x.val, hTW, by
    rw [gJH F T hT]
    exact (F.event T hT).abT.mapsTo_interior x.property⟩
@[simp] theorem aflj (x : (carrier hT).carrier) :
    forward W T (edg hT hTW x) = (F.event T hT).abT.map x.val := rfl
theorem pVy : Ql (𝓡 3) (𝓡 3) ∞ (edg hT hTW) :=
  (ContMDiff.subtypeVal_comp_iff (cTJ W T) _).mp
    (F.event T hT).abT.fov.contMDiff
theorem yaE : Topology.IsOpenEmbedding (edg hT hTW) := by
  apply Topology.IsOpenEmbedding.of_comp _ (az5 W T)
  exact isOpen_interior.isOpenEmbedding_subtypeVal.comp
    (F.event T hT).abT.fZE.toHomeomorph.isOpenEmbedding
theorem yaF : Function.Surjective (edg hT hTW) := by
  intro y
  have hy : y.val ∈ interior (F.event T hT).at5 := by
    simpa only [gJH F T hT] using y.property.2
  obtain ⟨x, hx, hxy⟩ := (F.event T hT).abT.image_interior.symm ▸ hy
  exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
theorem yaG (x : (carrier hT).carrier) (v w : Qc (𝓡 3) x) :
    (metric W T).inner (edg hT hTW x)
      (mfderiv (𝓡 3) (𝓡 3) (edg hT hTW) x v)
      (mfderiv (𝓡 3) (𝓡 3) (edg hT hTW) x w) =
      (F.metric T).inner ((F.event T hT).abT.dd2 x)
        (mfderiv (𝓡 3) (𝓡 3) (F.event T hT).abT.dd2 x v)
        (mfderiv (𝓡 3) (𝓡 3) (F.event T hT).abT.dd2 x w) := by
  have hderiv (z : Qc (𝓡 3) x) :
      mfderiv (𝓡 3) (𝓡 3) (forward W T) (edg hT hTW x)
        (mfderiv (𝓡 3) (𝓡 3) (edg hT hTW) x z) =
      mfderiv (𝓡 3) (𝓡 3) (F.event T hT).abT.dd2 x z :=
    (mfderiv_comp_apply x ((aa6 W T).mdifferentiable (by simp) _)
      ((pVy hT hTW).mdifferentiable (by simp) x) z).symm
  rw [← amg W T, hderiv v, hderiv w]
  rfl
end brq
namespace dVg
variable {F : kW.{u}} {W : al9 F} {T : ℝ}
    {hT : T ∈ F.lG} {hTW : T ∈ W.interval}
    [Nonempty (F.slice T).carrier] (A : dVg W hT hTW)
def identify (t : ℝ) (ht : t ∈ A.interval) :
    (brq.carrier hT).carrier → (slice W t).carrier := by
  by_cases hpre : t < T
  · exact brq.pre hT ⟨t, A.eV9 ⟨ht, hpre⟩⟩ ht.1
      (A.jXl ht hpre.ne)
  · by_cases hr : A.right ∈ W.interval
    · exact brq.post hT (A.fZI hr) ⟨t, le_of_not_gt hpre, ht.2.2.le⟩ ht.1
        (fun hs => A.gJK t ht.1 ht.2.1.le ht.2.2.le hs)
    · have heq : t = T := le_antisymm
        ((A.gJL.resolve_left hr) t ht.1) (le_of_not_gt hpre)
      subst t
      exact brq.edg hT hTW
theorem eV8 (t : ℝ) (ht : t ∈ A.interval) (hpre : t < T) :
    A.identify t ht = brq.pre hT ⟨t, A.eV9 ⟨ht, hpre⟩⟩ ht.1
      (A.jXl ht hpre.ne) := by
  simp only [identify, dif_pos hpre]
theorem fZJ (hr : A.right ∈ W.interval) (t : ℝ)
    (ht : t ∈ A.interval) (hpost : T ≤ t) :
    A.identify t ht =
      brq.post hT (A.fZI hr) ⟨t, hpost, ht.2.2.le⟩ ht.1
        (fun hs => A.gJK t ht.1 ht.2.1.le ht.2.2.le hs) := by
  simp only [identify, dif_neg (not_lt.mpr hpost), dif_pos hr]
theorem iAm (hr : A.right ∉ W.interval) :
    A.identify T A.agF = brq.edg hT hTW := by
  simp only [identify, dif_neg (lt_irrefl T), dif_neg hr]
theorem dE6 (t : ℝ) (ht : t ∈ A.interval) :
    Ql (𝓡 3) (𝓡 3) ∞ (A.identify t ht) := by
  by_cases hpre : t < T
  · rw [A.eV8 t ht hpre]
    exact brq.pVz _ _ _ _
  · by_cases hr : A.right ∈ W.interval
    · rw [A.fZJ hr t ht (le_of_not_gt hpre)]
      exact brq.pVA _ _ _ _ _
    · have heq : t = T := le_antisymm
        ((A.gJL.resolve_left hr) t ht.1) (le_of_not_gt hpre)
      subst t
      rw [A.iAm hr]
      exact brq.pVy _ _
theorem jXn (t : ℝ) (ht : t ∈ A.interval) :
    Topology.IsOpenEmbedding (A.identify t ht) := by
  by_cases hpre : t < T
  · rw [A.eV8 t ht hpre]
    exact brq.yaH _ _ _ _
  · by_cases hr : A.right ∈ W.interval
    · rw [A.fZJ hr t ht (le_of_not_gt hpre)]
      exact brq.yaI _ _ _ _ _
    · have heq : t = T := le_antisymm
        ((A.gJL.resolve_left hr) t ht.1) (le_of_not_gt hpre)
      subst t
      rw [A.iAm hr]
      exact brq.yaE _ _
theorem yaJ : Function.Surjective (A.identify T A.agF) := by
  by_cases hr : A.right ∈ W.interval
  · rw [A.fZJ hr T A.agF le_rfl]
    exact brq.yaK hT (A.fZI hr) hTW
  · rw [A.iAm hr]
    exact brq.yaF hT hTW
@[simp] theorem pVt (x : (brq.carrier hT).carrier) :
    forward W T (A.identify T A.agF x) = (F.event T hT).abT.map x.val := by
  by_cases hr : A.right ∈ W.interval
  · rw [A.fZJ hr T A.agF le_rfl]
    exact (A.fZI hr).bqI _
  · rw [A.iAm hr]
    rfl
theorem pVB (L : a6O 3 (F.slice T).carrier) :
    ∃ H : bY 3 (brq.carrier hT).carrier A.interval,
      ∀ t (ht : t ∈ A.interval) x (v w : Qc (𝓡 3) x),
        (metric W t).inner (A.identify t ht x)
          (mfderiv (𝓡 3) (𝓡 3) (A.identify t ht) x v)
          (mfderiv (𝓡 3) (𝓡 3) (A.identify t ht) x w) =
            (H.metric t).inner x v w := by
  by_cases hr : A.right ∈ W.interval
  · obtain ⟨H, hpre, hpost⟩ := A.yaz hr
    refine ⟨H, ?_⟩
    intro t ht x v w
    by_cases hlt : t < T
    · rw [A.eV8 t ht hlt, ← hpre ⟨ht, hlt⟩]
      exact brq.bhk hT ⟨t, A.eV9 ⟨ht, hlt⟩⟩ ht.1
        (A.jXl ht hlt.ne) x v w
    · rw [A.fZJ hr t ht (le_of_not_gt hlt),
        ← hpost ⟨ht, le_of_not_gt hlt⟩]
      exact brq.yaL hT (A.fZI hr)
        ⟨t, le_of_not_gt hlt, ht.2.2.le⟩ ht.1
        (fun hs => A.gJK t ht.1 ht.2.1.le ht.2.2.le hs) x v w
  · have yP := A.gJL.resolve_left hr
    obtain ⟨H, hpre, lH7⟩ := A.yaA L yP
    refine ⟨H, ?_⟩
    intro t ht x v w
    by_cases hlt : t < T
    · rw [A.eV8 t ht hlt, ← hpre ⟨ht, hlt⟩]
      exact brq.bhk hT ⟨t, A.eV9 ⟨ht, hlt⟩⟩ ht.1
        (A.jXl ht hlt.ne) x v w
    · have heq : t = T := le_antisymm (yP t ht.1) (le_of_not_gt hlt)
      subst t
      rw [A.iAm hr, brq.yaG]
      exact (lH7 x v w).symm
def flow (L : a6O 3 (F.slice T).carrier) :
    bY 3 (brq.carrier hT).carrier A.interval :=
  Classical.choose (A.pVB L)
theorem fZK (L : a6O 3 (F.slice T).carrier)
    (t : ℝ) (ht : t ∈ A.interval) (x : (brq.carrier hT).carrier)
    (v w : Qc (𝓡 3) x) :
    (metric W t).inner (A.identify t ht x)
      (mfderiv (𝓡 3) (𝓡 3) (A.identify t ht) x v)
      (mfderiv (𝓡 3) (𝓡 3) (A.identify t ht) x w) =
        ((A.flow L).metric t).inner x v w :=
  Classical.choose_spec (A.pVB L) t ht x v w
def box (L : a6O 3 (F.slice T).carrier) :
    c0H (slice W) (metric W) W.interval := by
  letI := brq.yaD hT
  exact {
    carrier := brq.carrier hT
    interval := A.interval
    bi9 := A.bi9
    flow := A.flow L
    forward := A.identify
    inverse t ht := Function.invFun (A.identify t ht)
    az5 := A.jXn
    aa6 := A.dE6
    yF t ht := ((A.flow L).metric t).fE3
      (metric W t) (A.dE6 t ht) (A.jXn t ht).injective
      (A.fZK L t ht)
    tA t ht := Function.leftInverse_invFun (A.jXn t ht).injective
    z7 t ht := by
      rintro _ ⟨x, rfl⟩
      rw [Function.leftInverse_invFun (A.jXn t ht).injective]
    amg := A.fZK L }
theorem pVv (L : a6O 3 (F.slice T).carrier) :
    Function.Surjective ((A.box L).forward T A.agF) := A.yaJ
theorem pVC (a b : ℝ) (hab : a < b)
    (hJ : Icc a b ⊆ F.vO) (hfree : Disjoint F.lG (Ioc a b))
    (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b)
    (hs' : s ∈ A.interval) (ht' : t ∈ A.interval)
    (x : (brq.carrier hT).carrier) :
    (F.am3 a b hab hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩
      (forward W s (A.identify s hs' x)) = forward W t (A.identify t ht' x) := by
  have aap : s < T ↔ t < T := by
    constructor
    · intro hsT
      by_contra htT
      exact Set.disjoint_left.mp hfree hT
        ⟨hs.1.trans_lt hsT, (le_of_not_gt htT).trans ht.2⟩
    · intro htT
      by_contra hsT
      exact Set.disjoint_left.mp hfree hT
        ⟨ht.1.trans_lt htT, (le_of_not_gt hsT).trans hs.2⟩
  by_cases hsT : s < T
  · have htT := aap.mp hsT
    rw [A.eV8 s hs' hsT, A.eV8 t ht' htT]
    exact brq.yaM hT a b hab hJ hfree
      ⟨s, A.eV9 ⟨hs', hsT⟩⟩ ⟨t, A.eV9 ⟨ht', htT⟩⟩ hs ht _ _ _ _ x
  · have htT : ¬ t < T := mt aap.mpr hsT
    by_cases hr : A.right ∈ W.interval
    · rw [A.fZJ hr s hs' (le_of_not_gt hsT),
        A.fZJ hr t ht' (le_of_not_gt htT)]
      exact brq.yaN hT A.dVh
        ((A.iAl hr).trans W.afN) (A.jXm hr)
        a b hab hJ hfree ⟨s, le_of_not_gt hsT, hs'.2.2.le⟩
        ⟨t, le_of_not_gt htT, ht'.2.2.le⟩ hs ht _ _ _ _ x
    · have yP := A.gJL.resolve_left hr
      have fZv : s = T := le_antisymm (yP s hs'.1) (le_of_not_gt hsT)
      have cZp : t = T := le_antisymm (yP t ht'.1) (le_of_not_gt htT)
      subst s
      subst t
      simp only [az4.transport, Diffeomorph.apply_symm_apply]
theorem yaw (L : a6O 3 (F.slice T).carrier) :
    jXj (A.box L) := A.pVC
theorem jXh (L : a6O 3 (F.slice T).carrier)
    {t : ℝ} (ht : t ∈ (A.box L).interval) (htS : t ∈ F.lG) : t = T :=
  A.gJK t ht.1 ht.2.1.le ht.2.2.le htS
end dVg
end PoincareMT.alE.bnc
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.bk1
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M} {N P : d9 g} (C : bk1 N)
theorem foA : IsOpen C.tail := by
  let : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (Qa ℝ (Fin 3)) M
  rw [C.arX]
  exact N.ctY.isClosed.isOpen_compl.connectedComponentIn
theorem l7o : Disjoint C.tail N.lK := by
  apply disjoint_left.mpr
  intro x hx
  rw [C.arX] at hx
  exact connectedComponentIn_subset _ _ hx
theorem fZO : closure C.tail = C.tail ∪ N.lK := by
  rw [closure_eq_self_union_frontier, C.frontier_eq]
theorem l7p :
    Disjoint (N.region (-N.epsilon⁻¹) 0) (closure C.tail) :=
  C.lJz.closure_right (adY.bXK _ _ _)
theorem ybR :
    N.carrier \ closure C.tail = N.region (-N.epsilon⁻¹) 0 := by
  apply Subset.antisymm
  · intro x hx
    refine ⟨hx.1, (N.aa3 x hx.1).2.1, ?_⟩
    apply lt_of_not_ge
    intro hnonneg
    rcases hnonneg.eq_or_lt with hz | hz
    · exact hx.2 (frontier_subset_closure (C.frontier_eq.symm ▸
        (adY.b2a N).mpr ⟨hx.1, hz.symm⟩))
    · exact hx.2 (subset_closure (C.dDZ
        ⟨hx.1, hz, (N.aa3 x hx.1).2.2⟩))
  · exact fun x hx => ⟨hx.1, disjoint_left.mp C.l7p hx⟩
theorem ybS (D : bk1 P)
    (ach : Disjoint N.carrier P.carrier) (htail : Disjoint C.tail D.tail) :
    Disjoint N.carrier (closure D.tail) := by
  have cW : Disjoint N.carrier (frontier D.tail) := by
    rw [D.frontier_eq]
    exact ach.mono_right P.abQ
  have hcenter : N.center ∉ closure D.tail := by
    rw [D.fZO]
    rintro (ht | hs)
    · exact disjoint_left.mp (htail.closure_left D.foA)
        (frontier_subset_closure (C.frontier_eq.symm ▸ N.aay)) ht
    · exact disjoint_left.mp ach
        (N.abQ N.aay) (P.abQ hs)
  have hsub : N.carrier ⊆ D.tail ∪ (closure D.tail)ᶜ := by
    intro x hx
    by_cases ht : x ∈ D.tail
    · exact Or.inl ht
    · exact Or.inr (fun hc => disjoint_left.mp cW hx
        ⟨hc, fun hi => ht (interior_subset hi)⟩)
  rcases N.aNT.isPreconnected.subset_or_subset
      D.foA isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) hsub with h | h
  · exact False.elim (hcenter (subset_closure
      (h (N.abQ N.aay))))
  · exact disjoint_left.mpr fun _ hx => h hx
end PoincareMT.bk1
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology BigOperators
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qi M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
theorem ydO
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (i j k : Fin 3) :
    |fderiv ℝ (fun p => vh N.azh
      (chartAt (Qa ℝ (Fin 2)) q) p j k) (0, s)
      (oK i)| ≤ 3 * N.epsilon := by
  have h := N.ydP q hs ![i, j, k]
  rw [N.pgw q hs] at h
  exact h
theorem ydQ
    (N : d9 g) (q : aZ) {s : ℝ}
    (hs : s ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (a : Fin 4 → Fin 3) :
    let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
    let E := fun (b : Fin 2 → Fin 3) p =>
      abt 0 c N.azh 0 p b
    |fderiv ℝ (fun p => fderiv ℝ (E (fun j => a j.succ.succ)) p
      (oK (a 1))) (0, s)
      (oK (a 0))| ≤ 6 * N.epsilon := by
  classical
  dsimp only
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) q
  let E := fun (b : Fin 2 → Fin 3) p =>
    abt 0 c N.azh 0 p b
  let J := fderiv ℝ (fun p => fderiv ℝ (E (fun j => a j.succ.succ)) p
    (oK (a 1))) (0, s)
    (oK (a 0))
  let R := fun (i : Fin 2) (d : Fin 3) =>
    fderiv ℝ (fun p => akc 0 c p d (a 1)
      (a i.succ.succ)) (0, s) (oK (a 0)) *
        E (Function.update (fun j => a j.succ.succ) i d) (0, s)
  have hzero (b : Fin 2 → Fin 3) : |E b (0, s)| ≤ 2 * N.epsilon :=
    N.pW1 q hs b
  have htwo :
      |abt 0 c N.azh 2 (0, s) a| ≤
        4 * N.epsilon := N.ydR q hs a
  have hR (i : Fin 2) : (∑ d : Fin 3, |R i d|) ≤ N.epsilon := by
    calc
      _ ≤ ∑ d : Fin 3, |fderiv ℝ (fun p => akc 0 c p d
          (a 1) (a i.succ.succ)) (0, s) (oK (a 0))| *
            (2 * N.epsilon) := by
        apply Finset.sum_le_sum
        intro d _
        dsimp only [R]
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (hzero (Function.update (fun j => a j.succ.succ) i d)) (abs_nonneg _)
      _ ≤ (1 / 2) * (2 * N.epsilon) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (ydH q s
            (a 1) (a i.succ.succ) (a 0)) (by positivity [N.epsilon_pos])
      _ = _ := by ring
  have hsum : |∑ i : Fin 2, ∑ d : Fin 3, R i d| ≤ 2 * N.epsilon := by
    calc
      _ ≤ ∑ i : Fin 2, |∑ d : Fin 3, R i d| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 2, ∑ d : Fin 3, |R i d| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 2, N.epsilon := Finset.sum_le_sum fun i _ => hR i
      _ = _ := by norm_num [Finset.sum_const, nsmul_eq_mul]
  have heq := N.lFy q hs a
  change abt 0 c N.azh 2 (0, s) a =
    J - ∑ i : Fin 2, ∑ d : Fin 3, R i d at heq
  have hJ : J = abt 0 c N.azh 2
      (0, s) a + ∑ i : Fin 2, ∑ d : Fin 3, R i d := by linarith
  change |J| ≤ _
  rw [hJ]
  exact (abs_add_le _ _).trans ((add_le_add htwo hsum).trans_eq (by ring))
end PoincareMT.d9
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aGO
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  {L : bjx H} {N : btY H}
  {F : kW.{u}} {I : aGo F T}
  (B : aGO H L N I)
  (K : aIR N.limit.extension (F.parameters.delta T))
  (A : aC8 F)
def jYk : rJ A.extended
    (N.limit.extension.extended.slice T) T (K.scale⁻¹ ^ 2) (Ioo (-1 : ℝ) 0) K.carrier :=
  A.c2r (B.foL K)
theorem yhh
    (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 0)
    (x : (N.limit.extension.extended.slice T).carrier) (hx : x ∈ K.carrier)
    (v w : Qc (𝓡 3) x) :
    (B.jYk K A).abL s hs x v w =
      K.alC.abL s ⟨hs.1, hs.2.le⟩ x v w :=
  (A.eaX (B.foL K) K.rO s hs x hx v w).trans
    (B.yhj K s hs x hx v w)
theorem yhk (sigma : Ico H.reference.kQ T)
    (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 0)
    (ht : T + s / (K.scale⁻¹ ^ 2) ∈ Ico sigma.val T)
    (x : (N.limit.extension.extended.slice T).carrier) (hx : x ∈ K.carrier) :
    (B.jYk K A).forward s hs x =
      A.identify (T + s / (K.scale⁻¹ ^ 2))
        ((B.foL K).afN ⟨s, hs, rfl⟩)
        (I.akS.bX2
          ⟨sigma.val, B.cvk.le.trans sigma.property.1, sigma.property.2⟩
          ⟨T + s / (K.scale⁻¹ ^ 2), ht⟩
          ((B.aL3 sigma).symm (N.limit.bek x))) :=
  congrArg (A.identify _ ((B.foL K).afN ⟨s, hs, rfl⟩))
    (B.yhl K sigma s hs ht x hx)
theorem yhm :
    aiP (A.extended.parameters.delta T) (Ioc (-1 : ℝ) 0)
      (fun s => if s = 0 then fun z v w => K.scale⁻¹ ^ 2 *
          oP (N.limit.extension.extended.metric T) K.cO z v w
        else azP (B.jYk K A) K.cO s) := by
  rw [A.a1T]
  apply aiP.congr
    (B' := avJ K.alC K.cO) ?_ K.aj0
  intro s hs z hz v w
  by_cases hzero : s = 0
  · subst s
    rw [if_pos rfl]
    exact (K.l4o hz v w).symm
  · have hsi : s ∈ Ioo (-1 : ℝ) 0 := ⟨hs.1, lt_of_le_of_ne hs.2 hzero⟩
    have jU : K.cO z ∈ K.carrier := by
      have h := (K.coordinate (z.1, ⟨z.2, hz⟩)).property
      rwa [K.cO_eq] at h
    simp only [if_neg hzero, azP, dif_pos hsi,
      avJ, dif_pos hs]
    exact B.yhh K A s hsi _ jU _ _
end PoincareMT.aGO
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.alE.cKj
variable {F : kW.{u}} {T : ℝ} (I : aGo F T)
  (V : aTG F.parameters F.slice F.metric T)
  (hV : ∀ a b hab hJ hfree, ∀ s t : ℝ, ∀ hs : s ∈ Icc a b, ∀ ht : t ∈ Icc a b,
    ∀ hs' : s ∈ Ico V.kQ T, ∀ ht' : t ∈ Ico V.kQ T, ∀ x,
      (F.am3 a b hab hJ hfree).transport ⟨s, hs⟩ ⟨t, ht⟩
        (V.abr ⟨s, hs'⟩ x) = V.abr ⟨t, ht'⟩ x)
theorem dVf (t : ℝ) (ht : T < t) : t ∉ (flow I V hV).lG := by
  intro ae3
  rcases mem_insert_iff.mp ae3 with hEq | hold
  · exact ht.ne' hEq
  · exact (ht.trans (I.azJ ▸ F.aiI hold).2).false
theorem lJQ (t : ℝ) (ht : T ≤ t) : IsEmpty ((flow I V hV).slice t).carrier :=
  fZ0 F T ht
theorem fot : ∃ d : ℝ, 0 < d ∧
    Ioo T (T + d) ⊆ (flow I V hV).vO ∧
    Disjoint (flow I V hV).lG (Ioo T (T + d)) := by
  refine ⟨1, by norm_num, ?_, ?_⟩
  · intro t ht
    exact ⟨(I.a6V.trans ht.1).le, ENNReal.ofReal_lt_top⟩
  · exact disjoint_left.mpr (fun t ht hti => dVf I V hV t hti.1 ht)
theorem amQ : ai7 (flow I V hV) := by
  intro t ht
  by_cases h : t < T
  · have hcopy (p q : a11.bln.{u}) (hpq : p = q)
        (D : aO p.2) (hD : aUJ D t) :
        aUJ
          (a11.relabel (C := fun z => aO z.2) hpq D) t := by
      subst q
      exact hD
    change aUJ (connection (F := F) (T := T) t) t
    unfold connection ajG.connection
    rw [dif_pos h]
    exact hcopy ⟨F.slice t, F.metric t⟩ _
      (ajG.bA9 F T (ba5 (F.slice 0))
        (bcB (F.metric 0) T) h).symm (F.connection t)
      (I.amQ t (I.azJ ▸ (show t ∈ Ico 0 T from ⟨ht.1, h⟩)))
  · let := lJQ I V hV t (le_of_not_gt h)
    exact ⟨ht.1, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
end PoincareMT.alE.cKj
end
end
section
noncomputable section
open Set Topology
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT
theorem uO.yez (G : uO.{u}) :
    Qk G.scalar := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, x⟩
  obtain ⟨b, hb, y, rfl⟩ := G.bIK t x
  let f : (G.box b).interval × (G.box b).carrier.carrier → G.point :=
    fun p => ⟨p.1.val, (G.box b).forward p.1.val p.1.property p.2⟩
  have heq : G.scalar ∘ f = fun p : (G.box b).interval × (G.box b).carrier.carrier =>
      ((G.box b).flow.connection p.1.val).aF p.2 := by
    funext p
    exact (G.l4D b p.1.val p.1.property p.2).symm
  have hc : Qk (G.scalar ∘ f) := by
    rw [heq]
    have hj : Qq (fun p : ℝ × (G.box b).carrier.carrier =>
        ((G.box b).flow.connection p.1).aF p.2)
        ((G.box b).interval ×ˢ univ) :=
      (G.box b).flow.bAa.continuousOn
    exact hj.comp_continuous
      (f := fun p : (G.box b).interval × (G.box b).carrier.carrier => (p.1.val, p.2))
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.property, mem_univ _⟩)
  exact (G.ctu b).isEmbedding.isInducing.continuousAt_iff'
    ((G.ctu b).isOpen_range.mem_nhds ⟨(⟨t, hb⟩, y), rfl⟩) |>.mp
      hc.continuousAt
namespace arM
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {G : uO.{u}} {T : ℝ} {H : zX G T M}
  (Q : arM H)
theorem pVV :
    Qk (Q.extension.extended.scalar ∘ Q.cCz) :=
  Q.extension.extended.yez.comp Q.jVC.continuous
theorem pVW (t : ℝ) (ht : t ∈ Ioc H.reference.kQ T) (hlt : t < T)
    (z : (Q.extension.extended.slice T).carrier) :
    Q.extension.extended.scalar (Q.cCz (⟨t, ht⟩, z)) =
      H.reference.scalar t (Q.bek z) := by
  rw [Q.iyq t ht hlt z,
    Q.extension.cKa t (H.reference.bwm ⟨ht.1.le, hlt⟩)]
  exact (Q.extension.aBH t (H.reference.bwm ⟨ht.1.le, hlt⟩) _).trans
    (H.reference.aBH t ⟨ht.1.le, hlt⟩ _)
theorem pVU (z : (Q.extension.extended.slice T).carrier) :
    Q.extension.extended.scalar
      (Q.cCz (⟨T, H.reference.ag9, le_rfl⟩, z)) = Q.arD z := by
  rw [Q.jVB, Q.bcI]
  rfl
theorem yby (z : (Q.extension.extended.slice T).carrier)
    (a : ℝ) (ha : a < Q.arD z) :
    ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
      ∀ t ∈ Ico s T, a < H.reference.scalar t (Q.bek z) := by
  let f : Ioc H.reference.kQ T → ℝ := fun t =>
    Q.extension.extended.scalar (Q.cCz (t, z))
  have hf : Qk f := Q.pVV.comp
    (continuous_id.prodMk continuous_const)
  have hTa : a < f ⟨T, H.reference.ag9, le_rfl⟩ := by
    simpa only [f, Q.pVU] using ha
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.preimage hf)
    ⟨T, H.reference.ag9, le_rfl⟩ hTa
  obtain ⟨s, hs, hsT⟩ := exists_between
    (max_lt H.reference.ag9 (sub_lt_self T hδ))
  have bcL := (le_max_left H.reference.kQ (T - δ)).trans_lt hs
  refine ⟨s, bcL, hsT, ?_⟩
  intro t ht
  have foz : H.reference.kQ < t := bcL.trans_le ht.1
  have hdist : dist (⟨t, foz, ht.2.le⟩ : Ioc H.reference.kQ T)
      ⟨T, H.reference.ag9, le_rfl⟩ < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
    have := (le_max_right H.reference.kQ (T - δ)).trans_lt hs
    linarith [ht.1]
  have h := hball (show (⟨t, foz, ht.2.le⟩ : Ioc H.reference.kQ T) ∈
    Metric.ball ⟨T, H.reference.ag9, le_rfl⟩ δ from hdist)
  change a < Q.extension.extended.scalar
    (Q.cCz (⟨t, foz, ht.2.le⟩, z)) at h
  rwa [Q.pVW t ⟨foz, ht.2.le⟩ ht.2 z] at h
end arM
end PoincareMT
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.alE.Terminal.Gluing
variable {ι : Type u} [Countable ι] {S : l5.{u}}
  {g : RiemannianMetric 3 S.carrier} {K : agd}
  {g₀ : k5} (I : ι → aPV K g)
  (R : ∀ i, aCQ g₀ (I i)) (U : Opens S.carrier) (hU : Nonempty U)
  (hd : Pairwise (fun i j => Disjoint ((I i).aAn : Set S.carrier)
    ((I j).aAn : Set S.carrier)))
  (hc : ∀ i, Disjoint (U : Set S.carrier) (I i).b9.lK)
def b2w : U → (vY I R U hU hd hc).carrier :=
  (cvm I R U hU hd).include none
def blo (i : ι) : (R i).output.carrier → (vY I R U hU hd hc).carrier :=
  (cvm I R U hU hd).include (some i)
theorem iAN : Topology.IsOpenEmbedding
    (b2w I R U hU hd hc) := (cvm I R U hU hd).buM none
theorem dra (i : ι) : Topology.IsOpenEmbedding
    (blo I R U hU hd hc i) := (cvm I R U hU hd).buM (some i)
theorem l8u : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
    (b2w I R U hU hd hc) :=
  jX0 (cvm I R U hU hd) (gJY I R U hU hd)
    (gJZ I R U hU hd hc) none
theorem eWd (i : ι) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
    (blo I R U hU hd hc i) :=
  jX0 (cvm I R U hU hd) (gJY I R U hU hd)
    (gJZ I R U hU hd hc) (some i)
theorem l8v (x : U) (a b : Qc (𝓡 3) x) :
    (bUi I R U hU hd hc).inner (b2w I R U hU hd hc x)
      (mfderiv (𝓡 3) (𝓡 3) (b2w I R U hU hd hc) x a)
      (mfderiv (𝓡 3) (𝓡 3) (b2w I R U hU hd hc) x b) =
        (S.cKh U g).inner x a b :=
  (pXF (cvm I R U hU hd) (gJY I R U hU hd)
    (gJZ I R U hU hd hc) (iAM I R U)
    (l8x I R U hU hd) none x a b).symm
theorem gJX (i : ι) (x : (R i).output.carrier)
    (a b : Qc (𝓡 3) x) :
    (bUi I R U hU hd hc).inner (blo I R U hU hd hc i x)
      (mfderiv (𝓡 3) (𝓡 3) (blo I R U hU hd hc i) x a)
      (mfderiv (𝓡 3) (𝓡 3) (blo I R U hU hd hc i) x b) =
        (R i).metric.inner x a b :=
  (pXF (cvm I R U hU hd) (gJY I R U hU hd)
    (gJZ I R U hU hd hc) (iAM I R U)
    (l8x I R U hU hd) (some i) x a b).symm
theorem eWe (i : ι) (x : U) (hx : x.val ∈ (I i).aAn) :
    b2w I R U hU hd hc x =
      blo I R U hU hd hc i ((R i).collapse x.val) := by
  apply ((cvm I R U hU hd).bZv none (some i) x _).mpr
  refine ⟨?_, rfl⟩
  change x ∈ ((R i).cn0 U hU).source
  rwa [(R i).fZ3]
theorem jX1 (i : ι) (x : U) :
    b2w I R U hU hd hc x ∈ range (blo I R U hU hd hc i) ↔
      x.val ∈ (I i).aAn := by
  exact ((cvm I R U hU hd).yfj none (some i) x).trans
    (Set.ext_iff.mp ((R i).fZ3 U hU) x)
theorem jX2 : Pairwise (fun i j =>
    Disjoint (range (blo I R U hU hd hc i))
      (range (blo I R U hU hd hc j))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro q ⟨x, rfl⟩ ⟨y, hy⟩
  have hxy := ((cvm I R U hU hd).bZv (some i) (some j) x y).mp hy.symm
  have hx := hxy.1
  change x ∈ (cTL (fun i => (R i).cn0 U hU) i j).source at hx
  rw [foF _ (pXC I R U hU hd) hij] at hx
  exact hx
theorem jXZ (q : (vY I R U hU hd hc).carrier) :
    q ∈ range (b2w I R U hU hd hc) ∨
      ∃ i, q ∈ range (blo I R U hU hd hc i) := by
  induction q using Quotient.inductionOn with
  | h a =>
    rcases a with ⟨_ | i, x⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr ⟨i, x, rfl⟩
theorem l8y : Nonempty (vY I R U hU hd hc).carrier :=
  hU.map (b2w I R U hU hd hc)
end PoincareMT.alE.Terminal.Gluing
end
end
section
noncomputable section
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.alE.Terminal.Gluing
def yfz (r : ℝ) (hr : 0 < r) :
    {x : Metric.closedBall (0 : cZ) r // x.val ≠ 0} ≃ₜ
      Metric.sphere (0 : cZ) r × Ico (0 : ℝ) 1 where
  toFun x :=
    ((homeomorphSphereProd cZ r hr ⟨x.val.val, x.property⟩).1,
      ⟨1 - ‖x.val.val‖ / r, by
        have crL : ‖x.val.val‖ ≤ r := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using x.val.property
        have hxpos : 0 < ‖x.val.val‖ := norm_pos_iff.mpr x.property
        constructor
        · exact sub_nonneg.mpr ((div_le_one hr).mpr crL)
        · linarith [div_pos hxpos hr]⟩)
  invFun y :=
    ⟨⟨(1 - y.2.val) • y.1.val, by
      have hy : ‖y.1.val‖ = r := by
        simpa only [Metric.mem_sphere, dist_zero_right] using y.1.property
      have ht : 0 < 1 - y.2.val := sub_pos.mpr y.2.property.2
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht, hy]
      nlinarith [y.2.property.1]⟩,
      smul_ne_zero (sub_pos.mpr y.2.property.2).ne'
        (Metric.ne_of_mem_sphere y.1.property hr.ne')⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change (1 - (1 - ‖x.val.val‖ / r)) • (r • ‖x.val.val‖⁻¹ • x.val.val) = x.val.val
    rw [sub_sub_cancel, smul_smul, smul_smul]
    have hn := norm_ne_zero_iff.mpr x.property
    rw [show ‖x.val.val‖ / r * r * ‖x.val.val‖⁻¹ = 1 by field_simp]
    exact one_smul ℝ _
  right_inv y := by
    have hy : ‖y.1.val‖ = r := by
      simpa only [Metric.mem_sphere, dist_zero_right] using y.1.property
    have ht : 0 < 1 - y.2.val := sub_pos.mpr y.2.property.2
    have hn : ‖(1 - y.2.val) • y.1.val‖ = (1 - y.2.val) * r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, hy]
    apply Prod.ext
    · apply Subtype.ext
      change r • ‖(1 - y.2.val) • y.1.val‖⁻¹ • ((1 - y.2.val) • y.1.val) = y.1.val
      rw [hn, smul_smul, smul_smul]
      rw [show r * ((1 - y.2.val) * r)⁻¹ * (1 - y.2.val) = 1 by
        field_simp]
      exact one_smul ℝ _
    · apply Subtype.ext
      change 1 - ‖(1 - y.2.val) • y.1.val‖ / r = y.2.val
      rw [hn, mul_div_cancel_right₀ _ hr.ne']
      ring
  continuous_toFun := by
    apply Continuous.prodMk
    · apply (homeomorphSphereProd cZ r hr).continuous.fst.comp
      exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    · apply Continuous.subtype_mk
      fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_subtype_val.comp continuous_fst)
end PoincareMT.alE.Terminal.Gluing
namespace PoincareMT.aCQ
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M] [SecondCountableTopology M]
  {g : RiemannianMetric 3 M} {K : agd}
  {g₀ : k5} {I : aPV K g}
  (R : aCQ g₀ I)
omit [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] in
theorem yfA
    (x : Metric.closedBall (0 : cZ) R.cKk) :
    (R.l8D x).val = R.tip ↔ x.val = 0 := by
  change R.at6 x.val = R.tip ↔ x.val = 0
  rw [← R.ius]
  constructor
  · exact R.dqo.injOn (R.cvo x.property)
      (R.cvo (Metric.mem_closedBall_self R.jX5.le))
  · exact congrArg R.at6
def drb :
    {x : closure (R.at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4)) //
      x.val ≠ R.tip} ≃ₜ aZ × Ico (0 : ℝ) 1 :=
  (R.l8D.subtype (fun x => not_congr (R.yfA x).symm)).symm.trans
    ((alE.Terminal.Gluing.yfz R.cKk R.jX5).trans
      (R.gJ2.prodCongr (Homeomorph.refl _)))
@[simp] theorem yfB (q : aZ × Ico (0 : ℝ) 1) :
    (R.drb.symm q).val.val =
      R.at6 ((1 - q.2.val) • (R.gJ2.symm q.1).val) := rfl
theorem yfx (θ : aZ) :
    (R.drb.symm (θ, ⟨0, by constructor <;> norm_num⟩)).val.val =
      R.collapse (I.b9.cO (θ, 0)) := by
  rw [R.yfB]
  simp only [sub_zero, one_smul]
  have h := R.yfC (R.gJ2.symm θ)
  rw [R.gJ2.apply_symm_apply] at h
  rw [h]
  exact (R.jX6 (R.gJ2.symm θ)).symm
omit [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] in
theorem yfD :
    R.tip ∈ closure (R.at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4)) := by
  rw [← R.ius, ← R.foI]
  exact mem_image_of_mem _ (Metric.mem_closedBall_self R.jX5.le)
omit [Qh M] [Qi M] [T2Space M] [T3Space M]
  [SecondCountableTopology M] in
theorem iAP {x : M} (hx : x ∈ I.aAn) :
    R.collapse x ≠ R.tip := by
  have hout : R.collapse x ∈
      (closure (R.at6 '' g₀.metric.ball 0 (g₀.s9.radius + 4)))ᶜ :=
    R.dqp.symm ▸ mem_image_of_mem _ hx
  intro he
  exact hout (he ▸ R.yfD)
end PoincareMT.aCQ
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.alE.bpd
variable {F : kW.{u}} {T : ℝ} (I : aGo F T)
  (C : l5.{u}) {B : ℝ≥0∞}
  (R : bY 3 C.carrier {t : ℝ | T ≤ t ∧ ENNReal.ofReal t < B})
  (E : amG F.n5 F.aj5 F.parameters
    (ajG.slice F T C R) (ajG.metric F T C R) T)
def event (U : ℝ) (hU : U ∈ ajG.bUf F T) :
    amG F.n5 F.aj5 F.parameters
      (ajG.slice F T C R) (ajG.metric F T C R) U := by
  by_cases heq : U = T
  · subst U
    exact E
  · have hold : U ∈ F.lG := (mem_insert_iff.mp hU).resolve_left heq
    let := I.b2v U (F.aiI hold)
    exact ajG.cnZ F T C R U hold (I.azJ ▸ F.aiI hold).2
@[simp] theorem jYh (hT : T ∈ ajG.bUf F T) :
    event I C R E T hT = E := by
  simp [event]
theorem foN (U : ℝ) (hU : U ∈ F.lG)
    (hU' : U ∈ ajG.bUf F T) [Nonempty (F.slice U).carrier] :
    event I C R E U hU' =
      ajG.cnZ F T C R U hU (I.azJ ▸ F.aiI hU).2 := by
  simp [event, (I.azJ ▸ F.aiI hU).2.ne]
include I in
theorem l8Y (U : ℝ) (hU : U ∈ ajG.bUf F T) : 0 ≤ U := by
  rcases mem_insert_iff.mp hU with rfl | hold
  · exact I.a6V.le
  · exact F.ao7 (F.aiI hold)
variable [Nonempty C.carrier]
def flow (hC : Ja (univ : Set C.carrier))
    (hRP : chd C) (hB : ENNReal.ofReal T < B)
    (aBT : B ≠ ⊤ → ∀ L s : ℝ, s < B.toReal →
      ∃ t ∈ Ioo (max T s) B.toReal, ∃ x : C.carrier,
        L < (R.connection t).iQ x)
    (hE : ∀ a b hab hJ hfree, ∀ s t : ℝ, ∀ hs : s ∈ Icc a b, ∀ ht : t ∈ Icc a b,
      ∀ hs' : s ∈ Ico E.kQ T, ∀ ht' : t ∈ Ico E.kQ T, ∀ x,
        (ajG.bAT F T C R I.azJ hab hJ hfree).transport
          ⟨s, hs⟩ ⟨t, ht⟩ (E.abr ⟨s, hs'⟩ x) = E.abr ⟨t, ht'⟩ x) :
    kW.{u} where
  n5 := F.n5
  aj5 := F.aj5
  parameters := F.parameters
  vO := {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < B}
  aJc := ⟨fun _ ha _ hb _ hx =>
    ⟨ha.1.trans hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb.2⟩⟩
  ao7 := fun _ ht => ht.1
  zero_mem := ⟨le_rfl, (ENNReal.ofReal_le_ofReal I.a6V.le).trans_lt hB⟩
  slice := ajG.slice F T C R
  metric := ajG.metric F T C R
  connection := ajG.connection F T C R
  aLV := fun t ht => aLV I C R hC t ht.1
  cJs := fun t ht => cJs I C R hRP t ht.1
  daV := b2v I C R 0 le_rfl
  cJt := cJt I C R
  lG := ajG.bUf F T
  aiI := by
    intro t ht
    rcases mem_insert_iff.mp ht with rfl | hold
    · exact ⟨I.a6V.le, hB⟩
    · exact bhC I hB (F.aiI hold)
  cAv := by
    simp only [ajG.bUf, mem_insert_iff, not_or]
    exact ⟨I.a6V.ne, F.cAv⟩
  eTc := fun _ _ =>
    ⟨1, by norm_num, ((cKj.pXl I).insert T).subset inter_subset_left⟩
  am3 := fun _ _ hab hJ hfree => ajG.bAT F T C R I.azJ hab hJ hfree
  clT := ajG.pVO F T C R I.azJ
  event := fun U hU _ => event I C R E U hU
  aPe := by
    intro U hU he
    exact isEmptyElim (Classical.choice (b2v I C R U (l8Y I U hU)))
  cH5 := by
    intro U hU hne
    by_cases heq : U = T
    · subst U
      rw [jYh I C R E hU]
      exact hE
    · have hold : U ∈ F.lG := (mem_insert_iff.mp hU).resolve_left heq
      let := I.b2v U (F.aiI hold)
      rw [foN I C R E U hold hU]
      exact ajG.pXm F T C R I.azJ U hold
        (I.azJ ▸ F.aiI hold).2
  eTd := by
    intro U hU he
    obtain ⟨x⟩ := b2v I C R U (l8Y I U hU)
    exact isEmptyElim x
  cSO := by
    intro a b ha hstart hab hJ hfree _hne j6
    exact cSO I C R hB aBT a b ha hstart hab hJ hfree j6
  bMs := by
    intro s _t hs _ht _hst he
    let := he
    obtain ⟨x⟩ := b2v I C R s hs.1
    exact isEmptyElim x
end PoincareMT.alE.bpd
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M51
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
theorem wCM
    {α : Type*} {l : Filter α} (g : α → RiemannianMetric 3 M)
    (D : ∀ i, aO (g i)) (g₀ : RiemannianMetric 3 M) (q : M)
    (z : α → Qa ℝ (Fin 3))
    (hz : ∀ i, z i ∈ (extChartAt (𝓡 3) q).target)
    (p : Qa ℝ (Fin 3)) (hp : p ∈ (extChartAt (𝓡 3) q).target)
    (qO : ∀ k : ℕ, k ≤ 2 → ∀ a b : Fin 3,
      Tendsto (fun i => iteratedFDeriv ℝ k (bmZ (g i) q a b) (z i)) l
        (𝓝 (iteratedFDeriv ℝ k (bmZ g₀ q a b) p))) :
    ∃ L : ℝ, 0 ≤ L ∧
      Tendsto (fun i => (D i).iQ ((extChartAt (𝓡 3) q).symm (z i))) l
        (𝓝 L) := by
  classical
  choose G DG hnorm nQ using fun i => pnt (g i) q (z i) (hz i)
  obtain ⟨G₀, DG₀, _, wCN⟩ := pnt g₀ q p hp
  refine ⟨DG₀.iQ 0, Real.sqrt_nonneg _, ?_⟩
  have hconv := aO.e9j (l := l) DG DG₀ 0
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (fun k hk a b => ?_)
  · simpa only [funext (fun i => hnorm i (D i))] using hconv
  · change Tendsto (fun i => iteratedFDeriv ℝ k (fun y => (G i).inner y
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) 0) l
      (𝓝 (iteratedFDeriv ℝ k (fun y => G₀.inner y
        (EuclideanSpace.basisFun (Fin 3) ℝ a) (EuclideanSpace.basisFun (Fin 3) ℝ b)) 0))
    simpa only [wCN k a b, funext (fun i => nQ i k a b)] using qO k hk a b
end PoincareMT.M51
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle Topology BigOperators
universe u v
namespace PoincareMT
open gDb
variable {n : ℕ} {M : Type u} {N : Type v}
  [Qb M] [Qd (Qa ℝ (Fin n)) M]
  [Qe (𝓡 n) ∞ M] [T3Space M] [Qh M] [Qi M]
  [Qb N] [Qd (Qa ℝ (Fin n)) N]
  [Qe (𝓡 n) ∞ N] [T3Space N] [Qh N] [Qi N]
  {g : RiemannianMetric n M} {h : RiemannianMetric n N}
  {f : Qv (𝓡 n) (𝓡 n) M N ∞}
theorem aI5.ysJ
    (H : aI5 g h f 1)
    (D : aO g) (D' : aO h)
    (phi : N → ℝ) (jw : Ql (𝓡 n) 𝓘(ℝ) ∞ phi)
    (x : M) (u v : Qc (𝓡 n) x) :
    D'.k8 phi (f x) (mfderiv (𝓡 n) (𝓡 n) f x u)
        (mfderiv (𝓡 n) (𝓡 n) f x v) = D.k8 (phi ∘ f) x u v := by
  let W := FiberBundle.extend (Qa ℝ (Fin n))
    (mfderiv (𝓡 n) (𝓡 n) f x v)
  obtain ⟨V₀, hV₀, hW₀⟩ := FiberBundle.exists_contMDiffOn_extend
    (𝓡 n) (Qa ℝ (Fin n)) (k := ∞)
    (mfderiv (𝓡 n) (𝓡 n) f x v)
  obtain ⟨V, ysK, hV, hxV⟩ := mem_nhds_iff.mp hV₀
  have hW : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% W) V :=
    hW₀.mono ysK
  let U := f ⁻¹' V
  have hU : IsOpen U := hV.preimage f.continuous
  have hxU : x ∈ U := hxV
  have maW (y : M) : (mfderiv (𝓡 n) (𝓡 n) f y).IsInvertible :=
    ⟨(f.toOpenPartialHomeomorph_mdifferentiable (by simp)).mfderiv
      (x := y) (Set.mem_univ y), rfl⟩
  let Y := VectorField.mpullback (𝓡 n) (𝓡 n) f W
  have hY : Qf (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, Qa ℝ (Fin n))) ∞ (T% Y) U :=
    hW.mpullback_vectorField_preimage f.contMDiff (fun y _ => maW y) (by simp)
  have ace (y : M) : W (f y) = mfderiv (𝓡 n) (𝓡 n) f y (Y y) :=
    ((maW y).self_apply_inverse (W (f y))).symm
  have hYx : Y x = v := by
    apply (maW x).injective
    rw [← ace]
    exact FiberBundle.extend_apply_self _ _
  have axH := ysL D (phi ∘ f) x
    (jw.comp f.contMDiff).contMDiffAt
    (FiberBundle.extend (Qa ℝ (Fin n)) u) Y
    (FiberBundle.mdifferentiableAt_extend ..)
    (((hY x hxU).contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp))
  simp only [FiberBundle.extend_apply_self, hYx] at axH
  rw [axH]
  have hconn := H.a9U D D' U hU Y W hY
    (hW.mono (by intro y hy; obtain ⟨z, hz, rfl⟩ := hy; exact hz))
    (fun y _ => ace y) x hxU u
  have h5E : (fun y => mvfderiv (𝓡 n) (phi ∘ f) y (Y y)) =
      (fun z => mvfderiv (𝓡 n) phi z (W z)) ∘ f := by
    funext y
    rw [mvfderiv_comp_apply y (jw.mdifferentiable (by simp) (f y))
      (f.mdifferentiable (by simp) y), ← ace]
    rfl
  have aMq := jY9 jw.contMDiffAt W
    (((hW (f x) hxV).contMDiffAt (hV.mem_nhds hxV)).mdifferentiableAt (by simp))
  simp only [aO.k8, aO.axg,
    FiberBundle.extend_apply_self]
  change mvfderiv (𝓡 n) (fun z => mvfderiv (𝓡 n) phi z (W z)) (f x)
        (mfderiv (𝓡 n) (𝓡 n) f x u) -
      mvfderiv (𝓡 n) phi (f x) (D'.connection W (f x)
        (mfderiv (𝓡 n) (𝓡 n) f x u)) = _
  rw [h5E, mvfderiv_comp_apply x aMq (f.mdifferentiable (by simp) x),
    hconn, mvfderiv_comp_apply x (jw.mdifferentiable (by simp) (f x))
      (f.mdifferentiable (by simp) x)]
omit [T3Space M] [Qh M] [Qi M] in
theorem aO.ysM
    (D : aO g) (phi : M → ℝ) (x : M)
    (jw : Qy (𝓡 n) 𝓘(ℝ) ∞ phi x)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (Qc (𝓡 n) x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    D.laplacian phi x = ∑ i, D.k8 phi x (b i) (b i) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qc (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) x
  have hb' : Orthonormal ℝ b := orthonormal_iff_ite.mpr hb
  simpa only [aO.laplacian, lEQ,
    Module.Basis.coe_toOrthonormalBasis] using
      ysN (jK0 D phi x jw)
        (g.orthonormalBasis x) (b.toOrthonormalBasis hb')
theorem aI5.p1w
    (H : aI5 g h f 1) (hf : ame g h f 1)
    (D : aO g) (D' : aO h)
    (phi : N → ℝ) (jw : Ql (𝓡 n) 𝓘(ℝ) ∞ phi) (x : M) :
    D'.laplacian phi (f x) = D.laplacian (phi ∘ f) x := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : FiniteDimensional ℝ (Qc (𝓡 n) x) :=
    VectorBundle.finiteDimensional ℝ (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) x
  let b := (g.orthonormalBasis x).toBasis
  let e : Qc (𝓡 n) x ≃ₗ[ℝ] Qc (𝓡 n) (f x) :=
    ((f.toOpenPartialHomeomorph_mdifferentiable (by simp)).mfderiv
      (x := x) (Set.mem_univ x)).toLinearEquiv
  have he (v : Qc (𝓡 n) x) :
      e v = mfderiv (𝓡 n) (𝓡 n) f x v := rfl
  have hb (i j) : g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    exact (g.orthonormalBasis x).inner_eq_ite i j
  have hc (i j) : h.inner (f x) ((b.map e) i) ((b.map e) j) =
      if i = j then 1 else 0 := by
    rw [Module.Basis.map_apply, Module.Basis.map_apply, he, he, hf]
    simpa using hb i j
  rw [D'.ysM phi (f x) jw.contMDiffAt (b.map e) hc]
  simp_rw [Module.Basis.map_apply, he, H.ysJ D D' phi jw]
  rfl
theorem az4.jY5
    {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {a b : ℝ}
    (B : az4 slice metric a b) (t : Set.Icc a b)
    (D : aO (metric t.1)) (x : (slice a).carrier) :
    D.aF (B.identify t x) = (B.flow.connection t.1).aF x := by
  have hf : ame (B.flow.metric t.1) (metric t.1) (B.identify t) 1 := by
    intro y v w
    simpa only [one_mul] using B.amg t y v w
  have H := Homothety.b4U (B.flow.metric t.1) (metric t.1)
    (B.identify t) 1 (by norm_num) hf
  simpa only [div_one] using H.scalar_eq (B.flow.connection t.1) D x
theorem az4.ysO
    {slice : ℝ → l5.{u}}
    {metric : ∀ t, RiemannianMetric 3 (slice t).carrier} {a b : ℝ}
    (B : az4 slice metric a b) (t : Set.Icc a b)
    (D : aO (metric t.1)) (x : (slice a).carrier) :
    D.laplacian D.aF (B.identify t x) =
      (B.flow.connection t.1).laplacian (B.flow.connection t.1).aF x := by
  have hf : ame (B.flow.metric t.1) (metric t.1) (B.identify t) 1 := by
    intro y v w
    simpa only [one_mul] using B.amg t y v w
  have H := Homothety.b4U (B.flow.metric t.1) (metric t.1)
    (B.identify t) 1 (by norm_num) hf
  have hscalar : D.aF ∘ B.identify t =
      (B.flow.connection t.1).aF :=
    funext (B.jY5 t D)
  have yQ : D.aF =
      (B.flow.connection t.1).aF ∘ (B.identify t).symm := by
    funext y
    simpa only [Diffeomorph.apply_symm_apply, Function.comp_apply] using
      B.jY5 t D ((B.identify t).symm y)
  have hreg : Ql (𝓡 3) 𝓘(ℝ) ∞ D.aF := by
    rw [yQ]
    exact (B.flow.atH t.1 t.2).comp (B.identify t).symm.contMDiff
  simpa only [hscalar] using
    H.p1w hf (B.flow.connection t.1) D D.aF hreg x
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace PoincareMT.Proofs.M13
export PoincareMT.aDq.aXs (eVl)
end PoincareMT.Proofs.M13
namespace PoincareMT.Proofs.M13
export PoincareMT.aDq.aXs (gKa)
end PoincareMT.Proofs.M13
namespace PoincareMT.Proofs.M15
export PoincareMT.aDq.asS (fYn)
end PoincareMT.Proofs.M15
namespace PoincareMT.Proofs.M15
export PoincareMT.aDq.asS (jYs)
end PoincareMT.Proofs.M15
namespace PoincareMT
theorem aBn.pMa (P : aBn.{u})
    (auO l0 V : ℝ) (ht : 0 < auO) (hl : 0 < l0) (hV : 0 < V) :
    Nonempty (bvJ.{u} 3 auO l0 V) :=
  P.m15.uniform auO l0 V ht hl hV
variable {auO l0 V : ℝ} (U : bvJ.{u} 3 auO l0 V)
  (P : aBn.{u}) {F : kW.{u}}
  {W : al9 F} (R : cnN W)
  {T r : ℝ} (ht : T ∈ R.history.generalized.interval)
  (x : (R.history.generalized.slice T).carrier) (hr : 0 < r)
  (e : abI R.history.generalized (R.history.generalized.slice T)
    T 1 (Icc (-r ^ 2) 0) ((R.history.generalized.metric T).ball x r))
  (hI : Icc (T - r ^ 2) T ⊆ R.history.generalized.interval)
  (hbase : ∀ h y, y ∈ (R.history.generalized.metric T).ball x r →
    e.aaF 0 h y = (⟨T, y⟩ : R.history.generalized.point))
  (kq : ∀ s hs y, y ∈ (R.history.generalized.metric T).ball x r →
    R.history.generalized.aPX (e.aaF s hs y) ≤ r⁻¹ ^ 2)
  (E : acB R.geometry.toacL T
    ((R.geometry.ag2 T).identification x).val)
  (Q : dBu R.geometry.toacL T
    ((R.geometry.ag2 T).identification x) E auO l0 V r _ _
    (Proofs.M15.fYn R.geometry P.m13 x hr e hI hbase kq))
include Q
theorem cnN.yhX :
    ENNReal.ofReal (U.kappa * r ^ 3) ≤ m7 (F.metric T)
      ((F.metric T).ball (R.history.history.forward T ht x) r) := by
  have h := U.estimate _ _ _ R.geometry.toacL T
    ((R.geometry.ag2 T).identification x) E r _
    (Proofs.M15.jYs R.history.generalized T x r)
    (Proofs.M15.fYn R.geometry P.m13 x hr e hI hbase kq) Q
  change ENNReal.ofReal (U.kappa * r ^ 3) ≤
    m7 (R.geometry.realization.slices T).abN
      ((R.geometry.realization.slices T).abN.ball
        ((R.geometry.ag2 T).identification x) r) at h
  rw [← Proofs.M13.eVl R.geometry P.m13 T x r,
    Proofs.M13.gKa R.geometry P.m13 T
      ((R.history.generalized.metric T).ball x r), ← R.history.b4V T ht] at h
  exact h.trans (measure_mono (R.history.history.ixf T ht x r))
theorem cnN.pMb {rho : ℝ}
    (kF : r = rho / 2) :
    ENNReal.ofReal ((U.kappa / 8) * rho ^ 3) ≤ m7 (F.metric T)
      ((F.metric T).ball (R.history.history.forward T ht x) rho) := by
  have h := R.yhX U P ht x hr e hI hbase kq E Q
  have heq : (U.kappa / 8) * rho ^ 3 = U.kappa * r ^ 3 := by rw [kF]; ring
  rw [heq]
  apply h.trans (measure_mono ?_)
  intro y hy
  exact hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith [hr]))
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Function
open scoped Manifold ContDiff Topology
universe u v
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
local notation "GeneralizedFlowCarrierConclusion" => PoincareMT.bDt
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
theorem pMn
    {F : uO.{u}}
    (R : GeneralizedFlowCarrierConclusion (bT8 F))
    {C : l5.{u}} {origin scale : ℝ} {J : mO}
    {U : TopologicalSpace.Opens C.carrier}
    (e : abI F C origin scale J.domain U)
    (hI : (ap5 origin scale e.iO J).domain ⊆ F.interval)
    {A : Type v} [Qb A] (gamma : A → R.e9.Point)
    (kN : Qk gamma)
    (lB : ∀ t, R.e9.rW (gamma t) ∈
      (ap5 origin scale e.iO J).domain) :
    IsOpen (gamma ⁻¹' range (ato R e)) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨p, hp⟩
  have iJ := pYy R e hI p
  rw [hp] at iJ
  have htend : Tendsto gamma (𝓝 t)
      (𝓝[R.e9.rW ⁻¹'
        (ap5 origin scale e.iO J).domain] (gamma t)) := by
    exact tendsto_nhdsWithin_iff.mpr
      ⟨kN.continuousAt, Eventually.of_forall lB⟩
  exact htend iJ
theorem yiB
    {X : Type v} [Qb X] {gamma : ℝ → X} {a b : ℝ}
    (kN : Qq gamma (Icc a b)) {O : Set X}
    (bkK : IsOpen {t : Icc a b | gamma t.val ∈ O})
    (ha : gamma a ∈ O) (eNm : ∃ s ∈ Icc a b, gamma s ∉ O) :
    ∃ c ∈ Ioc a b, gamma c ∉ O ∧ MapsTo gamma (Ico a c) O ∧
      MapsTo gamma (Icc a c) (closure O) := by
  obtain ⟨V, hV, hVeq⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp bkK
  have hmem (t : ℝ) (ht : t ∈ Icc a b) : t ∈ V ↔ gamma t ∈ O := by
    exact iff_of_eq (congrArg (fun S : Set (Icc a b) => (⟨t, ht⟩ : Icc a b) ∈ S) hVeq)
  obtain ⟨s, hs, eri⟩ := eNm
  have hab : a ≤ b := hs.1.trans hs.2
  obtain ⟨c, hc, cJf, lU, _⟩ := k6.jwG
    (continuousOn_id : Qq (id : ℝ → ℝ) (Icc a b)) hV
    ((hmem a ⟨le_rfl, hab⟩).mpr ha) ⟨s, hs, fun h => eri ((hmem s hs).mp h)⟩
  have adD : MapsTo gamma (Ico a c) O := by
    intro t ht
    exact (hmem t ⟨ht.1, ht.2.le.trans hc.2⟩).mp (lU ht)
  refine ⟨c, hc, fun h => cJf ((hmem c ⟨hc.1.le, hc.2⟩).mpr h), adD, ?_⟩
  have hcont : Qq gamma (closure (Ico a c)) := by
    rw [closure_Ico hc.1.ne]
    exact kN.mono (Icc_subset_Icc le_rfl hc.2)
  have hclosure := adD.closure_of_continuousOn hcont
  simpa only [closure_Ico hc.1.ne] using hclosure
end PoincareMT.Proofs.wI
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Function
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.Proofs.M12
end PoincareMT.Proofs.M12
open PoincareMT.aDq.l9
local notation "GeneralizedFlowCarrierConclusion" => PoincareMT.bDt
namespace PoincareMT.Proofs.wI
open PoincareMT.Proofs.M12
private theorem yjY {F : kW.{u}}
    {G : uO.{u}} (H : aG8 G F)
    {s t : ℝ} (hs : s ∈ G.interval) (ht : t ∈ G.interval)
    {x : (G.slice s).carrier} {y : (G.slice t).carrier} (hst : s = t)
    (h : HEq (H.forward s hs x) (H.forward t ht y)) : HEq x y := by
  subst t
  exact heq_of_eq ((H.az5 s hs).injective (eq_of_heq h))
theorem yiM
    {F : kW.{u}} {W : al9 F}
    (H : apc W)
    (R : GeneralizedFlowCarrierConclusion (bT8 H.generalized))
    {origin scale d : ℝ} {I : Set ℝ} {J : mO}
    {U V : TopologicalSpace.Opens (F.slice origin).carrier}
    (e : rJ F (F.slice origin) origin scale I U)
    (positive : abI H.generalized (F.slice origin)
      origin scale J.domain U)
    (hd : 0 < d) (hVU : (V : Set (F.slice origin).carrier) ⊆ U)
    (cQ : Icc 0 d ⊆ I) (mo : Ioc 0 d ⊆ J.domain)
    (hJI : J.domain ⊆ I)
    (hbase : ∀ h x, x ∈ U → HEq (e.forward 0 h x) x)
    (htime : ∀ s ∈ Icc 0 d, origin + s / scale ∈ H.generalized.interval)
    (pYR : ∀ s ∈ J.domain, origin + s / scale ∈ H.generalized.interval)
    (yI : ∀ s hs x, x ∈ U →
      H.history.forward (origin + s / scale) (pYR s hs)
        (positive.forward s hs x) = e.forward s (hJI hs) x)
    (horigin : origin ∈ H.generalized.interval)
    (y : (H.generalized.slice origin).carrier)
    (hy : H.history.forward origin horigin y ∈ V) :
    {v : R.e9.Point | ∃ s, ∃ hs : s ∈ Ioc 0 d,
      ∃ x ∈ V, positive.aaF s (mo hs) x = v} ∈
      𝓝[R.e9.rW ⁻¹' Ioc origin (origin + d / scale)]
        (⟨origin, y⟩ : H.generalized.point) := by
  let K : mO := {
    domain := Icc 0 d
    ordConnected := ordConnected_Icc
    nontrivial := ⟨0, ⟨le_rfl, hd.le⟩, d, ⟨hd.le, le_rfl⟩, hd.ne⟩
  }
  let small := e.restrict cQ ordConnected_Icc hVU
  have hzero : (0 : ℝ) ∈ K.domain := ⟨le_rfl, hd.le⟩
  obtain ⟨lift, forward, _metric⟩ := pYI H V.isOpen
    small hzero (fun _ hs => hs.1) (fun h x hx => hbase (cQ h) x (hVU hx)) htime
  have hopen : IsOpen (aUP F origin) := by
    rw [← H.b2n origin horigin]
    exact (H.history.az5 origin horigin).isOpen_range
  let pYS : TopologicalSpace.Opens (F.slice origin).carrier :=
    ⟨V ∩ aUP F origin, V.isOpen.inter hopen⟩
  have bpT : H.history.forward origin horigin y ∈ pYS := by
    refine ⟨hy, ?_⟩
    rw [← H.b2n origin horigin]
    exact mem_range_self y
  have aar : (ap5 origin scale lift.iO K).domain =
      Icc origin (origin + d / scale) := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      change origin + s / scale ∈ Icc origin (origin + d / scale)
      exact ⟨by linarith [div_nonneg hs.1 lift.iO.le],
        add_le_add_right ((div_le_div_iff_of_pos_right lift.iO).mpr hs.2) origin⟩
    · intro ht
      refine ⟨scale * (t - origin), ?_, ?_⟩
      · constructor
        · exact mul_nonneg lift.iO.le (sub_nonneg.mpr ht.1)
        · have := (le_div_iff₀ lift.iO).mp (by linarith [ht.2] :
              t - origin ≤ d / scale)
          nlinarith
      · change origin + scale * (t - origin) / scale = t
        field_simp [lift.iO.ne']
        ring
  have aI4 : (ap5 origin scale lift.iO K).domain ⊆
      H.generalized.interval := by
    rintro _ ⟨s, hs, rfl⟩
    exact htime s hs
  let w : (R.oZ.interval
      (ap5 origin scale lift.iO K)).Point × pYS :=
    ((bCH origin scale lift.iO K).symm ⟨0, hzero⟩,
      ⟨H.history.forward origin horigin y, bpT⟩)
  have ahL : ato R lift w = (⟨origin, y⟩ : H.generalized.point) := by
    rw [dUR]
    apply Sigma.ext (by simp [abI.aaF])
    apply yjY H.history (htime 0 hzero) horigin (by simp)
    exact (heq_of_eq (forward 0 hzero _ bpT)).trans
      (hbase (cQ hzero) _ (hVU hy))
  have iJ := pYy R lift aI4 w
  rw [ahL] at iJ
  have yjZ : R.e9.rW ⁻¹' Ioc origin (origin + d / scale) ⊆
      R.e9.rW ⁻¹'
        (ap5 origin scale lift.iO K).domain := by
    rw [aar]
    exact preimage_mono Ioc_subset_Icc_self
  have bpW := (nhdsWithin_mono _ yjZ) iJ
  filter_upwards [bpW, self_mem_nhdsWithin] with v hv lB
  obtain ⟨z, rfl⟩ := hv
  let s := bCH origin scale lift.iO K z.1
  have hs : s.val ∈ Ioc 0 d := by
    refine ⟨?_, s.property.2⟩
    have yj0 : origin < z.1.val := by
      simpa only [mem_preimage, ecJ] using lB.1
    exact mul_pos lift.iO (sub_pos.mpr yj0)
  refine ⟨s.val, hs, z.2.val, z.2.property.1, ?_⟩
  change positive.aaF s.val (mo hs) z.2.val =
    lift.aaF s.val s.property z.2.val
  apply congrArg (fun z : (H.generalized.slice (origin + s.val / scale)).carrier =>
    (⟨origin + s.val / scale, z⟩ : H.generalized.point))
  apply (H.history.az5 (origin + s.val / scale)
    (pYR s.val (mo hs))).injective
  rw [yI s.val (mo hs) z.2.val (hVU z.2.property.1),
    forward s.val s.property z.2.val z.2.property]
  rfl
end PoincareMT.Proofs.wI
end
section
set_option maxSynthPendingDepth 12
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.adY
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M] [Qd E₃ M]
  [Qe (𝓡 3) ∞ M] {g : RiemannianMetric 3 M}
theorem pDW (g₀ : k5) (N : d9 g)
    {p : cZ}
    (hp : p ∈ Metric.ball 0 (auy g₀ (apN g₀ N.epsilon))) :
    aHX g₀ N (bcF g₀ (apN g₀ N.epsilon) p) =
      cTl g₀ N p := by
  unfold aHX
  rw [dUt g₀ _ hp]
  rfl
theorem pDX (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹)
    {p : cZ}
    (hp : p ∈ Metric.ball 0 (auy g₀ (apN g₀ N.epsilon)))
    (hp0 : p ≠ 0) (v : cZ) :
    mfderiv (𝓡 3) (𝓡 3) (aHX g₀ N)
      (bcF g₀ (apN g₀ N.epsilon) p)
      (mfderiv (𝓡 3) (𝓡 3) (bcF g₀ (apN g₀ N.epsilon)) p v) =
        mfderiv (𝓡 3) (𝓡 3) (cTl g₀ N) p v := by
  have hc := ((dEP g₀ _ _ hp).contMDiffAt
    (Metric.isOpen_ball.mem_nhds hp)).mdifferentiableAt (by simp)
  have hi := (dUw g₀ N j8 (by
    rw [dUt g₀ _ hp]
    exact hp0)).mdifferentiableAt (by simp)
  have heq : aHX g₀ N ∘
      bcF g₀ (apN g₀ N.epsilon) =ᶠ[nhds p]
        cTl g₀ N := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hp] with x hx
    exact pDW g₀ N hx
  have hd := heq.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 3)
  rw [mfderiv_comp p hi hc] at hd
  exact congrArg (fun A => A v) hd
theorem xka (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹)
    (C q eta r : ℝ) (jh : 0 < eta) (hr : 0 < r)
    {p : cZ}
    (hp : p ∈ Metric.ball 0 (auy g₀ (apN g₀ N.epsilon))) :
    N.connection.aF N.center •
        (a0X g₀ N j8 C q eta r N.aiy jh hr).c7
          (bcF g₀ (apN g₀ N.epsilon)) p =
      bcH g₀ C q N.epsilon r p •
        (cb0 g₀ p • (aZW N).c7
            (cTl g₀ N) p +
          (1 - cb0 g₀ p) • (eta • g₀.metric.jd p)) := by
  let e := bcF g₀ (apN g₀ N.epsilon)
  have hmu : eb7 g₀ N C q r (e p) =
      bcH g₀ C q N.epsilon r p := by
    unfold eb7 e
    rw [Function.comp_apply, dUt g₀ _ hp]
  have ha : chH g₀ N (e p) = cb0 g₀ p := by
    unfold chH e
    rw [Function.comp_apply, dUt g₀ _ hp]
  have hbg (v w : cZ) :
      aGB g₀.metric (asw g₀ _) (e p)
        (mfderiv (𝓡 3) (𝓡 3) e p v) (mfderiv (𝓡 3) (𝓡 3) e p w) =
          g₀.metric.jd p v w := by
    rw [bEG, lU9 g₀ _ hp,
      lU9 g₀ _ hp]
    erw [dUt g₀ _ hp]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change N.connection.aF N.center *
    (a0X g₀ N j8 C q eta r N.aiy jh hr).inner (e p)
      (mfderiv (𝓡 3) (𝓡 3) e p v) (mfderiv (𝓡 3) (𝓡 3) e p w) = _
  rw [fWI, hmu, ha, hbg]
  simp only [smul_apply, add_apply, smul_eq_mul]
  by_cases hzero : cb0 g₀ p = 0
  · rw [hzero]
    simp only [zero_mul, sub_zero, one_mul, zero_add]
    field_simp [N.aiy.ne']
  · have hp0 : p ≠ 0 := by
      intro hp0
      subst p
      exact hzero (pDm g₀).self_of_nhds
    have ach : aGB g (aHX g₀ N) (e p)
        (mfderiv (𝓡 3) (𝓡 3) e p v) (mfderiv (𝓡 3) (𝓡 3) e p w) =
          g.c7 (cTl g₀ N) p v w := by
      rw [bEG, pDX g₀ N j8 hp hp0,
        pDX g₀ N j8 hp hp0]
      erw [pDW g₀ N hp]
      rfl
    have hnorm : (aZW N).c7
        (cTl g₀ N) p v w =
        N.connection.aF N.center *
          g.c7 (cTl g₀ N) p v w := by
      exact a0l g _ N.aiy (cTl g₀ N p)
        (mfderiv (𝓡 3) (𝓡 3) (cTl g₀ N) p v)
        (mfderiv (𝓡 3) (𝓡 3) (cTl g₀ N) p w)
    rw [ach, hnorm]
    field_simp [N.aiy.ne']
theorem xkb (g₀ : k5)
    (N : d9 g) (j8 : aoH g₀ < N.epsilon⁻¹)
    (C q r : ℝ) (jh : 0 < 1 - 6 * N.epsilon) (hr : 0 < r)
    {p : cZ}
    (hp : p ∈ Metric.ball 0 (auy g₀ (apN g₀ N.epsilon))) :
    N.connection.aF N.center •
        (a0X g₀ N j8 C q (1 - 6 * N.epsilon) r
          N.aiy jh hr).c7
          (bcF g₀ (apN g₀ N.epsilon)) p -
        g₀.metric.jd p =
      (bcH g₀ C q N.epsilon r p * cb0 g₀ p) •
        ((aZW N).c7 (cTl g₀ N) p -
          g₀.metric.jd p) + fWR g₀ C q r N.epsilon p := by
  rw [xka g₀ N j8 C q (1 - 6 * N.epsilon) r jh hr hp]
  unfold fWR
  module
end PoincareMT.adY
end
section
open Set
open scoped Manifold ContDiff Topology BigOperators
open Poincare.Geometry.Riemannian.akh
namespace PoincareMT.M32
local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "V" => n6
theorem pPW {epsilon tau : ℝ}
    (hepsilon : 0 < epsilon) (kB : tau ∈ Icc (-1) 0)
    {B : abl} (hB : acF epsilon tau B)
    (q : aZ) {z : ℝ} (hz : z ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    {k : ℕ} (hk : k ≤ ⌊epsilon⁻¹⌋₊) (a : Fin (2 + k) → Fin 3) :
    |abt tau (chartAt E2 q) B k (0, z) a| ≤
      (2 : ℝ) ^ (2 + k) * epsilon := by
  classical
  have btj : tau < 1 := lt_of_le_of_lt kB.2 zero_lt_one
  let w : Fin 3 → ℝ := ![(2 * (1 - tau))⁻¹, (2 * (1 - tau))⁻¹, 1]
  have aiL (i : Fin 3) : (1 / 4 : ℝ) ≤ w i := by
    have hpos : 0 < 2 * (1 - tau) := by linarith [kB.2]
    have hle : (2 * (1 - tau)) ≤ 4 := by linarith [kB.1]
    have h := (inv_le_inv₀ (by norm_num : (0 : ℝ) < 4) hpos).mpr hle
    fin_cases i
    · simpa [w] using h
    · simpa [w] using h
    · norm_num [w]
  have pPX (i : Fin 3) : 0 ≤ w i := (by norm_num : (0 : ℝ) ≤ 1 / 4).trans (aiL i)
  have bz3 {r : ℕ} (T : (Fin r → Fin 3) → ℝ) :
      0 ≤ akP tau (chartAt E2 q) (0, z) T := by
    rw [dEi btj]
    exact Finset.sum_nonneg fun b _ => mul_nonneg
      (Finset.prod_nonneg fun i _ => pPX (b i)) (sq_nonneg _)
  let T := abt tau (chartAt E2 q) B k (0, z)
  have xO : (1 / 4 : ℝ) ^ (2 + k) * (T a) ^ 2 ≤
      akP tau (chartAt E2 q) (0, z) T := by
    have hprod : (1 / 4 : ℝ) ^ (2 + k) ≤ ∏ i, w (a i) := by
      calc
        _ = ∏ _i : Fin (2 + k), (1 / 4 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod (by intros; norm_num) (fun i _ => aiL (a i))
    rw [dEi btj]
    exact (mul_le_mul_of_nonneg_right hprod (sq_nonneg _)).trans
      (Finset.single_le_sum (fun b _ => mul_nonneg
        (Finset.prod_nonneg fun i _ => pPX (b i)) (sq_nonneg _)) (Finset.mem_univ a))
  have hterm : akP tau (chartAt E2 q) (0, z) T ≤
      ah1 tau B ⌊epsilon⁻¹⌋₊ (q, z) := by
    unfold ah1
    dsimp only
    rw [aLa]
    exact Finset.single_le_sum (f := fun l =>
      akP tau (chartAt E2 q) (0, z)
        (abt tau (chartAt E2 q) B l (0, z)))
      (fun l _ => bz3 _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  obtain ⟨bound, hbound, nQ⟩ := hB.2
  have aqO := xO.trans (hterm.trans ((nQ (q, z) hz).trans hbound.le))
  have hcancel : (1 / 4 : ℝ) ^ (2 + k) * ((2 : ℝ) ^ (2 + k)) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← mul_pow]
    norm_num
  have g7T := mul_le_mul_of_nonneg_left aqO (sq_nonneg ((2 : ℝ) ^ (2 + k)))
  rw [← mul_assoc, mul_comm (((2 : ℝ) ^ (2 + k)) ^ 2), hcancel, one_mul] at g7T
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by positivity) hepsilon.le)).mp
  rw [sq_abs, mul_pow]
  exact g7T
theorem pPY {epsilon tau : ℝ} (kB : tau < 1)
    {B : abl} (hB : acF epsilon tau B)
    (q : aZ) {p : V} (hp : p.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹)
    (k : ℕ) (a : Fin (2 + k) → Fin 3) :
    Qu ℝ ∞ (fun y => abt tau
      (chartAt E2 q) B k y a) p := by
  induction k with
  | zero =>
      apply ((hB.1 q (a 0) (a 1)).contDiffAt ?_).sub
        (a22 tau q (a 0) (a 1)).contDiffAt
      rw [bfL]
      exact (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hp⟩
  | succ k ih =>
      exact (((ih (fun i => a i.succ)).fderiv_right (by simp)).clm_apply
        contDiffAt_const).sub (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
          (bqS kB q j (a 0) (a i.succ)).contDiffAt.mul
            (ih (Function.update (fun l => a l.succ) i j)))
private theorem xTC
    {f : V → ℝ} {x : V} (hf : Qu ℝ ∞ f x) (r : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i : Fin 3, ‖iteratedFDeriv ℝ r
      (fun p => fderiv ℝ f p (oK i)) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ (r + 1) f x‖ ≤ 3 * C := by
  rw [← norm_iteratedFDeriv_fderiv]
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have hp : 0 ≤ ∏ i, ‖v i‖ := Finset.prod_nonneg (by simp)
  have h := cAB (iteratedFDeriv ℝ r (fderiv ℝ f) x v)
    (mul_nonneg hC hp) (fun i => ?_)
  · exact h.trans_eq (by ring)
  · have heq := congrArg (fun T => T v)
      ((ContinuousLinearMap.apply ℝ ℝ (oK i)).iteratedFDeriv_comp_left
        (hf.fderiv_right (m := ∞) (by simp)) (by exact_mod_cast le_top))
    change iteratedFDeriv ℝ r
      (fun p => fderiv ℝ f p (oK i)) x v =
        iteratedFDeriv ℝ r (fderiv ℝ f) x v (oK i) at heq
    rw [← heq]
    exact (ContinuousMultilinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (hb i) hp)
theorem xTD :
    ∃ C : ℝ, 0 < C ∧ ∀ {epsilon tau : ℝ}, 0 < epsilon → epsilon ≤ 1 / 4 →
      tau ∈ Icc (-1) 0 → ∀ {A : abl},
      acF epsilon tau A → ∀ (q : aZ) {z : ℝ},
      z ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ → ∀ j k : ℕ, j + k ≤ 4 →
      ∀ a : Fin (2 + k) → Fin 3,
        ‖iteratedFDeriv ℝ j (fun p => abt tau
          (chartAt E2 q) A k p a) (0, z)‖ ≤ C * epsilon := by
  classical
  obtain ⟨J, hJ, c7I⟩ := xTE
  let L : ℝ := 3 * (1 + 144 * J)
  have hL : 1 ≤ L := by dsimp [L]; linarith
  let B : ℕ → ℝ := fun r => 64 * L ^ r
  have am1 (r : ℕ) : 0 < B r :=
    mul_pos (by norm_num) (pow_pos (lt_of_lt_of_le zero_lt_one hL) _)
  have l3l : Monotone B := fun r s hrs =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hrs) (by norm_num)
  refine ⟨B 4, am1 4, ?_⟩
  intro epsilon tau hepsilon cQ kB A hA q z hz j k hjk a
  have btj : tau < 1 := lt_of_le_of_lt kB.2 zero_lt_one
  have aCV : 4 ≤ ⌊epsilon⁻¹⌋₊ := by
    apply (Nat.le_floor_iff (inv_nonneg.mpr hepsilon.le)).mpr
    rw [← one_div, le_div_iff₀ hepsilon]
    norm_num
    linarith
  let T (k : ℕ) (a : Fin (2 + k) → Fin 3) (p : V) :=
    abt tau (chartAt E2 q) A k p a
  have hT (k : ℕ) (a : Fin (2 + k) → Fin 3) : Qu ℝ ∞ (T k a) (0, z) :=
    pPY btj hA q hz k a
  have hbound : ∀ r : ℕ, r ≤ 4 → ∀ j : ℕ, j ≤ r → ∀ k : ℕ, j + k ≤ 4 →
      ∀ a : Fin (2 + k) → Fin 3,
        ‖iteratedFDeriv ℝ j (T k a) (0, z)‖ ≤ B r * epsilon := by
    intro r
    induction r with
    | zero =>
        intro _ j hj k hk a
        have hj0 : j = 0 := by omega
        subst j
        rw [norm_iteratedFDeriv_zero]
        have h := pPW hepsilon kB hA q hz
          (k := k) (by omega) a
        have hpow : (2 : ℝ) ^ (2 + k) ≤ 64 := by
          have h := pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num)
            (show 2 + k ≤ 6 by omega)
          norm_num at h ⊢
          exact h
        exact h.trans ((mul_le_mul_of_nonneg_right hpow hepsilon.le).trans_eq (by simp [B]))
    | succ r ih =>
        intro hr j hj k hk a
        by_cases djN : j ≤ r
        · exact (ih (by omega) j djN k hk a).trans
            (mul_le_mul_of_nonneg_right (l3l (Nat.le_succ r)) hepsilon.le)
        have hjeq : j = r + 1 := by omega
        subst j
        have hr3 : r ≤ 3 := by omega
        have hk4 : (k : ℝ) ≤ 4 := by exact_mod_cast (show k ≤ 4 by omega)
        have nW (m : ℕ) (hm : m ≤ r) (b : Fin (2 + k) → Fin 3) :
            ‖iteratedFDeriv ℝ m (T k b) (0, z)‖ ≤ B r * epsilon :=
          ih (by omega) m hm k (by omega) b
        have ad7 (i b c : Fin 3) (a : Fin (2 + k) → Fin 3) :
            ‖iteratedFDeriv ℝ r (fun p => akc 0
              (chartAt E2 q) p b i c * T k a p) (0, z)‖ ≤
              8 * J * B r * epsilon := by
          have h := Poincare.Analysis.Calculus.dDl
            (bqS (u := 0) (by norm_num) q b i c).contDiffAt
            (hT k a) r
          simp only [smul_eq_mul] at h
          apply h.trans
          have hchoose : (∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ)) = (2 : ℝ) ^ r := by
            exact_mod_cast Nat.sum_range_choose r
          have hpow : (2 : ℝ) ^ r ≤ 8 := by
            have h := pow_le_pow_right₀ (a := (2 : ℝ)) (by norm_num) hr3
            norm_num at h
            exact h
          calc
            _ ≤ ∑ l ∈ Finset.range (r + 1), (r.choose l : ℝ) * J *
                (B r * epsilon) := by
              apply Finset.sum_le_sum
              intro l hl
              exact mul_le_mul
                (mul_le_mul_of_nonneg_left
                  (c7I q z l (by have := Finset.mem_range.mp hl; omega) b i c)
                  (Nat.cast_nonneg _))
                (nW (r - l) (Nat.sub_le _ _) a) (norm_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) hJ.le)
            _ = (2 : ℝ) ^ r * J * (B r * epsilon) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, hchoose]
            _ ≤ 8 * J * (B r * epsilon) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow hJ.le)
                (mul_nonneg (am1 r).le hepsilon.le)
            _ = _ := by ring
        have dSJ (i : Fin 3) :
            ‖iteratedFDeriv ℝ r (fun p => fderiv ℝ (T k a) p
              (oK i)) (0, z)‖ ≤
              (1 + 144 * J) * B r * epsilon := by
          let H (l : Fin (2 + k)) (b : Fin 3) (p : V) :=
            akc 0 (chartAt E2 q) p b i (a l) *
              T k (Function.update a l b) p
          have hH (l : Fin (2 + k)) (b : Fin 3) : Qu ℝ ∞ (H l b) (0, z) :=
            (bqS (u := 0) (by norm_num) q b i (a l)).contDiffAt.mul
              (hT k _)
          have esl : Qu ℝ ∞ (fun p => ∑ l, ∑ b, H l b p) (0, z) :=
            ContDiffAt.sum (fun l _ => ContDiffAt.sum (fun b _ => hH l b))
          have hinner (l : Fin (2 + k)) :
              ‖iteratedFDeriv ℝ r (fun p => ∑ b, H l b p) (0, z)‖ ≤
                3 * (8 * J * B r * epsilon) := by
            simpa only [Fintype.card_fin, Nat.cast_ofNat] using
              abq.cyM
                (fun b => (hH l b).of_le (by exact_mod_cast le_top))
                (fun b => ad7 i b (a l) (Function.update a l b))
          have hsum : ‖iteratedFDeriv ℝ r (fun p => ∑ l, ∑ b, H l b p) (0, z)‖ ≤
              144 * J * B r * epsilon := by
            calc
              _ ≤ (2 + k : ℕ) * (3 * (8 * J * B r * epsilon)) := by
                simpa only [Fintype.card_fin] using
                  abq.cyM
                    (fun l => (ContDiffAt.sum (fun b _ => hH l b)).of_le
                      (by exact_mod_cast le_top)) hinner
              _ = (3 * (2 + (k : ℝ))) * (8 * J * B r * epsilon) := by
                push_cast
                ring
              _ ≤ 18 * (8 * J * B r * epsilon) :=
                mul_le_mul_of_nonneg_right (by linarith)
                  (by have := am1 r; positivity)
              _ = _ := by ring
          have heq : (fun p => fderiv ℝ (T k a) p (oK i)) =
              fun p => T (k + 1) (Fin.cons i a) p + ∑ l, ∑ b, H l b p := by
            funext p
            dsimp only [T, H]
            simp only [abt, awk,
              Fin.cons_zero, Fin.cons_succ, pPZ btj]
            exact (sub_add_cancel _ _).symm
          rw [heq, fun_iteratedFDeriv_add_apply
            ((hT (k + 1) _).of_le (by exact_mod_cast le_top))
            (esl.of_le (by exact_mod_cast le_top))]
          exact (norm_add_le _ _).trans
            ((add_le_add (ih (by omega) r le_rfl (k + 1) (by omega) _) hsum).trans_eq (by ring))
        have hnext := xTC (hT k a) r
          (C := (1 + 144 * J) * B r * epsilon) (by have := am1 r; positivity) dSJ
        exact hnext.trans_eq (by dsimp [B, L]; rw [pow_succ]; ring)
  exact hbound 4 le_rfl j (by omega) k hjk a
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.M32
variable {C : Type u} [Qb C]
  [Qd (Qa ℝ (Fin 2)) C] [Qe (𝓡 2) ∞ C]
theorem xWr
    (jo : kD.{u}) (A : bY 2 C (Iic 0))
    (aeV : ∀ t ≤ 0,
      aC7 (A.metric t) (A.connection t))
    (p : C) (hzero : (A.connection 0).aF p = 1) :
    ∀ t ≤ 0, ∀ x : C, (A.connection t).aF x = 1 / (1 - t) := by
  intro t ht x
  let R : ℝ → ℝ := fun s => (A.connection s).aF x
  have mo (s : ℝ) (hs : s ≤ 0) : 0 < R s := by
    obtain ⟨r, hr, heq⟩ :=
      (bXu _).mp (aeV s hs)
    change 0 < (A.connection s).aF x
    rw [heq x]
    exact hr
  have oC : R 0 = 1 := by
    obtain ⟨r, _, heq⟩ :=
      (bXu _).mp (aeV 0 le_rfl)
    exact (heq x).trans ((heq p).symm.trans hzero)
  have hderiv (s : ℝ) (hs : s ∈ Iic 0) :
      Qo R (R s ^ 2) (Iic 0) s := by
    obtain ⟨r, _, heq⟩ :=
      (bXu _).mp (aeV s hs)
    have hconst : (A.connection s).aF = fun _ => r := funext heq
    have ab7 : (A.connection s).laplacian (A.connection s).aF x = 0 := by
      rw [hconst]
      simp only [aO.laplacian, aO.k8,
        aO.axg, mvfderiv_const,
        zero_apply, sub_self, Finset.sum_const_zero]
    have h := jo.ay4 2 C (Iic 0) A s hs x
    rw [ab7, (A.connection s).pQQ] at h
    convert h using 1
    dsimp [R]
    ring
  have hsum (s : ℝ) (hs : s ∈ Iic 0) :
      Qo (fun z => (R z)⁻¹ + z) 0 (Iic 0) s := by
    have hinv : Qo (fun z => (R z)⁻¹) (-1) (Iic 0) s := by
      exact ((hderiv s hs).inv (mo s hs).ne').congr_deriv
        (by simp [(mo s hs).ne'])
    have hid : Qo (fun z : ℝ => z) 1 (Iic 0) s :=
      hasDerivWithinAt_id _ _
    exact (hinv.add hid).congr_deriv (by ring)
  have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := (0 : ℝ)) hsum (fun _ _ => by simp) (convex_Iic (0 : ℝ))
    (show (0 : ℝ) ∈ Iic 0 by simp) ht
  have heq : (R t)⁻¹ + t = (R 0)⁻¹ + 0 :=
    sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (by simpa only [zero_mul] using hnorm) (norm_nonneg _)))
  have hinv : (R t)⁻¹ = 1 - t := by
    rw [oC] at heq
    norm_num at heq
    linarith
  have h := congrArg Inv.inv hinv
  simpa only [inv_inv, one_div] using h
theorem xWs
    (A : bY 2 C (Iic 0))
    (hscalar : ∀ t ≤ 0, ∀ x : C,
      (A.connection t).aF x = 1 / (1 - t)) :
    ∀ t ≤ 0, ∀ x : C, ∀ u v : Qc (𝓡 2) x,
      (A.metric t).inner x u v = (1 - t) * (A.metric 0).inner x u v := by
  intro t ht x u v
  let f : ℝ → ℝ := fun s => (A.metric s).inner x u v
  have hden (s : ℝ) (hs : s ≤ 0) : 0 < 1 - s := by linarith
  have hderiv (s : ℝ) (hs : s ∈ Iic 0) :
      Qo f (-f s / (1 - s)) (Iic 0) s := by
    have h := A.equation s hs x u v
    rw [(A.connection s).dcv, hscalar s hs] at h
    convert h using 1
    dsimp [f]
    ring
  have hquot (s : ℝ) (hs : s ∈ Iic 0) :
      Qo (fun z => f z / (1 - z)) 0 (Iic 0) s := by
    have hd : Qo (fun z : ℝ => 1 - z) (-1) (Iic 0) s := by
      have hid : Qo (fun z : ℝ => z) 1 (Iic 0) s :=
        hasDerivWithinAt_id _ _
      exact hid.const_sub 1
    exact ((hderiv s hs).div hd (hden s hs).ne').congr_deriv
      (by field_simp [(hden s hs).ne']; ring)
  have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := (0 : ℝ)) hquot (fun _ _ => by simp) (convex_Iic (0 : ℝ))
    (show (0 : ℝ) ∈ Iic 0 by simp) ht
  have heq : f t / (1 - t) = f 0 / (1 - 0) :=
    sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (by simpa only [zero_mul] using hnorm) (norm_nonneg _)))
  have heq' : f t / (1 - t) = f 0 := by
    simpa only [sub_zero, div_one] using heq
  have h := (div_eq_iff (hden t ht).ne').mp heq'
  simpa only [mul_comm] using h
end PoincareMT.M32
end
section
set_option backward.isDefEq.respectTransparency true
set_option autoImplicit true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
namespace PoincareMT.dFs
scoped macro "GeneralizedBoundedDistanceHypotheses" : term =>
  `(PoincareMT.fYP)
scoped macro "RepairedGeneralizedBoundedDistanceTheory" ".{" u:level "}" : term =>
  `(PoincareMT.iyl.{$u})
scoped macro "RepairedGeneralizedBoundedDistanceTheory" : term =>
  `(PoincareMT.iyl)
end PoincareMT.dFs
namespace PoincareMT.M04
export PoincareMT.aaH
  (ljt)
end PoincareMT.M04
namespace PoincareMT.M13
export PoincareMT.Homothety (b4W)
end PoincareMT.M13
namespace PoincareMT.Proofs.M11
export Poincare.l9.Realization (exE)
end PoincareMT.Proofs.M11
namespace PoincareMT.Proofs.M12
export PoincareMT.aDq.l9
  (l2T l2U)
end PoincareMT.Proofs.M12
namespace PoincareMT.Proofs.M15
export PoincareMT.Generalized.asS
  (gxw)
end PoincareMT.Proofs.M15
end
section
open Set
open scoped Manifold ContDiff Bundle BigOperators
namespace PoincareMT.bF2
noncomputable def linear (a : ℝ) (ha : a ≠ 0) :
    n6 ≃L[ℝ] n6 :=
  (ContinuousLinearEquiv.refl ℝ (Qa ℝ (Fin 2))).prodCongr
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ) (Units.mk0 a ha))
def coordinates (a s : ℝ) (p : n6) : n6 :=
  (p.1, a * p.2 + s)
def c3a (a : ℝ) (i : Fin 3) : ℝ := if i = 2 then a else 1
def chZ (a : ℝ) {r : ℕ} (i : Fin r → Fin 3) : ℝ := ∏ k, c3a a (i k)
theorem ddV (a : ℝ) (ha : a ≠ 0) (p : n6) :
    linear a ha p = (p.1, a * p.2) := rfl
theorem x32 (a s : ℝ) (ha : a ≠ 0) (p : n6) :
    coordinates a s p = linear a ha p + (0, s) := by
  apply Prod.ext <;> simp [coordinates, ddV]
theorem x33 (a : ℝ) (ha : a ≠ 0) (i : Fin 3) :
    linear a ha (oK i) =
      c3a a i • oK i := by
  fin_cases i <;> simp [ddV, oK, c3a]
theorem x34 (a s : ℝ) (ha : a ≠ 0)
    (f : n6 → ℝ) (p : n6) (i : Fin 3) :
    fderiv ℝ (fun q => f (coordinates a s q)) p (oK i) =
      c3a a i * fderiv ℝ f (coordinates a s p) (oK i) := by
  simp only [x32 a s ha]
  change fderiv ℝ ((fun q => f (q + (0, s))) ∘ linear a ha) p _ = _
  rw [(linear a ha).comp_right_fderiv, fderiv_comp_add_right]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    x33, map_smul, smul_eq_mul]
theorem fkk (a s : ℝ) (B : abl)
    (hB : ∀ (z : e8) (c d : ℝ) (v w : aiK z),
      B z (c • v) (d • w) = c * d * B z v w)
    (q : aZ) (p : n6) (i j : Fin 3) :
    vh (pullback a s B)
        (chartAt (Qa ℝ (Fin 2)) q) p i j =
      c3a a i * c3a a j * vh B
        (chartAt (Qa ℝ (Fin 2)) q) (coordinates a s p) i j := by
  let c := chartAt (Qa ℝ (Fin 2)) q
  have hv (i : Fin 3) :
      (mfderiv (𝓡 2) (𝓡 2) c.symm p.1 (oK i).1,
        a * (oK i).2) =
      c3a a i • (mfderiv (𝓡 2) (𝓡 2) c.symm p.1
        (oK i).1, (oK i).2) := by
    fin_cases i <;> simp [oK, c3a]
  unfold vh pullback
  dsimp only [space, coordinates]
  rw [hv i, hv j, hB]
theorem pS8 {a : ℝ} (ha : 0 ≤ a) {r : ℕ} (i : Fin r → Fin 3) :
    0 ≤ chZ a i := by
  apply Finset.prod_nonneg
  intro k _
  simp only [c3a]
  split <;> positivity
theorem x35 {a : ℝ} (ha : 0 ≤ a) (bTa : a ≤ 1)
    {r : ℕ} (i : Fin r → Fin 3) : chZ a i ≤ 1 := by
  apply Finset.prod_le_one
  · intro k _
    simp only [c3a]
    split <;> positivity
  · intro k _
    simp only [c3a]
    split <;> linarith
theorem x3Y {a u : ℝ} (ha : 0 ≤ a) (bTa : a ≤ 1) (hu : u < 1)
    (q : aZ) (p : n6) {r : ℕ}
    (A : (Fin r → Fin 3) → ℝ) :
    akP u (chartAt (Qa ℝ (Fin 2)) q) p
        (fun i => chZ a i * A i) ≤
      akP u (chartAt (Qa ℝ (Fin 2)) q) p A := by
  rw [aho.ddU hu.ne,
    aho.ddU hu.ne]
  apply Finset.sum_le_sum
  intro i _
  have hw := pS8 ha i
  have cl4 := x35 ha bTa i
  have hsq : (chZ a i * A i) ^ 2 ≤ (A i) ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right
      (show (chZ a i) ^ 2 ≤ 1 by nlinarith) (sq_nonneg (A i))
    nlinarith
  exact mul_le_mul_of_nonneg_left hsq (Finset.prod_nonneg
    (fun k _ => (aho.jWH hu p (i k)).le))
theorem x36 (a s u : ℝ) (q : aZ) (p : n6)
    (i j k : Fin 3) :
    akc u (chartAt (Qa ℝ (Fin 2)) q)
        (coordinates a s p) i j k =
      akc u (chartAt (Qa ℝ (Fin 2)) q) p i j k := by
  have heq : coordinates a s p =
      cuD.coordinates (a * p.2 + s - p.2) p := by
    apply Prod.ext
    · rfl
    · dsimp only [coordinates, cuD.coordinates]
      ring
  rw [heq, cuD.pTb]
theorem x37 {u : ℝ} (hu : u ≠ 1)
    (q : aZ) (p : n6) (i j k : Fin 3)
    (mJ : i = 2 ∨ j = 2 ∨ k = 2) :
    akc u (chartAt (Qa ℝ (Fin 2)) q) p i j k = 0 := by
  rw [aho.jWL hu]
  simp only [akc, aho.l5y]
  rw [aho.izD (by norm_num : (0 : ℝ) ≠ 1)]
  rcases mJ with rfl | rfl | rfl
  · fin_cases j <;> fin_cases k <;>
      simp [Matrix.diagonal, aho.cvh,
        oK, EuclideanSpace.inner_single_left,
        aho.izE]
  · fin_cases i <;> fin_cases k <;>
      simp [Matrix.diagonal, aho.cvh,
        oK, EuclideanSpace.inner_single_left,
        aho.izE]
  · fin_cases i <;> fin_cases j <;>
      simp [Matrix.diagonal, aho.cvh,
        oK, EuclideanSpace.inner_single_left,
        aho.izE]
theorem pTc (a : ℝ) {r : ℕ} (i : Fin (r + 1) → Fin 3) :
    chZ a i = c3a a (i 0) * chZ a (fun k => i k.succ) :=
  Fin.prod_univ_succ _
theorem x39 (a s : ℝ) {u : ℝ} (hu : u ≠ 1)
    (q : aZ) (p : n6) {r : ℕ}
    (i : Fin (r + 1) → Fin 3) (k : Fin r) (j : Fin 3) :
    akc u (chartAt (Qa ℝ (Fin 2)) q) p j (i 0) (i k.succ) *
        chZ a (Function.update (fun l => i l.succ) k j) =
      chZ a i * akc u
        (chartAt (Qa ℝ (Fin 2)) q) (coordinates a s p) j (i 0) (i k.succ) := by
  rw [x36]
  by_cases mJ : j = 2 ∨ i 0 = 2 ∨ i k.succ = 2
  · rw [x37 hu q p _ _ _ mJ]
    simp
  · have hj : j ≠ 2 := fun h => mJ (Or.inl h)
    have hzero : i 0 ≠ 2 := fun h => mJ (Or.inr (Or.inl h))
    have hk : i k.succ ≠ 2 := fun h => mJ (Or.inr (Or.inr h))
    have hw : chZ a (Function.update (fun l => i l.succ) k j) =
        chZ a (fun l => i l.succ) := by
      apply Finset.prod_congr rfl
      intro l _
      by_cases hl : l = k
      · subst l
        simp [c3a, hj, hk]
      · simp [Function.update_of_ne hl]
    rw [hw, pTc, c3a, if_neg hzero, one_mul, mul_comm]
noncomputable def jWJ (a s : ℝ) {r : ℕ}
    (A : n6 → (Fin r → Fin 3) → ℝ) :
    n6 → (Fin r → Fin 3) → ℝ :=
  fun p i => chZ a i * A (coordinates a s p) i
theorem x3W (a s : ℝ) (ha : a ≠ 0) {u : ℝ} (hu : u ≠ 1)
    (q : aZ) {r : ℕ}
    (A : n6 → (Fin r → Fin 3) → ℝ)
    (p : n6) (i : Fin (r + 1) → Fin 3) :
    awk u (chartAt (Qa ℝ (Fin 2)) q)
        (jWJ a s A) p i =
      chZ a i * awk u
        (chartAt (Qa ℝ (Fin 2)) q) A (coordinates a s p) i := by
  have hd : fderiv ℝ (fun p => chZ a (fun k => i k.succ) *
        A (coordinates a s p) (fun k => i k.succ)) p (oK (i 0)) =
      chZ a i * fderiv ℝ (fun p => A p (fun k => i k.succ))
        (coordinates a s p) (oK (i 0)) := by
    change fderiv ℝ (chZ a (fun k => i k.succ) •
      (fun p => A (coordinates a s p) (fun k => i k.succ))) p _ = _
    rw [fderiv_const_smul_field]
    simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
    rw [x34 a s ha (fun p => A p (fun k => i k.succ)) p (i 0),
      pTc]
    ring
  unfold awk jWJ
  rw [hd, mul_sub]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, x39 a s hu q p i k j]
  ring
end PoincareMT.bF2
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
noncomputable section
namespace PoincareMT.bF2
def dDk (a s : ℝ) (z : e8) : e8 :=
  (z.1, (z.2 - s) / a)
theorem x4M {a : ℝ} (ha : a ≠ 0) (s : ℝ) (z : e8) :
    dDk a s (space a s z) = z := by
  ext <;> simp [dDk, space, ha]
theorem x4N {a : ℝ} (ha : a ≠ 0) (s : ℝ) (z : e8) :
    space a s (dDk a s z) = z := by
  apply Prod.ext
  · rfl
  · dsimp [dDk, space]
    field_simp
    ring
theorem bT9 (a s : ℝ) :
    Ql ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (space a s) :=
  contMDiff_fst.prodMk ((contMDiff_const.mul contMDiff_snd).add contMDiff_const)
theorem pTo (a s : ℝ) :
    Ql ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (dDk a s) :=
  contMDiff_fst.prodMk ((contMDiff_snd.sub contMDiff_const).div_const a)
theorem x4O
    {M : Type u} [Qb M]
    [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) (f : e8 → M)
    (a s : ℝ) (z : e8)
    (hf : Qm ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (space a s z))
    (v w : aiK z) :
    oP g (f ∘ space a s) z v w =
      pullback a s (oP g f) z v w := by
  have hs := ((bT9 a s) z).mdifferentiableAt (by simp)
  have hder (v : aiK z) :
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (space a s) z v =
        (v.1, a * v.2) := by
    have hh := aOB.l5x z
      (((hasDerivAt_id z.2).const_mul a).add_const s) v
    dsimp only [TangentSpace] at hh ⊢
    change mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (fun p : e8 => (p.1, a * p.2 + s)) z v = (v.1, a * v.2)
    simpa only [TangentSpace, id_eq, mul_one] using hh
  unfold oP pullback
  rw [mfderiv_comp z hf hs]
  dsimp only [TangentSpace]
  change g.inner (f (space a s z))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (space a s z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (space a s) z v))
      (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (space a s z)
        (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (space a s) z w)) = _
  rw [hder, hder]
  rfl
end PoincareMT.bF2
namespace PoincareMT.d9
open bF2
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
  {δ a : ℝ} (ha : 0 < a) (s : ℝ)
  (hsub : MapsTo (fun z : ℝ => a * z + s)
    (Ioo (-δ⁻¹) δ⁻¹) (Ioo (-N.epsilon⁻¹) N.epsilon⁻¹))
def x4P : Qg e8 M where
  toFun := N.cO ∘ space a s
  invFun := dDk a s ∘ N.dD
  source := univ ×ˢ Ioo (-δ⁻¹) δ⁻¹
  target := N.region (a * (-δ⁻¹) + s) (a * δ⁻¹ + s)
  map_source' := fun z hz => by
    have hzN : space a s z ∈ N.acG := ⟨mem_univ _, hsub hz.2⟩
    refine ⟨N.acj hzN, ?_⟩
    dsimp only [Function.comp_apply]
    rw [N.aib hzN]
    simpa only [space, add_comm] using
      And.intro (add_lt_add_right (mul_lt_mul_of_pos_left hz.2.1 ha) s)
        (add_lt_add_right (mul_lt_mul_of_pos_left hz.2.2 ha) s)
  map_target' := fun x hx => by
    refine ⟨mem_univ _, ?_, ?_⟩
    · change -δ⁻¹ < ((N.dD x).2 - s) / a
      apply (lt_div_iff₀ ha).mpr
      nlinarith [hx.2.1]
    · change ((N.dD x).2 - s) / a < δ⁻¹
      apply (div_lt_iff₀ ha).mpr
      nlinarith [hx.2.2]
  left_inv' := fun z hz => by
    change dDk a s (N.dD (N.cO (space a s z))) = z
    rw [N.aib ⟨mem_univ _, hsub hz.2⟩,
      x4M ha.ne']
  right_inv' := fun x hx => by
    change N.cO (space a s (dDk a s (N.dD x))) = x
    rw [x4N ha.ne', N.aif hx.1]
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := N.afX.continuousOn.snd.isOpen_inter_preimage
    N.rO isOpen_Ioo
  continuousOn_toFun :=
    (N.acz.comp (bT9 a s).contMDiffOn
      (fun _ hz => ⟨mem_univ _, hsub hz.2⟩)).continuousOn
  continuousOn_invFun :=
    ((pTo a s).comp_contMDiffOn
      (N.afX.mono (fun _ hx => hx.1))).continuousOn
include hsub in
theorem paS (h : RiemannianMetric 3 M) (R : ℝ)
    (lZ : acF δ 0 (fun z v w =>
      R * pullback a s (oP h N.cO) z v w)) :
    acF δ 0 (fun z v w =>
      R * oP h (N.cO ∘ space a s) z v w) := by
  apply aEd.fYT (B := fun z v w =>
    R * pullback a s (oP h N.cO) z v w) _ lZ
  intro z hz v w
  have hzN : space a s z ∈ N.acG := ⟨mem_univ _, hsub hz⟩
  have hf := (N.acz.contMDiffAt
    (N.aJf.mem_nhds hzN)).mdifferentiableAt (by simp)
  rw [x4O h N.cO a s z hf]
variable (h : RiemannianMetric 3 M) (D : aO h)
  (hδ : 0 < δ) (aqE : δ < 1 / 2) (q : aZ)
  (hR : 0 < D.aF (N.cO (q, s)))
  (lZ : acF δ 0 (fun z v w =>
    D.aF (N.cO (q, s)) *
      oP h (N.cO ∘ space a s) z v w))
def fSB : d9 h := by
  let e := N.x4P ha s hsub
  have hsource : e.source = univ ×ˢ Ioo (-δ⁻¹) δ⁻¹ := rfl
  have hpow : ((D.aF (N.cO (q, s))) ^ (-1 / 2 : ℝ))⁻¹ ^ 2 =
      D.aF (N.cO (q, s)) := by
    rw [neg_div, Real.rpow_neg hR.le, inv_inv, ← Real.rpow_natCast,
      ← Real.rpow_mul hR.le]
    norm_num
  refine {
    epsilon := δ
    epsilon_pos := hδ
    aiJ := aqE
    scale := D.aF (N.cO (q, s)) ^ (-1 / 2 : ℝ)
    iO := Real.rpow_pos_of_pos hR _
    center := N.cO (q, s)
    connection := D
    aiy := hR
    aye := rfl
    carrier := e.target
    rO := e.open_target
    coordinate := dS6 e hsource
    cO := N.cO ∘ space a s
    cO_eq := fun _ => rfl
    acz := N.acz.comp (bT9 a s).contMDiffOn
      (fun _ hz => ⟨mem_univ _, hsub hz.2⟩)
    dD := dDk a s ∘ N.dD
    aa3 := fun _ hx => eu3 e hsource hx
    dD_left := eR6 e hsource
    dD_right := fjQ e hsource
    afX := (pTo a s).comp_contMDiffOn
      (N.afX.mono (fun _ hx => hx.1))
    lK := (N.cO ∘ space a s) '' (univ ×ˢ ({0} : Set ℝ))
    amF := rfl
    aay := ?_
    abQ := ?_
    aj0 := ⟨by simpa only [hpow] using lZ⟩ }
  · exact ⟨(q, 0), ⟨mem_univ _, mem_singleton _⟩, by simp [space]⟩
  · rintro _ ⟨z, hz, rfl⟩
    apply e.map_source
    refine ⟨mem_univ _, ?_⟩
    rw [show z.2 = 0 from hz.2]
    exact ⟨neg_neg_of_pos (inv_pos.mpr hδ), inv_pos.mpr hδ⟩
theorem paT :
    (N.fSB ha s hsub h D hδ aqE q hR lZ).carrier =
      N.region (a * (-δ⁻¹) + s) (a * δ⁻¹ + s) := rfl
theorem paU :
    (N.fSB ha s hsub h D hδ aqE q hR lZ).lK =
      range (fun p : aZ => N.cO (p, s)) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z.1, ?_⟩
    simp only [Function.comp_apply, space, show z.2 = 0 from hz.2, mul_zero, zero_add]
  · rintro ⟨p, rfl⟩
    exact ⟨(p, 0), ⟨mem_univ _, mem_singleton _⟩, by simp [space]⟩
theorem x4Q (l r : ℝ) :
    (N.fSB ha s hsub h D hδ aqE q hR lZ).region l r =
      N.region (a * (-δ⁻¹) + s) (a * δ⁻¹ + s) ∩ N.region (a * l + s) (a * r + s) := by
  ext x
  change (x ∈ N.region (a * (-δ⁻¹) + s) (a * δ⁻¹ + s) ∧
    l < ((N.dD x).2 - s) / a ∧
    ((N.dD x).2 - s) / a < r) ↔ _
  rw [lt_div_iff₀ ha, div_lt_iff₀ ha]
  constructor
  · intro hx
    exact ⟨hx.1, hx.1.1, by nlinarith [hx.2.1], by nlinarith [hx.2.2]⟩
  · intro hx
    exact ⟨hx.1, by nlinarith [hx.2.2.1], by nlinarith [hx.2.2.2]⟩
theorem x4R {l r : ℝ} (hl : -δ⁻¹ ≤ l) (hr : r ≤ δ⁻¹) :
    (N.fSB ha s hsub h D hδ aqE q hR lZ).region l r =
      N.region (a * l + s) (a * r + s) := by
  rw [N.x4Q ha s hsub h D hδ aqE q hR lZ]
  apply inter_eq_right.mpr
  intro x hx
  refine ⟨hx.1, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hl ha.le, hx.2.1]
  · nlinarith [mul_le_mul_of_nonneg_left hr ha.le, hx.2.2]
end PoincareMT.d9
end
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem x3A (C : nJ g) :
    Real.sqrt (1 - C.epsilon) * C.epsilon⁻¹ < C.aan := by
  obtain ⟨x, hx⟩ := C.aA1
  have bty : x ∈ C.vQ := C.aUF hx
  have atQ : x ∉ C.j9.carrier := by
    rw [C.al8] at bty
    exact bty.2
  have nW := C.j9.jWG atQ
  have tW := C.jK5 (le_refl C.aan)
    (C.aoh (C.j9.abQ
      C.j9.aay)) (C.aWy hx)
  rw [← C.baK, ← C.j9.aye] at tW
  have hreal := (ENNReal.ofReal_lt_ofReal_iff
    (mul_pos C.axN C.j9.iO)).mp (nW.trans_lt tW)
  rw [C.afa] at hreal
  nlinarith [C.j9.iO]
theorem x3B (C : nJ g) :
    (0.99 : ℝ) * C.epsilon⁻¹ < C.aan := by
  have hroot : (0.99 : ℝ) ≤ Real.sqrt (1 - C.epsilon) := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 - C.epsilon by
      linarith [C.aBZ])
    nlinarith [Real.sqrt_nonneg (1 - C.epsilon), C.aBZ]
  exact (mul_le_mul_of_nonneg_right hroot (inv_pos.mpr C.epsilon_pos).le).trans_lt
    C.x3A
theorem x3C (C : nJ g) :
    198 < C.aan := by
  have hinv : 200 ≤ C.epsilon⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ C.epsilon_pos).mpr
    linarith [C.aBZ]
  have h := C.x3B
  linarith
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff
open Set
namespace PoincareMT.nD
instance afcJ {g : RiemannianMetric 3 cZ}
    (e : ahQ g) {L : ℝ} (hL : 1 < L) : T3Space (bJv e hL) := by
  let := w0m e hL
  let := w0n e hL
  let : R1Space (bJv e hL) := T2Space.r1Space
  let : T1Space (bJv e hL) := T2Space.t1Space
  let : NormalSpace (bJv e hL) := NormalSpace.of_compactSpace_r1Space
  let : T4Space (bJv e hL) := {}
  exact T4Space.t3Space
theorem w0o (P : byI)
    (g0 : k5) (E0 : aHV g0) :
    ∃ τ B : ℝ, 0 < τ ∧ 0 < B ∧ ∀ (L : ℝ) (hL : 1 < L),
      ∃ F : bY 3 (bJv g0.s9 hL) (Icc 0 τ),
        F.metric 0 = dEC g0.s9 hL ∧
        (∀ t ∈ Icc 0 τ, mC (F.metric t)) ∧
        ∀ t ∈ Icc 0 τ, ∀ q : bJv g0.s9 hL,
          (F.connection t).iQ q ≤ B := by
  obtain ⟨C, hC, hbound⟩ := w0p g0 E0
  let τ : ℝ := 1 / (23328 * C)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have cQ : 16 * (3 : ℝ) ^ 6 * C * τ ≤ 1 / 2 := by
    have aYC : C ≠ 0 := ne_of_gt hC
    dsimp [τ]
    norm_num
    field_simp
    nlinarith
  refine ⟨τ, 2 * C, hτ, by positivity, ?_⟩
  intro L hL
  obtain ⟨D⟩ := ctC (dEC g0.s9 hL)
  obtain ⟨F, hF, hnorm⟩ := pwL
    (P.dpJ 3 (bJv g0.s9 hL))
    (dEC g0.s9 hL) D hC hτ cQ (hbound L hL D)
  exact ⟨F, hF, fun t _ => (F.metric t).lO4, hnorm⟩
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle
universe u
namespace PoincareMT.nD
theorem wOj
    {G : uO.{u}} {epsilon C A : ℝ} (p : G.point)
    (ae8 : Nonempty (aRg (F := G) p.1 p.2 epsilon C))
    (awQ : aje (G.metric p.1) (G.connection p.1) p.2 ≤
      A * (G.scalar p) ^ (3 / 2 : ℝ))
    (ay2 : |(G.connection p.1).laplacian (G.connection p.1).aF p.2 +
      2 * (G.connection p.1).z6 p.2| ≤ A * (G.scalar p) ^ 2) :
    dT3 G epsilon C A p := by
  refine ⟨ae8, ?_, ?_⟩
  · intro v hv
    have hnorm : (G.metric p.1).cV p.2 v = 1 := by
      change Real.sqrt ((G.metric p.1).inner p.2 v v) = 1
      rw [hv, Real.sqrt_one]
    have h := (G.connection p.1).b4x
      (G.connection p.1).aF p.2 v
    rw [hnorm, mul_one, ← dEm] at h
    exact h.trans awQ
  · intro b ht x hx
    let B := G.box b
    change B.forward p.1 ht x = p.2 at hx
    have d7 : ∀ y ∈ (univ : Set B.carrier.carrier), ∀ v w,
        (B.flow.metric p.1).inner y v w = 1 * (G.metric p.1).inner
          (B.forward p.1 ht y) (mfderiv (𝓡 3) (𝓡 3) (B.forward p.1 ht) y v)
          (mfderiv (𝓡 3) (𝓡 3) (B.forward p.1 ht) y w) := by
      intro y _ v w
      simpa only [one_mul] using (B.amg p.1 ht y v w).symm
    have hscalar := (B.flow.connection p.1).dEn
      (G.connection p.1) (Q := 1) zero_lt_one isOpen_univ
      (B.aa6 p.1 ht).contMDiffOn d7 (mem_univ x)
    have apU := (B.flow.connection p.1).fU7
      (G.connection p.1) (Q := 1) zero_lt_one isOpen_univ
      (B.aa6 p.1 ht).contMDiffOn d7 (mem_univ x)
    simp only [one_pow, div_one, hx] at hscalar apU
    refine ⟨(B.flow.connection p.1).laplacian (B.flow.connection p.1).aF x +
      2 * (B.flow.connection p.1).z6 x,
      B.flow.dQG p.1 ht x, ?_⟩
    rw [apU, hscalar]
    exact ay2
end PoincareMT.nD
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter
open scoped Manifold ContDiff Topology
open Poincare.Geometry.Riemannian.akh
universe u
namespace PoincareMT.nD
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "E₃" => EuclideanSpace ℝ (Fin 3)
variable {M : Type u} [Qb M]
  [Qd E₃ M] [Qe (𝓡 3) ∞ M]
  [T3Space M] [Qh M] [Qi M] [SecondCountableTopology M]
  {I : mO} {F : bY 3 M I.domain}
  (R : asF F.metric I)
local notation "G" => aza (I := I) (F := F) R
private local instance {K : Set ℝ} {L : akC.{u} K} :
    Qb L.carrier.carrier := L.carrier.topologicalSpace
private local instance {K : Set ℝ} {L : akC.{u} K} :
    Qd E₃ L.carrier.carrier := L.carrier.chartedSpace
private local instance {K : Set ℝ} {L : akC.{u} K} :
    Qe (𝓡 3) ∞ L.carrier.carrier := L.carrier.isManifold
theorem wOF
    (p : ℕ → (G).point) (mo : ∀ k, 0 < (G).scalar (p k))
    (aG4 : Tendsto (fun k => (G).scalar (p k)) atTop atTop) {J : Set ℝ}
    (C : ab9
      (bo4 (G) p mo aG4) J)
    (hJ : UniqueDiffOn ℝ J) (hJI : Icc (-1 : ℝ) 0 ⊆ J)
    (N : d9 (C.limit.flow.metric 0))
    {epsilon : ℝ} (hepsilon : 0 < epsilon) (hdelta : N.epsilon ≤ epsilon / 4)
    (abE : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun s => oP (C.limit.flow.metric s) N.cO)) :
    ∀ᶠ k : ℕ in atTop, aiP epsilon (Ioc (-1 : ℝ) 0)
      (avJ (C.embedding k) N.cO) := by
  have hstrict : N.epsilon < epsilon := by linarith
  have hinv : epsilon⁻¹ < N.epsilon⁻¹ := inv_strictAnti₀ N.epsilon_pos hstrict
  let m : ℕ := ⌊epsilon⁻¹⌋₊
  let K : Set n6 := ({0} : Set E₂) ×ˢ Icc (-epsilon⁻¹) epsilon⁻¹
  have hK : Ja K := isCompact_singleton.prod isCompact_Icc
  obtain ⟨A, hA, hcov⟩ := flJ
    (I := Icc (-1 : ℝ) 0) isCompact_Icc (fun _ hu => hu.2.trans_lt zero_lt_one) hK m
  obtain ⟨eta, jh, cmi⟩ := wOG hepsilon
  let rho := eta / (A + 1)
  have jD : 0 < rho := div_pos jh (by linarith)
  have cQ : A * rho ≤ eta := by
    have jg : (A + 1) * rho = eta := by
      dsimp [rho]
      field_simp
    nlinarith
  have apV : Qf ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ N.cO
      (univ ×ˢ Ioo (-epsilon⁻¹) epsilon⁻¹) :=
    N.acz.mono (fun z hz =>
      ⟨hz.1, lt_of_le_of_lt (neg_le_neg hinv.le) hz.2.1, hz.2.2.trans_le hinv.le⟩)
  filter_upwards [wOH R p mo aG4 C
    hJ hJI N hinv m rho jD,
    C.psf (C.limit.flow.metric 0) N hinv hJI]
    with k qO w7
  let B := avJ (C.embedding k) N.cO
  let D := fun s => oP (C.limit.flow.metric s) N.cO
  have hBs (s : ℝ) (hs : s ∈ Ioc (-1 : ℝ) 0) : akJ epsilon (B s) :=
    pr3 (C.embedding k)
      (C.exhaustion.ak0 k) apV
      (fun z hz => w7.1 ⟨z, ⟨mem_univ _, hz.2.1.le, hz.2.2.le⟩, rfl⟩)
      (w7.2 ⟨hs.1.le, hs.2⟩)
  apply cmi N.epsilon_pos hdelta (fun _ hu => hu.2) B D abE hBs
  intro s hs z hz j hj a
  have hDs : akJ epsilon (D s) :=
    (abE.1 s hs).dT6 N.epsilon_pos hstrict.le
  have hzero : chartAt E₂ z.1 z.1 = 0 := by
    have h := (chartAt E₂ z.1).right_inv
      (show (0 : E₂) ∈ (chartAt E₂ z.1).target from by
        rw [bfL]
        trivial)
    rwa [a9O] at h
  have h := hcov s ⟨hs.1.le, hs.2⟩ z.1 (B s) (D s) epsilon (hBs s hs) hDs
    (0, z.2) ⟨rfl, hz.1.le, hz.2.le⟩
    ⟨by rw [bfL]; trivial, hz⟩ rho jD.le
    (fun l hl i b => (qO z ⟨hz.1.le, hz.2.le⟩ s ⟨hs.1.le, hs.2⟩ l hl i b).le)
    j hj a
  simpa only [hzero] using h.trans cQ
end PoincareMT.nD
end
section
set_option backward.isDefEq.respectTransparency true
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.nD
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {I : mO} {F : bY n M I.domain}
theorem w1Q (R : asF F.metric I) :
    Ql (gI n) (𝓘(ℝ, ℝ)) ∞
      (fun z : R.product.e9.Point => afA R.aIM z) := by
  have ht : Ql (gI n) (𝓘(ℝ, ℝ)) ∞
      R.product.e9.rW := R.product.e9.bdJ
  have hc := F.bAa.comp_contMDiff
    (ht.prodMk (fV9 R.product))
    (fun z => ⟨z.1.property, mem_univ _⟩)
  apply hc.congr
  intro z
  have heq := jQE R F.connection z.1 z.2
  rw [R.product.bIM] at heq
  change afA R.aIM z =
    (F.connection z.1.val).aF (bld R.product z)
  rw [fWa]
  exact heq.symm
set_option backward.isDefEq.respectTransparency false in
theorem w1t
    (R : asF F.metric I)
    (t : (R.product.oZ.interval I).Point) (x : M) (v : Qc (𝓡 n) x) :
    mvfderiv (gI n)
      (fun z : R.product.e9.Point => afA R.aIM z)
      (R.product.amx.tol9 (t, x))
      (R.product.aGg.abS t x v).val =
      mvfderiv (𝓡 n) ((F.connection t.val).aF) x v := by
  have heq : (fun z : R.product.e9.Point =>
      afA R.aIM z) ∘
      (fun y : M => R.product.amx.tol9 (t, y)) =
      (F.connection t.val).aF :=
    funext (fun y => (jQE R F.connection t y).symm)
  have hs := R.product.amx.smooth.comp
    ((contMDiff_const (c := t)).prodMk contMDiff_id)
  change ContMDiff (𝓡 n) (gI n) ∞
    (fun y : M => R.product.amx.tol9 (t, y)) at hs
  have hd := mvfderiv_comp x
    ((w1Q R).mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp))
  rw [heq] at hd
  have hv := congrArg (fun L : Qc (𝓡 n) x →L[ℝ] ℝ => L v) hd
  change mvfderiv (𝓡 n) ((F.connection t.val).aF) x v =
    mvfderiv (gI n)
      (fun z : R.product.e9.Point => afA R.aIM z)
      (R.product.amx.tol9 (t, x))
      (mfderiv (𝓡 n) (gI n)
        (fun y : M => R.product.amx.tol9 (t, y)) x v) at hv
  rw [← R.product.aGg.abS_eq] at hv
  exact hv.symm
end PoincareMT.nD
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
open abq
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem nQX
    (g : RiemannianMetric n M) (D : aO g)
    (B : Qg (Qa ℝ (Fin n)) M)
    (hB : Qf (𝓡 n) (𝓡 n) ∞ B B.source)
    (hBi : Qf (𝓡 n) (𝓡 n) ∞ B.symm B.target)
    {x : Qa ℝ (Fin n)} (hx : x ∈ B.source) (hx0 : x ≠ 0)
    (afr : ∀ᶠ y in 𝓝 x, ∀ w,
      g.c7 B y y w = inner ℝ y w)
    (w : Qa ℝ (Fin n)) :
    D.k8 (fun y => ‖B.symm y‖ ^ 2) (B x)
        (mfderiv (𝓡 n) (𝓡 n) B x w) (mfderiv (𝓡 n) (𝓡 n) B x w) =
      2 * g.c7 B x
        (w + ajp (g.c7 B) x x w) w := by
  have hs := g74 B hBi (B.map_source hx)
    (by simpa only [B.left_inv hx] using hx0)
  have heq : ((fun y => ‖B.symm y‖ ^ 2) ∘ B) =ᶠ[𝓝 x]
      (fun y => ‖y‖ ^ 2) := by
    filter_upwards [B.open_source.mem_nhds hx] with y hy
    simp only [Function.comp_apply, B.left_inv hy]
  rw [D.hw6 B hB hBi hx (hs.pow 2) w w,
    heq.fderiv.fderiv_eq, heq.fderiv_eq]
  have kJ : fderiv ℝ (fderiv ℝ (fun y : Qa ℝ (Fin n) => ‖y‖ ^ 2)) x =
      2 • innerSL ℝ := by
    rw [fderiv_norm_sq]
    simpa only [two_smul] using
      ((innerSL ℝ (E := Qa ℝ (Fin n))).hasFDerivAt.add
        (innerSL ℝ).hasFDerivAt).fderiv
  rw [kJ, fderiv_norm_sq_apply]
  simp only [two_smul, add_apply, innerSL_apply_apply, cem]
  change (inner ℝ w w + inner ℝ w w) - _ = _
  have hD : B.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨hB.mdifferentiableOn (by simp), hBi.mdifferentiableOn (by simp)⟩
  have hp := oar
    ((g.aii
      (hB.contMDiffAt (B.open_source.mem_nhds hx))).differentiableAt (by simp))
    (g.aVi (hD.mfderiv_injective hx))
    (Eventually.of_forall fun _ a b => g.symm _ _ _) afr w
  linarith
theorem tuq [T2Space M]
    (g : RiemannianMetric n M) (D : aO g)
    {K : ℝ} (hK : 0 ≤ K)
    (hsec : ∀ x : M, ∀ u v : Qc (𝓡 n) x,
      -K ≤ D.oH x u v)
    {e : Qa ℝ (Fin n) → M} {R : ℝ}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hnorm : ∀ a b, g.c7 e 0 a b = inner ℝ a b)
    (ads : ∀ v ∈ Metric.ball 0 R,
      g.og (fun r : ℝ => e (r • v))
        {r : ℝ | r • v ∈ Metric.ball 0 R})
    (B : Qg (Qa ℝ (Fin n)) M)
    (heB : EqOn e B B.source)
    (hB : Qf (𝓡 n) (𝓡 n) ∞ B B.source)
    (hBi : Qf (𝓡 n) (𝓡 n) ∞ B.symm B.target)
    {v : Qa ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R) (hvB : v ∈ B.source)
    (hv0 : v ≠ 0)
    (hmin : g.edist (e 0) (e v) = ENNReal.ofReal ‖v‖)
    (w : Qc (𝓡 n) (e v)) :
    D.k8 (fun y => ‖B.symm y‖) (e v) w w ≤
      (1 / ‖v‖ + K * ‖v‖ / 3) * g.inner (e v) w w := by
  have hD : B.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨hB.mdifferentiableOn (by simp), hBi.mdifferentiableOn (by simp)⟩
  have heq : e =ᶠ[𝓝 v] B :=
    Filter.eventuallyEq_of_mem (B.open_source.mem_nhds hvB) heB
  have hiB : (mfderiv (𝓡 n) (𝓡 n) B v).IsInvertible := ⟨hD.mfderiv hvB, rfl⟩
  have hi : (mfderiv (𝓡 n) (𝓡 n) e v).IsInvertible := by
    rw [heq.mfderiv_eq]
    exact hiB
  have hcoeff : g.c7 e =ᶠ[𝓝 v] g.c7 B := by
    filter_upwards [eventually_eventually_nhds.mpr heq] with y hy
    change e =ᶠ[𝓝 y] B at hy
    unfold c7
    rw [hy.mfderiv_eq, hy.self_of_nhds]
  have hΓ : ajp (g.c7 e) v =
      ajp (g.c7 B) v := by
    funext a b
    simp only [ajp, hcoeff.self_of_nhds, hcoeff.fderiv_eq]
  have afr : ∀ᶠ y in 𝓝 v, ∀ z,
      g.c7 B y y z = inner ℝ y z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hv, hcoeff] with y hy hcy z
    rw [← hcy]
    exact g.djP D he hnorm ads y hy z
  let z := (mfderiv (𝓡 n) (𝓡 n) e v).inverse w
  have hbound := fDu.tuo
    g D hK hsec he hnorm ads hv hv0 hi.bijective hmin z
  have hsq := g.nQX D B hB hBi hvB hv0 afr z
  rw [← heq.mfderiv_eq, ← heq.self_of_nhds, hi.self_apply_inverse] at hsq
  rw [hcoeff.self_of_nhds, hΓ] at hbound
  have afR : g.c7 B v z z = g.inner (e v) w w := by
    rw [← hcoeff.self_of_nhds]
    change g.inner (e v) (mfderiv (𝓡 n) (𝓡 n) e v z)
      (mfderiv (𝓡 n) (𝓡 n) e v z) = _
    rw [hi.self_apply_inverse]
  rw [afR] at hbound
  have hs := g74 B hBi (B.map_source hvB)
    (by simpa only [B.left_inv hvB] using hv0)
  rw [← heq.self_of_nhds] at hs
  have hmul := D.nQY hs hs w w
  simp only [← sq, show B.symm (e v) = v by rw [heq.self_of_nhds, B.left_inv hvB]] at hmul
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have htarget : (1 / ‖v‖ + K * ‖v‖ / 3) * ‖v‖ = 1 + K * ‖v‖ ^ 2 / 3 := by
    field_simp
  apply (mul_le_mul_iff_of_pos_right hr).mp
  rw [mul_assoc, mul_comm (g.inner (e v) w w) ‖v‖, ← mul_assoc, htarget]
  nlinarith [sq_nonneg (mvfderiv (𝓡 n) (fun y => ‖B.symm y‖) (e v) w)]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Function
open scoped Manifold ContDiff
namespace PoincareMT
theorem ttd {s ell : ℝ}
    (hs : 0 < s) (hell : 0 ≤ ell) (N : ℕ)
    (tO : ell ≤ c8N s N) :
    2 * ((N : ℝ) + 1) * (2 * (N : ℝ) * ell) ≤
      (c8O s N / 2) / 16 := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have aCV : (2 : ℝ) ^ N ≤ (4 : ℝ) ^ N := by gcongr; norm_num
  have hp4 : 2 * (N : ℝ) * ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ 4 := by
    nlinarith [sq_nonneg (N : ℝ), sq_nonneg ((N : ℝ) ^ 2),
      mul_nonneg hN (sq_nonneg (N : ℝ))]
  have hden : 0 < 1024 * ((N : ℝ) + 1) ^ 4 * (4 : ℝ) ^ N := by positivity
  have hcap : ell * (1024 * ((N : ℝ) + 1) ^ 4 * (4 : ℝ) ^ N) ≤ s :=
    (le_div_iff₀ hden).mp tO
  have hcoeff : 2048 * (2 : ℝ) ^ N * (N : ℝ) * ((N : ℝ) + 1) ≤
      1024 * ((N : ℝ) + 1) ^ 4 * (4 : ℝ) ^ N := by
    calc
      _ = 1024 * (2 * (N : ℝ) * ((N : ℝ) + 1)) * (2 : ℝ) ^ N := by ring
      _ ≤ _ := by gcongr
  have aPA : 2048 * (2 : ℝ) ^ N * (N : ℝ) * ((N : ℝ) + 1) * ell ≤ s := by
    nlinarith [mul_le_mul_of_nonneg_right hcoeff hell]
  have jg : 512 * (2 : ℝ) ^ N * ((c8O s N / 2) / 16) = s := by
    unfold c8O
    field_simp
    norm_num
  have dlq : 0 < 512 * (2 : ℝ) ^ N := by positivity
  apply (mul_le_mul_iff_right₀ dlq).mp
  rw [jg]
  nlinarith [aPA]
theorem tsz {s ell : ℝ}
    (hs : 0 < s) (hell : 0 ≤ ell) (N : ℕ)
    (tO : ell ≤ c8N s N) :
    2 * (N : ℝ) * ell < (c8O s N / 2) / 16 ∧
    (N : ℝ) * (2 * (N : ℝ) * ell) ^ 2 < ((c8O s N / 2) / 16) ^ 2 := by
  let delta := 2 * (N : ℝ) * ell
  let beta := (c8O s N / 2) / 16
  have hd : 0 ≤ delta := by dsimp [delta]; positivity
  have hb : 0 < beta := by dsimp [beta]; exact div_pos (div_pos (oaN hs N) (by norm_num)) (by norm_num)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hbound : 2 * ((N : ℝ) + 1) * delta ≤ beta :=
    ttd hs hell N tO
  have hNb : (N : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (N : ℝ)]
  have hsq : (((N : ℝ) + 1) * delta) ^ 2 ≤ (beta / 2) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr (by linarith)
  change delta < beta ∧ (N : ℝ) * delta ^ 2 < beta ^ 2
  constructor
  · nlinarith
  · nlinarith [mul_le_mul_of_nonneg_right hNb (sq_nonneg delta), sq_pos_of_pos hb]
theorem tsA {s ell : ℝ}
    (hs : 0 < s) (hell : 0 ≤ ell) (N : ℕ)
    (tO : ell ≤ c8N s N) :
    (2 : ℝ) ^ N * (c8O s N + ell) < s / 4 := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hp4 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 4 := one_le_pow₀ (by linarith)
  have aCV : (2 : ℝ) ^ N ≤ (4 : ℝ) ^ N := by gcongr; norm_num
  have hden : 0 < 1024 * ((N : ℝ) + 1) ^ 4 * (4 : ℝ) ^ N := by positivity
  have hcap : ell * (1024 * ((N : ℝ) + 1) ^ 4 * (4 : ℝ) ^ N) ≤ s :=
    (le_div_iff₀ hden).mp tO
  have hcoeff : 1024 * (2 : ℝ) ^ N ≤
      1024 * ((N : ℝ) + 1) ^ 4 * (4 : ℝ) ^ N := by
    calc
      _ = 1024 * 1 * (2 : ℝ) ^ N := by ring
      _ ≤ _ := by gcongr
  have aPA : 1024 * (2 : ℝ) ^ N * ell ≤ s := by
    nlinarith [mul_le_mul_of_nonneg_right hcoeff hell]
  have jg : (2 : ℝ) ^ N * c8O s N = s / 16 := by
    unfold c8O
    field_simp
  rw [mul_add, jg]
  nlinarith
end PoincareMT
end
end
section
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology BigOperators
namespace PoincareMT
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
theorem tso
    {n : ℕ} (G : RiemannianMetric n (Qa ℝ (Fin n)))
    (D : aO G)
    (afr : ∀ x w : Qa ℝ (Fin n), G.inner x x w = inner ℝ x w)
    (hnorm : ∀ a b : Qa ℝ (Fin n), G.inner 0 a b = inner ℝ a b)
    (hbound : ∀ x v : Qa ℝ (Fin n),
      ‖v‖ / 2 ≤ G.cV x v ∧ G.cV x v ≤ 3 * ‖v‖ / 2)
    {m : ℕ} (hm : 0 < m) {r δ K : ℝ} (hr : 0 < r)
    (hδ : δ < r / 16) (zQ : (m : ℝ) * δ ^ 2 < (r / 16) ^ 2)
    (d : Qa ℝ (Fin n) → Qa ℝ (Fin n))
    {U : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    (hdom : Metric.closedBall 0 r ⊆ U)
    (hsmooth : ∀ i : Fin m, Qf (𝓡 n) (𝓡 n) ∞ (d^[i.val]) U)
    (hcenter : ∀ i : Fin m, ‖d^[i.val] 0‖ ≤ δ)
    (p8 : EqOn (d^[m]) id (Metric.closedBall 0 r))
    (kUw : ∀ x ∈ Metric.closedBall (0 : Qa ℝ (Fin n)) r,
      ‖d x‖ ≤ δ + 2 * ‖x‖)
    (hfree : ∀ x ∈ Metric.closedBall (0 : Qa ℝ (Fin n)) r, d x ≠ x)
    (d7 : ∀ i : Fin m, ∀ x ∈ Metric.ball 0 r,
      ∀ a b : Qa ℝ (Fin n), G.inner x a b = G.inner (d^[i.val] x)
        (mfderiv (𝓡 n) (𝓡 n) (d^[i.val]) x a)
        (mfderiv (𝓡 n) (𝓡 n) (d^[i.val]) x b))
    (cQ : ∀ i : Fin m, ∀ x ∈ Metric.ball 0 r,
      ‖d^[i.val] x‖ ≤ Poincare.ODE.Jacobi.a5b K / 4)
    (kq : ∀ i : Fin m, ∀ x ∈ Metric.ball 0 r, ∀ t ∈ Icc (0 : ℝ) 1,
      D.iQ (t • d^[i.val] x) ≤ K) : False := by
  have hcont : ∀ i : Fin m, Qq (d^[i.val]) (Metric.closedBall 0 r) :=
    fun i x hx => ((hsmooth i).contMDiffAt
      (hU.mem_nhds (hdom hx))).continuousAt.continuousWithinAt
  have eKz : ∀ i : Fin m,
      Qf (𝓡 n) (𝓡 n) ∞ (d^[i.val]) (Metric.ball 0 r) :=
    fun i => (hsmooth i).mono (Metric.ball_subset_closedBall.trans hdom)
  obtain ⟨y, hne, hy, hdy, tsp, tsq⟩ :=
    tsr hm hr hδ zQ d hcont hcenter
      p8 kUw hfree
  obtain ⟨ε, hε, γ, hγ, hγ0, hγ1, _, bSo⟩ :=
    G.tss hbound y (d y)
  have rP : ‖d y - y‖ < r / 4 := by
    have h := norm_sub_le (d y) y
    linarith
  have bKQ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball, dist_zero_right]
    have h := bSo t ht
    linarith
  let I := Ioo (-ε) (1 + ε) ∩ γ ⁻¹' Metric.ball 0 r
  have hI : IsOpen I :=
    hγ.contMDiffOn.continuousOn.isOpen_inter_preimage isOpen_Ioo Metric.isOpen_ball
  have hsub : Icc (0 : ℝ) 1 ⊆ I := by
    intro t ht
    exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, bKQ t ht⟩
  have hγI : G.og γ I := fun t ht => hγ t ht.1
  have ow (i : Fin m) : G.og ((d^[i.val]) ∘ γ) I :=
    hγI.trQ Metric.isOpen_ball (eKz i) (d7 i) hI
      (fun _ ht => ht.2)
  have hstrict : StrictConvexOn ℝ (Icc (0 : ℝ) 1)
      (fun t => ∑ i : Fin m, ‖d^[i.val] (γ t)‖ ^ 2) := by
    apply RiemannianMetric.trP D afr hnorm
      Finset.univ (fun i : Fin m => (d^[i.val]) ∘ γ)
      (fun i _ => ow i) hI zero_le_one hsub
      (j := ⟨0, hm⟩) (Finset.mem_univ _) ?_
      (fun i _ t ht => cQ i (γ t) (bKQ t ht))
      (fun i _ t ht s hs => kq i (γ t) (bKQ t ht) s hs)
    simpa only [Function.comp_apply, Function.iterate_zero, id_eq, hγ0, hγ1] using hne
  have heq := tst tsp tsq γ
    (fun t ht => Metric.ball_subset_closedBall (bKQ t ht)) hγ0 hγ1
    (fun _ => hstrict)
  exact hne heq
end PoincareMT
end
end
section
open Set Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem ttp
    (g : RiemannianMetric n M) (hc : mC g)
    {C : ℝ} (hC : 0 < C) (p : M) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in 𝓝 p, r ≤ g.aVj hc C q := by
  let E := Qa ℝ (Fin n)
  let c := extChartAt (𝓡 n) p
  have hinj : Function.Injective
      (mfderiv (𝓡 n) (𝓡 n) (fun v => g.gqr hc p (c p, v)) 0) := by
    rw [g.oa1 hc p]
    obtain ⟨e, he0, _, he, he', _, heq⟩ :=
      g.oa2 hc p
    rw [heq.mfderiv_eq]
    exact (show e.MDifferentiable (𝓡 n) (𝓡 n) from
      ⟨he.mdifferentiableOn (by simp), he'.mdifferentiableOn (by simp)⟩).mfderiv_injective he0
  obtain ⟨W, hW, dls⟩ := Poincare.oa3
    (g.kUH hc p (z := (c p, (0 : E)))
      (mem_extChartAt_target p)) hinj
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨s, hs, hsV⟩ := g.hg8 p hV
  obtain ⟨L, hL⟩ := g.eJf p
  have hnorm (v : E) : g.cV p v = ‖L.symm v‖ := by
    simpa only [L.apply_symm_apply] using g.d4S p L hL (L.symm v)
  have hK6 : Qy (𝓡 n) (𝓡 n) ∞ c.symm (c p) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds (mem_extChartAt_target p))
  have hframe (v : E) : ‖L.symm v‖ =
      g.cV (c.symm (c p)) (mfderiv (𝓡 n) (𝓡 n) c.symm (c p) v) := by
    have hd := mfderivWithin_range_extChartAt_symm (I := 𝓡 n) (x := p)
    simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hd
    have hvec : mfderiv (𝓡 n) (𝓡 n) c.symm (c p) v = v :=
      congrArg (fun A => A v) hd
    rw [hvec, c.left_inv (mem_extChartAt_source p)]
    exact (hnorm v).symm
  have mK := g.eKt hK6 L.symm hframe
    (by norm_num : (1 : ℝ≥0) < 2)
  let r := min (s / 2) C
  have hr : 0 < r := lt_min (half_pos hs) hC
  have iJ : ∀ᶠ x in 𝓝 (c p), r ≤ g.aVj hc C (c.symm x) := by
    filter_upwards [hU, mK,
      (isOpen_extChartAt_target (I := 𝓡 n) p).mem_nhds (mem_extChartAt_target p)]
      with x hxU hxnorm hx
    apply g.jnE hc (c.symm x) hr.le (min_le_right _ _)
    let A : E →L[ℝ] E := mfderiv (𝓡 n) (𝓡 n) c (c.symm x)
    have yQ (v : E) : mfderiv (𝓡 n) (𝓡 n) c.symm x (A v) = v := by
      have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 n) hx
      simp only [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
      exact congrArg (fun B => B v) h
    have hmem (v : E) (hv : g.cV (c.symm x) v < r) : A v ∈ V := by
      apply hsV
      change g.cV p (A v) < s
      rw [hnorm]
      have h := (hxnorm (A v)).1
      rw [yQ] at h
      have azm : r ≤ s / 2 := min_le_left _ _
      norm_num only [NNReal.coe_ofNat] at h
      linarith
    intro v hv w hw heq
    have hco : A v = A w := congrArg Prod.snd
      (dls (x₁ := (x, A v)) (x₂ := (x, A w))
        (hUV ⟨hxU, hmem v hv⟩) (hUV ⟨hxU, hmem w hw⟩) (by
        refine Prod.ext (by rfl) ?_
        change g.a91 hc (c.symm x)
          (mfderiv (𝓡 n) (𝓡 n) c.symm x (A v)) =
          g.a91 hc (c.symm x) (mfderiv (𝓡 n) (𝓡 n) c.symm x (A w))
        rwa [yQ, yQ]))
    have h := congrArg (fun u => mfderiv (𝓡 n) (𝓡 n) c.symm x u) hco
    simpa only [yQ] using h
  refine ⟨r, hr, ?_⟩
  filter_upwards [(continuousAt_extChartAt p).preimage_mem_nhds iJ,
    (isOpen_extChartAt_source (I := 𝓡 n) p).mem_nhds (mem_extChartAt_source p)]
    with q hq hqc
  change r ≤ g.aVj hc C (c.symm (c q)) at hq
  simpa only [c.left_inv hqc] using hq
theorem st4
    (g : RiemannianMetric n M) (hc : mC g)
    {C : ℝ} (hC : 0 < C) {S : Set M} (hS : Ja S) :
    ∃ r : ℝ, 0 < r ∧ ∀ p ∈ S, r ≤ g.aVj hc C p := by
  classical
  choose r hr hlocal using fun p => g.ttp hc hC p
  let U : M → Set M := fun p => {q | r p ≤ g.aVj hc C q}
  obtain ⟨s, _, hs⟩ := hS.elim_nhds_subcover U (fun p _ => hlocal p)
  refine ⟨s.fold min 1 r, (Finset.lt_fold_min (0 : ℝ)).mpr
    ⟨zero_lt_one, fun p _ => hr p⟩, ?_⟩
  intro p hp
  obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.mp (hs hp)
  exact ((Finset.fold_min_le (r q)).mpr (Or.inr ⟨q, hq, le_rfl⟩)).trans hpq
theorem st5
    [Qn M] (g : RiemannianMetric n M) (hc : mC g)
    {C c : ℝ} (hC : 0 ≤ C) (aeZT : c < 1) (p y : M)
    (hypos : 0 < (g.edist p y).toReal)
    (hy : (g.edist p y).toReal < g.aVj hc C p) :
    ∀ s : ℝ, 0 < s → ∃ z : M, (g.edist y z).toReal < s ∧
      c * (g.edist y z).toReal < (g.edist p z).toReal - (g.edist p y).toReal := by
  obtain ⟨ε, hε, γ, hγ, hγ0, hγ1, hmin⟩ :=
    g.bzJ hc p y
  let v := deriv (fun t => extChartAt (𝓡 n) p (γ t)) 0
  have h0 : (0 : ℝ) ∈ Ioo (-ε) (1 + ε) := by constructor <;> linarith
  have dNx : Qt (fun t => extChartAt (𝓡 n) p (γ t)) v 0 :=
    (hγ.aQV h0 p
      (by simpa only [hγ0] using mem_extChartAt_source p)).1
  have aB7 : g.cV p v = (g.edist p y).toReal := by
    have h := congrArg ENNReal.toReal
      (hγ.bxn hε hγ0 dNx hmin)
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ g.cV p v from
      Real.sqrt_nonneg _)] using h
  have hvy : g.a91 hc p v = y := by
    rw [← hγ1]
    apply g.hK7 hc p v _ hγ0 dNx
    intro t ht
    exact hγ t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let a := (g.edist p y).toReal
  have ha : 0 < a := hypos
  have hnorm (t : ℝ) (ht : 0 ≤ t) : g.cV p (t • v) = t * a := by
    simp only [cV, map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
    exact congrArg (t * ·) aB7
  intro s hs
  let δ := min s (g.aVj hc C p - a) / 2
  have hδ : 0 < δ := half_pos (lt_min hs (sub_pos.mpr hy))
  have hδs : δ < s := by
    dsimp only [δ]
    linarith [min_le_left s (g.aVj hc C p - a)]
  have haδ : a + δ < g.aVj hc C p := by
    dsimp only [δ]
    linarith [min_le_right s (g.aVj hc C p - a)]
  let w := ((a + δ) / a) • v
  have hw : g.cV p w = a + δ := by
    rw [hnorm _ (div_nonneg (by linarith) ha.le), div_mul_cancel₀ _ ha.ne']
  let z := g.a91 hc p w
  have hpz : (g.edist p z).toReal = a + δ := by
    rw [g.oa4
      hc hC p (by rw [hw]; exact haδ), hw, ENNReal.toReal_ofReal (by linarith)]
  have ht : a / (a + δ) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ha.le (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have abK : (a / (a + δ)) • w = v := by
    dsimp only [w]
    rw [smul_smul]
    have hcancel : a / (a + δ) * ((a + δ) / a) = 1 := by
      field_simp
    rw [hcancel, one_smul]
  have hleft : g.a5c hc p w (a / (a + δ)) = y := by
    rw [← g.oa5, abK, hvy]
  have ttq : (g.edist y z).toReal ≤ δ := by
    have hd := g.kUI hc p w ht
      (by norm_num : (1 : ℝ) ∈ Icc 0 1)
    have heq : |a / (a + δ) - 1| * g.cV p w = δ := by
      rw [abs_of_nonpos (by linarith [ht.2]), hw]
      field_simp
      ring
    rw [hleft, heq] at hd
    change g.edist y z ≤ ENNReal.ofReal δ at hd
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hd).trans_eq
      (ENNReal.toReal_ofReal hδ.le)
  have ttr : δ ≤ (g.edist y z).toReal := by
    have h := (abs_le.mp (g.cYB p y z)).1
    rw [hpz] at h
    change - (g.edist y z).toReal ≤ a - (a + δ) at h
    linarith
  have hyz : (g.edist y z).toReal = δ := le_antisymm ttq ttr
  refine ⟨z, hyz ▸ hδs, ?_⟩
  rw [hyz, hpz]
  change c * δ < a + δ - a
  nlinarith
end PoincareMT.RiemannianMetric
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology Bundle
namespace PoincareMT.RiemannianMetric
open aOe ah8 hIy
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
omit [T2Space M] in
private theorem ckU (g : RiemannianMetric n M) (p : M)
    (v : Qc (𝓡 n) p) (c : ℝ) :
    g.cV p (c • v) = |c| * g.cV p v := by
  simp only [cV, map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
omit [T2Space M] in
private theorem kUi (g : RiemannianMetric n M) (D : aO g)
    (x : M) (u v : Qc (𝓡 n) x) (a : ℝ) :
    D.curvature x u (a • v) (a • v) = a ^ 2 • D.curvature x u v v := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro w
  change D.jW x u (a • v) w (a • v) =
    inner ℝ (a ^ 2 • D.curvature x u v v) w
  rw [real_inner_smul_left]
  change D.jW x u (a • v) w (a • v) =
    a ^ 2 * D.jW x u v w v
  rw [D.bxr, D.bst]
  ring
theorem oac
    (g : RiemannianMetric n M) (D : aO g) {R : ℝ}
    {e : Qa ℝ (Fin n) → M}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (oC : (mfderiv (𝓡 n) (𝓡 n) e 0).IsInvertible)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v))
        {t : ℝ | t • v ∈ Metric.ball 0 R})
    (oM : ∀ v ∈ Metric.ball 0 R, ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (e (t • v))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (s • v)) t 1) = ‖v‖)
    {v : Qa ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R) (hv0 : v ≠ 0)
    (hmin : g.edist (e ((-1 / 3 : ℝ) • v)) (e v) =
      ENNReal.ofReal ((4 / 3 : ℝ) * ‖v‖)) :
    (mfderiv (𝓡 n) (𝓡 n) e v).IsInvertible := by
  apply fGY
  apply (injective_iff_map_eq_zero _).mpr
  change ∀ w : EuclideanSpace ℝ (Fin n), mfderiv (𝓡 n) (𝓡 n) e v w = 0 → w = 0
  intro w hw
  by_contra hw0
  have hvR : ‖v‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  have hR : 0 < R := (norm_nonneg v).trans_lt hvR
  have as4 : Qy (𝓡 n) (𝓡 n) ∞ e 0 :=
    he.contMDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using hR))
  obtain ⟨δ, hδ, cQ⟩ := exists_pos_mul_lt (sub_pos.mpr hvR) ‖v‖
  let I₀ := Ioo (-(1 + δ)) (1 + δ)
  let q : ℝ → M := fun t => e (t • v)
  let J₀ : (t : ℝ) → Qc (𝓡 n) (q t) :=
    fun t => mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (t • (v + s • w))) 0 1
  have hdom : ∀ t ∈ I₀, t • v ∈ Metric.ball 0 R := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have htime : |t| ≤ 1 + δ := (abs_lt.mpr ht).le
    have hmul := mul_le_mul_of_nonneg_right htime (norm_nonneg v)
    nlinarith
  have hI₀ : IsOpen I₀ := isOpen_Ioo
  have bzO : g.og q I₀ := fun t ht => ow v hv t (hdom t ht)
  have hq : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ q I₀ := by
    apply he.comp
    · apply contMDiffOn_iff_contDiffOn.mpr
      fun_prop
    · exact hdom
  have hJ₀ : ∀ t ∈ I₀, Qu ℝ ∞ (af5 q (q t) J₀) t := by
    intro t ht
    exact kUj v w
      (he.contMDiffAt (Metric.isOpen_ball.mem_nhds (hdom t ht))) (mem_extChartAt_source _)
  have kUk : ∀ t ∈ I₀,
      afs g q (afs g q J₀ 1) 1 t =
        -D.curvature (q t) (J₀ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) q t 1) := by
    intro t ht
    exact eq_neg_of_add_eq_zero_left
      (g.oal D he ow hv w (hdom t ht))
  have hzero : (0 : ℝ) ∈ I₀ := by constructor <;> linarith
  have kUl : afs g q J₀ 1 0 ≠ 0 := by
    rw [g.glx as4 v w]
    intro hzero
    apply hw0
    apply oC.injective
    simpa only [map_zero] using hzero
  let f : ℝ → ℝ := fun t => (4 / 3) * t + (-1 / 3)
  let γ := q ∘ f
  let J : (t : ℝ) → Qc (𝓡 n) (γ t) := fun t => J₀ (f t)
  let I := f ⁻¹' I₀
  have hf : ContDiff ℝ ∞ f := by dsimp [f]; fun_prop
  have hI : IsOpen I := hI₀.preimage hf.continuous
  have hγ : Qf 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ I :=
    hq.comp hf.contMDiff.contMDiffOn (fun _ ht => ht)
  have eHB : g.og γ I := bzO.bip (4 / 3) (-1 / 3)
  have hsub : Icc (-δ / 4) (1 + δ / 4) ⊆ I := by
    intro t ht
    change f t ∈ I₀
    dsimp [f, I₀]
    constructor <;> linarith [ht.1, ht.2]
  have h01 : Icc (0 : ℝ) 1 ⊆ I := by
    intro t ht
    apply hsub
    constructor <;> linarith [ht.1, ht.2]
  have hJ : ∀ t ∈ I, Qu ℝ ∞ (af5 γ (γ t) J) t := by
    intro t ht
    exact (hJ₀ (f t) ht).comp t hf.contDiffAt
  have hjac : ∀ t ∈ Icc (0 : ℝ) 1,
      afs g γ (afs g γ J 1) 1 t =
        -D.curvature (γ t) (J t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) := by
    intro t ht
    have hqt := hq.contMDiffAt (hI₀.mem_nhds (h01 ht))
    dsimp only [γ, J, Function.comp_def, f]
    rw [kUf g hI₀ hq hJ₀ (h01 ht),
      kUk _ (h01 ht), gql hqt]
    rw [kUi, smul_neg]
  have hJ1 : J 1 = 0 := by
    change J₀ ((4 / 3) * 1 + (-1 / 3)) = 0
    rw [show (4 / 3 : ℝ) * 1 + (-1 / 3) = 1 by ring]
    exact (d2X v w
      ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds hv)).mdifferentiableAt (by simp))).trans hw
  have trs : J (1 / 4) = 0 := by
    change J₀ ((4 / 3) * (1 / 4) + (-1 / 3)) = 0
    rw [show (4 / 3 : ℝ) * (1 / 4) + (-1 / 3) = 0 by ring]
    exact dMn e v w
  have trt : afs g γ J 1 (1 / 4) ≠ 0 := by
    have heq : (4 / 3 : ℝ) * (1 / 4) + (-1 / 3) = 0 := by ring
    have hd := hIZ g (a := 4 / 3) (b := -1 / 3)
      (t := 1 / 4) (by rw [heq]; exact hq.contMDiffAt (hI₀.mem_nhds hzero))
      (by rw [heq]; exact (hJ₀ 0 hzero).differentiableAt (by simp))
    dsimp only [γ, J, Function.comp_def, f]
    rw [hd, heq]
    exact smul_ne_zero (by norm_num : (4 / 3 : ℝ) ≠ 0) kUl
  have eKx := oam D (a := -δ / 4) (b := 1 + δ / 4)
    (by linarith) (by linarith) (by norm_num : (1 / 4 : ℝ) ∈ Icc 0 1)
    hI hγ hsub hJ hjac hJ1 trt
  obtain ⟨C, hC⟩ := bzO.bxo
    (by linarith : -(1 + δ) < 1 + δ)
  have fGZ : (C : ℝ) = ‖v‖ :=
    (hC 0 hzero).symm.trans (oM v hv 0 (by simp))
  have bRT : ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ t 1) = (4 / 3) * ‖v‖ := by
    intro t ht
    have hqt := hq.contMDiffAt (hI₀.mem_nhds (h01 ht))
    dsimp only [γ, Function.comp_def, f]
    rw [gql hqt, ckU,
      abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3), hC _ (h01 ht), fGZ]
  have hn := oak g D
    (a := -δ / 4) (b := 1 + δ / 4) (c := 1 / 4)
    (by linarith) (by linarith) (by norm_num) hI hγ eHB hsub hJ hjac hJ1 eKx
    (mul_pos (by norm_num) (norm_pos_iff.mpr hv0)) bRT
    (by simpa [γ, q, f, show (4 / 3 : ℝ) + -1 / 3 = 1 by ring] using hmin)
  exact hn trs
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem oae
    {e : Qa ℝ (Fin n) → M}
    {U : Set (Qa ℝ (Fin n))}
    (hU : IsOpen U) (he : Qf (𝓡 n) (𝓡 n) ∞ e U)
    (θ : Qa ℝ (Fin n)) {t : ℝ} (ht : 0 ≤ t)
    (hsub : ∀ s ∈ Icc 0 t, s • θ ∈ U)
    (hi : ∀ s ∈ Icc 0 t,
      (mfderiv (𝓡 n) (𝓡 n) e (s • θ)).IsInvertible) :
    ∃ b : ℝ, t < b ∧
      (∀ s ∈ Icc 0 b, s • θ ∈ U) ∧
      ∀ s ∈ Icc 0 b,
        (mfderiv (𝓡 n) (𝓡 n) e (s • θ)).IsInvertible := by
  obtain ⟨B, htB, hBU, heB, hB, hBi⟩ := cOn
    hU he (hsub t ⟨ht, le_rfl⟩) (hi t ⟨ht, le_rfl⟩)
  have iJ : {s : ℝ | s • θ ∈ B.source} ∈ 𝓝 t :=
    (show ContinuousAt (fun s : ℝ => s • θ) t by fun_prop).preimage_mem_nhds
      (B.open_source.mem_nhds htB)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp iJ
  have htail : ∀ s ∈ Icc t (t + δ / 2), s • θ ∈ B.source := by
    intro s hs
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    linarith [hs.2]
  have hdiff : B.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨hB.mdifferentiableOn (by simp), hBi.mdifferentiableOn (by simp)⟩
  refine ⟨t + δ / 2, by linarith, ?_, ?_⟩
  · intro s hs
    rcases le_total s t with hst | hts
    · exact hsub s ⟨hs.1, hst⟩
    · exact hBU (htail s ⟨hts, hs.2⟩)
  · intro s hs
    rcases le_total s t with hst | hts
    · exact hi s ⟨hs.1, hst⟩
    · have hsB := htail s ⟨hts, hs.2⟩
      have heq : e =ᶠ[𝓝 (s • θ)] B :=
        Filter.eventuallyEq_of_mem (B.open_source.mem_nhds hsB) heB
      rw [heq.mfderiv_eq]
      exact ⟨hdiff.mfderiv hsB, rfl⟩
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem kT9
    (g : RiemannianMetric n M) (D : aO g) {p : M} {R : ℝ}
    {e : Qa ℝ (Fin n) → M}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R)) (he0 : e 0 = p)
    (oC : (mfderiv (𝓡 n) (𝓡 n) e 0).IsInvertible)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v))
        {t : ℝ | t • v ∈ Metric.ball 0 R})
    (oM : ∀ v ∈ Metric.ball 0 R, ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (e (t • v))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (s • v)) t 1) = ‖v‖)
    {v : Qa ℝ (Fin n)} (hv : v ∈ Metric.ball 0 R) (hv0 : v ≠ 0)
    (hmin : g.edist p (e v) = ENNReal.ofReal ‖v‖)
    (j6 : (mfderiv (𝓡 n) (𝓡 n) e v).IsInvertible) :
    ∀ s ∈ Icc (0 : ℝ) 1, (mfderiv (𝓡 n) (𝓡 n) e (s • v)).IsInvertible := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · rw [zero_smul]
    exact oC
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · rw [one_smul]
    exact j6
  have hR : ‖v‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  have hnorm : ‖s • v‖ = s * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hs0.le]
  have bHB : s⁻¹ * ‖s • v‖ = ‖v‖ := by
    rw [hnorm, ← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul]
  have hqv : s⁻¹ • (s • v) = v := by
    rw [smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
  apply g.kUn D he he0 oC ow oM
    (v := s • v) (q := s⁻¹)
  · rw [Metric.mem_ball, dist_zero_right, hnorm]
    exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)).trans_lt (by simpa using hR)
  · exact smul_ne_zero hs0.ne' hv0
  · exact (one_lt_inv₀ hs0).mpr hs1
  · simpa only [bHB] using hR
  · simpa only [bHB, hqv] using hmin
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem trb
    (g : RiemannianMetric n M) (D : aO g) {p : M} {R : ℝ}
    {L : Qa ℝ (Fin n) ≃L[ℝ] Qa ℝ (Fin n)}
    {e : Qa ℝ (Fin n) → M}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R)) (he0 : e 0 = p)
    (hed : HasFDerivAt (fun v => extChartAt (𝓡 n) p (e v)) L.toContinuousLinearMap 0)
    (ow : ∀ v ∈ Metric.ball 0 R,
      g.og (fun t : ℝ => e (t • v)) {t : ℝ | t • v ∈ Metric.ball 0 R})
    (oM : ∀ v ∈ Metric.ball 0 R, ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (e (t • v))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (fun s : ℝ => e (s • v)) t 1) = ‖v‖) :
    ∀ v ∈ Poincare.aCt.aC2 (fun w => g.edist p (e w)) R \
      Poincare.aCt.aVz
        (Poincare.aCt.aC2 (fun w => g.edist p (e w)) R) R,
      (mfderiv (𝓡 n) (𝓡 n) e v).IsInvertible := by
  apply Poincare.aCt.Conjugate.tw5 g p
  intro v hv h
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg v)
    (by simpa only [Metric.mem_ball, dist_zero_right] using hv)
  have oC := gqi
    ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using hR))).mdifferentiableAt
      (by simp)) he0 hed
  rcases h with hzero | ⟨hne, q, hq, hqR, hmin⟩
  · subst v
    exact oC
  · exact g.kUn D he he0 oC ow oM
      hv hne hq hqR hmin
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set
open scoped ENNReal Manifold ContDiff Topology
namespace Poincare.aCt
variable {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin 1)) M] [Qe (𝓡 1) ∞ M]
theorem tus
    (g : PoincareMT.RiemannianMetric 1 M) (p : M)
    {R : ℝ} {e : Qa ℝ (Fin 1) → M}
    (he : Qf (𝓡 1) (𝓡 1) ∞ e (Metric.ball 0 R))
    (oM : ∀ v ∈ Metric.ball 0 R, ∀ t ∈ Icc (0 : ℝ) 1,
      g.cV (e (t • v))
        (mfderiv (𝓘(ℝ, ℝ)) (𝓡 1) (fun u : ℝ => e (u • v)) t 1) = ‖v‖)
    (hdist : ∀ v ∈ Metric.ball 0 R, ∀ t ∈ Icc (0 : ℝ) 1,
      g.edist p (e (t • v)) ≤ ENNReal.ofReal ‖v‖ * ENNReal.ofReal t)
    (θ : Metric.sphere (0 : Qa ℝ (Fin 1)) 1) :
    AntitoneOn (fun t : ℝ =>
      (aC2 (fun v => g.edist p (e v)) R \
        aVz (aC2 (fun v => g.edist p (e v)) R) R).indicator
        (fun v => ENNReal.ofReal (g.zR e v))
        (t • (θ : Qa ℝ (Fin 1)))) (Ioo 0 R) := by
  classical
  let S := aC2 (fun v => g.edist p (e v)) R
  let T := aVz S R
  have ab8 : ∀ v ∈ S, ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a • v ∈ S := by
    intro v hv a ha0 ha1
    exact hIk g he hv (oM v hv.1) (hdist v hv.1) a ha0 ha1
  have hθ : ‖(θ : Qa ℝ (Fin 1))‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.property
  have hθ0 : (θ : Qa ℝ (Fin 1)) ≠ 0 := by
    intro h
    simp only [h, norm_zero, zero_ne_one] at hθ
  have hdensity (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) R) :
      g.zR e (t • (θ : Qa ℝ (Fin 1))) = 1 := by
    have bxE : t • (θ : Qa ℝ (Fin 1)) ∈ Metric.ball 0 R := by
      simpa only [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg ht.1.le, hθ, mul_one] using ht.2
    apply g.tut
      (smul_ne_zero ht.1.ne' hθ0)
    exact (g.oaj
      ((he.contMDiffAt (Metric.isOpen_ball.mem_nhds bxE)).mdifferentiableAt (by simp))).trans
      (oM _ bxE 1 (by simp))
  intro t ht s hs hts
  by_cases hsS : s • (θ : Qa ℝ (Fin 1)) ∈ S \ T
  · have htS : t • (θ : Qa ℝ (Fin 1)) ∈ S \ T := by
      have h := obq ab8 hsS
        (div_pos ht.1 hs.1) ((div_le_one hs.1).mpr hts)
      simpa only [smul_smul, div_mul_cancel₀ _ hs.1.ne'] using h
    change (S \ T).indicator _ _ ≤ (S \ T).indicator _ _
    simp only [indicator_of_mem hsS, indicator_of_mem htS, hdensity s hs, hdensity t ht,
      le_refl]
  · change (S \ T).indicator _ _ ≤ (S \ T).indicator _ _
    simp only [indicator_of_notMem hsS, zero_le]
end Poincare.aCt
end
end
section
noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff ENNReal Topology Bundle
namespace Poincare.aCt
variable {E : Type*} [Qj E] [Qp ℝ E]
  [Qh E] [Qi E] [FiniteDimensional ℝ E]
theorem obK (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : Integrable f μ) :
    Integrable (fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) =>
      f ((p.2 : ℝ) • (p.1 : E)))
      (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
  have hms : Qr ({0}ᶜ : Set E) := (measurableSet_singleton (0 : E)).compl
  have hi := (integrableOn_iff_comap_subtypeVal hms).mp hf.integrableOn
  apply (μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (Homeomorph.measurableEmbedding _)).mp
  convert hi using 1
  ext x
  have hn : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
  simp [smul_smul, mul_inv_cancel₀ hn]
private theorem tvL (k : ℕ) (f : ℝ → ℝ) :
    (∫ t : Ioi (0 : ℝ), f t ∂Measure.volumeIoiPow k) =
      ∫ t in Ioi (0 : ℝ), t ^ k * f t := by
  have fG8 : Measurable (fun t : Ioi (0 : ℝ) => ENNReal.ofReal ((t : ℝ) ^ k)) := by
    fun_prop
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul fG8
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  calc
    _ = ∫ t : Ioi (0 : ℝ), (t : ℝ) ^ k * f t ∂Measure.comap Subtype.val volume := by
      apply integral_congr_ae
      filter_upwards [] with t
      rw [ENNReal.toReal_ofReal (pow_nonneg t.property.le _)]
      rfl
    _ = _ := integral_subtype_comap measurableSet_Ioi (fun t : ℝ => t ^ k * f t)
theorem tvM (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : Integrable f μ) :
    Integrable (fun θ : Metric.sphere (0 : E) 1 =>
      ∫ t in Ioi (0 : ℝ), t ^ (Module.finrank ℝ E - 1) * f (t • (θ : E)))
      μ.toSphere := by
  convert (obK μ hf).integral_prod_left using 1
  ext θ
  exact (tvL _ (fun t => f (t • (θ : E)))).symm
theorem tvN (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} (hf : Integrable f μ) :
    ∀ᵐ θ : Metric.sphere (0 : E) 1 ∂μ.toSphere,
      IntegrableOn (fun t : ℝ => t ^ (Module.finrank ℝ E - 1) * f (t • (θ : E)))
        (Ioi (0 : ℝ)) := by
  have hi := (obK μ hf).prod_right_ae
  filter_upwards [hi] with θ hθ
  let k := Module.finrank ℝ E - 1
  have hm : Measurable (fun t : Ioi (0 : ℝ) => ENNReal.ofReal ((t : ℝ) ^ k)) := by
    fun_prop
  have hcoe (t : Ioi (0 : ℝ)) :
      ((ENNReal.ofReal ((t : ℝ) ^ k)).toNNReal : ℝ) = (t : ℝ) ^ k := by
    change (ENNReal.ofReal _).toReal = _
    exact ENNReal.toReal_ofReal (pow_nonneg t.property.le _)
  have h := integrable_withDensity_iff_integrable_smul
    (μ := Measure.comap (Subtype.val : Ioi (0 : ℝ) → ℝ) volume)
    (g := fun t : Ioi (0 : ℝ) => f ((t : ℝ) • (θ : E))) hm.ennreal_toNNReal
  have hi' : Integrable
      (fun t : Ioi (0 : ℝ) => (t : ℝ) ^ k * f ((t : ℝ) • (θ : E)))
      (Measure.comap Subtype.val volume) := by
    apply (show Integrable _ (Measure.volumeIoiPow k) ↔ _ from ?_).mp hθ
    simpa [Measure.volumeIoiPow, ENNReal.coe_toNNReal, NNReal.smul_def, hcoe] using h
  exact (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr hi'
theorem tvO (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} {r : ℝ} (hf : IntegrableOn f (Metric.ball 0 r) μ) :
    ∀ᵐ θ : Metric.sphere (0 : E) 1 ∂μ.toSphere,
      IntegrableOn (fun t : ℝ => t ^ (Module.finrank ℝ E - 1) * f (t • (θ : E)))
        (Ioo (0 : ℝ) r) := by
  have hi := tvN μ ((integrable_indicator_iff measurableSet_ball).mpr hf)
  filter_upwards [hi] with θ hθ
  have hsub : Ioo (0 : ℝ) r ⊆ Ioi (0 : ℝ) := fun _ ht => ht.1
  apply (integrableOn_congr_fun ?_ measurableSet_Ioo).mp (hθ.mono_set hsub)
  intro t ht
  have hnorm : ‖t • (θ : E)‖ = t := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp θ.property, mul_one,
      Real.norm_of_nonneg ht.1.le]
  dsimp only
  rw [indicator_of_mem (show t • (θ : E) ∈ Metric.ball (0 : E) r by
    simpa only [Metric.mem_ball, dist_zero_right, hnorm] using ht.2)]
theorem tvP (μ : Measure E) [μ.IsAddHaarMeasure]
    {f : E → ℝ} {r : ℝ} (hf : IntegrableOn f (Metric.ball 0 r) μ) :
    Integrable (fun θ : Metric.sphere (0 : E) 1 =>
      ∫ t in Ioo (0 : ℝ) r, t ^ (Module.finrank ℝ E - 1) * f (t • (θ : E)))
      μ.toSphere := by
  have hi := tvM μ
    ((integrable_indicator_iff measurableSet_ball).mpr hf)
  apply hi.congr
  filter_upwards [] with θ
  have hθ : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.1 θ.2
  rw [← integral_indicator measurableSet_Ioo,
    ← integral_indicator (measurableSet_Ioi (a := (0 : ℝ)))]
  apply integral_congr_ae
  filter_upwards [] with t
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · have htpos : 0 < t := ht
    have hnorm : ‖t • (θ : E)‖ = t := by
      rw [norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_of_pos ht]
    by_cases htr : t < r
    · have hmem : t • (θ : E) ∈ Metric.ball (0 : E) r := by
        simpa [Metric.mem_ball, dist_eq_norm, hnorm] using htr
      simp [ht, htr, htpos, hmem, mem_Ioo]
    · have hmem : t • (θ : E) ∉ Metric.ball (0 : E) r := by
        simpa [Metric.mem_ball, dist_eq_norm, hnorm] using htr
      simp [ht, htr, hmem, mem_Ioo]
  · have hnot : t ∉ Ioo (0 : ℝ) r := fun h => ht h.1
    simp [ht, hnot]
theorem tvQ (μ : Measure E) [μ.IsAddHaarMeasure]
    {P : E → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ)
      ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)),
      P ((p.2 : ℝ) • (p.1 : E)) := by
  rw [← μ.measurePreserving_homeomorphUnitSphereProd.map_eq,
    (Homeomorph.measurableEmbedding _).ae_map_iff]
  have hms : Qr ({0}ᶜ : Set E) := (measurableSet_singleton (0 : E)).compl
  have hi := (ae_restrict_iff_subtype hms).mp (ae_restrict_of_ae hP)
  filter_upwards [hi] with x hx
  have hn : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
  simpa [smul_smul, mul_inv_cancel₀ hn] using hx
theorem tvR (μ : Measure E) [μ.IsAddHaarMeasure]
    {P : E → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ θ : Metric.sphere (0 : E) 1 ∂μ.toSphere,
      ∀ᵐ t : ℝ, 0 < t → P (t • (θ : E)) := by
  have hp := Measure.ae_ae_of_ae_prod (tvQ μ hP)
  filter_upwards [hp] with θ hθ
  have fG8 : Measurable (fun t : Ioi (0 : ℝ) =>
      ENNReal.ofReal ((t : ℝ) ^ (Module.finrank ℝ E - 1))) := by fun_prop
  rw [Measure.volumeIoiPow, ae_withDensity_iff fG8] at hθ
  have hi : ∀ᵐ t : Ioi (0 : ℝ) ∂Measure.comap Subtype.val volume,
      P ((t : ℝ) • (θ : E)) := by
    filter_upwards [hθ] with t ht
    exact ht (ENNReal.ofReal_pos.mpr (pow_pos t.property _)).ne'
  exact (ae_restrict_iff' measurableSet_Ioi).mp
    ((ae_restrict_iff_subtype measurableSet_Ioi).mpr hi)
end Poincare.aCt
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qh M] [Qi M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem tvS
    (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M}
    {U s : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (hs : Qr s) (hsU : s ⊆ U) (hinj : InjOn f s)
    (r : ℝ) {F : M → ℝ}
    (hF : IntegrableOn F (f '' (s ∩ Metric.ball 0 r)) g.e6) :
    Integrable (fun θ : Metric.sphere (0 : Qa ℝ (Fin n)) 1 =>
      ∫ t in Ioo (0 : ℝ) r, t ^ (n - 1) *
        s.indicator (fun x => F (f x) * g.zR f x)
          (t • (θ : Qa ℝ (Fin n)))) volume.toSphere := by
  have hsd : Qr (s ∩ Metric.ball 0 r) :=
    hs.inter Metric.isOpen_ball.measurableSet
  have hFi := (g.kUY hU hf hsd
    (inter_subset_left.trans hsU) (hinj.mono inter_subset_left) F).mp hF
  have hind : IntegrableOn
      (s.indicator (fun x => F (f x) * g.zR f x))
      (Metric.ball 0 r) := by
    rw [IntegrableOn, integrable_indicator_iff hs, IntegrableOn,
      Measure.restrict_restrict hs]
    exact hFi
  simpa only [finrank_euclideanSpace_fin] using
    Poincare.aCt.tvP volume hind
theorem tvT
    (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M}
    {U s : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (hs : Qr s) (hsU : s ⊆ U) (hinj : InjOn f s)
    {P : M → Prop} (hP : ∀ᵐ y ∂g.e6.restrict (f '' s), P y) :
    ∀ᵐ x, x ∈ s → g.zR f x ≠ 0 → P (f x) := by
  have hemb := ContinuousOn.measurableEmbedding hs (hf.continuousOn.mono hsU) hinj
  rw [← g.kUZ hU hf hs hsU hinj,
    hemb.ae_map_iff] at hP
  have hρ : Qq (g.zR f) s := fun x hx =>
    (g.hIw
      (hf.contMDiffAt (hU.mem_nhds (hsU hx)))).continuousWithinAt
  have hρm := (ENNReal.continuous_ofReal.comp_continuousOn hρ).aemeasurable
    (μ := volume) hs
  change AEMeasurable (fun x => ENNReal.ofReal (g.zR f x))
    (volume.restrict s) at hρm
  have hp := (ae_restrict_iff_subtype (p := fun x => P (f x)) hs).mpr hP
  rw [restrict_withDensity hs, ae_withDensity_iff' hρm, ae_restrict_iff' hs] at hp
  filter_upwards [hp] with x hx hxs hne
  apply hx hxs
  exact (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (Real.sqrt_nonneg _) hne.symm)).ne'
theorem tvU
    (g : RiemannianMetric n M)
    {f : Qa ℝ (Fin n) → M}
    {U s : Set (Qa ℝ (Fin n))} (hU : IsOpen U)
    (hf : Qf (𝓡 n) (𝓡 n) ∞ f U)
    (hs : Qr s) (hsU : s ⊆ U) (hinj : InjOn f s)
    (r : ℝ) {P : M → Prop}
    (hP : ∀ᵐ y ∂g.e6.restrict (f '' (s ∩ Metric.ball 0 r)), P y) :
    ∀ᵐ θ : Metric.sphere (0 : Qa ℝ (Fin n)) 1 ∂volume.toSphere,
      ∀ᵐ t : ℝ ∂volume.restrict (Ioo (0 : ℝ) r),
        s.indicator (g.zR f) (t • (θ : Qa ℝ (Fin n))) ≠ 0 →
          P (f (t • (θ : Qa ℝ (Fin n)))) := by
  have hsd : Qr (s ∩ Metric.ball 0 r) :=
    hs.inter Metric.isOpen_ball.measurableSet
  have hp := g.tvT hU hf hsd
    (inter_subset_left.trans hsU) (hinj.mono inter_subset_left) hP
  have aA8 := Poincare.aCt.tvR volume hp
  filter_upwards [aA8] with θ hθ
  filter_upwards [ae_restrict_of_ae hθ, ae_restrict_mem measurableSet_Ioo] with t ht htr
  intro hne
  have hts : t • (θ : Qa ℝ (Fin n)) ∈ s := by
    by_contra h
    simp only [indicator_of_notMem h, ne_eq, not_true_eq_false] at hne
  have hnorm : ‖t • (θ : Qa ℝ (Fin n))‖ = t := by
    rw [norm_smul, mem_sphere_zero_iff_norm.mp θ.property, mul_one,
      Real.norm_of_nonneg htr.1.le]
  apply ht htr.1 ⟨hts, ?_⟩
  · simpa only [indicator_of_mem hts] using hne
  · simpa only [Metric.mem_ball, dist_zero_right, hnorm] using htr.2
end PoincareMT.RiemannianMetric
namespace Poincare.aCt
variable {n : ℕ} {M : Type*} [Qb M]
  [Qh M] [Qi M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
omit [Qh M] [Qi M] in
private theorem kU0
    (g : PoincareMT.RiemannianMetric n M) (p : M) {R : ℝ}
    {e : Qa ℝ (Fin n) → M}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R)) :
    Qr (aC2 (fun v => g.edist p (e v)) R \
      aVz (aC2 (fun v => g.edist p (e v)) R) R) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 n) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (Qa ℝ (Fin n))
      (Qc (𝓡 n) : M → Type _) :=
    ⟨⟨g.inner, g.toContinuousRiemannianMetric.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 n) M
  have hS : Qr (aC2 (fun v => g.edist p (e v)) R) := by
    apply hL6
    change ContinuousOn (fun v => EDist.edist p (e v)) (Metric.ball 0 R)
    exact continuous_edist.continuousOn.comp
      (continuous_const.continuousOn.prodMk he.continuousOn)
      (fun _ _ => Set.mem_univ _)
  exact hS.diff (hL7 hS)
theorem tqZ
    (g : PoincareMT.RiemannianMetric n M) (p : M)
    {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {e : Qa ℝ (Fin n) → M}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hcover : e '' aC2 (fun v => g.edist p (e v)) R = g.ball p R)
    (j8 : g.e6 (e '' aVz
      (aC2 (fun v => g.edist p (e v)) R) R) = 0)
    (hinj : InjOn e
      (aC2 (fun v => g.edist p (e v)) R \
        aVz (aC2 (fun v => g.edist p (e v)) R) R))
    {F : M → ℝ} (hF : IntegrableOn F (g.ball p r) g.e6) :
    Integrable (fun θ : Metric.sphere (0 : Qa ℝ (Fin n)) 1 =>
      ∫ t in Ioo (0 : ℝ) r, t ^ (n - 1) *
        (aC2 (fun v => g.edist p (e v)) R \
          aVz (aC2 (fun v => g.edist p (e v)) R) R).indicator
          (fun x => F (e x) * g.zR e x)
          (t • (θ : Qa ℝ (Fin n)))) volume.toSphere := by
  let S := aC2 (fun v => g.edist p (e v)) R
  let T := aVz S R
  have heq := jnT g p hcover j8 hr hrR
  have hFi : IntegrableOn F (e '' ((S \ T) ∩ Metric.ball 0 r)) g.e6 := by
    simpa only [IntegrableOn, Measure.restrict_congr_set heq] using hF
  exact g.tvS Metric.isOpen_ball he
    (kU0 g p he) (fun _ hx => hx.1.1) hinj r hFi
theorem tq5
    (g : PoincareMT.RiemannianMetric n M) (p : M)
    {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {e : Qa ℝ (Fin n) → M}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hcover : e '' aC2 (fun v => g.edist p (e v)) R = g.ball p R)
    (j8 : g.e6 (e '' aVz
      (aC2 (fun v => g.edist p (e v)) R) R) = 0)
    (hinj : InjOn e
      (aC2 (fun v => g.edist p (e v)) R \
        aVz (aC2 (fun v => g.edist p (e v)) R) R))
    {F : M → ℝ} (hF : IntegrableOn F (g.ball p r) g.e6) :
    ∀ᵐ θ : Metric.sphere (0 : Qa ℝ (Fin n)) 1 ∂volume.toSphere,
      IntegrableOn (fun t : ℝ => t ^ (n - 1) *
        (aC2 (fun v => g.edist p (e v)) R \
          aVz (aC2 (fun v => g.edist p (e v)) R) R).indicator
          (fun x => F (e x) * g.zR e x)
          (t • (θ : Qa ℝ (Fin n)))) (Ioo (0 : ℝ) r) := by
  let S := aC2 (fun v => g.edist p (e v)) R
  let T := aVz S R
  have heq := jnT g p hcover j8 hr hrR
  have hFi : IntegrableOn F (e '' ((S \ T) ∩ Metric.ball 0 r)) g.e6 := by
    simpa only [IntegrableOn, Measure.restrict_congr_set heq] using hF
  have hSD : Qr (S \ T) := kU0 g p he
  have tvV : Qr ((S \ T) ∩ Metric.ball 0 r) :=
    hSD.inter Metric.isOpen_ball.measurableSet
  have cQ : (S \ T) ∩ Metric.ball 0 r ⊆ Metric.ball 0 R := fun _ hx => hx.1.1.1
  have hwi := (g.kUY Metric.isOpen_ball he tvV
    cQ (hinj.mono inter_subset_left) F).mp hFi
  have hind : IntegrableOn
      ((S \ T).indicator (fun x => F (e x) * g.zR e x))
      (Metric.ball 0 r) := by
    rw [IntegrableOn, integrable_indicator_iff hSD, IntegrableOn,
      Measure.restrict_restrict hSD]
    exact hwi
  simpa only [finrank_euclideanSpace_fin] using tvO volume hind
theorem tq0
    (g : PoincareMT.RiemannianMetric n M) (p : M)
    {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {e : Qa ℝ (Fin n) → M}
    (he : Qf (𝓡 n) (𝓡 n) ∞ e (Metric.ball 0 R))
    (hcover : e '' aC2 (fun v => g.edist p (e v)) R = g.ball p R)
    (j8 : g.e6 (e '' aVz
      (aC2 (fun v => g.edist p (e v)) R) R) = 0)
    (hinj : InjOn e
      (aC2 (fun v => g.edist p (e v)) R \
        aVz (aC2 (fun v => g.edist p (e v)) R) R))
    {P : M → Prop} (hP : ∀ᵐ y ∂g.e6.restrict (g.ball p r), P y) :
    ∀ᵐ θ : Metric.sphere (0 : Qa ℝ (Fin n)) 1 ∂volume.toSphere,
      ∀ᵐ t : ℝ ∂volume.restrict (Ioo (0 : ℝ) r),
        (aC2 (fun v => g.edist p (e v)) R \
          aVz (aC2 (fun v => g.edist p (e v)) R) R).indicator
          (g.zR e) (t • (θ : Qa ℝ (Fin n))) ≠ 0 →
            P (e (t • (θ : Qa ℝ (Fin n)))) := by
  let S := aC2 (fun v => g.edist p (e v)) R
  let T := aVz S R
  have heq := jnT g p hcover j8 hr hrR
  have hPi : ∀ᵐ y ∂g.e6.restrict (e '' ((S \ T) ∩ Metric.ball 0 r)), P y := by
    simpa only [Measure.restrict_congr_set heq] using hP
  exact g.tvU Metric.isOpen_ball he
    (kU0 g p he) (fun _ hx => hx.1.1) hinj r hPi
end Poincare.aCt
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem jjE (g : RiemannianMetric n M)
    (p : M) {ε : ℝ} (hε : 0 < ε) :
    let B₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M, ∃ r : ℝ,
      0 < r ∧ Metric.ball 0 r ⊆ e.source ∧ e 0 = p ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source ∧
      ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧
      ∀ y ∈ Metric.ball 0 r,
        ‖g.c7 e y - B₀‖ < ε ∧
        ‖abq.aaZ (g.c7 e) y‖ < ε ∧
        ∀ v, (1 - ε) * ‖v‖ ^ 2 ≤ g.c7 e y v v ∧
          g.c7 e y v v ≤ (1 + ε) * ‖v‖ ^ 2 := by
  let B₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  change ∃ e r, _
  obtain ⟨e, he0, hep, he, hei, _, hB0, hΓ0⟩ :=
    g.jjD p
  have hD : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hB := g.aii
    (he.contMDiffAt (e.open_source.mem_nhds he0))
  have hΓ := (abq.aOg hB
    (g.aVi (hD.mfderiv_injective he0))).continuousAt
  have eJl : ∀ᶠ y in 𝓝 0,
      ‖g.c7 e y - B₀‖ < ε := by
    have h := hB.continuousAt.eventually (Metric.ball_mem_nhds _ hε)
    simpa only [Metric.mem_ball, dist_eq_norm, hB0, B₀] using h
  have sYw : ∀ᶠ y in 𝓝 0,
      ‖abq.aaZ (g.c7 e) y‖ < ε := by
    have h := hΓ.eventually (Metric.ball_mem_nhds _ hε)
    simpa only [Metric.mem_ball, dist_eq_norm, hΓ0, sub_zero] using h
  have hev : ∀ᶠ y in 𝓝 0, y ∈ e.source ∧
      ‖g.c7 e y - B₀‖ < ε ∧
      ‖abq.aaZ (g.c7 e) y‖ < ε := by
    filter_upwards [e.open_source.mem_nhds he0, eJl, sYw] with y hy hBy hΓy
    exact ⟨hy, hBy, hΓy⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨e, r, hr, fun y hy => (hball hy).1, hep, he, hei, ?_⟩
  intro y hy
  refine ⟨(hball hy).2.1, (hball hy).2.2, ?_⟩
  intro v
  have hnorm := (g.c7 e y - B₀).le_opNorm₂ v v
  change |g.c7 e y v v - inner ℝ v v| ≤
    ‖g.c7 e y - B₀‖ * ‖v‖ * ‖v‖ at hnorm
  rw [real_inner_self_eq_norm_sq] at hnorm
  have zL : |g.c7 e y v v - ‖v‖ ^ 2| ≤ ε * ‖v‖ ^ 2 :=
    hnorm.trans (by nlinarith [(hball hy).2.1, sq_nonneg ‖v‖])
  constructor <;> nlinarith [abs_le.mp zL]
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
set_option maxHeartbeats 1600000
open Set Metric
open scoped ContDiff Topology BigOperators Manifold
namespace PoincareMT.abq
open Poincare.Riemannian.aVo
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {g : RiemannianMetric n (Qa ℝ (Fin n))}
theorem sZo
    (b : OrthonormalBasis (Fin n) ℝ (Qa ℝ (Fin n)))
    {T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)}
    (hT : Qz ℝ ∞ T) (hTi : ∀ x, (T x).IsInvertible)
    (m : ℕ) {A : ℝ} {x : Qa ℝ (Fin n)}
    (hA : ‖iteratedFDeriv ℝ m (fun y => (T y).inverse) x‖ ≤ A)
    (a : Fin n) (u : Qa ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ m (fun y => ceS b T a y u) x‖ ≤ A * ‖u‖ := by
  let L : (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n)) →L[ℝ] ℝ :=
    (innerSL ℝ (b a)).comp (ContinuousLinearMap.apply ℝ (Qa ℝ (Fin n)) u)
  have hL : ‖L‖ ≤ ‖u‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro F
    have h := norm_inner_le_norm (𝕜 := ℝ) (b a) (F u)
    rw [b.norm_eq_one, one_mul] at h
    exact h.trans ((F.le_opNorm u).trans_eq (mul_comm _ _))
  have hInv : Qz ℝ ∞ (fun y => (T y).inverse) := by
    rw [contDiff_iff_contDiffAt]
    exact fun y => (hTi y).contDiffAt_map_inverse.comp y hT.contDiffAt
  have h := L.norm_iteratedFDeriv_comp_left (x := x) hInv.contDiffAt
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)
  have hh := (h.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_left hA (norm_nonneg u))
  simpa only [L, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, innerSL_apply_apply, ceS,
    OrthonormalBasis.repr_apply_apply, mul_comm] using hh
def eoo (n m : ℕ) (r : ℝ) (C : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Finset.range (m + 1), Real.exp ((2 : ℝ) ^ q *
    max 1 (∑ j ∈ Finset.range (q + 1), gol n j r C))
theorem jjQ (n m : ℕ) (r : ℝ) (C : ℕ → ℝ) :
    0 ≤ eoo n m r C := by unfold eoo; positivity
theorem hhM
    (D : aO g)
    (b : OrthonormalBasis (Fin n) ℝ (Qa ℝ (Fin n)))
    (h0 : ∀ v w : Qa ℝ (Fin n), g.inner 0 v w = inner ℝ v w)
    (ow : ∀ x : Qa ℝ (Fin n), ∀ t : ℝ,
      aaZ g.jd (t • x) x x = 0)
    {T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)}
    (hT : Qz ℝ ∞ T) (hTi : ∀ x, (T x).IsInvertible)
    (hTv : ∀ x v, T x v = field (aaZ g.jd) v x)
    (m : ℕ) (C : ℕ → ℝ) {r : ℝ}
    (hC : ∀ q ≤ m, ∀ J : Fin 4 → Fin n, ∀ x ∈ ball (0 : Qa ℝ (Fin n)) r,
      ‖iteratedFDeriv ℝ q (bu7 D 0 (fun i => b (J i))) x‖ ≤ C q)
    (q : ℕ) (hq : q ≤ m) (a : Fin n) (u : Qa ℝ (Fin n))
    {x : Qa ℝ (Fin n)} (hx : x ∈ ball 0 r) :
    ‖iteratedFDeriv ℝ q (fun y => ceS b T a y u) x‖ ≤
      eoo n m r C * ‖u‖ := by
  let Γ := aaZ g.jd
  have hΓ : Qz ℝ ∞ Γ := by
    rw [contDiff_iff_contDiffAt]
    exact fun y => aOg (g.afL y)
      (g.akx y)
  have hsymm (x v w : Qa ℝ (Fin n)) : Γ x v w = Γ x w v :=
    cqW ((g.afL x).differentiableAt (by simp))
      (Filter.Eventually.of_forall fun y v w => g.symm y v w) v w
  let K := ∑ j ∈ Finset.range (q + 1), gol n j r C
  have hK : 0 ≤ K := Finset.sum_nonneg (fun j _ => nY2 ..)
  have hb (j : ℕ) (hj : j ≤ q) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
      (y : Qa ℝ (Fin n)) (hy : y ∈ ball 0 r) :
      ‖iteratedFDeriv ℝ j (fun z => fa8 Γ T (t, z)) y‖ ≤ K :=
    (sY6 D b h0 ow hT hTi hTv j C
      (fun k hk => hC k (hk.trans (hj.trans hq))) ht hy).trans
      (Finset.single_le_sum (fun k _ => nY2 n k r C)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  have h := sYL hΓ hsymm ow hT hTi hTv
    isOpen_ball q hK hb hx
  apply sZo b hT hTi q
    (h.trans ?_) a u
  exact Finset.single_le_sum (fun j _ => Real.exp_nonneg ((2 : ℝ) ^ j *
    max 1 (∑ k ∈ Finset.range (j + 1), gol n k r C)))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))
def gop (n m : ℕ) (r A : ℝ) (C : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Finset.range (m + 1), hhK n q r (fun _ => A) C
theorem jjR (n m : ℕ) (r A : ℝ) (C : ℕ → ℝ) :
    0 ≤ gop n m r A C :=
  Finset.sum_nonneg (fun q _ => nY1 ..)
theorem jjS
    (D : aO g)
    (b : OrthonormalBasis (Fin n) ℝ (Qa ℝ (Fin n)))
    (h0 : ∀ v w : Qa ℝ (Fin n), g.inner 0 v w = inner ℝ v w)
    (ow : ∀ x : Qa ℝ (Fin n), ∀ t : ℝ,
      aaZ g.jd (t • x) x x = 0)
    {T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n)}
    (hT : Qz ℝ ∞ T) (hTi : ∀ x, (T x).IsInvertible)
    (hTv : ∀ x v, T x v = field (aaZ g.jd) v x)
    (m : ℕ) (C : ℕ → ℝ) {r : ℝ}
    (hC : ∀ q ≤ m, ∀ J : Fin 4 → Fin n, ∀ x ∈ ball (0 : Qa ℝ (Fin n)) r,
      ‖iteratedFDeriv ℝ q (bu7 D 0 (fun i => b (J i))) x‖ ≤ C q)
    (q : ℕ) (hq : q ≤ m) (j a : Fin n) (u : Qa ℝ (Fin n))
    {x : Qa ℝ (Fin n)} (hx : x ∈ ball 0 r) :
    ‖iteratedFDeriv ℝ q (fun y => dNn b
      (aaZ g.jd) T j a y u) x‖ ≤
      gop n m r (eoo n m r C) C * ‖u‖ := by
  have h := sY4 D b h0 ow hT hTi hTv q
    (fun _ => eoo n m r C) C
    (fun k hk a u y hy => hhM D b h0 ow hT hTi hTv m C hC
      k (hk.trans hq) a u hy) (fun k hk => hC k (hk.trans hq)) j a u hx
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
  exact Finset.single_le_sum
    (fun k _ => nY1 n k r (fun _ => eoo n m r C) C)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))
theorem sZp
    (n : ℕ) (r : ℝ) (C : ℕ → ℝ) (hC : ∀ l, 0 ≤ C l) (m : ℕ) :
    ∃ A B : ℝ, ∃ K : ℕ → ℝ, 0 ≤ A ∧ 0 ≤ B ∧ (∀ l, 0 ≤ K l) ∧
      ∀ (g : RiemannianMetric n (Qa ℝ (Fin n))) (D : aO g)
        (b : OrthonormalBasis (Fin n) ℝ (Qa ℝ (Fin n))),
      (∀ v w : Qa ℝ (Fin n), g.inner 0 v w = inner ℝ v w) →
      (∀ x : Qa ℝ (Fin n), ∀ t : ℝ,
        aaZ g.jd (t • x) x x = 0) →
      ∀ T : Qa ℝ (Fin n) → Qa ℝ (Fin n) →L[ℝ]
        Qa ℝ (Fin n),
      Qz ℝ ∞ T → (∀ x, (T x).IsInvertible) →
      (∀ x v, T x v = field (aaZ g.jd) v x) →
      (∀ l, ∀ x ∈ ball (0 : Qa ℝ (Fin n)) r, D.aah l x ≤ C l) →
      (∀ q ≤ m, ∀ l, ∀ J : Fin (4 + l) → Fin n, ∀ x ∈ ball (0 : Qa ℝ (Fin n)) r,
        ‖iteratedFDeriv ℝ q (bu7 D l (fun i => b (J i))) x‖ ≤ K l) ∧
      (∀ q ≤ m, ∀ a u, ∀ x ∈ ball (0 : Qa ℝ (Fin n)) r,
        ‖iteratedFDeriv ℝ q (fun y => ceS b T a y u) x‖ ≤ A * ‖u‖) ∧
      (∀ q ≤ m, ∀ j a u, ∀ x ∈ ball (0 : Qa ℝ (Fin n)) r,
        ‖iteratedFDeriv ℝ q (fun y => dNn b
          (aaZ g.jd) T j a y u) x‖ ≤ B * ‖u‖) := by
  induction m with
  | zero =>
    let A := eoo n 0 r (fun _ => C 0)
    let B := gop n 0 r A (fun _ => C 0)
    refine ⟨A, B, C, jjQ .., jjR .., hC, ?_⟩
    intro g D b h0 ow T hT hTi hTv kq
    have hK (q : ℕ) (hq : q ≤ 0) (l : ℕ) (J : Fin (4 + l) → Fin n)
        (x : Qa ℝ (Fin n)) (hx : x ∈ ball 0 r) :
        ‖iteratedFDeriv ℝ q (bu7 D l (fun i => b (J i))) x‖ ≤ C l := by
      have hq0 : q = 0 := Nat.eq_zero_of_le_zero hq
      subst q
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have hh := nYN
        D l (fun i => b (J i)) x (kq l x hx)
      simpa only [jjN h0, b.norm_eq_one,
        Finset.prod_const_one, mul_one] using hh
    exact ⟨hK,
      fun q hq a u x hx => hhM D b h0 ow hT hTi hTv 0
        (fun _ => C 0) (fun k hk => hK k hk 0) q hq a u hx,
      fun q hq j a u x hx => jjS D b h0 ow hT hTi hTv 0
        (fun _ => C 0) (fun k hk => hK k hk 0) q hq j a u hx⟩
  | succ m ih =>
    obtain ⟨A, B, K, hA, hB, hK, aeH⟩ := ih
    let K' : ℕ → ℝ := fun l => max (K l)
      (goq n l m (fun _ => A) (fun _ => B)
        (fun _ => K l) (fun _ => K (l + 1)))
    let A' := eoo n (m + 1) r (fun _ => K' 0)
    let B' := gop n (m + 1) r A' (fun _ => K' 0)
    refine ⟨A', B', K', jjQ .., jjR ..,
      (fun l => (hK l).trans (le_max_left ..)), ?_⟩
    intro g D b h0 ow T hT hTi hTv kq
    obtain ⟨fFf, kOC, kOD⟩ := aeH g D b h0 ow T hT hTi hTv kq
    have hnext (q : ℕ) (hq : q ≤ m + 1) (l : ℕ) (J : Fin (4 + l) → Fin n)
        (x : Qa ℝ (Fin n)) (hx : x ∈ ball 0 r) :
        ‖iteratedFDeriv ℝ q (bu7 D l (fun i => b (J i))) x‖ ≤ K' l := by
      by_cases hqm : q ≤ m
      · exact (fFf q hqm l J x hx).trans (le_max_left ..)
      · have hqeq : q = m + 1 := by omega
        subst q
        exact (nY7 D b hT hTi hTv l m
          (fun _ => A) (fun _ => B) (fun _ => K l) (fun _ => K (l + 1)) x
          (fun k hk a u => kOC k hk a u x hx)
          (fun k hk j a u => kOD k hk j a u x hx)
          (fun k hk J => fFf k hk l J x hx)
          (fun k hk J => fFf k hk (l + 1) J x hx) J).trans (le_max_right ..)
    exact ⟨hnext,
      fun q hq a u x hx => hhM D b h0 ow hT hTi hTv (m + 1)
        (fun _ => K' 0) (fun k hk => hnext k hk 0) q hq a u hx,
      fun q hq j a u x hx => jjS D b h0 ow hT hTi hTv (m + 1)
        (fun _ => K' 0) (fun k hk => hnext k hk 0) q hq j a u hx⟩
end PoincareMT.abq
end
end
section
noncomputable section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.RiemannianMetric
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
open atf
variable {n : ℕ}
theorem nZV (hn : 2 ≤ n)
    {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K) :
    ∃ r C H : ℝ, 0 < r ∧ 1 ≤ C ∧ 0 < H ∧
      ∀ (g : RiemannianMetric n (Qa ℝ (Fin n))) (D : aO g),
        (∀ x ∈ Metric.ball 0 R, ∀ v,
          (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ g.jd x v v ∧
            g.jd x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2) →
        (∀ x w, g.jd x x w = inner ℝ x w) →
        (∀ x ∈ Metric.ball 0 R, D.iQ x ≤ K) →
        ∃ F : ceD g 0 r C H,
          MapsTo F.e (Metric.ball 0 (2 * r)) (Metric.ball 0 R) := by
  let : NeZero n := ⟨by omega⟩
  obtain ⟨δ, hδ, d4b⟩ := s0Y hn
  obtain ⟨s, ρ, hs, fFn, hsR, hρ, hρs, aaj⟩ :=
    s0Z hn hR hK hδ
  let S := ρ / 8
  have hS : 0 < S := by dsimp [S]; positivity
  have hS1 : S ≤ 1 := by dsimp [S]; linarith
  obtain ⟨H, hH, d4b⟩ := d4b S (1 / 9) 9 K hS hS1
    (by norm_num) (by norm_num) (by norm_num) hK
  let r := S / 256
  have hr : 0 < r := by dsimp [r]; positivity
  have hrS : 2 * r = S / 128 := by dsimp [r]; ring
  have hρR : ρ < R := by linarith
  refine ⟨r, 9, H, hr, by norm_num, hH, fun g D hell afr kq => ?_⟩
  obtain ⟨w, hw, hmap⟩ := aaj g D hell afr kq
  have hrep (i : Fin n) := s0e D
    (by positivity : 0 < 2 * s) (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    (w i) (hw i)
  choose U hUs hU aeZn using hrep
  obtain ⟨F, hFeq, hsource, htarget, hF, hFi, hF0, fFo, lZ, kO4, iJ⟩ :=
    hmap U hUs hU
  have hi6 : F.source ⊆ Metric.ball (0 : Qa ℝ (Fin n)) R := by
    rw [hsource]
    exact Metric.ball_subset_ball hρR.le
  have hbound : ∀ x ∈ F.source, ∀ v : Qa ℝ (Fin n),
      (1 / 4 : ℝ) * ‖v‖ ^ 2 ≤ g.inner x v v ∧
        g.inner x v v ≤ (9 / 4 : ℝ) * ‖v‖ ^ 2 :=
    fun x hx v => hell x (hi6 hx) v
  have hpull : ∀ x ∈ Metric.ball 0 (ρ / 4), ∀ v : Qa ℝ (Fin n),
      (1 / 9 : ℝ) * ‖v‖ ^ 2 ≤ g.c7 F.symm x v v ∧
        g.c7 F.symm x v v ≤ 9 * ‖v‖ ^ 2 := by
    intro x hx v
    have h := g.s02 F hF lZ
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 9 / 4)
      hbound (htarget hx) v
    norm_num at h ⊢
    exact h
  have hB : ContDiffOn ℝ ∞ (g.c7 F.symm) (Metric.ball 0 (ρ / 4)) := by
    intro x hx
    exact (g.aii
      (hFi.contDiffAt (F.open_target.mem_nhds (htarget hx))).contMDiffAt).contDiffWithinAt
  obtain ⟨h, d7, kO5⟩ := s0s hS
    (by dsimp [S]; linarith : S < ρ / 4)
    (by norm_num : (0 : ℝ) < 1 / 9) (by norm_num : (1 / 9 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) ≤ 9) (g.c7 F.symm) hB
    (fun x _ v z => g.symm _ _ _) hpull
  let D' := h.a6k
  have dNr : Metric.ball (0 : Qa ℝ (Fin n)) S ⊆ F.target :=
    (Metric.ball_subset_ball (by dsimp [S]; linarith : S ≤ ρ / 4)).trans htarget
  have hsmooth : Qf (𝓡 n) (𝓡 n) ∞ F.symm (Metric.ball 0 S) :=
    contMDiffOn_iff_contDiffOn.mpr (hFi.mono dNr)
  have hinv (x) (hx : x ∈ Metric.ball (0 : Qa ℝ (Fin n)) S) :
      (mfderiv (𝓡 n) (𝓡 n) F.symm x).IsInvertible := by
    apply g.jjY
    intro v hv
    rw [← d7 x hx]
    exact h.pos x v hv
  have ai3 (x) (hx : x ∈ Metric.ball (0 : Qa ℝ (Fin n)) S) (i : Fin n) :
      D'.laplacian (fun y : Qa ℝ (Fin n) => y i) x = 0 :=
    D.s03 D' F hF hFi Metric.isOpen_ball
      dNr d7 kO4 hx i
  have bl8 (x) (hx : x ∈ Metric.ball (0 : Qa ℝ (Fin n)) S) :
      D'.iQ x ≤ K := by
    have heq : D'.iQ x = D.iQ (F.symm x) := by
      apply D'.em8 D
        (hsmooth.contMDiffAt (Metric.isOpen_ball.mem_nhds hx))
      · filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        exact hinv y hy
      · filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        intro v z
        exact congrArg (fun B => B v z) (d7 y hy)
    rw [heq]
    exact kq _ (hi6 (F.map_target (dNr hx)))
  let B₀ : Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  have bpW (x) (hx : x ∈ Metric.ball (0 : Qa ℝ (Fin n)) S) :
      ‖h.jd x - B₀‖ < δ := by
    rw [d7 x hx]
    exact iJ x (dNr hx)
  obtain ⟨hderiv, aru⟩ := d4b h D' (fun x _ v => kO5 x v) bl8 ai3 bpW
  have bu8 : Metric.ball (0 : Qa ℝ (Fin n)) (2 * r) ⊆ Metric.ball 0 S :=
    Metric.ball_subset_ball (by rw [hrS]; linarith)
  have he : Qf (𝓡 n) (𝓡 n) ∞ F.symm (Metric.ball 0 (2 * r)) :=
    hsmooth.mono bu8
  have j4 (x) (hx : x ∈ Metric.ball (0 : Qa ℝ (Fin n)) (2 * r))
      (v : Qa ℝ (Fin n)) : g.c7 F.symm x v v ≤ 9 * ‖v‖ ^ 2 := by
    rw [← d7 x (bu8 hx)]
    exact (kO5 x v).2
  refine ⟨{
    e := F.symm
    h := h
    D' := D'
    he := he
    he0 := fFo
    hlocal := fun x hx => hinv x (bu8 hx)
    bEK := fun x hx => d7 x (bu8 hx)
    aBS := fun x _ v => by simpa only [one_div] using kO5 x v
    hderiv := fun x hx => hderiv x (by simpa only [hrS] using hx)
    aru := fun x y hx hy => aru x (by simpa only [hrS] using hx)
      y (by simpa only [hrS] using hy)
    c7H := fun x hx i => ai3 x (bu8 hx) i
    hdist := fun x hx => g.nZU (by positivity : 0 < 2 * r)
      he fFo (by norm_num : (0 : ℝ) ≤ 9) j4 hx
  }, ?_⟩
  intro x hx
  exact hi6 (F.map_target (dNr (bu8 hx)))
end PoincareMT.RiemannianMetric
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
theorem PoincareMT.RiemannianMetric.swO
    {n : ℕ} {M : Type*} [TopologicalSpace M] [T3Space M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : PoincareMT.RiemannianMetric n M) (D : PoincareMT.aO g)
    (hc : PoincareMT.mC g) (p : M)
    {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
    {r₀ r₁ R₀ R₁ T ε η δ H a b : ℝ}
    (hT : 0 < T) (hr : r₀ < r₁) (hrR : r₁ < R₀) (hR : R₀ < R₁)
    (ha : 0 < a) (hab : a < b)
    (hinner : r₁ + ε < a) (o9 : b < R₀ - ε)
    (cQ : (δ + 2 * ε) / T + H * T / 2 < 1)
    (hub : ∀ x : M, r₀ - T < (g.edist p x).toReal →
      (g.edist p x).toReal < R₁ + T →
        |u x - (g.edist p x).toReal| ≤ ε ∧
        g.cV x (D.gradient u x) ≤ 1 + η ∧
        ∀ v : TangentSpace (𝓡 n) x, D.k8 u x v v ≤ H * g.inner x v v)
    (ow : ∀ x : M, r₁ < (g.edist p x).toReal →
      (g.edist p x).toReal < R₀ →
        ∃ q : M, T ≤ (g.edist x q).toReal ∧
          (g.edist p x).toReal + (g.edist x q).toReal -
            (g.edist p q).toReal ≤ δ) :
    let L := 1 - (δ + 2 * ε) / T - H * T / 2
    ∃ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f ∧
      IsProperMap ((Set.Ioo a b).restrictPreimage f) ∧
      (∀ x : M, f x ∈ Set.Ioo a b → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x ≠ 0) ∧
      (∀ x : M, f x ∈ Set.Ioo a b →
        r₁ < (g.edist p x).toReal ∧ (g.edist p x).toReal < R₀) ∧
      ∀ x : M, r₁ < (g.edist p x).toReal → (g.edist p x).toReal < R₀ →
        f =ᶠ[𝓝 x] u ∧
        |f x - (g.edist p x).toReal| ≤ ε ∧
        L ≤ g.cV x (D.gradient f x) ∧
        g.cV x (D.gradient f x) ≤ 1 + η ∧
        ∀ v : TangentSpace (𝓡 n) x, D.k8 f x v v ≤ H * g.inner x v v := by
  dsimp only
  let L := 1 - (δ + 2 * ε) / T - H * T / 2
  have hL : 0 < L := by dsimp [L]; linarith
  have hcompact (s : ℝ) : IsCompact {x : M | (g.edist p x).toReal ≤ s} := by
    apply (g.aEl hc p s).of_isClosed_subset
    · exact isClosed_le (g.aSv p) continuous_const
    · intro x hx
      exact (ENNReal.ofReal_toReal (g.edist_ne_top p x)).symm.le.trans
        (ENNReal.ofReal_le_ofReal hx)
  obtain ⟨f, S, hf, _, _, heq, sW, kZ⟩ :=
    PoincareMT.nL1
      (fun x => (g.edist p x).toReal) (g.aSv p) hu
      hr hrR hR ha hab hinner o9 (hcompact r₀) (hcompact R₀)
      (fun x hx hy => (hub x (by linarith) (by linarith)).1)
  have hbound (x : M) (hx : r₁ < (g.edist p x).toReal)
      (hy : (g.edist p x).toReal < R₀) :
      f =ᶠ[𝓝 x] u ∧
        |f x - (g.edist p x).toReal| ≤ ε ∧
        L ≤ g.cV x (D.gradient f x) ∧
        g.cV x (D.gradient f x) ≤ 1 + η ∧
        ∀ v : TangentSpace (𝓡 n) x, D.k8 f x v v ≤ H * g.inner x v v := by
    have hux := hub x (by linarith) (by linarith)
    have hlocal := heq x hx hy
    have oR : D.gradient f x = D.gradient u x := by
      simp only [PoincareMT.aO.gradient, Poincare.aMc hlocal]
    obtain ⟨q, hTq, hq⟩ := ow x hx hy
    have hball (y : M) (hyT : (g.edist x y).toReal ≤ T) :
        r₀ - T < (g.edist p y).toReal ∧ (g.edist p y).toReal < R₁ + T := by
      have hdist := abs_le.mp (g.cYB p x y)
      exact ⟨by linarith [hdist.2], by linarith [hdist.1]⟩
    have hnorm := g.tqc D hc p x q hT hTq hu
      (fun y hyT => (hub y (hball y hyT).1 (hball y hyT).2).1)
      (fun y hyT => (hub y (hball y hyT).1 (hball y hyT).2).2.2)
    have tqr : ((g.edist p x).toReal + (g.edist x q).toReal -
        (g.edist p q).toReal + 2 * ε) / T ≤ (δ + 2 * ε) / T :=
      div_le_div_of_nonneg_right (by linarith) hT.le
    have jG : L ≤ g.cV x (D.gradient u x) := by
      dsimp [L]
      linarith
    refine ⟨hlocal, ?_, oR ▸ jG, oR ▸ hux.2.1, ?_⟩
    · rw [hlocal.self_of_nhds]
      exact hux.1
    · intro v
      rw [D.dMH hlocal]
      exact hux.2.2 v
  refine ⟨f, hf, kZ, ?_, ?_, hbound⟩
  · intro x hx
    have hxb := sW x hx
    apply (g.b8S f x).mp
    exact hL.trans_le (hbound x hxb.1 hxb.2.1).2.2.1
  · intro x hx
    exact ⟨(sW x hx).1, (sW x hx).2.1⟩
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology BoundedContinuousFunction NNReal
namespace PoincareMT.aO.Dirichlet.Boundary
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qh M] [Qi M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
theorem hC9 (D : aO g)
    (S : Poincare.Manifold.auB n Ω) (φ : aep D Ω) :
    ∃ F : ℝ → (M →ᵇ ℝ), Qk F ∧
      (∀ x, F 0 x = φ x) ∧
      ∀ t, 0 < t → F t =
        bCi D S 0 t (toDomainL2 D Ω (φ : aeI D Ω)) := by
  let hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let J := toDomainL2 D Ω
  let w := J (((aep.fbU)^[n+2]) φ : aeI D Ω)
  obtain ⟨T, hT⟩ := tnY D S
  let F : ℝ → (M →ᵇ ℝ) := fun t => T (bEY D Ω hn
    S.isOpen S.isCompact_closure t.toNNReal w)
  have hw : ((buZ D Ω)^(n+2)) w = J (φ : aeI D Ω) :=
    tm5 S.isOpen (n+2) φ
  have avB : F 0 = T w := by simp [F]
  refine ⟨F, T.continuous.comp ((n8R D Ω hn
    S.isOpen S.isCompact_closure w).comp continuous_real_toNNReal), ?_, ?_⟩
  · have hae : (T w : M → ℝ) =ᵐ[g.e6.restrict Ω] (φ : M → ℝ) := by
      have h := (hT w).1
      rw [hw] at h
      exact h.trans ((toDomainL2_ae (φ : aeI D Ω)).trans
        (ae_restrict_of_ae (by rw [toL2_coe]; exact φ.memLp.coeFn_toLp)))
    let : g.e6.IsOpenPosMeasure := b9a
    have heq := Measure.eqOn_open_of_ae_eq hae S.isOpen
      (T w).continuous.continuousOn φ.smooth.continuous.continuousOn
    intro x
    rw [avB]
    by_cases hx : x ∈ Ω
    · exact heq hx
    · rw [(hT w).2 x hx, image_eq_zero_of_notMem_tsupport
        (fun hs => hx (φ.support_subset hs))]
  · intro t ht
    rw [crP D S 0 ht]
    apply kTx D S 0 t ht
    · rw [d4K D Ω hn
        S.isOpen S.isCompact_closure ht, ← hw,
        tm7 D hn S.isOpen S.isCompact_closure]
      exact (hT _).1
    · exact (hT _).2
theorem tmO (D : aO g)
    (S : Poincare.Manifold.auB n Ω) (φ : aep D Ω) :
    TendstoUniformly
      (fun t : ℝ => (bCi D S 0 t
        (toDomainL2 D Ω (φ : aeI D Ω)) : M → ℝ))
      (φ : M → ℝ) (𝓝[Ioi 0] (0 : ℝ)) := by
  obtain ⟨F, hF, hzero, hpos⟩ := hC9 D S φ
  have h : TendstoUniformly (fun t => (F t : M → ℝ)) (F 0 : M → ℝ)
      (𝓝[Ioi 0] (0 : ℝ)) := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
    ((hF.tendsto 0).mono_left nhdsWithin_le_nhds)
  have heq : (fun t => (F t : M → ℝ)) =ᶠ[𝓝[Ioi 0] (0 : ℝ)]
      (fun t => (bCi D S 0 t
        (toDomainL2 D Ω (φ : aeI D Ω)) : M → ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact congrArg (fun v : M →ᵇ ℝ => (v : M → ℝ)) (hpos t ht)
  have hzero' : (F 0 : M → ℝ) = φ := funext hzero
  rw [hzero'] at h
  exact (tendstoUniformly_congr heq).mp h
end PoincareMT.aO.Dirichlet.Boundary
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory
open scoped Manifold ContDiff
namespace PoincareMT.aO.Dirichlet
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qh M] [Qi M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
theorem kTe (D : aO g)
    (S : Poincare.Manifold.auB n Ω) (t : ℝ) (ht : 0 < t) (x : M) :
    Qk (aEs D S t ht x) := by
  simpa only [Function.comp_def, id_eq] using
    (d4N D S t ht).comp
      (continuous_const.prodMk (continuous_id : Qk (id : M → M)))
theorem jmY (D : aO g)
    (S : Poincare.Manifold.auB n Ω) (t : ℝ) (ht : 0 < t) (x : M) :
    Integrable (aEs D S t ht x) (g.e6.restrict Ω) :=
  ((kTe D S t ht x).continuousOn.integrableOn_compact
    S.isCompact_closure).mono_set subset_closure
theorem jm3 (D : aO g)
    (S : Poincare.Manifold.auB n Ω) (t : ℝ) (ht : 0 < t) (x : M)
    {φ : M → ℝ} (hφ : Qq φ (closure Ω)) :
    Integrable (fun y => aEs D S t ht x y * φ y)
      (g.e6.restrict Ω) :=
  (((kTe D S t ht x).continuousOn.mul hφ).integrableOn_compact
    S.isCompact_closure).mono_set subset_closure
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology InnerProductSpace BoundedContinuousFunction
namespace PoincareMT.aO.Dirichlet
open Boundary Poincare.Analysis.Dirichlet.Kernel
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qh M] [Qi M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
  (D : aO g) (S : Poincare.Manifold.auB n Ω)
set_option maxHeartbeats 800000 in
theorem jmO (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (x y : M) :
    aEs D S (s + t) (add_pos hs ht) x y =
      inner ℝ (aOk (av1 D S 0 s hs) x)
        (aOk (av1 D S 0 t ht) y) := by
  let : g.e6.IsOpenPosMeasure := b9a
  have hfac : aOk (av1 D S 0 (s + t) (add_pos hs ht)) x =
      bEY D Ω (Nat.pos_of_ne_zero (NeZero.ne n)) S.isOpen S.isCompact_closure
        t.toNNReal (aOk (av1 D S 0 s hs) x) := by
    apply ext_inner_right ℝ
    intro f
    rw [cGS, fGF D S 0 s t hs ht]
    rw [(hA8 D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
      S.isOpen S.isCompact_closure t.toNNReal).isSymmetric.apply_clm]
    exact (cGS (av1 D S 0 s hs) x _).symm
  have jm2 := eo1 D S 0 t ht
    (aOk (av1 D S 0 s hs) x)
  rw [d4K D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
    S.isOpen S.isCompact_closure ht, ← hfac] at jm2
  have hae := (jm1 D S (s + t) (add_pos hs ht) x).trans jm2.symm
  have hcont : Qk (aEs D S (s + t) (add_pos hs ht) x) :=
    (d4N D S (s + t) (add_pos hs ht)).comp
      (continuous_const.prodMk continuous_id)
  have heq : aEs D S (s + t) (add_pos hs ht) x y =
      av1 D S 0 t ht
        (aOk (av1 D S 0 s hs) x) y := by
    by_cases hy : y ∈ Ω
    · exact Measure.eqOn_open_of_ae_eq hae S.isOpen hcont.continuousOn
        (BoundedContinuousFunction.continuous _).continuousOn hy
    · rw [jmS D S _ _ x y (Or.inr hy),
        eKj D S 0 t ht _ y hy]
  exact heq.trans ((cGS (av1 D S 0 t ht) y
    (aOk (av1 D S 0 s hs) x)).symm.trans (real_inner_comm _ _))
theorem n8K
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x y : M) :
    aEs D S (s + t) (add_pos hs ht) x y =
      av1 D S 0 s hs
        (aOk (av1 D S 0 t ht) y) x :=
  (jmO D S s t hs ht x y).trans (cGS _ _ _)
theorem kTa (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x y : M) :
    Integrable (fun z => aEs D S s hs x z * aEs D S t ht z y)
      (g.e6.restrict Ω) ∧
    aEs D S (s + t) (add_pos hs ht) x y =
      ∫ z, aEs D S s hs x z * aEs D S t ht z y
        ∂(g.e6.restrict Ω) := by
  let u := aOk (av1 D S 0 s hs) x
  let v := aOk (av1 D S 0 t ht) y
  have hae : (fun z => aEs D S s hs x z *
      aEs D S t ht z y) =ᵐ[g.e6.restrict Ω]
        fun z => inner ℝ (u z) (v z) := by
    filter_upwards [jm1 D S s hs x,
      jm1 D S t ht y] with z hz hz'
    rw [jm0 D S t ht z y, hz, hz']
    simp [u, v, mul_comm]
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) u v).congr hae.symm, ?_⟩
  rw [jmO D S s t hs ht x y, L2.inner_def]
  exact (integral_congr_ae hae).symm
end PoincareMT.aO.Dirichlet
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO.Dirichlet
variable {n : ℕ} {M : Type*} [Qb M]
  [Qh M] [Qi M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {D : aO g} {Ω : Set M}
theorem n8L
    (hΩ : IsOpen Ω) {F : M → ℝ} (hF : Qk F)
    (hpos : ∀ φ : aep D Ω,
      (∀ x, 0 ≤ φ x) → 0 ≤ ∫ x in Ω, F x * φ x ∂g.e6) :
    ∀ x ∈ Ω, 0 ≤ F x := by
  intro x hx
  by_contra hneg
  have hFx : F x < 0 := lt_of_not_ge hneg
  have hU : Ω ∩ F ⁻¹' Iio 0 ∈ 𝓝 x :=
    inter_mem (hΩ.mem_nhds hx) (hF.continuousAt.preimage_mem_nhds (Iio_mem_nhds hFx))
  obtain ⟨b, -, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.mp hU
  let φ : aep D Ω :=
    ⟨b, b.contMDiff, b.hasCompactSupport, hb.trans inter_subset_left⟩
  let : g.e6.IsOpenPosMeasure := b9a
  have hnonneg : 0 ≤ fun y => -(F y * b y) := by
    intro y
    by_cases hy : y ∈ tsupport (b : M → ℝ)
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hb hy).2.le b.nonneg)
    · simp [image_eq_zero_of_notMem_tsupport hy]
  have hp : 0 < (∫ y, -(F y * b y) ∂g.e6) :=
    (hF.mul b.contMDiff.continuous).neg.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (x := x) b.hasCompactSupport.mul_left.neg hnonneg (by
        simpa only [Pi.neg_apply, Pi.mul_apply, b.eq_one, mul_one, neg_ne_zero]
          using ne_of_lt hFx)
  have heq : (∫ y in Ω, F y * φ y ∂g.e6) =
      ∫ y, F y * b y ∂g.e6 := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hyb : y ∉ tsupport (b : M → ℝ) := fun hz => hy (hb hz).1
    simp only [φ, image_eq_zero_of_notMem_tsupport hyb, mul_zero]
  rw [integral_neg] at hp
  have hp' := hpos φ (fun _ => b.nonneg)
  rw [heq] at hp'
  linarith
theorem fbS [NeZero n] (D : aO g)
    (S : Poincare.Manifold.auB n Ω) (t : ℝ) (ht : 0 < t)
    (x : M) (φ : aep D Ω) :
    (∫ y in Ω, aEs D S t ht x y * φ y ∂g.e6) =
      Boundary.av1 D S 0 t ht
        (toDomainL2 D Ω (φ : aeI D Ω)) x := by
  rw [← n8t D S t ht x]
  apply integral_congr_ae
  have hφ : (toDomainL2 D Ω (φ : aeI D Ω) : M → ℝ) =ᵐ[
      g.e6.restrict Ω] (φ : M → ℝ) :=
    (toDomainL2_ae (φ : aeI D Ω)).trans
      (ae_restrict_of_ae (by rw [toL2_coe]; exact φ.memLp.coeFn_toLp))
  filter_upwards [hφ] with y hy
  rw [hy]
end PoincareMT.aO.Dirichlet
end
end
section
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology InnerProductSpace BoundedContinuousFunction
namespace PoincareMT.aO.Dirichlet
open Poincare.Analysis.Dirichlet.Kernel
section Rows
variable {E X : Type*} [Qj E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [Qb X]
private def kTd (x : X) : (E →L[ℝ] (X →ᵇ ℝ)) →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.compL ℝ E (X →ᵇ ℝ) ℝ (BoundedContinuousFunction.evalCLM ℝ x))
private theorem tml (x : X) (T : E →L[ℝ] (X →ᵇ ℝ)) :
    kTd x T = aOk T x := rfl
private theorem tmm (x : X) (T U : E →L[ℝ] (X →ᵇ ℝ)) :
    dist (aOk T x) (aOk U x) ≤ dist T U := by
  change dist (kTd x T) (kTd x U) ≤ dist T U
  rw [dist_eq_norm, ← map_sub, tml]
  convert! tmn (T - U) x using 1
  exact dist_eq_norm T U
private theorem tmo :
    Qk (fun p : {T : E →L[ℝ] (X →ᵇ ℝ) // Qw T} × X =>
      aOk p.1.1 p.2) := by
  have ha (T : {T : E →L[ℝ] (X →ᵇ ℝ) // Qw T}) :
      Qk (fun x : X => aOk T.1 x) :=
    kTb T.1 T.2
  have hb (x : X) : Jb 1
      (fun T : {T : E →L[ℝ] (X →ᵇ ℝ) // Qw T} => aOk T.1 x) := by
    convert! LipschitzWith.mk_one (fun T U :
      {T : E →L[ℝ] (X →ᵇ ℝ) // Qw T} =>
        tmm x T.1 U.1) using 1
  convert! continuous_prod_of_continuous_lipschitzWith
    (fun p : {T : E →L[ℝ] (X →ᵇ ℝ) // Qw T} × X =>
      aOk p.1.1 p.2) 1 ha hb using 1
private theorem tmq {A : Type*} [Qb A]
    (T : A → E →L[ℝ] (X →ᵇ ℝ)) (hT : Qk T)
    (hc : ∀ a, Qw (T a)) :
    Qk (fun p : (X × X) × A =>
      inner ℝ (aOk (T p.2) p.1.1) (aOk (T p.2) p.1.2)) := by
  have hTc : Qk (fun a => (⟨T a, hc a⟩ :
      {T : E →L[ℝ] (X →ᵇ ℝ) // Qw T})) := hT.subtype_mk _
  have hrow : Qk (fun p : A × X => aOk (T p.1) p.2) :=
    (tmo (E := E) (X := X)).comp
      ((hTc.comp continuous_fst).prodMk continuous_snd)
  have hx := hrow.comp (show Continuous (fun p : (X × X) × A => (p.2, p.1.1)) from
    continuous_snd.prodMk continuous_fst.fst)
  have hy := hrow.comp (show Continuous (fun p : (X × X) × A => (p.2, p.1.2)) from
    continuous_snd.prodMk continuous_fst.snd)
  exact hx.inner hy
end Rows
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qh M] [Qi M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
  (D : aO g) (S : Poincare.Manifold.auB n Ω)
def aC1 (t : ℝ) (x y : M) : ℝ :=
  inner ℝ (aOk (Boundary.bCi D S 0 (t / 2)) x)
    (aOk (Boundary.bCi D S 0 (t / 2)) y)
theorem cfb {t : ℝ} (ht : 0 < t) (x y : M) :
    aC1 D S t x y = aEs D S t ht x y := by
  simp only [aC1, aEs,
    Boundary.crP D S 0 (half_pos ht)]
theorem tmg :
    Qk (fun p : (M × M) × Ioi (0 : ℝ) =>
      aEs D S (p.2 : ℝ) p.2.property p.1.1 p.1.2) := by
  let T : Ioi (0 : ℝ) →
      Lp ℝ 2 (g.e6.restrict Ω) →L[ℝ] (M →ᵇ ℝ) :=
    fun t => Boundary.av1 D S 0 (t / 2) (half_pos t.2)
  have hT : Qk T := by
    have h := (Boundary.tmr D S 0).continuousOn.comp_continuous
      (continuous_subtype_val.div_const (2 : ℝ))
      (fun t : Ioi (0 : ℝ) => (show (0 : ℝ) < (t : ℝ) / 2 from half_pos t.2))
    apply h.congr
    intro t
    exact Boundary.crP D S 0 (half_pos t.2)
  exact tmq T hT (fun t =>
    Boundary.kTc D S 0 (t / 2) (half_pos t.2))
end PoincareMT.aO.Dirichlet
end
end
section
set_option backward.isDefEq.respectTransparency true
noncomputable section
open Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO.Dirichlet.Boundary
variable {n : ℕ} [NeZero n] {M : Type*} [Qb M]
  [Qh M] [Qi M] [T3Space M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {Ω : Set M}
  (D : aO g) (S : Poincare.Manifold.auB n Ω)
theorem n8d (k : ℕ) (t : ℝ) (ht : 0 < t)
    (f : Lp ℝ 2 (g.e6.restrict Ω)) :
    MemLp (av1 D S k t ht f : M → ℝ) 2
      (g.e6.restrict Ω) :=
  (memLp_congr_ae (eo1 D S k t ht f)).mpr (Lp.memLp _)
theorem tj1 (k : ℕ) (t : ℝ) (ht : 0 < t)
    (f : Lp ℝ 2 (g.e6.restrict Ω)) :
    (eLpNorm (av1 D S k t ht f : M → ℝ) 2
      (g.e6.restrict Ω)).toReal ≤
        ((k.factorial : ℝ) / t ^ k) * ‖f‖ := by
  rw [eLpNorm_congr_ae (eo1 D S k t ht f), ← Lp.norm_def]
  exact (ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_mul_of_nonneg_right
      (n8e D Ω (Nat.pos_of_ne_zero (NeZero.ne n))
        S.isOpen S.isCompact_closure k ht) (norm_nonneg f))
theorem tj2 {V : Set M} (hV : V ⊆ Ω)
    (k : ℕ) {a t : ℝ} (ha : 0 < a) (hat : a ≤ t)
    (f : Lp ℝ 2 (g.e6.restrict Ω)) :
    (eLpNorm (av1 D S k t (ha.trans_le hat) f : M → ℝ) 2
      (g.e6.restrict V)).toReal ≤
        ((k.factorial : ℝ) / a ^ k) * ‖f‖ := by
  have ht := ha.trans_le hat
  have hmono := eLpNorm_mono_measure (p := 2) (μ := g.e6.restrict Ω)
    (av1 D S k t ht f : M → ℝ) (Measure.restrict_mono hV le_rfl)
  apply (ENNReal.toReal_mono (n8d D S k t ht f).2.ne hmono).trans
  apply (tj1 D S k t ht f).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg f)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos ha k)
    (pow_le_pow_left₀ ha.le hat k)
theorem n8f (j k : ℕ) (t : ℝ) (ht : 0 < t)
    (f : Lp ℝ 2 (g.e6.restrict Ω)) :
    EqOn ((D.laplacian)^[j] (av1 D S k t ht f : M → ℝ))
      (fun x => (-1 : ℝ) ^ j * av1 D S (k + j) t ht f x) Ω := by
  induction j with
  | zero => intro x hx; simp
  | succ j ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      have heq := D.aUf
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, S.isOpen.mem_nhds hx, ih⟩)
      rw [heq, D.beZ,
        jmB D S (k + j) t ht f x hx]
      simp only [pow_succ, Nat.add_assoc]
      ring
theorem tj3
    {V : Set M} (hVm : Qr V) (hV : V ⊆ Ω) (j k : ℕ)
    {a t : ℝ} (ha : 0 < a) (hat : a ≤ t)
    (f : Lp ℝ 2 (g.e6.restrict Ω)) :
    (eLpNorm ((D.laplacian)^[j]
      (av1 D S k t (ha.trans_le hat) f : M → ℝ)) 2
        (g.e6.restrict V)).toReal ≤
          (((k + j).factorial : ℝ) / a ^ (k + j)) * ‖f‖ := by
  have heq : eLpNorm ((D.laplacian)^[j]
      (av1 D S k t (ha.trans_le hat) f : M → ℝ)) 2
        (g.e6.restrict V) =
      eLpNorm (av1 D S (k + j) t (ha.trans_le hat) f : M → ℝ) 2
        (g.e6.restrict V) := by
    apply eLpNorm_congr_norm_ae
    filter_upwards [ae_restrict_mem hVm] with x hx
    rw [n8f D S j k t (ha.trans_le hat) f (hV hx)]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  rw [heq]
  exact tj2 D S hV (k + j) ha hat f
end PoincareMT.aO.Dirichlet.Boundary
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology NNReal
open Poincare.Analysis.bkf
namespace PoincareMT.RiemannianMetric
theorem thY
    {M : Type*} [Qb M] [Qh M] [Qi M]
    [T3Space M] [Qd (Qa ℝ (Fin 1)) M]
    [Qe (𝓡 1) ∞ M] [Qn M] [NoncompactSpace M]
    (g : RiemannianMetric 1 M) (D : aO g) (hc : mC g)
    {f : M → ℝ} (hf : Ql (𝓡 1) 𝓘(ℝ, ℝ) ∞ f)
    (oR : ∀ x, g.cV x (D.gradient f x) ≤ 2) :
    ∃ F : ℝ × M → ℝ,
      Qf (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ) ∧
      (∀ t, 0 < t → ∀ x, Qt (fun s ↦ F (s, x))
        (D.laplacian (fun y ↦ F (t, y)) x) t) ∧
      TendstoUniformly (fun t x ↦ F (t, x)) f (𝓝[>] 0) ∧
      (∀ t, 0 < t → ∀ x,
        |F (t, x) - f x| ≤ 2 * Real.sqrt (2 * t) ∧
        g.cV x (D.gradient (fun y ↦ F (t, y)) x) ≤ 2) := by
  obtain ⟨e, he, hi, d7⟩ := g.nXg hc
  have hed := g.nXh e (he.of_le (by simp))
    (hi.of_le (by simp)) d7
  let fR : ℝ → ℝ := f ∘ e.symm
  have hfR : Qz ℝ ∞ fR := (hf.comp hi).contDiff
  have jmA : Differentiable ℝ fR := hfR.differentiable (by simp)
  have zO : Jb 2 fR := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := g.dyE
      (hf.of_le (by simp)) (K := (2 : ℝ≥0)) (by norm_num)
      (fun z ↦ (D.cq9 f z (by norm_num)).mp (oR z))
      (e.symm x) (e.symm y)
    simpa [fR, Function.comp_def, ← hed, edist_dist, Real.dist_eq] using h
  have hunit (x : M) : g.inner x (D.gradient e x) (D.gradient e x) = 1 :=
    D.thZ (d7 x)
  let F : ℝ × M → ℝ := fun p ↦ aYH fR p.1 (e p.2)
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hG := (th0 zO jmA).contDiffAt
      ((isOpen_lt continuous_const continuous_fst).mem_nhds
        (show (p.1, e p.2) ∈ {q : ℝ × ℝ | 0 < q.1} from hp.1))
    exact (hG.contMDiffAt.comp p (contMDiffAt_fst.prodMk_space
      ((he p.2).comp p contMDiffAt_snd))).contMDiffWithinAt
  · intro t ht x
    change HasDerivAt (fun s ↦ aYH fR s (e x))
      (D.laplacian (aYH fR t ∘ e) x) t
    rw [D.c7B he (kSy zO jmA ht),
      D.nXj he hunit, hunit, mul_zero, mul_one, zero_add]
    exact tia zO jmA ht (e x)
  · simpa [F, fR, Function.comp_def] using (tib zO).comp e
  · intro t ht x
    constructor
    · simpa [F, fR, Function.comp_def] using n7K zO t (e x)
    · change g.cV x (D.gradient (aYH fR t ∘ e) x) ≤ 2
      rw [D.cx0 ((he x).mdifferentiableAt (by simp))
        ((kSy zO jmA ht).differentiable (by simp) (e x))]
      simp only [cV, map_smul, smul_apply, smul_eq_mul, hunit, mul_one]
      rw [Real.sqrt_mul_self_eq_abs]
      exact tic zO t (e x)
theorem tif
    {M : Type*} [Qb M] [Qh M] [Qi M]
    [T3Space M] [Qd (Qa ℝ (Fin 1)) M]
    [Qe (𝓡 1) ∞ M] [Qn M] [NoncompactSpace M]
    (g : RiemannianMetric 1 M) (D : aO g) (hc : mC g)
    {f : M → ℝ} (hf : Ql (𝓡 1) 𝓘(ℝ, ℝ) ∞ f)
    (oR : ∀ x, g.cV x (D.gradient f x) ≤ 2) :
    ∃ F : ℝ × M → ℝ,
      Qf (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ F (Ioi 0 ×ˢ univ) ∧
      (∀ t, 0 < t → ∀ x, Qt (fun s ↦ F (s, x))
        (D.laplacian (fun y ↦ F (t, y)) x) t) ∧
      TendstoUniformly (fun t x ↦ F (t, x)) f (𝓝[>] 0) ∧
      (∀ t ∈ Ioc 0 1, ∀ x,
        |F (t, x) - f x| ≤ 2 * Real.sqrt 2 ∧
        g.cV x (D.gradient (fun y ↦ F (t, y)) x) ≤ 2 * Real.sqrt 2) := by
  obtain ⟨F, hF, alz, hlim, hbound⟩ := g.thY D hc hf oR
  refine ⟨F, hF, alz, hlim, fun t ht x ↦ ⟨?_, ?_⟩⟩
  · exact (hbound t ht.1 x).1.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith [ht.2])) (by norm_num))
  · exact (hbound t ht.1 x).2.trans (by
      have := Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)
      linarith)
end PoincareMT.RiemannianMetric
end
section
open Set Bundle
open scoped Manifold ContDiff
universe u
namespace PoincareMT
open Proofs.lT
variable {M : Type u} [Qb M]
  [Qd lQ M] [Qe (𝓡 3) ∞ M]
theorem sHu (g : RiemannianMetric 3 M)
    (C : ℝ × (M × M) → M) (x : ℝ × (M × M)) (B : ℝ)
    (hp : ∀ v : Qc (𝓡 3) x.2.1,
      g.cV (C x)
        (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C x (0, v, 0)) ≤
          B * g.cV x.2.1 v)
    (hq : ∀ v : Qc (𝓡 3) x.2.2,
      g.cV (C x)
        (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C x (0, 0, v)) ≤
          B * g.cV x.2.2 v)
    (v : Qc (𝓡 3) x.2.1) (w : Qc (𝓡 3) x.2.2) :
    g.cV (C x)
      (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C x (0, v, w)) ≤
        B * (g.cV x.2.1 v + g.cV x.2.2 w) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let D := mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C x
  have hsplit : ((0, v, w) : Qc (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) x) =
      (0, v, 0) + (0, 0, w) := by
    change ((0 : ℝ), v, w) = (0 + 0, v + 0, 0 + w)
    simp
  change ‖D (0, v, w)‖ ≤ B * (‖v‖ + ‖w‖)
  erw [hsplit, map_add]
  apply (norm_add_le _ _).trans
  rw [mul_add]
  exact add_le_add (hp v) (hq w)
theorem sHm (g : RiemannianMetric 3 M)
    (C : ℝ × (M × M) → M) (γ₀ γ₁ : yW (M := M))
    {r : ℝ} (hr : 0 < r) (t : ℝ) {A B H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H)
    (hF : Qm (𝓡 2) (𝓡 3) (b4u C γ₀ γ₁) (r • lO t))
    (hC : Qm (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
      (1 - ay0 r, qo γ₁ t, qo γ₀ t))
    (htime : g.cV (C (1 - ay0 r, qo γ₁ t, qo γ₀ t))
      (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
        (1 - ay0 r, qo γ₁ t, qo γ₀ t) (1, 0, 0)) ≤ A)
    (fO : ∀ v : Qc (𝓡 3) (qo γ₁ t),
      g.cV (C (1 - ay0 r, qo γ₁ t, qo γ₀ t))
        (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
          (1 - ay0 r, qo γ₁ t, qo γ₀ t) (0, v, 0)) ≤
            B * g.cV (qo γ₁ t) v)
    (hlast : ∀ v : Qc (𝓡 3) (qo γ₀ t),
      g.cV (C (1 - ay0 r, qo γ₁ t, qo γ₀ t))
        (mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
          (1 - ay0 r, qo γ₁ t, qo γ₀ t) (0, 0, v)) ≤
            B * g.cV (qo γ₀ t) v)
    (aDT : |deriv ay0 r| ≤ H) :
    r * abV g (b4u C γ₀ γ₁) (r • lO t) ≤
      H * A * B * (g.cV (qo γ₁ t) (jV (qo γ₁) t) +
        g.cV (qo γ₀ t) (jV (qo γ₀) t)) := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let D := mfderiv (𝓘(ℝ, ℝ).prod ((𝓡 3).prod (𝓡 3))) (𝓡 3) C
    (1 - ay0 r, qo γ₁ t, qo γ₀ t)
  have h := kJ0 g (b4u C γ₀ γ₁)
    (r • lO t) hr.le t
  erw [sHn C γ₀ γ₁ hr t hF hC,
    sHo C γ₀ γ₁ hr t hF hC,
    kKf C γ₀ γ₁ hr t] at h
  change r * abV g (b4u C γ₀ γ₁) (r • lO t) ≤
    ‖-deriv ay0 r • D (1, 0, 0)‖ *
      ‖D (0, jV (qo γ₁) t, jV (qo γ₀) t)‖ at h
  rw [norm_smul, Real.norm_eq_abs, abs_neg] at h
  have hang := sHu g C _ B fO hlast
    (jV (qo γ₁) t) (jV (qo γ₀) t)
  calc
    _ ≤ (H * A) * (B * (g.cV (qo γ₁ t)
        (jV (qo γ₁) t) + g.cV (qo γ₀ t)
        (jV (qo γ₀) t))) := h.trans
      (mul_le_mul (mul_le_mul aDT htime (norm_nonneg _) hH) hang
        (norm_nonneg _) (mul_nonneg hH hA))
    _ = _ := by ring
end PoincareMT
end
section
open Set MeasureTheory Metric
open scoped Manifold ContDiff Bundle NNReal ENNReal
universe u
namespace PoincareMT
theorem nRC
    {M : Type u} [Qb M] [T2Space M]
    [Qd lQ M] [Qe (𝓡 3) ∞ M]
    (g : RiemannianMetric 3 M) {gamma : yW (M := M)}
    (D : aok g gamma) (H : ℝ ≃ₜ ℝ) (hH : Monotone H)
    (p8 : ∀ t, H (t + acA) = H t + acA)
    (hlift : ∀ t : ℝ,
      (⟨Proofs.lT.lO (H t), Proofs.lT.amC (H t)⟩ : q9) =
        D.reparameterization.map ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩) :
    ∃ D' : aok g gamma,
      (∀ z : q9, D'.map z = gamma z) ∧ D'.area = D.area := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace lQ M
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle lQ (Qc (𝓡 3) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric (𝓡 3) M
  let f := qo gamma
  have kN (t : ℝ) : f t =
      gamma ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩ := by
    simpa only [f, qo, Proofs.lT.lO] using
      gamma.boundary ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩
  obtain ⟨L, hL, hbound⟩ := sGu g gamma
  have hf : Jb (NNReal.mk L hL) f := by
    intro s t
    simpa +instances only [ENNReal.coe_nnreal_eq, edist_dist, Real.dist_eq] using! hbound s t
  have htrace (t : ℝ) : f (H t) = D.map (Proofs.lT.lO t) := by
    calc
      f (H t) = gamma ⟨Proofs.lT.lO (H t), Proofs.lT.amC (H t)⟩ :=
        kN (H t)
      _ = gamma (D.reparameterization.map
          ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩) := congrArg gamma (hlift t)
      _ = D.map (Proofs.lT.lO t) := (D.aBy _).symm
  have hfH : Jb (NNReal.mk D.axD D.aLK) (f ∘ H) := by
    intro s t
    dsimp only [Function.comp_def]
    rw [htrace, htrace]
    simpa +instances only [ENNReal.coe_nnreal_eq, edist_dist, Real.dist_eq] using!
      sGv g D s t
  let ell := variationOnFromTo f univ 0
  let beta := naturalParameterization f univ 0
  let a := fun t => ell (H t)
  have hell : Jb (NNReal.mk L hL) ell :=
    lipschitzOnWith_univ.mp (q6.kJ5 hf.lipschitzOnWith (mem_univ 0))
  have ha : Jb (NNReal.mk D.axD D.aLK) a :=
    q6.sGw
      hf.lipschitzOnWith.locallyBoundedVariationOn H hH hfH
  have hS : Convex ℝ (range ell) := q6.sGx hf
  have aam : LipschitzOnWith 1 beta (range ell) := by
    simpa only [image_univ] using
      q6.sGy hf.lipschitzOnWith.locallyBoundedVariationOn
        (mem_univ 0)
  have xg (t : ℝ) : beta (ell t) = f t :=
    edist_eq_zero.mp (edist_naturalParameterization_eq_zero
      hf.lipschitzOnWith.locallyBoundedVariationOn (mem_univ 0) (mem_univ t))
  have nRD (t : ℝ) : ell (t + acA) = ell t + ell acA :=
    q6.nRE hf.lipschitzOnWith.locallyBoundedVariationOn
      (Proofs.lT.bEE gamma) t
  have gmb (t : ℝ) : a (t + acA) = a t + ell acA := by
    dsimp only [a]
    rw [p8, nRD]
  have dj3 (s : ℝ) (hs : s ∈ range ell) : beta (s + ell acA) = beta s :=
    q6.sGz hf.lipschitzOnWith.locallyBoundedVariationOn
      (Proofs.lT.bEE gamma) hs
  have haS (t : ℝ) : a t ∈ range ell := mem_range_self (H t)
  have kJ6 (t : ℝ) : ell t ∈ range ell := mem_range_self t
  have hp (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : Function.Periodic
      (fun t => beta (q6.cko a ell (u, t))) acA :=
    q6.sGA hS haS kJ6 gmb nRD dj3 hu
  let F := eH2 beta a ell
  obtain ⟨K, hK⟩ := sGB ha hell hS haS kJ6 aam hp
  have zO : ∀ x ∈ n7 ∩ {z | (1 / 2 : ℝ) ≤ ‖z‖},
      ∀ y ∈ n7 ∩ {z | (1 / 2 : ℝ) ≤ ‖z‖},
      g.edist (F x) (F y) ≤ ENNReal.ofReal (K : ℝ) * ENNReal.ofReal ‖x - y‖ := by
    intro x hx y hy
    have hx' : 1 / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 1 :=
      ⟨hx.2, by simpa only [n7, mem_closedBall, dist_zero_right] using hx.1⟩
    have hy' : 1 / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 1 :=
      ⟨hy.2, by simpa only [n7, mem_closedBall, dist_zero_right] using hy.1⟩
    simpa +instances only [ENNReal.ofReal_coe_nnreal, edist_dist, dist_eq_norm] using! hK hx' hy'
  obtain ⟨aeW, hzero⟩ := sGC g ha hell hS haS kJ6
    (C := 1) (fun s hs t ht => by
      simpa +instances only [edist_dist, Real.dist_eq] using! aam hs ht) hp
  change (∫ z in (closedBall (0 : aW) (1 / 2))ᶜ ∩ n7,
    abV g F z) = 0 at hzero
  have hinner (t : ℝ) : F ((1 / 2 : ℝ) • Proofs.lT.lO t) =
      D.map (Proofs.lT.lO t) :=
    (nRF hp t).1.trans ((xg (H t)).trans (htrace t))
  have o9 (t : ℝ) : F (Proofs.lT.lO t) =
      gamma ⟨Proofs.lT.lO t, Proofs.lT.amC t⟩ :=
    (nRF hp t).2.trans ((xg t).trans (kN t))
  have hmatch (z : aW) (hz : ‖z‖ = 1 / 2) :
      D.map ((1 / 2 : ℝ)⁻¹ • z) = F z := by
    have heq : (1 / 2 : ℝ) • Proofs.lT.lO (cez z) = z :=
      hz ▸ fDG z
    rw [← heq, smul_smul]
    norm_num only [inv_div, div_one, mul_one_div_cancel, one_smul]
    exact (hinner _).symm
  have fq (z : q9) : F z = gamma z := by
    have hz : Proofs.lT.lO (cez z) = (z : aW) := by
      simpa only [z.property, one_smul] using fDG (z : aW)
    have hh := o9 (cez z)
    exact (congrArg F hz).symm.trans (hh.trans (congrArg gamma (Subtype.ext hz)))
  let sigma : b4v := {
    map := id
    inverse := id
    tA := fun _ => rfl
    z7 := fun _ => rfl
    continuous_map := continuous_id
    bp3 := continuous_id }
  obtain ⟨D', hmap, fCv⟩ := kJ7 g D
    (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) F sigma hmatch fq K.property zO aeW
  refine ⟨D', ?_, ?_⟩
  · intro z
    have hz : (z : aW) ∉ closedBall (0 : aW) (1 / 2 : ℝ) := by
      simp only [mem_closedBall, dist_zero_right, z.property]
      norm_num
    rw [hmap, piecewise_eq_of_notMem _ _ _ hz]
    exact fq z
  · simpa only [hzero, add_zero] using fCv
end PoincareMT
end
section
open Set
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {M P : Type*} [Qb M] [Qb P]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qd (Qa ℝ (Fin (n+1))) P] [Qe (𝓡 (n+1)) ∞ P]
theorem sWT
    (g : RiemannianMetric n M) (G : RiemannianMetric (n+1) P)
    (D : aO g) (DG : aO G)
    (f : M × ℝ → P) (hf : Ql ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n+1)) ∞ f)
    (d7 : ∀ (z : M × ℝ) (v w : Qc ((𝓡 n).prod 𝓘(ℝ, ℝ)) z),
      G.inner (f z)
        (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n+1)) f z v)
        (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n+1)) f z w) =
        g.inner z.1 v.1 w.1 + v.2 * w.2)
    (z : M × ℝ) (v w : Qc (𝓡 n) z.1) :
    DG.e4 (f z)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n+1)) f z (v, 0))
      (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n+1)) f z (w, 0)) =
      D.e4 z.1 v w := by
  let := aAN (n := n) (M := M)
  let := aKB (n := n) (M := M)
  let e := bN9 (n := n) (M := M)
  let H := c69 g
  let F : M × ℝ → P := f ∘ e.symm
  have hF : Ql (𝓡 (n+1)) (𝓡 (n+1)) ∞ F := hf.comp e.symm.contMDiff
  have hFe : F ∘ e = f := by ext x; simp [F]
  have hfx (x : M × ℝ) : F (e x) = f x := congrFun hFe x
  have hd (x : M × ℝ) (a : Qc ((𝓡 n).prod 𝓘(ℝ, ℝ)) x) :
      mfderiv (𝓡 (n+1)) (𝓡 (n+1)) F (e x)
        (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n+1)) e x a) =
      mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n+1)) f x a := by
    rw [← mfderiv_comp_apply x (hF.mdifferentiable (by simp) _)
      (e.contMDiff.mdifferentiable (by simp) _), hFe]
  have hm (y : M × ℝ) (a b : Qc (𝓡 (n+1)) y) :
      H.inner y a b = G.inner (F y)
        (mfderiv (𝓡 (n+1)) (𝓡 (n+1)) F y a)
        (mfderiv (𝓡 (n+1)) (𝓡 (n+1)) F y b) := by
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨a, rfl⟩ := (e.mfderivToContinuousLinearEquiv (by simp) x).surjective a
    obtain ⟨b, rfl⟩ := (e.mfderivToContinuousLinearEquiv (by simp) x).surjective b
    change H.inner (e x)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n+1)) e x a)
      (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n+1)) e x b) =
      G.inner (F (e x))
        (mfderiv (𝓡 (n+1)) (𝓡 (n+1)) F (e x)
          (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n+1)) e x a))
        (mfderiv (𝓡 (n+1)) (𝓡 (n+1)) F (e x)
          (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n+1)) e x b))
    rw [eHa, hd, hd]
    erw [hfx]
    exact (d7 x a b).symm
  have hr := H.abj.bgB DG isOpen_univ
    hF.contMDiffOn (fun y _ => hm y) (mem_univ (e z))
    (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n+1)) e z (v, 0))
    (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n+1)) e z (w, 0))
  rw [hd, hd] at hr
  erw [hfx] at hr
  exact hr.symm.trans
    (g.nX4 H D H.abj e (eHa g) z v w)
end PoincareMT.RiemannianMetric
end
section
open Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
noncomputable section
universe u
namespace PoincareMT.q6.aRJ
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M} {b : M} {alpha : ℝ}
  {f : aW → Qa ℝ (Fin n)}
  {V : Fin 2 → aW → Qa ℝ (Fin n)} {center : aW} {R : ℝ}
local instance : Qj
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qp ℝ
    (Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance : Qj
    (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance : Qp ℝ
    (Qa ℝ (Fin n) →L[ℝ]
      Qa ℝ (Fin n) →L[ℝ] Qa ℝ (Fin n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
theorem jiz (S : aRJ g b alpha f V center R) :
    let G := g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm
    let u := f
    ∃ kappa C : ℝ, 0 < kappa ∧ 0 < C ∧
      ∀ z ∈ Metric.closedBall center R,
        ‖G (u z)‖ ≤ C ∧ ‖fderiv ℝ G (u z)‖ ≤ C ∧
          ∀ v, kappa * ‖v‖ ^ 2 ≤ G (u z) v v := by
  let G := g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm
  let u := f
  let K := u '' Metric.closedBall center R
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn
    S.a8N
  have hKt : K ⊆ (extChartAt (𝓡 n) b).target := by
    rintro y ⟨z, hz, rfl⟩
    exact S.b9b hz
  obtain ⟨a, C, ha, hC, _, hb, hp⟩ := cOI g b hK hKt
  have hd : ContinuousOn (fderiv ℝ G) K :=
    ((g.apf b).continuousOn_fderiv_of_isOpen
      (isOpen_extChartAt_target b) (by simp)).mono hKt
  obtain ⟨D, hD⟩ := hK.bddAbove_image (continuous_norm.comp_continuousOn hd)
  refine ⟨a, C + max D 0 + 1, ha, by positivity, fun z hz => ?_⟩
  have hzK : u z ∈ K := mem_image_of_mem _ hz
  refine ⟨(hb _ hzK).trans (by have := le_max_right D 0; linarith), ?_, hp _ hzK⟩
  exact (hD (mem_image_of_mem _ hzK)).trans (by
    have := le_max_left D 0
    linarith)
private theorem nWk (S : aRJ g b alpha f V center R) :
    let G := g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm
    let u := f
    let mu := volume.restrict (Metric.ball center R)
    MemLp (fun z => G (u z)) ⊤ mu ∧ MemLp (fun z => fderiv ℝ G (u z)) ⊤ mu := by
  let G := g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm
  let u := f
  have hmap : MapsTo u (Metric.closedBall center R)
      (extChartAt (𝓡 n) b).target := S.b9b
  have hB := (g.apf b).continuousOn.comp
    S.a8N hmap
  have hD := ((g.apf b).continuousOn_fderiv_of_isOpen
    (isOpen_extChartAt_target b) (by simp)).comp S.a8N hmap
  obtain ⟨kappa, C, _, _, hb⟩ := S.jiz
  refine ⟨memLp_top_of_bound
    ((hB.mono Metric.ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) C ?_,
    memLp_top_of_bound
    ((hD.mono Metric.ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) C ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact (hb z (Metric.ball_subset_closedBall hz)).1
  · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    exact (hb z (Metric.ball_subset_closedBall hz)).2.1
def asX (_S : aRJ g b alpha f V center R) (a : Fin n) (i : Fin 2)
    (z : aW) : ℝ :=
  let G := g.c7 (chartAt (Qa ℝ (Fin n)) b).symm
  let u := f
  let Q := ∑ j : Fin 2, G (u z) (V j z) (V j z)
  2 * alpha * (1 + Q / alG z) ^ (alpha - 1) *
    G (u z) (V i z) (EuclideanSpace.single a 1)
def bHV (_S : aRJ g b alpha f V center R)
    (a : Fin n) (z : aW) : ℝ :=
  let G := g.c7 (chartAt (Qa ℝ (Fin n)) b).symm
  let u := f
  let Q := ∑ j : Fin 2, G (u z) (V j z) (V j z);
  -(alpha * (1 + Q / alG z) ^ (alpha - 1)) *
    ∑ i : Fin 2, fderiv ℝ G (u z) (EuclideanSpace.single a 1)
      (V i z) (V i z)
set_option maxHeartbeats 800000 in
theorem sTg (S : aRJ g b alpha f V center R) (ha : 1 < alpha) :
    let mu := volume.restrict (Metric.ball center R)
    (∀ a i, MemLp (S.asX a i) (ENNReal.ofReal (2 * alpha / (2 * alpha - 1))) mu) ∧
      ∀ a, Integrable (S.bHV a) mu := by
  let E := EuclideanSpace ℝ (Fin n)
  let G := g.c7 (chartAt E b).symm
  let u := f
  let mu := volume.restrict (Metric.ball center R)
  let : IsFiniteMeasure mu := ⟨by
    change volume.restrict (Metric.ball center R) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  let pp := ENNReal.ofReal (2 * alpha)
  let aa := ENNReal.ofReal alpha
  let tt := ENNReal.ofReal alpha / ENNReal.ofReal (alpha - 1)
  let qq := ENNReal.ofReal (2 * alpha / (2 * alpha - 1))
  have ha0 : 0 < alpha := by linarith
  have hd : 0 < alpha - 1 := by linarith
  have hp0 : 0 < 2 * alpha := by positivity
  have hq0 : 0 < 2 * alpha - 1 := by linarith
  have ht : tt = ENNReal.ofReal (alpha / (alpha - 1)) :=
    (ENNReal.ofReal_div_of_pos hd).symm
  let : ENNReal.HolderTriple pp pp aa := ENNReal.HolderTriple.of_toReal (by
    simp only [pp, aa, ENNReal.toReal_ofReal ha0.le, ENNReal.toReal_ofReal hp0.le]
    exact ⟨by field_simp; ring, hp0, hp0⟩)
  let : ENNReal.HolderTriple tt pp qq := ENNReal.HolderTriple.of_toReal (by
    simp only [ht, pp, qq, ENNReal.toReal_ofReal (le_of_lt (div_pos ha0 hd)),
      ENNReal.toReal_ofReal hp0.le,
      ENNReal.toReal_ofReal (le_of_lt (div_pos hp0 hq0))]
    exact ⟨by field_simp; ring, div_pos ha0 hd, hp0⟩)
  let : ENNReal.HolderConjugate tt aa := ENNReal.HolderTriple.of_toReal (by
    simp only [ht, aa, ENNReal.toReal_one,
      ENNReal.toReal_ofReal (le_of_lt (div_pos ha0 hd)), ENNReal.toReal_ofReal ha0.le]
    exact ⟨by field_simp; ring, div_pos ha0 hd, ha0⟩)
  obtain ⟨hG, hDG⟩ := S.nWk
  have hcol (i : Fin 2) : MemLp (V i) pp mu := S.bgN i
  have jiC (i : Fin 2) : MemLp (fun z => G (u z) (V i z)) pp mu :=
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (E := E)).memLp_of_bilin
      (p := pp) (q := ⊤) pp (hcol i) hG
  have afR (i : Fin 2) :
      MemLp (fun z => G (u z) (V i z) (V i z)) aa mu := by
    have h := (ContinuousLinearMap.apply ℝ ℝ (E := E)).memLp_of_bilin
      (p := pp) (q := pp) aa (hcol i) (jiC i)
    exact h
  let Q (z : aW) := ∑ i : Fin 2, G (u z) (V i z) (V i z)
  have hQ : MemLp Q aa mu := memLp_finsetSum _ (fun i _ => afR i)
  have hInv : MemLp (fun z => (alG z)⁻¹) ⊤ mu := by
    have hc : Continuous (fun z : aW => (alG z)⁻¹) := by
      have he : (fun z : aW => (alG z)⁻¹) =
          fun z => (‖z‖ ^ 2 + 4) ^ 2 / 16 := by
        funext z
        simp [alG]
      rw [he]
      fun_prop
    obtain ⟨C, hC⟩ := (isCompact_closedBall center R).bddAbove_image
      hc.norm.continuousOn
    exact memLp_top_of_bound hc.aestronglyMeasurable C (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      exact hC (mem_image_of_mem _ (Metric.ball_subset_closedBall hz)))
  let A (z : aW) := 1 + Q z / alG z
  have hA : MemLp A aa mu := by
    simpa only [A, div_eq_mul_inv, Pi.add_def] using
      (memLp_const (1 : ℝ)).add (hInv.mul' hQ)
  obtain ⟨kappa, _, hk, _, hbounds⟩ := S.jiz
  have hA0 : ∀ᵐ z ∂mu, 0 ≤ A z := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hQ0 : 0 ≤ Q z := Finset.sum_nonneg fun i _ =>
      (mul_nonneg hk.le (sq_nonneg _)).trans
        ((hbounds z (Metric.ball_subset_closedBall hz)).2.2 (V i z))
    have aq3 : 0 < alG z := by dsimp [alG]; positivity
    exact add_nonneg (by norm_num) (div_nonneg hQ0 aq3.le)
  let W (z : aW) := A z ^ (alpha - 1)
  have hW : MemLp W tt mu := by
    apply (hA.norm_rpow_div (ENNReal.ofReal (alpha - 1))).ae_eq
    filter_upwards [hA0] with z hz
    simp only [W, Real.norm_eq_abs, abs_of_nonneg hz, ENNReal.toReal_ofReal hd.le]
  constructor
  · intro a i
    change MemLp (fun z => S.asX a i z) qq mu
    have he : MemLp (fun z => EuclideanSpace.single a (1 : ℝ)) ⊤ mu := memLp_const _
    have hGi := (ContinuousLinearMap.apply ℝ ℝ (E := E)).memLp_of_bilin
      (p := ⊤) (q := pp) pp he (jiC i)
    have hprod : MemLp (fun z => 2 * alpha *
        (W z * G (u z) (V i z) (EuclideanSpace.single a 1))) qq mu :=
      (hGi.mul' hW).const_mul (2 * alpha)
    simpa only [asX, W, A, Q, G, u, mul_assoc] using hprod
  · intro a
    change Integrable (fun z => S.bHV a z) mu
    have he : MemLp (fun z => EuclideanSpace.single a (1 : ℝ)) ⊤ mu := memLp_const _
    have kM7 : MemLp (fun z => fderiv ℝ G (u z) (EuclideanSpace.single a 1)) ⊤ mu :=
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] E →L[ℝ] ℝ) (E := E)).memLp_of_bilin
        (p := ⊤) (q := ⊤) ⊤ he hDG
    have sTh (i : Fin 2) : MemLp (fun z =>
        fderiv ℝ G (u z) (EuclideanSpace.single a 1) (V i z)) pp mu :=
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (E := E)).memLp_of_bilin
        (p := pp) (q := ⊤) pp (hcol i) kM7
    have hDQ (i : Fin 2) : MemLp (fun z =>
        fderiv ℝ G (u z) (EuclideanSpace.single a 1) (V i z) (V i z)) aa mu :=
      (ContinuousLinearMap.apply ℝ ℝ (E := E)).memLp_of_bilin
        (p := pp) (q := pp) aa (hcol i) (sTh i)
    have hsum := memLp_finsetSum Finset.univ (fun i _ => hDQ i)
    have hprod := memLp_one_iff_integrable.mp ((hsum.mul' hW).const_mul (-alpha))
    simpa only [bHV, W, A, Q, G, u, neg_mul, mul_assoc] using hprod
set_option maxHeartbeats 800000 in
theorem sTi (S : aRJ g b 1 f V center R) :
    let mu := volume.restrict (Metric.ball center R)
    (∀ a i, MemLp (S.asX a i) 2 mu) ∧ ∀ a, Integrable (S.bHV a) mu := by
  let E := EuclideanSpace ℝ (Fin n)
  let G := g.c7 (chartAt E b).symm
  let u := f
  let mu := volume.restrict (Metric.ball center R)
  obtain ⟨hG, hDG⟩ := S.nWk
  have hcol (i : Fin 2) : MemLp (V i) 2 mu := by
    simpa only [mul_one, ENNReal.ofReal_ofNat] using S.bgN i
  have jiC (i : Fin 2) : MemLp (fun z => G (u z) (V i z)) 2 mu :=
    (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (E := E)).memLp_of_bilin
      (p := 2) (q := ⊤) 2 (hcol i) hG
  constructor
  · intro a i
    change MemLp (fun z => S.asX a i z) 2 mu
    have he : MemLp (fun _ : aW => EuclideanSpace.single a (1 : ℝ)) ⊤ mu :=
      memLp_top_const _
    have hi := (ContinuousLinearMap.apply ℝ ℝ (E := E)).memLp_of_bilin
      (p := ⊤) (q := 2) 2 he (jiC i)
    simpa only [asX, sub_self, Real.rpow_zero, mul_one, G, u,
      ContinuousLinearMap.apply_apply] using hi.const_mul 2
  · intro a
    change Integrable (fun z => S.bHV a z) mu
    have he : MemLp (fun _ : aW => EuclideanSpace.single a (1 : ℝ)) ⊤ mu :=
      memLp_top_const _
    have kM7 := (ContinuousLinearMap.apply ℝ (E →L[ℝ] E →L[ℝ] ℝ) (E := E)).memLp_of_bilin
      (p := ⊤) (q := ⊤) ⊤ he hDG
    have hDQ (i : Fin 2) : MemLp (fun z =>
        fderiv ℝ G (u z) (EuclideanSpace.single a 1) (V i z) (V i z)) 1 mu := by
      have kLV := (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (E := E)).memLp_of_bilin
        (p := 2) (q := ⊤) 2 (hcol i) kM7
      have hi := (ContinuousLinearMap.apply ℝ ℝ (E := E)).memLp_of_bilin
        (p := 2) (q := 2) 1 (hcol i) kLV
      exact hi
    have hsum := (memLp_one_iff_integrable.mp
      (memLp_finsetSum Finset.univ (fun i _ => hDQ i))).neg
    simpa only [bHV, sub_self, Real.rpow_zero, mul_one, neg_one_mul, G, u,
      Pi.neg_def] using hsum
private theorem sTj (S : aRJ g b alpha f V center R)
    (a : Fin n) {phi : aW → ℝ} (jw : Qz ℝ ∞ phi) (z : aW) :
    a6l g b alpha (f)
      V (fun x => phi x • EuclideanSpace.single a 1) z =
      (∑ i : Fin 2, S.asX a i z * fderiv ℝ phi z (EuclideanSpace.single i 1)) -
        S.bHV a z * phi z := by
  have hd := (jw.differentiable (by simp) z).hasFDerivAt.smul_const
    (EuclideanSpace.single a (1 : ℝ))
  simp only [a6l, asX, bHV, hd.fderiv,
    ContinuousLinearMap.smulRight_apply, map_smul, smul_apply,
    smul_eq_mul]
  simp only [Fin.sum_univ_two]
  ring
theorem sTk (S : aRJ g b alpha f V center R) (a : Fin n)
    {phi : aW → ℝ} (jw : Qz ℝ ∞ phi) (hc : HasCompactSupport phi)
    (hO : tsupport phi ⊆ Metric.ball center R) :
    IntegrableOn (fun z =>
      (∑ i : Fin 2, S.asX a i z * fderiv ℝ phi z (EuclideanSpace.single i 1)) -
        S.bHV a z * phi z)
      (Metric.ball center R) ∧
    (∫ z in Metric.ball center R,
      (∑ i : Fin 2, S.asX a i z * fderiv ℝ phi z (EuclideanSpace.single i 1)) -
        S.bHV a z * phi z) = 0 := by
  let eta (z : aW) := phi z • EuclideanSpace.single a (1 : ℝ)
  have jh : Qz ℝ ∞ eta := jw.smul contDiff_const
  have eIB : HasCompactSupport eta := hc.smul_right
  have gno : tsupport eta ⊆ Metric.ball center R :=
    (tsupport_smul_subset_left _ _).trans hO
  have heq : a6l g b alpha
      (f) V eta = fun z =>
      (∑ i : Fin 2, S.asX a i z * fderiv ℝ phi z (EuclideanSpace.single i 1)) -
        S.bHV a z * phi z := funext (S.sTj a jw)
  exact ⟨heq ▸ S.gnk eta jh eIB gno,
    heq ▸ S.variation_zero eta jh eIB gno⟩
theorem jiD (S : aRJ g b alpha f V center R)
    (ha : 1 ≤ alpha) :
    let mu := volume.restrict (Metric.ball center R)
    (∀ a i, MemLp (S.asX a i) (ENNReal.ofReal (2 * alpha / (2 * alpha - 1))) mu) ∧
      ∀ a, Integrable (S.bHV a) mu := by
  rcases ha.eq_or_lt with he | he
  · subst alpha
    simpa only [mul_one, sub_self, div_one, ENNReal.ofReal_ofNat, show (2 : ℝ) - 1 = 1 by
      norm_num] using S.sTi
  · exact S.sTg he
theorem gnp (S : aRJ g b alpha f V center R) (ha : 1 ≤ alpha)
    (a : Fin n) {phi : aW → ℝ} (jw : Qz ℝ ∞ phi)
    (hc : HasCompactSupport phi)
    (hO : tsupport phi ⊆ Metric.ball center R) :
    (∫ z in Metric.ball center R,
      ∑ i : Fin 2, S.asX a i z * fderiv ℝ phi z (EuclideanSpace.single i 1)) =
      ∫ z in Metric.ball center R, S.bHV a z * phi z := by
  let O := Metric.ball center R
  let mu := volume.restrict O
  obtain ⟨hF, hb⟩ := S.jiD ha
  have hq : 1 ≤ ENNReal.ofReal (2 * alpha / (2 * alpha - 1)) := by
    have hreal : (1 : ℝ) ≤ 2 * alpha / (2 * alpha - 1) := by
      apply (le_div_iff₀ (by linarith)).mpr
      linarith
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hreal
  have hleft : Integrable (fun z =>
      ∑ i : Fin 2, S.asX a i z * fderiv ℝ phi z (EuclideanSpace.single i 1)) mu := by
    apply integrable_finsetSum
    intro i _
    have hi := ((hF a i).locallyIntegrable hq).integrable_smul_right_of_hasCompactSupport
      ((jw.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ)))
    simpa only [smul_eq_mul] using hi
  have hright : Integrable (fun z => S.bHV a z * phi z) mu := by
    have hi := (hb a).locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      jw.continuous hc
    simpa only [smul_eq_mul] using hi
  have heq := (S.sTk a jw hc hO).2
  rw [integral_sub hleft hright, sub_eq_zero] at heq
  exact heq
def faG (_S : aRJ g b alpha f V center R) (z : aW) : ℝ :=
  let G := g.c7 (chartAt (Qa ℝ (Fin n)) b).symm
  let u := f
  (1 + (∑ i : Fin 2, G (u z) (V i z) (V i z)) /
    alG z) ^ (alpha - 1)
private theorem nWl
    {F : Type*} [Qj F] [Qp ℝ F]
    (L : Qa ℝ (Fin n) →L[ℝ] F) (v : Qa ℝ (Fin n)) :
    (∑ a : Fin n, v a • L (EuclideanSpace.single a 1)) = L v := by
  have hv : (∑ a : Fin n, v a • EuclideanSpace.single a (1 : ℝ)) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  rw [← hv]
  simp only [map_sum, map_smul]
  rw [hv]
theorem nWg (S : aRJ g b alpha f V center R) (z : aW)
    (i : Fin 2) (v : Qa ℝ (Fin n)) :
    (∑ a : Fin n, S.asX a i z * v a) = 2 * alpha * S.faG z *
      g.c7 (chartAt (Qa ℝ (Fin n)) b).symm
        (f z) (V i z) v := by
  let L := g.c7 (chartAt (Qa ℝ (Fin n)) b).symm
    (f z) (V i z)
  have hs : (∑ a : Fin n, L (EuclideanSpace.single a 1) * v a) = L v := by
    simpa only [smul_eq_mul, mul_comm] using nWl L v
  change (∑ a : Fin n, (2 * alpha * S.faG z *
    L (EuclideanSpace.single a 1)) * v a) = 2 * alpha * S.faG z * L v
  simpa only [Finset.mul_sum, mul_assoc] using
    congrArg (fun t : ℝ => 2 * alpha * S.faG z * t) hs
theorem sTc (S : aRJ g b alpha f V center R) (z : aW)
    (v : EuclideanSpace ℝ (Fin n)) :
    let G := g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm
    let u := f
    (∑ a : Fin n, S.bHV a z * v a) = -(alpha * S.faG z) *
      ∑ i : Fin 2, fderiv ℝ G (u z) v (V i z) (V i z) := by
  let G := g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm
  let u := f
  have hi (i : Fin 2) :
      (∑ a : Fin n, fderiv ℝ G (u z) (EuclideanSpace.single a 1)
        (V i z) (V i z) * v a) =
          fderiv ℝ G (u z) v (V i z) (V i z) := by
    have h := congrArg
      (fun B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ =>
        B (V i z) (V i z)) (nWl (fderiv ℝ G (u z)) v)
    simpa only [sum_apply, smul_apply, smul_eq_mul, mul_comm] using h
  change (∑ a : Fin n, (-(alpha * S.faG z) *
    ∑ i : Fin 2, fderiv ℝ G (u z) (EuclideanSpace.single a 1)
      (V i z) (V i z)) * v a) = _
  simp only [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hi]
  rfl
set_option maxHeartbeats 800000 in
theorem nWj (S : aRJ g b alpha f V center R) :
    let G := g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm
    let u := f
    let z0 := center
    ∃ r kappa C : ℝ, 0 < r ∧ 0 < kappa ∧ 0 < C ∧
      Metric.closedBall (u z0) r ⊆ (extChartAt (𝓡 n) b).target ∧
      (∀ y ∈ Metric.closedBall (u z0) r,
        ‖G y‖ ≤ C ∧ ‖fderiv ℝ G y‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ G) y‖ ≤ C ∧
          ∀ v, kappa * ‖v‖ ^ 2 ≤ G y v v) ∧
      ∀ delta : ℝ, 0 < delta → ∃ fEB : ℝ, 0 < fEB ∧ fEB < R ∧
        MapsTo u (Metric.closedBall z0 fEB)
          (Metric.ball (u z0) (min delta (r / 2))) := by
  let G := g.c7 (chartAt (EuclideanSpace ℝ (Fin n)) b).symm
  let u := f
  let z0 := center
  have hz0 : z0 ∈ Metric.closedBall z0 R := Metric.mem_closedBall_self S.radius_pos.le
  have hy0 : u z0 ∈ (extChartAt (𝓡 n) b).target := S.b9b hz0
  obtain ⟨r0, hr0, hrange⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_extChartAt_target b).mem_nhds hy0)
  let K := Metric.closedBall (u z0) (r0 / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKt : K ⊆ (extChartAt (𝓡 n) b).target :=
    (Metric.closedBall_subset_ball (by linarith : r0 / 2 < r0)).trans hrange
  obtain ⟨kappa, C0, hk, hC0, _, hG, hpos⟩ :=
    cOI g b hK hKt
  have hDG : ContDiffOn ℝ ∞ (fderiv ℝ G) (extChartAt (𝓡 n) b).target :=
    (g.apf b).fderiv_of_isOpen
      (isOpen_extChartAt_target b) (by simp)
  have sTl : ContinuousOn (fderiv ℝ (fderiv ℝ G)) K :=
    (hDG.continuousOn_fderiv_of_isOpen (isOpen_extChartAt_target b) (by simp)).mono hKt
  obtain ⟨C1, hC1⟩ := hK.bddAbove_image (continuous_norm.comp_continuousOn
    (hDG.continuousOn.mono hKt))
  obtain ⟨C2, hC2⟩ := hK.bddAbove_image (continuous_norm.comp_continuousOn sTl)
  refine ⟨r0 / 2, kappa, C0 + max C1 0 + max C2 0 + 1, by positivity, hk,
    by positivity, hKt, ?_, ?_⟩
  · intro y hy
    have h1 := hC1 (mem_image_of_mem _ hy)
    have h2 := hC2 (mem_image_of_mem _ hy)
    dsimp only [Function.comp_apply, G] at h1 h2
    have hm10 := le_max_right C1 0
    have hm20 := le_max_right C2 0
    have hm1 := le_max_left C1 0
    have hm2 := le_max_left C2 0
    exact ⟨(hG y hy).trans (by linarith), by linarith, by linarith, hpos y hy⟩
  · intro delta hdelta
    have huc : ContinuousAt u z0 := S.a8N.continuousAt
      (Metric.closedBall_mem_nhds z0 S.radius_pos)
    have oQ : 0 < min delta (r0 / 2 / 2) := lt_min hdelta (by positivity)
    obtain ⟨s, hs, hball⟩ := Metric.mem_nhds_iff.mp
      (huc.preimage_mem_nhds (Metric.ball_mem_nhds (u z0) oQ))
    refine ⟨min (s / 2) (R / 2), lt_min (half_pos hs) (half_pos S.radius_pos),
      (min_le_right _ _).trans_lt (by linarith [S.radius_pos]), ?_⟩
    exact fun x hx => hball ((Metric.closedBall_subset_ball
      ((min_le_left _ _).trans_lt (by linarith : s / 2 < s))) hx)
theorem nWm (S : aRJ g b alpha f V center R)
    (ha : 1 ≤ alpha) :
    let mu := volume.restrict (Metric.ball center R)
    let Q := fun z => 1 + ‖(V 0 z, V 1 z)‖ ^ 2
    MemLp (fun z => Q z ^ (alpha - 1))
        (ENNReal.ofReal alpha / ENNReal.ofReal (alpha - 1)) mu ∧
      Integrable (fun z => Q z ^ alpha) mu := by
  let mu := volume.restrict (Metric.ball center R)
  let : IsFiniteMeasure mu := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  let pp := ENNReal.ofReal (2 * alpha)
  let aa := ENNReal.ofReal alpha
  let q := fun z => (V 0 z, V 1 z)
  let Q := fun z => 1 + ‖q z‖ ^ 2
  have ha0 : 0 < alpha := by linarith
  have hp0 : 0 < 2 * alpha := by positivity
  let : ENNReal.HolderTriple pp pp aa := ENNReal.HolderTriple.of_toReal (by
    simp only [pp, aa, ENNReal.toReal_ofReal ha0.le, ENNReal.toReal_ofReal hp0.le]
    exact ⟨by field_simp; ring, hp0, hp0⟩)
  have hq : MemLp q pp mu := memLp_prod_iff.mpr ⟨S.bgN 0, S.bgN 1⟩
  have hsq : MemLp (fun z => ‖q z‖ ^ 2) aa mu := by
    simpa only [pow_two] using hq.norm.mul' hq.norm
  have hQ : MemLp Q aa mu := (memLp_const (1 : ℝ)).add hsq
  have hW := (hQ.norm_rpow_div (ENNReal.ofReal (alpha - 1))).ae_eq
    (MeasureTheory.ae_of_all mu fun z => show ‖Q z‖ ^ (ENNReal.ofReal (alpha - 1)).toReal =
        Q z ^ (alpha - 1) by
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr ha), Real.norm_eq_abs,
        abs_of_nonneg (by dsimp [Q]; positivity)])
  have hH := hQ.norm_rpow_div aa
  have haa : aa / aa = 1 := ENNReal.div_self
    (ENNReal.ofReal_pos.mpr ha0).ne' ENNReal.ofReal_ne_top
  rw [haa] at hH
  refine ⟨hW, memLp_one_iff_integrable.mp (hH.ae_eq ?_)⟩
  exact MeasureTheory.ae_of_all mu fun z => by
    simp only [aa, ENNReal.toReal_ofReal ha0.le, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ Q z by dsimp [Q]; positivity)]
    rfl
theorem gnq (S : aRJ g b alpha f V center R) (ha : 1 ≤ alpha)
    {r : ℝ} (hrR : r ≤ R) (a : Fin n)
    {phi : aW → ℝ} (jw : Qz ℝ ∞ phi) (hc : HasCompactSupport phi)
    (hs : tsupport phi ⊆ Metric.ball center r) :
    (∫ x, ∑ i : Fin 2, (Metric.ball center r).indicator (S.asX a i) x *
      fderiv ℝ phi x (EuclideanSpace.single i 1)) =
      ∫ x, (Metric.ball center r).indicator (S.bHV a) x * phi x := by
  classical
  have hsub := Metric.ball_subset_ball (x := center) hrR
  have heq := S.gnp ha a jw hc (hs.trans hsub)
  have hD (x : aW) (hx : x ∉ Metric.ball center r) (i : Fin 2) :
      fderiv ℝ phi x (EuclideanSpace.single i 1) = 0 :=
    image_eq_zero_of_notMem_tsupport
      (f := fun y => fderiv ℝ phi y (EuclideanSpace.single i 1))
      (fun h => hx (hs (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1) h)))
  have hp (x : aW) (hx : x ∉ Metric.ball center r) : phi x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub
      (fun x hx => by simp only [hD x hx.2, mul_zero, Finset.sum_const_zero]),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball hsub
      (fun x hx => by rw [hp x hx.2, mul_zero])] at heq
  have hleft : (fun x => ∑ i : Fin 2,
      (Metric.ball center r).indicator (S.asX a i) x *
        fderiv ℝ phi x (EuclideanSpace.single i 1)) =
      (Metric.ball center r).indicator (fun x => ∑ i : Fin 2,
        S.asX a i x * fderiv ℝ phi x (EuclideanSpace.single i 1)) := by
    funext x
    by_cases hx : x ∈ Metric.ball center r <;> simp [hx]
  have hright : (fun x => (Metric.ball center r).indicator (S.bHV a) x * phi x) =
      (Metric.ball center r).indicator (fun x => S.bHV a x * phi x) := by
    funext x
    by_cases hx : x ∈ Metric.ball center r <;> simp [hx]
  rw [hleft, hright, integral_indicator measurableSet_ball, integral_indicator measurableSet_ball]
  exact heq
end PoincareMT.q6.aRJ
end
end
section
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology Bundle BoundedContinuousFunction
noncomputable section
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
namespace q6
def bu3 {E : Type*} [Qj E] [Qp ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) : (E × E) →L[ℝ] (E × E) →L[ℝ] ℝ :=
  B.bilinearComp (ContinuousLinearMap.fst ℝ E E) (ContinuousLinearMap.fst ℝ E E) +
    B.bilinearComp (ContinuousLinearMap.snd ℝ E E) (ContinuousLinearMap.snd ℝ E E)
theorem gnl {E : Type*} [Qj E] [Qp ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hB : ∀ v, a * ‖v‖ ^ 2 ≤ B v v) (v : E × E) :
    a * ‖v‖ ^ 2 ≤ bu3 B v v := by
  change a * ‖v‖ ^ 2 ≤ B v.1 v.1 + B v.2 v.2
  have h1 := hB v.1
  have h2 := hB v.2
  rw [Prod.norm_def]
  rcases le_total ‖v.1‖ ‖v.2‖ with h | h
  · rw [max_eq_right h]
    linarith [mul_nonneg ha (sq_nonneg ‖v.1‖)]
  · rw [max_eq_left h]
    linarith [mul_nonneg ha (sq_nonneg ‖v.2‖)]
theorem sR1 {E : Type*} [Qj E] [Qp ℝ E]
    (B A : E →L[ℝ] E →L[ℝ] ℝ) :
    ‖bu3 B - bu3 A‖ ≤ 2 * ‖B - A‖ := by
  apply (bu3 B - bu3 A).opNorm_le_bound₂ (by positivity)
  intro v w
  have heq : (bu3 B - bu3 A) v w =
      (B - A) v.1 w.1 + (B - A) v.2 w.2 := by
    change (B v.1 w.1 + B v.2 w.2) - (A v.1 w.1 + A v.2 w.2) = _
    simp only [sub_apply]
    ring
  rw [heq]
  have h1 := ((B - A).le_opNorm₂ v.1 w.1).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg (B - A)))
      (norm_fst_le w) (norm_nonneg w.1) (mul_nonneg (norm_nonneg (B - A)) (norm_nonneg v)))
  have h2 := ((B - A).le_opNorm₂ v.2 w.2).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg (B - A)))
      (norm_snd_le w) (norm_nonneg w.2) (mul_nonneg (norm_nonneg (B - A)) (norm_nonneg v)))
  exact (norm_add_le _ _).trans (by linarith)
theorem nVP {E : Type*}
    [Qj E] [Qp ℝ E] [FiniteDimensional ℝ E] :
    Qk (bu3 (E := E)) := by
  apply continuous_clm_apply.mpr
  intro v
  apply continuous_clm_apply.mpr
  intro w
  change Continuous (fun B : E →L[ℝ] E →L[ℝ] ℝ => B v.1 w.1 + B v.2 w.2)
  exact ((continuous_id.clm_apply continuous_const).clm_apply continuous_const).add
    ((continuous_id.clm_apply continuous_const).clm_apply continuous_const)
theorem nVQ {E : Type*} [Qj E] [Qp ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) : ‖bu3 B‖ ≤ 2 * ‖B‖ := by
  apply (bu3 B).opNorm_le_bound₂ (by positivity)
  intro v w
  change ‖B v.1 w.1 + B v.2 w.2‖ ≤ _
  have h1 := (B.le_opNorm₂ v.1 w.1).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg B))
      (norm_fst_le w) (norm_nonneg w.1) (mul_nonneg (norm_nonneg B) (norm_nonneg v)))
  have h2 := (B.le_opNorm₂ v.2 w.2).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg B))
      (norm_snd_le w) (norm_nonneg w.2) (mul_nonneg (norm_nonneg B) (norm_nonneg v)))
  exact (norm_add_le _ _).trans (by linarith)
theorem sR2 {E : Type*} [Qj E] [Qp ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v, 0 ≤ B v v)
    {c alpha : ℝ} (hc : 0 ≤ c) (ha : 1 ≤ alpha) (v w : E) :
    a8K B c alpha ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w) +
        (B (v - w) (v - w) / 4) ^ alpha ≤
      (a8K B c alpha v + a8K B c alpha w) / 2 := by
  let m := (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w
  have hid : c + B m m + B (v - w) (v - w) / 4 =
      (1 / 2 : ℝ) * (c + B v v) + (1 / 2 : ℝ) * (c + B w w) := by
    dsimp only [m]
    simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  have hsplit := Real.add_rpow_le_rpow_add (add_nonneg hc (hB m))
    (div_nonneg (hB (v - w)) (by norm_num : 0 ≤ (4 : ℝ))) ha
  rw [hid] at hsplit
  have hconv := (convexOn_rpow ha).2 (add_nonneg hc (hB v))
    (add_nonneg hc (hB w)) (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  dsimp only [a8K]
  dsimp only [smul_eq_mul] at hconv
  exact hsplit.trans (by linarith)
theorem sR3 {E : Type*} [Qj E] [Qp ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v, 0 ≤ B v v)
    {c alpha t : ℝ} (hc : 0 ≤ c) (ha : 1 ≤ alpha)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) (v w : E) :
    a8K B c alpha ((1 - t) • v + t • w) +
        a8K B c alpha ((1 - t) • w + t • v) +
        4 * t * (B (v - w) (v - w) / 4) ^ alpha ≤
      a8K B c alpha v + a8K B c alpha w := by
  let m := (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w
  have hconv := nVj B hB hc ha
  have hvm : (1 - 2 * t) • v + (2 * t) • m = (1 - t) • v + t • w := by
    dsimp only [m]
    module
  have hwm : (1 - 2 * t) • w + (2 * t) • m = (1 - t) • w + t • v := by
    dsimp only [m]
    module
  have h1 := hconv.2 (mem_univ v) (mem_univ m)
    (by linarith : 0 ≤ 1 - 2 * t) (by positivity : 0 ≤ 2 * t) (by ring)
  have h2 := hconv.2 (mem_univ w) (mem_univ m)
    (by linarith : 0 ≤ 1 - 2 * t) (by positivity : 0 ≤ 2 * t) (by ring)
  rw [hvm] at h1
  rw [hwm] at h2
  have hg := mul_le_mul_of_nonneg_left (sR2 B hB hc ha v w)
    (show 0 ≤ 4 * t by positivity)
  dsimp only [smul_eq_mul] at h1 h2
  change _ + _ + _ ≤ _
  dsimp only [m] at h1 h2
  nlinarith
theorem sR4 {E : Type*} [Qj E] [Qp ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v, 0 ≤ B v v)
    {c alpha t : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ alpha) (ht : 1 ≤ t) (v : E) :
    a8K B c alpha (t • v) ≤
      t ^ (2 * alpha) * a8K B c alpha v := by
  have ht0 : 0 ≤ t := by linarith
  have afR : c + B (t • v) (t • v) ≤ t ^ 2 * (c + B v v) := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg hc (show 0 ≤ t ^ 2 - 1 by nlinarith)]
  calc
    _ ≤ (t ^ 2 * (c + B v v)) ^ alpha :=
      Real.rpow_le_rpow (add_nonneg hc (hB _)) afR ha
    _ = _ := by
      rw [Real.mul_rpow (sq_nonneg t) (add_nonneg hc (hB v)),
        ← Real.rpow_natCast, ← Real.rpow_mul ht0]
      rfl
theorem nVR {E : Type*} [Qj E] [Qp ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : ∀ v, 0 ≤ B v v)
    {c alpha s : ℝ} (hc : 0 ≤ c) (ha : 1 ≤ alpha) (hs : 0 < s) (v w : E) :
    a8K B c alpha (v + w) ≤
      (1 + s) ^ (2 * alpha) * (a8K B c alpha v +
        s * a8K B c alpha (s⁻¹ • w)) := by
  have hsp : 0 < 1 + s := by linarith
  have heq : (1 + s) • ((1 / (1 + s)) • v +
      (s / (1 + s)) • (s⁻¹ • w)) = v + w := by
    simp only [smul_add, smul_smul]
    field_simp
    simp only [one_smul]
  have hcv := (nVj B hB hc ha).2
    (mem_univ v) (mem_univ (s⁻¹ • w))
    (by positivity : 0 ≤ 1 / (1 + s)) (by positivity : 0 ≤ s / (1 + s))
    (by field_simp : 1 / (1 + s) + s / (1 + s) = 1)
  have sR5 : 1 / (1 + s) ≤ 1 := (div_le_one hsp).mpr (by linarith)
  have sR6 : s / (1 + s) ≤ s := by
    apply (div_le_iff₀ hsp).mpr
    nlinarith [sq_nonneg s]
  have hv0 : 0 ≤ a8K B c alpha v :=
    Real.rpow_nonneg (add_nonneg hc (hB v)) _
  have hw0 : 0 ≤ a8K B c alpha (s⁻¹ • w) :=
    Real.rpow_nonneg (add_nonneg hc (hB _)) _
  have fEu : a8K B c alpha
      ((1 / (1 + s)) • v + (s / (1 + s)) • (s⁻¹ • w)) ≤
        a8K B c alpha v +
          s * a8K B c alpha (s⁻¹ • w) := by
    exact hcv.trans (add_le_add
      (by simpa only [smul_eq_mul, one_mul] using mul_le_mul_of_nonneg_right sR5 hv0)
      (mul_le_mul_of_nonneg_right sR6 hw0))
  rw [← heq]
  exact (sR4 B hB hc (by linarith) (by linarith) _).trans
    (mul_le_mul_of_nonneg_left fEu (Real.rpow_nonneg hsp.le _))
theorem sR7
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B A₁ A₂ C₁ C₂ : E →L[ℝ] E →L[ℝ] ℝ)
    {c alpha a d s t K : ℝ} (hc : 0 ≤ c) (ha : 1 ≤ alpha)
    (ha0 : 0 < a) (hd : 0 ≤ d) (hs : 0 < s) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2)
    (hB : ∀ v, a * ‖v‖ ^ 2 ≤ B v v)
    (hA₁ : ∀ v, a * ‖v‖ ^ 2 ≤ A₁ v v)
    (hA₂ : ∀ v, a * ‖v‖ ^ 2 ≤ A₂ v v)
    (hC₁ : ∀ v, 0 ≤ C₁ v v) (hC₂ : ∀ v, 0 ≤ C₂ v v)
    (kMM : ‖B - A₁‖ ≤ d) (kMN : ‖B - A₂‖ ≤ d)
    (kMO : ‖C₁ - B‖ ≤ d) (kMP : ‖C₂ - B‖ ≤ d)
    (v w q : E) (hq : a8K B c alpha (s⁻¹ • q) ≤ K) :
    let T := (1 + d / a) ^ alpha
    let S := (1 + s) ^ (2 * alpha)
    a8K C₁ c alpha ((1 - t) • v + t • w + q) +
        a8K C₂ c alpha ((1 - t) • w + t • v - q) +
        T * S * (4 * t * (B (v - w) (v - w) / 4) ^ alpha) ≤
      T ^ 2 * S * (a8K A₁ c alpha v +
        a8K A₂ c alpha w) + 2 * T * S * s * K := by
  let T := (1 + d / a) ^ alpha
  let S := (1 + s) ^ (2 * alpha)
  have hT : 0 ≤ T := Real.rpow_nonneg (by positivity) _
  have hS : 0 ≤ S := Real.rpow_nonneg (by positivity) _
  have hBn (x : E) : 0 ≤ B x x := (mul_nonneg ha0.le (sq_nonneg _)).trans (hB x)
  have he1 := nVR B hBn hc ha hs ((1 - t) • v + t • w) q
  have he2 := nVR B hBn hc ha hs ((1 - t) • w + t • v) (-q)
  have hneg : a8K B c alpha (s⁻¹ • -q) =
      a8K B c alpha (s⁻¹ • q) := by
    simp only [smul_neg, a8K, map_neg, neg_apply, neg_neg]
  rw [hneg, ← sub_eq_add_neg] at he2
  have hc1 := jie C₁ B ha0 kMO hc
    (show 0 ≤ alpha by linarith) hC₁ hB ((1 - t) • v + t • w + q)
  have hc2 := jie C₂ B ha0 kMP hc
    (show 0 ≤ alpha by linarith) hC₂ hB ((1 - t) • w + t • v - q)
  have hh1 := hc1.trans (mul_le_mul_of_nonneg_left he1 hT)
  have hh2 := hc2.trans (mul_le_mul_of_nonneg_left he2 hT)
  have hg := mul_le_mul_of_nonneg_left (sR3 B hBn hc ha ht ht' v w)
    (mul_nonneg hT hS)
  have dxR := jie B A₁ ha0 kMM hc
    (show 0 ≤ alpha by linarith) hBn hA₁ v
  have fEv := jie B A₂ ha0 kMN hc
    (show 0 ≤ alpha by linarith) hBn hA₂ w
  have hbase := mul_le_mul_of_nonneg_left (add_le_add dxR fEv) (mul_nonneg hT hS)
  have zL := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2 * T * S * s by positivity)
  change _ ≤ _
  change _ ≤ T * (S * _) at hh1 hh2
  change _ ≤ T * S * (T * _ + T * _) at hbase
  nlinarith
theorem sR8
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B A₁ A₂ C₁ C₂ : E →L[ℝ] E →L[ℝ] ℝ)
    {c alpha a d s t C D r L : ℝ} (hc : c ∈ Icc 0 1) (ha : 1 ≤ alpha)
    (ha0 : 0 < a) (hd : 0 ≤ d) (hs : 0 < s) (ht : t ∈ Icc 0 (1 / 2))
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 1 ≤ r) (hL : r ≤ L)
    (hB : ∀ v, a * ‖v‖ ^ 2 ≤ B v v)
    (hA₁ : ∀ v, a * ‖v‖ ^ 2 ≤ A₁ v v)
    (hA₂ : ∀ v, a * ‖v‖ ^ 2 ≤ A₂ v v)
    (hC₁ : ∀ v, 0 ≤ C₁ v v) (hC₂ : ∀ v, 0 ≤ C₂ v v)
    (kMM : ‖B - A₁‖ ≤ d) (kMN : ‖B - A₂‖ ≤ d)
    (kMO : ‖C₁ - B‖ ≤ d) (kMP : ‖C₂ - B‖ ≤ d)
    (hBn : ‖B‖ ≤ C) (v w q : E) (hq : ‖q‖ ≤ s * D) :
    let T := (1 + d / a) ^ alpha
    let S := (1 + s) ^ (2 * alpha)
    r * a8K C₁ c alpha ((1 - t) • v + t • w + q) +
        r * a8K C₂ c alpha ((1 - t) • w + t • v - q) +
        (a / 4) ^ alpha * t * ‖v - w‖ ^ (2 * alpha) ≤
      T ^ 2 * S * (r * a8K A₁ c alpha v +
        r * a8K A₂ c alpha w) +
          2 * T * S * s * (1 + C * D ^ 2) ^ alpha * L := by
  let T := (1 + d / a) ^ alpha
  let S := (1 + s) ^ (2 * alpha)
  have hT : 1 ≤ T := Real.one_le_rpow
    (by have := div_nonneg hd ha0.le; linarith) (by linarith)
  have hS : 1 ≤ S := Real.one_le_rpow (by linarith) (by linarith)
  have hq' : ‖s⁻¹ • q‖ ≤ D := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    calc
      _ ≤ s⁻¹ * (s * D) := mul_le_mul_of_nonneg_left hq (inv_nonneg.mpr hs.le)
      _ = D := by rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have hbq : B (s⁻¹ • q) (s⁻¹ • q) ≤ C * D ^ 2 := by
    calc
      _ ≤ ‖B (s⁻¹ • q) (s⁻¹ • q)‖ := le_abs_self _
      _ ≤ ‖B‖ * ‖s⁻¹ • q‖ * ‖s⁻¹ • q‖ := B.le_opNorm₂ _ _
      _ = ‖B‖ * ‖s⁻¹ • q‖ ^ 2 := by ring
      _ ≤ C * D ^ 2 := mul_le_mul hBn ((sq_le_sq₀ (norm_nonneg _) hD).mpr hq')
        (sq_nonneg _) hC
  have kMQ : a8K B c alpha (s⁻¹ • q) ≤ (1 + C * D ^ 2) ^ alpha :=
    Real.rpow_le_rpow (add_nonneg hc.1 ((mul_nonneg ha0.le (sq_nonneg _)).trans (hB _)))
      (by linarith [hc.2]) (by linarith)
  have hp : (a / 4) ^ alpha * ‖v - w‖ ^ (2 * alpha) ≤
      (B (v - w) (v - w) / 4) ^ alpha := by
    rw [Real.rpow_mul (norm_nonneg _), Real.rpow_two,
      ← Real.mul_rpow (by positivity) (sq_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) (by have := hB (v - w); nlinarith) (by linarith)
  have hTS : 1 ≤ T * S := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ T - 1) (by linarith : 0 ≤ S - 1)]
  have xg : 1 ≤ r * T * S * 4 := by
    have h := mul_le_mul_of_nonneg_right hr (by linarith : 0 ≤ T * S)
    nlinarith
  have hg : (a / 4) ^ alpha * t * ‖v - w‖ ^ (2 * alpha) ≤
      r * (T * S * (4 * t * (B (v - w) (v - w) / 4) ^ alpha)) := by
    have hn : 0 ≤ t * (B (v - w) (v - w) / 4) ^ alpha :=
      mul_nonneg ht.1 (Real.rpow_nonneg (by
        have := hB (v - w); have := mul_nonneg ha0.le (sq_nonneg ‖v - w‖); linarith) _)
    have h1 := mul_le_mul_of_nonneg_left hp ht.1
    have h2 := mul_le_mul_of_nonneg_right xg hn
    nlinarith
  have hbase := mul_le_mul_of_nonneg_left
    (sR7 B A₁ A₂ C₁ C₂ hc.1 ha ha0 hd hs ht.1 ht.2
      hB hA₁ hA₂ hC₁ hC₂ kMM kMN kMO kMP v w q kMQ) (by linarith : 0 ≤ r)
  have zL := mul_le_mul_of_nonneg_right hL
    (show 0 ≤ 2 * T * S * s * (1 + C * D ^ 2) ^ alpha by positivity)
  change r * (_ + _ + T * S * _) ≤ r * (T ^ 2 * S * _ + _) at hbase
  change _ ≤ _
  nlinarith only [hbase, hg, zL]
open scoped ENNReal in
theorem nVS
    {X F : Type*} [Qh X] {mu : Measure X}
    [Qj F] [Qp ℝ F]
    {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C)
    {u : ℕ → Lp F 2 mu} {v : Lp F 2 mu}
    (hw : ∀ L : StrongDual ℝ (Lp F 2 mu),
      Tendsto (fun j => L (u j)) atTop (𝓝 (L v)))
    (hb : ∀ j, (∫⁻ x, ENNReal.ofReal (‖u j x‖ ^ p) ∂mu) ≤ ENNReal.ofReal C) :
    MemLp (fun x => v x) (ENNReal.ofReal p) mu ∧ (∫ x, ‖v x‖ ^ p ∂mu) ≤ C := by
  let : Qh F := borel F
  let : Qi F := ⟨rfl⟩
  have hp0 : 0 < p := by linarith
  have hcont : Qk (fun a : F => ‖a‖ ^ p) :=
    (Real.continuous_rpow_const hp0.le).comp continuous_norm
  have hconv : ConvexOn ℝ univ (fun a : F => ‖a‖ ^ p) := by
    refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
    have hn : ‖s • a + t • b‖ ≤ s * ‖a‖ + t * ‖b‖ := by
      simpa only [norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
        using norm_add_le (s • a) (t • b)
    exact (Real.rpow_le_rpow (norm_nonneg _) hn hp0.le).trans
      ((convexOn_rpow hp).2 (norm_nonneg a) (norm_nonneg b) hs ht hst)
  have hbound : (∫⁻ x, ENNReal.ofReal (‖v x‖ ^ p) ∂mu) ≤ ENNReal.ofReal C :=
    sQe (fun (_ : X) (a : F) => ‖a‖ ^ p)
      (hcont.measurable.comp measurable_snd) (fun _ => hcont) (fun _ => hconv)
      hw (Eventually.of_forall hb)
  have hi : Integrable (fun x => ‖v x‖ ^ p) mu := by
    refine ⟨hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v), ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using
      hbound.trans_lt (ENNReal.ofReal_lt_top : ENNReal.ofReal C < ⊤)
  refine ⟨?_, ?_⟩
  · apply (integrable_norm_rpow_iff (Lp.aestronglyMeasurable v)
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hp0.le] using hi
  · apply (ENNReal.ofReal_le_ofReal_iff hC).mp
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg (v x)) _)]
    exact hbound
open scoped ENNReal in
theorem sR9
    {X F : Type*} [Qh X] {mu : Measure X}
    [Qj F] [Qp ℝ F]
    {p : ℝ} (hp : 1 ≤ p) {u : ℕ → Lp F 2 mu} {v : Lp F 2 mu}
    {k : ℕ → ℕ} (hk : StrictMono k)
    (hw : ∀ L : StrongDual ℝ (Lp F 2 mu),
      Tendsto (fun j => L (u (k j))) atTop (𝓝 (L v)))
    (dM2 : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      (∫⁻ x, ENNReal.ofReal (‖(u j - u k) x‖ ^ p) ∂mu) ≤ ENNReal.ofReal ε) :
    Tendsto (fun j => eLpNorm (fun x => (u j - v) x) (ENNReal.ofReal p) mu)
      atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  let I : ℕ → ℝ≥0∞ := fun j => ∫⁻ x, ENNReal.ofReal (‖(u j - v) x‖ ^ p) ∂mu
  have hI : Tendsto I atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨r, hr0, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    obtain ⟨N, hN⟩ := dM2 r (ENNReal.ofReal_pos.mp hr)
    filter_upwards [eventually_ge_atTop N] with j hj
    have aaj (L : StrongDual ℝ (Lp F 2 mu)) :
        Tendsto (fun l => L (u j - u (k (l + N)))) atTop (𝓝 (L (u j - v))) := by
      simp only [map_sub]
      exact tendsto_const_nhds.sub ((hw L).comp (tendsto_add_atTop_nat N))
    obtain ⟨hmem, hbound⟩ := nVS hp hr0 aaj
      (fun l => hN j hj (k (l + N)) ((Nat.le_add_left _ _).trans (hk.id_le _)))
    have hint : Integrable (fun x => ‖(u j - v) x‖ ^ p) mu := by
      have h := (integrable_norm_rpow_iff hmem.1 (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top).mpr hmem
      simpa only [ENNReal.toReal_ofReal hp0.le] using h
    change (∫⁻ x, ENNReal.ofReal (‖(u j - v) x‖ ^ p) ∂mu) ≤ ε
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg ((u j - v) x)) p)]
    exact (ENNReal.ofReal_le_ofReal hbound).trans hrε.le
  have hpow := hI.ennrpow_const (1 / p)
  have heq (j : ℕ) : eLpNorm (fun x => (u j - v) x) (ENNReal.ofReal p) mu = I j ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
    congr 1
    apply lintegral_congr
    intro x
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  simpa only [← heq, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)] using hpow
end q6
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem sKK (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Ql (𝓡 2) (𝓡 n) ∞ f) :
    Qk (fun alpha : ℝ => aMi g alpha f) := by
  have hb : Qk (fun q : ℝ × aZ =>
      1 + 2 * aPv g f q.2) :=
    continuous_const.add (continuous_const.mul
      ((e9X g f hf).continuous.comp continuous_snd))
  have hc : Qk (fun q : ℝ × aZ =>
      (1 + 2 * aPv g f q.2) ^ q.1) :=
    hb.rpow continuous_fst (fun q => Or.inl (by
      have := e96 g f q.2
      positivity))
  simpa only [aMi, Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous
      (f := fun alpha p => (1 + 2 * aPv g f p) ^ alpha)
      (μ := auC.e6) hc (s := univ) isCompact_univ)
theorem sKL (g : RiemannianMetric n M)
    (f : aZ → M) (hf : Ql (𝓡 2) (𝓡 n) ∞ f)
    {alpha : ℕ → ℝ} (ha : Tendsto alpha atTop (𝓝 1)) :
    Tendsto (fun j => (aMi g (alpha j) f - 4 * Real.pi) / 2)
      atTop (𝓝 (aOV g f)) := by
  have h := (((sKK g f hf).tendsto 1).comp ha).sub_const
    (4 * Real.pi)
  have h' := h.div_const 2
  rw [kLi g f hf] at h'
  have heq : (4 * Real.pi + 2 * aOV g f - 4 * Real.pi) / 2 =
      aOV g f := by ring
  rw [heq] at h'
  exact h'
theorem sKJ (g : RiemannianMetric n M)
    (alpha : ℕ → ℝ) (f : ℕ → aZ → M)
    (ha : Tendsto alpha atTop (𝓝 1)) (ha1 : ∀ j, 1 ≤ alpha j)
    (hf : ∀ j, ContMDiff (𝓡 2) (𝓡 n) ∞ (f j))
    (hn : ∀ j, ¬ aFp (f j))
    (hmin : ∀ j (h : aZ → M), ContMDiff (𝓡 2) (𝓡 n) ∞ h →
      ¬ aFp h →
      aMi g (alpha j) (f j) ≤ aMi g (alpha j) h) :
    let I := sInf (aOV g ''
      {h | ContMDiff (𝓡 2) (𝓡 n) ∞ h ∧ ¬ aFp h})
    Tendsto (fun j => (aMi g (alpha j) (f j) - 4 * Real.pi) / 2)
      atTop (𝓝 I) ∧
      Tendsto (fun j => aOV g (f j)) atTop (𝓝 I) := by
  let S : Set (aZ → M) :=
    {h | ContMDiff (𝓡 2) (𝓡 n) ∞ h ∧ ¬ aFp h}
  let I := sInf (aOV g '' S)
  let J : ℕ → ℝ := fun j =>
    (aMi g (alpha j) (f j) - 4 * Real.pi) / 2
  change Tendsto J atTop (𝓝 I) ∧
    Tendsto (fun j => aOV g (f j)) atTop (𝓝 I)
  have hS : S.Nonempty := ⟨f 0, hf 0, hn 0⟩
  have hb : BddBelow (aOV g '' S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨h, -, rfl⟩
    exact jhd g h
  have nW (j : ℕ) : I ≤ aOV g (f j) :=
    csInf_le hb ⟨f j, ⟨hf j, hn j⟩, rfl⟩
  have apz (j : ℕ) : aOV g (f j) ≤ J j := by
    have hh := nTz g (ha1 j) (f j) (hf j)
    dsimp only [J]
    linarith
  have hJ : Tendsto J atTop (𝓝 I) := by
    apply tendsto_order.mpr
    constructor
    · intro a haI
      exact Eventually.of_forall fun j => haI.trans_le ((nW j).trans (apz j))
    · intro b hIb
      obtain ⟨r, hr, hrb⟩ := exists_lt_of_csInf_lt (hS.image (aOV g)) hIb
      obtain ⟨h, hh, rfl⟩ := hr
      have ht := sKL g h hh.1 ha
      filter_upwards [ht.eventually (gt_mem_nhds hrb)] with j hj
      have hm := hmin j h hh.1 hh.2
      dsimp only [J]
      linarith
  exact ⟨hJ, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJ nW apz⟩
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
variable {n : ℕ} {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
omit [Qe (𝓡 n) ∞ M] in
theorem sJG {v : ℝ × aZ → M}
    {ε s : ℝ} (hε : 0 < ε) (hs : s ∈ Ioo (-ε) ε)
    (hv : Qf ((𝓘(ℝ, ℝ)).prod (𝓡 2)) (𝓡 n) ∞ v (Ioo (-ε) ε ×ˢ univ))
    (aag : aFp (fun p => v (s, p))) :
    aFp (fun p => v (0, p)) := by
  have hzero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have h0 := (jhc hv hzero).continuous
  have h1 := (jhc hv hs).continuous
  obtain ⟨_, p, hp⟩ := aag
  refine ⟨h0, p, ?_⟩
  exact (q6.sJH hε hs hv.continuousOn h0 h1).trans hp
theorem sJI (g : RiemannianMetric n M)
    (f : aZ → M) (aag : ¬ aFp f)
    (hmin : ∀ h : aZ → M, Ql (𝓡 2) (𝓡 n) 1 h →
      ¬ aFp h → aOV g f ≤ aOV g h) :
    gmw g f := by
  intro ε hε v hv hv0
  have hcenter : (fun p => v (0, p)) = f := funext hv0
  have hd := sIU g hε hv
  have hlocal : IsLocalMin (fun s => aOV g (fun p => v (s, p))) 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Ioo (-ε) ε from ⟨by linarith, hε⟩)]
      with s hs
    rw [hcenter]
    apply hmin (fun p => v (s, p)) ((jhc hv hs).of_le (by simp))
    intro h
    apply aag
    rw [← hcenter]
    exact sJG hε hs hv h
  simpa only [hlocal.deriv_eq_zero] using hd.hasDerivAt
end PoincareMT
end
section
open Set MeasureTheory
open scoped Manifold ContDiff InnerProductSpace
namespace PoincareMT.q6
open aO.Dirichlet
variable {M : Type*} [Qb M] [Qh M] [Qi M]
  [T3Space M] [Qn M] [CompactSpace M]
  [Qd (Qa ℝ (Fin 2)) M] [Qe (𝓡 2) ∞ M]
  {g : RiemannianMetric 2 M}
theorem sOn (D : _root_.PoincareMT.aO g)
    (F : Lp ℝ 2 (g.e6.restrict univ))
    (hF : (∫ x, F x ∂g.e6) = 0) :
    ∃ u : aeI D univ, ∀ v : aeI D univ,
      ⟪u, v⟫_ℝ - ⟪toDomainL2 D univ u, toDomainL2 D univ v⟫_ℝ =
        ⟪F, toDomainL2 D univ v⟫_ℝ := by
  let b := aWc D univ (by norm_num) isOpen_univ (by simpa using isCompact_univ)
  obtain ⟨C, hC, hbound⟩ := sOp D
  let S := amv.multiplier (fun i => (eigenvalue D univ i)⁻¹) C hC hbound
  let U := b.repr.symm (S (b.repr F))
  have hU (i : a5g D univ) :
      b.repr U i = (eigenvalue D univ i)⁻¹ * b.repr F i := by
    simp only [U, LinearIsometryEquiv.apply_symm_apply, S, amv.eIy]
  let u := ceE D univ (U + F)
  have hu : toDomainL2 D univ u = U := by
    change buZ D univ (U + F) = U
    apply b.repr.injective
    ext i
    change b.repr (buZ D univ (U + F)) i = b.repr U i
    rw [jhX, map_add]
    change i.1.1 * (b.repr U i + b.repr F i) = b.repr U i
    rw [hU]
    by_cases hi : eigenvalue D univ i = 0
    · have hz := nUN D F hF i hi
      change b.repr F i = 0 at hz
      simp only [hz, mul_zero, add_zero]
    · calc
        _ = i.1.1 * ((1 + eigenvalue D univ i) *
            ((eigenvalue D univ i)⁻¹ * b.repr F i)) := by
          rw [add_mul, one_mul, ← mul_assoc (eigenvalue D univ i),
            mul_inv_cancel₀ hi, one_mul]
        _ = _ := by rw [← mul_assoc, kL3, one_mul]
  refine ⟨u, fun v => ?_⟩
  rw [hu]
  change ⟪ceE D univ (U + F), v⟫_ℝ - _ = _
  rw [gm4, inner_add_left, add_sub_cancel_left]
end PoincareMT.q6
end
section
noncomputable section
open Set Filter PoincareMT
open scoped Manifold ContDiff Bundle Topology
namespace Poincare.Geometry.Riemannian.akh
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M N : Type*} [Qb M] [Qb N]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  [Qd (Qa ℝ (Fin n)) N] [Qe (𝓡 n) ∞ N]
theorem kIp
    (g : RiemannianMetric n M) (h : RiemannianMetric n N)
    (F : Qg M N)
    (hF : Qf (𝓡 n) (𝓡 n) ∞ F F.source)
    (hFi : Qf (𝓡 n) (𝓡 n) ∞ F.symm F.target)
    (hm : ∀ x ∈ F.source, ∀ v w : Qc (𝓡 n) x,
      g.inner x v w = h.inner (F x)
        (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x w))
    (y : N) (hy : y ∈ F.target) (v w : Qc (𝓡 n) y) :
    h.inner y v w = g.inner (F.symm y)
      (mfderiv (𝓡 n) (𝓡 n) F.symm y v)
      (mfderiv (𝓡 n) (𝓡 n) F.symm y w) := by
  have hd : F.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨hF.mdifferentiableOn (by simp), hFi.mdifferentiableOn (by simp)⟩
  have hid (u : Qc (𝓡 n) y) :
      mfderiv (𝓡 n) (𝓡 n) F (F.symm y)
        (mfderiv (𝓡 n) (𝓡 n) F.symm y u) = u :=
    congrArg (fun L => L u) (hd.comp_symm_deriv hy)
  have hi := hm (F.symm y) (F.map_target hy)
    (mfderiv (𝓡 n) (𝓡 n) F.symm y v)
    (mfderiv (𝓡 n) (𝓡 n) F.symm y w)
  erw [F.right_inv hy] at hi
  exact (hi.trans (congrArg₂ (fun (a b : Qc (𝓡 n) y) => h.inner y a b)
    (hid v) (hid w))).symm
theorem sBE [T2Space M] [CompactSpace M]
    (g : RiemannianMetric n M)
    (hsec : ∀ (x : M) (u v : Qc (𝓡 n) x),
      g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2 ≠ 0 →
        g.abj.oH x u v = 1)
    (q : ajl n) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : M, ∃ F : Qg M (ajl n),
      p ∈ F.source ∧ Metric.ball (F p) r ⊆ F.target ∧
      Qf (𝓡 n) (𝓡 n) ∞ F F.source ∧
      Qf (𝓡 n) (𝓡 n) ∞ F.symm F.target ∧
      ∀ x ∈ F.source, ∀ v w : Qc (𝓡 n) x,
        g.inner x v w = (ady n).inner (F x)
          (mfderiv (𝓡 n) (𝓡 n) F x v) (mfderiv (𝓡 n) (𝓡 n) F x w) := by
  classical
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨1, zero_lt_one, fun p => (hM.false p).elim⟩
  let p₀ : M := Classical.choice hM
  choose F hp _ hF hFi hm using fun p : M => kIq g hsec p q
  have hball (p : M) : ∃ ε : ℝ, 0 < ε ∧ Metric.ball (F p p) (2 * ε) ⊆ (F p).target := by
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
      ((F p).open_target.mem_nhds ((F p).map_source (hp p)))
    refine ⟨δ / 2, half_pos hδ, ?_⟩
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hsub
  choose ε hε kFC using hball
  let V (p : M) := (F p).source ∩ F p ⁻¹' Metric.ball (F p p) (ε p)
  have hV (p : M) : IsOpen (V p) := (F p).isOpen_inter_preimage Metric.isOpen_ball
  have hpV (p : M) : p ∈ V p := ⟨hp p, Metric.mem_ball_self (hε p)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V hV
    (fun p _ => mem_iUnion.mpr ⟨p, hpV p⟩)
  have hsne : s.Nonempty := by
    obtain ⟨p, hp, _⟩ := mem_iUnion₂.mp (hs (mem_univ p₀))
    exact ⟨p, hp⟩
  refine ⟨s.inf' hsne ε, (Finset.lt_inf'_iff hsne).mpr (fun p _ => hε p), ?_⟩
  intro p
  obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.mp (hs (mem_univ p))
  refine ⟨F a, hpa.1, ?_, hF a, hFi a, hm a⟩
  intro z hz
  apply kFC a
  rw [Metric.mem_ball] at hz ⊢
  have iJ : dist (F a p) (F a a) < ε a := hpa.2
  have hr : s.inf' hsne ε ≤ ε a := Finset.inf'_le ε ha
  exact (dist_triangle z (F a p) (F a a)).trans_lt (by linarith)
theorem sBF
    (L : Qa ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] Qa ℝ (Fin (n + 1))) :
    Isometry (av0 L) := by
  intro x y
  change edist (L (x : EuclideanSpace ℝ (Fin (n + 1))))
    (L (y : Qa ℝ (Fin (n + 1)))) = edist _ _
  exact L.isometry.edist_eq _ _
end Poincare.Geometry.Riemannian.akh
end
end
section
noncomputable section
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.RiemannianMetric
theorem sU3
    {M : Type*} [Qb M] [Qn M]
    [Qd (Qa ℝ (Fin 0)) M] [Qe (𝓡 0) ∞ M]
    (g : RiemannianMetric 0 M) (γ : ℝ → M) :
    ¬ ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t| := by
  intro hγ
  let : Subsingleton M := Poincare.g5N M
  have h01 := hγ 0 1
  have h11 := hγ 1 1
  have heq : γ 0 = γ 1 := Subsingleton.elim _ _
  rw [heq] at h01
  norm_num at h11
  rw [h11] at h01
  norm_num at h01
section sU4
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M] [Qn M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
theorem nXf (g : RiemannianMetric n M) {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    NoncompactSpace M := by
  constructor
  intro hcompact
  obtain ⟨R, hR⟩ := hcompact.bddAbove_image (g.gnL hγ).continuousOn
  have hbound := hR (mem_image_of_mem (g.aiH γ) (mem_univ (γ (R + 1))))
  rw [g.faO hγ] at hbound
  linarith
end sU4
private theorem sU5 {F : ℝ → ℝ}
    (hF : ∀ s t : ℝ, |F s - F t| = |s - t|) :
    ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∀ t, F t = F 0 + a * t := by
  have hsq (s t : ℝ) : (F s - F t) ^ 2 = (s - t) ^ 2 := by
    simpa only [sq_abs] using congrArg (fun r : ℝ => r ^ (2 : ℕ)) (hF s t)
  have ha : (F 1 - F 0) ^ 2 = 1 := by simpa using hsq 1 0
  rcases sq_eq_one_iff.mp ha with aeB | aec
  · refine ⟨1, Or.inl rfl, fun t => ?_⟩
    have hzero := hsq t 0
    have hone := hsq t 1
    nlinarith
  · refine ⟨-1, Or.inr rfl, fun t => ?_⟩
    have hzero := hsq t 0
    have hone := hsq t 1
    nlinarith
section sU6
variable {M : Type*} [Qb M] [T3Space M] [Qn M]
  [Qd (Qa ℝ (Fin 1)) M] [Qe (𝓡 1) ∞ M]
theorem sU7
    (g : RiemannianMetric 1 M) (hcomplete : mC g) {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    Ql (𝓡 1) 𝓘(ℝ, ℝ) ∞ (g.aiH γ) ∧ Function.Surjective γ := by
  let : NoncompactSpace M := g.nXf hγ
  obtain ⟨e, he, hi, d7⟩ := g.nXg hcomplete
  have a49 := g.nXh e (he.of_le (by simp))
    (hi.of_le (by simp)) d7
  have hreal (x y : M) : (g.edist x y).toReal = |e x - e y| := by
    rw [← a49, edist_dist, ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq]
  have w8 (s t : ℝ) : |e (γ s) - e (γ t)| = |s - t| := by
    rw [← hreal, hγ, ENNReal.toReal_ofReal (abs_nonneg _)]
  obtain ⟨a, ha, jU⟩ := sU5 w8
  have hb : g.aiH γ = fun x => a * (e x - e (γ 0)) := by
    funext x
    apply tendsto_nhds_unique (g.ckk hγ x)
    apply tendsto_const_nhds.congr'
    rcases ha with rfl | rfl
    · filter_upwards [eventually_ge_atTop (e x - e (γ 0))] with t ht
      dsimp only [aQY]
      rw [hreal, jU t]
      simp only [one_mul]
      rw [abs_of_nonneg (by linarith : 0 ≤ e (γ 0) + t - e x)]
      ring
    · filter_upwards [eventually_ge_atTop (e (γ 0) - e x)] with t ht
      dsimp only [aQY]
      rw [hreal, jU t]
      simp only [neg_one_mul]
      rw [abs_of_nonpos (by linarith : e (γ 0) + -t - e x ≤ 0)]
      ring
  refine ⟨?_, ?_⟩
  · rw [hb]
    exact contMDiff_const.mul (he.sub contMDiff_const)
  · intro x
    refine ⟨a * (e x - e (γ 0)), e.injective ?_⟩
    rw [jU]
    rcases ha with rfl | rfl <;> ring
theorem sU8
    (g : RiemannianMetric 1 M) (D : aO g)
    (hcomplete : mC g) {γ : ℝ → M}
    (hγ : ∀ s t : ℝ, g.edist (γ s) (γ t) = ENNReal.ofReal |s - t|) :
    Ql (𝓡 1) 𝓘(ℝ, ℝ) ∞ (g.aiH γ) ∧
      (∀ x, g.aiH (fun t => γ (-t)) x = -g.aiH γ x) ∧
      (∀ s, g.aiH γ (γ s) = s) ∧
      (∀ x, D.laplacian (g.aiH γ) x = 0) ∧
      (∀ x, g.inner x (D.gradient (g.aiH γ) x)
        (D.gradient (g.aiH γ) x) = 1) ∧
      (∀ x (v w : Qc (𝓡 1) x), D.k8 (g.aiH γ) x v w = 0) := by
  obtain ⟨hf, hsurj⟩ := g.sU7 hcomplete hγ
  have hunit (x : M) : g.inner x (D.gradient (g.aiH γ) x)
      (D.gradient (g.aiH γ) x) = 1 := by
    apply D.nXe
      hf (g.gnM hγ)
    intro r hr
    exact g.nXi hcomplete hγ x hr
  refine ⟨hf, ?_, g.faO hγ,
    D.nXj hf hunit, hunit,
    D.nXk hf hunit⟩
  intro x
  obtain ⟨s, rfl⟩ := hsurj x
  rw [g.faO hγ]
  simpa only [neg_neg] using
    g.faO (g.eoa hγ) (-s)
end sU6
end PoincareMT.RiemannianMetric
end
end
section
open Set TopologicalSpace
open Poincare.Geometry.Manifold.ahV
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
theorem sWp
    {k : ℕ} {P : Type*} [Qb P]
    [Qd (Qa ℝ (Fin k)) P] [Qe (𝓡 k) ∞ P]
    {metric : RiemannianMetric k P} (D : aO metric) (p : P)
    (hp : 0 < D.aF p) :
    ∃ u v w z : Qc (𝓡 k) p, D.jW p u v w z ≠ 0 := by
  by_contra hn
  push_neg at hn
  have hs : D.aF p = 0 := by
    simp only [aO.aF, aO.e4, hn, Finset.sum_const_zero]
  linarith
variable {n : ℕ} {M : Type*} [Qb M] [T3Space M]
  [Qd (Qa ℝ (Fin (n + 1))) M]
  [Qe (𝓡 (n + 1)) ∞ M] {g : RiemannianMetric (n + 1) M}
theorem dNc [ConnectedSpace M]
    {D : aO g} {f : M → ℝ} (hc : mC g)
    (hf : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f)
    (hu : aJ6 D f) (hz : aIC D f) :
    letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    letI := ahu hf (⊤ : Opens M)
      (fun x _ => awM hu x) n 0
    letI := alx hf (⊤ : Opens M)
      (fun x _ => awM hu x) n 0
    let h := arI hf (⊤ : Opens M)
      (fun x _ => awM hu x) 0 g
    let Dh := h.abj
    Nonempty (aty f) ∧ ConnectedSpace (aty f) ∧ mC h ∧
    ∃ Φ : ℝ → M → M,
      ∃ e : (aty f × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ M,
        (∀ x, Φ 0 x = x) ∧
        (∀ x, IsMIntegralCurve (fun t => Φ t x) (D.gradient f)) ∧
        (∀ z, e z = Φ z.2 (aFs f z.1)) ∧
        (∀ z, f (e z) = z.2) ∧
        (∀ (z : aty f × ℝ) (v w : TangentSpace ((𝓡 n).prod 𝓘(ℝ, ℝ)) z),
          g.inner (e z) (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) e z v)
            (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) e z w) =
              h.inner z.1 v.1 w.1 + v.2 * w.2) ∧
        (∀ p, Dh.aF (e.symm p).1 = D.aF p) ∧
        (∀ p, Dh.iQ (e.symm p).1 = D.iQ p) ∧
        ((∀ p, D.aaO p) → ∀ y, Dh.aaO y) ∧
        (∀ K : ℝ, (∀ p, D.iQ p ≤ K) → ∀ y, Dh.iQ y ≤ K) ∧
        (∀ p, 0 < D.aF p → 0 < Dh.aF (e.symm p).1) ∧
        (∀ p, 0 < D.aF p →
          ∃ u v w z : TangentSpace (𝓡 n) (e.symm p).1,
            Dh.jW (e.symm p).1 u v w z ≠ 0) := by
  let : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let hreg := fun x (_ : x ∈ (⊤ : Opens M)) => awM hu x
  let := ahu hf (⊤ : Opens M) hreg n 0
  let := alx hf (⊤ : Opens M) hreg n 0
  let h := arI hf (⊤ : Opens M) hreg 0 g
  let Dh := h.abj
  obtain ⟨hne, hconn, hcomplete, Φ, e, h0, hΦ, hs, he, hfe, hm, ht, oW⟩ :=
    g97 hc hf hu hz
  have xg := eI1 hf hu hz
  have hFs (t : ℝ) : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (Φ t) :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  have d7 (t : ℝ) (x : M) (u v : TangentSpace (𝓡 (n + 1)) x) :
      g.inner x u v = g.inner (Φ t x)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (Φ t) x u)
        (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (Φ t) x v) :=
    (nXF hf hz hs hΦ h0 t x u v).symm
  have hscalar (p : M) : Dh.aF (e.symm p).1 = D.aF p := by
    rw [(xg (e.symm p).1).2.2.2.1, oW]
    exact (D.av9 D isOpen_univ (hFs (-f p)).contMDiffOn
      (fun x _ => d7 (-f p) x) (mem_univ p)).symm
  have hnorm (p : M) : Dh.iQ (e.symm p).1 = D.iQ p := by
    rw [(xg (e.symm p).1).2.2.2.2.1, oW]
    exact (D.bj7 D isOpen_univ (hFs (-f p)).contMDiffOn
      (fun x _ => d7 (-f p) x) (mem_univ p)).symm
  refine ⟨hne, hconn, hcomplete, Φ, e, h0, hΦ, he, hfe, hm, hscalar, hnorm, ?_, ?_, ?_, ?_⟩
  · intro hnonneg y
    exact (xg y).2.2.2.2.2 (hnonneg _)
  · intro K hbound y
    rw [(xg y).2.2.2.2.1]
    exact hbound _
  · intro p hp
    rw [hscalar]
    exact hp
  · intro p hp
    apply sWp Dh
    rw [hscalar]
    exact hp
end PoincareMT.RiemannianMetric
end
section
open Set Poincare.EuclideanSpace
open scoped Manifold ContDiff Bundle
namespace PoincareMT.RiemannianMetric
variable {n : ℕ} {N M : Type*} [Qb N] [Qb M]
  [Qd (Qa ℝ (Fin n)) N]
  [Qd (Qa ℝ (Fin (n + 1))) M]
noncomputable def ceN
    (e : (N × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ M)
    (c : Qg (Qa ℝ (Fin n)) N) :
    Qg (Qa ℝ (Fin (n + 1))) M :=
  let H := (eGU n).symm.toHomeomorph.trans (Homeomorph.prodComm _ _)
  (H.toOpenPartialHomeomorph.trans (c.prod (OpenPartialHomeomorph.refl ℝ))).trans
    e.toHomeomorph.toOpenPartialHomeomorph
@[simp] theorem aeY7
    (e : (N × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ M)
    (c : Qg (Qa ℝ (Fin n)) N)
    (x : Qa ℝ (Fin (n + 1))) :
    ceN e c x = e (c (aYw x), x 0) := rfl
@[simp] theorem aeY8
    (e : (N × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ M)
    (c : Qg (Qa ℝ (Fin n)) N) (x : M) :
    (ceN e c).symm x =
      aJs (e.symm x).2 (c.symm (e.symm x).1) := rfl
@[simp] theorem sWD
    (e : (N × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ M)
    (c : Qg (Qa ℝ (Fin n)) N) :
    (ceN e c).source = aYw ⁻¹' c.source := by
  ext x
  simp [ceN]
@[simp] theorem sWE
    (e : (N × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ M)
    (c : Qg (Qa ℝ (Fin n)) N) :
    (ceN e c).target = e '' (c.target ×ˢ (univ : Set ℝ)) := by
  ext x
  simp only [ceN, OpenPartialHomeomorph.trans_target,
    Homeomorph.toOpenPartialHomeomorph_target, univ_inter,
    OpenPartialHomeomorph.prod_target, OpenPartialHomeomorph.refl_target,
    preimage_univ, inter_univ, mem_preimage]
  change (e.symm x).1 ∈ c.target ∧ (e.symm x).2 ∈ (univ : Set ℝ) ↔ _
  constructor
  · intro hx
    exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
  · rintro ⟨z, hz, rfl⟩
    simpa using hz
theorem nXR
    (e : (N × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ M)
    (c : Qg (Qa ℝ (Fin n)) N)
    (hc : Qf (𝓡 n) (𝓡 n) ∞ c c.source) :
    Qf (𝓡 (n + 1)) (𝓡 (n + 1)) ∞
      (ceN e c) (ceN e c).source := by
  intro x hx
  have hx' : aYw x ∈ c.source := by simpa using hx
  have hc' := (hc _ hx').contMDiffAt (c.open_source.mem_nhds hx')
  have ht := (kFs n).contMDiff.contMDiffAt (x := x)
  have h0 : Qy (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ (fun y => y 0) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) => ℝ) 0).contDiff.contMDiff.contMDiffAt
  exact ((e.contMDiff.contMDiffAt.comp x ((hc'.comp x ht).prodMk h0))).contMDiffWithinAt
theorem nXS
    (e : (N × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ M)
    (c : Qg (Qa ℝ (Fin n)) N)
    (hc : Qf (𝓡 n) (𝓡 n) ∞ c.symm c.target) :
    Qf (𝓡 (n + 1)) (𝓡 (n + 1)) ∞
      (ceN e c).symm (ceN e c).target := by
  intro x hx
  have hx' : (e.symm x).1 ∈ c.target := by
    rw [sWE] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    simpa using hz.1
  have hc' := (hc _ hx').contMDiffAt (c.open_target.mem_nhds hx')
  have hi := e.symm.contMDiff.contMDiffAt (x := x)
  have hp := hi.snd.prodMk_space (hc'.comp x hi.fst)
  exact ((eGU n).contDiff.contMDiff.contMDiffAt.comp x hp).contMDiffWithinAt
theorem nXV
    (e : (N × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ M)
    (c : Qg (Qa ℝ (Fin n)) N)
    {x : Qa ℝ (Fin (n + 1))}
    (hc : Qm (𝓡 n) (𝓡 n) c (aYw x))
    (v : Qa ℝ (Fin (n + 1))) :
    mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (ceN e c) x v =
      mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) e
        (c (aYw x), x 0)
        (mfderiv (𝓡 n) (𝓡 n) c (aYw x) (aYw v), v 0) := by
  have ht : Qm (𝓡 (n + 1)) (𝓡 n) aYw x :=
    (kFs n).contMDiff.mdifferentiable (by simp) x
  have h0 : Qm (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (fun y => y 0) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) => ℝ) 0).differentiableAt.mdifferentiableAt
  change mfderiv (𝓡 (n + 1)) (𝓡 (n + 1))
    (e ∘ fun y => (c (aYw y), y 0)) x v = _
  erw [mfderiv_comp_apply x (e.contMDiff.mdifferentiable (by simp) _) ((hc.comp x ht).prodMk h0),
    mfderiv_prodMk (hc.comp x ht) h0]
  congr 1
  apply Prod.ext
  · change mfderiv (𝓡 (n + 1)) (𝓡 n) (c ∘ aYw) x v = _
    erw [mfderiv_comp_apply x hc ht, mfderiv_eq_fderiv]
    change mfderiv (𝓡 n) (𝓡 n) c (aYw x)
      (fderiv ℝ (ha6 n) x v) = _
    rw [(ha6 n).fderiv]
    rfl
  · change mfderiv (𝓡 (n + 1)) 𝓘(ℝ, ℝ)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) => ℝ) 0) x v = _
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
variable [Qe (𝓡 n) ∞ N] [Qe (𝓡 (n + 1)) ∞ M]
theorem sWw
    (h : RiemannianMetric n N) (g : RiemannianMetric (n + 1) M)
    (e : (N × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), 𝓡 (n + 1)⟯ M)
    (d7 : ∀ (z : N × ℝ) (v w : Qc ((𝓡 n).prod 𝓘(ℝ, ℝ)) z),
      g.inner (e z) (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) e z v)
        (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) e z w) =
          h.inner z.1 v.1 w.1 + v.2 * w.2)
    (c : Qg (Qa ℝ (Fin n)) N)
    (hc : Qf (𝓡 n) (𝓡 n) ∞ c c.source)
    {x : Qa ℝ (Fin (n + 1))}
    (hx : x ∈ (ceN e c).source) :
    g.zR (ceN e c) x =
      h.zR c (aYw x) := by
  classical
  have hx' : aYw x ∈ c.source := by simpa using hx
  have hc' := ((hc _ hx').contMDiffAt (c.open_source.mem_nhds hx')).mdifferentiableAt (by simp)
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let A := Matrix.of (fun i j : Fin (n + 1) =>
    g.inner (ceN e c x)
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (ceN e c) x (b i))
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (ceN e c) x (b j)))
  have hA (i j : Fin (n + 1)) : A i j =
      h.inner (c (aYw x))
        (mfderiv (𝓡 n) (𝓡 n) c (aYw x) (aYw (b i)))
        (mfderiv (𝓡 n) (𝓡 n) c (aYw x) (aYw (b j))) +
          b i 0 * b j 0 := by
    dsimp only [A, Matrix.of_apply]
    rw [nXV e c hc', nXV e c hc']
    exact d7 _ _ _
  have hb0 : aYw (b 0) = 0 := by
    ext i
    simp [b, EuclideanSpace.basisFun_apply]
  have hbs (i : Fin n) : aYw (b i.succ) = EuclideanSpace.basisFun (Fin n) ℝ i := by
    ext j
    simp [b, EuclideanSpace.basisFun_apply]
  have eI2 : A 0 0 = 1 := by
    rw [hA, hb0]
    simp [b, EuclideanSpace.basisFun_apply]
  have cyE (j : Fin n) : A 0 j.succ = 0 := by
    rw [hA, hb0]
    simp [b, EuclideanSpace.basisFun_apply]
  have kNT : A.submatrix Fin.succ Fin.succ = Matrix.of (fun i j : Fin n =>
      h.inner (c (aYw x))
        (mfderiv (𝓡 n) (𝓡 n) c (aYw x) (EuclideanSpace.basisFun (Fin n) ℝ i))
        (mfderiv (𝓡 n) (𝓡 n) c (aYw x) (EuclideanSpace.basisFun (Fin n) ℝ j))) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, hA, hbs]
    simp [b, EuclideanSpace.basisFun_apply]
  change Real.sqrt A.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [eI2, cyE, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  rw [kNT]
  rfl
end PoincareMT.RiemannianMetric
end
section
open Set Filter VectorField
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.Topology.Surface
variable {S : Type*} [Qb S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
omit [Qe (𝓡 2) ∞ S] in
theorem n7e
    (e f : Qg S (ℝ × ℝ))
    (he : Qf (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    (hei : Qf 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e.symm e.target)
    (hf : Qf (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ f f.source)
    (hfi : Qf 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f.symm f.target)
    {p : ℝ × ℝ} (hp : p ∈ f.target) (hx : f.symm p ∈ e.source) (v : ℝ × ℝ) :
    mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) f (fun _ => v) (f.symm p) =
      mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e
        (fun _ => fderiv ℝ (fun q : ℝ × ℝ => e (f.symm q)) p v) (f.symm p) := by
  have heD : e.MDifferentiable (𝓡 2) 𝓘(ℝ, ℝ × ℝ) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hfD : f.MDifferentiable (𝓡 2) 𝓘(ℝ, ℝ × ℝ) :=
    ⟨hf.mdifferentiableOn (by simp), hfi.mdifferentiableOn (by simp)⟩
  have hinv : (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (f.symm p)).IsInvertible :=
    ⟨heD.mfderiv hx, rfl⟩
  rw [aO.hw8 f hf hfi hp]
  apply heD.mfderiv_injective hx
  simp only [mpullback, hinv.self_apply_inverse]
  have h := congrArg (fun L => L v) (mfderiv_comp p
    (heD.mdifferentiableAt hx) (hfD.mdifferentiableAt_symm hp))
  dsimp only [TangentSpace] at h ⊢
  simpa only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, Function.comp_def] using h.symm
omit [Qe (𝓡 2) ∞ S] in
theorem jly
    (e : Qg S (ℝ × ℝ)) (x : S) (v : ℝ × ℝ) :
    mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => v) x =
      v.1 • mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (1, 0)) x +
      v.2 • mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (0, 1)) x := by
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  unfold mpullback
  conv_lhs => rw [hv, map_add, map_smul, map_smul]
theorem tgA
    (g : RiemannianMetric 2 S) (e f : OpenPartialHomeomorph S (ℝ × ℝ))
    (he : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ e e.source)
    (hei : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e.symm e.target)
    (hf : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ f f.source)
    (hfi : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f.symm f.target)
    (Q : RiemannianMetric.a5j g e) (R : RiemannianMetric.a5j g f)
    {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hea : (0, a) ∈ e.target) (hfb : (0, b) ∈ f.target)
    (hpoint : e.symm (0, a) = f.symm (0, b))
    (hdisjoint : Disjoint
      (e.symm '' {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1})
      (f.symm '' {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}))
    (fq : ∀ᶠ s in 𝓝 b, (e (f.symm (0, s))).1 = 0) :
    let x := f.symm (0, b)
    g.bV2 x (Q.first x) (Q.second x) (R.first x) (R.second x) *
      (fderiv ℝ (fun p : ℝ × ℝ => e (f.symm p)) (0, b) (0, 1)).2 < 0 := by
  let x := f.symm (0, b)
  let L := fderiv ℝ (fun p : ℝ × ℝ => e (f.symm p)) (0, b)
  let X := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (1, 0)) x
  let Y := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => (0, 1)) x
  let V := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) f (fun _ => (1, 0)) x
  let W := mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) f (fun _ => (0, 1)) x
  have hx : x ∈ e.source := by
    change f.symm (0, b) ∈ e.source
    rw [← hpoint]
    exact e.map_target hea
  have hx' : x ∈ f.source := f.map_target hfb
  have heD : e.MDifferentiable (𝓡 2) 𝓘(ℝ, ℝ × ℝ) :=
    ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩
  have hfD : f.MDifferentiable (𝓡 2) 𝓘(ℝ, ℝ × ℝ) :=
    ⟨hf.mdifferentiableOn (by simp), hfi.mdifferentiableOn (by simp)⟩
  have hn : (L (1, 0)).1 < 0 :=
    tgs e f heD hfD ha hb hea hfb hpoint hdisjoint fq
  have hL : HasFDerivAt (fun p : ℝ × ℝ => e (f.symm p)) L (0, b) :=
    (((heD.mdifferentiableAt hx).comp (0, b)
      (hfD.mdifferentiableAt_symm hfb)).differentiableAt).hasFDerivAt
  have aks : HasDerivAt (fun s : ℝ => (e (f.symm (0, s))).1) (L (0, 1)).1 b := by
    have h := hL.comp_hasDerivAt b ((hasDerivAt_const b (0 : ℝ)).prodMk (hasDerivAt_id b))
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt b h
  have fGt : (L (0, 1)).1 = 0 :=
    aks.unique ((hasDerivAt_const b (0 : ℝ)).congr_of_eventuallyEq fq)
  have hV : V = (L (1, 0)).1 • X + (L (1, 0)).2 • Y := by
    rw [show V = mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => L (1, 0)) x from
      n7e e f he hei hf hfi hfb hx (1, 0)]
    exact jly e x (L (1, 0))
  have hW : W = (L (0, 1)).2 • Y := by
    rw [show W = mpullback (𝓡 2) 𝓘(ℝ, ℝ × ℝ) e (fun _ => L (0, 1)) x from
      n7e e f he hei hf hfi hfb hx (0, 1), jly, fGt,
      zero_smul, zero_add]
  have hk : (L (0, 1)).2 ≠ 0 := by
    intro hk
    have hne := aO.fbz f hf hfi
      (show ((0, 1) : ℝ × ℝ) ≠ 0 by norm_num) hx'
    change W ≠ 0 at hne
    exact hne (by rw [hW, hk, zero_smul])
  let P := g.bV2 x (Q.first x) (Q.second x) X Y
  let N := g.bV2 x (R.first x) (R.second x) V W
  let δ := g.bV2 x (Q.first x) (Q.second x) (R.first x) (R.second x)
  have hP : 0 < P := Q.positive x hx
  have hN : 0 < N := R.positive x hx'
  have apo := g.n3H x (Q.first x) (Q.second x)
    (R.dNH x hx') (R.dNI x hx') (R.orthogonal x hx') V W
  have hdet : N * δ = (L (1, 0)).1 * (L (0, 1)).2 * P := by
    rw [← apo, hV, hW]
    simp only [P, RiemannianMetric.bV2, map_add, map_smul,
      add_apply, smul_apply, smul_eq_mul]
    ring
  have abH : N * (δ * (L (0, 1)).2) < 0 := by
    have h := mul_neg_of_neg_of_pos hn (mul_pos (sq_pos_of_ne_zero hk) hP)
    calc
      N * (δ * (L (0, 1)).2) = (L (1, 0)).1 * ((L (0, 1)).2 ^ 2 * P) := by
        rw [← mul_assoc, hdet]
        ring
      _ < 0 := h
  change δ * (L (0, 1)).2 < 0
  by_contra h
  exact (not_lt_of_ge (mul_nonneg hN.le (le_of_not_gt h))) abH
end PoincareMT.Topology.Surface
end
section
open Set Filter
open scoped Manifold ContDiff Bundle Topology Interval
namespace PoincareMT.aO
variable {S : Type*} [Qb S]
  [Qd (Qa ℝ (Fin 2)) S] [Qe (𝓡 2) ∞ S]
  {g : RiemannianMetric 2 S}
omit [Qe (𝓡 2) ∞ S] in
theorem dym {γ : ℝ → S} {φ : ℝ → ℝ} {t c : ℝ}
    (hγ : Qm 𝓘(ℝ, ℝ) (𝓡 2) γ (φ t))
    (hφ : Qt φ c t) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ φ) t 1 =
      c • mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ (φ t) 1 := by
  rw [mfderiv_comp t hγ hφ.differentiableAt.mdifferentiableAt]
  simp only [mfderiv_eq_fderiv]
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ (φ t) (fderiv ℝ φ t 1) = _
  rw [hφ.hasFDerivAt.fderiv]
  change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ (φ t) ((1 : ℝ) • c) = _
  rw [one_smul]
  rw [← map_smul]
  simp
theorem n7g
    (D : aO g) {U : Set S} (hU : IsOpen U)
    {e₁ e₂ T V : (x : S) → Qc (𝓡 2) x}
    (he₁ : Qf (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₁) U)
    (he₂ : Qf (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% e₂) U)
    (hT : Qf (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% T) U)
    (hV : Qf (𝓡 2) ((𝓡 2).prod (𝓡 2)) ∞ (T% V) U)
    {γ : ℝ → S} {I : Set ℝ} (hγ : Qq γ I) (hγU : MapsTo γ I U) :
    Qq (fun t => D.aLc e₁ e₂ T V (γ t)) I :=
  (D.n2u hU he₁ he₂ hT hV).continuousOn.comp hγ hγU
theorem tgL
    (D : aO g) {γ : ℝ → S} {t : ℝ}
    (hγ : Qm 𝓘(ℝ, ℝ) (𝓡 2) γ t)
    (e₁ e₂ : (x : S) → Qc (𝓡 2) x)
    {T W V : (x : S) → Qc (𝓡 2) x}
    (hT : Qm (𝓡 2) ((𝓡 2).prod (𝓡 2)) (T% T) (γ t))
    (hW : Qm (𝓡 2) ((𝓡 2).prod (𝓡 2)) (T% W) (γ t))
    (heq : (∀ᶠ s in 𝓝 t, W (γ s) = T (γ s)) ∨
      (∀ᶠ s in 𝓝 t, W (γ s) = -T (γ s)))
    (hV : V (γ t) = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t 1) :
    D.aLc e₁ e₂ W V (γ t) =
      D.aLc e₁ e₂ T V (γ t) := by
  rcases heq with heq | heq
  · exact D.jk1 hγ e₁ e₂ hW hT heq hV hV
  · calc
      _ = D.aLc e₁ e₂ (-T) V (γ t) :=
        D.jk1 hγ e₁ e₂ hW
          (mdifferentiableAt_neg_section hT) heq hV hV
      _ = _ := D.n3s e₁ e₂ T V (γ t) hT
theorem tgM
    (D : aO g) (e₁ e₂ T V Z : (x : S) → Qc (𝓡 2) x)
    (x : S) {c : ℝ} (hZ : Z x = c • V x) :
    D.aLc e₁ e₂ T Z x = c * D.aLc e₁ e₂ T V x := by
  simp only [aLc, hZ, map_smul, smul_apply, smul_eq_mul]
theorem tgI
    (D : aO g) (e₁ e₂ f₁ f₂ : (x : S) → Qc (𝓡 2) x)
    {T W V Z : (x : S) → Qc (𝓡 2) x}
    {γ : ℝ → S} {φ : ℝ → ℝ} {t c : ℝ}
    (hγ : Qm 𝓘(ℝ, ℝ) (𝓡 2) γ (φ t))
    (hφ : Qt φ c t)
    (hT : Qm (𝓡 2) ((𝓡 2).prod (𝓡 2)) (T% T) (γ (φ t)))
    (hW : Qm (𝓡 2) ((𝓡 2).prod (𝓡 2)) (T% W) (γ (φ t)))
    (heq : (∀ᶠ s in 𝓝 t, W (γ (φ s)) = T (γ (φ s))) ∨
      (∀ᶠ s in 𝓝 t, W (γ (φ s)) = -T (γ (φ s))))
    (hV : V (γ (φ t)) = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ (φ t) 1)
    (hZ : Z (γ (φ t)) = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ φ) t 1)
    (hu₁ : g.inner (γ (φ t)) (e₁ (γ (φ t))) (e₁ (γ (φ t))) = 1)
    (hu₂ : g.inner (γ (φ t)) (e₂ (γ (φ t))) (e₂ (γ (φ t))) = 1)
    (ho : g.inner (γ (φ t)) (e₁ (γ (φ t))) (e₂ (γ (φ t))) = 0) :
    D.aLc f₁ f₂ W Z (γ (φ t)) =
      (g.inner (γ (φ t)) (f₁ (γ (φ t))) (e₁ (γ (φ t))) *
          g.inner (γ (φ t)) (f₂ (γ (φ t))) (e₂ (γ (φ t))) -
        g.inner (γ (φ t)) (f₁ (γ (φ t))) (e₂ (γ (φ t))) *
          g.inner (γ (φ t)) (f₂ (γ (φ t))) (e₁ (γ (φ t)))) *
        (c * D.aLc e₁ e₂ T V (γ (φ t))) := by
  rw [D.n3K e₁ e₂ f₁ f₂ W Z _ hu₁ hu₂ ho]
  congr 1
  have hlocal := D.tgL
    (hγ.comp t hφ.differentiableAt.mdifferentiableAt) e₁ e₂ hT hW heq hZ
  dsimp only [Function.comp_def] at hlocal
  rw [hlocal]
  apply D.tgM
  rw [hZ, dym hγ hφ, hV]
end PoincareMT.aO
end
section
open Set
open scoped Manifold ContDiff
open Poincare.Topology.Plane.Triangles Poincare.Topology.Plane.anf
namespace PoincareMT.Topology.Surface
private abbrev E2 := Qa ℝ (Fin 2)
private noncomputable def d4t : Qs (Fin 3) ℝ E2 :=
  afS (show (0 : ℝ) < 1 by norm_num)
def aAu : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 0), (0, 1)]
noncomputable def bEV (b : Qs (Fin 3) ℝ E2) :
    (ℝ × ℝ) ≃ᴬ[ℝ] E2 :=
  m8.symm.toContinuousAffineEquiv.trans
    (AffineEquiv.toContinuousAffineEquiv
      (b4X d4t b d4t.ind b.ind))
private theorem tbH (b : Qs (Fin 3) ℝ E2) (p : ℝ × ℝ) :
    bEV b p =
      b4X d4t b d4t.ind b.ind
        (m8.symm p) := rfl
theorem cGJ (b : Qs (Fin 3) ℝ E2) (i : Fin 3) :
    bEV b (aAu i) = b i := by
  have hv : m8.symm (aAu i) =
      d4t i := by
    apply m8.injective
    rw [m8.apply_symm_apply]
    fin_cases i <;> rfl
  rw [tbH, hv, d4u]
theorem hoC (b : Qs (Fin 3) ℝ E2)
    (i j : Fin 3) (t : ℝ) :
    bEV b
        (AffineMap.lineMap (aAu i) (aAu j) t) =
      AffineMap.lineMap (b i) (b j) t := by
  have h := AffineMap.apply_lineMap (bEV b).toAffineEquiv.toAffineMap
    (aAu i) (aAu j) t
  change bEV b _ = AffineMap.lineMap
    (bEV b (aAu i))
    (bEV b (aAu j)) t at h
  simpa only [cGJ] using h
theorem n5c (b : Qs (Fin 3) ℝ E2) :
    bEV b ''
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} =
      convexHull ℝ (range b) := by
  have aPF : m8.symm ''
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} =
      convexHull ℝ (range (afS (show (0 : ℝ) < 1 by norm_num))) := by
    rw [tbI]
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hz
      exact ⟨m8 z, hz, m8.symm_apply_apply z⟩
  change (b4X d4t b d4t.ind b.ind ∘
    m8.symm) '' _ = _
  simp only [Function.comp_def]
  rw [← image_image (b4X d4t b d4t.ind b.ind)
    m8.symm, aPF]
  exact kRb d4t b d4t.ind b.ind
variable {S : Type*} [Qb S]
noncomputable def awf (F : Qg E2 S)
    (b : Qs (Fin 3) ℝ E2) : Qg S (ℝ × ℝ) :=
  ((bEV b).toHomeomorph.toOpenPartialHomeomorph.trans F).symm
theorem c8k (F : Qg E2 S)
    (b : Qs (Fin 3) ℝ E2) :
    (awf F b).source = F.target := by
  ext x
  change (x ∈ F.target ∧ F.symm x ∈ univ) ↔ x ∈ F.target
  simp
theorem ce0 [Qd E2 S] (F : Qg E2 S)
    (b : Qs (Fin 3) ℝ E2)
    (hF : Qf (𝓡 2) (𝓡 2) ∞ F.symm F.target) :
    Qf (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞
      (awf F b) (awf F b).source := by
  exact (bEV b).symm.toContinuousAffineMap.contDiff.contMDiff.comp_contMDiffOn
    (hF.mono (fun _ hx => hx.1))
theorem cyV [Qd E2 S]
    (F : Qg E2 S)
    (b : Qs (Fin 3) ℝ E2)
    (hF : Qf (𝓡 2) (𝓡 2) ∞ F F.source) :
    Qf 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞
      (awf F b).symm (awf F b).target := by
  exact hF.comp
    (bEV b).toContinuousAffineMap.contDiff.contMDiff.contMDiffOn
    (fun _ hx => hx.2)
theorem fby (F : Qg E2 S)
    (b : Qs (Fin 3) ℝ E2) (hsource : convexHull ℝ (range b) ⊆ F.source) :
    {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} ⊆
      (awf F b).target := by
  intro p hp
  exact ⟨mem_univ _, hsource (n5c b ▸ mem_image_of_mem _ hp)⟩
theorem kQ1 (F : Qg E2 S)
    (b : Qs (Fin 3) ℝ E2) :
    (awf F b).symm ''
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} =
      F '' convexHull ℝ (range b) := by
  change (F ∘ bEV b) '' _ = _
  simp only [Function.comp_def]
  rw [← image_image F (bEV b), n5c]
theorem kRa (F : Qg E2 S)
    (b : Qs (Fin 3) ℝ E2) (i : Fin 3) :
    (awf F b).symm (aAu i) = F (b i) := by
  change F (bEV b (aAu i)) = _
  rw [cGJ]
theorem fbq (F : Qg E2 S)
    (b : Qs (Fin 3) ℝ E2) (i j : Fin 3) (t : ℝ) :
    (awf F b).symm
        (AffineMap.lineMap (aAu i) (aAu j) t) =
      F (AffineMap.lineMap (b i) (b j) t) := by
  change F (bEV b _) = _
  rw [hoC]
end PoincareMT.Topology.Surface
end
section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.aO
attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace
variable {n : ℕ} {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin n)) M] [Qe (𝓡 n) ∞ M]
  {g : RiemannianMetric n M}
theorem s6X (D : aO g) {f : M → ℝ} {p : M}
    (hf : Ql (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (oR : D.gradient f p = 0)
    {a : ℝ} (agQ : ∀ v w, D.k8 f p v w = a * g.inner p v w) :
    ∃ e : Qg (Qa ℝ (Fin n)) M,
      (0 : Qa ℝ (Fin n)) ∈ e.source ∧ e 0 = p ∧
      Qf (𝓡 n) (𝓡 n) ∞ e e.source ∧
      Qf (𝓡 n) (𝓡 n) ∞ e.symm e.target ∧
      Qu ℝ ∞ (f ∘ e) 0 ∧ fderiv ℝ (f ∘ e) 0 = 0 ∧
      (∀ v, fderiv ℝ (fderiv ℝ (f ∘ e)) 0 v v = a * ‖v‖ ^ 2) ∧
      g.zR e 0 = 1 := by
  obtain ⟨e, he0, hep, he, hei, _, hcoeff, hΓ⟩ :=
    g.jjD p
  have hec := he.contMDiffAt (e.open_source.mem_nhds he0)
  have kQn : Qu ℝ ∞ (f ∘ e) 0 :=
    contMDiffAt_iff_contDiffAt.mp ((hf (e 0)).comp 0 hec)
  have hdf : fderiv ℝ (f ∘ e) 0 = 0 := by
    ext v
    have hd := mvfderiv_comp_apply 0 ((hf (e 0)).mdifferentiableAt (by simp))
      (hec.mdifferentiableAt (by simp)) v
    change mfderiv (𝓡 n) 𝓘(ℝ, ℝ) (f ∘ e) 0 v = _ at hd
    rw [mfderiv_eq_fderiv] at hd
    refine hd.trans ?_
    change mvfderiv (𝓡 n) f (e 0) _ = 0
    rw [hep, ← D.aha, oR]
    simp
  have aze (v : Qa ℝ (Fin n)) :
      fderiv ℝ (fderiv ℝ (f ∘ e)) 0 v v = a * ‖v‖ ^ 2 := by
    have h := D.hw6 e he hei he0 (hf (e 0)) v v
    rw [hdf, zero_apply, sub_zero] at h
    rw [← h, hep, agQ]
    have hc := congrArg (fun B => B v v) hcoeff
    change g.inner (e 0) (mfderiv (𝓡 n) (𝓡 n) e 0 v)
      (mfderiv (𝓡 n) (𝓡 n) e 0 v) = inner ℝ v v at hc
    rw [hep] at hc
    rw [hc, real_inner_self_eq_norm_sq]
  refine ⟨e, he0, hep, he, hei, kQn, hdf, aze, ?_⟩
  have hm : Matrix.of (fun i j : Fin n => g.inner (e 0)
      (mfderiv (𝓡 n) (𝓡 n) e 0 (EuclideanSpace.basisFun (Fin n) ℝ i))
      (mfderiv (𝓡 n) (𝓡 n) e 0 (EuclideanSpace.basisFun (Fin n) ℝ j))) = 1 := by
    ext i j
    have hc := congrArg (fun B => B (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ j)) hcoeff
    change g.inner (e 0)
      (mfderiv (𝓡 n) (𝓡 n) e 0 (EuclideanSpace.basisFun (Fin n) ℝ i))
      (mfderiv (𝓡 n) (𝓡 n) e 0 (EuclideanSpace.basisFun (Fin n) ℝ j)) =
      inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ j) at hc
    simpa only [Matrix.of_apply, (EuclideanSpace.basisFun (Fin n) ℝ).inner_eq_ite,
      Matrix.one_apply] using hc
  simp only [RiemannianMetric.zR, hm, Matrix.det_one, Real.sqrt_one]
end PoincareMT.aO
namespace Poincare.Topology
theorem tfV
    {X : Type*} [Qb X] [CompactSpace X] {f : X → ℝ} (hf : Qk f)
    {p : X} (hmin : ∀ x, f p ≤ f x) (huniq : ∀ x, f x = f p → x = p)
    {U : Set X} (hU : U ∈ 𝓝 p) :
    ∀ᶠ t in 𝓝[>] f p, {x | f x < t} ⊆ U := by
  obtain ⟨V, hVU, hVo, hpV⟩ := mem_nhds_iff.mp hU
  by_cases hV : Vᶜ.Nonempty
  · obtain ⟨q, hq, aKC⟩ := hVo.isClosed_compl.isCompact.exists_isMinOn hV hf.continuousOn
    have hpq : f p < f q := lt_of_le_of_ne (hmin q) (by
      intro heq
      have hqp := huniq q heq.symm
      exact hq (hqp ▸ hpV))
    filter_upwards [(gt_mem_nhds hpq).filter_mono nhdsWithin_le_nhds] with t ht
    intro x hx
    apply hVU
    by_contra hxV
    have h := aKC hxV
    exact (not_lt_of_ge h) (hx.trans ht)
  · filter_upwards [] with t x hx
    apply hVU
    by_contra hxV
    exact hV ⟨x, hxV⟩
end Poincare.Topology
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff
namespace Poincare
open PoincareMT
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem qBO
    {Y : Type*} [Qb Y]
    [Qd (Qa ℝ (Fin 3)) Y] [Qe (𝓡 3) ∞ Y]
    {δ : ℝ} (hδ : 0 < δ)
    (c : Qg e8 Y)
    (hsource : (univ : Set aZ) ×ˢ Ioo (-δ) δ ⊆ c.source)
    (hc : Qf CylModel (𝓡 3) ∞ c c.source)
    (hci : Qf (𝓡 3) CylModel ∞ c.symm c.target)
    (G : Qv CylModel (𝓡 3) e8 Y ∞)
    (hG : ∀ q : aZ, G (q, 0) = c (q, 0)) :
    ∃ η : ℝ, 0 < η ∧ η < δ ∧
      ∃ F : Qv CylModel (𝓡 3) e8 Y ∞,
        ∀ p : e8, |p.2| < η → F p = c p := by
  let e := c.trans G.symm.toHomeomorph.toOpenPartialHomeomorph
  have hes : e.source = c.source := by
    simp [e]
  have hef (p : e8) : e p = G.symm (c p) := rfl
  have hei (p : e8) : e.symm p = c.symm (G p) := rfl
  have het (p : e8) (hp : p ∈ e.target) : G p ∈ c.target := hp.2
  have he : Qf CylModel CylModel ∞ e e.source := by
    rw [hes]
    exact G.symm.contMDiff.comp_contMDiffOn hc
  have bdi : Qf CylModel CylModel ∞ e.symm e.target :=
    hci.comp G.contMDiff.contMDiffOn het
  obtain ⟨η, hη, hηδ, K, hK⟩ := z1b hδ e
    (hes ▸ hsource) he bdi (fun q => by rw [hef, ← hG, G.symm_apply_apply])
  refine ⟨η, hη, hηδ, K.trans G, ?_⟩
  intro p hp
  change G (K p) = c p
  rw [hK p hp, hef, G.apply_symm_apply]
end Poincare
end
section
open Set
open scoped Manifold ContDiff Bundle ENNReal
universe u
namespace PoincareMT.nJ
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
  [Qe (𝓡 3) ∞ M] [Qh M] [Qi M]
  [T2Space M] [T3Space M] {g : RiemannianMetric 3 M}
  (C : nJ g)
theorem l5q {x y : M}
    (hx : x ∈ C.aa4) (hy : y ∉ C.carrier) :
    ENNReal.ofReal ((0.9 : ℝ) * C.tZ.scale * C.epsilon⁻¹) ≤
      g.edist x y := by
  let N := C.tZ
  have hε : N.epsilon ≤ 1 / 200 :=
    C.aA0.trans_le C.aBZ
  have hinv : 200 ≤ N.epsilon⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ N.epsilon_pos).mpr
    linarith
  have hroot : (0.99 : ℝ) ≤ Real.sqrt (1 - N.epsilon) := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - N.epsilon by linarith)
    nlinarith [Real.sqrt_nonneg (1 - N.epsilon)]
  have hnum : (2 * Real.pi) * N.scale +
      (0.9 : ℝ) * N.scale * N.epsilon⁻¹ ≤
      N.scale * Real.sqrt (1 - N.epsilon) * N.epsilon⁻¹ := by
    have hbase : 2 * Real.pi + (0.9 : ℝ) * N.epsilon⁻¹ ≤
        (0.99 : ℝ) * N.epsilon⁻¹ := by nlinarith [Real.pi_le_four]
    have hmul := mul_le_mul_of_nonneg_left hbase N.iO.le
    have afC7 := mul_le_mul_of_nonneg_left hroot
      (mul_nonneg N.iO.le (inv_pos.mpr N.epsilon_pos).le)
    nlinarith
  have nW := N.jWG
    (fun hn => hy (C.aEz hn))
  have hdiam := N.bR1 N.aay
    (C.ar5 ▸ hx)
  have jg := N.iO
  have hepsilon := N.epsilon_pos
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  apply ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top
    (a := ENNReal.ofReal ((2 * Real.pi) * N.scale))
  rw [← C.aA0]
  calc
    _ = ENNReal.ofReal ((2 * Real.pi) * N.scale +
        (0.9 : ℝ) * N.scale * N.epsilon⁻¹) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (N.scale * Real.sqrt (1 - N.epsilon) * N.epsilon⁻¹) :=
      ENNReal.ofReal_le_ofReal hnum
    _ ≤ g.edist N.center y := nW
    _ ≤ g.edist N.center x + g.edist x y := Manifold.riemannianEDist_triangle
    _ ≤ ENNReal.ofReal ((2 * Real.pi) * N.scale) + g.edist x y :=
      add_le_add hdiam le_rfl
theorem adtD (A : nJ g)
    (hAC : A.carrier ⊆ C.core) {p : M} (hp : p ∈ A.carrier) :
    (⨅ z ∈ A.carrierᶜ, g.edist p z) +
        ENNReal.ofReal ((0.9 : ℝ) * C.tZ.scale * C.epsilon⁻¹) ≤
      ⨅ y ∈ C.carrierᶜ, g.edist p y := by
  let : Bundle.RiemannianBundle (Qc (𝓡 3) : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  refine le_iInf fun y => le_iInf fun hy => ?_
  by_contra h
  have tO : Manifold.riemannianEDist (𝓡 3) p y <
      (⨅ z ∈ A.carrierᶜ, g.edist p z) +
        ENNReal.ofReal ((0.9 : ℝ) * C.tZ.scale * C.epsilon⁻¹) := lt_of_not_ge h
  obtain ⟨γ, h0, h1, hγ, uj⟩ := Manifold.exists_lt_of_riemannianEDist_lt tO
  have hconn : IsPreconnected (γ '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image γ hγ.continuousOn
  obtain ⟨z, ⟨t, ht, rfl⟩, hz⟩ := C.izB hconn
    ⟨p, ⟨0, by simp, h0⟩, hAC hp⟩
    ⟨y, ⟨1, by simp, h1⟩, fun hc => hy (C.a3e hc)⟩
  have hout : γ t ∈ A.carrierᶜ :=
    fun hzA => Set.disjoint_left.mp C.edj (hAC hzA) hz
  have hleft : (⨅ z ∈ A.carrierᶜ, g.edist p z) ≤
      Manifold.pathELength (𝓡 3) γ 0 t := by
    exact (iInf_le_of_le (γ t) (iInf_le _ hout)).trans
      (Manifold.riemannianEDist_le_pathELength
        (hγ.mono (Icc_subset_Icc_right ht.2)) h0 rfl ht.1)
  have hright : ENNReal.ofReal ((0.9 : ℝ) * C.tZ.scale * C.epsilon⁻¹) ≤
      Manifold.pathELength (𝓡 3) γ t 1 :=
    (C.l5q hz hy).trans
      (Manifold.riemannianEDist_le_pathELength
        (hγ.mono (Icc_subset_Icc_left ht.1)) rfl h1 ht.2)
  exact (not_lt_of_ge ((add_le_add hleft hright).trans_eq
    (Manifold.pathELength_add ht.1 ht.2))) uj
end PoincareMT.nJ
end
section
set_option backward.isDefEq.respectTransparency true
open Set
open scoped Manifold ContDiff Bundle
namespace PoincareMT
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem d9.adt9 (N : d9 g)
    (hε : N.epsilon ≤ 1 / 1000) {x : M} (hx : x ∈ frontier N.carrier) :
    ENNReal.ofReal ((0.99 : ℝ) * N.scale * N.epsilon⁻¹) ≤ g.edist N.center x ∧
      g.edist N.center x ≤ ENNReal.ofReal ((1.01 : ℝ) * N.scale * N.epsilon⁻¹) :=
  ⟨N.dbv hε (N.rO.frontier_eq ▸ hx).2,
    N.kys hε (frontier_subset_closure hx)⟩
end PoincareMT
end
section
set_option backward.isDefEq.respectTransparency true
open Set Filter
open scoped Manifold ContDiff Bundle Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [Qh M] [Qi M] [T2Space M] [T3Space M]
  {g : RiemannianMetric 3 M}
theorem rWL (D : aO g)
    (epsilon : ℝ) {K : Set M} (hK : Ja K) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ N : d9 g, N.epsilon = epsilon →
      (N.carrier ∩ K).Nonempty → ρ ≤ N.scale := by
  classical
  by_contra h
  have atG (i : ℕ) : ∃ N : d9 g, N.epsilon = epsilon ∧
      (N.carrier ∩ K).Nonempty ∧ N.scale < 1 / ((i : ℝ) + 1) := by
    by_contra hn
    push Not at hn
    exact h ⟨1 / ((i : ℝ) + 1), by positivity, hn⟩
  choose N hε nZ jg using atG
  have htendsto : Tendsto (fun i => (N i).scale) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun i => (N i).iO.le) (fun i => (jg i).le)
  obtain ⟨i, hi⟩ :=
    (pfE D N hε htendsto hK).exists
  exact (nZ i).ne_empty hi.inter_eq
end PoincareMT.d9
end
section
open Set
open scoped Manifold ContDiff Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M] [T2Space M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  {g : RiemannianMetric 3 M} (N : d9 g)
theorem advr (f k : aZ → ℝ)
    (hf : Qk f) (hk : Qk k)
    (avs : ∀ q, f q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (cRP : ∀ q, k q ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (hfk : ∀ q, f q < k q) (K S : Set M) (hK : Ja K)
    (cW : frontier K ⊆ S ∪ range (fun q => N.cO (q, f q)))
    (r : ℝ) (hr : 0 < r)
    (ad6 : ∀ (q : aZ) (t : ℝ),
      t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → f q - r < t → t ≤ f q →
        N.cO (q, t) ∈ K) :
    Ja (K ∪ N.b6u f k) ∧
    frontier (K ∪ N.b6u f k) ⊆
      S ∪ range (fun q => N.cO (q, k q)) ∧
    ∃ r' : ℝ, 0 < r' ∧ ∀ (q : aZ) (t : ℝ),
      t ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ → k q - r' < t → t ≤ k q →
        N.cO (q, t) ∈ K ∪ N.b6u f k := by
  let V := N.a9l (fun q => f q - r) ∩ N.bUg k
  have hV : IsOpen V :=
    (N.kyx _ (hf.sub continuous_const)).inter (N.nts k hk)
  have hsub : V ⊆ K ∪ N.b6u f k := by
    intro x hx
    have hxN := hx.1.1
    by_cases nW : (N.dD x).2 ≤ f (N.dD x).1
    · apply Or.inl
      have h := ad6 (N.dD x).1 (N.dD x).2
        (N.aa3 x hxN).2 hx.1.2 nW
      simpa only [Prod.mk.eta, N.aif hxN] using h
    · exact Or.inr ⟨hxN, (lt_of_not_ge nW).le, hx.2.2.le⟩
  have agh : range (fun q => N.cO (q, f q)) ⊆
      interior (K ∪ N.b6u f k) := by
    rintro x ⟨q, rfl⟩
    apply interior_mono hsub
    rw [hV.interior_eq]
    have hz : (q, f q) ∈ N.acG := ⟨mem_univ _, avs q⟩
    have hxN := N.acj hz
    change (_ ∧ _) ∧ (_ ∧ _)
    simp only [N.aib hz]
    exact ⟨⟨hxN, sub_lt_self _ hr⟩, ⟨hxN, hfk q⟩⟩
  refine ⟨hK.union (N.fjT f k hf hk avs cRP hfk), ?_, ?_⟩
  · intro x hx
    rcases frontier_union_subset K (N.b6u f k) hx with
      ⟨fO, _⟩ | ⟨_, kJ⟩
    · rcases cW fO with hs | hs
      · exact Or.inl hs
      · exact False.elim (hx.2 (agh hs))
    · rcases N.iAw f k hf hk avs cRP hfk kJ with
        hs | hs
      · exact False.elim (hx.2 (agh hs))
      · exact Or.inr hs
  · obtain ⟨d, hd, o8⟩ :=
      (isCompact_univ : Ja (univ : Set aZ)).exists_forall_le'
        (hk.sub hf).continuousOn (a := 0) (fun q _ => sub_pos.mpr (hfk q))
    refine ⟨d, hd, ?_⟩
    intro q t ht nW tW
    apply Or.inr
    apply (N.iAy f k ht).mpr
    have vrP : d ≤ k q - f q := o8 q (mem_univ q)
    exact ⟨by linarith, tW⟩
end PoincareMT.d9
end
section
open Set TopologicalSpace
open scoped ContDiff Manifold Topology
namespace PoincareMT.d9
variable {M : Type*} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M] [Qe (𝓡 3) ∞ M]
  [T2Space M] {g : RiemannianMetric 3 M} (N : d9 g)
theorem pbs {b c : ℝ}
    (hb : b ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹)
    (hc : c ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹) (hbc : b < c) :
    ∃ (ρ : ℝ) (D : Qv (𝓡 3) (𝓡 3) M M ∞),
      0 < ρ ∧
      (∀ x : M, x ∉ N.carrier → D x = x) ∧
      (∀ p : e8, p ∈ N.acG → |p.2 - b| < ρ →
        D (N.cO p) = N.cO (p.1, p.2 + (c - b))) ∧
      D '' {x : M | x ∈ N.carrier ∧ (N.dD x).2 ≤ b} =
        {x : M | x ∈ N.carrier ∧ (N.dD x).2 ≤ c} := by
  let l := (-N.epsilon⁻¹ + b) / 2
  let r := (c + N.epsilon⁻¹) / 2
  have hl : -N.epsilon⁻¹ < l := by dsimp [l]; linarith [hb.1]
  have hlb : l < b := by dsimp [l]; linarith [hb.1]
  have hcr : c < r := by dsimp [r]; linarith [hc.2]
  have hr : r < N.epsilon⁻¹ := by dsimp [r]; linarith [hc.2]
  obtain ⟨ρ, J, hρ, afDl, hJmono, fn9, dPC⟩ :=
    aOB.adu8 hlb hbc hcr
  have rW1 (p : e8) : J p ∈ N.acG ↔ p ∈ N.acG := by
    rcases p with ⟨q, t⟩
    have hlo : (J (q, -N.epsilon⁻¹)).2 = -N.epsilon⁻¹ :=
      congrArg Prod.snd (fn9 _ (Or.inl hl.le))
    have hhi : (J (q, N.epsilon⁻¹)).2 = N.epsilon⁻¹ :=
      congrArg Prod.snd (fn9 _ (Or.inr hr.le))
    change (_ ∧ -N.epsilon⁻¹ < (J (q, t)).2 ∧ (J (q, t)).2 < N.epsilon⁻¹) ↔
      (_ ∧ -N.epsilon⁻¹ < t ∧ t < N.epsilon⁻¹)
    constructor
    · rintro ⟨_, nW, tW⟩
      exact ⟨mem_univ _, (hJmono q).lt_iff_lt.mp (hlo.symm ▸ nW),
        (hJmono q).lt_iff_lt.mp (hhi.symm ▸ tW)⟩
    · rintro ⟨_, nW, tW⟩
      exact ⟨mem_univ _, hlo ▸ hJmono q nW, hhi ▸ hJmono q tW⟩
  let J₀ := J.f24 N.dVa N.dVa rW1
  let F := (N.exW.symm.trans J₀).trans N.exW
  let K := N.b6u (fun _ => l) (fun _ => r)
  have hK : Ja K := N.fjT (fun _ => l) (fun _ => r)
    continuous_const continuous_const
    (fun _ => ⟨hl, (hlb.trans hbc).trans hc.2⟩)
    (fun _ => ⟨hb.1.trans (hbc.trans hcr), hr⟩) (fun _ => (hlb.trans hbc).trans hcr)
  have hKN : K ⊆ N.carrier := fun _ hx => hx.1
  have hF (x : N.aeb) : (F x : M) = N.cO (J (N.dD x)) := rfl
  have izl (x : N.aeb) (hx : (x : M) ∉ K) : F x = x := by
    apply Subtype.ext
    rw [hF]
    have hout : (N.dD x).2 ≤ l ∨ r ≤ (N.dD x).2 := by
      by_cases nW : (N.dD x).2 ≤ l
      · exact Or.inl nW
      · right
        apply le_of_not_gt
        intro tW
        exact hx ⟨x.property, (lt_of_not_ge nW).le, tW.le⟩
    rw [fn9 _ hout]
    exact N.aif x.property
  obtain ⟨D, hD, b2u⟩ := Diffeomorph.fZg
    N.aeb F hK hKN izl
  have j9k (x : M) (hx : x ∉ N.carrier) : D x = x :=
    b2u x (fun h => hx (hKN h))
  have cIj (x : M) : D x ∈ N.carrier ↔ x ∈ N.carrier :=
    D.jKn subset_rfl j9k x
  have iJj (p : e8) (hp : p ∈ N.acG) :
      D (N.cO p) = N.cO (J p) := by
    rw [hD (⟨N.cO p, N.acj hp⟩ : N.aeb), hF]
    rw [N.aib hp]
  have dmr (x : M) (hx : x ∈ N.carrier) :
      N.dD (D x) = J (N.dD x) := by
    have hz := N.aa3 x hx
    have jU := iJj (N.dD x) hz
    rw [N.aif hx] at jU
    rw [jU, N.aib ((rW1 _).mpr hz)]
  have hJb (q : aZ) : J (q, b) = (q, c) := by
    simpa only [sub_self, abs_zero, add_sub_cancel] using dPC (q, b) (by simpa using hρ)
  have km4 (x : M) (hx : x ∈ N.carrier) :
      (N.dD (D x)).2 ≤ c ↔ (N.dD x).2 ≤ b := by
    rw [dmr x hx, ← show (J ((N.dD x).1, b)).2 = c from
      congrArg Prod.snd (hJb _)]
    exact (hJmono (N.dD x).1).le_iff_le
  refine ⟨ρ, D, hρ, j9k, ?_, ?_⟩
  · intro p hp iJ
    rw [iJj p hp, dPC p iJ]
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(cIj y).mpr hy.1, (km4 y hy.1).mpr hy.2⟩
    · intro hx
      have hy : D.symm x ∈ N.carrier := (cIj _).mp (by simpa using hx.1)
      refine ⟨D.symm x, ⟨hy, (km4 _ hy).mp ?_⟩, D.apply_symm_apply x⟩
      simpa only [D.apply_symm_apply] using hx.2
end PoincareMT.d9
end
section
open Set TopologicalSpace
open scoped ContDiff Manifold Topology
universe u
namespace PoincareMT.aOB
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
variable {M : Type u} [Qb M]
  [Qd (Qa ℝ (Fin 3)) M]
theorem advl (U : ℕ → Opens M)
    (F : ∀ n, Qv CylModel (𝓡 3) e8 (U n) ∞)
    (E : ℕ → Qv CylModel CylModel e8 e8 ∞)
    (alI : ∀ n (p : e8), p.2 ≤ 0 →
      (F (n + 1) ((E n).symm p) : M) = F n p)
    (hE : ∀ n (p : e8), p.2 ≤ 0 → ((E n).symm p).2 < 0)
    (hcover : ∀ x ∈ (⨆ n, U n : Opens M),
      ∃ (n : ℕ) (p : e8), p.2 ≤ 0 ∧ (F n p : M) = x) :
    ∃ (D : Qv CylModel (𝓡 3) e8 ↥(⨆ n, U n) ∞)
      (H : ℕ → Qv CylModel CylModel e8 e8 ∞),
      H 0 = Diffeomorph.refl CylModel e8 ∞ ∧
      (∀ n (p : e8), p.2 ≤ 0 → (D ((H n).symm p) : M) = F n p) ∧
      (∀ p : e8, p.2 ≤ 0 → (D p : M) = F 0 p) := by
  obtain ⟨H, hH0, kyw, bk8⟩ := advn E hE
  let Dn (n : ℕ) := (H n).trans (F n)
  let S (n : ℕ) : Opens e8 :=
    ⟨{p | (H n p).2 < 0}, isOpen_lt (continuous_snd.comp (H n).continuous) continuous_const⟩
  let V (n : ℕ) : Opens M :=
    ⟨(fun p : e8 => (F n p : M)) '' {p | p.2 < 0},
      ((U n).isOpen.isOpenMap_subtype_val.comp (F n).toHomeomorph.isOpenMap) _
        (isOpen_lt continuous_snd continuous_const)⟩
  have hVU (n : ℕ) : (V n : Set M) ⊆ U n := by
    rintro x ⟨p, _, rfl⟩
    exact (F n p).property
  let j (n : ℕ) : V n → U n := fun y => ⟨y, hVU n y.property⟩
  have hj (n : ℕ) : Ql (𝓡 3) (𝓡 3) ∞ (j n) := by
    rw [← ContMDiff.subtypeVal_comp_iff (U n)]
    exact contMDiff_subtype_val
  have abH (n : ℕ) (y : V n) : (H n ((Dn n).symm (j n y))).2 < 0 := by
    obtain ⟨p, hp, heq⟩ := y.property
    have hjp : j n y = F n p := Subtype.ext heq.symm
    change (H n ((H n).symm ((F n).symm (j n y)))).2 < 0
    rw [(H n).apply_symm_apply, hjp, (F n).symm_apply_apply]
    exact hp
  let e (n : ℕ) : Qv CylModel (𝓡 3) (S n) (V n) ∞ := {
    toFun := fun p => ⟨Dn n p, ⟨H n p, p.property, rfl⟩⟩
    invFun := fun y => ⟨(Dn n).symm (j n y), abH n y⟩
    left_inv := fun p => Subtype.ext ((Dn n).symm_apply_apply p)
    right_inv := by
      intro y
      apply Subtype.ext
      change (Dn n ((Dn n).symm (j n y)) : M) = y
      exact congrArg (fun z : U n => (z : M)) ((Dn n).apply_symm_apply (j n y))
    contMDiff_toFun := by
      rw [← ContMDiff.subtypeVal_comp_iff (V n)]
      change ContMDiff CylModel (𝓡 3) ∞ (fun p : S n => (Dn n p : M))
      exact contMDiff_subtype_val.comp ((Dn n).contMDiff.comp contMDiff_subtype_val)
    contMDiff_invFun := by
      rw [← ContMDiff.subtypeVal_comp_iff (S n)]
      change ContMDiff (𝓡 3) CylModel ∞ (fun y : V n => (Dn n).symm (j n y))
      exact (Dn n).symm.contMDiff.comp (hj n) }
  have kw8 : Monotone S := by
    apply monotone_nat_of_le_succ
    intro n p hp
    change (H n p).2 < 0 at hp
    change (H (n + 1) p).2 < 0
    rw [kyw n p hp.le]
    exact hE n _ hp.le
  have cwA (p : e8) : ∃ n, p ∈ S n := by
    obtain ⟨n, hn⟩ := exists_nat_gt |p.2|
    exact ⟨n, bk8 n p hn⟩
  have advo (n : ℕ) (p : e8) (hp : p ∈ S n) :
      (Dn (n + 1) p : M) = Dn n p := by
    change (H n p).2 < 0 at hp
    change (F (n + 1) (H (n + 1) p) : M) = F n (H n p)
    rw [kyw n p hp.le]
    exact alI n _ hp.le
  have rW9 (n m : ℕ) (hnm : n ≤ m) (p : e8) (hp : p ∈ S n) :
      (Dn m p : M) = Dn n p := by
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hnm ih => exact (advo m p (kw8 hnm hp)).trans ih
  have ms5 (n m : ℕ) (x : S n) (y : S m) (hxy : (x : e8) = y) :
      (e n x : M) = e m y := by
    change (Dn n x : M) = Dn m y
    rw [← rW9 n (max n m) (le_max_left _ _) x x.property,
      ← rW9 m (max n m) (le_max_right _ _) y y.property, hxy]
  have iei : (⨆ n, V n) = ⨆ n, U n := by
    apply le_antisymm
    · apply iSup_le
      intro n x hx
      exact Opens.mem_iSup.mpr ⟨n, hVU n hx⟩
    · intro x hx
      obtain ⟨n, p, hp, hpx⟩ := hcover x hx
      apply Opens.mem_iSup.mpr
      exact ⟨n + 1, (E n).symm p, hE n p hp, (alI n p hp).trans hpx⟩
  obtain ⟨D, hD, _, _⟩ := Poincare.z0Z
    S V e kw8 cwA ms5
  have bs7 (n : ℕ) (p : e8) (hp : p.2 ≤ 0) :
      (D ((H n).symm p) : M) = F n p := by
    let z := (H n).symm p
    have hz : (H n z).2 ≤ 0 := by simpa only [z, (H n).apply_symm_apply] using hp
    have cd4 : z ∈ S (n + 1) := by
      change (H (n + 1) z).2 < 0
      rw [kyw n z hz]
      exact hE n _ hz
    calc
      (D z : M) = e (n + 1) ⟨z, cd4⟩ := hD (n + 1) ⟨z, cd4⟩
      _ = F (n + 1) ((E n).symm p) := by
        change (F (n + 1) (H (n + 1) z) : M) = F (n + 1) ((E n).symm p)
        rw [kyw n z hz]
        simp only [z, (H n).apply_symm_apply]
      _ = F n p := alI n p hp
  have fO (p : e8) (hp : p.2 ≤ 0) : (D p : M) = F 0 p := by
    have h := bs7 0 p hp
    rw [hH0] at h
    exact h
  have hout : ∃ (D : Qv CylModel (𝓡 3) e8 ↥(⨆ n, V n) ∞)
      (H : ℕ → Qv CylModel CylModel e8 e8 ∞),
      H 0 = Diffeomorph.refl CylModel e8 ∞ ∧
      (∀ n (p : e8), p.2 ≤ 0 → (D ((H n).symm p) : M) = F n p) ∧
      (∀ p : e8, p.2 ≤ 0 → (D p : M) = F 0 p) :=
    ⟨D, H, hH0, bs7, fO⟩
  rwa [iei] at hout
end PoincareMT.aOB
end
