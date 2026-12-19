/- PoincareCore: derived from frenzymath/PoincareConjecture @ 62db01af (Apache-2.0).
Trimmed, merged and minified; see NOTICE and MODIFICATIONS.md. -/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Data.List.GetD
import Mathlib.Data.List.ChainOfFn
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import PoincareCore.Part444
import PoincareCore.Part445
local notation:max "Qa" => TopologicalSpace
local notation:max "Qb" => OpenPartialHomeomorph
local notation:max "Qc" => EuclideanSpace
local notation:max "Qd" => NormedAddCommGroup
local notation:max "Qe" => IsCompact
local notation:max "Qf" => MeasurableSpace
local notation:max "Qg" => ChartedSpace
local notation:max "Qh" => IsManifold
local notation:max "Qi" => NormedSpace
local notation:max "Qj" => BorelSpace
local notation:max "Qk" => TangentSpace
local notation:max "Ql" => ConnectedSpace
local notation:max "Qm" => Diffeomorph
local notation:max "Qn" => DecidableEq
local notation:max "Qo" => ContMDiffOn
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
set_option autoImplicit false
attribute [-instance] PoincareMT.a2u.borel PoincareMT.dVv.measurableSpace PoincareMT.a2u.smooth Geometry.aaU.Step.t2 PoincareMT.ald.l6 PoincareMT.a2u.charts PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.a2u.connected PoincareMT.Proofs.wI.l9z.compact PoincareMT.cX0.connected PoincareMT.oY.bqh.aaR PoincareMT.cX0.borel PoincareMT.oY.aJa.aaR PoincareMT.a2u.topology PoincareMT.aFQ.aaq PoincareMT.a2u.measurable Geometry.aaU.Stage.topology Geometry.aaU.Step.topology PoincareMT.dVv.isManifold Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC PoincareMT.dVv.chartedSpace Geometry.aaU.Step.connected PoincareMT.dVv.topologicalSpace PoincareMT.oY.a37.aa0 PoincareMT.ald.p9 PoincareMT.aFQ.w5 Geometry.aaU.Stage.t2 PoincareMT.a2u.separation PoincareMT.Proofs.wI.l9z.topology PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff
open Poincare.Analysis.Sobolev.Weak
namespace PoincareMT
theorem ueP
    {N : ℕ} {R C H beta Lambda lower upper : ℝ} (hR : 0 < R)
    (u : aW → Qc ℝ (Fin N))
    (V : Fin 2 → aW → Qc ℝ (Fin N))
    (hu : MemLp u 2 (volume.restrict (ball (0 : aW) R)))
    (hV : ∀ i, MemLp (V i) 2 (volume.restrict (ball (0 : aW) R)))
    (aaj : ∀ i j, aaK i (fun z => V i z j) (fun z => u z j)
      (ball (0 : aW) R))
    (hsmooth : ContDiffOn ℝ 2 u (ball (0 : aW) R ∩ {z | 0 < z 1}))
    (hc : ContinuousOn u (closedBall (0 : aW) (R / 2)))
    (hC : 0 ≤ C) (hH : 0 ≤ H) (aam : 0 < beta) (aA9 : 0 ≤ Lambda)
    (aru : ∀ x ∈ closedBall (0 : aW) (R / 2),
      ∀ z ∈ closedBall (0 : aW) (R / 2), ‖u z - u x‖ ≤ H * dist z x ^ beta)
    (j : Fin N)
    (hzero : ∀ z ∈ closedBall (0 : aW) (R / 2), z 1 = 0 →
      ∀ a : Fin N, a ≠ j → u z a = 0)
    (G : aW → Qc ℝ (Fin N) →L[ℝ] Qc ℝ (Fin N) →L[ℝ] ℝ)
    (hG : ContinuousOn G (closedBall (0 : aW) R ∩ {z | 0 ≤ z 1}))
    (jG : 0 < lower) (j4 : 0 ≤ upper)
    (d7 : ∀ z ∈ closedBall (0 : aW) R ∩ {z | 0 ≤ z 1},
      (∀ v w, G z v w = G z w v) ∧
      (∀ v, lower * ‖v‖ ^ 2 ≤ G z v v) ∧ (∀ v, G z v v ≤ upper * ‖v‖ ^ 2))
    (aD2 : ∀ z ∈ ball (0 : aW) R ∩ {z | 0 < z 1},
      G z (fderiv ℝ u z (EuclideanSpace.single 0 1))
          (fderiv ℝ u z (EuclideanSpace.single 0 1)) =
        G z (fderiv ℝ u z (EuclideanSpace.single 1 1))
          (fderiv ℝ u z (EuclideanSpace.single 1 1)) ∧
      G z (fderiv ℝ u z (EuclideanSpace.single 0 1))
        (fderiv ℝ u z (EuclideanSpace.single 1 1)) = 0)
    (hgrowth : ∀ z ∈ ball (0 : aW) R ∩ {z | 0 < z 1},
      ‖∑ i : Fin 2, fderiv ℝ (fderiv ℝ u) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖ ≤
        C * ∑ i : Fin 2, ‖fderiv ℝ u z (EuclideanSpace.single i 1)‖ ^ 2)
    (avF : ∀ x ∈ closedBall (0 : aW) (R / 4),
      ∀ r : ℝ, 0 < r → r ≤ R / 4 →
      (∫ z in closedBall x r, ∑ i : Fin 2, ‖V i z‖ ^ 2) ≤ Lambda * r ^ (2 * beta)) :
    ContDiffOn ℝ 1 u (closedBall (0 : aW) (R / 256) ∩ {z | 0 ≤ z 1}) := by
  have hUK : (ball (0 : aW) R ∩ {z : aW | 0 < z 1}) ⊆
      (closedBall (0 : aW) R ∩ {z : aW | 0 ≤ z 1}) :=
    fun z hz => ⟨ball_subset_closedBall hz.1, (show 0 < z 1 from hz.2).le⟩
  have a95 := utv hR u V hu hV aaj hsmooth hc
    hC hH aam aA9 aru j hzero G jG j4
    (fun z hz => d7 z (hUK hz)) aD2 hgrowth avF
  let r := R / 64
  have hr : 0 < r := by dsimp only [r]; positivity
  have a9N : r ≤ R / 2 := by dsimp only [r]; linarith
  have hrR : r ≤ R := by dsimp only [r]; linarith
  have hK : (closedBall (0 : aW) r ∩ {z : aW | 0 ≤ z 1}) ⊆
      (closedBall (0 : aW) R ∩ {z : aW | 0 ≤ z 1}) :=
    fun z hz => ⟨closedBall_subset_closedBall hrR hz.1, hz.2⟩
  have hU : (ball (0 : aW) r ∩ {z : aW | 0 < z 1}) ⊆
      (ball (0 : aW) R ∩ {z : aW | 0 < z 1}) :=
    fun z hz => ⟨ball_subset_ball hrR hz.1, hz.2⟩
  have hpos : ∀ z ∈ closedBall (0 : aW) r ∩ {z : aW | 0 ≤ z 1},
      ∀ v : Qc ℝ (Fin N), v ≠ 0 → 0 < G z v v := by
    intro z hz v hv
    exact (mul_pos jG (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
      ((d7 z (hK hz)).2.1 v)
  have ax8 := utw hr u
    (hc.mono (fun z hz => closedBall_subset_closedBall a9N hz.1))
    ((hsmooth.mono hU).of_le (by simp)) G (hG.mono hK)
    (fun z hz => (d7 z (hK hz)).1) hpos
    (fun z hz => aD2 z (hU hz)) j a95
  have aiw : r / 4 = R / 256 := by dsimp only [r]; ring
  simpa only [aiw] using ax8
end PoincareMT
end
end
section
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology
namespace PoincareMT.agK
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
private theorem ukO
    (g : RiemannianMetric 2 Plane) (J : Plane → Plane →L[ℝ] ℝ) (x v w : Plane)
    (adx : 0 < J x v) (aks : J x w = 0)
    (hdet : 0 < v 0 * w 1 - v 1 * w 0) :
    0 < eMU g J x w := by
  let Z := (g.jd x).inverse (J x)
  let rho := g.zR id x
  have hinv : (g.jd x).IsInvertible := by
    convert! g.akx x
  have ays : g.inner x Z Z = J x Z := by
    exact congrArg (fun A : Plane →L[ℝ] ℝ => A Z) (hinv.self_apply_inverse (J x))
  have hZne : Z ≠ 0 := by
    intro hz
    have h := hinv.self_apply_inverse (J x)
    change g.jd x Z = J x at h
    rw [hz, map_zero] at h
    have hv := congrArg (fun A : Plane →L[ℝ] ℝ => A v) h
    simp only [zero_apply] at hv
    exact adx.ne' hv.symm
  have hE : 0 < J x Z := by
    rw [← ays]
    exact g.pos x Z hZne
  have jD : 0 < rho := (g.aFq (f := id)
    contMDiffAt_id (by simpa using Function.injective_id)).2
  have dmA :
      J x v * eMU g J x w -
        J x w * eMU g J x v =
      (v 0 * w 1 - v 1 * w 0) * rho * J x Z := by
    rw [q6.d3K (J x) v, q6.d3K (J x) w,
      q6.d3K (J x) Z]
    simp only [eMU, q6.crh,
      add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj]
    change _ = (v 0 * w 1 - v 1 * w 0) * rho *
      (J x (EuclideanSpace.basisFun (Fin 2) ℝ 0) * Z 0 +
        J x (EuclideanSpace.basisFun (Fin 2) ℝ 1) * Z 1)
    dsimp only [Z, rho]
    ring
  rw [aks, zero_mul, sub_zero] at dmA
  have ad7 : 0 < J x v * eMU g J x w := by
    rw [dmA]
    exact mul_pos (mul_pos hdet jD) hE
  exact (mul_pos_iff_of_pos_left adx).mp ad7
variable {g : RiemannianMetric 2 Plane} (D : aO g)
theorem k8k
    {H : Plane → ℝ} {J : Plane → Plane →L[ℝ] ℝ} (hHc : Continuous H)
    (hHs : Qo (𝓡 2) 𝓘(ℝ, ℝ) ∞ H aaP)
    (ab7 : ∀ x ∈ aaP, D.laplacian H x = 0)
    (hinner : ∀ x : Plane, ‖x‖ = 1 → H x = 0)
    (o9 : ∀ x : Plane, ‖x‖ = 2 → H x = 1)
    (hJc : ContinuousOn J (closure aaP))
    (bi1 : EqOn J (fderiv ℝ H) aaP)
    {r : ℝ} (hr : r = 1 ∨ r = 2) (t : ℝ) :
    0 < clA g J (r, t) (0, 1) := by
  have hrad := ukP D hHc hHs ab7 hinner o9
    hJc bi1 hr t
  have aks := ukQ hHc hHs hinner o9
    hJc bi1 hr t
  apply ukO g J (afM (r, t))
    (fderiv ℝ afM (r, t) (1, 0))
    (fderiv ℝ afM (r, t) (0, 1)) hrad aks
  rw [k79]
  have hrpos : 0 < r := by rcases hr with rfl | rfl <;> norm_num
  exact mul_pos (mul_pos (by norm_num) Real.pi_pos) hrpos
end PoincareMT.agK
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
open aeO
namespace PoincareMT
theorem uO6
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma) {T r b : ℝ}
    (hr : 0 < r) (hrT : r < T) (hb : b ∈ Ioo (0 : ℝ) T)
    (terminal : Bool) (o8 : (if terminal then b else r) < if terminal then T - r else b)
    (hinj : InjOn gamma (Icc 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    {K U V Z O : Set d6} (hK : IsCompact K)
    (cQK : ∀ t ∈ Ioo (0 : ℝ) T, gamma t ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = gamma '' Icc 0 T ∪ K) (hfV : frontier V = frontier U)
    (acX : ∀ t ∈ Ioo (0 : ℝ) T, ∀ᶠ z in 𝓝[>] (0 : ℝ),
      gamma t + z • ajJ (deriv gamma t) ∈ U)
    (H : OpenPartialHomeomorph (ℝ × ℝ) d6)
    (F : Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    (positive vertical : Bool)
    (hsource : ∀ i,
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ (F i).source)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (F i).source)
    (hFi : ∀ i, ContDiffOn ℝ ∞ (F i).symm (F i).target)
    (fO : ∀ i, ∀ s ∈ Icc (0 : ℝ) r,
      F i (s, 0) = H (aey 0 i (s, 0)))
    (kJ : ∀ i, ∀ s ∈ Icc (0 : ℝ) r,
      F i (0, s) = H (aey 0 i (0, s)))
    (ahd : ∀ i, ∀ t : ℝ, F i ((1 - t) * r, t * r) =
      (1 - t) • F i (r, 0) + t • F i (0, r))
    (aus : ∀ i,
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆
        H '' (H.source ∩ (aey 0 i) ''
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (mJ : ∀ s : ℝ, H (if vertical then (0, s) else (s, 0)) =
      gamma (if terminal then T - s else s))
    (htip : (if vertical then ((0 : ℝ), r) else (r, 0)) ∈ H.source)
    (L : (ℝ × ℝ) ≃L[ℝ] d6)
    {f : ℝ → ℝ} {a0 a1 ua wa ub wb ra rb : ℝ} (ha01 : a0 < a1)
    (B : ajc
      (m8.trans L).toHomeomorph.toOpenPartialHomeomorph
      f a0 a1 ua wa ub wb ra rb)
    (hbase : L (if terminal then a1 else a0, f (if terminal then a1 else a0)) = gamma b)
    (azZ : ∃ speed : ℝ, 0 < speed ∧
      deriv gamma b = speed • L (1, deriv f (if terminal then a1 else a0)))
    (adx : 0 < inner ℝ (ajJ (deriv gamma b))
      (if terminal then L (ub, wb) else L (ua, wa)))
    (jG : B.akz = if terminal then gamma '' Icc 0 b else gamma '' Icc b T)
    (hBopen : B.carrier \ B.akz ⊆ U)
    (hZ : IsClosed Z) (cAi : Z ∩ frontier U ⊆ K)
    (hO : IsOpen O)
    (d6Z : gamma '' Icc (if terminal then b else r) (if terminal then T - r else b) ⊆ O) :
    let selected := if vertical then (positive, true) else (true, positive)
    let vC := if vertical then F selected (r, 0) - F selected (0, r)
      else F selected (0, r) - F selected (r, 0)
    let rho := if terminal then rb else ra
    let w := if terminal then L (ub, wb) else L (ua, wa)
    let C := ⋃ i, ⋃ (_ : if positive then i = (true, true) else i ≠ (true, true)),
      F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
    let P := B.carrier ∪ Z
    C ⊆ closure U → Disjoint C P →
    C ∩ frontier U ⊆ (fun s => gamma (if terminal then T - s else s)) '' Icc 0 r ∪ K →
    (∃ W : Set d6, IsOpen W ∧
      gamma (if terminal then T else 0) ∈ W ∧ W ∩ closure U ⊆ C) →
    ∃ d : ℝ → d6,
      d (if terminal then T - r else r) = vC ∧ d b = rho • w ∧
      (∀ z ∈ Icc (0 : ℝ) 1,
        gamma (if terminal then T - r else r) +
          z • d (if terminal then T - r else r) ∈ C) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, gamma b + z • d b ∈ P) ∧
      ∃ (n : ℕ) (c : Fin (n + 1) → ℝ)
        (R : Fin n → d6 ≃L[ℝ] (ℝ × ℝ))
        (G : Fin n → OpenPartialHomeomorph ℝ ℝ) (g : Fin n → ℝ → ℝ),
        0 < n ∧ StrictMono c ∧ c 0 = (if terminal then b else r) ∧
        c (Fin.last n) = (if terminal then T - r else b) ∧
        ∃ epsilon > 0, epsilon ≤ 1 ∧
          ∀ lengths : Fin (n + 1) → ℝ, (∀ k, lengths k ∈ Ioo (0 : ℝ) epsilon) →
            ∃ D : ∀ i : Fin n,
              ajc
                (m8.trans (R i).symm).toHomeomorph.toOpenPartialHomeomorph
                (g i) (G i (c i.castSucc)) (G i (c i.succ))
                (R i (d (c i.castSucc))).1 (R i (d (c i.castSucc))).2
                (R i (d (c i.succ))).1 (R i (d (c i.succ))).2
                (lengths i.castSucc) (lengths i.succ),
              (∀ i, (D i).carrier ⊆ O) ∧
              (∀ i, (D i).akz = gamma '' Icc (c i.castSucc) (c i.succ) ∧
                (D i).akV = segment ℝ (gamma (c i.castSucc))
                  (gamma (c i.castSucc) + lengths i.castSucc • d (c i.castSucc)) ∧
                (D i).ajW = segment ℝ (gamma (c i.succ))
                  (gamma (c i.succ) + lengths i.succ • d (c i.succ)) ∧
                (D i).carrier ⊆ closure U ∧ (D i).carrier \ (D i).akz ⊆ U) ∧
              (∀ i j : Fin n, i.succ < j.castSucc → Disjoint (D i).carrier (D j).carrier) ∧
              (∀ i j : Fin n, i.succ = j.castSucc →
                (D i).carrier ∩ (D j).carrier = segment ℝ (gamma (c i.succ))
                  (gamma (c i.succ) + lengths i.succ • d (c i.succ))) ∧
              (∀ i, (C ∪ P) ∩ (D i).carrier =
                (if c i.castSucc = (if terminal then b else r) then (D i).akV else ∅) ∪
                  (if c i.succ = (if terminal then T - r else b) then (D i).ajW else ∅)) ∧
              ∀ p ∈ (if terminal then Ioc b T else Ico 0 b),
                ∃ W : Set d6, IsOpen W ∧ gamma p ∈ W ∧
                  W ∩ closure U ⊆ C ∪ ⋃ i, (D i).carrier := by
  classical
  intro selected vC rho w C P aBf hCP bao aij
  let a := if terminal then b else r
  let q := if terminal then T - r else b
  let cap := if terminal then T - r else r
  have ha : 0 < a := by cases terminal <;> first | exact hr | exact hb.1
  have hq : q < T := by cases terminal <;> first | exact hb.2 | exact sub_lt_self T hr
  have hcap : cap ∈ Ioo (0 : ℝ) T := by
    cases terminal
    · exact ⟨hr, hrT⟩
    · exact ⟨sub_pos.mpr hrT, sub_lt_self T hr⟩
  have hcb : cap ≠ b := by
    cases terminal
    · exact ne_of_lt o8
    · exact ne_of_gt o8
  have jD : 0 < rho := by
    cases terminal
    · exact B.dNY
    · exact B.erL
  have bSD : IsClosed C := by
    apply IsCompact.isClosed
    apply isCompact_iUnion
    intro i
    apply isCompact_iUnion
    intro _
    exact d6Y (F i) (hsource i)
  have a98 : IsClosed P := B.aoL.union hZ
  have oIe (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : gamma t ∈ frontier U := by
    rw [cW]
    exact Or.inl ⟨t, ht, rfl⟩
  have oIf (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) : gamma t ∉ Z :=
    fun hz => cQK t ht (cAi ⟨hz, oIe t (Ioo_subset_Icc_self ht)⟩)
  have aeG : if positive then selected = (true, true) else selected ≠ (true, true) := by
    cases vertical <;> cases positive <;> simp [selected]
  have cs8 :
      F selected '' {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ r} ⊆ C :=
    fun _ hz => mem_iUnion.mpr ⟨selected, mem_iUnion.mpr ⟨aeG, hz⟩⟩
  have dQz (s : ℝ) (hs : s ∈ Icc (0 : ℝ) r) :
      F selected (if vertical then (0, s) else (s, 0)) =
        gamma (if terminal then T - s else s) := by
    cases hv : vertical
    · calc
        F selected (s, 0) = H (s, 0) := by
          simpa [selected, hv, awP] using fO (true, positive) s hs
        _ = gamma (if terminal then T - s else s) := by simpa [hv] using mJ s
    · calc
        F selected (0, s) = H (0, s) := by
          simpa [selected, hv, awP] using kJ (positive, true) s hs
        _ = gamma (if terminal then T - s else s) := by simpa only [hv, if_true] using mJ s
  have hvC : 0 < inner ℝ (ajJ (deriv gamma cap)) vC :=
    oFH hg hinj l7 hK cQK hU hV hUV cW hfV
      acX hr hrT (F selected) (hsource selected) (hF selected) (hFi selected)
      (ahd selected) (cs8.trans aBf) terminal vertical dQz
  have eN9 (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : gamma cap + z • vC ∈ C := by
    apply cs8
    cases hv : vertical
    · refine ⟨((1 - z) * r, z * r),
        ⟨mul_nonneg (sub_nonneg.mpr hz.2) hr.le, mul_nonneg hz.1 hr.le, by dsimp; nlinarith⟩, ?_⟩
      rw [ahd]
      have b0P := dQz r ⟨hr.le, le_rfl⟩
      simp only [hv, Bool.false_eq_true, if_false] at b0P
      rw [← b0P]
      simp only [vC, hv, Bool.false_eq_true, if_false]
      module
    · refine ⟨(z * r, (1 - z) * r),
        ⟨mul_nonneg hz.1 hr.le, mul_nonneg (sub_nonneg.mpr hz.2) hr.le, by dsimp; nlinarith⟩, ?_⟩
      have he := ahd selected (1 - z)
      simp only [sub_sub_cancel] at he
      rw [he]
      have b0P := dQz r ⟨hr.le, le_rfl⟩
      simp only [hv, if_true] at b0P
      rw [← b0P]
      simp only [vC, hv, if_true]
      module
  have uO7 : (if terminal then B.ajW else B.akV) =
      segment ℝ (gamma b) (gamma b + rho • w) := by
    rw [← hbase]
    cases terminal
    · exact dmT L B
    · exact dau L B
  have lgR : (if terminal then B.ajW else B.akV) ⊆ B.carrier := by
    rw [← B.aVu terminal]
    exact (B.cPt terminal).trans B.aoL.frontier_subset
  have gwe (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : gamma b + z • (rho • w) ∈ P := by
    apply Or.inl
    apply lgR
    rw [uO7, ← d66 (gamma b) w jD.le]
    refine ⟨z * rho, ⟨mul_nonneg hz.1 jD.le, by nlinarith [hz.2]⟩, ?_⟩
    rw [smul_smul]
  obtain ⟨dA1, WC, hWC, hpC, oIg, oIh, lgS⟩ :=
    oGX hg hr H F hsource hF hFi fO kJ
      ahd aus positive terminal vertical mJ htip
  obtain ⟨d7m, WP, hWP, hpP, uO8, oIi, uO9⟩ :=
    uPa L ha01 B terminal rfl azZ adx
  have oIj : d7m w = 0 := uO8
  have uPb : ∀ z ∈ (WP ∩ Zᶜ) ∩ P, d7m (z - gamma b) ≤ 0 := by
    rintro z ⟨⟨hzW, hzZ⟩, hzB | uPc⟩
    · simpa only [hbase] using uO9 z ⟨hzB, hzW⟩
    · exact (hzZ uPc).elim
  obtain ⟨WC', hWC', hpC', oIl⟩ := jxq
    a98 hCP (by simpa only [zero_smul, add_zero] using eN9 0 (by simp))
    hWC hpC dA1 lgS
  obtain ⟨WP', hWP', hpP', oIn⟩ := jxq
    bSD hCP.symm (by simpa only [zero_smul, add_zero] using gwe 0 (by simp))
    (hWP.inter hZ.isOpen_compl) ⟨hbase ▸ hpP, oIf b hb⟩ d7m uPb
  let d : ℝ → d6 := fun t =>
    if t = cap then vC else if t = b then rho • w else ajJ (deriv gamma t)
  have hdC : d cap = vC := by simp only [d, if_pos rfl]
  have hdP : d b = rho • w := by
    change (if b = cap then vC else if b = b then rho • w
      else ajJ (deriv gamma b)) = rho • w
    rw [if_neg hcb.symm, if_pos rfl]
  have hd : ∀ t ∈ Icc a q, 0 < inner ℝ (ajJ (deriv gamma t)) (d t) := by
    intro t ht
    by_cases hc : t = cap
    · simpa only [hc, hdC] using hvC
    by_cases hp : t = b
    · simpa only [hp, hdP, real_inner_smul_right] using mul_pos jD adx
    have hreg := l7 t ⟨ha.trans_le ht.1, ht.2.trans_lt hq⟩
    have alH : ajJ (deriv gamma t) ≠ 0 := by
      intro hz
      exact hreg (ajJ.injective (by simpa only [map_zero] using hz))
    simpa only [d, if_neg hc, if_neg hp] using real_inner_self_pos.mpr alH
  have kO : ∀ t ∈ Ioo a q, gamma t ∉ C ∪ P := by
    intro t ht hmem
    have ht' : t ∈ Ioo (0 : ℝ) T := ⟨ha.trans ht.1, ht.2.trans hq⟩
    rcases hmem with hc | hB | hZ'
    · have hc' := leb hinj hrT.le cW ht'
        (cQK t ht') terminal bao hc
      cases terminal
      · exact (not_le_of_gt ht.1) hc'
      · exact (not_le_of_gt ht.2) hc'
    · have nW : gamma t ∈ B.akz := by
        by_contra hn
        exact (disjoint_frontier_iff_isOpen.mpr hU).le_bot
          ⟨oIe t (Ioo_subset_Icc_self ht'), hBopen ⟨hB, hn⟩⟩
      rw [jG] at nW
      cases terminal
      · obtain ⟨s, hs, heq⟩ := nW
        have he := hinj ⟨hb.1.le.trans hs.1, hs.2⟩ (Ioo_subset_Icc_self ht') heq
        change r < t ∧ t < b at ht
        linarith [hs.1]
      · obtain ⟨s, hs, heq⟩ := nW
        have he := hinj ⟨hs.1, hs.2.trans hb.2.le⟩ (Ioo_subset_Icc_self ht') heq
        change b < t ∧ t < T - r at ht
        linarith [hs.2]
    · exact oIf t ht' hZ'
  have arf : ∀ z ∈ Icc (0 : ℝ) 1,
      gamma a + z • d a ∈ C ∪ P ∧ gamma q + z • d q ∈ C ∪ P := by
    intro z hz
    cases terminal
    · exact ⟨Or.inl (hdC ▸ eN9 z hz), Or.inr (hdP ▸ gwe z hz)⟩
    · exact ⟨Or.inr (hdP ▸ gwe z hz), Or.inl (hdC ▸ eN9 z hz)⟩
  have oIo (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : gamma cap + z • d cap ∈ C := by
    rw [hdC]
    exact eN9 z hz
  have dAD : (if terminal then d7m else dA1) (d a) = 0 := by
    cases terminal
    · change dA1 (d cap) = 0
      rw [hdC]
      exact oIh
    · change d7m (d b) = 0
      rw [hdP, map_smul, oIj, smul_zero]
  have bkA : (if terminal then dA1 else d7m) (d q) = 0 := by
    cases terminal
    · change d7m (d b) = 0
      rw [hdP, map_smul, oIj, smul_zero]
    · change dA1 (d cap) = 0
      rw [hdC]
      exact oIh
  have htA : 0 < (if terminal then d7m else dA1) (deriv gamma a) := by
    cases terminal
    · change 0 < dA1 (deriv gamma r)
      have hn : dA1 (deriv gamma r) = 1 := oIg
      linarith
    · exact oIi
  have htB : (if terminal then dA1 else d7m) (deriv gamma q) < 0 := by
    cases terminal
    · exact oIi
    · change dA1 (deriv gamma (T - r)) < 0
      have hn : dA1 (deriv gamma (T - r)) = -1 := oIg
      linarith
  obtain ⟨n, c, R, G, g, hn, hc, dAV, cyj, epsilon, hepsilon, dmH, aQl⟩ :=
    uD0 hg ha o8 hq hinj l7 hK cQK
      hU hV hUV cW hfV acX d hd (bSD.union a98) kO arf
      (if terminal then d7m else dA1) (if terminal then dA1 else d7m)
      dAD bkA htA htB
      (WA := if terminal then WP' else WC') (WB := if terminal then WC' else WP')
      (by cases terminal <;> assumption) (by cases terminal <;> assumption)
      (by cases terminal <;> assumption) (by cases terminal <;> assumption)
      (by
        intro z hz
        cases terminal
        · exact oIl z ⟨hz.2, hz.1⟩
        · exact oIn z ⟨hz.2, hz.1.elim Or.inr Or.inl⟩)
      (by
        intro z hz
        cases terminal
        · exact oIn z ⟨hz.2, hz.1.elim Or.inr Or.inl⟩
        · exact oIl z ⟨hz.2, hz.1⟩) hO d6Z
  obtain ⟨delta, hdelta, tO⟩ := oFF
    hg hr hrT hinj l7 hK cQK hU hV hUV cW (hfV.trans cW)
      H F hsource hF hFi fO kJ ahd aus positive terminal vertical
      mJ htip (d cap) aBf
  refine ⟨d, hdC, hdP, oIo, ?_, n, c, R, G, g, hn, hc, dAV, cyj,
    min epsilon delta, lt_min hepsilon hdelta, (min_le_left _ _).trans dmH, ?_⟩
  · intro z hz
    simpa only [hdP] using gwe z hz
  intro lengths dOv
  have cQ (k : Fin (n + 1)) : lengths k ∈ Ioo (0 : ℝ) epsilon :=
    ⟨(dOv k).1, (dOv k).2.trans_le (min_le_left _ _)⟩
  obtain ⟨D, hDO, hD, uPd, oIp, hCD⟩ := aQl lengths cQ
  have j8 (k : Fin (n + 1)) : c k ∈ Icc a q := by
    constructor
    · simpa only [dAV] using hc.monotone (Fin.zero_le k)
    · simpa only [cyj] using hc.monotone (Fin.le_last k)
  have h9G (i : Fin n) : (D i).akz ⊆ gamma '' Icc 0 T := by
    rw [(hD i).1]
    exact image_mono (Icc_subset_Icc (ha.le.trans (j8 i.castSucc).1)
      ((j8 i.succ).2.trans hq.le))
  have eNG (i : Fin n) (e : Bool) :
      ((D i).ajE e).map 0 = gamma (c (if e then i.succ else i.castSucc)) := by
    cases e
    · rw [erC]
      have h := dmT (R i).symm (D i)
      simp only [Prod.eta, (R i).symm_apply_apply] at h
      exact dQl (h.symm.trans (hD i).2.1)
    · rw [d65]
      have h := dau (R i).symm (D i)
      simp only [Prod.eta, (R i).symm_apply_apply] at h
      exact dQl (h.symm.trans (hD i).2.2.1)
  have lgT (i : Fin n) (e : Bool) :
      ((D i).ajE e).map '' Icc (0 : ℝ) 1 =
        (fun u : ℝ => gamma (c (if e then i.succ else i.castSucc)) +
          u • d (c (if e then i.succ else i.castSucc))) ''
            Icc 0 (lengths (if e then i.succ else i.castSucc)) := by
    rw [(D i).aVu]
    cases e
    · rw [if_neg Bool.false_ne_true, (hD i).2.1]
      exact (d66 _ _ (cQ _).1.le).symm
    · rw [if_pos rfl, (hD i).2.2.1]
      exact (d66 _ _ (cQ _).1.le).symm
  have uPe (i : Fin n) : C ∩ (D i).carrier ⊆ (D i).akV ∪ (D i).ajW := by
    apply (inter_subset_inter_left _ (subset_union_left : C ⊆ C ∪ P)).trans
    rw [hCD i]
    split_ifs <;> simp
  let idx : Fin n := if terminal then ⟨n - 1, by omega⟩ else ⟨0, hn⟩
  let k : Fin (n + 1) := if terminal then idx.succ else idx.castSucc
  have hk : c k = cap := by
    cases terminal
    · exact dAV
    · have he : k = Fin.last n := Fin.ext (by dsimp [k, idx]; omega)
      exact he ▸ cyj
  have hjoin : ∃ W : Set d6, IsOpen W ∧ gamma cap ∈ W ∧
      W ∩ closure U ⊆ C ∪ ⋃ i, (D i).carrier := by
    have aYT : ((D idx).ajE terminal).map 0 = gamma cap :=
      (eNG idx terminal).trans (congrArg gamma hk)
    have bgY : ((D idx).ajE terminal).map '' Icc (0 : ℝ) 1 =
        (fun u : ℝ => gamma cap + u • d cap) '' Icc 0 (lengths k) := by
      rw [lgT]
      change (fun u : ℝ => gamma (c k) + u • d (c k)) '' Icc 0 (lengths k) = _
      rw [hk]
    have eNF : ((D idx).ajE terminal).map '' Icc (0 : ℝ) 1 ⊆ C := by
      rw [bgY]
      rintro z ⟨u, hu, rfl⟩
      exact oIo u ⟨hu.1, hu.2.trans ((cQ k).2.le.trans dmH)⟩
    obtain ⟨W, hW, hpW, hcover⟩ := tO (lengths k) (dOv k).1
      ((dOv k).2.le.trans (min_le_right _ _))
      (R idx).symm (g idx) _ _ _ _ _ _ _ _ (D idx) aYT bgY eNF
      (uPe idx) (hD idx).2.2.2.1 (hD idx).2.2.2.2 (h9G idx)
    exact ⟨W, hW, hpW, hcover.trans
      (union_subset_union cs8 (subset_iUnion (fun i => (D i).carrier) idx))⟩
  have ads (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) r) :
      ∃ W : Set d6, IsOpen W ∧
        gamma (if terminal then T - s else s) ∈ W ∧
          W ∩ closure U ⊆ C ∪ ⋃ i, (D i).carrier := by
    obtain ⟨W, hW, hpW, hcover⟩ := oFI
      hg hr hrT hinj l7 hK cQK hU hV hUV cW (hfV.trans cW)
        (F selected) (hsource selected) (hF selected) (hFi selected)
        (cs8.trans aBf) terminal vertical dQz s hs
    exact ⟨W, hW, hpW, hcover.trans (cs8.trans subset_union_left)⟩
  have agG (p : ℝ) (hp : p ∈ Ioo a q) :
      ∃ W : Set d6, IsOpen W ∧ gamma p ∈ W ∧
        W ∩ closure U ⊆ C ∪ ⋃ i, (D i).carrier := by
    obtain ⟨W, hW, hpW, hcover⟩ := oFw hg
      ha hq hinj l7 hK cQK hU hV hUV cW (hfV.trans cW)
        c hc dAV cyj R G g lengths D
        (fun i => ⟨(hD i).1, (hD i).2.1, (hD i).2.2.1⟩)
        (fun i => (hD i).2.2.2) oIp p hp
    exact ⟨W, hW, hpW, hcover.trans subset_union_right⟩
  refine ⟨D, hDO, hD, uPd, oIp, hCD, ?_⟩
  intro p hp
  cases terminal
  · change p ∈ Ico 0 b at hp
    by_cases hp0 : p = 0
    · subst p
      obtain ⟨W, hW, hpW, hcover⟩ := aij
      exact ⟨W, hW, hpW, hcover.trans subset_union_left⟩
    by_cases hpr : p < r
    · exact ads p ⟨lt_of_le_of_ne hp.1 (Ne.symm hp0), hpr⟩
    by_cases lgU : p = r
    · subst p
      exact hjoin
    exact agG p ⟨lt_of_le_of_ne (le_of_not_gt hpr) (Ne.symm lgU), hp.2⟩
  · change p ∈ Ioc b T at hp
    by_cases hpT : p = T
    · subst p
      obtain ⟨W, hW, hpW, hcover⟩ := aij
      exact ⟨W, hW, hpW, hcover.trans subset_union_left⟩
    by_cases hpr : T - r < p
    · obtain ⟨W, hW, hpW, hcover⟩ := ads (T - p)
        ⟨sub_pos.mpr (lt_of_le_of_ne hp.2 hpT), by linarith⟩
      exact ⟨W, hW, by simpa only [if_true, sub_sub_cancel] using hpW, hcover⟩
    by_cases lgU : p = T - r
    · subst p
      exact hjoin
    exact agG p ⟨hp.1, lt_of_le_of_ne (le_of_not_gt hpr) lgU⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff Manifold
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem uEe
    (F : Qb d6 d6)
    (b : AffineBasis (Fin 3) ℝ d6)
    (hFi : Qo (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    {q : d6} (hq : q ∈ F.target) (k : Fin 3) (w : d6) :
    fderiv ℝ (fun x => b.coord k (F.symm x)) q w =
      (b.coord k).linear (fderiv ℝ F.symm q w) := by
  let c : d6 →ᴬ[ℝ] ℝ :=
    { toAffineMap := b.coord k, cont := (b.coord k).continuous_of_finiteDimensional }
  have hdi : DifferentiableAt ℝ F.symm q :=
    (((contMDiffOn_iff_contDiffOn.mp hFi) q hq).contDiffAt
      (F.open_target.mem_nhds hq)).differentiableAt (by simp)
  have hd : fderiv ℝ (fun x => b.coord k (F.symm x)) q =
      c.contLinear.comp (fderiv ℝ F.symm q) :=
    (c.hasFDerivAt.comp q hdi.hasFDerivAt).fderiv
  rw [hd]
  rfl
private theorem uEf
    (b : AffineBasis (Fin 3) ℝ d6) (v : d6) :
    v = (b.coord 1).linear v • (b 1 - b 0) +
      (b.coord 2).linear v • (b 2 - b 0) := by
  have h := gpx b (v + b 0)
  have jU (k : Fin 3) :
      b.coord k (v + b 0) = (b.coord k).linear v + b.coord k (b 0) := by
    simpa only [vadd_eq_add] using (b.coord k).map_vadd (b 0) v
  simpa only [add_sub_cancel_right, jU,
    b.coord_apply_ne (by decide : (1 : Fin 3) ≠ 0),
    b.coord_apply_ne (by decide : (2 : Fin 3) ≠ 0), add_zero] using h
theorem lcG
    (F : Qb d6 d6)
    (b : AffineBasis (Fin 3) ℝ d6)
    (hF : Qo (𝓡 2) (𝓡 2) ∞ F F.source)
    (hFi : Qo (𝓡 2) (𝓡 2) ∞ F.symm F.target)
    (hsource : convexHull ℝ (range b) ⊆ F.source) (w : d6) :
    (∀ k, b.coord k (F.symm (F (b 0))) = 0 →
      0 < fderiv ℝ (fun x => b.coord k (F.symm x)) (F (b 0)) w) ↔
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
      w = a • fderiv ℝ F (b 0) (b 1 - b 0) +
        c • fderiv ℝ F (b 0) (b 2 - b 0) := by
  have hb0 : b 0 ∈ F.source := hsource (subset_convexHull ℝ _ (mem_range_self 0))
  have hqt := F.map_source hb0
  have hD : F.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨hF.mdifferentiableOn (by simp), hFi.mdifferentiableOn (by simp)⟩
  let L := fderiv ℝ F (b 0)
  let J := fderiv ℝ F.symm (F (b 0))
  have hJL (v : d6) : J (L v) = v := by
    have h := hD.symm_comp_deriv hb0
    simp only [mfderiv_eq_fderiv, TangentSpace] at h
    exact congrArg (fun A : d6 →L[ℝ] d6 => A v) h
  have hLJ (v : d6) : L (J v) = v := by
    have h := hD.comp_symm_deriv hqt
    rw [F.left_inv hb0] at h
    simp only [mfderiv_eq_fderiv, TangentSpace] at h
    exact congrArg (fun A : d6 →L[ℝ] d6 => A v) h
  have hd (k : Fin 3) :
      fderiv ℝ (fun x => b.coord k (F.symm x)) (F (b 0)) w =
        (b.coord k).linear (J w) :=
    uEe F b hFi hqt k w
  have ae5 (k i j : Fin 3) :
      (b.coord k).linear (b i - b j) = b.coord k (b i) - b.coord k (b j) :=
    (b.coord k).linearMap_vsub _ _
  constructor
  · intro mo
    have c8y := mo 1 (by
      rw [F.left_inv hb0, b.coord_apply_ne (by decide : (1 : Fin 3) ≠ 0)])
    have dlf := mo 2 (by
      rw [F.left_inv hb0, b.coord_apply_ne (by decide : (2 : Fin 3) ≠ 0)])
    rw [hd] at c8y dlf
    refine ⟨(b.coord 1).linear (J w), (b.coord 2).linear (J w), c8y, dlf, ?_⟩
    have h := congrArg L (uEf b (J w))
    rw [hLJ, map_add, map_smul, map_smul] at h
    exact h
  · rintro ⟨a, c, ha, hc, hw⟩ k hk
    have hJw : J w = a • (b 1 - b 0) + c • (b 2 - b 0) := by
      rw [hw, map_add, map_smul, map_smul, hJL, hJL]
    rw [F.left_inv hb0] at hk
    rw [hd, hJw, map_add, map_smul, map_smul, ae5, ae5]
    fin_cases k
    · norm_num [AffineBasis.coord_apply] at hk
    · simpa [AffineBasis.coord_apply, Fin.ext_iff] using ha
    · simpa [AffineBasis.coord_apply, Fin.ext_iff] using hc
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold Matrix
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
open aeO
namespace PoincareMT
theorem uFY
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma) {T : ℝ} (hT : 0 < T)
    (j6 : gamma 0 = gamma T) (hinj : InjOn gamma (Ico 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    (hind : LinearIndependent ℝ
      (![deriv gamma 0, -deriv gamma T] : Fin 2 → d6))
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V)
    (hdisj : Disjoint U V) (hfU : frontier U = gamma '' Icc 0 T)
    (hfV : frontier V = gamma '' Icc 0 T)
    (acX : ∀ t ∈ Ioo (0 : ℝ) T, ∀ᶠ z in 𝓝[>] (0 : ℝ),
      gamma t + z • ajJ (deriv gamma t) ∈ U) :
    ∃ (H : OpenPartialHomeomorph (ℝ × ℝ) d6) (r : ℝ)
      (F : Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
      (positive : Bool) (d : ℝ → d6),
      let caps (i : Bool × Bool) :=
        F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
      let C := ⋃ i, ⋃ (_ : if positive then i = (true, true) else i ≠ (true, true)), caps i
      0 < r ∧ r ≤ T / 3 ∧ (0 : ℝ × ℝ) ∈ H.source ∧ H 0 = gamma 0 ∧
      ContDiffOn ℝ ∞ H H.source ∧ ContDiffOn ℝ ∞ H.symm H.target ∧
      (∀ s : ℝ, H (s, 0) = gamma s) ∧
      (∀ s : ℝ, H (0, s) = gamma (T - s)) ∧
      (∀ i : Bool × Bool, ∀ s ∈ Icc (0 : ℝ) r,
        aey 0 i (s, 0) ∈ H.source ∧
        aey 0 i (0, s) ∈ H.source) ∧
      (∀ i,
        {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r} ⊆ (F i).source ∧
        (F i).target ⊆ H.target ∧
        ContDiffOn ℝ ∞ (F i) (F i).source ∧
        ContDiffOn ℝ ∞ (F i).symm (F i).target ∧
        (∀ s ∈ Icc (0 : ℝ) r, F i (s, 0) = H (aey 0 i (s, 0))) ∧
        (∀ s ∈ Icc (0 : ℝ) r, F i (0, s) = H (aey 0 i (0, s))) ∧
        (∀ t : ℝ, F i ((1 - t) * r, t * r) =
          (1 - t) • F i (r, 0) + t • F i (0, r)) ∧
        caps i ⊆ H '' (H.source ∩ (aey 0 i) ''
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}) ∧
        caps i ∩ H '' (H.source ∩ {q : ℝ × ℝ | q.1 = 0 ∨ q.2 = 0}) =
          H '' ((aey 0 i) ''
            ((Icc (0 : ℝ) r ×ˢ {0}) ∪ ({0} ×ˢ Icc (0 : ℝ) r)))) ∧
      IsCompact C ∧ C ⊆ closure U ∧
      C ∩ gamma '' Icc 0 T = gamma '' Icc 0 r ∪ gamma '' Icc (T - r) T ∧
      ∃ (n : ℕ) (c : Fin (n + 1) → ℝ)
        (L : Fin n → d6 ≃L[ℝ] (ℝ × ℝ))
        (G : Fin n → OpenPartialHomeomorph ℝ ℝ) (f : Fin n → ℝ → ℝ) (ell : ℝ),
        0 < n ∧ StrictMono c ∧ c 0 = r ∧ c (Fin.last n) = T - r ∧ 0 < ell ∧
        ∃ B : ∀ i : Fin n,
          ajc
            (m8.trans (L i).symm).toHomeomorph.toOpenPartialHomeomorph
            (f i) (G i (c i.castSucc)) (G i (c i.succ))
            (L i (d (c i.castSucc))).1 (L i (d (c i.castSucc))).2
            (L i (d (c i.succ))).1 (L i (d (c i.succ))).2 ell ell,
          (∀ i, (B i).akz = gamma '' Icc (c i.castSucc) (c i.succ) ∧
            (B i).akV = segment ℝ (gamma (c i.castSucc))
              (gamma (c i.castSucc) + ell • d (c i.castSucc)) ∧
            (B i).ajW = segment ℝ (gamma (c i.succ))
              (gamma (c i.succ) + ell • d (c i.succ)) ∧
            (B i).carrier ⊆ closure U ∧ (B i).carrier \ (B i).akz ⊆ U) ∧
          (∀ i j : Fin n, i.succ < j.castSucc → Disjoint (B i).carrier (B j).carrier) ∧
          (∀ i j : Fin n, i.succ = j.castSucc →
            (B i).carrier ∩ (B j).carrier = segment ℝ (gamma (c i.succ))
              (gamma (c i.succ) + ell • d (c i.succ))) ∧
          (∀ i, C ∩ (B i).carrier =
            (if c i.castSucc = r then (B i).akV else ∅) ∪
              (if c i.succ = T - r then (B i).ajW else ∅)) ∧
          ∀ p ∈ Icc (0 : ℝ) T, ∃ W : Set d6,
            IsOpen W ∧ gamma p ∈ W ∧ W ∩ closure U ⊆ C ∪ ⋃ i, (B i).carrier := by
  classical
  obtain ⟨H, r, F, W0, positive, d, hr, aSD, h0, hbase, hH, hHi, mJ, aEv,
    cQ, hF, hW0, ffa, hcompact, hsub, cQL, kS,
    n, c, L, G, f, hn, hc, fO, hlast, epsilon, hepsilon, _, aQl⟩ :=
    uDY hg hT j6 hinj l7 hind
      hU hV hdisj hfU hfV acX
  let caps (i : Bool × Bool) :=
    F i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r}
  let C := ⋃ i, ⋃ (_ : if positive then i = (true, true) else i ≠ (true, true)), caps i
  have hrT : r < T := by linarith
  have cs8 (terminal : Bool) :
      caps (if terminal then (positive, true) else (true, positive)) ⊆ C := by
    intro z hz
    refine mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨?_, hz⟩⟩
    cases positive <;> cases terminal <;> simp
  have tO (terminal : Bool) := uFj
    hg hr hrT j6 hinj l7 hU hV hdisj hfU hfV H hbase mJ aEv F
      (fun i => (hF i).1) (fun i => (hF i).2.2.1) (fun i => (hF i).2.2.2.1)
      (fun i => (hF i).2.2.2.2.1) (fun i => (hF i).2.2.2.2.2.1)
      (fun i => (hF i).2.2.2.2.2.2.1) (fun i => (hF i).2.2.2.2.2.2.2.1)
      positive terminal (d (if terminal then T - r else r)) hsub
  choose delta hdelta tO using tO
  let ell := min epsilon (min (delta false) (delta true)) / 2
  have hell : 0 < ell := half_pos (lt_min hepsilon (lt_min (hdelta false) (hdelta true)))
  have jxj : ell < epsilon := by
    dsimp [ell]
    linarith [min_le_left epsilon (min (delta false) (delta true))]
  have ldp (terminal : Bool) : ell ≤ delta terminal := by
    have hm := min_le_right epsilon (min (delta false) (delta true))
    dsimp [ell]
    cases terminal
    · linarith [min_le_left (delta false) (delta true), hdelta false]
    · linarith [min_le_right (delta false) (delta true), hdelta true]
  obtain ⟨B, hB, hsep, hadj, b5G⟩ := aQl (fun _ => ell) (fun _ => ⟨hell, jxj⟩)
  have j8 (k : Fin (n + 1)) : c k ∈ Icc r (T - r) := by
    constructor
    · simpa only [fO] using hc.monotone (Fin.zero_le k)
    · simpa only [hlast] using hc.monotone (Fin.le_last k)
  have jG (i : Fin n) : (B i).akz ⊆ gamma '' Icc 0 T := by
    rw [(hB i).1]
    exact image_mono (Icc_subset_Icc (hr.le.trans (j8 i.castSucc).1)
      ((j8 i.succ).2.trans (sub_le_self T hr.le)))
  have aO8 (i : Fin n) (terminal : Bool) :
      ((B i).ajE terminal).map 0 =
        gamma (c (if terminal then i.succ else i.castSucc)) := by
    cases terminal
    · rw [erC]
      have h := dmT (L i).symm (B i)
      simp only [Prod.eta, (L i).symm_apply_apply] at h
      exact dQl (h.symm.trans (hB i).2.1)
    · rw [d65]
      have h := dau (L i).symm (B i)
      simp only [Prod.eta, (L i).symm_apply_apply] at h
      exact dQl (h.symm.trans (hB i).2.2.1)
  have cQM (i : Fin n) (terminal : Bool) :
      ((B i).ajE terminal).map '' Icc (0 : ℝ) 1 =
        (fun u : ℝ => gamma (c (if terminal then i.succ else i.castSucc)) +
          u • d (c (if terminal then i.succ else i.castSucc))) '' Icc 0 ell := by
    rw [(B i).aVu]
    cases terminal
    · rw [if_neg Bool.false_ne_true, (hB i).2.1]
      exact (d66 _ _ hell.le).symm
    · rw [if_pos rfl, (hB i).2.2.1]
      exact (d66 _ _ hell.le).symm
  have fLp (i : Fin n) : C ∩ (B i).carrier ⊆ (B i).akV ∪ (B i).ajW := by
    rw [b5G i]
    split_ifs <;> simp
  let idx (terminal : Bool) : Fin n := if terminal then ⟨n - 1, by omega⟩ else ⟨0, hn⟩
  have fLq (terminal : Bool) :
      c (if terminal then (idx terminal).succ else (idx terminal).castSucc) =
        if terminal then T - r else r := by
    cases terminal
    · exact fO
    · have he : (idx true).succ = Fin.last n := Fin.ext (by dsimp [idx]; omega)
      exact he ▸ hlast
  have hjoin (terminal : Bool) : ∃ W : Set d6, IsOpen W ∧
      gamma (if terminal then T - r else r) ∈ W ∧
      W ∩ closure U ⊆ C ∪ ⋃ i, (B i).carrier := by
    let i := idx terminal
    have aYT : ((B i).ajE terminal).map 0 =
        gamma (if terminal then T - r else r) := (aO8 i terminal).trans
          (congrArg gamma (fLq terminal))
    have bgY : ((B i).ajE terminal).map '' Icc (0 : ℝ) 1 =
        (fun u : ℝ => gamma (if terminal then T - r else r) +
          u • d (if terminal then T - r else r)) '' Icc 0 ell := by
      rw [cQM, fLq]
    have eNF : ((B i).ajE terminal).map '' Icc (0 : ℝ) 1 ⊆ C := by
      intro z hz
      have hzint : z ∈ C ∩ (B i).carrier := by
        rw [b5G i]
        rw [(B i).aVu] at hz
        cases terminal
        · left
          have hi := fLq false
          change c i.castSucc = r at hi
          simpa only [Bool.false_eq_true, ↓reduceIte, hi, if_pos rfl] using hz
        · right
          have hi := fLq true
          change c i.succ = T - r at hi
          simpa only [Bool.false_eq_true, ↓reduceIte, hi, if_pos rfl] using hz
      exact hzint.1
    obtain ⟨W, hW, hpW, hcover⟩ := tO terminal ell hell (ldp terminal)
      (L i).symm (f i) _ _ _ _ _ _ _ _ (B i) aYT bgY eNF (fLp i)
        (hB i).2.2.2.1 (hB i).2.2.2.2 (jG i)
    refine ⟨W, hW, hpW, hcover.trans ?_⟩
    exact union_subset_union (cs8 terminal) (subset_iUnion (fun j => (B j).carrier) i)
  have ads (terminal : Bool) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) r) :
      ∃ W : Set d6, IsOpen W ∧
        gamma (if terminal then T - s else s) ∈ W ∧ W ∩ closure U ⊆ C ∪ ⋃ i, (B i).carrier := by
    let selected := if terminal then (positive, true) else (true, positive)
    have ldq : ∀ t ∈ Icc (0 : ℝ) r,
        F selected (if terminal then (0, t) else (t, 0)) =
          gamma (if terminal then T - t else t) := by
      intro t ht
      cases terminal
      · simpa [selected, awP, mJ] using
          (hF (true, positive)).2.2.2.2.1 t ht
      · simpa [selected, awP, aEv] using
          (hF (positive, true)).2.2.2.2.2.1 t ht
    obtain ⟨W, hW, hpW, hcover⟩ := uFZ
      hg hr hrT j6 hinj l7 hU hV hdisj hfU hfV (F selected) (hF selected).1
        (hF selected).2.2.1 (hF selected).2.2.2.1
        ((cs8 terminal).trans hsub) terminal ldq s hs
    exact ⟨W, hW, hpW, hcover.trans ((cs8 terminal).trans subset_union_left)⟩
  refine ⟨H, r, F, positive, d, hr, aSD, h0, hbase, hH, hHi, mJ, aEv,
    cQ, hF, hcompact, hsub, kS, n, c, L, G, f, ell, hn, hc, fO, hlast,
    hell, B, hB, hsep, hadj, b5G, ?_⟩
  intro p hp
  by_cases hp0 : p = 0
  · subst p
    exact ⟨W0, hW0, ffa, cQL.trans subset_union_left⟩
  by_cases hpT : p = T
  · subst p
    exact ⟨W0, hW0, j6 ▸ ffa, cQL.trans subset_union_left⟩
  by_cases hleft : p < r
  · exact ads false p ⟨lt_of_le_of_ne hp.1 (Ne.symm hp0), hleft⟩
  by_cases hright : T - r < p
  · obtain ⟨W, hW, hpW, hcover⟩ := ads true (T - p)
      ⟨sub_pos.mpr (lt_of_le_of_ne hp.2 hpT), by linarith⟩
    refine ⟨W, hW, ?_, hcover⟩
    simpa only [↓reduceIte, sub_sub_cancel] using hpW
  by_cases hpr : p = r
  · subst p
    exact hjoin false
  by_cases ldr : p = T - r
  · subst p
    exact hjoin true
  obtain ⟨W, hW, hpW, hcover⟩ := uF0 hg hr
    (sub_lt_self T hr) j6 hinj l7 hU hV hdisj hfU hfV c hc fO hlast L G f
      (fun _ => ell) B (fun i => ⟨(hB i).1, (hB i).2.1, (hB i).2.2.1⟩)
      (fun i => (hB i).2.2.2) hadj p
      ⟨lt_of_le_of_ne (le_of_not_gt hleft) (Ne.symm hpr),
        lt_of_le_of_ne (le_of_not_gt hright) ldr⟩
  exact ⟨W, hW, hpW, hcover.trans subset_union_right⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Topology ContDiff
open PoincareMT.Topology.Surface
namespace PoincareMT
theorem uGV
    (gamma : Bool → ℝ → d6) (T b : Bool → ℝ)
    (hg : ∀ e, ContDiff ℝ ∞ (gamma e)) (hb : ∀ e, b e ∈ Ioo (0 : ℝ) (T e))
    {speed : ℝ} (oM : 0 < speed) (hinj : ∀ e, InjOn (gamma e) (Icc 0 (T e)))
    (hjoin : gamma false (T false) = gamma true 0)
    (hreg : deriv (gamma false) (T false) ≠ 0)
    (aks : deriv (gamma true) 0 = speed • deriv (gamma false) (T false))
    (hab : ∀ x ∈ Icc 0 (T false), ∀ y ∈ Icc 0 (T true),
      gamma false x = gamma true y → x = T false ∧ y = 0)
    (l7 : ∀ e, ∀ t ∈ Ioo (0 : ℝ) (T e), deriv (gamma e) t ≠ 0)
    {K U V : Set d6} (hK : Qe K)
    (hpK : gamma false (T false) ∉ K)
    (kO : ∀ e, ∀ t ∈ Ioo (0 : ℝ) (T e), gamma e t ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ K) (hfV : frontier V = frontier U)
    (P : daz gamma T b U) :
    ∃ delta > 0, ∀ sa ∈ Ioo (0 : ℝ) delta, ∀ z ∈ Ioo (0 : ℝ) delta,
      ∀ sb ∈ Ioo (0 : ℝ) delta,
        ∃ Q : daz gamma T b U,
          Q.direction = P.direction ∧ Q.cfV = sa ∧
          Q.d68 = z ∧ Q.cfW = sb ∧
          (∀ e, ∀ q, (Q.rE e).coordinates q = (P.rE e).coordinates q) ∧
          (∀ e, (Q.rE e).carrier ⊆ (P.rE e).carrier) ∧
          (∀ e : Bool,
            (Q.rE e).carrier ∩ (if e then (P.rE e).ajW else (P.rE e).akV) =
              (if e then (Q.rE e).ajW else (Q.rE e).akV)) ∧
          ∀ e : Bool, ∀ p ∈ (if e then Ico 0 (b e) else Ioc (b e) (T e)),
            ∃ W : Set d6, IsOpen W ∧ gamma e p ∈ W ∧
              W ∩ closure U ⊆ (Q.rE false).carrier ∪ (Q.rE true).carrier := by
  obtain ⟨delta, hdelta, amm⟩ := uGa
    (hg false) (hg true) (hb false).1 (hb false).2 (hb true).1 (hb true).2 oM
    (hinj false) (hinj true) hjoin hreg aks hab (l7 false) (l7 true)
    hK hpK (kO false) (kO true) hU hV hUV cW hfV (P.frame false) (P.frame true)
    (P.increasing false) (P.increasing true) (P.rE false) (P.rE true)
    (P.b4l false) (P.b4m false) (P.b4l true) (P.b4m true)
    (by simp only [Prod.eta, ContinuousLinearEquiv.apply_symm_apply])
    (by simp only [Prod.eta, ContinuousLinearEquiv.apply_symm_apply])
    (P.dAN false) (P.dAN true) (P.occupied false) (P.occupied true)
    (P.cQP false) (P.cQP true) P.intersection
  refine ⟨delta, hdelta, ?_⟩
  intro sa hsa z hz sb hsb
  obtain ⟨Q0, Q1, uGW, uGX, cAd, cQR, _, _, h9M, hsub1,
      hU0, hU1, ldO, ldP, eNO, gvG, _, _, hinter, cQL, dQn⟩ :=
    amm sa hsa z hz sb hsb
  let Q : daz gamma T b U :=
    { frame := P.frame
      graph := P.graph
      left := P.left
      right := P.right
      increasing := P.increasing
      direction := P.direction
      cfV := sa
      d68 := z
      cfW := sb
      rE := fun e => Bool.rec Q0 Q1 e
      b4l := P.b4l
      b4m := P.b4m
      transverse := P.transverse
      tangent := P.tangent
      dAN := by
        intro e
        cases e
        · exact cAd
        · exact cQR
      occupied := by
        intro e
        cases e
        · exact hU0
        · exact hU1
      cQP := by
        intro e
        cases e
        · exact ldO
        · exact ldP
      intersection := hinter }
  refine ⟨Q, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro e q
    cases e
    · exact uGW q
    · exact uGX q
  · intro e
    cases e
    · exact h9M
    · exact hsub1
  · intro e
    cases e
    · exact eNO
    · exact gvG
  · intro e p hp
    cases e
    · exact cQL p hp
    · exact dQn p hp
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
namespace PoincareMT
theorem uKM
    (gamma : Bool → ℝ → d6) (sigma : ℝ → d6)
    (T : Bool → ℝ) {S speed : ℝ} (hg : ∀ e, ContDiff ℝ ∞ (gamma e))
    (hs : Continuous sigma) (hT : ∀ e, 0 < T e) (hS : 0 < S) (oM : 0 < speed)
    (hinj : ∀ e, InjOn (gamma e) (Icc 0 (T e)))
    (hjoin : gamma false (T false) = gamma true 0)
    (hreg : deriv (gamma false) (T false) ≠ 0)
    (aks : deriv (gamma true) 0 = speed • deriv (gamma false) (T false))
    (hab : ∀ x ∈ Icc 0 (T false), ∀ y ∈ Icc 0 (T true),
      gamma false x = gamma true y → x = T false ∧ y = 0)
    (has : ∀ x ∈ Icc 0 (T false), ∀ y ∈ Icc 0 S,
      gamma false x = sigma y → x = 0 ∧ y = 0)
    (hbs : ∀ x ∈ Icc 0 (T true), ∀ y ∈ Icc 0 S,
      gamma true x = sigma y → x = T true ∧ y = S)
    (l7 : ∀ t ∈ Ioo (0 : ℝ) (T false), deriv (gamma false) t ≠ 0)
    {U V : Set d6} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (cW : frontier U = gamma false '' Icc 0 (T false) ∪
      gamma true '' Icc 0 (T true) ∪ sigma '' Icc 0 S)
    (hfV : frontier V = frontier U)
    (acX : ∀ t ∈ Ioo (0 : ℝ) (T false), ∀ᶠ z in 𝓝[>] (0 : ℝ),
      gamma false t + z • ajJ (deriv (gamma false) t) ∈ U)
    (C : bFA gamma sigma T S U) :
    ∃ b : Bool → ℝ, (∀ e, b e ∈ Ioo (0 : ℝ) (T e)) ∧
      (∀ e : Bool, (if e then b e else C.radius e) <
        if e then T e - C.radius e else b e) ∧
      ∃ P : daz gamma T b U,
        P.direction = ajJ (deriv (gamma false) (T false)) ∧
        ∀ e, (P.rE e).carrier ⊆
          (C.carrier false ∪ C.carrier true ∪ sigma '' Icc 0 S)ᶜ := by
  classical
  obtain ⟨_, _, epsilon, hepsilon, lfy, uKN, hb0, hb1,
      L, R, f, g, a0, a1, c0, c1, ha, hc, jxK, uKO, uKP, dxR,
      uKQ, uKR, fGt, lak, cutoff, aix, aQl⟩ :=
    uKS (hg false) (hg true) hs
      (hT false) (hT true) hS oM (C.cHP false) (C.cHP true)
      (hinj false) (hinj true) hjoin hreg aks hab has hbs l7
      hU hV hUV cW hfV acX (C.compact false) (C.compact true)
      (C.b5F false).subset (C.b5F true).subset
  let rho := cutoff / 2
  have jD : rho ∈ Ioo (0 : ℝ) cutoff := ⟨half_pos aix, half_lt_self aix⟩
  obtain ⟨B0, B1, cAd, cQR, hO0, hO1, h9M, hsub1, ldO, ldP,
      _, _, _, _, hinter, _⟩ := aQl rho jD rho jD rho jD
  let b : Bool → ℝ := fun e => if e then epsilon else T false - epsilon
  let frame : Bool → (ℝ × ℝ) ≃L[ℝ] d6 := fun e => if e then R else L
  let graph : Bool → ℝ → ℝ := fun e => if e then g else f
  let left : Bool → ℝ := fun e => if e then c0 else a0
  let right : Bool → ℝ := fun e => if e then c1 else a1
  let P : daz gamma T b U :=
    { frame := frame
      graph := graph
      left := left
      right := right
      increasing := by
        intro e
        cases e
        · exact ha
        · exact hc
      direction := ajJ (deriv (gamma false) (T false))
      cfV := rho
      d68 := rho
      cfW := rho
      rE := fun e => Bool.rec B0 B1 e
      b4l := by
        intro e
        cases e
        · exact jxK
        · exact uKP
      b4m := by
        intro e
        cases e
        · exact uKO
        · exact dxR
      transverse := by
        intro e
        cases e
        · exact uKQ
        · exact uKR
      tangent := by
        intro e
        cases e
        · exact fGt
        · exact lak
      dAN := by
        intro e
        cases e
        · exact cAd
        · exact cQR
      occupied := by
        intro e
        cases e
        · exact h9M
        · exact hsub1
      cQP := by
        intro e
        cases e
        · exact ldO
        · exact ldP
      intersection := hinter }
  refine ⟨b, ?_, ?_, P, rfl, ?_⟩
  · intro e
    cases e
    · exact ⟨hb0, sub_lt_self _ hepsilon⟩
    · exact ⟨hepsilon, hb1⟩
  · intro e
    cases e
    · exact lfy
    · exact uKN
  · intro e
    cases e
    · exact hO0
    · exact hO1
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff Manifold
open Poincare.Topology.Plane.Curves PoincareMT.Topology.Surface
open aeO
namespace PoincareMT
theorem uLJ
    {gamma : ℝ → d6} (hg : ContDiff ℝ ∞ gamma) {T : ℝ}
    (hinj : InjOn gamma (Icc 0 T))
    (l7 : ∀ t ∈ Ioo (0 : ℝ) T, deriv gamma t ≠ 0)
    {K U V : Set d6} (hK : IsCompact K)
    (kO : ∀ t ∈ Ioo (0 : ℝ) T, gamma t ∉ K)
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V)
    (hfU : frontier U = gamma '' Icc 0 T ∪ K) (hfV : frontier V = frontier U)
    (acX : ∀ t ∈ Ioo (0 : ℝ) T, ∀ᶠ z in 𝓝[>] (0 : ℝ),
      gamma t + z • ajJ (deriv gamma t) ∈ U)
    (r : Bool → ℝ) (hr : ∀ e, 0 < r e) (aSD : ∀ e, r e ≤ T / 3)
    (H : Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    (F : Bool → Bool × Bool → OpenPartialHomeomorph (ℝ × ℝ) d6)
    (positive vertical : Bool → Bool)
    (hsource : ∀ e i,
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e} ⊆ (F e i).source)
    (hF : ∀ e i, ContDiffOn ℝ ∞ (F e i) (F e i).source)
    (hFi : ∀ e i, ContDiffOn ℝ ∞ (F e i).symm (F e i).target)
    (fO : ∀ e i, ∀ s ∈ Icc (0 : ℝ) (r e),
      F e i (s, 0) = H e (aey 0 i (s, 0)))
    (kJ : ∀ e i, ∀ s ∈ Icc (0 : ℝ) (r e),
      F e i (0, s) = H e (aey 0 i (0, s)))
    (ahd : ∀ e i, ∀ t : ℝ, F e i ((1 - t) * r e, t * r e) =
      (1 - t) • F e i (r e, 0) + t • F e i (0, r e))
    (aus : ∀ e i,
      F e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e} ⊆
        H e '' ((H e).source ∩ (aey 0 i) ''
          {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2}))
    (mJ : ∀ e : Bool, ∀ s : ℝ,
      H e (if vertical e then (0, s) else (s, 0)) = gamma (if e then T - s else s))
    (htip : ∀ e : Bool,
      (if vertical e then ((0 : ℝ), r e) else (r e, 0)) ∈ (H e).source)
    {O : Set d6} (hO : IsOpen O)
    (erM : gamma '' Icc 0 T ⊆ O) :
    let C (e : Bool) := ⋃ i,
      ⋃ (_ : if positive e then i = (true, true) else i ≠ (true, true)),
        F e i '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e}
    (∀ e, C e ⊆ closure U) → Disjoint (C false) (C true) →
    (∀ e : Bool, C e ∩ frontier U ⊆
      (fun s => gamma (if e then T - s else s)) '' Icc 0 (r e) ∪ K) →
    (∀ e : Bool, ∃ W : Set d6, IsOpen W ∧
      gamma (if e then T else 0) ∈ W ∧ W ∩ closure U ⊆ C e) →
    ∃ (d : ℝ → d6) (n : ℕ) (c : Fin (n + 1) → ℝ)
      (L : Fin n → d6 ≃L[ℝ] (ℝ × ℝ))
      (G : Fin n → OpenPartialHomeomorph ℝ ℝ) (f : Fin n → ℝ → ℝ) (ell : ℝ),
      0 < n ∧ StrictMono c ∧ c 0 = r false ∧ c (Fin.last n) = T - r true ∧ 0 < ell ∧
      ∃ B : ∀ i : Fin n,
        ajc
          (m8.trans (L i).symm).toHomeomorph.toOpenPartialHomeomorph
          (f i) (G i (c i.castSucc)) (G i (c i.succ))
          (L i (d (c i.castSucc))).1 (L i (d (c i.castSucc))).2
          (L i (d (c i.succ))).1 (L i (d (c i.succ))).2 ell ell,
        (∀ i, (B i).carrier ⊆ O) ∧
        (∀ i, (B i).akz = gamma '' Icc (c i.castSucc) (c i.succ) ∧
          (B i).akV = segment ℝ (gamma (c i.castSucc))
            (gamma (c i.castSucc) + ell • d (c i.castSucc)) ∧
          (B i).ajW = segment ℝ (gamma (c i.succ))
            (gamma (c i.succ) + ell • d (c i.succ)) ∧
          (B i).carrier ⊆ closure U ∧ (B i).carrier \ (B i).akz ⊆ U) ∧
        (∀ i j : Fin n, i.succ < j.castSucc → Disjoint (B i).carrier (B j).carrier) ∧
        (∀ i j : Fin n, i.succ = j.castSucc →
          (B i).carrier ∩ (B j).carrier = segment ℝ (gamma (c i.succ))
            (gamma (c i.succ) + ell • d (c i.succ))) ∧
        (∀ i, (C false ∪ C true) ∩ (B i).carrier =
          (if c i.castSucc = r false then (B i).akV else ∅) ∪
            (if c i.succ = T - r true then (B i).ajW else ∅)) ∧
        ∀ p ∈ Icc (0 : ℝ) T, ∃ W : Set d6,
          IsOpen W ∧ gamma p ∈ W ∧
            W ∩ closure U ⊆ (C false ∪ C true) ∪ ⋃ i, (B i).carrier := by
  classical
  intro C hsub hCC kS aij
  obtain ⟨d, arf, n, c, L, G, f, hn, hc, dAV, cyj,
    epsilon, hepsilon, dmH, aQl⟩ :=
    uLS hg hinj l7 hK kO hU hV hdisj
      hfU hfV acX r hr aSD H F positive vertical hsource hF hFi fO kJ
      ahd aus mJ htip hO erM hsub hCC kS
  have hrT (e : Bool) : r e < T := by linarith [hr e, aSD e]
  let selected (e : Bool) := if vertical e then (positive e, true) else (true, positive e)
  have cs8 (e : Bool) :
      F e (selected e) '' {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ r e} ⊆ C e := by
    intro z hz
    refine mem_iUnion.mpr ⟨selected e, mem_iUnion.mpr ⟨?_, hz⟩⟩
    cases hp : positive e <;> cases hv : vertical e <;> simp [selected, hp, hv]
  have ctc (e : Bool) : C e ⊆ C false ∪ C true := by
    cases e
    · exact subset_union_left
    · exact subset_union_right
  have tO (e : Bool) := oFF
    hg (hr e) (hrT e) hinj l7 hK kO hU hV hdisj hfU (hfV.trans hfU)
      (H e) (F e) (hsource e) (hF e) (hFi e) (fO e) (kJ e)
      (ahd e) (aus e) (positive e) e (vertical e) (mJ e) (htip e)
      (d (if e then T - r e else r e)) (hsub e)
  choose delta hdelta tO using tO
  let ell := min epsilon (min (delta false) (delta true)) / 2
  have hell : 0 < ell := half_pos (lt_min hepsilon (lt_min (hdelta false) (hdelta true)))
  have jxj : ell < epsilon := by
    dsimp [ell]
    linarith [min_le_left epsilon (min (delta false) (delta true))]
  have dQh : ell ≤ 1 := jxj.le.trans dmH
  have ldp (e : Bool) : ell ≤ delta e := by
    have hm := min_le_right epsilon (min (delta false) (delta true))
    dsimp [ell]
    cases e
    · linarith [min_le_left (delta false) (delta true), hdelta false]
    · linarith [min_le_right (delta false) (delta true), hdelta true]
  obtain ⟨B, hBO, hB, hsep, hadj, b5G⟩ :=
    aQl (fun _ => ell) (fun _ => ⟨hell, jxj⟩)
  have j8 (k : Fin (n + 1)) : c k ∈ Icc (r false) (T - r true) := by
    constructor
    · simpa only [dAV] using hc.monotone (Fin.zero_le k)
    · simpa only [cyj] using hc.monotone (Fin.le_last k)
  have jG (i : Fin n) : (B i).akz ⊆ gamma '' Icc 0 T := by
    rw [(hB i).1]
    exact image_mono (Icc_subset_Icc ((hr false).le.trans (j8 i.castSucc).1)
      ((j8 i.succ).2.trans (sub_le_self T (hr true).le)))
  have aO8 (i : Fin n) (e : Bool) :
      ((B i).ajE e).map 0 = gamma (c (if e then i.succ else i.castSucc)) := by
    cases e
    · rw [erC]
      have h := dmT (L i).symm (B i)
      simp only [Prod.eta, (L i).symm_apply_apply] at h
      exact dQl (h.symm.trans (hB i).2.1)
    · rw [d65]
      have h := dau (L i).symm (B i)
      simp only [Prod.eta, (L i).symm_apply_apply] at h
      exact dQl (h.symm.trans (hB i).2.2.1)
  have cQM (i : Fin n) (e : Bool) :
      ((B i).ajE e).map '' Icc (0 : ℝ) 1 =
        (fun u : ℝ => gamma (c (if e then i.succ else i.castSucc)) +
          u • d (c (if e then i.succ else i.castSucc))) '' Icc 0 ell := by
    rw [(B i).aVu]
    cases e
    · rw [if_neg Bool.false_ne_true, (hB i).2.1]
      exact (d66 _ _ hell.le).symm
    · rw [if_pos rfl, (hB i).2.2.1]
      exact (d66 _ _ hell.le).symm
  have fLp (e : Bool) (i : Fin n) :
      C e ∩ (B i).carrier ⊆ (B i).akV ∪ (B i).ajW := by
    apply (inter_subset_inter_left _ (ctc e)).trans
    rw [b5G i]
    split_ifs <;> simp
  let idx (e : Bool) : Fin n := if e then ⟨n - 1, by omega⟩ else ⟨0, hn⟩
  have fLq (e : Bool) :
      c (if e then (idx e).succ else (idx e).castSucc) = if e then T - r e else r e := by
    cases e
    · exact dAV
    · have he : (idx true).succ = Fin.last n := Fin.ext (by dsimp [idx]; omega)
      exact he ▸ cyj
  have hjoin (e : Bool) : ∃ W : Set d6, IsOpen W ∧
      gamma (if e then T - r e else r e) ∈ W ∧
      W ∩ closure U ⊆ (C false ∪ C true) ∪ ⋃ i, (B i).carrier := by
    let i := idx e
    have aYT : ((B i).ajE e).map 0 =
        gamma (if e then T - r e else r e) :=
      (aO8 i e).trans (congrArg gamma (fLq e))
    have bgY : ((B i).ajE e).map '' Icc (0 : ℝ) 1 =
        (fun u : ℝ => gamma (if e then T - r e else r e) +
          u • d (if e then T - r e else r e)) '' Icc 0 ell := by
      rw [cQM, fLq]
    have eNF : ((B i).ajE e).map '' Icc (0 : ℝ) 1 ⊆ C e := by
      rw [bgY]
      rintro z ⟨u, hu, rfl⟩
      exact arf e u ⟨hu.1, hu.2.trans dQh⟩
    obtain ⟨W, hW, hpW, hcover⟩ := tO e ell hell (ldp e)
      (L i).symm (f i) _ _ _ _ _ _ _ _ (B i) aYT bgY eNF (fLp e i)
        (hB i).2.2.2.1 (hB i).2.2.2.2 (jG i)
    exact ⟨W, hW, hpW, hcover.trans (union_subset_union
      ((cs8 e).trans (ctc e)) (subset_iUnion (fun j => (B j).carrier) i))⟩
  have ads (e : Bool) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) (r e)) :
      ∃ W : Set d6, IsOpen W ∧
        gamma (if e then T - s else s) ∈ W ∧
          W ∩ closure U ⊆ (C false ∪ C true) ∪ ⋃ i, (B i).carrier := by
    have ldq : ∀ t ∈ Icc (0 : ℝ) (r e),
        F e (selected e) (if vertical e then (0, t) else (t, 0)) =
          gamma (if e then T - t else t) := by
      intro t ht
      cases hv : vertical e
      · calc
          F e (selected e) (t, 0) = H e (t, 0) := by
            simpa [selected, hv, awP] using
              fO e (true, positive e) t ht
          _ = gamma (if e then T - t else t) := by simpa [hv] using mJ e t
      · calc
          F e (selected e) (0, t) = H e (0, t) := by
            simpa [selected, hv, awP] using
              kJ e (positive e, true) t ht
          _ = gamma (if e then T - t else t) := by simpa only [hv, if_true] using mJ e t
    obtain ⟨W, hW, hpW, hcover⟩ := oFI
      hg (hr e) (hrT e) hinj l7 hK kO hU hV hdisj hfU (hfV.trans hfU)
        (F e (selected e)) (hsource e _) (hF e _) (hFi e _)
        ((cs8 e).trans (hsub e)) e (vertical e) ldq s hs
    exact ⟨W, hW, hpW,
      hcover.trans (((cs8 e).trans (ctc e)).trans subset_union_left)⟩
  refine ⟨d, n, c, L, G, f, ell, hn, hc, dAV, cyj,
    hell, B, hBO, hB, hsep, hadj, b5G, ?_⟩
  intro p hp
  by_cases hp0 : p = 0
  · subst p
    obtain ⟨W, hW, hpW, hcover⟩ := aij false
    exact ⟨W, hW, hpW, hcover.trans ((ctc false).trans subset_union_left)⟩
  by_cases hpT : p = T
  · subst p
    obtain ⟨W, hW, hpW, hcover⟩ := aij true
    exact ⟨W, hW, hpW, hcover.trans ((ctc true).trans subset_union_left)⟩
  by_cases hleft : p < r false
  · exact ads false p ⟨lt_of_le_of_ne hp.1 (Ne.symm hp0), hleft⟩
  by_cases hright : T - r true < p
  · obtain ⟨W, hW, hpW, hcover⟩ := ads true (T - p)
      ⟨sub_pos.mpr (lt_of_le_of_ne hp.2 hpT), by linarith⟩
    refine ⟨W, hW, ?_, hcover⟩
    simpa only [if_true, sub_sub_cancel] using hpW
  by_cases hpr : p = r false
  · subst p
    exact hjoin false
  by_cases ldr : p = T - r true
  · subst p
    exact hjoin true
  obtain ⟨W, hW, hpW, hcover⟩ := oFw hg
    (hr false) (sub_lt_self T (hr true)) hinj l7 hK kO hU hV hdisj hfU
      (hfV.trans hfU) c hc dAV cyj L G f (fun _ => ell) B
      (fun i => ⟨(hB i).1, (hB i).2.1, (hB i).2.2.1⟩)
      (fun i => (hB i).2.2.2) hadj p
      ⟨lt_of_le_of_ne (le_of_not_gt hleft) (Ne.symm hpr),
        lt_of_le_of_ne (le_of_not_gt hright) ldr⟩
  exact ⟨W, hW, hpW, hcover.trans subset_union_right⟩
end PoincareMT
end
end
section
attribute [local instance] PoincareMT.oY.bqh.aaR PoincareMT.oY.aJa.aaR PoincareMT.oY.a37.aa0
open Set
open scoped Manifold ContDiff
namespace PoincareMT
theorem tQ4
    {M : Type*} [Qa M] [Qg lQ M]
    [Qh (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    {a b : ℝ} (F : bY 3 M (Icc a b)) :
    jr0 F :=
  bSv.tQ5 F
    (fun q _ => tQ6 (F.metric q) (F.connection q))
    (fun q _ => tQ7 (F.metric q) (F.connection q))
end PoincareMT
end
section
open Set Filter
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.oz
variable {n : ℕ} {M : Type u} [Qa M]
  [Qg (Qc ℝ (Fin n)) M]
  [Qh (𝓡 n) ∞ M] [Qf M] [Qj M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Ql M]
theorem yzI
    (K : oz n M) (hC : ai0.{u})
    (eQ6 : ∀ t ≤ 0, ∀ x : M, ∀ v : Qk (𝓡 n) x,
      ∃ dR : ℝ,
        HasDerivWithinAt (fun s => (K.flow.connection s).aF x) dR
          (Iic 0) t ∧
        dR + 2 * (mvfderiv (𝓡 n)
          (fun y => (K.flow.connection t).aF y) x) v +
          2 * (K.flow.connection t).e4 x v v ≥ 0) :
    gED K := by
  classical
  have aDO (t : ℝ) (_ht : t ≤ 0) :
      (K.flow.connection t).adt :=
    hC.acO n M (K.flow.metric t) (K.flow.connection t)
  by_cases hcompact : CompactSpace M
  · letI : CompactSpace M := hcompact
    exact K.yzJ (aDO 0 le_rfl)
  · letI : NoncompactSpace M := not_compactSpace_iff.mp hcompact
    obtain ⟨C, bdI, hbound⟩ := K.p28 aDO
      (K.p26 eQ6)
    have avF := bY.phS
      (K.p3D (aDO 0 le_rfl)) hC K.flow K.complete
      K.au2 bdI hbound K.aqS
      K.yzG
      (K.yzH 0 le_rfl (aDO 0 le_rfl))
    intro t ht p
    exact (K.flow.metric t).p3E p
      (fun r _ => ((K.flow.metric t).cF4 (K.complete t ht) p r).ne)
      (avF t ht p).2
end PoincareMT.oz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.aFB.Positive
private theorem pbA {X : Type*} [Qa X]
    {A B S : Set X} (hB : IsOpen B) (hd : Disjoint A B)
    (hu : A ∪ B = Sᶜ) (hf : frontier A = S) : closure A = Bᶜ := by
  apply subset_antisymm (hd.closure_left hB).subset_compl_right
  intro x hx
  by_cases hxA : x ∈ A
  · exact subset_closure hxA
  · have hxS : x ∈ S := by
      by_contra hn
      have hab : x ∈ A ∪ B := hu ▸ hn
      exact hab.elim hxA hx
    exact frontier_subset_closure (hf ▸ hxS)
namespace a9e
variable {M : Type u} [Qa M]
  [Qg (Qc ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qf M] [Qj M]
  [T2Space M] [T3Space M] [SecondCountableTopology M] [Ql M]
  {K : oz 3 M}
  {S : RiemannianMetric.aHG (K.flow.metric 0)} {epsilon D R : ℝ}
  (G : a9e K S epsilon D R)
theorem pbB : closure G.inside = G.outsideᶜ :=
  pbA G.pbx G.disjoint G.lDa G.dDi
theorem v8I : closure G.outside = G.insideᶜ :=
  pbA G.cl3 G.disjoint.symm
    (union_comm G.outside G.inside |>.trans G.lDa) G.pby
theorem bF3 : interior (closure G.inside) = G.inside := by
  rw [G.pbB, interior_compl,
    G.v8I, compl_compl]
theorem bJb : frontier (closure G.inside) =
    G.b9.adU.lK := by
  calc
    frontier (closure G.inside) = closure G.inside \ G.inside := by
      rw [frontier, closure_closure, G.bF3]
    _ = frontier G.inside := G.cl3.frontier_eq.symm
    _ = G.b9.adU.lK := G.dDi
theorem v8J :
    ∃ Q : d9 (K.flow.metric 0), Q.epsilon = epsilon ∧
      Q.carrier = G.b9.adU.carrier ∧
      Q.lK = G.b9.adU.lK ∧
      Q.connection = K.flow.connection 0 ∧
      Q.scale = G.b9.adU.scale ∧
      Q.region (-Q.epsilon⁻¹) 0 ⊆ G.inside ∧
      Q.region 0 Q.epsilon⁻¹ ⊆ G.outside := by
  rcases G.sides with h | h
  · exact ⟨G.b9.adU, G.b9.aZU, rfl, rfl,
      G.b9.bPO, rfl,
      G.b9.aZU.symm ▸ h.1, G.b9.aZU.symm ▸ h.2⟩
  · refine ⟨G.b9.adU.reversed, G.b9.aZU, rfl, rfl,
      G.b9.bPO, rfl, ?_, ?_⟩
    · simpa only [d9.b1u, d9.a26,
        neg_zero, neg_neg, G.b9.aZU] using h.2
    · simpa only [d9.b1u, d9.a26,
        neg_zero, G.b9.aZU] using h.1
theorem pbr :
    ∃ Q : d9 (K.flow.metric 0),
      Q.epsilon = epsilon ∧
      Q.carrier = G.b9.adU.carrier ∧
      Q.lK = G.b9.adU.lK ∧
      Q.connection = K.flow.connection 0 ∧
      Q.scale = G.b9.adU.scale ∧
      ∀ y ∈ Q.carrier,
        y ∈ closure G.inside ↔ (Q.dD y).2 ≤ 0 := by
  obtain ⟨Q, hepsilon, o7, aaW, aeS, jg, abH, mo⟩ :=
    G.v8J
  refine ⟨Q, hepsilon, o7, aaW, aeS, jg, ?_⟩
  intro y hy
  have jU := (Q.aa3 y hy).2
  constructor
  · intro lU
    by_contra hn
    have hout : y ∈ G.outside := mo ⟨hy, lt_of_not_ge hn, jU.2⟩
    exact (G.pbB ▸ lU) hout
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact subset_closure (abH ⟨hy, jU.1, hlt⟩)
    · apply frontier_subset_closure
      rw [G.dDi, ← aaW]
      exact (Q.aDr y).mpr ⟨hy, heq⟩
theorem v8x (a : closure G.inside) :
    ∃ e : Qb M (Qc ℝ (Fin 3)),
      a.val ∈ e.source ∧
      Qo (𝓡 3) (𝓡 3) ∞ e e.source ∧
      Qo (𝓡 3) (𝓡 3) ∞ e.symm e.target ∧
      e.IsImage (closure G.inside) {y | 0 ≤ y 0} := by
  by_cases ha : a.val ∈ G.inside
  · obtain ⟨e, hae, he, hei, himg⟩ :=
      Poincare.Manifold.kFZ
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (by simp)
        (f := fun _ : M => (1 : ℝ)) continuous_const 0 a.val (by norm_num)
    refine ⟨e.restrOpen G.inside G.cl3, ⟨hae, ha⟩,
      he.mono (fun y hy => hy.1), hei.mono (fun y hy => hy.1), ?_⟩
    intro y hy
    exact iff_of_true ((himg hy.1).mpr (by norm_num)) (subset_closure hy.2)
  · obtain ⟨Q, _, _, aaW, _, _, ju⟩ := G.pbr
    apply Q.v8K (t := 0) (K := closure G.inside)
    · apply Q.abQ
      rw [aaW, ← G.dDi, G.cl3.frontier_eq]
      exact ⟨a.property, ha⟩
    · exact ju
end a9e
end PoincareMT.aFB.Positive
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nF
theorem vlv :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ (1 / 200 : ℝ) ∧
      ∀ (M : Type u) [Qa M]
        [Qg (Qc ℝ (Fin 3)) M]
        [Qh (𝓡 3) ∞ M] [Qf M] [Qj M] [T3Space M]
        (g : RiemannianMetric 3 M) (D : aO g)
        (K : axp g) (T : etJ g K),
        K.epsilon ≤ oB → IsOpen K.X → Qe (frontier K.X) →
        (∀ B : ℝ, ∃ x ∈ K.X, B < D.aF x) →
        ∀ B : ℝ, ∃ i ∈ T.iG.chain.shape.active,
          B < D.aF (T.iG.chain.b9 i).center ∧
          (T.iG.chain.b9 i).carrier ⊆ K.X ∧ (T.iG.chain.b9 i).IsSeparating := by
  obtain ⟨oB, hpos, cQ, hratio⟩ := iG.cIg.{u}
  refine ⟨oB, hpos, cQ, ?_⟩
  intro M _ _ _ _ _ ePg g D K T hepsilon hX cW aFo B
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ ePg)
  obtain ⟨B0, hB0⟩ := cW.bddAbove_image D.ayr.continuousOn
  obtain ⟨x, hx, hRx⟩ := aFo (2 * max B (2 * B0))
  have hxT := T.aCA hx
  rw [T.iG.aCZ_chain_union] at hxT
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxT
  let N := T.iG.chain.b9 i.val
  have b1r : N.epsilon ≤ oB := by
    rw [T.iG.chain.aaX i.val i.property, T.aaX]
    exact hepsilon
  have hcenter : N.center ∈ N.carrier := N.abQ N.aay
  have acM := hratio M g D N b1r x hi N.center hcenter
  have tW : max B (2 * B0) < D.aF N.center := by linarith
  have hdisj : Disjoint N.carrier (frontier K.X) := by
    apply Set.disjoint_left.mpr
    intro y hy auv
    have j4 := hB0 (mem_image_of_mem D.aF auv)
    have jG := hratio M g D N b1r N.center hcenter y hy
    have hbound := (le_max_right B (2 * B0)).trans_lt tW
    linarith
  have hsubset : N.carrier ⊆ K.X := by
    let : Ql N.carrier := Subtype.connectedSpace N.aNT
    have hclopen : IsClopen ((Subtype.val : N.carrier → M) ⁻¹' K.X) :=
      isClopen_preimage_val hX hdisj.symm
    have kL := hclopen.eq_univ
      ⟨⟨N.center, hcenter⟩, T.fhU i.val i.property⟩
    intro y hy
    have hh : (⟨y, hy⟩ : N.carrier) ∈ (univ : Set N.carrier) := mem_univ _
    rw [← kL] at hh
    exact hh
  obtain ⟨N0, hN0, hrev⟩ := T.iG.chain.selected i.val i.property
  have hsep := T.fPF N0 (T.ayI hN0)
  have ig8 : N.IsSeparating := by
    unfold d9.IsSeparating
    rw [hrev.2.2.1, hrev.2.2.2.2.1]
    exact hsep
  exact ⟨i.val, i.property, (le_max_left _ _).trans_lt tW, hsubset, ig8⟩
end PoincareMT.nF
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.nF.cgz
variable {epsilon C A D₀ D : ℝ}
  {E : amR.{u} epsilon C A D₀ D}
  {S : a70 E}
def active (L : cgz S) : Set ℤ := Icc 0 (L.nodes.length - 1)
def node (L : cgz S) (i : ℤ) : ℝ × d9 (E.flow.metric E.time) :=
  L.nodes.getD i.toNat (L.nodes.head L.nonempty)
theorem aBj (L : cgz S) : L.active.Nonempty := by
  have hlen : 0 < L.nodes.length := List.length_pos_iff.mpr L.nonempty
  refine ⟨0, ?_⟩
  simp only [active, mem_Icc]
  constructor <;> omega
theorem toNat_lt_length (L : cgz S) {i : ℤ} (hi : i ∈ L.active) :
    i.toNat < L.nodes.length := by
  change 0 ≤ i ∧ i ≤ (L.nodes.length : ℤ) - 1 at hi
  omega
theorem fhr (L : cgz S) {i : ℤ} (hi : i ∈ L.active) :
    L.node i = L.nodes[i.toNat]'(L.toNat_lt_length hi) :=
  List.getD_eq_getElem _ _ (L.toNat_lt_length hi)
theorem oVf (L : cgz S) {i : ℤ} (hi : i ∈ L.active) :
    L.node i ∈ L.nodes := by
  rw [L.fhr hi]
  exact List.getElem_mem _
theorem dRB (L : cgz S) {i : ℤ} (hi : i ∈ L.active) :
    (L.node i).1 ∈ Icc S.lower S.upper :=
  (L.vertex _ (L.oVf hi)).1
theorem gyX (L : cgz S) {i : ℤ} (hi : i ∈ L.active) :
    ∃ N ∈ S.cover.vP,
      ((L.node i).2 = N ∨ (L.node i).2 = N.reversed) ∧
        S.path (L.node i).1 = (L.node i).2.center :=
  (L.vertex _ (L.oVf hi)).2
theorem cgy (L : cgz S) {i : ℤ} (hi : i ∈ L.active) :
    (L.node i).2.epsilon = epsilon := by
  obtain ⟨N, hN, atG, _⟩ := L.gyX hi
  have h := (S.cover.aR8 N hN).trans S.byi
  rcases atG with hN | hN <;>
    simpa only [hN, d9.a26] using h
theorem fhp (L : cgz S) {i : ℤ} (hi : i ∈ L.active) :
    S.path (L.node i).1 = (L.node i).2.center := by
  obtain ⟨_, _, _, h⟩ := L.gyX hi
  exact h
theorem fOO (L : cgz S) {i j : ℤ}
    (hi : i ∈ L.active) (hj : j ∈ L.active) (hij : i < j) :
    (L.node i).1 < (L.node j).1 := by
  let R : (ℝ × d9 (E.flow.metric E.time)) →
      (ℝ × d9 (E.flow.metric E.time)) → Prop := fun p q => p.1 < q.1
  let : Trans R R R := ⟨fun h₁ h₂ => h₁.trans h₂⟩
  have hchain : L.nodes.IsChain R := L.edges.imp (fun _ _ h => h.1)
  have hpair : L.nodes.Pairwise R := List.isChain_iff_pairwise.mp hchain
  have hnat : i.toNat < j.toNat := by
    have := hi.1
    omega
  have h := List.pairwise_iff_getElem.mp hpair i.toNat j.toNat
    (L.toNat_lt_length hi) (L.toNat_lt_length hj) hnat
  simpa only [L.fhr hi, L.fhr hj] using h
theorem ePV (L : cgz S) {i : ℤ}
    (hi : i ∈ L.active) (hnext : i + 1 ∈ L.active) :
    ∃ P ∈ S.cover.vP,
      b1s (L.node i).2 P (L.node (i + 1)).2
        (γ := S.path) (L.node i).1 (L.node (i + 1)).1 ∧
      d8v (L.node i).2 (L.node (i + 1)).2 epsilon := by
  have oVg : (i + 1).toNat = i.toNat + 1 := by
    have := hi.1
    omega
  have h := List.isChain_iff_getElem.mp L.edges i.toNat
    (by simpa only [oVg] using L.toNat_lt_length hnext)
  have h' : (L.node i).1 < (L.node (i + 1)).1 ∧
      ∃ P ∈ S.cover.vP,
        b1s (L.node i).2 P (L.node (i + 1)).2
          (γ := S.path) (L.node i).1 (L.node (i + 1)).1 ∧
        d8v (L.node i).2 (L.node (i + 1)).2 epsilon := by
    simpa only [L.fhr hi, L.fhr hnext, oVg] using h
  exact h'.2
theorem etE (L : cgz S) (i : ℤ) :
    ca9 (L.nodes.map Prod.snd) (L.nodes.head L.nonempty).2 i = (L.node i).2 := by
  exact List.getD_map _ _ _
end PoincareMT.nF.cgz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
universe u
namespace PoincareMT.k6
variable {n : ℕ} {X : Type u} [Qa X] {time : X → ℝ}
  {I : mO}
theorem vwt
    (v8 : ao8.{0} n)
    (jo : kD.{0})
    (j5 : aaM.{u} n)
    (acC : avd.{u} n)
    (G : wN n X time I)
    (cQ : jEC G) : bmH G where
  fNE := oXC v8 jo j5
  exponential := vwu v8 jo j5
  vwe := vwv G
  k21 := vww G
  vwf := vwx v8 jo j5 G
  vwg := vwy v8 jo j5 G
  vwh := vwz G
  cAZ := vwA v8 jo j5 G
  vwi := vwB v8 jo j5 G
  vwj := cQ
  oOO := fun _ _ _ E H =>
    ltF v8 jo j5 E H
  llh :=
    vwC v8 jo j5 cQ
  vwk := vwD v8 jo j5 acC G
  d7W := vwE
    (j5.gauges X time I G.e9 G.slices G.oZ G.jN G.wC)
    (oXC v8 jo j5)
end PoincareMT.k6
end
section
attribute [local instance] PoincareMT.a2u.borel PoincareMT.a2u.smooth PoincareMT.a2u.charts PoincareMT.a2u.connected PoincareMT.cX0.connected PoincareMT.cX0.borel PoincareMT.a2u.topology PoincareMT.a2u.measurable PoincareMT.a2u.separation PoincareMT.cX0.separation PoincareMT.cX0.topology PoincareMT.cX0.measurable
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.bY
attribute [local instance] d5.topologicalSpace d5.measurableSpace
  d5.borelSpace d5.chartedSpace d5.isManifold
  d5.t3Space d5.abd
theorem wno
    {m : ℕ} (hC : kD.{u}) (hm : 0 < m)
    (C : d5.{0} (m + 1)) {δ : ℝ} (hδ : 0 < δ)
    (G : bY (m + 1) C.carrier (Iio δ)) (p : C.carrier)
    (hcomplete : ∀ t ∈ Iio δ, mC (G.metric t))
    (aBm : 0 < (G.connection 0).iQ p)
    (hbound : ∀ t ∈ Iio δ, ∀ x : C.carrier,
      (G.connection t).iQ x ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * 4)
    (yZ : ∀ t ∈ Iio δ, ∀ x : C.carrier,
      (G.connection t).aaO x)
    {ν : ℝ} (hν : 0 < ν)
    (z9 : ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (ν * r ^ (m + 1)) ≤
        (G.metric 0).e6 ((G.metric 0).ball p r)) : False := by
  let : Ql C.carrier := connectedSpace_iff_univ.mpr C.connected
  let : Qg (Qc ℝ (Fin (m + 1))) (ULift.{u} C.carrier) :=
    Poincare.Manifold.aMS _ C.carrier
  let : Qh (𝓡 (m + 1)) ∞ (ULift.{u} C.carrier) :=
    Poincare.Manifold.aTa (𝓡 (m + 1)) C.carrier
  let : Ql (ULift.{u} C.carrier) :=
    (Homeomorph.ulift.connectedSpace_iff).mpr inferInstance
  let : SecondCountableTopology (ULift.{u} C.carrier) :=
    Homeomorph.ulift.secondCountableTopology
  let cg8 : bY (m + 1) (ULift.{u} C.carrier) (Iio δ) := G.ulift
  let H : bY (m + 1) (ULift.{u} C.carrier) (Iic 0) :=
    Poincare.Geometry.bY.ad8.asr cg8
      (fun _ ht => ht.trans_lt hδ) ordConnected_Iic
      (by exact ⟨-1, by norm_num, 0, by norm_num, by norm_num⟩)
  have hc (t : ℝ) (ht : t ≤ 0) : mC (H.metric t) :=
    (G.daL t).mpr (hcomplete t (ht.trans_lt hδ))
  have hop (t : ℝ) (ht : t ≤ 0) (x : ULift.{u} C.carrier) :
      (H.connection t).aaO x :=
    (G.cAl t x).mpr
      (yZ t (ht.trans_lt hδ) x.down)
  have hb (t : ℝ) (ht : t ≤ 0) (x : ULift.{u} C.carrier) :
      (H.connection t).iQ x ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * 4 := by
    change (G.ulift.connection t).iQ x ≤ _
    rw [G.b0V]
    exact hbound t (ht.trans_lt hδ) x.down
  have hv (r : ℝ) (hr : 0 < r) :
      ENNReal.ofReal (ν * r ^ (m + 1)) ≤
        (H.metric 0).e6 ((H.metric 0).ball (ULift.up p) r) := by
    change ENNReal.ofReal (ν * r ^ (m + 1)) ≤
      (G.ulift.metric 0).e6 ((G.ulift.metric 0).ball (ULift.up p) r)
    rw [G.gwh]
    exact z9 r hr
  let : NoncompactSpace (ULift.{u} C.carrier) :=
    (H.metric 0).phR (by omega)
      (ULift.up p) hν hv
  have gDD : 0 < (H.metric 0).aEt (ULift.up p) :=
    G.wnp hC (by omega)
      0 p (hcomplete 0 hδ) (yZ 0 hδ) hν z9
  have hscalar : 0 < (H.connection 0).aF (ULift.up p) := by
    have hn : 0 < (H.connection 0).iQ (ULift.up p) := by
      change 0 < (G.ulift.connection 0).iQ (ULift.up p)
      simpa only [G.b0V] using aBm
    have h := (H.connection 0).b1X
      (hC.acO _ _ _ _) (ULift.up p) (hop 0 le_rfl _)
    exact (mul_pos_iff.mp (hn.trans_le h)).resolve_right (by
      intro hh
      exact (sq_nonneg (((m + 1 : ℕ) : ℝ))).not_gt hh.1) |>.2
  obtain ⟨hκ, ark⟩ :=
    H.wnq hC hm
      hc hop (by positivity) hb (ULift.up p) gDD
  have hz := phS (n := m + 1)
    (by omega) hC H hc hop (K := ((m + 1 : ℕ) : ℝ) ^ 2 * 4) (by positivity) hb
    (κ := (H.metric 0).aEt (ULift.up p) /
      2 ^ (m + 1)) hκ ark ⟨ULift.up p, hscalar⟩
  exact gDD.ne' ((hz 0 le_rfl (ULift.up p)).1)
theorem wnr
    {m : ℕ} {M : Type u} [Qa M] [Qf M] [Qj M]
    [T3Space M] [SecondCountableTopology M]
    [Qg (Qc ℝ (Fin (m + 1))) M]
    [Qh (𝓡 (m + 1)) ∞ M] {J : Set ℝ}
    (hC : kD.{u}) (hm : 0 < m)
    (F : bY (m + 1) M J) {a b ν : ℝ} (hab : a < b)
    (hJ : Icc a b ⊆ interior J)
    (hcomplete : ∀ t ∈ Icc a b, mC (F.metric t))
    (yZ : ∀ t ∈ Icc a b, ∀ x : M,
      (F.connection t).aaO x)
    (hν : 0 < ν)
    (z9 : ∀ t ∈ Icc a b, ∀ x : M,
      ENNReal.ofReal ν ≤ (F.metric t).e6 ((F.metric t).ball x 1)) :
    ∃ K : ℝ, ∀ t ∈ Ioc a b, ∀ x : M,
      (t - a) * (F.connection t).aF x ≤ K := by
  by_contra hnot
  push Not at hnot
  obtain ⟨C, δ, hδ, _, G, p, hc, hn, hb, hop, hv⟩ :=
    F.wns hC hm hab hJ
      hcomplete yZ hν z9 hnot
  exact wno hC hm C hδ G p
    hc hn hb hop (by positivity) hv
theorem wnt
    {n : ℕ} {M : Type u} [Qa M] [Qf M] [Qj M]
    [T3Space M] [SecondCountableTopology M]
    [Qg (Qc ℝ (Fin n)) M] [Qh (𝓡 n) ∞ M]
    {J : Set ℝ} (hC : kD.{u})
    (F : bY n M J) (p : M) {a b : ℝ} (hab : a < b)
    (hJ : Icc a b ⊆ interior J)
    (hcomplete : ∀ t ∈ Icc a b, mC (F.metric t))
    (yZ : ∀ t ∈ Icc a b, ∀ x ∈ connectedComponent p,
      (F.connection t).aaO x)
    (z5 : ∃ S : ℝ, 0 ≤ S ∧ ∀ x ∈ connectedComponent p,
      (F.connection a).bEA S x) :
    ∃ d ∈ Ioc a b, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a d,
      ∀ x ∈ connectedComponent p, (F.connection t).iQ x ≤ B := by
  by_cases hn : n ≤ 1
  · exact ⟨b, ⟨hab, le_rfl⟩, 0, le_rfl, fun t _ x _ =>
      F.phT hn t x⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 0 < m := by omega
  obtain ⟨d, hd, ν, hν, z9⟩ :=
    F.wnf hC (by omega) p hab
      hJ hcomplete yZ z5
  have hsub : Icc a d ⊆ Icc a b := Icc_subset_Icc_right hd.2
  let G := F.baq p
  obtain ⟨K, hK⟩ := G.wnr
    hC hm hd.1 (hsub.trans hJ)
    (fun t ht => F.ffz p t (hcomplete t (hsub ht)))
    (fun t ht x => (F.er4 p t x).mpr
      (yZ t (hsub ht) x x.property)) hν (by
        intro t ht x
        rw [F.ibi]
        exact z9 t ht x x.property)
  obtain ⟨B, hB, hb⟩ :=
    F.wnu
      hC p (hsub.trans hJ) (fun t ht => hcomplete t (hsub ht))
      (fun t ht => yZ t (hsub ht)) z5 (K := K) (by
        intro t ht x hx
        have h := hK t ht ⟨x, hx⟩
        rw [F.c0u] at h
        apply (le_div_iff₀ (sub_pos.mpr ht.1)).mpr
        simpa only [mul_comm] using h)
  exact ⟨d, hd, B, hB, hb⟩
end PoincareMT.bY
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.je
open Proofs.je
theorem xAH
    (P : alX.{u}) (S : afB.{u})
    (p : afC S.constants) (hp : S.avL p)
    {theta v : ℝ} (lX : theta < 1) (hv : v ∈ Icc 0 theta)
    {z : cZ}
    (N : a6W S.apM.agW.atlas
      S.apM.agW.flow v (S.aiz.beta * S.setup.epsilon / 3) z
      (Icc (-v * (S.apM.agW.flow.connection v).aF z) 0))
    (hdisjoint : Disjoint N.patch.carrier {y | S.n5.metric.edist 0 y ≤
      ENNReal.ofReal (S.n5.s9.radius + 4)})
    (tO : v * (S.apM.agW.flow.connection v).aF z <
      1 + S.aiz.beta * S.setup.epsilon / 3) :
    ∃ A0 adu aUR Q0 : ℝ, ∃ V : Set cZ,
      0 < A0 ∧ 0 < adu ∧ 0 < aUR ∧ 0 < Q0 ∧ IsOpen V ∧ z ∈ V ∧
      ∀ A : ℝ, A0 ≤ A → ∀ eta : ℝ, 0 < eta → eta ≤ adu →
      ∀ nO : ℝ, 0 < nO → nO ≤ p.r (Fin.last p.i) →
        ∃ cutoff : ℝ, 0 < cutoff ∧ cutoff ≤ p.Delta (Fin.last p.i) ∧
        ∀ (F : kW.{u}) (O : adG F),
          O.H ≤ wO (p.i + 1) →
        ∀ prior : apF p F O,
          ayj F → ai7 F →
          aJk p F O nO cutoff →
          (∀ b ∈ abg O ∩ aOG p,
            F.parameters.delta b ≤ cutoff) →
        ∀ (t : ℝ) (hT : t ∈ F.lG),
        ∀ [Nonempty (F.slice t).carrier], ∀ (i : Fin (F.event t hT).w6)
          (J : Set ℝ)
          (e : rJ F (F.slice t) t ((F.parameters.h t)⁻¹ ^ 2) J
            ((F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t)))
          (initial : asT F t hT i A),
          atT F
            (O.aUS prior.alW).anT A eta e initial.chart →
        ∀ hzero : (0 : ℝ) ∈ J,
          (∀ y ∈ (F.metric t).ball ((F.event t hT).caps i).tip (A * F.parameters.h t),
            HEq (e.forward 0 hzero y) y) →
          0 < F.parameters.h t →
        ∀ (s : ℝ) (hs : s ∈ J), s ∈ Icc 0 theta → Icc 0 s ⊆ J →
          |s - v| < aUR → ∀ z' ∈ V,
          let base := t + s / ((F.parameters.h t)⁻¹ ^ 2)
          let x := e.forward s hs (initial.chart z')
          let Q := (F.connection base).aF x
          base ∈ Ico (wO p.i) O.H → Q0 ≤ Q → nO⁻¹ ^ 2 ≤ Q →
          apl F (abg O ∩ Iio base) nO →
          1 ≤ Q * (base - t) →
          ajR F base x S.setup.epsilon S.setup.C := by
  let gamma := S.aiz.beta * S.setup.epsilon / 3
  have hepsilon : 0 < S.setup.epsilon := S.setup.epsilon_pos
  have b50 : S.setup.epsilon < 1 / 2 :=
    (S.setup.a3g.trans (min_le_left _ _)).trans_lt (by norm_num)
  have kN : 0 < gamma := N.epsilon_pos
  have cQ : gamma ≤ 1 / 1200 := by
    have he : S.setup.epsilon ≤ 1 / 200 := S.setup.a3g.trans (min_le_left _ _)
    have hb := mul_le_mul S.aiz.c2q.le he hepsilon.le
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    dsimp only [gamma]
    linarith only [hb]
  have hL : (1200 : ℝ) ≤ gamma⁻¹ := by
    have h := inv_anti₀ kN cQ
    norm_num at h
    exact h
  have ad7 : 3 * gamma = S.aiz.beta * S.setup.epsilon := by
    dsimp only [gamma]
    ring
  have lYK : (2 * gamma)⁻¹ = gamma⁻¹ / 2 := by
    simp only [mul_inv_rev, div_eq_mul_inv]
  have iwv : (S.aiz.beta * S.setup.epsilon)⁻¹ = gamma⁻¹ / 3 := by
    rw [← ad7]
    simp only [mul_inv_rev, div_eq_mul_inv]
  obtain ⟨r, hr, E, bm6, _hEconnection, imY, feJ, ew5, bXv, hEr⟩ :=
    pJq N cQ
  let A0 := r + 3
  have hA0 : 0 < A0 := by dsimp only [A0]; linarith only [hr]
  have iww : E.carrier ⊆ S.n5.metric.ball 0 A0 := by
    intro x hx
    exact (hEr hx).trans_le (ENNReal.ofReal_le_ofReal (by dsimp only [A0]; linarith))
  obtain ⟨b59, b1x, _hInvR, _hBirthR⟩ :=
    lYk N cQ hdisjoint tO
  obtain ⟨adu, aUR, V, aqQ, ecy, hV, hzV, hVE, ju, nearby⟩ :=
    pJr S.apM.agW lX hA0 hv N
      (by linarith only [b59]) (by linarith only [b1x]) E bm6 feJ imY iww
  refine ⟨A0, adu, aUR, 1, V, hA0, aqQ, ecy, zero_lt_one, hV, hzV, ?_⟩
  intro A hA eta jh auU nO _hrNext _hrLast
  refine ⟨p.Delta (Fin.last p.i), p.cna _, le_rfl, ?_⟩
  intro F O _hH prior _hadmissible _hpinched _next _overlap T hT hn i J e initial comparison
    hzero agZ hh s hs hst hJ iJ x hxV base point Q _hBase aAE _hThreshold _hEarlier aoM
  have z5 : F.n5 = S.n5 := by
    rw [prior.alW, hp.ayk]
    exact S.brb
  have bjw : HEq p.setup.anT S.apM.agW.flow := by
    rw [hp.ayk]
    exact S.b6Y
  have oq := (Proofs.wI.b2q O prior.alW).trans bjw
  have hQ : 0 < Q := zero_lt_one.trans_le aAE
  have hxE : x ∈ E.carrier := hVE hxV
  have hEA : E.carrier ⊆ F.n5.metric.ball 0 A := by
    intro y hy
    rw [z5]
    exact (iww hy).trans_le (ENNReal.ofReal_le_ofReal hA)
  have lYL : N.patch.coordinate '' (univ ×ˢ Ioo (-gamma⁻¹ / 2) (gamma⁻¹ / 2)) ⊆
      N.patch.carrier := by
    rintro y ⟨w, hw, rfl⟩
    rw [← N.patch.baW]
    refine ⟨w, ⟨mem_univ _, ?_⟩, rfl⟩
    constructor <;> linarith only [hw.2.1, hw.2.2, hL]
  have hxN : x ∈ N.patch.carrier := lYL (bXv ▸ hxE)
  have gHV : |(N.patch.inverse x).2| ≤ 1 := by
    rw [← ew5]
    exact (ju x hxV).le
  have hsource : N.patch.coordinate '' (univ ×ˢ Ioo (-gamma⁻¹ / 2) (gamma⁻¹ / 2)) ⊆
      F.n5.metric.ball 0 A := bXv ▸ hEA
  obtain ⟨iwx, _hHhi, ew8, lYM⟩ := nearby A hA F z5 _ oq
    T hT hn i J _ e initial eta jh auU comparison hh s hs hst hJ iJ x hxV
  have a8C : 0 < Q / ((F.parameters.h T)⁻¹ ^ 2) := by linarith only [iwx]
  have atN : 1 ≤ Q / ((F.parameters.h T)⁻¹ ^ 2) * s := by
    have heq : Q * (base - T) = Q / ((F.parameters.h T)⁻¹ ^ 2) * s := by
      dsimp only [base]
      ring
    exact heq ▸ aoM
  have agR : 0 < s := pos_of_mul_pos_right (zero_lt_one.trans_le atN) a8C.le
  have lYN : |(N.patch.inverse x).2| +
      (S.aiz.beta * S.setup.epsilon)⁻¹ ≤ gamma⁻¹ / 2 := by
    rw [iwv]
    linarith only [gHV, hL]
  have aUu : N.patch.coordinate '' (univ ×ˢ Ioo (-(gamma⁻¹ / 2)) (gamma⁻¹ / 2)) ⊆
      F.n5.metric.ball 0 A := by simpa only [neg_div] using hsource
  obtain ⟨hUp, fnj, patch, apV, _hinverse⟩ := pJs
    initial N.patch (show gamma⁻¹ / 2 ≤ gamma⁻¹ by linarith only [hL])
      (inv_pos.mpr (mul_pos S.aiz.beta_pos hepsilon)) x hxN lYN aUu
  let Up : TopologicalSpace.Opens (F.slice T).carrier :=
    ⟨initial.chart '' (N.patch.coordinate ''
      (univ ×ˢ Ioo (-(gamma⁻¹ / 2)) (gamma⁻¹ / 2))), hUp⟩
  let center : Up := ⟨initial.chart x, fnj⟩
  have dE4 : (Up : Set _) ⊆ (F.metric T).ball ((F.event T hT).caps i).tip
      (A * F.parameters.h T) := by
    rw [← comparison.choose_spec.2.2.2.1]
    exact image_mono aUu
  have iwy : ∀ hz y, y ∈ (F.metric T).ball ((F.event T hT).caps i).tip
      (A * F.parameters.h T) → HEq (e.forward 0 hz y) y := fun _ y hy => agZ y hy
  obtain ⟨cJY, _recent, cnF, _hRecentMaps, iwz, hfinal, _hjoinMetric⟩ :=
    pJt P e hQ agR hJ iwy Up dE4 center rfl
  have hdomain : ∀ a ∈ Ioo (-(S.aiz.beta * S.setup.epsilon)⁻¹)
      (S.aiz.beta * S.setup.epsilon)⁻¹,
      a + (E.dD x).2 ∈ Ioo (-E.epsilon⁻¹) E.epsilon⁻¹ := by
    intro a ha
    rw [bm6, lYK, ew5]
    have hc := abs_le.mp gHV
    rw [iwv] at ha
    constructor <;> linarith only [ha.1, ha.2, hc.1, hc.2, hL]
  have lYO : ∀ w : e8,
      w.2 ∈ Ioo (-(S.aiz.beta * S.setup.epsilon)⁻¹)
        (S.aiz.beta * S.setup.epsilon)⁻¹ →
      (patch.coordinate w).val =
        initial.chart (E.cO (ayO 1 (E.dD x).2 w)) := by
    simpa only [feJ, ew5] using apV
  have yA : ∀ u (hu : u ∈ Icc (-(Q / ((F.parameters.h T)⁻¹ ^ 2)) * s) 0),
      ∀ y : Up, ∀ a b : TangentSpace (𝓡 3) y,
      (cnF.metric u).inner y a b = (Q / ((F.parameters.h T)⁻¹ ^ 2)) *
        e.abL (s + u / (Q / ((F.parameters.h T)⁻¹ ^ 2))) (ew8 hu) y.val
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Up → (F.slice T).carrier) y a)
          (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Up → (F.slice T).carrier) y b) := by
    intro u hu y a b
    exact iwz u (by simpa only [neg_mul] using hu) y a b
  have acg := pJu e initial comparison hh E hEA hdomain
    ew8 Up patch lYO cnF yA
      (by convert lYM using 1; ring)
  have fXR : S.aiz.beta ≤ 1 :=
    S.aiz.c2q.le.trans (by norm_num)
  have aHs : S.aiz.beta * S.setup.epsilon ≤ S.setup.epsilon := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right fXR hepsilon.le
  exact xyF e hQ agR hJ Up dE4 center cnF patch
    (mul_pos S.aiz.beta_pos hepsilon) aHs b50
    cJY iwz hfinal (by simpa only [neg_mul] using acg) atN rfl
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
open Proofs.je
local notation "Ic" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
private theorem pJf
    {F : kW.{u}} {X : l5.{u}} {t r : ℝ}
    (f : X.carrier → (F.slice t).carrier) (g : X.carrier → (F.slice r).carrier)
    (h : ∀ x, (⟨t, f x⟩ : Σ a, (F.slice a).carrier) = ⟨r, g x⟩)
    (x : X.carrier) (v w : Qk (𝓡 3) x) :
    (F.metric t).inner (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x w) =
      (F.metric r).inner (g x) (mfderiv (𝓡 3) (𝓡 3) g x v)
        (mfderiv (𝓡 3) (𝓡 3) g x w) := by
  have ht : t = r := congrArg Sigma.fst (h x)
  have bDo : (⟨t, f⟩ : (a : ℝ) × (X.carrier → (F.slice a).carrier)) = ⟨r, g⟩ := by
    apply Sigma.ext ht
    apply Function.hfunext rfl
    intro y y' hyy
    cases hyy
    exact (Sigma.mk.inj (h y)).2
  exact congrArg (fun p : (a : ℝ) × (X.carrier → (F.slice a).carrier) =>
    (F.metric p.1).inner (p.2 x) (mfderiv (𝓡 3) (𝓡 3) p.2 x v)
      (mfderiv (𝓡 3) (𝓡 3) p.2 x w)) bDo
private theorem pJg
    {F : kW.{u}} {C X : l5.{u}}
    {T q : ℝ} {J : Set ℝ} {V : Set C.carrier}
    (e : rJ F C T q J V) (hV : IsOpen V)
    (f : X.carrier → C.carrier) (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (himage : ∀ x, f x ∈ V) (r : ℝ) (hr : r ∈ J)
    (x : X.carrier) (v w : Qk (𝓡 3) x) :
    e.abL r hr (f x) (mfderiv (𝓡 3) (𝓡 3) f x v)
        (mfderiv (𝓡 3) (𝓡 3) f x w) =
      q * (F.metric (T + r / q)).inner (e.forward r hr (f x))
        (mfderiv (𝓡 3) (𝓡 3) (e.forward r hr ∘ f) x v)
        (mfderiv (𝓡 3) (𝓡 3) (e.forward r hr ∘ f) x w) := by
  have ffk := e.aa6 r hr |>.contMDiffAt (hV.mem_nhds (himage x))
  have he := ffk.mdifferentiableAt (by simp)
  have hc := mfderiv_comp x he (hf.mdifferentiableAt (by simp))
  unfold rJ.abL
  rw [hc]
  rfl
theorem xAk
    (P : alX.{u}) {epsilon beta : ℝ}
    (a7D : fXQ.{u} epsilon beta)
    (hepsilon : 0 < epsilon) (b50 : epsilon < 1 / 2)
    (aam : 0 < beta) (fXR : beta ≤ 1)
    {F : kW.{u}} {C : l5.{u}}
    {g : RiemannianMetric 3 C.carrier} (N : d9 g)
    (byk : N.epsilon = beta * epsilon / 2)
    {T q Q k tau s Cc : ℝ} (hQ : 0 < Q) (hk : 0 < k) (kB : 0 < tau) (hs : 0 < s)
    (jg : N.scale⁻¹ ^ 2 = q * k)
    (lB : MapsTo (fun u : ℝ => u / k) (Icc (-1 : ℝ) 0) (Icc (-tau) 0))
    (old : rJ F C T q (Icc (-tau) 0) N.carrier)
    (hzero : ∀ hz, ∀ x ∈ N.carrier, ∀ v w : Qk (𝓡 3) x,
      old.abL 0 hz x v w = q * g.inner x v w)
    (xAl : aiP N.epsilon (Icc (-1 : ℝ) 0)
      (fun u z v w => k * azP old N.cO (u / k) z v w))
    {J : Set ℝ} {V : Set (F.slice T).carrier}
    (recent : rJ F (F.slice T) T q J V)
    (hV : IsOpen V) (hJ : Icc (0 : ℝ) s ⊆ J)
    (agZ : ∀ hz x, x ∈ V → HEq (recent.forward 0 hz x) x)
    (Up : TopologicalSpace.Opens (F.slice T).carrier) (dE4 : (Up : Set _) ⊆ V)
    (center : Up)
    (D : PartialDiffeomorph (𝓡 3) (𝓡 3) C.carrier (F.slice T).carrier ∞)
    (bkJ : D.source = N.carrier) (fnc : (Up : Set _) ⊆ D.target)
    (gHQ : ∀ x, HEq (D x) (old.forward 0 ⟨by linarith only [kB], le_rfl⟩ x))
    (iwr : ∀ x ∈ D.source, ∀ v w : Qk (𝓡 3) x,
      (F.metric T).inner (D x) (mfderiv (𝓡 3) (𝓡 3) D x v)
        (mfderiv (𝓡 3) (𝓡 3) D x w) = g.inner x v w)
    (hcenter : D N.center = center.val)
    (cnF : bY 3 Up (Icc (-(Q / q * s)) 0))
    (patch : cTq (cJW Up) (beta * epsilon)⁻¹ center)
    (cJY : MapsTo (fun u : ℝ => s + u / (Q / q)) (Icc (-(Q / q * s)) 0) J)
    (lYd : ∀ u (hu : u ∈ Icc (-(Q / q * s)) 0),
      ∀ x : Up, ∀ v w : Qk (𝓡 3) x,
        (cnF.metric u).inner x v w = (Q / q) *
          recent.abL (s + u / (Q / q)) (cJY hu) x.val
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Up → (F.slice T).carrier) x v)
            (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Up → (F.slice T).carrier) x w))
    (iws : ∀ x : Up, ∀ v w : Qk (𝓡 3) x,
      (cnF.metric (-(Q / q * s))).inner x v w = Q * (F.metric T).inner x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Up → (F.slice T).carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : Up → (F.slice T).carrier) x w))
    (hfinal : (cnF.connection 0).aF center = 1)
    (xAm : aiP (beta * epsilon) (Icc (-(Q / q * s)) 0)
      (fun u => oP (cnF.metric u) patch.coordinate))
    (hscalar : (F.connection (T + s / q)).aF
      (recent.forward s (hJ ⟨hs.le, le_rfl⟩) center.val) = Q) :
    ajR F (T + s / q)
      (recent.forward s (hJ ⟨hs.le, le_rfl⟩) center.val) epsilon Cc := by
  let H := Q / q
  let dr := H * s
  let cnG := dr + H * tau
  let U : TopologicalSpace.Opens C.carrier := ⟨N.carrier, N.rO⟩
  have hq : 0 < q := old.iO
  have hH : 0 < H := div_pos hQ hq
  have hdr : 0 < dr := mul_pos hH hs
  have hspan : 0 < H * tau := mul_pos hH kB
  have horder : dr < cnG := by dsimp only [cnG]; linarith only [hspan]
  have hHq : H * q = Q := div_mul_cancel₀ Q hq.ne'
  obtain ⟨iwt, older, xAn, xAo, _holdScale, _holdCoordinate, pJh⟩ :=
    xAp P N hk hH kB jg lB old hzero xAl
      (dr := dr)
  have xAq (x : U) (v w : Qk (𝓡 3) x) :
      (iwt.metric (-dr)).inner x v w = Q * g.inner x.val
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x v)
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) x w) := by
    have hm := pJh (-dr) ⟨by linarith only [horder], le_rfl⟩
      (show (-dr + dr) / H ∈ Icc (-tau) 0 by simp; linarith only [kB]) x v w
    simp only [neg_add_cancel, zero_div] at hm
    rw [hm, hzero _ x.val x.property, ← mul_assoc, hHq]
  obtain ⟨identify, dEZ, jT5, xAr, xAs, xAt⟩ :=
    xAu U Up D bkJ fnc g (F.metric T)
      iwr (iwt.metric (-dr)) (cnF.metric (-dr)) Q xAq iws
        older.b9.center center (by rw [xAn]; exact hcenter)
  let pJi : jMX (cJW U) iwt (-dr)
      (beta * epsilon / 2) := {
    b9 := older.b9
    aaX := older.aaX.trans byk
    a9U := older.a9U
    jMY := older.jMY
    comparison := by simpa only [byk] using older.comparison }
  let I : a1Y epsilon beta := {
    aBI := dr
    cJZ := cnG
    dqI := hdr
    lYE := horder
    eU8 := cJW Up
    gHU := cJW U
    aWE := cnF
    cu9 := iwt
    center := center
    jT6 := hfinal
    aG7 := patch
    fXS := xAm
    aNh := pJi
    identify := identify
    dE6 := jT5.contMDiffOn
    xAv := xAr.injOn
    lYF := by rw [show pJi.b9.carrier = univ from xAo]; exact subset_univ _
    pJj := xAs
    exb := fun x _ v w => xAt x v w }
  obtain ⟨conclusion⟩ := a7D I
  obtain ⟨ecw, xAw, joined, aya, aMu⟩ :=
    xyQ hQ kB hs.le rfl old recent hJ D bkJ gHQ
      agZ Up.isOpen ⟨center.val, center.property⟩ fnc dE4
  have hunit : Ioc (-1 : ℝ) 0 ⊆ Icc (-cnG) 0 := by
    intro u hu
    by_cases beh : -dr ≤ u
    · exact ⟨by linarith only [horder, beh], hu.2⟩
    · exact ⟨(conclusion.fnh u hu (lt_of_not_ge beh)).1.le, hu.2⟩
  let iwu := jTQ Up center joined
  have xAx (u : ℝ) (hu : u ∈ Icc (-dr) 0) (hu' : u ∈ Icc (-cnG) 0)
      (x : Up) (v w : Qk (𝓡 3) x) :
      iwu.abL u hu' x v w = (cnF.metric u).inner x v w := by
    have hm := pJf (X := cJW Up)
      (fun y : Up => joined.forward u hu' y.val)
      (fun y : Up => recent.forward (s + u / H) (xAw hu) y.val)
      (fun y => aMu u hu hu' y.val) x v w
    have hc := pJg (X := cJW Up) recent hV
      (Subtype.val : Up → (F.slice T).carrier) contMDiff_subtype_val
      (fun y : Up => dE4 y.property) (s + u / H) (cJY hu) x v w
    rw [lXZ, hm, lYd u hu]
    rw [hc]
    rw [← mul_assoc, hHq]
    rfl
  have xAy (u : ℝ) (hu : u ∈ Icc (-cnG) (-dr)) (hu' : u ∈ Icc (-cnG) 0)
      (x : Up) (v w : Qk (𝓡 3) x) :
      iwu.abL u hu' x v w =
        (iwt.metric u).inner (identify x) (mfderiv (𝓡 3) (𝓡 3) identify x v)
          (mfderiv (𝓡 3) (𝓡 3) identify x w) := by
    let f : Up → C.carrier := Subtype.val ∘ identify
    have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f := contMDiff_subtype_val.comp jT5
    have hm := pJf (X := cJW Up)
      (fun y : Up => joined.forward u hu' y.val)
      (fun y : Up => old.forward ((u + dr) / H) (ecw hu) (f y))
      (fun y => by
        simpa only [f, Function.comp_apply, dEZ] using
          (aya u hu hu' y.val y.property)) x v w
    have hsub : MDifferentiableAt (𝓡 3) (𝓡 3)
        (Subtype.val : U → C.carrier) (identify x) :=
      contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
    have hc : mfderiv (𝓡 3) (𝓡 3) f x =
        (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) (identify x)).comp
          (mfderiv (𝓡 3) (𝓡 3) identify x) :=
      mfderiv_comp x hsub (jT5.mdifferentiableAt (by simp))
    rw [lXZ, hm, pJh u hu (ecw hu)]
    have hv := congrArg (fun L => L v) hc
    have hw := congrArg (fun L => L w) hc
    change mfderiv (𝓡 3) (𝓡 3) f x v =
      mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) (identify x)
        (mfderiv (𝓡 3) (𝓡 3) identify x v) at hv
    change mfderiv (𝓡 3) (𝓡 3) f x w =
      mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U → C.carrier) (identify x)
        (mfderiv (𝓡 3) (𝓡 3) identify x w) at hw
    rw [← hv, ← hw]
    have bzH := pJg (X := cJW Up)
      old N.rO f hf (fun y => (identify y).property)
        ((u + dr) / H) (ecw hu) x v w
    change old.abL ((u + dr) / H) (ecw hu) (identify x).val
      (mfderiv (𝓡 3) (𝓡 3) f x v) (mfderiv (𝓡 3) (𝓡 3) f x w) = _ at bzH
    rw [bzH]
    rw [← mul_assoc, hHq]
    rfl
  have hbe : 0 < beta * epsilon := mul_pos aam hepsilon
  have pJk : beta * epsilon ≤ epsilon := by nlinarith only [fXR, hepsilon]
  let short := (I.c2T hbe (pJk.trans_lt b50)).restrict pJk b50
  let physical := short.cJC Q⁻¹ (inv_pos.mpr hQ)
  obtain ⟨iwf, fXJ, iwg, _hc, _hcarrier, _hmap⟩ :=
    pHK short hfinal hQ
  let unit := iwu.restrict hunit ordConnected_Ioc (subset_univ physical.carrier)
  have lYG : 0 < physical.scale⁻¹ ^ 2 := by rw [fXJ]; exact hQ
  have lYH : ∀ u ∈ Ioc (-1 : ℝ) 0,
      (T + s / q) + u / (physical.scale⁻¹ ^ 2) = (T + s / q) + id u / Q := by
    intro u _
    rw [fXJ]
    rfl
  let e := bm9 unit lYG ordConnected_Ioc id
    (fun _ hu => hu) (fun _ _ _ _ h => h) lYH
  have hpoint : (⟨(T + s / q) + 0 / (physical.scale⁻¹ ^ 2),
      e.forward 0 (by constructor <;> norm_num) physical.center⟩ : Σ t, (F.slice t).carrier) =
        ⟨T + s / q, recent.forward s (hJ ⟨hs.le, le_rfl⟩) center.val⟩ := by
    apply Sigma.ext (by simp only [zero_div, add_zero])
    have yI := bo7 unit lYG ordConnected_Ioc id
      (fun _ hu => hu) (fun _ _ _ _ h => h) lYH
        0 (by constructor <;> norm_num) physical.center
    have beh := (Sigma.mk.inj (aMu 0 ⟨by linarith only [hdr], le_rfl⟩
      (hunit (by constructor <;> norm_num)) center.val)).2
    have aap (r : ℝ) (hr : r ∈ J) (hrs : r = s) :
        HEq (recent.forward r hr center.val)
          (recent.forward s (hJ ⟨hs.le, le_rfl⟩) center.val) := by
      subst r
      rfl
    exact yI.trans (beh.trans (aap _ _ (by simp only [zero_div, add_zero])))
  have lYc : (F.connection ((T + s / q) + 0 / (physical.scale⁻¹ ^ 2))).aF
      (e.forward 0 (by constructor <;> norm_num) physical.center) =
        physical.connection.aF physical.center := by
    rw [iwg]
    exact (congrArg (fun p : Σ t, (F.slice t).carrier =>
      (F.connection p.1).aF p.2) hpoint).trans hscalar
  have hpull : ∀ u ∈ Ioc (-1 : ℝ) 0, ∀ z : e8,
      z.2 ∈ Ioo (-epsilon⁻¹) epsilon⁻¹ → ∀ v w,
        azP e physical.cO u z v w =
          I.chO I.aG7.coordinate u z v w := by
    intro u hu z hz v w
    have hr := lXP unit lYG ordConnected_Ioc id
      (fun _ ht => ht) (fun _ _ _ _ h => h) lYH physical.cO u hu z v w
    have hratio : physical.scale⁻¹ ^ 2 / Q = 1 := by rw [fXJ, div_self hQ.ne']
    rw [hratio, one_mul] at hr
    rw [hr]
    simp only [id_eq, azP, dif_pos hu]
    by_cases beh : -dr ≤ u
    · change iwu.abL u (hunit hu) (patch.coordinate z)
        (mfderiv Ic (𝓡 3) patch.coordinate z v) (mfderiv Ic (𝓡 3) patch.coordinate z w) = _
      rw [xAx u ⟨beh, hu.2⟩ (hunit hu)]
      simp only [a1Y.chO, I, if_pos beh, oP]
    · have hold : u ∈ Icc (-cnG) (-dr) :=
        ⟨(conclusion.fnh u hu (lt_of_not_ge beh)).1.le, (lt_of_not_ge beh).le⟩
      change iwu.abL u (hunit hu) (patch.coordinate z)
        (mfderiv Ic (𝓡 3) patch.coordinate z v) (mfderiv Ic (𝓡 3) patch.coordinate z w) = _
      rw [xAy u hold (hunit hu)]
      have amm : MDifferentiableAt Ic (𝓡 3) (patch.coordinate : e8 → Up) z :=
        (physical.acz.contMDiffAt
          ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)).mdifferentiableAt (by simp)
      have hc := mfderiv_comp z (jT5.mdifferentiableAt (by simp)) amm
      simp only [a1Y.chO, I, if_neg beh, oP]
      rw [hc]
      rfl
  have ae8 := xAz a7D I physical
    iwf e lYc hpull (Cc := Cc)
  exact (congrArg (fun p : Σ t, (F.slice t).carrier =>
    ajR F p.1 p.2 epsilon Cc) hpoint).mp ae8
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.je
open Proofs.je
theorem xDv
    {F : kW.{u}} {C : l5.{u}}
    {g : RiemannianMetric 3 C.carrier} (N : d9 g)
    {T q k tau epsilon Cc : ℝ} (hk : 0 < k) (kB : 0 < tau)
    (hepsilon : N.epsilon ≤ epsilon) (b50 : epsilon < 1 / 2)
    (jg : N.scale⁻¹ ^ 2 = q * k)
    (lB : MapsTo (fun u : ℝ => u / k) (Icc (-1 : ℝ) 0) (Icc (-tau) 0))
    (old : rJ F C T q (Icc (-tau) 0) N.carrier)
    (acg : aiP N.epsilon (Icc (-1 : ℝ) 0)
      (fun u z v w => k * azP old N.cO (u / k) z v w))
    (D : PartialDiffeomorph (𝓡 3) (𝓡 3) C.carrier (F.slice T).carrier ∞)
    (hsource : D.source = N.carrier)
    (hzero : ∀ x, HEq (old.forward 0 ⟨by linarith only [kB], le_rfl⟩ x) (D x))
    (d7 : ∀ x ∈ D.source, ∀ v w : Qk (𝓡 3) x,
      (F.metric T).inner (D x) (mfderiv (𝓡 3) (𝓡 3) D x v)
        (mfderiv (𝓡 3) (𝓡 3) D x w) = g.inner x v w) :
    ajR F T (D N.center) epsilon Cc := by
  let E := N.restrict hepsilon b50
  have hq : 0 < q := old.iO
  have hQ : 0 < E.scale⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr E.iO)
  let phi := fun u : ℝ => u / k
  have hmem : MapsTo phi (Ioc (-1 : ℝ) 0) (Icc (-tau) 0) :=
    fun _ hu => lB ⟨hu.1.le, hu.2⟩
  have hmono : StrictMonoOn phi (Ioc (-1 : ℝ) 0) := by
    intro u _ v _ huv
    exact (div_lt_div_iff_of_pos_right hk).mpr huv
  have aar : ∀ u ∈ Ioc (-1 : ℝ) 0,
      T + u / (E.scale⁻¹ ^ 2) = T + phi u / q := by
    intro u _
    change T + u / (N.scale⁻¹ ^ 2) = T + (u / k) / q
    rw [jg]
    field_simp
  let raw := bm9 old hQ ordConnected_Ioc phi hmem hmono aar
  let e := raw.restrict Subset.rfl ordConnected_Ioc
    (show E.carrier ⊆ N.carrier from inter_subset_left)
  have hratio : (E.scale⁻¹ ^ 2) / q = k := by
    change (N.scale⁻¹ ^ 2) / q = k
    rw [jg, mul_div_cancel_left₀ k hq.ne']
  have beh : aiP N.epsilon (Ioc (-1 : ℝ) 0)
      (fun u z v w => k * azP old N.cO (u / k) z v w) := by
    obtain ⟨hs, b, hb, hbound⟩ := acg
    exact ⟨fun u hu => hs u ⟨hu.1.le, hu.2⟩, b, hb,
      fun u hu => hbound u ⟨hu.1.le, hu.2⟩⟩
  have lZ : aiP E.epsilon (Ioc (-1 : ℝ) 0)
      (azP e E.cO) := by
    have tO := beh.dT6 N.epsilon_pos hepsilon
      (fun _ hu => hu.2.trans_lt zero_lt_one)
    apply tO.congr_cylinder
    intro u hu z _hz v w
    have hm := lXP old hQ ordConnected_Ioc phi hmem hmono aar
      N.cO u hu z v w
    rw [hratio] at hm
    exact hm.symm
  have hpoint : (⟨T + 0 / (E.scale⁻¹ ^ 2), e.forward 0 (by constructor <;> norm_num) E.center⟩ :
      Σ t, (F.slice t).carrier) = ⟨T, D N.center⟩ := by
    apply Sigma.ext (by simp only [zero_div, add_zero])
    have aap (r : ℝ) (hr : r ∈ Icc (-tau) 0) (hr0 : r = 0) :
        HEq (old.forward r hr N.center) (D N.center) := by
      subst r
      exact hzero N.center
    exact (bo7 old hQ ordConnected_Ioc phi hmem hmono aar
      0 (by constructor <;> norm_num) N.center).trans
        (aap _ _ (by simp only [phi, zero_div]))
  have hscalar := N.connection.av9 (F.connection T)
    D.open_source D.contMDiffOn (fun x hx v w => (d7 x hx v w).symm)
      (hsource.symm ▸ N.abQ N.aay)
  have yA := congrArg (fun p : Σ t, (F.slice t).carrier =>
    (F.connection p.1).aF p.2) hpoint
  have iwg : (F.connection (T + 0 / (E.scale⁻¹ ^ 2))).aF
      (e.forward 0 (by constructor <;> norm_num) E.center) =
      E.connection.aF E.center := yA.trans hscalar.symm
  obtain ⟨physical, xFT⟩ :=
    iv8 E e iwg lZ
  have ae8 : ajR F (T + 0 / (E.scale⁻¹ ^ 2))
      (e.forward 0 (by constructor <;> norm_num) E.center) epsilon Cc :=
    ajR.b9              physical xFT
  exact (congrArg (fun p : Σ t, (F.slice t).carrier =>
    ajR F p.1 p.2 epsilon Cc) hpoint).mp ae8
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ENNReal Manifold ContDiff Topology
universe u
namespace PoincareMT.je
local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Bilin" => E →L[ℝ] E →L[ℝ] ℝ
private noncomputable local instance afg4 :
    Qd (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afg5 :
    Qi ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private noncomputable local instance afg6 :
    Qd Bilin := ContinuousLinearMap.toNormedAddCommGroup
private noncomputable local instance afg7 :
    Qi ℝ Bilin := ContinuousLinearMap.toNormedSpace
variable (F : ℕ → kW.{u}) (W : ∀ k, al9 (F k))
  (history : ∀ k, apc (W k)) (zG : ℕ → ℝ)
  (ajo : ∀ k, zG k ∈ (history k).generalized.interval)
  (ajD : ∀ k, ((history k).generalized.slice (zG k)).carrier)
  (al4 : ∀ k, 0 < ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k)))
  (alf : Tendsto (fun k => ((F k).connection (zG k)).aF
    ((history k).history.forward (zG k) (ajo k) (ajD k))) atTop atTop)
variable {H : ℝ≥0∞} (G : ab9
  (aDa F W history zG ajo ajD al4 alf)
  (acV H))
private local instance afg8 : Qa G.limit.carrier.carrier :=
  G.limit.carrier.topologicalSpace
private local instance afg9 : Qg E G.limit.carrier.carrier :=
  G.limit.carrier.chartedSpace
private local instance afha : Qh (𝓡 3) ∞ G.limit.carrier.carrier :=
  G.limit.carrier.isManifold
private local instance afhb : Qf G.limit.carrier.carrier :=
  G.limit.carrier.measurableSpace
private local instance afhc : Qj G.limit.carrier.carrier :=
  G.limit.carrier.borelSpace
private local instance afhd : T2Space G.limit.carrier.carrier := G.limit.carrier.t2Space
private local instance afhe : T3Space G.limit.carrier.carrier := G.limit.carrier.t3Space
private local instance afhf :
    SecondCountableTopology G.limit.carrier.carrier := G.limit.carrier.abd
private local instance afhg : Ql G.limit.carrier.carrier :=
  G.limit.connectedSpace
local notation "U" => (fun j : ℕ => TopologicalSpace.Opens.mk
  (G.exhaustion.space j) (G.exhaustion.ak0 j))
theorem xN5
    (P : alX.{u}) (a5S : afB.{u})
    (r : ℕ → ℝ)
    (hfloor : ∀ k, (r k)⁻¹ ^ 2 ≤
      (aDa F W history zG ajo
        ajD al4 alf).scale k)
    (bm6 : ∀ k, (F k).parameters.epsilon = a5S.setup.epsilon)
    (hC : ∀ k, (F k).parameters.C = a5S.setup.C)
    (axr : ∀ k, apl (F k) (Ico 0 (zG k)) (r k))
    (hfinite : H ≠ ⊤) (d K : ℕ → ℝ) (hd : ∀ j, 0 < d j)
    (hc : ∀ j, -H.toReal + d j / 4 ∈ acV H)
    (A : ∀ j, ℕ → bY 3 (U j) (Icc (-(H.toReal + d j / 2)) 0))
    (adD :
      let seq := aDa F W history zG ajo
        ajD al4 alf
      ∀ j, ∀ᶠ k : ℕ in atTop,
        ∃ hI : Icc (-H.toReal + d j / 4) 0 ⊆ Icc (-G.exhaustion.time k) 0,
          G.exhaustion.space j ⊆ G.exhaustion.space k ∧
          ∃ (b : ℝ) (hb : b < -(H.toReal + d j / 2)),
            ∃ e : rJ (F (G.subsequence k)) G.limit.rS
                (zG (G.subsequence k)) (seq.scale (G.subsequence k))
                (Icc b 0) (G.exhaustion.space j),
              (∀ s (hs : s ∈ Icc (-H.toReal + d j / 4) 0) (hs' : s ∈ Icc b 0),
                ∀ x ∈ G.exhaustion.space j,
                  e.forward s hs' x = (history (G.subsequence k)).history.forward
                    (zG (G.subsequence k) + s / seq.scale (G.subsequence k))
                    (bei G k s (hI hs))
                    ((G.embedding k).forward s (hI hs) x)) ∧
              (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ G.exhaustion.space j,
                |((F (G.subsequence k)).connection (zG (G.subsequence k) +
                  s / seq.scale (G.subsequence k))).iQ (e.forward s hs x)| ≤
                    K j * seq.scale (G.subsequence k)) ∧
              (∀ s ∈ Icc (-(H.toReal + d j / 2)) 0, ∀ x : U j,
                |((A j k).connection s).iQ x| ≤ K j) ∧
              (∀ s (hs : s ∈ Icc (-(H.toReal + d j / 2)) 0) (x : U j),
                ∀ v w : TangentSpace (𝓡 3) x,
                  ((A j k).metric s).inner x v w = e.abL s
                    ⟨hb.le.trans hs.1, hs.2⟩ x.val
                    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x v)
                    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x w)) ∧
              ∀ s (_hs : s ∈ Icc (-(H.toReal + d j / 2)) 0)
                (hs' : s ∈ Icc (-G.exhaustion.time k) 0) (x : U j),
                ∀ v w : TangentSpace (𝓡 3) x,
                  ((A j k).metric s).inner x v w = (G.embedding k).abL s hs' x.val
                    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x v)
                    (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : U j → G.limit.rS.carrier) x w))
    (j N : ℕ → ℕ) (hj : ∀ m, closure (G.exhaustion.space m) ⊆ G.exhaustion.space (j m))
    (R ρ : ∀ m, Fin (N m + 1) → ℝ) (hρR : ∀ m i, ρ m i < R m i)
    (Φ : ∀ m, Fin (N m + 1) → PartialDiffeomorph (𝓡 3) (𝓡 3) E (U (j m)) ∞)
    (hsource : ∀ m i, (Φ m i).source = Metric.ball 0 (R m i))
    (hcover : ∀ m, closure (G.exhaustion.space m) ⊆
      ⋃ i, (fun z : E => (Φ m i z).val) '' Metric.ball 0 (ρ m i))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (B : ∀ m, Fin (N m + 1) → ℝ × E → Bilin)
    (hB : ∀ m i, ContDiffOn ℝ ∞ (B m i)
      (Ioo (-((3 * d (j m) / 4) / 2)) 0 ×ˢ Metric.ball 0 (ρ m i)))
    (qO : ∀ m i order C, IsCompact C →
      C ⊆ Ioo (-((3 * d (j m) / 4) / 2)) 0 ×ˢ Metric.ball 0 (ρ m i) →
        TendstoUniformlyOn (fun k => iteratedFDeriv ℝ order (fun p : ℝ × E =>
          ((A (j m) (σ k)).metric (p.1 + (-H.toReal + d (j m) / 4))).c7
            (Φ m i) p.2)) (iteratedFDeriv ℝ order (B m i)) atTop C)
    (gE : RiemannianMetric 3 G.limit.rS.carrier) (DE : aO gE)
    (hcomplete : mC gE) (yZ : ∀ x, DE.aaO x)
    (hinner : ∀ m i, EqOn (fun z => B m i (-d (j m) / 4, z))
      (gE.c7 (fun z : E => (Φ m i z).val)) (Metric.ball 0 (ρ m i)))
    (hconnected : ∀ m, ConnectedSpace (U m))
    (L : ∀ m, bY 3 (U m) (Icc (-(d (j m) / 32)) 0))
    (d7 : ∀ m (x : U m) (v w : E), ((L m).metric 0).inner x v w = gE.inner x.val v w)
    (dUH : ∀ m t, t ∈ Icc (-(d (j m) / 32)) 0 → ∀ x,
      ((L m).connection t).aaO x)
    (a4A : ∀ x y z : G.limit.rS.carrier, ∃ m,
      x ∈ U m ∧ y ∈ U m ∧ z ∈ U m) :
    let seq := aDa F W history zG ajo
      ajD al4 alf
    let Z : ∀ k, G.limit.rS.carrier →
        ((F (G.subsequence k)).slice
          (zG (G.subsequence k) + 0 / seq.scale (G.subsequence k))).carrier :=
      fun k x => (history (G.subsequence k)).history.forward
        (zG (G.subsequence k) + 0 / seq.scale (G.subsequence k))
        (bei G k 0
          ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩)
        ((G.embedding k).forward 0
          ⟨neg_nonpos.mpr (G.exhaustion.af7 k).le, le_rfl⟩ x)
    ∃ η : ℕ → ℕ, StrictMono η ∧ StrictMono (fun k => G.subsequence (σ (η k))) ∧
      ∃ ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) G.limit.rS.carrier
          ((F (G.subsequence (σ (η k)))).slice
            (zG (G.subsequence (σ (η k))) +
              -H.toReal / seq.scale (G.subsequence (σ (η k))))).carrier ∞,
        (∀ k, (ψ k).source = G.exhaustion.space k) ∧
        (∀ k, 0 < seq.scale (G.subsequence (σ (η k))) ∧
          zG (G.subsequence (σ (η k))) + -H.toReal / seq.scale (G.subsequence (σ (η k))) ∈
            (F (G.subsequence (σ (η k)))).vO ∧
          zG (G.subsequence (σ (η k))) + -H.toReal / seq.scale (G.subsequence (σ (η k))) ∈
            Ico 0 (zG (G.subsequence (σ (η k))))) ∧
        (∀ k, ∃ b, ∃ _hb : b ≤ -(H.toReal + d (j k) / 2),
          ∃ e : rJ (F (G.subsequence (σ (η k)))) G.limit.rS
              (zG (G.subsequence (σ (η k)))) (seq.scale (G.subsequence (σ (η k))))
              (Icc b 0) (G.exhaustion.space (j k)),
            ∀ ht : -H.toReal ∈ Icc b 0,
              ((ψ k : G.limit.rS.carrier → _) = e.forward (-H.toReal) ht) ∧
              (((ψ k).symm : _ → G.limit.rS.carrier) = e.inverse (-H.toReal) ht)) ∧
        ∃ c : (Σ m, Fin (N m + 1)) →
            PartialDiffeomorph (𝓡 3) (𝓡 3) G.limit.rS.carrier E ∞,
          (∀ p, ((c p).symm : E → G.limit.rS.carrier) =
            fun z => (Φ p.1 p.2 z).val) ∧
          (∀ p, (c p).source =
              (fun z : E => (Φ p.1 p.2 z).val) '' Metric.ball 0 (ρ p.1 p.2) ∧
            (c p).target = Metric.ball 0 (ρ p.1 p.2)) ∧
          (∀ x, ∃ p, x ∈ (c p).source) ∧
          (∀ p order C, IsCompact C → C ⊆ (c p).target → TendstoUniformlyOn
            (fun k => iteratedFDeriv ℝ order
              ((ac3 ((F (G.subsequence (σ (η k)))).metric
                  (zG (G.subsequence (σ (η k))) +
                    -H.toReal / seq.scale (G.subsequence (σ (η k)))))
                  (seq.scale (G.subsequence (σ (η k))))
                  (seq.aez (G.subsequence (σ (η k))))).c7
                (ψ k ∘ (c p).symm)))
            (iteratedFDeriv ℝ order (gE.c7 (c p).symm)) atTop C) ∧
          ∃ cb1 : ℝ, 0 < cb1 ∧ (∀ x, DE.iQ x ≤ cb1) ∧
          ∀ m, ∀ᶠ k : ℕ in atTop,
            ∃ b, ∃ _hb : b ≤ -(H.toReal + d (j m) / 2),
              ∃ ht : -H.toReal ∈ Icc b 0,
                ∃ e : rJ (F (G.subsequence (σ (η k)))) G.limit.rS
                    (zG (G.subsequence (σ (η k))))
                    (seq.scale (G.subsequence (σ (η k))))
                    (Icc b 0) (U (j m)),
                  EqOn (ψ k) (e.forward (-H.toReal) ht) (U (j m)) ∧
                  (∀ s (hs : s ∈ Icc b 0), ∀ x ∈ U (j m),
                    |((F (G.subsequence (σ (η k)))).connection
                      (zG (G.subsequence (σ (η k))) +
                        s / seq.scale (G.subsequence (σ (η k))))).iQ
                      (e.forward s hs x)| ≤ K (j m) * seq.scale (G.subsequence (σ (η k)))) ∧
                  (∀ s (_hs : s ∈ Icc (-(H.toReal + d (j m) / 2)) 0)
                    (hs' : s ∈ Icc b 0) (x : U (j m)) (v w : E),
                      ((A (j m) (σ (η k))).metric s).inner x v w = e.abL s hs' x.val
                        (mfderiv (𝓡 3) (𝓡 3)
                          (Subtype.val : U (j m) → G.limit.rS.carrier) x v)
                        (mfderiv (𝓡 3) (𝓡 3)
                          (Subtype.val : U (j m) → G.limit.rS.carrier) x w)) ∧
                  (∀ hzero : 0 ∈ Icc b 0, ∀ x ∈ U (j m),
                    e.forward 0 hzero x = Z (σ (η k)) x) := by
  classical
  let seq := aDa F W history zG ajo
    ajD al4 alf
  let : ∀ m, ConnectedSpace (U m) := hconnected
  let : ConnectedSpace G.limit.rS.carrier := G.limit.connectedSpace
  dsimp only
  obtain ⟨η, hη, hn, ψ, fYB, avE, yQ, hrow⟩ :=
    xOA F W history zG ajo ajD
      al4 alf G hfinite d K hd hc A adD j hj σ hσ
  let n := fun k => G.subsequence (σ (η k))
  have aar (m : ℕ) : ∀ᶠ k : ℕ in atTop,
      ∃ b, ∃ ht : -H.toReal ∈ Icc b 0,
        ∃ e : rJ (F (n k)) G.limit.rS
            (zG (n k)) (seq.scale (n k)) (Icc b 0) (U (j m)),
          EqOn (ψ k) (e.forward (-H.toReal) ht) (U (j m)) ∧
          ∀ (x : U (j m)) (v w : E),
            ((A (j m) (σ (η k))).metric (-H.toReal)).inner x v w =
              e.abL (-H.toReal) ht x.val
                (mfderiv (𝓡 3) (𝓡 3)
                  (Subtype.val : U (j m) → G.limit.rS.carrier) x v)
                (mfderiv (𝓡 3) (𝓡 3)
                  (Subtype.val : U (j m) → G.limit.rS.carrier) x w) := by
    filter_upwards [hrow m] with k hk
    obtain ⟨b, _hb, ht, e, hmap, _hnorm, yA, _hzero⟩ := hk
    have htA : -H.toReal ∈ Icc (-(H.toReal + d (j m) / 2)) 0 :=
      ⟨by linarith [hd (j m)], neg_nonpos.mpr ENNReal.toReal_nonneg⟩
    exact ⟨b, ht, e, hmap, fun x v w => yA (-H.toReal) htA ht x v w⟩
  obtain ⟨c, l13, l14, aJM, nQ⟩ := xN1 G
    F zG seq.scale seq.aez j N (fun m => d (j m))
    (fun m => hd (j m)) (fun m => (hc (j m)).1) (fun m => A (j m))
    σ η hη ψ aar R ρ hρR Φ hsource hcover B hB qO gE hinner
  obtain ⟨cb1, ix6, hbound⟩ := xOB a5S
    (fun k => F (n k)) (fun k => zG (n k))
    (fun k => zG (n k) + -H.toReal / seq.scale (n k))
    (fun k => seq.scale (n k)) (fun k => r (n k)) (fun k => seq.aez (n k))
    (fun k => hfloor (n k)) (fun k => bm6 (n k)) (fun k => hC (n k))
    (fun k => axr (n k)) (fun k => (avE k).2.2) (fun k => (avE k).2.1)
    gE DE P.m04 hcomplete yZ G.exhaustion.space G.exhaustion.ak0
    G.exhaustion.avu G.exhaustion.bDj G.exhaustion.fYF
    G.limit.base G.exhaustion.aKG ψ fYB c aJM nQ
    U (fun m => d (j m) / 32) (fun m => div_pos (hd (j m)) (by norm_num))
    L d7 dUH a4A
  exact ⟨η, hη, hn, ψ, fYB, avE, yQ, c, l13, l14, aJM,
    nQ, cb1, ix6, hbound, hrow⟩
end PoincareMT.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
open Set Filter
open scoped Topology
universe u
namespace PoincareMT.Proofs.je
theorem xI1
    (P : alX.{u}) (S : afB.{u})
    (N : aKm S)
    (p : afC S.constants) (hp : S.avL p)
    (hno : ¬ Nonempty (bMu p (Classical.choice (N.induction p hp)))) :
    ∃ k : ℝ, 0 < k ∧ ∀ c : ℕ → ℝ, (∀ n, 0 < c n) →
      ∃ (r delta : ℕ → ℝ) (F : ℕ → kW.{u})
        (O : ∀ n, adG (F n)) (t : ℕ → ℝ)
        (x : ∀ n, ((F n).slice (t n)).carrier),
        (∀ n, r n = p.r (Fin.last p.i) / ((n : ℝ) + 1)) ∧
        Tendsto r atTop (𝓝 0) ∧ Tendsto delta atTop (𝓝 0) ∧
        Tendsto (fun n => ((F n).connection (t n)).aF (x n)) atTop atTop ∧
        ∀ n, 0 < r n ∧ r n ≤ p.r (Fin.last p.i) ∧
          0 < delta n ∧ delta n ≤ c n ∧
          delta n ≤ (Classical.choice (N.induction p hp)).cutoff (r n) ∧
          bMw p (O n) ∧ apF p (F n) (O n) ∧
          ayj (F n) ∧ ai7 (F n) ∧
          aIo (F n) (abg (O n)) ∧
          aJk p (F n) (O n) (r n) (delta n) ∧
          (∀ s ∈ abg (O n) ∩
            Ico (wO (p.i - 1)) (O n).H, (F n).parameters.delta s ≤ delta n) ∧
          t n ∈ Ico (wO p.i) (O n).H ∧
          t n = sInf (cCi (F n) (O n) (r n)) ∧
          apl (F n) (Ico 0 (t n)) (r n) ∧
          (r n)⁻¹ ^ 2 ≤ ((F n).connection (t n)).aF (x n) ∧
          ¬ ajR (F n) (t n) (x n)
            (F n).parameters.epsilon (F n).parameters.C ∧
          cu2 (F n) (Icc (wO p.i - 1 / 128) (t n)) k
            (fun _ _ => True) := by
  classical
  obtain ⟨k, hk, volume⟩ := xLJ P S N p hp
  refine ⟨k, hk, ?_⟩
  intro c hc
  let r : ℕ → ℝ := fun n => p.r (Fin.last p.i) / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n ∧ r n ≤ p.r (Fin.last p.i) :=
    ivg (p.r_pos _) n
  have one (n : ℕ) : ∃ (delta : ℝ) (F : kW.{u})
      (O : adG F) (t : ℝ) (x : (F.slice t).carrier),
      0 < delta ∧ delta ≤ c n ∧ delta ≤ 1 / ((n : ℝ) + 1) ∧
      delta ≤ (Classical.choice (N.induction p hp)).cutoff (r n) ∧
      bMw p O ∧ apF p F O ∧
      ayj F ∧ ai7 F ∧
      aIo F (abg O) ∧
      aJk p F O (r n) delta ∧
      (∀ s ∈ abg O ∩
        Ico (wO (p.i - 1)) O.H, F.parameters.delta s ≤ delta) ∧
      t ∈ Ico (wO p.i) O.H ∧ t = sInf (cCi F O (r n)) ∧
      apl F (Ico 0 t) (r n) ∧
      (r n)⁻¹ ^ 2 ≤ (F.connection t).aF x ∧
      ¬ ajR F t x F.parameters.epsilon F.parameters.C ∧
      cu2 F (Icc (wO p.i - 1 / 128) t) k (fun _ _ => True) := by
    obtain ⟨b0r, b0s, _hLastA, attain⟩ :=
      xlS P S p hp (r n) (hr n).1 (hr n).2
    obtain ⟨deltaV, ixY, _hLastV, hQ, xLK⟩ := volume (r n) (hr n).1 (hr n).2
    let delta := min b0r (min deltaV (min (c n) (1 / ((n : ℝ) + 1))))
    have hdelta : 0 < delta :=
      lt_min b0s (lt_min ixY (lt_min (hc n) (by positivity)))
    have hA : delta ≤ b0r := min_le_left _ _
    have hV : delta ≤ deltaV := (min_le_right _ _).trans (min_le_left _ _)
    have hrest : delta ≤ min (c n) (1 / ((n : ℝ) + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hQ' := hV.trans hQ
    obtain ⟨F, O, hnext, old, admissible, amQ, policy, scales, overlap, hbad⟩ :=
      xx3 p (Classical.choice (N.induction p hp))
        hno (hr n).1 (hr n).2 hdelta hQ'
    obtain ⟨t, ht, hinf, past, x, hscalar, cs0⟩ := attain F O hnext old admissible
      amQ policy (scales.bwg hA) (fun s hs => (overlap s hs).trans hA) hbad
    have hv := xLK F O hnext old admissible amQ policy
      (scales.bwg hV) (fun s hs => (overlap s hs).trans hV) t ht past
    exact ⟨delta, F, O, t, x, hdelta, hrest.trans (min_le_left _ _),
      hrest.trans (min_le_right _ _), hQ', hnext, old, admissible, amQ, policy,
      scales, overlap, ht, hinf, past, hscalar, cs0, hv⟩
  choose delta F O t x hd hc' hn j8 hnext old admissible amQ policy scales
    overlap ht hinf past high bad vol using one
  have hdelta : Tendsto delta atTop (𝓝 0) :=
    squeeze_zero (fun n => (hd n).le) hn tendsto_one_div_add_atTop_nhds_zero_nat
  have hscalar := xx5 (p.r_pos _) high
  refine ⟨r, delta, F, O, t, x, fun _ => rfl,
    xx4 _, hdelta, hscalar, ?_⟩
  intro n
  exact ⟨(hr n).1, (hr n).2, hd n, hc' n, j8 n, hnext n, old n, admissible n,
    amQ n, policy n, scales n, overlap n, ht n, hinf n, past n, high n, bad n, vol n⟩
end PoincareMT.Proofs.je
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.aaz
theorem ycg :
    ∀ {M : Type u} [Qa M]
        [Qg (Qc ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
        [Qf M] [Qj M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ (1 / 200) → ∀ a b : ℤ, C.shape = .finite a b →
        ∃ D : Qm ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
          e8 C.aeA ∞,
          ∃ i ∈ C.shape.active, ∃ c ∈ Ioo (-ε⁻¹) ε⁻¹,
            range (fun q : aZ => (D (q, 0) : M)) =
              range (fun q : aZ => (C.b9 i).cO (q, c)) := by
  intro M _ _ _ _ _ _ _ g ε C hε a b hshape
  classical
  have aaD : C.shape.active = Icc a b := by rw [hshape]; rfl
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := C.aBj
    rw [aaD] at hi
    exact hi.1.trans hi.2
  have ha : a ∈ C.shape.active := aaD.symm ▸ ⟨le_rfl, hab⟩
  have hea := C.aaX a ha
  have aqp : 0 < ε := hea ▸ (C.b9 a).epsilon_pos
  have hinv := inv_pos.mpr aqp
  let n := (b - a).toNat
  have hn : (n : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
  let xs : List (d9 g) :=
    List.ofFn fun i : Fin n => C.b9 (a + (i.val : ℤ) + 1)
  have hindex (i : Fin (n + 1)) : a + (i.val : ℤ) ∈ C.shape.active := by
    rw [aaD]
    have hi := i.isLt
    constructor <;> omega
  have d8N (i : Fin n) : a + (i.val : ℤ) + 1 ∈ C.shape.active := by
    rw [aaD]
    have hi := i.isLt
    constructor <;> omega
  have hlist : C.b9 a :: xs = List.ofFn (fun i : Fin (n + 1) =>
      C.b9 (a + (i.val : ℤ))) := by
    rw [List.ofFn_succ]
    simp only [Fin.val_zero, Int.natCast_zero, add_zero, Fin.val_succ,
      Int.natCast_add, Int.natCast_one, ← add_assoc]
    rfl
  have cQ : ∀ N ∈ C.b9 a :: xs, N.epsilon ≤ (1 / 200) := by
    intro N hN
    rw [hlist] at hN
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hN
    rw [C.aaX _ (hindex i)]
    exact hε
  have hchain : List.IsChain (fun A B : d9 g =>
      (B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier) ∧
      A.carrier ∩ B.carrier ⊆ A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
        B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2)) (C.b9 a :: xs) := by
    rw [hlist, List.isChain_ofFn]
    intro i hi
    have hj : a + (i : ℤ) ∈ C.shape.active := hindex ⟨i, by omega⟩
    have hj' : a + (i : ℤ) + 1 ∈ C.shape.active := by
      rw [aaD]
      constructor <;> omega
    have he := C.aaX _ hj
    have he' := C.aaX _ hj'
    simpa only [Int.natCast_add, Int.natCast_one, ← add_assoc, he, he'] using
      And.intro (C.aBY _ hj hj').2
        (C.aGi _ hj hj')
  let J := (Finset.univ : Finset (Fin n)).image fun i => a + (i.val : ℤ) + 1
  have hJ : ∀ j ∈ J, j ∈ C.shape.active ∧ a < j := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨d8N i, by omega⟩
  let cut := -(3 / 4 : ℝ) * ε⁻¹
  have j8 : cut ∈ Ioo (-ε⁻¹) ε⁻¹ := by dsimp [cut]; constructor <;> linarith
  have eQl : cut < -ε⁻¹ / 2 := by dsimp [cut]; linarith
  obtain ⟨c, hc, kO⟩ := C.fhQ ha J hJ j8.1
  have d8O : c ∈ Ioo (-(C.b9 a).epsilon⁻¹) (C.b9 a).epsilon⁻¹ := by
    rw [hea]
    exact ⟨hc.1, hc.2.trans j8.2⟩
  have bqC : ∀ B ∈ xs,
      Disjoint B.carrier ((C.b9 a).region (-(C.b9 a).epsilon⁻¹) c) := by
    intro B hB
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB
    rw [hea]
    exact kO _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  obtain ⟨D, N, s, hN, hs, asP, _, _⟩ := d9.pWy (C.b9 a) xs cQ c cut d8O
    (by simpa only [hea] using j8) hc.2 (by simpa only [hea] using eQl) hchain bqC
  have hUnion : d9.dd4 (C.b9 a :: xs) = C.aeA := by
    apply SetLike.coe_injective
    rw [d9.pWz]
    ext x
    constructor
    · intro hx
      obtain ⟨N, hx⟩ := mem_iUnion.mp hx
      obtain ⟨hN, hx⟩ := mem_iUnion.mp hx
      rw [hlist] at hN
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hN
      exact mem_iUnion.mpr ⟨⟨a + (i.val : ℤ), hindex i⟩, hx⟩
    · intro hx
      obtain ⟨j, hx⟩ := mem_iUnion.mp hx
      have hj : a ≤ j.1 ∧ j.1 ≤ b := by simpa only [aaD, mem_Icc] using j.2
      let i : Fin (n + 1) := ⟨(j.1 - a).toNat, by omega⟩
      have heq : a + (i.val : ℤ) = j.1 := by dsimp [i]; omega
      refine mem_iUnion.mpr ⟨C.b9 j.1, mem_iUnion.mpr ⟨?_, hx⟩⟩
      rw [hlist]
      exact List.mem_ofFn.mpr ⟨i, congrArg C.b9 heq⟩
  rw [hlist] at hN
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hN
  have hout : ∃ D : Qm ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      e8 (d9.dd4 (C.b9 a :: xs)) ∞,
      ∃ i ∈ C.shape.active, ∃ c ∈ Ioo (-ε⁻¹) ε⁻¹,
        range (fun q : aZ => (D (q, 0) : M)) =
          range (fun q : aZ => (C.b9 i).cO (q, c)) := by
    refine ⟨D, a + (i.val : ℤ), hindex i, s, ?_, asP⟩
    simpa only [C.aaX _ (hindex i)] using hs
  exact hUnion ▸ hout
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set TopologicalSpace
open scoped ContDiff Manifold Topology
universe u
namespace PoincareMT.aaz
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem yco :
    ∀ {M : Type u} [Qa M]
        [Qg (Qc ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
        [Qf M] [Qj M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ 1 / 200 → (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
        ∀ a : ℤ, C.shape = .forward a →
        ∃ (D : Qm CylModel (𝓡 3) e8 C.aeA ∞)
          (T : Qm CylModel (𝓡 3) e8 (C.b9 a).aeb ∞),
          (∀ p : e8, p.2 ≤ 0 → (D p : M) = T p) ∧
          (∀ p : e8,
            -(3 / 4 : ℝ) * ε⁻¹ < ((C.b9 a).dD (T p)).2 ↔ 0 < p.2) ∧
          range (fun q : aZ => (D (q, 0) : M)) =
            range (fun q : aZ => (C.b9 a).cO (q, -(3 / 4 : ℝ) * ε⁻¹)) ∧
          (∀ p : e8, ((C.b9 a).dD (T p)).1 = p.1) ∧
          ∃ r : ℝ, 0 < r ∧ ∀ p : e8, |p.2| < r →
            (C.b9 a).dD (T p) =
              (p.1, -(3 / 4 : ℝ) * ε⁻¹ + p.2) := by
  intro M _ _ _ _ _ _ _ g ε C hε hsep a hshape
  let N : ℕ → d9 g := fun n => C.b9 (a + (n : ℤ))
  have hN0 : N 0 = C.b9 a := by simp only [N, Int.natCast_zero, add_zero]
  have aaD (n : ℕ) : a + (n : ℤ) ∈ C.shape.active := by
    rw [hshape]
    change a ≤ a + (n : ℤ)
    omega
  have ha : a ∈ C.shape.active := by simpa only [Int.natCast_zero, add_zero] using aaD 0
  have heN (n : ℕ) : (N n).epsilon = ε := C.aaX _ (aaD n)
  have aqp : 0 < ε := heN 0 ▸ (N 0).epsilon_pos
  have hi := inv_pos.mpr aqp
  have aY0 (n : ℕ) : (N n).epsilon ≤ 1 / 200 := by
    rw [heN]
    exact hε
  have cIU (n : ℕ) : (N (n + 1)).region (-(N (n + 1)).epsilon⁻¹)
      (-(N (n + 1)).epsilon⁻¹ / 2) ⊆ (N n).carrier := by
    rw [heN]
    have hnext : a + (n : ℤ) + 1 ∈ C.shape.active := by
      simpa only [Int.natCast_add, Int.natCast_one, ← add_assoc] using aaD (n + 1)
    simpa only [N, Int.natCast_add, Int.natCast_one, ← add_assoc] using
      (C.aBY _ (aaD n) hnext).2
  have edh (n : ℕ) : (N n).carrier ∩ (N (n + 1)).carrier ⊆
      (N n).region (-(N n).epsilon⁻¹ / 2) (N n).epsilon⁻¹ ∩
        (N (n + 1)).region (-(N (n + 1)).epsilon⁻¹) ((N (n + 1)).epsilon⁻¹ / 2) := by
    rw [heN n, heN (n + 1)]
    have hnext : a + (n : ℤ) + 1 ∈ C.shape.active := by
      simpa only [Int.natCast_add, Int.natCast_one, ← add_assoc] using aaD (n + 1)
    simpa only [N, Int.natCast_add, Int.natCast_one, ← add_assoc] using
      C.aGi _ (aaD n) hnext
  have dFE (n : ℕ) : Disjoint (N (n + 1)).carrier
      ((N 0).region (-(N 0).epsilon⁻¹) (-(7 / 8 : ℝ) * (N 0).epsilon⁻¹)) := by
    have h := ycp C hε hsep a ha
      (a + ((n + 1 : ℕ) : ℤ)) (aaD (n + 1)) (by omega)
    have h' : Disjoint (N (n + 1)).carrier ((N 0).region (-ε⁻¹) (-ε⁻¹ / 2)) := by
      simpa only [N, Int.natCast_zero, add_zero] using h
    rw [heN 0]
    apply h'.mono_right
    intro x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.trans (by linarith)⟩
  obtain ⟨F, T, E, htail, kH, alI, hE, _, hF0, hzero, fZR, r, hr, fZS⟩ :=
    d9.pWs N aY0 cIU edh dFE
  have fZT : (⨆ n, (N n).aeb) = C.aeA := by
    apply SetLike.coe_injective
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := Opens.mem_iSup.mp hx
      exact mem_iUnion.mpr ⟨⟨a + (n : ℤ), aaD n⟩, hn⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hia : a ≤ i.1 := by simpa only [hshape, ae6.active, mem_Ici] using i.2
      have hieq : a + ((i.1 - a).toNat : ℤ) = i.1 := by omega
      apply Opens.mem_iSup.mpr
      refine ⟨(i.1 - a).toNat, ?_⟩
      change x ∈ (C.b9 (a + ((i.1 - a).toNat : ℤ))).carrier
      rwa [hieq]
  have hUnion : (⨆ n, d9.bpc N n) = C.aeA :=
    (d9.jXz N).trans fZT
  have hconnected : IsConnected (⋃ n, (d9.bpc N n : Set M)) := by
    rw [← Opens.coe_iSup, hUnion]
    exact C.exT
  obtain ⟨D, ca0⟩ := d9.jXA N heN
    (d9.bpc N) (d9.jXB N) hconnected
    F T E htail (fun n p => by simpa only [heN n] using kH n p)
    (fun n => by simpa only [heN n, heN (n + 1)] using edh n) alI hE
  have asP : range (fun q : aZ => (D (q, 0) : M)) =
      range (fun q : aZ => (C.b9 a).cO (q, -(3 / 4 : ℝ) * ε⁻¹)) := by
    rw [show (fun q : aZ => (D (q, 0) : M)) =
      (fun q => (F 0 (q, 0) : M)) from funext (fun q => ca0 (q, 0) le_rfl), hzero]
    rw [heN 0, hN0]
  have hout : ∃ (D : Qm CylModel (𝓡 3) e8
      ↥(⨆ n, d9.bpc N n) ∞)
      (T : Qm CylModel (𝓡 3) e8 (N 0).aeb ∞),
      (∀ p : e8, p.2 ≤ 0 → (D p : M) = T p) ∧
      (∀ p : e8,
        -(3 / 4 : ℝ) * ε⁻¹ < ((N 0).dD (T p)).2 ↔ 0 < p.2) ∧
      range (fun q : aZ => (D (q, 0) : M)) =
        range (fun q : aZ => (C.b9 a).cO (q, -(3 / 4 : ℝ) * ε⁻¹)) ∧
      (∀ p : e8, ((N 0).dD (T p)).1 = p.1) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ p : e8, |p.2| < r →
        (N 0).dD (T p) = (p.1, -(3 / 4 : ℝ) * ε⁻¹ + p.2) := by
    refine ⟨D, T 0, fun p hp => (ca0 p hp).trans (hF0 p), ?_, asP,
      fZR, r, hr, ?_⟩
    · intro p
      simpa only [heN 0] using kH 0 p
    · intro p hp
      simpa only [heN 0] using fZS p hp
  rw [hN0] at hout
  exact hUnion ▸ hout
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aaz
theorem ycn :
    ∀ {M : Type u} [Qa M]
        [Qg (Qc ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
        [Qf M] [Qj M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ (1 / 200) → ∀ i ∈ C.shape.active, ∀ j ∈ C.shape.active, i < j →
          Disjoint (C.b9 i).carrier ((C.b9 j).region (ε⁻¹ / 2) ε⁻¹) := by
  intro M _ _ _ _ _ _ _ g ε C hε i hi j hj hij
  classical
  have hei := C.aaX i hi
  have hej := C.aaX j hj
  have aqp : 0 < ε := hei ▸ (C.b9 i).epsilon_pos
  have hinv := inv_pos.mpr aqp
  let n := (j - i).toNat
  have hn : (n : ℤ) = j - i := Int.toNat_of_nonneg (by omega)
  let xs : List (d9 g) :=
    List.ofFn fun k : Fin n => C.b9 (i + (k.val : ℤ) + 1)
  have hindex (k : Fin (n + 1)) : i + (k.val : ℤ) ∈ C.shape.active :=
    C.shape.cIw.out hi hj ⟨by omega, by have hk := k.isLt; omega⟩
  have d8N (k : Fin n) : i + (k.val : ℤ) + 1 ∈ C.shape.active :=
    C.shape.cIw.out hi hj ⟨by omega, by have hk := k.isLt; omega⟩
  have hlist : C.b9 i :: xs = List.ofFn (fun k : Fin (n + 1) =>
      C.b9 (i + (k.val : ℤ))) := by
    rw [List.ofFn_succ]
    simp only [Fin.val_zero, Int.natCast_zero, add_zero, Fin.val_succ,
      Int.natCast_add, Int.natCast_one, ← add_assoc]
    rfl
  have cQ : ∀ N ∈ C.b9 i :: xs, N.epsilon ≤ (1 / 200) := by
    intro N hN
    rw [hlist] at hN
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hN
    rw [C.aaX _ (hindex k)]
    exact hε
  have hchain : List.IsChain (fun A B : d9 g =>
      (B.region (-B.epsilon⁻¹) (-B.epsilon⁻¹ / 2) ⊆ A.carrier) ∧
      A.carrier ∩ B.carrier ⊆ A.region (-A.epsilon⁻¹ / 2) A.epsilon⁻¹ ∩
        B.region (-B.epsilon⁻¹) (B.epsilon⁻¹ / 2)) (C.b9 i :: xs) := by
    rw [hlist, List.isChain_ofFn]
    intro k hk
    have hki : i + (k : ℤ) ∈ C.shape.active := hindex ⟨k, by omega⟩
    have hk' : i + (k : ℤ) + 1 ∈ C.shape.active := d8N ⟨k, by omega⟩
    have he := C.aaX _ hki
    have he' := C.aaX _ hk'
    simpa only [Int.natCast_add, Int.natCast_one, ← add_assoc, he, he'] using
      And.intro (C.aBY _ hki hk').2
        (C.aGi _ hki hk')
  let J := (Finset.univ : Finset (Fin n)).image fun k => i + (k.val : ℤ) + 1
  have hJ : ∀ k ∈ J, k ∈ C.shape.active ∧ i < k := by
    intro k hk
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨d8N l, by omega⟩
  let cut := -(3 / 4 : ℝ) * ε⁻¹
  have j8 : cut ∈ Ioo (-ε⁻¹) ε⁻¹ := by dsimp [cut]; constructor <;> linarith
  have eQl : cut < -ε⁻¹ / 2 := by dsimp [cut]; linarith
  obtain ⟨c, hc, kO⟩ := C.fhQ hi J hJ j8.1
  have d8O : c ∈ Ioo (-(C.b9 i).epsilon⁻¹) (C.b9 i).epsilon⁻¹ := by
    rw [hei]
    exact ⟨hc.1, hc.2.trans j8.2⟩
  have bqC : ∀ B ∈ xs,
      Disjoint B.carrier ((C.b9 i).region (-(C.b9 i).epsilon⁻¹) c) := by
    intro B hB
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hB
    rw [hei]
    exact kO _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
  obtain ⟨_, N, _, _, _, _, hlast, bfI⟩ := d9.pWy (C.b9 i) xs cQ c cut d8O
    (by simpa only [hei] using j8) hc.2 (by simpa only [hei] using eQl) hchain bqC
  have hN : N = C.b9 j := by
    simp only [hlist, List.getLast_ofFn_succ] at hlast
    have heq : i + (n : ℤ) = j := by omega
    simpa only [Fin.val_last, heq] using hlast
  have hxs : xs ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    simp only [xs, List.length_ofFn, List.length_nil] at hlen
    omega
  simpa only [hN, hej] using bfI hxs
end PoincareMT.aaz
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open scoped Manifold ContDiff Bundle ENNReal Topology
universe u
namespace PoincareMT.M32
theorem xRz
    (P : c2Y.{u}) :
    ∃ l8 : ℝ, 0 < l8 ∧ l8 ≤ 1 / 200 ∧
      ∀ epsilon : ℝ, 0 < epsilon → epsilon ≤ l8 →
        ∀ r₀ C a1Z rho delta : ℝ,
          0 < r₀ → 0 < C → 0 < a1Z →
          0 < rho → rho < r₀ → 0 < delta →
          ∀ A : aKf.{u},
            anJ * epsilon ≤ A.l8 →
            ∃ h : ℝ, 0 < h ∧
              jV6.{u} epsilon C a1Z r₀ rho delta h := by
  obtain ⟨l4g, xYE, xYF, hpoint⟩ :=
    xYs P
  obtain ⟨iy3, pRr, _hSelectedSmall, aeG⟩ :=
    xYh.{u}
  let l8 := min (l4g / 2) (iy3 / anJ)
  have hPos : 0 < l8 :=
    lt_min (half_pos xYE) (div_pos pRr cf6)
  have b0Y : l8 ≤ l4g :=
    (min_le_left _ _).trans (by linarith)
  refine ⟨l8, hPos, b0Y.trans xYF, ?_⟩
  intro epsilon hepsilon cQ r₀ C a1Z rho delta
    hr₀ hC dUL jD _hrhor₀ hdelta A hA
  have dFw : epsilon ≤ l4g := cQ.trans b0Y
  have yP : anJ * epsilon ≤ iy3 :=
    (le_div_iff₀' cf6).mp (cQ.trans (min_le_right _ _))
  let eta := min delta iy3
  let b := rho / (2 * C)
  let clP := min (rho * eta) (min (rho / 2) (b / 2))
  have jh : 0 < eta := lt_min hdelta pRr
  have d6l : eta ≤ delta := min_le_left _ _
  have fm0 : eta ≤ iy3 := min_le_right _ _
  have hb : 0 < b := div_pos jD (mul_pos (by norm_num) hC)
  have l4a : 0 < clP :=
    lt_min (mul_pos jD jh) (lt_min (half_pos jD) (half_pos hb))
  obtain ⟨h, hh, hle, aHH⟩ := hpoint epsilon hepsilon dFw
    r₀ C a1Z rho eta clP hr₀ hC dUL jD jh l4a A hA
  have j4 : h ≤ min (rho * delta) (rho / (2 * C)) := by
    apply le_min
    · exact (hle.trans (min_le_left _ _)).trans
        (mul_le_mul_of_nonneg_left d6l jD.le)
    · exact (hle.trans ((min_le_right _ _).trans (min_le_right _ _))).trans
        (by change b / 2 ≤ b; linarith)
  refine ⟨h, hh, j4, ?_⟩
  intro F T M _ _ _ _ _ _ _ _ H aao he hconstant aVy Q horn fq
  have aHs : 0 < anJ * H.epsilon :=
    mul_pos cf6 H.epsilon_pos
  have xYG : anJ * H.epsilon ≤ iy3 := by
    simpa only [he] using yP
  have xYH : anJ * H.epsilon ≤ A.l8 := by
    simpa only [he] using hA
  have ju : h ≤ min (rho * eta)
      (min (rho / 2) ((rho / (2 * H.constant)) / 2)) := by
    simpa only [hconstant] using hle
  obtain ⟨D⟩ := aeG A H Q aHs xYG xYH horn
    H.an2 jD jh fm0 hh ju fq
    (aHH H aao he hconstant aVy Q horn fq)
  exact ⟨jV5 D H.an2 jD le_rfl jh d6l⟩
end PoincareMT.M32
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Manifold ContDiff Bundle Topology ENNReal
universe u
namespace PoincareMT.aho
theorem x44 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qg (Qc ℝ (Fin 3)) M]
        [Qh (𝓡 3) ∞ M] [Qf M] [Qj M]
        [T2Space M] [T3Space M] [SecondCountableTopology M]
        {F : uO.{u}} {T : ℝ}
        (H : zX F T M) (g9 : kD.{u})
        {A : Set (H.aej g9)}, Qe A →
        ∀ x₀ : H.aej g9, 0 < (H.agV g9).aF x₀ →
      ∀ᶠ t in 𝓝[<] T, ∀ ht : t ∈ Ico H.reference.kQ T,
        ∀ N : nJ (F.metric t), N.epsilon ≤ ε₀ →
          N.aan ≤ H.constant → N.connection = F.connection t →
          H.reference.inverse t ht '' N.carrier ⊆ Subtype.val '' A →
          H.reference.forward t ht x₀ ∈ N.core →
          ∀ b : ℝ, -N.epsilon⁻¹ + 40 ≤ b → b < N.epsilon⁻¹ →
          Nonempty (izH (H.awp g9) (H.agV g9)
            (2 * H.constant)
            (H.aWF g9 t ht
              (N.vQ ∪ N.j9.region (-N.epsilon⁻¹) b))
            (H.aWF g9 t ht N.core)) := by
  obtain ⟨ε₂, hε₂, cQ, bs4⟩ :=
    x4J.{u}
  let ε₁ := min nJ.fZk.{u}
    nJ.gJi.{u}
  have hε₁ : 0 < ε₁ := lt_min nJ.x3G
    nJ.x4j
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_right _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ _ F T H g9 A hA x₀ hx₀
  filter_upwards [H.x4l g9 hA x₀ hx₀,
    bs4 H g9 hA x₀ hx₀,
    H.x3h g9 hA x₀ hx₀,
    H.x4V g9 hA x₀ hx₀,
    H.x3w g9 hA x₀ hx₀,
    H.x3b g9 hA x₀ hx₀]
    with t ahJ bs4 hscalar z9 awQ ay2
  intro ht N hε hconstant aeS w7 aj8 cut j8 x45
  let U := H.aWF g9 t ht
    (N.vQ ∪ N.j9.region (-N.epsilon⁻¹) cut)
  let K := H.aWF g9 t ht N.core
  have hUsub : U ⊆ H.aWF g9 t ht N.carrier :=
    preimage_mono (union_subset N.a3e
      (fun _ hx => N.aoh hx.1))
  have hxU : x₀ ∈ U := Or.inl (N.aUF aj8)
  obtain ⟨mo, b, hb, hratio⟩ := hscalar ht N hconstant aeS w7 aj8
  obtain ⟨bg, hbg, oR⟩ := awQ ht N hconstant aeS w7 aj8
  obtain ⟨be, hbe, aoC⟩ := ay2 ht N hconstant aeS w7 aj8
  have fZm : cut ∈ Ioo (-N.epsilon⁻¹) N.epsilon⁻¹ := ⟨by linarith, x45⟩
  apply izH.x43
    (H.awp g9) (H.agV g9) (2 * H.constant) U K
    (fun x hx => mo x (hUsub hx))
    (bs4 ht N (hε.trans (min_le_right _ _)) hconstant aeS w7 aj8
      cut fZm)
    ⟨b, hb, fun x hx y hy => hratio x (hUsub hx) y (hUsub hy)⟩
    (z9 ht N hconstant aeS w7 aj8 U hxU hUsub)
    (b := 3 / (4 * H.constant))
  · rw [inv_eq_one_div]
    apply (div_lt_div_iff₀ (by positivity [H.an2])
      (by positivity [H.an2])).mpr
    nlinarith [H.an2]
  · intro x hx
    exact ahJ ht N (hε.trans (min_le_left _ _)) hconstant aeS w7 aj8
      x hx cut j8
  · exact ⟨bg, hbg, fun x hx => oR x (hUsub hx)⟩
  · exact ⟨be, hbe, fun x hx => aoC x (hUsub hx)⟩
end PoincareMT.aho
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 800000
open Set Filter
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT
private theorem x5e {ε a : ℝ} {I : Set ℝ}
    {B : ℝ → abl}
    (hleft : aiP ε (I ∩ Iic a) B)
    (hright : aiP ε (I ∩ Ici a) B) :
    aiP ε I B := by
  obtain ⟨hl, L, hL, hleft⟩ := hleft
  obtain ⟨hr, R, hR, hright⟩ := hright
  refine ⟨?_, max L R, max_lt hL hR, ?_⟩
  · intro s hs
    rcases le_total s a with h | h
    · exact hl s ⟨hs, h⟩
    · exact hr s ⟨hs, h⟩
  · intro s hs z hz
    rcases le_total s a with h | h
    · exact (hleft s ⟨hs, h⟩ z hz).trans (le_max_left _ _)
    · exact (hright s ⟨hs, h⟩ z hz).trans (le_max_right _ _)
namespace zX
variable {M : Type u} [Qa M]
  [Qg (Qc ℝ (Fin 3)) M]
  [Qh (𝓡 3) ∞ M] [Qf M] [Qj M]
  [T2Space M] [T3Space M] [SecondCountableTopology M]
  {F : uO.{u}} {T : ℝ}
theorem x5f
    (H : zX F T M) (g9 : kD.{u})
    (hΩ : H.reference.anV.Nonempty) (hε : H.epsilon ≤ 1 / 200)
    (x₀ : H.aej g9) (hQ : 0 < (H.agV g9).aF x₀)
    {A : Set (H.aej g9)} (hA : Qe A) :
    ∃ s : ℝ, H.reference.kQ < s ∧ s < T ∧
      ∀ t (ht : t ∈ Ioo H.reference.kQ T), s < t →
        ∀ N : zS F t H.epsilon,
          N.center = H.reference.forward t ⟨ht.1.le, ht.2⟩ x₀ →
          H.reference.inverse t ⟨ht.1.le, ht.2⟩ '' N.carrier ⊆ Subtype.val '' A →
          ∀ hR : (F.connection t).aF N.center <
            (H.agV g9).aF x₀,
            aiP (2 * H.epsilon) (Ioc (-1 : ℝ) 0)
              (H.eVX g9 hΩ ht N x₀ hR
                (show H.epsilon ≤ 2 * H.epsilon by linarith [H.epsilon_pos])) := by
  have aaj : H.epsilon ≤ 2 * H.epsilon := by linarith [H.epsilon_pos]
  have hm : ⌊(2 * H.epsilon)⁻¹⌋₊ ≤ ⌊H.epsilon⁻¹⌋₊ :=
    Nat.floor_mono ((inv_le_inv₀ (mul_pos (by norm_num) H.epsilon_pos) H.epsilon_pos).2 aaj)
  obtain ⟨η, hη, a2B⟩ := aho.x5g H.epsilon_pos
  obtain ⟨sJ, B, hsJ, izJ, hB, qO⟩ :=
    H.x5h g9 hΩ hε x₀ hQ hA ⌊(2 * H.epsilon)⁻¹⌋₊ hm
  obtain ⟨sC, hsC, x5i, lB⟩ := H.x5j g9 x₀ hQ
  have ko : T - η / (B + 1) < T := by
    have : 0 < η / (B + 1) := by positivity
    linarith
  obtain ⟨s, hs, hsT⟩ := exists_between (max_lt izJ (max_lt x5i ko))
  have izK : sJ < s := (le_max_left _ _).trans_lt hs
  have x5k : sC < s := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hs)
  have jBz : T - η / (B + 1) < s :=
    (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hs)
  refine ⟨s, hsJ.trans izK, hsT, ?_⟩
  intro t ht hst N hcenter hNA hR
  let Q := (H.agV g9).aF x₀
  let q := (F.connection t).aF N.center
  let d := Q * (T - t)
  have w7 : MapsTo (H.reference.inverse t ⟨ht.1.le, ht.2⟩)
      N.carrier H.reference.anV := by
    intro y hy
    obtain ⟨w, _, hw⟩ := hNA (mem_image_of_mem _ hy)
    exact hw ▸ w.property
  obtain ⟨hc, aNQ, hcε, hd, hdε⟩ :=
    lB t ⟨ht.1.le, ht.2⟩ (x5k.trans hst) N hcenter hR
  have cQ : B * (T - t) ≤ η := by
    have hdt : 0 ≤ T - t := sub_nonneg.mpr ht.2.le
    have iJ : T - t < η / (B + 1) := by linarith
    have hprod := (lt_div_iff₀ (by positivity : 0 < B + 1)).1 iJ
    nlinarith
  have hzero : (0 : ℝ) ∈ Ioc (-1 : ℝ) 0 := by constructor <;> norm_num
  have lTf : acF H.epsilon 0
      (avJ N.alC N.cO 0) :=
    ⟨N.aj0.1 0 hzero, N.aj0.2.choose,
      N.aj0.2.choose_spec.1,
      N.aj0.2.choose_spec.2 0 hzero⟩
  have hr (τ : ℝ) (hτ : τ ∈ Ioc (-1 : ℝ) 0 ∩ Ici (-d)) :
      T + τ / Q ∈ Icc t T := by
    constructor
    · have hdiv : t - T ≤ τ / Q := by
        apply (le_div_iff₀ (show 0 < Q from hQ)).2
        have j8 : -(Q * (T - t)) ≤ τ := hτ.2
        nlinarith
      linarith
    · exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg hτ.1.2 hQ.le)
  have htail := a2B hc aNQ hcε hdε
    (avJ N.alC N.cO 0)
    (H.eVX g9 hΩ ht N x₀ hR aaj) lTf
    (fun τ hτ => ?_) (fun τ hτ z hz j hj a b => ?_)
  · exact x5e
      (H.x5l g9 hΩ ht N x₀ hR
        w7 hc aNQ hcε hdε) htail
  · have hg := (H.l5K g9 ⟨ht.1.le, ht.2⟩ N x₀ w7).mono
      (prod_mono subset_rfl (aEd.bC8 H.epsilon_pos aaj))
    apply (eSg
      ((H.am8 g9).metric (T + τ / Q)) hg Q).congr
    intro z hz v w
    exact H.pTw g9 hΩ ht N x₀ hR aaj w7
      hτ.1 ⟨ht.1.trans_le (hr τ hτ).1, (hr τ hτ).2⟩ z hz v w
  · exact (qO t ht (izK.trans hst).le N hcenter hNA hR aaj τ hτ.1
      (hr τ hτ) z hz j hj a b).trans cQ
end zX
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff
universe u
namespace PoincareMT.nJ
theorem jKj :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qg (Qc ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
        [Qf M] [Qj M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ →
        ∀ (H : avV g) (T : aaz g C.epsilon),
          C.boW H T →
          ∃ A : aKh g, A.cap = C ∧
            A.iG.epsilon = C.epsilon ∧ HEq A.iG.chain T ∧
            A.carrier = C.carrier ∪ (T.aeA : Set M) := by
  obtain ⟨ε₁, hε₁, cQ, hfinite⟩ := adtn.{u}
  obtain ⟨ε₂, hε₂, -, yI⟩ := adti.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε H T hT
  have akf : ∀ j ∈ T.shape.active, 0 < j → (T.b9 j).center ∉ C.carrier :=
    fun j hj hpos => (hT.centers j hj hpos).2
  rcases hT.rWC with ⟨b, hshape⟩ | hshape
  · exact hfinite C (hε.trans (min_le_left _ _)) T 0 b hshape hT.bPP akf
  · exact yI C (hε.trans (min_le_right _ _)) T 0 hshape hT.bPP akf
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.nJ
private theorem i7y {X : Type*} [Qa X]
    {S U : Set X} (hS : IsConnected S) (hU : IsOpen U)
    (nZ : (U ∩ S).Nonempty) (hdis : Disjoint S (frontier U)) : S ⊆ U := by
  rw [← hU.interior_eq]
  apply Poincare.Topology.beV
    hS.isPreconnected hdis
  rwa [hU.interior_eq, inter_comm]
theorem adsL :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qg (Qc ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
        [Qf M] [Qj M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ →
        ∀ (H : avV g) (T : aaz g C.epsilon),
          C.boW H T → ∀ b : ℤ, T.shape = .finite 0 b →
          ∀ (D : nJ g) (e : M ≃ₜ M),
            e '' D.aa4 ⊆ C.carrier ∪ (T.aeA : Set M) →
            e '' D.vQ ⊆ C.carrier ∪ (T.aeA : Set M) ∨
              (Qe (e '' closure (connectedComponent D.tZ.center \
                  D.vQ)) ∧
                e '' closure (connectedComponent D.tZ.center \ D.vQ) ⊆
                  C.carrier ∪ (T.aeA : Set M)) := by
  obtain ⟨ε₀, hε₀, cQ, f2D⟩ := adsM.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε H T hT b hshape D e fq
  have hDs : Qe D.aa4 := D.aCB.of_isClosed_subset
    (D.aFw ▸ isClosed_frontier) D.boX
  obtain ⟨U, hU, hcompact, hUA, hDU, hconn⟩ :=
    f2D C hε H T hT b hshape (hDs.image e.continuous) fq
  let V := e.symm '' U
  have hV : IsOpen V := e.symm.isOpenMap U hU
  have cze : Qe (closure V) := by
    rw [← e.symm.image_closure]
    exact hcompact.image e.symm.continuous
  have hVA : e '' closure V ⊆ C.carrier ∪ (T.aeA : Set M) := by
    rw [← e.symm.image_closure]
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    simpa only [e.apply_symm_apply] using hUA hy
  have hDV : D.aa4 ⊆ V := fun x hx =>
    ⟨e x, hDU (mem_image_of_mem e hx), e.symm_apply_apply x⟩
  have aNL : IsConnected (frontier V) := by
    rw [← e.symm.image_frontier]
    exact hconn.image e.symm e.symm.continuous.continuousOn
  have hdis : Disjoint (frontier V) D.aa4 :=
    disjoint_left.mpr (fun x hx hxD => hx.2 (hV.interior_eq.symm ▸ hDV hxD))
  have hp : D.tZ.center ∈ D.aa4 :=
    D.ar5.symm ▸ D.tZ.aay
  have nta : (V ∩ D.core).Nonempty :=
    mem_closure_iff.mp (D.dKV.symm ▸ D.boX hp)
      V hV (hDV hp)
  have ntb : (V ∩ (connectedComponent D.tZ.center \ D.vQ)).Nonempty :=
    mem_closure_iff.mp ((D.rWo.symm ▸ hp).1) V hV (hDV hp)
  rcases D.e6E aNL.isPreconnected hdis with lP | hext
  · right
    have hsub : connectedComponent D.tZ.center \ D.vQ ⊆ V := by
      apply i7y D.iAG hV ntb
      exact disjoint_left.mpr (fun x hx hxF => hx.2 (D.aUF (lP hxF)))
    have hcl := closure_mono hsub
    exact ⟨(cze.of_isClosed_subset isClosed_closure hcl).image e.continuous,
      (image_mono hcl).trans hVA⟩
  · left
    have hsub : D.core ⊆ V := by
      apply i7y D.cKi hV nta
      exact disjoint_left.mpr (fun x hx hxF => hext hxF (D.aUF hx))
    rw [← D.dKV]
    exact (image_mono (closure_mono hsub)).trans hVA
theorem adsN :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [Qa M]
        [Qg (Qc ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
        [Qf M] [Qj M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M},
        ∀ C : nJ g, C.epsilon ≤ ε₀ →
        ∀ (H : avV g) (T : aaz g C.epsilon),
          C.boW H T → ∀ b : ℤ, T.shape = .finite 0 b →
          ∀ (D : nJ g) (e : M ≃ₜ M),
            e '' D.aa4 ⊆ C.carrier ∪ (T.aeA : Set M) →
            e '' D.carrier = D.carrier →
            (frontier (C.carrier ∪ (T.aeA : Set M)) ∩ (e '' D.vQ)).Nonempty →
            C.carrier ∪ (T.aeA : Set M) ∪ D.carrier =
                connectedComponent C.tZ.center ∧
              Qe (C.carrier ∪ (T.aeA : Set M) ∪ D.carrier) := by
  obtain ⟨ε₀, hε₀, cQ, kH⟩ := adsL.{u}
  refine ⟨ε₀, hε₀, cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g C hε H T hT b hshape D e fq o7 kS
  let A := C.carrier ∪ (T.aeA : Set M)
  have hA : IsOpen A := C.rO.union T.aeA.isOpen
  have hcenter : C.j9.center ∈ C.j9.carrier :=
    C.j9.abQ C.j9.aay
  have nZ : (C.carrier ∩ (T.aeA : Set M)).Nonempty :=
    ⟨C.j9.center, C.aoh hcenter,
      mem_iUnion.mpr ⟨⟨0, hT.bJc⟩, hT.bPP.symm ▸ hcenter⟩⟩
  have hconn : IsConnected A := C.aNT.union nZ T.exT
  have fc4 : A ⊆ connectedComponent C.tZ.center :=
    hconn.subset_connectedComponent (Or.inl (C.aEz
      (C.tZ.abQ C.tZ.aay)))
  rcases kH C hε H T hT b hshape D e fq with lU | ⟨hc, abY⟩
  · obtain ⟨x, hx, hxD⟩ := kS
    exact False.elim ((hA.frontier_eq ▸ hx).2 (lU hxD))
  · have qsd : e D.tZ.center ∈ A := by
      apply fq
      apply mem_image_of_mem
      rw [D.ar5]
      exact D.tZ.aay
    have xO : e '' connectedComponent D.tZ.center =
        connectedComponent C.tZ.center := by
      have h := e.image_connectedComponentIn (s := univ)
        (x := D.tZ.center) (mem_univ _)
      simp only [image_univ, e.surjective.range_eq, connectedComponentIn_univ] at h
      exact h.trans (connectedComponent_eq (fc4 qsd)).symm
    have hclosed : e '' D.vQ ∪
        e '' closure (connectedComponent D.tZ.center \ D.vQ) =
        connectedComponent C.tZ.center := by
      rw [← image_union, D.ggU, xO]
    have hunion : A ∪ D.carrier = connectedComponent C.tZ.center := by
      apply Subset.antisymm
      · apply union_subset fc4
        rw [← o7, ← xO]
        exact image_mono D.dd5
      · rw [← hclosed]
        apply union_subset _ (abY.trans subset_union_left)
        apply Subset.trans _ subset_union_right
        rw [← o7]
        exact image_mono D.a3e
    refine ⟨hunion, ?_⟩
    rw [hunion, ← hclosed]
    exact (D.aCB.image e.continuous).union hc
end PoincareMT.nJ
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT.baL
theorem adsS :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 1000 ∧
      ∀ {M : Type u} [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
        [MeasurableSpace M] [BorelSpace M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {X : Set M},
        ∀ {C : nJ g} {T : auu g X} {side : Bool},
          baL C T side → C.epsilon ≤ ε₀ →
          let U : Opens M := ⟨C.carrier, C.rO⟩
          let V : Opens M := ⟨T.carrier, T.rO⟩
          ∃ s ∈ Ioo 0 C.epsilon⁻¹, ∃ δ : ℝ,
            0 < δ ∧ 0 < s - δ ∧ s + δ < C.epsilon⁻¹ ∧
            C.j9.region (s - δ) C.epsilon⁻¹ ⊆ (U ⊓ V : Opens M) ∧
            ∃ r : ℝ, 0 < r ∧ r < δ ∧
            ∃ (F : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
                e8 (U ⊓ V : Opens M) ∞)
              (G : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) e8 V ∞),
              (∀ p : e8, |p.2| < r →
                (F p : M) = C.j9.cO (p.1, s + p.2)) ∧
              (∀ p : e8, |p.2| < r →
                (G p : M) = C.j9.cO (p.1, s + p.2)) ∧
              let K := C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) s)
              IsCompact K ∧ K ⊆ C.carrier ∧ C.vQ ⊆ interior K ∧
                frontier K = range (fun q : aZ => C.j9.cO (q, s)) ∧
                C.carrier \ K ⊆ (U ⊓ V : Opens M) ∧
                ((U ⊓ V : Opens M) : Set M) \ K = C.j9.region s C.epsilon⁻¹ ∧
                (∀ p : e8, (F p : M) ∈ interior K ↔ p.2 < 0) ∧
                (∀ p : e8, (F p : M) ∈ K ↔ p.2 ≤ 0) ∧
                (∀ p : e8, (G p : M) ∈ interior K ↔ p.2 < 0) ∧
                ∀ p : e8, (G p : M) ∈ K ↔ p.2 ≤ 0 := by
  obtain ⟨ε₁, hε₁, cQ, aQu⟩ := adsT.{u}
  obtain ⟨ε₂, hε₂, _, bTE⟩ := nJ.dTm.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g X C T side A hC
  let U : Opens M := ⟨C.carrier, C.rO⟩
  let V : Opens M := ⟨T.carrier, T.rO⟩
  obtain ⟨s, hs, δ, hδ, hlo, hhi, htail, η, hη, hηδ, F, aos,
      hK, hKC, lP, cW, e6G, ntc, csS, _⟩ :=
    aQu A (hC.trans (min_le_left _ _))
  let K := C.vQ ∪ closure (C.j9.region (-C.epsilon⁻¹) s)
  have hR : 0 < C.epsilon⁻¹ := inv_pos.mpr C.epsilon_pos
  obtain ⟨_, _, hint, _, _, _⟩ := bTE C (hC.trans (min_le_right _ _)) s
    ⟨(neg_lt_zero.mpr hR).trans hs.1, hs.2⟩
  have ad6 : C.j9.region (s - δ) (s + δ) ⊆ T.carrier := by
    intro x hx
    exact (htail ⟨hx.1, hx.2.1, hx.2.2.trans hhi⟩).2
  obtain ⟨hcL, hcR, hcover, _, _⟩ := C.lEY
    T.rO T.cylinder.aNT hK.isClosed hδ
    ((neg_lt_zero.mpr hR).trans hlo) hhi ad6 hint cW
  have alQ := T.cylinder.ac6P U V hK hKC
    F.toHomeomorph csS ntc
  have hlo' : -C.j9.epsilon⁻¹ < s - δ := by
    rw [C.afa]
    exact (neg_lt_zero.mpr hR).trans hlo
  have bZX : s + δ < C.j9.epsilon⁻¹ := by rwa [C.afa]
  obtain ⟨c, hcs, hct, hc, hci, azf⟩ := C.j9.lEZ hlo' bZX
  obtain ⟨E, _⟩ := C.j9.etU
  let J := E.symm.trans (T.cylinder.toDiffeomorph V)
  have hS : range (fun q : aZ => c (q, 0)) =
      range (fun q : aZ => C.j9.cO (q, s)) := by
    congr 1
    funext q
    simpa only [add_zero] using azf (q, 0)
  obtain ⟨σ, hσ, hσδ, G, hG⟩ := Poincare.lE0
    V J hδ c hcs (hct ▸ ad6) hc hci (T.carrier ∩ interior K) (T.carrier \ K)
    (T.rO.inter isOpen_interior) (T.rO.inter hK.isClosed.isOpen_compl)
    hcL hcR (disjoint_left.mpr fun _ hx hy => hy.2 (interior_subset hx.2))
    (by rw [hS, ← cW]; exact hcover) alQ
  have axV (p : e8) (hp : |p.2| < σ) :
      (G p : M) = C.j9.cO (p.1, s + p.2) :=
    (hG p hp).trans (azf p)
  have aoQ : range (fun q : aZ => (G (q, 0) : M)) = frontier K := by
    rw [cW]
    congr 1
    funext q
    simpa only [add_zero] using axV (q, 0) (by simpa using hσ)
  let q := (C.j9.dD C.j9.center).1
  let p₀ : e8 := (q, -σ / 2)
  have hp₀ : p₀.2 < 0 := by dsimp [p₀]; linarith
  have hpσ : |p₀.2| < σ := by rw [abs_of_neg hp₀]; dsimp [p₀]; linarith
  have aqD : (G p₀ : M) ∈ T.carrier ∩ interior K := by
    refine ⟨(G p₀).property, ?_⟩
    rw [hint]
    apply Or.inr
    rw [axV p₀ hpσ]
    have hdom : (q, s + p₀.2) ∈ C.j9.acG := by
      rw [d9.acG, C.afa]
      refine ⟨mem_univ _, ?_, ?_⟩ <;> dsimp [p₀] <;> linarith
    refine ⟨C.j9.acj hdom, ?_⟩
    rw [C.j9.aib hdom]
    constructor <;> dsimp [p₀] <;> linarith
  let : ConnectedSpace aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num) 0 (by norm_num))
  obtain ⟨hleft, hright⟩ := Poincare.Topology.lE1
    V G.toHomeomorph (T.rO.inter isOpen_interior)
    (T.rO.inter hK.isClosed.isOpen_compl) hcL.isPreconnected
    (disjoint_left.mpr fun _ hx hy => hy.2 (interior_subset hx.2))
    (aoQ.symm ▸ hcover) hp₀ aqD
  have abY : C.carrier \ K ⊆ (U ⊓ V : Opens M) := by
    intro x hx
    have arW := (C.b1R ▸ hx.1).resolve_left
      (fun h => hx.2 (Or.inl h))
    have hz := (C.j9.aa3 x arW).2
    rw [C.afa] at hz
    have hxs : s ≤ (C.j9.dD x).2 := by
      by_contra h
      exact hx.2 (Or.inr (subset_closure ⟨arW, hz.1, lt_of_not_ge h⟩))
    exact htail ⟨arW, by linarith, hz.2⟩
  let r := min η σ
  have hr : 0 < r := lt_min hη hσ
  refine ⟨s, hs, δ, hδ, hlo, hhi, htail, r, hr,
    (min_le_left _ _).trans_lt hηδ, F, G,
    (fun p hp => aos p (hp.trans_le (min_le_left _ _))),
    (fun p hp => axV p (hp.trans_le (min_le_right _ _))),
    hK, hKC, lP, cW, abY, e6G, ntc, csS, ?_, ?_⟩
  · intro p
    exact (and_iff_right (G p).property).symm.trans (hleft p)
  · intro p
    have h : (G p : M) ∉ K ↔ 0 < p.2 :=
      (and_iff_right (G p).property).symm.trans (hright p)
    simpa only [not_not, not_lt] using not_congr h
end PoincareMT.baL
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M25
theorem zt3 :
    moD.{u} := by
  obtain ⟨ec, hcp, dnB, adhV⟩ :=
    axp.rOS.{u}
  obtain ⟨eg, hgp, _, geometry⟩ := axp.adhW.{u}
  obtain ⟨ed, hdp, _, decompose⟩ :=
    aaz.adhO.{u}
  obtain ⟨ep, hpp, _, products⟩ := aaz.adhN.{u}
  obtain ⟨ei, hip, _, nnr⟩ :=
    aaz.rPa.{u}
  refine ⟨min ec (min eg (min ed (min ep ei))), by positivity,
    (min_le_left _ _).trans dnB, ?_⟩
  intro M _ _ _ _ _ _ g H cQ oL hnon hcompact
  classical
  rcases le_min_iff.mp cQ with ⟨hec, cQ⟩
  rcases le_min_iff.mp cQ with ⟨heg, cQ⟩
  rcases le_min_iff.mp cQ with ⟨hed, cQ⟩
  rcases le_min_iff.mp cQ with ⟨hep, hei⟩
  have hconnected : IsConnected (univ : Set M) := oL ▸ H.bho
  let : Ql M := connectedSpace_iff_univ.mpr hconnected
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  obtain ⟨x0, hx0⟩ := H.bho.nonempty
  obtain ⟨N0, hN0, _hN0center⟩ := H.bCK x0 hx0
  obtain ⟨b, C, R, _Pold, _Qold, hshape, _hsource, hstart, _hquarters,
    _hhistory, _hincidence, _hRsource, heR, _hRfrontier, cjI, dBO,
    aqe, _hPold, _hQold, _heQold, _hQoldcenter, _hwholeOld, _hcompactOld⟩ :=
    adhV H hec oL N0 hN0 (hnon N0 hN0)
  let L : ℝ := H.epsilon⁻¹
  let N := C.b9 0
  let B := C.b9 (b : ℤ)
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  have hL : 0 < L := inv_pos.mpr H.epsilon_pos
  have adhX : ∀ c ∈ Ioo (-L) 0, ¬ Disjoint R.carrier (N.region (-L) c) := by
    simpa only [N, hstart] using aqe
  obtain ⟨_P, Q, Rh, f, hN, hR, _lo, _rlo, _rhi, _hP, _hQP, hRh,
    heQ, amY, _hQcenter, hf, bf, gSp, hhN, bN, gSm, hhR, bR, gS2,
    cjJ, cjK, _hgeometryRest⟩ :=
    geometry H heg oL C 0 (b : ℤ) hshape R heR dBO cjI adhX
  let Sm : Set M := range (fun q => N.cO (q, hN q))
  let Sp : Set M := range (fun q : aZ => B.cO (q, 3 * L / 4))
  let bzy : Set M := N.cO '' {z | -L < z.2 ∧ z.2 < hN z.1}
  let a27 : Set M := connectedComponentIn (U \ Sp)
    (B.cO ((B.dD B.center).1, 7 * L / 8))
  let K : Set M := U \ (bzy ∪ a27)
  let DR : Set M := Rh.cO '' {z | f z.1 < z.2 ∧ z.2 < hR z.1}
  let DQ : Set M := Q.region (-L / 4) 0
  let W : Set M := (U ∪ R.carrier) ∪ Q.carrier
  obtain ⟨hKcompact, _hKfrontier, _hDRopen, _hDRconnected, _hDQopen,
    _hDQconnected, nns, nnt, gf8, gga, _hDRfrontier,
    _hDQfrontier, hKR, hKQ, hRQ, aiE, _hpiecesRest⟩ :=
    decompose C hed 0 (b : ℤ) hshape R Rh Q heR hRh heQ dBO cjI
      f hN hR hf.continuous hhN.continuous hhR.continuous bf bN bR
      gSp gSm gS2 cjJ cjK
  change (K ∪ closure DR) ∪ closure DQ = W at aiE
  have biE : Qe W := by
    rw [← aiE]
    exact (hKcompact.union gf8).union gga
  have amu : IsOpen W :=
    ((isOpen_iUnion fun i => isOpen_iUnion fun _ =>
      (C.b9 i).rO).union R.rO).union Q.rO
  have adhY : (0 : ℤ) ∈ C.shape.active := by
    rw [hshape]
    exact ⟨le_rfl, by positivity⟩
  have iQa : W = univ :=
    IsClopen.eq_univ ⟨biE.isClosed, amu⟩
      ⟨N.center, Or.inl (Or.inl (mem_iUnion₂.mpr
        ⟨0, adhY, N.abQ N.aay⟩))⟩
  obtain ⟨eta, jh, _hetacap, e, hsource, hsmooth, b0T, nnu,
    nnv, cAd, cQR, e58, fq⟩ :=
    products C hshape hep Rh Q amY heQ f hN hR hf hhN hhR bf bN bR gSp gSm gS2
  change e 0 '' (univ ×ˢ Icc (0 : ℝ) 1) = K at b0T
  have dm4 : e 1 '' (univ ×ˢ Icc (0 : ℝ) 1) = closure DR :=
    nnu.trans nns.symm
  have dKJ : e 2 '' (univ ×ˢ Icc (0 : ℝ) 1) = closure DQ :=
    nnv.trans nnt.symm
  have hinter (i : Fin 3) :
      (e i '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩
          (e (i + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) =
        range (fun q : aZ => e (i + 1) (q, 0)) := by
    fin_cases i
    · change (e 0 '' _) ∩ (e 1 '' _) = range (fun q : aZ => e 1 (q, 0))
      rw [b0T, dm4, cQR]
      exact hKR
    · change (e 1 '' _) ∩ (e 2 '' _) = range (fun q : aZ => e 2 (q, 0))
      rw [dm4, dKJ, e58]
      exact hRQ
    · change (e 2 '' _) ∩ (e 0 '' _) = range (fun q : aZ => e 0 (q, 0))
      rw [dKJ, b0T, cAd, inter_comm]
      exact hKQ
  have aGy : (⋃ i : Fin 3, e i '' (univ ×ˢ Icc (0 : ℝ) 1)) =
      (K ∪ closure DR) ∪ closure DQ := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      fin_cases i
      · exact Or.inl (Or.inl (b0T ▸ hi))
      · exact Or.inl (Or.inr (dm4 ▸ hi))
      · exact Or.inr (dKJ ▸ hi)
    · rintro ((hx | hx) | hx)
      · exact mem_iUnion.mpr ⟨0, b0T.symm ▸ hx⟩
      · exact mem_iUnion.mpr ⟨1, dm4.symm ▸ hx⟩
      · exact mem_iUnion.mpr ⟨2, dKJ.symm ▸ hx⟩
  obtain ⟨p, cS2, nnw, i5m, abp, dZy⟩ :=
    rQy jh e hsource hsmooth
      fq hinter (aGy.trans (aiE.trans iQa))
  let vP : Set (d9 g) := (C.b9 '' C.shape.active) ∪ {Rh, Q}
  have aHH (A : d9 g) (hA : A ∈ vP) : A.epsilon = H.epsilon := by
    rcases hA with ⟨i, hi, rfl⟩ | hA
    · exact C.aaX i hi
    · rcases mem_insert_iff.mp hA with rfl | hA
      · exact amY
      · obtain rfl := mem_singleton_iff.mp hA
        exact heQ
  have eFb : Rh.carrier = R.carrier := by
    rcases hRh with rfl | rfl <;> rfl
  have nnx : (univ : Set M) = ⋃ A : {A // A ∈ vP}, A.1.carrier := by
    apply Subset.antisymm
    · intro x hx
      have hxW : x ∈ W := iQa.symm ▸ hx
      rcases hxW with (hxU | hxR) | hxQ
      · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxU
        exact mem_iUnion.mpr ⟨⟨C.b9 i, Or.inl ⟨i, hi, rfl⟩⟩, hxi⟩
      · exact mem_iUnion.mpr ⟨⟨Rh, Or.inr (mem_insert _ _)⟩, eFb.symm ▸ hxR⟩
      · exact mem_iUnion.mpr ⟨⟨Q, Or.inr (mem_insert_of_mem _ (mem_singleton _))⟩, hxQ⟩
    · exact subset_univ _
  have enlarge {V S T : Set M} (h : at2 V S T) :
      at2 univ S T := by
    obtain ⟨F, hF, ht, hstart, j6⟩ := h
    exact ⟨F, hF, fun t ht' => ⟨(ht t ht').1, subset_univ _⟩, hstart, j6⟩
  have nny : at2 Rh.carrier Rh.lK Sp := by
    have hzero (_q : aZ) : (0 : ℝ) ∈ Ioo (-Rh.epsilon⁻¹) Rh.epsilon⁻¹ :=
      Rh.dRj
    have nnz (q : aZ) : f q ∈ Ioo (-Rh.epsilon⁻¹) Rh.epsilon⁻¹ := by
      rw [amY]
      change f q ∈ Ioo (-L) L
      constructor <;> linarith [(bf q).1, (bf q).2]
    have h := Rh.jBI (fun _ => 0) f
      contMDiff_const hf hzero nnz
    rw [Rh.cRx, ← gSp] at h
    exact h
  have nnA : Q.lK = Sm := (gSm.trans Q.cRx).symm
  have nnB : {x : M | x ∈ univ ∧ p x = abJ.b3X 3 0} = Sm := by
    have h := (dZy 0).trans cAd
    simpa only [mem_univ, true_and, preimage, mem_singleton_iff,
      Fin.val_zero, Nat.cast_zero] using h
  have i5n : {x : M | x ∈ univ ∧ p x = abJ.b3X 3 1} = Sp := by
    have h := (dZy 1).trans cQR
    simpa only [mem_univ, true_and, preimage, mem_singleton_iff,
      Fin.val_one, Nat.cast_one] using h
  have bvO (A : d9 g) (hA : A ∈ vP) : ∃ z : auS,
      at2 univ A.lK {x | x ∈ univ ∧ p x = z} := by
    rcases hA with ⟨i, hi, rfl⟩ | hA
    · refine ⟨abJ.b3X 3 1, ?_⟩
      rw [i5n]
      exact enlarge (nnr C hshape hei i hi)
    · rcases mem_insert_iff.mp hA with rfl | hA
      · refine ⟨abJ.b3X 3 1, ?_⟩
        rw [i5n]
        exact enlarge nny
      · have heq := mem_singleton_iff.mp hA
        subst A
        refine ⟨abJ.b3X 3 0, ?_⟩
        rw [nnB, ← nnA]
        exact enlarge Q.vcj
  let model : dcw.{u} := {
    carrier := M
    bXs := inferInstance
    fj9 := inferInstance
    fka := inferInstance
    projection := p
    cSw := cS2
    dGF := nnw
    a12 := i5m
    dTl := by
      intro z
      obtain ⟨V, hV, hz, T, hTs, hTt, noF, adbJ, hTp⟩ := abp z
      refine ⟨V, hV, hz, T, T.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hTs, ← hTt]
        exact T.image_source_eq_target
      · rw [← hTs]
        exact T.leftInvOn
      · rw [← hTt]
        exact T.rightInvOn
      · rwa [← hTs]
      · rwa [← hTt]
      · rwa [← hTs] }
  refine ⟨{
    epsilon := H.epsilon
    epsilon_pos := H.epsilon_pos
    rOG := hec.trans dnB
    carrier := univ
    aCA := subset_univ _
    connected := hconnected
    compact := hcompact
    component := ⟨N0.center, (PreconnectedSpace.connectedComponent_eq_univ N0.center).symm⟩
    model := model
    homeomorph := Homeomorph.Set.univ M
    forward := id
    inverse := id
    ew2 := fun _ => rfl
    inverse_eq := fun _ => rfl
    aa6 := contMDiff_id.contMDiffOn
    yF := contMDiff_id
    vP := vP
    aR8 := aHH
    lpm := nnx
    rOH := bvO }, rfl, rfl⟩
end PoincareMT.M25
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT
theorem axp.nm3 :
    ∃ oB : ℝ, 0 < oB ∧ oB ≤ 1 / 200 ∧
      ∀ {M : Type u} [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
      [T3Space M] {g : RiemannianMetric 3 M},
      ∀ (H : axp g), H.epsilon ≤ oB →
      ∀ (C : aaz g H.epsilon),
      ∀ a b : ℤ, C.shape = ae6.finite a b →
        let L := H.epsilon⁻¹
        let N := C.b9 a
        let B := C.b9 b
        let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
        ∀ (R : d9 g), R.epsilon = H.epsilon →
          R.center ∈ closure (B.region 0 L) → R.center ∉ U →
          (∀ t ∈ Set.Ioo (-L) 0,
            ¬ Disjoint R.carrier (N.region (-L) t)) →
          ∀ (P : d9 g), P ∈ H.vP →
            P.center ∈ H.X ∩ N.region (-L) (-(4 * L / 5)) →
            ∃ (Q : d9 g) (F : bW5 g H.X),
              (Q = P ∨ Q = P.reverse) ∧ F.epsilon = H.epsilon ∧
                F.carrier = (U ∪ R.carrier) ∪ Q.carrier := by
  obtain ⟨eg, hgp, kwj, geometry⟩ :=
    axp.ac7O.{u}
  obtain ⟨ed, hdp, _, decompose⟩ :=
    aaz.ac70.{u}
  obtain ⟨ep, hpp, _, products⟩ :=
    aaz.ac71.{u}
  obtain ⟨ei, hip, _, nnr⟩ :=
    aaz.rPa.{u}
  refine ⟨min eg (min ed (min ep ei)), by positivity,
    (min_le_left _ _).trans kwj, ?_⟩
  intro M _ _ _ _ _ _ g H cQ C a b hshape
  classical
  let : T2Space M := @T25Space.t2Space M _ (@T3Space.t25Space M _ inferInstance)
  rcases le_min_iff.mp cQ with ⟨heg, cQ⟩
  rcases le_min_iff.mp cQ with ⟨hed, cQ⟩
  rcases le_min_iff.mp cQ with ⟨hep, hei⟩
  let L : ℝ := H.epsilon⁻¹
  let N := C.b9 a
  let B := C.b9 b
  let U : Set M := ⋃ i ∈ C.shape.active, (C.b9 i).carrier
  dsimp only
  intro R heR hy hout aqe P hP hz
  have hL : 0 < L := inv_pos.mpr H.epsilon_pos
  let v := (N.dD P.center).2
  let c := -(17 * L / 20) - v
  have hv : -L < v ∧ v < -(4 * L / 5) := hz.2.2
  have hshift : c ∈ Ioo (-L / 20) (3 * L / 20) := by
    dsimp only [c]
    constructor <;> linarith only [hv.1, hv.2]
  obtain ⟨Q, Rh, _w, f, hN, hR, _lo, _rlo, _rhi, hQP, hRh,
    heQ, amY, _hw, _hu, _hv0, _hclose, _hcrossR, _hcrossQ,
    hf, bf, gSp, hhN, bN, gSm, hhR, bR, gS2, cjJ, cjK,
    _hlo, _hloa, _hrlo, _hrmid, _hrhi, _hretained, biE, xO, hX⟩ :=
    geometry H heg C a b hshape R heR hy hout aqe P hP hz
  let Sm : Set M := range (fun q => N.cO (q, hN q))
  let Sp : Set M := range (fun q : aZ => B.cO (q, 3 * L / 4))
  let bzy : Set M := N.cO '' {z | -L < z.2 ∧ z.2 < hN z.1}
  let a27 : Set M := connectedComponentIn (U \ Sp)
    (B.cO ((B.dD B.center).1, 7 * L / 8))
  let K : Set M := U \ (bzy ∪ a27)
  let DR : Set M := Rh.cO '' {z | f z.1 < z.2 ∧ z.2 < hR z.1}
  let DQ : Set M := Q.region (c - L / 4) c
  let W : Set M := (U ∪ R.carrier) ∪ Q.carrier
  change IsCompact W at biE
  change W = connectedComponent P.center at xO
  change H.X ⊆ W at hX
  have iKg : IsConnected W := by
    rw [xO]
    exact isConnected_connectedComponent
  have amu : IsOpen W :=
    ((isOpen_iUnion fun i => isOpen_iUnion fun _ =>
      (C.b9 i).rO).union R.rO).union Q.rO
  let Wo : TopologicalSpace.Opens M := ⟨W, amu⟩
  obtain ⟨_hKcompact, _hKfrontier, _hDRopen, _hDRconnected, _hDQopen,
    _hDQconnected, nns, nnt, _hDRcompact, _hDQcompact, _hDRfrontier,
    _hDQfrontier, hKR, hKQ, hRQ, aiE, _hpiecesRest⟩ :=
    decompose C hed a b hshape c hshift R Rh Q heR hRh heQ hy hout
      f hN hR hf.continuous hhN.continuous hhR.continuous bf bN bR
      gSp gSm gS2 cjJ cjK
  change (K ∪ closure DR) ∪ closure DQ = W at aiE
  obtain ⟨eta, jh, _hetacap, e, hsource, hsmooth, b0T, nnu,
    nnv, cAd, cQR, e58, fq⟩ :=
    products C hshape hep c hshift Rh Q amY heQ f hN hR
      hf hhN hhR bf bN bR gSp gSm gS2
  change e 0 '' (univ ×ˢ Icc (0 : ℝ) 1) = K at b0T
  have dm4 : e 1 '' (univ ×ˢ Icc (0 : ℝ) 1) = closure DR :=
    nnu.trans nns.symm
  have dKJ : e 2 '' (univ ×ˢ Icc (0 : ℝ) 1) = closure DQ :=
    nnv.trans nnt.symm
  have hinter (i : Fin 3) :
      (e i '' (univ ×ˢ Icc (0 : ℝ) 1)) ∩
          (e (i + 1) '' (univ ×ˢ Icc (0 : ℝ) 1)) =
        range (fun q : aZ => e (i + 1) (q, 0)) := by
    fin_cases i
    · change (e 0 '' _) ∩ (e 1 '' _) = range (fun q : aZ => e 1 (q, 0))
      rw [b0T, dm4, cQR]
      exact hKR
    · change (e 1 '' _) ∩ (e 2 '' _) = range (fun q : aZ => e 2 (q, 0))
      rw [dm4, dKJ, e58]
      exact hRQ
    · change (e 2 '' _) ∩ (e 0 '' _) = range (fun q : aZ => e 0 (q, 0))
      rw [dKJ, b0T, cAd, inter_comm]
      exact hKQ
  have aGy : (⋃ i : Fin 3, e i '' (univ ×ˢ Icc (0 : ℝ) 1)) =
      (K ∪ closure DR) ∪ closure DQ := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      fin_cases i
      · exact Or.inl (Or.inl (b0T ▸ hi))
      · exact Or.inl (Or.inr (dm4 ▸ hi))
      · exact Or.inr (dKJ ▸ hi)
    · rintro ((hx | hx) | hx)
      · exact mem_iUnion.mpr ⟨0, b0T.symm ▸ hx⟩
      · exact mem_iUnion.mpr ⟨1, dm4.symm ▸ hx⟩
      · exact mem_iUnion.mpr ⟨2, dKJ.symm ▸ hx⟩
  obtain ⟨p, cS2, nnw, i5m, abp, dZy⟩ :=
    M25.ac72 Wo biE.isClosed
      jh e hsource hsmooth fq hinter (aGy.trans aiE)
  let vP : Set (d9 g) := (C.b9 '' C.shape.active) ∪ {Rh, Q}
  have aHH (A : d9 g) (hA : A ∈ vP) : A.epsilon = H.epsilon := by
    rcases hA with ⟨i, hi, rfl⟩ | hA
    · exact C.aaX i hi
    · rcases mem_insert_iff.mp hA with rfl | hA
      · exact amY
      · obtain rfl := mem_singleton_iff.mp hA
        exact heQ
  have eFb : Rh.carrier = R.carrier := by
    rcases hRh with rfl | rfl <;> rfl
  have hUW : U ⊆ W := fun _ hx => Or.inl (Or.inl hx)
  have rPb : Rh.carrier ⊆ W := fun _ hx => Or.inl (Or.inr (eFb ▸ hx))
  have hQW : Q.carrier ⊆ W := fun _ hx => Or.inr hx
  have nnx : W = ⋃ A : {A // A ∈ vP}, A.1.carrier := by
    apply Subset.antisymm
    · intro x hxW
      rcases hxW with (hxU | hxR) | hxQ
      · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxU
        exact mem_iUnion.mpr ⟨⟨C.b9 i, Or.inl ⟨i, hi, rfl⟩⟩, hxi⟩
      · exact mem_iUnion.mpr ⟨⟨Rh, Or.inr (mem_insert _ _)⟩, eFb.symm ▸ hxR⟩
      · exact mem_iUnion.mpr ⟨⟨Q, Or.inr (mem_insert_of_mem _ (mem_singleton _))⟩, hxQ⟩
    · intro x hx
      obtain ⟨⟨A, hA⟩, hxA⟩ := mem_iUnion.mp hx
      rcases hA with ⟨i, hi, rfl⟩ | hA
      · exact hUW (mem_iUnion₂.mpr ⟨i, hi, hxA⟩)
      · rcases mem_insert_iff.mp hA with rfl | hA
        · exact rPb hxA
        · obtain rfl := mem_singleton_iff.mp hA
          exact hQW hxA
  have enlarge {V S T : Set M} (hV : V ⊆ W) (h : at2 V S T) :
      at2 W S T := by
    obtain ⟨F, hF, ht, hstart, j6⟩ := h
    exact ⟨F, hF, fun t ht' => ⟨(ht t ht').1, (ht t ht').2.trans hV⟩, hstart, j6⟩
  have nny : at2 Rh.carrier Rh.lK Sp := by
    have hzero (_q : aZ) : (0 : ℝ) ∈ Ioo (-Rh.epsilon⁻¹) Rh.epsilon⁻¹ :=
      Rh.dRj
    have nnz (q : aZ) : f q ∈ Ioo (-Rh.epsilon⁻¹) Rh.epsilon⁻¹ := by
      rw [amY]
      change f q ∈ Ioo (-L) L
      constructor <;> linarith only [hL, (bf q).1, (bf q).2]
    have h := Rh.jBI (fun _ => 0) f
      contMDiff_const hf hzero nnz
    rw [Rh.cRx, ← gSp] at h
    exact h
  have nnA : at2 Q.carrier Q.lK Sm := by
    have hzero (_q : aZ) : (0 : ℝ) ∈ Ioo (-Q.epsilon⁻¹) Q.epsilon⁻¹ :=
      Q.dRj
    have ac73 (_q : aZ) : c ∈ Ioo (-Q.epsilon⁻¹) Q.epsilon⁻¹ := by
      rw [heQ]
      change c ∈ Ioo (-L) L
      constructor <;> linarith only [hL, hshift.1, hshift.2]
    have h := Q.jBI (fun _ => 0) (fun _ => c)
      contMDiff_const contMDiff_const hzero ac73
    rw [Q.cRx, ← gSm] at h
    exact h
  have nnB : (Subtype.val : Wo → M) ''
      (p ⁻¹' {M25.abJ.b3X 3 0}) = Sm := by
    have h := (dZy 0).trans cAd
    simpa only [Fin.val_zero, Nat.cast_zero] using h
  have i5n : (Subtype.val : Wo → M) ''
      (p ⁻¹' {M25.abJ.b3X 3 1}) = Sp := by
    have h := (dZy 1).trans cQR
    simpa only [Fin.val_one, Nat.cast_one] using h
  have bvO (A : d9 g) (hA : A ∈ vP) : ∃ z : auS,
      at2 W A.lK
        ((Subtype.val : Wo → M) '' (p ⁻¹' {z})) := by
    rcases hA with ⟨i, hi, rfl⟩ | hA
    · refine ⟨M25.abJ.b3X 3 1, ?_⟩
      rw [i5n]
      exact enlarge hUW (nnr C hshape hei i hi)
    · rcases mem_insert_iff.mp hA with rfl | hA
      · refine ⟨M25.abJ.b3X 3 1, ?_⟩
        rw [i5n]
        exact enlarge rPb nny
      · obtain rfl := mem_singleton_iff.mp hA
        refine ⟨M25.abJ.b3X 3 0, ?_⟩
        rw [nnB]
        exact enlarge hQW nnA
  obtain ⟨F, moE, nnC⟩ :=
    M25.ac74 Wo iKg biE hX
      H.epsilon_pos (heg.trans kwj) p cS2 nnw i5m abp
      vP aHH nnx bvO
  exact ⟨Q, F, hQP, nnC, moE⟩
end PoincareMT
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set TopologicalSpace
open scoped Manifold ContDiff
universe u
namespace PoincareMT.aaz
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem aduY :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 200 ∧
      ∀ {M : Type u} [Qa M]
        [Qg (Qc ℝ (Fin 3)) M] [Qh (𝓡 3) ∞ M]
        [Qf M] [Qj M] [T2Space M] [T3Space M]
        {g : RiemannianMetric 3 M} {ε : ℝ} (C : aaz g ε),
        ε ≤ ε₀ → (∀ i ∈ C.shape.active, (C.b9 i).IsSeparating) →
        C.shape = .aD7 → ∀ a : ℤ,
        ∃ D : Qm CylModel (𝓡 3) e8 C.aeA ∞,
          range (fun q : aZ => (D (q, 0) : M)) =
            (C.b9 a).lK := by
  obtain ⟨ε₁, hε₁, cQ, yI⟩ := rWY.{u}
  obtain ⟨ε₂, hε₂, _, aEm⟩ := rWZ.{u}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, (min_le_left _ _).trans cQ, ?_⟩
  intro M _ _ _ _ _ _ _ g ε C hε hsep hbi a
  have aaD (i : ℤ) : i ∈ C.shape.active := by rw [hbi]; trivial
  obtain ⟨F, rF, hrF, b0K, d5r⟩ := yI (C.dVj hbi a)
    (hε.trans (min_le_left _ _)) (fun i _ => hsep i (aaD i)) a rfl
  obtain ⟨B, rB, hrB, bfK, dQA⟩ := aEm (C.dVk hbi a)
    (hε.trans (min_le_right _ _)) a rfl
  obtain ⟨D, _, asP⟩ := aOB.pWt
    (C.b9 a) (hsep a (aaD a))
    (C.dVj hbi a).aeA (C.dVk hbi a).aeA
    (C.pWu hbi a) (C.pWv hbi a)
    F B d5r dQA rF rB hrF hrB b0K bfK
  have hunion : (C.dVj hbi a).aeA ⊔ (C.dVk hbi a).aeA =
      C.aeA := by
    apply SetLike.coe_injective
    exact C.pWw hbi a
  have hout : ∃ D : Qm CylModel (𝓡 3) e8
      ↥((C.dVj hbi a).aeA ⊔ (C.dVk hbi a).aeA) ∞,
      range (fun q : aZ => (D (q, 0) : M)) = (C.b9 a).lK :=
    ⟨D, asP⟩
  exact hunion ▸ hout
end PoincareMT.aaz
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
theorem uY.abwa
    {X ι : Type*} [Qa X]
    {e : ι → Qb X V3} {R : Set X} {j : V2 → X}
    (P : uY e R j) (he : j3 e R)
    (hopen : IsOpen ((Subtype.val : R → X) ⁻¹'
      (P.map '' (Disk ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)))))
    {a b : ℝ} (hab : a < b) {F : P2 → X}
    (hF : e5 e F (I ×ˢ Icc a b)) (hFi : InjOn F (I ×ˢ Icc a b))
    (cW : MapsTo F (I ×ˢ Icc a b) (frontier R))
    (c : ℝ → V2) (hc : MapsTo c (Icc a b) Rim)
    (hcenter : ∀ s ∈ Icc a b, F (0, s) = j (c s))
    (hzero : ∀ p ∈ I ×ˢ Icc a b, F p ∈ j '' Disk ↔ p.1 = 0) :
    ∃ (w : ℝ) (q : P2 → E), 0 < w ∧ w ≤ 1 / 2 ∧
      fF q (Icc (-w) w ×ˢ Icc a b) ∧
      InjOn q (Icc (-w) w ×ˢ Icc a b) ∧
      MapsTo q (Icc (-w) w ×ˢ Icc a b) (Rim ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)) ∧
      (∀ s ∈ Icc a b, q (0, s) = (c s, 0)) ∧
      (∀ p ∈ Icc (-w) w ×ˢ Icc a b, P.map (q p) = F p) ∧
      ∀ p ∈ Icc (-w) w ×ˢ Icc a b, (q p).2 = 0 ↔ p.1 = 0 := by
  let f : Icc a b × I → R := fun z =>
    ⟨F ((z.2 : ℝ), (z.1 : ℝ)), he.closed.frontier_subset (cW ⟨z.2.property, z.1.property⟩)⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    exact hF.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst)) (fun z => ⟨z.2.property, z.1.property⟩)
  have hbase (s : Icc a b) : f (s, ⟨0, by norm_num⟩) ∈
      (Subtype.val : R → X) ⁻¹' (P.map '' (Disk ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2))) := by
    refine ⟨(c s, 0), ⟨sphere_subset_closedBall (hc s.property), by norm_num⟩, ?_⟩
    exact (P.central _ (sphere_subset_closedBall (hc s.property))).trans (hcenter s s.property).symm
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨w, hw, biW, aG1⟩ := hf.ciJ hopen hbase
  have kL : Icc (-w) w ×ˢ Icc a b ⊆ I ×ˢ Icc a b := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  have sW : MapsTo F (Icc (-w) w ×ˢ Icc a b)
      (P.map '' (Disk ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2))) := by
    intro p hp
    exact aG1 ⟨p.2, hp.2⟩ ⟨p.1, (kL hp).1⟩ (abs_le.mpr hp.1)
  have kF : Disk ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2) ⊆ Disk ×ˢ I := fun p hp =>
    ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hFP : MapsTo F (Icc (-w) w ×ˢ Icc a b) (P.map '' (Disk ×ˢ I)) :=
    fun _ hp => image_mono kF (sW hp)
  obtain ⟨k, hkc, hleft, wL, a29⟩ := P.embedding.isEmbedding.dth
  have hq : ContinuousOn (k ∘ F) (Icc (-w) w ×ˢ Icc a b) :=
    hkc.comp (hF.continuousOn.mono kL) hFP
  obtain ⟨_, _, _, _, _, _, ⟨_, ⟨K, hK, hKs, _⟩, _⟩, _⟩ :=
    (aa2 (by linarith : -w < w)).prod (aa2 hab)
  have hPq : e5 e (P.map ∘ (k ∘ F)) K.space :=
    (hF.restrict_finite K hK (hKs.subset.trans kL)).congr
      (fun p hp => (wL _ (hFP (hKs.subset hp))).symm)
  have akv := P.polyhedral.a4T he.compatible P.injective
    K hK (hKs.symm ▸ hq) (fun p hp => a29 (hFP (hKs.subset hp))) hPq
  have jU : MapsTo (k ∘ F) (Icc (-w) w ×ˢ Icc a b)
      (Rim ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2)) := by
    intro p hp
    obtain ⟨z, hz, hzF⟩ := sW hp
    change k (F p) ∈ _
    rw [← hzF, hleft z (kF hz)]
    exact ⟨(P.proper z (kF hz)).mp (hzF.symm ▸ cW (kL hp)), hz.2⟩
  have agO (s : ℝ) (hs : s ∈ Icc a b) : k (F (0, s)) = (c s, 0) := by
    rw [hcenter s hs, ← P.central _ (sphere_subset_closedBall (hc hs))]
    exact hleft _ ⟨sphere_subset_closedBall (hc hs), by norm_num⟩
  refine ⟨w, k ∘ F, hw, biW, hKs ▸ akv, ?_, jU, agO,
    fun p hp => wL _ (hFP hp), ?_⟩
  · intro p hp z hz heq
    exact hFi (kL hp) (kL hz) ((wL _ (hFP hp)).symm.trans
      ((congrArg P.map heq).trans (wL _ (hFP hz))))
  · intro p hp
    constructor
    · intro ht
      apply (hzero p (kL hp)).mp
      have hqc := jU hp
      refine ⟨(k (F p)).1, sphere_subset_closedBall hqc.1, ?_⟩
      have heq : ((k (F p)).1, (0 : ℝ)) = k (F p) := Prod.ext rfl ht.symm
      exact (P.central _ (sphere_subset_closedBall hqc.1)).symm.trans
        ((congrArg P.map heq).trans (wL _ (hFP hp)))
    · intro hp0
      have heq : p = (0, p.2) := Prod.ext hp0 rfl
      rw [heq]
      exact congrArg Prod.snd (agO p.2 hp.2)
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
noncomputable section
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
theorem qYn {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (x : B) (t : I) :
    cc4 H (aU0 H x t) = cc4 H x := by
  simp only [cc4,aU0,c41,H.symm_apply_apply]
theorem aaWN {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (a : A) (b : Bool) (t : I) :
    aU0 H (aEG H a b) t =
      H ⟨(a,afQ b t),a.property,(afQ b t).property⟩ := by
  apply H.symm.injective
  simp only [aU0,c41,aEG,H.symm_apply_apply]
  apply Subtype.ext
  cases b <;> simp [cwL,afQ,unitInterval.symm]
def bQW {E ι : Type*} [Qa E]
    {A B : ι → Set E} (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (L : C((⋃ i, B i) × I, (⋃ i, B i))) :
    C((⋃ i, as0 (H i)) × I, (⋃ i, B i)) :=
  ⟨fun z => L (ciS H z.1,z.2),
    L.continuous.comp (((aaWO H).comp continuous_fst).prodMk continuous_snd)⟩
theorem fuv
    {E ι : Type*} [Qa E]
    {A B : ι → Set E} (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (L : C((⋃ i, B i) × I, (⋃ i, B i)))
    (hL : ∀ i (x : B i) (t : I), (L (⟨x,mem_iUnion.mpr ⟨i,x.property⟩⟩,t) : E) =
      aU0 (H i) x t)
    (i : ι) (a : A i) (b : Bool) (t : I) :
    (bQW H L (a8m H i a b,t) : E) =
      H i ⟨(a,afQ b t),a.property,(afQ b t).property⟩ :=
  (hL i (aEG (H i) a b) t).trans
    (congrArg Subtype.val (aaWN (H i) a b t))
theorem qYp
    {E ι : Type*} [Qa E]
    {A B : ι → Set E} (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (L : C((⋃ i, B i) × I, (⋃ i, B i)))
    (hL : ∀ i (x : B i) (t : I), (L (⟨x,mem_iUnion.mpr ⟨i,x.property⟩⟩,t) : E) =
      aU0 (H i) x t)
    (p : (⋃ i, as0 (H i) : Set E)) :
    Function.Injective (fun t => bQW H L (p,t)) := by
  obtain ⟨i,⟨⟨a,b⟩,hp⟩⟩ := mem_iUnion.mp p.property
  have hp' : p = a8m H i a b := Subtype.ext hp.symm
  rw [hp']
  intro t s hts
  have he := congrArg (fun z : (⋃ i, B i : Set E) => (z : E)) hts
  rw [fuv H L hL,fuv H L hL] at he
  have hi := (H i).injective (Subtype.ext he)
  exact (afQ b).injective (Subtype.ext (congrArg (fun z : (A i ×ˢ I : Set (E × ℝ)) =>
    (z : E × ℝ).2) hi))
theorem aaU0
    {E ι : Type*} [Qa E]
    {A B : ι → Set E} (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (L : C((⋃ i, B i) × I, (⋃ i, B i)))
    (hL : ∀ i (x : B i) (t : I), (L (⟨x,mem_iUnion.mpr ⟨i,x.property⟩⟩,t) : E) =
      aU0 (H i) x t) : Function.Surjective (bQW H L) := by
  intro x
  obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
  let y := (H i).symm ⟨x,hi⟩
  let a : A i := ⟨(y : E × ℝ).1,y.property.1⟩
  let t : I := ⟨(y : E × ℝ).2,y.property.2⟩
  refine ⟨(a8m H i a false,t),?_⟩
  apply Subtype.ext
  exact (fuv H L hL i a false t).trans
    (congrArg Subtype.val ((H i).apply_symm_apply ⟨x,hi⟩))
theorem qYq
    {E ι : Type*} [Qa E]
    {A B : ι → Set E} (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (L : C((⋃ i, B i) × I, (⋃ i, B i)))
    (hL : ∀ i (x : B i) (t : I), (L (⟨x,mem_iUnion.mpr ⟨i,x.property⟩⟩,t) : E) =
      aU0 (H i) x t)
    (τ : (⋃ i, as0 (H i)) ≃ₜ (⋃ i, as0 (H i)))
    (bzf : ∀ i (x : A i) (b : Bool),
      (τ (a8m H i x b) : E) = aEG (H i) x (!b))
    (p : (⋃ i, as0 (H i) : Set E)) (t : I) :
    bQW H L (τ p,t) = bQW H L (p,unitInterval.symm t) := by
  obtain ⟨i,⟨⟨a,b⟩,hp⟩⟩ := mem_iUnion.mp p.property
  have hp' : p = a8m H i a b := Subtype.ext hp.symm
  have hτp : τ (a8m H i a b) = a8m H i a (!b) := Subtype.ext (bzf i a b)
  rw [hp',hτp]
  apply Subtype.ext
  rw [fuv H L hL,fuv H L hL]
  have hb : afQ (!b) t = afQ b (unitInterval.symm t) := by
    cases b <;> simp
  rw [hb]
end PoincareMT.aY.aeQ
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem aaVz
    {E X : Type*} [Qd E] [Qi ℝ E]
    [FiniteDimensional ℝ E] [Qn E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space) {S : Set X}
    (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (t : Bool → Finset E) (ht : ∀ i, t i ∈ K.faces) (ht4 : ∀ i, (t i).card = 4)
    (hne : t false ≠ t true) (A B : Bool → Set E) (hB : ∀ i, IsClosed (B i))
    (hsub : ∀ i, B i ⊆ convexHull ℝ (t i : Set E))
    (hcomp : ∀ i x, x ∈ B i \ g ⁻¹' S →
      connectedComponentIn (convexHull ℝ (t i : Set E) \ g ⁻¹' S) x = B i \ g ⁻¹' S)
    (l7 : ∀ i (f : ax2 K (t i))
      (x : (convexHull ℝ (f.1.1 : Set E) \ ⋃ j, (D f.1).arc j : Set E)),
      (x : E) ∈ B i → ConnectedComponents.mk x ∉ (D f.1).exceptional)
    (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (flip : ∀ i, avy (fun f : ax2 K (t i) => D f.1) (B i) → Bool)
    (oA : ∀ i (z : avy (fun f : ax2 K (t i) => D f.1) (B i))
      (u t : I),
      ((H i).symm ⟨G z.1.1.1 z.1.2
        ⟨(u,afQ (flip i z) t),u.property,(afQ (flip i z) t).property⟩,
        z.2 (G _ _ _).property⟩ : E × ℝ) =
        ((G z.1.1.1 z.1.2
          ⟨(u,afQ (flip i z) 0),u.property,(afQ (flip i z) 0).property⟩ : E),(t : ℝ)))
    {x : E} (hx : x ∈ B false ∩ B true) (hxS : g x ∉ S) (r : I) :
    (aU0 (H false) ⟨x,hx.1⟩ r : E) =
      aU0 (H true) ⟨x,hx.2⟩ r := by
  obtain ⟨z,w,hz,hw,_⟩ := gTd
    K g hgi D t ht ht4 hne B hB hsub hcomp l7 hx hxS
  let zw : ∀ i, avy (fun f : ax2 K (t i) => D f.1) (B i) :=
    fun i => Bool.rec z w i
  have hmem (i : Bool) : x ∈ (D (zw i).1.1.1).carrier (zw i).1.2 := by
    cases i
    · exact hz
    · exact hw
  exact aaWo K g hgi D G hW hZ hL axC
    (fun i => ⟨(zw i).1.1.1,(zw i).1.2⟩) A B H (fun i => (zw i).2)
    (fun i => flip i (zw i)) (fun i => oA i (zw i)) hmem hxS r
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "V3" => (Fin 3 → ℝ)
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
set_option maxHeartbeats 4000000 in
theorem aaWw
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (hK : K.faces.Finite) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hG : ∀ s k, (G s k).f8)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (ι κ : K.acf 4 → Type*) [∀ t, Finite (ι t)] [∀ t, Finite (κ t)]
    (cut rim : ∀ t, ι t → Set E)
    (j8 : ∀ t i, c8 (ℝ × ℝ) (cut t i) (rim t i))
    (hsub : ∀ t i, cut t i ⊆ convexHull ℝ (t.1 : Set E))
    (lW : ∀ t i, cut t i ∩ intrinsicFrontier ℝ (convexHull ℝ (t.1 : Set E)) = rim t i)
    (hdis : ∀ t, Pairwise fun i j => Disjoint (cut t i) (cut t j))
    (aar : ∀ t, g '' (⋃ i, cut t i) = S ∩ (g '' convexHull ℝ (t.1 : Set E)))
    (B R : ∀ t, κ t → Set E)
    (hB : ∀ t k, c8 V3 (B t k) (R t k))
    (hR : ∀ t k, R t k = B t k ∩ (intrinsicFrontier ℝ (convexHull ℝ (t.1 : Set E)) ∪ ⋃ i, cut t i))
    (hcover : ∀ t, (⋃ k, B t k) = convexHull ℝ (t.1 : Set E))
    (hinter : ∀ t, Pairwise (fun k l => B t k ∩ B t l ⊆ ⋃ i, cut t i))
    (oL : ∀ t k i, (B t k ∩ cut t i).Nonempty → cut t i ⊆ R t k)
    (hcomp : ∀ t k x, x ∈ B t k \ ⋃ i, cut t i →
      connectedComponentIn (convexHull ℝ (t.1 : Set E) \ ⋃ i, cut t i) x = B t k \ ⋃ i, cut t i) :
    let Cell := auL K g S D κ B
    ∃ (i₀ i₁ : ∀ j : Cell, ι j.1.1),
      (∀ j, i₀ j ≠ i₁ j) ∧
      (∀ j, cut j.1.1 (i₀ j) ⊆ R j.1.1 j.1.2 ∧ cut j.1.1 (i₁ j) ⊆ R j.1.1 j.1.2) ∧
    ∃ flip : ∀ j : Cell,
      avy (fun f : ax2 K j.1.1.1 => D f.1) (B j.1.1 j.1.2) → Bool,
    ∃ H : ∀ j : Cell, (cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ B j.1.1 j.1.2,
      (∀ j, (H j).f8) ∧
      (∀ j x, (H j x : E) ∈ cut j.1.1 (i₀ j) ↔ (x : E × ℝ).2 = 0) ∧
      (∀ j x, (H j x : E) ∈ cut j.1.1 (i₁ j) ↔ (x : E × ℝ).2 = 1) ∧
      (∀ j (z : avy (fun f : ax2 K j.1.1.1 => D f.1)
        (B j.1.1 j.1.2)) (u t : I),
        ((H j).symm ⟨G z.1.1.1 z.1.2
          ⟨(u,afQ (flip j z) t),u.property,(afQ (flip j z) t).property⟩,
          z.2 (G _ _ _).property⟩ : E × ℝ) =
          ((G z.1.1.1 z.1.2
            ⟨(u,afQ (flip j z) 0),u.property,(afQ (flip j z) 0).property⟩ : E),(t : ℝ))) ∧
    ∃ C : ∀ j : Cell, (cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ akL (H j),
      (∀ j, (C j).f8) ∧
      (∀ j x, (C j x : E) = H j (a56 (cut j.1.1 (i₀ j)) x)) ∧
      Disjoint (⋃ j, akL (H j)) (g ⁻¹' S) ∧
    ∃ (J : (⋃ j, akL (H j)) ≃ₜ (⋃ j, akL (H j))),
      J.f8 ∧ Function.Involutive J ∧
      (∀ j (x : akL (H j)),
        (J ⟨x,mem_iUnion.mpr ⟨j,x.property⟩⟩ : E) = beA (C j) x) ∧
    ∃ (τ : (⋃ j, as0 (C j)) ≃ₜ (⋃ j, as0 (C j)))
      (hτ : Function.Involutive τ),
      (∀ x, τ x ≠ x) ∧
      (∀ x, (τ x : E) = J ⟨x,by
        obtain ⟨j,hj⟩ := mem_iUnion.mp x.property
        exact mem_iUnion.mpr ⟨j,eCw (C j) hj⟩⟩) ∧
      (∀ j (x : cut j.1.1 (i₀ j)) (b : Bool),
        (τ (a8m C j x b) : E) = aEG (C j) x (!b)) ∧
      IsCoveringMap (bGY.projection τ hτ) ∧
      (∀ x, bGY.projection τ hτ ⁻¹'
        {bGY.projection τ hτ x} = {x,τ x}) ∧
      let q := bGY.projection τ hτ
      let m := fun j (x : cut j.1.1 (i₀ j)) => q (a8m C j x false)
      (∀ j, ∃ fcT : cut j.1.1 (i₀ j) ≃ₜ range (m j),
        ∀ x, (fcT x : bGY.Model τ hτ) = m j x) ∧
      (∀ j x, q (a8m C j x true) = m j x) ∧
      (⋃ j, range (m j)) = univ := by
  classical
  dsimp only
  obtain ⟨i₀,i₁,hne,rP,flip,H,hH,hH0,hH1,oA,C,hC,hCv,kO,J,hJ,cU0,hvalue,_⟩ :=
    aaWx K hK g hgi D G hG hW hZ hL axC
      ι κ cut rim j8 hsub lW hdis aar B R hB hR hcover hinter oL hcomp
  refine ⟨i₀,i₁,hne,rP,flip,H,hH,hH0,hH1,oA,C,hC,hCv,kO,J,hJ,cU0,hvalue,?_⟩
  obtain ⟨τ,hτ,hfree,kgD,bzf,aaWU,aiS⟩ :=
    aaWV (E := E)
      (ι := auL K g S D κ B) (fun j => cut j.1.1 (i₀ j))
      (fun j => akL (H j)) C J cU0 hvalue
  refine ⟨τ,hτ,hfree,kgD,bzf,aaWU,aiS,?_⟩
  exact aaWK
    (A := fun j => cut j.1.1 (i₀ j)) (B := fun j => akL (H j)) C
    (fun j => (j8 j.1.1 (i₀ j)).isCompact) τ hτ bzf
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
theorem qYk
    {E X : Type*} [Qd E] [Qi ℝ E]
    [FiniteDimensional ℝ E] [Qn E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space) {S : Set X}
    (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (z : Bool → Σ s : K.acf 3, (D s).aP7) (A B : Bool → Set E)
    (H : ∀ i, (A i ×ˢ I : Set (E × ℝ)) ≃ₜ B i)
    (hMB : ∀ i, (D (z i).1).carrier (z i).2 ⊆ B i) (flip : Bool → Bool)
    (oA : ∀ i (u t : I),
      ((H i).symm ⟨G (z i).1 (z i).2
        ⟨(u,afQ (flip i) t),u.property,(afQ (flip i) t).property⟩,
        hMB i (G _ _ _).property⟩ : E × ℝ) =
        ((G (z i).1 (z i).2
          ⟨(u,afQ (flip i) 0),u.property,(afQ (flip i) 0).property⟩ : E),(t : ℝ)))
    {x : E} (hx : ∀ i, x ∈ (D (z i).1).carrier (z i).2) (hxS : g x ∉ S) (r : ℝ)
    (hr : ∀ i, bD6 r ((H i).symm ⟨x,hMB i (hx i)⟩ : E × ℝ).2 ∈ I) :
    (dYw (H false) ⟨x,hMB false (hx false)⟩ r (hr false) : E) =
      dYw (H true) ⟨x,hMB true (hx true)⟩ r (hr true) := by
  have href := (kgz K g hgi D G hW hZ hL axC
    z A B H hMB flip oA hx hxS).1
  rcases gTf K g hgi D (z false) (z true)
    (hx false) (hx true) hxS with heq | ⟨b,c,hb,hc,_⟩
  · have cps : (D (z false).1).carrier (z false).2 ⊆ B true :=
      (congrArg (fun w : Σ s : K.acf 3, (D s).aP7 =>
        (D w.1).carrier w.2) heq).subset.trans (hMB true)
    have aQ4 (y : Square) : (G (z false).1 (z false).2 y : E) = G (z true).1 (z true).2 y :=
      congrArg (fun w : Σ s : K.acf 3, (D s).aP7 => (G w.1 w.2 y : E)) heq
    have dYy (u t : I) :
        ((H true).symm ⟨G (z false).1 (z false).2
          ⟨(u,afQ (flip true) t),u.property,(afQ (flip true) t).property⟩,
          cps (G _ _ _).property⟩ : E × ℝ) =
          ((G (z false).1 (z false).2
            ⟨(u,afQ (flip true) 0),u.property,(afQ (flip true) 0).property⟩ : E),(t : ℝ)) := by
      have hpoint : (⟨G (z false).1 (z false).2
          ⟨(u,afQ (flip true) t),u.property,(afQ (flip true) t).property⟩,
          cps (G _ _ _).property⟩ : B true) =
        ⟨G (z true).1 (z true).2
          ⟨(u,afQ (flip true) t),u.property,(afQ (flip true) t).property⟩,
          hMB true (G _ _ _).property⟩ := Subtype.ext (aQ4 _)
      rw [hpoint,oA true,aQ4]
    let y := (G (z false).1 (z false).2).symm ⟨x,hx false⟩
    let u : I := ⟨(y : ℝ × ℝ).1,y.property.1⟩
    let t : I := ⟨(y : ℝ × ℝ).2,y.property.2⟩
    have hy : (G (z false).1 (z false).2 ⟨(u,t),u.property,t.property⟩ : E) = x :=
      congrArg Subtype.val ((G _ _).apply_symm_apply ⟨x,hx false⟩)
    have hr₀ : bD6 r ((H false).symm
        ⟨G (z false).1 (z false).2 ⟨(u,t),u.property,t.property⟩,hMB false (G _ _ _).property⟩ : E × ℝ).2 ∈ I := by
      simpa only [hy] using hr false
    have hr₁ : bD6 r ((H true).symm
        ⟨G (z false).1 (z false).2 ⟨(u,t),u.property,t.property⟩,cps (G _ _ _).property⟩ : E × ℝ).2 ∈ I := by
      simpa only [hy] using hr true
    have ht := mNi (H false) (G (z false).1 (z false).2)
      (hMB false) (flip false) (oA false) u t r hr₀
    have h₀ := kgx (H false) (G (z false).1 (z false).2)
      (hMB false) (flip false) (oA false) u t r hr₀ ht
    have h₁ := kgx (H true) (G (z false).1 (z false).2)
      cps (flip true) dYy u t r hr₁ ht
    simpa only [hy] using h₀.trans h₁.symm
  · let side : Bool → Bool := Bool.rec b c
    have ao6 (i : Bool) : x ∈ (D (z i).1).side (z i).2 (side i) := by
      cases i
      · exact (D (z false).1).cMb _ _ hb
      · exact (D (z true).1).cMb _ _ hc
    choose t ht using fun i => iQf (G (z i).1 (z i).2)
      (side i) (hL _ _ _) (hx i) (ao6 i)
    have he (i : Bool) :
        (dYw (H i) ⟨x,hMB i (hx i)⟩ r (hr i) : E) =
          AffineMap.lineMap x (beA (H i) ⟨x,hMB i (hx i)⟩ : E) r := by
      have hri : bD6 r ((H i).symm
          ⟨G (z i).1 (z i).2 (ag3 (side i) (t i)),hMB i (G _ _ _).property⟩ : E × ℝ).2 ∈ I := by
        simpa only [ht] using hr i
      simpa only [ht] using aaVU (H i)
        (G (z i).1 (z i).2) (hMB i) (flip i) (side i) (oA i) (axC _ _ _) (t i) r hri
    rw [he false,he true,href]
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "V3" => (Fin 3 → ℝ)
theorem bgl.b3h
    {E X : Type*} [Qd E] [Qi ℝ E] [Qn E]
    {K : SimplicialComplex ℝ E} {g : E → X} {S : Set X}
    (F : bgl K g S) (t : K.acf 4) (k : F.asI t) :
    F.ball t k ⊆ convexHull ℝ (t.1 : Set E) :=
  fun _ hx => (F.cover t).subset (mem_iUnion.mpr ⟨k,hx⟩)
theorem bgl.e1Y
    {E X : Type*} [Qd E] [Qi ℝ E] [Qn E]
    {K : SimplicialComplex ℝ E} {g : E → X} {S : Set X}
    (F : bgl K g S) (hgi : InjOn g K.space)
    (t : K.acf 4) {x : E} (hx : x ∈ convexHull ℝ (t.1 : Set E)) :
    x ∈ (⋃ i, F.cut t i) ↔ g x ∈ S :=
  c40 K g hgi t.2.1 (iUnion_subset (F.dIv t)) (F.physical t) hx
theorem bgl.gTe
    {E X : Type*} [Qd E] [Qi ℝ E] [Qn E]
    {K : SimplicialComplex ℝ E} {g : E → X} {S : Set X}
    (F : bgl K g S) (hgi : InjOn g K.space)
    (t : K.acf 4) (k : F.asI t) {x : E} (hx : x ∈ F.ball t k \ g ⁻¹' S) :
    connectedComponentIn (convexHull ℝ (t.1 : Set E) \ g ⁻¹' S) x = F.ball t k \ g ⁻¹' S := by
  have ahv : (convexHull ℝ (t.1 : Set E) \ g ⁻¹' S : Set E) =
      convexHull ℝ (t.1 : Set E) \ ⋃ i, F.cut t i := by
    ext y
    exact and_congr_right (fun hy => not_congr (F.e1Y hgi t hy).symm)
  have hlocal : (F.ball t k \ g ⁻¹' S : Set E) = F.ball t k \ ⋃ i, F.cut t i := by
    ext y
    exact and_congr_right (fun hy => not_congr
      (F.e1Y hgi t (F.b3h t k hy)).symm)
  rw [ahv,hlocal]
  exact F.component t k x (hlocal.subset hx)
theorem bgl.kdY
    {E X : Type*} [Qd E] [Qi ℝ E] [Qn E]
    {K : SimplicialComplex ℝ E} {g : E → X} {S : Set X}
    (F : bgl K g S) (hgi : InjOn g K.space)
    (t : K.acf 4) (k : F.asI t)
    (x y : (K.space \ g ⁻¹' S : Set E)) (hx : (x : E) ∈ F.ball t k)
    (hy : (y : E) ∈ F.ball t k) : ConnectedComponents.mk y = ConnectedComponents.mk x :=
  aazG K g t.2.1 (F.b3h t k)
    (fun _ hz => F.gTe hgi t k hz)
    (show (x : E) ∈ F.ball t k \ g ⁻¹' S from ⟨hx,x.property.2⟩)
    (show (y : E) ∈ F.ball t k \ g ⁻¹' S from ⟨hy,y.property.2⟩)
theorem kdX
    {E X : Type*} [Qd E] [Qi ℝ E] [Qn E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space) {S : Set X}
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (D : ∀ s : K.acf 3, axw K g S s.1)
    (F : bgl K g S)
    (bad : Set (ConnectedComponents (K.space \ g ⁻¹' S : Set E)))
    (hbad : ∀ (s : K.acf 3)
      (y : (convexHull ℝ (s.1 : Set E) \ ⋃ i, (D s).arc i : Set E)),
      ConnectedComponents.mk y ∈ (D s).exceptional →
      ConnectedComponents.mk
        (⟨y,(D s).egx s.2.1 hgi y.property⟩ :
          (K.space \ g ⁻¹' S : Set E)) ∈ bad)
    (x : (K.space \ g ⁻¹' S : Set E)) (hx : ConnectedComponents.mk x ∉ bad) :
    ∃ j : auL K g S D F.asI F.ball, (x : E) ∈ F.ball j.1.1 j.1.2 := by
  obtain ⟨s,hs,hxs⟩ := SimplicialComplex.mem_space_iff.mp x.property.1
  obtain ⟨t,ht,hst,ht4⟩ := hpure s hs
  let T : K.acf 4 := ⟨t,ht,ht4⟩
  have hxT : (x : E) ∈ convexHull ℝ (T.1 : Set E) :=
    convexHull_mono (Finset.coe_subset.mpr hst) hxs
  obtain ⟨k,hxk⟩ := mem_iUnion.mp ((F.cover T).symm.subset hxT)
  have l7 : ∀ (f : ax2 K T.1)
      (y : (convexHull ℝ (f.1.1 : Set E) \ ⋃ i, (D f.1).arc i : Set E)),
      (y : E) ∈ F.ball T k → ConnectedComponents.mk y ∉ (D f.1).exceptional := by
    intro f y hy aaV5
    let y' : (K.space \ g ⁻¹' S : Set E) :=
      ⟨y,(D f.1).egx f.1.2.1 hgi y.property⟩
    have alR := F.kdY hgi T k x y' hxk hy
    exact hx (alR ▸ hbad f.1 y aaV5)
  exact ⟨⟨⟨T,k⟩,l7⟩,hxk⟩
theorem qYH
    {E X : Type*} [Qd E] [Qi ℝ E] [Qn E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space) {S : Set X}
    (hpure : ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 4)
    (D : ∀ s : K.acf 3, axw K g S s.1)
    (F : bgl K g S)
    (bad : Set (ConnectedComponents (K.space \ g ⁻¹' S : Set E)))
    (hbad : ∀ (s : K.acf 3)
      (y : (convexHull ℝ (s.1 : Set E) \ ⋃ i, (D s).arc i : Set E)),
      ConnectedComponents.mk y ∈ (D s).exceptional →
      ConnectedComponents.mk
        (⟨y,(D s).egx s.2.1 hgi y.property⟩ :
          (K.space \ g ⁻¹' S : Set E)) ∈ bad)
    (x : (K.space \ g ⁻¹' S : Set E)) (hx : ConnectedComponents.mk x ∉ bad) :
    connectedComponentIn (K.space \ g ⁻¹' S) (x : E) =
      ⋃ j : {j : auL K g S D F.asI F.ball //
        ((F.ball j.1.1 j.1.2 \ g ⁻¹' S) ∩
          connectedComponentIn (K.space \ g ⁻¹' S) (x : E)).Nonempty},
        F.ball j.1.1.1 j.1.1.2 \ g ⁻¹' S := by
  ext y
  constructor
  · intro hy
    have hyP := connectedComponentIn_subset (K.space \ g ⁻¹' S) (x : E) hy
    have alR := (Topology.cU7 x.property hyP).mp hy
    obtain ⟨j,hyj⟩ := kdX K g hgi hpure D F bad hbad
      ⟨y,hyP⟩ (alR.symm ▸ hx)
    exact mem_iUnion.mpr ⟨⟨j,⟨y,⟨hyj,hyP.2⟩,hy⟩⟩,⟨hyj,hyP.2⟩⟩
  · intro hy
    obtain ⟨j,hyj⟩ := mem_iUnion.mp hy
    obtain ⟨z,hzj,hzx⟩ := j.2
    have hzP := connectedComponentIn_subset (K.space \ g ⁻¹' S) (x : E) hzx
    have hyP : y ∈ K.space \ g ⁻¹' S :=
      ⟨K.convexHull_subset_space j.1.1.1.2.1
        (F.b3h j.1.1.1 j.1.1.2 hyj.1),hyj.2⟩
    have alR := F.kdY hgi j.1.1.1 j.1.1.2 ⟨z,hzP⟩ ⟨y,hyP⟩ hzj.1 hyj.1
    apply (Topology.cU7 x.property hyP).mpr
    exact alR.trans ((Topology.cU7 x.property hzP).mp hzx)
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
local notation "Square" => (I ×ˢ I : Set (ℝ × ℝ))
set_option maxHeartbeats 600000 in
theorem qYs
    {E X : Type*} [Qd E] [Qi ℝ E]
    [FiniteDimensional ℝ E] [Qn E]
    (K : SimplicialComplex ℝ E) (g : E → X) (hgi : InjOn g K.space)
    {S : Set X} (D : ∀ s : K.acf 3, axw K g S s.1)
    (G : ∀ s k, Square ≃ₜ (D s).carrier k)
    (hW : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k false) ↔ (y : ℝ × ℝ).2 = 0)
    (hZ : ∀ s k y, (G s k y : E) ∈ (D s).arc ((D s).cap k true) ↔ (y : ℝ × ℝ).2 = 1)
    (hL : ∀ s k b y, (G s k y : E) ∈ (D s).side k b ↔ (y : ℝ × ℝ).1 = if b then 1 else 0)
    (axC : ∀ s k b t, (G s k (ag3 b t) : E) =
      AffineMap.lineMap (G s k (ag3 b 0) : E) (G s k (ag3 b 1) : E) (t : ℝ))
    (F : bgl K g S)
    (i₀ : ∀ j : auL K g S D F.asI F.ball, F.bG4 j.1.1)
    (H : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ F.ball j.1.1 j.1.2)
    (flip : ∀ j : auL K g S D F.asI F.ball,
      avy (fun f : ax2 K j.1.1.1 => D f.1) (F.ball j.1.1 j.1.2) → Bool)
    (oA : ∀ j (z : avy (fun f : ax2 K j.1.1.1 => D f.1)
      (F.ball j.1.1 j.1.2)) (u t : I),
      ((H j).symm ⟨G z.1.1.1 z.1.2
        ⟨(u,afQ (flip j z) t),u.property,(afQ (flip j z) t).property⟩,
        z.2 (G _ _ _).property⟩ : E × ℝ) =
        ((G z.1.1.1 z.1.2
          ⟨(u,afQ (flip j z) 0),u.property,(afQ (flip j z) 0).property⟩ : E),(t : ℝ)))
    (C : ∀ j : auL K g S D F.asI F.ball,
      (F.cut j.1.1 (i₀ j) ×ˢ I : Set (E × ℝ)) ≃ₜ akL (H j))
    (hCv : ∀ j x, (C j x : E) = H j (a56 (F.cut j.1.1 (i₀ j)) x))
    (kO : Disjoint (⋃ j, akL (H j)) (g ⁻¹' S)) :
    ∀ j l (x : E) (hj : x ∈ akL (H j)) (hl : x ∈ akL (H l)),
      cc4 (C j) ⟨x,hj⟩ = cc4 (C l) ⟨x,hl⟩ := by
  classical
  let Cell := auL K g S D F.asI F.ball
  have hBsub (t : K.acf 4) (k : F.asI t) :
      F.ball t k ⊆ convexHull ℝ (t.1 : Set E) :=
    fun _ hx => (F.cover t).subset (mem_iUnion.mpr ⟨k,hx⟩)
  have aar (t : K.acf 4) (x : E) (hx : x ∈ convexHull ℝ (t.1 : Set E)) :
      x ∈ (⋃ i, F.cut t i) ↔ g x ∈ S :=
    c40 K g hgi t.2.1 (iUnion_subset (F.dIv t)) (F.physical t) hx
  have ahv (t : K.acf 4) : (convexHull ℝ (t.1 : Set E) \ g ⁻¹' S : Set E) =
      convexHull ℝ (t.1 : Set E) \ ⋃ i, F.cut t i := by
    ext x
    exact and_congr_right (fun hx => not_congr (aar t x hx).symm)
  have hlocal (t : K.acf 4) (k : F.asI t) :
      (F.ball t k \ g ⁻¹' S : Set E) = F.ball t k \ ⋃ i, F.cut t i := by
    ext x
    exact and_congr_right (fun hx => not_congr (aar t x (hBsub t k hx)).symm)
  have hcomp (t : K.acf 4) (k : F.asI t) (x : E)
      (hx : x ∈ F.ball t k \ g ⁻¹' S) :
      connectedComponentIn (convexHull ℝ (t.1 : Set E) \ g ⁻¹' S) x = F.ball t k \ g ⁻¹' S := by
    rw [ahv,hlocal]
    exact F.component t k x ((hlocal t k).subset hx)
  intro j l x hj hl
  by_cases aap : j = l
  · subst l
    rfl
  have hxj := bul (H j) hj
  have hxl := bul (H l) hl
  have hxS : g x ∉ S := fun hx => disjoint_left.mp kO (mem_iUnion.mpr ⟨j,hj⟩) hx
  by_cases ht : j.1.1 = l.1.1
  · exfalso
    rcases j with ⟨⟨t,k⟩,f7S⟩
    rcases l with ⟨⟨u,n⟩,gTc⟩
    dsimp only at ht
    subst u
    have hkn : k ≠ n := fun h => aap (Subtype.ext (by subst n; rfl))
    exact hxS ((aar t x (hBsub t k hxj)).mp ((F.intersection t hkn) ⟨hxj,hxl⟩))
  · let p : Bool → Cell := Bool.rec j l
    have cVG : (p false).1.1.1 ≠ (p true).1.1.1 := fun h => ht (Subtype.ext h)
    have aqI := aaWm K g hgi D G hW hZ hL axC
      (fun b => (p b).1.1.1) (fun b => (p b).1.1.2.1) (fun b => (p b).1.1.2.2) cVG
      (fun b => F.cut (p b).1.1 (i₀ (p b))) (fun b => F.ball (p b).1.1 (p b).1.2)
      (fun b => (F.eCv (p b).1.1 (p b).1.2).isCompact.isClosed)
      (fun b => hBsub (p b).1.1 (p b).1.2) (fun b => hcomp (p b).1.1 (p b).1.2)
      (fun b => (p b).2) (fun b => H (p b)) (fun b => flip (p b))
      (fun b => oA (p b)) ⟨hxj,hxl⟩ hxS
    exact (qY3 (H j) (C j) (hCv j) ⟨x,hj⟩).trans
      (aqI.trans (qY3 (H l) (C l) (hCv l) ⟨x,hl⟩).symm)
end PoincareMT.aY.aeQ
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 PoincareMT.aY.aeQ.axw.qXC Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 PoincareMT.aY.aeQ.axw.qXF Geometry.aaU.Stage.mPU
noncomputable section
open Set Geometry
namespace PoincareMT.aY.aeQ
local notation "I" => Icc (0 : ℝ) 1
def cEs {E : Type*} (A : Set E) (δ : ℝ) (hδ : 0 ≤ δ) (kF : δ < 1/2)
    (x : (A ×ˢ I : Set (E × ℝ))) : (A ×ˢ I : Set (E × ℝ)) :=
  ⟨((x : E × ℝ).1,δ+(1-2*δ)*(x : E × ℝ).2),x.property.1,by
    have hc : 0 ≤ 1-2*δ := by linarith
    constructor
    · nlinarith [mul_nonneg hc x.property.2.1]
    · nlinarith [mul_nonneg hc (sub_nonneg.mpr x.property.2.2)]⟩
theorem aaWn
    {E F : Type*} [Qa E] [Qa F] {A : Set E} {B : Set F}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) : aJS H 0 = B := by
  apply Subset.antisymm (cEt H 0)
  intro x hx
  exact ⟨hx,by simpa only [sub_zero] using (H.symm ⟨x,hx⟩).property.2⟩
theorem aaVe
    {E F : Type*} [Qd E] [Qi ℝ E] [FiniteDimensional ℝ E]
    [Qd F] [Qi ℝ F]
    {A : Set E} {B : Set F} (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B) (hH : H.f8)
    (δ : ℝ) (hδ : 0 ≤ δ) (kF : δ < 1/2) :
    ∃ C : (A ×ˢ I : Set (E × ℝ)) ≃ₜ aJS H δ, C.f8 ∧
      ∀ x, (C x : F) = H (cEs A δ hδ kF x) := by
  by_cases hz : δ = 0
  · subst δ
    let C := H.trans (Homeomorph.setCongr (aaWn H).symm)
    refine ⟨C,?_,?_⟩
    · obtain ⟨f,hf,hfv⟩ := hH
      exact ⟨f,hf,hfv⟩
    · intro x
      change (H x : F) = H (cEs A 0 hδ kF x)
      congr 2
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · simp [cEs]
  · exact qYQ H hH δ (lt_of_le_of_ne hδ (Ne.symm hz)) kF
theorem qYX
    {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B)
    (C : (A ×ˢ I : Set (E × ℝ)) ≃ₜ akL H)
    (hCv : ∀ x, (C x : E) = H (a56 A x))
    (δ : ℝ) (hδ : 0 ≤ δ) (kF : δ < 1/2) (x : akL H) :
    bD6 (2*δ-1/2)
      (H.symm ⟨x,bul H x.property⟩ : E × ℝ).2 ∈ I := by
  let y := C.symm x
  have hx : (x : E) = H (a56 A y) := by
    simpa only [y,C.apply_symm_apply] using hCv y
  have hsource : H.symm ⟨x,bul H x.property⟩ = a56 A y := by
    apply H.injective
    exact (H.apply_symm_apply _).trans (Subtype.ext hx)
  have he : bD6 (2*δ-1/2)
      (H.symm ⟨x,bul H x.property⟩ : E × ℝ).2 =
      (cEs A δ hδ kF y : E × ℝ).2 := by
    rw [hsource]
    change (1-(2*δ-1/2))*(1/4+(y : E × ℝ).2/2)+
      (2*δ-1/2)*(1-(1/4+(y : E × ℝ).2/2)) = δ+(1-2*δ)*(y : E × ℝ).2
    ring
  rw [he]
  exact (cEs A δ hδ kF y).property.2
theorem qYY
    {E : Type*} [Qa E] {A B : Set E}
    (H : (A ×ˢ I : Set (E × ℝ)) ≃ₜ B)
    (C : (A ×ˢ I : Set (E × ℝ)) ≃ₜ akL H)
    (hCv : ∀ x, (C x : E) = H (a56 A x))
    (δ : ℝ) (hδ : 0 ≤ δ) (kF : δ < 1/2) (x : akL H) :
    (H (cEs A δ hδ kF (C.symm x)) : E) =
      dYw H ⟨x,bul H x.property⟩ (2*δ-1/2)
        (qYX H C hCv δ hδ kF x) := by
  let y := C.symm x
  have hx : (x : E) = H (a56 A y) := by
    simpa only [y,C.apply_symm_apply] using hCv y
  have hsource : H.symm ⟨x,bul H x.property⟩ = a56 A y := by
    apply H.injective
    exact (H.apply_symm_apply _).trans (Subtype.ext hx)
  change (H _ : E) = H _
  congr 2
  apply Subtype.ext
  apply Prod.ext
  · exact (congrArg (fun z : (A ×ˢ I : Set (E × ℝ)) => (z : E × ℝ).1) hsource).symm
  · change δ+(1-2*δ)*(y : E × ℝ).2 = bD6 (2*δ-1/2)
      (H.symm ⟨x,bul H x.property⟩ : E × ℝ).2
    rw [hsource]
    change δ+(1-2*δ)*(y : E × ℝ).2 =
      (1-(2*δ-1/2))*(1/4+(y : E × ℝ).2/2)+
        (2*δ-1/2)*(1-(1/4+(y : E × ℝ).2/2))
    ring
end PoincareMT.aY.aeQ
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry wZ
namespace PoincareMT.aY
local notation "V3" => (Fin 3 → ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Ann" => m9 8 1
local notation "Q0" => afz.trans ahg
structure cFd {ι : Type*}
    (e : ι → Qb X0 V3) (R : Set X0)
    (psi : C(H0, H0)) (a b : ℝ) : Prop where
  geometry : cFe e R psi a b
  boundary : ∀ xi : C0, (frontier R ∩ aau psi ⁻¹' {xi}).Nonempty
  irreducible : ∀ side : Bool, alo e (R ∩ aau psi ⁻¹'
    AddCircle.nV p (if side then b else a) (if side then a + p else b))
  disks : ∀ t ∈ ({a, b} : Set ℝ),
    let S := R ∩ aau psi ⁻¹' {(t : C0)}
    ∃ (n : ℕ) (T : Fin n → Set X0),
      (⋃ i, T i) = S ∧ Pairwise (fun i k => Disjoint (T i) (T k)) ∧
      ∀ i, Qe (T i) ∧ IsPathConnected (T i) ∧
        (∀ x ∈ T i, connectedComponentIn S x = T i) ∧
        ∃ (H : D ≃ₜ T i) (k : V2 → X0), e5 e k D ∧
          Topology.IsEmbedding (fun z : D => k z) ∧ MapsTo k D R ∧
          (∀ z : D, k z = (H z : X0)) ∧ k '' D = T i ∧
          ∀ z : D, k z ∈ frontier R ↔ (z : V2) ∈ Q
def m96 {ι κ : Type*}
    (e : ι → Qb X0 V3) (d : κ → Qb X0 V3)
    (phi : C(H0, H0)) (R : Set X0) : Prop :=
  ∃ a ∈ Ioo (p / 4) (p / 3), ∃ b ∈ Ioo (2 * p / 3) (3 * p / 4),
    (∀ t ∈ ({a, b} : Set ℝ), bVg e R phi (t : C0)) ∧
    ∃ (psi : C(H0, H0)) (A : Set X0), Qe A ∧ A ⊆ interior R ∧
      (∀ x ∉ A, q5 psi x = q5 phi x) ∧
      rG psi = rG phi ∧
      wM psi = wM phi ∧
      aa8 e d (acD (Fin 0) (Fin 3) L0 psi) ∧
      Nonempty (phi.HomotopyRel psi B0) ∧ Nonempty ((ContinuousMap.id H0).HomotopyRel psi B0) ∧
      Nonempty ((q5 phi).HomotopyRel (q5 psi) (interior R)ᶜ) ∧
      cFd e R psi a b
theorem ab3R
    {ι κ : Type*} (e : ι → OpenPartialHomeomorph X0 V3)
    (d : κ → OpenPartialHomeomorph X0 V3)
    (hd : aex (Fin 0) (Fin 3) L0 d)
    (oF : C(H0, H0))
    (alb : aa8 e d (acD (Fin 0) (Fin 3) L0 oF))
    (dKi : (ContinuousMap.id H0).HomotopyRel oF B0)
    {R : Set X0} (heR : j3 e R)
    (a2j : ∀ x : R, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(R, X0)) x))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < p)
    (geometry : b3M e R oF a b)
    (ahw : ∀ side : Bool, alo e (R ∩ wM oF ⁻¹'
      AddCircle.nV p (if side then b else a) (if side then a + p else b)))
    (hinj : ∀ side : Bool,
      let N := R ∩ wM oF ⁻¹'
        AddCircle.nV p (if side then b else a) (if side then a + p else b)
      ∀ x : N, Function.Injective
        (FundamentalGroup.map (ContinuousMap.inclusion (inter_subset_left : N ⊆ R)) x))
    (fq : (frontier R ∩ wM oF ⁻¹' {(a : C0)}).Nonempty)
    (n : Bool → ℕ) (j : (Σ s : Bool, Fin (n s)) → ℝ × ℝ → X0)
    (acg : ∀ s : Bool, (⋃ i : Fin (n s), j ⟨s, i⟩ '' Ann) =
      R ∩ wM oF ⁻¹' {((if s then b else a : ℝ) : C0)})
    (hnormal : ∀ i, ∃ (aeY awi : ℝ) (c : C(Ann, unitInterval × C0)),
      IsCoveringMap c ∧ ∀ z : Ann, q5 oF (j i z) =
        bw4 aeY awi ((if i.1 then b else a : ℝ) : C0) (c z))
    {cut alpha beta : ℝ} (aal : cut < alpha) (aam : beta < cut + p)
    (hR : R ⊆ rG oF ⁻¹' AddCircle.nV p alpha beta) :
    ∀ side : Bool, m96 e d oF
      (R ∩ wM oF ⁻¹'
        AddCircle.nV p (if side then b else a) (if side then a + p else b)) := by
  obtain ⟨x, ag8, bzu⟩ := fq
  have hxR : x ∈ R := heR.closed.frontier_subset ag8
  have ab3S : x ∈ ⋃ i : Fin (n false), j ⟨false, i⟩ '' Ann := by
    rw [acg]
    exact ⟨hxR, bzu⟩
  obtain ⟨i, _⟩ := mem_iUnion.mp ab3S
  obtain ⟨aeY, awi, c, hc, hvalue⟩ := hnormal ⟨false, i⟩
  have ab3T : j ⟨false, i⟩ '' Ann ⊆ R ∩ wM oF ⁻¹' {(a : C0)} := by
    have mNq : (⋃ k : Fin (n false), j ⟨false, k⟩ '' Ann) =
        R ∩ wM oF ⁻¹' {(a : C0)} := by simpa using acg false
    rw [← mNq]
    exact subset_iUnion (fun i : Fin (n false) => j ⟨false, i⟩ '' Ann) i
  intro side
  let N := R ∩ wM oF ⁻¹'
    AddCircle.nV p (if side then b else a) (if side then a + p else b)
  have cLj : j ⟨false, i⟩ '' Ann ⊆ frontier N := by
    rw [(geometry.aHW side).2.1]
    exact ab3T.trans (subset_union_left.trans subset_union_right)
  have kpZ : ∀ x : N, Function.Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(N, X0)) x) := by
    let inclusion := ContinuousMap.inclusion (inter_subset_left : N ⊆ R)
    let ambient : C(R, X0) := ⟨Subtype.val, continuous_subtype_val⟩
    intro x
    change Function.Injective (FundamentalGroup.map (ambient.comp inclusion) x)
    rw [FundamentalGroup.map_comp]
    exact (a2j (inclusion x)).comp (hinj side x)
  have fO : N ⊆ rG oF ⁻¹' AddCircle.nV p alpha beta :=
    inter_subset_left.trans hR
  cases side
  · obtain ⟨u, hu, v, hv, hreg, psi, A, hA, hAR, nT, daj, d6X,
        hPL, H, F, G, bt1, fq, hI, a5d⟩ :=
      rrk e d hd oF alb dKi (ahw false)
        kpZ aal aam (aZj := 0) ha (by change b < 0 + p; linarith) fO inter_subset_right
        (j ⟨false, i⟩) cLj c hc aeY awi (a : C0) hvalue
    exact ⟨u, hu, v, hv, hreg, psi, A, hA, hAR, nT, daj, d6X,
      hPL, H, F, G, ⟨bt1, fq, hI, a5d⟩⟩
  · obtain ⟨u, hu, v, hv, hreg, psi, A, hA, hAR, nT, daj, d6X,
        hPL, H, F, G, bt1, fq, hI, a5d⟩ :=
      rrk e d hd oF alb dKi (ahw true)
        kpZ aal aam (aZj := (a + b) / 2)
        (by change (a + b) / 2 < b; linarith) (by change a + p < (a + b) / 2 + p; linarith)
        fO inter_subset_right (j ⟨false, i⟩) cLj c hc aeY awi (a : C0) hvalue
    exact ⟨u, hu, v, hv, hreg, psi, A, hA, hAR, nT, daj, d6X,
      hPL, H, F, G, ⟨bt1, fq, hI, a5d⟩⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY
theorem ab51
    {X ι : Type*} [Qa X] [T2Space X] [PreconnectedSpace X]
    {e : ι → Qb X (Fin 3 → ℝ)} {N : Set X}
    (hI : alo e N) (hN : Qe N) (kZ : N ≠ univ)
    {n : ℕ} (S : Fin n → Set X)
    (hdis : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hcover : (⋃ i, S i) = frontier N)
    (hS : ∀ i, Qe (S i) ∧ (S i).Nonempty ∧
      Nonempty (oG e (S i))) :
    (∀ x ∈ N, Nonempty (adW e (connectedComponentIn N x)
      (frontier (connectedComponentIn N x)))) ∧
    ∃ P : Fin n → Set X,
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧ (⋃ i, P i) = N ∧
      ∀ i, Qe (P i) ∧ Nonempty (adW e (P i) (frontier (P i))) ∧
        frontier (P i) = S i ∧ ∀ x ∈ P i, connectedComponentIn N x = P i := by
  classical
  have hSF (i : Fin n) : S i ⊆ frontier N :=
    (subset_iUnion S i).trans hcover.subset
  have hSN (i : Fin n) : S i ⊆ N := (hSF i).trans hI.1.closed.frontier_subset
  have lV8 (i : Fin n) : IsClopen ((Subtype.val : frontier N → X) ⁻¹' S i) := by
    have h := Poincare.Topology.i09
      S (fun j => (hS j).1.isClosed) hdis i
    exact h.preimage (Homeomorph.setCongr hcover.symm).continuous
  have gPX {x : X} (hx : x ∈ N) {i : Fin n}
      (nZ : (frontier (connectedComponentIn N x) ∩ S i).Nonempty) :
      frontier (connectedComponentIn N x) = S i ∧
        Nonempty (adW e (connectedComponentIn N x) (S i)) := by
    have cW := hI.1.e42 hN hx
    obtain ⟨sph⟩ := (hS i).2.2
    obtain ⟨z, avH, hzi⟩ := nZ
    have hSP : S i ⊆ connectedComponentIn N x := by
      have h := sph.isConnected.isPreconnected.subset_connectedComponentIn hzi (hSN i)
      rwa [← connectedComponentIn_eq ((cW.subset avH).1)] at h
    have naY : S i ⊆ frontier (connectedComponentIn N x) := by
      rw [cW]
      exact subset_inter hSP (hSF i)
    have hc : IsClopen
        ((Subtype.val : frontier (connectedComponentIn N x) → X) ⁻¹' S i) := by
      let inc : frontier (connectedComponentIn N x) → frontier N :=
        Set.inclusion (fun _ hz => (cW.subset hz).2)
      exact (lV8 i).preimage (show Continuous inc from continuous_inclusion _)
    exact (hI.connectedComponentIn hN hx).rsy
      (Set.bnk hN hx)
      (isConnected_connectedComponentIn_iff.mpr hx) naY hc sph
  have rsz {x : X} (hx : x ∈ N) :
      (frontier (connectedComponentIn N x)).Nonempty := by
    apply nonempty_frontier_iff.mpr
    refine ⟨⟨x, mem_connectedComponentIn hx⟩, ?_⟩
    intro hall
    apply kZ
    exact eq_univ_of_univ_subset (hall ▸ connectedComponentIn_subset N x)
  have ahJ : ∀ x ∈ N, Nonempty (adW e (connectedComponentIn N x)
      (frontier (connectedComponentIn N x))) := by
    intro x hx
    obtain ⟨z, hz⟩ := rsz hx
    have hzF := ((hI.1.e42 hN hx).subset hz).2
    obtain ⟨i, hzi⟩ := mem_iUnion.mp (hcover.symm.subset hzF)
    obtain ⟨heq, hball⟩ := gPX hx ⟨z, hz, hzi⟩
    exact heq.symm ▸ hball
  let z (i : Fin n) : X := Classical.choose (hS i).2.1
  have hz (i : Fin n) : z i ∈ S i := Classical.choose_spec (hS i).2.1
  let P (i : Fin n) : Set X := connectedComponentIn N (z i)
  have cW (i : Fin n) : frontier (P i) = S i := by
    apply (gPX (hSN i (hz i)) ?_).1
    refine ⟨z i, ?_, hz i⟩
    rw [hI.1.e42 hN (hSN i (hz i))]
    exact ⟨mem_connectedComponentIn (hSN i (hz i)), hSF i (hz i)⟩
  have aLv : Pairwise (fun i j => Disjoint (P i) (P j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro y hyi hyj
    have heq : P i = P j := (connectedComponentIn_eq hyi).trans
      (connectedComponentIn_eq hyj).symm
    have ev8 : S i = S j := (cW i).symm.trans ((congrArg frontier heq).trans (cW j))
    exact disjoint_left.mp (hdis hij) (hz i) (ev8 ▸ hz i)
  have a38 : (⋃ i, P i) = N := by
    apply Subset.antisymm (iUnion_subset fun i => connectedComponentIn_subset N (z i))
    intro x hx
    obtain ⟨y, hy⟩ := rsz hx
    have hyF := ((hI.1.e42 hN hx).subset hy).2
    obtain ⟨i, hyi⟩ := mem_iUnion.mp (hcover.symm.subset hyF)
    obtain ⟨jKo, _⟩ := gPX hx ⟨y, hy, hyi⟩
    have i1a : z i ∈ connectedComponentIn N x :=
      (Set.bnk hN hx).isClosed.frontier_subset
        (jKo.symm ▸ hz i)
    exact mem_iUnion.mpr ⟨i, (connectedComponentIn_eq i1a).symm ▸ mem_connectedComponentIn hx⟩
  exact ⟨ahJ, P, aLv, a38, fun i =>
    ⟨Set.bnk hN (hSN i (hz i)),
      ahJ (z i) (hSN i (hz i)), cW i, fun _ hx => (connectedComponentIn_eq hx).symm⟩⟩
local notation "V3" => (Fin 3 → ℝ)
local notation "E3" => ((ℝ × ℝ) × ℝ)
local notation "L0" => afV
local notation "X0" => lY (Fin 0) (Fin 3) L0
local notation "H0" => abh (Fin 0) (Fin 3) L0
local notation "B0" => agD (Fin 0) (Fin 3) L0
local notation "p" => (4 * (16 : ℝ))
local notation "C0" => AddCircle p
local notation "Q0" => afz.trans ahg
theorem ab52
    {ι κ : Type*} {e : ι → Qb X0 V3}
    {d : κ → Qb X0 V3}
    (hd : aex (Fin 0) (Fin 3) L0 d)
    {phi : C(H0, H0)}
    (jw : aa8 e d (acD (Fin 0) (Fin 3) L0 phi))
    (F : (ContinuousMap.id H0).HomotopyRel phi B0)
    {N : Set X0} (hI : alo e N) (hN : Qe N) (hne : N.Nonempty)
    {u v a b alpha beta : ℝ} (huv : u < v) (hab : a < b) (aal : alpha < beta)
    (apq : v < u + p) (kJ : b < a + p) (fO : beta < alpha + p)
    (ab53 : MapsTo (rG phi) N (AddCircle.nV p alpha beta))
    (aCm : C(frontier N, frontier ((Icc u v ×ˢ Icc a b) ×ˢ Icc alpha beta)))
    (hvalue : ∀ x : frontier N, Q0 (q5 phi x) =
      (((((aCm x : E3).1.1) : C0), (((aCm x : E3).1.2) : C0)),
        (((aCm x : E3).2) : C0)))
    (hc : IsCoveringMap aCm) :
    (∀ x ∈ N, Nonempty (adW e (connectedComponentIn N x)
      (frontier (connectedComponentIn N x)))) ∧
    ∃ (n : ℕ) (P : Fin n → Set X0),
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧ (⋃ i, P i) = N ∧
      ∀ i, Qe (P i) ∧ Nonempty (adW e (P i) (frontier (P i))) ∧
        ∀ x ∈ P i, connectedComponentIn N x = P i := by
  let : Fact (0 < p) := ⟨by norm_num⟩
  let : T2Space X0 := (Q0).isEmbedding.t2Space
  let : PreconnectedSpace X0 := preconnectedSpace_iff_univ.mpr (by
    simpa only [image_univ, (Q0).symm.surjective.range_eq] using
      isPreconnected_univ.image (Q0).symm (Q0).symm.continuous.continuousOn)
  have kZ : N ≠ univ := by
    intro hNu
    let t : ℝ := (beta + (alpha + p)) / 2
    obtain ⟨x, hx⟩ := d0o phi F (t : C0)
    have hm := ab53 (hNu.symm ▸ mem_univ x)
    rw [hx] at hm
    obtain ⟨s, hs, hst⟩ := hm
    have hsI : s ∈ Ico alpha (alpha + p) := ⟨hs.1, hs.2.trans_lt fO⟩
    have htI : t ∈ Ico alpha (alpha + p) := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico hsI htI).mp hst
    dsimp [t] at heq
    linarith [hs.2]
  obtain ⟨n, S, hdis, hcover, hS⟩ := rsA
    hd jw hI.1 hN hne huv hab aal apq kJ fO aCm hvalue hc
  obtain ⟨ahJ, P, aLv, a38, hP⟩ :=
    ab51 hI hN kZ S hdis hcover
      (fun i => ⟨(hS i).1, (hS i).2.1, (hS i).2.2.1⟩)
  exact ⟨ahJ, n, P, aLv, a38, fun i => ⟨(hP i).1, (hP i).2.1, (hP i).2.2.2⟩⟩
end PoincareMT.aY
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry
namespace PoincareMT.aY.acr
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "D" => closedBall (0 : V2) 1
local notation "Q" => sphere (0 : V2) 1
local notation "L" => afI (Fin 2)
local notation "X" => lY (Fin 1) (Fin 2) L
local notation "R" => p7 (Fin 1) (Fin 2) L
local notation "H" => abh (Fin 1) (Fin 2) L
local notation "p" => (4 * (128 : ℝ))
local notation "C" => AddCircle p
private instance : T2Space X := ((Homeomorph.refl (Fin 1 → ℝ)).prodCongr
  (aHc (Fin 2))).isEmbedding.t2Space
variable {α β : Type*} {e : α → Qb X V3}
  {d : β → Qb X V3} {phi : C(H, H)}
  {M : eEn e d phi} {uv : ℝ × ℝ}
structure ejr (m : cp2 M uv) where
  map : wQ (ContinuousMap.id H) uv.1 uv.2 ≃ₜ wQ M.eta uv.1 uv.2
  parameter : V2 × ℝ → X
  abWZ : e5 e parameter (D ×ˢ Icc (0 : ℝ) p)
  abW0 : ∀ z : D, ∀ t ∈ Icc (0 : ℝ) p,
    (map (dvk uv.1 uv.2 m.ordered m.short (z, (t : C))) : X) =
      parameter (z, t)
  frontier_eq : ∀ (x : wQ (ContinuousMap.id H) uv.1 uv.2)
    (hx : (x : X) ∈ frontier (wQ (ContinuousMap.id H) uv.1 uv.2)),
    (map x : X) = m.cE9.symm ⟨x, hx⟩
theorem cp2.ros (m : cp2 M uv)
    (hd : aex (Fin 1) (Fin 2) L d)
    (huv : uv ∈ ({(M.a, M.b), (M.b, M.a + p)} : Set (ℝ × ℝ))) :
    Nonempty (ejr m) := by
  obtain ⟨G, f, hf, p8, cW⟩ := m.abWO hd huv
  let T := dvk uv.1 uv.2 m.ordered m.short
  refine ⟨⟨T.symm.trans G, f, hf, ?_, ?_⟩⟩
  · intro z t ht
    simpa only [T, Homeomorph.trans_apply, Homeomorph.symm_apply_apply] using p8 z t ht
  · intro x hx
    let y := (c5V uv.1 uv.2 m.ordered m.short).symm ⟨x, hx⟩
    have hxy : T (⟨y.1, sphere_subset_closedBall y.1.property⟩, y.2) = x := by
      apply Subtype.ext
      change (c5V uv.1 uv.2 m.ordered m.short y : X) = x
      exact congrArg (fun z : frontier (wQ (ContinuousMap.id H) uv.1 uv.2) => (z : X))
        ((c5V uv.1 uv.2 m.ordered m.short).apply_symm_apply ⟨x, hx⟩)
    calc
      ((T.symm.trans G) x : X) = G (⟨y.1, sphere_subset_closedBall y.1.property⟩, y.2) := by
        rw [← hxy, Homeomorph.trans_apply, T.symm_apply_apply]
      _ = m.ejn y := cW y.1 y.2
      _ = _ := ?_
    change (m.cE9.symm
      (c5V uv.1 uv.2 m.ordered m.short y) : X) = _
    rw [Homeomorph.apply_symm_apply]
namespace ejr
variable {m : cp2 M uv} (S : ejr m)
private theorem m8D (m : cp2 M uv) :
    frontier (wQ (ContinuousMap.id H) uv.1 uv.2) =
      (wQ (ContinuousMap.id H) uv.1 uv.2 ∩ frontier R) ∪
        (v7 (ContinuousMap.id H) (uv.1 : C) ∪
          v7 (ContinuousMap.id H) (uv.2 : C)) := by
  exact kpc
    (a := uv.1) (b := uv.2) (c := (uv.1 + uv.2 - p) / 2)
    (by linarith [m.short]) m.ordered.le (by linarith [m.short])
private theorem rou
    (huv : uv ∈ ({(M.a, M.b), (M.b, M.a + p)} : Set (ℝ × ℝ))) :
    ({(uv.1 : C), (uv.2 : C)} : Set C) = {(M.a : C), (M.b : C)} := by
  rcases huv with rfl | rfl
  · rfl
  · simp only [AddCircle.coe_add_period]
    exact pair_comm _ _
theorem gXO
    (huv : uv ∈ ({(M.a, M.b), (M.b, M.a + p)} : Set (ℝ × ℝ)))
    (theta : C) (lX : theta ∈ ({(M.a : C), (M.b : C)} : Set C))
    (x : wQ (ContinuousMap.id H) uv.1 uv.2)
    (hx : (x : X) ∈ v7 (ContinuousMap.id H) theta) :
    (S.map x : X) = M.annuli theta lX ((bw2 theta).symm ⟨x, hx⟩) := by
  have ht : theta ∈ ({(uv.1 : C), (uv.2 : C)} : Set C) := (rou huv).symm ▸ lX
  have hxf : (x : X) ∈ frontier (wQ (ContinuousMap.id H) uv.1 uv.2) := by
    apply (m8D (m := m)).symm.subset
    right
    rcases ht with rfl | rfl
    · exact Or.inl hx
    · exact Or.inr hx
  let z := M.annuli theta lX ((bw2 theta).symm ⟨x, hx⟩)
  have hzf : (z : X) ∈ frontier (wQ M.eta uv.1 uv.2) := by
    apply (M.geometry.frontiers uv huv).symm.subset
    right
    rcases ht with rfl | rfl
    · exact Or.inl z.property
    · exact Or.inr z.property
  have bLH : m.cE9 ⟨z, hzf⟩ = ⟨x, hxf⟩ := by
    apply Subtype.ext
    rw [m.m8p theta lX z hzf]
    simp only [z, Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
  rw [S.frontier_eq x hxf, ← bLH, Homeomorph.symm_apply_apply]
theorem rov
    (huv : uv ∈ ({(M.a, M.b), (M.b, M.a + p)} : Set (ℝ × ℝ)))
    (theta : C) (lX : theta ∈ ({(M.a : C), (M.b : C)} : Set C))
    (x : wQ (ContinuousMap.id H) uv.1 uv.2) :
    (S.map x : X) ∈ v7 M.eta theta ↔
      (x : X) ∈ v7 (ContinuousMap.id H) theta := by
  constructor
  · intro hx
    let z := bw2 theta ((M.annuli theta lX).symm ⟨S.map x, hx⟩)
    have ht : theta ∈ ({(uv.1 : C), (uv.2 : C)} : Set C) := (rou huv).symm ▸ lX
    have hzf : (z : X) ∈ frontier (wQ (ContinuousMap.id H) uv.1 uv.2) := by
      apply (m8D (m := m)).symm.subset
      right
      rcases ht with rfl | rfl
      · exact Or.inl z.property
      · exact Or.inr z.property
    have hzN := (bRh (ContinuousMap.id H) uv.1 uv.2).isClosed.frontier_subset hzf
    have heq : S.map ⟨z, hzN⟩ = S.map x := by
      apply Subtype.ext
      rw [S.gXO huv theta lX _ z.property]
      change (M.annuli theta lX ((bw2 theta).symm
        (bw2 theta ((M.annuli theta lX).symm ⟨S.map x, hx⟩))) : X) = _
      rw [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
    have hzx : (z : X) = x := congrArg Subtype.val (S.map.injective heq)
    exact hzx ▸ z.property
  · intro hx
    rw [S.gXO huv theta lX x hx]
    exact (M.annuli theta lX _).property
theorem rox
    (huv : uv ∈ ({(M.a, M.b), (M.b, M.a + p)} : Set (ℝ × ℝ)))
    (x : wQ (ContinuousMap.id H) uv.1 uv.2) (hx : (x : X) ∈ frontier R) :
    (S.map x : X) = x := by
  have hxf : (x : X) ∈ frontier (wQ (ContinuousMap.id H) uv.1 uv.2) :=
    (m8D (m := m)).symm.subset (Or.inl ⟨x.property, hx⟩)
  have ajL : (x : X) ∈ wQ M.eta uv.1 uv.2 ∩ frontier R :=
    (m8E M.eta (ContinuousMap.id H) uv.1 uv.2
      M.gXI (.refl _ _)).symm.subset ⟨x.property, hx⟩
  have hxs : (x : X) ∈ frontier (wQ M.eta uv.1 uv.2) :=
    (M.geometry.frontiers uv huv).symm.subset (Or.inl ajL)
  have heq : m.cE9 ⟨x, hxs⟩ = ⟨x, hxf⟩ := Subtype.ext (m.m8o _ hx)
  rw [S.frontier_eq x hxf, ← heq, Homeomorph.symm_apply_apply]
end ejr
theorem abW1
    {m₀ : cp2 M (M.a, M.b)}
    {m₁ : cp2 M (M.b, M.a + p)}
    (S₀ : ejr m₀) (S₁ : ejr m₁) :
    ∃ E : R ≃ₜ R,
      (∀ x : wQ (ContinuousMap.id H) M.a M.b,
        (E ⟨x, a7n _ _ _ x.property⟩ : X) = S₀.map x) ∧
      (∀ x : wQ (ContinuousMap.id H) M.b (M.a + p),
        (E ⟨x, a7n _ _ _ x.property⟩ : X) = S₁.map x) ∧
      ∀ x : R, (x : X) ∈ frontier R → E x = x := by
  have ha : 0 < M.a := by linarith [M.gcJ.1]
  have hab : M.a < M.b := by linarith [M.gcJ.2, M.gcK.1]
  have hb : M.b < p := by linarith [M.gcK.2]
  have h₀ : (M.a, M.b) ∈ ({(M.a, M.b), (M.b, M.a + p)} : Set (ℝ × ℝ)) := by simp
  have h₁ : (M.b, M.a + p) ∈ ({(M.a, M.b), (M.b, M.a + p)} : Set (ℝ × ℝ)) := by simp
  have htarget := ko3 (ContinuousMap.id H) ha hab hb
  have hsource := ko3 M.eta ha hab hb
  have adq (x : wQ (ContinuousMap.id H) M.a M.b) :
      (x : X) ∈ wQ (ContinuousMap.id H) M.b (M.a + p) ↔
        (S₀.map x : X) ∈ wQ M.eta M.b (M.a + p) := by
    have ht : (x : X) ∈ wQ (ContinuousMap.id H) M.b (M.a + p) ↔
        (x : X) ∈ v7 (ContinuousMap.id H) (M.a : C) ∪
          v7 (ContinuousMap.id H) (M.b : C) := by
      rw [← htarget.2]
      exact ⟨fun hx => ⟨x.property, hx⟩, fun hx => hx.2⟩
    have hs : (S₀.map x : X) ∈ wQ M.eta M.b (M.a + p) ↔
        (S₀.map x : X) ∈ v7 M.eta (M.a : C) ∪
          v7 M.eta (M.b : C) := by
      rw [← hsource.2]
      exact ⟨fun hx => ⟨(S₀.map x).property, hx⟩, fun hx => hx.2⟩
    rw [ht, hs, mem_union, mem_union,
      S₀.rov h₀ (M.a : C) (by simp),
      S₀.rov h₀ (M.b : C) (by simp)]
  have hagree (x : X) (hx₀ : x ∈ wQ (ContinuousMap.id H) M.a M.b)
      (hx₁ : x ∈ wQ (ContinuousMap.id H) M.b (M.a + p)) :
      (S₀.map ⟨x, hx₀⟩ : X) = S₁.map ⟨x, hx₁⟩ := by
    have hx := htarget.2.subset ⟨hx₀, hx₁⟩
    rcases hx with hx | hx
    · rw [S₀.gXO h₀ (M.a : C) (by simp) _ hx,
        S₁.gXO h₁ (M.a : C) (by simp) _ hx]
    · rw [S₀.gXO h₀ (M.b : C) (by simp) _ hx,
        S₁.gXO h₁ (M.b : C) (by simp) _ hx]
  obtain ⟨E₀, hE₀, hE₁⟩ := Homeomorph.ftN
    (bRh (ContinuousMap.id H) M.a M.b)
    (bRh (ContinuousMap.id H) M.b (M.a + p))
    S₀.map S₁.map adq hagree
  let E : R ≃ₜ R := (Homeomorph.setCongr htarget.1.symm).trans
    (E₀.trans (Homeomorph.setCongr hsource.1))
  have hleft (x : wQ (ContinuousMap.id H) M.a M.b) :
      (E ⟨x, a7n _ _ _ x.property⟩ : X) = S₀.map x := hE₀ x
  have hright (x : wQ (ContinuousMap.id H) M.b (M.a + p)) :
      (E ⟨x, a7n _ _ _ x.property⟩ : X) = S₁.map x := hE₁ x
  refine ⟨E, hleft, hright, ?_⟩
  intro x hx
  apply Subtype.ext
  rcases htarget.1.symm.subset x.property with hx₀ | hx₁
  · exact (hleft ⟨x, hx₀⟩).trans (S₀.rox h₀ ⟨x, hx₀⟩ hx)
  · exact (hright ⟨x, hx₁⟩).trans (S₁.rox h₁ ⟨x, hx₁⟩ hx)
theorem abUB
    (hd : aex (Fin 1) (Fin 2) L d)
    (m₀ : cp2 M (M.a, M.b))
    (m₁ : cp2 M (M.b, M.a + p)) :
    ∃ (S₀ : ejr m₀) (S₁ : ejr m₁) (E : R ≃ₜ R),
      (∀ x : wQ (ContinuousMap.id H) M.a M.b,
        (E ⟨x, a7n _ _ _ x.property⟩ : X) = S₀.map x) ∧
      (∀ x : wQ (ContinuousMap.id H) M.b (M.a + p),
        (E ⟨x, a7n _ _ _ x.property⟩ : X) = S₁.map x) ∧
      ∀ x : R, (x : X) ∈ frontier R → E x = x := by
  obtain ⟨S₀⟩ := m₀.ros hd (by simp)
  obtain ⟨S₁⟩ := m₁.ros hd (by simp)
  obtain ⟨E, hE₀, hE₁, hfix⟩ := abW1 S₀ S₁
  exact ⟨S₀, S₁, E, hE₀, hE₁, hfix⟩
end PoincareMT.aY.acr
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology wZ
namespace PoincareMT.aY.dO.Annuli
local notation "P2" => (ℝ × ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Ann" => m9 8 1
local notation "Last" => Set.ofPred (fun x : P2 => depth 8 x = 1)
theorem acu7
    {X ι : Type*} [MetricSpace X]
    {e : ι → Qb X V3} {R : Set X} (F : Bool → Set X)
    (he : j3 e R) {f g : P2 → X}
    (hf : e5 e f Ann) (hg : e5 e g Ann)
    (hfi : InjOn f Ann) (hgi : InjOn g Ann)
    (hfp : ∀ x ∈ Ann, f x ∈ frontier R ↔ x ∈ frontier Ann)
    (hgp : ∀ x ∈ Ann, g x ∈ frontier R ↔ x ∈ frontier Ann)
    (a5U : ∀ x ∈ Ann, g x ∈ F false ↔ depth 8 x = -1)
    (cFj : MapsTo g (Ann ∩ Last) (F true))
    (p : X) (hpoint : ((f '' Ann) ∩ (g '' Ann)) ∩ F false = {p})
    (nZ : ∀ x : (Ann ∩ g ⁻¹' (f '' Ann) : Set P2),
      ∃ y : (Ann ∩ g ⁻¹' (f '' Ann) : Set P2),
        ConnectedComponents.mk x = ConnectedComponents.mk y ∧ depth 8 (y : P2) = -1)
    (fq : ∀ x ∈ Ann ∩ frontier Ann, f x ∈ g '' Ann →
      Nonempty (aes e (g '' Ann) (f '' Ann) (f x) true))
    (hinterior : ∀ x ∈ Ann \ frontier Ann, f x ∈ g '' Ann →
      Nonempty (aes e (g '' Ann) (f '' Ann) (f x) false)) :
    c8 ℝ (Ann ∩ g ⁻¹' (f '' Ann))
      ((Ann ∩ g ⁻¹' (f '' Ann)) ∩ frontier Ann) ∧
    ∃ H : unitInterval ≃ₜ (Ann ∩ g ⁻¹' (f '' Ann) : Set P2),
      H.f8 ∧ H.symm.f8 ∧ g (H 0) = p ∧ g (H 1) ∈ F true ∧
      (∀ t : unitInterval, g (H t) ∈ frontier R ↔ t = 0 ∨ t = 1) ∧
      (∀ t : unitInterval, g (H t) ∈ F false ↔ t = 0) ∧
      Nat.card (ConnectedComponents (Ann ∩ g ⁻¹' (f '' Ann) : Set P2)) = 1 := by
  classical
  obtain ⟨J, hJ, hJs⟩ := duB
  have apy : ∀ x ∈ Ann, ∀ y ∈ Ann, g x = f y →
      (x ∈ frontier Ann ↔ y ∈ frontier Ann) := by
    intro x hx y hy hxy
    rw [← hgp x hx, ← hfp y hy, hxy]
  obtain ⟨_, ⟨C'⟩⟩ := keY he.compatible
    J J hJ hJ (hJs.symm ▸ hg) (hJs.symm ▸ hf) (hJs.symm ▸ hgi) (hJs.symm ▸ hfi)
    (frontier Ann) (frontier Ann) (hJs.symm ▸ apy)
    (hJs.symm ▸ fq) (hJs.symm ▸ hinterior)
  have C : aIt Ann Ann f g (frontier Ann) := hJs ▸ C'
  have hright : ∀ x : C.right.space, ∃ y : C.right.space,
      ConnectedComponents.mk x = ConnectedComponents.mk y ∧ depth 8 (y : P2) = -1 := by
    rw [C.bcY]
    exact nZ
  have e5g : ∀ i, ∃ y ∈ C.pieces i, g y ∈ F false := by
    intro i
    obtain ⟨x, hx⟩ := (C.topology i).2.1.nonempty
    have hxS := C.cover.symm.subset (mem_iUnion.mpr ⟨i, hx⟩)
    obtain ⟨y, hxy, acu8⟩ := hright ⟨x, hxS⟩
    have hxi := (C.fyH ⟨x, hxS⟩ i).mpr hx
    have hyi : (y : P2) ∈ C.pieces i := (C.fyH y i).mp
      ((congrArg C.intrinsic hxy).symm.trans hxi)
    exact ⟨y, hyi, (a5U y (C.bcY.subset y.property).1).mpr acu8⟩
  have lW : ∀ y ∈ C.right.space, g y ∈ F false → y ∈ frontier Ann := by
    intro y hy hmark
    exact (bzm y).mpr
      (Or.inl ((a5U y (C.bcY.subset hy).1).mp hmark))
  obtain ⟨_, _, _, _, _, hball, _⟩ :=
    C.nci hgi (F false) p hpoint e5g lW
  obtain ⟨H, hH, hHi, h0, h1, hbound, hmark⟩ :=
    C.acdd hgi (F false) p hpoint e5g lW
  have hlast : g (H 1) ∈ F true := by
    have rAQ := (C.bcY.subset (H 1).property).1
    have ahb := (bzm (H 1)).mp ((hbound 1).mpr (Or.inr rfl))
    rcases ahb with fO | hlast
    · exact (h1 ((a5U (H 1) rAQ).mpr fO)).elim
    · exact cFj ⟨rAQ, hlast⟩
  have kZ (t : unitInterval) : g (H t) ∈ frontier R ↔ t = 0 ∨ t = 1 :=
    (hgp (H t) (C.bcY.subset (H t).property).1).trans (hbound t)
  have hcount := C.acdc hgi (F false) p hpoint e5g lW
  have hh : c8 ℝ C.right.space (C.right.space ∩ frontier Ann) ∧
      ∃ H : unitInterval ≃ₜ C.right.space,
        H.f8 ∧ H.symm.f8 ∧ g (H 0) = p ∧ g (H 1) ∈ F true ∧
        (∀ t : unitInterval, g (H t) ∈ frontier R ↔ t = 0 ∨ t = 1) ∧
        (∀ t : unitInterval, g (H t) ∈ F false ↔ t = 0) ∧
        Nat.card (ConnectedComponents C.right.space) = 1 :=
    ⟨hball, H, hH, hHi, h0, hlast, kZ, hmark, hcount⟩
  rw [C.bcY] at hh
  exact hh
end PoincareMT.aY.dO.Annuli
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bsa
open aht aht.aAr aqN aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
theorem acoM {r δ s : ℝ}
    (hδ : 0 < δ) (hδr : δ < r) (hs : s ∈ Icc (-δ) δ)
    (i j : Bool × Bool) :
    bpI r i s ∈ d0C r δ j ↔
      incident i j ∧ s = if j.1 then δ else -δ := by
  have hi := gY0 (r := r) hδ.le i hs
  have hc := rx6 hδ hδr i j
  by_cases hij : incident i j
  · rw [if_pos hij] at hc
    constructor
    · intro hx
      have heq : bpI r i s = gdZ r δ i j.1 := hc.subset ⟨hi,hx⟩
      exact ⟨hij,rx5 r i heq⟩
    · rintro ⟨_,rfl⟩
      exact (hc.symm.subset (show gdZ r δ i j.1 ∈ {gdZ r δ i j.1} from rfl)).2
  · rw [if_neg hij] at hc
    exact ⟨fun hx => False.elim (notMem_empty _ (hc.subset ⟨hi,hx⟩)),
      fun hx => False.elim (hij hx.1)⟩
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qb X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
omit [T2Space X] in
theorem acoN
    (U : af0 e R W S T C D f₀ f₁)
    {r δ s t : ℝ} (hδ : 0 < δ) (hδr : δ < r) (hr1 : r ≤ 1)
    (hs : s ∈ Icc (-δ) δ) (ht : t ∈ I) (i j : Bool × Bool) :
    a2n U r i (s,t) ∈ U.map '' panel r δ j ↔
      incident i j ∧ s = if j.1 then δ else -δ := by
  have sW : bEl r i (s,t) ∈ rE r δ i :=
    (i15 hδ.le i).subset ⟨(s,t),⟨hs,ht⟩,rfl⟩
  have acoO : bEl r i (s,t) ∈ iG := bHl hr1
    (b3Q r (ejY hδ.le hδr.le i sW))
  have hiff : a2n U r i (s,t) ∈ U.map '' panel r δ j ↔
      bEl r i (s,t) ∈ panel r δ j := by
    constructor
    · rintro ⟨z,hz,aB0⟩
      have iS6 : z ∈ iG := bHl hr1
        (b3Q r (gdY hδ hδr j hz))
      have heq := congrArg Subtype.val (U.embedding.injective
        (a₁ := ⟨z,iS6⟩) (a₂ := ⟨_,acoO⟩) aB0)
      change z = bEl r i (s,t) at heq
      exact heq ▸ hz
    · intro hz
      exact ⟨_,hz,rfl⟩
  rw [hiff]
  change (bpI r i s ∈ d0C r δ j ∧ t ∈ I) ↔ _
  rw [and_iff_left ht,acoM hδ hδr hs]
noncomputable def bEm (negative : Bool) : ℝ := if negative then -(1 / 2) else 1 / 2
def cxu (side : Bool) (i : Bool × Bool) : Bool :=
  if side && i.1 then !i.2 else i.2
def cW3 (side negative : Bool) (i : Bool × Bool) : Prop :=
  i.1 = (cxu side i == negative)
instance (side negative : Bool) (i : Bool × Bool) : Decidable (cW3 side negative i) :=
  inferInstanceAs (Decidable (i.1 = (cxu side i == negative)))
theorem acoP (side b : Bool) (i : Bool × Bool) :
    incident (b,if side then !b else b) i ↔ b = cxu side i := by
  rcases i with ⟨axis,s⟩
  cases side <;> cases b <;> cases axis <;> cases s <;>
    simp [incident,cxu]
theorem rzo (negative : Bool) : bEm negative ∈ J := by
  cases negative <;> norm_num [bEm]
theorem rzp {ρ a : ℝ} (negative b : Bool) :
    (ρ*a)*(sign b*bEm negative) =
      if b == negative then ρ*a/2 else -(ρ*a/2) := by
  cases b <;> cases negative <;> simp [sign,bEm] <;> ring
theorem acoQ {ρ a : ℝ} (hρ : 0 < ρ) (ha : 0 < a)
    (side negative b : Bool) (i : Bool × Bool) :
    (incident (b,if side then !b else b) i ∧
      (ρ*a)*(sign b*bEm negative) = if i.1 then ρ*a/2 else -(ρ*a/2)) ↔
      b = cxu side i ∧ cW3 side negative i := by
  rw [acoP,rzp]
  constructor
  · rintro ⟨rfl,h⟩
    refine ⟨rfl,?_⟩
    unfold cW3
    have hp : 0 < ρ*a := mul_pos hρ ha
    cases hi : i.1 <;> cases hb : (cxu side i == negative) <;>
      simp only [hi,hb,Bool.false_eq_true,if_false,if_true] at h ⊢ <;> linarith
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,by rw [show i.1 = (cxu side i == negative) from h]⟩
theorem acoR
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qe R) (he : j3 e R)
    {r ρ a t₀ t₁ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hr1 : r ≤ 1)
    (ha : 0 < a) (ha1 : a ≤ 1)
    (horder : (t₀=0 ∧ t₁=1) ∨ (t₀=1 ∧ t₁=0))
    {j : V2 → X} (P : uY e (R \ U.map '' akT r) j)
    (F : V2 × ℝ → X) (side negative : Bool)
    (hmark : ∀ z ∈ Rim, ∀ s ∈ J, P.map (z,s) = F (z,a*s))
    (amI : ∀ b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F (aCo b t,s) = aIW U r ρ t₀ t₁ side b (s,t))
    (ahi : ∀ z ∈ Rim, ∀ s ∈ J,
      F (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    (i : Bool × Bool) {p : P2} (hp : p ∈ Rect) :
    a8t P (bEm negative) p ∈ U.map '' panel r (ρ*a/2) i ↔
      p.1 = (if cxu side i then 0 else 1) ∧ cW3 side negative i := by
  have hδ : 0 < ρ*a/2 := div_pos (mul_pos hρ ha) (by norm_num)
  have hδr : ρ*a/2 < r := by nlinarith
  have hs := rzo negative
  have has : a*bEm negative ∈ J := by
    constructor <;> nlinarith [hs.1,hs.2]
  have htime (t : ℝ) (ht : t ∈ I) : (1-t)*t₀+t*t₁ ∈ I := by
    rcases horder with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp only [mul_zero,mul_one,zero_add,add_zero]
    · exact ht
    · exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have u6 := rxj P F U r ρ t₀ t₁ side ha ha1 hmark amI
  have harm (b : Bool) (t : ℝ) (ht : t ∈ I) :
      a8t P (bEm negative) (if b then 0 else 1,t) ∈
        U.map '' panel r (ρ*a/2) i ↔ b = cxu side i ∧ cW3 side negative i := by
    rw [u6 b t ht _ hs]
    have hq : (ρ*a)*(sign b*bEm negative) ∈ Icc (-(ρ*a/2)) (ρ*a/2) := by
      rw [rzp]
      split <;> constructor <;> linarith
    rw [acoN U hδ hδr hr1 hq (htime t ht)]
    exact acoQ hρ ha side negative b i
  constructor
  · intro hcap
    have ayS : a8t P (bEm negative) p ∈ U.map '' arn r :=
      image_mono (gdY hδ hδr i) hcap
    have cW : a8t P (bEm negative) p ∈ frontier (R \ U.map '' akT r) := by
      rw [aht.af0.dvz U hR he (hρ.trans hρr) hr1]
      exact Or.inr ayS
    have hpr : p ∈ frontier Rect := ((ej1 P hs).2.2.2.2 p hp).mp cW
    have hz : aBM.bBz p ∈ Rim :=
      (aBM.toRectangle_rim_iff _).mp
        ((aBM.toRectangle_fromRectangle p).symm ▸ hpr)
    have hF : F (aBM.bBz p,a*bEm negative) ∈ U.map '' arn r := by
      rw [← hmark _ hz _ hs]
      exact ayS
    obtain ⟨b,t,ht,hpt⟩ := (ahi _ hz _ has).mp hF
    have a5m : p = (if b then 0 else 1,t) := by
      rw [← ndE] at hpt
      simpa only [aBM.toRectangle_fromRectangle] using
        congrArg aBM.toRectangle hpt
    have h := (harm b t ht).mp (a5m ▸ hcap)
    exact ⟨by rw [a5m,h.1],h.2⟩
  · rintro ⟨hx,hadj⟩
    have a5m : p = (if cxu side i then 0 else 1,p.2) := Prod.ext hx rfl
    rw [a5m]
    exact (harm _ _ hp.2).mpr ⟨rfl,hadj⟩
theorem acoS
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qe R) (he : j3 e R)
    {r ρ a t₀ t₁ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hr1 : r ≤ 1)
    (ha : 0 < a) (ha1 : a ≤ 1)
    (horder : (t₀=0 ∧ t₁=1) ∨ (t₀=1 ∧ t₁=0))
    {j : V2 → X} (P : uY e (R \ U.map '' akT r) j)
    (F : V2 × ℝ → X) (side negative : Bool)
    (hmark : ∀ z ∈ Rim, ∀ s ∈ J, P.map (z,s) = F (z,a*s))
    (amI : ∀ b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F (aCo b t,s) = aIW U r ρ t₀ t₁ side b (s,t))
    (ahi : ∀ z ∈ Rim, ∀ s ∈ J,
      F (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t)
    (i : Bool × Bool) :
    (a8t P (bEm negative) '' Rect) ∩ (U.map '' panel r (ρ*a/2) i) =
      if cW3 side negative i then
        a8t P (bEm negative) '' ({if cxu side i then 0 else 1} ×ˢ I)
      else ∅ := by
  have hiff {p : P2} (hp : p ∈ Rect) := acoR U hR he hρ hρr hr1 ha ha1 horder P F
    side negative hmark amI ahi i hp
  by_cases hadj : cW3 side negative i
  · rw [if_pos hadj]
    ext y
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,hy⟩
      exact ⟨p,⟨(hiff hp).mp hy |>.1,hp.2⟩,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      have rzq : p ∈ Rect := ⟨by rw [hp.1]; split <;> norm_num,hp.2⟩
      exact ⟨⟨p,rzq,rfl⟩,(hiff rzq).mpr ⟨hp.1,hadj⟩⟩
  · rw [if_neg hadj]
    apply eq_empty_iff_forall_notMem.mpr
    rintro y ⟨⟨p,hp,rfl⟩,hy⟩
    exact hadj ((hiff hp).mp hy).2
theorem rzr {Q : Set X} {j : V2 → X}
    (P : uY e Q j) (negative : Bool) :
    a8t P (bEm negative) '' Rect ⊆ P.wR := by
  rw [(ej1 P (rzo negative)).2.2.2.1]
  apply image_mono (prod_mono subset_rfl ?_)
  intro s hs
  change s = bEm negative at hs
  subst s
  cases negative <;> norm_num [bEm]
theorem rzs
    {Q₀ Q₁ : Set X} {j₀ j₁ : V2 → X}
    (P₀ : uY e Q₀ j₀) (P₁ : uY e Q₁ j₁)
    (hdis : Disjoint P₀.wR P₁.wR) (b₀ b₁ : Bool) :
    Disjoint (a8t P₀ (bEm b₀) '' Rect) (a8t P₁ (bEm b₁) '' Rect) :=
  hdis.mono (rzr P₀ b₀) (rzr P₁ b₁)
theorem acoT
    {Q : Set X} {j : Bool → V2 → X} (P : (b : Bool) → uY e Q (j b))
    (hdis : Disjoint (P false).wR (P true).wR) :
    Pairwise (fun i k : Bool × Bool =>
      Disjoint (a8t (P i.1) (bEm i.2) '' Rect)
        (a8t (P k.1) (bEm k.2) '' Rect)) := by
  rintro ⟨acoU,b₀⟩ ⟨acoV,b₁⟩ hne
  cases acoU <;> cases acoV
  · cases b₀ <;> cases b₁
    · exact False.elim (hne rfl)
    · exact (krU (P false)).symm
    · exact krU (P false)
    · exact False.elim (hne rfl)
  · exact rzs (P false) (P true) hdis b₀ b₁
  · exact rzs (P true) (P false) hdis.symm b₀ b₁
  · cases b₀ <;> cases b₁
    · exact False.elim (hne rfl)
    · exact (krU (P true)).symm
    · exact krU (P true)
    · exact False.elim (hne rfl)
def bKv (side b : Bool) : Bool × Bool := (b,if side then !b else b)
def d0y (r ρ : ℝ) (side : Bool) : Set (P2 × ℝ) :=
  arn r \ ⋃ b : Bool, bZa r ρ (bKv side b)
theorem rzt {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (side : Bool) :
    d0y r ρ side =
      (⋃ b : Bool, rE r ρ (bKv (!side) b)) ∪ (⋃ i, panel r ρ i) := by
  have dmx (i : Bool × Bool) :
      i = bKv side i.1 ∨ i = bKv (!side) i.1 := by
    rcases i with ⟨a,b⟩
    cases side <;> cases a <;> cases b <;> simp [bKv]
  have hne (b c : Bool) : bKv (!side) b ≠ bKv side c := by
    cases side <;> cases b <;> cases c <;> simp [bKv]
  have hopen (i : Bool × Bool) : bZa r ρ i ⊆ rE r ρ i :=
    prod_mono (fyC r ρ i) subset_rfl
  ext z
  constructor
  · rintro ⟨hz,hn⟩
    by_cases h : z ∈ ⋃ i, bZa r ρ i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      rcases dmx i with hc | hc
      · exact False.elim (hn (mem_iUnion.mpr ⟨i.1,hc ▸ hi⟩))
      · exact Or.inl (mem_iUnion.mpr ⟨i.1,hc ▸ hopen i hi⟩)
    · exact Or.inr ((i2b hρ hρr).subset ⟨hz,h⟩)
  · rintro (hz | hz)
    · obtain ⟨b,hb⟩ := mem_iUnion.mp hz
      refine ⟨ejY hρ.le hρr.le _ hb,?_⟩
      intro hx
      obtain ⟨c,hc⟩ := mem_iUnion.mp hx
      exact disjoint_left.mp (aclX hρr (hne b c)) hb (hopen _ hc)
    · have hh := (i2b hρ hρr).symm.subset hz
      refine ⟨hh.1,?_⟩
      intro hx
      obtain ⟨b,hb⟩ := mem_iUnion.mp hx
      exact hh.2 (mem_iUnion.mpr ⟨bKv side b,hb⟩)
theorem acoW {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (side : Bool) :
    Qe (d0y r ρ side) := by
  rw [rzt hρ hρr]
  apply IsCompact.union
  · apply isCompact_iUnion
    intro b
    rw [← i15 hρ.le]
    exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (rxY r hρ _).continuousOn
  · apply isCompact_iUnion
    intro i
    rw [← krp r ρ i]
    exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (rx4 hρr i).continuousOn
theorem acoX {r ρ t : ℝ} (hρ : 0 < ρ) (ht : t ∈ I)
    (side b : Bool) : bEl r (bKv side b) (0,t) ∈
      bZa r ρ (bKv side b) := by
  apply (krm hρ.le _).subset
  exact ⟨(0,t),⟨⟨by linarith,by linarith⟩,ht⟩,rfl⟩
omit [T2Space X] in
theorem rxu
    (U : af0 e R W S T C D f₀ f₁)
    {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hr1 : r ≤ 1) (side : Bool) :
    Qe (U.map '' d0y r ρ side) ∧
      U.map '' d0y r ρ side =
        (⋃ b : Bool, U.map '' rE r ρ (bKv (!side) b)) ∪
          (⋃ i, U.map '' panel r ρ i) ∧
      ∀ b : Bool, Disjoint
        (a2n U r (bKv side b) '' ({0} ×ˢ I))
        (U.map '' d0y r ρ side) := by
  have hsub : d0y r ρ side ⊆ iG :=
    (fun _ hx => bHl hr1 (b3Q r hx.1))
  refine ⟨(acoW hρ hρr side).image_of_continuousOn
    (U.pl.continuousOn.mono hsub),?_,?_⟩
  · rw [rzt hρ hρr,image_union,image_iUnion,image_iUnion]
  · intro b
    apply disjoint_left.mpr
    rintro y ⟨⟨s,t⟩,⟨hs,ht⟩,hsy⟩ ⟨z,hz,hzy⟩
    change s = 0 at hs
    subst s
    have hcenter := acoX (r := r) hρ ht side b
    have gyZ : bEl r (bKv side b) (0,t) ∈
        rE r ρ (bKv side b) :=
      ⟨fyC r ρ _ hcenter.1,hcenter.2⟩
    have acoY : bEl r (bKv side b) (0,t) ∈ iG :=
      bHl hr1 (b3Q r (ejY hρ.le hρr.le _ gyZ))
    have hval := congrArg Subtype.val (U.embedding.injective
      (a₁ := ⟨_,acoY⟩) (a₂ := ⟨z,hsub hz⟩) (hsy.trans hzy.symm))
    change bEl r (bKv side b) (0,t) = z at hval
    exact hz.2 (mem_iUnion.mpr ⟨b,hval ▸ hcenter⟩)
omit [T2Space X] in
theorem acj3
    (U : af0 e R W S T C D f₀ f₁)
    {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hr1 : r ≤ 1) (side : Bool) :
    U.map '' d0y r ρ side =
      (U.map '' arn r) \ ⋃ b : Bool, U.map '' bZa r ρ (bKv side b) := by
  have ayS : arn r ⊆ iG := (b3Q r).trans (bHl hr1)
  have hinj : InjOn U.map iG := fun z hz w hw h => congrArg Subtype.val
    (U.embedding.injective (a₁ := ⟨z,hz⟩) (a₂ := ⟨w,hw⟩) h)
  have ho : (⋃ b : Bool, bZa r ρ (bKv side b)) ⊆ arn r := by
    apply iUnion_subset
    intro b
    exact (prod_mono (fyC r ρ _) subset_rfl).trans
      (ejY hρ.le hρr.le _)
  have h := (hinj.mono ayS).image_sdiff (t := ⋃ b : Bool,bZa r ρ (bKv side b))
  simpa only [inter_eq_right.mpr ho,image_iUnion,d0y] using h
end PoincareMT.aY.dO.Annuli.bsa
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bsa
open aht aht.aAr aqN aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qb X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
theorem acoZ
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qe R) (he : j3 e R)
    {r ρ w : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) (hr1 : r ≤ 1)
    (hw : 0 < w) (hwρ : w/ρ ≤ 1)
    {j : V2 → X} (P : uY e (R \ U.map '' akT r) j)
    (F : V2 × ℝ → X) (side : Bool)
    (hmark : ∀ z ∈ Rim, ∀ s ∈ J, P.map (z,s) = F (z,(w/ρ)*s))
    (amI : ∀ b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F (aCo b t,s) = aIW U r ρ 0 1 side b (s,t))
    (ahi : ∀ z ∈ Rim, ∀ s ∈ J,
      F (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t) :
    (U.map '' arn r) ∩ P.acw =
      ⋃ b : Bool, U.map '' bZa r (w/2) (b,if side then !b else b) := by
  have hwr : w/2 < r := by
    have h := (div_le_iff₀ hρ).mp hwρ
    linarith
  have u6 := krh P F U r side hρ hw hwρ hmark amI
  have hpoint (b : Bool) (t : ℝ) (ht : t ∈ I) (s : ℝ) (hs : s ∈ J) :
      P.map (aCo b t,s) =
        a2n U r (b,if side then !b else b) (w*(sign b*s),t) := by
    rw [← ndF]
    exact u6 b t ht s hs
  have aco0 (i : Bool × Bool) : bZa r (w/2) i ⊆ arn r :=
    (prod_mono (fyC r (w/2) i) Subset.rfl).trans
      (ejY (by linarith : 0 ≤ w/2) hwr.le i)
  ext x
  constructor
  · rintro ⟨kro,p,hp,rfl⟩
    have hs : p.2 ∈ J := ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
    have cW : P.map p ∈ frontier (R \ U.map '' akT r) := by
      rw [aht.af0.dvz U hR he (hρ.trans hρr) hr1]
      exact Or.inr kro
    have hprim := (P.proper p ⟨hp.1,hs⟩).mp cW
    have jg : (w/ρ)*p.2 ∈ J := by
      have ha : 0 < w/ρ := div_pos hw hρ
      constructor <;> nlinarith [hs.1,hs.2]
    have hF : F (p.1,(w/ρ)*p.2) ∈ U.map '' arn r := by
      rw [← hmark _ hprim _ hs]
      exact kro
    obtain ⟨b,t,ht,hpt⟩ := (ahi _ hprim _ jg).mp hF
    have hv : P.map p = a2n U r (b,if side then !b else b)
        (w*(sign b*p.2),t) := by
      rw [show p = (aCo b t,p.2) from Prod.ext hpt rfl]
      exact hpoint b t ht p.2 hs
    rw [hv]
    refine mem_iUnion.mpr ⟨b,bEl r (b,if side then !b else b) (w*(sign b*p.2),t),?_,rfl⟩
    apply (krm (by linarith : 0 ≤ w/2) _).subset
    refine ⟨(w*(sign b*p.2),t),⟨?_,ht⟩,rfl⟩
    cases b <;> simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul]
    all_goals constructor <;> nlinarith [hp.2.1,hp.2.2]
  · intro hx
    obtain ⟨b,z,hz,rfl⟩ := mem_iUnion.mp hx
    refine ⟨⟨z,aco0 _ hz,rfl⟩,?_⟩
    obtain ⟨q,hq,abR⟩ := (krm (by linarith : 0 ≤ w/2) _).symm.subset hz
    let s : ℝ := sign b*q.1/w
    have hs : s ∈ Ioo (-(1/2 : ℝ)) (1/2) := by
      change -(1/2 : ℝ) < sign b*q.1/w ∧ sign b*q.1/w < 1/2
      rw [lt_div_iff₀ hw,div_lt_iff₀ hw]
      cases b <;> simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul]
      all_goals constructor <;> linarith [hq.1.1,hq.1.2]
    have hsJ : s ∈ J := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hqeq : w*(sign b*s)=q.1 := by
      dsimp [s]
      cases b <;> simp [sign] <;> field_simp
    refine ⟨(aCo b q.2,s),⟨sphere_subset_closedBall (e5l b hq.2),hs⟩,?_⟩
    rw [hpoint b q.2 hq.2 s hsJ,hqeq]
    exact congrArg U.map abR
theorem i2k
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qe R) (he : j3 e R)
    {r w : ℝ} (hw : 0 < w) (hr1 : r ≤ 1)
    {j : Bool → V2 → X}
    (P : ∀ b, uY e (R \ U.map '' akT r) (j b))
    (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ)
    (hρ : ∀ b, 0 < ρ b) (hρr : ∀ b, ρ b < r) (hwρ : ∀ b, w/ρ b ≤ 1)
    (hmark : ∀ b, ∀ z ∈ Rim, ∀ s ∈ J,
      (P b).map (z,s) = F b (z,(w/ρ b)*s))
    (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F side (aCo b t,s) = aIW U r (ρ side) 0 1 side b (s,t))
    (ahi : ∀ side, ∀ z ∈ Rim, ∀ s ∈ J,
      F side (z,s) ∈ U.map '' arn r ↔ ∃ b : Bool, ∃ t ∈ I, z = aCo b t) :
    (U.map '' arn r) \ ((P false).acw ∪ (P true).acw) =
      ⋃ i : Bool × Bool, U.map '' panel r (w/2) i := by
  have j8 (side : Bool) := acoZ U hR he (hρ side) (hρr side) hr1
    hw (hwρ side) (P side) (F side) side (hmark side) (amI side) (ahi side)
  have a3i : (U.map '' arn r) ∩ ((P false).acw ∪ (P true).acw) =
      ⋃ i : Bool × Bool, U.map '' bZa r (w/2) i := by
    rw [inter_union_distrib_left,j8 false,j8 true]
    ext x
    simp only [mem_union,mem_iUnion,Prod.exists,Bool.exists_bool,Bool.false_eq_true,
      if_false,if_true,Bool.not_false,Bool.not_true]
    tauto
  have hwr : w/2 < r := by
    have h := (div_le_iff₀ (hρ false)).mp (hwρ false)
    linarith [hρr false]
  rw [← (rya U (by linarith : 0 < w/2) hwr hr1).2.1,
    ← a3i]
  ext x
  simp only [mem_sdiff,mem_inter_iff]
  tauto
end PoincareMT.aY.dO.Annuli.bsa
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bsa
open aht aht.aAr aqN aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "I" => Icc (0 : ℝ) 1
local notation "J" => Icc (-1 : ℝ) 1
local notation "Rect" => (I ×ˢ I : Set P2)
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qb X V3} {R Q W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X} {j₀ j₁ : V2 → X}
def aOc (U : af0 e R W S T C D f₀ f₁)
    (P₀ : uY e Q j₀) (P₁ : uY e Q j₁)
    (r w : ℝ) : Fin 8 → P2 → X :=
  ![cjw U r (w/2) (false,false) true,
    a8t P₁ (-1/2) ∘ cM6,
    cjw U r (w/2) (true,false) false,
    a8t P₀ (1/2) ∘ cM6,
    cjw U r (w/2) (false,true) false,
    a8t P₁ (1/2),
    cjw U r (w/2) (true,true) true,
    a8t P₀ (-1/2)]
theorem acoK
    (U : af0 e R W S T C D f₀ f₁)
    (P₀ : uY e Q j₀) (P₁ : uY e Q j₁)
    {r w : ℝ} (hw : 0 < w)
    (h₀ : ∀ b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      a8t P₀ s (if b then 0 else 1,t) =
        a2n U r (b,b) (w*(sign b*s),t))
    (h₁ : ∀ b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      a8t P₁ s (if b then 0 else 1,t) =
        a2n U r (b,!b) (w*(sign b*s),t)) :
    (∀ i j : Fin 8, i.val+1=j.val → ∀ t ∈ I,
      aOc U P₀ P₁ r w i (1,t) = aOc U P₀ P₁ r w j (0,t)) ∧
    ∀ t ∈ I, aOc U P₀ P₁ r w 7 (1,t) =
      aOc U P₀ P₁ r w 0 (0,t) := by
  have hn : max (0 : ℝ) (-(w/2)) = 0 := max_eq_left (by linarith)
  have hp : max (0 : ℝ) (w/2) = w/2 := max_eq_right (by linarith)
  have hns : max (0 : ℝ) (w*(-1/2)) = 0 := max_eq_left (by linarith)
  have hps : max (0 : ℝ) (w*(1/2)) = w*(1/2) := max_eq_right (by linarith)
  have aec : (-1/2 : ℝ) ∈ J := by norm_num
  have aeB : (1/2 : ℝ) ∈ J := by norm_num
  have edges (t : ℝ) (ht : t ∈ I) :=
    And.intro (And.intro (h₀ false t ht _ aec) (h₀ true t ht _ aec))
      (And.intro (And.intro (h₀ false t ht _ aeB) (h₀ true t ht _ aeB))
        (And.intro (And.intro (h₁ false t ht _ aec) (h₁ true t ht _ aec))
          (And.intro (h₁ false t ht _ aeB) (h₁ true t ht _ aeB))))
  constructor
  · intro i j hij t ht
    have hs := edges t ht
    fin_cases i <;> fin_cases j <;> norm_num at hij
    all_goals
      simp only [aOc,Matrix.cons_val_zero',Matrix.cons_val_succ',
        Function.comp_apply,ryA,sub_zero,sub_self]
      simp only [Bool.false_eq_true,if_false,if_true,Bool.not_false,Bool.not_true] at hs
      rcases hs with ⟨⟨h00,h01⟩,⟨⟨h02,h03⟩,⟨⟨h10,h11⟩,h12,h13⟩⟩⟩
      first | rw [h00] | rw [h01] | rw [h02] | rw [h03] |
        rw [h10] | rw [h11] | rw [h12] | rw [h13]
      simp only [cjw,Function.comp_apply,gZa,
        d0E,a2n,bEl,bpI,d0D,sign,
        Bool.false_eq_true,if_false,if_true]
      congr 1
      apply Prod.ext
      · apply Prod.ext <;> dsimp
        all_goals norm_num [mul_div_assoc,mul_neg,hn,hp,hns,hps]
        all_goals ring
        all_goals first | exact hw.le | rw [max_eq_left (by linarith)]
        all_goals ring
      · rfl
  · intro t ht
    have h00 := (edges t ht).1.1
    simp only [Bool.false_eq_true,if_false] at h00
    rw [show aOc U P₀ P₁ r w 7 (1,t) = a8t P₀ (-1/2) (1,t) from rfl,
      h00]
    simp only [aOc,Matrix.cons_val_zero,cjw,Function.comp_apply,
      gZa,d0E,a2n,bEl,bpI,
      d0D,sign,Bool.false_eq_true,if_false,if_true]
    congr 1
    apply Prod.ext
    · apply Prod.ext <;> dsimp
      all_goals norm_num [mul_div_assoc,mul_neg,hn,hp,hns,hps]
      all_goals ring
      all_goals first | exact hw.le | rw [max_eq_left (by linarith)]
      all_goals ring
    · rfl
theorem nd8
    (U : af0 e R W S T C D f₀ f₁)
    {j : Bool → V2 → X} (P : ∀ b, uY e Q (j b))
    (F : Bool → V2 × ℝ → X) (ρ : Bool → ℝ)
    {r w : ℝ} (hw : 0 < w) (hρ : ∀ b, 0 < ρ b) (hwρ : ∀ b, w/ρ b ≤ 1)
    (hmark : ∀ b, ∀ z ∈ sphere (0 : V2) 1, ∀ s ∈ J,
      (P b).map (z,s) = F b (z,(w/ρ b)*s))
    (amI : ∀ side b : Bool, ∀ t ∈ I, ∀ s ∈ J,
      F side (aCo b t,s) = aIW U r (ρ side) 0 1 side b (s,t)) :
    (∀ i k : Fin 8, i.val+1=k.val → ∀ t ∈ I,
      aOc U (P false) (P true) r w i (1,t) =
        aOc U (P false) (P true) r w k (0,t)) ∧
    ∀ t ∈ I, aOc U (P false) (P true) r w 7 (1,t) =
      aOc U (P false) (P true) r w 0 (0,t) := by
  apply acoK U (P false) (P true) hw
  · simpa only [Bool.false_eq_true,if_false] using
      krh (P false) (F false) U r false
        (hρ false) hw (hwρ false) (hmark false) (amI false)
  · simpa only [if_true] using
      krh (P true) (F true) U r true
        (hρ true) hw (hwρ true) (hmark true) (amI true)
end PoincareMT.aY.dO.Annuli.bsa
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
def eEL : Set P2 := Ioo (-1 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
def c57 (side : Bool) (z : P2 × ℝ) : C3 :=
  ((z.1.1, if side then -(z.1.1 + z.2) else z.1.1 + z.2), z.1.2)
theorem rxA (side : Bool) :
    Continuous (c57 side) := by
  have hx : Continuous (fun z : P2 × ℝ => z.1.1) := continuous_fst.comp continuous_fst
  have ht : Continuous (fun z : P2 × ℝ => z.1.2) := continuous_snd.comp continuous_fst
  cases side
  · exact (hx.prodMk (hx.add continuous_snd)).prodMk ht
  · exact (hx.prodMk (hx.add continuous_snd).neg).prodMk ht
theorem ackY (side : Bool) (z : P2 × ℝ) :
    cW1 side (c57 side z) = z.2 := by
  cases side <;> simp [cW1, c57]
def i16 (side : Bool) : Set (eEL × ℝ) :=
  (fun z => c57 side (z.1, z.2)) ⁻¹' interior iG
theorem ndK (side : Bool) : IsOpen (i16 side) :=
  isOpen_interior.preimage ((rxA side).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
theorem ndL (side : Bool) (p : eEL) :
    (p, (0 : ℝ)) ∈ i16 side := by
  change c57 side (p.val, 0) ∈ interior iG
  simp only [iG, interior_prod_eq, interior_Icc]
  cases side
  · simpa only [c57, Bool.false_eq_true, if_false, add_zero] using
      (show ((p.val.1, p.val.1), p.val.2) ∈
        (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1 from
        ⟨⟨p.property.1, p.property.1⟩, p.property.2⟩)
  · simp only [c57, if_true, add_zero]
    change ((p.val.1, -p.val.1), p.val.2) ∈
      (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1
    exact ⟨⟨p.property.1, by constructor <;> linarith [p.property.1.1, p.property.1.2]⟩,
      p.property.2⟩
theorem ackZ : IsPreconnected eEL :=
  ((convex_Ioo (-1 : ℝ) 1).prod (convex_Ioo (0 : ℝ) 1)).isPreconnected
variable {X ι : Type*} [Qa X]
  {e : ι → Qb X V3} {R W : Set X}
  {S T C D : Set P2} {f₀ f₁ : P2 → X}
def gdX (U : af0 e R W S T C D f₀ f₁)
    (side : Bool) (z : eEL × ℝ) : X :=
  U.map (c57 side (z.1, z.2))
theorem rxB
    (U : af0 e R W S T C D f₀ f₁) (side : Bool) :
    ContinuousOn (gdX U side) (i16 side) :=
  U.pl.continuousOn.comp
    (((rxA side).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).continuousOn)
    (fun _ hz => interior_subset hz)
theorem ack0
    (U : af0 e R W S T C D f₀ f₁) (side : Bool)
    (z : eEL × ℝ) (hz : z ∈ i16 side) :
    gdX U side z ∈
      (if side then f₁ '' T else f₀ '' S) \ frontier R ↔ z.2 = 0 := by
  have hzt : c57 side (z.1, z.2) ∈ iG := interior_subset hz
  have hnot : gdX U side z ∉ frontier R := by
    rw [gdX, U.brS _ hzt]
    exact not_or.mpr ⟨ne_of_gt z.1.property.2.1, ne_of_lt z.1.property.2.2⟩
  simp only [mem_sdiff, hnot, not_false_eq_true, and_true]
  change U.map (c57 side (z.1, z.2)) ∈
    (if side then f₁ '' T else f₀ '' S) ↔ z.2 = 0
  cases side
  · change U.map (c57 false (z.1, z.2)) ∈ f₀ '' S ↔ z.2 = 0
    rw [U.cVr _ hzt]
    change z.1.val.1 + z.2 = z.1.val.1 ↔ z.2 = 0
    simp
  · change U.map (c57 true (z.1, z.2)) ∈ f₁ '' T ↔ z.2 = 0
    rw [U.cVs _ hzt]
    change -(z.1.val.1 + z.2) = -z.1.val.1 ↔ z.2 = 0
    simp
theorem ack1
    {κ : Type*} (U : af0 e R W S T C D f₀ f₁) (side : Bool)
    (E : κ → Qb X C3)
    (hcover : ∀ x ∈ (if side then f₁ '' T else f₀ '' S) \ frontier R,
      ∃ i, x ∈ (E i).source)
    (hpair : ∀ i y, y ∈ (E i).source →
      (y ∈ (if side then f₁ '' T else f₀ '' S) \ frontier R ↔ (E i y).2 = 0))
    (lV : ∀ i j (x : ((if side then f₁ '' T else f₀ '' S) \ frontier R : Set X)),
      (x : X) ∈ (E i).source ∩ (E j).source →
        ∃ V : Set X, IsOpen V ∧ (x : X) ∈ V ∧
          EqOn (fun y => SignType.sign (E i y).2) (fun y => SignType.sign (E j y).2) V) :
    ∃ μ : SignType, μ ≠ 0 ∧ ∀ p : eEL,
      dib E (gdX U side) p μ := by
  obtain ⟨ν, hν, hn, acP⟩ := rxx
    (ndK side) (gdX U side)
    (rxB U side) (ndL side)
    (ack0 U side) E hcover hpair lV
  let : PreconnectedSpace eEL :=
    isPreconnected_iff_preconnectedSpace.mp ackZ
  let p : eEL := ⟨(0, 1 / 2), by norm_num [eEL]⟩
  exact ⟨ν p, hn p, fun q => (hν.apply_eq_of_preconnectedSpace q p) ▸ acP q⟩
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aef
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V3" => (Fin 3 → ℝ)
def fyB (side : Bool) : C3 ≃L[ℝ] C3 where
  toFun z := ((z.1.1, z.2), cW1 side z)
  invFun z := ((z.1.1, if side then -(z.2 + z.1.1) else z.2 + z.1.1), z.1.2)
  left_inv := by
    rintro ⟨⟨x, y⟩, t⟩
    cases side <;> simp [cW1]
  right_inv := by
    rintro ⟨⟨x, t⟩, n⟩
    cases side <;> simp [cW1]
  map_add' := by
    intro x y
    cases side <;> ext <;> simp [cW1] <;> ring
  map_smul' := by
    intro a x
    cases side <;> ext <;> simp [cW1, mul_sub]
  continuous_toFun := by
    cases side <;> simp only [cW1, Bool.false_eq_true, if_false, if_true] <;> fun_prop
  continuous_invFun := by
    cases side <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
theorem ack7
    {X ι : Type*} [Qa X]
    {e : ι → Qb X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁) (side : Bool) :
    ∃ Q : Qb X C3,
      Q.source = U.map '' interior iG ∧
      Q.target = fyB side '' interior iG ∧
      (∀ z ∈ interior iG, Q (U.map z) = ((z.1.1, z.2), cW1 side z)) ∧
      ∀ x ∈ Q.source, (Q x).2 = 0 ↔ x ∈ (if side then f₁ '' T else f₀ '' S) := by
  classical
  have hdim : Module.finrank ℝ C3 = Module.finrank ℝ V3 := by simp
  have himage : U.map '' interior iG = interior (U.map '' iG) := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact (U.pl.f6y hdim U.embedding ⟨z, interior_subset hz⟩).mpr hz
    · intro x hx
      obtain ⟨z, hz, rfl⟩ := interior_subset hx
      exact ⟨z, (U.pl.f6y hdim U.embedding ⟨z, hz⟩).mp hx, rfl⟩
  have hopen : IsOpen (U.map '' interior iG) := himage.symm ▸ isOpen_interior
  let f : interior iG → X := fun z => U.map z
  have hemb : IsEmbedding f := U.embedding.comp (IsEmbedding.inclusion interior_subset)
  have hrange : range f = U.map '' interior iG := by
    ext x
    simp only [f, mem_range, mem_image]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.property, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  have hpoint : ((0, 0), (1 / 2 : ℝ)) ∈ interior iG := by
    simp only [iG, interior_prod_eq, interior_Icc, mem_prod, mem_Ioo]
    norm_num
  let : Nonempty (interior iG) := ⟨⟨_, hpoint⟩⟩
  have rxG : IsOpenEmbedding f := ⟨hemb, hrange.symm ▸ hopen⟩
  let H := rxG.toOpenPartialHomeomorph f
  let inclusion := (⟨interior iG, isOpen_interior⟩ : TopologicalSpace.Opens C3).openPartialHomeomorphSubtypeCoe inferInstance
  let B := H.symm.trans inclusion
  have hBs : B.source = U.map '' interior iG := by
    simp [B, H, inclusion, hrange]
  have hBt : B.target = interior iG := by
    simp [B, H, inclusion]
  have fcB (z : C3) (hz : z ∈ interior iG) : B (U.map z) = z := by
    change (H.symm (f ⟨z, hz⟩) : C3) = z
    rw [rxG.toOpenPartialHomeomorph_left_inv]
  let Q := B.transHomeomorph (fyB side).toHomeomorph
  have hQs : Q.source = U.map '' interior iG := hBs
  have hQt : Q.target = fyB side '' interior iG := by
    change (fyB side).symm ⁻¹' B.target = _
    rw [hBt]
    ext z
    constructor
    · intro hz
      exact ⟨(fyB side).symm z, hz,
        (fyB side).apply_symm_apply z⟩
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
  have hvalue (z : C3) (hz : z ∈ interior iG) :
      Q (U.map z) = ((z.1.1, z.2), cW1 side z) := by
    change fyB side (B (U.map z)) = _
    rw [fcB z hz]
    rfl
  refine ⟨Q, hQs, hQt, hvalue, ?_⟩
  intro x hx
  obtain ⟨z, hz, rfl⟩ := hQs ▸ hx
  rw [hvalue z hz]
  cases side
  · simp only [Bool.false_eq_true, if_false, cW1]
    exact sub_eq_zero.trans (U.cVr z (interior_subset hz)).symm
  · simp only [if_true, cW1]
    rw [U.cVs z (interior_subset hz)]
    constructor <;> intro h <;> linarith
theorem rxF
    {X ι : Type*} [Qa X]
    {e : ι → Qb X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁) :
    Disjoint (U.map '' interior iG) (frontier R) := by
  apply disjoint_left.mpr
  rintro x ⟨z, hz, rfl⟩ hx
  have ht : z.2 ∈ Ioo (0 : ℝ) 1 := by
    simp only [iG, interior_prod_eq, interior_Icc, mem_prod] at hz
    exact hz.2
  rcases (U.brS z (interior_subset hz)).mp hx with h | h
  · exact (ne_of_gt ht.1) h
  · exact (ne_of_lt ht.2) h
theorem ack6
    {X ι : Type*} [Qa X]
    {e : ι → Qb X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁) (side : Bool) :
    ∃ Q : Qb X C3,
      Q.source = U.map '' interior iG ∧
      Q.target = fyB side '' interior iG ∧
      (∀ z ∈ interior iG, Q (U.map z) = ((z.1.1, z.2), cW1 side z)) ∧
      Disjoint Q.source (frontier R) ∧
      ∀ x ∈ Q.source, (Q x).2 = 0 ↔
        x ∈ (if side then f₁ '' T else f₀ '' S) \ frontier R := by
  obtain ⟨Q, hsource, htarget, hvalue, hpair⟩ := ack7 U side
  have hdis : Disjoint Q.source (frontier R) :=
    hsource.symm ▸ rxF U
  refine ⟨Q, hsource, htarget, hvalue, hdis, ?_⟩
  intro x hx
  have hnot : x ∉ frontier R := fun h => disjoint_left.mp hdis hx h
  simpa only [mem_sdiff, hnot, not_false_eq_true, and_true] using hpair x hx
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aht aht.aAr aef
local notation "P2" => (ℝ × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "E" => (V2 × ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "Rim" => sphere (0 : V2) 1
local notation "I" => Icc (-1 : ℝ) 1
local notation "J" => Icc (0 : ℝ) 1
local notation "Rect" => (J ×ˢ J : Set P2)
structure fyA {X ι : Type*} [Qa X]
    {e : ι → Qb X V3} {Q : Set X} {j : V2 → X}
    (P : uY e Q j) (F : P2 → X) (a : ℝ → V2) where
  width : ℝ
  positive : 0 < width
  small : width ≤ 1 / 2
  coordinates : P2 → E
  bno : fF coordinates (parameter width)
  injective : InjOn coordinates (parameter width)
  mapsTo : MapsTo coordinates (parameter width) (Rim ×ˢ Ioo (-(1 / 2 : ℝ)) (1 / 2))
  center : ∀ t ∈ J, coordinates (0,t) = (a t,0)
  physical : ∀ p ∈ parameter width, P.map (coordinates p) = F p
  zero_iff : ∀ p ∈ parameter width, (coordinates p).2 = 0 ↔ p.1=0
theorem acjZ
    {X ι : Type*} [Qa X] [T2Space X]
    {e : ι → Qb X V3} {R W : Set X}
    {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (U : af0 e R W S T C D f₀ f₁)
    (hR : Qe R) (he : j3 e R) {r δ t₀ t₁ : ℝ}
    (hδ : 0 < δ) (hδr : δ < r) (hr1 : r < 1)
    (horder : (t₀=0 ∧ t₁=1) ∨ (t₀=1 ∧ t₁=0)) (j : Bool) {k : P2 → X}
    (hk : e5 e k Rect) (hki : IsEmbedding (fun p : Rect => k p))
    (hkQ : MapsTo k Rect (R \ U.map '' akT r))
    (aRx : ∀ p ∈ Rect, k p ∈ frontier (R \ U.map '' akT r) ↔ p ∈ frontier Rect)
    (himage : k '' Rect = (if j then f₁ '' T else f₀ '' S) ∩ (R \ U.map '' akT r))
    (hleft : ∀ t ∈ J, k (0,t) = a2n U r (true,if j then false else true)
      (0,(1-t)*t₀+t*t₁))
    (hright : ∀ t ∈ J, k (1,t) = a2n U r (false,if j then true else false)
      (0,(1-t)*t₀+t*t₁)) :
    ∃ P : uY e (R \ U.map '' akT r) (k ∘ aBM.toRectangle),
      (∀ v : ℝ, 0 < v → v ≤ 1 →
        IsOpen ((Subtype.val : (R \ U.map '' akT r : Set X) → X) ⁻¹'
          (P.map '' (Disk ×ˢ Ioo (-v) v))) ∧
        IsOpen ((Subtype.val : frontier (R \ U.map '' akT r) → X) ⁻¹'
          (P.map '' (Rim ×ˢ Ioo (-v) v)))) ∧
      ∀ b : Bool, Nonempty (fyA P
        (aIW U r δ t₀ t₁ j b) (a2l b)) := by
  have hQ := aht.af0.i1Z U hR he (hδ.trans hδr) hr1
  have hQc := aht.af0.dKq U hR he (hδ.trans hδr) hr1.le
  obtain ⟨hj,hji,hjQ,hjp,_⟩ := aBM.rw8 hk hki hkQ aRx
  obtain ⟨P,_,hopen⟩ := f7m hQc hQ hj hji hjQ hjp
    isOpen_univ (subset_univ _)
  refine ⟨P,hopen,?_⟩
  intro b
  obtain ⟨hF,hFi,hFQ,_⟩ := krj U hR he hδ hδr hr1.le horder j b
  have awv : InjOn (aIW U r δ t₀ t₁ j b) (parameter 1) :=
    fun p hp q hq heq => congrArg Subtype.val (hFi.injective
      (a₁ := ⟨p,hp⟩) (a₂ := ⟨q,hq⟩) heq)
  obtain ⟨ε,inverse,hε,au7,_,_,_,hq,hqi,hqm,hcenter,aar,hzero⟩ :=
    ackc P hQ (hopen (1 / 2) (by norm_num) (by norm_num)).1
      hF awv hFQ (a2l b) (fun _ ht => i1Y ht)
      (fun t ht => acjt U j hleft hright b ht)
      (fun p hp => acjs U hR he hδ hδr hr1 horder j b himage hp)
  exact ⟨{
    width := ε
    positive := hε
    small := au7
    coordinates := inverse ∘ aIW U r δ t₀ t₁ j b
    bno := hq
    injective := hqi
    mapsTo := hqm
    center := hcenter
    physical := aar
    zero_iff := hzero }⟩
end PoincareMT.aY.dO.Annuli.aqN
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.aqN
open aht.aAr aef
local notation "V2" => (Fin 2 → ℝ)
local notation "Rim" => sphere (0 : V2) 1
def cdh (b : Bool) (z : V2) : ℝ :=
  (z 1 + max 0 (z 1 - sign b * z 0) - max 0 (-z 1 - sign b * z 0) + 1) / 2
def aEg (b : Bool) (t : ℝ) : V2 :=
  ![sign b * (1 - 2 * max 0 (-t) - 2 * max 0 (t-1)),
    2*t-1 + 2*max 0 (-t) - 2*max 0 (t-1)]
theorem abvZ (b : Bool) : Continuous (cdh b) := by
  unfold cdh
  fun_prop
theorem iWp (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    aEg b t = a2l b t := by
  simp [aEg,a2l,max_eq_left (neg_nonpos.mpr ht.1),
    max_eq_left (sub_nonpos.mpr ht.2)]
theorem kmb (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    cdh b (a2l b t) = t := by
  have h0 : 2*t-1-1 ≤ 0 := by linarith [ht.2]
  have h1 : -(2*t-1)-1 ≤ 0 := by linarith [ht.1]
  cases b <;> simp only [cdh,a2l,sign,Bool.false_eq_true,if_false,if_true,
    Matrix.cons_val_zero,Matrix.cons_val_one,one_mul,neg_one_mul,neg_neg]
  all_goals rw [max_eq_left h0,max_eq_left h1]; ring
private theorem rxn {z : V2} (hz : z ∈ Rim) :
    (-1 ≤ z 0 ∧ z 0 ≤ 1) ∧ (-1 ≤ z 1 ∧ z 1 ≤ 1) ∧
      (z 0 = -1 ∨ z 0 = 1 ∨ z 1 = -1 ∨ z 1 = 1) := by
  have hd := (aBM.rw7 z).mp (sphere_subset_closedBall hz)
  have hf := (aBM.toRectangle_rim_iff z).mpr hz
  rw [cji zero_le_one zero_le_one] at hf
  simp only [aBM.toRectangle_apply,mem_union,mem_prod,mem_singleton_iff] at hf
  refine ⟨hd.1,hd.2,?_⟩
  rcases hf with (h | h) | (h | h)
  · exact Or.inr (Or.inr (Or.inl (by linarith [h.2])))
  · exact Or.inr (Or.inr (Or.inr (by linarith [h.2])))
  · exact Or.inl (by linarith [h.1])
  · exact Or.inr (Or.inl (by linarith [h.1]))
set_option maxHeartbeats 800000 in
theorem kma (b : Bool) {z : V2} (hz : z ∈ Rim)
    (hs : 0 < sign b * z 0) : aEg b (cdh b z) = z := by
  obtain ⟨h0,h1,kH⟩ := rxn hz
  have hsign : sign b * sign b = 1 := by cases b <;> norm_num [sign]
  have hn : 0 < sign b * z 0 ∧ sign b * z 0 ≤ 1 := by
    refine ⟨hs,?_⟩
    cases b <;> simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul] <;>
      linarith [h0.1,h0.2]
  have bCC : sign b * z 0 = 1 ∨ z 1 = -1 ∨ z 1 = 1 := by
    rcases kH with h | h | h | h
    · cases b <;> simp_all [sign]
      all_goals linarith
    · cases b <;> simp_all [sign]
      all_goals linarith
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  cases b <;> simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul] at *
  all_goals
    funext i
    fin_cases i <;> dsimp [aEg,cdh,sign]
    all_goals
      rcases bCC with h | h | h
      all_goals
        simp only [max_def]
        split_ifs <;> linarith [hn.1,hn.2,h0.1,h0.2,h1.1,h1.2]
theorem e3S (b : Bool) {t : ℝ} (ht : t ∈ Ioo (-(1/2 : ℝ)) (3/2)) :
    aEg b t ∈ Rim ∧ 0 < sign b * aEg b t 0 := by
  have hlo : max 0 (-t) = if t ≤ 0 then -t else 0 := by
    split_ifs <;> simp_all
    all_goals linarith
  have hhi : max 0 (t-1) = if 1 ≤ t then t-1 else 0 := by
    split_ifs <;> simp_all
    all_goals linarith
  constructor
  · rw [← aBM.toRectangle_rim_iff,
      cji zero_le_one zero_le_one]
    simp only [aBM.toRectangle_apply,aEg,Matrix.cons_val_zero,
      Matrix.cons_val_one,hlo,hhi]
    by_cases h0 : t ≤ 0
    · have h1 : ¬ 1 ≤ t := by linarith
      simp only [if_pos h0,if_neg h1]
      apply Or.inl; apply Or.inl
      constructor
      · cases b <;> simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul]
        all_goals constructor <;> linarith [ht.1]
      · simp only [mem_singleton_iff]; ring
    · by_cases h1 : 1 ≤ t
      · simp only [if_neg h0,if_pos h1]
        apply Or.inl; apply Or.inr
        constructor
        · cases b <;> simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul]
          all_goals constructor <;> linarith [ht.2]
        · simp only [mem_singleton_iff]; ring
      · simp only [if_neg h0,if_neg h1,mul_zero,sub_zero,add_zero]
        cases b
        · apply Or.inr; apply Or.inr
          constructor
          · norm_num [sign]
          · constructor <;> linarith
        · apply Or.inr; apply Or.inl
          constructor
          · norm_num [sign]
          · constructor <;> linarith
  · simp only [aEg,Matrix.cons_val_zero,hlo,hhi]
    cases b <;> simp only [sign,Bool.false_eq_true,if_false,if_true,one_mul,neg_one_mul,neg_neg]
    all_goals split_ifs <;> linarith [ht.1,ht.2]
set_option maxHeartbeats 400000 in
theorem ree (b : Bool) {t : ℝ}
    (ht : t ∈ Ioo (-(1/2 : ℝ)) (3/2)) : cdh b (aEg b t) = t := by
  cases b <;> dsimp [cdh,aEg,sign]
  all_goals simp only [max_def]; split_ifs <;> linarith [ht.1,ht.2]
theorem m1a (b : Bool) {z : V2} (hz : z ∈ Rim)
    (hs : 0 < sign b * z 0) : cdh b z ∈ Ioo (-(1/2 : ℝ)) (3/2) := by
  obtain ⟨h0,h1,_⟩ := rxn hz
  cases b <;> dsimp [cdh,sign] at *
  all_goals simp only [max_def]; split_ifs <;> constructor <;> linarith [h0.1,h0.2,h1.1,h1.2]
theorem reo {E : Type*} [Qd E] [Qi ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} {f : E → V2}
    (hf : fF f S) (b : Bool) :
    fF (cdh b ∘ f) S := by
  let n := (sign b • (ContinuousLinearMap.proj (0 : Fin 2) : V2 →L[ℝ] ℝ)).toContinuousAffineMap
  let y := (ContinuousLinearMap.proj (1 : Fin 2) : V2 →L[ℝ] ℝ).toContinuousAffineMap
  have hn := hf.postcomp n
  have hy := hf.postcomp y
  have hny := hf.postcomp (-y)
  let A : ℝ →ᴬ[ℝ] ℝ := (1/2 : ℝ) •
    ((ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap + ContinuousAffineMap.const ℝ ℝ 1)
  convert ((hy.add (hy.sub hn).cdm).sub (hny.sub hn).cdm).postcomp A using 1
  ext x
  simp [cdh,n,y,A,div_eq_mul_inv,mul_comm]
  ring
theorem ren {E : Type*} [Qd E] [Qi ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} {f : E → ℝ}
    (hf : fF f S) (b : Bool) :
    fF (aEg b ∘ f) S := by
  let A : ℝ →ᴬ[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap
  let C : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ ℝ 1
  have hneg := (hf.postcomp (-A)).cdm
  have hpos := (hf.postcomp (A-C)).cdm
  let scale : ℝ →ᴬ[ℝ] ℝ := (2 : ℝ) • A
  have hn := ((hf.postcomp C).sub (hneg.postcomp scale)).sub (hpos.postcomp scale)
  have hy := ((hf.postcomp (scale-C)).add (hneg.postcomp scale)).sub (hpos.postcomp scale)
  have hpair := (hn.postcomp (sign b • A)).prod_mk hy
  convert hpair.postcomp
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearMap.toContinuousAffineMap using 1
  ext x i
  fin_cases i <;> simp [aEg,A,C,scale]
end PoincareMT.aY.dO.Annuli.aqN
end
end
section
attribute [local instance] Geometry.aaU.Step.t2 Geometry.aaU.Stage.topology Geometry.aaU.Step.topology Geometry.aaU.Stage.aa13 Geometry.aaU.Step.connected Geometry.aaU.Stage.t2 Geometry.aaU.Stage.mPU
noncomputable section
open Set Metric Geometry Topology
namespace PoincareMT.aY.dO.Annuli.bgt
local notation "P2" => (ℝ × ℝ)
local notation "C3" => (P2 × ℝ)
local notation "V2" => (Fin 2 → ℝ)
local notation "V3" => (Fin 3 → ℝ)
local notation "Disk" => closedBall (0 : V2) 1
local notation "I" => Icc (0 : ℝ) 1
local notation "H" => Icc (-(1/2 : ℝ)) (1/2)
local notation "Rect" => (I ×ˢ I : Set P2)
def bRo : Set P2 := I ×ˢ H
def nen : C3 →ᴬ[ℝ] C3 :=
  let a := (ContinuousLinearMap.fst ℝ ℝ ℝ).toContinuousAffineMap.comp
    (ContinuousLinearMap.fst ℝ P2 ℝ).toContinuousAffineMap
  let s := (ContinuousLinearMap.snd ℝ ℝ ℝ).toContinuousAffineMap.comp
    (ContinuousLinearMap.fst ℝ P2 ℝ).toContinuousAffineMap
  (a.prod (ContinuousLinearMap.snd ℝ P2 ℝ).toContinuousAffineMap).prod s
@[simp] theorem afBl (p : C3) : nen p = ((p.1.1,p.2),p.1.2) := rfl
def b8j (p : C3) : V2 × ℝ :=
  (aBM.bBz (p.1.1,p.2),p.1.2)
theorem rzb :
    fF b8j (bRo ×ˢ I) := by
  have hH := aa2 (by norm_num : -(1/2 : ℝ) < 1/2)
  have hH' := hH
  obtain ⟨_,_,_,_,_,_,⟨_,⟨K,hK,hKs,_⟩,_⟩,_⟩ := hH'
  have hid : fF (id : ℝ → ℝ) H :=
    ⟨K,hK,hKs,K.wY (ContinuousAffineMap.id ℝ ℝ)⟩
  have hprod := aBM.i1V.prodMap hid
  have hball := ((aa2 (by norm_num : (0 : ℝ) < 1)).prod hH).prod
    (aa2 (by norm_num : (0 : ℝ) < 1))
  obtain ⟨_,_,_,_,_,_,⟨_,⟨L,hL,hLs,_⟩,_⟩,_⟩ := hball
  have hswap : fF nen (bRo ×ˢ I) :=
    ⟨L,hL,hLs,L.wY nen⟩
  exact hprod.comp hswap (fun p hp => ⟨⟨hp.1.1,hp.2⟩,hp.1.2⟩)
theorem krM : BijOn b8j (bRo ×ˢ I) (Disk ×ˢ H) := by
  have hmem (p : C3) (hp : p ∈ bRo ×ˢ I) : b8j p ∈ Disk ×ˢ H := by
    refine ⟨(aBM.toRectangle_mem_iff _).mp ?_,hp.1.2⟩
    simpa only [b8j,aBM.toRectangle_fromRectangle] using
      (show (p.1.1,p.2) ∈ Rect from ⟨hp.1.1,hp.2⟩)
  refine ⟨hmem,?_,?_⟩
  · intro p hp q hq h
    have ha := congrArg (fun z : V2 × ℝ => aBM.toRectangle z.1) h
    have hs := congrArg Prod.snd h
    simp only [b8j,aBM.toRectangle_fromRectangle] at ha hs
    have hx := congrArg (fun z : P2 => z.1) ha
    have ht := congrArg (fun z : P2 => z.2) ha
    exact Prod.ext (Prod.ext hx hs) ht
  · rintro ⟨z,s⟩ ⟨hz,hs⟩
    have ht := aBM.toRectangle_bijOn.1 hz
    exact ⟨(((aBM.toRectangle z).1,s),(aBM.toRectangle z).2),
      ⟨⟨ht.1,hs⟩,ht.2⟩,by
        change (aBM.bBz (aBM.toRectangle z),s) = (z,s)
        rw [aBM.krd]⟩
variable {X ι : Type*} [Qa X] [T2Space X]
  {e : ι → Qb X V3} {Q : Set X} {j : V2 → X}
def a40 (P : uY e Q j) : C3 → X := P.map ∘ b8j
theorem cW2 (P : uY e Q j) :
    e5 e (a40 P) (bRo ×ˢ I) ∧
      IsEmbedding (fun p : bRo ×ˢ I => a40 P p) ∧
      MapsTo (a40 P) (bRo ×ˢ I) Q ∧
      a40 P '' (bRo ×ˢ I) = P.wR := by
  have hmap : MapsTo b8j (bRo ×ˢ I) (Disk ×ˢ Icc (-1 : ℝ) 1) := by
    intro p hp
    have h := krM.1 hp
    exact ⟨h.1,by linarith [h.2.1],by linarith [h.2.2]⟩
  have hF := rzb
  obtain ⟨K,hK,hKs,_⟩ := hF
  have hPL : e5 e (a40 P) (bRo ×ˢ I) :=
    hKs ▸ P.polyhedral.afH K hK
      (hKs.symm ▸ rzb) (fun p hp => hmap (hKs.subset hp))
  have hinj : InjOn (a40 P) (bRo ×ˢ I) := fun _ hp _ hq h =>
    krM.2.1 hp hq (P.injective (hmap hp) (hmap hq) h)
  let : CompactSpace (bRo ×ˢ I) :=
    isCompact_iff_compactSpace.mp ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
  refine ⟨hPL,(hPL.continuousOn.domRestrict.isClosedEmbedding
    (fun p q h => Subtype.ext (hinj p.property q.property h))).isEmbedding,
    fun p hp => P.inside (hmap hp),?_⟩
  change (P.map ∘ b8j) '' _ = _
  rw [image_comp,krM.image_eq]
  rfl
omit [T2Space X] in
theorem i2i (P : uY e Q j) (b : Bool) (s t : ℝ) :
    a40 P ((if b then 0 else 1,s),t) = P.map (aCo b t,s) := by
  exact ndF P s b t
theorem acn1 (P : uY e Q j)
    {p : P2} (hp : p ∈ bRo) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    a40 P (p,t) ∈ frontier Q := by
  have htI : t ∈ I := by rcases ht with rfl|rfl <;> norm_num
  have hs : p.2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩
  have cW : (p.1,t) ∈ frontier Rect := by
    rw [frontier_prod_eq,isClosed_Icc.closure_eq,frontier_Icc zero_le_one]
    exact Or.inl ⟨hp.1,by simpa only [mem_insert_iff,mem_singleton_iff] using ht⟩
  exact ((ej1 P hs).2.2.2.2 (p.1,t) ⟨hp.1,htI⟩).mpr cW
omit [T2Space X] in
theorem acmH
    {R W : Set X} {S T C D : Set P2} {f₀ f₁ : P2 → X}
    (P : uY e Q j) (F : V2 × ℝ → X)
    (U : af0 e R W S T C D f₀ f₁)
    (r : ℝ) (side : Bool) {ρ w : ℝ} (hρ : 0 < ρ) (hw : 0 < w)
    (hwρ : w/ρ ≤ 1)
    (hmark : ∀ z ∈ sphere (0 : V2) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
      P.map (z,s) = F (z,(w/ρ)*s))
    (amI : ∀ b : Bool, ∀ t ∈ I, ∀ s ∈ Icc (-1 : ℝ) 1,
      F (aCo b t,s) = aqN.aIW U r ρ 0 1 side b (s,t)) :
    ∀ b : Bool, ∀ t ∈ I, ∀ s ∈ H,
      a40 P ((if b then 0 else 1,s),t) =
        aht.aAr.a2n U r (b,if side then !b else b)
          (w*(aht.aAr.sign b*s),t) := by
  intro b t ht s hs
  exact krh P F U r side hρ hw hwρ hmark amI b t ht s
    ⟨by linarith [hs.1],by linarith [hs.2]⟩
end PoincareMT.aY.dO.Annuli.bgt
end
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set
open scoped Manifold ContDiff Bundle Topology
universe u
namespace PoincareMT.M38
theorem aahF
    (N : aKf.{u}) (F : kW.{u})
    (hF : ayj F) (T : ℝ) (hT : T ∈ F.lG)
    [IsEmpty (F.slice T).carrier]
    (hepsilon : 2 * F.parameters.epsilon ≤ N.l8) :
    Nonempty (iGG F T hT) := by
  obtain ⟨t, _, _, kbs, adh⟩ :=
    aahw F hF T hT
  have ae8 (y : (F.slice t.1).carrier) :
      ajR F t.1 y F.parameters.epsilon F.parameters.C := by
    simpa only [Diffeomorph.apply_symm_apply] using
      adh (((F.aPe T hT).abr t).symm y)
  let : CompactSpace (F.slice t.1).carrier := isCompact_univ_iff.mp kbs
  obtain ⟨n, D, hc, hn, hs, ⟨S⟩⟩ :=
    mAK (F.slice t.1) kbs
      (fun x => qIc N F t.1 x
        isClosed_connectedComponent.isCompact (fun y _ => ae8 y)
        (aBZ N F hepsilon))
  exact ⟨aafG F T hT t D hc hn hs S⟩
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
theorem z8H
    {Q : Type*} (q : e8 → Q)
    (bWy : ∀ n : ℤ, ∀ p, q (cUK n p) = q p)
    (D : e8 ≃ₜ e8) (a : e8) :
    Qe (closure (connectedComponentIn
      (q ⁻¹' (range (fun z : aZ => q (D (z, 0))))ᶜ) a)) := by
  let : Ql aZ := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (E := cZ)
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ zero_le_one)
  apply qEC (Homeomorph.refl e8) D
    Prod.snd isProperMap_snd_of_compactSpace (fun _ => rfl)
    cUK (fun _ _ => rfl) isPreconnected_connectedComponentIn
  intro n
  apply disjoint_left.mpr
  rintro y hy ⟨z, rfl⟩
  have hout := connectedComponentIn_subset
    (q ⁻¹' (range (fun z : aZ => q (D (z, 0))))ᶜ) a hy
  exact hout ⟨z, (bWy n (D (z, 0))).symm⟩
theorem z8I
    {Q : l5.{u}}
    (q : e8 → Q.carrier)
    (hq : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ q)
    (bTD : Function.Surjective q)
    (hfibers : ∀ x y, q x = q y ↔
      ∃ n : ℤ, x = cUK n y ∨ x = bYs n y)
    (D : e8 ≃ₜ e8)
    {K : Set Q.carrier} (hK : IsConnected K)
    (kO : Disjoint K (range (fun z : aZ => q (D (z, 0))))) :
    (∃ e : PartialDiffeomorph (𝓡 3) (𝓡 3) Q.carrier aqG.{u}.carrier ∞,
      K ⊆ e.source) ∨
    (∃ (a : e8) (n : ℤ),
      let C := connectedComponentIn
        (q ⁻¹' (range (fun z : aZ => q (D (z, 0))))ᶜ) a
      bYs n '' C = C ∧
        ∃ e : PartialDiffeomorph (𝓡 3) (𝓡 3) Q.carrier aTR.{u}.carrier ∞,
          e.source = q '' C ∧ K ⊆ e.source ∧
          ∀ p ∈ C, e (q p) = coz
            (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)))
            (dHq n p)) := by
  let : LocallyConnectedSpace aZ :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) aZ
  let U := (range (fun z : aZ => q (D (z, 0))))ᶜ
  obtain ⟨b, hb⟩ := hK.nonempty
  obtain ⟨a, ha⟩ := bTD b
  let : Nonempty e8 := ⟨a⟩
  have hU : IsOpen U := (isCompact_range
    (hq.contMDiff.continuous.comp (D.continuous.comp
      (continuous_id.prodMk continuous_const)))).isClosed.isOpen_compl
  have hKU : K ⊆ U := disjoint_left.mp kO
  have hKa : q a ∈ K := ha.symm ▸ hb
  let C := connectedComponentIn (q ⁻¹' U) a
  have hcompact : IsCompact (closure C) := z8H q
    (fun n p => (hfibers _ _).mpr ⟨n, Or.inl rfl⟩) D a
  rcases z8F q hfibers U a hcompact with hinj | ⟨n, hn, z8J⟩
  · left
    have hKC : K ⊆ q '' C := mz0 q
      hq.contMDiff.continuous hq.isLocalHomeomorph.isOpenMap hU (hKU hKa)
      hcompact hK.isPreconnected hKU hKa
    obtain ⟨d, _, hdt, _⟩ := mz1 q hq
      (hU.preimage hq.contMDiff.continuous).connectedComponentIn hinj
    obtain ⟨s, hss, hs, hsi⟩ := qFu
      dW1.{u} gPB
    let s' : PartialDiffeomorph (𝓡 3) (𝓡 3) dW1.{u}.carrier aqG.{u}.carrier ∞ := {
      toPartialEquiv := s.toPartialEquiv
      open_source := s.open_source
      open_target := s.open_target
      contMDiffOn_toFun := hs
      contMDiffOn_invFun := hsi }
    let c := gPB.toPartialDiffeomorph.trans s'
    have hcs : c.source = univ := by
      change univ ∩ gPB ⁻¹' s.source = univ
      rw [hss, preimage_univ, inter_self]
    refine ⟨d.symm.trans c, ?_⟩
    intro y hy
    refine ⟨hdt.symm ▸ hKC hy, ?_⟩
    change d.symm y ∈ c.source
    rw [hcs]
    exact mem_univ _
  · right
    obtain ⟨e, hes, hKe, he⟩ := z8K q hq
      (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4))) n hU a
      hK.isPreconnected hKU hKa hcompact z8J
    exact ⟨a, n, hn, e, hes, hKe, he⟩
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Filter Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable {A : l5.{u}} (C : bhy A.carrier)
  (f g : e8 → A.carrier)
noncomputable def ciB (p : e8) : A.carrier :=
  if p.2 < 1 then f p else if p.2 = 1 then C.collar (p.1, 0)
  else if p.2 < 3 then g (p.1, 2 - p.2)
  else if p.2 = 3 then C.collar (-p.1, 0) else f (p.1, p.2 - 4)
theorem iLr {p : e8} (hp : p.2 < 1) :
    ciB C f g p = f p := by simp only [ciB, if_pos hp]
theorem mBh (z : aZ) :
    ciB C f g (z, 1) = C.collar (z, 0) := by
  simp only [ciB, lt_self_iff_false, if_false, if_true]
theorem iLt {p : e8} (hp : p.2 ∈ Ioo (1 : ℝ) 3) :
    ciB C f g p = g (p.1, 2 - p.2) := by
  simp only [ciB, if_neg (not_lt.mpr hp.1.le),
    if_neg (ne_of_gt hp.1), if_pos hp.2]
theorem mBp (z : aZ) :
    ciB C f g (z, 3) = C.collar (-z, 0) := by
  norm_num [ciB]
theorem iLs {p : e8} (hp : 3 < p.2) :
    ciB C f g p = f (p.1, p.2 - 4) := by
  simp only [ciB, if_neg (show ¬p.2 < 1 by linarith),
    if_neg (show p.2 ≠ 1 by linarith), if_neg (not_lt.mpr hp.le), if_neg (ne_of_gt hp)]
variable {r : ℝ} (hr : 0 < r) (azm : r < 1 / 32)
  (hf : ∀ (z : aZ) (t : ℝ), t ∈ Ioo (1 - r) 1 →
    f (z, t) = C.collar (z, 2 * (t - 1)))
  (hg : ∀ (z : aZ) (t : ℝ), t ∈ Ioo (1 - r) 1 →
    g (z, t) = C.collar (z, 2 * (1 - t)))
include azm hf hg in
theorem qIw (z : aZ) {t : ℝ}
    (ht : t ∈ Ioo (1 - r) (1 + r)) :
    ciB C f g (z, t) = C.collar (z, 2 * (t - 1)) := by
  rcases lt_trichotomy t 1 with ht₁ | ht₁ | ht₁
  · rw [iLr C f g ht₁, hf z t ⟨ht.1, ht₁⟩]
  · subst t
    rw [mBh]
    norm_num
  · rw [iLt C f g ⟨ht₁, by linarith [ht.2]⟩,
      hg z (2 - t) ⟨by linarith [ht.2], by linarith⟩]
    congr 2
    ring
include azm hf hg in
theorem aaeP
    (hfr : ∀ p, f (-p.1, -p.2) = f p) (hgr : ∀ p, g (-p.1, -p.2) = g p)
    (z : aZ) {t : ℝ} (ht : t ∈ Ioo (3 - r) (3 + r)) :
    ciB C f g (z, t) = C.collar (-z, 2 * (3 - t)) := by
  rcases lt_trichotomy t 3 with ht₃ | ht₃ | ht₃
  · rw [iLt C f g ⟨by linarith [ht.1], ht₃⟩,
      ← hgr (z, 2 - t)]
    change g (-z, -(2 - t)) = _
    rw [hg (-z) (-(2 - t)) ⟨by linarith [ht.1], by linarith⟩]
    congr 2
    ring
  · subst t
    rw [mBp]
    norm_num
  · rw [iLs C f g ht₃, ← hfr (z, t - 4)]
    change f (-z, -(t - 4)) = _
    rw [hf (-z) (-(t - 4)) ⟨by linarith [ht.2], by linarith⟩]
    congr 2
    ring
noncomputable def f5f (a b : ℝ) (ha : a ≠ 0) :
    Qm ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      e8 e8 ∞ where
  toFun p := (p.1, a * p.2 + b)
  invFun p := (p.1, (p.2 - b) / a)
  left_inv p := by
    apply Prod.ext
    · rfl
    · change (a * p.2 + b - b) / a = p.2
      field_simp
      ring
  right_inv p := by
    apply Prod.ext
    · rfl
    · change a * ((p.2 - b) / a) + b = p.2
      field_simp
      ring
  contMDiff_toFun := contMDiff_fst.prodMk
    (((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.comp contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk
    (((contDiff_id.sub contDiff_const).div_const a).contMDiff.comp contMDiff_snd)
private instance cDL : Fact (Module.finrank ℝ cZ = 2 + 1) := ⟨by simp⟩
noncomputable def aaeQ :
    Qm ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      e8 e8 ∞ where
  toFun p := (-p.1, p.2)
  invFun p := (-p.1, p.2)
  left_inv _p := by simp
  right_inv _p := by simp
  contMDiff_toFun := (contMDiff_neg_sphere.comp contMDiff_fst).prodMk contMDiff_snd
  contMDiff_invFun := (contMDiff_neg_sphere.comp contMDiff_fst).prodMk contMDiff_snd
include hr azm hf hg in
theorem aaef
    (hfl : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f
      (univ ×ˢ Ioo (-1 : ℝ) 1))
    (hgl : IsLocalDiffeomorphOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ g
      (univ ×ˢ Ioo (-1 : ℝ) 1))
    (hfr : ∀ p, f (-p.1, -p.2) = f p) (hgr : ∀ p, g (-p.1, -p.2) = g p)
    (p : e8) (hp : p.2 ∈ Icc (0 : ℝ) 4) :
    IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      (ciB C f g) p := by
  rcases lt_trichotomy p.2 1 with ht | ht | ht
  · apply (hfl ⟨p, ⟨mem_univ _, by constructor <;> linarith [hp.1]⟩⟩).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds ht] with x hx
    exact iLr C f g hx
  · let D := f5f 2 (-2) (by norm_num)
    have hD : D p ∈ univ ×ˢ Ioo (-1 : ℝ) 1 := by
      change p.1 ∈ univ ∧ 2 * p.2 + -2 ∈ Ioo (-1 : ℝ) 1
      rw [ht]
      norm_num
    apply ((D.isLocalDiffeomorph p).comp (𝓡 3) A.carrier
      (C.dSY ⟨D p, hD⟩)).congr_of_eventuallyEq
    filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds
      (show p.2 ∈ Ioo (1 - r) (1 + r) by rw [ht]; constructor <;> linarith)] with x hx
    change ciB C f g x = C.collar (x.1, 2 * x.2 + -2)
    rw [qIw C f g azm hf hg x.1 hx]
    congr 2
    ring
  · rcases lt_trichotomy p.2 3 with ht₃ | ht₃ | ht₃
    · let D := f5f (-1) 2 (by norm_num)
      have hD : D p ∈ univ ×ˢ Ioo (-1 : ℝ) 1 := by
        change p.1 ∈ univ ∧ -1 * p.2 + 2 ∈ Ioo (-1 : ℝ) 1
        exact ⟨mem_univ _, by constructor <;> linarith⟩
      apply ((D.isLocalDiffeomorph p).comp (𝓡 3) A.carrier
        (hgl ⟨D p, hD⟩)).congr_of_eventuallyEq
      filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds
        (show p.2 ∈ Ioo (1 : ℝ) 3 from ⟨ht, ht₃⟩)] with x hx
      change ciB C f g x = g (x.1, -1 * x.2 + 2)
      rw [iLt C f g hx]
      congr 2
      ring
    · let D := aaeQ.trans (f5f (-2) 6 (by norm_num))
      have hD : D p ∈ univ ×ˢ Ioo (-1 : ℝ) 1 := by
        change -p.1 ∈ univ ∧ -2 * p.2 + 6 ∈ Ioo (-1 : ℝ) 1
        rw [ht₃]
        norm_num
      apply ((D.isLocalDiffeomorph p).comp (𝓡 3) A.carrier
        (C.dSY ⟨D p, hD⟩)).congr_of_eventuallyEq
      filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds
        (show p.2 ∈ Ioo (3 - r) (3 + r) by rw [ht₃]; constructor <;> linarith)] with x hx
      change ciB C f g x = C.collar (-x.1, -2 * x.2 + 6)
      rw [aaeP C f g azm hf hg hfr hgr x.1 hx]
      congr 2
      ring
    · let D := f5f 1 (-4) (by norm_num)
      have hD : D p ∈ univ ×ˢ Ioo (-1 : ℝ) 1 := by
        change p.1 ∈ univ ∧ 1 * p.2 + -4 ∈ Ioo (-1 : ℝ) 1
        exact ⟨mem_univ _, by constructor <;> linarith [hp.2]⟩
      apply ((D.isLocalDiffeomorph p).comp (𝓡 3) A.carrier
        (hfl ⟨D p, hD⟩)).congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds ht₃] with x hx
      change ciB C f g x = f (x.1, 1 * x.2 + -4)
      rw [iLs C f g hx]
      congr 2
      ring
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.Proofs.wI.l9z.compact PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5 PoincareMT.Proofs.wI.l9z.topology
set_option backward.isDefEq.respectTransparency false
open Set Poincare.Geometry.Riemannian.akh
open scoped Manifold ContDiff Topology
universe u
namespace PoincareMT.M38
theorem aaf4
    (Q : l5.{u}) (S : a4J Q)
    (f : aZ → Q.carrier)
    (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
    (p : Q.carrier) (hp : p ∉ range f) :
    ∃ B : ahm Q, frontier B.closedBall = range f := by
  classical
  let : CompactSpace Q.carrier := ⟨S.compact⟩
  let : Ql Q.carrier := connectedSpace_iff_univ.mpr S.connected
  obtain ⟨c, hc, hsec⟩ := S.round
  let g := ac3 S.metric c hc
  let D := asA S.metric S.connection c hc
  have hg : ∀ x (v w : Qk (𝓡 3) x),
      g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 ≠ 0 →
      g.abj.oH x v w = 1 := by
    intro x v w acN
    have bon : S.metric.inner x v v * S.metric.inner x w w -
        (S.metric.inner x v w) ^ 2 ≠ 0 := by
      intro h
      apply acN
      change (ac3 S.metric c hc).inner x v v *
        (ac3 S.metric c hc).inner x w w -
        ((ac3 S.metric c hc).inner x v w) ^ 2 = 0
      simp only [a0l]
      calc
        _ = c ^ 2 * (S.metric.inner x v v * S.metric.inner x w w -
          (S.metric.inner x v w) ^ 2) := by ring
        _ = 0 := by rw [h, mul_zero]
    have heq : g.abj.oH x v w = D.oH x v w := by
      simp only [aO.oH, g.abj.eO5 D]
      rfl
    rw [heq, cN6,
      S.connection.cOk x c (hsec x) v w bon,
      inv_mul_cancel₀ hc.ne']
  obtain ⟨q, _, hsurj, hq, d7⟩ := g7E g hg
  let : Finite (b80 q) := jfJ q hq
  apply aaaA Q q hq hsurj
    (fun a : b80 q => av0 a.val) (fun _ _ => rfl)
    (g7C q) (g7D q hq) ?_ f hf p hp
  intro y z hyz
  obtain ⟨a, ha⟩ := (jfK g q hq d7 y z).mp hyz
  exact ⟨a, ha.symm⟩
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Topology
open scoped Manifold ContDiff
namespace PoincareMT.M38
theorem aacV
    (Q : l5) [CompactSpace Q.carrier] (B : aYj Q)
    (c : OpenPartialHomeomorph e8 Q.carrier)
    (hc : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c c.source)
    (hci : ContMDiffOn (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ c.symm c.target)
    {δ : ℝ} (hδ : 0 < δ) (hsource : univ ×ˢ Ioo (-δ) δ ⊆ c.source) :
    (∃ D : ahm Q,
      frontier D.closedBall = range (fun z : aZ => c (z, 0))) ∨
    (let A := c4g Q B.projection B.a12
      ∃ η : ℝ, 0 < η ∧ η < δ ∧
        ∃ D : Diffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
            e8 A.carrier ∞,
          ∀ p, |p.2| < η →
            dsK Q B.projection B.a12 (D p) = c p) := by
  let A := c4g Q B.projection B.a12
  let : AddAction ℤ A.carrier := inferInstanceAs (AddAction ℤ (a03 B.projection))
  obtain ⟨D, _⟩ := mA5 Q B
  exact qEQ D
    (dsK Q B.projection B.a12)
    (gPO Q B.projection B.a12)
    (IsAddQuotientCoveringMap.toMultiplicative
      (dsK Q B.projection B.a12) ℤ
      (a03.qFw
        B.projection B.cSw)) c hc hci hδ hsource
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
local notation "CylModel" => ModelWithCorners.prod (𝓡 2) 𝓘(ℝ, ℝ)
theorem aaaw
    {ι : Type*} [Finite ι] {U : Set aqG.{u}.carrier}
    (hU : IsOpen U) (hconnected : IsConnected U)
    (f : ι → aZ → aqG.{u}.carrier)
    (hf : ∀ i, Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ (f i))
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (range (f i)) (range (f j)))
    (afW : frontier U = ⋃ i, range (f i))
    (c : ι → Qb e8 aqG.{u}.carrier)
    (hc : ∀ i, Qo CylModel (𝓡 3) ∞ (c i) (c i).source)
    (hci : ∀ i, Qo (𝓡 3) CylModel ∞ (c i).symm (c i).target)
    (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i)
    (hsource : ∀ i, univ ×ˢ Ioo (-δ i) (δ i) ⊆ (c i).source)
    (hzero : ∀ i z, c i (z, 0) = f i z)
    (mo : ∀ i (z : aZ) (s : ℝ), 0 < s → s < δ i →
      c i (z, s) ∈ U) :
    ∃ B : ι → ahm aqG.{u}, ∃ r : ι → ℝ,
      (∀ i, 0 < r i ∧ r i < 1 / 2) ∧
      (∀ i, frontier (B i).closedBall = range (f i)) ∧
      (∀ i j, i ≠ j → Disjoint (B i).closedBall (B j).closedBall) ∧
      U = (⋃ i, (B i).closedBall)ᶜ ∧
      ∀ i (z : aZ) (s : ℝ), |s| < r i →
        (B i).map ((1 + s) • z.val) = c i (z, s) := by
  obtain ⟨B, aCk, f4W, hUB⟩ :=
    aaaz hU hconnected f hf hdisjoint afW
  have hzero' (i) : c i '' (univ ×ˢ ({0} : Set ℝ)) = frontier (B i).closedBall := by
    rw [aCk]
    ext y
    constructor
    · rintro ⟨⟨z, s⟩, ⟨_, hs⟩, rfl⟩
      have hs0 : s = 0 := hs
      subst s
      exact ⟨z, (hzero i z).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(z, 0), by simp, hzero i z⟩
  obtain ⟨D, r, hr, hDB, iKX, hUD, hmatch⟩ :=
    kam B f4W hUB c hc hci δ hδ hsource hzero' mo
  exact ⟨D, r, hr, fun i => by rw [hDB, aCk], iKX, hUD, hmatch⟩
end PoincareMT.M38
end
section
attribute [local instance] PoincareMT.dVv.measurableSpace PoincareMT.ald.l6 PoincareMT.aFQ.aaw PoincareMT.aFQ.p9 PoincareMT.ald.w5 PoincareMT.dVv.borelSpace PoincareMT.ald.aaG PoincareMT.aFQ.aaq PoincareMT.dVv.isManifold PoincareMT.dVv.chartedSpace PoincareMT.dVv.topologicalSpace PoincareMT.ald.p9 PoincareMT.aFQ.w5
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped Manifold ContDiff
universe u
namespace PoincareMT.M38
variable (F : kW.{u}) (T : ℝ) (hT : T ∈ F.lG)
  [Nonempty (F.slice T).carrier] (P : ∀ i, auV F T hT i)
theorem qHl
    (N : aKf.{u}) (hF : ayj F)
    (hepsilon : F.parameters.epsilon ≤ N.l8) :
    ∀ x : azS F T hT,
      (∀ i, ConnectedComponents.mk (P i).bDM ≠ ConnectedComponents.mk x) →
      ∃ n : ℕ, ∃ D : Fin n → l5.{u},
        (∀ j, Qe (univ : Set (D j).carrier)) ∧
        (∀ j, IsConnected (univ : Set (D j).carrier)) ∧
        (∀ j, Nonempty (aYj (D j)) ∨
          Nonempty (a4J (D j))) ∧
        Nonempty (aAG D
          (av7 (aN6 F T hT P)
            (azT F T hT P x))) := by
  obtain ⟨t, _, _, kbs, adh⟩ := qGv F hF T hT
  let : CompactSpace (F.slice t.val).carrier := isCompact_univ_iff.mp kbs
  intro x c4m
  let d := (aai1 F T hT P x c4m).symm.trans
    (qG4 ((F.event T hT).abr t) x.val)
  have ae8 (y : (F.slice t.val).carrier)
      (hy : y ∈ connectedComponent ((F.event T hT).abr t x.val)) :
      ajR F t.val y F.parameters.epsilon F.parameters.C := by
    have jMd : ((F.event T hT).abr t).symm y ∈ connectedComponent x.val :=
      ((qG4 ((F.event T hT).abr t) x.val).symm ⟨y, hy⟩).property
    rw [← qKA F T hT P x c4m] at jMd
    have hnot := connectedComponentIn_subset (F.event T hT).acuᶜ x.val jMd
    simpa only [Diffeomorph.apply_symm_apply] using
      adh (((F.event T hT).abr t).symm y)
        (fun h => hnot (interior_subset h))
  obtain ⟨n, D, hc, hn, hs, ⟨S⟩⟩ := qIc N F t.val
    ((F.event T hT).abr t x.val) isClosed_connectedComponent.isCompact
    ae8 hepsilon
  exact ⟨n, D, hc, hn, hs, eZC S d.symm⟩
theorem z7P
    (N : aKf.{u}) (hF : ayj F)
    (hcount : (F.event T hT).w6 = 0)
    (hepsilon : F.parameters.epsilon ≤ N.l8) :
    ∃ n : ℕ, ∃ D : Fin n → l5.{u},
      (∀ j, Qe (univ : Set (D j).carrier)) ∧
      (∀ j, IsConnected (univ : Set (D j).carrier)) ∧
      (∀ j, Nonempty (aYj (D j)) ∨
        Nonempty (a4J (D j))) ∧
      Nonempty (aAG D (aN6 F T hT P)) := by
  apply mAK (aN6 F T hT P)
    (kaJ F T hT P)
  intro q
  obtain ⟨x, hx⟩ := qGu F T hT P (ConnectedComponents.mk q)
  have o7 : av7 (aN6 F T hT P)
      (azT F T hT P x) =
      av7 (aN6 F T hT P) q := by
    apply congrArg (bcU (aN6 F T hT P))
    apply TopologicalSpace.Opens.ext
    exact ConnectedComponents.coe_eq_coe.mp hx
  rw [← o7]
  apply qHl F T hT P N hF hepsilon x
  intro i
  have hi := i.isLt
  omega
end PoincareMT.M38
end
